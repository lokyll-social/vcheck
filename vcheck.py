#!/usr/bin/env python3
"""vcheck v1 — verification pipeline for AI-produced results.

Loop: intake -> rerun -> critic -> critic's own test -> formal (Lean) -> record.
No single model is trusted: a critic objection only counts if its own
checkable test, executed by the pipeline, confirms it.

The critic backend is pluggable: provider/model/API URL/key path come from
config (~/vcheck/config.json, overridable by VCHECK_CRITIC_* env vars).
Kimi is the shipped default; any OpenAI-style chat API can be swapped in
by config alone. Run records carry "vcheck_record": 1 so future versions
can keep reading v1 records.

The critic has two modes (config critic.mode, env VCHECK_CRITIC_MODE, or
--critic): "api" (the pluggable backend above) and "agent" (a subagent or
human critic that answers by file exchange: vcheck writes
critic_request.json into the run folder and waits for critic_response.json
there). Either way an objection only counts if its executed test confirms
it, and the record states which mode produced the critique.

Verdict rules:
  FAIL  - rerun contradicts the claim (submitted code errors/times out),
          OR a critic objection is confirmed by its own executed test,
          OR the Lean formal check fails.
  PASS  - no failure AND at least one mechanical check passed (rerun,
          Lean, or an executed critic test that refuted the objection)
          AND no unresolved critic objection.
  INCONCLUSIVE - nothing checkable was supplied, or an objection could
          not be tested, or the critic was unavailable with no other
          mechanical check.
  A critic test that does not react to mutation (see grade_critic_test)
  is INVALID: its objection is neither confirmed nor refuted, it is
  recorded as critic_test = "invalid (test did not react to mutation)",
  and the verdict falls back to the other checks.
  A critic test that CRASHES (traceback / unhandled exception /
  interpreter-error exit) is ERRORED, a distinct outcome: recorded as
  critic_test = "errored (objection neither confirmed nor refuted)",
  it is not graded, it decides nothing, and the verdict falls back to
  the other checks. A confirmation or a refutation is only recorded
  when the test runs cleanly (exit 0, or exit 1 with no traceback).
  Critic tests run with the submitted artifacts reachable: copies sit
  in the test sandbox under their original filenames and as
  submitted_code.py / submitted.lean, and the environment variables
  VCHECK_TARGET_FILE (primary artifact), VCHECK_TARGET_CODE and
  VCHECK_TARGET_LEAN hold absolute paths to those copies.
  With --critics 2, two independent critics answer (each api or agent;
  neither sees the other's answer). If they DISAGREE - one objection
  confirmed by its test, the other's attack failed - the mechanical
  checks break the tie: a mechanical failure fails the claim, a
  mechanical pass (with no failure) passes it, and if no mechanical
  check ran the verdict is UNRESOLVED.
"""
import argparse
import ast
import io
import json
import os
import re
import shutil
import subprocess
import sys
import time
import tokenize
import urllib.error
import urllib.request
from datetime import datetime
from pathlib import Path

RECORD_VERSION = 1
BASE = Path(os.environ.get("VCHECK_HOME", Path.home() / "vcheck"))
RUNS = BASE / "runs"
LEDGER = BASE / "ledger.jsonl"
CONFIG_PATH = BASE / "config.json"

DEFAULT_CONFIG = {
    "critic": {
        "mode": "api",
        "mode2": None,
        "count": 1,
        "agent_timeout": 600,
        "provider": "kimi",
        "model": "kimi-k3",
        "api_url": "https://api.moonshot.ai/v1/chat/completions",
        "api_key_path": "~/.config/vcheck/api.key",
        "temperature": None,
    }
}

CRITIC_SYSTEM = (
    "You are a strict verification critic. Your only job is to attack the claim below.\n"
    "Find the SINGLE weakest assumption. Produce ONE concrete counterexample or name "
    "the exact failing step.\n"
    "Answer with ONLY a JSON object, no other text:\n"
    '{"objection": "<your objection, or empty string if the claim survives your attack>",\n'
    ' "checkable_test": "<Python code that exits 0 if your objection is CORRECT '
    '(the claim fails) and exits non-zero if your objection is wrong; '
    'or null if no executable test exists>",\n'
    ' "confidence": <number 0.0-1.0>}\n'
    "If you cannot find a real objection, set objection to \"\" and checkable_test to null."
    "\nYour test will be graded: it is re-run against a mutated (deliberately "
    "broken) copy of the target, and a test whose verdict cannot react - one "
    "that merely declares its conclusion - is discarded as invalid. Where "
    "possible, make the test read or execute the submitted artifact itself."
    "\nThe submitted artifact is available to your test: a copy sits in your "
    "test's working directory under its original filename and as "
    "submitted.lean / submitted_code.py, and the environment variables "
    "VCHECK_TARGET_FILE (the primary artifact), VCHECK_TARGET_CODE and "
    "VCHECK_TARGET_LEAN hold absolute paths to it. Write your test against "
    "those paths - never guess locations, and never treat a missing file "
    "as evidence for your objection. Your test must run cleanly: a test "
    "that crashes (traceback or unhandled exception) is recorded as "
    "errored and its verdict is discarded - neither confirmed nor refuted."
)


def load_config():
    cfg = json.loads(json.dumps(DEFAULT_CONFIG))
    if CONFIG_PATH.exists():
        try:
            user_cfg = json.loads(CONFIG_PATH.read_text())
            for k, v in (user_cfg.get("critic") or {}).items():
                cfg["critic"][k] = v
        except Exception:
            pass
    env_map = {"VCHECK_CRITIC_MODE": "mode",
               "VCHECK_CRITIC2_MODE": "mode2",
               "VCHECK_CRITIC_PROVIDER": "provider",
               "VCHECK_CRITIC_MODEL": "model",
               "VCHECK_CRITIC_API_URL": "api_url",
               "VCHECK_CRITIC_API_KEY_PATH": "api_key_path"}
    for env_name, key in env_map.items():
        if os.environ.get(env_name):
            cfg["critic"][key] = os.environ[env_name]
    return cfg


def write_json(path, obj):
    path.write_text(json.dumps(obj, indent=2, ensure_ascii=False))


def exec_python(code_path, cwd, timeout, env=None):
    """Run a python file, capture everything. Returns dict with status.
    `env`, when given, replaces the child environment (callers build it
    from os.environ plus their additions)."""
    try:
        proc = subprocess.run(
            [sys.executable, str(code_path)],
            cwd=str(cwd), capture_output=True, text=True, timeout=timeout,
            env=env,
        )
        return {"status": "ran", "exit_code": proc.returncode,
                "stdout": proc.stdout, "stderr": proc.stderr}
    except subprocess.TimeoutExpired as e:
        out = e.stdout.decode() if isinstance(e.stdout, bytes) else (e.stdout or "")
        err = e.stderr.decode() if isinstance(e.stderr, bytes) else (e.stderr or "")
        return {"status": "timeout", "exit_code": None, "stdout": out, "stderr": err}


def mutate_code_text(text):
    """Deliberately broken variant of submitted code: increment integer
    literals (> 1) in real code. Strings and comments are untouched
    (tokenize positions are used to splice replacements into the source).
    Falls back to an injected obvious error if there is nothing to mutate."""
    try:
        toks = list(tokenize.generate_tokens(io.StringIO(text).readline))
    except Exception:
        return "raise AssertionError('vcheck mutant')\n" + text
    lines = text.splitlines(True)
    edits = {}
    changed = False
    for tok in toks:
        if tok.type == tokenize.NUMBER and re.fullmatch(r"\d+", tok.string):
            val = int(tok.string)
            if val > 1:
                (srow, scol), (erow, ecol) = tok.start, tok.end
                if srow == erow:
                    edits.setdefault(srow, []).append((scol, ecol, str(val + 1)))
                    changed = True
    if not changed:
        return "raise AssertionError('vcheck mutant')\n" + text
    for row, row_edits in edits.items():
        line = lines[row - 1]
        for scol, ecol, new in sorted(row_edits, reverse=True):
            line = line[:scol] + new + line[ecol:]
        lines[row - 1] = line
    return "".join(lines)


def mutate_lean_text(text):
    """Deliberately broken variant of a Lean file: a `sorry` probe theorem
    appended. Any honest scan/test for completeness must react to it."""
    return (text.rstrip("\n")
            + "\n\n-- vcheck mutant probe (grading only)\n"
            + "theorem vcheck_mutant_probe : False := sorry\n")


def _is_const_expr(node):
    """True if an AST expression is compile-time constant (literals and
    combinations of literals only - no names, no calls)."""
    if isinstance(node, ast.Constant):
        return True
    if isinstance(node, (ast.Tuple, ast.List, ast.Set)):
        return all(_is_const_expr(e) for e in node.elts)
    if isinstance(node, ast.UnaryOp):
        return _is_const_expr(node.operand)
    if isinstance(node, ast.BinOp):
        return _is_const_expr(node.left) and _is_const_expr(node.right)
    if isinstance(node, ast.BoolOp):
        return all(_is_const_expr(v) for v in node.values)
    if isinstance(node, ast.Compare):
        return (_is_const_expr(node.left)
                and all(_is_const_expr(c) for c in node.comparators))
    return False


def test_decides_by_computation(src):
    """AST screen: does this test decide by genuine computation or access,
    rather than by unconditional declaration? True if it contains a
    non-constant assert / comparison / conditional (including ternary
    expressions), a comprehension over non-constant data, a file read
    (open / pathlib read_text), subprocess use, or an import of the
    submitted code module. A test that merely declares its conclusion
    (e.g. `sys.exit(0)`, or asserts only constants) returns False."""
    try:
        tree = ast.parse(src)
    except SyntaxError:
        return False
    for node in ast.walk(tree):
        if isinstance(node, ast.Assert):
            if not _is_const_expr(node.test):
                return True
        elif isinstance(node, ast.Compare):
            operands = [node.left] + list(node.comparators)
            if any(not _is_const_expr(o) for o in operands):
                return True
        elif isinstance(node, (ast.If, ast.While, ast.IfExp)):
            if not _is_const_expr(node.test):
                return True
        elif isinstance(node, (ast.GeneratorExp, ast.ListComp,
                              ast.SetComp, ast.DictComp)):
            if any(not _is_const_expr(g.iter) for g in node.generators):
                return True
        elif isinstance(node, ast.Call):
            f = node.func
            if isinstance(f, ast.Name) and f.id == "open":
                return True
            if isinstance(f, ast.Attribute) and f.attr in (
                    "run", "system", "popen", "check_output", "check_call",
                    "read_text", "read_bytes"):
                return True
        elif isinstance(node, (ast.Import, ast.ImportFrom)):
            names = [a.name for a in node.names]
            mod = getattr(node, "module", None)
            if "submitted_code" in names or mod == "submitted_code":
                return True
    return False


def target_env(sandbox, code_name, lean_name):
    """Environment for a critic test run in `sandbox`: the current
    environment plus VCHECK_* variables pointing at the artifact
    copies inside that sandbox (see the module docstring)."""
    env = dict(os.environ)
    env["VCHECK_SANDBOX"] = str(sandbox)
    if code_name:
        env["VCHECK_TARGET_CODE"] = str(sandbox / "submitted_code.py")
    if lean_name:
        env["VCHECK_TARGET_LEAN"] = str(sandbox / "submitted.lean")
    primary = env.get("VCHECK_TARGET_LEAN") or env.get("VCHECK_TARGET_CODE")
    if primary:
        env["VCHECK_TARGET_FILE"] = primary
    return env


def test_errored(t):
    """True if a critic test crashed rather than delivering a verdict:
    a Python traceback on stderr (an unhandled exception - this covers
    FileNotFoundError and other missing-file failures), a signal or
    missing exit code, or an interpreter-error exit (>= 2). Clean
    verdicts are exit 0 (objection confirmed) and exit 1 with no
    traceback (objection refuted)."""
    if t.get("status") != "ran":
        return False
    if "Traceback (most recent call last)" in (t.get("stderr") or ""):
        return True
    ec = t.get("exit_code")
    return ec is None or ec < 0 or ec >= 2


def grade_critic_test(test_code, code_text, lean_text, run_dir, timeout,
                      orig_exit_code, mutant_name="mutant",
                      code_name=None, lean_name=None):
    """Grade a critic's checkable test by mutation.

    The test is re-run in a mirrored sandbox (run_dir/<mutant_name>/
    sandbox) where every pipeline-controlled copy of the target artifact is a
    mutant (code: corrupted numeric literals; lean: a `sorry` probe
    appended). If the test's outcome (objection-confirmed vs not) flips
    against the mutant, the test demonstrably reacts to its target and
    is informative. If it does not flip, the test is still informative
    when the computation screen shows it decides by genuine computation
    or access (the recorded honest tests include self-contained
    recomputations that never touch the artifact - artifact mutation
    cannot reach them). A test that neither reacts nor computes merely
    declares its conclusion: it is invalid.

    Note (honest limit): a test that reads the user's ORIGINAL artifact
    by absolute path cannot be reached by the mutant copies - the
    pipeline never mutates original files.
    Returns a dict recorded in critic_test.json under "mutation"."""
    mutant_root = run_dir / mutant_name
    msandbox = mutant_root / "sandbox"
    msandbox.mkdir(parents=True, exist_ok=True)
    if code_text is not None:
        mutant = mutate_code_text(code_text)
        (msandbox / "submitted_code.py").write_text(mutant)
        if code_name and code_name != "submitted_code.py":
            (msandbox / code_name).write_text(mutant)
        (mutant_root / "submitted_code.py").write_text(mutant)
    if lean_text is not None:
        mutant = mutate_lean_text(lean_text)
        (msandbox / "submitted.lean").write_text(mutant)
        if lean_name and lean_name != "submitted.lean":
            (msandbox / lean_name).write_text(mutant)
        (mutant_root / "submitted.lean").write_text(mutant)
        (mutant_root / "check.lean").write_text(mutant)
    tpath = msandbox / "critic_test.py"
    tpath.write_text(test_code)
    m = exec_python(tpath, msandbox, timeout,
                    env=target_env(msandbox, code_name, lean_name))
    (mutant_root / "mutant_stdout.txt").write_text(m["stdout"])
    (mutant_root / "mutant_stderr.txt").write_text(m["stderr"])
    orig_confirmed = (orig_exit_code == 0)
    mutant_confirmed = (m["status"] == "ran" and m["exit_code"] == 0)
    flipped = (m["status"] == "ran") and (mutant_confirmed != orig_confirmed)
    info = {"mutant_status": m["status"], "mutant_exit_code": m["exit_code"],
            "outcome_flipped": flipped}
    if flipped:
        info.update({"informative": True, "grading": "mutation"})
    elif test_decides_by_computation(test_code):
        info.update({"informative": True, "grading": "computation-screen",
                     "note": "outcome did not flip under artifact mutation, "
                             "but the test decides by genuine computation "
                             "or access (AST screen)"})
    else:
        info.update({"informative": False, "grading": "mutation"})
    return info


def run_lean(source_text, run_dir, fname, env):
    """Compile one Lean source file in the run folder.
    Returns {"status": "ran"|"timeout"|"toolchain absent", "exit_code",
    "stdout", "stderr"}. Handles the elan no-default-toolchain fallback:
    when plain `lean` refuses because no default toolchain is set (the
    fleet project pins its own), retry via the first installed toolchain.
    The caller's environment is inherited, so running vcheck under
    `lake env` makes project imports resolve."""
    lean_exe = shutil.which("lean", path=env["PATH"])
    if not lean_exe:
        return {"status": "toolchain absent", "exit_code": None,
                "stdout": "", "stderr": ""}
    lfile = run_dir / fname
    lfile.write_text(source_text)
    try:
        proc = subprocess.run([lean_exe, str(lfile)], cwd=str(run_dir),
                              capture_output=True, text=True, timeout=300,
                              env=env)
        if proc.returncode != 0 and "no default toolchain" in proc.stderr:
            elan_exe = shutil.which("elan", path=env["PATH"])
            listing = subprocess.run([elan_exe, "toolchain", "list"],
                                     capture_output=True, text=True, env=env)
            chains = [ln.replace(" (default)", "").strip()
                      for ln in listing.stdout.splitlines() if ln.strip()]
            if chains:
                proc = subprocess.run(
                    [elan_exe, "run", chains[0], "lean", str(lfile)],
                    cwd=str(run_dir), capture_output=True, text=True,
                    timeout=300, env=env)
                write_json(run_dir / "lean_toolchain.json",
                           {"via": "elan run " + chains[0]})
        return {"status": "ran", "exit_code": proc.returncode,
                "stdout": proc.stdout, "stderr": proc.stderr}
    except subprocess.TimeoutExpired:
        return {"status": "timeout", "exit_code": None,
                "stdout": "", "stderr": ""}


STANDARD_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def scan_lean_source(text):
    """Static scan of a Lean file for proof shortcuts: `sorry`, `admit`,
    and `axiom` declarations. Returns a findings dict (empty = clean)."""
    findings = {}
    for word in ("sorry", "admit"):
        hits = re.findall(r"\b" + word + r"\b", text)
        if hits:
            findings[word] = len(hits)
    axioms = re.findall(r"(?m)^\s*axiom\s+([A-Za-z0-9_'.]+)", text)
    if axioms:
        findings["axiom"] = axioms
    return findings


def lean_declares_theorem(text, name):
    """True if the file declares a theorem/lemma with exactly this name."""
    pat = r"(?:theorem|lemma)\s+" + re.escape(name) + r"(?![\w.'])"
    return re.search(pat, text) is not None


def parse_axioms_output(text):
    """Parse `#print axioms` output: the axiom list, [] for 'no axioms',
    or None if the output cannot be parsed."""
    m = re.search(r"depends on axioms:\s*\[([^\]]*)\]", text)
    if m:
        inner = m.group(1).strip()
        if not inner:
            return []
        return [a.strip() for a in inner.split(",") if a.strip()]
    if "does not depend on any axioms" in text:
        return []
    return None


def call_critic(cfg, claim, code_text):
    """One critic call against the configured backend.
    Returns (raw_text, parsed_dict_or_None, error_or_None).
    The key is read at runtime from the configured path and never
    written to any file or log."""
    ccfg = cfg["critic"]
    key = Path(ccfg["api_key_path"]).expanduser().read_text().strip()
    user = "CLAIM:\n" + claim + "\n"
    if code_text:
        user += "\nSUPPORTING CODE:\n" + code_text + "\n"
    body = {"model": ccfg["model"],
            "messages": [{"role": "system", "content": CRITIC_SYSTEM},
                         {"role": "user", "content": user}]}
    if ccfg.get("temperature") is not None:
        body["temperature"] = ccfg["temperature"]
    req = urllib.request.Request(ccfg["api_url"],
                                 data=json.dumps(body).encode(), method="POST")
    req.add_header("Content-Type", "application/json")
    req.add_header("Authorization", "Bearer " + key)
    try:
        with urllib.request.urlopen(req, timeout=120) as resp:
            data = json.loads(resp.read().decode())
    except urllib.error.HTTPError as e:
        return None, None, "HTTP %d" % e.code
    except Exception as e:  # network etc.
        return None, None, "%s: %s" % (type(e).__name__, e)
    raw = data["choices"][0]["message"]["content"]
    parsed = None
    try:
        start, end = raw.index("{"), raw.rindex("}")
        parsed = json.loads(raw[start:end + 1])
    except Exception:
        parsed = None
    return raw, parsed, None


def validate_critic_response(obj):
    """Shape-check a critic response (either mode's answer must have this
    shape before the pipeline acts on it). Returns a normalised dict,
    or None if the shape is wrong."""
    if not isinstance(obj, dict):
        return None
    objection = obj.get("objection")
    if not isinstance(objection, str):
        return None
    test = obj.get("checkable_test")
    if test is not None and not isinstance(test, str):
        return None
    conf = obj.get("confidence")
    if conf is not None and (isinstance(conf, bool)
                             or not isinstance(conf, (int, float))):
        return None
    return {"objection": objection, "checkable_test": test, "confidence": conf}


def parse_critic_response(raw):
    """Parse and shape-validate a critic response body; dict or None."""
    if raw is None:
        return None
    try:
        return validate_critic_response(json.loads(raw))
    except Exception:
        pass
    try:
        start, end = raw.index("{"), raw.rindex("}")
        return validate_critic_response(json.loads(raw[start:end + 1]))
    except Exception:
        return None


def call_agent_critic(run_dir, claim, code_text, timeout_s, stem="critic",
                      code_name=None, lean_name=None):
    """Agent critic: file exchange inside the run folder.

    Writes <stem>_request.json (the claim, the supporting code if any,
    the exact critic instructions and the required response shape), then
    polls for <stem>_response.json in the same folder until timeout_s
    elapse. Same return contract as call_critic, plus a note slot:
    (raw, parsed, error, note). On timeout the error is set, so the
    critic is recorded as unavailable - vcheck never hangs waiting for
    an agent. The stem is "critic" for critic 1 and "critic2" for
    critic 2, so two agent critics can answer independently in the
    same run folder.
    """
    request = {
        "vcheck_record": RECORD_VERSION,
        "critic_mode": "agent",
        "claim": claim,
        "supporting_code": code_text,
        "instructions": CRITIC_SYSTEM,
        "target": {
            "note": ("The submitted artifact is copied into the sandbox "
                     "where your checkable_test will run: under its "
                     "original filename and as submitted.lean / "
                     "submitted_code.py. The test's environment provides "
                     "VCHECK_TARGET_FILE (primary artifact), "
                     "VCHECK_TARGET_CODE, VCHECK_TARGET_LEAN and "
                     "VCHECK_SANDBOX as absolute paths. Write the test "
                     "against those - a missing file is never evidence, "
                     "and a crashing test is recorded as errored and "
                     "discarded."),
            "sandbox_copies": [n for n in (code_name, lean_name) if n],
        },
        "response_format": {
            "objection": "<your objection, or empty string if the claim survives your attack>",
            "checkable_test": "<Python code that exits 0 if your objection is CORRECT (the claim fails) and exits non-zero if your objection is wrong; or null if no executable test exists. The submitted artifact is reachable via the VCHECK_TARGET_FILE env var and as a copy in the test's working directory - see the target note.>",
            "confidence": "<number 0.0-1.0>",
        },
        "respond_with": ("Write your answer as ONE JSON object with exactly the "
                         "response_format shape to a file named "
                         + stem + "_response.json in this same folder."),
    }
    req_path = run_dir / (stem + "_request.json")
    write_json(req_path, request)
    resp_path = run_dir / (stem + "_response.json")
    print("AGENT CRITIC (%s): request written to %s" % (stem, req_path),
          flush=True)
    print("AGENT CRITIC (%s): waiting up to %ds for %s"
          % (stem, timeout_s, resp_path), flush=True)
    deadline = time.time() + timeout_s
    while True:
        if resp_path.exists():
            raw = resp_path.read_text()
            parsed = parse_critic_response(raw)
            if parsed is not None:
                return raw, parsed, None, None
            # The file may still be mid-write; retry briefly before
            # declaring the response invalid.
            for _ in range(5):
                time.sleep(1)
                raw = resp_path.read_text()
                parsed = parse_critic_response(raw)
                if parsed is not None:
                    return raw, parsed, None, None
            return raw, None, None, (stem + "_response.json failed shape "
                                     "validation")
        if time.time() >= deadline:
            return (None, None,
                    "agent critic: no response within %ds" % timeout_s, None)
        time.sleep(2)


def run_one_critic(idx, mode, cfg, run_dir, sandbox, claim, code_text,
                   lean_text, timeout, agent_timeout,
                   code_name=None, lean_name=None):
    """Run one critic (either mode) and, if it objects, the critic's own
    test (executed, then graded by mutation - step 1).

    Writes <stem>.json / <stem>_raw.txt / <stem>_test.* into the run
    folder (stem = "critic" for critic 1, "critic2" for critic 2, so
    v1 file names are preserved for a single critic) and returns the
    critic record dict. Its "outcome" is one of:
      confirmed    objection + informative test that exited 0
      refuted      objection + informative test that exited non-zero
      invalid      objection + test graded uninformative
      errored      objection + test that crashed (not graded)
      untested     objection without an executable test, or test timeout
      no_objection the critic attacked and found nothing
      unavailable  the critic could not be reached
      parse-error  the critic's answer could not be parsed/validated
    Critics are independent: neither sees the other's answer.
    """
    stem = "critic" if idx == 1 else "critic%d" % idx
    rec = {"index": idx, "mode": mode}
    if mode == "agent":
        raw, parsed, err, note = call_agent_critic(
            run_dir, claim, code_text, agent_timeout, stem=stem,
            code_name=code_name, lean_name=lean_name)
    else:
        raw, parsed, err = call_critic(cfg, claim, code_text)
        note = None
        rec["provider"] = cfg["critic"]["provider"]
        rec["model"] = cfg["critic"]["model"]
    if note:
        rec["detail"] = note
    rec["test_verdict"] = None
    if err:
        rec["status"] = "unavailable"
        rec["error"] = err
        rec["outcome"] = "unavailable"
        write_json(run_dir / (stem + ".json"), rec)
        return rec
    (run_dir / (stem + "_raw.txt")).write_text(raw or "")
    if parsed is None:
        rec["status"] = "parse-error"
        rec["outcome"] = "parse-error"
        write_json(run_dir / (stem + ".json"), rec)
        return rec
    rec["status"] = "answered"
    rec["objection"] = parsed.get("objection", "")
    rec["confidence"] = parsed.get("confidence")
    test_code = parsed.get("checkable_test")
    if not rec["objection"]:
        rec["outcome"] = "no_objection"
    elif test_code:
        tpath = sandbox / (stem + "_test.py")
        tpath.write_text(test_code)
        (run_dir / (stem + "_test.py")).write_text(test_code)
        t = exec_python(tpath, sandbox, timeout,
                        env=target_env(sandbox, code_name, lean_name))
        (run_dir / (stem + "_test_stdout.txt")).write_text(t["stdout"])
        (run_dir / (stem + "_test_stderr.txt")).write_text(t["stderr"])
        if t["status"] == "ran" and test_errored(t):
            # A crashed test delivered no verdict: its objection is
            # neither confirmed nor refuted, it is not graded, and the
            # overall verdict falls back to the other checks.
            t["verdict"] = "errored (objection neither confirmed nor refuted)"
            rec["outcome"] = "errored"
        elif t["status"] == "ran":
            # Grade the test before trusting its verdict (mutation
            # check): an uninformative test's objection is neither
            # confirmed nor refuted and must not decide the verdict.
            t["mutation"] = grade_critic_test(
                test_code, code_text, lean_text, run_dir, timeout,
                t["exit_code"],
                mutant_name="mutant" if idx == 1 else "mutant%d" % idx,
                code_name=code_name, lean_name=lean_name)
            if not t["mutation"]["informative"]:
                t["verdict"] = "invalid (test did not react to mutation)"
                rec["outcome"] = "invalid"
            elif t["exit_code"] == 0:
                t["verdict"] = "objection CONFIRMED"
                rec["outcome"] = "confirmed"
            else:
                t["verdict"] = "objection REFUTED (critic error, recorded)"
                rec["outcome"] = "refuted"
        else:
            t["verdict"] = "test inconclusive (timeout)"
            rec["outcome"] = "untested"
        rec["test_verdict"] = t["verdict"]
        write_json(run_dir / (stem + "_test.json"), t)
    else:
        rec["outcome"] = "untested"
    write_json(run_dir / (stem + ".json"), rec)
    return rec


def critic_summary(rec):
    """The short per-critic string used in the checks table (v1 wording)."""
    if rec["outcome"] == "unavailable":
        return "unavailable"
    if rec["outcome"] == "parse-error":
        return "parse-error"
    if rec["outcome"] == "no_objection":
        return "no objection"
    if rec["outcome"] == "untested" and not rec.get("test_verdict"):
        return "objection raised, no checkable test"
    return "objection raised"


def main():
    ap = argparse.ArgumentParser(prog="vcheck")
    sub = ap.add_subparsers(dest="cmd", required=True)
    c = sub.add_parser("check")
    c.add_argument("--claim", required=True)
    c.add_argument("--code", help="python file supporting the claim")
    c.add_argument("--lean", help="lean file with the formal statement/proof")
    c.add_argument("--expect-theorem", default=None,
                   help="theorem/lemma name the Lean file must declare; "
                        "binds the formal leg to the claim and triggers the "
                        "#print axioms probe")
    c.add_argument("--timeout", type=int, default=30, help="per-code-run timeout seconds")
    c.add_argument("--critic", choices=["api", "agent"], default=None,
                   help="critic mode: api (default; configured backend) or agent (file exchange in the run folder)")
    c.add_argument("--critics", type=int, choices=[1, 2], default=None,
                   help="number of independent critics (default: config critic.count, 1)")
    c.add_argument("--critic2", choices=["api", "agent"], default=None,
                   help="critic 2 mode (default: config critic.mode2, else critic 1's mode)")
    c.add_argument("--critic-timeout", type=int, default=None,
                   help="agent critic wait timeout in seconds (default: config critic.agent_timeout, 600)")
    args = ap.parse_args()

    cfg = load_config()
    RUNS.mkdir(parents=True, exist_ok=True)
    stamp = datetime.now().strftime("%Y%m%d-%H%M%S")
    run_dir = RUNS / stamp
    n = 1
    while run_dir.exists():
        n += 1
        run_dir = RUNS / ("%s-%d" % (stamp, n))
    sandbox = run_dir / "sandbox"
    sandbox.mkdir(parents=True)

    code_text = Path(args.code).read_text() if args.code else None
    lean_text = Path(args.lean).read_text() if args.lean else None
    code_name = Path(args.code).name if args.code else None
    lean_name = Path(args.lean).name if args.lean else None
    if code_text is not None:
        (run_dir / "submitted_code.py").write_text(code_text)
        (sandbox / "submitted_code.py").write_text(code_text)
        if code_name != "submitted_code.py":
            (sandbox / code_name).write_text(code_text)
    if lean_text is not None:
        (run_dir / "submitted.lean").write_text(lean_text)
        (sandbox / "submitted.lean").write_text(lean_text)
        if lean_name != "submitted.lean":
            (sandbox / lean_name).write_text(lean_text)
    write_json(run_dir / "submission.json",
               {"vcheck_record": RECORD_VERSION, "timestamp": stamp,
                "claim": args.claim,
                "has_code": code_text is not None, "has_lean": lean_text is not None})

    results = {}
    deciders = []          # checks that produced a FAIL
    mechanical_pass = False
    unresolved_objection = False
    invalid_test = False
    errored_test = False

    # ---- Check 1: rerun -------------------------------------------------
    if code_text is not None:
        target = sandbox / "submitted_code.py"
        target.write_text(code_text)
        r = exec_python(target, sandbox, args.timeout)
        (run_dir / "rerun_stdout.txt").write_text(r["stdout"])
        (run_dir / "rerun_stderr.txt").write_text(r["stderr"])
        if r["status"] == "timeout":
            r["verdict"] = "fail"
            deciders.append("rerun (timeout)")
        elif r["exit_code"] != 0:
            r["verdict"] = "fail"
            deciders.append("rerun (exit %d)" % r["exit_code"])
        else:
            r["verdict"] = "pass"
            mechanical_pass = True
        write_json(run_dir / "rerun.json", r)
        results["rerun"] = r["verdict"]
    else:
        results["rerun"] = "not supplied"

    # ---- Check 2+3: critics, then each critic's own test ----------------
    n_critics = args.critics or int(cfg["critic"].get("count", 1))
    mode1 = args.critic or cfg["critic"].get("mode", "api")
    mode2 = args.critic2 or cfg["critic"].get("mode2") or mode1
    modes = [mode1, mode2][:n_critics]
    critic_mode = mode1  # critic 1's mode, kept for v1 record fields
    agent_timeout = (args.critic_timeout
                     or cfg["critic"].get("agent_timeout", 600))
    critics = []
    for idx, mode in enumerate(modes, start=1):
        rec = run_one_critic(idx, mode, cfg, run_dir, sandbox, args.claim,
                             code_text, lean_text, args.timeout,
                             agent_timeout,
                             code_name=code_name, lean_name=lean_name)
        critics.append(rec)
        stem = "critic" if idx == 1 else "critic%d" % idx
        results[stem] = critic_summary(rec)
        results[stem + "_test"] = rec.get("test_verdict") or "n/a"
        if rec["outcome"] == "refuted":
            # An executed test that refutes an objection is a mechanical
            # pass, as in v1.
            mechanical_pass = True
        elif rec["outcome"] == "untested":
            unresolved_objection = True
        elif rec["outcome"] == "invalid":
            invalid_test = True
        elif rec["outcome"] == "errored":
            errored_test = True

    # ---- Check 4: formal (Lean) -----------------------------------------
    lean_info = {}
    if args.expect_theorem:
        lean_info["expect_theorem"] = args.expect_theorem
    if lean_text is not None:
        elan_bin = Path.home() / ".elan" / "bin"
        env = dict(os.environ)
        env["PATH"] = str(elan_bin) + os.pathsep + env.get("PATH", "")
        # Binding (step 2): the file must be what the claim says it is -
        # no sorry/admit/axiom shortcuts, and (with --expect-theorem)
        # the named theorem must actually be declared in the file.
        scan = scan_lean_source(lean_text)
        lean_info["scan"] = scan
        declared = None
        if args.expect_theorem:
            declared = lean_declares_theorem(lean_text, args.expect_theorem)
            lean_info["theorem_declared"] = declared
        binding_fail = None
        if scan:
            binding_fail = "lean (scan: %s)" % ", ".join(sorted(scan))
        elif args.expect_theorem and not declared:
            binding_fail = ("lean (expected theorem %s not declared)"
                            % args.expect_theorem)
        if binding_fail:
            results["lean"] = "fail"
            deciders.append(binding_fail)
            lean_info["status"] = "binding-fail"
            write_json(run_dir / "lean.json", lean_info)
        else:
            r = run_lean(lean_text, run_dir, "check.lean", env)
            (run_dir / "lean_stdout.txt").write_text(r["stdout"])
            (run_dir / "lean_stderr.txt").write_text(r["stderr"])
            lean_info.update({"status": r["status"],
                              "exit_code": r["exit_code"]})
            if r["status"] == "toolchain absent":
                results["lean"] = "toolchain absent - not formalised"
            elif r["status"] == "timeout":
                results["lean"] = "fail"
                deciders.append("lean (timeout)")
            elif r["exit_code"] != 0:
                results["lean"] = "fail"
                deciders.append("lean (exit %d)" % r["exit_code"])
            else:
                results["lean"] = "pass"
                mechanical_pass = True
                if args.expect_theorem:
                    # Axiom probe: same source + `#print axioms NAME`,
                    # compiled in the same environment. The theorem may
                    # only rest on Lean's standard axioms (or none).
                    probe_src = (lean_text.rstrip("\n") + "\n#print axioms %s\n"
                                 % args.expect_theorem)
                    p = run_lean(probe_src, run_dir, "axioms_probe.lean", env)
                    (run_dir / "axioms_probe_stdout.txt").write_text(p["stdout"])
                    (run_dir / "axioms_probe_stderr.txt").write_text(p["stderr"])
                    axioms = None
                    if p["status"] == "ran" and p["exit_code"] == 0:
                        axioms = parse_axioms_output(p["stdout"] + "\n"
                                                     + p["stderr"])
                    lean_info["axioms"] = axioms
                    if axioms is None:
                        results["lean"] = "fail"
                        deciders.append("lean (axiom probe inconclusive)")
                        lean_info["status"] = "axiom-probe-inconclusive"
                    else:
                        results["lean_axioms"] = (", ".join(axioms)
                                                  if axioms else "none")
                        extra = [a for a in axioms
                                 if a not in STANDARD_AXIOMS]
                        if extra:
                            results["lean"] = "fail"
                            deciders.append(
                                "lean (non-standard axioms: %s)"
                                % ", ".join(extra))
                            lean_info["nonstandard_axioms"] = extra
            write_json(run_dir / "lean.json", lean_info)
    else:
        results["lean"] = "not supplied - not formalised"

    # ---- Verdict ----------------------------------------------------------
    # Critic aggregation (step 3). A single confirmed objection fails
    # the claim, as in v1. With two critics, DISAGREEMENT = one critic's
    # objection confirmed by its (graded) test while the other critic's
    # attack failed (its objection was refuted by its test, or it found
    # no objection). A disagreement is settled by the mechanical
    # evidence - the rerun and the formal check: if either failed, the
    # claim fails regardless; if at least one passed and none failed,
    # the mechanical side supports the claim and it passes; if no
    # mechanical check ran at all, the verdict is UNRESOLVED. A
    # confirmed objection whose fellow critic was unavailable,
    # unparseable, invalid, errored or untested is NOT a disagreement
    # - it decides on its own, as in v1.
    confirmed = [c for c in critics if c["outcome"] == "confirmed"]
    disagreement = False
    if len(critics) == 2:
        held = [c["outcome"] == "confirmed" for c in critics]
        attack_failed = [c["outcome"] in ("refuted", "no_objection")
                         for c in critics]
        disagreement = ((held[0] and attack_failed[1])
                        or (held[1] and attack_failed[0]))
    mech_evidence = (results.get("rerun") == "pass"
                     or results.get("lean") == "pass")
    if deciders:
        verdict, decided_by = "FAIL", "; ".join(deciders)
        if confirmed and not disagreement:
            decided_by += "; critic-test (objection confirmed)"
    elif disagreement:
        if mech_evidence:
            verdict = "PASS"
            decided_by = ("critic disagreement - tie-break: mechanical "
                          "checks (rerun/formal) support the claim")
        else:
            verdict = "UNRESOLVED"
            decided_by = ("critic disagreement - no mechanical check "
                          "can decide")
    elif confirmed:
        verdict = "FAIL"
        if len(critics) == 1:
            decided_by = "critic-test (objection confirmed)"
        else:
            decided_by = ("critic-test (objection confirmed by critic %s)"
                          % ", ".join(str(c["index"]) for c in confirmed))
    elif unresolved_objection:
        verdict, decided_by = "INCONCLUSIVE", "unresolved critic objection (no executable test)"
    elif mechanical_pass:
        verdict, decided_by = "PASS", "all applicable checks passed"
    else:
        verdict, decided_by = "INCONCLUSIVE", "nothing checkable was supplied"
    if invalid_test:
        decided_by += ("; critic test invalid (did not react to mutation)"
                       " - objection disregarded")
    if errored_test:
        decided_by += ("; critic test errored (objection neither "
                       "confirmed nor refuted) - verdict rests on the "
                       "other checks")

    record = {"vcheck_record": RECORD_VERSION, "timestamp": stamp,
              "claim": args.claim, "critic_mode": critic_mode,
              "critic_modes": [c["mode"] for c in critics],
              "critics": [{"index": c["index"], "mode": c["mode"],
                           "status": c["status"], "outcome": c["outcome"],
                           "objection": c.get("objection"),
                           "confidence": c.get("confidence")}
                          for c in critics],
              "critic_disagreement": disagreement,
              "checks": results,
              "expect_theorem": args.expect_theorem,
              "lean_axioms": lean_info.get("axioms"),
              "verdict": verdict, "decided_by": decided_by, "run_dir": str(run_dir)}
    write_json(run_dir / "verdict.json", record)
    with LEDGER.open("a") as f:
        f.write(json.dumps({"vcheck_record": RECORD_VERSION, "ts": stamp,
                            "verdict": verdict, "decided_by": decided_by,
                            "critic_mode": critic_mode,
                            "critic_modes": [c["mode"] for c in critics],
                            "critic_disagreement": disagreement,
                            "run_dir": str(run_dir),
                            "claim": args.claim[:200]}) + "\n")

    print("VERDICT: %s (decided by: %s)" % (verdict, decided_by))
    for k, v in results.items():
        print("  %-12s %s" % (k + ":", v))
    print("Run folder: %s" % run_dir)
    return 0


if __name__ == "__main__":
    sys.exit(main())
