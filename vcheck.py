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

Lean compile environment (check leg): the Lean leg needs the
environment the proof's imports live in. A proof bound to a lake
project compiled in a bare caller environment fails with a
misleading FAIL ("unknown module prefix ...") unless the caller
launched vcheck under `lake env` by hand. The check leg therefore
resolves its compile environment explicitly (resolve_lean_project):
--lean-project <dir> pins the project root; without it, if the
caller's environment does not already resolve every import, bounded
auto-detection looks for the proof's lake root - ancestor lakefiles
of the original --lean path, then the `.oma/formal-conjectures`
convention of the Left to Solve layout, where the project sits in a
hidden subdir of the repo that holds the proof rather than above
it - and accepts a candidate only when its `lake env` search path
resolves every import of the file. lean.json records the outcome as
compile_mode ("lake env (flag)", "lake env (detected)" or
"caller environment"), the project root when one was used, and the
detection record of what was tried.

Meaning layer (explain): a completed run can be EXPLAINED after the
verdict - `vcheck.py explain --run <run-dir>`, or `check --explain`
(runs automatically after a PASS). The explainer produces a meaning
bundle (meaning.md for humans, meaning.json for other AIs) inside the
run folder and registers it in the ledger as an attachment to the run.
The explainer is a TRANSLATOR, not a checker: it never re-judges the
verdict, and every bundle is labelled as a translation. It works in
the critic's two modes - "api" (the configured backend) and "agent"
(explainer_request.json / explainer_response.json file exchange in
the run folder). If the API mode is unavailable (e.g. an HTTP 429
quota wall), the failure is recorded and the explainer falls back to
agent mode; it never retries in a loop.

Project mode (roadmap phase 1): `vcheck.py project --path <repo>`
runs the CHECK leg over a whole repo - the unit never grows (one
file at a time), the repo is walked as a tree of units. Per .lean
file: the sorry/admit/axiom scan, a theorem/lemma inventory with
namespace-qualified names, and a compile verdict in the project's
own environment (`lake env lean` for a lake project, plain `lean`
otherwise), each recorded as itself - pass, fail, error, timeout,
or unavailable (no toolchain). The run writes runs/<ts>-project/
project.json and one ledger line (event: project_check). A
--max-files cap, when hit, is recorded in project.json, never
applied silently.

Project explain (roadmap phase 2): `project --explain` (or
`project --explain-run <project-run>` to explain an existing
project run without re-checking) runs the explainer over every
theorem of every file that PASSED the check - one meaning bundle
per theorem, written under the project run folder - and then rolls
each file's meaning up from its theorem bundles ONLY: the roll-up
explainer never sees the Lean source, and the bundles'
cannot_determine lists propagate into the file meaning
mechanically, as a union computed in code, never as the
explainer's choice. Files that failed the check are not explained;
their skip is recorded as itself. The phase writes
project_explain.json in the project run folder, points project.json
at it, and appends one ledger line (event: project_explain).

Project tower (roadmap phase 3): the explain phase continues up.
Files are grouped by area (the first path component under the
project root; root files are the "(root)" area); each area's
meaning is rolled up from its file meanings only, and the project
meaning from the area meanings only - no level ever sees beneath
its child level, and cannot_determine propagates upward as a
code-computed union at every level, with a mechanical entry for
every child that has no bundle. An area with no file meaning is
recorded skipped, never silently absent. Every roll-up - file,
area, project - is then attacked by the ASSEMBLY CRITIC, a chair
whose only job is overclaiming: its objections must cite the
roll-up and a child bundle verbatim, and a mechanical gate
confirms the citations in code before an objection counts. A
roll-up with a confirmed objection is recorded FLAGGED in the
parent record, never silently believed; a roll-up the critic
clears is recorded passed - "assembly: no overclaim found", the
outcome of the check that ran, not a proof of perfection. The
tower step writes its results into project_explain.json and
appends one ledger line (event: project_tower). Known limit,
stated in ROADMAP.md: a roll-up takes its child bundles as a
single request, so a very large child level can outgrow one
request; the input size is recorded with every roll-up, and
chunked sub-roll-ups are future work.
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
    },
    "explainer": {
        "mode": "api",
        "agent_timeout": 600,
    },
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
            for k, v in (user_cfg.get("explainer") or {}).items():
                cfg["explainer"][k] = v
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
    if os.environ.get("VCHECK_EXPLAINER_MODE"):
        cfg["explainer"]["mode"] = os.environ["VCHECK_EXPLAINER_MODE"]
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


def run_lean(source_text, run_dir, fname, env, project_root=None):
    """Compile one Lean source file in the run folder.
    Returns {"status": "ran"|"timeout"|"toolchain absent", "exit_code",
    "stdout", "stderr"}. Handles the elan no-default-toolchain fallback:
    when plain `lean` refuses because no default toolchain is set (the
    fleet project pins its own), retry via the first installed toolchain.
    The caller's environment is inherited, so running vcheck under
    `lake env` makes project imports resolve. When project_root is
    given, the compile instead goes through `lake env lean` with the
    project root as cwd - the file compiled is still the run-folder
    copy, passed by absolute path - mirroring project mode."""
    if project_root is not None:
        lake_exe = shutil.which("lake", path=env["PATH"])
        if not lake_exe:
            return {"status": "toolchain absent", "exit_code": None,
                    "stdout": "", "stderr": ""}
        lfile = run_dir / fname
        lfile.write_text(source_text)
        try:
            proc = subprocess.run([lake_exe, "env", "lean", str(lfile)],
                                  cwd=str(project_root),
                                  capture_output=True, text=True,
                                  timeout=300, env=env)
            return {"status": "ran", "exit_code": proc.returncode,
                    "stdout": proc.stdout, "stderr": proc.stderr}
        except subprocess.TimeoutExpired:
            return {"status": "timeout", "exit_code": None,
                    "stdout": "", "stderr": ""}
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



def has_lakefile(d):
    """True if directory d holds a lakefile (lean or toml flavour)."""
    return ((d / "lakefile.lean").is_file()
            or (d / "lakefile.toml").is_file())


def lean_imports(text):
    """Module names imported by a Lean source file, in order of first
    appearance. Handles `import A`, `import A B C` and leading
    whitespace. Comments are not parsed: a commented-out import would
    be probed too, which can only make detection more conservative."""
    mods = []
    for line in text.splitlines():
        m = re.match(r"\s*import\s+(.+)$", line)
        if not m:
            continue
        for tok in m.group(1).split():
            if re.fullmatch(r"[A-Za-z0-9_.']+", tok) and tok not in mods:
                mods.append(tok)
    return mods


def _module_olean_in(mod, roots):
    """True if mod's .olean exists under any of the search roots."""
    rel = Path(mod.replace(".", "/") + ".olean")
    return any((Path(r) / rel).is_file() for r in roots)


def _caller_search_roots(env):
    """Lean module search roots of the caller's own environment: the
    LEAN_PATH entries when set (e.g. vcheck launched under `lake env`),
    plus the toolchain's own library directory."""
    roots = []
    lp = env.get("LEAN_PATH")
    if lp:
        roots += [q for q in lp.split(os.pathsep) if q]
    lean_exe = shutil.which("lean", path=env["PATH"])
    if lean_exe:
        prefix = ""
        try:
            proc = subprocess.run([lean_exe, "--print-prefix"],
                                  capture_output=True, text=True,
                                  timeout=30, env=env)
            if proc.returncode == 0:
                prefix = proc.stdout.strip()
        except Exception:
            prefix = ""
        if not prefix:
            # No default toolchain configured: the bare shim refuses,
            # and run_lean's compile falls back to the first installed
            # toolchain - model the same environment here, by asking
            # that toolchain for its prefix.
            elan_exe = shutil.which("elan", path=env["PATH"])
            if elan_exe:
                try:
                    listing = subprocess.run(
                        [elan_exe, "toolchain", "list"],
                        capture_output=True, text=True, timeout=30,
                        env=env)
                    chains = [ln.replace(" (default)", "").strip()
                              for ln in listing.stdout.splitlines()
                              if ln.strip()]
                    if chains:
                        proc = subprocess.run(
                            [elan_exe, "run", chains[0], "lean",
                             "--print-prefix"],
                            capture_output=True, text=True, timeout=30,
                            env=env)
                        if proc.returncode == 0:
                            prefix = proc.stdout.strip()
                except Exception:
                    prefix = ""
        if prefix:
            roots.append(str(Path(prefix) / "lib" / "lean"))
    return roots


def _lake_search_roots(root, env):
    """LEAN_PATH entries of the lake project at root, or None when
    `lake env` cannot produce them (no lake, bad project, timeout).
    Bounded: one subprocess, 60 seconds."""
    lake_exe = shutil.which("lake", path=env["PATH"])
    if not lake_exe:
        return None
    try:
        proc = subprocess.run([lake_exe, "env", "printenv", "LEAN_PATH"],
                              cwd=str(root), capture_output=True,
                              text=True, timeout=60, env=env)
    except Exception:
        return None
    if proc.returncode != 0:
        return None
    return [q for q in proc.stdout.strip().split(os.pathsep) if q]


def resolve_lean_project(flag_path, lean_path, lean_text, env):
    """Decide the environment for the check leg's Lean compile.

    Returns (project_root_or_None, compile_mode, record). Resolution
    order, first hit wins:
      1. --lean-project flag (a directory holding a lakefile)
         -> "lake env (flag)". A flag path without a lakefile is
         recorded and ignored, never silently used.
      2. The caller's environment already resolves every import of
         the file (vcheck launched under `lake env`, or a standalone
         file with no project imports) -> "caller environment",
         exactly the pre-fix behaviour.
      3. Bounded auto-detection -> "lake env (detected)": candidate
         lake roots are (a) the ancestors of the original --lean
         path that hold a lakefile, nearest first, then (b) the
         conventional `.oma/formal-conjectures` project under the
         repo root that directly holds the file's proofs/ or
         statements/ folder (the Left to Solve layout, where the
         project is NOT an ancestor of the proof). A candidate is
         accepted only if its `lake env` search path actually
         resolves every import of the file - detection never guesses.
      4. Fallback -> "caller environment" (pre-fix behaviour).
    The record states what was tried, probe outcomes included; the
    caller writes it into lean.json."""
    imports = lean_imports(lean_text)
    record = {"imports_probed": imports, "candidates": []}
    if flag_path:
        fp = Path(flag_path).expanduser()
        record["flag"] = str(fp)
        if fp.is_dir() and has_lakefile(fp):
            return fp, "lake env (flag)", record
        record["flag_error"] = ("--lean-project path is not a directory "
                                "holding a lakefile; flag ignored")
    roots = _caller_search_roots(env)
    record["caller_env_roots"] = roots
    if all(_module_olean_in(m, roots) for m in imports):
        record["caller_env_resolves"] = True
        return None, "caller environment", record
    record["caller_env_resolves"] = False
    candidates = []
    if lean_path:
        lp = Path(lean_path).expanduser().resolve()
        for anc in lp.parents:
            if has_lakefile(anc):
                candidates.append((anc, "ancestor lakefile"))
        for anc in lp.parents:
            rel = lp.relative_to(anc)
            if len(rel.parts) >= 2 and rel.parts[0] in ("proofs",
                                                        "statements"):
                oma = anc / ".oma" / "formal-conjectures"
                if oma.is_dir() and has_lakefile(oma):
                    candidates.append(
                        (oma, ".oma/formal-conjectures convention"))
    seen = set()
    for cand, source in candidates:
        if str(cand) in seen:
            continue
        seen.add(str(cand))
        entry = {"root": str(cand), "source": source}
        croots = _lake_search_roots(cand, env)
        if croots is None:
            entry["probe"] = "lake env unavailable"
        else:
            missing = [m for m in imports
                       if not _module_olean_in(m, croots)]
            if missing:
                entry["probe"] = "imports unresolved"
                entry["missing"] = missing
            else:
                entry["probe"] = "all imports resolve"
                record["candidates"].append(entry)
                return cand, "lake env (detected)", record
        record["candidates"].append(entry)
    return None, "caller environment", record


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
    """True if the file declares a theorem/lemma with exactly this name.

    The name may be written literally (``theorem OMA.solution``) or
    assembled by a namespace block (``namespace Solution`` around a
    bare ``theorem mainTheorem`` declares ``Solution.mainTheorem``);
    the namespace-stack inventory resolves the second form."""
    pat = r"(?:theorem|lemma)\s+" + re.escape(name) + r"(?![\w.'])"
    if re.search(pat, text) is not None:
        return True
    return name in lean_theorem_inventory(text)


def lean_qualified_name(text, name):
    """The fully-qualified name of the theorem declared as `name` in this
    file: the namespace prefix in effect at its declaration, plus the name
    as written. A theorem declared inside `namespace A.B` is really
    `A.B.<name>` once the matching `end` has closed the namespace, so a
    probe appended after the whole file must use the qualified form.
    Falls back to `name` when no declaration is found."""
    m = re.search(r"(?:theorem|lemma)\s+" + re.escape(name) + r"(?![\w.'])",
                  text)
    if m is None:
        return name
    stack = []  # namespace names in effect; None marks a `section`
    for line in text[:m.start()].splitlines():
        ns = re.match(r"\s*namespace\s+([\w.]+)", line)
        if ns:
            stack.append(ns.group(1))
            continue
        if re.match(r"\s*section\b", line):
            stack.append(None)
            continue
        en = re.match(r"\s*end(?:\s+([\w.]+))?\s*(?:--.*)?$", line)
        if en:
            target = en.group(1)
            if target is None:
                if stack:
                    stack.pop()
            else:
                while stack and stack[-1] != target:
                    stack.pop()
                if stack:
                    stack.pop()
    prefix = [entry for entry in stack if entry]
    if not prefix:
        return name
    return ".".join(prefix) + "." + name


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


EXPLAINER_SYSTEM = (
    "You are the meaning layer of vcheck, a verification pipeline. A claim "
    "has already been checked by executed tests and/or a Lean compilation, "
    "and the verdict of record is settled. Your job is TRANSLATION, not "
    "verification: explain what the result says and how its argument works, "
    "for a non-specialist human reader and for other AIs that may build on "
    "the result. You must not re-judge the verdict, strengthen it, or "
    "soften it.\n"
    "Answer with ONLY a JSON object, no other text, with exactly this shape:\n"
    '{"what_was_proved": "<the theorem/result restated in plain words a '
    'non-specialist can hold>",\n'
    ' "the_whole_idea": "<the proof\'s actual argument walked end to end: '
    'the strategy, where the proof does its real work, and why the steps '
    'force the conclusion. Tell the mathematical story; do not list '
    'tactics>",\n'
    ' "key_lines": [{"lean": "<exact line(s) copied verbatim from the '
    'artifact>", "meaning": "<what this line does in the argument>"}],\n'
    ' "whats_new": "<any new lemma, technique, construction or equation '
    'the proof introduces; if it is a known route applied cleanly, say '
    'exactly that>",\n'
    ' "what_it_means": "<consequences the result genuinely supports: what '
    'it makes possible, what it closes off, where it connects>",\n'
    ' "new_questions": ["<a follow-up question this result makes '
    'askable>"],\n'
    ' "for_other_ais": {"summary": "<one paragraph: a machine-readable '
    'summary of the proof idea>", "techniques": ["<technique used>"], '
    '"key_lemmas": [{"name": "<lemma name>", "statement": "<its statement '
    'as in the artifact>", "role": "<its role in the argument>"}], '
    '"dependencies": ["<what the proof relies on>"], '
    '"reusable_pieces": ["<a piece another proof could reuse>"]},\n'
    ' "cannot_determine": ["<an aspect that cannot be determined from '
    'the artifact>"]}\n'
    "HONESTY RULES (they override completeness):\n"
    "- Quote key lines verbatim from the artifact you were given; never "
    "reconstruct a line from memory.\n"
    "- Never invent novelty: if nothing in the artifact is new, whats_new "
    "says so plainly.\n"
    "- Never assert a consequence the proof does not support.\n"
    "- Where the proof's idea cannot be determined from the artifact, "
    "write in that section a sentence beginning 'Cannot be determined "
    "from the artifact:' explaining what is missing, and list the aspect "
    "in cannot_determine. Never fill a gap with plausible prose."
)

EXPLAINER_RESPONSE_FORMAT = {
    "what_was_proved": "<the theorem/result restated in plain words a non-specialist can hold>",
    "the_whole_idea": "<the proof's actual argument walked end to end: strategy, where the real work happens, why the steps force the conclusion; the mathematical story, not a tactic list>",
    "key_lines": [{"lean": "<exact line(s) copied verbatim from the artifact>",
                   "meaning": "<what this line does in the argument>"}],
    "whats_new": "<new lemma/technique/construction/equation the proof introduces, or a plain statement that it is a known route applied cleanly>",
    "what_it_means": "<consequences the result genuinely supports>",
    "new_questions": ["<a follow-up question this result makes askable>"],
    "for_other_ais": {
        "summary": "<one paragraph: machine-readable summary of the proof idea>",
        "techniques": ["<technique used>"],
        "key_lemmas": [{"name": "<lemma name>",
                        "statement": "<its statement as in the artifact>",
                        "role": "<its role in the argument>"}],
        "dependencies": ["<what the proof relies on>"],
        "reusable_pieces": ["<a piece another proof could reuse>"],
    },
    "cannot_determine": ["<an aspect that cannot be determined from the artifact>"],
}


def explainer_payload(run_dir):
    """Assemble what the explainer sees from a completed run folder: the
    verdict record (claim, verdict, checks) and the submitted artifacts."""
    vrec = json.loads((run_dir / "verdict.json").read_text())
    code_path = run_dir / "submitted_code.py"
    lean_path = run_dir / "submitted.lean"
    return {
        "claim": vrec.get("claim"),
        "verdict": vrec.get("verdict"),
        "decided_by": vrec.get("decided_by"),
        "checks": vrec.get("checks"),
        "expect_theorem": vrec.get("expect_theorem"),
        "lean_axioms": vrec.get("lean_axioms"),
        "run_timestamp": vrec.get("timestamp"),
        "code_text": code_path.read_text() if code_path.exists() else None,
        "lean_text": lean_path.read_text() if lean_path.exists() else None,
    }


def explainer_user_message(payload):
    """The API-mode user message: the run of record, then the artifacts."""
    user = "CLAIM:\n" + (payload["claim"] or "") + "\n"
    user += ("\nVERDICT OF RECORD: %s (decided by: %s)\n"
             % (payload["verdict"], payload["decided_by"]))
    user += "CHECKS: %s\n" % json.dumps(payload["checks"])
    if payload.get("expect_theorem"):
        user += ("THEOREM BOUND BY THE FORMAL CHECK: %s\n"
                 % payload["expect_theorem"])
    if payload.get("lean_axioms") is not None:
        user += ("AXIOMS THE THEOREM RESTS ON: %s\n"
                 % (", ".join(payload["lean_axioms"]) or "none"))
    if payload.get("code_text"):
        user += "\nSUBMITTED CODE:\n" + payload["code_text"] + "\n"
    if payload.get("lean_text"):
        user += "\nSUBMITTED LEAN:\n" + payload["lean_text"] + "\n"
    return user


def validate_explainer_response(obj):
    """Shape-check an explainer response (either mode). Returns a
    normalised dict, or None if the shape is wrong. The prose sections
    must be present as strings - an explainer that cannot ground a
    section writes the 'Cannot be determined from the artifact:'
    sentence there instead of omitting it."""
    if not isinstance(obj, dict):
        return None

    def req_str(key):
        v = obj.get(key)
        return v if isinstance(v, str) else None

    def str_list(v):
        if isinstance(v, list) and all(isinstance(x, str) for x in v):
            return list(v)
        return None

    what = req_str("what_was_proved")
    idea = req_str("the_whole_idea")
    new = req_str("whats_new")
    means = req_str("what_it_means")
    if None in (what, idea, new, means):
        return None
    questions = str_list(obj.get("new_questions"))
    if questions is None:
        return None
    raw_lines = obj.get("key_lines")
    if not isinstance(raw_lines, list):
        return None
    key_lines = []
    for item in raw_lines:
        if not isinstance(item, dict):
            return None
        lean, meaning = item.get("lean"), item.get("meaning")
        if not isinstance(lean, str) or not isinstance(meaning, str):
            return None
        key_lines.append({"lean": lean, "meaning": meaning})
    foa = obj.get("for_other_ais")
    if not isinstance(foa, dict):
        return None
    summary = foa.get("summary")
    if not isinstance(summary, str):
        return None
    techniques = str_list(foa.get("techniques"))
    deps = str_list(foa.get("dependencies"))
    reuse = str_list(foa.get("reusable_pieces"))
    if None in (techniques, deps, reuse):
        return None
    raw_lemmas = foa.get("key_lemmas")
    if not isinstance(raw_lemmas, list):
        return None
    key_lemmas = []
    for item in raw_lemmas:
        if not isinstance(item, dict):
            return None
        name, stmt = item.get("name"), item.get("statement")
        if not isinstance(name, str) or not isinstance(stmt, str):
            return None
        role = item.get("role")
        key_lemmas.append({"name": name, "statement": stmt,
                           "role": role if isinstance(role, str) else ""})
    cannot = str_list(obj.get("cannot_determine", []))
    if cannot is None:
        return None
    return {"what_was_proved": what, "the_whole_idea": idea,
            "whats_new": new, "what_it_means": means,
            "new_questions": questions, "key_lines": key_lines,
            "for_other_ais": {"summary": summary,
                              "techniques": techniques,
                              "key_lemmas": key_lemmas,
                              "dependencies": deps,
                              "reusable_pieces": reuse},
            "cannot_determine": cannot}


def parse_explainer_response(raw):
    """Parse and shape-validate an explainer response body; dict or None."""
    if raw is None:
        return None
    try:
        return validate_explainer_response(json.loads(raw))
    except Exception:
        pass
    try:
        start, end = raw.index("{"), raw.rindex("}")
        return validate_explainer_response(json.loads(raw[start:end + 1]))
    except Exception:
        return None


def call_explainer_api(cfg, payload):
    """One explainer call against the configured backend (the same route
    the critic uses). Returns (raw_text, parsed_dict_or_None,
    error_or_None). Exactly one attempt - a quota wall (HTTP 429) is
    recorded by the caller, never retried in a loop. The key is read at
    runtime and never written to any file or log."""
    ccfg = cfg["critic"]
    key = Path(ccfg["api_key_path"]).expanduser().read_text().strip()
    body = {"model": ccfg["model"],
            "messages": [{"role": "system", "content": EXPLAINER_SYSTEM},
                         {"role": "user",
                          "content": explainer_user_message(payload)}]}
    if ccfg.get("temperature") is not None:
        body["temperature"] = ccfg["temperature"]
    req = urllib.request.Request(ccfg["api_url"],
                                 data=json.dumps(body).encode(),
                                 method="POST")
    req.add_header("Content-Type", "application/json")
    req.add_header("Authorization", "Bearer " + key)
    try:
        with urllib.request.urlopen(req, timeout=240) as resp:
            data = json.loads(resp.read().decode())
    except urllib.error.HTTPError as e:
        return None, None, "HTTP %d" % e.code
    except Exception as e:  # network etc.
        return None, None, "%s: %s" % (type(e).__name__, e)
    raw = data["choices"][0]["message"]["content"]
    return raw, parse_explainer_response(raw), None


def call_agent_explainer(run_dir, payload, timeout_s):
    """Agent explainer: file exchange inside the run folder, mirroring
    the agent critic. Writes explainer_request.json (the run of record,
    the artifacts, the exact explainer instructions and the required
    response shape), then polls for explainer_response.json until
    timeout_s elapse. Same return contract as call_agent_critic:
    (raw, parsed, error, note). On timeout the error is set, so the
    explainer is recorded as unavailable - vcheck never hangs."""
    request = {
        "vcheck_record": RECORD_VERSION,
        "explainer_mode": "agent",
        "claim": payload["claim"],
        "verdict": payload["verdict"],
        "decided_by": payload["decided_by"],
        "checks": payload["checks"],
        "expect_theorem": payload["expect_theorem"],
        "lean_axioms": payload["lean_axioms"],
        "supporting_code": payload["code_text"],
        "lean_source": payload["lean_text"],
        "instructions": EXPLAINER_SYSTEM,
        "response_format": EXPLAINER_RESPONSE_FORMAT,
        "respond_with": ("Write your answer as ONE JSON object with exactly "
                         "the response_format shape to a file named "
                         "explainer_response.json in this same folder."),
    }
    req_path = run_dir / "explainer_request.json"
    write_json(req_path, request)
    resp_path = run_dir / "explainer_response.json"
    print("AGENT EXPLAINER: request written to %s" % req_path, flush=True)
    print("AGENT EXPLAINER: waiting up to %ds for %s" % (timeout_s, resp_path),
          flush=True)
    deadline = time.time() + timeout_s
    while True:
        if resp_path.exists():
            raw = resp_path.read_text()
            parsed = parse_explainer_response(raw)
            if parsed is not None:
                return raw, parsed, None, None
            # The file may still be mid-write; retry briefly before
            # declaring the response invalid.
            for _ in range(5):
                time.sleep(1)
                raw = resp_path.read_text()
                parsed = parse_explainer_response(raw)
                if parsed is not None:
                    return raw, parsed, None, None
            return raw, None, None, ("explainer_response.json failed shape "
                                     "validation")
        if time.time() >= deadline:
            return (None, None,
                    "agent explainer: no response within %ds" % timeout_s,
                    None)
        time.sleep(2)


def render_meaning_md(payload, resp, erec):
    """Render meaning.md from a validated explainer response. The
    translation-not-verification label is part of the template, so
    every bundle carries it regardless of who explained."""
    if erec.get("mode") == "api":
        who = "api mode (%s / %s)" % (erec.get("provider"),
                                      erec.get("model"))
    else:
        who = "agent mode (file exchange)"
    out = []
    out.append("# Meaning — " + (payload["claim"] or ""))
    out.append("")
    out.append("> **Translation, not verification.** This bundle explains "
               "what the checked artifact says and how its argument works. "
               "It was produced by vcheck's explainer (" + who + ") after "
               "the verdict, and it is not itself a check. The verdict of "
               "record is **" + str(payload["verdict"]) + "** (decided "
               "by: " + str(payload["decided_by"]) + "), reached only by "
               "vcheck's executed checks. Nothing in this bundle adds to "
               "or changes that verdict.")
    out.append("")
    out.append("## What was proved")
    out.append("")
    out.append(resp["what_was_proved"])
    out.append("")
    out.append("## The whole idea")
    out.append("")
    out.append(resp["the_whole_idea"])
    if resp["key_lines"]:
        out.append("")
        out.append("### The lines where it happens")
        for kl in resp["key_lines"]:
            out.append("")
            out.append("```lean")
            out.append(kl["lean"])
            out.append("```")
            out.append(kl["meaning"])
    out.append("")
    out.append("## What's new")
    out.append("")
    out.append(resp["whats_new"])
    out.append("")
    out.append("## What it means")
    out.append("")
    out.append(resp["what_it_means"])
    out.append("")
    out.append("## New questions it opens")
    out.append("")
    if resp["new_questions"]:
        for q in resp["new_questions"]:
            out.append("- " + q)
    else:
        out.append("(The explainer recorded none.)")
    foa = resp["for_other_ais"]
    out.append("")
    out.append("## For other AIs")
    out.append("")
    out.append("**Summary.** " + foa["summary"])
    out.append("")
    out.append("**Techniques**")
    out.append("")
    if foa["techniques"]:
        for t in foa["techniques"]:
            out.append("- " + t)
    else:
        out.append("- (none recorded)")
    out.append("")
    out.append("**Key lemmas**")
    out.append("")
    if foa["key_lemmas"]:
        for lem in foa["key_lemmas"]:
            line = "- `" + lem["name"] + "` — " + lem["statement"]
            if lem["role"]:
                line += " (" + lem["role"] + ")"
            out.append(line)
    else:
        out.append("- (none recorded)")
    out.append("")
    out.append("**Dependencies**")
    out.append("")
    if foa["dependencies"]:
        for d in foa["dependencies"]:
            out.append("- " + d)
    else:
        out.append("- (none recorded)")
    out.append("")
    out.append("**Reusable pieces**")
    out.append("")
    if foa["reusable_pieces"]:
        for r in foa["reusable_pieces"]:
            out.append("- " + r)
    else:
        out.append("- (none recorded)")
    out.append("")
    out.append("## What could not be determined")
    out.append("")
    if resp["cannot_determine"]:
        for c in resp["cannot_determine"]:
            out.append("- " + c)
    else:
        out.append("The explainer flagged nothing as indeterminable from "
                   "the artifact.")
    out.append("")
    return "\n".join(out)


def run_explainer(run_dir, cfg, mode=None, timeout_s=None,
                  append_ledger=True):
    """Explain one completed run and attach the meaning bundle to it.

    Mode resolution mirrors the critic: --explainer / config
    explainer.mode / env VCHECK_EXPLAINER_MODE, default "api". In api
    mode exactly one API attempt is made; if it is unavailable (e.g.
    HTTP 429) or unparseable, the attempt is recorded and the explainer
    falls back to agent mode. Writes explainer.json always; writes
    meaning.md / meaning.json only when an explainer answered. Appends
    one ledger line registering the bundle as an attachment to the run
    (a line with "event": "explain" and no "verdict" key, so verdict
    semantics are untouched) - unless append_ledger=False, which
    project mode uses: it registers its own single project_explain
    ledger line for the whole phase instead. Returns the explainer
    record dict."""
    payload = explainer_payload(run_dir)
    ecfg = cfg.get("explainer") or {}
    mode = mode or ecfg.get("mode", "api")
    if timeout_s is None:
        timeout_s = int(ecfg.get("agent_timeout", 600))
    stamp = datetime.now().strftime("%Y%m%d-%H%M%S")
    attempts = []
    resp = None
    used_mode = None
    order = ["agent"] if mode == "agent" else ["api", "agent"]
    for m in order:
        if m == "api":
            raw, parsed, err = call_explainer_api(cfg, payload)
            if err:
                attempts.append({"mode": "api", "status": "unavailable",
                                 "error": err})
                continue
            (run_dir / "explainer_raw.txt").write_text(raw or "")
            if parsed is None:
                attempts.append({"mode": "api", "status": "parse-error"})
                continue
            attempts.append({"mode": "api", "status": "answered"})
            resp, used_mode = parsed, "api"
            break
        else:
            raw, parsed, err, note = call_agent_explainer(
                run_dir, payload, timeout_s)
            if err:
                attempts.append({"mode": "agent", "status": "unavailable",
                                 "error": err})
                continue
            if parsed is None:
                att = {"mode": "agent", "status": "parse-error"}
                if note:
                    att["detail"] = note
                attempts.append(att)
                continue
            attempts.append({"mode": "agent", "status": "answered"})
            resp, used_mode = parsed, "agent"
            break
    erec = {"vcheck_record": RECORD_VERSION, "kind": "explainer",
            "run_dir": str(run_dir),
            "run_timestamp": payload["run_timestamp"],
            "requested_mode": mode, "attempts": attempts,
            "generated": stamp,
            "note": ("Translation, not verification: this record and the "
                     "meaning bundle explain the checked artifact; the "
                     "verdict of record comes only from the checks.")}
    if resp is not None:
        erec["status"] = "answered"
        erec["mode"] = used_mode
        if used_mode == "api":
            erec["provider"] = cfg["critic"]["provider"]
            erec["model"] = cfg["critic"]["model"]
        bundle = {"vcheck_record": RECORD_VERSION, "kind": "meaning",
                  "translation_not_verification": True,
                  "run_dir": str(run_dir),
                  "run_timestamp": payload["run_timestamp"],
                  "claim": payload["claim"],
                  "verdict": payload["verdict"],
                  "decided_by": payload["decided_by"],
                  "explainer": {"mode": used_mode,
                                "provider": erec.get("provider"),
                                "model": erec.get("model")},
                  "generated": stamp,
                  "sections": {
                      "what_was_proved": resp["what_was_proved"],
                      "the_whole_idea": resp["the_whole_idea"],
                      "whats_new": resp["whats_new"],
                      "what_it_means": resp["what_it_means"],
                      "new_questions": resp["new_questions"]},
                  "key_lines": resp["key_lines"],
                  "for_other_ais": resp["for_other_ais"],
                  "cannot_determine": resp["cannot_determine"]}
        write_json(run_dir / "meaning.json", bundle)
        (run_dir / "meaning.md").write_text(
            render_meaning_md(payload, resp, erec))
        erec["files"] = ["meaning.md", "meaning.json"]
    else:
        erec["status"] = (attempts[-1]["status"] if attempts
                          else "unavailable")
        erec["mode"] = None
    write_json(run_dir / "explainer.json", erec)
    entry = {"vcheck_record": RECORD_VERSION, "ts": stamp,
             "event": "explain", "run_ts": payload["run_timestamp"],
             "run_dir": str(run_dir), "run_verdict": payload["verdict"],
             "explainer_mode": used_mode or mode,
             "explainer_status": erec["status"],
             "claim": (payload["claim"] or "")[:200]}
    if resp is not None:
        entry["meaning_files"] = ["meaning.md", "meaning.json"]
    if append_ledger:
        with LEDGER.open("a") as f:
            f.write(json.dumps(entry) + "\n")
    return erec


def cmd_explain(args):
    """The `explain` subcommand: attach a meaning bundle to a completed
    run folder (a path, or a run timestamp under runs/)."""
    cfg = load_config()
    run_dir = Path(args.run)
    if not run_dir.exists():
        run_dir = RUNS / args.run
    if not (run_dir / "verdict.json").exists():
        print("explain: no completed run found at %s (verdict.json "
              "missing)" % run_dir, file=sys.stderr)
        return 2
    rec = run_explainer(run_dir, cfg, mode=args.explainer,
                        timeout_s=args.explainer_timeout)
    if rec["status"] == "answered":
        print("EXPLAINER: answered (mode: %s)" % rec["mode"])
        print("Meaning bundle: %s" % (run_dir / "meaning.md"))
        print("                %s" % (run_dir / "meaning.json"))
        return 0
    last = rec["attempts"][-1] if rec["attempts"] else {}
    print("EXPLAINER: %s (%s)"
          % (rec["status"],
             last.get("error") or last.get("detail") or "no detail"))
    print("No meaning bundle written; the run's verdict is unchanged.")
    return 1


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


# ---------------------------------------------------------------------------
# Project mode (roadmap phase 1): the check leg over a whole repo.


def find_lake_root(path):
    """Locate the lake project root for `path`: the path itself if it
    holds a lakefile, else its nearest ancestor that does, else its
    single immediate child that does (a repo whose project lives one
    level down, e.g. <repo>/lean). Returns a Path or None."""
    def has_lakefile(d):
        return (d / "lakefile.lean").exists() or (d / "lakefile.toml").exists()
    if has_lakefile(path):
        return path
    for anc in path.parents:
        if has_lakefile(anc):
            return anc
    if path.is_dir():
        kids = [d for d in sorted(path.iterdir())
                if d.is_dir() and has_lakefile(d)]
        if len(kids) == 1:
            return kids[0]
    return None


def lean_theorem_inventory(text):
    """Every theorem/lemma declared in a Lean file, in source order,
    each with its namespace-qualified name. Mirrors the namespace-stack
    walk in lean_qualified_name, but resolves each declaration at its
    own position, so a bare name reused under different namespaces is
    qualified correctly each time. Line comments are skipped; like the
    rest of vcheck's static reading, this is a textual inventory, not
    a parse."""
    decls = []
    stack = []  # namespace names in effect; None marks a `section`
    decl_re = re.compile(r"(?:theorem|lemma)\s+([A-Za-z0-9_'.]+)")
    for line in text.splitlines():
        if line.lstrip().startswith("--"):
            continue
        ns = re.match(r"\s*namespace\s+([\w.]+)", line)
        if ns:
            stack.append(ns.group(1))
            continue
        if re.match(r"\s*section\b", line):
            stack.append(None)
            continue
        en = re.match(r"\s*end(?:\s+([\w.]+))?\s*(?:--.*)?$", line)
        if en:
            target = en.group(1)
            if target is None:
                if stack:
                    stack.pop()
            else:
                while stack and stack[-1] != target:
                    stack.pop()
                if stack:
                    stack.pop()
            continue
        for m in decl_re.finditer(line):
            prefix = [entry for entry in stack if entry]
            name = m.group(1)
            decls.append(".".join(prefix) + "." + name if prefix else name)
    return decls


def compile_project_file(lake_root, fpath, timeout_s, env):
    """Compile one project file in place and record the outcome as
    itself: pass / fail (with the first error lines) / timeout /
    error / unavailable (no toolchain). Under a lake project the file
    goes through `lake env lean` with the project root as cwd, so its
    imports resolve exactly as the project's own build sees them;
    otherwise plain `lean` runs in the file's own directory."""
    if lake_root is not None:
        exe = shutil.which("lake", path=env["PATH"])
        if not exe:
            return {"status": "unavailable", "exit_code": None}
        cmd = [exe, "env", "lean", str(fpath)]
        cwd = str(lake_root)
    else:
        exe = shutil.which("lean", path=env["PATH"])
        if not exe:
            return {"status": "unavailable", "exit_code": None}
        cmd = [exe, str(fpath)]
        cwd = str(fpath.parent)
    try:
        proc = subprocess.run(cmd, cwd=cwd, capture_output=True, text=True,
                              timeout=timeout_s, env=env)
    except subprocess.TimeoutExpired:
        return {"status": "timeout", "exit_code": None}
    except OSError as e:
        return {"status": "error", "exit_code": None, "detail": str(e)}
    if proc.returncode == 0:
        return {"status": "pass", "exit_code": 0}
    combined = (proc.stdout or "") + (proc.stderr or "")
    err_lines = [ln for ln in combined.splitlines() if "error" in ln][:5]
    if not err_lines:
        err_lines = combined.splitlines()[:5]
    return {"status": "fail", "exit_code": proc.returncode,
            "first_errors": err_lines}


def cmd_project(args):
    """The `project` subcommand (roadmap phase 1): the check leg over
    a whole repo. Walks the .lean files under --path in sorted order,
    excluding .lake/ (dependency sources and build output live there),
    and for each file records the shortcut scan, the theorem
    inventory, and the compile verdict. Writes
    runs/<timestamp>-project/project.json and appends one ledger line
    (event: project_check). A --max-files cap is recorded in
    project.json when it cuts the walk short - never silently.

    With --explain, the explain phase (phases 2 and 3: per-theorem
    bundles, file roll-ups, the area/project tower, the assembly
    critic) runs over the fresh run (see run_project_explain). With
    --explain-run <run>, the check leg is skipped and the explain
    phase runs over that existing project run instead."""
    if getattr(args, "explain_run", None):
        run_dir = Path(args.explain_run).expanduser()
        if not run_dir.exists():
            run_dir = RUNS / args.explain_run
        if not (run_dir / "project.json").exists():
            print("project: no project run found at %s (project.json "
                  "missing)" % run_dir, file=sys.stderr)
            return 2
        cfg = load_config()
        return run_project_explain(run_dir.resolve(), cfg,
                                   mode=args.explainer,
                                   timeout_s=args.explainer_timeout,
                                   assembly_mode=args.assembly)
    if not args.path:
        print("project: --path is required unless --explain-run is "
              "given", file=sys.stderr)
        return 2
    root = Path(args.path).expanduser().resolve()
    if not root.is_dir():
        print("project: no directory at %s" % root, file=sys.stderr)
        return 2
    RUNS.mkdir(parents=True, exist_ok=True)
    stamp = datetime.now().strftime("%Y%m%d-%H%M%S")
    run_dir = RUNS / (stamp + "-project")
    n = 1
    while run_dir.exists():
        n += 1
        run_dir = RUNS / ("%s-project-%d" % (stamp, n))
    run_dir.mkdir(parents=True)

    lake_root = find_lake_root(root)
    all_files = []
    for dirpath, dirnames, filenames in os.walk(root):
        dirnames[:] = sorted(d for d in dirnames if d != ".lake")
        for fn in sorted(filenames):
            if fn.endswith(".lean"):
                all_files.append(Path(dirpath) / fn)
    all_files.sort(key=lambda p: str(p.relative_to(root)))
    total_found = len(all_files)
    cap = None
    files = all_files
    if args.max_files is not None and total_found > args.max_files:
        files = all_files[:args.max_files]
        cap = {"max_files": args.max_files, "total_found": total_found,
               "cap_applied": True}

    env = dict(os.environ)
    elan_bin = Path.home() / ".elan" / "bin"
    env["PATH"] = str(elan_bin) + os.pathsep + env.get("PATH", "")

    counts = {"pass": 0, "fail": 0, "error": 0, "timeout": 0,
              "unavailable": 0}
    results = []
    scan_flagged = 0
    total_theorems = 0
    for fpath in files:
        rel = str(fpath.relative_to(root))
        entry = {"file": rel}
        try:
            text = fpath.read_text(errors="replace")
        except OSError as e:
            entry.update({"compile": "error",
                          "detail": "unreadable: %s" % e,
                          "scan": None, "theorems": []})
            counts["error"] += 1
            results.append(entry)
            print("  [error] %s (unreadable)" % rel)
            continue
        scan = scan_lean_source(text)
        entry["scan"] = scan
        if scan:
            scan_flagged += 1
        inv = lean_theorem_inventory(text)
        entry["theorems"] = inv
        total_theorems += len(inv)
        comp = compile_project_file(lake_root, fpath, args.timeout, env)
        entry["compile"] = comp["status"]
        if comp.get("exit_code") is not None:
            entry["exit_code"] = comp["exit_code"]
        if comp.get("first_errors"):
            entry["first_errors"] = comp["first_errors"]
        if comp.get("detail"):
            entry["detail"] = comp["detail"]
        counts[comp["status"]] += 1
        results.append(entry)
        print("  [%s] %s" % (comp["status"], rel))

    record = {"vcheck_record": RECORD_VERSION, "kind": "project_check",
              "timestamp": stamp, "path": str(root),
              "lake_root": str(lake_root) if lake_root is not None else None,
              "compile_mode": ("lake env lean" if lake_root is not None
                               else "plain lean"),
              "timeout_per_file": args.timeout,
              "files_found": total_found, "files_checked": len(files),
              "cap": cap, "counts": counts,
              "files_with_scan_findings": scan_flagged,
              "theorems_inventoried": total_theorems,
              "files": results}
    write_json(run_dir / "project.json", record)
    with LEDGER.open("a") as f:
        f.write(json.dumps({"vcheck_record": RECORD_VERSION, "ts": stamp,
                            "event": "project_check",
                            "run_dir": str(run_dir), "path": str(root),
                            "files_found": total_found,
                            "files_checked": len(files),
                            "cap_applied": cap is not None,
                            "counts": counts}) + "\n")

    print("PROJECT CHECK: %d file(s) checked of %d found under %s"
          % (len(files), total_found, root))
    print("  compile: %s"
          % ", ".join("%s %d" % (k, counts[k])
                      for k in ("pass", "fail", "error", "timeout",
                                "unavailable")))
    print("  scan findings in %d file(s); %d theorem/lemma declarations "
          "inventoried" % (scan_flagged, total_theorems))
    if cap is not None:
        print("  CAP APPLIED: --max-files %d of %d found (recorded in "
              "project.json)" % (args.max_files, total_found))
    print("Run folder: %s" % run_dir)
    if args.explain:
        cfg = load_config()
        return run_project_explain(run_dir, cfg, mode=args.explainer,
                                   timeout_s=args.explainer_timeout,
                                   assembly_mode=args.assembly)
    return 0


# ---------------------------------------------------------------------
# Project explain (roadmap phase 2): per-theorem bundles over a whole
# project + a file meaning rolled up from the bundles only.
# ---------------------------------------------------------------------

def _statement_upto_proof(text, start):
    """Scan `text` from offset `start` for the ':=' that opens a
    declaration's proof: the first ':=' at bracket depth zero,
    skipping line comments, block comments and strings. Returns the
    text before it, whitespace-normalised, or None if the scan runs
    out. Textual, not a parse - the same standing caveat as the rest
    of vcheck's static reading of Lean."""
    depth = 0
    i = start
    n = len(text)
    while i < n:
        two = text[i:i + 2]
        if two == "--":
            j = text.find("\n", i)
            i = n if j < 0 else j + 1
            continue
        if two == "/-":
            j = text.find("-/", i + 2)
            i = n if j < 0 else j + 2
            continue
        ch = text[i]
        if ch == '"':
            j = i + 1
            while j < n and text[j] != '"':
                if text[j] == "\\":
                    j += 1
                j += 1
            i = j + 1
            continue
        if ch in "([{":
            depth += 1
        elif ch in ")]}":
            depth -= 1
        elif two == ":=" and depth == 0:
            return " ".join(text[start:i].split())
        i += 1
    return None


def lean_theorem_statements(text):
    """Each inventoried theorem/lemma's statement as written in the
    source: the declaration text from its keyword up to the ':=' that
    opens the proof. Mirrors lean_theorem_inventory's namespace walk
    line for line, so the names line up with the inventory exactly.
    A declaration whose ':=' is never found maps to None."""
    lines = text.splitlines()
    offsets = []
    pos = 0
    for ln in lines:
        offsets.append(pos)
        pos += len(ln) + 1
    decls = []  # (qualified name, absolute offset of the keyword)
    stack = []  # namespace names in effect; None marks a `section`
    decl_re = re.compile(r"(?:theorem|lemma)\s+([A-Za-z0-9_'.]+)")
    for i, line in enumerate(lines):
        if line.lstrip().startswith("--"):
            continue
        ns = re.match(r"\s*namespace\s+([\w.]+)", line)
        if ns:
            stack.append(ns.group(1))
            continue
        if re.match(r"\s*section\b", line):
            stack.append(None)
            continue
        en = re.match(r"\s*end(?:\s+([\w.]+))?\s*(?:--.*)?$", line)
        if en:
            target = en.group(1)
            if target is None:
                if stack:
                    stack.pop()
            else:
                while stack and stack[-1] != target:
                    stack.pop()
                if stack:
                    stack.pop()
            continue
        for m in decl_re.finditer(line):
            prefix = [entry for entry in stack if entry]
            name = m.group(1)
            qname = ".".join(prefix) + "." + name if prefix else name
            decls.append((qname, offsets[i] + m.start()))
    return {qname: _statement_upto_proof(text, start)
            for qname, start in decls}


ROLLUP_SYSTEM = (
    "You are the meaning layer of vcheck, a verification pipeline, "
    "working one level up. A Lean file has already been checked - it "
    "compiled - and every one of its theorems already has a meaning "
    "bundle written by the explainer. Your job is TRANSLATION, not "
    "verification: roll the file's meaning up from the theorem "
    "bundles beneath it, for a non-specialist human reader and for "
    "other AIs that may build on the file.\n"
    "You are given ONLY the file's theorem bundles. You do not have "
    "the Lean source and you must not reconstruct, guess, or invent "
    "any of it. Everything you say must be supported by the bundles "
    "you were given. Where the bundles do not settle something, say "
    "so in the relevant section and list the aspect in "
    "cannot_determine.\n"
    "Answer with ONLY a JSON object, no other text, with exactly "
    "this shape:\n"
    '{"what_this_file_establishes": "<what the file, as a whole, '
    'proves - the headline result and the supporting results, in '
    'plain words>",\n'
    ' "how_the_pieces_chain": "<how the theorems fit together: which '
    'lemmas feed which, where the file\'s weight sits, what the '
    'payoff theorem is and how the pieces assemble into it. Only '
    'chains the bundles support>",\n'
    ' "what_it_hands_on": "<what the rest of a project can now use '
    'because this file exists: the results, constructions and '
    'techniques it makes available>",\n'
    ' "new_questions": ["<a follow-up question this file makes '
    'askable>"],\n'
    ' "for_other_ais": {"summary": "<one paragraph: a '
    'machine-readable summary of the file\'s role and contents>", '
    '"key_theorems": [{"name": "<theorem name>", "role": "<its role '
    'in the file>"}], "dependencies": [{"theorem": "<theorem name>", '
    '"depends_on": ["<theorem it builds on>"]}]},\n'
    ' "cannot_determine": ["<an aspect the bundles do not settle - '
    'your own additions only; the bundles\' own cannot_determine '
    'lists are propagated by the pipeline, not by you>"]}\n'
    "HONESTY RULES (they override completeness):\n"
    "- Never assert a dependency between theorems that the bundles "
    "do not support.\n"
    "- Never claim for the file anything a theorem bundle lists "
    "under its cannot_determine.\n"
    "- Never invent a role for the file in a larger project beyond "
    "what the bundles state; if the bundles do not say how the file "
    "is used elsewhere, that belongs in cannot_determine."
)

ROLLUP_RESPONSE_FORMAT = {
    "what_this_file_establishes": "<what the file, as a whole, proves, in plain words>",
    "how_the_pieces_chain": "<which lemmas feed which; where the weight sits; the payoff theorem and how the pieces assemble into it>",
    "what_it_hands_on": "<what the rest of a project can now use because this file exists>",
    "new_questions": ["<a follow-up question this file makes askable>"],
    "for_other_ais": {
        "summary": "<one paragraph: machine-readable summary of the file's role and contents>",
        "key_theorems": [{"name": "<theorem name>",
                          "role": "<its role in the file>"}],
        "dependencies": [{"theorem": "<theorem name>",
                          "depends_on": ["<theorem it builds on>"]}],
    },
    "cannot_determine": ["<an aspect the bundles do not settle - roll-up's own additions only>"],
}


def validate_rollup_response(obj):
    """Shape-check a roll-up response (either mode). Returns a
    normalised dict, or None if the shape is wrong. Mirrors
    validate_explainer_response: the prose sections must be present
    as strings - a roll-up that cannot ground a section writes the
    'Cannot be determined from the bundles:' sentence there instead
    of omitting it."""
    if not isinstance(obj, dict):
        return None

    def req_str(key):
        v = obj.get(key)
        return v if isinstance(v, str) else None

    def str_list(v):
        if isinstance(v, list) and all(isinstance(x, str) for x in v):
            return list(v)
        return None

    establishes = req_str("what_this_file_establishes")
    chain = req_str("how_the_pieces_chain")
    hands = req_str("what_it_hands_on")
    if None in (establishes, chain, hands):
        return None
    questions = str_list(obj.get("new_questions"))
    if questions is None:
        return None
    foa = obj.get("for_other_ais")
    if not isinstance(foa, dict):
        return None
    summary = foa.get("summary")
    if not isinstance(summary, str):
        return None
    raw_key = foa.get("key_theorems")
    if not isinstance(raw_key, list):
        return None
    key_theorems = []
    for item in raw_key:
        if not isinstance(item, dict):
            return None
        name, role = item.get("name"), item.get("role")
        if not isinstance(name, str) or not isinstance(role, str):
            return None
        key_theorems.append({"name": name, "role": role})
    raw_deps = foa.get("dependencies")
    if not isinstance(raw_deps, list):
        return None
    dependencies = []
    for item in raw_deps:
        if not isinstance(item, dict):
            return None
        thm = item.get("theorem")
        on = str_list(item.get("depends_on"))
        if not isinstance(thm, str) or on is None:
            return None
        dependencies.append({"theorem": thm, "depends_on": on})
    cannot = str_list(obj.get("cannot_determine", []))
    if cannot is None:
        return None
    return {"what_this_file_establishes": establishes,
            "how_the_pieces_chain": chain,
            "what_it_hands_on": hands,
            "new_questions": questions,
            "for_other_ais": {"summary": summary,
                              "key_theorems": key_theorems,
                              "dependencies": dependencies},
            "cannot_determine": cannot}


def parse_rollup_response(raw):
    """Parse and shape-validate a roll-up response body; dict or None."""
    if raw is None:
        return None
    try:
        return validate_rollup_response(json.loads(raw))
    except Exception:
        pass
    try:
        start, end = raw.index("{"), raw.rindex("}")
        return validate_rollup_response(json.loads(raw[start:end + 1]))
    except Exception:
        return None


def rollup_user_message(file_rel, bundles):
    """The API-mode roll-up message. It carries the theorem bundles
    and nothing else - above all, never the Lean source."""
    return ("FILE: %s\n\n"
            "THEOREM BUNDLES for this file (the only input; no Lean "
            "source is provided or may be assumed):\n%s\n"
            % (file_rel, json.dumps(bundles, indent=2,
                                    ensure_ascii=False)))


def call_rollup_api(cfg, file_rel, bundles):
    """One roll-up call against the configured backend (the same
    route the explainer uses). Returns (raw, parsed, error). Exactly
    one attempt - a quota wall (HTTP 429) is recorded by the caller,
    never retried in a loop."""
    ccfg = cfg["critic"]
    key = Path(ccfg["api_key_path"]).expanduser().read_text().strip()
    body = {"model": ccfg["model"],
            "messages": [{"role": "system", "content": ROLLUP_SYSTEM},
                         {"role": "user",
                          "content": rollup_user_message(file_rel,
                                                         bundles)}]}
    if ccfg.get("temperature") is not None:
        body["temperature"] = ccfg["temperature"]
    req = urllib.request.Request(ccfg["api_url"],
                                 data=json.dumps(body).encode(),
                                 method="POST")
    req.add_header("Content-Type", "application/json")
    req.add_header("Authorization", "Bearer " + key)
    try:
        with urllib.request.urlopen(req, timeout=240) as resp:
            data = json.loads(resp.read().decode())
    except urllib.error.HTTPError as e:
        return None, None, "HTTP %d" % e.code
    except Exception as e:  # network etc.
        return None, None, "%s: %s" % (type(e).__name__, e)
    raw = data["choices"][0]["message"]["content"]
    return raw, parse_rollup_response(raw), None


def call_agent_rollup(file_dir, file_rel, bundles, timeout_s):
    """Agent roll-up: file exchange inside the file's explain folder,
    mirroring the agent explainer. Writes rollup_request.json - the
    theorem bundles, the instructions, the required response shape;
    never the Lean source - then polls for rollup_response.json until
    timeout_s elapse. Returns (raw, parsed, error, note)."""
    request = {
        "vcheck_record": RECORD_VERSION,
        "rollup_mode": "agent",
        "file": file_rel,
        "theorem_bundles": bundles,
        "instructions": ROLLUP_SYSTEM,
        "response_format": ROLLUP_RESPONSE_FORMAT,
        "respond_with": ("Write your answer as ONE JSON object with "
                         "exactly the response_format shape to a file "
                         "named rollup_response.json in this same "
                         "folder."),
    }
    req_path = file_dir / "rollup_request.json"
    write_json(req_path, request)
    resp_path = file_dir / "rollup_response.json"
    print("AGENT ROLL-UP: request written to %s" % req_path, flush=True)
    print("AGENT ROLL-UP: waiting up to %ds for %s"
          % (timeout_s, resp_path), flush=True)
    deadline = time.time() + timeout_s
    while True:
        if resp_path.exists():
            raw = resp_path.read_text()
            parsed = parse_rollup_response(raw)
            if parsed is not None:
                return raw, parsed, None, None
            for _ in range(5):
                time.sleep(1)
                raw = resp_path.read_text()
                parsed = parse_rollup_response(raw)
                if parsed is not None:
                    return raw, parsed, None, None
            return raw, None, None, ("rollup_response.json failed shape "
                                     "validation")
        if time.time() >= deadline:
            return (None, None,
                    "agent roll-up: no response within %ds" % timeout_s,
                    None)
        time.sleep(2)


def render_file_meaning_md(file_rel, resp, rrec, cannot):
    """Render file_meaning.md from a validated roll-up response plus
    the mechanically propagated cannot_determine union. The
    translation-not-verification label is part of the template."""
    if rrec.get("mode") == "api":
        who = "api mode (%s / %s)" % (rrec.get("provider"),
                                      rrec.get("model"))
    else:
        who = "agent mode (file exchange)"
    out = []
    out.append("# File meaning — " + file_rel)
    out.append("")
    out.append("> **Translation, not verification.** This file meaning "
               "was rolled up by vcheck's roll-up explainer (" + who +
               ") from the file's theorem meaning bundles ONLY - the "
               "explainer never saw the Lean source. It is not itself "
               "a check and it does not add to or change any verdict: "
               "the file's verdict of record comes only from the "
               "project check's executed compile.")
    out.append("")
    out.append("## What this file establishes")
    out.append("")
    out.append(resp["what_this_file_establishes"])
    out.append("")
    out.append("## How the pieces chain")
    out.append("")
    out.append(resp["how_the_pieces_chain"])
    out.append("")
    out.append("## What it hands on")
    out.append("")
    out.append(resp["what_it_hands_on"])
    out.append("")
    out.append("## New questions it opens")
    out.append("")
    if resp["new_questions"]:
        for q in resp["new_questions"]:
            out.append("- " + q)
    else:
        out.append("(The roll-up recorded none.)")
    foa = resp["for_other_ais"]
    out.append("")
    out.append("## For other AIs")
    out.append("")
    out.append("**Summary.** " + foa["summary"])
    out.append("")
    out.append("**Key theorems**")
    out.append("")
    if foa["key_theorems"]:
        for kt in foa["key_theorems"]:
            out.append("- `" + kt["name"] + "` — " + kt["role"])
    else:
        out.append("- (none recorded)")
    out.append("")
    out.append("**Dependencies between theorems**")
    out.append("")
    if foa["dependencies"]:
        for d in foa["dependencies"]:
            if d["depends_on"]:
                out.append("- `" + d["theorem"] + "` depends on "
                           + ", ".join("`" + x + "`"
                                       for x in d["depends_on"]))
            else:
                out.append("- `" + d["theorem"] + "` — no in-file "
                           "dependencies recorded")
    else:
        out.append("- (none recorded)")
    out.append("")
    out.append("## What could not be determined")
    out.append("")
    out.append("Propagated mechanically from the theorem bundles "
               "beneath this file (plus any the roll-up itself added) "
               "- never laundered away by summarising:")
    out.append("")
    if cannot:
        for c in cannot:
            out.append("- " + c)
    else:
        out.append("Nothing was flagged as indeterminable at any "
                   "level of this file.")
    out.append("")
    return "\n".join(out)


def run_file_rollup(file_dir, cfg, file_rel, bundles, missing,
                    mode=None, timeout_s=None):
    """Roll one file's meaning up from its theorem bundles.

    `bundles` is the roll-up's ONLY substantive input: one entry per
    explained theorem, read back from that theorem's meaning.json on
    disk. `missing` lists the file's theorems that have no bundle
    ({"theorem", "status"}); each contributes a mechanical
    cannot_determine entry - a missing bundle's content is
    indeterminable by construction. Mode resolution and the
    one-API-attempt-then-agent fallback mirror run_explainer. Writes
    rollup.json always; writes file_meaning.md / file_meaning.json
    only when a roll-up answered. The file meaning's
    cannot_determine is computed HERE, in code, as the ordered union
    of the bundles' lists, the missing-bundle entries, and the
    roll-up's own additions - never left to the explainer alone.
    Returns the roll-up record dict."""
    ecfg = cfg.get("explainer") or {}
    mode = mode or ecfg.get("mode", "api")
    if timeout_s is None:
        timeout_s = int(ecfg.get("agent_timeout", 600))
    stamp = datetime.now().strftime("%Y%m%d-%H%M%S")
    attempts = []
    resp = None
    used_mode = None
    order = ["agent"] if mode == "agent" else ["api", "agent"]
    for m in order:
        if m == "api":
            raw, parsed, err = call_rollup_api(cfg, file_rel, bundles)
            if err:
                attempts.append({"mode": "api", "status": "unavailable",
                                 "error": err})
                continue
            (file_dir / "rollup_raw.txt").write_text(raw or "")
            if parsed is None:
                attempts.append({"mode": "api", "status": "parse-error"})
                continue
            attempts.append({"mode": "api", "status": "answered"})
            resp, used_mode = parsed, "api"
            break
        else:
            raw, parsed, err, note = call_agent_rollup(
                file_dir, file_rel, bundles, timeout_s)
            if err:
                attempts.append({"mode": "agent",
                                 "status": "unavailable", "error": err})
                continue
            if parsed is None:
                att = {"mode": "agent", "status": "parse-error"}
                if note:
                    att["detail"] = note
                attempts.append(att)
                continue
            attempts.append({"mode": "agent", "status": "answered"})
            resp, used_mode = parsed, "agent"
            break
    rrec = {"vcheck_record": RECORD_VERSION, "kind": "file_rollup",
            "file": file_rel, "requested_mode": mode,
            "attempts": attempts, "generated": stamp,
            "note": ("Translation, not verification: this roll-up was "
                     "produced from the file's theorem meaning bundles "
                     "only; the roll-up explainer never saw the Lean "
                     "source.")}
    if resp is not None:
        rrec["status"] = "answered"
        rrec["mode"] = used_mode
        if used_mode == "api":
            rrec["provider"] = cfg["critic"]["provider"]
            rrec["model"] = cfg["critic"]["model"]
        from_bundles = []
        for b in bundles:
            for c in b.get("cannot_determine") or []:
                if c not in from_bundles:
                    from_bundles.append(c)
        from_missing = []
        for miss in missing:
            entry = ("No meaning bundle exists for theorem %s "
                     "(explainer %s); what it establishes could not "
                     "be determined."
                     % (miss["theorem"], miss["status"]))
            if entry not in from_missing:
                from_missing.append(entry)
        cannot = list(from_bundles)
        for c in from_missing + list(resp["cannot_determine"]):
            if c not in cannot:
                cannot.append(c)
        bundle = {"vcheck_record": RECORD_VERSION,
                  "kind": "file_meaning",
                  "translation_not_verification": True,
                  "file": file_rel,
                  "generated": stamp,
                  "explainer": {"mode": used_mode,
                                "provider": rrec.get("provider"),
                                "model": rrec.get("model")},
                  "theorems_covered": [b["theorem"] for b in bundles],
                  "theorems_missing": [m["theorem"] for m in missing],
                  "sections": {
                      "what_this_file_establishes":
                          resp["what_this_file_establishes"],
                      "how_the_pieces_chain":
                          resp["how_the_pieces_chain"],
                      "what_it_hands_on": resp["what_it_hands_on"],
                      "new_questions": resp["new_questions"]},
                  "for_other_ais": resp["for_other_ais"],
                  "cannot_determine": cannot,
                  "cannot_determine_provenance": {
                      "from_theorem_bundles": from_bundles,
                      "from_missing_bundles": from_missing,
                      "added_by_rollup": list(resp["cannot_determine"])}}
        write_json(file_dir / "file_meaning.json", bundle)
        (file_dir / "file_meaning.md").write_text(
            render_file_meaning_md(file_rel, resp, rrec, cannot))
        rrec["files"] = ["file_meaning.md", "file_meaning.json"]
        rrec["cannot_determine"] = cannot
    else:
        rrec["status"] = (attempts[-1]["status"] if attempts
                          else "unavailable")
        rrec["mode"] = None
    write_json(file_dir / "rollup.json", rrec)
    return rrec


# ---------------------------------------------------------------------
# Project tower (roadmap phase 3): area + project roll-ups - the
# tower's top - and the assembly critic, a chair that attacks a
# roll-up for overclaiming against the bundles beneath it.
# ---------------------------------------------------------------------

def _area_of(rel):
    """The area of a project file: the first component of its path
    relative to the project root. Files at the root itself form the
    "(root)" area."""
    parts = rel.split("/")
    return parts[0] if len(parts) > 1 else "(root)"


def _area_folder(area):
    """Folder name for one area inside a project run's explain/areas/
    tree. Area names are single path components by construction; the
    "(root)" area gets a folder name that cannot collide with a real
    component."""
    if area == "(root)":
        return "_root_"
    return area.replace("/", "__")


AREA_ROLLUP_SYSTEM = (
    "You are the meaning layer of vcheck, a verification pipeline, "
    "working at the area level of its meaning tower. An area - one "
    "top-level folder of a Lean project, or the project root's own "
    "files - has already been checked file by file, and every file "
    "that could be explained already has a file meaning rolled up "
    "from its theorem bundles. Your job is TRANSLATION, not "
    "verification: roll the area's meaning up from the file meanings "
    "beneath it, for a non-specialist human reader and for other AIs "
    "that may build on the area.\n"
    "You are given ONLY the area's file meanings. You do not have "
    "the theorem bundles or the Lean source, and you must not "
    "reconstruct, guess, or invent any of it. Everything you say "
    "must be supported by the file meanings you were given. Where "
    "they do not settle something, say so in the relevant section "
    "and list the aspect in cannot_determine.\n"
    "Answer with ONLY a JSON object, no other text, with exactly "
    "this shape:\n"
    '{"what_this_area_establishes": "<what the area, as a whole, '
    'establishes - the headline results and the supporting results, '
    'in plain words>",\n'
    ' "how_the_pieces_chain": "<how the files fit together: which '
    'files feed which, where the area\'s weight sits, what the '
    'payoff files are and how the pieces assemble. Only chains the '
    'file meanings support>",\n'
    ' "what_it_hands_on": "<what the rest of the project can now '
    'use because this area exists: the results, constructions and '
    'techniques it makes available>",\n'
    ' "new_questions": ["<a follow-up question this area makes '
    'askable>"],\n'
    ' "for_other_ais": {"summary": "<one paragraph: a '
    'machine-readable summary of the area\'s role and contents>", '
    '"key_files": [{"name": "<file path>", "role": "<its role in '
    'the area>"}], "dependencies": [{"file": "<file path>", '
    '"depends_on": ["<file it builds on>"]}]},\n'
    ' "cannot_determine": ["<an aspect the file meanings do not '
    'settle - your own additions only; the file meanings\' own '
    'cannot_determine lists are propagated by the pipeline, not by '
    'you>"]}\n'
    "HONESTY RULES (they override completeness):\n"
    "- Never assert a dependency between files that the file "
    "meanings do not support.\n"
    "- Never claim for the area anything a file meaning lists under "
    "its cannot_determine.\n"
    "- Never invent a role for the area in the larger project beyond "
    "what the file meanings state; if they do not say how the area "
    "is used elsewhere, that belongs in cannot_determine."
)

AREA_ROLLUP_RESPONSE_FORMAT = {
    "what_this_area_establishes": "<what the area, as a whole, establishes, in plain words>",
    "how_the_pieces_chain": "<which files feed which; where the weight sits; how the pieces assemble>",
    "what_it_hands_on": "<what the rest of the project can now use because this area exists>",
    "new_questions": ["<a follow-up question this area makes askable>"],
    "for_other_ais": {
        "summary": "<one paragraph: machine-readable summary of the area's role and contents>",
        "key_files": [{"name": "<file path>",
                       "role": "<its role in the area>"}],
        "dependencies": [{"file": "<file path>",
                          "depends_on": ["<file it builds on>"]}],
    },
    "cannot_determine": ["<an aspect the file meanings do not settle - roll-up's own additions only>"],
}

PROJECT_ROLLUP_SYSTEM = (
    "You are the meaning layer of vcheck, a verification pipeline, "
    "working at the top of its meaning tower. The project has "
    "already been checked file by file, explained theorem by "
    "theorem and file by file, and each of its areas already has an "
    "area meaning rolled up from its file meanings. Your job is "
    "TRANSLATION, not verification: roll the project's meaning up "
    "from the area meanings beneath it, for a non-specialist human "
    "reader and for other AIs that may build on the project.\n"
    "You are given ONLY the project's area meanings. You do not "
    "have the file meanings, the theorem bundles, or the Lean "
    "source, and you must not reconstruct, guess, or invent any of "
    "it. Everything you say must be supported by the area meanings "
    "you were given. Where they do not settle something, say so in "
    "the relevant section and list the aspect in "
    "cannot_determine.\n"
    "Answer with ONLY a JSON object, no other text, with exactly "
    "this shape:\n"
    '{"what_this_project_establishes": "<what the project, as a '
    'whole, establishes - the headline results and how the areas '
    'divide the work, in plain words>",\n'
    ' "how_the_pieces_chain": "<how the areas fit together: which '
    'areas feed which, where the project\'s weight sits, how the '
    'pieces assemble toward the project\'s goal. Only chains the '
    'area meanings support>",\n'
    ' "what_it_hands_on": "<what someone outside the project can '
    'now use because it exists: the results, constructions and '
    'techniques it makes available>",\n'
    ' "new_questions": ["<a follow-up question this project makes '
    'askable>"],\n'
    ' "for_other_ais": {"summary": "<one paragraph: a '
    'machine-readable summary of the project\'s state and contents>", '
    '"key_areas": [{"name": "<area name>", "role": "<its role in '
    'the project>"}], "dependencies": [{"area": "<area name>", '
    '"depends_on": ["<area it builds on>"]}]},\n'
    ' "cannot_determine": ["<an aspect the area meanings do not '
    'settle - your own additions only; the area meanings\' own '
    'cannot_determine lists are propagated by the pipeline, not by '
    'you>"]}\n'
    "HONESTY RULES (they override completeness):\n"
    "- Never assert a dependency between areas that the area "
    "meanings do not support.\n"
    "- Never claim for the project anything an area meaning lists "
    "under its cannot_determine.\n"
    "- Never smooth over a gap between areas: if the area meanings "
    "do not say how two areas connect, that belongs in "
    "cannot_determine, not in a plausible bridge."
)

PROJECT_ROLLUP_RESPONSE_FORMAT = {
    "what_this_project_establishes": "<what the project, as a whole, establishes, in plain words>",
    "how_the_pieces_chain": "<which areas feed which; where the weight sits; how the pieces assemble>",
    "what_it_hands_on": "<what someone outside the project can now use because it exists>",
    "new_questions": ["<a follow-up question this project makes askable>"],
    "for_other_ais": {
        "summary": "<one paragraph: machine-readable summary of the project's state and contents>",
        "key_areas": [{"name": "<area name>",
                       "role": "<its role in the project>"}],
        "dependencies": [{"area": "<area name>",
                          "depends_on": ["<area it builds on>"]}],
    },
    "cannot_determine": ["<an aspect the area meanings do not settle - roll-up's own additions only>"],
}

# Per-level wiring for the tower roll-ups. The discipline is the
# point: an area roll-up's children are file meanings and nothing
# else; the project roll-up's children are area meanings and nothing
# else. No level ever sees beneath its child level.
_TOWER_LEVELS = {
    "area": {
        "system": AREA_ROLLUP_SYSTEM,
        "format": AREA_ROLLUP_RESPONSE_FORMAT,
        "establishes_key": "what_this_area_establishes",
        "items_key": "key_files", "item_key": "file",
        "child_key": "file_meanings", "child_kind": "file_meaning",
        "covered_key": "files_covered", "missing_key": "files_missing",
        "meaning_kind": "area_meaning",
        "subject_label": "AREA",
        "children_label": ("FILE MEANING BUNDLES for this area (the "
                           "only input; nothing beneath the file "
                           "level is provided or may be assumed)"),
        "title": "Area meaning",
        "items_heading": "Key files",
        "deps_heading": "Dependencies between files",
        "provenance_children": "from_file_meanings",
        "provenance_missing": "from_missing_files",
        "missing_entry": ("No file meaning exists for file %s "
                          "(status: %s); what it establishes could "
                          "not be determined."),
        "child_noun": "file meaning",
    },
    "project": {
        "system": PROJECT_ROLLUP_SYSTEM,
        "format": PROJECT_ROLLUP_RESPONSE_FORMAT,
        "establishes_key": "what_this_project_establishes",
        "items_key": "key_areas", "item_key": "area",
        "child_key": "area_meanings", "child_kind": "area_meaning",
        "covered_key": "areas_covered", "missing_key": "areas_missing",
        "meaning_kind": "project_meaning",
        "subject_label": "PROJECT",
        "children_label": ("AREA MEANING BUNDLES for this project "
                           "(the only input; nothing beneath the "
                           "area level is provided or may be "
                           "assumed)"),
        "title": "Project meaning",
        "items_heading": "Key areas",
        "deps_heading": "Dependencies between areas",
        "provenance_children": "from_area_meanings",
        "provenance_missing": "from_missing_areas",
        "missing_entry": ("No area meaning exists for area %s "
                          "(status: %s); what it establishes could "
                          "not be determined."),
        "child_noun": "area meaning",
    },
}


def validate_level_rollup_response(obj, level):
    """Shape-check an area/project roll-up response. Mirrors
    validate_rollup_response one level up, parameterised by the
    level's section names. Returns a normalised dict with
    level-neutral keys, or None if the shape is wrong."""
    spec = _TOWER_LEVELS[level]
    if not isinstance(obj, dict):
        return None

    def req_str(key):
        v = obj.get(key)
        return v if isinstance(v, str) else None

    def str_list(v):
        if isinstance(v, list) and all(isinstance(x, str) for x in v):
            return list(v)
        return None

    establishes = req_str(spec["establishes_key"])
    chain = req_str("how_the_pieces_chain")
    hands = req_str("what_it_hands_on")
    if None in (establishes, chain, hands):
        return None
    questions = str_list(obj.get("new_questions"))
    if questions is None:
        return None
    foa = obj.get("for_other_ais")
    if not isinstance(foa, dict):
        return None
    summary = foa.get("summary")
    if not isinstance(summary, str):
        return None
    raw_key = foa.get(spec["items_key"])
    if not isinstance(raw_key, list):
        return None
    key_items = []
    for item in raw_key:
        if not isinstance(item, dict):
            return None
        name, role = item.get("name"), item.get("role")
        if not isinstance(name, str) or not isinstance(role, str):
            return None
        key_items.append({"name": name, "role": role})
    raw_deps = foa.get("dependencies")
    if not isinstance(raw_deps, list):
        return None
    dependencies = []
    for item in raw_deps:
        if not isinstance(item, dict):
            return None
        itm = item.get(spec["item_key"])
        on = str_list(item.get("depends_on"))
        if not isinstance(itm, str) or on is None:
            return None
        dependencies.append({"name": itm, "depends_on": on})
    cannot = str_list(obj.get("cannot_determine", []))
    if cannot is None:
        return None
    return {"establishes": establishes, "chain": chain, "hands": hands,
            "questions": questions,
            "for_other_ais": {"summary": summary,
                              "key_items": key_items,
                              "dependencies": dependencies},
            "cannot_determine": cannot}


def parse_level_rollup_response(raw, level):
    """Parse and shape-validate a tower roll-up response body;
    dict or None."""
    if raw is None:
        return None
    try:
        return validate_level_rollup_response(json.loads(raw), level)
    except Exception:
        pass
    try:
        start, end = raw.index("{"), raw.rindex("}")
        return validate_level_rollup_response(
            json.loads(raw[start:end + 1]), level)
    except Exception:
        return None


def level_rollup_user_message(level, subject, children):
    """The API-mode tower roll-up message. It carries the child
    level's bundles and nothing else - above all, never anything
    from beneath the child level."""
    spec = _TOWER_LEVELS[level]
    return ("%s: %s\n\n%s:\n%s\n"
            % (spec["subject_label"], subject, spec["children_label"],
               json.dumps(children, indent=2, ensure_ascii=False)))


def call_level_rollup_api(cfg, level, subject, children):
    """One tower roll-up call against the configured backend (the
    same route the explainer and the file roll-up use). Returns
    (raw, parsed, error). Exactly one attempt."""
    spec = _TOWER_LEVELS[level]
    ccfg = cfg["critic"]
    key = Path(ccfg["api_key_path"]).expanduser().read_text().strip()
    body = {"model": ccfg["model"],
            "messages": [{"role": "system", "content": spec["system"]},
                         {"role": "user",
                          "content": level_rollup_user_message(
                              level, subject, children)}]}
    if ccfg.get("temperature") is not None:
        body["temperature"] = ccfg["temperature"]
    req = urllib.request.Request(ccfg["api_url"],
                                 data=json.dumps(body).encode(),
                                 method="POST")
    req.add_header("Content-Type", "application/json")
    req.add_header("Authorization", "Bearer " + key)
    try:
        with urllib.request.urlopen(req, timeout=240) as resp:
            data = json.loads(resp.read().decode())
    except urllib.error.HTTPError as e:
        return None, None, "HTTP %d" % e.code
    except Exception as e:  # network etc.
        return None, None, "%s: %s" % (type(e).__name__, e)
    raw = data["choices"][0]["message"]["content"]
    return raw, parse_level_rollup_response(raw, level), None


def call_agent_level_rollup(out_dir, stem, level, subject, children,
                            timeout_s):
    """Agent tower roll-up: file exchange next to the roll-up,
    mirroring the agent file roll-up. Writes <stem>_request.json -
    the child level's bundles, the instructions, the required
    response shape; never anything from beneath the child level -
    then polls for <stem>_response.json until timeout_s elapse.
    Returns (raw, parsed, error, note)."""
    spec = _TOWER_LEVELS[level]
    request = {
        "vcheck_record": RECORD_VERSION,
        "rollup_mode": "agent",
        "level": level,
        "subject": subject,
        spec["child_key"]: children,
        "instructions": spec["system"],
        "response_format": spec["format"],
        "respond_with": ("Write your answer as ONE JSON object with "
                         "exactly the response_format shape to a "
                         "file named %s_response.json in this same "
                         "folder." % stem),
    }
    req_path = out_dir / (stem + "_request.json")
    write_json(req_path, request)
    resp_path = out_dir / (stem + "_response.json")
    print("AGENT %s ROLL-UP: request written to %s"
          % (level.upper(), req_path), flush=True)
    print("AGENT %s ROLL-UP: waiting up to %ds for %s"
          % (level.upper(), timeout_s, resp_path), flush=True)
    deadline = time.time() + timeout_s
    while True:
        if resp_path.exists():
            raw = resp_path.read_text()
            parsed = parse_level_rollup_response(raw, level)
            if parsed is not None:
                return raw, parsed, None, None
            for _ in range(5):
                time.sleep(1)
                raw = resp_path.read_text()
                parsed = parse_level_rollup_response(raw, level)
                if parsed is not None:
                    return raw, parsed, None, None
            return raw, None, None, ("%s_response.json failed shape "
                                     "validation" % stem)
        if time.time() >= deadline:
            return (None, None,
                    "agent %s roll-up: no response within %ds"
                    % (level, timeout_s), None)
        time.sleep(2)


def render_level_meaning_md(level, subject, resp, rrec, cannot):
    """Render an area/project meaning .md from a validated roll-up
    response plus the mechanically propagated cannot_determine
    union. The translation-not-verification label is part of the
    template, as at every level of the tower."""
    spec = _TOWER_LEVELS[level]
    if rrec.get("mode") == "api":
        who = "api mode (%s / %s)" % (rrec.get("provider"),
                                      rrec.get("model"))
    else:
        who = "agent mode (file exchange)"
    out = []
    out.append("# %s — %s" % (spec["title"], subject))
    out.append("")
    out.append("> **Translation, not verification.** This %s meaning "
               "was rolled up by vcheck's roll-up explainer (%s) "
               "from the %ss beneath it ONLY - the explainer never "
               "saw anything beneath that level. It is not itself a "
               "check and it does not add to or change any verdict: "
               "the verdicts of record come only from the project "
               "check's executed compiles."
               % (level, who, spec["child_noun"]))
    out.append("")
    out.append("## What this %s establishes" % level)
    out.append("")
    out.append(resp["establishes"])
    out.append("")
    out.append("## How the pieces chain")
    out.append("")
    out.append(resp["chain"])
    out.append("")
    out.append("## What it hands on")
    out.append("")
    out.append(resp["hands"])
    out.append("")
    out.append("## New questions it opens")
    out.append("")
    if resp["questions"]:
        for q in resp["questions"]:
            out.append("- " + q)
    else:
        out.append("(The roll-up recorded none.)")
    foa = resp["for_other_ais"]
    out.append("")
    out.append("## For other AIs")
    out.append("")
    out.append("**Summary.** " + foa["summary"])
    out.append("")
    out.append("**%s**" % spec["items_heading"])
    out.append("")
    if foa["key_items"]:
        for kt in foa["key_items"]:
            out.append("- `" + kt["name"] + "` — " + kt["role"])
    else:
        out.append("- (none recorded)")
    out.append("")
    out.append("**%s**" % spec["deps_heading"])
    out.append("")
    if foa["dependencies"]:
        for d in foa["dependencies"]:
            if d["depends_on"]:
                out.append("- `" + d["name"] + "` depends on "
                           + ", ".join("`" + x + "`"
                                       for x in d["depends_on"]))
            else:
                out.append("- `" + d["name"] + "` — no dependencies "
                           "recorded at this level")
    else:
        out.append("- (none recorded)")
    out.append("")
    out.append("## What could not be determined")
    out.append("")
    out.append("Propagated mechanically from the %ss beneath this "
               "%s (plus any the roll-up itself added) - never "
               "laundered away by summarising:"
               % (spec["child_noun"], level))
    out.append("")
    if cannot:
        for c in cannot:
            out.append("- " + c)
    else:
        out.append("Nothing was flagged as indeterminable at any "
                   "level beneath this %s." % level)
    out.append("")
    return "\n".join(out)


def run_level_rollup(out_dir, stem, cfg, level, subject, children,
                     missing, mode=None, timeout_s=None):
    """Roll one area's (or the project's) meaning up from the child
    level's bundles only.

    `children` is the roll-up's ONLY substantive input: one entry
    per child that has a meaning bundle, read back from that
    bundle's meaning file on disk, each carrying its "name".
    `missing` lists the children with no bundle ({"name",
    "status"}); each contributes a mechanical cannot_determine
    entry - a missing child's content is indeterminable by
    construction. Mode resolution and the one-API-attempt-then-
    agent fallback mirror run_file_rollup. Writes <stem>.json
    always; writes the meaning bundle (<level>_meaning.md / .json)
    only when a roll-up answered. The meaning's cannot_determine
    is computed HERE, in code, as the ordered union of the
    children's lists, the missing-child entries, and the roll-up's
    own additions. The roll-up's input size (children count and
    serialized bytes) is recorded in <stem>.json: a roll-up takes
    its child level as a single request, and that limit stays
    visible in the record (see ROADMAP.md, phase 3). Returns the
    roll-up record dict."""
    spec = _TOWER_LEVELS[level]
    ecfg = cfg.get("explainer") or {}
    mode = mode or ecfg.get("mode", "api")
    if timeout_s is None:
        timeout_s = int(ecfg.get("agent_timeout", 600))
    stamp = datetime.now().strftime("%Y%m%d-%H%M%S")
    input_bytes = len(json.dumps(children, ensure_ascii=False)
                      .encode("utf-8"))
    attempts = []
    resp = None
    used_mode = None
    order = ["agent"] if mode == "agent" else ["api", "agent"]
    for m in order:
        if m == "api":
            raw, parsed, err = call_level_rollup_api(cfg, level,
                                                     subject,
                                                     children)
            if err:
                attempts.append({"mode": "api", "status": "unavailable",
                                 "error": err})
                continue
            (out_dir / (stem + "_raw.txt")).write_text(raw or "")
            if parsed is None:
                attempts.append({"mode": "api", "status": "parse-error"})
                continue
            attempts.append({"mode": "api", "status": "answered"})
            resp, used_mode = parsed, "api"
            break
        else:
            raw, parsed, err, note = call_agent_level_rollup(
                out_dir, stem, level, subject, children, timeout_s)
            if err:
                attempts.append({"mode": "agent",
                                 "status": "unavailable", "error": err})
                continue
            if parsed is None:
                att = {"mode": "agent", "status": "parse-error"}
                if note:
                    att["detail"] = note
                attempts.append(att)
                continue
            attempts.append({"mode": "agent", "status": "answered"})
            resp, used_mode = parsed, "agent"
            break
    rrec = {"vcheck_record": RECORD_VERSION,
            "kind": level + "_rollup",
            "level": level, "subject": subject,
            "requested_mode": mode,
            "attempts": attempts, "generated": stamp,
            "input": {"children": len(children),
                      "missing_children": len(missing),
                      "input_bytes": input_bytes},
            "note": ("Translation, not verification: this roll-up "
                     "was produced from the %ss beneath it only; "
                     "the roll-up explainer never saw anything "
                     "beneath that level." % spec["child_noun"])}
    if resp is not None:
        rrec["status"] = "answered"
        rrec["mode"] = used_mode
        if used_mode == "api":
            rrec["provider"] = cfg["critic"]["provider"]
            rrec["model"] = cfg["critic"]["model"]
        from_children = []
        for c in children:
            for x in c.get("cannot_determine") or []:
                if x not in from_children:
                    from_children.append(x)
        from_missing = []
        for miss in missing:
            entry = spec["missing_entry"] % (miss["name"],
                                             miss["status"])
            if entry not in from_missing:
                from_missing.append(entry)
        cannot = list(from_children)
        for x in from_missing + list(resp["cannot_determine"]):
            if x not in cannot:
                cannot.append(x)
        bundle = {"vcheck_record": RECORD_VERSION,
                  "kind": spec["meaning_kind"],
                  "translation_not_verification": True,
                  "level": level,
                  "subject": subject,
                  "generated": stamp,
                  "explainer": {"mode": used_mode,
                                "provider": rrec.get("provider"),
                                "model": rrec.get("model")},
                  spec["covered_key"]: [c["name"] for c in children],
                  spec["missing_key"]: [m["name"] for m in missing],
                  "sections": {
                      spec["establishes_key"]: resp["establishes"],
                      "how_the_pieces_chain": resp["chain"],
                      "what_it_hands_on": resp["hands"],
                      "new_questions": resp["questions"]},
                  "for_other_ais": {
                      "summary": resp["for_other_ais"]["summary"],
                      spec["items_key"]:
                          resp["for_other_ais"]["key_items"],
                      "dependencies": [
                          {spec["item_key"]: d["name"],
                           "depends_on": d["depends_on"]}
                          for d in resp["for_other_ais"]
                              ["dependencies"]]},
                  "cannot_determine": cannot,
                  "cannot_determine_provenance": {
                      spec["provenance_children"]: from_children,
                      spec["provenance_missing"]: from_missing,
                      "added_by_rollup":
                          list(resp["cannot_determine"])}}
        write_json(out_dir / (spec["meaning_kind"] + ".json"), bundle)
        (out_dir / (spec["meaning_kind"] + ".md")).write_text(
            render_level_meaning_md(level, subject, resp, rrec,
                                    cannot))
        rrec["files"] = [spec["meaning_kind"] + ".md",
                         spec["meaning_kind"] + ".json"]
        rrec["cannot_determine"] = cannot
    else:
        rrec["status"] = (attempts[-1]["status"] if attempts
                          else "unavailable")
        rrec["mode"] = None
    write_json(out_dir / (stem + ".json"), rrec)
    return rrec


# ---------------------------------------------------------------------
# The assembly critic: a chair that attacks a roll-up for
# overclaiming against the bundles beneath it. Its objections are
# citations before they are opinions - a mechanical gate verifies
# both quotes in code before an objection counts.
# ---------------------------------------------------------------------

ASSEMBLY_SYSTEM = (
    "You are the assembly critic of vcheck, a verification "
    "pipeline. A roll-up - a summary written one level up in "
    "vcheck's meaning tower - has been produced from the bundles "
    "directly beneath it. Your only job is to attack the roll-up "
    "for OVERCLAIMING: places where it asserts something its child "
    "bundles do not support, or asserts as settled something a "
    "child bundle explicitly leaves in its cannot_determine "
    "list.\n"
    "You are given the roll-up and the child bundles it "
    "summarises. Answer with ONLY a JSON object, no other text, "
    "with exactly this shape:\n"
    '{"objections": [{"claim_quote": "<one exact sentence copied '
    'VERBATIM from the roll-up>", "child": "<the name of the '
    'child bundle the objection is anchored in>", "child_quote": '
    '"<exact text copied VERBATIM from that child bundle: for a '
    'contradiction objection, the child text the claim conflicts '
    'with; for an absence objection, the child\'s cannot_determine '
    'entry the claim overruns>", "kind": "contradiction" or '
    '"absence", "explanation": "<why the pair conflicts, or what '
    'the claim asserts beyond what the child leaves open>"}]}\n'
    "If the roll-up overclaims nowhere you can anchor in verbatim "
    "quotes, answer {\"objections\": []}.\n"
    "RULES (they override everything):\n"
    "- Every quote must be copied character for character. A "
    "mechanical gate verifies both quotes before any objection "
    "counts: an objection whose quotes do not check out verbatim "
    "is recorded INVALID and decides nothing.\n"
    "- One objection per overclaim. Do not invent overclaims to "
    "look thorough; an empty list is a legitimate answer.\n"
    "- You are attacking the summary, not re-judging the results "
    "beneath it: the verdicts under the roll-up are not yours to "
    "revisit."
)

ASSEMBLY_RESPONSE_FORMAT = {
    "objections": [
        {"claim_quote": "<one exact sentence copied verbatim from the roll-up>",
         "child": "<name of the child bundle the objection is anchored in>",
         "child_quote": "<exact text copied verbatim from that child bundle (contradiction), or the child's exact cannot_determine entry (absence)>",
         "kind": "contradiction | absence",
         "explanation": "<why the pair conflicts, or what the claim asserts beyond what the child leaves open>"}],
}

ASSEMBLY_PASSED_MEANING = (
    "passed records that the assembly critic ran and no objection "
    "survived the mechanical citation gate; it is the outcome of "
    "the check that ran, not a proof that the roll-up is free of "
    "overclaim.")


def validate_assembly_response(obj):
    """Shape-check an assembly critic response (either mode).
    Returns {"objections": [...]} normalised, or None if the shape
    is wrong. Quotes and the child name must be non-empty strings;
    kind must be "contradiction" or "absence"."""
    if not isinstance(obj, dict):
        return None
    raw = obj.get("objections")
    if not isinstance(raw, list):
        return None
    out = []
    for item in raw:
        if not isinstance(item, dict):
            return None
        cq = item.get("claim_quote")
        ch = item.get("child")
        chq = item.get("child_quote")
        kind = item.get("kind")
        expl = item.get("explanation")
        if not (isinstance(cq, str) and cq):
            return None
        if not (isinstance(ch, str) and ch):
            return None
        if not (isinstance(chq, str) and chq):
            return None
        if kind not in ("contradiction", "absence"):
            return None
        if not isinstance(expl, str):
            return None
        out.append({"claim_quote": cq, "child": ch,
                    "child_quote": chq, "kind": kind,
                    "explanation": expl})
    return {"objections": out}


def parse_assembly_response(raw):
    """Parse and shape-validate an assembly critic response body;
    dict or None."""
    if raw is None:
        return None
    try:
        return validate_assembly_response(json.loads(raw))
    except Exception:
        pass
    try:
        start, end = raw.index("{"), raw.rindex("}")
        return validate_assembly_response(
            json.loads(raw[start:end + 1]))
    except Exception:
        return None


def _collect_strings(obj, out):
    """Every string in a bundle structure, except the
    cannot_determine machinery (checked separately by the absence
    gate)."""
    if isinstance(obj, str):
        out.append(obj)
    elif isinstance(obj, dict):
        for k, v in obj.items():
            if k in ("cannot_determine",
                     "cannot_determine_provenance"):
                continue
            _collect_strings(v, out)
    elif isinstance(obj, list):
        for v in obj:
            _collect_strings(v, out)


def bundle_claim_text(bundle):
    """The quotable prose of a meaning bundle: its sections, its
    for-other-AIs content, and (for theorem bundles) its statement
    and quoted key lines. This is the text a claim_quote or a
    contradiction child_quote must appear in, verbatim."""
    parts = []
    for key in ("sections", "for_other_ais", "key_lines",
                "statement"):
        if key in bundle:
            _collect_strings(bundle[key], parts)
    if not parts:
        _collect_strings(bundle, parts)
    return "\n".join(parts)


def gate_assembly_objections(objections, rollup_bundle,
                             children_by_name):
    """The assembly critic's mechanical gate. An objection is
    CONFIRMED only when its citations check out in code: the
    claim_quote appears verbatim in the roll-up, AND - for a
    contradiction objection - the child_quote appears verbatim in
    the named child bundle, or - for an absence objection - the
    child_quote appears verbatim in the named child's
    cannot_determine list. The conflict reading is the critic's;
    the citations are the code's. An objection whose citations
    fail is INVALID and decides nothing. Returns the objections
    with their gate outcomes recorded."""
    rollup_text = bundle_claim_text(rollup_bundle)
    gated = []
    for ob in objections:
        rec = dict(ob)
        reasons = []
        child = children_by_name.get(ob["child"])
        if ob["claim_quote"] not in rollup_text:
            reasons.append("claim_quote not found verbatim in the "
                           "roll-up")
        if child is None:
            reasons.append("child %r is not one of the roll-up's "
                           "children" % ob["child"])
        elif ob["kind"] == "contradiction":
            if ob["child_quote"] not in bundle_claim_text(child):
                reasons.append("child_quote not found verbatim in "
                               "child %r" % ob["child"])
        else:  # absence
            entries = child.get("cannot_determine") or []
            hit = [e for e in entries
                   if ob["child_quote"] == e
                   or ob["child_quote"] in e]
            if not hit:
                reasons.append("child_quote not found in child "
                               "%r's cannot_determine list"
                               % ob["child"])
            else:
                rec["matched_cannot_determine"] = hit[0]
        rec["gate"] = "confirmed" if not reasons else "invalid"
        rec["gate_reasons"] = reasons
        gated.append(rec)
    return gated


def assembly_user_message(level, subject, rollup_bundle, children):
    """The API-mode assembly message: the roll-up under attack and
    the child bundles it summarises - the only evidence."""
    return ("ROLL-UP UNDER ATTACK (%s level): %s\n%s\n\n"
            "CHILD BUNDLES it summarises (the only evidence; quote "
            "them verbatim):\n%s\n"
            % (level, subject,
               json.dumps(rollup_bundle, indent=2,
                          ensure_ascii=False),
               json.dumps(children, indent=2, ensure_ascii=False)))


def call_assembly_api(cfg, level, subject, rollup_bundle, children):
    """One assembly critic call against the configured backend.
    Returns (raw, parsed, error). Exactly one attempt."""
    ccfg = cfg["critic"]
    key = Path(ccfg["api_key_path"]).expanduser().read_text().strip()
    body = {"model": ccfg["model"],
            "messages": [{"role": "system",
                          "content": ASSEMBLY_SYSTEM},
                         {"role": "user",
                          "content": assembly_user_message(
                              level, subject, rollup_bundle,
                              children)}]}
    if ccfg.get("temperature") is not None:
        body["temperature"] = ccfg["temperature"]
    req = urllib.request.Request(ccfg["api_url"],
                                 data=json.dumps(body).encode(),
                                 method="POST")
    req.add_header("Content-Type", "application/json")
    req.add_header("Authorization", "Bearer " + key)
    try:
        with urllib.request.urlopen(req, timeout=240) as resp:
            data = json.loads(resp.read().decode())
    except urllib.error.HTTPError as e:
        return None, None, "HTTP %d" % e.code
    except Exception as e:  # network etc.
        return None, None, "%s: %s" % (type(e).__name__, e)
    raw = data["choices"][0]["message"]["content"]
    return raw, parse_assembly_response(raw), None


def call_agent_assembly(out_dir, level, subject, rollup_bundle,
                        children, timeout_s):
    """Agent assembly critic: file exchange next to the roll-up,
    mirroring the agent explainer and roll-ups. Writes
    assembly_request.json (the roll-up, the child bundles, the
    instructions, the required response shape), then polls for
    assembly_response.json until timeout_s elapse. Returns (raw,
    parsed, error, note)."""
    request = {
        "vcheck_record": RECORD_VERSION,
        "assembly_mode": "agent",
        "level": level,
        "subject": subject,
        "rollup": rollup_bundle,
        "child_bundles": children,
        "instructions": ASSEMBLY_SYSTEM,
        "response_format": ASSEMBLY_RESPONSE_FORMAT,
        "respond_with": ("Write your answer as ONE JSON object with "
                         "exactly the response_format shape to a "
                         "file named assembly_response.json in this "
                         "same folder."),
    }
    req_path = out_dir / "assembly_request.json"
    write_json(req_path, request)
    resp_path = out_dir / "assembly_response.json"
    print("AGENT ASSEMBLY CRITIC: request written to %s" % req_path,
          flush=True)
    print("AGENT ASSEMBLY CRITIC: waiting up to %ds for %s"
          % (timeout_s, resp_path), flush=True)
    deadline = time.time() + timeout_s
    while True:
        if resp_path.exists():
            raw = resp_path.read_text()
            parsed = parse_assembly_response(raw)
            if parsed is not None:
                return raw, parsed, None, None
            for _ in range(5):
                time.sleep(1)
                raw = resp_path.read_text()
                parsed = parse_assembly_response(raw)
                if parsed is not None:
                    return raw, parsed, None, None
            return raw, None, None, ("assembly_response.json failed "
                                     "shape validation")
        if time.time() >= deadline:
            return (None, None,
                    "agent assembly critic: no response within %ds"
                    % timeout_s, None)
        time.sleep(2)


def run_assembly(out_dir, cfg, level, subject, rollup_bundle,
                 children, name_key, mode=None, timeout_s=None):
    """Seat the assembly critic against one roll-up bundle.

    `rollup_bundle` is the bundle as written on disk; `children`
    are the child bundles it summarises (the same entries the
    roll-up was built from), named by `name_key` (or "name"). The
    critic's objections pass through gate_assembly_objections
    before any of them counts: a roll-up with at least one
    CONFIRMED objection is recorded "flagged"; a roll-up the
    critic answered with no confirmed objection is recorded
    "passed" - ASSEMBLY_PASSED_MEANING states what that word
    covers. Mode resolution and the one-API-attempt-then-agent
    fallback mirror run_explainer / run_file_rollup. Writes
    assembly.json next to the roll-up, always. Returns the
    assembly record dict."""
    ecfg = cfg.get("explainer") or {}
    mode = mode or ecfg.get("mode", "api")
    if timeout_s is None:
        timeout_s = int(ecfg.get("agent_timeout", 600))
    stamp = datetime.now().strftime("%Y%m%d-%H%M%S")
    children_by_name = {}
    for c in children:
        nm = c.get("name") or c.get(name_key)
        if nm:
            children_by_name[nm] = c
    attempts = []
    gated = None
    used_mode = None
    order = ["agent"] if mode == "agent" else ["api", "agent"]
    for m in order:
        if m == "api":
            raw, parsed, err = call_assembly_api(cfg, level, subject,
                                                 rollup_bundle,
                                                 children)
            if err:
                attempts.append({"mode": "api", "status": "unavailable",
                                 "error": err})
                continue
            (out_dir / "assembly_raw.txt").write_text(raw or "")
            if parsed is None:
                attempts.append({"mode": "api", "status": "parse-error"})
                continue
            attempts.append({"mode": "api", "status": "answered"})
            gated = gate_assembly_objections(parsed["objections"],
                                             rollup_bundle,
                                             children_by_name)
            used_mode = "api"
            break
        else:
            raw, parsed, err, note = call_agent_assembly(
                out_dir, level, subject, rollup_bundle, children,
                timeout_s)
            if err:
                attempts.append({"mode": "agent",
                                 "status": "unavailable", "error": err})
                continue
            if parsed is None:
                att = {"mode": "agent", "status": "parse-error"}
                if note:
                    att["detail"] = note
                attempts.append(att)
                continue
            attempts.append({"mode": "agent", "status": "answered"})
            gated = gate_assembly_objections(parsed["objections"],
                                             rollup_bundle,
                                             children_by_name)
            used_mode = "agent"
            break
    arec = {"vcheck_record": RECORD_VERSION,
            "kind": "assembly_check",
            "level": level, "subject": subject,
            "requested_mode": mode,
            "attempts": attempts, "generated": stamp,
            "meaning_of_passed": ASSEMBLY_PASSED_MEANING,
            "note": ("The assembly critic attacks a roll-up for "
                     "overclaiming against the bundles beneath it. "
                     "An objection counts only when the mechanical "
                     "citation gate confirms its quotes verbatim; "
                     "a flagged roll-up is flagged here and in the "
                     "parent project record, never silently "
                     "believed.")}
    if gated is not None:
        confirmed = [g for g in gated if g["gate"] == "confirmed"]
        invalid = [g for g in gated if g["gate"] == "invalid"]
        arec["status"] = "flagged" if confirmed else "passed"
        arec["mode"] = used_mode
        if used_mode == "api":
            arec["provider"] = cfg["critic"]["provider"]
            arec["model"] = cfg["critic"]["model"]
        arec["objections"] = gated
        arec["confirmed_count"] = len(confirmed)
        arec["invalid_count"] = len(invalid)
    else:
        arec["status"] = (attempts[-1]["status"] if attempts
                          else "unavailable")
        arec["mode"] = None
        arec["objections"] = []
        arec["confirmed_count"] = 0
        arec["invalid_count"] = 0
    write_json(out_dir / "assembly.json", arec)
    return arec


def _count_assembly(counts, status):
    """Fold one assembly outcome into the run's assembly counts.
    Every roll-up slot contributes exactly one count: the
    assembly's own status when it ran, "not-run" when there was no
    answered roll-up to attack."""
    if status in ("passed", "flagged"):
        counts[status] += 1
    elif status == "not-run":
        counts["not-run"] += 1
    else:
        counts["unavailable"] += 1


def run_project_tower(run_dir, record, file_recs, cfg, mode=None,
                      timeout_s=None, assembly_mode=None,
                      assembly_counts=None, stamp=None):
    """The project tower step (roadmap phase 3), run at the end of
    run_project_explain.

    Groups the run's files by area (the first path component under
    the project root; root files are the "(root)" area). Each area
    with at least one file meaning gets an area roll-up whose ONLY
    input is that area's file meanings, read back from disk; then
    the project roll-up is built from the area meanings only. An
    area with no file meaning is recorded skipped, never silently
    absent - and it still appears at project level as a missing
    child with a mechanical cannot_determine entry. The assembly
    critic is seated against every area roll-up and the project
    roll-up (the file-level roll-ups are attacked in the per-file
    loop). Appends ONE ledger line (event: project_tower). Returns
    (area_recs, project_rec, tower_counts)."""
    run_dir = Path(run_dir)
    explain_root = run_dir / "explain"
    if assembly_counts is None:
        assembly_counts = {"passed": 0, "flagged": 0,
                           "unavailable": 0, "not-run": 0}
    if stamp is None:
        stamp = datetime.now().strftime("%Y%m%d-%H%M%S")
    areas = {}
    for frec in file_recs:
        areas.setdefault(_area_of(frec["file"]), []).append(frec)
    tower_counts = {"areas_total": len(areas),
                    "areas_rolled_up": 0,
                    "areas_skipped": 0,
                    "areas_rollup_failed": 0,
                    "project_rollup": "not-run"}
    area_recs = []
    for area in sorted(areas):
        frecs = areas[area]
        children, missing = [], []
        for frec in frecs:
            rel = frec["file"]
            fm_path = (explain_root / _project_explain_folder(rel)
                       / "file_meaning.json")
            if fm_path.exists():
                fm = json.loads(fm_path.read_text())
                children.append({
                    "name": rel, "file": rel, "kind": "file_meaning",
                    "sections": fm["sections"],
                    "for_other_ais": fm["for_other_ais"],
                    "cannot_determine": fm["cannot_determine"],
                    "theorems_covered": fm.get("theorems_covered"),
                    "theorems_missing": fm.get("theorems_missing")})
            else:
                missing.append({"name": rel,
                                "status": frec["explain_status"]})
        arec = {"area": area,
                "files": [f["file"] for f in frecs],
                "files_covered": [c["name"] for c in children],
                "files_missing": [m["name"] for m in missing],
                "rollup": None,
                "assembly": {"status": "not-run"}}
        if not children:
            arec["rollup"] = {"status": "skipped-no-meanings"}
            tower_counts["areas_skipped"] += 1
            _count_assembly(assembly_counts, "not-run")
            print("  [area skipped-no-meanings] %s" % area)
        else:
            adir = explain_root / "areas" / _area_folder(area)
            adir.mkdir(parents=True, exist_ok=True)
            rrec = run_level_rollup(adir, "rollup", cfg, "area",
                                    area, children, missing,
                                    mode=mode, timeout_s=timeout_s)
            arec["rollup"] = {"status": rrec["status"],
                              "mode": rrec.get("mode"),
                              "attempts": rrec["attempts"],
                              "input": rrec["input"]}
            print("  [area rollup %s] %s" % (rrec["status"], area))
            if rrec["status"] == "answered":
                tower_counts["areas_rolled_up"] += 1
                abundle = json.loads(
                    (adir / "area_meaning.json").read_text())
                asm = run_assembly(adir, cfg, "area", area, abundle,
                                   children, "file",
                                   mode=assembly_mode,
                                   timeout_s=timeout_s)
                arec["assembly"] = {
                    "status": asm["status"], "mode": asm.get("mode"),
                    "confirmed": asm["confirmed_count"],
                    "invalid": asm["invalid_count"],
                    "attempts": asm["attempts"]}
                _count_assembly(assembly_counts, asm["status"])
                print("  [assembly %s] area %s" % (asm["status"],
                                                   area))
            else:
                tower_counts["areas_rollup_failed"] += 1
                _count_assembly(assembly_counts, "not-run")
        area_recs.append(arec)
    pchildren, pmissing = [], []
    for arec in area_recs:
        area = arec["area"]
        apath = (explain_root / "areas" / _area_folder(area)
                 / "area_meaning.json")
        if apath.exists():
            am = json.loads(apath.read_text())
            pchildren.append({
                "name": area, "area": area, "kind": "area_meaning",
                "sections": am["sections"],
                "for_other_ais": am["for_other_ais"],
                "cannot_determine": am["cannot_determine"],
                "files_covered": am.get("files_covered"),
                "files_missing": am.get("files_missing")})
        else:
            pmissing.append({"name": area,
                             "status": arec["rollup"]["status"]})
    prec = {"areas_covered": [c["name"] for c in pchildren],
            "areas_missing": [m["name"] for m in pmissing],
            "rollup": None,
            "assembly": {"status": "not-run"}}
    if not pchildren:
        prec["rollup"] = {"status": "skipped-no-areas"}
        tower_counts["project_rollup"] = "skipped-no-areas"
        _count_assembly(assembly_counts, "not-run")
        print("  [project rollup skipped-no-areas]")
    else:
        subject = record["path"]
        rrec = run_level_rollup(explain_root, "project_rollup", cfg,
                                "project", subject, pchildren,
                                pmissing, mode=mode,
                                timeout_s=timeout_s)
        prec["rollup"] = {"status": rrec["status"],
                          "mode": rrec.get("mode"),
                          "attempts": rrec["attempts"],
                          "input": rrec["input"]}
        tower_counts["project_rollup"] = rrec["status"]
        print("  [project rollup %s]" % rrec["status"])
        if rrec["status"] == "answered":
            pbundle = json.loads(
                (explain_root / "project_meaning.json").read_text())
            asm = run_assembly(explain_root, cfg, "project", subject,
                               pbundle, pchildren, "area",
                               mode=assembly_mode,
                               timeout_s=timeout_s)
            prec["assembly"] = {
                "status": asm["status"], "mode": asm.get("mode"),
                "confirmed": asm["confirmed_count"],
                "invalid": asm["invalid_count"],
                "attempts": asm["attempts"]}
            _count_assembly(assembly_counts, asm["status"])
            print("  [assembly %s] project" % asm["status"])
        else:
            _count_assembly(assembly_counts, "not-run")
    with LEDGER.open("a") as f:
        f.write(json.dumps({"vcheck_record": RECORD_VERSION,
                            "ts": stamp, "event": "project_tower",
                            "run_dir": str(run_dir),
                            "project_ts": record["timestamp"],
                            "tower_counts": tower_counts,
                            "assembly_counts": assembly_counts})
                + "\n")
    print("PROJECT TOWER: %d area(s) rolled up, %d skipped, %d "
          "roll-up failed; project roll-up: %s"
          % (tower_counts["areas_rolled_up"],
             tower_counts["areas_skipped"],
             tower_counts["areas_rollup_failed"],
             tower_counts["project_rollup"]))
    print("  assembly: %d passed, %d flagged, %d unavailable, %d "
          "not run" % (assembly_counts["passed"],
                       assembly_counts["flagged"],
                       assembly_counts["unavailable"],
                       assembly_counts["not-run"]))
    return area_recs, prec, tower_counts

def _project_explain_folder(rel):
    """Folder name for one file inside a project run's explain/ tree:
    the relative path with the .lean suffix dropped and path
    separators flattened, so same-named files in different folders
    never collide."""
    stem = rel[:-len(".lean")] if rel.endswith(".lean") else rel
    return stem.replace("/", "__")


def run_project_explain(run_dir, cfg, mode=None, timeout_s=None,
                        assembly_mode=None):
    """The project explain phase (roadmap phases 2 and 3) over a
    completed project run folder.

    For every file whose project-check compile PASSED: run the
    existing explainer once per inventoried theorem - the claim is
    the theorem's qualified name plus its statement as written in
    the source, the artifact is the file itself - writing each
    bundle under explain/<file>/theorems/<theorem>/ in the project
    run folder; then roll the file's meaning up from the bundles
    that landed (run_file_rollup). Files that did not pass are NOT
    explained; the skip is recorded as itself. Writes
    project_explain.json with per-file and per-theorem statuses,
    points project.json at it, and appends ONE ledger line
    (event: project_explain). Per-theorem explainer failures follow
    the explainer's own fallback rules and are recorded per theorem,
    never silently.

    Phase 3 then continues in the same call: the assembly critic is
    seated against every file roll-up that answered (its outcome is
    recorded per file), and run_project_tower rolls the area and
    project meanings up and seats the critic there too, appending
    its own ONE ledger line (event: project_tower). Returns a
    process exit code: 0 when the phase ran and recorded everything
    (partial honesty included), 1 when files were explainable but
    no theorem bundle landed at all."""
    run_dir = Path(run_dir)
    record = json.loads((run_dir / "project.json").read_text())
    root = Path(record["path"])
    ecfg = cfg.get("explainer") or {}
    req_mode = mode or ecfg.get("mode", "api")
    stamp = datetime.now().strftime("%Y%m%d-%H%M%S")
    explain_root = run_dir / "explain"
    counts = {"files_explained": 0, "files_partial": 0,
              "files_explain_failed": 0, "files_skipped_failed": 0,
              "files_no_theorems": 0,
              "theorems_answered": 0, "theorems_attempted": 0}
    assembly_counts = {"passed": 0, "flagged": 0,
                       "unavailable": 0, "not-run": 0}
    asm_effective = (assembly_mode if assembly_mode is not None
                     else mode)
    file_recs = []
    for fentry in record["files"]:
        rel = fentry["file"]
        frec = {"file": rel, "compile": fentry["compile"],
                "theorems": [], "rollup": None,
                "assembly": {"status": "not-run",
                             "detail": "file not explained"}}
        if fentry["compile"] != "pass":
            frec["explain_status"] = "skipped-failed"
            counts["files_skipped_failed"] += 1
            _count_assembly(assembly_counts, "not-run")
            file_recs.append(frec)
            print("  [skipped-failed] %s (compile: %s)"
                  % (rel, fentry["compile"]))
            continue
        if not fentry["theorems"]:
            frec["explain_status"] = "no-theorems"
            counts["files_no_theorems"] += 1
            _count_assembly(assembly_counts, "not-run")
            file_recs.append(frec)
            print("  [no-theorems] %s" % rel)
            continue
        fpath = root / rel
        try:
            text = fpath.read_text(errors="replace")
        except OSError as e:
            frec["explain_status"] = "error"
            frec["detail"] = "unreadable: %s" % e
            counts["files_explain_failed"] += 1
            _count_assembly(assembly_counts, "not-run")
            file_recs.append(frec)
            print("  [error] %s (unreadable)" % rel)
            continue
        statements = lean_theorem_statements(text)
        fdir = explain_root / _project_explain_folder(rel)
        theorems_dir = fdir / "theorems"
        theorems_dir.mkdir(parents=True, exist_ok=True)
        bundles = []
        missing = []
        for qname in fentry["theorems"]:
            counts["theorems_attempted"] += 1
            stmt = statements.get(qname)
            claim = qname + (": " + stmt if stmt else "")
            tdir = theorems_dir / qname.replace("/", "__")
            tdir.mkdir(parents=True, exist_ok=True)
            write_json(tdir / "verdict.json",
                       {"vcheck_record": RECORD_VERSION,
                        "claim": claim, "verdict": "PASS",
                        "decided_by": ("project check: file compiled "
                                       "(%s) in project run %s"
                                       % (record["compile_mode"],
                                          record["timestamp"])),
                        "checks": {"project_compile": "pass",
                                   "project_file": rel,
                                   "scan_findings":
                                       fentry.get("scan")},
                        "expect_theorem": qname,
                        "lean_axioms": None,
                        "timestamp": record["timestamp"]})
            (tdir / "submitted.lean").write_text(text)
            erec = run_explainer(tdir, cfg, mode=mode,
                                 timeout_s=timeout_s,
                                 append_ledger=False)
            trec = {"theorem": qname, "statement": stmt,
                    "status": erec["status"],
                    "mode": erec.get("mode"),
                    "attempts": erec["attempts"],
                    "bundle": ("meaning.json"
                               if erec["status"] == "answered"
                               else None)}
            frec["theorems"].append(trec)
            if erec["status"] == "answered":
                counts["theorems_answered"] += 1
                bundle = json.loads((tdir / "meaning.json").read_text())
                bundles.append({
                    "theorem": qname, "statement": stmt,
                    "sections": bundle["sections"],
                    "key_lines": bundle["key_lines"],
                    "for_other_ais": bundle["for_other_ais"],
                    "cannot_determine": bundle["cannot_determine"]})
            else:
                missing.append({"theorem": qname,
                                "status": erec["status"]})
            print("  [theorem %s] %s (%s)"
                  % (erec["status"], qname, rel))
        if bundles:
            rrec = run_file_rollup(fdir, cfg, rel, bundles, missing,
                                   mode=mode, timeout_s=timeout_s)
            frec["rollup"] = {"status": rrec["status"],
                              "mode": rrec.get("mode"),
                              "attempts": rrec["attempts"]}
            print("  [rollup %s] %s" % (rrec["status"], rel))
            if rrec["status"] == "answered":
                fbundle = json.loads(
                    (fdir / "file_meaning.json").read_text())
                asm = run_assembly(fdir, cfg, "file", rel, fbundle,
                                   bundles, "theorem",
                                   mode=asm_effective,
                                   timeout_s=timeout_s)
                frec["assembly"] = {
                    "status": asm["status"], "mode": asm.get("mode"),
                    "confirmed": asm["confirmed_count"],
                    "invalid": asm["invalid_count"],
                    "attempts": asm["attempts"]}
                _count_assembly(assembly_counts, asm["status"])
                print("  [assembly %s] %s" % (asm["status"], rel))
            else:
                frec["assembly"] = {
                    "status": "not-run",
                    "detail": "roll-up did not answer"}
                _count_assembly(assembly_counts, "not-run")
        else:
            frec["rollup"] = {"status": "skipped-no-bundles"}
            frec["assembly"] = {"status": "not-run",
                                "detail": "no roll-up to attack"}
            _count_assembly(assembly_counts, "not-run")
            print("  [rollup skipped-no-bundles] %s" % rel)
        answered = sum(1 for t in frec["theorems"]
                       if t["status"] == "answered")
        if (answered == len(frec["theorems"])
                and frec["rollup"]["status"] == "answered"):
            frec["explain_status"] = "explained"
            counts["files_explained"] += 1
        elif answered:
            frec["explain_status"] = "partial"
            counts["files_partial"] += 1
        else:
            frec["explain_status"] = "explain-failed"
            counts["files_explain_failed"] += 1
        file_recs.append(frec)
    area_recs, project_rec, tower_counts = run_project_tower(
        run_dir, record, file_recs, cfg, mode=mode,
        timeout_s=timeout_s, assembly_mode=asm_effective,
        assembly_counts=assembly_counts, stamp=stamp)
    erecord = {"vcheck_record": RECORD_VERSION,
               "kind": "project_explain",
               "run_dir": str(run_dir),
               "project_timestamp": record["timestamp"],
               "generated": stamp,
               "requested_explainer_mode": req_mode,
               "counts": counts, "files": file_recs,
               "areas": area_recs, "project_rollup": project_rec,
               "tower_counts": tower_counts,
               "assembly_counts": assembly_counts}
    write_json(run_dir / "project_explain.json", erecord)
    record["explain"] = {"record": "project_explain.json",
                          "generated": stamp, "counts": counts}
    write_json(run_dir / "project.json", record)
    with LEDGER.open("a") as f:
        f.write(json.dumps({"vcheck_record": RECORD_VERSION,
                            "ts": stamp, "event": "project_explain",
                            "run_dir": str(run_dir),
                            "project_ts": record["timestamp"],
                            "counts": counts}) + "\n")
    print("PROJECT EXPLAIN: %d explained, %d partial, %d failed, "
          "%d skipped (check failed), %d with no theorems"
          % (counts["files_explained"], counts["files_partial"],
             counts["files_explain_failed"],
             counts["files_skipped_failed"],
             counts["files_no_theorems"]))
    print("  theorems: %d answered of %d attempted"
          % (counts["theorems_answered"], counts["theorems_attempted"]))
    print("Run folder: %s" % run_dir)
    explainable = (counts["files_explained"] + counts["files_partial"]
                   + counts["files_explain_failed"])
    if explainable and counts["theorems_answered"] == 0:
        return 1
    return 0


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
    c.add_argument("--lean-project", default=None,
                   help="lake project root for the Lean leg: compile and "
                        "axiom probe run via `lake env lean` from this "
                        "directory (default: bounded auto-detection from "
                        "the --lean path, else the caller's environment)")
    c.add_argument("--timeout", type=int, default=30, help="per-code-run timeout seconds")
    c.add_argument("--critic", choices=["api", "agent"], default=None,
                   help="critic mode: api (default; configured backend) or agent (file exchange in the run folder)")
    c.add_argument("--critics", type=int, choices=[1, 2], default=None,
                   help="number of independent critics (default: config critic.count, 1)")
    c.add_argument("--critic2", choices=["api", "agent"], default=None,
                   help="critic 2 mode (default: config critic.mode2, else critic 1's mode)")
    c.add_argument("--critic-timeout", type=int, default=None,
                   help="agent critic wait timeout in seconds (default: config critic.agent_timeout, 600)")
    c.add_argument("--explain", action="store_true",
                   help="after a PASS, run the explainer and attach a meaning bundle (meaning.md / meaning.json) to the run")
    c.add_argument("--explainer", choices=["api", "agent"], default=None,
                   help="explainer mode: api (default; configured backend, falls back to agent when unavailable) or agent (file exchange in the run folder)")
    c.add_argument("--explainer-timeout", type=int, default=None,
                   help="agent explainer wait timeout in seconds (default: config explainer.agent_timeout, 600)")
    e = sub.add_parser("explain")
    e.add_argument("--run", required=True,
                   help="completed run folder to explain (a path, or a run timestamp under runs/)")
    e.add_argument("--explainer", choices=["api", "agent"], default=None,
                   help="explainer mode: api (default; configured backend, falls back to agent when unavailable) or agent (file exchange in the run folder)")
    e.add_argument("--explainer-timeout", type=int, default=None,
                   help="agent explainer wait timeout in seconds (default: config explainer.agent_timeout, 600)")
    p = sub.add_parser("project")
    p.add_argument("--path", default=None,
                   help="repo (or project directory) to run the check leg over")
    p.add_argument("--max-files", type=int, default=None,
                   help="cap on files checked, in sorted order; recorded in project.json when it cuts the walk short")
    p.add_argument("--timeout", type=int, default=300,
                   help="per-file compile timeout in seconds (default 300)")
    p.add_argument("--explain", action="store_true",
                   help="after the check leg, run the explain phase over the fresh run: one meaning bundle per theorem of every passing file, a file meaning rolled up from the bundles only, then the phase-3 tower (area meanings from file meanings, the project meaning from area meanings) with the assembly critic seated against every roll-up")
    p.add_argument("--explain-run", default=None,
                   help="skip the check leg and run the explain phase over an existing project run (a path, or a run timestamp under runs/)")
    p.add_argument("--explainer", choices=["api", "agent"], default=None,
                   help="explainer mode for --explain / --explain-run: api (default; configured backend, falls back to agent when unavailable) or agent (file exchange in the run folder)")
    p.add_argument("--explainer-timeout", type=int, default=None,
                   help="agent wait timeout in seconds, per theorem, per roll-up and per assembly check (default: config explainer.agent_timeout, 600)")
    p.add_argument("--assembly", choices=["api", "agent"], default=None,
                   help="assembly critic mode for --explain / --explain-run: the critic that attacks each roll-up for overclaiming against the bundles beneath it (default: the explainer mode)")
    args = ap.parse_args()

    if args.cmd == "explain":
        return cmd_explain(args)
    if args.cmd == "project":
        return cmd_project(args)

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
        # Compile environment: an explicit --lean-project, a detected
        # lake project, or the caller's environment (see
        # resolve_lean_project). Recorded in lean.json either way, so
        # a lean leg that ran in the wrong environment is visible as
        # itself in the record.
        project_root, compile_mode, proj_rec = resolve_lean_project(
            args.lean_project, args.lean, lean_text, env)
        lean_info["compile_mode"] = compile_mode
        lean_info["lean_project"] = (str(project_root)
                                     if project_root is not None
                                     else None)
        lean_info["lean_project_detection"] = proj_rec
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
            r = run_lean(lean_text, run_dir, "check.lean", env,
                         project_root=project_root)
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
                    # only rest on Lean's standard axioms (or none). The
                    # probe sits after the file's final `end`, so NAME
                    # must be the fully-qualified name resolved from the
                    # file itself: a theorem declared inside a namespace
                    # is not reachable by its short name there.
                    qualified = lean_qualified_name(lean_text,
                                                    args.expect_theorem)
                    lean_info["qualified_name"] = qualified
                    probe_src = (lean_text.rstrip("\n")
                                 + "\n#print axioms %s\n" % qualified)
                    p = run_lean(probe_src, run_dir, "axioms_probe.lean",
                                 env, project_root=project_root)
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
    if args.explain:
        if verdict == "PASS":
            erec = run_explainer(run_dir, cfg, mode=args.explainer,
                                 timeout_s=args.explainer_timeout)
            if erec["status"] == "answered":
                print("EXPLAINER: answered (mode: %s) - meaning bundle "
                      "written (meaning.md, meaning.json)" % erec["mode"])
            else:
                print("EXPLAINER: %s - no meaning bundle written; the "
                      "verdict stands on the checks alone"
                      % erec["status"])
        else:
            print("EXPLAINER: skipped - --explain runs after a PASS "
                  "(verdict: %s)" % verdict)
    return 0


if __name__ == "__main__":
    sys.exit(main())
