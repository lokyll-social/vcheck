# vcheck

**Verify it. Then understand it.**

A verification pipeline for AI-produced results — and a meaning layer
that explains what a verified result actually says. No single model is
trusted: a result passes only when it survives checks that are
*executed*, not narrated. And once it passes, vcheck can translate it
into plain words for humans and structured notes for other AIs, so
the result's *meaning* travels with its verdict.

AI systems now produce proofs, computations, and claims far faster than
anyone can check them by hand — and faster than anyone can understand
them. vcheck is a small, local, open tool that runs every submission
through one loop — formal check, reproducible rerun, and a critic whose
own objections are themselves executed and graded — writes a persistent
record of every step, and then explains the result: what it says, how
its argument works, what is genuinely new in it, and what it makes
possible. A human can audit *why* something passed, and *what it
means*, instead of taking a model's word for either.

## The loop

1. **Intake** — a submission is a claim (text) + optional supporting
   Python code + optional Lean file.
2. **Rerun check** — submitted code is executed in a sandbox subfolder
   of the run folder; stdout/stderr/exit code are captured. Code that
   errors or times out contradicts the claim.
3. **Critic check** — a critic must attack the claim: single weakest
   assumption, ONE concrete counterexample, answered as strict JSON
   `{objection, checkable_test, confidence}`. The critic can be any
   model hooked in by API (config only), or an agent/human answering
   by file exchange — see *Critic modes*.
4. **The critic gets checked** — if the objection carries a checkable
   test, the pipeline runs it. Test confirms the objection → claim
   FAILS. Test refutes it → the objection is discarded and recorded as
   a critic error. The critic's word alone never decides anything.
5. **Test grading (mutation check)** — before a critic test's verdict
   is trusted, the test is re-run against a mutated copy of the target
   (code with its numeric literals corrupted; a Lean file with a
   `sorry` probe appended). A test whose outcome flips demonstrably
   reacts to its target. A test that neither reacts nor decides by
   genuine computation merely declares its conclusion and is recorded
   as `invalid (test did not react to mutation)` — its objection is
   disregarded.
6. **Formal check** — if a Lean file is supplied and a toolchain is
   present, it is compiled. With `--expect-theorem NAME` the leg is
   bound to the claim: the named theorem must be declared in the file,
   a scan rejects `sorry`/`admit`/`axiom` shortcuts, and a
   `#print axioms` probe verifies the theorem rests only on Lean's
   standard axioms (propext, Classical.choice, Quot.sound) or none.
7. **Record** — every run writes `runs/<timestamp>/` (submission, raw
   outputs of every check, verdict.json) and appends one line to
   `ledger.jsonl`. Records carry `"vcheck_record": 1`. Nothing lives
   only in memory.

8. **Meaning (optional)** — after a PASS, `check --explain` (or
   `explain --run <dir>` on any completed run) attaches a meaning
   bundle to the run: `meaning.md` for humans, `meaning.json` for
   other AIs. A translation, never a second verdict — see
   *Meaning layer (explain)* below.

## Install

- Python 3.10+ (standard library only — no pip installs).
- Optional: a Lean toolchain via [elan](https://github.com/leanprover/elan)
  for the formal check; without it, Lean submissions are recorded
  honestly as "not formalised".
- Download/clone this repo anywhere, e.g. `~/vcheck`. Runs and config
  live under that directory (override with the `VCHECK_HOME` env var).

## Quick start

```sh
cp config.example.json config.json
# put your critic API key in a file (e.g. ~/.config/vcheck/api.key)
# and point "api_key_path" in config.json at it. The key is read at
# runtime and never stored in records or logs.

# a true claim with supporting code (API critic)
python3 vcheck.py check \
  --claim "The sum of the first 100 positive integers is 5050." \
  --code demos/true_code.py

# a false claim: the code runs clean, the critic's executed
# counterexample (n=40 -> 1681 = 41^2) fails it
python3 vcheck.py check \
  --claim "For every positive integer n, n^2 + n + 41 is prime." \
  --code demos/false_code.py

# a Lean proof, bound to its theorem, axioms probed
python3 vcheck.py check \
  --claim "one_add_one: 1 + 1 = 2." \
  --lean demos/true.lean --expect-theorem one_add_one

# explain a verified run: attaches meaning.md (for humans) and
# meaning.json (for other AIs) to the run folder
python3 vcheck.py explain --run runs/<timestamp>

# or attach the meaning bundle automatically whenever a check passes
python3 vcheck.py check --explain \
  --claim "..." --lean proof.lean --expect-theorem my_theorem
```

## Critic modes

Both modes are held to the same rule — an objection counts only when
its own executed, graded test confirms it — and the run record states
which mode produced the critique.

- `--critic api` (default; config `critic.mode`, env
  `VCHECK_CRITIC_MODE`): the configured backend is called directly.
  Provider, model, API URL, and key path are all config
  (`config.json`, section `critic`; env overrides
  `VCHECK_CRITIC_PROVIDER` / `VCHECK_CRITIC_MODEL` /
  `VCHECK_CRITIC_API_URL` / `VCHECK_CRITIC_API_KEY_PATH`). Any
  OpenAI-style chat API can be swapped in by config alone.
- `--critic agent`: no API call. vcheck writes `critic_request.json`
  into the run folder (claim, supporting code, the exact critic
  instructions, the required response shape) and waits for a
  `critic_response.json` in the same folder — written by any agent or
  a human. Wait timeout `--critic-timeout` (default 600s); on timeout
  the critic is recorded honestly as unavailable and the verdict falls
  back to the mechanical checks. `demos/resp_agent_false.json` is an
  example response for the false-claim demo above.

## Choosing who sits in the chairs

**Use a different mind as critic than the one that produced the
result.** A checker from the same model family as the author cannot
be audited for leniency — its blind spots are the author's blind
spots. Different families in the chairs is the cheap form of
independence, and with two critics it is close to free.

The API chair takes any provider by config alone. The agent chair
takes **any agent with real access to your machine — files, folders,
code**: a coding-agent session (a Codex-style CLI agent, a second
session of your usual agent), an agent app such as Hermes or
Grok Bot — if it can open a folder and write a file, it can sit in
the chair. A chat-only app with no file access cannot take a chair
by itself.

Ways to run it:

1. **One agent as critic.** Start the agent in the vcheck folder (or
   give it the run folder's path), start the check with
   `--critic agent`, and tell the agent: *watch this folder; when
   `critic_request.json` appears, answer it in
   `critic_response.json`.* The request file carries the full critic
   instructions and the exact response shape — the agent needs
   nothing else from you.
2. **Two different agents as the two critics.** `--critics 2
   --critic agent --critic2 agent`, one agent per chair: each gets
   its own request file (`critic_request.json`,
   `critic2_request.json`), and neither sees the other's answer.
3. **Mix the chairs.** One critic by API (any provider, by config),
   the other by agent — independence on one axis, convenience on
   the other.
4. **A third agent as explainer.** The meaning layer speaks the same
   contract (`--explainer agent`, `explainer_request.json` /
   `explainer_response.json`), so the agent that explains a result
   can be a different one again from both the author and the critic.

## Two critics

`--critics 2` runs a second, independent critic (mode via `--critic2`,
config `critic.mode2`, else critic 1's mode; agent critics use
`critic2_request.json` / `critic2_response.json`). Neither critic sees
the other's answer. Agreement proceeds as a single-critic run.
Disagreement — one objection confirmed by its test, the other's attack
refuted or empty — is settled by the mechanical evidence: a
rerun/formal failure fails the claim, a rerun/formal pass supports it,
and if no mechanical check ran the verdict is **UNRESOLVED**, with
both objections and both test outcomes recorded.
`demos/resp_agent_critic2_91prime.json` is a real second-critic
response — its executed test caught that 91 = 7 × 13.

## Critic-test environment and crashed tests

A critic's test runs in the run's sandbox with the submitted artifacts
reachable: copies of the submitted code / Lean file sit in the sandbox
under their original filenames and as `submitted_code.py` /
`submitted.lean`, and the test's environment provides
`VCHECK_TARGET_FILE` (the primary artifact), `VCHECK_TARGET_CODE`,
`VCHECK_TARGET_LEAN` and `VCHECK_SANDBOX` as absolute paths. Critics
are instructed to write tests against those paths - never to guess
locations, and never to treat a missing file as evidence.

A test that crashes - traceback or unhandled exception (including a
missing-file failure), or an interpreter-error exit - is recorded as
`errored (objection neither confirmed nor refuted)`: it is not graded,
it decides nothing, and the verdict falls back to the other checks.
That is distinct from `invalid`: an invalid test ran cleanly but
merely declared its conclusion. This matters because a test that
trips over its own environment must not be able to fail - or pass - a
submission it never actually examined.

## Verdicts

- **FAIL** — rerun contradicts, or a critic objection is confirmed by
  its own graded test, or the Lean check fails.
- **PASS** — no failure, at least one mechanical check passed, no
  unresolved objection.
- **INCONCLUSIVE** — nothing checkable supplied, or an objection could
  not be tested, or the critic was unavailable with no mechanical
  check.
- **UNRESOLVED** — two critics disagreed and no mechanical check could
  break the tie.

## Project mode

`check` takes one claim. `project` takes a whole Lean repository:

```sh
python3 vcheck.py project --path ~/some-lean-project [--max-files N] [--timeout 300]
```

It walks the repo's `.lean` files (skipping `.lake/` build output) as
a tree of single-file units and runs the formal leg on each: the
sorry/admit/axiom scan, a namespace-qualified theorem inventory, and a
real compile through the project's own lake environment. Every file
gets an honest status — pass, fail with the first error lines, error,
timeout, unavailable — and the run writes one record
(`runs/<timestamp>-project/project.json`, per-file results and counts)
plus one ledger line. A `--max-files` cap, when hit, is recorded in
the record, never silent.

Add `--explain` and project mode also explains what it checked,
theorem by theorem: every theorem in a passing file gets its own
meaning bundle, and each file then gets a **roll-up** — one
`file_meaning.md` / `file_meaning.json` built *only* from that file's
theorem bundles, never from the source. The roll-up says what the
file establishes, how its lemmas chain together, and what it hands
to the rest of the project. Its `cannot_determine` list is computed
in code as the union of the bundles' lists, so an uncertainty at
theorem level can never be silently dropped on the way up.
`--explain-run <run>` explains an existing project run without
re-checking it.

The tower climbs one level more. Explained files are grouped into
areas (the first path component under the project root), each area
gets a roll-up built *only* from its file meanings, and one project
roll-up is built *only* from the area meanings — no level ever sees
the level below its children, and no level re-reads source. The same
code-computed union carries `cannot_determine` lists up both steps,
with provenance, so uncertainty survives the climb instead of being
smoothed away by it.

Every roll-up — file, area, project — is then attacked by an
**assembly critic** (`--assembly {api,agent}`): a chair whose only
job is to find where the summary overclaims against the bundles
beneath it. An objection counts only when a mechanical gate in code
verifies its citations — the quoted sentence must appear verbatim
in the roll-up, and the quoted counter-text must appear verbatim in
the named child bundle (or match an entry of that child's
`cannot_determine` list). A confirmed objection marks the roll-up
**flagged** in the record; objections with citations that fail the
gate are recorded invalid and decide nothing. A roll-up with no
confirmed objection is recorded as passed — the outcome of the
check that ran, not a proof that the roll-up is free of overclaim.

Real tower outputs from a run over a slice of a large Lean fleet
repo are in `demos/`: `example_area_meaning.md`,
`example_project_meaning.md` / `example_project_meaning.json`, and
`example_assembly_flagged.json` — the last one a control test: a
deliberately doctored roll-up, caught and flagged by the gate.

All three phases of the scale roadmap in `ROADMAP.md` are built.

## Meaning layer (explain)
A verdict says a result is correct; it does not say what the result
*means*. The explain step closes that loop. `vcheck.py explain
--run <run-dir>` (a path, or a run timestamp under `runs/`) takes a
completed run and attaches a **meaning bundle** to it: `meaning.md`
for humans and `meaning.json` for other AIs, written into the run
folder, recorded in `explainer.json`, and registered in
`ledger.jsonl` as an attachment line (`"event": "explain"` — verdict
lines and verdict semantics are untouched). `check --explain` runs
it automatically after a PASS.

The bundle is a **translation, not a verification** — it is labelled
as such, and the verdict of record comes only from the executed
checks. Its sections: what was proved (plain words), the whole idea
(the proof's actual argument end to end, anchored to quoted key
lines), what's new (or a plain statement that the route is known —
novelty is never invented), what it means (only consequences the
proof supports), new questions it opens, and a "for other AIs"
section (proof-idea summary, techniques, key lemmas with statements,
dependencies, reusable pieces). Where the proof's idea cannot be
determined from the artifact, the explainer must say so in that
section ("Cannot be determined from the artifact: ...") and list the
aspect under `cannot_determine` instead of filling the gap with
plausible prose.

The explainer has the critic's two modes (`--explainer api|agent`;
config `explainer.mode`, env `VCHECK_EXPLAINER_MODE`): api calls
the configured backend (the same route as the critic); agent writes
`explainer_request.json` into the run folder and waits for
`explainer_response.json` there (timeout: `--explainer-timeout`,
config `explainer.agent_timeout`, default 600). In api mode exactly
one attempt is made: if the backend is unavailable (e.g. an HTTP 429
quota wall) or its answer is unparseable, the attempt is recorded in
`explainer.json` and the explainer falls back to agent mode — it
never retries in a loop. If no explainer answers, the outcome is
recorded honestly as unavailable and no bundle is written.

Real bundles from actual runs live in `demos/`: `example_meaning.md`
/ `example_meaning.json` (a small one) and
`example_meaning_star_lemma.md` / `example_meaning_star_lemma.json`
(a full circuit lower bound from a P vs NP proof campaign).
`randic-conjecture9-vcheck.md` is a complete run report on an
external result — Conjecture 9 of Akbari et al. (the Randić index
bounded below by the matching number), solved for the first time on
Left to Solve — with the verdict record, both critics (a subagent
and Grok), and the full meaning bundle.
`subcubic-urm-vcheck.md` is a second complete run report, on
Conjecture 2 of Furst, Henning and Rautenbach (uniquely restricted
matchings in subcubic graphs), also solved for the first time on
Left to Solve - a 2,388-line proof, verified and explained the same
way, in a run whose Lean leg used vcheck's compile-environment
auto-detection in a plain shell.
`vp-vnp-vcheck.md` is a third complete run report, on the largest
claim vcheck has examined: Claude's claimed proof of Valiant's
conjecture VP != VNP over every field (Anthropic, released
2026-11-23 with the statement that no human mathematician had
checked the proof). The whole 324-file, 72,932-line formalization
was built on a consumer laptop (25m39s), the four headline theorems
audited to exactly the three standard axioms, and both critics
attacked the definitions rather than the proof - the circuit model,
VNP's definition, the bound's shape, the characteristic
carve-outs, the border-circuit notion - and found them faithful.
The report also records, in full, a first run that failed on a
vcheck bug (a namespace-blind binding scan) and the fix that
followed it.
`resp_explainer_true.json` is an example agent-mode explainer
response in the exact shape the explainer chair accepts.

## A real bundle, in miniature

From a machine-checked circuit lower bound — the star lemma in a
P vs NP proof campaign — the bundle's opening, compressed:

> **What was proved.** Take a Boolean circuit of AND/OR gates, each
> reading exactly two wires, computing the incidence function of a
> star: a set of edges all starting at one input. Any such circuit
> needs at least as many gates as the star has edges.
>
> **The whole idea.** A counting squeeze in three moves: every star
> edge makes one more input wire *essential*; an essential wire
> cannot hide from the output's dependency set; and fan-in 2 caps
> that set at size + 1 — so gates must number at least the edges.
>
> **What's new.** The counting idea is classical; what is new is the
> machine-checked dependency machinery inside the project's own
> definitions. The bundle also lists what it could *not* determine
> from the artifact, rather than guessing.

## Honest limits

- Rerun checks that submitted code executes cleanly; the semantic
  truth of a computation is attacked via the critic + its executed,
  graded test, not by comparing output text against the claim.
- Test grading cannot reach a test that reads the *original* artifact
  by absolute path (the pipeline never mutates your original files);
  such tests are graded by the computation screen only.
- A sufficiently elaborate critic test can still be wrong in ways
  grading does not catch — grading removes *uninformative* tests, not
  all bad ones. The record keeps every raw output so a human can
  audit any verdict.
- At most two critics per run. API critics are subject to the
  backend's rate limits; an unreachable critic is recorded as
  unavailable, never silently skipped.
- The sandbox is a subprocess with a timeout, not a hardened
  container. Do not run untrusted code with privileges you would not
  give it directly.

## License

MIT — see `LICENSE`. Copyright (c) 2026 Paras.
