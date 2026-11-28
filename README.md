# vcheck

A verification pipeline for AI-produced results. No single model is
trusted: a result passes only when it survives checks that are
*executed*, not narrated.

AI systems now produce proofs, computations, and claims far faster than
anyone can check them by hand. vcheck is a small, local, open tool that
runs every submission through one loop — formal check, reproducible
rerun, and a critic whose own objections are themselves executed and
graded — and writes a persistent record of every step, so a human can
audit *why* something passed or failed instead of taking a model's
word for it.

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

MIT — see `LICENSE`. Copyright (c) 2026 Pardeep Rana.
