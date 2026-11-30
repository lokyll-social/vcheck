# vcheck roadmap — the scale problem

## Thesis

Verification already exists at every scale. The Lean kernel will
check one lemma or seventeen million lines with the same indifference:
executed, or it didn't happen. What does not exist at any scale is
the meaning. A verified corpus nobody can read is a pile of islands —
each step proved, none of them connected to a person or to the next
step anyone wants to build.

vcheck's loop — executed checks, critics whose objections are
themselves executed and graded, a persistent record, and a meaning
bundle attached to every verdict — was built for one claim at a time.
This roadmap is how the same loop covers everything from a one-line
claim to a million-line corpus, without changing what a unit is.

## Method: decompose, never enlarge the unit

The unit never grows. A unit is one claim, one file, one lemma —
small enough to be checked by execution and explained without
invention. A large corpus is not a bigger unit; it is a tree of
units. Project mode walks a repo that way: every file gets the same
scan, inventory, and compile verdict a single submission gets, and
the record keeps each file's outcome as itself — pass, fail, error,
timeout, unavailable. Nothing is averaged away, and a cap on the
walk, when one is applied, is recorded rather than silent.

## The meaning tower

Meaning scales the same way checking does: one level at a time, each
level built only from the level directly beneath it.

1. **Theorem bundles.** Each theorem or lemma gets a meaning bundle
   of the kind the explainer already writes: what was proved, the
   whole idea, what's new, what it means, what it opens — anchored
   to key lines quoted verbatim from the proof itself.
2. **File meanings.** A file's meaning is written from its theorems'
   bundles only — never from a fresh read of the raw corpus. It says
   what the file, as a whole, establishes and where its weight sits.
3. **Area meanings.** Files are grouped by area — the first path
   component under the project root, with the root's own files as
   the "(root)" area — and an area's meaning is written from its
   files' meanings only.
4. **Project meaning.** A project's meaning is written from its
   areas' meanings only. A person — or another AI — can start at
   the top, understand the whole, and climb down only as deep as
   the question they are carrying requires.

No level ever reads the raw mass below the level beneath it. That is
the discipline that keeps a tower of summaries from becoming a game
of telephone.

## Uncertainty propagates upward

Every bundle already carries a `cannot_determine` list: what the
artifact does not let the explainer honestly say. In the tower, that
list is binding on every level above. If a theorem's bundle cannot
determine something, the file meaning may not claim it, and the
project meaning may not claim it either. Uncertainty is inherited,
never laundered away by summarising.

## The assembly critic

Roll-ups get a critic of their own. The assembly critic's only job
is to attack a summary — a file meaning or a project meaning — for
overclaiming against the bundles beneath it. It follows the house
rule: an objection counts only when it is checkable, here against
the cited bundles one level down. A summary that says more than its
bundles support fails the same way a claim fails — on evidence, not
on a model's say-so. Concretely, every objection must cite one
sentence of the roll-up verbatim and one passage of a named child
bundle verbatim — for an absence objection, the child's own
`cannot_determine` entry the claim overruns — and a mechanical gate
verifies both citations in code before the objection counts. An
objection whose citations do not check out is recorded invalid and
decides nothing. A roll-up with a confirmed objection is recorded
FLAGGED in the parent record, never silently believed; a roll-up
the critic clears is recorded as passed — "assembly: no overclaim
found", the outcome of the check that ran, not a proof of
perfection.

## Phases

- **Phase 1 — project-mode check leg. Built.** `vcheck project
  --path <repo>` walks a repo's Lean files (`.lake/` excluded),
  records the sorry/admit/axiom scan and the theorem inventory per
  file, compiles each file in the project's own environment
  (`lake env lean` for a lake project), and writes one project
  record plus one ledger line per run.
- **Phase 2 — per-theorem explain across a project. Built.**
  `vcheck project --path <repo> --explain` (or `--explain-run
  <project-run>` to explain an existing project run without
  re-checking) runs the explainer over every theorem of every file
  that passed the check — one meaning bundle per theorem, the claim
  being the theorem's qualified name plus its statement as written,
  the artifact the file itself — and then rolls each file's meaning
  up from its theorem bundles only: the roll-up explainer never
  sees the Lean source, and the bundles' `cannot_determine` lists
  propagate into the file meaning mechanically, as a union computed
  in code (a theorem whose bundle is missing contributes its own
  entry). Files that failed the check are not explained; the skip
  is recorded as itself, as is every per-theorem explainer failure.
  The phase writes `project_explain.json` in the project run
  folder and one ledger line (`project_explain`) per run.
- **Phase 3 — the tower and the assembly critic. Built.** The
  explain phase continues past the file meanings: files are
  grouped by area (the first path component under the project
  root; root files are the "(root)" area), each area's meaning is
  rolled up from its file meanings only, and the project meaning
  from the area meanings only — no level ever sees beneath its
  child level. Uncertainty propagates upward by construction at
  every level: each level's `cannot_determine` is the
  code-computed union of its children's lists, plus a mechanical
  entry for every child that has no bundle, and an area with no
  file meaning is recorded skipped, never silently absent. The
  assembly critic is seated against every roll-up — file, area,
  project — under the citation gate described above: a confirmed
  objection marks the roll-up FLAGGED in `project_explain.json`,
  and a cleared roll-up is recorded as "assembly: no overclaim
  found", the outcome of the check that ran. The tower step
  appends one ledger line (`project_tower`). Known limit, stated
  rather than solved: a roll-up takes its child level's bundles
  as a single request, so an area with very many file meanings
  (or a project with very many areas) can outgrow what one
  request should carry. Every roll-up records its input size —
  child count and serialized bytes — so the limit is visible in
  the record; chunked or hierarchical sub-roll-ups within a level
  are future work.

## Hardening

- **Check-leg compile environment. Built.** `vcheck check --lean`
  originally compiled the proof copy in the caller's environment
  only, so a proof bound to a lake project failed with a misleading
  FAIL ("unknown module prefix ...") unless the caller had launched
  vcheck under `lake env` by hand. The check leg now resolves its
  compile environment explicitly: `--lean-project <dir>` pins the
  project root; without it, when the caller's environment does not
  already resolve every import of the file, bounded auto-detection
  tries ancestor lakefiles of the original `--lean` path, then the
  `.oma/formal-conjectures` convention (the Left to Solve layout,
  where the project sits in a hidden subdir of the repo that holds
  the proof, not above it), and accepts a candidate only when its
  `lake env` search path resolves every import. `lean.json` records
  `compile_mode` - "lake env (flag)", "lake env (detected)" or
  "caller environment" - plus the project root and the detection
  record of what was tried. Limits, stated rather than solved:
  detection is bounded to those two shapes and never guesses; the
  `.oma` layout is one platform's convention, not a standard; a
  project whose dependencies are not built yet will not resolve
  its imports and falls back to the caller's environment, exactly
  as before.
- **Namespace-aware statement binding. Built.** The check leg's
  `--expect-theorem` binding originally matched only a theorem name
  written literally in the source, so a theorem declared bare
  inside a `namespace` block (Anthropic's vp-vnp `Solution.lean`
  declares `mainTheorem` under `namespace Solution`) read as "not
  declared" and failed a sound artifact. The binding check now
  also resolves the name through the namespace-stack inventory
  (`lean_theorem_inventory`), so the qualified name is found
  however the file assembles it. Found by the first vp-vnp run
  (recorded in `demos/vp-vnp-vcheck.md`, run A); the fixed code
  produced run B's PASS.

No dates are promised. Each phase lands when it survives the same
standard the tool applies to everything else: executed, recorded,
and honest about what it could not do.
