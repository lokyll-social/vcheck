# Project meaning — /home/zero/pequalnp-proofs/lean/PEqualNP/Search/Helpers

> **Translation, not verification.** This project meaning was rolled up by vcheck's roll-up explainer (agent mode (file exchange)) from the area meanings beneath it ONLY - the explainer never saw anything beneath that level. It is not itself a check and it does not add to or change any verdict: the verdicts of record come only from the project check's executed compiles.

## What this project establishes

For the explained slice of PEqualNP/Search/Helpers (the four files that compiled and were explained in this run), the project establishes three self-contained results. First, the cutting-planes story is closed in both directions: the CP area proves CP derivations sound and translates CP refutations into triangle dags for the search problem at identity size, and the CPComplete area proves CP complete — every unsatisfiable formula has a CP refutation — by a decision-tree induction with an add-and-halve merge. Second, the (root) area proves the Duplicator-strategy method: a strategy at width k certifies that a formula has no resolution refutation of width at most k (the easy direction of Atserias–Dalmau). Third, the Flatten area proves tree-like Res(lin) derivations flatten to list derivations line-for-line, so tree refutations become list refutations. Two of the run's six areas, BW and BWTri, have no explained files — every file sampled from them failed to compile against the project's partial build — so this project meaning covers only the four areas named above.

## How the pieces chain

The CP and CPComplete areas chain together: CPComplete's completeness (a refutation exists for every unsatisfiable formula) composes with the CP area's soundness (no refutation exists for a satisfiable formula) to close the characterisation of unsatisfiability by CP refutability, and the CP area's dag translation consumes exactly the refutations whose existence CPComplete guarantees. The (root) and Flatten areas do not chain into the CP pair inside this run's explained files: the (root) area is a lower-bound method for plain resolution width, and the Flatten area is a presentation bridge for Res(lin); each is self-contained over its own definitions.

## What it hands on

To the rest of the PEqualNP project, this slice hands on: the closed soundness/completeness characterisation of cutting planes; a refutation-to-triangle-dag interface at identity size, through which dag lower bounds would transfer to CP; a Duplicator-strategy certificate format for resolution width lower bounds; and a tree-to-list bridge for Res(lin). It also hands on the reusable parts the areas record: holds_of_derivation and the pointwise rule lemmas (CP), the Der API and merge (CPComplete), the strategy invariant (root), and flatten with its spec (Flatten).

## New questions it opens

- What do the BW and BWTri areas establish? Their files did not compile in this run's slice, so the tower cannot say — a fuller project build is the prerequisite.
- Are the CP pair's characterisation and the Duplicator method ever applied to a common target formula in the wider project?
- Does the wider project prove the converse directions recorded as open at the area level (dags to CP derivations; list to tree for Res(lin); the hard direction of Atserias–Dalmau)?

## For other AIs

**Summary.** Explained slice of PEqualNP/Search/Helpers: CP soundness + refutation-to-triangle-dag translation (CP), CP completeness by decision-tree induction (CPComplete), Duplicator strategies certifying resolution width lower bounds ((root)), and a tree-to-list flattening bridge for Res(lin) (Flatten). BW and BWTri are present in the run but unexplained (no file compiled).

**Key areas**

- `CP` — soundness of cutting planes and the translation of CP refutations into triangle dags
- `CPComplete` — completeness of cutting planes via the decision-tree construction
- `(root)` — the Duplicator-strategy method for resolution width lower bounds
- `Flatten` — the tree-to-list bridge for Res(lin) derivations

**Dependencies between areas**

- `CPComplete` depends on `CP — its completeness pairs with the CP area's soundness to close the unsatisfiability characterisation, and the CP area's dag translation consumes the refutations it proves to exist`
- `CP` depends on `no other explained area — self-contained over the project's SearchCP definitions`
- `(root)` depends on `no other explained area — self-contained over the project's ProofComplexity definitions`
- `Flatten` depends on `no other explained area — self-contained over the project's Res(lin) definitions`

## What could not be determined

Propagated mechanically from the area meanings beneath this project (plus any the roll-up itself added) - never laundered away by summarising:

- Whether the converse direction of Atserias–Dalmau is formalised in the project cannot be determined from this file.
- Which formulas admit explicit strategies (and at which k) cannot be determined from this file.
- No concrete strategy for any specific formula is constructed in this file, so no specific width lower bound can be determined from this artifact.
- Whether any concrete Duplicator strategy is constructed elsewhere in the project cannot be determined from this file's theorem bundles.
- Whether the BW or BWTri areas use Duplicator strategies cannot be determined from this area's file meanings: those areas have no explained files in this run.
- Whether IsTri is used elsewhere in the project with additional side conditions cannot be determined from this file alone.
- The proof gives no bound on the size of the witness functions in terms of the line's coefficients; nothing about succinctness can be determined from the artifact.
- Whether clauseCP is injective as an encoding cannot be determined from this proof; the iff characterises satisfaction, not the encoding's fibres.
- Nothing about clauses not of the form clauseCP C can be determined from this lemma.
- Nothing beyond this single axiom line's soundness can be determined from the artifact.
- Nothing about the size or coefficient growth of derived lines can be determined from this lemma.
- Scaling by negative or fractional factors is not covered and cannot be determined from this artifact.
- Whether the divisibility side condition can be weakened (e.g. divisibility after a preliminary scaling) cannot be determined from this artifact.
- Nothing about other nowhere-true lines can be determined from this artifact.
- Whether the converse (completeness of CP for unsatisfiable F) holds in this project cannot be determined from this file; it is the subject of a different file.
- Nothing about which clause of F serves as the anchor in any particular refutation can be determined from this lemma.
- The size relationship in the other direction (dag size vs CP size) cannot be determined from this file.
- Whether the nonemptiness hypothesis is genuinely necessary for the IsTriDag predicate as defined, or an artefact of the sink construction, cannot be determined from this artifact alone.
- What lower bounds are actually derived from this theorem elsewhere in the project cannot be determined from this file.
- Whether the converse translation (triangle dag to CP derivation) exists elsewhere in the project cannot be determined from this file's theorem bundles.
- Which downstream lower bounds consume triDagFor_of_refutation cannot be determined from this file's theorem bundles.
- Whether the CPComplete area's completeness construction is ever composed with this area's dag translation (refutation existence → dag existence) inside the project cannot be determined from this area's file meanings.
- Nothing about derivations in other proof systems of the project can be determined from this lemma.
- Whether Der is used outside this file cannot be determined from the artifact.
- Nothing beyond this axiom line's derivability can be determined from the artifact.
- Nothing about derivation length growth under repeated der_add can be determined from this lemma (each use adds the two lengths plus one).
- The soundness of the divided line (why it still holds at models) is not proved here; it lives in the CP file's holds_div and cannot be re-derived from this artifact.
- Nothing beyond Boolean axiom lines can be determined from this artifact.
- The identity is stated only for a single inserted literal not already present; a multi-literal closed form cannot be determined from this artifact.
- Nothing about weakening non-clause lines can be determined from this artifact.
- Nothing about nclause for non-finset variable collections can be determined from this artifact.
- Nothing beyond literals on the single outside variable can be determined from this artifact.
- The size of the merged derivation (sum of the branch sizes plus the merge steps) is not stated in the artifact; no size bound can be determined from it.
- No bound on the produced derivation's size is stated or derivable from the artifact alone (the recursion branches on every variable, but sharing between branches is neither asserted nor excluded).
- Whether step can be strengthened to produce derivations of a restricted shape (e.g. tree-like in a formal sense) cannot be determined from this artifact.
- No size bound for the produced refutation is stated in the artifact; the decision-tree shape suggests one but it cannot be determined from the proof text alone.
- No size bound for the refutation produced by complete is stated in this file's theorem bundles; the decision-tree shape suggests one but it cannot be determined from the bundles.
- Whether the Der predicate is used outside this file cannot be determined from this file's theorem bundles.
- Whether the refutations whose existence this area proves are ever fed into the CP area's dag translation inside the project cannot be determined from this area's file meanings.
- Nothing about tree derivations themselves can be determined from this lemma.
- Whether a size-preserving converse (list to tree) exists in the project cannot be determined from this file.
- The exact line count of flatten t relative to the tree's node count is not stated as a separate lemma; it follows the definition but cannot be quoted as a proved bound from this artifact.
- Nothing about refutations not arising from trees can be determined from this artifact.
- Whether the converse (list to tree) construction exists in the project cannot be determined from this file's theorem bundles.
- Whether other areas' systems (resolution in Duplicator.lean, cutting planes in CP) are ever connected to Res(lin) through this bridge cannot be determined from this area's file meanings.
- No area meaning exists for area BW (status: skipped-no-meanings); what it establishes could not be determined.
- No area meaning exists for area BWTri (status: skipped-no-meanings); what it establishes could not be determined.
- How this slice interacts with the rest of PEqualNP beyond Search/Helpers cannot be determined from the area meanings.
- Whether the open converse directions at the area level are closed elsewhere in the project cannot be determined from the area meanings.
