# Area meaning — CP

> **Translation, not verification.** This area meaning was rolled up by vcheck's roll-up explainer (agent mode (file exchange)) from the file meanings beneath it ONLY - the explainer never saw anything beneath that level. It is not itself a check and it does not add to or change any verdict: the verdicts of record come only from the project check's executed compiles.

## What this area establishes

The CP area — the single explained file CP/TriDag.lean — establishes the soundness of cutting planes and the translation of CP derivations into triangle dags. Every CP line's falsified set is a triangle for every variable split; the clause encoding is faithful; the Boolean axioms and the addition, multiplication and division rules are pointwise sound; whole derivations are therefore sound; a refutable formula is nonempty; the falsified sets of a derivation's lines form a triangle dag; and a CP refutation yields a triangle dag solving the search problem for the formula, one node per line.

## How the pieces chain

Two chains converge on the final corollary. The soundness chain assembles the six pointwise lemmas by induction over the derivation predicate into holds_of_derivation, which with the nowhere-true 0 ≥ 1 line gives nonempty_of_refutation. The dag chain uses fals_isTri for the nodes, clause falsity and emptiness for the sinks, and the contrapositives of the three rule-soundness lemmas for the splits, giving triDag_of_derivation; triDagFor_of_refutation combines it with nonemptiness and the universal last node.

## What it hands on

The CP area hands on: a packaged refutation-to-dag interface (IsCPRefutation → IsTriDagFor at identity size) through which triangle-dag lower bounds would transfer to CP refutation size, and the reusable soundness lemma holds_of_derivation.

## New questions it opens

- Does the project prove the converse translation (triangle dags to CP derivations), and at what size cost?
- Which triangle-dag lower bounds, if any, consume this area's corollary downstream?

## For other AIs

**Summary.** The CP area proves CP soundness pointwise and assembles it into the Hrubeš–Pudlák / Sokolov translation: CP refutations become triangle dags for the search problem, node for line.

**Key files**

- `CP/TriDag.lean` — the area's only explained file: pointwise soundness, derivation soundness, and the dag construction

**Dependencies between files**

- `CP/TriDag.lean` depends on `the project's SearchCP and ProofComplexity definitions (CPLine, IsCPDerivation, IsTriDag) — outside this run's explained files`

## What could not be determined

Propagated mechanically from the file meanings beneath this area (plus any the roll-up itself added) - never laundered away by summarising:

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
