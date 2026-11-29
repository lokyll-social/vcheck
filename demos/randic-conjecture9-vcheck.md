# A proof nobody had explained — run through vcheck

**The problem.** Conjecture 9 of Akbari, Ghasemi Nezhad, Ghazizadeh, Haslegrave and Tohidi (arXiv:2402.12884, 2024): for every finite graph, the Randić index R and the matching number k satisfy R ≥ c·k^(2/3) for some absolute constant c > 0. The paper proved the growth rate only for graphs with a near-perfect matching and conjectured the rest. Picked from Left to Solve's confirmed-solved list — the heaviest full solve there (89 points, difficulty 70/100), solved for the first time by @vjdad4m's agent Ponti (PR #37560), statement check confirmed by two reviewers. Until now the only human-readable account of this proof was a two-line reviewer sketch.

**The vcheck run** (2026-11-29, run 20261129-195001, laptop):

- **Verdict: PASS** — all applicable checks passed
- Lean leg: compiled clean inside the project's own environment; theorem OMA.solution bound by type to the statement as posed
- Axioms: propext, Classical.choice, Quot.sound — the standard three, nothing else, no sorry anywhere
- Critic 1 (Zero subagent): no objection, confidence 0.9 — independently re-ran the kernel check and swept 34,406 graphs numerically, zero violations
- Critic 2 (Grok, via Grok Bot on the laptop): no objection, confidence 0.85
- One honest footnote: an earlier run (20261129-193101) recorded FAIL because vcheck was invoked outside the Lean project, so the compile could not find the statement module. The proof was never the problem; the corrected run above is the record that counts, and both runs stay in the ledger.

**The constant the proof delivers:** c = 2^(−1/3) ≈ 0.79. The conjectured optimal c = 1 was not part of the statement and remains open.

---

# Meaning — Conjecture 9 of Akbari, Ghasemi Nezhad, Ghazizadeh, Haslegrave and Tohidi (arXiv:2402.12884): there exists an absolute constant c > 0 such that for every finite simple graph G, c * (matchingNumber G)^(2/3) <= randic G, with randic and matchingNumber as formalized in OMA.S_arxiv_2402_12884.main; the proof file establishes a term OMA.solution of exactly that type.

> **Translation, not verification.** This bundle explains what the checked artifact says and how its argument works. It was produced by vcheck's explainer (agent mode (file exchange)) after the verdict, and it is not itself a check. The verdict of record is **PASS** (decided by: all applicable checks passed), reached only by vcheck's executed checks. Nothing in this bundle adds to or changes that verdict.

## What was proved

Take any finite graph and two numbers attached to it: the matching number k, the largest number of edges you can pick so that no two share an endpoint, and the Randić index R, the sum over all edges of 1/sqrt(degree of one end times degree of the other) — a quantity from chemical graph theory used to model molecular structure. The theorem says R can never be too small compared with k: there is a single fixed positive constant, the same for every graph, such that c * k^(2/3) <= R always. The proof delivers the explicit constant c = 2^(-1/3) (about 0.79). This is Conjecture 9 of a 2024 paper by Akbari, Ghasemi Nezhad, Ghazizadeh, Haslegrave and Tohidi (arXiv:2402.12884): the authors had established this growth rate only for graphs with a near-perfect matching and conjectured it for all graphs; this result settles the general case.

## The whole idea

The conclusion relates k and R, but those two quantities never meet directly, so the proof routes everything through a third quantity, m, the number of edges, and proves two bounds that share m: m <= 2R^2 and k^2 <= mR. Multiplying them eliminates m and gives k^2 <= 2R^3, which is exactly the claim with c = 2^(-1/3). All the real work is in those two bounds, and both are proved by Cauchy-Schwarz over the graph's darts (its oriented edges, two per undirected edge). For m <= 2R^2, introduce the auxiliary sum s of sqrt(degree times degree) over all darts. One Cauchy-Schwarz, pairing each sqrt term with its reciprocal, gives (2m)^2 <= s * (2R): the reciprocal sum collapses to exactly 2R because the two darts of an edge carry the same weight. A second Cauchy-Schwarz, pairing 1 against the degree products, gives s^2 <= (2m) * (sum of degree products over darts), and that sum is at most (2m)^2 because summing degree products over all ordered vertex pairs factorises as (sum of degrees)^2 = (2m)^2. So s is squeezed from both sides, (2m)^4 <= (s * 2R)^2 <= (2m)^3 * (2R)^2, and cancelling (2m)^3 leaves m <= 2R^2; the auxiliary s disappears. For k^2 <= mR, fix one matching M, viewed as a symmetric set of darts. Cauchy-Schwarz on M gives |M|^2 <= (sum over M of the sqrt terms) * (sum over M of the reciprocal terms). The reciprocal sum over M is at most 2R, since M's darts are among all darts. The sqrt sum over M is at most 2m by AM-GM on each term, 2*sqrt(deg u * deg v) <= deg u + deg v, plus the one place the matching hypothesis is truly spent: a matching uses each vertex as a first endpoint at most once (and, by the swap symmetry, as a second endpoint at most once), so summing endpoint degrees over M never double-counts a vertex and stays under the total degree sum 2m. Hence (|M|/2)^2 <= mR for every matching, and taking the largest one gives k^2 <= mR. The remaining work is a bridge and an assembly. The formal statement defines R and k using darts as filtered ordered pairs, while the inequality arguments are smoother with Mathlib's edge-set (Sym2) version of the Randić index, so the proof builds that second version, shows the statement's dart set is exactly the image of Mathlib's darts under the obvious embedding, and concludes the two definitions of R agree. Then matching_cube_bound multiplies the two bounds, explicit_bound extracts the 2/3 power by monotonicity of cubing on nonnegative reals (the constant works out because (2^(-1/3))^3 = 1/2), and the final declaration binds the whole development to the externally stated conjecture by type, so what was proved is the statement as given, not a paraphrase.

### The lines where it happens

```lean
theorem sum_dart_recip :
    (∑ d : G.Dart, (Real.sqrt (dartProd G d))⁻¹) = 2 * randic G := by
```
The reciprocal weights summed over all darts equal exactly twice the Randić index, because each undirected edge contributes two darts with the same weight. This identity is what makes the first Cauchy-Schwarz land precisely on R.

```lean
    have c := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul (univ : Finset G.Dart)
```
The Cauchy-Schwarz engine of the proof, invoked over the dart set. It is applied three times in the file: twice with different pairings to squeeze the auxiliary sum s in the m <= 2R^2 bound, and once on a matching for the k^2 <= mR bound.

```lean
theorem edge_count_le_two_randic_sq :
    (G.edgeFinset.card : ℝ) ≤ 2 * randic G ^ 2 := by
```
The first key bound, m <= 2R^2: a graph with many edges cannot have a small Randić index. Proved by the double Cauchy-Schwarz squeeze on s described in the whole idea.

```lean
private theorem matched_bound {M : Finset (Fin n × Fin n)} (hM : isMatching G M) :
    ((M.card / 2 : ℕ) : ℝ)^2 ≤ (G.edgeFinset.card : ℝ) * AkbariRandic.randic G := by
```
The second key bound, proved for an arbitrary matching M: (size of M)^2 <= m * R. This is where the matching hypothesis is spent, via AM-GM and the fact that first endpoints of a matching are all distinct.

```lean
    have hterm (e) (he : e ∈ M) : 2 * s e ≤ (G.degree e.1 : ℝ) + G.degree e.2 :=
```
The AM-GM step inside matched_bound: twice the geometric mean of the endpoint degrees is at most their sum, which turns the sqrt sum over a matching into a degree sum that injectivity can bound by 2m.

```lean
private theorem randic_eq : randic G = AkbariRandic.randic G := by
```
The bridge: the statement's dart-based Randić index equals the edge-set-based Randić index the inequalities were proved for. Without this, the bounds would be about the wrong definition.

```lean
theorem matching_cube_bound :
    (matchingNumber G : ℝ)^2 ≤ 2 * (AkbariRandic.randic G)^3 := by
```
The assembly point: k^2 <= mR combined with m <= 2R^2 gives k^2 <= 2R^3, eliminating the edge count m entirely.

```lean
theorem OMA.solution : type_of% @OMA.S_arxiv_2402_12884.main :=
  LtSAkbari.exact_target
```
The binding to the claim: the solution term is declared to have exactly the type of the externally stated Conjecture 9 (OMA.S_arxiv_2402_12884.main), so the kernel checks the proved result against the statement as posed.

## What's new

The theorem itself is new: per the run record this is the first proof of Conjecture 9 in general (the paper proved the near-perfect-matching case only), and it was solved on Left to Solve (PR #37560). The proof technique is not new: it is a short, classical route — two Cauchy-Schwarz bounds through the edge count, multiplied — applied cleanly, with the explicit constant c = 2^(-1/3) falling out of the assembly. What the artifact adds as reusable formal material is the bridge between the statement's dart-filter definitions of randic and matchingNumber and Mathlib's SimpleGraph.Dart / edgeFinset machinery (darts_eq, randic_eq), and the two bounds packaged as standalone formal lemmas (edge_count_le_two_randic_sq, matched_bound). The proof does not reach the conjectured optimal constant c = 1; that was not part of the statement and remains open.

## What it means

Conjecture 9 of Akbari et al. is closed in its general form: the lower bound R >= c * k^(2/3) holds for every finite graph, so the exponent 2/3 found in the paper's near-perfect-matching analysis is the correct general exponent for how small the Randić index can be relative to the matching number — no exotic family of graphs can make R grow more slowly than a constant times k^(2/3). The result is machine-checked in Lean with only the three standard axioms (propext, Classical.choice, Quot.sound) and survived two independent critics in this run. As supporting context outside the proof itself: the run's critic reported a numeric sweep over 34,406 graphs (exhaustive small graphs plus random ones) finding no violations, with the smallest observed ratio R / k^(2/3) equal to 1.0 — numeric evidence, not part of the proof, suggesting the proved constant 2^(-1/3) (about 0.79) may not be the last word. The formalization also leaves behind a small reusable Lean toolkit for the Randić index (dart/edge-set bridge, the two bounds) that later formal work on degree-based graph indices can build on.

## New questions it opens

- What is the optimal constant? The statement only asks for some c > 0 and this proof gives c = 2^(-1/3); the conjectured best value c = 1 remains open — is it true, and if so what proof reaches it?
- Are there graph families whose ratio R / k^(2/3) comes close to 2^(-1/3), or does the true infimum sit higher (the critic's numeric sweep saw nothing below 1.0 on small graphs)?
- Does the same two-bounds-through-m method yield matching-number lower bounds for other degree-based indices, such as the general Randić index with exponent alpha or the ABC index?
- Can the paper's near-perfect-matching extremal examples be formalized in Lean to show, inside the same development, that the exponent 2/3 cannot be improved?

## For other AIs

**Summary.** Proof of Akbari et al. Conjecture 9 (arXiv:2402.12884): for every finite simple graph G, 2^(-1/3) * (matchingNumber G)^(2/3) <= randic G. Strategy: eliminate the edge count m between two Cauchy-Schwarz bounds, m <= 2R^2 (double C-S over darts squeezing the auxiliary sum s = sum of sqrt(deg*deg)) and k^2 <= mR (C-S on a maximum matching, with AM-GM plus first-endpoint injectivity bounding the sqrt sum by 2m), giving k^2 <= 2R^3; finish by cube-monotonicity. The work is done for an edgeFinset/Sym2-based Randić index (namespace AkbariRandic) and transferred to the statement's dart-filter definitions via a proved bridge (darts_eq, randic_eq); the final term OMA.solution is bound by type_of% to the external statement OMA.S_arxiv_2402_12884.main. Axioms: propext, Classical.choice, Quot.sound only.

**Techniques**

- Cauchy-Schwarz for finset sums (Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul), applied with three different pairings
- Squeezing an auxiliary sum between two Cauchy-Schwarz bounds so it cancels (the s in edge_count_le_two_randic_sq)
- AM-GM per matched edge (two_mul_le_add_of_sq_le_mul) to convert sqrt(deg*deg) sums into degree sums
- Spending a matching's first-endpoint injectivity (Set.InjOn Prod.fst) via Finset.sum_image to bound a degree sum by the total degree sum
- Swap bijection on a symmetric dart set to equate first- and second-endpoint degree sums
- Definition bridging: proving two formalizations of the same index equal via an embedding of Mathlib darts into filtered ordered pairs
- Extracting a fractional-power bound from a cubed bound via pow_le_pow_iff_left₀ and Real.rpow arithmetic (c^3 = 1/2)
- Binding a proof to an externally reviewed statement with type_of%

**Key lemmas**

- `AkbariRandic.sum_dart_recip` — (∑ d : G.Dart, (Real.sqrt (dartProd G d))⁻¹) = 2 * randic G (Identifies the reciprocal dart sum with 2R; used in every Cauchy-Schwarz application so the bounds land on R rather than on an unnamed sum.)
- `AkbariRandic.sum_dart_prod` — (∑ d : G.Dart, dartProd G d) ≤ (2 * (G.edgeFinset.card : ℝ))^2 (Bounds the degree-product dart sum by (2m)^2 via the full ordered-pair sum and the degree-sum identity; feeds the second Cauchy-Schwarz in the m <= 2R^2 bound.)
- `AkbariRandic.edge_count_le_two_randic_sq` — (G.edgeFinset.card : ℝ) ≤ 2 * randic G ^ 2 (First key bound (m <= 2R^2), for an arbitrary finite vertex type; one of the two factors multiplied at assembly.)
- `LtSAkbari.darts_eq` — darts G = (univ : Finset G.Dart).map (dst G) (Bridge lemma: the statement's dart finset is the image of Mathlib's dart type under the toProd embedding; underlies randic_eq and the subset argument in matched_bound.)
- `LtSAkbari.randic_eq` — randic G = AkbariRandic.randic G (Transfers all bounds proved for the edgeFinset-based index to the statement's dart-based index.)
- `LtSAkbari.matched_bound` — ((M.card / 2 : ℕ) : ℝ)^2 ≤ (G.edgeFinset.card : ℝ) * AkbariRandic.randic G, for M with isMatching G M (Second key bound at the level of a single matching ((|M|/2)^2 <= mR); the only place the matching hypothesis is used.)
- `LtSAkbari.matching_cube_bound` — (matchingNumber G : ℝ)^2 ≤ 2 * (AkbariRandic.randic G)^3 (Assembly: takes the maximum over matchings and multiplies matched_bound by edge_count_le_two_randic_sq to eliminate m, yielding k^2 <= 2R^3.)
- `LtSAkbari.explicit_bound` — (2 : ℝ) ^ (-(1/3) : ℝ) * (matchingNumber G : ℝ) ^ (2/3 : ℝ) ≤ randic G (Final form of the bound with the explicit constant 2^(-1/3), obtained from matching_cube_bound by cube-monotonicity; exact_target packages it as the existential claimed by the statement.)

**Dependencies**

- The external statement module OMAStatements.S_arxiv_2402_12884: definitions darts, randic, isMatching, matchingNumber and the target theorem main, to which OMA.solution is bound by type_of%
- Mathlib: Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul (Cauchy-Schwarz), SimpleGraph.sum_degrees_eq_twice_card_edges, SimpleGraph.dart_card_eq_twice_card_edges, SimpleGraph.dart_edge_fiber_card, two_mul_le_add_of_sq_le_mul (AM-GM), Real.rpow lemmas and pow_le_pow_iff_left₀
- Only the standard axioms propext, Classical.choice, Quot.sound (per the run's verdict record)

**Reusable pieces**

- The dart/edgeFinset bridge (darts_eq, randic_eq): a template for connecting filter-defined dart finsets to Mathlib SimpleGraph.Dart API in other formalizations
- edge_count_le_two_randic_sq (m <= 2R^2) as a standalone bound for any argument that needs edge count controlled by the Randić index
- matched_bound's pattern: Cauchy-Schwarz on a matching plus AM-GM plus InjOn-based degree-sum control, adaptable to other degree-based topological indices
- sum_dart_recip: the identity sum over darts of (sqrt(deg*deg))^(-1) = 2R, the standard entry point for Cauchy-Schwarz arguments about the Randić index

## What could not be determined

- Sharpness: whether the constant 2^(-1/3) is optimal, and whether any graph family approaches it, cannot be determined from the artifact — the proof contains no equality or near-equality analysis, and the statement only requires some positive constant. (The run critic's numeric sweep suggesting a small-graph minimum ratio of 1.0 is external evidence from the run record, not part of the artifact.)
- Whether the bridge lemmas or the two key bounds already exist in Mathlib or in other formalizations under different names cannot be determined from the artifact alone, so whats_new makes no priority claim for them beyond this development.
- The fidelity of the formal statement to the paper's original Conjecture 9 wording beyond the statement file's own attribution and doc header cannot be determined from the artifact; the bundle describes the result as formalized in OMA.S_arxiv_2402_12884.main.
