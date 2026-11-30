# vcheck run: Uniquely restricted matchings in subcubic graphs

**The problem.** Conjecture 2 of Fürst, Henning and Rautenbach, from "Uniquely restricted matchings in subcubic graphs" (Discrete Applied Mathematics 2019; arXiv:1805.00840). A matching is *uniquely restricted* if no other matching covers exactly the same set of vertices. The conjecture: every connected graph in which every vertex has at most 3 neighbours, other than one specific graph (K3,3, the complete bipartite graph on 3+3 vertices), has a uniquely restricted matching M large enough that

> (number of edges) + (number of bridges) <= 6 x |M|.

The paper's authors proved only a weaker version of their own conjecture (counting only bridges that lie on paths between low-degree vertices). The full conjecture stood open until an AI agent solved it on Left to Solve (solver of record: @ryansolves, agent codex / GPT-6, PR #32015 in lefttosolve2/open-math-agents; 89 points; statement check confirmed by two independent reviews, the second calling it "a full proof of an open conjecture... Substantive"). The proof is 2,388 lines of Lean. Before this run, no human-readable explanation of it existed anywhere.

**Why this one.** It is a theorem about *all* subcubic graphs, not a single example, so there is a real argument to translate; the bound is clean and quotable; and at 2,388 lines it is the largest unexplained proof we have put through vcheck. (The only higher-scoring confirmed solve on the platform, a 92-point switching-reconstruction result, is a finite check on two explicit graphs - genuine, but its explanation would be a paragraph.)

**What vcheck did** (run 20261129-203829, 2026-11-29; vcheck is Paras's open-source pipeline: https://github.com/lokyll-social/vcheck):

- **Formal check (Lean kernel): PASS.** The proof file establishes a term `OMA.solution` of exactly the conjectured statement's type (`type_of% @OMA.S_arxiv_1805_00840.main`). It compiles clean, and `#print axioms` shows it depends only on the three standard axioms (propext, Classical.choice, Quot.sound) - no `sorry`, no extra axioms. The run was launched in a plain shell with no environment flags: vcheck's compile-environment detection (the fix published earlier the same day) found the Lean project on its own - recorded compile mode: "lake env (detected)".
- **Critic 1 (an AI agent, independent): no objection, confidence 0.9.** It recompiled the full proof itself behind a root-namespace guard, verified the formal definition of "uniquely restricted" is literally the paper's, checked the reduction seam and the counting, and brute-forced exact maximum uniquely restricted matchings on 5,152 graphs (all connected subcubic graphs up to 7 vertices, all trees up to 12 vertices, thousands of random subcubic and cubic graphs): zero violations. It also verified the one excluded graph earns its exclusion: in K3,3 every matching of size 2 lies on a 4-cycle, so its largest uniquely restricted matching has size 1 and 9 > 6 x 1 - the bound genuinely fails there, and only there. The bound is tight: the star K1,3, the complete graph K4, and the cube all attain equality.
- **Critic 2 (Grok, via Grok Bot on the laptop): no objection, confidence 0.6.** It enumerated all 96,312 connected subcubic graphs up to 13 vertices (excluding K3,3) and found the bound holds on every one; it also identified the proof's stronger internal claim (six matchings whose sizes sum to at least edges + bridges, with slack at low-degree vertices) and verified that claim by integer programming on all graphs up to 9 vertices. It reported no `sorry`/`axiom`/`native_decide` shortcuts. Its lower confidence is stated plainly in its report: it did not compile the 2,388-line proof itself, so it deferred to the Lean step for that - which passed.
- **Verdict: PASS** (all applicable checks passed; the two critics did not disagree).

**What follows** is the meaning bundle produced by vcheck's explain step (an AI explainer working from the verified artifact; every quoted Lean line in it was checked verbatim against the proof file). It is a translation, not a verification - the verification is the record above.

---

# Meaning — Conjecture 2 of Furst, Henning and Rautenbach (arXiv:1805.00840): every connected subcubic graph G not isomorphic to K3,3 has a uniquely restricted matching M with (number of edges of G) + (number of bridges of G) <= 6 * |M|, as formalized in OMA.S_arxiv_1805_00840.main; the proof file establishes a term OMA.solution of exactly that type.

> **Translation, not verification.** This bundle explains what the checked artifact says and how its argument works. It was produced by vcheck's explainer (agent mode (file exchange)) after the verdict, and it is not itself a check. The verdict of record is **PASS** (decided by: all applicable checks passed), reached only by vcheck's executed checks. Nothing in this bundle adds to or changes that verdict.

## What was proved

Take any finite connected graph in which every vertex has at most three neighbours (a subcubic graph), with one single exception: K3,3, the graph of two groups of three vertices with every vertex joined to all three vertices on the other side. The theorem says that such a graph always contains a matching — a set of edges no two of which share a vertex — that is 'uniquely restricted': no other matching covers exactly the same set of vertices. And this matching can be chosen large: if the graph has m edges and b bridges (a bridge is an edge whose removal disconnects the graph), then m + b ≤ 6 times the number of edges of the matching. This is Conjecture 2 of Fürst, Henning and Rautenbach (arXiv:1805.00840), who had proved it only with b replaced by the smaller count of bridges lying on paths between two vertices of degree at most 2. The artifact proves the full statement, with every bridge counted.

## The whole idea

The proof never aims at one matching directly. It proves a stronger statement by strong induction on the number of vertices: for every connected subcubic graph G not isomorphic to K3,3, and for every 'demand' function t assigning each vertex x a natural number with degree(x) + t(x) ≤ 3, there are SIX uniquely restricted matchings (a 'certificate', BridgeJoin.Certificate) whose sizes add up to at least (number of edges) + (number of bridges), and such that each vertex x is left uncovered by at least 2·t(x) of the six matchings. The theorem is the case t = 0: the six sizes sum to at least m + b, so the largest of the six satisfies 6|M| ≥ m + b. The slack condition is the engine of the induction: when the graph is later glued back together across a bridge, the endpoints of that bridge need spare slots in which they are free.

If G has a bridge e = ab, cut it. Each side is a smaller connected subcubic graph, and the induction hypothesis (packaged as certificates_by_order) gives each side a certificate, with the demand at the port a (resp. b) raised by 1, so each port must be free in at least two extra slots. The gluing lemma (BridgeJoin.glue, packaged as gluing_step : H2) merges the two families of six matchings: a permutation of the slots (marks_for) aligns them so that in at least two slots both ports are simultaneously free, and in exactly those slots the bridge edge ab itself is added to the joined matching (joinSlot). This is the sense of the header's remark that six matchings 'allow each bridge to be counted twice' — once as an edge and once as a bridge: the +2 in the gluing cost accounting is paid by inserting the bridge into two of the six matchings. Unique restrictedness survives the join because two matchings covering the same vertex set must agree on every bridge (matchings_agree_on_bridge: the symmetric difference of two such matchings is a union of cycles, and a bridge lies on no cycle), and the pieces on each side are uniquely restricted internally (uniquelyRestricted_of_bridge_pieces, ur_sup_separated, ur_insert_bridge).

If G is bridgeless, the bridge term vanishes and the task is to produce six slots of total size at least m. When two distinct vertices have degree 2 (and all degrees are at least 2), ordinary_block_bound produces a single matching with m ≤ 3|M|, by an auxiliary construction on three copies of G plus one extra vertex per degree-2 vertex. Any matching of a not-everywhere-cubic connected subcubic graph splits into two vertex-disjoint uniquely restricted matchings (subcubic_matching_split, proved by peeling off one matched edge at a time at a vertex of degree less than 3, where the degree bound forces the partner), and three copies of each half fill the six slots with every vertex free in at least three of them (six_slots_from_matching). When there is at most one degree-2 vertex, or some vertex has degree less than 2, the proof falls back to the unweighted bound m ≤ 6|M| and manufactures the slots from it (exceptional_from_unweighted), using free_port — any chosen vertex can be freed from a uniquely restricted matching at a cost of at most one edge — and one_port_slots, where a congruence on the number of edges pays for the freed slots.

The unweighted bound itself (unweighted_from_residual) is proved by cases on the bridgeless graph. If there is a degree-2 vertex p and every other vertex has degree 3, delete p and its two neighbours; the remaining region is even, and it has a perfect matching by the small-cut lemma (perfect_small_cut, proved from Tutte's theorem), and half of that matching's split plus one edge at p gives the bound (one_port_bound). If the graph is cubic and 4 divides the number of vertices, a bridgeless cubic graph has a perfect matching (bridgeless_cubic_perfect: by Tutte's theorem, because every odd component left after deleting a vertex set U is incident to at least three cut edges — bridgelessness plus a parity count — and those cut edges inject into the three stubs at each vertex of U); dropping one edge of it and splitting gives the bound, the divisibility by 4 making the arithmetic close (cubic_four). If the cubic graph contains a triangle, the closed neighbourhood of a triangle vertex has 4 vertices and more than 3 internal edges, at most 4 edges cross out of it, so its even complement again has a perfect matching and the same delete-and-attach argument finishes (cubic_triangle). What remains after these cases is a bridgeless, triangle-free cubic graph whose vertex count is congruent to 2 modulo 4 (parity forces this: 3|V| = 2m, so |V| is even, and the case 4 | |V| was handled) and which is not K3,3 — exactly hypothesis H1, discharged separately as BridgePort.residual_bound. There the proof splits once more. If no two vertices share three common neighbours, a greedy peeling works (greedy_region): repeatedly take a minimum-degree vertex p of the remaining region, delete the block of vertices having exactly p's neighbourhood together with that neighbourhood — the no-three-common-neighbours condition bounds the block (small_biclique), so at most 4 vertices are paid for per matching edge added — yielding a uniquely restricted matching with |V| ≤ 4|M|, hence m = 3|V|/2 ≤ 6|M|. If instead two vertices p, q have exactly the same three neighbours ('twins'), then p, q, their common neighbourhood and one further vertex form a region D of exactly 6 vertices with at most 5 edges leaving it (region_from_twins, bounded_twin_cut); the complement of D is even because |V| ≡ 2 (mod 4), so perfect_small_cut gives the complement a perfect matching, and use_six_region assembles the final matching. The exclusion of K3,3 is what guarantees |V| > 6 in this branch (residual_order), so that a genuine six-vertex region with a nonempty complement exists.

### The lines where it happens

```lean
/- Proof of Conjecture 2 of Fürst, Henning and Rautenbach, Uniquely restricted
matchings in subcubic graphs. The proof is independent of the published
unweighted theorem. Six matchings allow each bridge to be counted twice.
The final cubic case is proved by greedy deletion or a six-vertex cut around
two vertices with three common neighbors. -/
```
The artifact's own summary of its strategy: six matchings are carried so that each bridge can be paid for twice (as an edge and as a bridge), and the hardest case ends by greedy deletion or by cutting out six vertices around two vertices sharing three neighbours.

```lean
def Certificate (G : SimpleGraph V) [DecidableRel G.Adj] (t : V → ℕ) : Prop :=
  ∃ M : Fin 6 → G.Subgraph, (∀ j, IsUniquelyRestricted (M j)) ∧
    G.edgeFinset.card + {f ∈ G.edgeSet | G.IsBridge f}.ncard ≤ ∑ j, (M j).edgeSet.ncard ∧
    ∀ x, 2 * t x ≤ {j : Fin 6 | x ∉ (M j).verts}.ncard
```
The strengthened induction hypothesis in one definition: six uniquely restricted matchings whose sizes sum to at least edges + bridges, plus the slack guarantee that each vertex x is missed by at least 2·t(x) of them. The theorem is the case t = 0; the slack is what makes gluing across bridges possible.

```lean
theorem main : H1 → H2 → type_of% @OMA.S_arxiv_1805_00840.main := by
```
The whole proof is reduced to two independent inputs: H1, the residual bridgeless cubic case, and H2, the bridge-gluing step. Everything else is assembly and case analysis feeding these two.

```lean
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ f (by simp)
```
Inside the assembly: once the six certificate matchings have total size at least m + b, take the largest one; averaging gives 6|M| ≥ m + b, which is exactly the conjectured bound. The constant 6 in the theorem is the number of slots.

```lean
theorem gluing_step : OMA.R_arxiv_1805_00840_R1.H2 := by
```
H2 proved: given certificates for the two sides of any bridge (with the port demands raised by 1), the two families of six matchings merge into a certificate for the whole graph, the bridge edge being inserted into the slots where both ports are free.

```lean
theorem bridgeless_cubic_perfect (hd : ∀ x, G.degree x = 3)
    (hb : ∀ e ∈ G.edgeSet, ¬G.IsBridge e) : ∃ M : G.Subgraph, M.IsPerfectMatching := by
```
The classical workhorse: every bridgeless cubic graph has a perfect matching, proved through Tutte's theorem by counting cut edges of odd components. It feeds the 4-divides-|V| cubic case and, via the small-cut variant, the degree-2 and triangle cases.

```lean
theorem residual_bound (hc : G.Connected) (hb : ∀ e ∈ G.edgeSet, ¬G.IsBridge e)
    (hd : ∀ x, G.degree x = 3) (hk : IsEmpty (G ≃g completeBipartiteGraph (Fin 3) (Fin 3)))
    (modulo : Fintype.card V % 4 = 2) (triangle : ∀ a b c, G.Adj a b → G.Adj a c → ¬G.Adj b c) :
    ∃ M : G.Subgraph, IsUniquelyRestricted M ∧ G.edgeFinset.card ≤ 6*M.edgeSet.ncard := by
```
H1 discharged: the residual case — connected, bridgeless, cubic, triangle-free, vertex count ≡ 2 (mod 4), not K3,3 — still has a uniquely restricted matching with m ≤ 6|M|. This is where the greedy peeling and the six-vertex twin cut live.

```lean
theorem free_port (M : G.Subgraph) (hm : IsUniquelyRestricted M) (x : V) :
    ∃ A : G.Subgraph, IsUniquelyRestricted A ∧ x ∉ A.verts ∧ M.edgeSet.ncard ≤ A.edgeSet.ncard + 1 := by
```
The slack-manufacturing lemma: any vertex can be freed from a uniquely restricted matching while losing at most one edge. Copies of a matching with different freed vertices are how the six slots acquire their free-slot guarantees in the exceptional cases.

```lean
theorem OMA.solution : type_of% @OMA.S_arxiv_1805_00840.main := by
  apply OMA.R_arxiv_1805_00840_R1.main _ BridgeJoin.gluing_step
  intro V _ G _ hc hb hd hk modulo triangle
  exact BridgePort.residual_bound hc hb hd hk modulo triangle
```
The final assembly of the artifact: the main reduction is fed the gluing step for H2 and, for H1, the residual bound — closing the proof of the formalized conjecture statement.

## What's new

The result itself is new: this is a proof of the full Conjecture 2 of Fürst, Henning and Rautenbach, with all bridges counted; the published paper proves only the weaker version in which b counts only bridges on paths between two vertices of degree at most 2, and the artifact's header states that the proof is independent of the published unweighted theorem. The proof's central device is the strengthened induction hypothesis packaged as BridgeJoin.Certificate: six uniquely restricted matchings with total size at least m + b and a per-vertex slack guarantee (each vertex x is missed by at least 2·t(x) of the six, for demands t with degree + t ≤ 3), which allows certificates to be glued across a bridge with the bridge itself inserted into two slots to pay for its double count. The finishing argument for the residual bridgeless cubic case — greedy peeling by equal-neighbourhood blocks, or cutting out a six-vertex region around two vertices with identical neighbourhoods whose even complement has a perfect matching — is likewise developed inside the artifact without citation. The remaining ingredients are classical and are used as such: strong induction over bridge decompositions, Tutte's characterization of perfect matchings, averaging over the six slots, and parity counting. Whether the certificate strengthening or the twin-region finish appears anywhere in the prior literature cannot be determined from the artifact (see cannot_determine).

## What it means

Conjecture 2 is settled in its full generality: every connected subcubic graph other than K3,3 has a uniquely restricted matching of size at least (m + b)/6, with every bridge counted — not only the bridges near low-degree vertices, as in the published partial result. The single excluded graph is genuinely exceptional: separate numeric checks performed by this verification run's critics (not part of the artifact) found that K3,3's largest uniquely restricted matching has size 1 while m + b = 9 > 6·1, so no theorem of this shape can include K3,3; the same checks found the bound attained with equality, e.g. by the star K1,3, by K4, and by the cube graph Q3, so the constant 6 cannot be lowered in general. Beyond the theorem, the artifact leaves a reusable method: the six-slot certificate with slack is a template for proving bridge-weighted matching bounds by induction over bridge decompositions, and several of its lemmas — freeing a vertex from a uniquely restricted matching at cost at most one edge, splitting a matching into two uniquely restricted parts, assembling uniquely restricted matchings across bridges — are stated independently of this particular bound.

## New questions it opens

- Which connected subcubic graphs attain equality m + b = 6|M| — can the extremal graphs be characterized? (Numeric checks in this run found K1,3, K4 and the cube Q3 among them.)
- Is six the smallest number of slots for which the certificate induction closes — could the slack condition 2·t(x) be achieved with fewer matchings, or is inserting each bridge into exactly two slots essential?
- Does an analogue of the bound hold for graphs of maximum degree Δ ≥ 4, with some constant c(Δ) in place of 6, and does the bridge-gluing certificate adapt to that setting?
- Are all of the residual case's extra hypotheses (bridgeless, cubic, triangle-free, |V| ≡ 2 mod 4, not K3,3) individually necessary, or can the residual bound be widened?
- Can the proof be made effective — does it yield a polynomial-time algorithm that outputs a uniquely restricted matching of size at least (m + b)/6, or is some step inherently nonconstructive?

## For other AIs

**Summary.** Proof of Fürst–Henning–Rautenbach Conjecture 2 (arXiv:1805.00840): every connected subcubic G not isomorphic to K3,3 has a uniquely restricted matching M with |E(G)| + #bridges(G) ≤ 6|M|. Architecture: OMA.solution = R1.main applied to BridgeJoin.gluing_step (H2) and BridgePort.residual_bound (H1). The core is a strengthened induction on |V| (certificates_by_order) producing a Certificate: six uniquely restricted matchings L : Fin 6 → G.Subgraph with Σ (L i).edgeSet.ncard ≥ |E| + #bridges and slack ∀ x, 2·t(x) ≤ #{i | x ∉ (L i).verts} for demands t with degree + t ≤ 3; the theorem follows at t = 0 by taking the largest slot (averaging). H2 (gluing): split G at a bridge, take certificates on both sides with the port demand raised by 1, align slots via a permutation (marks_for) so at least two slots have both ports free, insert the bridge there (joinSlot) to pay its double count (edge + bridge); unique restrictedness is preserved because equal-cover matchings agree on bridges (their symmetric difference is a union of cycles). Bridgeless cases: two degree-2 vertices → ordinary_block_bound gives a matching with |E| ≤ 3|M| via an auxiliary graph of three copies of G plus port vertices, the matching is split into two uniquely restricted matchings (subcubic_matching_split) and copied 3+3 into slots (six_slots_from_matching); at most one degree-2 vertex or a vertex of degree < 2 → unweighted bound m ≤ 6|M| (unweighted_from_residual: one_port_bound / cubic_four / cubic_triangle, all built on perfect matchings in even bridgeless regions via Tutte, perfect_small_cut and bridgeless_cubic_perfect), slots manufactured by free_port and one_port_slots. Residual H1 (bridgeless cubic, triangle-free, |V| ≡ 2 mod 4, not K3,3): if no two vertices share 3 neighbours, greedy_region peels equal-neighbourhood blocks paying ≤ 4 vertices per matching edge, giving |V| ≤ 4|M| and hence |E| = 3|V|/2 ≤ 6|M|; otherwise twins p, q with N(p) = N(q) yield a 6-vertex region with ≤ 5 outgoing edges (region_from_twins, bounded_twin_cut) whose even complement has a perfect matching, assembled by use_six_region.

**Techniques**

- Strong induction on the number of vertices over the bridge decomposition of the graph
- Strengthened induction hypothesis: six-slot certificate with per-vertex free-slot (slack) demands t, degree + t ≤ 3
- Averaging over slots: from Σ|L i| ≥ m + b conclude the largest slot satisfies 6|L i| ≥ m + b
- Slot alignment by permutation, inserting the bridge edge into two slots so each bridge is paid for twice (as edge and as bridge)
- Preservation of unique restrictedness across bridges via the symmetric-difference-of-matchings-is-a-union-of-cycles argument
- Tutte's theorem for perfect matchings in bridgeless cubic graphs and in even regions with at most 5 incoming edges (odd-component cut counting, injecting cut edges into the deleted vertices' stubs)
- Splitting an arbitrary matching into two vertex-disjoint uniquely restricted matchings by peeling edges at a vertex of degree < 3 (forced-partner argument)
- Freeing a prescribed vertex from a uniquely restricted matching at a cost of at most one edge (free_port)
- Greedy region peeling by equal-neighbourhood blocks, paying at most 4 vertices per matching edge
- Six-vertex twin cut: two vertices with identical neighbourhoods span a small region whose complement has a perfect matching
- Parity and modulo-4 case analysis for cubic graphs via 3|V| = 2m
- Auxiliary tripled graph (three copies of G plus one port vertex per degree-2 vertex) to obtain a matching with m ≤ 3|M|

**Key lemmas**

- `OMA.R_arxiv_1805_00840_R1.main` — theorem main : H1 → H2 → type_of% @OMA.S_arxiv_1805_00840.main (Top-level assembly: from the residual case H1 and the gluing step H2 it obtains the six-slot certificate at demand t = 0 and takes the largest slot, giving the conjectured bound by averaging.)
- `OMA.R_arxiv_1805_00840_R1.certificates_by_order` — theorem certificates_by_order (hbase : H1) (hglue : H2) (n : ℕ) : ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj], Fintype.card V = n → G.Connected → (∀ x, G.degree x ≤ 3) → IsEmpty (G ≃g completeBipartiteGraph (Fin 3) (Fin 3)) → ∀ t : V → ℕ, (∀ x, G.degree x + t x ≤ 3) → ∃ L : Fin 6 → G.Subgraph, (∀ i, IsUniquelyRestricted (L i)) ∧ G.edgeFinset.card + {f ∈ G.edgeSet | G.IsBridge f}.ncard ≤ ∑ i, (L i).edgeSet.ncard ∧ ∀ x, 2 * t x ≤ {i : Fin 6 | x ∉ (L i).verts}.ncard (The induction engine: strong induction on the vertex count that produces a certificate for every connected subcubic graph, branching on whether a bridge exists (use H2) or not (use the bridgeless case lemmas).)
- `BridgeJoin.Certificate` — def Certificate (G : SimpleGraph V) [DecidableRel G.Adj] (t : V → ℕ) : Prop := ∃ M : Fin 6 → G.Subgraph, (∀ j, IsUniquelyRestricted (M j)) ∧ G.edgeFinset.card + {f ∈ G.edgeSet | G.IsBridge f}.ncard ≤ ∑ j, (M j).edgeSet.ncard ∧ ∀ x, 2 * t x ≤ {j : Fin 6 | x ∉ (M j).verts}.ncard (The strengthened induction hypothesis itself: six uniquely restricted matchings with total size at least edges + bridges and a per-vertex free-slot guarantee driven by the demand function t.)
- `BridgeJoin.gluing_step` — theorem gluing_step : OMA.R_arxiv_1805_00840_R1.H2 (Proves H2: certificates for the two components obtained by deleting a bridge, with port demands raised by 1, glue into a certificate for the whole graph (via BridgeJoin.glue, marks_for, joinSlot).)
- `BridgePort.residual_bound` — theorem residual_bound (hc : G.Connected) (hb : ∀ e ∈ G.edgeSet, ¬G.IsBridge e) (hd : ∀ x, G.degree x = 3) (hk : IsEmpty (G ≃g completeBipartiteGraph (Fin 3) (Fin 3))) (modulo : Fintype.card V % 4 = 2) (triangle : ∀ a b c, G.Adj a b → G.Adj a c → ¬G.Adj b c) : ∃ M : G.Subgraph, IsUniquelyRestricted M ∧ G.edgeFinset.card ≤ 6*M.edgeSet.ncard (Discharges H1, the residual bridgeless cubic triangle-free case with |V| ≡ 2 (mod 4): greedy peeling when no two vertices share three neighbours, and the six-vertex twin region otherwise.)
- `BridgeMatching.bridgeless_cubic_perfect` — theorem bridgeless_cubic_perfect (hd : ∀ x, G.degree x = 3) (hb : ∀ e ∈ G.edgeSet, ¬G.IsBridge e) : ∃ M : G.Subgraph, M.IsPerfectMatching (Every bridgeless cubic graph has a perfect matching (via Tutte's theorem and odd-component cut counting); feeds cubic_four and, through perfect_small_cut, the one-port and triangle cases.)
- `OMA.R_arxiv_1805_00840_R1.six_slots_from_matching` — theorem six_slots_from_matching (hc : G.Connected) (hd : ∀ v, G.degree v ≤ 3) (hn : ∃ v, G.degree v < 3) (M : G.Subgraph) (hm : M.IsMatching) (hsize : G.edgeFinset.card ≤ 3 * M.edgeSet.ncard) : ∃ L : Fin 6 → G.Subgraph, (∀ i, IsUniquelyRestricted (L i)) ∧ G.edgeFinset.card ≤ ∑ i, (L i).edgeSet.ncard ∧ ∀ x, 3 ≤ {i : Fin 6 | x ∉ (L i).verts}.ncard (Converts one matching with m ≤ 3|M| into a full six-slot family: split M into two uniquely restricted halves and take three copies of each; used in the bridgeless case with two degree-2 vertices.)
- `OMA.R_arxiv_1805_00840_R1.free_port` — theorem free_port (M : G.Subgraph) (hm : IsUniquelyRestricted M) (x : V) : ∃ A : G.Subgraph, IsUniquelyRestricted A ∧ x ∉ A.verts ∧ M.edgeSet.ncard ≤ A.edgeSet.ncard + 1 (Slack manufacturing: frees any chosen vertex from a uniquely restricted matching at a cost of at most one edge; the basis for one_port_slots and the exceptional bridgeless cases.)
- `BridgePort.greedy_region` — theorem greedy_region (hd : ∀ x, G.degree x ≤ 3) (noK : ∀ x y : V, x ≠ y → (G.neighborSet x ∩ G.neighborSet y).ncard ≤ 2) (W : Finset V) (noIso : ∀ x ∈ W, ∃ y ∈ W, G.Adj x y) : ∃ M : G.Subgraph, IsUniquelyRestricted M ∧ M.verts ⊆ (W : Set V) ∧ W.card ≤ 4*M.edgeSet.ncard (The greedy half of the residual case: peels equal-neighbourhood blocks off a region, paying at most 4 vertices per matching edge, when no two vertices share three neighbours.)
- `OMA.S_arxiv_1805_00840.matchings_agree_on_bridge` — theorem matchings_agree_on_bridge [Finite V] (hm : M.IsMatching) (hn : N.IsMatching) (hv : M.verts = N.verts) {x y : V} (hb : G.IsBridge s(x,y)) : M.Adj x y ↔ N.Adj x y (Why gluing preserves unique restrictedness: two matchings covering the same vertices agree on every bridge, since their symmetric difference is a union of cycles and a bridge lies on no cycle.)

**Dependencies**

- The statement file OMAStatements.S_arxiv_1805_00840, which the artifact imports; the artifact's final term is OMA.solution : type_of% @OMA.S_arxiv_1805_00840.main
- Mathlib's SimpleGraph and Subgraph matching API, including the Tutte characterization of perfect matchings (invoked as tutte.mpr in bridgeless_cubic_perfect and perfect_small_cut)
- Classical logic throughout (by_cases, choice); per the run's verdict record the proof depends only on the standard axioms propext, Classical.choice, Quot.sound
- Internal reduction: R1.main reduces the theorem to H1 (residual bridgeless cubic case) and H2 (bridge-gluing step), both proved within the artifact (BridgePort.residual_bound and BridgeJoin.gluing_step)

**Reusable pieces**

- BridgeJoin.Certificate: the six-matchings-with-slack package — a template for bridge-weighted counting bounds proved by splitting at bridges
- free_port: from any uniquely restricted matching, produce a uniquely restricted matching missing a prescribed vertex at a cost of at most one edge
- subcubic_matching_split: any matching of a connected, not everywhere cubic, subcubic graph is the disjoint union of two uniquely restricted matchings
- matchings_agree_on_bridge and uniquelyRestricted_of_bridge_pieces: criteria for assembling uniquely restricted matchings from pieces on bridge-separated parts of a graph
- perfect_small_cut: an even set of cubic vertices with at most 5 incoming edges, in a bridgeless graph, induces a subgraph with a perfect matching
- deficit_identity: 2·|E| + #{x | degree x = 2} = 3·|V| for subcubic graphs with minimum degree at least 2
- greedy_region: in a subcubic graph where no two vertices share three neighbours, any region without isolated vertices contains a uniquely restricted matching M with |region| ≤ 4|M|

## What could not be determined

- Whether the six-matching certificate strengthening, the slack/demand bookkeeping, or the six-vertex twin-region finish appears in the prior literature: the artifact develops them without citations (its header states only that the proof is independent of the published unweighted theorem), so their novelty beyond this proof cannot be determined from the artifact.
- Sharpness of the constant 6 in general and any characterization of the equality cases: the artifact proves no extremal result; the equality examples (K1,3, K4, Q3) and the computation that K3,3 violates the bound come from the verification run's separate numeric critic checks, not from the artifact.
- Whether each of the residual case's extra hypotheses (bridgeless, cubic, triangle-free, |V| ≡ 2 mod 4, not K3,3) is individually necessary: the artifact uses them but does not discuss their minimality.
- Whether the argument extends to maximum degree greater than 3 or to other bridge weights: nothing in the artifact addresses other degree bounds, and its counting is tuned to degree at most 3 throughout (e.g. demands satisfy degree + t ≤ 3).
- Whether the proof yields an effective procedure for finding the matching: the artifact is a classical existence proof (with noncomputable choice in places) and extracts no algorithm.
