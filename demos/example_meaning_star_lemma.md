# Meaning — Star counting lemma (left center): any fan-in-2 AND/OR circuit (IsAO2) computing the incidence function of a star edge set E (edges in Fin a x Fin b, all sharing the first coordinate i0) has E.card <= C.size. The file star-lemma.lean proves star_card_le_size_left in full, with no sorry.

> **Translation, not verification.** This bundle explains what the checked artifact says and how its argument works. It was produced by vcheck's explainer (agent mode (file exchange)) after the verdict, and it is not itself a check. The verdict of record is **PASS** (decided by: all applicable checks passed), reached only by vcheck's executed checks. Nothing in this bundle adds to or changes that verdict.

## What was proved

Take a Boolean circuit built only from AND and OR gates, where every gate reads exactly two wires (the file calls such a circuit IsAO2). The circuit has a+b input wires: a on the left, b on the right. Fix a set E of pairs (i, j) — think of them as edges between left input i and right input j — and consider the function that answers 'true' exactly when at least one edge has both of its endpoint inputs switched on. That is the incidence function of E. Now suppose E is a star: every edge starts at the same left input i0, and the edges differ only in which right input they reach. The theorem (star_card_le_size_left) says: any such circuit computing the star's incidence function has at least as many gates as the star has edges — E.card ≤ C.size. A mirror-image theorem in the same file (star_card_le_size_right) proves the same bound when all edges end at one shared right input instead.

## The whole idea

The proof is a counting squeeze: it finds E.card + 1 distinct input wires that the output is forced to depend on, and then shows the output of a size-s circuit can depend on at most s + 1 input wires. Three moves.

Move 1 — every edge of the star makes one more input wire essential. Call an input wire essential for a function if flipping that one wire, on some input, flips the answer (the file's `ess`). For the star's incidence function, the centre wire i0 is essential: turn on i0 and any one leaf j that shares an edge with it, and the answer is true; flip i0 off and no edge can have both ends on — every edge starts at i0 — so the answer drops to false. Each leaf wire j that appears in an edge (i0, j) is essential too: with i0 on and all other leaves off, leaf j alone decides the answer. The file proves these as ess_incFun_center_left and ess_incFun_leaf_left by writing down the witnessing input explicitly and checking both flips; the symmetric pair ess_incFun_leaf_right / ess_incFun_center_right covers the right-star version.

Move 2 — an essential wire cannot hide: it must lie in the output's dependency set. The file computes, for every wire, the set dep of input wires its value can depend on, by sweeping the gate list once and unioning the dependency sets of each gate's inputs (depAux / depSets). The bridge lemma essential_mem_dep says any input wire that is essential for the function the circuit computes belongs to dep of the output wire. It is proved by contraposition: the companion lemma wires_getD_eq_of_agree shows that two inputs which agree on dep(output) produce the same output, so a wire outside dep(output) could be flipped without ever changing the answer — it would not be essential.

Move 3 — the dependency set of the output is small, and fan-in 2 is the reason. dep_card_le bounds it: |dep(output)| ≤ C.size + 1. The counting there is the subtlest step. Take S = anc(output) ∪ dep(output) — the output's gate-ancestors together with its input dependencies; the two parts are disjoint because ancestors are gate wires (index ≥ n) and dependencies are input wires (index < n). Every wire in S except the output itself must arrive as an input of some ancestor gate (parent_dep / parent_anc), and every gate has exactly two input slots, so |S| − 1 ≤ 2·|anc(output)|. Ancestors are gate wires, at most one per gate, so |anc(output)| ≤ C.size. Solving the two inequalities gives |dep(output)| ≤ |anc(output)| + 1 ≤ C.size + 1.

The main theorem then assembles the squeeze. Let W be the set of input wires consisting of the centre wire together with all the leaf wires, one per edge. The centre sits on the left bank and the leaves on the right bank, so they never collide (castAdd_ne_natAdd), and distinct edges give distinct leaves (natAdd_inj, using that all edges share i0); hence |W| = E.card + 1 exactly (hWcard). By Moves 1 and 2 every wire of W lies in dep(output), so E.card + 1 = |W| ≤ |dep(output)| ≤ C.size + 1 by Move 3 — and omega cancels the +1 on both sides: E.card ≤ C.size.

### The lines where it happens

```lean
def ess {n : ℕ} (f : (Fin n → Bool) → Bool) (w : Fin n) : Prop :=
  ∃ x, f (Function.update x w (!x w)) ≠ f x
```
The definition the whole count rests on: a wire is essential if some input exists where flipping just that wire flips the function's answer.

```lean
theorem essential_mem_dep {n : ℕ} {C : Circuit} (hAO : IsAO2 n C) {w : Fin n}
    (hess : ess (circuitFun n C) w) : w.val ∈ dep n C C.output := by
```
Move 2, the bridge: essentiality of an input wire forces it into the output's dependency set. Without this, the essential wires counted in Move 1 could not be charged against the circuit.

```lean
theorem dep_card_le {n : ℕ} {C : Circuit} (hAO : IsAO2 n C) :
    (dep n C C.output).card ≤ C.size + 1 := by
```
Move 3: the output's dependency set has at most size + 1 elements. Its proof is the gate-slot count — every depended-on wire occupies one of the two input slots of an ancestor gate.

```lean
    set W : Finset (Fin (a + b)) := {Fin.castAdd b i₀} ∪ E.image (fun e => Fin.natAdd a e.2)
```
The witness set in the main theorem: the centre wire (left bank, via castAdd) together with one leaf wire per edge (right bank, via natAdd).

```lean
    have hWcard : W.card = E.card + 1 := by
```
The witness set has exactly one more element than the star has edges — the centre plus the leaves, with no collisions. This is the left side of the squeeze.

```lean
    rw [Finset.card_image_of_injective _ Fin.val_injective] at hle
    have hdep := dep_card_le hAO
    omega
```
The finish: |W| ≤ |dep(output)| (every witness wire is essential, hence depended-on) chained against dep_card_le's |dep(output)| ≤ size + 1; omega cancels the +1 and leaves E.card ≤ C.size.

## What's new

What is new here is local to this project, and the file itself shows it: a dependency-set API for the project's circuit model (dep and anc, computed by one sweep of the gate list, with append, stability and membership lemmas), the essentiality bridge essential_mem_dep, the slot-counting bound dep_card_le, and the two star counting lemmas assembled from them — all stated against the exact incidence-function form the L-meta-8949 desk uses. The underlying mathematical idea — bound a circuit below by counting the input wires its output must depend on, one essential wire per star edge — is a classical dependency/sensitivity counting argument, not a new technique, and no novelty beyond the formalisation is claimed: the value is that the argument now exists in full, machine-checked detail inside the fleet's own definitions, ready to be cited by the larger L-meta-8949 proof.

## What it means

For the L-meta-8949 attack, this closes the star case: if the target behaviour contains a k-edge star of this incidence form, no fan-in-2 AND/OR circuit with fewer than k gates can compute it, so a purported small circuit is excluded on that ground alone. More broadly, the file turns an informal intuition — a circuit must spend gates to watch inputs — into two reusable facts about this circuit model: the essential inputs of whatever function a circuit computes are bounded by circuit size plus one (via essential_mem_dep and dep_card_le together), and the dependency machinery behind that bound is independent of the star shape. It closes off one escape route for small circuits. It does not by itself prove the parent L-meta-8949 statement, and nothing in this file speaks to other gate sets or other fan-in.

## New questions it opens

- Does the same counting give a bound for a matching or a double star — edges with distinct centres — where the witness set is no longer one centre plus its leaves and leaf wires can be shared between centres?
- Can dep_card_le be sharpened from C.size + 1 to C.size when the output wire is a gate wire, removing the +1 slack the main theorem currently has to cancel?
- Which parts of IsAO2 does the argument actually use? The proof destructures it into an AND/OR-only condition, a reads-back condition and the fan-in-2 condition — does the slot count generalise to fan-in k, giving |dep(output)| ≤ (k − 1)·C.size + 1?
- Can the dep/anc sweep machinery be carried over to the remaining L-meta-8949 cases (the funnel leaves), or is some part of it specific to the incidence-function shape?

## For other AIs

**Summary.** Counting lower bound for fan-in-2 AND/OR circuits (IsAO2) in the PEqualNP circuit model. Define dep(w), the set of input wires wire w depends on, and anc(w), its gate-wire ancestors, both computed by a single sweep over the gate list (depAux/ancAux with append/stability lemmas). An input wire essential for the computed function (ess: flipping it somewhere flips the output) must lie in dep(output) — essential_mem_dep, by contraposition through wires_getD_eq_of_agree (inputs agreeing on dep(output) give equal outputs). dep_card_le bounds |dep(output)| ≤ C.size + 1 by slot counting: anc(output) and dep(output) are disjoint, every element of their union except the output itself is an input slot of an ancestor gate, each gate has exactly 2 inputs, and |anc(output)| ≤ C.size. For the incidence function incFun E of a left star E (all edges share first coordinate i0), the centre wire Fin.castAdd b i0 and every leaf wire Fin.natAdd a e.2 are essential (explicit two-point witnesses, ess_incFun_center_left / ess_incFun_leaf_left); these E.card + 1 wires are pairwise distinct (castAdd_ne_natAdd, natAdd_inj) and all lie in dep(output), so E.card + 1 ≤ C.size + 1, hence E.card ≤ C.size (star_card_le_size_left). star_card_le_size_right is the symmetric statement for a right star.

**Techniques**

- essential-variable counting: one essential input wire per star edge
- dependency/ancestor sets computed by a single sweep over the gate list, with append and stability lemmas
- contraposition via agreement: inputs agreeing on dep(output) give the same output
- gate input-slot counting from fan-in 2: |S| − 1 ≤ 2·|anc(output)|
- Finset cardinality squeeze: E.card + 1 = |W| ≤ |dep(output)| ≤ C.size + 1

**Key lemmas**

- `essential_mem_dep` — theorem essential_mem_dep {n : ℕ} {C : Circuit} (hAO : IsAO2 n C) {w : Fin n} (hess : ess (circuitFun n C) w) : w.val ∈ dep n C C.output (the bridge: essentiality of an input wire forces membership in the output's dependency set)
- `dep_card_le` — theorem dep_card_le {n : ℕ} {C : Circuit} (hAO : IsAO2 n C) : (dep n C C.output).card ≤ C.size + 1 (the size bound on the output's dependency set, proved by gate input-slot counting)
- `ess_incFun_center_left` — theorem ess_incFun_center_left {a b : ℕ} {E : Finset (Fin a × Fin b)} {i₀ : Fin a} (hstar : ∀ e ∈ E, e.1 = i₀) {j : Fin b} (hj : (i₀, j) ∈ E) : ess (incFun E) (Fin.castAdd b i₀) (the star's centre wire is essential for the incidence function)
- `ess_incFun_leaf_left` — theorem ess_incFun_leaf_left {a b : ℕ} {E : Finset (Fin a × Fin b)} {i₀ : Fin a} (hstar : ∀ e ∈ E, e.1 = i₀) {j : Fin b} (hj : (i₀, j) ∈ E) : ess (incFun E) (Fin.natAdd a j) (each leaf wire of the star is essential — one essential wire per edge)
- `star_card_le_size_left` — theorem star_card_le_size_left {a b : ℕ} {E : Finset (Fin a × Fin b)} {C : Circuit} (hAO : IsAO2 (a + b) C) (i₀ : Fin a) (hstar : ∀ e ∈ E, e.1 = i₀) (hfun : ∀ x : Fin (a + b) → Bool, circuitFun (a + b) C x = decide (∃ e ∈ E, x (Fin.castAdd b e.1) = true ∧ x (Fin.natAdd a e.2) = true)) : E.card ≤ C.size (the main theorem: the assembled counting squeeze)

**Dependencies**

- Mathlib (import Mathlib)
- PEqualNP.Defs — the project's Circuit, Gate, circuitFun, IsAO2 and ReadsBack definitions, in the exact form the desk statements use
- Namespaces opened at the head of the file: PEqualNP.CircuitLowerBounds, PEqualNP.MetaComplexity (including NestedCover), PEqualNP.TopForm

**Reusable pieces**

- dep / anc with their sweep lemmas (depAux_append, depAux_getD_stable, mem_dep_gate, parent_dep, parent_anc) — a general dependency API for this circuit model, usable for any computed function
- essential_mem_dep — converts any essentiality witness, for any function a circuit computes, into a dep(output) membership
- dep_card_le — a standalone bound |dep(output)| ≤ C.size + 1 for IsAO2 circuits
- the ess_incFun_* two-point witness pattern — a template for proving a wire of an incidence-style function essential

## What could not be determined

- Whether equivalent dependency or star lemmas already exist elsewhere in the PEqualNP repository under other names cannot be determined from this file alone; the novelty statement in this bundle is scoped to this artifact.
- How the parent L-meta-8949 statement consumes this lemma — exactly which of its cases the star bound discharges — is not shown in this file, so the size of the gap remaining after this lemma cannot be determined from the artifact.
