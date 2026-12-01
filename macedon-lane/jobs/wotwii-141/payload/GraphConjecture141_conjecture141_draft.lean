/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import FormalConjectures.WrittenOnTheWallII.GraphConjecture141

/-!
# Written on the Wall II — Conjecture 141 — draft for `conjecture141` (WOTWII-141)

*Reference:*
[E. DeLaVina, Written on the Wall II, Conjectures of Graffiti.pc](http://cms.dt.uh.edu/faculty/delavinae/research/wowII/)

DRAFT — agent-produced formalization of a published result; no discovery
credit is claimed. The proof was provided in the Formal Conjectures file
(see below); the Lean formalization ported here is a verbatim port of the
complete proof already present in that file, not a new mathematical result.

STATEMENT HANDLING (deliberate deviation from the R3 `type_of%` pin pattern,
following the P2R4-04 / 322 precedent for exactly this shape): the FC proof
body references the statement's binders `G` and `h` throughout (FC lines 54,
63), so a `type_of%`-pinned draft could not keep the body byte-identical.
The statement is therefore re-declared here with binders identical to the FC
statement (FC lines 45–47) under the identical `variable` line (FC line 33),
and the proof body below is ported verbatim from FC lines 48–70. Statement
fidelity is verified mechanically in the queue wrapper's audit copy, which
appends `example : type_of%
@WrittenOnTheWallII.GraphConjecture141.conjecture141 = type_of% @OMA.solution
:= rfl` — the audit compile fails unless the two types agree.

Source: `FormalConjectures/WrittenOnTheWallII/GraphConjecture141.lean`, 82
lines, file md5 62237bf62ddd84557aa363987d7a5133 (vendored FC snapshot pin
9097e2f90e66d2f6244209cb1c07f7120d17ec53). The only other declarations in that
module are two `example` sanity checks (test category, `decide`-proved,
lines 74–80), which are separate and not included here.

Proof route (as recorded in the FC file): for a simple connected graph `G`,
`(G.girth : ℝ) / 2 - 1 + max_v l(v) ≤ tree(G)`, where `l(v)` is the
independence number of the neighbourhood of `v` and `tree(G)` is the order of
a largest induced tree. A star centred at a vertex attaining the maximal
neighbourhood-independence gives `sup_v l(v) + 1 ≤ tree(G)`; in the cyclic
case with girth at least 4, a maximum induced tree grown through the closed
neighbourhood of a maximum-degree vertex admits an outside vertex with two
neighbours on the tree, and the tree path joining them closes a cycle of
length at least `girth - 2`, giving `Δ(G) + girth(G) ≤ tree(G) + 3`. The two
inequalities combine by `omega` + `linarith` over the cast.

STEP-0 EVIDENCE (the held condition for this alternate — see STEP0.md): the
FC proof routes through two helper lemmas that live in
`FormalConjecturesForMathlib`, not in any `FormalConjectures/` file:
`SimpleGraph.indepNeighborsCard_add_one_le_largestInducedTreeSize` and
`SimpleGraph.maxDegree_add_girth_le_largestInducedTreeSize_add_three`, both
defined in `FormalConjecturesForMathlib/Combinatorics/SimpleGraph/
InducedTreeNeighborhood.lean` (lines 407 and 436), a file with **0 `sorry`
tokens** (raw grep count 0), with signatures exactly matching their uses
(FC lines 54, 63). They resolve in the OMA statement environment through the
import chain `FormalConjecturesForMathlib.lean:109` (public import of
`…InducedTreeNeighborhood`) → `FormalConjecturesUtil.lean:19` (public import
of `FormalConjecturesForMathlib`) → the FC file's own `public import
FormalConjecturesUtil` — and the queue wrapper builds the FC module first,
which itself elaborates both helpers in the FC proof. Calibration: no proved
in-tree OMA item uses either helper lemma *yet* (grep over proofs/ +
statements/ + reductions/ returns zero hits); the in-tree evidence covers the
adjacent layer — proved WOTWII items import the same FC modules and use the
same API defs (`indepNeighborsCard`: `proofs/WrittenOnTheWallII.
GraphConjecture16.conjecture16.lean`, 3 uses; `GraphConjecture13`, 2 uses).
The remaining uncertainty is settled mechanically by the queue build, not by
further staffing work. The other external names in the proof body are
`indepNeighborsCard`, `largestInducedTreeSize`, `indepNeighborsCard_le_degree`
(same 0-sorry Util file), `G.three_le_girth` (Mathlib
`SimpleGraph.three_le_girth`, `Girth.lean:120`), `hcyc.girth_eq_zero`
(Mathlib `SimpleGraph.girth_eq_zero`, protected alias
`IsAcyclic.girth_eq_zero`), and `G.degree_le_maxDegree` (Mathlib).

Compile note: this draft imports the FC module, so the queue wrapper first
builds that module (plain `lake build
'FormalConjectures.WrittenOnTheWallII.GraphConjecture141'`, P2R3-04
module-build-first pattern — no built olean exists in the vendored tree for
this module). The module has no unproved siblings (0 placeholder-tactic
tokens in the whole FC file), so a plain build is expected to exit 0 with no
warnings. Expected axiom closure of `OMA.solution`: `propext` /
`Classical.choice` / `Quot.sound` only — no `sorryAx`, no
`Lean.ofReduceBool` (zero `native` occurrences in the FC file; the two
trailing `example`s are kernel `decide`).

AI disclosure: this draft was produced by an AI agent (Bucephalus fleet, Muse)
under the program's standing rules. The proof is a port of the complete proof
already present in the FC file, not a new mathematical result.
-/

@[expose] public section

open SimpleGraph

variable {α : Type*} [Fintype α] [DecidableEq α] [Nontrivial α]

/-- For a simple connected graph `G`, `(G.girth : ℝ) / 2 - 1 + max_v l(v) ≤
tree(G)`, where `l(v)` is the independence number of the neighbourhood of `v`
and `tree(G)` is the order of a largest induced tree. (Written on the Wall
II, Conjecture 141.) -/
theorem OMA.solution (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected) :
    (G.girth : ℝ) / 2 - 1 + ((Finset.univ.sup (indepNeighborsCard G) : ℕ) : ℝ) ≤
    (largestInducedTreeSize G : ℝ) := by
  classical
  obtain ⟨v, -, hv⟩ :=
    Finset.exists_mem_eq_sup (Finset.univ : Finset α) Finset.univ_nonempty
      (indepNeighborsCard G)
  have hstar : Finset.univ.sup (indepNeighborsCard G) + 1 ≤ largestInducedTreeSize G := by
    rw [hv]
    exact indepNeighborsCard_add_one_le_largestInducedTreeSize G v
  have key : G.girth + 2 * Finset.univ.sup (indepNeighborsCard G) ≤
      2 * largestInducedTreeSize G + 2 := by
    by_cases hcyc : G.IsAcyclic
    · rw [hcyc.girth_eq_zero]
      omega
    · have hg3 : 3 ≤ G.girth := G.three_le_girth hcyc
      rcases Nat.lt_or_ge G.girth 4 with hg3' | hg4
      · omega
      · have hmain := maxDegree_add_girth_le_largestInducedTreeSize_add_three G h hcyc hg4
        have hsup : Finset.univ.sup (indepNeighborsCard G) ≤ G.maxDegree :=
          Finset.sup_le fun w _ =>
            (indepNeighborsCard_le_degree G w).trans (G.degree_le_maxDegree w)
        omega
  have := (Nat.cast_le (α := ℝ)).2 key
  push_cast at this
  linarith
