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

public import FormalConjectures.Arxiv.«2507.17780».«4»

/-!
# TxGraffiti Conjecture 4 — draft for `Arxiv.2507.17780.tx_graffiti_conjecture_4` (PC1-TXGRAFFITI-4)

*Reference:* [arxiv/2507.17780](https://arxiv.org/abs/2507.17780)
**In Reverie Together: Ten Years of Mathematical Discovery with a Machine
Collaborator** by *Randy Davila, Boris Brimkov, Ryan Pepper*

DRAFT — agent-produced formalization of a published result; no discovery
credit is claimed. The target statement is NOT re-declared: it is pinned via
`type_of% @Arxiv.«2507.17780».tx_graffiti_conjecture_4` against the imported
FC declaration itself (FC file `FormalConjectures/Arxiv/2507.17780/4.lean`,
vendored FC snapshot pin 9097e2f90e66d2f6244209cb1c07f7120d17ec53, file md5
80d9cf24061240ef2778e60ab9d956e4), following the in-tree sibling pattern of
the landed OMA proofs for conjectures 1 and 2 of the same family.

Proof route — the SPLIT route of PROBE.md (P2R4-07-PROBE, this work dir).
The FC file's own proof discharges the two F4 certificates by compiled-code
evaluation, which the OMA axiom audit rejects, and its final step decides
the computable saturation number by a 4096-candidate powerset enumeration,
which is infeasible as a single kernel check. This draft eliminates both:
connectedness of F4 and the value `H(F4) = 18/5` are small closed
certificates proved by kernel `decide`, and `μ*(F4) = 4` is proved
structurally on the noncomputable `saturationNumber` (the conjecture-3
in-tree pattern): the four rim edges form a maximal matching of size 4
(maximality is a single-candidate decidable check), and every maximal
matching has at least 4 edges, because maximality at each rim edge forces
the matching to contain an edge meeting that rim pair, and the F4 edges
meeting distinct rim pairs are pairwise distinct (an injection
`Fin 4 → M`). The bridge lemma `saturationNumber_eq_computable` is
available in this environment but is not needed and is not used.

AI disclosure: this draft was produced by an AI agent (Bucephalus fleet,
Muse) under the program's standing rules. The mathematical content is the
counterexample already recorded in the FC file (F4, due to Bıyıkoğlu /
Gupta); the formal proof here is the split-route formalization described
above, not a new mathematical result.
-/

@[expose] public section

open SimpleGraph Arxiv.«2507.17780»

namespace TxG4Split

/-- The left rim vertex of the `i`-th rim pair of F4: `2i + 1`. -/
def rimA (i : Fin 4) : Fin 9 := ⟨2 * i.val + 1, by have hi := i.isLt; omega⟩

/-- The right rim vertex of the `i`-th rim pair of F4: `2i + 2`. -/
def rimB (i : Fin 4) : Fin 9 := ⟨2 * i.val + 2, by have hi := i.isLt; omega⟩

/-- An edge `e` meets the `i`-th rim pair if one of its endpoints is a rim
vertex of that pair. -/
def meets (e : Sym2 (Fin 9)) (i : Fin 4) : Prop :=
  ∃ v : Fin 9, v ∈ e ∧ (v = rimA i ∨ v = rimB i)

/-- Leg 1 (kernel `decide`): F4 is connected. The decidability instance is
the BFS-based `SimpleGraph.decidableConnected`; on 9 vertices of diameter 2
this is a few hundred adjacency tests. -/
lemma friendshipF4_connected : friendshipF4.Connected := by decide

/-- Each rim pair spans an edge of F4 (closed ∀ over `Fin 4`, kernel
`decide`). -/
lemma rim_adj : ∀ i : Fin 4, friendshipF4.Adj (rimA i) (rimB i) := by decide

/-- Leg 2 (kernel `decide`): the harmonic index of F4 is `18/5` — eight
spokes contributing `2/(8+2) = 1/5` each and four rim edges contributing
`2/(2+2) = 1/2` each. -/
lemma friendshipF4_harmonicIndex : friendshipF4.harmonicIndex = 18 / 5 := by
  decide

/-- The four rim edges of F4. -/
def rimMatching : Finset (Sym2 (Fin 9)) :=
  {s(1, 2), s(3, 4), s(5, 6), s(7, 8)}

lemma rimMatching_card : rimMatching.card = 4 := by decide

/-- The rim matching is maximal: a single-candidate check through the
decidable `IsMaximalEdgeMatching` instance (kernel `decide`). -/
lemma rimMatching_maximal : friendshipF4.IsMaximalEdgeMatching rimMatching := by
  decide

/-- An F4 edge meets at most one rim pair: if `x y` is an edge and both
endpoints' pair-memberships are witnessed for pairs `i` and `j`, then
`i = j`. Closed ∀ over `Fin 9 × Fin 9 × Fin 4 × Fin 4`, kernel `decide`. -/
lemma adj_meets_inj : ∀ x y : Fin 9, friendshipF4.Adj x y → ∀ i j : Fin 4,
    (x = rimA i ∨ y = rimA i ∨ x = rimB i ∨ y = rimB i) →
    (x = rimA j ∨ y = rimA j ∨ x = rimB j ∨ y = rimB j) → i = j := by
  decide

/-- Maximality at the `i`-th rim edge forces any maximal matching to
contain an edge meeting the `i`-th rim pair. -/
lemma exists_meets {M : Finset (Sym2 (Fin 9))}
    (hM : friendshipF4.IsMaximalEdgeMatching M) (i : Fin 4) :
    ∃ e ∈ M, meets e i := by
  by_cases hr : s(rimA i, rimB i) ∈ M
  · exact ⟨s(rimA i, rimB i), hr, rimA i, Sym2.mem_mk_left _ _, Or.inl rfl⟩
  · by_contra hcon
    have hno : ∀ e ∈ M, ¬ meets e i := fun e he hm => hcon ⟨e, he, hm⟩
    have hrim : s(rimA i, rimB i) ∈ friendshipF4.edgeSet :=
      SimpleGraph.mem_edgeSet.mpr (rim_adj i)
    exact hM.2 hrim hr ⟨by
      intro e he
      rcases Finset.mem_insert.mp he with rfl | he
      · exact hrim
      · exact hM.1.1 e he, by
      intro e₁ he₁ e₂ he₂
      rcases Finset.mem_insert.mp he₁ with rfl | h1
      · rcases Finset.mem_insert.mp he₂ with rfl | h2
        · exact Or.inl rfl
        · right
          intro v hv
          exact hno e₂ h2 ⟨v, hv.2, Sym2.mem_iff.mp hv.1⟩
      · rcases Finset.mem_insert.mp he₂ with rfl | h2
        · right
          intro v hv
          exact hno e₁ h1 ⟨v, hv.1, Sym2.mem_iff.mp hv.2⟩
        · exact hM.1.2 e₁ h1 e₂ h2⟩

/-- Two rim pairs met by the same edge of a matching coincide. -/
lemma meets_inj {M : Finset (Sym2 (Fin 9))}
    (hM : friendshipF4.IsMaximalEdgeMatching M) {e : Sym2 (Fin 9)} (he : e ∈ M)
    {i j : Fin 4} (hi : meets e i) (hj : meets e j) : i = j := by
  have hedge : e ∈ friendshipF4.edgeSet := hM.1.1 e he
  revert hi hj hedge
  refine Sym2.ind (fun x y => ?_) e
  intro hi hj hedge
  obtain ⟨v, hv, hvi⟩ := hi
  obtain ⟨w, hw, hwj⟩ := hj
  rw [Sym2.mem_iff] at hv hw
  have hadj : friendshipF4.Adj x y := SimpleGraph.mem_edgeSet.mp hedge
  apply adj_meets_inj x y hadj i j
  · rcases hv with rfl | rfl <;> rcases hvi with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inr h))
  · rcases hw with rfl | rfl <;> rcases hwj with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inr h))

/-- Every maximal matching of F4 has at least 4 edges: the rim-pair
witnesses are pairwise distinct, giving an injection `Fin 4 → M`. -/
lemma four_le_card_of_maximal {M : Finset (Sym2 (Fin 9))}
    (hM : friendshipF4.IsMaximalEdgeMatching M) : 4 ≤ M.card := by
  choose f hfM hfmeets using fun i => exists_meets hM i
  have hinj : Function.Injective f := by
    intro i j hij
    exact meets_inj hM (hfM i) (hfmeets i) (hij ▸ hfmeets j)
  have hle : (Finset.univ.image f).card ≤ M.card := by
    apply Finset.card_le_card
    intro e he
    rcases Finset.mem_image.mp he with ⟨i, _, rfl⟩
    exact hfM i
  rwa [Finset.card_image_of_injective _ hinj, Finset.card_univ,
    Fintype.card_fin] at hle

/-- Leg 3 (structural): the saturation number of F4 is 4. The `≤` leg is
the rim matching; the `≥` leg is the rim-pair counting argument. -/
lemma friendshipF4_saturationNumber : friendshipF4.saturationNumber = 4 := by
  apply le_antisymm
  · rw [SimpleGraph.saturationNumber]
    exact Nat.sInf_le ⟨rimMatching, rimMatching_maximal, rimMatching_card⟩
  · have hne : {n | ∃ M : Finset (Sym2 (Fin 9)),
        friendshipF4.IsMaximalEdgeMatching M ∧ M.card = n}.Nonempty :=
      ⟨4, rimMatching, rimMatching_maximal, rimMatching_card⟩
    have hmem : friendshipF4.saturationNumber ∈
        {n | ∃ M : Finset (Sym2 (Fin 9)),
          friendshipF4.IsMaximalEdgeMatching M ∧ M.card = n} := by
      rw [SimpleGraph.saturationNumber]
      exact Nat.sInf_mem hne
    obtain ⟨M, hM, hcard⟩ := hmem
    rw [← hcard]
    exact four_le_card_of_maximal hM

end TxG4Split

/-- TxGraffiti Conjecture 4 is false: F4 is a connected nontrivial graph
with saturation number `4 > 18/5`, its harmonic index. Split-route proof:
the FC file's two compiled-code certificates are replaced by kernel
`decide` certificates and a structural saturation-number argument
(see the module docstring and `TxG4Split`). -/
theorem OMA.solution : type_of% @Arxiv.«2507.17780».tx_graffiti_conjecture_4 := by
  intro h
  have key := h (Fin 9) friendshipF4 TxG4Split.friendshipF4_connected
  rw [TxG4Split.friendshipF4_saturationNumber,
    TxG4Split.friendshipF4_harmonicIndex] at key
  norm_num at key
