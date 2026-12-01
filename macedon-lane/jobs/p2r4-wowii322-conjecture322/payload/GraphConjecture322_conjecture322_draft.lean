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

public import FormalConjectures.WrittenOnTheWallII.GraphConjecture322

/-!
# Written on the Wall II — Conjecture 322 — draft for `conjecture322` (P2R4-04)

*References:*
 - [E. DeLaViña, Written on the Wall II, Conjectures of Graffiti.pc](http://cms.uhd.edu/faculty/delavinae/research/wowII/)
 - [M. Subramanian and A. Selvakumar, *Total Domination and Minimal Total Domination Polynomial of H-Join Graphs*](https://doi.org/10.2298/FIL2501267S) (minimal total dominating sets of complete multipartite graphs; cited in the FC file)

DRAFT — agent-produced formalization of a published result; no discovery credit is claimed. The proof was provided by Samuel Schlesinger, as recorded in the FC file.

STATEMENT HANDLING (deliberate deviation from the R3 `type_of%` pin pattern): the FC proof body references the statement's binders `G`, `hn`, `h` before its final `intro`, so a `type_of%`-pinned draft could not keep the body byte-identical. The statement is therefore re-declared here with binders identical to the FC statement (FC lines 54–57), and the proof body below is ported verbatim from FC lines 58–115. Statement fidelity is verified mechanically in the queue wrapper's audit copy, which appends `example : type_of% @WrittenOnTheWallII.GraphConjecture322.conjecture322 = type_of% @OMA.solution := rfl` — the audit compile fails unless the two types agree.

Source: `FormalConjectures/WrittenOnTheWallII/GraphConjecture322.lean`, 127 lines, file md5 c732cfb4084327c561837f782c1a0164 (vendored FC snapshot pin 9097e2f90e66d2f6244209cb1c07f7120d17ec53). The only other declarations in that module are two `example` sanity checks (`decide`-proved, lines 121 and 125), which are separate and not included here. The only external names in the proof are WOTWII API definitions (`IsWellTotallyDominated`, `IsTotalDominatingSet`, `IsMinimalTotalDominatingSet`, `indepNeighborsCard`, `SimpleGraph.compl_adj`); no external helper lemmas are used. The API definitions live in `FormalConjecturesForMathlib/Combinatorics/SimpleGraph/WellTotallyDominated.lean` (lines 42, 47, 53) and `FormalConjecturesForMathlib/Combinatorics/SimpleGraph/Independence.lean` (line 40), and resolve in the OMA statement environment — proved in-tree WOTWII items import the same FC modules and use `indepNeighborsCard` (e.g. `proofs/WrittenOnTheWallII.GraphConjecture16.conjecture16.lean`, 3 uses, lines 396, 401–402; `GraphConjecture13`, 2 uses).

Proof route (as recorded in the FC file): local independence one in the complement forces adjacency of distinct neighbours (`adj_of_local_independence_one`); hence every edge is a total dominating set (`edge_total`); hence every minimal total dominating set has card 2 (`minimal_card_two`); the conclusion follows by rewriting both cards.

Compile note: this draft imports the FC module, so the queue wrapper first builds that module (plain `lake build 'FormalConjectures.WrittenOnTheWallII.GraphConjecture322'`, P2R3-04 module-build-first pattern — no built olean exists in the vendored tree for this module). The module's two `example` sanity checks are `decide`-proved, so there is no placeholder warning to trip `--wfail`; the wrapper still uses a plain build, per the P2R3-04 pattern.

AI disclosure: this draft was produced by an AI agent (Bucephalus fleet, Muse) under the program's standing rules. The proof is a port of the complete proof already present in the FC file, not a new mathematical result.
-/

@[expose] public section

open SimpleGraph

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Every connected graph on at least 5 vertices whose complement has local independence number at most 1 at every vertex is well totally dominated. (Written on the Wall II, Conjecture 322.) -/
theorem OMA.solution (G : SimpleGraph α) [DecidableRel G.Adj] (_hG : G.Connected)
    (hn : 5 ≤ Fintype.card α)
    (h : ∀ v : α, indepNeighborsCard Gᶜ v ≤ 1) :
    IsWellTotallyDominated G := by
  have adj_of_local_independence_one (H : SimpleGraph α) {v x y : α}
      (hv : indepNeighborsCard H v ≤ 1) (hx : H.Adj v x) (hy : H.Adj v y)
      (hxy : x ≠ y) : H.Adj x y := by
    by_contra hnxy
    let x' : H.neighborSet v := ⟨x, hx⟩
    let y' : H.neighborSet v := ⟨y, hy⟩
    have hne : x' ≠ y' := by
      intro heq
      exact hxy (congrArg Subtype.val heq)
    have hind : (H.induce (H.neighborSet v)).IsIndepSet ({x', y'} : Finset _) := by
      rw [isIndepSet_iff]
      intro a ha b hb hab
      simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at ha hb
      rcases ha with (rfl | rfl) <;> rcases hb with (rfl | rfl)
      · exact (hab rfl).elim
      · exact hnxy
      · exact fun hyx ↦ hnxy hyx.symm
      · exact (hab rfl).elim
    have hle := hind.card_le_indepNum
    have hcard : ({x', y'} : Finset _).card = 2 := by simp [hne]
    rw [hcard] at hle
    exact (by omega : ¬(2 ≤ indepNeighborsCard H v)) hle
  have edge_total {x y : α} (hxy : G.Adj x y) : IsTotalDominatingSet G {x, y} := by
    intro v
    by_cases hvx : G.Adj v x
    · exact ⟨x, by simp, hvx⟩
    by_cases hvy : G.Adj v y
    · exact ⟨y, by simp, hvy⟩
    exfalso
    have hvx_ne : v ≠ x := by
      rintro rfl
      exact hvy hxy
    have hvy_ne : v ≠ y := by
      rintro rfl
      exact hvx hxy.symm
    have hvx_compl : Gᶜ.Adj v x := (G.compl_adj v x).2 ⟨hvx_ne, hvx⟩
    have hvy_compl : Gᶜ.Adj v y := (G.compl_adj v y).2 ⟨hvy_ne, hvy⟩
    have hxy_compl : Gᶜ.Adj x y :=
      adj_of_local_independence_one Gᶜ (h v) hvx_compl hvy_compl hxy.ne
    exact ((G.compl_adj x y).1 hxy_compl).2 hxy
  have minimal_card_two {S : Finset α} (hS : IsMinimalTotalDominatingSet G S) :
      S.card = 2 := by
    have hcardpos : 0 < Fintype.card α := by omega
    let v : α := Classical.choice (Fintype.card_pos_iff.mp hcardpos)
    obtain ⟨w, hwS, _⟩ := hS.1 v
    obtain ⟨x, hxS, hwx⟩ := hS.1 w
    have hpair_subset : ({w, x} : Finset α) ⊆ S := by
      simpa only [Finset.insert_subset_iff, Finset.singleton_subset_iff] using
        (And.intro hwS hxS)
    have hpair_not_ssubset : ¬({w, x} : Finset α) ⊂ S := by
      intro hss
      exact hS.2 {w, x} hss (edge_total hwx)
    have hpair_eq : ({w, x} : Finset α) = S :=
      hpair_subset.eq_of_not_ssubset hpair_not_ssubset
    rw [← hpair_eq]
    simp [hwx.ne]
  intro S T hS hT
  rw [minimal_card_two hS, minimal_card_two hT]
