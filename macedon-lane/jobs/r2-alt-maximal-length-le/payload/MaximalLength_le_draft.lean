/-
Copyright 2025 The Formal Conjectures Authors.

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

public import FormalConjecturesUtil

/-!
# ArXiv 1609.08688 — draft for `Arxiv.«1609.08688».maximalLength_le` (R2-ALT-MAXLEN)

*Reference:*
 - [arxiv/1609.08688](https://arxiv.org/abs/1609.08688) **The length of an
   $s$-increasing sequence of $r$-tuples** by *W. T. Gowers, J. Long*
 - [GoLo21, Proposition 1.4] (upper bound): $F(n) \leq n^2$ for all $n$.

DRAFT — verified port of a proof that already exists in full inside the
Formal Conjectures file (see provenance below); no discovery credit is
claimed. The statement of `maximalLength_le` below is byte-identical to
`FormalConjectures/Arxiv/1609.08688/sIncreasingrTuples.lean` (vendored FC
snapshot, file md5 f9a122072240330549f67304feefa6f4), and its proof body is
ported verbatim from that file (lines 184–221: docstring, attribute,
statement, proof). The supporting declarations (`lt₂`, `not_lt₂`,
`not_lt₂_of_exists`, `IsIncreasing₂`, `isIncreasing₂_nil`,
`isIncreasing₂_const_length`, `maximalLength`, `maximalLength_zero`,
`maximalLength_one`, `exists_pair_of_mem_Icc`) are likewise ported verbatim
from the same FC file; they are definitions/lemmas from the FC file, not
part of the target declaration. The sibling `maximalLength_four` in the
same file is sorry-bodied and is NOT a dependency — it is not ported.

Proof route (Gowers–Long, Prop. 1.4 upper bound): for $n \geq 2$, unfold
`maximalLength` as a `sSup` and bound every member by $n^2$ — a list of
more than $n^2$ triples with coordinates in $\{1, \dots, n\}$ has two
triples agreeing in the first two coordinates (pigeonhole,
`exists_pair_of_mem_Icc`), which contradicts 2-increasingness via
`not_lt₂_of_exists`; the cases $n = 0, 1$ close by `simp` with
`maximalLength_zero` / `maximalLength_one`.

AI disclosure: this draft was produced by an AI agent (Bucephalus fleet,
Muse) under the program's standing rules, by porting the complete
in-file FC proof; it was not compiled by the author (queue law reserves
compilation for the filed 0-sorry draft — see the queue wrapper and
filing). 0 `sorry` tactics, no `native_decide`, no `admit`.

Staffing screen (fresh, 2026-11-30 ~12:5x ET, at staffing time): FREE
under the corrected full id `Arxiv.«1609.08688».maximalLength_le`,
three-way against the local OMA clone
`~/workspace/lefttosolve/event-nov28/repo` (HEAD
80a35e8e350ac442046231a08b9cf836a650d347, the Nov 28 snapshot): no exact
filename in `proofs/`/`statements/`/`reductions/`, no full-id content
hit (boundary-aware grep; the only `maximalLength_le` hits are the
`maximalLength_le_isBigO` files, a different declaration whose
`OMA.solution` pin targets the isBigO statement), no `OMA.solution`
pin for this id. Sibling files present are for different declarations
(`maximalLength_four`, `maximalLength_le_isBigO` + `.R1.H1`/`.R1.H2`,
`maximalLength_pow`, `maximalLength_pow_eventually`) and do not occupy
this target. No BACKLOG.json collision. Screen expiry 2026-12-06;
re-screen again at ship time.
-/

@[expose] public section

namespace Arxiv.«1609.08688»

/--
Let $a = (a_1, a_2, a_3)$ and $b = (b_1, b_2, b_3)$ be two triples of integers.
Say that $a$ is $2$-less than $b$, or $a <_2 b$, if $a_i < b_i$ for at least
two coordinates $i$.
-/
def lt₂ {α : Type*} [LT α] (a b : Fin 3 → α) : Prop :=
  ∃ (i j : Fin 3), i ≠ j ∧ a i < b i ∧ a j < b j

local infix:50 " <₂ " => lt₂

@[simp, category API, AMS 5]
theorem not_lt₂ {α : Type*} [LinearOrder α] {a b : Fin 3 → α} :
    ¬a <₂ b ↔ ∀ i j, i ≠ j → a i < b i → b j ≤ a j := by simp [lt₂]

@[category API, AMS 5]
theorem not_lt₂_of_exists {α : Type*} [LinearOrder α] {a b : Fin 3 → α}
    (i j : Fin 3) (hij : i ≠ j) (hi : b i ≤ a i) (hj : b j ≤ a j) :
    ¬a <₂ b := by
  refine not_lt₂.2 fun k l hkl h => ?_
  have : k ≠ i := fun hk => not_lt.2 hi (hk ▸ h)
  have : k ≠ j := fun hk => not_lt.2 hj (hk ▸ h)
  have : l = i ∨ l = j := by omega
  rcases this with (rfl | rfl); exact hi; exact hj

/--
Since the $2$-less relation is not transitive, we make a further definition to
specify transivity.
-/
def IsIncreasing₂ {α : Type*} [LT α] (s : List (Fin 3 → α)) : Prop := s.Pairwise lt₂

@[simp, category API, AMS 5]
theorem isIncreasing₂_nil {α : Type*} [LT α] : IsIncreasing₂ (α := α) [] := by
  simp [IsIncreasing₂]

@[category API, AMS 5]
theorem isIncreasing₂_const_length {α : Type*} [LinearOrder α] {val : α} {s : List (Fin 3 → α)}
    (h : IsIncreasing₂ s)
    (h_const : ∀ a ∈ s, ∀ j, a j = val) : s.length < 2 := by
  by_contra!
  obtain ⟨i, j, -, hi, -⟩ :=
    List.pairwise_iff_getElem.1 h 0 1 (by linarith) (by linarith) zero_lt_one
  rw [h_const _ (List.getElem_mem _) i, h_const _ (List.getElem_mem _) i] at hi
  exact lt_irrefl _ hi

/--
Let $F(n)$ be the maximal length of a $2$-increasing sequence of triples with each coordinate
belong to $[n]$ ($= \{1, 2, ..., n\}$).
-/
noncomputable def maximalLength (n : ℕ) : ℕ :=
  sSup { List.length s | (s) (_ : ∀ a ∈ s, Set.range a ⊆ Set.Icc 1 n) (_ : IsIncreasing₂ s) }

local notation "F" => maximalLength

@[category test, AMS 5]
theorem maximalLength_zero : maximalLength 0 = 0 := by
  have (x : ℕ) (s : List (Fin 3 → ℕ)) :
      IsIncreasing₂ s ∧ (∀ a, a ∉ s) ∧ s.length = x ↔ s = [] ∧ x = 0 := by
    refine ⟨fun ⟨ha₁, ha₂, rfl⟩ => ?_, fun ⟨h₁, h₂⟩ => by simp [h₁, h₂]⟩
    simp only [List.length_eq_zero_iff, and_self]
    refine List.eq_nil_of_subset_nil fun ai hai => ?_
    simpa using ha₂ ai hai
  simp [maximalLength, fun x => exists_congr (this x)]

@[category test, AMS 5]
theorem maximalLength_one : maximalLength 1 = 1 := by
  classical
  have (x : ℕ) (s : List (Fin 3 → ℕ)) :
      IsIncreasing₂ s ∧ (∀ a ∈ s, ∀ i, a i = 1) ∧ s.length = x ↔
        s = [fun _ => 1] ∧ x = 1 ∨ s = [] ∧ x = 0 := by
    refine ⟨fun ⟨hs₁, hs₂, hx⟩ => ?_, fun h => by aesop⟩
    have := hx ▸ isIncreasing₂_const_length hs₁ hs₂
    interval_cases x; simp [List.length_eq_zero_iff.1 hx]; simp
    obtain ⟨a, rfl⟩ := List.length_eq_one_iff.1 hx
    simp at hs₂
    rw [show a = fun _ => 1 from funext fun i => by simp [hs₂ i]]
  simp [maximalLength, fun x => exists_congr (this x)]
  rw [Nat.sSup_def ⟨1, by aesop⟩, Nat.find_eq_iff]
  refine ⟨by aesop, fun n hn => ?_⟩
  simp [Nat.lt_one_iff.1 hn]
  exact ⟨1, ⟨[fun _ => 1], by simp⟩, one_ne_zero⟩

/-- In a set of more than $n^2$ triples with coordinates from $\{1, ..., n\}$ we must
have two triples that are equal in their first two coordinates. -/
@[category API, AMS 5]
lemma exists_pair_of_mem_Icc {s : List (Fin 3 → ℕ)} {n : ℕ} (_hn : 2 ≤ n)
    (hs₁ : ∀ a ∈ s, Set.range a ⊆ Set.Icc 1 n) (hs₂ : s.length > n ^ 2) :
    ∃ (i j : Fin s.length), i ≠ j ∧ s[i] 0 = s[j] 0 ∧ s[i] 1 = s[j] 1 := by
  classical
  let f : Fin s.length → ℕ × ℕ := fun k => (s[k] 0, s[k] 1)
  let t : Finset (ℕ × ℕ) := Finset.Icc 1 n ×ˢ Finset.Icc 1 n
  have ht_card : t.card < (Finset.univ : Finset (Fin s.length)).card := by
    simp only [t, Finset.card_univ, Fintype.card_fin, Finset.card_product,
      Nat.card_Icc, Nat.add_sub_cancel, ← sq]
    exact hs₂
  have hf : ∀ k ∈ (Finset.univ : Finset (Fin s.length)), f k ∈ t := by
    intro k _
    have hmem : s[k] ∈ s := List.getElem_mem k.isLt
    have h0 := hs₁ _ hmem ⟨0, rfl⟩
    have h1 := hs₁ _ hmem ⟨1, rfl⟩
    rw [Set.mem_Icc] at h0 h1
    simp only [t, f, Finset.mem_product, Finset.mem_Icc]
    exact ⟨h0, h1⟩
  obtain ⟨i, _, j, _, hij, hfij⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to ht_card hf
  exact ⟨i, j, hij, congrArg Prod.fst hfij, congrArg Prod.snd hfij⟩

/--
For all $n$ we have $F(n) \leq n^2$.

This is the upper bound in [GoLo21, Proposition 1.4], proved by applying the
pigeonhole principle to the first two coordinates.
-/
@[category research solved, AMS 5]
theorem maximalLength_le (n : ℕ) : F n ≤ n ^ 2 := by
  by_cases hn : 2 ≤ n
  · rw [maximalLength]
    refine csSup_le ?_ ?_
    · exact ⟨0, ⟨[], by simp, isIncreasing₂_nil, rfl⟩⟩
    · intro _ hm
      rcases hm with ⟨s, hs_range, hs_inc, rfl⟩
      by_contra hle
      have hs_length : n ^ 2 < s.length := Nat.lt_of_not_ge hle
      obtain ⟨i, j, hij, h0, h1⟩ :=
        exists_pair_of_mem_Icc hn hs_range hs_length
      have hp : s.Pairwise lt₂ := hs_inc
      rcases lt_or_gt_of_ne hij with hij | hji
      · exact (not_lt₂_of_exists 0 1 zero_ne_one h0.ge h1.ge)
          (List.pairwise_iff_get.1 hp i j hij)
      · exact (not_lt₂_of_exists 0 1 zero_ne_one h0.le h1.le)
          (List.pairwise_iff_get.1 hp j i hji)
  · cases n with
    | zero => simp [maximalLength_zero]
    | succ n =>
      cases n with
      | zero => simp [maximalLength_one]
      | succ n =>
        exact (hn (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le _)))).elim

/-- OMA contribution pin: the statement above, as the target of the
open-math-agents proof file. (Convention of the P2R2 round; not part of
the FC file.) -/
theorem OMA.solution : type_of% @Arxiv.«1609.08688».maximalLength_le :=
  @Arxiv.«1609.08688».maximalLength_le

end Arxiv.«1609.08688»
