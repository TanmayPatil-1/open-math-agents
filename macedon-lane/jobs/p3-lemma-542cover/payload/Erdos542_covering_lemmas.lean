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

public import FormalConjecturesUtil

/-!
# Erdős Problem 542 — the two covering lemmas (P3-LEMMA-542COVER)

Standalone draft proving the two reusable covering lemmas that were left as
`sorry`s in `contribution-lane/work-p2-erdos542/Erdos542_chen_draft.lean`
(P2-FORM-542):

* `sum_floor_div_le` — statement at line 98 of the 542 draft, taken verbatim.
* `sum_recip_harmonic_le` — statement at line 109 of the 542 draft, taken
  verbatim.

The consumer is the Chen 1996 formalization
`Erdos542_chen_draft.lean`; its remaining blocker `chen_core` is out of
scope here and is NOT included.

Environment: identical to the 542 draft — FC header/module/import
conventions (`module`, `public import FormalConjecturesUtil`), Lean 4.33.1
vendored FC snapshot. The definitions `IsLcmFree` / `uncovered` below are
reproduced verbatim from the 542 draft (which in turn took them
byte-identically from `FormalConjectures/ErdosProblems/542.lean`); the two
lemma statements likewise match the 542 draft byte-for-byte (statement
spans only; docstrings are the draft's own).

Proof idea (both lemmas rest on one fact): for distinct `a b ∈ A`, no
`m ∈ {1, …, n}` is divisible by both `a` and `b` — otherwise
`lcm a b ∣ m`, so `lcm a b ≤ m ≤ n`, contradicting lcm-freeness. Hence the
multiple-sets of distinct elements of `A` inside `{1, …, n}` are pairwise
disjoint. Counting them gives `sum_floor_div_le`; weighting by `1 / m` and
reindexing `m = a * j` gives `sum_recip_harmonic_le`.

DRAFT — agent-produced (Bucephalus fleet, Muse; AI disclosure).
Status: 0 sorries, filed for queue verification only; nothing submitted.
-/

@[expose] public section

open Filter Real

namespace Erdos542

/-- A set `A ⊆ {1, …, n}` such that `lcm(a, b) > n` for all distinct `a, b ∈ A`. -/
def IsLcmFree (n : ℕ) (A : Finset ℕ) : Prop :=
  A ⊆ Finset.Icc 1 n ∧ (A : Set ℕ).Pairwise fun a b ↦ n < Nat.lcm a b

/-- The integers `1 ≤ m ≤ n` which are not divisible by any element of `A`. -/
def uncovered (n : ℕ) (A : Finset ℕ) : Finset ℕ :=
  (Finset.Icc 1 n).filter fun m ↦ ∀ a ∈ A, ¬ a ∣ m

/-- Auxiliary: every element of an lcm-free set is positive. -/
theorem one_le_of_mem {n : ℕ} {A : Finset ℕ} (hA : IsLcmFree n A) {a : ℕ}
    (ha : a ∈ A) : 1 ≤ a :=
  (Finset.mem_Icc.mp (hA.1 ha)).1

/-- Auxiliary (the single covering fact both lemmas rest on): for distinct
`a b ∈ A`, the sets of multiples of `a` and of `b` inside `{1, …, n}` are
disjoint — a common multiple `m ≤ n` would be a multiple of `lcm a b > n`. -/
theorem disjoint_multiples {n : ℕ} {A : Finset ℕ} (hA : IsLcmFree n A)
    {a b : ℕ} (ha : a ∈ A) (hb : b ∈ A) (hab : a ≠ b) :
    Disjoint ((Finset.Icc 1 n).filter fun m ↦ a ∣ m)
      ((Finset.Icc 1 n).filter fun m ↦ b ∣ m) := by
  rw [Finset.disjoint_left]
  intro m hm1 hm2
  rw [Finset.mem_filter] at hm1 hm2
  have hmpos : 0 < m := (Finset.mem_Icc.mp hm1.1).1
  have hle : Nat.lcm a b ≤ n :=
    le_trans (Nat.le_of_dvd hmpos (Nat.lcm_dvd hm1.2 hm2.2))
      (Finset.mem_Icc.mp hm1.1).2
  have hpair := hA.2 (Finset.mem_coe.mpr ha) (Finset.mem_coe.mpr hb) hab
  exact absurd hle (not_le_of_gt hpair)

/-- Auxiliary: the pairwise-disjointness of the multiple-sets, in the form
`Finset.card_biUnion` / `Finset.sum_biUnion` consume. -/
theorem pairwiseDisjoint_multiples {n : ℕ} {A : Finset ℕ} (hA : IsLcmFree n A) :
    (A : Set ℕ).PairwiseDisjoint fun a ↦ (Finset.Icc 1 n).filter fun m ↦ a ∣ m :=
  fun a ha b hb hab ↦ disjoint_multiples hA (Finset.mem_coe.mp ha)
    (Finset.mem_coe.mp hb) hab

/-- Auxiliary: the multiples of `a ≥ 1` inside `{1, …, n}`, reindexed as
`a * j` for `j ∈ {1, …, ⌊n / a⌋}`. -/
theorem multiples_filter_eq_image {n a : ℕ} (ha : 1 ≤ a) :
    (Finset.Icc 1 n).filter (fun m ↦ a ∣ m)
      = (Finset.Icc 1 (n / a)).image (a * ·) := by
  ext m
  simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
  constructor
  · rintro ⟨⟨hm1, hmn⟩, ⟨j, rfl⟩⟩
    have hjpos : 0 < j := by
      rcases Nat.eq_zero_or_pos j with h | h
      · simp [h] at hm1
      · exact h
    refine ⟨j, ⟨hjpos, ?_⟩, rfl⟩
    rw [Nat.le_div_iff_mul_le (by omega : 0 < a), mul_comm]
    exact hmn
  · rintro ⟨j, ⟨hj1, hj⟩, rfl⟩
    refine ⟨⟨?_, ?_⟩, dvd_mul_right a j⟩
    · exact Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
    · have hja : j * a ≤ n := (Nat.le_div_iff_mul_le (by omega : 0 < a)).mp hj
      rw [mul_comm]
      exact hja

/-- Auxiliary: multiplication by `a ≥ 1` is injective (for `Finset.sum_image`
/ `Finset.card_image_of_injective`). -/
theorem mul_injective_of_pos {a : ℕ} (ha : 1 ≤ a) :
    Function.Injective (a * ·) :=
  fun x y h ↦ Nat.eq_of_mul_eq_mul_left (by omega : 0 < a) h

/-- Auxiliary (not part of the FC file), REUSABLE: the multiple-counting
bound for an lcm-free set. The sets of multiples of distinct elements of `A`
inside `{1, …, n}` are pairwise disjoint (a common multiple of `a ≠ b` is a
multiple of `lcm a b > n`), so summing their cardinalities `⌊n / a⌋` over
`A` gives at most `n`. This is the basic covering inequality behind every
bound in this file. -/
theorem sum_floor_div_le (n : ℕ) (A : Finset ℕ) (hA : IsLcmFree n A) :
    ∑ a ∈ A, n / a ≤ n := by
  have hcard : ∀ a ∈ A, ((Finset.Icc 1 n).filter fun m ↦ a ∣ m).card = n / a := by
    intro a ha
    rw [multiples_filter_eq_image (one_le_of_mem hA ha),
      Finset.card_image_of_injective _ (mul_injective_of_pos (one_le_of_mem hA ha)),
      Finset.card_Icc]
    omega
  calc ∑ a ∈ A, n / a
      = ∑ a ∈ A, ((Finset.Icc 1 n).filter fun m ↦ a ∣ m).card :=
        Finset.sum_congr rfl fun a ha ↦ (hcard a ha).symm
    _ = (A.biUnion fun a ↦ (Finset.Icc 1 n).filter fun m ↦ a ∣ m).card :=
        (Finset.card_biUnion (pairwiseDisjoint_multiples hA)).symm
    _ ≤ (Finset.Icc 1 n).card :=
        Finset.card_le_card (Finset.biUnion_subset.mpr fun a _ ↦ Finset.filter_subset _ _)
    _ = n := by rw [Nat.card_Icc]; omega

/-- Auxiliary (not part of the FC file), REUSABLE: the harmonic-weighted
covering bound for an lcm-free set. Weighting the covering of `{1, …, n}`
by `1 / m` (each `m` is divisible by at most one element of `A`) gives
`∑ a ∈ A, (1 / a) * H_{⌊n / a⌋} ≤ H_n`, where `H_k = ∑ j ∈ Finset.Icc 1 k, (1:ℝ)/j`.
This discounts small elements of `A` and is the second covering inequality
used in the Schinzel–Szekeres / Chen arguments. -/
theorem sum_recip_harmonic_le (n : ℕ) (A : Finset ℕ) (hA : IsLcmFree n A) :
    ∑ a ∈ A, (1 : ℝ) / a * ∑ j ∈ Finset.Icc 1 (n / a), (1 : ℝ) / j
      ≤ ∑ j ∈ Finset.Icc 1 n, (1 : ℝ) / j := by
  have hterm : ∀ a ∈ A,
      (1 : ℝ) / a * ∑ j ∈ Finset.Icc 1 (n / a), (1 : ℝ) / j
        = ∑ m ∈ (Finset.Icc 1 n).filter (fun m ↦ a ∣ m), (1 : ℝ) / m := by
    intro a ha
    have ha1 : 1 ≤ a := one_le_of_mem hA ha
    rw [multiples_filter_eq_image ha1,
      Finset.sum_image (fun x _ y _ h ↦ mul_injective_of_pos ha1 h)]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    rw [Nat.cast_mul]
    rw [div_mul_div_comm, one_mul]
  calc ∑ a ∈ A, (1 : ℝ) / a * ∑ j ∈ Finset.Icc 1 (n / a), (1 : ℝ) / j
      = ∑ a ∈ A, ∑ m ∈ (Finset.Icc 1 n).filter (fun m ↦ a ∣ m), (1 : ℝ) / m :=
        Finset.sum_congr rfl hterm
    _ = ∑ m ∈ A.biUnion (fun a ↦ (Finset.Icc 1 n).filter fun m ↦ a ∣ m),
          (1 : ℝ) / m :=
        (Finset.sum_biUnion (pairwiseDisjoint_multiples hA)).symm
    _ ≤ ∑ j ∈ Finset.Icc 1 n, (1 : ℝ) / j :=
        Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.biUnion_subset.mpr fun a _ ↦ Finset.filter_subset _ _)
          (fun m _ _ ↦ by positivity)

end Erdos542
