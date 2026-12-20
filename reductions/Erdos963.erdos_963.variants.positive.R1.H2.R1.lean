import OMAReductions.R_Erdos963_erdos_963_variants_positive_R1
-- Credit: @TanmayPatil-1
-- SPDX-License-Identifier: Apache-2.0

/-!
A dimension cutoff and finite height bound for the odd-set step of Erdős 963.

We start from @Yass89's reduction of the positive variant. The first
hypothesis handles dimensions seven through twelve without rigidity. The second
bounds the height of a primitive rigid set using a determinant. The last
hypothesis concerns only finitely many candidate sets for each fixed k.
The dimension itself is still unbounded.

The proof below divides by the common factor, including transport of the binary
labels on all short relations. The first two hypotheses have separate proofs.
-/

open Finset

namespace OMA.R_Erdos963_erdos_963_variants_positive_R1_H2_R1

/-- Odd positive integers through dimension twelve. -/
def H1 : Prop :=
  ∀ k : ℕ, 7 ≤ k → k ≤ 12 → ∀ O : Finset ℤ, (∀ x ∈ O, 0 < x ∧ Odd x) →
    (∀ D ⊆ O, D.card = k + 1 → ¬ AddDissociated (D : Set ℤ)) → O.card ≤ 2 ^ k

/-- A height bound for primitive rigid inputs, with no lower bound on their size. -/
def H2 : Prop :=
  ∀ k : ℕ, 11 ≤ k → ∀ O : Finset ℤ, (∀ x ∈ O, 0 < x ∧ Odd x) →
    (O.gcd id).natAbs = 1 →
    (∀ D ⊆ O, D.card = k + 1 → ¬ AddDissociated (D : Set ℤ)) →
    (∀ ψ : ℤ → ZMod 2, (∀ P ⊆ O, ∀ N ⊆ O, Disjoint P N → (P ∪ N).Nonempty →
    P.card + N.card ≤ k + 1 → P.sum id = N.sum id → ∑ x ∈ P ∪ N, ψ x = 0) →
    ∀ x ∈ O, ∀ y ∈ O, ψ x = ψ y) →
    ∀ x ∈ O, x ^ 2 ≤ (((k : ℤ) - 2) * ((2 * ((k + 1) / 2) : ℕ) : ℤ) ^ 2 + 1) ^ (k - 1)

/-- The remaining bounded search spaces in dimensions at least thirteen. -/
def H3 : Prop :=
  ∀ k : ℕ, 13 ≤ k → ∀ O : Finset ℤ,
    (∀ x ∈ O, 0 < x ∧ Odd x ∧ x ^ 2 ≤ (((k : ℤ) - 2) * ((2 * ((k + 1) / 2) : ℕ) : ℤ) ^ 2 + 1) ^ (k - 1)) →
    (O.gcd id).natAbs = 1 →
    (∀ D ⊆ O, D.card = k + 1 → ¬ AddDissociated (D : Set ℤ)) →
    (∀ ψ : ℤ → ZMod 2, (∀ P ⊆ O, ∀ N ⊆ O, Disjoint P N → (P ∪ N).Nonempty →
    P.card + N.card ≤ k + 1 → P.sum id = N.sum id → ∑ x ∈ P ∪ N, ψ x = 0) →
    ∀ x ∈ O, ∀ y ∈ O, ψ x = ψ y) → O.card ≤ 2 ^ k

variable {O A D : Finset ℤ} {k : ℕ} {d : ℤ}

private theorem mulInj (hd : d ≠ 0) : Function.Injective (fun z : ℤ => d * z) :=
  fun _ _ h => mul_left_cancel₀ hd h

private theorem scaled_sum (hd : d ≠ 0) (P : Finset ℤ) :
    (P.image (fun z => d * z)).sum id = d * P.sum id := by
  rw [sum_image (mulInj hd).injOn, mul_sum]
  rfl

private theorem scaled_dissociated (hd : d ≠ 0) (dis : AddDissociated (D : Set ℤ)) :
    AddDissociated (↑(D.image (fun z => d * z)) : Set ℤ) := by
  intro U hU V hV eq
  obtain ⟨P, hp, rfl⟩ := subset_image_iff.mp
    (show U ⊆ D.image (fun z => d * z) from hU)
  obtain ⟨N, hn, rfl⟩ := subset_image_iff.mp
    (show V ⊆ D.image (fun z => d * z) from hV)
  change (P.image (fun z => d * z)).sum id = (N.image (fun z => d * z)).sum id at eq
  rw [scaled_sum hd, scaled_sum hd] at eq
  have pe : P = N := dis (show (P : Set ℤ) ⊆ D from hp) (show (N : Set ℤ) ⊆ D from hn)
    (mul_left_cancel₀ hd eq)
  rw [pe]

private theorem rigid_of_scaled (hd : d ≠ 0) (rig : (∀ ψ : ℤ → ZMod 2, (∀ P ⊆ (A.image (fun z => d * z)), ∀ N ⊆ (A.image (fun z => d * z)), Disjoint P N → (P ∪ N).Nonempty →
    P.card + N.card ≤ k + 1 → P.sum id = N.sum id → ∑ x ∈ P ∪ N, ψ x = 0) →
    ∀ x ∈ (A.image (fun z => d * z)), ∀ y ∈ (A.image (fun z => d * z)), ψ x = ψ y)) :
    (∀ ψ : ℤ → ZMod 2, (∀ P ⊆ A, ∀ N ⊆ A, Disjoint P N → (P ∪ N).Nonempty →
    P.card + N.card ≤ k + 1 → P.sum id = N.sum id → ∑ x ∈ P ∪ N, ψ x = 0) →
    ∀ x ∈ A, ∀ y ∈ A, ψ x = ψ y) := by
  intro ψ hψ a ha b hb
  let f := fun z => d * z
  let u := fun z => ψ (z / d)
  have uf (x : ℤ) : u (f x) = ψ x := by
    change ψ (d * x / d) = ψ x
    rw [mul_comm, Int.mul_ediv_cancel _ hd]
  rw [← uf a, ← uf b]
  refine rig u ?_ _ (mem_image_of_mem f ha) _ (mem_image_of_mem f hb)
  intro U hU V hV dj ne card eq
  obtain ⟨P, hp, rfl⟩ := subset_image_iff.mp hU
  obtain ⟨N, hn, rfl⟩ := subset_image_iff.mp hV
  rw [← image_union, image_nonempty] at ne
  rw [card_image_of_injective P (mulInj hd), card_image_of_injective N (mulInj hd)] at card
  rw [scaled_sum hd, scaled_sum hd] at eq
  rw [← image_union, sum_image (mulInj hd).injOn]
  exact (sum_congr rfl fun x _ => uf x).trans
    (hψ P hp N hn ((disjoint_image (mulInj hd)).mp dj) ne card (mul_left_cancel₀ hd eq))

/-- Division by the common divisor keeps both the short-relation condition
and the bound on the dissociated dimension. -/
private theorem primitive_copy (ne : O.Nonempty) (ho : ∀ a ∈ O, 0 < a ∧ Odd a) (rig : (∀ ψ : ℤ → ZMod 2, (∀ P ⊆ O, ∀ N ⊆ O, Disjoint P N → (P ∪ N).Nonempty →
    P.card + N.card ≤ k + 1 → P.sum id = N.sum id → ∑ x ∈ P ∪ N, ψ x = 0) →
    ∀ x ∈ O, ∀ y ∈ O, ψ x = ψ y))
    (hd : ∀ D ⊆ O, D.card = k + 1 → ¬ AddDissociated (D : Set ℤ)) :
    ∃ A : Finset ℤ, A.card = O.card ∧ (∀ a ∈ A, 0 < a ∧ Odd a) ∧
      (∀ D ⊆ A, D.card = k + 1 → ¬ AddDissociated (D : Set ℤ)) ∧ (∀ ψ : ℤ → ZMod 2, (∀ P ⊆ A, ∀ N ⊆ A, Disjoint P N → (P ∪ N).Nonempty →
    P.card + N.card ≤ k + 1 → P.sum id = N.sum id → ∑ x ∈ P ∪ N, ψ x = 0) →
    ∀ x ∈ A, ∀ y ∈ A, ψ x = ψ y) ∧
      (A.gcd id).natAbs = 1 := by
  let d : ℤ := (O.gcd id).natAbs
  have dvd (x : ℤ) (hx : x ∈ O) : d ∣ x := by
    rw [show d = |O.gcd id| from Int.natCast_natAbs _, abs_dvd]
    exact gcd_dvd hx
  have dp : 0 < d := by
    obtain ⟨x, hx⟩ := ne
    have n : d ≠ 0 := by
      intro eq
      have e := dvd x hx
      rw [eq, zero_dvd_iff] at e
      exact (ho x hx).1.ne' e
    exact lt_of_le_of_ne (Int.natCast_nonneg _) (Ne.symm n)
  let A := O.image (fun z => z / d)
  let f := fun z => d * z
  have img : A.image f = O := by
    unfold A
    rw [image_image]
    exact (image_congr fun i hi => Int.mul_ediv_cancel' (dvd i hi)).trans image_id
  have card : A.card = O.card := (card_image_of_injective A (mulInj dp.ne')).symm.trans
    (congrArg Finset.card img)
  refine ⟨A, card, ?_, ?_, rigid_of_scaled dp.ne' (img.symm ▸ rig), ?_⟩
  · intro a ha
    have p := ho (d * a) (img ▸ mem_image_of_mem f ha)
    refine ⟨?_, (Int.odd_mul.mp p.2).2⟩
    exact lt_of_not_ge fun hn => p.1.not_ge (mul_nonpos_of_nonneg_of_nonpos dp.le hn)
  · intro D sub eq h
    exact hd (D.image f) ((image_subset_image sub).trans img.subset)
      ((card_image_of_injective D (mulInj dp.ne')).trans eq) (scaled_dissociated dp.ne' h)
  · have eg : Associated (O.gcd id) (d * A.gcd id) := by
      rw [← img, gcd_image]
      exact Finset.gcd_mul_left' A id d
    have e := Int.associated_iff_natAbs.mp eg
    rw [Int.natAbs_mul] at e
    have dp' := Int.natAbs_pos.mpr dp.ne'
    have dn : d.natAbs = (O.gcd id).natAbs := Int.natAbs_natCast _
    rw [dn] at e dp'
    exact Nat.eq_of_mul_eq_mul_left dp' (e.symm.trans (Nat.mul_one _).symm)

theorem main : H1 → H2 → H3 → OMA.R_Erdos963_erdos_963_variants_positive_R1.H2 := by
  intro low bound rest k hk O ho hd hr
  by_cases small : k ≤ 12
  · exact low k hk small O ho hd
  rcases O.eq_empty_or_nonempty with rfl | ne
  · simp
  obtain ⟨A, ca, pa, da, ra, ga⟩ := primitive_copy ne ho hr hd
  have big : 11 ≤ k := by omega
  have ht := bound k big A pa ga da ra
  rw [← ca]
  exact rest k (by omega) A (fun a ha => ⟨(pa a ha).1, (pa a ha).2, ht a ha⟩) ga da ra

end OMA.R_Erdos963_erdos_963_variants_positive_R1_H2_R1
