import OMAReductions.R_Erdos963_erdos_963_variants_positive_R1_H2_R1
-- Credit: @TanmayPatil-1
-- SPDX-License-Identifier: Apache-2.0

/-
Erdős 963, positive variant. Height in the primitive rigid case.

Background and prior cofactor estimate:
https://erdosproblems.ai/wiki/research/erdos_963/short_relation_height .
The parity condition in the statement comes from @Yass89's reduction.

Choose a maximal dissociated set through the largest element M. Project
its ternary representations to the other r ≤ k−1 coordinates modulo M.
In any short relation of support s, the s signed projected vectors are
distinct. Indeed their represented integers are signed odd numbers of
absolute value at most M. Two different absolute values cannot agree
modulo the odd number M. The sum of the vectors thus has squared norm at
most (r−1)s²+1, since at most one can agree with all the chosen signs.

Rigidity makes these rows span modulo two. Fill a matrix with them, keeping
its determinant odd at every step. Its determinant is divisible by M by
the adjugate identity and primitivity. Finally apply AM-GM to the spectrum
of the Gram matrix to get the stated height bound.
-/

open Finset
namespace OddCase963

/-- All binary labels respecting short relations are constant. -/
def Rigid (O : Finset ℤ) (k : ℕ) : Prop :=
  ∀ ψ : ℤ → ZMod 2, (∀ P ⊆ O, ∀ N ⊆ O, Disjoint P N → (P ∪ N).Nonempty →
    P.card + N.card ≤ k + 1 → P.sum id = N.sum id → ∑ x ∈ P ∪ N, ψ x = 0) →
    ∀ x ∈ O, ∀ y ∈ O, ψ x = ψ y

end OddCase963

open Finset
namespace OddCase963

/-- Every value is a signed sum on B. -/
def SignedCover (O B : Finset ℤ) : Prop :=
  ∀ x ∈ O, ∃ P N : Finset ℤ, P ⊆ B ∧ N ⊆ B ∧ Disjoint P N ∧ x = P.sum id - N.sum id

variable {O B : Finset ℤ} {k : ℕ} {m : ℤ}

/-- Choose an inclusion-maximal dissociated subset through any designated
nonzero member. The proof uses the same maximality principle as Mathlib's
`Finset.exists_subset_addSpan_card_le_of_forall_addDissociated`. -/
theorem cover_of_dimension (hm : m ∈ O) (hm0 : m ≠ 0)
    (hd : ∀ D ⊆ O, D.card = k + 1 → ¬ AddDissociated (D : Set ℤ)) :
    ∃ B ⊆ O, m ∈ B ∧ B.card ≤ k ∧ AddDissociated (B : Set ℤ) ∧ SignedCover O B := by
  classical
  obtain ⟨B, hB⟩ :=
    (O.powerset.filter fun D : Finset ℤ => m ∈ D ∧ AddDissociated (D : Set ℤ)).exists_maximal
      ⟨{m}, mem_filter.2 ⟨mem_powerset.mpr (singleton_subset_iff.mpr hm),
        mem_singleton_self _, by simpa using hm0⟩⟩
  simp only [mem_filter, mem_powerset] at hB
  have bo := hB.1.1
  have mb := hB.1.2.1
  have db := hB.1.2.2
  refine ⟨B, bo, mb, ?_, db, ?_⟩
  · by_contra! he
    obtain ⟨D, ds, cd⟩ := exists_subset_card_eq (s := B) (n := k + 1) he
    exact hd D (ds.trans bo) cd (db.subset (by simpa using ds))
  intro x hx
  by_cases hb : x ∈ B
  · exact ⟨{x}, ∅, singleton_subset_iff.mpr hb, empty_subset _, by simp, by simp⟩
  have nh : ¬ AddDissociated (↑(insert x B) : Set ℤ) :=
    fun h => hB.not_gt ⟨insert_subset_iff.mpr ⟨hx, bo⟩, mem_insert_of_mem mb, h⟩
      (ssubset_insert hb)
  obtain ⟨P, N, p, n, dj, pn, eq⟩ := not_addDissociated_iff_exists_disjoint.mp nh
  have hp : P ⊆ insert x B := p
  have hn : N ⊆ insert x B := n
  have rem : ∀ U : Finset ℤ, U ⊆ insert x B → U.erase x ⊆ B := by
    intro U hu a ha
    exact (mem_insert.mp (hu (mem_of_mem_erase ha))).resolve_left (ne_of_mem_erase ha)
  have keep : ∀ U : Finset ℤ, U ⊆ insert x B → x ∉ U → U ⊆ B := by
    intro U hu h
    simpa [erase_eq_of_notMem h] using rem U hu
  by_cases xp : x ∈ P
  · have xn := disjoint_left.mp dj xp
    refine ⟨N, P.erase x, keep N hn xn, rem P hp, dj.symm.mono_right (erase_subset _ _), ?_⟩
    change x = (∑ a ∈ N, a) - ∑ a ∈ P.erase x, a
    rw [← eq, sum_erase_eq_sub xp]
    ring
  by_cases xn : x ∈ N
  · refine ⟨P, N.erase x, keep P hp xp, rem N hn, dj.mono_right (erase_subset _ _), ?_⟩
    change x = (∑ a ∈ P, a) - ∑ a ∈ N.erase x, a
    rw [eq, sum_erase_eq_sub xn]
    ring
  exact (pn (db (show (P : Set ℤ) ⊆ ↑B from keep P hp xp)
    (show (N : Set ℤ) ⊆ ↑B from keep N hn xn) eq)).elim

end OddCase963

open Finset Matrix
namespace OddCase963

variable {I : Type*} [Fintype I] [DecidableEq I]

private theorem update_det (A : Matrix I I ℤ) (i : I) (v : I → ℤ) :
    ((A.updateRow i v).det : ZMod 2) =
      ∑ j, (v j : ZMod 2) * (Aᵀ.adjugate i j : ZMod 2) := by
  rw [← cramer_transpose_apply, cramer_eq_adjugate_mulVec]
  simp only [mulVec, dotProduct, Int.cast_sum, Int.cast_mul, mul_comm]

/-- If the parity reductions of a family of vectors have no common nonzero
annihilator, a square matrix drawn from that family has odd determinant.
Fill the rows of the identity one at a time using a nonzero cofactor. -/
theorem odd_minor {R : (I → ℤ) → Prop}
    (full : ∀ u : I → ZMod 2, (∀ v, R v → ∑ j, (v j : ZMod 2) * u j = 0) → u = 0) :
    ∃ A : Matrix I I ℤ, (A.det : ZMod 2) ≠ 0 ∧ ∀ i, R (A i) := by
  suffices step : ∀ T : Finset I, ∃ A : Matrix I I ℤ,
      (A.det : ZMod 2) ≠ 0 ∧ ∀ i ∈ T, R (A i) by
    obtain ⟨A, e, rows⟩ := step univ
    exact ⟨A, e, fun i => rows i (mem_univ i)⟩
  intro T
  induction T using Finset.induction_on with
  | empty => exact ⟨1, by simp, by simp⟩
  | @insert i T hi ih =>
    obtain ⟨A, e, rows⟩ := ih
    have good : ∃ v, R v ∧ ((A.updateRow i v).det : ZMod 2) ≠ 0 := by
      by_contra! h
      have z := full (fun j => (Aᵀ.adjugate i j : ZMod 2))
        (fun v hv => (update_det A i v).symm.trans (h v hv))
      have all (j : I) : (Aᵀ.adjugate i j : ZMod 2) = 0 := congrFun z j
      have c := update_det A i (A i)
      rw [updateRow_eq_self] at c
      exact e (c.trans (sum_eq_zero fun j _ => by rw [all j, mul_zero]))
    obtain ⟨v, rv, dv⟩ := good
    refine ⟨A.updateRow i v, dv, ?_⟩
    intro j hj
    rcases mem_insert.mp hj with rfl | h
    · rw [updateRow_self]
      exact rv
    · rw [updateRow_ne (show j ≠ i from fun e => hi (e ▸ h))]
      exact rows j h

/-- An integral row congruence for every row gives a determinant congruence
on each original coordinate. No inverse modulo a composite number is needed. -/
theorem minor_divides {A : Matrix I I ℤ} {m : ℤ} {w : I → ℤ}
    (rows : ∀ i, m ∣ ∑ j, A i j * w j) (i : I) :
    m ∣ A.det * w i := by
  have e : A.adjugate *ᵥ (A *ᵥ w) = A.det • w := by
    rw [mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec]
  have eq : A.det * w i = ∑ j, A.adjugate i j * (A *ᵥ w) j := (congrFun e i).symm
  rw [eq]
  exact Finset.dvd_sum fun j _ => dvd_mul_of_dvd_right (rows j) _

end OddCase963

open Finset Matrix
namespace OddCase963

variable {I : Type*} [Fintype I] [DecidableEq I]

omit [DecidableEq I] in
private theorem amgm (v : I → ℝ) (hn : ∀ i, 0 ≤ v i) {b : ℝ}
    (hs : ∑ i, v i ≤ Fintype.card I * b) :
    ∏ i, v i ≤ b ^ Fintype.card I := by
  cases isEmpty_or_nonempty I
  · simp
  have hn0 := Fintype.card_pos (α := I)
  have pos : (0 : ℝ) < Fintype.card I := by exact_mod_cast hn0
  have h := Real.geom_mean_le_arith_mean univ (fun _ : I => 1) v
    (by simp) (by simpa using pos) (fun i _ => hn i)
  simp only [Real.rpow_one, sum_const, card_univ, nsmul_eq_mul, mul_one, one_mul] at h
  have le := h.trans ((div_le_iff₀ pos).mpr (by rw [mul_comm]; exact hs))
  have vp := prod_nonneg (s := univ) (fun i _ => hn i)
  have r := pow_le_pow_left₀ (Real.rpow_nonneg vp _) le (Fintype.card I)
  rw [Real.rpow_inv_natCast_pow vp hn0.ne'] at r
  exact r

theorem real_det_sq_le (A : Matrix I I ℝ) {b : ℝ}
    (rows : ∀ i, ∑ j, (A i j) ^ 2 ≤ b) : A.det ^ 2 ≤ b ^ Fintype.card I := by
  let X := A * Aᴴ
  have ps : X.PosSemidef := posSemidef_self_mul_conjTranspose A
  have td : X.trace ≤ Fintype.card I * b := by
    calc
      X.trace = ∑ i, ∑ j, (A i j) ^ 2 := by
        simp [X, Matrix.trace, Matrix.mul_apply, pow_two]
      _ ≤ ∑ _i : I, b := sum_le_sum fun i _ => rows i
      _ = Fintype.card I * b := by simp
  have ds : X.det = A.det ^ 2 := by simp [X, det_mul, pow_two]
  rw [← ds, ps.isHermitian.det_eq_prod_eigenvalues]
  rw [ps.isHermitian.trace_eq_sum_eigenvalues] at td
  simpa using amgm ps.isHermitian.eigenvalues ps.eigenvalues_nonneg (by simpa using td :
    ∑ i, ps.isHermitian.eigenvalues i ≤ Fintype.card I * b)

theorem int_det_sq_le (A : Matrix I I ℤ) {b : ℤ}
    (rows : ∀ i, ∑ j, (A i j) ^ 2 ≤ b) : A.det ^ 2 ≤ b ^ Fintype.card I := by
  let f := Int.castRingHom ℝ
  have r : ∀ i, ∑ j, (f.mapMatrix A i j) ^ 2 ≤ (b : ℝ) := by
    intro i
    change ∑ j, (A i j : ℝ) ^ 2 ≤ (b : ℝ)
    exact_mod_cast rows i
  have e := real_det_sq_le _ r
  rw [← RingHom.map_det] at e
  change (A.det : ℝ) ^ 2 ≤ (b : ℝ) ^ Fintype.card I at e
  exact_mod_cast e

end OddCase963

open Finset
namespace OddCase963

variable {O B : Finset ℤ} {m : ℤ}

/-- A system of ternary coordinates modulo m, including the zero vector
and all unit vectors. -/
structure Chart (O : Finset ℤ) (m : ℤ) {I : Type*} [Fintype I]
    (w : I → ℤ) (v : ℤ → I → ℤ) : Prop where
  ternary : ∀ x ∈ O, ∀ i, |v x i| ≤ 1
  residue : ∀ x ∈ O, m ∣ x - ∑ i, v x i * w i
  pivot : ∀ i, v m i = 0
  unit : ∀ i, w i ∈ O ∧ ∀ j, v (w i) j = if w j = w i then 1 else 0
  inj : Function.Injective w

private theorem removed (m : ℤ) {P B : Finset ℤ} (sub : P ⊆ B) :
    m ∣ P.sum id - ∑ i : ↥(B.erase m), (if i.val ∈ P then 1 else 0) * i.val := by
  have eq : B.erase m ∩ P = P.erase m := by
    ext x
    simp only [mem_inter, mem_erase]
    exact ⟨fun a => ⟨a.1.1, a.2⟩, fun a => ⟨⟨a.1, sub a.2⟩, a.2⟩⟩
  simp only [ite_mul, one_mul, zero_mul]
  rw [sum_coe_sort (B.erase m) (fun x => if x ∈ P then x else 0),
      sum_ite_mem, eq]
  by_cases mp : m ∈ P
  · simp [sum_erase_eq_sub mp]
  · simp [erase_eq_of_notMem mp]

theorem chart_of_cover (bm : m ∈ B) (bo : B ⊆ O) (cv : SignedCover O B) :
    ∃ v : ℤ → ↥(B.erase m) → ℤ, Chart O m (fun i : ↥(B.erase m) => i.val) v := by
  have good : ∀ x ∈ O, ∃ P N : Finset ℤ, P ⊆ B ∧ N ⊆ B ∧
      x = P.sum id - N.sum id ∧ (x ∈ B → P = {x} ∧ N = ∅) := by
    intro x hx
    by_cases xb : x ∈ B
    · exact ⟨{x}, ∅, singleton_subset_iff.mpr xb, empty_subset _, by simp, fun _ => ⟨rfl, rfl⟩⟩
    obtain ⟨P, N, hp, hn, _, e⟩ := cv x hx
    exact ⟨P, N, hp, hn, e, fun h => (xb h).elim⟩
  choose! P N hp hn e spec using good
  let v := fun x (i : ↥(B.erase m)) =>
    (if i.val ∈ P x then (1 : ℤ) else 0) - if i.val ∈ N x then 1 else 0
  refine ⟨v, ?_, ?_, ?_, ?_, Subtype.val_injective⟩
  · intro x _ i
    unfold v
    split_ifs <;> norm_num
  · intro x hx
    have dv := dvd_sub (removed m (hp x hx)) (removed m (hn x hx))
    unfold v
    simp only [sub_mul, sum_sub_distrib]
    rw [sub_sub_sub_comm, ← e x hx] at dv
    exact dv
  · intro i
    obtain ⟨p, n⟩ := spec m (bo bm) bm
    simp [v, p, n, ne_of_mem_erase i.property]
  · intro i
    have b := mem_of_mem_erase i.property
    obtain ⟨p, n⟩ := spec _ (bo b) b
    exact ⟨bo b, fun j => by simp [v, p, n]⟩

end OddCase963

open Finset
namespace OddCase963

variable {I : Type*} [Fintype I] {S : Finset ℤ} {V : ℤ → I → ℤ}

private theorem one_exception {f : ℤ → ℤ} {b : ℤ} (bound : ∀ x ∈ S, f x ≤ b)
    (unique : ∀ x ∈ S, ∀ y ∈ S, f x = b → f y = b → x = y) :
    ∑ x ∈ S, f x ≤ S.card * (b - 1) + 1 := by
  by_cases h : ∃ a ∈ S, f a = b
  · obtain ⟨a, ha, ea⟩ := h
    have e := (S.erase a).sum_le_card_nsmul f (b - 1) (by
      intro x hx
      have m := mem_of_mem_erase hx
      have ne := ne_of_mem_erase hx
      have n : f x ≠ b := fun eq => ne (unique x m a ha eq ea)
      have := bound x m
      omega)
    have p := card_pos.mpr (show S.Nonempty from ⟨a, ha⟩)
    rw [nsmul_eq_mul, card_erase_of_mem ha, Nat.cast_sub p, Nat.cast_one, sum_erase_eq_sub ha,
      ea, sub_mul, one_mul] at e
    omega
  push Not at h
  have e := S.sum_le_card_nsmul f (b - 1) (by
    intro x hx
    have := bound x hx
    have := h x hx
    omega)
  rw [nsmul_eq_mul] at e
  exact e.trans (by omega)

private theorem l1 (bd : ∀ x ∈ S, ∀ i, |V x i| ≤ 1) (inj : Set.InjOn V S) :
    ∑ i, |∑ x ∈ S, V x i| ≤ S.card * ((Fintype.card I : ℤ) - 1) + 1 := by
  classical
  let t := fun i => if (∑ x ∈ S, V x i) < 0 then (-1 : ℤ) else 1
  let f := fun x => ∑ i, t i * V x i
  have one (x) (hx : x ∈ S) (i) : t i * V x i ≤ 1 := by
    have h := abs_le.mp (bd x hx i)
    unfold t
    split <;> simp <;> omega
  have bound (x) (hx : x ∈ S) : f x ≤ Fintype.card I := by
    simpa using sum_le_sum (s := univ) fun i _ => one x hx i
  have sat (x) (hx : x ∈ S) (eq : f x = Fintype.card I) : V x = t := by
    have e : (∑ i, t i * V x i) = ∑ _ : I, (1 : ℤ) := by simpa using eq
    have all := (sum_eq_sum_iff_of_le (fun i _ => one x hx i)).mp e
    funext i
    have ai := all i (mem_univ i)
    unfold t at ai ⊢
    split at ai <;> rename_i h <;> simp [h] at ai ⊢ <;> omega
  have a : (∑ i, |∑ x ∈ S, V x i|) = ∑ x ∈ S, f x := by
    unfold f
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [← mul_sum]
    unfold t
    split
    · rename_i h
      simp [abs_of_neg h]
    · rename_i h
      simp [abs_of_nonneg (le_of_not_gt h)]
  rw [a]
  exact one_exception bound fun x hx y hy ex ey => inj hx hy ((sat x hx ex).trans (sat y hy ey).symm)

/-- For s distinct ternary vectors of length r, their sum has squared
Euclidean norm at most (r−1)s²+1. At most one vector can agree with
every chosen coordinate sign. -/
theorem ternary_norm (bd : ∀ x ∈ S, ∀ i, |V x i| ≤ 1) (inj : Set.InjOn V S) :
    ∑ i, (∑ x ∈ S, V x i) ^ 2 ≤ ((Fintype.card I : ℤ) - 1) * S.card ^ 2 + 1 := by
  classical
  let z := fun i => ∑ x ∈ S, V x i
  let s : ℤ := S.card
  have b (i) : |z i| ≤ s := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    simpa [s] using sum_le_sum (s := S) (fun x hx => bd x hx i)
  have bs (i) : (z i) ^ 2 ≤ s ^ 2 := by
    simpa using pow_le_pow_left₀ (abs_nonneg _) (b i) 2
  by_cases sm : ∃ i, |z i| ≤ 1
  · obtain ⟨i, hi⟩ := sm
    have h : z i ^ 2 ≤ 1 := by simpa using pow_le_pow_left₀ (abs_nonneg _) hi 2
    have a := (univ.erase i).sum_le_card_nsmul (fun j => z j ^ 2) (s ^ 2) fun j _ => bs j
    have p := card_pos.mpr (show (univ : Finset I).Nonempty from ⟨i, mem_univ i⟩)
    rw [nsmul_eq_mul, card_erase_of_mem (mem_univ _), Nat.cast_sub p, Nat.cast_one,
      sum_erase_eq_sub (mem_univ _), card_univ] at a
    exact (sub_le_iff_le_add.mp a).trans (by gcongr)
  have z1 (i) : 1 ≤ |z i| := (lt_of_not_ge (fun e => sm ⟨i, e⟩)).le
  have e (i) : z i ^ 2 ≤ (s + 1) * |z i| - s := by
    have hv := mul_nonneg (sub_nonneg.mpr (b i)) (sub_nonneg.mpr (z1 i))
    nlinarith [sq_abs (z i)]
  have a := sum_le_sum (s := univ) (fun i _ => e i)
  rw [sum_sub_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul] at a
  have lp := mul_le_mul_of_nonneg_left (l1 bd inj) (show 0 ≤ s + 1 by unfold s; omega)
  refine a.trans ((sub_le_sub lp le_rfl).trans ?_)
  unfold s
  exact le_of_eq (by ring)

end OddCase963

open Finset
namespace OddCase963

variable {I : Type*} [Fintype I] {O P N : Finset ℤ} {m : ℤ} {k : ℕ}
  {w : I → ℤ} {v : ℤ → I → ℤ}

private theorem unique_abs {x y a b : ℤ} (om : Odd m) (ax : |a| = x) (by' : |b| = y)
    (xo : Odd x) (yo : Odd y) (xm : x ≤ m) (ym : y ≤ m) (dvd : m ∣ a - b) :
    x = y := by
  by_contra ne
  have co : IsCoprime 2 m := by
    obtain ⟨h, e⟩ := om
    exact ⟨-h, 1, by rw [e]; ring⟩
  have aa : a = x ∨ a = -x := by rw [← ax]; rcases abs_choice a with h | h <;> omega
  have bb : b = y ∨ b = -y := by rw [← by']; rcases abs_choice b with h | h <;> omega
  have even : (2 : ℤ) ∣ a - b := by
    rw [Int.odd_iff] at xo yo
    omega
  have d := co.mul_dvd even dvd
  have pa : 0 ≤ x := ax ▸ abs_nonneg a
  have pb : 0 ≤ y := by' ▸ abs_nonneg b
  have z := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs d (by omega)
  exact ne (ax.symm.trans ((congrArg abs (sub_eq_zero.mp z)).trans by'))

/-- The support of a relation among odd entries has even size. -/
theorem even_support (ho : ∀ x ∈ O, Odd x) (hp : P ⊆ O) (hn : N ⊆ O)
    (eq : P.sum id = N.sum id) : 2 ∣ P.card + N.card := by
  have e (D : Finset ℤ) (hd : D ⊆ O) : ((D.sum id : ℤ) : ZMod 2) = D.card := by
    have one (x : ℤ) (hx : x ∈ D) : ((id x : ℤ) : ZMod 2) = 1 := by
      obtain ⟨a, ea⟩ := ho x (hd hx)
      have two : (2 : ZMod 2) = 0 := by decide
      simp [ea, two]
    rw [Int.cast_sum, sum_congr rfl one]
    simp
  have pe := e P hp
  rw [eq, e N hn] at pe
  apply (ZMod.natCast_eq_zero_iff _ 2).mp
  rw [Nat.cast_add, ← pe]
  exact eq_neg_iff_add_eq_zero.mp (ZMod.neg_eq_self_mod_two _).symm

/-- Sum of squares allowed for a short relation after removing the largest pivot. -/
def budget (k : ℕ) : ℤ := ((k : ℤ) - 2) * ((2 * ((k + 1) / 2) : ℕ) : ℤ) ^ 2 + 1

theorem make_row (ch : Chart O m w v) (hm : m ∈ O) (ho : ∀ x ∈ O, 0 < x ∧ Odd x)
    (maxm : ∀ x ∈ O, x ≤ m) (hk : 2 ≤ k) (nr : Fintype.card I ≤ k - 1)
    (hp : P ⊆ O) (hn : N ⊆ O) (dj : Disjoint P N) (hc : P.card + N.card ≤ k + 1)
    (eq : P.sum id = N.sum id) :
    ∃ C : I → ℤ, (m ∣ ∑ i, C i * w i) ∧ (∑ i, C i ^ 2 ≤ budget k) ∧
      ∀ u : I → ZMod 2, ∑ i, (C i : ZMod 2) * u i =
        ∑ x ∈ P ∪ N, ∑ i, (v x i : ZMod 2) * u i := by
  let S := P ∪ N
  let z := fun x : ℤ => if x ∈ P then x else -x
  let V := fun x i => if x ∈ P then v x i else -v x i
  have sub : S ⊆ O := union_subset hp hn
  have ze : ∑ x ∈ S, z x = 0 := by
    have h : ∑ x ∈ P, z x = P.sum id := sum_congr rfl fun x hx => by simp [z, hx]
    have g : ∑ x ∈ N, z x = ∑ x ∈ N, -id x :=
      sum_congr rfl fun x hx => by simp [z, disjoint_left.mp dj.symm hx]
    unfold S
    rw [sum_union dj, h, g, sum_neg_distrib, eq, add_neg_cancel]
  have absz (x) (hx : x ∈ S) : |z x| = x := by
    unfold z
    split <;> simp [abs_of_pos (ho x (sub hx)).1]
  have b (x) (hx : x ∈ S) (i) : |V x i| ≤ 1 := by
    unfold V
    split <;> simpa using ch.ternary x (sub hx) i
  have con (x) (hx : x ∈ S) : m ∣ z x - ∑ i, V x i * w i := by
    have d := ch.residue x (sub hx)
    by_cases p : x ∈ P
    · simpa [z, V, p] using d
    · simpa [z, V, p, neg_mul, sum_neg_distrib, sub_eq_add_neg, add_comm] using dvd_neg.mpr d
  have inj : Set.InjOn V S := by
    intro x hx y hy ev
    have dx := con x hx
    rw [ev] at dx
    have div : m ∣ z x - z y := by simpa using dvd_sub dx (con y hy)
    exact unique_abs (ho _ hm).2 (absz x hx) (absz y hy) (ho _ (sub hx)).2 (ho _ (sub hy)).2
      (maxm _ (sub hx)) (maxm _ (sub hy)) div
  refine ⟨fun i => ∑ x ∈ S, V x i, ?_, ?_, ?_⟩
  · have d := dvd_sum con
    rw [sum_sub_distrib, ze, zero_sub, dvd_neg, sum_comm] at d
    simpa only [sum_mul] using d
  · have len : (S.card : ℤ) ≤ ((2 * ((k + 1) / 2) : ℕ) : ℤ) := by
      unfold S
      rw [card_union_of_disjoint dj]
      have even := even_support (fun x hx => (ho x hx).2) hp hn eq
      omega
    apply (ternary_norm b inj).trans
    unfold budget
    exact add_le_add_left (mul_le_mul (by omega) (pow_le_pow_left₀ (by omega) len 2)
      (sq_nonneg _) (by omega)) _
  · intro u
    simp only [Int.cast_sum, sum_mul]
    rw [sum_comm]
    exact sum_congr rfl fun x _ => sum_congr rfl fun i _ => by
      unfold V
      split <;> simp [ZMod.neg_eq_self_mod_two]

end OddCase963

open Finset Matrix
namespace OddCase963

variable {I : Type*} [Fintype I] [DecidableEq I] {O : Finset ℤ} {m : ℤ} {k : ℕ}
  {w : I → ℤ} {v : ℤ → I → ℤ}

theorem chart_matrix (ch : Chart O m w v) (hm : m ∈ O) (ho : ∀ x ∈ O, 0 < x ∧ Odd x)
    (maxm : ∀ x ∈ O, x ≤ m) (hk : 2 ≤ k) (nr : Fintype.card I ≤ k - 1)
    (rig : Rigid O k) :
    ∃ A : Matrix I I ℤ, (A.det : ZMod 2) ≠ 0 ∧
      ∀ i, (m ∣ ∑ j, A i j * w j) ∧ (∑ j, A i j ^ 2 ≤ budget k) := by
  apply odd_minor (R := fun C => (m ∣ ∑ j, C j * w j) ∧ ∑ j, C j ^ 2 ≤ budget k)
  intro u hu
  let ψ := fun x => ∑ i, (v x i : ZMod 2) * u i
  have c : ∀ x ∈ O, ∀ y ∈ O, ψ x = ψ y := by
    apply rig
    intro P hp N hn dj _ hc eq
    obtain ⟨C, d, b, e⟩ := make_row ch hm ho maxm hk nr hp hn dj hc eq
    exact (e u).symm.trans (hu C ⟨d, b⟩)
  funext i
  have zi := c (w i) (ch.unit i).1 m hm
  simpa [ψ, (ch.unit i).2, ch.inj.eq_iff, ch.pivot] using zi

theorem pivot_square_bound (ch : Chart O m w v) (hm : m ∈ O) (ho : ∀ x ∈ O, 0 < x ∧ Odd x)
    (maxm : ∀ x ∈ O, x ≤ m) (hk : 2 ≤ k) (nr : Fintype.card I ≤ k - 1)
    (rig : Rigid O k) (prim : (O.gcd id).natAbs = 1) :
    m ^ 2 ≤ budget k ^ Fintype.card I := by
  obtain ⟨A, odd, rows⟩ := chart_matrix ch hm ho maxm hk nr rig
  have dv (i : I) := minor_divides (A := A) (w := w) (fun i => (rows i).1) i
  have all (x : ℤ) (hx : x ∈ O) : m ∣ A.det * x := by
    have d := dvd_mul_of_dvd_right (ch.residue x hx) A.det
    rw [mul_sub] at d
    apply (dvd_sub_left ?_).mp d
    rw [mul_sum]
    exact dvd_sum fun i _ => by
      rw [mul_left_comm]
      exact dvd_mul_of_dvd_right (dv i) _
  have g : m ∣ O.gcd (fun a => A.det * id a) := dvd_gcd_iff.mpr all
  have dvd := (Finset.gcd_mul_left' O id A.det).dvd_iff_dvd_right.mp g
  have ne : A.det ≠ 0 := fun e => odd (by rw [e, Int.cast_zero])
  have le : m.natAbs ≤ A.det.natAbs := by
    have d := Int.natAbs_dvd_natAbs.mpr dvd
    rw [Int.natAbs_mul, prim, mul_one] at d
    exact Nat.le_of_dvd (Int.natAbs_pos.mpr ne) d
  have e : |m| ≤ |A.det| := by
    simpa only [Int.natCast_natAbs] using (Int.ofNat_le.mpr le)
  refine le_trans ?_ (int_det_sq_le A fun i => (rows i).2)
  simpa using pow_le_pow_left₀ (abs_nonneg _) e 2

/-- For a primitive input in dimension k, every element has square
at most ((k−2)(2⌊(k+1)/2⌋)²+1)^(k−1). -/
theorem sharp_height (ho : ∀ x ∈ O, 0 < x ∧ Odd x) (hk : 2 ≤ k)
    (hd : ∀ D ⊆ O, D.card = k + 1 → ¬ AddDissociated (D : Set ℤ))
    (rig : Rigid O k) (prim : (O.gcd id).natAbs = 1) {x : ℤ} (hx : x ∈ O) :
    x ^ 2 ≤ budget k ^ (k - 1) := by
  let ne : O.Nonempty := ⟨x, hx⟩
  let m := O.max' ne
  have mem := O.max'_mem ne
  have top : ∀ z ∈ O, z ≤ m := fun z hz => O.le_max' z hz
  obtain ⟨B, bo, mb, bk, _, cv⟩ := cover_of_dimension mem (ho _ mem).1.ne' hd
  obtain ⟨v, ch⟩ := chart_of_cover mb bo cv
  have nr : Fintype.card ↥(B.erase m) ≤ k - 1 := by
    rw [Fintype.card_coe, card_erase_of_mem mb]
    omega
  have p := pivot_square_bound ch mem ho top hk nr rig prim
  have b : 1 ≤ budget k := by
    unfold budget
    exact le_add_of_nonneg_left (mul_nonneg (by omega) (sq_nonneg _))
  exact (pow_le_pow_left₀ (ho x hx).1.le (top x hx) 2).trans (p.trans (pow_le_pow_right₀ b nr))

end OddCase963

theorem OMA.solution : OMA.R_Erdos963_erdos_963_variants_positive_R1_H2_R1.H2 := by
  intro k hk O ho prim hd rig x hx
  exact OddCase963.sharp_height ho (by omega) hd rig prim hx
