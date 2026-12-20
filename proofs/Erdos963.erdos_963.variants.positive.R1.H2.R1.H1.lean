import OMAReductions.R_Erdos963_erdos_963_variants_positive_R1_H2_R1
-- Credit: @TanmayPatil-1
-- SPDX-License-Identifier: Apache-2.0

/-
Erdős 963, positive variant. An unconditional bound through dimension ten.

Orient the points to be 1 modulo 4, retaining their original absolute values.
For each of the two resulting classes modulo 8 prove a bound of 2^(d-1).
The two parts of one class modulo 16 are C (larger) and Y. Every dissociated
d-set in C must express every point of Y using coefficients summing to −7 or 9.

The key lemma is capacity. Split C using the parity of normalized differences.
If every large enough basis in the larger part still represents Y, descend.
Otherwise start with a basis E that misses some target. For each x in the
other part, E together with x represents every missed target y. Either
y+x or y−x must belong to a small set. Count only the two edges of the
product that meet at (min x, max y). Each sum is used once at most and each
difference twice at most. The resulting worst count at d=10 is
46 + 156 + 2 * 18 + 1 = 239 ≤ 256. All numeric checks use kernel reduction.

Related work on residue trees and grids, including the earlier positive
one-class result, is described at
https://erdosproblems.ai/wiki/research/erdos_963/proof_sketch .
The argument here allows signed representatives and uses an asymmetric
two-edge count. The parent odd-set reduction is due to @Yass89.
-/

open Finset
namespace Small963

variable {C D P N U V : Finset ℤ} {a b m x : ℤ} {k : ℕ}

/-- An equal-sum relation on a short subset of this unit class is balanced. -/
theorem residue_sum (c : ∀ z ∈ C, m ∣ z - a) (p : P ⊆ C) :
    m ∣ P.sum id - (P.card : ℤ) * a := by
  have h := dvd_sum (s := P) (fun z hz => c z (p hz))
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul] at h
  exact h

theorem residue_diff (c : ∀ z ∈ C, m ∣ z - a) (p : P ⊆ C) (n : N ⊆ C) :
    m ∣ P.sum id - N.sum id - ((P.card : ℤ) - N.card) * a := by
  rw [show P.sum id - N.sum id - ((P.card : ℤ) - N.card) * a =
      (P.sum id - (P.card : ℤ) * a) - (N.sum id - (N.card : ℤ) * a) by ring]
  exact dvd_sub (residue_sum c p) (residue_sum c n)

theorem cancel16 (oa : Odd a) (h : (16 : ℤ) ∣ b * a) : (16 : ℤ) ∣ b := by
  have base : IsCoprime 2 a := by
    obtain ⟨k, e⟩ := oa
    exact ⟨-k, 1, by rw [e]; ring⟩
  have co : IsCoprime (2 ^ 4 : ℤ) a := base.pow_left
  exact co.dvd_of_dvd_mul_right h

theorem balance (oa : Odd a) (c : ∀ z ∈ C, 16 ∣ z - a) (p : P ⊆ C) (n : N ⊆ C)
    (br : P.card + N.card < 16) (eq : P.sum id = N.sum id) : P.card = N.card := by
  have h := residue_diff c p n
  rw [eq, sub_self, zero_sub, dvd_neg] at h
  have := cancel16 oa h
  omega

/-- If two values cannot be congruent mod m, appending the second value to
a dissociated set wholly in the first class preserves dissociation. -/
theorem extend (oa : Odd a) (c : ∀ z ∈ C, 16 ∣ z - a)
    (sub : D ⊆ C) (mem : x ∈ C) (same : ∀ z ∈ D, m ∣ z - b) (diff : ¬ m ∣ x - b)
    (size : D.card < 15) (dis : AddDissociated (D : Set ℤ)) :
    AddDissociated (↑(insert x D) : Set ℤ) := by
  by_contra no
  obtain ⟨P, N, pp, nn, dj, ne, eq⟩ := not_addDissociated_iff_exists_disjoint.mp no
  have p : P ⊆ insert x D := pp
  have n : N ⊆ insert x D := nn
  have ex := insert_subset_iff.mpr ⟨mem, sub⟩
  have br : P.card + N.card < 16 := by
    rw [← card_union_of_disjoint dj]
    have h := (card_le_card (union_subset p n)).trans (card_insert_le x D)
    omega
  have bal := balance oa c (p.trans ex) (n.trans ex) br eq
  have avoid (T : Finset ℤ) (ht : T ⊆ insert x D) (h : x ∉ T) : T ⊆ D :=
    fun _ hu => (mem_insert.mp (ht hu)).resolve_left (ne_of_mem_of_not_mem hu h)
  have impossible (L R : Finset ℤ) (l : L ⊆ insert x D) (r : R ⊆ D) (xl : x ∈ L)
      (cm : L.card = R.card) (e : L.sum id = R.sum id) : False := by
    have le : L.erase x ⊆ D := fun z hz =>
      (mem_insert.mp (l (mem_of_mem_erase hz))).resolve_left (ne_of_mem_erase hz)
    have h := residue_diff same r le
    have sz := card_pos.mpr (show L.Nonempty from ⟨x, xl⟩)
    rw [← e, ← cm, card_erase_of_mem xl, Nat.cast_sub sz, Nat.cast_one,
      sum_erase_eq_sub xl] at h
    apply diff
    convert h using 1
    simp only [id_eq]
    ring
  by_cases xp : x ∈ P
  · exact impossible P N p (avoid N n (disjoint_left.mp dj xp)) xp bal eq
  by_cases xn : x ∈ N
  · exact impossible N P n (avoid P p (disjoint_left.mp dj.symm xn)) xn bal.symm eq.symm
  exact ne (dis (show (P : Set ℤ) ⊆ D from avoid P p xp)
    (show (N : Set ℤ) ⊆ D from avoid N n xn) eq)

end Small963

open Finset
namespace Small963

variable {C U V : Finset ℤ} {a b m : ℤ} {k : ℕ}

/-- A nonempty pair of residue classes, with every point of one
separated from all points of the other. -/
def Separated (U V : Finset ℤ) : Prop :=
  ∃ b m : ℤ, (∀ z ∈ U, m ∣ z - b) ∧ (∀ z ∈ V, ¬ m ∣ z - b)

theorem second_class (h : m ∣ a - b) (miss : ¬ 2 * m ∣ a - b) :
    2 * m ∣ a - (b + m) := by
  obtain ⟨r, hr⟩ := h
  have oddr : Odd r := by
    apply Int.not_even_iff_odd.mp
    rintro ⟨t, ht⟩
    exact miss ⟨t, by rw [hr, ht]; ring⟩
  obtain ⟨s, hs⟩ := oddr
  refine ⟨s, ?_⟩
  rw [← sub_sub, hr, hs]
  ring

theorem split_classes (big : 1 < C.card) :
    ∃ U V : Finset ℤ, U ⊆ C ∧ V ⊆ C ∧ C.card = U.card + V.card ∧
      V.Nonempty ∧ V.card ≤ U.card ∧ Separated U V ∧ Separated V U := by
  obtain ⟨p, hp, q, hq, ne⟩ := one_lt_card.mp big
  let d := C.gcd (fun z => z - p)
  have div (z : ℤ) (hz : z ∈ C) : d ∣ z - p := gcd_dvd hz
  have dn : d ≠ 0 := by
    have e := div q hq
    intro h
    rw [h, zero_dvd_iff] at e
    exact ne (sub_eq_zero.mp e).symm
  let test := fun z : ℤ => 2 * d ∣ z - p
  let A := C.filter test
  let B := C.filter (fun z => ¬ test z)
  have subA : A ⊆ C := filter_subset _ _
  have subB : B ⊆ C := filter_subset _ _
  have card : C.card = A.card + B.card := (card_filter_add_card_filter_not test).symm
  have an : A.Nonempty := ⟨p, mem_filter.mpr ⟨hp, by simp [test]⟩⟩
  have bn : B.Nonempty := by
    by_contra no
    have e : 2 * d ∣ d := dvd_gcd fun z hz => by
      by_contra h
      exact no ⟨z, mem_filter.mpr ⟨hz, h⟩⟩
    have f : (2 : ℤ) ∣ 1 := (mul_dvd_mul_iff_right dn).mp (by simpa using e)
    norm_num at f
  have sep : Separated A B := ⟨p, 2*d, fun _ hz => (mem_filter.mp hz).2,
    fun _ hz => (mem_filter.mp hz).2⟩
  have rev : Separated B A := by
    refine ⟨p + d, 2 * d, fun z hz =>
      second_class (div z (subB hz)) (mem_filter.mp hz).2, ?_⟩
    intro z hz h
    have v : 2 * d ∣ z - p := (mem_filter.mp hz).2
    have e : 2 * d ∣ d := by
      have eq := dvd_sub v h
      rwa [show z - p - (z - (p + d)) = d by ring] at eq
    have f : (2 : ℤ) ∣ 1 := (mul_dvd_mul_iff_right dn).mp (by simpa using e)
    norm_num at f
  rcases le_total B.card A.card with lt | lt
  · exact ⟨A, B, subA, subB, card, bn, lt, sep, rev⟩
  · exact ⟨B, A, subB, subA, card.trans (Nat.add_comm _ _), an, lt, rev, sep⟩

def AtMost (C : Finset ℤ) (k : ℕ) : Prop :=
  ∀ D ⊆ C, D.card = k + 1 → ¬ AddDissociated (D : Set ℤ)

theorem lower (oa : Odd a) (c : ∀ z ∈ C, 16 ∣ z - a)
    (dim : AtMost C (k + 1)) (small : k + 1 < 15)
    (u : U ⊆ C) (v : V ⊆ C) (ne : V.Nonempty) (sep : Separated U V) : AtMost U k := by
  obtain ⟨b, m, s, d⟩ := sep
  obtain ⟨x, hx⟩ := ne
  intro D sub eq dis
  have xd : x ∉ D := fun h => d x hx (s x (sub h))
  apply dim (insert x D) (insert_subset_iff.mpr ⟨v hx, sub.trans u⟩)
    (by rw [card_insert_of_notMem xd, eq])
  exact extend oa c (sub.trans u) (v hx) (fun z hz => s z (sub hz)) (d x hx)
    (by omega) dis

theorem cap (oa : Odd a) (c : ∀ z ∈ C, 16 ∣ z - a)
    (dim : AtMost C k) (small : k < 15) : 2 * C.card ≤ 2 ^ k := by
  induction k generalizing C with
  | zero =>
    have em : C = ∅ := by
      by_contra h
      obtain ⟨z, hz⟩ := nonempty_iff_ne_empty.mpr h
      have nz : z ≠ 0 := by
        have e := c z hz
        rw [Int.odd_iff] at oa
        omega
      exact dim {z} (singleton_subset_iff.mpr hz) rfl (by simpa using nz)
    simp [em]
  | succ k ih =>
    rw [pow_succ]
    by_cases hc : 1 < C.card
    · obtain ⟨U, V, u, v, eq, vn, vu, sep, rev⟩ := split_classes hc
      have h := ih (fun z hz => c z (u hz)) (lower oa c dim small u v vn sep) (by omega)
      omega
    have : 0 < 2 ^ k := by positivity
    omega

end Small963

open Finset
namespace Small963

variable {D P N : Finset ℤ} {x y t : ℤ}

def terms (D : Finset ℤ) (t : ℤ) : Finset ℤ :=
  (((D.powerset ×ˢ D.powerset).filter fun r => Disjoint r.1 r.2 ∧
    (r.1.card : ℤ) - r.2.card = t).image fun r => r.1.sum id - r.2.sum id)

theorem mem_terms : y ∈ terms D t ↔ ∃ P N : Finset ℤ, P ⊆ D ∧ N ⊆ D ∧
    Disjoint P N ∧ (P.card : ℤ) - N.card = t ∧ P.sum id - N.sum id = y := by
  simp [terms, and_assoc]

theorem term_insert {x : ℤ} (h : y ∈ terms (insert x D) t) :
    y ∈ terms D t ∨ y + x ∈ terms D (t + 1) ∨ y - x ∈ terms D (t - 1) := by
  obtain ⟨P, N, hp, hn, dj, eq, sum⟩ := mem_terms.mp h
  have drop (U : Finset ℤ) (sub : U ⊆ insert x D) : U.erase x ⊆ D :=
    fun a ha => (mem_insert.mp (sub (mem_of_mem_erase ha))).resolve_left (ne_of_mem_erase ha)
  have keep (U : Finset ℤ) (sub : U ⊆ insert x D) (n : x ∉ U) : U ⊆ D := by
    simpa [erase_eq_of_notMem n] using drop U sub
  by_cases p : x ∈ P
  · have pos := card_pos.mpr (show P.Nonempty from ⟨x, p⟩)
    right
    right
    refine mem_terms.mpr ⟨P.erase x, N, drop P hp, keep N hn (disjoint_left.mp dj p),
      dj.mono_left (erase_subset _ _), ?_, ?_⟩
    · rw [card_erase_of_mem p, Nat.cast_sub pos, Nat.cast_one]
      omega
    · rw [sum_erase_eq_sub p, ← sum]
      simp only [id_eq]
      ring
  by_cases n : x ∈ N
  · have pos := card_pos.mpr (show N.Nonempty from ⟨x, n⟩)
    right
    left
    refine mem_terms.mpr ⟨P, N.erase x, keep P hp p, drop N hn, dj.mono_right (erase_subset _ _),
      ?_, ?_⟩
    · rw [card_erase_of_mem n, Nat.cast_sub pos, Nat.cast_one]
      omega
    · rw [sum_erase_eq_sub n, ← sum]
      simp only [id_eq]
      ring
  exact Or.inl (mem_terms.mpr ⟨P, N, keep P hp p, keep N hn n, dj, eq, sum⟩)

def ways : ℕ → ℤ → ℕ
  | 0, t => if t = 0 then 1 else 0
  | n+1, t => ways n t + ways n (t + 1) + ways n (t - 1)

theorem term_count (D : Finset ℤ) (t : ℤ) : (terms D t).card ≤ ways D.card t := by
  induction D using Finset.induction_on generalizing t with
  | empty =>
    by_cases h : t = 0
    · simp [ways, terms, h, filter_singleton]
    · simp [ways, terms, h, Ne.symm h]
  | @insert x D hx ih =>
    let B := (terms D (t + 1)).image (fun z => z - x)
    let C := (terms D (t - 1)).image (fun z => z + x)
    have sub : terms (insert x D) t ⊆ terms D t ∪ B ∪ C := by
      intro y hy
      rcases term_insert hy with a | a | a
      · exact mem_union_left _ (mem_union_left _ a)
      · exact mem_union_left _ (mem_union_right _ (mem_image.mpr ⟨_, a, add_sub_cancel_right y x⟩))
      · exact mem_union_right _ (mem_image.mpr ⟨_, a, sub_add_cancel y x⟩)
    have hb : B.card ≤ ways D.card (t+1) := card_image_le.trans (ih _)
    have hc : C.card ≤ ways D.card (t-1) := card_image_le.trans (ih _)
    rw [card_insert_of_notMem hx, ways]
    exact (card_le_card sub).trans ((card_union_le _ _).trans
      (Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add (ih t) hb)) hc))

/-- Two possible imbalances for a point of the opposite residue class mod 16. -/
def pool (D : Finset ℤ) (t : ℤ) : Finset ℤ := terms D (t - 7) ∪ terms D (t + 9)
def allowance (k : ℕ) (t : ℤ) : ℕ := ways k (t - 7) + ways k (t + 9)

theorem pool_count (D : Finset ℤ) (t : ℤ) : (pool D t).card ≤ allowance D.card t :=
  (card_union_le ..).trans (Nat.add_le_add (term_count ..) (term_count ..))

theorem pool_insert {x : ℤ} (h : y ∈ pool (insert x D) 0) :
    y ∈ pool D 0 ∨ y + x ∈ pool D 1 ∨ y - x ∈ pool D (-1) := by
  rcases mem_union.mp h with h | h
  · rcases term_insert h with a | a | a
    · exact Or.inl (mem_union_left _ a)
    · exact Or.inr (Or.inl (mem_union_left _ a))
    · exact Or.inr (Or.inr (mem_union_left _ a))
  · rcases term_insert h with a | a | a
    · exact Or.inl (mem_union_right _ a)
    · exact Or.inr (Or.inl (mem_union_right _ a))
    · exact Or.inr (Or.inr (mem_union_right _ a))

end Small963

open Finset
namespace Small963

/-- Cover a product of nonempty integer sets by lines of slope ±1. On the
two edges through (min X, max Y), every sum occurs at most once, and
each difference occurs at most twice. This asymmetric count is useful
when the set of available differences is much smaller. -/
theorem corner (X Y L R : Finset ℤ) (xn : X.Nonempty) (yn : Y.Nonempty)
    (cov : ∀ x ∈ X, ∀ y ∈ Y, y + x ∈ L ∨ y - x ∈ R) :
    X.card + Y.card ≤ L.card + 2 * R.card + 1 := by
  let a := X.min' xn
  let b := Y.max' yn
  let U := X.image (fun x => b + x)
  let V := Y.image (fun y => y + a)
  let E := R.image (fun r => 2 * b - r)
  let F := R.image (fun r => r + 2 * a)
  have uc : U.card = X.card := card_image_of_injective X (by intro x y; dsimp; omega)
  have vc : V.card = Y.card := card_image_of_injective Y (by intro x y; dsimp; omega)
  have int : U ∩ V ⊆ {b + a} := by
    intro z hz
    obtain ⟨hz₁, hz₂⟩ := mem_inter.mp hz
    obtain ⟨x, hx, ex⟩ := mem_image.mp hz₁
    obtain ⟨y, hy, ey⟩ := mem_image.mp hz₂
    have xl : a ≤ x := X.min'_le x hx
    have yl : y ≤ b := Y.le_max' y hy
    exact mem_singleton.mpr (by omega)
  have sub : U ∪ V ⊆ L ∪ E ∪ F := by
    intro z hz
    rcases mem_union.mp hz with h | h
    · obtain ⟨x, hx, rfl⟩ := mem_image.mp h
      rcases cov x hx b (Y.max'_mem yn) with g | g
      · exact mem_union_left _ (mem_union_left _ g)
      · exact mem_union_left _ (mem_union_right _ (mem_image.mpr ⟨_, g, by omega⟩))
    · obtain ⟨y, hy, rfl⟩ := mem_image.mp h
      rcases cov a (X.min'_mem xn) y hy with g | g
      · exact mem_union_left _ (mem_union_left _ g)
      · exact mem_union_right _ (mem_image.mpr ⟨_, g, by omega⟩)
  have e := card_union_add_card_inter U V
  have i : (U ∩ V).card ≤ 1 := (card_le_card int).trans (by simp)
  have s := (card_le_card sub).trans (card_union_le _ _)
  have s' := card_union_le L E
  have e' : E.card ≤ R.card := card_image_le
  have f' : F.card ≤ R.card := card_image_le
  omega

end Small963

namespace Small963

theorem numeric (n : ℕ) (lt : n < 9) :
    allowance (n + 1) 0 + allowance (n + 1) 1 + 2 * allowance (n + 1) (-1) + 1 ≤
      2 ^ n := by
  interval_cases n <;> decide +kernel

end Small963

open Finset
namespace Small963

variable {D : Finset ℤ} {a y : ℤ}

theorem hit (dis : AddDissociated (D : Set ℤ))
    (fail : ¬ AddDissociated (↑(insert y D) : Set ℤ)) :
    ∃ P N : Finset ℤ, P ⊆ D ∧ N ⊆ D ∧ Disjoint P N ∧ P.sum id - N.sum id = y := by
  obtain ⟨U, V, uu, vv, dj, ne, eq⟩ := not_addDissociated_iff_exists_disjoint.mp fail
  have u : U ⊆ insert y D := uu
  have v : V ⊆ insert y D := vv
  have del (T : Finset ℤ) (s : T ⊆ insert y D) : T.erase y ⊆ D := by
    intro z hz
    exact (mem_insert.mp (s (mem_of_mem_erase hz))).resolve_left (ne_of_mem_erase hz)
  have keep (T : Finset ℤ) (s : T ⊆ insert y D) (n : y ∉ T) : T ⊆ D := by
    simpa [erase_eq_of_notMem n] using del T s
  by_cases hu : y ∈ U
  · refine ⟨V, U.erase y, keep V v (disjoint_left.mp dj hu), del U u,
      dj.symm.mono_right (erase_subset _ _), ?_⟩
    change (∑ z ∈ V, z) - (∑ z ∈ U.erase y, z) = y
    rw [sum_erase_eq_sub hu, ← eq]
    ring
  by_cases hv : y ∈ V
  · refine ⟨U, V.erase y, keep U u hu, del V v, dj.mono_right (erase_subset _ _), ?_⟩
    change (∑ z ∈ U, z) - (∑ z ∈ V.erase y, z) = y
    rw [sum_erase_eq_sub hv, eq]
    ring
  exact (ne (dis (show (U : Set ℤ) ⊆ D from keep U u hu)
    (show (V : Set ℤ) ⊆ D from keep V v hv) eq)).elim

theorem across (oa : Odd a) (c : ∀ z ∈ D, 16 ∣ z - a)
    (opp : 16 ∣ y - (a + 8)) (size : D.card ≤ 10) (dis : AddDissociated (D : Set ℤ))
    (fail : ¬ AddDissociated (↑(insert y D) : Set ℤ)) : y ∈ pool D 0 := by
  obtain ⟨P, N, p, n, dj, sum⟩ := hit dis fail
  let t := (P.card : ℤ) - N.card
  have r : (16 : ℤ) ∣ y - t * a := by rw [← sum]; exact residue_diff c p n
  have ha : (16 : ℤ) ∣ 8 * a - 8 := by
    rw [Int.odd_iff] at oa
    omega
  have e : (16 : ℤ) ∣ (9 - t) * a := by
    rw [show (9 - t) * a = y - t * a - (y - (a + 8)) + (8 * a - 8) by ring]
    exact dvd_add (dvd_sub r opp) ha
  have h := cancel16 oa e
  have psize := card_le_card p
  have nsize := card_le_card n
  have v : t = 0 - 7 ∨ t = 0 + 9 := by unfold t at *; omega
  apply mem_union.mpr
  exact v.imp (fun e => mem_terms.mpr ⟨P, N, p, n, dj, e, sum⟩)
    (fun e => mem_terms.mpr ⟨P, N, p, n, dj, e, sum⟩)

end Small963

open Finset
namespace Small963

variable {C U V Y : Finset ℤ} {a : ℤ} {k : ℕ}

theorem grid_step {D : Finset ℤ} (small : k < 9) (size : D.card = k + 1)
    (vn : V.Nonempty) (miss : ¬ Y ⊆ pool D 0)
    (cover : ∀ x ∈ V, Y ⊆ pool (insert x D) 0) : V.card + Y.card ≤ 2 ^ k := by
  let T := Y \ pool D 0
  have tn : T.Nonempty := by
    obtain ⟨z, hz, nz⟩ := not_subset.mp miss
    exact ⟨z, mem_sdiff.mpr ⟨hz, nz⟩⟩
  have cr := corner V T (pool D 1) (pool D (-1)) vn tn (by
    intro x hx y hy
    obtain ⟨hy', n⟩ := mem_sdiff.mp hy
    exact (pool_insert (cover x hx hy')).resolve_left n)
  have h : Y.card ≤ T.card + (pool D 0).card := card_le_card_sdiff_add_card
  have count (t : ℤ) : (pool D t).card ≤ allowance (k+1) t := by
    rw [← size]
    exact pool_count D t
  have a₀ := count 0
  have a₁ := count 1
  have a₂ := count (-1)
  have num := numeric k small
  omega

/-- If every full dissociated subset of the large class represents the
same targets with imbalance −7 or 9, those targets count against the
class's own binary-tree bound. -/
theorem capacity (oa : Odd a) (c : ∀ z ∈ C, 16 ∣ z - a) (small : k < 10)
    (big : 2 ^ k < 2 * C.card) (dim : AtMost C (k + 1))
    (targets : ∀ D ⊆ C, D.card = k + 1 → AddDissociated (D : Set ℤ) → Y ⊆ pool D 0) :
    C.card + Y.card ≤ 2 ^ k := by
  induction k generalizing C with
  | zero =>
    have cc := cap oa c dim (by decide)
    norm_num at cc big ⊢
    obtain ⟨x, hx⟩ := card_pos.mp (by omega : 0 < C.card)
    have nz : x ≠ 0 := by
      have e := c x hx
      rw [Int.odd_iff] at oa
      omega
    have sub := targets {x} (singleton_subset_iff.mpr hx) rfl (by simpa using nz)
    have b := (card_le_card sub).trans (pool_count _ _)
    rw [card_singleton, show allowance 1 0 = 0 by decide] at b
    omega
  | succ k ih =>
    rw [pow_succ] at big ⊢
    have pow : 0 < 2 ^ k := by positivity
    obtain ⟨U, V, u, v, eq, vn, vu, sep, rev⟩ := split_classes (C := C) (by omega)
    have un := card_pos.mp ((card_pos.mpr vn).trans_le vu)
    have ud := lower oa c dim (by omega) u v vn sep
    have vd := lower oa c dim (by omega) v u un rev
    have uc := cap oa (fun x hx => c x (u hx)) ud (by omega)
    have vc := cap oa (fun x hx => c x (v hx)) vd (by omega)
    rw [pow_succ] at uc vc
    by_cases t : ∀ D ⊆ U, D.card = k + 1 → AddDissociated (D : Set ℤ) → Y ⊆ pool D 0
    · have b := ih (fun z hz => c z (u hz)) (by omega) (by omega) ud t
      omega
    push Not at t
    obtain ⟨D, du, size, dis, miss⟩ := t
    obtain ⟨b, m, same, diff⟩ := sep
    have cover : ∀ x ∈ V, Y ⊆ pool (insert x D) 0 := by
      intro x hx
      have xd : x ∉ D := fun h => diff x hx (same x (du h))
      refine targets (insert x D) (insert_subset_iff.mpr ⟨v hx, du.trans u⟩)
        (by rw [card_insert_of_notMem xd, size]) ?_
      exact extend oa c (du.trans u) (v hx) (fun z hz => same z (du hz)) (diff x hx)
        (by omega) dis
    have ub := grid_step (by omega) size vn miss cover
    omega

end Small963

open Finset
namespace Small963

variable {C O D : Finset ℤ} {k : ℕ}

/-- Negating selected generators just translates the set of subset sums. -/
theorem dissociated_abs (dis : AddDissociated (D : Set ℤ)) :
    AddDissociated (↑(D.image abs) : Set ℤ) := by
  have inj : Set.InjOn abs (D : Set ℤ) := by
    intro x hx y hy eq
    by_contra ne
    have op : x + y = 0 := by
      rcases abs_choice x with h | h <;> rcases abs_choice y with g | g <;> omega
    have d : ({x, y} : Finset ℤ) ⊆ D :=
      insert_subset_iff.mpr ⟨hx, singleton_subset_iff.mpr hy⟩
    have e : ({x, y} : Finset ℤ) = ∅ :=
      dis (show (↑({x, y} : Finset ℤ) : Set ℤ) ⊆ D from d)
        (show (↑(∅ : Finset ℤ) : Set ℤ) ⊆ D from empty_subset D)
        (by simp [ne, op])
    simp at e
  let turn := fun P : Finset ℤ => D.filter (fun x => if 0 ≤ x then x ∈ P else x ∉ P)
  have shift (P : Finset ℤ) (sub : P ⊆ D) :
      (turn P).sum id = (∑ x ∈ P.image abs, x) + ∑ x ∈ D, (if 0 ≤ x then 0 else x) := by
    have ip : Set.InjOn abs (P : Set ℤ) := inj.mono (show (P : Set ℤ) ⊆ D from sub)
    have a : (∑ x ∈ D, if x ∈ P then |x| else 0) = ∑ x ∈ P.image abs, x := by
      rw [sum_ite_mem, inter_eq_right.mpr sub, sum_image ip]
    unfold turn
    rw [sum_filter, ← a, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    by_cases h : 0 ≤ i
    · simp [h, abs_of_nonneg h]
    · by_cases v : i ∈ P <;> simp [v, h, abs_of_neg (lt_of_not_ge h)]
  intro X hx Y hy eq
  obtain ⟨P, p, rfl⟩ := subset_image_iff.mp (show X ⊆ D.image abs from hx)
  obtain ⟨N, n, rfl⟩ := subset_image_iff.mp (show Y ⊆ D.image abs from hy)
  have e : turn P = turn N := by
    apply dis (show (turn P : Set ℤ) ⊆ D from filter_subset _ _)
      (show (turn N : Set ℤ) ⊆ D from filter_subset _ _)
    change (turn P).sum id = (turn N).sum id
    change (∑ x ∈ P.image abs, x) = ∑ x ∈ N.image abs, x at eq
    rw [shift P p, shift N n, eq]
  suffices P = N by rw [this]
  ext x
  by_cases h : x ∈ D
  · have a : x ∈ turn P ↔ x ∈ turn N := by rw [e]
    by_cases b : 0 ≤ x
    · simpa [turn, h, b] using a
    · exact not_iff_not.mp (by simpa [turn, h, b] using a)
  exact iff_of_false (fun u => h (p u)) (fun u => h (n u))

def orient (x : ℤ) := if x % 4 = 1 then x else -x

theorem orient_props {x : ℤ} (h : 0 < x ∧ Odd x) :
    |orient x| = x ∧ orient x % 4 = 1 := by
  obtain ⟨p, o⟩ := h
  rw [Int.odd_iff] at o
  unfold orient
  split <;> simp [abs_of_pos p] <;> omega

theorem oriented (ho : ∀ x ∈ O, 0 < x ∧ Odd x) (dim : AtMost O k) :
    ∃ C : Finset ℤ, C.card = O.card ∧ (∀ z ∈ C, z % 4 = 1) ∧ AtMost C k := by
  let C := O.image orient
  have prop (x : ℤ) (hx : x ∈ C) : |x| ∈ O ∧ x % 4 = 1 := by
    obtain ⟨z, hz, rfl⟩ := mem_image.mp hx
    obtain ⟨e, v⟩ := orient_props (ho z hz)
    exact ⟨e.symm ▸ hz, v⟩
  have inj : Set.InjOn orient (O : Set ℤ) := by
    intro x hx y hy eq
    exact (orient_props (ho _ hx)).1.symm.trans
      ((congrArg abs eq).trans (orient_props (ho _ hy)).1)
  refine ⟨C, card_image_of_injOn inj, fun x hx => (prop x hx).2, ?_⟩
  intro D sub eq dis
  have i : Set.InjOn abs (D : Set ℤ) := by
    intro x hx y hy e
    have p := (prop x (sub hx)).2
    have q := (prop y (sub hy)).2
    rcases abs_choice x with h | h <;> rcases abs_choice y with g | g <;> omega
  apply dim (D.image abs) _ ((card_image_of_injOn i).trans eq) (dissociated_abs dis)
  intro x hx
  obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
  exact (prop _ (sub hy)).1

end Small963

open Finset
namespace Small963

variable {C X Y O : Finset ℤ} {k : ℕ} {a : ℤ}

private theorem heavy (oa : Odd a) (small : k < 10) (dim : AtMost C (k + 1))
    (sub : X ⊆ C) (ys : Y ⊆ C) (same : ∀ z ∈ X, 16 ∣ z - a)
    (other : ∀ z ∈ Y, 16 ∣ z - (a + 8)) (big : 2 ^ k < 2 * X.card) :
    X.card + Y.card ≤ 2 ^ k := by
  refine capacity oa same small big (fun D ds => dim D (ds.trans sub)) ?_
  intro D dx sz dis y hy
  have d := other y hy
  have yd : y ∉ D := by
    intro h
    have := same y (dx h)
    omega
  apply across oa (fun z hz => same z (dx hz)) d (by omega) dis
  exact dim (insert y D) (insert_subset_iff.mpr ⟨ys hy, dx.trans sub⟩)
    (by rw [card_insert_of_notMem yd, sz])

/-- One class modulo eight, allowing either sign. -/
theorem class_eight (oa : Odd a) (small : k < 10) (dim : AtMost C (k + 1))
    (same : ∀ z ∈ C, 8 ∣ z - a) : C.card ≤ 2 ^ k := by
  let X := C.filter (fun z => 16 ∣ z - a)
  let Y := C.filter (fun z => ¬ 16 ∣ z - a)
  have card : X.card + Y.card = C.card := card_filter_add_card_filter_not _
  have x : X ⊆ C := filter_subset _ _
  have y : Y ⊆ C := filter_subset _ _
  have p (z) (hz : z ∈ X) : 16 ∣ z - a := (mem_filter.mp hz).2
  have q (z) (hz : z ∈ Y) : 16 ∣ z - (a + 8) := by
    have h := same z (y hz)
    have e : ¬ 16 ∣ z - a := (mem_filter.mp hz).2
    omega
  by_cases h : 2 ^ k < 2 * X.card
  · exact card ▸ heavy oa small dim x y p q h
  by_cases g : 2 ^ k < 2 * Y.card
  · have o : Odd (a + 8) := by rw [Int.odd_iff] at oa ⊢; omega
    have t := heavy o small dim y x q (by intro z hz; have := p z hz; omega) g
    omega
  omega

/-- Any set of more than 2^d distinct odd positive integers, for 1 ≤ d ≤ 10,
has a dissociated (d+1)-subset. -/
theorem odd_bound {d : ℕ} (ld : 1 ≤ d) (ud : d ≤ 10) (ho : ∀ z ∈ O, 0 < z ∧ Odd z)
    (dim : ∀ D ⊆ O, D.card = d + 1 → ¬ AddDissociated (D : Set ℤ)) :
    O.card ≤ 2 ^ d := by
  obtain ⟨C, card, ha, hd⟩ := oriented ho dim
  obtain _ | k := d
  · omega
  have sm : k < 10 := by omega
  let X := C.filter (fun z => 8 ∣ z - 1)
  let Y := C.filter (fun z => ¬ 8 ∣ z - 1)
  have ex : X.card + Y.card = C.card := card_filter_add_card_filter_not _
  have subX : X ⊆ C := filter_subset _ _
  have subY : Y ⊆ C := filter_subset _ _
  have dx : AtMost X (k+1) := fun D ds => hd D (ds.trans subX)
  have dy : AtMost Y (k+1) := fun D ds => hd D (ds.trans subY)
  have bx := class_eight (a := 1) (by decide) sm dx (fun z hz => (mem_filter.mp hz).2)
  have by' := class_eight (a := 5) (by decide) sm dy (by
    intro z hz
    have e : ¬ 8 ∣ z - 1 := (mem_filter.mp hz).2
    have := ha z (subY hz)
    omega)
  rw [pow_succ]
  omega

end Small963

theorem OMA.solution : OMA.R_Erdos963_erdos_963_variants_positive_R1_H2_R1.H1 := by
  intro k hk small O ho hd
  exact Small963.odd_bound (by omega) small ho hd
