import OMAReductions.R_Erdos963_erdos_963_variants_positive_R1_H2_R1
-- Credit: @TanmayPatil-1
-- SPDX-License-Identifier: Apache-2.0

/-
Erdős 963, positive variant. An unconditional bound through dimension twelve.

Orient the points to be 1 modulo 4, retaining their original absolute values.
For each of the two resulting classes modulo 8 prove a bound of 2^(d-1).
The two parts of one class modulo 16 are C (larger) and Y. Every dissociated
d-set in C must express every point of Y using coefficients summing to −7 or 9.

For d ≤ 10 the key lemma is capacity. Split C using the parity of normalized differences.
If every large enough basis in the larger part still represents Y, descend.
Otherwise start with a basis E that misses some target. For each x in the
other part, E together with x represents every missed target y. Either
y+x or y−x must belong to a small set. Count only the two edges of the
product that meet at (min x, max y). Each sum is used once at most and each
difference twice at most. The count at d=10 is
46 + 156 + 2 * 18 + 1 = 239 ≤ 256. All numeric checks use kernel reduction.

In dimensions eleven and twelve split each class into four parts mod 32.
The fourteen-point lemma follows Plasma's affine dissociation argument:
https://erdosproblems.ai/wiki/research/erdos_963/affine_fourteen .
At dimension twelve the sparse configurations reduce to a common incidence
condition on three sets J, T, Y with |J|+|T|+|Y| > 2048. In the final count
two different residues bound the surviving edge sums from opposite sides.
The lower bound 1613 and upper bound 1598 are incompatible.

Related work on residue trees and grids, including the earlier positive
one-class result, is described at
https://erdosproblems.ai/wiki/research/erdos_963/proof_sketch .
The argument here allows signed representatives and uses an asymmetric
two-edge count. The parent odd-set reduction is due to @Yass89.
-/

namespace Small963
private theorem transfer_dvd {m x y : ℤ} (h : m ∣ x) (e : y = x) : m ∣ y := by
  rw [e]
  exact h
end Small963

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

variable {X U V : Finset ℤ} {a g b m : ℤ}

def Same (X : Finset ℤ) (a g : ℤ) := ∀ z ∈ X, g ∣ z - a

theorem Same.sub {Y : Finset ℤ} (c : Same X a g) (s : Y ⊆ X) : Same Y a g :=
  fun z hz => c z (s hz)

theorem Same.weaken (c : Same X a g) (d : m ∣ g) : Same X a m :=
  fun z hz => d.trans (c z hz)

theorem Same.center (c : Same X a g) (d : g ∣ b-a) : Same X b g := by
  intro z hz
  refine transfer_dvd (dvd_sub (c z hz) d) ?_
  ring

structure Halves (X U V : Finset ℤ) (a g : ℤ) : Prop where
  nz : g ≠ 0
  left : U ⊆ X
  right : V ⊆ X
  sum : X.card = U.card + V.card
  ne : U.Nonempty
  ne' : V.Nonempty
  base : Same X a g
  first : Same U a (2*g)
  second : Same V (a+g) (2*g)

theorem half_miss (nz : g ≠ 0) (d : 2*g ∣ b-(a+g)) : ¬ 2*g ∣ b-a := by
  intro e
  have f : 2*g ∣ g := by refine transfer_dvd (dvd_sub e d) ?_; ring
  have z : (2 : ℤ) ∣ 1 := (mul_dvd_mul_iff_right nz).mp (by simpa using f)
  omega

theorem Halves.sep (h : Halves X U V a g) : Separated U V :=
  ⟨a,2*g,h.first,fun z hz => half_miss h.nz (h.second z hz)⟩

theorem Halves.flip (h : Halves X U V a g) : Halves X V U (a+g) g where
  nz := h.nz
  left := h.right
  right := h.left
  sum := h.sum.trans (Nat.add_comm ..)
  ne := h.ne'
  ne' := h.ne
  base := h.base.center (by simp)
  first := h.second
  second := by
    apply h.first.center
    refine transfer_dvd (dvd_refl (2*g)) ?_
    ring

theorem split_fixed (c : Same X a g) (x : a ∈ X) (q : b ∈ X)
    (diff : ¬ 2*g ∣ b-a) :
    ∃ p ∈ X, ∃ U V, Halves X U V p g ∧ V.card ≤ U.card := by
  have nz : g ≠ 0 := by
    intro z
    apply diff
    simpa [z] using c b q
  let test := fun z => 2*g ∣ z-a
  let A := X.filter test
  let B := X.filter (fun z => ¬ test z)
  have h : Halves X A B a g := {
    nz := nz
    left := filter_subset _ _
    right := filter_subset _ _
    sum := (card_filter_add_card_filter_not _).symm
    ne := ⟨a,mem_filter.mpr ⟨x,by simp [test]⟩⟩
    ne' := ⟨b,mem_filter.mpr ⟨q,diff⟩⟩
    base := c
    first := fun _ hz => (mem_filter.mp hz).2
    second := fun z hz => second_class (c z (mem_filter.mp hz).1) (mem_filter.mp hz).2 }
  rcases le_total B.card A.card with s | s
  · exact ⟨a,x,A,B,h,s⟩
  have e := h.second b (mem_filter.mpr ⟨q,diff⟩)
  have f := h.flip
  refine ⟨b,q,B,A,⟨nz,f.left,f.right,f.sum,f.ne,f.ne',?_,?_,?_⟩,s⟩
  · exact c.center (c b q)
  · exact f.first.center e
  · apply f.second.center
    refine transfer_dvd (e) ?_
    ring

theorem split_finer (c : Same X a m) (big : 1 < X.card) :
    ∃ g, m ∣ g ∧ ∃ p ∈ X, ∃ U V, Halves X U V p g ∧ V.card ≤ U.card := by
  obtain ⟨p,hp,q,hq,ne⟩ := one_lt_card.mp big
  let g := X.gcd (fun z => z - p)
  have div : Same X p g := fun _ hz => gcd_dvd hz
  have fine : m ∣ g := dvd_gcd fun z hz => (c.center (c p hp)) z hz
  have nz : g ≠ 0 := by
    have e := div q hq
    intro h
    rw [h,zero_dvd_iff] at e
    exact ne (sub_eq_zero.mp e).symm
  have witness : ∃ y ∈ X, ¬ 2*g ∣ y-p := by
    by_contra! no
    have t : 2*g ∣ g := dvd_gcd no
    have e : (2 : ℤ) ∣ 1 := (mul_dvd_mul_iff_right nz).mp (by simpa using t)
    omega
  obtain ⟨y,hy,miss⟩ := witness
  exact ⟨g,fine,split_fixed div hp hy miss⟩

theorem split_unit (c : Same X a 16) (big : 1 < X.card) :
    ∃ g, (g = 16 ∨ 32 ∣ g) ∧ ∃ p ∈ X, ∃ U V, Halves X U V p g ∧ V.card ≤ U.card := by
  obtain ⟨p,hp⟩ := card_pos.mp (show 0 < X.card by omega)
  by_cases test : Same X p 32
  · obtain ⟨g,d,h⟩ := split_finer test big
    exact ⟨g,Or.inr d,h⟩
  unfold Same at test
  push Not at test
  obtain ⟨y,hy,miss⟩ := test
  exact ⟨16,Or.inl rfl,split_fixed (c.center (c p hp)) hp hy (by norm_num; exact miss)⟩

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

variable {a b m t y x p q r : ℤ} {D C : Finset ℤ}

theorem term_mod (c : ∀ z ∈ D, m ∣ z - b) (h : y ∈ terms D t) : m ∣ y - t * b := by
  obtain ⟨P, N, hp, hn, _, rfl, rfl⟩ := mem_terms.mp h
  exact residue_diff c hp hn

theorem short_hit (oa : Odd a) (c : ∀ z ∈ D, 16 ∣ z - a) (cy : 16 ∣ y - a)
    (sz : D.card ≤ 5) (dis : AddDissociated (D : Set ℤ))
    (fail : ¬ AddDissociated (↑(insert y D) : Set ℤ)) : y ∈ terms D 1 := by
  obtain ⟨P, N, hp, hn, dj, eq⟩ := hit dis fail
  have u := residue_diff c hp hn
  rw [eq] at u
  have v : (16 : ℤ) ∣ ((P.card : ℤ) - N.card - 1) * a := by
    refine transfer_dvd (dvd_sub cy u) ?_
    ring
  have bd := cancel16 oa v
  have pc := card_le_card hp
  have nc := card_le_card hn
  exact mem_terms.mpr ⟨P, N, hp, hn, dj, by omega, eq⟩

private theorem zero_term (h : y ∈ terms ∅ t) : y = 0 ∧ t = 0 := by
  obtain ⟨P, N, hp, hn, _, rfl, rfl⟩ := mem_terms.mp h
  simp only [subset_empty] at hp hn
  subst P N
  simp

private theorem single_term (h : y ∈ terms {p} t) :
    (t = 0 ∧ y = 0) ∨ (t = 1 ∧ y = p) ∨ (t = -1 ∧ y = -p) := by
  change y ∈ terms (insert p ∅) t at h
  rcases term_insert h with e | e | e <;> have := zero_term e <;> omega

private theorem pair_term (h : y ∈ terms {p,q} t) :
    (t = 0 ∧ (y = 0 ∨ y = p-q ∨ y = q-p)) ∨
    (t = 1 ∧ (y = p ∨ y = q)) ∨ (t = -1 ∧ (y = -p ∨ y = -q)) ∨
    (t = 2 ∧ y = p+q) ∨ (t = -2 ∧ y = -p-q) := by
  rcases term_insert h with e | e | e <;> have := single_term e <;> omega

theorem triple_two (h : y ∈ terms {p,q,r} 2) :
    y = p+q ∨ y = p+r ∨ y = q+r := by
  rcases term_insert h with e | e | e <;> have := pair_term e <;> omega

theorem triple_zero (h : y ∈ terms {p,q,r} 0) (pq : p < q) (qr : q < r)
    (pos : 0 < y) : y = q-p ∨ y = r-p ∨ y = r-q := by
  rcases term_insert h with e | e | e <;> have := pair_term e <;> omega

theorem short_three (oa : Odd a) (c : ∀ z ∈ C, 16 ∣ z - a) (cp : p ∈ C) (cq : q ∈ C)
    (cr : r ∈ C) (pq : p < q) (qr : q < r) :
    AddDissociated (↑({r,q,p} : Finset ℤ) : Set ℤ) := by
  have np : p ≠ 0 := by
    have := c p cp
    rw [Int.odd_iff] at oa
    omega
  have one : AddDissociated (↑({p} : Finset ℤ) : Set ℤ) := by simpa using np
  have two : AddDissociated (↑({q,p} : Finset ℤ) : Set ℤ) := by
    by_contra fail
    have h := short_hit oa (D := {p}) (by simpa using c p cp) (c q cq)
      (by simp) one fail
    have := single_term h
    omega
  by_contra fail
  have h := short_hit oa (D := {q,p}) (by simp [c q cq, c p cp]) (c r cr)
    (by simp [show q ≠ p by omega]) two fail
  have := pair_term h
  omega

theorem short_four {s : ℤ} (oa : Odd a) (c : ∀ z ∈ C, 16 ∣ z - a) (cp : p ∈ C)
    (cq : q ∈ C) (cr : r ∈ C) (cs : s ∈ C) (pq : p < q) (qr : q < r) (rs : r < s)
    (fail : ¬ AddDissociated (↑({s,r,q,p} : Finset ℤ) : Set ℤ)) :
    p + s = q + r := by
  have e := short_hit oa (D := {r,q,p}) (by simp [c r cr, c q cq, c p cp]) (c s cs)
    (by simp [show r ≠ q by omega, show r ≠ p by omega, show q ≠ p by omega])
    (short_three oa c cp cq cr pq qr) fail
  rcases term_insert e with u | u | u <;> have := pair_term u <;> omega

/-- If a separated triple and pair fail, some sum or difference of the pair
is already a sum or difference of two of the three points. -/
def Block (p q r x y : ℤ) : Prop :=
  y + x = p + q ∨ y + x = p + r ∨ y + x = q + r ∨
  y - x = q - p ∨ y - x = r - p ∨ y - x = r - q

theorem short_five {U V : Finset ℤ} (oa : Odd a) (c : ∀ z ∈ C, 16 ∣ z - a)
    (dim : AtMost C 4) (u : U ⊆ C) (v : V ⊆ C) (sep : Separated U V)
    (cp : p ∈ U) (cq : q ∈ U) (cr : r ∈ U) (cx : x ∈ V) (cy : y ∈ V)
    (pq : p < q) (qr : q < r) (xy : x < y) : Block p q r x y := by
  obtain ⟨b,m,A,B⟩ := sep
  let T : Finset ℤ := {p,q,r}
  have sub : T ⊆ U := by simp [T, insert_subset_iff, cp, cq, cr]
  have cnt : T.card = 3 := by
    simp [T, show p ≠ q by omega, show p ≠ r by omega, show q ≠ r by omega]
  have dis : AddDissociated (T : Set ℤ) := by
    rw [show T = {r,q,p} by ext; simp [T]; tauto]
    exact short_three oa c (u cp) (u cq) (u cr) pq qr
  have cross : ∀ z ∈ T, m ∣ z - b := fun z hz => A z (sub hz)
  have e := extend oa c (sub.trans u) (v cx) cross (B _ cx) (by omega) dis
  have xd : x ∉ T := fun h => B x cx (cross x h)
  have yd : y ∉ insert x T := by
    intro h
    exact B y cy (cross y ((mem_insert.mp h).resolve_left (by omega)))
  have full := insert_subset_iff.mpr ⟨v cx, sub.trans u⟩
  have card : (insert x T).card = 4 := by rw [card_insert_of_notMem xd, cnt]
  have f := short_hit oa (fun z hz => c z (full hz)) (c y (v cy)) (by omega) e
    (dim _ (insert_subset_iff.mpr ⟨v cy, full⟩) (by rw [card_insert_of_notMem yd, card]))
  unfold Block
  rcases term_insert f with j | j | j
  · exact (B y cy (by simpa using term_mod cross j)).elim
  · have := triple_two j
    omega
  · have := triple_zero j pq qr (by omega)
    omega

end Small963

open Finset
namespace Small963
variable {a p q r s x y z w : ℤ} {C U V : Finset ℤ}

theorem two_lengths (pq : p < q) (qr : q < r) (cen : p+s = q+r)
    (low : x+y < q+r) (one : Block q r s x y)
    (two : Block p q s x y) (three : Block p r s x y) :
    y - x = q - p ∨ y - x = r - p := by
  unfold Block at *
  by_contra bad
  have u : y-x = r-q := by omega
  have v : y+x = p+q := by omega
  omega

theorem four_points {T : Finset ℤ} (c : T.card = 4) :
    ∃ p q r s : ℤ, p ∈ T ∧ q ∈ T ∧ r ∈ T ∧ s ∈ T ∧ p < q ∧ q < r ∧ r < s := by
  let f := T.orderEmbOfFin c
  exact ⟨f 0, f 1, f 2, f 3, T.orderEmbOfFin_mem c _, T.orderEmbOfFin_mem c _,
    T.orderEmbOfFin_mem c _, T.orderEmbOfFin_mem c _, f.strictMono (by decide),
    f.strictMono (by decide), f.strictMono (by decide)⟩

theorem parallelogram (oa : Odd a) (c : ∀ z ∈ C, 16 ∣ z-a)
    (sub : U ⊆ C) (d : AtMost U 3) (hp : p ∈ U) (hq : q ∈ U) (hr : r ∈ U)
    (hs : s ∈ U) (pq : p < q) (qr : q < r) (rs : r < s) : p+s = q+r := by
  apply short_four oa c (sub hp) (sub hq) (sub hr) (sub hs) pq qr rs
  exact d _ (by simp [insert_subset_iff,hp,hq,hr,hs])
    (by simp [show s ≠ r by omega, show s ≠ q by omega, show s ≠ p by omega,
      show r ≠ q by omega, show r ≠ p by omega, show q ≠ p by omega])

private theorem two_quads (oa : Odd a) (c : ∀ z ∈ C, 16 ∣ z - a)
    (dim : AtMost C 4) (u : U ⊆ C) (v : V ⊆ C) (sep : Separated U V)
    (hp : p ∈ U) (hq : q ∈ U) (hr : r ∈ U) (hs : s ∈ U)
    (hx : x ∈ V) (hy : y ∈ V) (hz : z ∈ V) (hw : w ∈ V)
    (pq : p < q) (qr : q < r) (rs : r < s) (xy : x < y) (yz : y < z) (zw : z < w)
    (cp : p+s = q+r) (cx : x+w = y+z) (long : s-p ≤ w-x) : False := by
  have l := short_five oa c dim u v sep hp hq hr hx hw pq qr (by omega)
  have h := short_five oa c dim u v sep hq hr hs hx hw qr rs (by omega)
  have eq : x+w = q+r := by unfold Block at l h; omega
  have small (j : ℤ) (hj : j ∈ V) (xj : x < j) (jw : j < w) :
      j-x = q-p ∨ j-x = r-p := by
    apply two_lengths pq qr cp (show x+j < q+r by omega)
    · exact short_five oa c dim u v sep hq hr hs hx hj qr rs xj
    · exact short_five oa c dim u v sep hp hq hs hx hj pq (by omega) xj
    · exact short_five oa c dim u v sep hp hr hs hx hj (by omega) rs xj
  have Ly := small _ hy xy (by omega)
  have Lz := small _ hz (by omega) zw
  have same : x = p := by omega
  obtain ⟨b,m,A,B⟩ := sep
  exact B _ hx (A _ (same.symm ▸ hp))

theorem seven_cap (oa : Odd a) (c : ∀ z ∈ C, 16 ∣ z - a) (dim : AtMost C 4) :
    C.card ≤ 7 := by
  by_contra big
  obtain ⟨U,V,u,v,count,vn,vu,sep,rev⟩ := split_classes (C := C) (by omega)
  have un := card_pos.mp ((card_pos.mpr vn).trans_le vu)
  have du := lower oa c dim (by decide) u v vn sep
  have dv := lower oa c dim (by decide) v u un rev
  have cu := cap oa (fun z hz => c z (u hz)) du (by decide)
  have cv := cap oa (fun z hz => c z (v hz)) dv (by decide)
  norm_num at cu cv
  obtain ⟨p,q,r,s,hp,hq,hr,hs,pq,qr,rs⟩ := four_points (T := U) (by omega)
  obtain ⟨x,y,z,w,hx,hy,hz,hw,xy,yz,zw⟩ := four_points (T := V) (by omega)
  have cp := parallelogram oa c u du hp hq hr hs pq qr rs
  have cx := parallelogram oa c v dv hx hy hz hw xy yz zw
  rcases le_total (s-p) (w-x) with e | e
  · exact two_quads oa c dim u v sep hp hq hr hs hx hy hz hw pq qr rs xy yz zw cp cx e
  · exact two_quads oa c dim v u rev hx hy hz hw hp hq hr hs xy yz zw pq qr rs cx cp e

theorem seven_tree (oa : Odd a) (c : ∀ z ∈ C, 16 ∣ z - a) {k : ℕ}
    (small : k+4 < 15) (dim : AtMost C (k+4)) : C.card ≤ 7 * 2^k := by
  induction k generalizing C with
  | zero => simpa using seven_cap oa c dim
  | succ k ih =>
    by_cases big : 1 < C.card
    · obtain ⟨U,V,u,v,count,vn,vu,sep,rev⟩ := split_classes big
      have un := card_pos.mp ((card_pos.mpr vn).trans_le vu)
      have du := lower (k := k+4) oa c dim small u v vn sep
      have dv := lower (k := k+4) oa c dim small v u un rev
      have cu := ih (fun z hz => c z (u hz)) (by omega) du
      have cv := ih (fun z hz => c z (v hz)) (by omega) dv
      rw [pow_succ, ← mul_assoc]
      omega
    have : 0 < 7 * 2^(k+1) := by positivity
    omega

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

variable {a b g y v : ℤ} {C X Y U V D L H : Finset ℤ}

theorem across_11 (oa : Odd a) (c : ∀ z ∈ D, 16 ∣ z - a)
    (opp : 16 ∣ y - (a + 8)) (size : D.card ≤ 11) (dis : AddDissociated (D : Set ℤ))
    (fail : ¬ AddDissociated (↑(insert y D) : Set ℤ)) : y ∈ pool D 0 := by
  obtain ⟨P, N, p, n, dj, sum⟩ := hit dis fail
  let t := (P.card : ℤ) - N.card
  have r : (16 : ℤ) ∣ y - t * a := by rw [← sum]; exact residue_diff c p n
  have ha : (16 : ℤ) ∣ 8 * a - 8 := by
    rw [Int.odd_iff] at oa
    omega
  have e : (16 : ℤ) ∣ (9 - t) * a := by
    refine transfer_dvd (dvd_add (dvd_sub r opp) ha) ?_
    ring
  have h := cancel16 oa e
  have psize := card_le_card p
  have nsize := card_le_card n
  have v : t = 0 - 7 ∨ t = 0 + 9 := by unfold t at *; omega
  apply mem_union.mpr
  exact v.imp (fun e => mem_terms.mpr ⟨P, N, p, n, dj, e, sum⟩)
    (fun e => mem_terms.mpr ⟨P, N, p, n, dj, e, sum⟩)

def Full (X Y : Finset ℤ) : Prop :=
  ∀ D ⊆ X, D.card = 11 → AddDissociated (D : Set ℤ) → Y ⊆ pool D 0

def Charged (U L : Finset ℤ) : Prop :=
  ∀ D ⊆ U, D.card = 10 → AddDissociated (D : Set ℤ) → L ⊆ pool D 0

theorem full_of_dimension (oa : Odd a) (x : X ⊆ C) (s : Y ⊆ C)
    (c : Same X a 16) (o : Same Y (a+8) 16) (dim : AtMost C 11) : Full X Y := by
  intro D d sz dis y hy
  have oy := o y hy
  have yd : y ∉ D := by
    intro h
    have := c y (d h)
    omega
  apply across_11 oa (c.sub d) oy (by omega) dis
  exact dim (insert y D) (insert_subset_iff.mpr ⟨s hy,d.trans x⟩)
    (by rw [card_insert_of_notMem yd,sz])

theorem full_add (oa : Odd a) (c : Same X a 16) (full : Full X Y)
    (d : D ⊆ X) (m : v ∈ X) (same : Same D b g) (diff : ¬ g ∣ v-b)
    (sz : D.card = 10) (dis : AddDissociated (D : Set ℤ)) : Y ⊆ pool (insert v D) 0 := by
  have out : v ∉ D := fun h => diff (same v h)
  exact full _ (insert_subset_iff.mpr ⟨m,d⟩) (by rw [card_insert_of_notMem out,sz])
    (extend oa c d m same diff (by omega) dis)

theorem signed_position {k : ℤ} (d : Same D a (2*g)) (x : 2*g ∣ v-(a+g))
    (h : y ∈ terms (insert v D) k) :
    y ∈ terms D k ∨ 2*g ∣ y-(k*a+g) := by
  rcases term_insert h with t | t | t
  · exact Or.inl t
  · right
    refine transfer_dvd (dvd_sub (dvd_sub (term_mod d t) x) (dvd_refl (2*g))) ?_
    ring
  · right
    refine transfer_dvd (dvd_add (term_mod d t) x) ?_
    ring

theorem avoid_nine (sz : D.card = 10) (big : 56 < V.card) (y : ℤ) :
    ∃ v ∈ V, y ∈ terms (insert v D) 9 → y ∈ terms D 9 := by
  let A := (terms D 10).image (fun z => z-y)
  let B := (terms D 8).image (fun z => y-z)
  have ac : A.card ≤ 1 := card_image_le.trans ((term_count D 10).trans
    (by rw [sz]; decide +kernel))
  have bc : B.card ≤ 55 := card_image_le.trans ((term_count D 8).trans
    (by rw [sz]; decide +kernel))
  have notsub : ¬ V ⊆ A ∪ B := by
    intro h
    have := (card_le_card h).trans (card_union_le _ _)
    omega
  obtain ⟨v,hv,no⟩ := not_subset.mp notsub
  refine ⟨v,hv,fun h => ?_⟩
  rcases term_insert h with e | e | e
  · exact e
  · exact (no (mem_union_left _ (mem_image.mpr ⟨_,e,by omega⟩))).elim
  · exact (no (mem_union_right _ (mem_image.mpr ⟨_,e,by omega⟩))).elim

theorem force_charge (oa : Odd b) (c : Same X b 16) (full : Full X Y)
    (u : U ⊆ X) (v : V ⊆ X) (first : Same U a (2*g)) (second : Same V (a+g) (2*g))
    (nz : g ≠ 0) (big : 56 < V.card) (l : L ⊆ Y)
    (test : ∀ y ∈ L, ¬ 2*g ∣ y-(-7*a+g)) : Charged U L := by
  intro D du sz dis y hy
  obtain ⟨w,hw,nine⟩ := avoid_nine sz big y
  have f := first.sub du
  have s := second w hw
  have e := full_add oa c full (du.trans u) (v hw) f (half_miss nz s) sz dis (l hy)
  rcases mem_union.mp e with h | h
  · exact mem_union_left _ ((signed_position f s h).resolve_right (test _ hy))
  · exact mem_union_right _ (nine h)

theorem ten_exists (oa : Odd a) (c : Same U a 16) (big : 224 < U.card) :
    ∃ D ⊆ U, D.card = 10 ∧ AddDissociated (D : Set ℤ) := by
  by_contra! no
  have d : AtMost U 9 := no
  have h := seven_tree (k := 5) oa c (by decide) d
  norm_num at h
  omega

theorem charged_limit (oa : Odd a) (c : Same U a 16) (big : 224 < U.card)
    (ch : Charged U L) : L.card ≤ 220 := by
  obtain ⟨D,du,sz,dis⟩ := ten_exists oa c big
  have e := (card_le_card (ch D du sz dis)).trans (pool_count D 0)
  rw [sz] at e
  exact e.trans (by decide +kernel)

end Small963

open Finset
namespace Small963
variable {C R O P D A B : Finset ℤ} {a b g u w p y t : ℤ} {k : ℕ}

/-- Every full set must hit P at a specified imbalance. -/
def Carries (R P : Finset ℤ) (k : ℕ) (t : ℤ) : Prop :=
  ∀ D ⊆ R, D.card = k → AddDissociated (D : Set ℤ) → P ⊆ terms D t

theorem Same.mod16 (r : Same R a 32) : Same R a 16 := r.weaken (by decide)

theorem Same.odd (r : Same R a 16) (oa : Odd a) (hp : p ∈ R) : Odd p := by
  have := r p hp
  rw [Int.odd_iff] at oa ⊢
  omega

theorem insert_other (oa : Odd a) (r : Same R a 16) (sp : Halves R A B b g)
    (ds : D ⊆ A) (sz : D.card < 15) (dis : AddDissociated (D : Set ℤ)) (hw : w ∈ B) :
    insert w D ⊆ R ∧ (insert w D).card = D.card+1 ∧
      AddDissociated (↑(insert w D) : Set ℤ) := by
  have diff := half_miss sp.nz (sp.second _ hw)
  have same := sp.first.sub ds
  have wd : w ∉ D := fun h => diff (same _ h)
  exact ⟨insert_subset_iff.mpr ⟨sp.right hw,ds.trans sp.left⟩,card_insert_of_notMem wd,
    extend oa r (ds.trans sp.left) (sp.right hw) same diff sz dis⟩

theorem Carries.add (cr : Carries R P (k+1) t) (oa : Odd a) (r : Same R a 16)
    (sp : Halves R A B b g) (ds : D ⊆ A) (sz : D.card = k) (sm : k < 15)
    (dis : AddDissociated (D : Set ℤ)) (hw : w ∈ B) : P ⊆ terms (insert w D) t := by
  obtain ⟨sub,s,h⟩ := insert_other oa r sp ds (by omega) dis hw
  exact cr _ sub (by rw [s,sz]) h

/-- All targets outside the shifted class are charged to A. -/
theorem Carries.direct {L : Finset ℤ} (cr : Carries R P (k+1) t)
    (oa : Odd a) (r : Same R a 16) (sp : Halves R A B b g) (sm : k < 15)
    (s : L ⊆ P) (away : ∀ y ∈ L, ¬ 2*g ∣ y-(t*b+g)) : Carries A L k t := by
  intro D ds sz dis y hy
  obtain ⟨w,hw⟩ := sp.ne'
  have q := cr.add oa r sp ds sz sm dis hw (s hy)
  exact (signed_position (sp.first.sub ds) (sp.second _ hw) q).resolve_right (away _ hy)

theorem Carries.reverse {H : Finset ℤ} (cr : Carries R P (k+1) t)
    (oa : Odd a) (r : Same R a 16) (sp : Halves R A B b g) (sm : k < 15)
    (odd : Odd t) (s : H ⊆ P) (hard : Same H (t*b+g) (2*g)) : Carries B H k t := by
  apply cr.direct oa r sp.flip sm s
  intro y hy e
  apply half_miss sp.nz (hard y hy)
  obtain ⟨z,hz⟩ := odd
  refine transfer_dvd (dvd_add e (dvd_mul_of_dvd_left (dvd_refl (2*g)) (z+1))) ?_
  rw [hz]
  ring

theorem Carries.mixed (cr : Carries R P k (-7)) :
    ∀ D ⊆ R, D.card = k → AddDissociated (D : Set ℤ) → P ⊆ pool D 0 := by
  intro D ds sz dis y hy
  exact mem_union_left _ (cr _ ds sz dis hy)

theorem filter_pair (C : Finset ℤ) (a g : ℤ) :
    ∃ L H : Finset ℤ, L ⊆ C ∧ H ⊆ C ∧ C.card = L.card + H.card ∧
      (∀ y ∈ L, ¬ g ∣ y-a) ∧ Same H a g := by
  let test := fun z => g ∣ z-a
  refine ⟨C.filter (fun z => ¬test z),C.filter test,filter_subset _ _,filter_subset _ _,?_,
    fun _ h => (mem_filter.mp h).2,fun _ h => (mem_filter.mp h).2⟩
  rw [add_comm,card_filter_add_card_filter_not]

theorem split_residue (r : Same C a g) :
    ∃ X Y : Finset ℤ, X ⊆ C ∧ Y ⊆ C ∧ C.card = X.card + Y.card ∧
      Same X a (2*g) ∧ Same Y (a+g) (2*g) := by
  obtain ⟨Y,X,y,x,eq,m,h⟩ := filter_pair C a (2*g)
  exact ⟨X,Y,x,y,eq.trans (Nat.add_comm ..),h,
    fun z hz => second_class (r z (y hz)) (m z hz)⟩

theorem at_most_sub {n : ℕ} (dim : AtMost C n) (s : R ⊆ C) : AtMost R n :=
  fun D ds => dim D (ds.trans s)

theorem across_12 (oa : Odd a) (c : ∀ z ∈ D, 16 ∣ z - a)
    (opp : 16 ∣ y - (a + 8)) (size : D.card ≤ 12) (dis : AddDissociated (D : Set ℤ))
    (fail : ¬ AddDissociated (↑(insert y D) : Set ℤ)) : y ∈ pool D 0 := by
  obtain ⟨P, N, p, n, dj, sum⟩ := hit dis fail
  let t := (P.card : ℤ) - N.card
  have r : (16 : ℤ) ∣ y - t * a := by rw [← sum]; exact residue_diff c p n
  have ha : (16 : ℤ) ∣ 8 * a - 8 := by
    rw [Int.odd_iff] at oa
    omega
  have e : (16 : ℤ) ∣ (9 - t) * a := by
    refine transfer_dvd (dvd_add (dvd_sub r opp) ha) ?_
    ring
  have h := cancel16 oa e
  have psize := card_le_card p
  have nsize := card_le_card n
  have v : t = 0 - 7 ∨ t = 0 + 9 := by unfold t at *; omega
  apply mem_union.mpr
  exact v.imp (fun e => mem_terms.mpr ⟨P, N, p, n, dj, e, sum⟩)
    (fun e => mem_terms.mpr ⟨P, N, p, n, dj, e, sum⟩)

theorem forced_twelve (oa : Odd a) (dim : AtMost C 12) (ds : D ⊆ C)
    (s : Same D a 16) (sz : D.card = 12) (dis : AddDissociated (D : Set ℤ))
    (hy : y ∈ C) (e : 16 ∣ y-(a+8)) : y ∈ pool D 0 := by
  have yd : y ∉ D := by
    intro h
    have := s y h
    omega
  exact across_12 oa s e (by omega) dis (dim _ (insert_subset_iff.mpr ⟨hy,ds⟩)
    (by rw [card_insert_of_notMem yd,sz]))

theorem one_residue (oa : Odd a) (dim : AtMost C 12) (r : R ⊆ C) (p : P ⊆ C)
    (sr : Same R a 32) (sp : Same P (t*a) 32) (opt : t = -7 ∨ t = 9) :
    Carries R P 12 t := by
  intro D ds sz dis y hy
  have e := sp y hy
  have s := sr.sub ds
  have opp : 16 ∣ y-(a+8) := by
    rw [Int.odd_iff] at oa
    rcases opt with rfl|rfl <;> omega
  have f := forced_twelve oa dim (ds.trans r) s.mod16 sz dis (p hy) opp
  rw [Int.odd_iff] at oa
  rcases mem_union.mp f with h|h
  · have j : t = -7 := by
      have u := term_mod s h
      rcases opt with h'|h' <;> rw [h'] at e <;> norm_num at u <;> omega
    rw [j]
    exact h
  · have j : t = 9 := by
      have u := term_mod s h
      rcases opt with h'|h' <;> rw [h'] at e <;> norm_num at u <;> omega
    rw [j]
    exact h

theorem opposite_drop (oa : Odd a) (dim : AtMost C 12) (r : R ⊆ C) (o : O ⊆ C)
    (sr : Same R a 32) (so : Same O (a+16) 32) (ne : O.Nonempty) : AtMost R 11 := by
  have c : Same (R ∪ O) a 16 := by
    intro z hz
    rcases mem_union.mp hz with h|h
    · exact sr.mod16 _ h
    · have := so _ h
      omega
  have sep : Separated R O := ⟨a,32,sr,by intro z hz; have := so _ hz; omega⟩
  exact lower oa c (at_most_sub dim (union_subset r o)) (by decide)
    subset_union_left subset_union_right ne sep

theorem wing (oa : Odd a) (dim : AtMost C 12) (ds : D ⊆ C) (s : Same D a 32)
    (sz : D.card = 11) (dis : AddDissociated (D : Set ℤ))
    (hw : w ∈ C) (so : 32 ∣ w-(a+16)) (hy : y ∈ C) (sp : 32 ∣ y-(-7*a)) :
    y ∈ terms D (-7) ∨ y+w ∈ terms D 10 ∨ y-w ∈ terms D 8 := by
  have md : Same (insert w D) a 16 := by
    intro z hz
    rcases mem_insert.mp hz with rfl|e
    · omega
    · exact s.mod16 _ e
  have wd : w ∉ D := by intro h; have := s _ h; omega
  have sz' : (insert w D).card = 12 := by rw [card_insert_of_notMem wd,sz]
  have dis' := extend oa md (subset_insert w D) (mem_insert_self _ _) s
    (by omega) (by omega) dis
  have op : 16 ∣ y-(a+8) := by rw [Int.odd_iff] at oa; omega
  have h := forced_twelve oa dim (insert_subset_iff.mpr ⟨hw,ds⟩) md sz' dis' hy op
  rw [Int.odd_iff] at oa
  rcases mem_union.mp h with z|z
  · rcases term_insert z with t|t|t
    · exact Or.inl t
    · have := term_mod s t
      norm_num at this
      omega
    · have := term_mod s t
      norm_num at this
      omega
  · rcases term_insert z with t|t|t
    · have := term_mod s t
      norm_num at this
      omega
    · exact Or.inr (Or.inl t)
    · exact Or.inr (Or.inr t)

end Small963

open Finset
namespace Small963

variable {C U V : Finset ℤ} {a g b p q r x y z : ℤ}

structure Trio (C : Finset ℤ) (p q r : ℤ) : Prop where
  one : p ∈ C
  two : q ∈ C
  three : r ∈ C
  lt : p < q
  lt' : q < r

def Jam (U V : Finset ℤ) : Prop :=
  ∀ ⦃p q r x y z⦄, Trio U p q r → Trio V x y z →
    Block p q r x y ∨ Block p q r x z ∨ Block p q r y z

private theorem hit_pair (nz : g ≠ 0)
    (s : Same {p,q,r} b (2*g)) (d : 2*g ∣ y-(b+g))
    (pq : p < q) (qr : q < r) (xy : x < y)
    (h : y ∈ terms {x,p,q,r} 1) : Block p q r x y := by
  unfold Block
  rcases term_insert h with j|j|j
  · exact (half_miss nz d (by simpa using term_mod s j)).elim
  · have := triple_two j
    omega
  · have := triple_zero j pq qr (by omega)
    omega

private theorem strip (nz : g ≠ 0) (s : Same {p,q,r} b (2*g))
    (d : 2*g ∣ x-(b+g)) {w k : ℤ} (m : 2*g ∣ w-k*b)
    (h : w ∈ terms {x,p,q,r} k) : w ∈ terms {p,q,r} k := by
  exact (signed_position s d h).resolve_right (fun e => half_miss nz e m)

theorem jam_of_dim (oa : Odd a) (c : Same C a 16) (dim : AtMost C 5)
    (sp : Halves C U V b g) : Jam U V := by
  intro p q r x y z l m
  let A : Finset ℤ := {p,q,r}
  have sub : A ⊆ U := by simp [A,insert_subset_iff,l.one,l.two,l.three]
  have pq := l.lt
  have qr := l.lt'
  have xy := m.lt
  have yz := m.lt'
  have size : A.card = 3 := by
    simp [A,show p ≠ q by omega,show p ≠ r by omega,show q ≠ r by omega]
  have s := sp.first.sub sub
  have dis : AddDissociated (A : Set ℤ) := by
    rw [show A = {r,q,p} by ext; simp [A]; tauto]
    exact short_three oa c (sp.left l.one) (sp.left l.two) (sp.left l.three) pq qr
  have off (j) (hj : j ∈ V) : j ∉ A := fun h => half_miss sp.nz (sp.second j hj) (s j h)
  have xd := off _ m.one
  have yd := off _ m.two
  have zd := off _ m.three
  have s4 := insert_subset_iff.mpr ⟨sp.right m.one,sub.trans sp.left⟩
  have s5 := insert_subset_iff.mpr ⟨sp.right m.two,s4⟩
  have s6 := insert_subset_iff.mpr ⟨sp.right m.three,s5⟩
  have ny : y ∉ insert x A := by simp [yd,show y ≠ x by omega]
  have nz : z ∉ insert y (insert x A) := by
    simp [zd,show z ≠ x by omega,show z ≠ y by omega]
  have n4 : (insert x A).card = 4 := by rw [card_insert_of_notMem xd,size]
  have n5 : (insert y (insert x A)).card = 5 := by rw [card_insert_of_notMem ny,n4]
  have n6 : (insert z (insert y (insert x A))).card = 6 := by rw [card_insert_of_notMem nz,n5]
  have dx := sp.second _ m.one
  have dy := sp.second _ m.two
  have dz := sp.second _ m.three
  have d4 := extend oa c (sub.trans sp.left) (sp.right m.one) s (half_miss sp.nz dx)
    (by omega) dis
  by_cases d5 : AddDissociated (↑(insert y (insert x A)) : Set ℤ)
  · have hit := short_hit oa (c.sub s5) (c _ (sp.right m.three)) (by omega) d5 (dim _ s6 n6)
    right
    rcases term_insert hit with h|h|h
    · exact Or.inl (hit_pair sp.nz s dz pq qr (by omega) h)
    · have md : 2*g ∣ z+y-2*b := by
        refine transfer_dvd (dvd_add (dvd_add dz dy) (dvd_refl (2*g))) ?_
        ring
      have := triple_two (strip sp.nz s dx md h)
      right
      unfold Block
      omega
    · have md : 2*g ∣ z-y-0*b := by
        refine transfer_dvd (dvd_sub dz dy) ?_
        ring
      have := triple_zero (strip sp.nz s dx md h) pq qr (by omega)
      right
      unfold Block
      omega
  · have h := short_hit oa (c.sub s4) (c _ (sp.right m.two)) (by omega) d4 d5
    exact Or.inl (hit_pair sp.nz s dy pq qr xy h)

end Small963

open Finset
namespace Small963

variable {a p q r s x y z : ℤ} {C U V : Finset ℤ}

def Ray (C : Finset ℤ) (c u : ℤ) := 0 < u ∧ c - u ∈ C ∧ c + u ∈ C

structure Hex (C : Finset ℤ) (c u v : ℤ) : Prop where
  center : c ∈ C
  lt : u < v
  first : Ray C c u
  second : Ray C c v
  last : Ray C c (u + v)

private theorem reflected_block (h : Block p q r x y) :
    Block (-r) (-q) (-p) (-y) (-x) := by
  unfold Block at *
  omega

private theorem gap (oa : Odd a) (c : Same C a 16) (dim : AtMost C 4)
    (u : U ⊆ C) (v : V ⊆ C) (sep : Separated U V)
    (hp : p ∈ U) (hq : q ∈ U) (hr : r ∈ U) (hs : s ∈ U)
    (hx : x ∈ V) (hy : y ∈ V) (pq : p < q) (qr : q < r) (rs : r < s)
    (xy : x < y) (bal : p+s = q+r) :
    x+y = p+s ∨ y-x = q-p ∨ y-x = r-p := by
  rcases lt_trichotomy (x+y) (p+s) with lo|eq|hi
  · right
    apply two_lengths pq qr bal (by omega)
    · exact short_five oa c dim u v sep hq hr hs hx hy qr rs xy
    · exact short_five oa c dim u v sep hp hq hs hx hy pq (by omega) xy
    · exact short_five oa c dim u v sep hp hr hs hx hy (by omega) rs xy
  · exact Or.inl eq
  · have k := two_lengths (p := -s) (q := -r) (r := -q) (s := -p) (x := -y) (y := -x)
      (by omega) (by omega) (by omega) (by omega)
      (reflected_block (short_five oa c dim u v sep hp hq hr hx hy pq qr xy))
      (reflected_block (short_five oa c dim u v sep hp hr hs hx hy (by omega) rs xy))
      (reflected_block (short_five oa c dim u v sep hp hq hs hx hy pq (by omega) xy))
    omega

private theorem middle (pq : p < q) (qr : q < r) (_rs : r < s) (xy : x < y) (yz : y < z)
    (bal : p+s = q+r) (_yx : y ≠ q) (_yr : y ≠ r)
    (h1 : x+y = p+s ∨ y-x = q-p ∨ y-x = r-p)
    (h2 : y+z = p+s ∨ z-y = q-p ∨ z-y = r-p)
    (h3 : x+z = p+s ∨ z-x = q-p ∨ z-x = r-p)
    (h4 : Block x y z p s) (xp : x ≠ p) (xq : x ≠ q) :
    x+z = p+s ∧ 2*y = p+s ∧ (y-x = q-p ∨ y-x = r-p) := by
  have he : x+z = p+s := by unfold Block at h4; omega
  omega

theorem hex_of_seven (oa : Odd a) (c : Same C a 16) (dim : AtMost C 4)
    (sz : C.card = 7) : ∃ t b d, Hex C t b d := by
  obtain ⟨U,V,u,v,count,vn,vu,sep,rev⟩ := split_classes (C := C) (by omega)
  have un := card_pos.mp ((card_pos.mpr vn).trans_le vu)
  have du := lower oa c dim (by decide) u v vn sep
  have dv := lower oa c dim (by decide) v u un rev
  have cu := cap oa (c.sub u) du (by decide)
  have cv := cap oa (c.sub v) dv (by decide)
  norm_num at cu cv
  obtain ⟨p,q,r,s,hp,hq,hr,hs,pq,qr,rs⟩ := four_points (T := U) (by omega)
  have sc : V.card = 3 := by omega
  have three : ∃ x y z : ℤ, x ∈ V ∧ y ∈ V ∧ z ∈ V ∧ x < y ∧ y < z := by
    let f := V.orderEmbOfFin sc
    exact ⟨f 0,f 1,f 2,V.orderEmbOfFin_mem sc _,V.orderEmbOfFin_mem sc _,
      V.orderEmbOfFin_mem sc _,f.strictMono (by decide),f.strictMono (by decide)⟩
  obtain ⟨x,y,z,hx,hy,hz,xy,yz⟩ := three
  have dis {i j : ℤ} (l : i ∈ V) (h : j ∈ U) : i ≠ j := by
    obtain ⟨b,m,L,R⟩ := sep
    rintro rfl
    exact R _ l (L _ h)
  have bal := parallelogram oa c u du hp hq hr hs pq qr rs
  have h1 := gap oa c dim u v sep hp hq hr hs hx hy pq qr rs xy bal
  have h2 := gap oa c dim u v sep hp hq hr hs hy hz pq qr rs yz bal
  have h3 := gap oa c dim u v sep hp hq hr hs hx hz pq qr rs (by omega) bal
  have h4 := short_five oa c dim v u rev hx hy hz hp hs xy yz (by omega)
  obtain ⟨outer,cent,form⟩ := middle pq qr rs xy yz bal (dis hy hq) (dis hy hr)
    h1 h2 h3 h4 (dis hx hp) (dis hx hq)
  have ty : y ∈ C := v hy
  have r1 : Ray C y (y-x) := ⟨by omega, by rw [show y-(y-x)=x by ring]; exact v hx,
    by rw [show y+(y-x)=z by omega]; exact v hz⟩
  have r2 : Ray C y (y-q) := ⟨by omega, by rw [show y-(y-q)=q by ring]; exact u hq,
    by rw [show y+(y-q)=r by omega]; exact u hr⟩
  have r3 : Ray C y (y-p) := ⟨by omega, by rw [show y-(y-p)=p by ring]; exact u hp,
    by rw [show y+(y-p)=s by omega]; exact u hs⟩
  rcases form with h|h
  · have nq := dis hx hq
    rcases lt_or_gt_of_ne nq with e|e
    · exact ⟨y,y-q,y-x,ty,by omega,r2,r1,by rw [show y-q+(y-x)=y-p by omega]; exact r3⟩
    · exact ⟨y,y-x,y-q,ty,by omega,r1,r2,by rw [show y-x+(y-q)=y-p by omega]; exact r3⟩
  · exact ⟨y,y-q,y-p,ty,by omega,r2,r3,by rw [show y-q+(y-p)=y-x by omega]; exact r1⟩

end Small963

namespace Small963

def Radius (a b x : ℤ) := x = a ∨ x = b ∨ x = a+b

def Clash (g x y : ℤ) :=
  x = y ∨ x = y+y ∨ x+x = y ∨ g = x ∨ g = y ∨
    g = x-y ∨ g = y-x ∨ g = x+y

variable {a b c d u v g : ℤ}

theorem Clash.flip (h : Clash g u v) : Clash g v u := by
  unfold Clash at *
  omega

private theorem even_ray (a b : ℤ) : ∃ s, Radius a b s ∧ 2 ∣ s := by
  by_cases h : 2 ∣ a
  · exact ⟨a,Or.inl rfl,h⟩
  by_cases j : 2 ∣ b
  · exact ⟨b,Or.inr (Or.inl rfl),j⟩
  exact ⟨a+b,Or.inr (Or.inr rfl),by omega⟩

private theorem not_all_even (ha : 0 < a) (hab : a < b) (hg : Odd g)
    (hit : ∀ x y, Radius a b x → Radius c d y → Clash g x y)
    (e : 2 ∣ a ∧ 2 ∣ b) : False := by
  obtain ⟨r,rr,er⟩ := even_ray c d
  have h (x) (hx : Radius a b x) (ex : 2 ∣ x) : x = r ∨ x = r+r ∨ x+x = r := by
    have H := hit x r hx rr
    unfold Clash at H
    rw [Int.odd_iff] at hg
    omega
  have a1 := h a (Or.inl rfl) e.1
  have b1 := h b (Or.inr (Or.inl rfl)) e.2
  have c1 := h (a+b) (Or.inr (Or.inr rfl)) (dvd_add e.1 e.2)
  omega

private theorem odd_rays (ha : 0 < a) (hab : a < b) (ne : ¬ (2 ∣ a ∧ 2 ∣ b)) :
    ∃ x y, x < y ∧ Odd x ∧ Odd y ∧ Radius a b x ∧ Radius a b y ∧
      ((x=a ∧ y=b) ∨ y=a+b) := by
  have h (x : ℤ) (no : ¬ 2 ∣ x) : Odd x := by
    rw [Int.odd_iff]
    omega
  by_cases e : 2 ∣ a
  · have nb : ¬ 2 ∣ b := fun f => ne ⟨e,f⟩
    exact ⟨b,a+b,by omega,h b nb,h _ (by omega),Or.inr (Or.inl rfl),
      Or.inr (Or.inr rfl),Or.inr rfl⟩
  by_cases f : 2 ∣ b
  · exact ⟨a,a+b,by omega,h a e,h _ (by omega),Or.inl rfl,
      Or.inr (Or.inr rfl),Or.inr rfl⟩
  exact ⟨a,b,hab,h a e,h b f,Or.inl rfl,Or.inr (Or.inl rfl),Or.inl ⟨rfl,rfl⟩⟩

/-- If no two symmetric triples work, the largest radius of one
hexagon is a radius of the other. -/
theorem shared_radius (ha : 0 < a) (hab : a < b) (hc : 0 < c) (hcd : c < d)
    (hg : Odd g) (hit : ∀ x y, Radius a b x → Radius c d y → Clash g x y) :
    Radius c d (a+b) ∨ Radius a b (c+d) := by
  obtain ⟨i,j,ij,oi,oj,ri,rj,top⟩ := odd_rays ha hab (not_all_even ha hab hg hit)
  obtain ⟨k,l,kl,ok,ol,rk,rl,top'⟩ := odd_rays hc hcd
    (not_all_even hc hcd hg (fun y x hy hx => (hit x y hx hy).flip))
  have same (x y : ℤ) (rx : Radius a b x) (ry : Radius c d y) (ox : Odd x) (oy : Odd y) :
      x = g ∨ y = g ∨ x = y := by
    have h := hit x y rx ry
    unfold Clash at h
    rw [Int.odd_iff] at hg ox oy
    omega
  have pair : i = k ∧ j = l := by
    have h₁ := same _ _ ri rk oi ok
    have h₂ := same _ _ ri rl oi ol
    have h₃ := same _ _ rj rk oj ok
    have h₄ := same _ _ rj rl oj ol
    omega
  rcases top with h|h
  · rcases top' with t|t
    · exact Or.inl (Or.inr (Or.inr (by omega)))
    · right
      rwa [← t,← pair.2]
  · left
    rwa [← h,pair.2]

theorem Clash.cancel {m : ℤ} (nz : m ≠ 0)
    (h : Clash (m*g) (m*u) (m*v)) : Clash g u v := by
  unfold Clash at *
  simpa only [← mul_add, ← mul_sub, mul_right_inj' nz] using h

end Small963

open Finset
namespace Small963
variable {U V C : Finset ℤ} {a b c d x y p g : ℤ}

theorem Hex.ray (h : Hex U x a b) {u : ℤ} (t : Radius a b u) : Ray U x u := by
  rcases t with rfl|rfl|rfl
  · exact h.first
  · exact h.second
  · exact h.last

theorem Ray.trio (h : Ray U x a) (hx : x ∈ U) : Trio U (x-a) x (x+a) :=
  ⟨h.2.1,hx,h.2.2,sub_lt_self _ h.1,lt_add_of_pos_right _ h.1⟩

private theorem symmetric_clash (j : Jam U V) (lt : x < y)
    (hx : x ∈ U) (hy : y ∈ V) (hu : Ray U x a) (hv : Ray V y c) :
    Clash (2*(y-x)) a c := by
  have h := j (hu.trio hx) (hv.trio hy)
  have u := hu.1
  have v := hv.1
  unfold Block at h
  unfold Clash
  omega

/-- Move all three points to the side of the first center away from
the second. Their span is smaller than the common radius. -/
private theorem away (j : Jam U V) (ne : x ≠ y)
    (s : Hex U x a b) (hy : y ∈ V) (t : Ray V y (a+b)) : False := by
  have r := t.trio hy
  have ha := s.first.1
  have hab := s.lt
  rcases lt_or_gt_of_ne ne with lo|hi
  · have f : Trio U (x-(a+b)) (x-b) (x-a) :=
      ⟨s.last.2.1,s.second.2.1,s.first.2.1,by omega,by omega⟩
    have h := j f r
    unfold Block at h
    omega
  · have f : Trio U (x+a) (x+b) (x+(a+b)) :=
      ⟨s.first.2.2,s.second.2.2,s.last.2.2,by omega,by omega⟩
    have h := j f r
    unfold Block at h
    omega

private theorem normalize {m : ℤ} (h : Hex U x a b) (pos : 0 < m) (k : Same U p m) :
    ∃ i j : ℤ, 0 < i ∧ i < j ∧ a=m*i ∧ b=m*j := by
  have dv (r) (hr : Ray U x r) : m ∣ r := by
    refine transfer_dvd (dvd_sub (k _ hr.2.2) (k _ h.center)) ?_
    ring
  obtain ⟨i,ea⟩ := dv _ h.first
  obtain ⟨j,eb⟩ := dv _ h.second
  have l := h.first.1
  have e := h.lt
  rw [ea] at l
  rw [ea,eb] at e
  exact ⟨i,j,pos_of_mul_pos_right l pos.le,lt_of_mul_lt_mul_left e pos.le,ea,eb⟩

private theorem scale_radius {m i j k : ℤ} (hi : a=m*i) (hj : b=m*j) (h : Radius i j k) :
    Radius a b (m*k) := by
  unfold Radius at *
  rcases h with rfl|rfl|rfl
  · exact Or.inl hi.symm
  · exact Or.inr (Or.inl hj.symm)
  · exact Or.inr (Or.inr (by rw [mul_add,← hi,← hj]))

private theorem clash_impossible {m : ℤ} (pos : 0 < m) (hx : Same U p (2*m))
    (hy : Same V (p+m) (2*m)) (s : Hex U x a b) (t : Hex V y c d)
    (lt : x < y) (j : Jam U V) (k : Jam V U) : False := by
  obtain ⟨a',b',ha,hab,ea,eb⟩ := normalize s (show 0 < 2*m by omega) hx
  obtain ⟨c',d',hc,hcd,ec,ed⟩ := normalize t (show 0 < 2*m by omega) hy
  obtain ⟨q,hq⟩ := dvd_sub (hy _ t.center) (hx _ s.center)
  have eq : 2*(y-x) = 2*m * (2*q+1) := by
    linear_combination 2*hq
  have clash (u v : ℤ) (ru : Radius a' b' u) (rv : Radius c' d' v) :
      Clash (2*q+1) u v := by
    have h := symmetric_clash j lt s.center t.center
      (s.ray (scale_radius ea eb ru)) (t.ray (scale_radius ec ed rv))
    rw [eq] at h
    exact Clash.cancel (by omega : 2*m ≠ 0) h
  rcases shared_radius ha hab hc hcd (show Odd (2*q+1) from ⟨q,rfl⟩) clash with h|h
  · have r := t.ray (scale_radius ec ed h)
    rw [mul_add,← ea,← eb] at r
    exact away j lt.ne s t.center r
  · have r := s.ray (scale_radius ea eb h)
    rw [mul_add,← ec,← ed] at r
    exact away k lt.ne' t s.center r

private theorem abs_halves (sp : Halves C U V p g) :
    Same U p (2*|g|) ∧ Same V (p+|g|) (2*|g|) := by
  rcases le_total 0 g with h|h
  · rw [abs_of_nonneg h]
    exact ⟨sp.first,sp.second⟩
  · rw [abs_of_nonpos h, mul_neg]
    constructor
    · intro z hz
      exact neg_dvd.mpr (sp.first z hz)
    · intro z hz
      apply neg_dvd.mpr
      refine transfer_dvd (dvd_add (sp.second z hz) (dvd_refl (2*g))) ?_
      ring

theorem hexagons_impossible (sp : Halves C U V p g) (s : Hex U x a b) (t : Hex V y c d)
    (j : Jam U V) (k : Jam V U) : False := by
  have pos := abs_pos.mpr sp.nz
  have ne : x ≠ y := by
    rintro rfl
    exact half_miss sp.nz (sp.second _ t.center) (sp.first _ s.center)
  rcases lt_or_gt_of_ne ne with e|e
  · exact clash_impossible pos (abs_halves sp).1 (abs_halves sp).2 s t e j k
  · exact clash_impossible pos (abs_halves sp.flip).1 (abs_halves sp.flip).2 t s e k j

end Small963

open Finset
namespace Small963
variable {C : Finset ℤ} {a : ℤ}

/-- A unit class of dimension at most five has at most thirteen points. -/
theorem thirteen_cap (oa : Odd a) (c : Same C a 16) (dim : AtMost C 5) :
    C.card ≤ 13 := by
  by_contra big
  obtain ⟨g,_,p,_,U,V,sp,_⟩ := split_finer c (by omega)
  have du := lower oa c dim (by decide) sp.left sp.right sp.ne' sp.sep
  have dv := lower oa c dim (by decide) sp.right sp.left sp.ne sp.flip.sep
  have u := c.sub sp.left
  have v := c.sub sp.right
  have bu := seven_cap oa u du
  have bv := seven_cap oa v dv
  have cnt := sp.sum
  obtain ⟨x,i,j,h⟩ := hex_of_seven oa u du (by omega)
  obtain ⟨y,k,l,t⟩ := hex_of_seven oa v dv (by omega)
  exact hexagons_impossible sp h t (jam_of_dim oa c dim sp) (jam_of_dim oa c dim sp.flip)

theorem thirteen_tree (oa : Odd a) (c : Same C a 16) {k : ℕ}
    (small : k+5 < 15) (dim : AtMost C (k+5)) : C.card ≤ 13 * 2^k := by
  induction k generalizing C with
  | zero => simpa using thirteen_cap oa c dim
  | succ k ih =>
    by_cases big : 1 < C.card
    · obtain ⟨g,_,p,_,U,V,sp,_⟩ := split_finer c big
      have du := lower (k := k+5) oa c dim small sp.left sp.right sp.ne' sp.sep
      have dv := lower (k := k+5) oa c dim small sp.right sp.left sp.ne sp.flip.sep
      have cu := ih (c.sub sp.left) (by omega) du
      have cv := ih (c.sub sp.right) (by omega) dv
      have := sp.sum
      rw [pow_succ, ← mul_assoc]
      omega
    have : 0 < 13 * 2^(k+1) := by positivity
    omega

theorem exists_of_cap {k : ℕ} (oa : Odd a) (c : Same C a 16)
    (small : k+5 < 15) (big : 13 * 2^k < C.card) :
    ∃ D ⊆ C, D.card = k + 6 ∧ AddDissociated (D : Set ℤ) := by
  by_contra! no
  exact (thirteen_tree oa c small no).not_gt big

end Small963

open Finset
namespace Small963

/-- The sum projection on two edges is injective away from the common
corner. Each forbidden difference removes at most one sum per edge. -/
theorem edge_sums (X Y L R : Finset ℤ) (xn : X.Nonempty) (yn : Y.Nonempty) :
    ∃ a ∈ X, ∃ b ∈ Y, ∃ S : Finset ℤ,
      X.card + Y.card ≤ S.card + L.card + 2 * R.card + 1 ∧
      ∀ s ∈ S, ∃ x ∈ X, ∃ y ∈ Y, s = y+x ∧ y+x ∉ L ∧ y-x ∉ R ∧ (x=a ∨ y=b) := by
  let a := X.min' xn
  let b := Y.max' yn
  let U := X.image (fun x => b+x)
  let V := Y.image (fun y => y+a)
  let E := R.image (fun r => 2*b-r)
  let F := R.image (fun r => r+2*a)
  let bad := L ∪ E ∪ F
  let S := (U ∪ V) \ bad
  refine ⟨a, X.min'_mem xn, b, Y.max'_mem yn, S, ?_, ?_⟩
  · have uc : U.card = X.card := card_image_of_injective X (by intro x y; dsimp; omega)
    have vc : V.card = Y.card := card_image_of_injective Y (by intro x y; dsimp; omega)
    have int : U ∩ V ⊆ {b+a} := by
      intro z hz
      obtain ⟨hz₁,hz₂⟩ := mem_inter.mp hz
      obtain ⟨x,hx,ex⟩ := mem_image.mp hz₁
      obtain ⟨y,hy,ey⟩ := mem_image.mp hz₂
      have xl : a ≤ x := X.min'_le x hx
      have yl : y ≤ b := Y.le_max' y hy
      exact mem_singleton.mpr (by omega)
    have e := card_union_add_card_inter U V
    have i : (U ∩ V).card ≤ 1 := (card_le_card int).trans (by simp)
    have s : (U ∪ V).card ≤ S.card + bad.card := card_le_card_sdiff_add_card
    have s' : bad.card ≤ (L ∪ E).card + F.card := card_union_le _ _
    have s'' := card_union_le L E
    have e' : E.card ≤ R.card := card_image_le
    have f' : F.card ≤ R.card := card_image_le
    omega
  intro s hs
  obtain ⟨g,n⟩ := mem_sdiff.mp hs
  have nL : s ∉ L := fun h => n (mem_union_left _ (mem_union_left _ h))
  have nE : s ∉ E := fun h => n (mem_union_left _ (mem_union_right _ h))
  have nF : s ∉ F := fun h => n (mem_union_right _ h)
  rcases mem_union.mp g with h | h
  · obtain ⟨x,hx,rfl⟩ := mem_image.mp h
    exact ⟨x,hx,b,Y.max'_mem yn,rfl,nL,
      fun h => nE (mem_image.mpr ⟨_,h,by omega⟩),Or.inr rfl⟩
  · obtain ⟨y,hy,rfl⟩ := mem_image.mp h
    exact ⟨a,X.min'_mem xn,y,hy,rfl,nL,
      fun h => nF (mem_image.mpr ⟨_,h,by omega⟩),Or.inl rfl⟩

/-- A cover with two diagonal directions at each level and a small
exceptional set from the middle variable. -/
theorem double_corner (X Y T L R P Q E : Finset ℤ) (xn : X.Nonempty) (yn : Y.Nonempty)
    (tn : E.card < T.card) (yn' : L.card + 2 * R.card + 1 < X.card + Y.card)
    (cover : ∀ x ∈ X, ∀ y ∈ Y, y+x ∉ L → y-x ∉ R →
      ∀ u ∈ T, y+x+u ∈ P ∨ y+x-u ∈ Q ∨ y-u ∈ E) :
    X.card + Y.card + T.card ≤ L.card + 2 * R.card + P.card + 2 * Q.card + 3 * E.card + 2 := by
  obtain ⟨a,ha,b,hb,S,bd,edges⟩ := edge_sums X Y L R xn yn
  have sn := card_pos.mp (show 0 < S.card by omega)
  let A := E.image (fun e => b-e)
  let B := E.image (fun e => e+a)
  have ca : A.card ≤ E.card := card_image_le
  have cb : B.card ≤ E.card := card_image_le
  have tc : T.card ≤ (T \ A).card + A.card := card_le_card_sdiff_add_card
  have nt := card_pos.mp (show 0 < (T \ A).card by omega)
  have c := corner (T \ A) S P (Q ∪ B) nt sn (by
    intro u hu s hs
    obtain ⟨ut,na⟩ := mem_sdiff.mp hu
    obtain ⟨x,hx,y,hy,rfl,nl,nr,edge⟩ := edges s hs
    rcases cover x hx y hy nl nr u ut with h | h | h
    · exact Or.inl h
    · exact Or.inr (mem_union_left _ h)
    rcases edge with rfl | rfl
    · exact Or.inr (mem_union_right _ (mem_image.mpr ⟨_,h,by omega⟩))
    · exact (na (mem_image.mpr ⟨_,h,by omega⟩)).elim)
  have := card_union_le Q B
  omega

end Small963

open Finset
namespace Small963

variable {a p g h u v y : ℤ} {D F T H V : Finset ℤ}

/-- The only degrees are -7 using the outer variable, and 9 omitting it. -/
theorem force_outer (oa : Odd a) (mg : 16 ∣ g) (nz : g ≠ 0)
    (d : Same D a (2*g)) (x : 2*g ∣ v-(a+g)) (hy : 2*g ∣ y-(-7*a+g))
    (mem : y ∈ pool (insert v D) 0) :
    y+v ∈ terms D (-6) ∨ y-v ∈ terms D (-8) ∨ y ∈ terms D 9 := by
  rcases mem_union.mp mem with t | t
  · rcases term_insert t with e | e | e
    · exact (half_miss nz hy (term_mod d e)).elim
    · exact Or.inl e
    · exact Or.inr (Or.inl e)
  right
  right
  refine (signed_position (k := 9) d x t).resolve_right ?_
  intro no
  have eq : 2*g ∣ 16*a := by refine transfer_dvd (dvd_sub hy no) ?_; ring
  have div : (32 : ℤ) ∣ 2*g := by
    obtain ⟨k,e⟩ := mg
    exact ⟨k,by rw [e]; ring⟩
  have := div.trans eq
  rw [Int.odd_iff] at oa
  omega

private theorem hit_sum (sz : F.card = 9) (bt : 55 < T.card) (zero : y ∉ terms F 9)
    (skip : y-v ∉ terms F (-8))
    (rep : ∀ u ∈ T, y+v ∈ terms (insert u F) (-6) ∨
      y-v ∈ terms (insert u F) (-8) ∨ y ∈ terms (insert u F) 9) :
    ∃ u ∈ T, y+v ∈ terms (insert u F) (-6) := by
  let A := (terms F (-7)).image (fun z => z-(y-v))
  let B := (terms F (-9)).image (fun z => y-v-z)
  let C := (terms F 8).image (fun z => y-z)
  have ac : A.card ≤ 45 := card_image_le.trans ((term_count F (-7)).trans
    (by rw [sz]; decide +kernel))
  have bc : B.card ≤ 1 := card_image_le.trans ((term_count F (-9)).trans
    (by rw [sz]; decide +kernel))
  have cc : C.card ≤ 9 := card_image_le.trans ((term_count F 8).trans
    (by rw [sz]; decide +kernel))
  have dd : (terms F 10).card ≤ 0 := (term_count F 10).trans (by rw [sz]; decide +kernel)
  have notsub : ¬ T ⊆ A ∪ B ∪ C := by
    intro sub
    have t := (card_le_card sub).trans (card_union_le _ _)
    have := card_union_le A B
    omega
  obtain ⟨u,hu,no⟩ := not_subset.mp notsub
  refine ⟨u,hu,?_⟩
  rcases rep u hu with e | e | e
  · exact e
  · rcases term_insert e with r | r | r
    · exact (skip r).elim
    · exact (no (mem_union_left _ (mem_union_left _ (mem_image.mpr ⟨_,r,by omega⟩)))).elim
    · exact (no (mem_union_left _ (mem_union_right _ (mem_image.mpr ⟨_,r,by omega⟩)))).elim
  rcases term_insert e with r | r | r
  · exact (zero r).elim
  · have := card_pos.mpr (show (terms F 10).Nonempty from ⟨_,r⟩)
    omega
  · exact (no (mem_union_right _ (mem_image.mpr ⟨_,r,by omega⟩))).elim

theorem no_double_shift (fine : 2*g ∣ h) (miss : ¬ 2*g ∣ v-p)
    (sum : 2*h ∣ y+v-(-6*p+h)) (diff : 2*h ∣ y-v-(-8*p+h)) : False := by
  have e : 2*h ∣ 2*(v-p) := by
    refine transfer_dvd (dvd_sub sum diff) ?_
    ring
  exact miss (fine.trans ((mul_dvd_mul_iff_left (by decide : (2 : ℤ) ≠ 0)).mp e))

theorem restricted (fine : 2*g ∣ h) (miss : ¬ 2*g ∣ v-p)
    (sf : Same F p (2*h)) (st : Same T (p+h) (2*h))
    (sz : F.card = 9) (bt : 55 < T.card) (zero : y ∉ terms F 9)
    (s : y+v ∉ terms F (-6)) (d : y-v ∉ terms F (-8))
    (rep : ∀ u ∈ T, y+v ∈ terms (insert u F) (-6) ∨
      y-v ∈ terms (insert u F) (-8) ∨ y ∈ terms (insert u F) 9) :
    ∀ u ∈ T, y+v+u ∈ terms F (-5) ∨ y+v-u ∈ terms F (-7) ∨ y-u ∈ terms F 8 := by
  obtain ⟨t,ht,yes⟩ := hit_sum sz bt zero d rep
  have sum := (signed_position sf (st t ht) yes).resolve_left s
  intro u hu
  rcases rep u hu with e | e | e
  · rcases (term_insert e).resolve_left s with r | r
    · exact Or.inl r
    · exact Or.inr (Or.inl r)
  · have diff := (signed_position sf (st u hu) e).resolve_left d
    exact (no_double_shift fine miss sum diff).elim
  rcases (term_insert e).resolve_left zero with r | r
  · have bd : (terms F 10).card ≤ 0 := (term_count F 10).trans (by rw [sz]; decide +kernel)
    have := card_pos.mpr (show (terms F 10).Nonempty from ⟨_,r⟩)
    omega
  · exact Or.inr (Or.inr r)

theorem last_count (fine : 2*g ∣ h) (miss : ∀ v ∈ V, ¬ 2*g ∣ v-p)
    (sf : Same F p (2*h)) (st : Same T (p+h) (2*h))
    (sz : F.card = 9) (bt : 55 < T.card) (vn : V.Nonempty) (bh : 256 < H.card)
    (rep : ∀ v ∈ V, ∀ y ∈ H, ∀ u ∈ T, y+v ∈ terms (insert u F) (-6) ∨
      y-v ∈ terms (insert u F) (-8) ∨ y ∈ terms (insert u F) 9) :
    V.card + H.card + T.card ≤ 708 := by
  let Z := H \ terms F 9
  have l : (terms F (-6)).card ≤ 156 := (term_count _ _).trans (by rw [sz]; decide +kernel)
  have r : (terms F (-8)).card ≤ 9 := (term_count _ _).trans (by rw [sz]; decide +kernel)
  have c : (terms F (-5)).card ≤ 414 := (term_count _ _).trans (by rw [sz]; decide +kernel)
  have d : (terms F (-7)).card ≤ 45 := (term_count _ _).trans (by rw [sz]; decide +kernel)
  have e : (terms F 8).card ≤ 9 := (term_count _ _).trans (by rw [sz]; decide +kernel)
  have n : (terms F 9).card ≤ 1 := (term_count _ _).trans (by rw [sz]; decide +kernel)
  have z : H.card ≤ Z.card + (terms F 9).card := card_le_card_sdiff_add_card
  have k := double_corner V Z T (terms F (-6)) (terms F (-8))
    (terms F (-5)) (terms F (-7)) (terms F 8) vn
    (card_pos.mp (by omega)) (by omega) (by omega) (by
      intro v hv y hy
      obtain ⟨mem,no⟩ := mem_sdiff.mp hy
      intro s t
      exact restricted fine (miss _ hv) sf st sz bt no s t (rep v hv y mem))
  omega

end Small963

open Finset
namespace Small963
variable {F T V H : Finset ℤ} {g h p v y : ℤ}

private theorem pure_restrict (fine : 2*g ∣ h) (miss : ¬ 2*g ∣ v-p)
    (sf : Same F p (2*h)) (st : Same T (p+h) (2*h))
    (sz : F.card = 9) (bt : 46 < T.card)
    (s : y+v ∉ terms F (-6)) (d : y-v ∉ terms F (-8))
    (rep : ∀ u ∈ T, y+v ∈ terms (insert u F) (-6) ∨ y-v ∈ terms (insert u F) (-8)) :
    ∀ u ∈ T, y+v+u ∈ terms F (-5) ∨ y+v-u ∈ terms F (-7) := by
  let A := (terms F (-7)).image (fun z => z-(y-v))
  let B := (terms F (-9)).image (fun z => y-v-z)
  have ac : A.card ≤ 45 := card_image_le.trans ((term_count _ _).trans (by rw [sz]; decide +kernel))
  have bc : B.card ≤ 1 := card_image_le.trans ((term_count _ _).trans (by rw [sz]; decide +kernel))
  have bad : ¬ T ⊆ A ∪ B := by
    intro sub
    have := (card_le_card sub).trans (card_union_le _ _)
    omega
  obtain ⟨w,hw,off⟩ := not_subset.mp bad
  have hit : y+v ∈ terms (insert w F) (-6) := by
    rcases rep w hw with j|j
    · exact j
    rcases (term_insert j).resolve_left d with e|e
    · exact (off (mem_union_left _ (mem_image.mpr ⟨_,e,by omega⟩))).elim
    · exact (off (mem_union_right _ (mem_image.mpr ⟨_,e,by omega⟩))).elim
  have sum := (signed_position sf (st w hw) hit).resolve_left s
  intro u hu
  rcases rep u hu with e|e
  · exact (term_insert e).resolve_left s
  · have diff := (signed_position sf (st u hu) e).resolve_left d
    exact (no_double_shift fine miss sum diff).elim

theorem pure_last (fine : 2*g ∣ h) (miss : ∀ v ∈ V, ¬ 2*g ∣ v-p)
    (sf : Same F p (2*h)) (st : Same T (p+h) (2*h))
    (sz : F.card = 9) (bt : 46 < T.card) (vn : V.Nonempty) (bh : 175 < H.card)
    (rep : ∀ v ∈ V, ∀ y ∈ H, ∀ u ∈ T, y+v ∈ terms (insert u F) (-6) ∨
      y-v ∈ terms (insert u F) (-8)) :
    V.card + H.card + T.card ≤ 680 := by
  have l : (terms F (-6)).card ≤ 156 := (term_count _ _).trans (by rw [sz]; decide +kernel)
  have r : (terms F (-8)).card ≤ 9 := (term_count _ _).trans (by rw [sz]; decide +kernel)
  have c : (terms F (-5)).card ≤ 414 := (term_count _ _).trans (by rw [sz]; decide +kernel)
  have d : (terms F (-7)).card ≤ 45 := (term_count _ _).trans (by rw [sz]; decide +kernel)
  have k := double_corner V H T (terms F (-6)) (terms F (-8)) (terms F (-5)) (terms F (-7))
    ∅ vn (card_pos.mp (by omega)) (by rw [card_empty]; omega) (by omega) (by
      intro v hv y hy s t u hu
      have q := pure_restrict fine (miss _ hv) sf st sz bt s t (rep v hv y hy) u hu
      exact q.imp_right Or.inl)
  rw [card_empty] at k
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

open Finset
namespace Small963
variable {C X Y D V O : Finset ℤ} {k : ℕ} {a : ℤ}

/-- The index k stands for dimension k+6. -/
def budget (k : ℕ) := if k = 4 then 447 else 26 * 2^k

def gridCost (d : ℕ) :=
  allowance d 0 + allowance d 1 + 2 * allowance d (-1) + 1

theorem grid_cost (size : D.card = k) (vn : V.Nonempty) (miss : ¬ Y ⊆ pool D 0)
    (cover : ∀ x ∈ V, Y ⊆ pool (insert x D) 0) : V.card + Y.card ≤ gridCost k := by
  have hn : (Y \ pool D 0).Nonempty := by
    obtain ⟨z,hz,nz⟩ := not_subset.mp miss
    exact ⟨z,mem_sdiff.mpr ⟨hz,nz⟩⟩
  have cr := corner V _ (pool D 1) (pool D (-1)) vn hn (by
    intro x hx y hy
    obtain ⟨hy',n⟩ := mem_sdiff.mp hy
    exact (pool_insert (cover x hx hy')).resolve_left n)
  have h : Y.card ≤ (Y \ pool D 0).card + (pool D 0).card := card_le_card_sdiff_add_card
  have count (t : ℤ) : (pool D t).card ≤ allowance k t := by
    rw [← size]
    exact pool_count D t
  have a₀ := count 0
  have a₁ := count 1
  have a₂ := count (-1)
  unfold gridCost
  omega

private theorem step_cost (small : k < 4) :
    13 * 2^(k+1) + max (budget k) (gridCost (k+6)) ≤ budget (k+1) := by
  interval_cases k <;> decide +kernel

theorem lower_capacity (oa : Odd a) (c : Same C a 16) (small : k ≤ 4)
    (big : 13 * 2^k < C.card) (dim : AtMost C (k+6))
    (cover : ∀ D ⊆ C, D.card = k+6 → AddDissociated (D : Set ℤ) → Y ⊆ pool D 0) :
    C.card + Y.card ≤ budget k := by
  induction k generalizing C with
  | zero =>
    have cap6 := thirteen_tree (k:=1) oa c (by decide) dim
    obtain ⟨D,ds,sz,dis⟩ := exists_of_cap (k:=0) oa c (by decide) big
    have bound := (card_le_card (cover _ ds sz dis)).trans (pool_count _ _)
    rw [sz,show allowance (0+6) 0 = 0 by decide +kernel] at bound
    norm_num [budget] at cap6 ⊢
    omega
  | succ k ih =>
    rw [pow_succ] at big
    have eq : 13 * (2^k * 2) = 13 * 2^k * 2 := by ring
    have pos : 0 < 2^k := by positivity
    obtain ⟨g,_,p,_,U,V,sp,cmp⟩ := split_finer c (by omega)
    have cu := c.sub sp.left
    have sz := sp.sum
    have du := lower (k:=k+6) oa c dim (by omega) sp.left sp.right sp.ne' sp.sep
    have dv := lower (k:=k+6) oa c dim (by omega) sp.right sp.left sp.ne sp.flip.sep
    have au := thirteen_tree (k:=k+1) oa cu (by omega) du
    have av := thirteen_tree (k:=k+1) oa (c.sub sp.right) (by omega) dv
    have step := step_cost (k:=k) (by omega)
    by_cases h : ∀ D ⊆ U, D.card = k+6 → AddDissociated (D : Set ℤ) → Y ⊆ pool D 0
    · have t := ih cu (by omega) (by omega) du h
      omega
    push Not at h
    obtain ⟨D,ds,size,dis,miss⟩ := h
    have sm := sp.first.sub ds
    have cr := grid_cost size sp.ne' miss (by
      intro x hx
      have out := half_miss sp.nz (sp.second _ hx)
      have xd : x ∉ D := fun h => out (sm _ h)
      refine cover (insert x D) (insert_subset_iff.mpr ⟨sp.right hx,ds.trans sp.left⟩)
        (by rw [card_insert_of_notMem xd,size]) ?_
      exact extend oa c (ds.trans sp.left) (sp.right hx) sm out (by omega) dis)
    omega

private theorem lower_half (oa : Odd a) (small : k ≤ 4) (dim : AtMost C (k+6))
    (sub : X ⊆ C) (ys : Y ⊆ C) (same : Same X a 16)
    (other : Same Y (a+8) 16) (big : 13 * 2^k < X.card) :
    X.card + Y.card ≤ budget k := by
  refine lower_capacity oa same small big (fun D ds => dim D (ds.trans sub)) ?_
  intro D dx sz dis y hy
  have d := other y hy
  have yd : y ∉ D := by
    intro h
    have := same y (dx h)
    omega
  apply across oa (same.sub dx) d (by omega) dis
  exact dim (insert y D) (insert_subset_iff.mpr ⟨ys hy,dx.trans sub⟩)
    (by rw [card_insert_of_notMem yd,sz])

theorem lower_eight (oa : Odd a) (small : k ≤ 4) (dim : AtMost C (k+6))
    (same : Same C a 8) : C.card ≤ budget k := by
  let X := C.filter (fun z => 16 ∣ z-a)
  let Y := C.filter (fun z => ¬16 ∣ z-a)
  have card : X.card + Y.card = C.card := card_filter_add_card_filter_not _
  have x : X ⊆ C := filter_subset _ _
  have y : Y ⊆ C := filter_subset _ _
  have p : Same X a 16 := fun _ hz => (mem_filter.mp hz).2
  have q : Same Y (a+8) 16 := by
    intro z hz
    have h := same z (y hz)
    have e : ¬16 ∣ z-a := (mem_filter.mp hz).2
    omega
  by_cases h : 13 * 2^k < X.card
  · exact card ▸ lower_half oa small dim x y p q h
  by_cases g : 13 * 2^k < Y.card
  · have o : Odd (a+8) := by rw [Int.odd_iff] at oa ⊢; omega
    have t := lower_half o small dim y x q (by intro z hz; have := p z hz; omega) g
    omega
  have : 26 * 2^k ≤ budget k := by interval_cases k <;> decide
  omega

theorem both_signed_classes {d m : ℕ} (ho : ∀ z ∈ O, 0 < z ∧ Odd z)
    (dim : AtMost O d)
    (bound : ∀ {C : Finset ℤ} {a : ℤ}, Odd a → AtMost C d → Same C a 8 → C.card ≤ m) :
    O.card ≤ 2*m := by
  obtain ⟨C,card,ha,hd⟩ := oriented ho dim
  let X := C.filter (fun z => 8 ∣ z-1)
  let Y := C.filter (fun z => ¬8 ∣ z-1)
  have ex : X.card + Y.card = C.card := card_filter_add_card_filter_not _
  have subX : X ⊆ C := filter_subset _ _
  have subY : Y ⊆ C := filter_subset _ _
  have dx : AtMost X d := fun D ds => hd D (ds.trans subX)
  have dy : AtMost Y d := fun D ds => hd D (ds.trans subY)
  have bx := bound (a:=1) (by decide) dx (fun z hz => (mem_filter.mp hz).2)
  have by' := bound (a:=5) (by decide) dy (by
    intro z hz
    have e : ¬8 ∣ z-1 := (mem_filter.mp hz).2
    have := ha z (subY hz)
    omega)
  omega

theorem odds_budget (small : k ≤ 4) (ho : ∀ z ∈ O, 0 < z ∧ Odd z)
    (dim : AtMost O (k+6)) : O.card ≤ 2 * budget k :=
  both_signed_classes ho dim (fun oa => lower_eight oa small)

end Small963

open Finset
namespace Small963
variable {R P D A B L H E : Finset ℤ} {a b g : ℤ}

theorem carries_ten (oa : Odd a) (s : Same R a 16)
    (d : AtMost R 10) (big : 208 < R.card) (t : Carries R P 10 (-7)) :
    R.card + P.card ≤ 447 :=
  lower_capacity (k:=4) oa s (by decide) (by norm_num; omega) d t.mixed

/-- Three forms of the pure bound. The middle inequality records the gain
from a second count in the small child case. -/
structure PureEstimate (R P : Finset ℤ) : Prop where
  first : R.card + P.card ≤ 1173
  second : 471 < R.card → R.card + P.card ≤ 933 ∨ 2*R.card + P.card ≤ 1524
  third : 624 < R.card → R.card + P.card ≤ 894

theorem PureEstimate.high (e : PureEstimate R P) (big : 512 < R.card) :
    R.card + P.card ≤ 1011 := by
  have := e.second (by omega)
  omega

theorem PureEstimate.medium (e : PureEstimate R P) (big : 471 < R.card) :
    R.card + P.card ≤ 1052 := by
  have := e.second big
  omega

/-- For a fixed nine-set, only 45 targets can omit the extra point.
The grid for the others uses at most 156 sums and nine differences. -/
theorem fixed_nine (size : E.card = 9) (big : 0 < B.card)
    (cov : ∀ b ∈ B, L ⊆ terms (insert b E) (-7)) :
    L.card ≤ 45 ∨ L.card + B.card ≤ 220 := by
  have q : (terms E (-7)).card ≤ 45 := (term_count _ _).trans (by rw [size]; decide +kernel)
  by_cases h : L ⊆ terms E (-7)
  · have := card_le_card h
    omega
  let Z := L \ terms E (-7)
  have ne : Z.Nonempty := by
    obtain ⟨z,hz,off⟩ := not_subset.mp h
    exact ⟨z,mem_sdiff.mpr ⟨hz,off⟩⟩
  have cr := corner B Z (terms E (-6)) (terms E (-8)) (card_pos.mp (by omega)) ne (by
    intro b hb y hy
    obtain ⟨hy',off⟩ := mem_sdiff.mp hy
    exact (term_insert (cov b hb hy')).resolve_left off)
  have l : (terms E (-6)).card ≤ 156 := (term_count _ _).trans (by rw [size]; decide +kernel)
  have r : (terms E (-8)).card ≤ 9 := (term_count _ _).trans (by rw [size]; decide +kernel)
  have : L.card ≤ Z.card + (terms E (-7)).card := card_le_card_sdiff_add_card
  omega

private theorem small_child (oa : Odd a) (s : Same R a 16) (sp : Halves R A B b g)
    (dt : AtMost A 10) (big : 263 < A.card) (small : B.card ≤ 208)
    (charge : Carries A L 10 (-7)) (direct : Carries R H 11 (-7))
    (shift : Same H (-7*b+g) (2*g)) :
    R.card + (L.card + H.card) ≤ 933 ∨ 2*R.card + (L.card + H.card) ≤ 1524 := by
  obtain ⟨h,fine,p,hp,U,V,k,vu⟩ := split_finer sp.first (by omega)
  have c := s.sub sp.left
  have du := lower oa c dt (by decide) k.left k.right k.ne' k.sep
  have u := thirteen_tree (k:=4) oa (c.sub k.left) (by decide) du
  norm_num at u
  have dv := lower oa c dt (by decide) k.right k.left k.ne k.flip.sep
  have vs := thirteen_tree (k:=4) oa (c.sub k.right) (by decide) dv
  norm_num at vs
  have sum := k.sum
  have ar := sp.sum
  obtain ⟨F,fs,sz,dis⟩ := exists_of_cap (k:=3) oa (c.sub k.left) (by decide) (by norm_num; omega)
  have cost := fixed_nine (B:=V) (L:=L) sz (by omega) (by
    intro v hv
    exact charge.add oa c k fs sz (by decide) dis hv)
  by_cases sh : 175 < H.card
  · have miss (v) (hv : v ∈ B) : ¬ 2*g ∣ v-p := by
      intro e
      apply half_miss sp.nz (sp.second v hv)
      refine transfer_dvd (dvd_add e (sp.first p hp)) ?_
      ring
    have cost' := pure_last (H:=H) fine miss (k.first.sub fs) k.second sz
      (by omega) sp.ne' sh (by
        intro v hv y hy t ht
        obtain ⟨sa,st,d⟩ := insert_other oa c k fs (by omega) dis ht
        have hit := direct.add oa s sp sa (by omega) (by decide) d hv hy
        rcases term_insert hit with e|e|e
        · exact (half_miss sp.nz (shift y hy) (term_mod (sp.first.sub sa) e)).elim
        · exact Or.inl e
        · exact Or.inr e)
    omega
  omega

theorem pure_estimate (oa : Odd a) (s : Same R a 16) (dim : AtMost R 11)
    (large : 416 < R.card) (rep : Carries R P 11 (-7)) :
    PureEstimate R P := by
  obtain ⟨g,_,p,_,A,B,sp,ba⟩ := split_finer s (by omega)
  have da := lower oa s dim (by decide) sp.left sp.right sp.ne' sp.sep
  have db := lower oa s dim (by decide) sp.right sp.left sp.ne sp.flip.sep
  have sum := sp.sum
  obtain ⟨L,H,l,h,cnt,away,hard⟩ := filter_pair P (-7*p+g) (2*g)
  have t := rep.direct oa s sp (by decide) l away
  have a1 := carries_ten oa (s.sub sp.left) da (by omega) t
  by_cases big : 208 < B.card
  · have q := rep.reverse oa s sp (by decide) (by decide) h hard
    have a2 := carries_ten oa (s.sub sp.right) db big q
    exact ⟨by omega,fun _ => Or.inl (by omega),fun _ => by omega⟩
  have sub : Carries R H 11 (-7) := fun _ ds sz dis => h.trans (rep _ ds sz dis)
  have capA := thirteen_tree (k:=5) oa (s.sub sp.left) (by decide) da
  norm_num at capA
  constructor
  · rcases H.eq_empty_or_nonempty with z|ne
    · rw [z,card_empty] at cnt
      omega
    obtain ⟨F,fs,sz,dis⟩ := exists_of_cap (k:=4) oa (s.sub sp.left) (by decide) (by norm_num; omega)
    have c := corner B H (terms F (-6)) (terms F (-8)) sp.ne' ne (by
      intro x hx y hy
      have hit := sub.add oa s sp fs sz (by decide) dis hx hy
      exact (term_insert hit).resolve_left (fun e =>
        half_miss sp.nz (hard y hy) (term_mod (sp.first.sub fs) e)))
    have u : (terms F (-6)).card ≤ 615 := (term_count _ _).trans (by rw [sz]; decide +kernel)
    have v : (terms F (-8)).card ≤ 55 := (term_count _ _).trans (by rw [sz]; decide +kernel)
    omega
  · intro wide
    have := small_child oa s sp da (by omega) (by omega) t sub hard
    omega
  · intro high
    omega

theorem pure_capacity (oa : Odd a) (s : Same R a 16) (dim : AtMost R 11)
    (large : 512 < R.card) (rep : Carries R P 11 (-7)) :
    R.card + P.card ≤ 1011 :=
  (pure_estimate oa s dim (by omega) rep).high large

end Small963

open Finset
namespace Small963
variable {C R P O D F A B L : Finset ℤ} {a b g k y w : ℤ}

def shifts (D : Finset ℤ) (k y : ℤ) :=
  (terms D (k+1)).image (fun z => z-y) ∪ (terms D (k-1)).image (fun z => y-z)

theorem shift_hit (h : y ∈ terms (insert w D) k) :
    y ∈ terms D k ∨ w ∈ shifts D k y := by
  rcases term_insert h with t|t|t
  · exact Or.inl t
  · exact Or.inr (mem_union_left _ (mem_image.mpr ⟨_,t,by omega⟩))
  · exact Or.inr (mem_union_right _ (mem_image.mpr ⟨_,t,by omega⟩))

theorem shifts_size (D : Finset ℤ) (k y : ℤ) :
    (shifts D k y).card ≤ ways D.card (k+1) + ways D.card (k-1) := by
  apply (card_union_le _ _).trans
  exact Nat.add_le_add (card_image_le.trans (term_count _ _))
    (card_image_le.trans (term_count _ _))

def nine_shifts (D : Finset ℤ) (y : ℤ) :=
  (terms D 10).image (fun z => z-y) ∪ (terms D 8).image (fun z => y-z)

theorem nine_size (D : Finset ℤ) (y : ℤ) :
    (nine_shifts D y).card ≤ ways D.card 10 + ways D.card 8 := by
  apply (card_union_le _ _).trans
  exact Nat.add_le_add (card_image_le.trans (term_count _ _))
    (card_image_le.trans (term_count _ _))

theorem estimate_opposites (oa : Odd a) (dim : AtMost C 12) (r : R ⊆ C) (o : O ⊆ C)
    (p : P ⊆ C) (sr : Same R a 32) (so : Same O (a+16) 32) (sp : Same P (-7*a) 32)
    (large : 416 < R.card) (other : 286 < O.card) : PureEstimate R P := by
  have drop := opposite_drop oa dim r o sr so (card_pos.mp (by omega))
  apply pure_estimate oa sr.mod16 drop large
  intro D ds sz dis y hy
  by_contra miss
  have sub : O ⊆ nine_shifts D y := by
    intro w hw
    have h := wing oa dim (ds.trans r) (sr.sub ds) sz dis (o hw) (so _ hw) (p hy) (sp _ hy)
    rcases h.resolve_left miss with e|e
    · exact mem_union_left _ (mem_image.mpr ⟨_,e,by omega⟩)
    · exact mem_union_right _ (mem_image.mpr ⟨_,e,by omega⟩)
  have z := (card_le_card sub).trans (nine_size _ _)
  rw [sz,show ways 11 10 + ways 11 8 = 286 by decide +kernel] at z
  omega

theorem many_opposites (oa : Odd a) (dim : AtMost C 12) (r : R ⊆ C) (o : O ⊆ C)
    (p : P ⊆ C) (sr : Same R a 32) (so : Same O (a+16) 32) (sp : Same P (-7*a) 32)
    (large : 512 < R.card) (other : 286 < O.card) : R.card + P.card ≤ 1011 :=
  (estimate_opposites oa dim r o p sr so sp (by omega) other).high large

private theorem ten_hits (oa : Odd a) (dim : AtMost C 12) (r : R ⊆ C) (sr : Same R a 32)
    (sp : Halves R A B b g) (big : 230 < B.card) (fs : F ⊆ A) (sz : F.card = 10)
    (dis : AddDissociated (F : Set ℤ)) (hy : y ∈ C) (py : 32 ∣ y-(-7*a))
    (easy : ¬ 2*g ∣ y-(-7*b+g)) (hw : w ∈ C) (ow : 32 ∣ w-(a+16)) :
    y ∈ terms F (-7) ∨ y+w ∈ terms F 10 ∨ y-w ∈ terms F 8 := by
  have small : ¬ B ⊆ shifts F 10 (y+w) ∪ shifts F 8 (y-w) := by
    intro h
    have z := (card_le_card h).trans ((card_union_le _ _).trans
      (Nat.add_le_add (shifts_size _ _ _) (shifts_size _ _ _)))
    rw [sz,show ways 10 (10+1) + ways 10 (10-1) +
        (ways 10 (8+1) + ways 10 (8-1)) = 230 by decide +kernel] at z
    omega
  obtain ⟨x,hx,off⟩ := not_subset.mp small
  obtain ⟨ds,n,d⟩ := insert_other oa sr.mod16 sp fs (by omega) dis hx
  have q := wing oa dim (ds.trans r) (sr.sub ds) (by omega) d hw ow hy py
  rcases q with u|u|u
  · exact Or.inl ((signed_position (sp.first.sub fs) (sp.second _ hx) u).resolve_right easy)
  · exact Or.inr (Or.inl ((shift_hit u).resolve_right (fun z => off (mem_union_left _ z))))
  · exact Or.inr (Or.inr ((shift_hit u).resolve_right (fun z => off (mem_union_right _ z))))

private theorem many_half (oa : Odd a) (dim : AtMost C 12) (r : R ⊆ C) (o : O ⊆ C)
    (l : L ⊆ C) (sr : Same R a 32) (so : Same O (a+16) 32) (sl : Same L (-7*a) 32)
    (sp : Halves R A B b g) (ba : 230 < A.card) (bb : 230 < B.card)
    (off : ∀ y ∈ L, ¬ 2*g ∣ y-(-7*b+g)) (other : O.Nonempty) :
    L.card ≤ 266 ∧ (56 < O.card → A.card + L.card ≤ 447) := by
  have k := sr.mod16.sub sp.left
  constructor
  · obtain ⟨w,hw⟩ := other
    obtain ⟨F,fs,sz,dis⟩ := exists_of_cap (k:=4) oa k (by decide) (by norm_num;omega)
    have sub : L ⊆ terms F (-7) ∪
        ((terms F 10).image (fun z => z-w) ∪ (terms F 8).image (fun z => z+w)) := by
      intro y hy
      have h := ten_hits oa dim r sr sp bb fs sz dis (l hy) (sl _ hy) (off _ hy) (o hw) (so _ hw)
      rcases h with e|e|e
      · exact mem_union_left _ e
      · exact mem_union_right _ (mem_union_left _ (mem_image.mpr ⟨_,e,by omega⟩))
      · exact mem_union_right _ (mem_union_right _ (mem_image.mpr ⟨_,e,by omega⟩))
    have z := (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add
      (term_count _ _) ((card_union_le _ _).trans (Nat.add_le_add
        (card_image_le.trans (term_count _ _)) (card_image_le.trans (term_count _ _))))))
    exact z.trans (by rw [sz]; decide +kernel)
  · intro many
    have drop := opposite_drop oa dim r o sr so other
    have da := lower oa sr.mod16 drop (by decide) sp.left sp.right sp.ne' sp.sep
    apply carries_ten oa k da (by omega)
    intro F fs sz dis y hy
    by_contra miss
    have sub : O ⊆ nine_shifts F y := by
      intro w hw
      have h := ten_hits oa dim r sr sp bb fs sz dis (l hy) (sl _ hy) (off _ hy) (o hw) (so _ hw)
      rcases h.resolve_left miss with e|e
      · exact mem_union_left _ (mem_image.mpr ⟨_,e,by omega⟩)
      · exact mem_union_right _ (mem_image.mpr ⟨_,e,by omega⟩)
    have z := (card_le_card sub).trans (nine_size _ _)
    rw [sz,show ways 10 10 + ways 10 8 = 56 by decide +kernel] at z
    omega

theorem many_sources (oa : Odd a) (dim : AtMost C 12) (r : R ⊆ C) (o : O ⊆ C)
    (p : P ⊆ C) (sr : Same R a 32) (so : Same O (a+16) 32) (st : Same P (-7*a) 32)
    (large : 646 < R.card) (other : O.Nonempty) :
    P.card ≤ 532 ∧ (56 < O.card → R.card + P.card ≤ 894) := by
  have drop := opposite_drop oa dim r o sr so other
  obtain ⟨g,_,b,_,A,B,sp,_⟩ := split_finer sr (by omega)
  have da := lower oa sr.mod16 drop (by decide) sp.left sp.right sp.ne' sp.sep
  have db := lower oa sr.mod16 drop (by decide) sp.right sp.left sp.ne sp.flip.sep
  have ca := thirteen_tree (k:=5) oa (sr.mod16.sub sp.left) (by decide) da
  have cb := thirteen_tree (k:=5) oa (sr.mod16.sub sp.right) (by decide) db
  norm_num at ca cb
  have sum := sp.sum
  obtain ⟨L,H,l,h,cnt,away,hard⟩ := filter_pair P (-7*b+g) (2*g)
  have non (y) (hy : y ∈ H) : ¬ 2*g ∣ y-(-7*(b+g)+g) := by
    intro e
    apply half_miss sp.nz (hard y hy)
    refine transfer_dvd (dvd_sub e (dvd_mul_of_dvd_left (dvd_refl (2*g)) 3)) ?_
    ring
  obtain ⟨l1,l2⟩ := many_half oa dim r o (l.trans p) sr so (st.sub l) sp
    (by omega) (by omega) away other
  obtain ⟨h1,h2⟩ := many_half oa dim r o (h.trans p) sr so (st.sub h) sp.flip
    (by omega) (by omega) non other
  exact ⟨by omega,fun e => by have := l2 e; have := h2 e; omega⟩

end Small963

open Finset
namespace Small963
variable {R N A B F H : Finset ℤ} {a b g : ℤ}

theorem nine_count (oa : Odd a) (s : Same R a 16) (r : Carries R N 12 9)
    (big : 832 < R.card) : N.card ≤ 352 := by
  obtain ⟨E,es,sz,dis⟩ := exists_of_cap (k:=6) oa s (by decide) (by norm_num; omega)
  exact (card_le_card (r E es sz dis)).trans
    ((term_count _ _).trans (by rw [sz]; decide +kernel))

theorem shifted_corner (oa : Odd a) (s : Same R a 16)
    (r : Carries R N 12 9) (sp : Halves R A B b g)
    (fs : F ⊆ A) (sz : F.card = 11) (dis : AddDissociated (F : Set ℤ))
    (h : H ⊆ N) (hard : Same H (9*b+g) (2*g)) (ne : H.Nonempty) :
    B.card + H.card ≤ 298 := by
  let T := B.image (fun x => -x)
  have tc : T.card = B.card := card_image_of_injective B (by intro x y; dsimp; omega)
  have c := corner T H (terms F 8) (terms F 10) (sp.ne'.image _) ne (by
    intro t ht y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ht
    have hit := r.add oa s sp fs sz (by decide) dis hx (h hy)
    rcases term_insert hit with q|q|q
    · exact (half_miss sp.nz (hard y hy) (term_mod (sp.first.sub fs) q)).elim
    · right
      rw [sub_neg_eq_add]
      exact q
    · left
      rw [← sub_eq_add_neg]
      exact q)
  have u : (terms F 8).card ≤ 275 := (term_count _ _).trans (by rw [sz]; decide +kernel)
  have v : (terms F 10).card ≤ 11 := (term_count _ _).trans (by rw [sz]; decide +kernel)
  omega

/-- One unshifted target prevents a full eleven-set on the other side. -/
theorem other_side (oa : Odd a) (s : Same R a 16) (r : Carries R N 12 9)
    (sp : Halves R A B b g) (large : 286 < A.card) {y : ℤ} (hy : y ∈ N)
    (off : ¬ 2*g ∣ y-(9*b+g)) : B.card ≤ 416 := by
  by_contra big
  obtain ⟨F,fs,sz,dis⟩ := exists_of_cap (k:=5) oa (s.sub sp.right) (by decide) (by norm_num; omega)
  have miss : y ∉ terms F 9 := by
    intro e
    apply off
    refine transfer_dvd (dvd_add (term_mod (sp.second.sub fs) e) (dvd_mul_of_dvd_left (dvd_refl (2*g)) 4)) ?_
    ring
  have sub : A ⊆ shifts F 9 y := fun _ hw =>
    (shift_hit (r.add oa s sp.flip fs sz (by decide) dis hw hy)).resolve_left miss
  have z := (card_le_card sub).trans (shifts_size _ _ _)
  rw [sz,show ways (5+6) (9+1) + ways (5+6) (9-1) = 286 by decide +kernel] at z
  omega

/-- The large source case only needs the existence of one target. -/
theorem single_large (oa : Odd a) (s : Same R a 16) (dim : AtMost R 12)
    (r : Carries R N 12 9) (large : 832 < R.card) (ne : N.Nonempty) :
    R.card + N.card ≤ 1314 := by
  obtain ⟨g,_,b,_,A,B,sp,ba⟩ := split_finer s (by omega)
  have da := lower oa s dim (by decide) sp.left sp.right sp.ne' sp.sep
  have ca := thirteen_tree (k:=6) oa (s.sub sp.left) (by decide) da
  norm_num at ca
  have sum := sp.sum
  obtain ⟨F,fs,sz,dis⟩ := exists_of_cap (k:=5) oa (s.sub sp.left) (by decide) (by norm_num; omega)
  obtain ⟨L,H,l,h,cnt,away,hard⟩ := filter_pair N (9*b+g) (2*g)
  have q := r.direct oa s sp (by decide) l away
  have un : L.card ≤ 66 := (card_le_card (q _ fs sz dis)).trans
    ((term_count _ _).trans (by rw [sz]; decide +kernel))
  by_cases hn : H.Nonempty
  · have := shifted_corner oa s r sp fs sz dis h hard hn
    omega
  have hem := not_nonempty_iff_eq_empty.mp hn
  rw [hem,card_empty] at cnt
  have pos := card_pos.mpr ne
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < L.card by omega)
  have := other_side oa s r sp (by omega) (l hy) (away _ hy)
  omega

theorem single12 (oa : Odd a) (s : Same R a 16) (dim : AtMost R 12)
    (r : Carries R N 12 9) (ne : N.Nonempty) (small : N.card ≤ 512) :
    R.card + N.card ≤ 1344 := by
  by_cases big : 832 < R.card
  · exact (single_large oa s dim r big ne).trans (by decide)
  omega

end Small963

open Finset
namespace Small963
variable {J T Y A B D E F X Z : Finset ℤ} {a c p g m w y t b : ℤ}

def Intercepts (J T Y : Finset ℤ) : Prop :=
  ∀ F ⊆ J, F.card = 11 → AddDissociated (F : Set ℤ) → ∀ t ∈ T, ∀ y ∈ Y,
    y ∈ terms F 9 ∨ y+t ∈ terms F (-6) ∨ y-t ∈ terms F (-8)

structure Incidence (J T Y : Finset ℤ) (a c : ℤ) : Prop where
  unit : Odd a
  unit' : Odd c
  source : Same J a 16
  target : Same Y c 16
  dj : AtMost J 11
  dy : AtMost Y 11
  lj : 800 < J.card
  ly : 800 < Y.card
  lt : 384 < T.card
  sum : 2048 < J.card + T.card + Y.card
  cover : Intercepts J T Y

theorem unit9 (oa : Odd a) (s : Same X a 16) (d : AtMost X 9) : X.card ≤ 208 :=
  thirteen_tree (k:=4) oa s (by decide) d

theorem unit10 (oa : Odd a) (s : Same X a 16) (d : AtMost X 10) : X.card ≤ 416 :=
  thirteen_tree (k:=5) oa s (by decide) d

theorem unit11 (oa : Odd a) (s : Same X a 16) (d : AtMost X 11) : X.card ≤ 832 :=
  thirteen_tree (k:=6) oa s (by decide) d

theorem get9 (oa : Odd a) (s : Same X a 16) (n : 104 < X.card) :
    ∃ F ⊆ X, F.card = 9 ∧ AddDissociated (F : Set ℤ) :=
  exists_of_cap (k:=3) oa s (by decide) n

theorem get10 (oa : Odd a) (s : Same X a 16) (n : 208 < X.card) :
    ∃ F ⊆ X, F.card = 10 ∧ AddDissociated (F : Set ℤ) :=
  exists_of_cap (k:=4) oa s (by decide) n

theorem Incidence.child (i : Incidence J T Y a c) (sp : Halves J A B p g) :
    AtMost A 10 :=
  lower i.unit i.source i.dj (by decide) sp.left sp.right sp.ne' sp.sep

theorem Incidence.child_size (i : Incidence J T Y a c) (sp : Halves J A B p g) :
    384 < A.card ∧ A.card ≤ 416 := by
  have l := i.lj
  have cnt := sp.sum
  have r := unit10 i.unit (i.source.sub sp.right) (i.child sp.flip)
  exact ⟨by omega,unit10 i.unit (i.source.sub sp.left) (i.child sp)⟩

theorem Incidence.subdivide (i : Incidence J T Y a c) (sp : Halves J A B p g) :
    ∃ h q D E, Halves A D E q h ∧ 176 < D.card ∧ D.card ≤ E.card ∧ E.card ≤ 208 := by
  have l := (i.child_size sp).1
  obtain ⟨h,_,r,_,E,D,k,ord⟩ := split_finer sp.first (by omega)
  have cnt := k.sum
  have s := i.source.sub sp.left
  have de := lower i.unit s (i.child sp) (by decide) k.left k.right k.ne' k.sep
  have up := unit9 i.unit (s.sub k.left) de
  exact ⟨h,r+h,D,E,k.flip,by omega,ord,up⟩

theorem Incidence.full (i : Incidence J T Y a c) (sp : Halves J A B p g)
    (fs : F ⊆ A) (sz : F.card = 10) (dis : AddDissociated (F : Set ℤ))
    (hb : b ∈ B) (ht : t ∈ T) (hy : y ∈ Y) :
    y ∈ terms (insert b F) 9 ∨ y+t ∈ terms (insert b F) (-6) ∨
      y-t ∈ terms (insert b F) (-8) := by
  obtain ⟨sub,n,d⟩ := insert_other i.unit i.source sp fs (by omega) dis hb
  exact i.cover _ sub (by omega) d _ ht _ hy

/-- A translate and a reflected translate used in the projection counts. -/
def plusSet (r : ℤ) (X : Finset ℤ) := X.image (fun z => z+r)
def minusSet (r : ℤ) (X : Finset ℤ) := X.image (fun z => r-z)

theorem plus_cost (r : ℤ) (X : Finset ℤ) : (plusSet r X).card ≤ X.card :=
  card_image_le

theorem minus_cost (r : ℤ) (X : Finset ℤ) : (minusSet r X).card ≤ X.card :=
  card_image_le

theorem plus_mem {r x z : ℤ} (h : z ∈ X) (e : z+r=x) : x ∈ plusSet r X :=
  mem_image.mpr ⟨z,h,e⟩

theorem minus_mem {r x z : ℤ} (h : z ∈ X) (e : r-z=x) : x ∈ minusSet r X :=
  mem_image.mpr ⟨z,h,e⟩

theorem dvd_link {x y z r : ℤ} (u : r ∣ x-y) (v : r ∣ y-z) : r ∣ x-z := by
  refine transfer_dvd (dvd_add u v) ?_
  ring

theorem dvd_back {x y r : ℤ} (u : r ∣ x-y) : r ∣ y-x := by
  rw [← neg_sub]
  exact dvd_neg.mpr u

theorem six_swap (p g : ℤ) : 2*g ∣ (-6)*(p+g)-(-6)*p := by
  exact ⟨-3,by ring⟩

theorem nine_swap (p g : ℤ) : 2*g ∣ 9*(p+g)-(9*p+g) := by
  exact ⟨4,by ring⟩

theorem sum_not_diff (outside : ¬ g ∣ t-p)
    (u : 2*g ∣ y+t-(-6*p)) : ¬ 2*g ∣ y-t-(-8*p) := by
  intro v
  apply outside
  have e : 2*g ∣ 2*(t-p) := by
    refine transfer_dvd (dvd_sub u v) ?_
    ring
  exact (mul_dvd_mul_iff_left (by decide : (2 : ℤ) ≠ 0)).mp e

end Small963

open Finset
namespace Small963
variable {J T Y A B F X Z : Finset ℤ} {a c p g t u y : ℤ}

def Outside (T : Finset ℤ) (p g : ℤ) : Prop := ∀ t ∈ T, ¬ g ∣ t-p

theorem Outside.flip (o : Outside T p g) : Outside T (p+g) g :=
  fun t ht d => o _ ht (dvd_link d (by simp))

theorem Incidence.direct (i : Incidence J T Y a c) (sp : Halves J A B p g)
    (fs : F ⊆ A) (sz : F.card = 10) (dis : AddDissociated (F : Set ℤ))
    (ht : t ∈ T) (hy : y ∈ Y) (off : ¬ 2*g ∣ y+t-(-6*p+g)) :
    y ∈ terms F 9 ∨ y+t ∈ terms F (-6) ∨ y-t ∈ terms F (-8) := by
  have big := (i.child_size sp.flip).1
  have bad : ¬ B ⊆ shifts F 9 y ∪ shifts F (-8) (y-t) := by
    intro sub
    have h := (card_le_card sub).trans ((card_union_le _ _).trans
      (Nat.add_le_add (shifts_size _ _ _) (shifts_size _ _ _)))
    rw [sz,show ways 10 (9+1) + ways 10 (9-1) +
      (ways 10 (-8+1) + ways 10 (-8-1)) = 276 by decide +kernel] at h
    omega
  obtain ⟨b,hb,out⟩ := not_subset.mp bad
  rcases i.full sp fs sz dis hb ht hy with z|z|z
  · exact Or.inl ((shift_hit z).resolve_right (fun e => out (mem_union_left _ e)))
  · exact Or.inr (Or.inl ((signed_position (sp.first.sub fs) (sp.second _ hb) z).resolve_right off))
  · exact Or.inr (Or.inr ((shift_hit z).resolve_right (fun e => out (mem_union_right _ e))))

private theorem coarse_pair (i : Incidence J T Y a c) (sp : Halves J A B p g)
    (fs : F ⊆ A) (sz : F.card = 10) (dis : AddDissociated (F : Set ℤ))
    (ht : t ∈ T) (hy : y ∈ Y) (no : y ∉ terms F 9) (diff : y-t ∉ terms F (-8)) :
    g ∣ y+t-(-6*p) := by
  by_cases h : 2*g ∣ y+t-(-6*p+g)
  · exact dvd_link ((dvd_mul_left g 2).trans h) (by simp)
  have j := ((i.direct sp fs sz dis ht hy h).resolve_left no).resolve_right diff
  exact (dvd_mul_left g 2).trans (term_mod (sp.first.sub fs) j)

theorem Incidence.same_t (i : Incidence J T Y a c) (sp : Halves J A B p g)
    (hu : u ∈ T) : Same T u g := by
  obtain ⟨F,fs,sz,dis⟩ := get10 i.unit (i.source.sub sp.left)
    ((by decide : 208 < 384).trans (i.child_size sp).1)
  have c9 : (terms F 9).card ≤ 10 := (term_count _ _).trans (by rw [sz]; decide +kernel)
  have c8 : (terms F (-8)).card ≤ 55 := (term_count _ _).trans (by rw [sz]; decide +kernel)
  intro t ht
  have bad : ¬ Y ⊆ terms F 9 ∪ (plusSet t (terms F (-8)) ∪ plusSet u (terms F (-8))) := by
    intro sub
    have h := (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add le_rfl
      ((card_union_le _ _).trans (Nat.add_le_add (plus_cost _ _) (plus_cost _ _)))))
    have l := i.ly
    omega
  obtain ⟨y,hy,off⟩ := not_subset.mp bad
  have no : y ∉ terms F 9 := fun e => off (mem_union_left _ e)
  have t1 := coarse_pair i sp fs sz dis ht hy no (fun e =>
    off (mem_union_right _ (mem_union_left _ (plus_mem e (by omega)))))
  have u1 := coarse_pair i sp fs sz dis hu hy no (fun e =>
    off (mem_union_right _ (mem_union_right _ (plus_mem e (by omega)))))
  refine transfer_dvd (dvd_sub t1 u1) ?_
  ring

private theorem coarse_row (i : Incidence J T Y a c) (sp : Halves J A B p g)
    (ht : t ∈ T) (hy : y ∈ Y) (off : ¬ 2*g ∣ y-9*p) : g ∣ y+t-(-6*p) := by
  have big := (i.child_size sp).1
  obtain ⟨F,fs,sz,dis⟩ := get10 i.unit (i.source.sub sp.left) (by omega)
  have bad : ¬ T ⊆ minusSet y (terms F (-8)) := by
    intro sub
    have z := (card_le_card sub).trans ((minus_cost _ _).trans (term_count _ _))
    rw [sz,show ways 10 (-8) = 55 by decide +kernel] at z
    have l := i.lt
    omega
  obtain ⟨u,hu,miss⟩ := not_subset.mp bad
  have r := coarse_pair i sp fs sz dis hu hy
    (fun e => off (term_mod (sp.first.sub fs) e)) (fun e => miss (minus_mem e (by omega)))
  refine transfer_dvd (dvd_add r (i.same_t sp hu t ht)) ?_
  ring

theorem Incidence.coarse (i : Incidence J T Y a c) (sp : Halves J A B p g)
    (ht : t ∈ T) (hy : y ∈ Y) : g ∣ y+t-(-6*p) := by
  by_cases h : 2*g ∣ y-9*p
  · have off : ¬ 2*g ∣ y-9*(p+g) := fun e =>
      half_miss sp.nz (dvd_link e (nine_swap p g)) h
    exact dvd_link (coarse_row i sp.flip ht hy off) ((dvd_mul_left g 2).trans (six_swap p g))
  exact coarse_row i sp ht hy h

end Small963

open Finset
namespace Small963
variable {J T Y A B F X Z : Finset ℤ} {a c p g t u y : ℤ}

private theorem rect_cost (i : Incidence J T Y a c) (sp : Halves J A B p g)
    (o : Outside T p g) (x : X ⊆ Y) (z : Z ⊆ T) (xn : X.Nonempty) (zn : Z.Nonempty)
    (direct : ∀ y ∈ X, ∀ t ∈ Z, 2*g ∣ y+t-(-6*p))
    (off : ∀ y ∈ X, ¬ 2*g ∣ y-9*p) : X.card + Z.card ≤ 485 := by
  obtain ⟨h,q,D,E,k,big,ord,_⟩ := i.subdivide sp
  have s := i.source.sub sp.left
  obtain ⟨F,fs,sz,dis⟩ := get9 i.unit (s.sub k.left) (by omega)
  have m : (terms F (-6)).card ≤ 156 := (term_count _ _).trans (by rw [sz]; decide +kernel)
  have n : (terms F (-5)).card ≤ 414 := (term_count _ _).trans (by rw [sz]; decide +kernel)
  have r : (terms F (-7)).card ≤ 45 := (term_count _ _).trans (by rw [sz]; decide +kernel)
  by_cases small : X.card + Z.card ≤ 157
  · omega
  have cost := double_corner Z X E (terms F (-6)) ∅ (terms F (-5)) (terms F (-7)) ∅
    zn xn (by rw [card_empty]; omega) (by rw [card_empty]; omega) (by
      intro t ht y hy outside _ e he
      obtain ⟨sub,num,d⟩ := insert_other i.unit s k fs (by omega) dis he
      have v := direct y hy t ht
      have eq := i.direct sp sub (by omega) d (z ht) (x hy) (fun w => half_miss sp.nz w v)
      have u := sp.first.sub sub
      rcases eq with f|f|f
      · exact (off y hy (term_mod u f)).elim
      · exact ((term_insert f).resolve_left outside).imp_right Or.inl
      · exact (sum_not_diff (o t (z ht)) v (term_mod u f)).elim)
  rw [card_empty] at cost
  omega

theorem Incidence.rectangle (i : Incidence J T Y a c) (sp : Halves J A B p g)
    (o : Outside T p g) (x : X ⊆ Y) (z : Z ⊆ T) (xn : X.Nonempty) (zn : Z.Nonempty)
    (direct : ∀ y ∈ X, ∀ t ∈ Z, 2*g ∣ y+t-(-6*p)) : X.card + Z.card ≤ 485 := by
  by_cases no : ∀ y ∈ X, ¬ 2*g ∣ y-9*p
  · exact rect_cost i sp o x z xn zn direct no
  push Not at no
  obtain ⟨y,hy,e⟩ := no
  obtain ⟨u,hu⟩ := zn
  apply rect_cost i sp.flip o.flip x z xn ⟨u,hu⟩
  · exact fun w hw t ht => dvd_link (direct w hw t ht) (dvd_back (six_swap p g))
  intro w hw f
  have r : 2*g ∣ w-9*p := by
    refine transfer_dvd (dvd_add (dvd_sub (direct w hw u hu) (direct y hy u hu)) e) ?_
    ring
  exact half_miss sp.nz (dvd_link f (nine_swap p g)) r

private theorem large_fibre (i : Incidence J T Y a c) (sp : Halves J A B p g)
    (o : Outside T p g) (z : Z ⊆ T) (sz : 192 < Z.card) (k : Same Z u (2*g)) :
    ∀ y ∈ Y, 2*g ∣ y+u-(-6*p+g) := by
  obtain ⟨t,ht⟩ := card_pos.mp (show 0 < Z.card by omega)
  obtain ⟨L,H,l,h,cnt,away,hard⟩ := filter_pair Y (-6*p-u) (2*g)
  have direct (v) (hv : v ∈ H) (b) (hb : b ∈ Z) : 2*g ∣ v+b-(-6*p) := by
    refine transfer_dvd (dvd_add (hard v hv) (k b hb)) ?_
    ring
  have rest (v) (hv : v ∈ Y) : g ∣ v-(-6*p-u) := by
    refine transfer_dvd (dvd_sub (i.coarse sp (z ht) hv) ((dvd_mul_left g 2).trans (k t ht))) ?_
    ring
  intro y hy
  have nd : ¬ 2*g ∣ y-(-6*p-u) := by
    intro yes
    have ne : H.Nonempty := by
      by_contra em
      have e := not_nonempty_iff_eq_empty.mp em
      rw [e,card_empty,add_zero] at cnt
      have same : L = Y := eq_of_subset_of_card_le l cnt.le
      exact away y (same.symm ▸ hy) yes
    have sep : Separated L H := by
      refine ⟨-6*p-u+g,2*g,fun v hv => second_class (rest v (l hv)) (away v hv),?_⟩
      exact fun v hv d => half_miss sp.nz d (hard _ hv)
    have dl := lower i.unit' i.target i.dy (by decide) l h ne sep
    have cl := unit10 i.unit' (i.target.sub l) dl
    have cost := i.rectangle sp o h z ne ⟨t,ht⟩ direct
    have yl := i.ly
    omega
  refine transfer_dvd (second_class (rest y hy) nd) ?_
  ring

theorem Incidence.position (i : Incidence J T Y a c) (sp : Halves J A B p g)
    (o : Outside T p g) (ht : t ∈ T) (hy : y ∈ Y) : 2*g ∣ y+t-(-6*p+g) := by
  obtain ⟨L,H,l,h,cnt,k,m⟩ := split_residue (i.same_t sp ht)
  have all : ∃ r : ℤ, ∀ v ∈ Y, 2*g ∣ v+r-(-6*p+g) := by
    by_cases big : 192 < L.card
    · exact ⟨t,large_fibre i sp o l big k⟩
    have := i.lt
    exact ⟨t+g,large_fibre i sp o h (by omega) m⟩
  obtain ⟨r,hard⟩ := all
  apply second_class (i.coarse sp ht hy)
  intro e
  have hit (v) (hv : v ∈ Y) (u) (hu : u ∈ ({t} : Finset ℤ)) : 2*g ∣ v+u-(-6*p) := by
    rw [mem_singleton.mp hu]
    refine transfer_dvd (dvd_add (dvd_sub (hard v hv) (hard y hy)) e) ?_
    ring
  have cost := i.rectangle sp o (Subset.refl Y) (singleton_subset_iff.mpr ht)
    ⟨y,hy⟩ (singleton_nonempty _) hit
  have := i.ly
  omega

end Small963

open Finset
namespace Small963
variable {J T Y A B D E F : Finset ℤ} {a c p g b t y q h : ℤ}

theorem Incidence.four (i : Incidence J T Y a c) (sp : Halves J A B p g)
    (o : Outside T p g) (fs : F ⊆ A) (sz : F.card = 10) (dis : AddDissociated (F : Set ℤ))
    (hb : b ∈ B) (ht : t ∈ T) (hy : y ∈ Y) :
    y ∈ terms (insert b F) 9 ∨ y-t ∈ terms F (-8) ∨
    y+t+b ∈ terms F (-5) ∨ y+t-b ∈ terms F (-7) := by
  have v := i.position sp o ht hy
  have sf := sp.first.sub fs
  rcases i.full sp fs sz dis hb ht hy with z|z|z
  · exact Or.inl z
  · exact Or.inr (Or.inr ((term_insert z).resolve_left
      (fun e => half_miss sp.nz v (term_mod sf e))))
  · have d : y-t ∈ terms F (-8) := by
      refine (signed_position sf (sp.second _ hb) z).resolve_right ?_
      intro w
      have k : 2*g ∣ 2*(t-p) := by refine transfer_dvd (dvd_sub v w) ?_; ring
      exact o t ht ((mul_dvd_mul_iff_left (by decide : (2 : ℤ) ≠ 0)).mp k)
    exact Or.inr (Or.inl d)

theorem Incidence.two_outside (i : Incidence J T Y a c) (sp : Halves J A B p g)
    (o : Outside T p g) (k : Halves A D E q h) :
    ∃ u ∈ B, ∃ v ∈ B, ¬ 2*h ∣ v-u := by
  by_contra! all
  obtain ⟨u,hu⟩ := sp.ne'
  obtain ⟨v,hv⟩ := k.ne
  obtain ⟨w,hw⟩ := k.ne'
  have diff : ¬ 2*h ∣ v-w := by
    intro m
    exact half_miss k.nz (k.second w hw) (dvd_link (dvd_back m) (k.first v hv))
  have big := (i.child_size sp.flip).1
  obtain ⟨F,fs,sz,dis⟩ := get10 i.unit (i.source.sub sp.right) (by omega)
  have sf : Same F u (2*h) := (show Same B u (2*h) from all u hu).sub fs
  have tn := i.lt
  obtain ⟨r,hr⟩ := card_pos.mp (show 0 < T.card by omega)
  let Z := terms (insert v F) 9 ∪ terms (insert w F) 9 ∪ plusSet r (terms F (-8)) ∪
    (plusSet (v-r) (terms F (-7)) ∪ plusSet (w-r) (terms F (-7)))
  have sub : Y ⊆ Z := by
    intro z hz
    have e := i.four sp.flip o.flip fs sz dis (k.left hv) hr hz
    have f := i.four sp.flip o.flip fs sz dis (k.right hw) hr hz
    unfold Z
    rcases e with x|x|x|x
    · exact mem_union_left _ (mem_union_left _ (mem_union_left _ x))
    · exact mem_union_left _ (mem_union_right _ (plus_mem x (by omega)))
    · rcases f with y|y|y|y
      · exact mem_union_left _ (mem_union_left _ (mem_union_right _ y))
      · exact mem_union_left _ (mem_union_right _ (plus_mem y (by omega)))
      · exfalso
        apply diff
        refine transfer_dvd (dvd_sub (term_mod sf x) (term_mod sf y)) ?_
        ring
      · exact mem_union_right _ (mem_union_right _ (plus_mem y (by omega)))
    · exact mem_union_right _ (mem_union_left _ (plus_mem x (by omega)))
  have k1 (b) (hb : b ∈ A) : (terms (insert b F) 9).card ≤ 66 := by
    obtain ⟨_,num,_⟩ := insert_other i.unit i.source sp.flip fs (by omega) dis hb
    exact (term_count _ _).trans (by rw [num,sz]; decide +kernel)
  have k2 : (terms F (-8)).card ≤ 55 := (term_count _ _).trans (by rw [sz]; decide +kernel)
  have k3 : (terms F (-7)).card ≤ 210 := (term_count _ _).trans (by rw [sz]; decide +kernel)
  have card := (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add
    ((card_union_le _ _).trans (Nat.add_le_add
      ((card_union_le _ _).trans (Nat.add_le_add (k1 _ (k.left hv)) (k1 _ (k.right hw))))
      ((plus_cost _ _).trans k2)))
    ((card_union_le _ _).trans (Nat.add_le_add ((plus_cost _ _).trans k3)
      ((plus_cost _ _).trans k3)))))
  have := i.ly
  omega

theorem Incidence.orient (i : Incidence J T Y a c) (sp : Halves J A B p g)
    (o : Outside T p g) :
    (∀ y ∈ Y, ¬ 2*g ∣ y-(9*p+g)) ∨ (∀ y ∈ Y, ¬ 2*g ∣ y-(9*(p+g)+g)) := by
  by_cases no : ∀ y ∈ Y, ¬ 2*g ∣ y-(9*p+g)
  · exact Or.inl no
  push Not at no
  obtain ⟨v,hv,e⟩ := no
  have tl := i.lt
  obtain ⟨u,hu⟩ := card_pos.mp (show 0 < T.card by omega)
  right
  intro z hz yes
  have zy : 2*g ∣ z-(9*p+g) := by
    refine transfer_dvd (dvd_add (dvd_sub (i.position sp o hu hz) (i.position sp o hu hv)) e) ?_
    ring
  exact half_miss sp.nz zy (dvd_link yes (by exact ⟨5,by ring⟩))

end Small963

open Finset
namespace Small963
variable {F E W : Finset ℤ} {b t₀ y₀ : ℤ}

def EdgeHit (F : Finset ℤ) (b y t e : ℤ) : Prop :=
  y-e ∈ terms F 8 ∨ y-t+e ∈ terms F (-7) ∨ y-t-e ∈ terms F (-9) ∨
  y+t-b+e ∈ terms F (-6) ∨ y+t-b-e ∈ terms F (-8)

private def leftPool (F : Finset ℤ) (b t₀ y₀ : ℤ) :=
  plusSet b (terms F (-6)) ∪ plusSet (2*t₀) (terms F (-7)) ∪ minusSet (2*y₀) (terms F (-9))

private def rightPool (F : Finset ℤ) (b t₀ y₀ : ℤ) :=
  plusSet b (terms F (-8)) ∪ plusSet (2*t₀) (terms F (-9)) ∪
    minusSet (2*y₀) (terms F (-7)) ∪ plusSet t₀ (terms F 8)

private theorem edge_project {y t e s : ℤ} (sum : s=y+t) (ed : t=t₀ ∨ y=y₀)
    (hit : EdgeHit F b y t e) (ok : e ∉ minusSet y₀ (terms F 8)) :
    s+e ∈ leftPool F b t₀ y₀ ∨ s-e ∈ rightPool F b t₀ y₀ := by
  unfold leftPool rightPool
  rcases hit with h|h|h|h|h
  · rcases ed with z|z
    · exact Or.inr (mem_union_right _ (plus_mem h (by omega)))
    · exact (ok (minus_mem h (by omega))).elim
  · rcases ed with z|z
    · exact Or.inl (mem_union_left _ (mem_union_right _ (plus_mem h (by omega))))
    · exact Or.inr (mem_union_left _ (mem_union_right _ (minus_mem h (by omega))))
  · rcases ed with z|z
    · exact Or.inr (mem_union_left _ (mem_union_left _ (mem_union_right _ (plus_mem h (by omega)))))
    · exact Or.inl (mem_union_right _ (minus_mem h (by omega)))
  · exact Or.inl (mem_union_left _ (mem_union_left _ (plus_mem h (by omega))))
  · exact Or.inr (mem_union_left _ (mem_union_left _ (mem_union_left _ (plus_mem h (by omega)))))

private theorem pool_cost (F : Finset ℤ) (b t₀ y₀ : ℤ) (sz : F.card = 9) :
    (leftPool F b t₀ y₀).card ≤ 202 ∧ (rightPool F b t₀ y₀).card ≤ 64 := by
  have c6 : (terms F (-6)).card ≤ 156 := (term_count _ _).trans (by rw [sz]; decide +kernel)
  have c7 : (terms F (-7)).card ≤ 45 := (term_count _ _).trans (by rw [sz]; decide +kernel)
  have c8 : (terms F (-8)).card ≤ 9 := (term_count _ _).trans (by rw [sz]; decide +kernel)
  have c9 : (terms F (-9)).card ≤ 1 := (term_count _ _).trans (by rw [sz]; decide +kernel)
  have k8 : (terms F 8).card ≤ 9 := (term_count _ _).trans (by rw [sz]; decide +kernel)
  unfold leftPool rightPool
  constructor
  · exact (card_union_le _ _).trans (Nat.add_le_add ((card_union_le _ _).trans
      (Nat.add_le_add ((plus_cost _ _).trans c6) ((plus_cost _ _).trans c7)))
        ((minus_cost _ _).trans c9))
  · exact (card_union_le _ _).trans (Nat.add_le_add ((card_union_le _ _).trans
      (Nat.add_le_add ((card_union_le _ _).trans
        (Nat.add_le_add ((plus_cost _ _).trans c8) ((plus_cost _ _).trans c9)))
        ((minus_cost _ _).trans c7))) ((plus_cost _ _).trans k8))

theorem edge_residual (sz : F.card = 9) (large : 176 < E.card) (small : E.card ≤ 208)
    (cover : ∀ s ∈ W, ∃ y t, s=y+t ∧ (t=t₀ ∨ y=y₀) ∧ ∀ e ∈ E, EdgeHit F b y t e) :
    W.card + E.card ≤ 340 := by
  rcases W.eq_empty_or_nonempty with em|wn
  · rw [em,card_empty]
    omega
  let K := minusSet y₀ (terms F 8)
  have kc : K.card ≤ 9 := (minus_cost _ _).trans ((term_count _ _).trans (by rw [sz]; decide +kernel))
  have ec : E.card ≤ (E \ K).card + K.card := card_le_card_sdiff_add_card
  have grid := corner (E \ K) W (leftPool F b t₀ y₀) (rightPool F b t₀ y₀)
    (card_pos.mp (by omega)) wn (by
      intro e he s hs
      obtain ⟨y,t,sum,ed,hit⟩ := cover _ hs
      obtain ⟨m,n⟩ := mem_sdiff.mp he
      exact edge_project sum ed (hit e m) n)
  obtain ⟨l,r⟩ := pool_cost F b t₀ y₀ sz
  omega

end Small963

open Finset
namespace Small963
variable {J T Y A B D E F S : Finset ℤ} {a c p g b h q t y t₀ y₀ : ℤ}

private theorem remaining (i : Incidence J T Y a c) (sp : Halves J A B p g)
    (o : Outside T p g) (off : ∀ v ∈ Y, ¬ 2*g ∣ v-(9*p+g))
    (k : Halves A D E q h) (fs : F ⊆ D) (sz : F.card = 9)
    (dis : AddDissociated (F : Set ℤ)) (hb : b ∈ B) (ht : t ∈ T)
    (hy : y ∈ Y) (no : y ∉ terms F 9) (d : y-t ∉ terms F (-8))
    (s : ¬ 2*h ∣ y+t+b-(-5*q+h)) (n : y+t+b ∉ terms F (-5)) (m : y+t-b ∉ terms F (-7)) :
    ∀ e ∈ E, EdgeHit F b y t e := by
  intro e he
  obtain ⟨sub,num,dis'⟩ := insert_other i.unit (i.source.sub sp.left) k fs (by omega) dis he
  rcases i.four sp o sub (by omega) dis' hb ht hy with z|z|z|z
  · have w := (signed_position (sp.first.sub sub) (sp.second _ hb) z).resolve_right (off y hy)
    rcases (term_insert w).resolve_left no with f|f
    · have bd : (terms F 10).card ≤ 0 := (term_count _ _).trans (by rw [sz]; decide +kernel)
      have := card_pos.mpr (show (terms F 10).Nonempty from ⟨_,f⟩)
      omega
    · exact Or.inl f
  · rcases (term_insert z).resolve_left d with f|f
    · exact Or.inr (Or.inl f)
    · exact Or.inr (Or.inr (Or.inl f))
  · exact (n ((signed_position (k.first.sub fs) (k.second _ he) z).resolve_right s)).elim
  · exact Or.inr (Or.inr (Or.inr ((term_insert z).resolve_left m)))

private def blocked (S : Finset ℤ) (b q h : ℤ) :=
  S.filter (fun s => ¬ 2*h ∣ s+b-(-5*q+h))

private theorem blocked_cost (i : Incidence J T Y a c) (sp : Halves J A B p g)
    (o : Outside T p g) (off : ∀ v ∈ Y, ¬ 2*g ∣ v-(9*p+g))
    (k : Halves A D E q h) (big : 176 < E.card) (small : E.card ≤ 208)
    (fs : F ⊆ D) (sz : F.card = 9) (dis : AddDissociated (F : Set ℤ)) (hb : b ∈ B)
    (edges : ∀ s ∈ S, ∃ u ∈ T, ∃ v ∈ Y \ terms F 9,
      s=v+u ∧ v+u ∉ (∅ : Finset ℤ) ∧ v-u ∉ terms F (-8) ∧ (u=t₀ ∨ v=y₀)) :
    (blocked S b q h).card + E.card ≤ 799 := by
  let U := plusSet (-b) (terms F (-5))
  let V := plusSet b (terms F (-7))
  let W := (blocked S b q h) \ (U ∪ V)
  have l : U.card ≤ 414 := (plus_cost _ _).trans ((term_count _ _).trans (by rw [sz]; decide +kernel))
  have r : V.card ≤ 45 := (plus_cost _ _).trans ((term_count _ _).trans (by rw [sz]; decide +kernel))
  have j : (blocked S b q h).card ≤ W.card + (U ∪ V).card := card_le_card_sdiff_add_card
  have u := card_union_le U V
  have cost := edge_residual (b:=b) (t₀:=t₀) (y₀:=y₀) (W:=W) sz big small (by
    intro s hs
    obtain ⟨mem,miss⟩ := mem_sdiff.mp hs
    obtain ⟨t,ht,y,hy,eq,_,diff,ed⟩ := edges s (mem_filter.mp mem).1
    obtain ⟨hy',no⟩ := mem_sdiff.mp hy
    have shift : ¬ 2*h ∣ s+b-(-5*q+h) := (mem_filter.mp mem).2
    rw [eq] at shift
    exact ⟨y,t,eq,ed,remaining i sp o off k fs sz dis hb ht hy' no diff shift
      (fun e => miss (mem_union_left _ (plus_mem e (by omega))))
      (fun e => miss (mem_union_right _ (plus_mem e (by omega))))⟩)
  omega

private theorem edge_contradiction (i : Incidence J T Y a c) (sp : Halves J A B p g)
    (o : Outside T p g) (off : ∀ v ∈ Y, ¬ 2*g ∣ v-(9*p+g)) : False := by
  obtain ⟨h,q,D,E,k,big,ord,small⟩ := i.subdivide sp
  obtain ⟨F,fs,sz,dis⟩ := get9 i.unit (i.source.sub (k.left.trans sp.left)) (by omega)
  obtain ⟨u,hu,v,hv,ne⟩ := i.two_outside sp o k
  have c8 : (terms F (-8)).card ≤ 9 := (term_count _ _).trans (by rw [sz]; decide +kernel)
  have c9 : (terms F 9).card ≤ 1 := (term_count _ _).trans (by rw [sz]; decide +kernel)
  have ly := i.ly
  have lt := i.lt
  have y : Y.card ≤ (Y \ terms F 9).card + (terms F 9).card := card_le_card_sdiff_add_card
  obtain ⟨t₀,_,y₀,_,S,lb,edges⟩ := edge_sums T (Y \ terms F 9) ∅ (terms F (-8))
    (card_pos.mp (by omega)) (card_pos.mp (by omega))
  rw [card_empty] at lb
  have bu := blocked_cost i sp o off k (by omega) small fs sz dis hu edges
  have bv := blocked_cost i sp o off k (by omega) small fs sz dis hv edges
  have sub : S ⊆ blocked S u q h ∪ blocked S v q h := by
    intro s hs
    by_cases x : 2*h ∣ s+u-(-5*q+h)
    · apply mem_union_right
      refine mem_filter.mpr ⟨hs,fun z => ne ?_⟩
      refine transfer_dvd (dvd_sub z x) ?_
      ring
    exact mem_union_left _ (mem_filter.mpr ⟨hs,x⟩)
  have ub := (card_le_card sub).trans (card_union_le _ _)
  have sum := i.sum
  have cnt := sp.sum
  have cnt' := k.sum
  have upper := (i.child_size sp.flip).2
  omega

theorem Incidence.impossible (i : Incidence J T Y a c) (sep : Separated J T) : False := by
  obtain ⟨s,r,base,out⟩ := sep
  have large := i.lj
  obtain ⟨g,fine,p,hp,A,B,sp,_⟩ := split_finer (show Same J s r from base) (by omega)
  have o : Outside T p g := fun t ht d => out _ ht (dvd_link (fine.trans d) (base _ hp))
  rcases i.orient sp o with h|h
  · exact edge_contradiction i sp o h
  · exact edge_contradiction i sp.flip o.flip h

end Small963

open Finset
namespace Small963
variable {C R O N A B D : Finset ℤ} {a p g w y : ℤ}

theorem nine_drop (t : Carries R N 12 9) (many : 352 < N.card) : AtMost R 11 := by
  intro F fs sz dis
  have v := (card_le_card (t F fs sz dis)).trans (term_count _ _)
  rw [sz,show ways (11+1) 9 = 352 by decide +kernel] at v
  omega

private theorem nine_child (oa : Odd a) (s : Same R a 16) (rep : Carries R N 11 9)
    (sp : Halves R A B p g) (big : 208 < A.card) (other : 56 < B.card)
    (hy : y ∈ N) : 2*g ∣ y-9*p := by
  obtain ⟨F,fs,sz,dis⟩ := get10 oa (s.sub sp.left) big
  by_cases e : y ∈ terms F 9
  · exact term_mod (sp.first.sub fs) e
  have sub : B ⊆ shifts F 9 y := fun _ hw =>
    (shift_hit (rep.add oa s sp fs sz (by decide) dis hw hy)).resolve_left e
  have b := (card_le_card sub).trans (shifts_size _ _ _)
  rw [sz,show ways 10 (9+1) + ways 10 (9-1) = 56 by decide +kernel] at b
  omega

theorem nine_source (oa : Odd a) (s : Same R a 16) (dim : AtMost R 11)
    (rep : Carries R N 11 9) (ne : N.Nonempty) : R.card ≤ 624 := by
  by_contra big
  obtain ⟨g,_,p,_,A,B,sp,_⟩ := split_finer s (by omega)
  have da := lower oa s dim (by decide) sp.left sp.right sp.ne' sp.sep
  have db := lower oa s dim (by decide) sp.right sp.left sp.ne sp.flip.sep
  have ca := unit10 oa (s.sub sp.left) da
  have cb := unit10 oa (s.sub sp.right) db
  have cnt := sp.sum
  obtain ⟨y,hy⟩ := ne
  have u := nine_child oa s rep sp (by omega) (by omega) hy
  have v := nine_child oa s rep sp.flip (by omega) (by omega) hy
  exact half_miss sp.nz (dvd_link v (nine_swap p g)) u

theorem previous_large (oa : Odd a) (s : Same R a 16) (dim : AtMost R 12)
    (rep : Carries R N 12 9) (large : 832 < R.card) (ne : N.Nonempty) :
    R.card + N.card ≤ 1196 := by
  obtain ⟨g,_,p,_,A,B,sp,ba⟩ := split_finer s (by omega)
  have da := lower oa s dim (by decide) sp.left sp.right sp.ne' sp.sep
  have ca := unit11 oa (s.sub sp.left) da
  have sum := sp.sum
  obtain ⟨F,fs,sz,dis⟩ := exists_of_cap (k:=5) oa (s.sub sp.left) (by decide) (by norm_num; omega)
  obtain ⟨L,H,l,h,cnt,away,hard⟩ := filter_pair N (9*p+g) (2*g)
  have q := rep.direct oa s sp (by decide) l away
  have un : L.card ≤ 66 := (card_le_card (q _ fs sz dis)).trans
    ((term_count _ _).trans (by rw [sz]; decide +kernel))
  by_cases hn : H.Nonempty
  · have := shifted_corner oa s rep sp fs sz dis h hard hn
    omega
  rw [not_nonempty_iff_eq_empty.mp hn,card_empty] at cnt
  have pos := card_pos.mpr ne
  have nl := card_pos.mp (show 0 < L.card by omega)
  have cb := nine_source oa (s.sub sp.left) da q nl
  obtain ⟨y,hy⟩ := nl
  have := other_side oa s rep sp (by omega) (l hy) (away _ hy)
  omega

theorem previous_cover (oa : Odd a) (dim : AtMost C 12) (r : R ⊆ C) (o : O ⊆ C)
    (n : N ⊆ C) (sr : Same R a 32) (so : Same O (a+16) 32) (sn : Same N (9*a) 32) :
    Intercepts R O N := by
  intro F fs sz dis t ht y hy
  have f := sr.sub fs
  have opp := so t ht
  have prev := sn y hy
  have md : Same (insert t F) a 16 := by
    intro z hz
    rcases mem_insert.mp hz with rfl|e
    · omega
    · exact f.mod16 _ e
  have wd : t ∉ F := by intro e; have := f _ e; omega
  have sz' : (insert t F).card = 12 := by rw [card_insert_of_notMem wd,sz]
  have dis' := extend oa md (subset_insert t F) (mem_insert_self _ _) f
    (by omega) (by omega) dis
  have op : 16 ∣ y-(a+8) := by rw [Int.odd_iff] at oa; omega
  have h := forced_twelve oa dim (insert_subset_iff.mpr ⟨o ht,fs.trans r⟩) md sz' dis' (n hy) op
  rw [Int.odd_iff] at oa
  rcases mem_union.mp h with z|z
  · rcases term_insert z with e|e|e
    · have := term_mod f e
      norm_num at this
      omega
    · exact Or.inr (Or.inl e)
    · exact Or.inr (Or.inr e)
  · rcases term_insert z with e|e|e
    · exact Or.inl e
    · have := term_mod f e
      norm_num at this
      omega
    · have := term_mod f e
      norm_num at this
      omega

end Small963

open Finset
namespace Small963
variable {C R P N A B H : Finset ℤ} {a p g : ℤ}

theorem three_classes (oa : Odd a) (dim : AtMost C 12)
    (r : R ⊆ C) (p : P ⊆ C) (n : N ⊆ C)
    (sr : Same R a 32) (sp : Same P (-7*a) 32) (sn : Same N (9*a) 32)
    (pn : P.Nonempty) (nn : N.Nonempty) : R.card + P.card + N.card ≤ 2048 := by
  have op : Odd (-7*a) := by rw [Int.odd_iff] at oa ⊢; omega
  have on : Odd (9*a) := by rw [Int.odd_iff] at oa ⊢; omega
  have mop : Same P (9*a+16) 32 := sp.center (by rw [Int.odd_iff] at oa; omega)
  have mon : Same N (-7*a+16) 32 := sn.center (by rw [Int.odd_iff] at oa; omega)
  have nr : Same R (-7*(9*a)) 32 := sr.center (by omega)
  have pr : Same R (9*(-7*a)) 32 := sr.center (by omega)
  have dp := opposite_drop op dim p n sp mon nn
  have dn := opposite_drop on dim n p sn mop pn
  have cp := unit11 op sp.mod16 dp
  have cn := unit11 on sn.mod16 dn
  have nine := one_residue oa dim r n sr sn (Or.inr rfl)
  by_cases big : 832 < R.card
  · have := previous_large oa sr.mod16 (at_most_sub dim r) nine big nn
    omega
  by_contra too_many
  by_cases large : 416 < N.card
  · have := (estimate_opposites on dim n p r sn mop nr large (by omega)).first
    omega
  have dr := nine_drop nine (by omega)
  have cov := previous_cover op dim p n r sp mon pr
  have i : Incidence P N R (-7*a) a := ⟨op,oa,sp.mod16,sr.mod16,dp,dr,
    by omega,by omega,by omega,by omega,cov⟩
  exact i.impossible ⟨-7*a,32,sp,by intro z hz; have := mon z hz; omega⟩

theorem side_cover (oa : Odd a) (s : Same R a 16) (rep : Carries R P 12 (-7))
    (sp : Halves R A B p g) (h : H ⊆ P) (hard : Same H (-7*p+g) (2*g)) :
    Intercepts A B H := by
  intro F fs sz dis t ht y hy
  have e := rep.add oa s sp fs sz (by decide) dis ht (h hy)
  exact Or.inr ((term_insert e).resolve_left
    (fun z => half_miss sp.nz (hard _ hy) (term_mod (sp.first.sub fs) z)))

theorem two_adjacent (oa : Odd a) (dim : AtMost C 12) (r : R ⊆ C) (pr : P ⊆ C)
    (sr : Same R a 32) (ps : Same P (-7*a) 32) (large : 1024 < R.card) :
    R.card + P.card ≤ 2048 := by
  have op : Odd (-7*a) := by rw [Int.odd_iff] at oa ⊢; omega
  have rel : Same R (9*(-7*a)) 32 := sr.center (by omega)
  have dp := nine_drop (one_residue op dim pr r ps rel (Or.inr rfl)) (by omega)
  have pc := unit11 op ps.mod16 dp
  have rep := one_residue oa dim r pr sr ps (Or.inl rfl)
  have s := sr.mod16
  have dr := at_most_sub dim r
  obtain ⟨g,_,p,_,A,B,sp,ba⟩ := split_finer s (by omega)
  have da := lower oa s dr (by decide) sp.left sp.right sp.ne' sp.sep
  have db := lower oa s dr (by decide) sp.right sp.left sp.ne sp.flip.sep
  have ca := unit11 oa (s.sub sp.left) da
  have sum := sp.sum
  obtain ⟨L,H,l,h,cnt,away,hard⟩ := filter_pair P (-7*p+g) (2*g)
  have t := rep.direct oa s sp (by decide) l away
  have ea := pure_estimate oa (s.sub sp.left) da (by omega) t
  by_contra excess
  have sharpA := ea.high (by omega)
  by_cases wide : 512 < B.card
  · have u := rep.reverse oa s sp (by decide) (by decide) h hard
    have := pure_capacity oa (s.sub sp.right) db wide u
    omega
  have no : L.card = 0 := by
    by_contra nz
    have sep : Separated H L := ⟨-7*p+g,2*g,hard,away⟩
    have dh := lower op ps.mod16 dp (by decide) h l (card_pos.mp (by omega)) sep
    have := unit10 op (ps.mod16.sub h) dh
    omega
  by_cases largeB : 416 < B.card
  · have u := rep.reverse oa s sp (by decide) (by decide) h hard
    have := (pure_estimate oa (s.sub sp.right) db largeB u).first
    omega
  have cov := side_cover oa s rep sp h hard
  have i : Incidence A B H a (-7*a) := ⟨oa,op,s.sub sp.left,ps.mod16.sub h,da,
    at_most_sub dp h,by omega,by omega,by omega,by omega,cov⟩
  exact i.impossible sp.sep

theorem lone_sharp (oa : Odd a) (dim : AtMost C 12)
    (r : R ⊆ C) (p : P ⊆ C) (n : N ⊆ C)
    (sr : Same R a 32) (sp : Same P (-7*a) 32) (sn : Same N (9*a) 32)
    (large : 1024 < R.card) : R.card + P.card + N.card ≤ 2048 := by
  rcases N.eq_empty_or_nonempty with z|ne
  · rw [z,card_empty,add_zero]
    exact two_adjacent oa dim r p sr sp large
  have op : Odd (-7*a) := by rw [Int.odd_iff] at oa ⊢; omega
  have mon : Same N (-7*a+16) 32 := sn.center (by rw [Int.odd_iff] at oa; omega)
  have dp := opposite_drop op dim p n sp mon ne
  have cp := unit11 op sp.mod16 dp
  have nine := one_residue oa dim r n sr sn (Or.inr rfl)
  have := previous_large oa sr.mod16 (at_most_sub dim r) nine (by omega) ne
  omega

end Small963

open Finset
namespace Small963
variable {C R P N : Finset ℤ} {a : ℤ}

theorem heavy_neg (oa : Odd a) (s : Same R a 16) (dim : AtMost R 12)
    (r : Carries R P 12 (-7)) (large : 1344 < R.card) :
    R.card + P.card ≤ 2078 := by
  obtain ⟨g,_,b,_,A,B,sp,_⟩ := split_finer s (by omega)
  have da := lower oa s dim (by decide) sp.left sp.right sp.ne' sp.sep
  have db := lower oa s dim (by decide) sp.right sp.left sp.ne sp.flip.sep
  have ca := thirteen_tree (k:=6) oa (s.sub sp.left) (by decide) da
  have cb := thirteen_tree (k:=6) oa (s.sub sp.right) (by decide) db
  norm_num at ca cb
  have sum := sp.sum
  obtain ⟨L,H,l,h,cnt,away,hard⟩ := filter_pair P (-7*b+g) (2*g)
  have d := r.direct oa s sp (by decide) l away
  have e := r.reverse oa s sp (by decide) (by decide) h hard
  have l1 := pure_capacity oa (s.sub sp.left) da (by omega) d
  have l2 := pure_capacity oa (s.sub sp.right) db (by omega) e
  omega

theorem lone12 (oa : Odd a) (dim : AtMost C 12) (r : R ⊆ C) (p : P ⊆ C) (n : N ⊆ C)
    (sr : Same R a 32) (sp : Same P (-7*a) 32) (sn : Same N (9*a) 32)
    (large : 832 < R.card) : R.card + P.card + N.card ≤ 2176 := by
  have op : Odd (-7*a) := by rw [Int.odd_iff] at oa ⊢; omega
  have rel : Same R (9*(-7*a)) 32 := sr.center (by omega)
  have prev := one_residue op dim p r sp rel (Or.inr rfl)
  have pc : P.card ≤ 832 := by
    by_contra big
    have := nine_count op sp.mod16 prev (by omega)
    omega
  rcases N.eq_empty_or_nonempty with z|ne
  · rw [z,card_empty]
    by_cases big : 1344 < R.card
    · have rep := one_residue oa dim r p sr sp (Or.inl rfl)
      have := heavy_neg oa sr.mod16 (at_most_sub dim r) rep big
      omega
    omega
  have rep := one_residue oa dim r n sr sn (Or.inr rfl)
  have := single_large oa sr.mod16 (at_most_sub dim r) rep large ne
  omega

end Small963

open Finset
namespace Small963
variable {C U V L H X Y O : Finset ℤ} {a : ℤ}

private theorem four_parts (oa : Odd a) (dim : AtMost C 12)
    (u : U ⊆ C) (v : V ⊆ C) (l : L ⊆ C) (h : H ⊆ C)
    (su : Same U a 32) (sv : Same V (a+16) 32)
    (sl : Same L (-7*a) 32) (sh : Same H (9*a) 32)
    (vn : V.Nonempty) (vu : V.card ≤ U.card) (big : 1098 < U.card + V.card) :
    U.card + V.card + (L.card + H.card) ≤ 2197 := by
  have ov : Odd (a+16) := by rw [Int.odd_iff] at oa ⊢; omega
  have oh : Odd (9*a) := by rw [Int.odd_iff] at oa ⊢; omega
  have ou : Same U (a+16+16) 32 := su.center (by omega)
  have ph : Same H (-7*(a+16)) 32 := sh.center (by rw [Int.odd_iff] at oa; omega)
  have pu : Same U (-7*(9*a)) 32 := su.center (by omega)
  have ol : Same L (9*a+16) 32 := sl.center (by rw [Int.odd_iff] at oa; omega)
  have nv : Same V (9*(9*a)) 32 := sv.center (by rw [Int.odd_iff] at oa; omega)
  have du := opposite_drop oa dim u v su sv vn
  have cu := thirteen_tree (k:=6) oa su.mod16 (by decide) du
  norm_num at cu
  have ul : U.card + L.card ≤ 1039 := by
    by_cases many : 286 < V.card
    · have := many_opposites oa dim u v l su sv sl (by omega) many
      omega
    have t := (many_sources oa dim u v l su sv sl (by omega) vn).2 (by omega)
    omega
  by_contra exceed
  have small : V.card ≤ 512 := by
    by_contra b
    have := many_opposites ov dim v u h sv ou ph (by omega) (by omega)
    omega
  rcases L.eq_empty_or_nonempty with z|ne
  · have cr := one_residue oh dim h v sh nv (Or.inr rfl)
    have := single12 oh sh.mod16 (at_most_sub dim h) cr vn small
    rw [z,card_empty] at exceed
    omega
  have := (many_sources oh dim h l u sh ol pu (by omega) ne).1
  omega

theorem next_split {p : ℤ} (oa : Odd a) (s : Same X a 16)
    (t : Same Y (a+8) 16) (hp : p ∈ X) :
    ∃ L H, L ⊆ Y ∧ H ⊆ Y ∧ Y.card = L.card + H.card ∧
      Same L (-7*p) 32 ∧ Same H (9*p) 32 := by
  have op := s.odd oa hp
  have sp := s p hp
  rw [Int.odd_iff] at op
  have x : Same Y (-7*p) 16 := t.center (by omega)
  obtain ⟨L,H,l,h,eq,u,v⟩ := split_residue x
  exact ⟨L,H,l,h,eq,u,Same.center (g:=32) v (by omega)⟩

theorem wide_half (oa : Odd a) (dim : AtMost C 12) (x : X ⊆ C) (y : Y ⊆ C)
    (s : Same X a 16) (t : Same Y (a+8) 16) (big : 1098 < X.card) :
    X.card + Y.card ≤ 2197 := by
  obtain ⟨b,hb⟩ := card_pos.mp (show 0 < X.card by omega)
  by_cases z : Same X b 32
  · obtain ⟨L,H,l,h,eq,u,v⟩ := next_split oa s t hb
    have := lone12 (s.odd oa hb) dim x (l.trans y) (h.trans y) z u v (by omega)
    omega
  unfold Same at z
  push Not at z
  obtain ⟨q,hq,miss⟩ := z
  obtain ⟨p,hp,U,V,sp,vu⟩ := split_fixed (s.center (s b hb)) hb hq miss
  obtain ⟨L,H,l,h,eq,u,v⟩ := next_split oa s t hp
  have sum := sp.sum
  have := four_parts (s.odd oa hp) dim (sp.left.trans x) (sp.right.trans x)
    (l.trans y) (h.trans y) sp.first sp.second u v sp.ne' vu (by omega)
  omega

theorem class_twelve (oa : Odd a) (dim : AtMost C 12) (c : Same C a 8) :
    C.card ≤ 2197 := by
  obtain ⟨X,Y,x,y,cnt,s,t⟩ := split_residue c
  by_cases h : 1098 < X.card
  · rw [cnt]
    exact wide_half oa dim x y s t h
  by_cases j : 1098 < Y.card
  · have op : Odd (a+8) := by rw [Int.odd_iff] at oa ⊢; omega
    have rev : Same X (a+8+8) 16 := Same.center (g:=16) s (by omega)
    have := wide_half op dim y x t rev j
    omega
  omega

theorem odds12 (ho : ∀ z ∈ O, 0 < z ∧ Odd z) (dim : AtMost O 12) :
    O.card ≤ 4394 :=
  both_signed_classes (m:=2197) ho dim class_twelve

end Small963

open Finset
namespace Small963
variable {C U V L H : Finset ℤ} {a : ℤ}

private theorem full_cycle (oa : Odd a) (dim : AtMost C 12)
    (u : U ⊆ C) (v : V ⊆ C) (l : L ⊆ C) (h : H ⊆ C)
    (su : Same U a 32) (sv : Same V (a+16) 32)
    (sl : Same L (-7*a) 32) (sh : Same H (9*a) 32)
    (vn : V.Nonempty) (ln : L.Nonempty) (vu : V.card ≤ U.card)
    (big : 1024 < U.card + V.card) :
    U.card + V.card + (L.card + H.card) ≤ 2048 := by
  have ov : Odd (a+16) := by rw [Int.odd_iff] at oa ⊢; omega
  have oh : Odd (9*a) := by rw [Int.odd_iff] at oa ⊢; omega
  have ou : Same U (a+16+16) 32 := su.center (by omega)
  have ph : Same H (-7*(a+16)) 32 := sh.center (by rw [Int.odd_iff] at oa; omega)
  have pu : Same U (-7*(9*a)) 32 := su.center (by omega)
  have ol : Same L (9*a+16) 32 := sl.center (by rw [Int.odd_iff] at oa; omega)
  have du := opposite_drop oa dim u v su sv vn
  have dh := opposite_drop oh dim h l sh ol ln
  have cu := unit11 oa su.mod16 du
  have ch := unit11 oh sh.mod16 dh
  by_cases small : V.card ≤ 286
  · have := (many_sources oa dim u v l su sv sl (by omega) vn).2 (by omega)
    omega
  have eu := estimate_opposites oa dim u v l su sv sl (by omega) (by omega)
  by_cases wide : 471 < V.card
  · have ev := estimate_opposites ov dim v u h sv ou ph (by omega) (by omega)
    have := eu.second (by omega)
    have := ev.second wide
    omega
  have cost := eu.high (by omega)
  by_contra high
  by_cases heavy : 286 < L.card
  · have := many_opposites oh dim h l u sh ol pu (by omega) heavy
    omega
  by_cases next : 646 < H.card
  · obtain ⟨k₁,k₂⟩ := many_sources oh dim h l u sh ol pu next ln
    by_cases w : 56 < L.card
    · have := k₂ w
      omega
    omega
  have := eu.third (by omega)
  omega

theorem cycle (oa : Odd a) (dim : AtMost C 12)
    (u : U ⊆ C) (v : V ⊆ C) (l : L ⊆ C) (h : H ⊆ C)
    (su : Same U a 32) (sv : Same V (a+16) 32)
    (sl : Same L (-7*a) 32) (sh : Same H (9*a) 32)
    (vn : V.Nonempty) (vu : V.card ≤ U.card) (big : 1024 < U.card + V.card) :
    U.card + V.card + (L.card + H.card) ≤ 2048 := by
  rcases L.eq_empty_or_nonempty with z|ln
  · have un := card_pos.mp ((card_pos.mpr vn).trans_le vu)
    have oh : Odd (9*a) := by rw [Int.odd_iff] at oa ⊢; omega
    have pu : Same U (-7*(9*a)) 32 := su.center (by omega)
    have nv : Same V (9*(9*a)) 32 := sv.center (by rw [Int.odd_iff] at oa; omega)
    have := three_classes oh dim h u v sh pu nv un vn
    rw [z,card_empty]
    omega
  exact full_cycle oa dim u v l h su sv sl sh vn ln vu big

end Small963

open Finset
namespace Small963

variable {a g : ℤ} {X U V Y H L : Finset ℤ}

private theorem easy_32 (oa : Odd a) (y16 : Same Y (a+8) 16) (u32 : Same U a 32)
    (u : U ⊆ X) (inv : Full Y X)
    (hh : H ⊆ Y) (ll : L ⊆ Y) (hard : Same H (-7*a+16) 32)
    (light : ∀ z ∈ L, ¬ (32 : ℤ) ∣ z-(-7*a+16))
    (bu : 256 < U.card) (bh : 256 < H.card) : L.card ≤ 56 := by
  by_contra! big
  have ob : Odd (a+8) := by rw [Int.odd_iff] at oa ⊢; omega
  have ch : Charged H U := by
    apply force_charge (a := -7*a+16) (g := 16) ob y16 inv hh ll hard _ (by decide) big u
    · intro z hz
      have := u32 z hz
      rw [Int.odd_iff] at oa
      omega
    · intro z hz
      have := light z hz
      have := y16 z (ll hz)
      rw [Int.odd_iff] at oa
      omega
  have := charged_limit ob (y16.sub hh) (by omega) ch
  omega

private theorem easy_deep (oa : Odd a) (wide : 32 ∣ g) (x32 : Same X a 32)
    (y16 : Same Y (a+8) 16) (fwd : Full X Y) (inv : Full Y X)
    (hh : H ⊆ Y) (ll : L ⊆ Y) (hard : Same H (-7*a+g) (2*g))
    (light : ∀ z ∈ L, ¬ 2*g ∣ z-(-7*a+g)) (bx : 512 < X.card) (bh : 256 < H.card)
    (D : Finset ℤ) (ds : D ⊆ X) (sz : D.card = 11) (dis : AddDissociated (D : Set ℤ)) :
    L.card ≤ 66 := by
  by_contra! big
  have ob : Odd (a+8) := by rw [Int.odd_iff] at oa ⊢; omega
  have d9 : (terms D 9).card ≤ 66 := (term_count D 9).trans (by rw [sz]; decide +kernel)
  have no : ¬ L ⊆ terms D 9 := fun sub => (by have := card_le_card sub; omega)
  obtain ⟨y,hy,ny⟩ := not_subset.mp no
  have z := (mem_union.mp (fwd D ds sz dis (ll hy))).resolve_right ny
  have ey : (32 : ℤ) ∣ y-(-7*a) := term_mod (x32.sub ds) z
  obtain ⟨E,es,ce,de⟩ := ten_exists ob (y16.sub hh) (by omega)
  have cover := full_add ob y16 inv (es.trans hh) (ll hy) (hard.sub es) (light y hy) ce de
  have enn : y ∉ E := fun h => light _ hy (hard _ (es h))
  have cs : (insert y E).card = 11 := by rw [card_insert_of_notMem enn,ce]
  have sm : Same (insert y E) (-7*a) 32 := by
    intro v hv
    rcases mem_insert.mp hv with rfl | m
    · exact ey
    have r := hard v (es m)
    have w := (wide.trans (dvd_mul_left g 2)).trans r
    omega
  have all : X ⊆ terms (insert y E) 9 := by
    intro x hx
    rcases mem_union.mp (cover hx) with t | t
    · have := term_mod sm t
      have := x32 x hx
      rw [Int.odd_iff] at oa
      omega
    exact t
  have bd : X.card ≤ 66 := (card_le_card all).trans
    ((term_count _ _).trans (by rw [cs]; decide +kernel))
  omega

theorem small_light (oa : Odd a) (shape : g = 16 ∨ 32 ∣ g) (split : Halves X U V a g)
    (x16 : Same X a 16) (y16 : Same Y (a+8) 16) (fwd : Full X Y) (inv : Full Y X)
    (hh : H ⊆ Y) (ll : L ⊆ Y) (hard : Same H (-7*a+g) (2*g))
    (light : ∀ z ∈ L, ¬ 2*g ∣ z-(-7*a+g))
    (bx : 512 < X.card) (bu : 256 < U.card) (bh : 256 < H.card) :
    L.card ≤ 66 := by
  rcases shape with rfl | wide
  · exact (easy_32 oa y16 split.first split.left inv hh ll hard light bu bh).trans (by decide)
  obtain ⟨E,es,sz,dis⟩ := ten_exists oa (x16.sub split.left) (by omega)
  obtain ⟨v,hv⟩ := split.ne'
  have miss := half_miss split.nz (split.second v hv)
  have d := es.trans split.left
  have nv : v ∉ E := fun hz => miss (split.first v (es hz))
  apply easy_deep oa wide (split.base.weaken wide) y16 fwd inv hh ll hard light bx bh
    (insert v E) (insert_subset_iff.mpr ⟨split.right hv,d⟩) (by rw [card_insert_of_notMem nv,sz])
  exact extend oa x16 d (split.right hv) (split.first.sub es) miss (by omega) dis

end Small963

open Finset
namespace Small963

variable {a g : ℤ} {X Y H L U V C : Finset ℤ}

private theorem big_fiber (oa : Odd a) (mg : 16 ∣ g) (sp : Halves X U V a g)
    (c : Same X a 16) (fwd : Full X Y) (hard : Same H (-7*a+g) (2*g)) (hy : H ⊆ Y)
    (d : AtMost U 10) (bh : 256 < H.card)
    (extra : 288 < U.card) : X.card + H.card ≤ 932 := by
  obtain ⟨h,fine,p,hp,A,T,k,small⟩ := split_finer sp.first (by omega)
  have cu := c.sub sp.left
  have da := lower oa cu d (by decide) k.left k.right k.ne' k.sep
  have ha := seven_tree (k := 5) oa (cu.sub k.left) (by decide) da
  norm_num at ha
  have count := k.sum
  have bt : 55 < T.card := by omega
  have exist : ∃ F ⊆ A, F.card = 9 ∧ AddDissociated (F : Set ℤ) := by
    by_contra! no
    have ca := cap (k := 8) oa (cu.sub k.left) no (by decide)
    norm_num at ca
    omega
  obtain ⟨F,fs,sz,dis⟩ := exist
  have ff := k.first.sub fs
  have miss (v) (hv : v ∈ V) : ¬ 2*g ∣ v-p := by
    intro e
    apply half_miss sp.nz (sp.second v hv)
    refine transfer_dvd (dvd_add e (sp.first p hp)) ?_
    ring
  have bd := last_count fine miss ff k.second sz bt sp.ne' bh (by
    intro v hv y hz u hu
    have inU := fs.trans k.left
    have ku := half_miss k.nz (k.second u hu)
    have ext := extend oa cu inU (k.right hu) ff ku (by omega) dis
    have nu : u ∉ F := fun h => ku (ff _ h)
    have ten : (insert u F).card = 10 := by rw [card_insert_of_notMem nu,sz]
    have eu := insert_subset_iff.mpr ⟨k.right hu,inU⟩
    have ev := sp.second v hv
    have dd := sp.first.sub eu
    have fy := full_add oa c fwd (eu.trans sp.left) (sp.right hv)
      dd (half_miss sp.nz ev) ten ext (hy hz)
    exact force_outer oa mg sp.nz dd ev (hard _ hz) fy)
  have := sp.sum
  omega

private theorem heavy_count (oa : Odd a) (shape : g = 16 ∨ 32 ∣ g)
    (sp : Halves X U V a g) (vu : V.card ≤ U.card)
    (c : Same X a 16) (s : Same Y (a+8) 16) (dim : AtMost X 11)
    (fwd : Full X Y) (inv : Full Y X) (bx : 512 < X.card) :
    X.card + Y.card ≤ 1024 := by
  have mg : 16 ∣ g := by omega
  have du := lower oa c dim (by decide) sp.left sp.right sp.ne' sp.sep
  have cu := c.sub sp.left
  have capu := seven_tree (k := 6) oa cu (by decide) du
  norm_num at capu
  have size := sp.sum
  have bu : 256 < U.card := by omega
  have bv : 56 < V.card := by omega
  let test := fun y => 2*g ∣ y-(-7*a+g)
  let H := Y.filter test
  let L := Y.filter (fun y => ¬ test y)
  have cnt : H.card + L.card = Y.card := card_filter_add_card_filter_not _
  have hy : H ⊆ Y := filter_subset _ _
  have ly : L ⊆ Y := filter_subset _ _
  have hard : Same H (-7*a+g) (2*g) := fun _ hz => (mem_filter.mp hz).2
  have light : ∀ z ∈ L, ¬ 2*g ∣ z-(-7*a+g) := fun _ hz => (mem_filter.mp hz).2
  have CL := force_charge oa c fwd sp.left sp.right sp.first sp.second sp.nz bv ly light
  have cl : U.card + L.card ≤ 512 :=
    capacity (k := 9) oa cu (by decide) (by norm_num; omega) du CL
  have non (z) (hz : z ∈ H) : ¬ 2*g ∣ z-(-7*(a+g)+g) := by
    intro e
    apply half_miss sp.nz (hard z hz)
    refine transfer_dvd (dvd_sub e (dvd_mul_of_dvd_left (dvd_refl (2*g)) 3)) ?_
    ring
  have ch := force_charge oa c fwd sp.right sp.left sp.flip.first sp.flip.second sp.nz
    (by omega) hy non
  by_cases v : 256 < V.card
  · have dv := lower oa c dim (by decide) sp.right sp.left sp.ne sp.flip.sep
    have cv : V.card + H.card ≤ 512 :=
      capacity (k := 9) oa (c.sub sp.right) (by decide) (by norm_num; omega) dv ch
    omega
  by_cases bh : 256 < H.card
  · have vlim : V.card ≤ 224 := by
      by_contra! bad
      have := charged_limit oa (c.sub sp.right) bad ch
      omega
    have li := small_light oa shape sp c s fwd inv hy ly hard light bx bu bh
    have b := big_fiber oa mg sp c fwd hard hy du bh (by omega)
    omega
  omega

theorem heavy_eleven (oa : Odd a) (x : X ⊆ C) (y : Y ⊆ C)
    (c : Same X a 16) (o : Same Y (a+8) 16) (dim : AtMost C 11)
    (bx : 512 < X.card) : X.card + Y.card ≤ 1024 := by
  obtain ⟨g,shape,p,hp,U,V,sp,vu⟩ := split_unit c (by omega)
  have cp := c p hp
  have op : Odd p := by rw [Int.odd_iff] at oa ⊢; omega
  have ox : Odd (p+8) := by rw [Int.odd_iff] at op ⊢; omega
  have xp := c.center cp
  have yp : Same Y (p+8) 16 := o.center (by omega)
  have fwd := full_of_dimension op x y xp yp dim
  have inv := full_of_dimension ox y x yp (xp.center (by omega)) dim
  exact heavy_count op shape sp vu xp yp (fun D hd => dim D (hd.trans x)) fwd inv bx

end Small963

open Finset
namespace Small963

variable {C O : Finset ℤ} {a : ℤ}

/-- One class modulo eight, allowing either sign. -/
theorem class_eleven (oa : Odd a) (dim : AtMost C 11)
    (same : ∀ z ∈ C, 8 ∣ z - a) : C.card ≤ 1024 := by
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
  by_cases h : 512 < X.card
  · exact card ▸ heavy_eleven oa x y p q dim h
  by_cases g : 512 < Y.card
  · have o : Odd (a + 8) := by rw [Int.odd_iff] at oa ⊢; omega
    have t := heavy_eleven o y x q (by intro z hz; have := p z hz; omega) dim g
    omega
  omega


theorem odd_eleven (ho : ∀ z ∈ O, 0 < z ∧ Odd z) (dim : AtMost O 11) :
    O.card ≤ 2048 := by
  obtain ⟨C,card,ha,hd⟩ := oriented ho dim
  let X := C.filter (fun z => 8 ∣ z-1)
  let Y := C.filter (fun z => ¬ 8 ∣ z-1)
  have ex : X.card + Y.card = C.card := card_filter_add_card_filter_not _
  have subX : X ⊆ C := filter_subset _ _
  have subY : Y ⊆ C := filter_subset _ _
  have dx : AtMost X 11 := fun D ds => hd D (ds.trans subX)
  have dy : AtMost Y 11 := fun D ds => hd D (ds.trans subY)
  have bx := class_eleven (a := 1) (by decide) dx (fun z hz => (mem_filter.mp hz).2)
  have by' := class_eleven (a := 5) (by decide) dy (by
    intro z hz
    have e : ¬ 8 ∣ z - 1 := (mem_filter.mp hz).2
    have := ha z (subY hz)
    omega)
  omega

theorem odd_range {d : ℕ} (ld : 1 ≤ d) (ud : d ≤ 11) (ho : ∀ z ∈ O, 0 < z ∧ Odd z)
    (dim : AtMost O d) : O.card ≤ 2 ^ d := by
  by_cases small : d ≤ 10
  · exact odd_bound ld small ho dim
  have e : d = 11 := by omega
  subst d
  exact odd_eleven ho dim

end Small963

open Finset
namespace Small963
variable {C X Y O : Finset ℤ} {a : ℤ}

theorem sharp_half (oa : Odd a) (dim : AtMost C 12) (x : X ⊆ C) (y : Y ⊆ C)
    (s : Same X a 16) (t : Same Y (a+8) 16) (big : 1024 < X.card) :
    X.card + Y.card ≤ 2048 := by
  obtain ⟨b,hb⟩ := card_pos.mp (show 0 < X.card by omega)
  by_cases z : Same X b 32
  · obtain ⟨L,H,l,h,eq,u,v⟩ := next_split oa s t hb
    have := lone_sharp (s.odd oa hb) dim x (l.trans y) (h.trans y) z u v (by omega)
    omega
  unfold Same at z
  push Not at z
  obtain ⟨q,hq,miss⟩ := z
  obtain ⟨p,hp,U,V,sp,vu⟩ := split_fixed (s.center (s b hb)) hb hq miss
  obtain ⟨L,H,l,h,eq,u,v⟩ := next_split oa s t hp
  have sum := sp.sum
  have := cycle (s.odd oa hp) dim (sp.left.trans x) (sp.right.trans x)
    (l.trans y) (h.trans y) sp.first sp.second u v sp.ne' vu (by omega)
  omega

theorem sharp_class_twelve (oa : Odd a) (dim : AtMost C 12) (c : Same C a 8) :
    C.card ≤ 2048 := by
  obtain ⟨X,Y,x,y,cnt,s,t⟩ := split_residue c
  by_cases h : 1024 < X.card
  · rw [cnt]
    exact sharp_half oa dim x y s t h
  by_cases j : 1024 < Y.card
  · have op : Odd (a+8) := by rw [Int.odd_iff] at oa ⊢; omega
    have rev : Same X (a+8+8) 16 := Same.center (g:=16) s (by omega)
    have := sharp_half op dim y x t rev j
    omega
  omega

theorem odd_twelve (ho : ∀ z ∈ O, 0 < z ∧ Odd z) (dim : AtMost O 12) :
    O.card ≤ 4096 :=
  both_signed_classes (m:=2048) ho dim sharp_class_twelve

theorem odd_range_twelve {d : ℕ} (ld : 1 ≤ d) (ud : d ≤ 12)
    (ho : ∀ z ∈ O, 0 < z ∧ Odd z) (dim : AtMost O d) : O.card ≤ 2 ^ d := by
  by_cases small : d ≤ 11
  · exact odd_range ld small ho dim
  have e : d = 12 := by omega
  subst d
  exact odd_twelve ho dim

end Small963

theorem OMA.solution : OMA.R_Erdos963_erdos_963_variants_positive_R1_H2_R1.H1 := by
  intro k hk small O ho hd
  exact Small963.odd_range_twelve (by omega) small ho hd
