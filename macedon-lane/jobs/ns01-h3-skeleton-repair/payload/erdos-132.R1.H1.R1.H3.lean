import OMAReductions.R_erdos_132_R1_H1_R1

/-!
# Proof draft — step `erdos-132.R1.H1.R1.H3` (NS-01, lemma production wave 1)

Extremal convex polygons and one or two extra points: the third hypothesis
of JamesSlash's reduction `erdos-132.R1.H1.R1` (PR #19080, merged
2026-11-28). The parent file's docstring records the mathematics: H3
follows from Altman's equality case for odd h, Fishburn's classification
for even h ≥ 8 (Comput. Geom. 5 (1995), Theorems 1 and 2), and reflection
lemmas for regular polygons.

STATUS: production draft. The counting engine
(`card_filter_le_of_fiber_le`, `odd_clause_of_counting`) and both clause
assemblies are proved. The `fiber_le_two` obligation is decomposed: the pure
two-circle geometry is `circle_fiber_le_two` (full proof attempt, see the
UNVERIFIED flag there — written with no compile access, INC-062 pending, and
NOT verified until the queue checker passes it), and the classification
inputs are isolated as the precise sorry-lemmas `concyclic_of_extremal_odd`
and `center_radius_not_mem`. The remaining sorries are the classification
inputs, the reflection argument (`no_boundary_odd`), and the even-clause
analysis (`even_rare`, `even_new`); see PROOF_STRATEGY.md.
Nothing in this file is ship-ready until every `sorry` is discharged and
the checker + axiom audit pass on the exact bytes.
-/

open scoped Classical
open OMA.S_erdos_132 (pairMultiplicity rareDistances)

namespace OMA.ExtremalConvex

abbrev Pt := EuclideanSpace ℝ (Fin 2)

/-- Counting engine: if every "old" distance value is taken by at most two
points of `C` (as a distance from `x`), then at most `2 * D.card` points of
`C` are at an old distance from `x`. Pure Finset counting; no geometry. -/
lemma card_filter_le_of_fiber_le {C : Finset Pt} {x : Pt} {D : Finset ℝ}
    (hpre : ∀ d ∈ D, (C.filter (fun c => dist x c = d)).card ≤ 2) :
    (C.filter (fun c => dist x c ∈ D)).card ≤ 2 * D.card := by
  classical
  have hsub : C.filter (fun c => dist x c ∈ D) ⊆
      D.biUnion (fun d => C.filter (fun c => dist x c = d)) := by
    intro c hc
    have hc' := Finset.mem_filter.mp hc
    exact Finset.mem_biUnion.mpr ⟨dist x c, hc'.2, Finset.mem_filter.mpr ⟨hc'.1, rfl⟩⟩
  calc (C.filter (fun c => dist x c ∈ D)).card
      ≤ (D.biUnion (fun d => C.filter (fun c => dist x c = d))).card :=
        Finset.card_le_card hsub
    _ ≤ ∑ d ∈ D, (C.filter (fun c => dist x c = d)).card := Finset.card_biUnion_le
    _ ≤ ∑ _d ∈ D, 2 := Finset.sum_le_sum hpre
    _ = 2 * D.card := by simp [Finset.sum_const, nsmul_eq_mul, mul_comm]

/-- Odd-clause counting assembly. With the fiber bound in force and
`|D(C)| ≤ |C| / 2` for odd `|C|`, at most `|C| - 1` points of `C` are at an
old distance from `x`; the boundary case `old = |C| - 1` is the only way
to fall short of two new-distance points, and it is excluded by the
geometric input `hsharp`. -/
lemma odd_clause_of_counting {C : Finset Pt} {x : Pt}
    (hD : (C.offDiag.image (fun p => dist p.1 p.2)).card ≤ C.card / 2)
    (hodd : Odd C.card)
    (hpre : ∀ d ∈ C.offDiag.image (fun p => dist p.1 p.2),
      (C.filter (fun c => dist x c = d)).card ≤ 2)
    (hsharp : (C.filter (fun c => dist x c ∈
      C.offDiag.image (fun p => dist p.1 p.2))).card ≠ C.card - 1) :
    2 ≤ (C.filter (fun c => dist x c ∉
      C.offDiag.image (fun p => dist p.1 p.2))).card := by
  classical
  have hold := card_filter_le_of_fiber_le (C := C) (x := x)
    (D := C.offDiag.image (fun p => dist p.1 p.2)) hpre
  have hsplit : (C.filter (fun c => dist x c ∈
        C.offDiag.image (fun p => dist p.1 p.2))).card
      + (C.filter (fun c => dist x c ∉
        C.offDiag.image (fun p => dist p.1 p.2))).card = C.card :=
    Finset.card_filter_add_card_filter_not (fun c => dist x c ∈
      C.offDiag.image (fun p => dist p.1 p.2))
  obtain ⟨k, hk⟩ := hodd
  omega

/-- Squared distance in coordinates (copied from the compiled sibling H1 file). -/
private lemma dist_sq_eq (p q : Pt) :
    dist p q ^ 2 = (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two]
  simp only [Real.dist_eq, sq_abs]

/-- A point of the plane is determined by its two coordinates (copied from H1). -/
private lemma pt_ext {p q : Pt} (h0 : p 0 = q 0) (h1 : p 1 = q 1) : p = q := by
  ext i
  fin_cases i
  · exact h0
  · exact h1

/-- A quadratic with nonzero leading coefficient has at most two roots:
three distinct roots are impossible. -/
private lemma quadratic_three_roots {A B C t₁ t₂ t₃ : ℝ} (hA : A ≠ 0)
    (h1 : A * t₁ ^ 2 + B * t₁ + C = 0)
    (h2 : A * t₂ ^ 2 + B * t₂ + C = 0)
    (h3 : A * t₃ ^ 2 + B * t₃ + C = 0)
    (h12 : t₁ ≠ t₂) (h13 : t₁ ≠ t₃) (h23 : t₂ ≠ t₃) : False := by
  have e12 : A * (t₁ + t₂) + B = 0 := by
    have hsub : (t₁ - t₂) * (A * (t₁ + t₂) + B) = 0 := by
      linear_combination h1 - h2
    rcases mul_eq_zero.mp hsub with h | h
    · exact absurd (sub_eq_zero.mp h) h12
    · exact h
  have e13 : A * (t₁ + t₃) + B = 0 := by
    have hsub : (t₁ - t₃) * (A * (t₁ + t₃) + B) = 0 := by
      linear_combination h1 - h3
    rcases mul_eq_zero.mp hsub with h | h
    · exact absurd (sub_eq_zero.mp h) h13
    · exact h
  have h23' : A * (t₂ - t₃) = 0 := by linear_combination e12 - e13
  have h23eq : t₂ = t₃ := by
    rcases mul_eq_zero.mp h23' with h | h
    · exact absurd h hA
    · exact sub_eq_zero.mp h
  exact h23 h23eq

/-- Pure two-circle lemma (no classification input): points of a set lying on
one circle centred at `o`, seen from a point `x ≠ o`, take each distance
value at most twice. Proof: subtracting the squared-distance equations puts
every fiber point on one line; eliminating one coordinate leaves a quadratic
with nonzero leading coefficient, which has at most two roots.

UNVERIFIED (2026-11-29, re-spawn #2): written with no compile access
(direct builds forbidden, INC-062; queue skeleton compile not yet run).
Must pass the queue checker + axiom audit before any claim is made. -/
lemma circle_fiber_le_two {S : Finset Pt} {o x : Pt} {R d : ℝ}
    (hx : x ≠ o)
    (hS : ∀ c ∈ S, dist o c = R) :
    (S.filter (fun c => dist x c = d)).card ≤ 2 := by
  classical
  -- Step 0: it suffices to rule out three distinct fiber points.
  suffices hthree : ∀ a ∈ S.filter (fun c => dist x c = d),
      ∀ b ∈ S.filter (fun c => dist x c = d),
      ∀ c ∈ S.filter (fun c => dist x c = d),
      a = b ∨ b = c ∨ a = c by
    by_contra hgt
    push_neg at hgt
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp
      (show 1 < (S.filter (fun c => dist x c = d)).card by omega)
    have hcard_erase : 1 < ((S.filter (fun c => dist x c = d)).erase a).card := by
      rw [Finset.card_erase_of_mem ha]; omega
    obtain ⟨b', hb', c, hc, hbc⟩ := Finset.one_lt_card.mp hcard_erase
    rw [Finset.mem_erase] at hb' hc
    rcases hthree a ha b' hb'.2 c hc.2 with h | h | h
    · exact hb'.1 h.symm
    · exact hbc h
    · exact hc.1 h.symm
  -- Step 1: coordinate equations for a fiber point.
  have hcoord : ∀ p ∈ S.filter (fun c => dist x c = d),
      (o 0 - p 0) ^ 2 + (o 1 - p 1) ^ 2 = R ^ 2 ∧
      (x 0 - p 0) ^ 2 + (x 1 - p 1) ^ 2 = d ^ 2 ∧
      2 * p 0 * (x 0 - o 0) + 2 * p 1 * (x 1 - o 1)
        = R ^ 2 - d ^ 2 - o 0 ^ 2 + x 0 ^ 2 - o 1 ^ 2 + x 1 ^ 2 := by
    intro p hp
    rw [Finset.mem_filter] at hp
    have hcirc : (o 0 - p 0) ^ 2 + (o 1 - p 1) ^ 2 = R ^ 2 := by
      rw [← dist_sq_eq o p, hS p hp.1]
    have hdist : (x 0 - p 0) ^ 2 + (x 1 - p 1) ^ 2 = d ^ 2 := by
      rw [← dist_sq_eq x p, hp.2]
    exact ⟨hcirc, hdist, by linear_combination hcirc - hdist⟩
  -- Step 2: the two centres differ in some coordinate.
  have hne : x 0 - o 0 ≠ 0 ∨ x 1 - o 1 ≠ 0 := by
    by_contra hcon
    push_neg at hcon
    have h0 : x 0 = o 0 := sub_eq_zero.mp hcon.1
    have h1 : x 1 = o 1 := sub_eq_zero.mp hcon.2
    exact hx (pt_ext h0 h1)
  intro a ha b hb c hc
  obtain ⟨hacirc, -, halin⟩ := hcoord a ha
  obtain ⟨hbcirc, -, hblin⟩ := hcoord b hb
  obtain ⟨hccirc, -, hclin⟩ := hcoord c hc
  by_contra hcon
  push_neg at hcon
  obtain ⟨hab, hbc, hac⟩ := hcon
  rcases hne with hu0 | hu1
  · -- Case `x 0 ≠ o 0`: the 1-coordinates are three distinct roots of one quadratic.
    have hquad : ∀ p : Pt,
        (o 0 - p 0) ^ 2 + (o 1 - p 1) ^ 2 = R ^ 2 →
        2 * p 0 * (x 0 - o 0) + 2 * p 1 * (x 1 - o 1)
          = R ^ 2 - d ^ 2 - o 0 ^ 2 + x 0 ^ 2 - o 1 ^ 2 + x 1 ^ 2 →
        ((x 0 - o 0) ^ 2 + (x 1 - o 1) ^ 2) * (p 1) ^ 2
          + (-2 * (x 1 - o 1)
              * ((R ^ 2 - d ^ 2 - o 0 ^ 2 + x 0 ^ 2 - o 1 ^ 2 + x 1 ^ 2) / 2
                - o 0 * (x 0 - o 0))
             - 2 * (x 0 - o 0) ^ 2 * o 1) * (p 1)
          + (((R ^ 2 - d ^ 2 - o 0 ^ 2 + x 0 ^ 2 - o 1 ^ 2 + x 1 ^ 2) / 2
              - o 0 * (x 0 - o 0)) ^ 2
             + (x 0 - o 0) ^ 2 * o 1 ^ 2 - R ^ 2 * (x 0 - o 0) ^ 2) = 0 := by
      intro p hcirc hlin
      have hlin2 : p 0 * (x 0 - o 0) + p 1 * (x 1 - o 1)
          = (R ^ 2 - d ^ 2 - o 0 ^ 2 + x 0 ^ 2 - o 1 ^ 2 + x 1 ^ 2) / 2 := by
        linear_combination hlin / 2
      have h1 : (R ^ 2 - d ^ 2 - o 0 ^ 2 + x 0 ^ 2 - o 1 ^ 2 + x 1 ^ 2) / 2
          - p 1 * (x 1 - o 1) - o 0 * (x 0 - o 0)
          = (p 0 - o 0) * (x 0 - o 0) := by
        linear_combination -hlin2
      have hcirc' : (p 0 - o 0) ^ 2 + (p 1 - o 1) ^ 2 = R ^ 2 := by
        linear_combination hcirc
      have hquad0 : ((R ^ 2 - d ^ 2 - o 0 ^ 2 + x 0 ^ 2 - o 1 ^ 2 + x 1 ^ 2) / 2
          - p 1 * (x 1 - o 1) - o 0 * (x 0 - o 0)) ^ 2
          + (x 0 - o 0) ^ 2 * (p 1 - o 1) ^ 2
          = R ^ 2 * (x 0 - o 0) ^ 2 := by
        rw [h1]
        linear_combination (x 0 - o 0) ^ 2 * hcirc'
      linear_combination hquad0
    have hA : (x 0 - o 0) ^ 2 + (x 1 - o 1) ^ 2 ≠ 0 := by
      have hpos : 0 < (x 0 - o 0) ^ 2 := sq_pos_of_ne_zero hu0
      have hnn : 0 ≤ (x 1 - o 1) ^ 2 := sq_nonneg _
      exact ne_of_gt (by linarith)
    -- Distinct points have distinct 1-coordinates (else the 0-coordinates agree too).
    have hcoord_ne : ∀ p q : Pt, p ∈ S.filter (fun c => dist x c = d) →
        q ∈ S.filter (fun c => dist x c = d) → p ≠ q → p 1 ≠ q 1 := by
      intro p q hp hq hpq heq
      apply hpq
      obtain ⟨-, -, hplin⟩ := hcoord p hp
      obtain ⟨-, -, hqlin⟩ := hcoord q hq
      have hplin' : 2 * p 0 * (x 0 - o 0) + 2 * q 1 * (x 1 - o 1)
          = R ^ 2 - d ^ 2 - o 0 ^ 2 + x 0 ^ 2 - o 1 ^ 2 + x 1 ^ 2 := by
        rw [← heq]; exact hplin
      have h2 : 2 * p 0 * (x 0 - o 0) = 2 * q 0 * (x 0 - o 0) := by
        linear_combination hplin' - hqlin
      have h0 : p 0 = q 0 := by
        have h3 : (2:ℝ) * p 0 = 2 * q 0 := mul_right_cancel₀ hu0 h2
        linarith
      exact pt_ext h0 heq
    exact quadratic_three_roots hA
      (hquad a hacirc halin) (hquad b hbcirc hblin) (hquad c hccirc hclin)
      (hcoord_ne a b ha hb hab) (hcoord_ne a c ha hc hac) (hcoord_ne b c hb hc hbc)
  · -- Case `x 1 ≠ o 1`: symmetric, eliminating the 1-coordinate instead.
    have hquad : ∀ p : Pt,
        (o 0 - p 0) ^ 2 + (o 1 - p 1) ^ 2 = R ^ 2 →
        2 * p 0 * (x 0 - o 0) + 2 * p 1 * (x 1 - o 1)
          = R ^ 2 - d ^ 2 - o 0 ^ 2 + x 0 ^ 2 - o 1 ^ 2 + x 1 ^ 2 →
        ((x 0 - o 0) ^ 2 + (x 1 - o 1) ^ 2) * (p 0) ^ 2
          + (-2 * (x 0 - o 0)
              * ((R ^ 2 - d ^ 2 - o 0 ^ 2 + x 0 ^ 2 - o 1 ^ 2 + x 1 ^ 2) / 2
                - o 1 * (x 1 - o 1))
             - 2 * (x 1 - o 1) ^ 2 * o 0) * (p 0)
          + (((R ^ 2 - d ^ 2 - o 0 ^ 2 + x 0 ^ 2 - o 1 ^ 2 + x 1 ^ 2) / 2
              - o 1 * (x 1 - o 1)) ^ 2
             + (x 1 - o 1) ^ 2 * o 0 ^ 2 - R ^ 2 * (x 1 - o 1) ^ 2) = 0 := by
      intro p hcirc hlin
      have hlin2 : p 0 * (x 0 - o 0) + p 1 * (x 1 - o 1)
          = (R ^ 2 - d ^ 2 - o 0 ^ 2 + x 0 ^ 2 - o 1 ^ 2 + x 1 ^ 2) / 2 := by
        linear_combination hlin / 2
      have h1 : (R ^ 2 - d ^ 2 - o 0 ^ 2 + x 0 ^ 2 - o 1 ^ 2 + x 1 ^ 2) / 2
          - p 0 * (x 0 - o 0) - o 1 * (x 1 - o 1)
          = (p 1 - o 1) * (x 1 - o 1) := by
        linear_combination -hlin2
      have hcirc' : (p 0 - o 0) ^ 2 + (p 1 - o 1) ^ 2 = R ^ 2 := by
        linear_combination hcirc
      have hquad0 : ((R ^ 2 - d ^ 2 - o 0 ^ 2 + x 0 ^ 2 - o 1 ^ 2 + x 1 ^ 2) / 2
          - p 0 * (x 0 - o 0) - o 1 * (x 1 - o 1)) ^ 2
          + (x 1 - o 1) ^ 2 * (p 0 - o 0) ^ 2
          = R ^ 2 * (x 1 - o 1) ^ 2 := by
        rw [h1]
        linear_combination (x 1 - o 1) ^ 2 * hcirc'
      linear_combination hquad0
    have hA : (x 0 - o 0) ^ 2 + (x 1 - o 1) ^ 2 ≠ 0 := by
      have hpos : 0 < (x 1 - o 1) ^ 2 := sq_pos_of_ne_zero hu1
      have hnn : 0 ≤ (x 0 - o 0) ^ 2 := sq_nonneg _
      exact ne_of_gt (by linarith)
    -- Distinct points have distinct 0-coordinates (else the 1-coordinates agree too).
    have hcoord_ne : ∀ p q : Pt, p ∈ S.filter (fun c => dist x c = d) →
        q ∈ S.filter (fun c => dist x c = d) → p ≠ q → p 0 ≠ q 0 := by
      intro p q hp hq hpq heq
      apply hpq
      obtain ⟨-, -, hplin⟩ := hcoord p hp
      obtain ⟨-, -, hqlin⟩ := hcoord q hq
      have hplin' : 2 * p 1 * (x 1 - o 1) + 2 * q 0 * (x 0 - o 0)
          = R ^ 2 - d ^ 2 - o 0 ^ 2 + x 0 ^ 2 - o 1 ^ 2 + x 1 ^ 2 := by
        rw [← heq]; linear_combination hplin
      have h2 : 2 * p 1 * (x 1 - o 1) = 2 * q 1 * (x 1 - o 1) := by
        linear_combination hplin' - hqlin
      have h1 : p 1 = q 1 := by
        have h3 : (2:ℝ) * p 1 = 2 * q 1 := mul_right_cancel₀ hu1 h2
        linarith
      exact pt_ext heq h1
    exact quadratic_three_roots hA
      (hquad a hacirc halin) (hquad b hbcirc hblin) (hquad c hccirc hclin)
      (hcoord_ne a b ha hb hab) (hcoord_ne a c ha hc hac) (hcoord_ne b c hb hc hbc)

/-- OBLIGATION (classification — Altman equality case for odd h). In the
extremal odd case `C` is a regular polygon, in particular concyclic.
Discharge route: equality analysis in the sibling H1 counting argument
(`altman_lemma1`): equality forces every consecutive-vertex sector to
attain the bound, hence all central angles equal. Note the sibling H1
lemmas are `private` and NOT citable from this file — the analysis must
be rebuilt here. See PROOF_STRATEGY.md §2. -/
lemma concyclic_of_extremal_odd {C : Finset Pt}
    (hconv : ∀ c ∈ C, c ∉ convexHull ℝ (↑(C.erase c) : Set Pt))
    (hodd : Odd C.card) (h9 : 9 ≤ C.card)
    (hD : (C.offDiag.image (fun p => dist p.1 p.2)).card ≤ C.card / 2) :
    ∃ o : Pt, ∃ R : ℝ, 0 < R ∧ ∀ c ∈ C, dist o c = R := by
  sorry

/-- OBLIGATION (classification — regular-polygon chord lengths). For odd
`|C| ≥ 9` the circumradius is not a distance of `C`: chord lengths of the
regular `h`-gon are `2R sin (kπ/h)`, and `sin (kπ/h) = 1/2` would force
`6 ∣ h` (up to supplement), impossible for odd `h`. See PROOF_STRATEGY.md §2. -/
lemma center_radius_not_mem {C : Finset Pt}
    (hconv : ∀ c ∈ C, c ∉ convexHull ℝ (↑(C.erase c) : Set Pt))
    (hodd : Odd C.card) (h9 : 9 ≤ C.card)
    (hD : (C.offDiag.image (fun p => dist p.1 p.2)).card ≤ C.card / 2)
    {o : Pt} {R : ℝ} (hR : 0 < R) (hcirc : ∀ c ∈ C, dist o c = R) :
    R ∉ C.offDiag.image (fun p => dist p.1 p.2) := by
  sorry

/-- The fiber bound, assembled from the pure two-circle lemma and the
classification inputs. If `x` is the circumcentre, every fiber is empty:
all points of `C` are at distance `R` from `x`, and `R` is not a distance
of `C`. -/
lemma fiber_le_two {C : Finset Pt} {x : Pt}
    (hconv : ∀ c ∈ C, c ∉ convexHull ℝ (↑(C.erase c) : Set Pt))
    (hodd : Odd C.card) (h9 : 9 ≤ C.card)
    (hD : (C.offDiag.image (fun p => dist p.1 p.2)).card ≤ C.card / 2)
    (hx : x ∉ C) :
    ∀ d ∈ C.offDiag.image (fun p => dist p.1 p.2),
      (C.filter (fun c => dist x c = d)).card ≤ 2 := by
  obtain ⟨o, R, hR, hcirc⟩ := concyclic_of_extremal_odd hconv hodd h9 hD
  intro d hd
  by_cases hxo : x = o
  · subst hxo
    have hempty : C.filter (fun c => dist x c = d) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro c hc
      rw [Finset.mem_filter] at hc
      have hdR : d = R := by rw [← hc.2]; exact hcirc c hc.1
      rw [hdR] at hd
      exact center_radius_not_mem hconv hodd h9 hD hR hcirc hd
    rw [hempty]
    simp
  · exact circle_fiber_le_two hxo hcirc

/-- OBLIGATION (geometry — reflection). The boundary case of the counting
argument — every old distance taken exactly twice and exactly one
new-distance point — does not occur for an extremal regular polygon: the
reflection of the polygon across the line through its centre and the
unique new-distance vertex pairs up the remaining vertices, forcing a
second new-distance point (or putting `x` at the centre, where every
distance is the circumradius, which is not a distance of `C` for odd
`|C| ≥ 9`). Discharge route: PROOF_STRATEGY.md §2. -/
lemma no_boundary_odd {C : Finset Pt} {x : Pt}
    (hconv : ∀ c ∈ C, c ∉ convexHull ℝ (↑(C.erase c) : Set Pt))
    (hodd : Odd C.card) (h9 : 9 ≤ C.card)
    (hD : (C.offDiag.image (fun p => dist p.1 p.2)).card ≤ C.card / 2)
    (hx : x ∉ C) :
    (C.filter (fun c => dist x c ∈
      C.offDiag.image (fun p => dist p.1 p.2))).card ≠ C.card - 1 := by
  sorry

/-- The odd clause of H3, assembled from the counting engine and the two
geometric obligations above. -/
lemma odd_clause :
    ∀ C : Finset Pt,
      (∀ c ∈ C, c ∉ convexHull ℝ (↑(C.erase c) : Set Pt)) →
      Odd C.card → 9 ≤ C.card →
      (C.offDiag.image (fun p => dist p.1 p.2)).card ≤ C.card / 2 →
      ∀ x ∉ C, 2 ≤ (C.filter (fun c => dist x c ∉
        C.offDiag.image (fun p => dist p.1 p.2))).card := by
  intro C hconv hodd h9 hD x hx
  exact odd_clause_of_counting hD hodd (fiber_le_two hconv hodd h9 hD hx)
    (no_boundary_odd hconv hodd h9 hD hx)

/-- OBLIGATION (geometry — Fishburn classification). If `x` adds no new
distance to an extremal even polygon `C` (Fishburn: `C` is the regular
`|C|`-gon or `|C|` vertices of the regular `(|C|+1)`-gon), then `x` is
the centre or the missing vertex, and in both cases `insert x C` has
two rare distances: the diameter stays rare by Hopf–Pannwitz (the
already-proved sibling H2), and the radius / short chord at `x` is a
second rare distance by a multiplicity count. Discharge route:
PROOF_STRATEGY.md §3. -/
lemma even_rare {C : Finset Pt}
    (hconv : ∀ c ∈ C, c ∉ convexHull ℝ (↑(C.erase c) : Set Pt))
    (heven : Even C.card) (h8 : 8 ≤ C.card)
    (hD : (C.offDiag.image (fun p => dist p.1 p.2)).card = C.card / 2)
    {x : Pt} (hx : x ∉ C)
    (hxold : ∀ c ∈ C, dist x c ∈ C.offDiag.image (fun p => dist p.1 p.2)) :
    2 ≤ (rareDistances (insert x C)).card := by
  sorry

/-- OBLIGATION (geometry — fiber bound on `insert x C` against `D(C)`).
Any further point `y` sees at least two points of `insert x C` at
distances outside `D(C)`: the fiber bound applied to the concyclic set
`insert x C` (centre/missing-vertex case) against the `|C| / 2` old
values, plus the boundary exclusion by the same reflection argument as
the odd clause. Discharge route: PROOF_STRATEGY.md §3. -/
lemma even_new {C : Finset Pt}
    (hconv : ∀ c ∈ C, c ∉ convexHull ℝ (↑(C.erase c) : Set Pt))
    (heven : Even C.card) (h8 : 8 ≤ C.card)
    (hD : (C.offDiag.image (fun p => dist p.1 p.2)).card = C.card / 2)
    {x : Pt} (hx : x ∉ C)
    (hxold : ∀ c ∈ C, dist x c ∈ C.offDiag.image (fun p => dist p.1 p.2))
    {y : Pt} (hy : y ∉ insert x C) :
    2 ≤ ((insert x C).filter (fun z => dist y z ∉
      C.offDiag.image (fun p => dist p.1 p.2))).card := by
  sorry

/-- The even clause of H3, assembled from the two obligations above. -/
lemma even_clause :
    ∀ C : Finset Pt,
      (∀ c ∈ C, c ∉ convexHull ℝ (↑(C.erase c) : Set Pt)) →
      Even C.card → 8 ≤ C.card →
      (C.offDiag.image (fun p => dist p.1 p.2)).card = C.card / 2 →
      ∀ x ∉ C, (∀ c ∈ C, dist x c ∈ C.offDiag.image (fun p => dist p.1 p.2)) →
        2 ≤ (rareDistances (insert x C)).card ∧
        ∀ y ∉ insert x C, 2 ≤ ((insert x C).filter (fun z => dist y z ∉
          C.offDiag.image (fun p => dist p.1 p.2))).card := by
  intro C hconv heven h8 hD x hx hxold
  exact ⟨even_rare hconv heven h8 hD hx hxold,
    fun y hy => even_new hconv heven h8 hD hx hxold hy⟩

end OMA.ExtremalConvex

theorem OMA.solution : OMA.R_erdos_132_R1_H1_R1.H3 := by
  unfold OMA.R_erdos_132_R1_H1_R1.H3
  exact ⟨OMA.ExtremalConvex.odd_clause, OMA.ExtremalConvex.even_clause⟩
