/-
  REUSABLE TIER-2 LEMMA — standalone generalization draft (LEMMA-TIER2,
  Macedon Lean/lemma pipeline, Tier-2 mining pass, 2026-11-29).

  Source: `HopfPannwitz.card_offDiag_filter_eq_sum` in
  `contribution-lane/work-132-r1h1r1h4/erdos-132.R1.H1.R1.H4.lean` (NS-02;
  the same lemma is inlined again in NS-03), where it is stated for
  `dist p.1 p.2 = d` over `EuclideanSpace ℝ (Fin 2)` with `0 < d`.
  GENERALIZATION (declared, not silent): the statement below replaces
  `dist` by an arbitrary pair function `f : α → α → β` and value `d`;
  the source's use of `0 < d` (via `dist_self`) is isolated as the
  explicit diagonal hypothesis `hdiag : ∀ x ∈ A, f x x ≠ d`, which is
  exactly what the surjectivity step needs — without it the generalized
  statement is FALSE (a diagonal value `f x x = d` is counted on the
  right but excluded from `offDiag` on the left). The rest of the proof
  is the source proof with those replacements.

  Named consumers: NS-02's and NS-03's `card_diam_pairs_le` /
  `hopf_pannwitz` counting (the source form, in `work-132-r1h1r4/`
  and `work-132-r1h1r2h3/`), and any future pair-multiplicity counting
  over a non-distance pair function in the #132 tree.

  Environment: lean-env project, Mathlib v4.36.0 (Lean 4.36.0) —
  tree-independent pure Finset counting. Mathlib duplicate screen
  (2026-11-29, both vendored trees): no offDiag fiber-sum identity of
  this form exists in Mathlib; the proof's ingredient
  `Finset.card_eq_sum_card_fiberwise` is Mathlib API, as expected.

  Status: DRAFT for compile-queue verification only. A queue PASS makes
  this LOCAL VERIFIED at most; nothing is submitted anywhere by this draft.
  AI disclosure: agent-produced (Bucephalus fleet, Muse).
-/

import Mathlib

namespace MacedonTier2

/-- The number of ordered pairs of distinct elements of `A` with
`f x y = d` is the sum over `x ∈ A` of the number of `y ∈ A` with
`f x y = d`, provided `d` is not a diagonal value of `f` on `A`. -/
theorem card_offDiag_filter_eq_sum {α β : Type*} [DecidableEq α] [DecidableEq β]
    {f : α → α → β} {d : β} (A : Finset α)
    (hdiag : ∀ x ∈ A, f x x ≠ d) :
    (A.offDiag.filter (fun p => f p.1 p.2 = d)).card =
      ∑ x ∈ A, (A.filter (fun y => f x y = d)).card := by
  classical
  set S := A.offDiag.filter (fun p => f p.1 p.2 = d)
  have hfib : S.card = ∑ x ∈ A, (S.filter (fun p => p.1 = x)).card :=
    Finset.card_eq_sum_card_fiberwise
      (fun p hp => (Finset.mem_offDiag.mp (Finset.mem_filter.mp hp).1).1)
  rw [hfib]
  refine Finset.sum_congr rfl fun x hx => ?_
  refine Finset.card_bij (fun p _ => p.2) ?_ ?_ ?_
  · intro p hp
    obtain ⟨hpS, hpx⟩ := Finset.mem_filter.mp hp
    obtain ⟨hpO, hpd⟩ := Finset.mem_filter.mp hpS
    obtain ⟨_, hp2, _⟩ := Finset.mem_offDiag.mp hpO
    exact Finset.mem_filter.mpr ⟨hp2, by rwa [← hpx]⟩
  · intro p₁ hp₁ p₂ hp₂ h2
    have hx1 := (Finset.mem_filter.mp hp₁).2
    have hx2 := (Finset.mem_filter.mp hp₂).2
    exact Prod.ext (hx1.trans hx2.symm) h2
  · intro y hy
    obtain ⟨hyA, hdist⟩ := Finset.mem_filter.mp hy
    have hxy : x ≠ y := by
      intro h
      apply hdiag x hx
      rw [← h] at hdist
      exact hdist
    exact ⟨(x, y), Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_offDiag.mpr ⟨hx, hyA, hxy⟩, hdist⟩, rfl⟩, rfl⟩

end MacedonTier2
