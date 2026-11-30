/-
  REUSABLE TIER-1 LEMMA — standalone extraction draft (FILL-LEMMA, P3 filler,
  GPT Utilization Directive Nov 29 ~21:41 ET §2 P3).

  Attribution: extracted verbatim (statement + proof) from the program's own
  ThreeLines work — `ThreeLines.lean` line 84, in
  `contribution-lane/work-132-two-lines/lean/`, as catalogued in
  `REUSABLE_LEMMAS.md` (Tier 1). No silent strengthening: the statement below
  is the extracted lemma's statement, unchanged.

  Environment: lean-env project, Mathlib v4.36.0 (Lean 4.36.0) — tree-
  independent pure ℕ/ℤ arithmetic, so the FC tree (v4.33.1) is not used.

  Status: DRAFT for compile-queue verification only. A queue PASS makes this
  LOCAL VERIFIED at most; nothing is submitted anywhere by this draft.
-/

import Mathlib

namespace ThreeLinesL8

theorem sq_inj_nat {a b : ℕ} (h : (a : ℤ) ^ 2 = (b : ℤ) ^ 2) : a = b := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with h1 | h1
  · exact_mod_cast h1
  · have ha : (0 : ℤ) ≤ a := Nat.cast_nonneg a
    have hb : (0 : ℤ) ≤ b := Nat.cast_nonneg b
    omega

end ThreeLinesL8
