import FormalConjectures.ErdosProblems.«724»

-- Problem: Erdős Problem 724 — euler_conjecture (Euler's conjecture that
--   maxMOLS n = 1 for n ≡ 2 [MOD 4] is false; the n = 10 counterexample)
-- Upstream: formal-conjectures FormalConjectures/ErdosProblems/724.lean:126
--   (declaration Erdos724.erdos_724.variants.euler_conjecture)
-- Credit: Bose–Parker–Shrikhande [BPS60], "Further results on the construction
--   of mutually orthogonal Latin squares and the falsity of Euler's conjecture",
--   Canadian J. Math. (1960), 189–203 — as cited in the FC file's module
--   docstring. The explicit order-10 orthogonal pair (latinSquare10,
--   orthogonalMate10) is the FC file's own, found by computer search as
--   recorded there. No discovery credit is claimed.
-- Port: this file replays the complete proof already present in the FC file
--   (lines 126–147; 0 sorry in the declaration's own segment) under the
--   OMA.solution pin, reusing the FC definitions (IsOrthogonal, maxMOLS,
--   latinSquare10, orthogonalMate10) via the module import. No de novo
--   mathematics; the verification value is the independent queue compile +
--   axiom audit of the replayed proof in the OMA tree.
-- AI disclosure: draft produced by an AI agent (Muse, Bucephalus/Macedon
--   fleet, filler P2 cell P2R2-05, 2026-11-29); no discovery credit is claimed.
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open Finset

/-- Euler's conjecture — that `maxMOLS n = 1` whenever `n ≡ 2 [MOD 4]` — is
false: Bose, Parker, and Shrikhande [BPS60] proved `maxMOLS n ≥ 2` for `n ≥ 7`,
and the explicit order-10 orthogonal pair witnesses `maxMOLS 10 ≥ 2`. -/
theorem OMA.solution : type_of% @Erdos724.erdos_724.variants.euler_conjecture := by
  intro h
  have hLM : Erdos724.IsOrthogonal Erdos724.latinSquare10 Erdos724.orthogonalMate10 := by
    unfold Erdos724.IsOrthogonal
    decide +kernel
  have hne : Erdos724.latinSquare10 ≠ Erdos724.orthogonalMate10 := fun h' ↦
    absurd (congrArg (fun L : LatinSquare 10 ↦ L.mat 1 0) h') (by decide +kernel)
  have h2 : 2 ≤ Erdos724.maxMOLS 10 := by
    classical
    refine le_csSup ⟨Fintype.card (LatinSquare 10), ?_⟩
      ⟨{Erdos724.latinSquare10, Erdos724.orthogonalMate10}, card_pair hne, ?_⟩
    · rintro k ⟨S, rfl, -⟩
      exact card_le_univ S
    · rw [coe_pair, Set.pairwise_pair]
      exact fun _ ↦ ⟨hLM, fun p q hpq ↦ hLM (congrArg Prod.swap hpq)⟩
  have := h 10 rfl
  omega
