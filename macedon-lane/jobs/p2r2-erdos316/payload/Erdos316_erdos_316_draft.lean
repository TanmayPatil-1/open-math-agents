import FormalConjectures.ErdosProblems.«316»

/-!
# Erdős Problem 316 — DRAFT, NOT VERIFIED

Target: `Erdos316.erdos_316`
(FormalConjectures/ErdosProblems/316.lean, lines 44–57 in the vendored
FC snapshot, FC pin `9097e2f90e66d2f6244209cb1c07f7120d17ec53`, file md5
`d73bada915644627120c26586d482b16`, 90 lines).

Statement (FC lines 44–47, sha256
`b7982ba6c1ac5cfad93bc32380a36a127ea90523312e29649d5bec4c275b3783`):
the reciprocal-sum splitting claim is false — there is no partition of
every finite `A ⊆ ℕ ∖ {0, 1}` with `∑ n ∈ A, 1/n < 2` into two parts
each with reciprocal sum `< 1`.

Attribution (exactly as the FC file records it): Sándor [Sa97] showed the
claim is false in general ("On a problem of Erdős", J. Number Theory,
1997, 203–210); the minimal counterexample
`{2, 3, 4, 5, 6, 7, 10, 11, 13, 14, 15}` was found by Tom Stobart; the
Lean formalization in the FC file is by Mehta. NO discovery credit:
this is a port of the published result and of the FC file's own proof.

Proof/method (P2R2-04, Macedon filler P2, Class A — discovery
`P2_FILLER_SCAN_ROUND2_2026-11-29.md` §3): explicit counterexample
`A = {2, 3, 4, 5, 6, 7, 10, 11, 13, 14, 15}` (reciprocal sum `< 2`
over ℚ), closed by `decide +kernel` over its subsets. The proof body
below is ported VERBATIM from the FC file (lines 48–57; the 10-line
proof block sha256
`b8f276d6445cf170ec36b26293c81e5ac2b5592569218cd1b9e3fcb9a14bde5b`
covers statement + body), with only the theorem header replaced by the
OMA pin `theorem OMA.solution : type_of% @Erdos316.erdos_316` — the
statement is therefore byte-identical to the FC pin by construction,
and no `sorry`, `admit`, or `native_decide` appears anywhere in this
file. The FC file's own declaration body contains no `sorry`
(segment-verified in the round-2 scan); the sibling declarations in
the same file (`erdos_316.variants.multiset`, `erdos_316.variants.generalized`)
are separate targets and are NOT included here.

This file is UNVERIFIED until the compile queue compiles it (queue law:
verdict from log content only).

AI disclosure: this draft was produced by an AI agent (Bucephalus fleet,
Muse) under the Macedon program's standing rules.
-/

/-- Port of the FC proof of `Erdos316.erdos_316` (Sándor [Sa97];
counterexample found by Tom Stobart; FC Lean formalization by Mehta).
Proof body verbatim from FC lines 48–57. -/
theorem OMA.solution : type_of% @Erdos316.erdos_316 := by
  simp only [one_div, not_forall, not_exists, not_and, not_lt]
  let A : Finset ℕ := {2, 3, 4, 5, 6, 7, 10, 11, 13, 14, 15}
  refine ⟨A, by decide, by decide, by decide +kernel, ?_⟩
  suffices h : ∀ B ⊆ A, ∑ n ∈ B, (n : ℚ)⁻¹ < 1 → 1 ≤ ∑ n ∈ A \ B, (n : ℚ)⁻¹ by
    rintro B C hBC hA hlt
    have : C = A \ B := by rw [hA, Finset.union_sdiff_cancel_left hBC]
    exact this ▸ h B (by simp [hA]) hlt
  decide +kernel
