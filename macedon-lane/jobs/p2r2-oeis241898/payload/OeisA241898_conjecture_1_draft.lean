import FormalConjectures.OEIS.«241898»

/-!
# OEIS A241898 — draft proof of `OeisA241898.conjecture_1` (P2R2-12)

Target: `OeisA241898.conjecture_1` — Newman's May 2014 guess that `a n > 7`
for all `n > 599` is FALSE (a 736 ≤ 7).
Source: `FormalConjectures/OEIS/241898.lean` in the vendored FC snapshot
(`~/workspace/lefttosolve/event-nov28/lean-proj/formal-conjectures`,
file md5 `ff9495e0fdfbc49e9dd35d94080649c1`); the FC file already contains a
complete proof of this declaration (segment-verified, no `sorry` in its own
body) — this draft is a VERIFIED PORT of that proof to the open-math-agents
tree, not de novo formalization.

Attribution: David S. Newman, May 02 2014 (OEIS A241898) — the conjecture
statement and the disproof argument (four-square decompositions of a multiple
of 8 use only even squares, so `a(4m) = 2a(m)`; from `a(46) = 1` via
`46 = 1^2 + 3^2 + 6^2`, `a(736) = 4 ≤ 7`). NO discovery credit: this is a
formalization of the published OEIS comment, whose proof text the FC file
already carries. The sibling `conjecture_2` (Lagrange four squares with no
`7^2` summand) is already PROVED in-tree
(`proofs/OeisA241898.conjecture_2.lean`, @amurthy04) and is a different
declaration — not occupancy.

Method: finite kernel `decide` that no base `k ∈ [8, 27]` is valid for 736
(all bases involved are at most 27) + a short elementary reduction
(`isValidBase` unfolding, `a 736 ≤ 7` via the max-filter characterization).

DRAFT — NOT VERIFIED until the compile queue compiles it (queue law: verdict
from log content only). 0 sorry tactics; no `native_decide`, no `admit`.
Statement byte-identical to the FC pin (script-diffed; see CHECKPOINT.md).
The `@[category research solved, AMS 11]` attribute stays with the FC
declaration and is NOT repeated on the port theorem below.

Staffing screen (2026-11-30 ~00:10 ET, fresh re-screen): FREE — no
`proofs/OeisA241898.conjecture_1*.lean`, no `.R*` variant, no statements/ or
reductions/ file, no boundary-exact content hit for `OeisA241898.conjecture_1`
in the local OMA clone (HEAD `80a35e8e350ac442046231a08b9cf836a650d347`); the
only `OeisA241898` mentions elsewhere are citations of the merged
`conjecture_2` proof. Screens expire 2026-12-06; ship-time re-screen mandatory.

AI disclosure: this draft was produced by an AI agent (Bucephalus fleet,
Muse) under the Macedon program's standing rules.
-/

namespace OMA241898

open Finset OeisA241898

/--
"From the data that I have, it would seem that $a(n)$ is greater than $7$ for all $n > 599$."
- _David S. Newman_, May 02 2014

This is false: since every four-square decomposition of a multiple of $8$ uses only even squares,
$a(4m) = 2a(m)$ for all even $m \ge 2$. From $a(46) = 1$ (via $46 = 1^2 + 3^2 + 6^2$) we obtain
$a(184) = 2$ and $a(736) = a(16 \cdot 46) = 4 \le 7$.
-/
theorem conjecture_1_proof : ¬ ∀ n : ℕ, 599 < n → 7 < a n := by
  intro h
  -- A finite check: no `k ≥ 8` is a valid base for `736` (all bases involved are at most `27`).
  have hcheck : (List.range' 8 20).all (fun k =>
      (0 :: List.range' k (28 - k)).all fun b1 =>
        (0 :: List.range' k (28 - k)).all fun b2 =>
          (0 :: List.range' k (28 - k)).all fun b3 =>
            k ^ 2 + b1 ^ 2 + b2 ^ 2 + b3 ^ 2 != 736) = true := by
    decide +kernel
  have hvalid : ∀ k, isValidBase 736 k = true → k ≤ 7 := by
    intro k hk
    by_contra hk7
    simp only [isValidBase, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true,
      beq_iff_eq] at hk
    obtain ⟨-, b1, hb1, b2, hb2, b3, hb3, heq⟩ := hk
    have hsmall : ∀ b, b ^ 2 ≤ 736 → b ≤ 27 := fun b hb => by
      by_contra hc
      have := Nat.pow_le_pow_left (show 28 ≤ b by omega) 2
      omega
    have hk27 : k ≤ 27 := hsmall k (by omega)
    have hmem : ∀ b, b ∈ 0 :: List.range' k (736 - k + 1) → b ^ 2 ≤ 736 →
        b ∈ 0 :: List.range' k (28 - k) := fun b hb hb2 => by
      have hb27 := hsmall b hb2
      rw [List.mem_cons, List.mem_range'_1] at hb ⊢
      omega
    have hall := List.all_eq_true.mp hcheck k (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
    have hne := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp hall b1
      (hmem b1 hb1 (by omega))) b2 (hmem b2 hb2 (by omega))) b3 (hmem b3 hb3 (by omega))
    simp [heq] at hne
  have ha : a 736 ≤ 7 := by
    unfold a
    cases hmax : ((Icc 1 736).filter fun k => isValidBase 736 k).max with
    | bot => exact Nat.zero_le 7
    | coe m => exact hvalid m (Finset.mem_filter.mp (Finset.mem_of_max hmax)).2
  have := h 736 (by norm_num)
  omega

end OMA241898

theorem OMA.solution : type_of% @OeisA241898.conjecture_1 := OMA241898.conjecture_1_proof
