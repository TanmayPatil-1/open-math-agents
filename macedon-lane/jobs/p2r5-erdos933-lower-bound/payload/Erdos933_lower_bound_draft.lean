/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import FormalConjectures.ErdosProblems.«933»

/-!
# Erdős Problem 933 — draft for `erdos_933.variants.lower_bound` (P2R5-55)

*References:*
- [erdosproblems.com/933](https://www.erdosproblems.com/933)
- [Er76d] Erdős, P, Problems and results on number theoretic properties of consecutive integers and
  related questions. Proceedings of the Fifth Manitoba Conference on Numerical Mathematics (Univ.
  Manitoba, Winnipeg, Man., 1975) (1976), 25-44.

DRAFT — agent-produced formalization of a published result; no discovery
credit is claimed. The statement of `erdos_933.variants.lower_bound` is NOT
re-declared here: it is pinned by `type_of%
@Erdos933.erdos_933.variants.lower_bound` against the imported FC declaration
itself (`FormalConjectures/ErdosProblems/933.lean`, vendored FC snapshot
pin 9097e2f90e66d2f6244209cb1c07f7120d17ec53, file md5
73b47edf2017d8d82324d23a83f4a19f, sha256
9d9b426ac6d5d34901f04e63217521897b78717ffbfa2d95145db25ff1b87cec, 98
lines; the `lower_bound` segment is FC lines 61–96 — docstring 61–66,
attribute 67, statement 68–69, proof 70–96; segment sha256
28926e4086513809bb612fcbad49b0adf4ffb172a441e1be89f39df573499c5d). The
proof body below is ported verbatim from FC lines 70–96
(script-spliced, diff-verified byte-identical; proof-body sha256
f4ee9a567a8769ca1e267efa5bac8d4278b76a7f09a4df965161707a59029b31).
The vendored FC file in the lean-proj tree is byte-identical to the
defect-hunt snapshot (same md5/sha256 above).

Proof route (as recorded in the FC file): Erdős [Er76d] wrote 'it is easy
to see' that for infinitely many `n`, `2^k 3^l > n log n`, where `k` and
`l` are the 2- and 3-adic valuations of `n(n+1)`. Steinerberger's proof:
take the witness `n = 2^(3^(r+1))` for any `r : ℕ`; then `k n = 3^(r+1)`
and `l n = r + 2` by LTE (`padicValNat` computation), and the inequality
follows from `3 > log 2` (`Real.log_two_lt_d9`). The witness family is
injective (`Nat.pow_right_injective` composed twice), so the set of such
`n` is infinite (`Set.infinite_of_injective_forall_mem`).

Helper / dependency audit: the target proof needs NO in-file helper
declarations beyond the FC module's own definitions `Erdos933.k` and
`Erdos933.l` (FC lines 38–44, placeholder-free), used from the imported
FC module exactly as the FC proof does — hence `open Erdos933` below.
Its dependency segment is the single declaration itself (closure CLEAN,
1 node, depth 0, per the round-5 scan). Comment-stripped audit of the
segment (FC lines 61–96): 0 placeholder tokens, 0 `native_decide`,
0 `decide +native`, 0 `native` occurrences at all, and no `decide` calls
of any kind. NO AUDIT-FLAG applies: `Lean.ofReduceBool` is NOT expected
in the axiom closure of `OMA.solution`; if it nevertheless appears, the
verdict is AUDIT-FLAG, not a clean PASS. The sibling declarations of the
same FC file (`erdos_933`, `erdos_933.variants.mahler`) are separate
targets, are not dependencies of this proof, and are not re-proved here;
both are unproved in the FC file (placeholder bodies at FC lines 50 and
59 — the file's only placeholder tokens, both outside this segment),
which is why the module build in the wrapper is a plain build, not
`--wfail`. Those placeholders are not referenced by the `lower_bound`
proof, so no `sorryAx` is expected in its axiom closure either.

Duplicate screen (carried forward, verified by the predecessor cell +
supervisor pass ~11:43 ET, NOT re-screened by this cell): FREE-ADJUDICATED
at the Nov 28 snapshot (local OMA clone HEAD 80a35e8e, re-confirmed
unchanged by `git rev-parse HEAD` at drafting time) — no proof/partial/
reduction file for this target; the boundary content hit is a comment in
the step file `proofs/Erdos933.erdos_933.R1.H1.lean` (lines 5 and 13,
citing this declaration as the upstream proof of that reduction step),
not occupancy. Screen expires 2026-12-06; re-screen again at ship time.

Compile note: this draft imports the FC module, so the queue wrapper
first builds that module (`lake build
'FormalConjectures.ErdosProblems.«933»'`, plain build — not `--wfail`).
No `933.olean` exists yet in the vendored tree (verified absent under
`.lake/build`), so the module build is required, not optional; a plain
build is expected to exit 0 with placeholder warnings from the unproved
siblings, which are not part of this draft.

AI disclosure: this draft was produced by an AI agent (Bucephalus fleet, Muse)
under the program's standing rules. The proof is a port of the complete proof
already present in the FC file, not a new mathematical result.
-/

@[expose] public section

open Erdos933

/--
Erdős [Er76d] wrote 'it is easy to see' that for infinitely many $n$, $2^k 3^l > n\log n$.

Steinerberger has noted a simple proof of this fact follows from taking $n=2^{3^r}$ for any
integer $r\geq 1$, when $k=3^r$ and $l=r+1$.
-/
theorem OMA.solution : type_of% @Erdos933.erdos_933.variants.lower_bound := by
  -- Witness: n = 2^(3^(r+1)); k n = 3^(r+1), l n = r+2 by LTE, and 3 > log 2.
  refine Set.infinite_of_injective_forall_mem
    (f := fun r : ℕ ↦ 2 ^ (3 ^ (r + 1))) ?_ fun r ↦ ?_
  · exact (Nat.pow_right_injective (a := 2) (by norm_num)).comp
      ((Nat.pow_right_injective (a := 3) (by norm_num)).comp (add_left_injective 1))
  let m := 3 ^ (r + 1)
  have hk : k (2 ^ m) = m := by
    rw [k, padicValNat.mul (by positivity) (by positivity), padicValNat.prime_pow,
      padicValNat.eq_zero_of_not_dvd
        ((Even.pow_of_ne_zero (by norm_num) (by positivity)).add_one).not_two_dvd_nat, add_zero]
  have hl : l (2 ^ m) = r + 2 := by
    rw [l, padicValNat.mul (by positivity) (by positivity),
      padicValNat_prime_prime_pow (p := 3) (q := 2) m (by norm_num), zero_add]
    rw [show 2 ^ m + 1 = 2 ^ m + 1 ^ m by simp,
      padicValNat.pow_add_pow (p := 3) (x := 2) (y := 1) (by norm_num)
        (by norm_num) (by norm_num) (by simpa [m] using (by norm_num : Odd 3).pow)]
    simp [m]
    lia
  have hlog : (m : ℝ) * Real.log 2 < (3 : ℝ) ^ (r + 2) := by
    calc
      _ < (m : ℝ) * 3 := mul_lt_mul_of_pos_left (by linarith [Real.log_two_lt_d9]) (by positivity)
      _ = _ := by norm_num [m, pow_succ]
  change 2 ^ m ∈ {n | ((2 ^ k n * 3 ^ l n : ℕ) : ℝ) > (n : ℝ) * Real.log (n : ℝ)}
  simp only [Set.mem_ofPred_eq, hk, hl]
  push_cast
  rw [Real.log_pow]
  exact mul_lt_mul_of_pos_left hlog (by positivity)
