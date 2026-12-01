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

public import FormalConjectures.OEIS.«1146»

/-!
# OEIS A001146 — draft for `OeisA1146.divisibility_fact` (R2-ALT-OEIS1146)

*References:*
- [A001146](https://oeis.org/A001146) — M. F. Hasler (Jul 25 2015).
- S. Fried, *On Several Conjectures Stated in A000215*, theorem 1,
  https://oeis.org/A000215/a000215_1.pdf (cited by the FC file's
  sibling reduction; the forward direction here is elementary).

DRAFT — agent-produced formalization of a proved result; no discovery
credit is claimed. The statement of `divisibility_fact` is NOT
re-declared here: it is pinned by `type_of% @OeisA1146.divisibility_fact`
against the imported FC declaration itself
(`FormalConjectures/OEIS/1146.lean`, vendored FC snapshot pin
9097e2f90e66d2f6244209cb1c07f7120d17ec53, file md5
dfb22450d343445e2d4c1d4f0dd8ba1c, sha256
5b42e2223c47e9e14e0f32eed093cb3d8d32c0aeb6e9117640287d3f60d78d8c,
95 lines; the `divisibility_fact` segment is FC lines 65–83 — docstring
lines 61–63, attribute line 64, statement line 65, proof 66–83). The
proof body below is ported verbatim from FC lines 66–83
(script-spliced, diff-verified byte-identical).

Proof route (as recorded in the FC file): for `n ≥ 2`, write
`2 ^ 2 ^ n = (2 ^ n * 4) * m` with `m = 2 ^ (2 ^ n - (n + 2))`
(using `n + 2 ≤ 2 ^ n`), so `2 ^ a n = (a n ^ 4) ^ m` and the claim
follows from `Nat.sub_one_dvd_pow_sub_one`.

This is the proved FORWARD direction of Hasler's OEIS A001146
conjecture (if `k = a(n)`, `n ≥ 2`, then `k^4 - 1 ∣ 2^k - 1`). It is
NOT the open reverse direction `OeisA1146.conjecture` (FC lines 89–94)
— do not conflate.

AI disclosure: this draft was produced by an AI agent (Bucephalus fleet,
Muse) under the program's standing rules, by porting the complete
in-file FC proof; it was not compiled by the author (queue law reserves
compilation for the filed 0-placeholder draft — see the queue wrapper
and filing). 0 placeholder tactics in code.

Staffing screen (fresh, 2026-11-30 ~14:15 ET, at staffing time): FREE
under the full module-qualified id `OeisA1146.divisibility_fact`,
against the local OMA clone `~/workspace/lefttosolve/event-nov28/repo`
(HEAD 80a35e8e350ac442046231a08b9cf836a650d347, the Nov 28 snapshot):
no exact-filename, content, or pin hit; screen expiry 2026-12-06.
-/

open OeisA1146

/-- OMA contribution pin: the statement above, as the target of the
open-math-agents proof file. (Convention of the P2R2 round; not part of
the FC file.) -/
theorem OMA.solution : type_of% @OeisA1146.divisibility_fact := by
  let m := 2 ^ (2 ^ n - (n + 2))
  have h_exp : 2 ^ 2 ^ n = (2 ^ n * 4) * m := by
    dsimp [m]
    have h_four : 2 ^ n * 4 = 2 ^ (n + 2) := by
      calc
        2 ^ n * 4 = 2 ^ n * 2 ^ 2 := by rfl
        _ = 2 ^ (n + 2) := by rw [← pow_add]
    rw [h_four]
    rw [← pow_add]
    congr 1
    exact (Nat.add_sub_cancel' (n_add_two_le_two_pow n hn)).symm
  have H2 : 2 ^ a n = (a n ^ 4) ^ m := by
    dsimp [a, m]
    rw [← pow_mul, ← pow_mul]
    rw [← mul_assoc]
    congr 1
  rw [H2]
  exact Nat.sub_one_dvd_pow_sub_one (a n ^ 4) m
