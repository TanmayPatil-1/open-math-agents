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

public import FormalConjectures.OEIS.«358684»

/-!
# OEIS A358684 — draft for `OeisA358684.oeis_358684_conjecture_0` (P2R5-30)

*References:*
- [A358684](https://oeis.org/A358684)
- [SA22](https://doi.org/10.26493/2590-9770.1473.ec5) Lorenzo Sauras-Altuzarra,
  *Some properties of the factors of Fermat numbers*, Art Discrete Appl.
  Math. (2022). This is Conjecture 3.4 in [SA22].

DRAFT — agent-produced formalization of a published result; no discovery
credit is claimed. The statement of `oeis_358684_conjecture_0` is NOT
re-declared here: it is pinned by `type_of%
@OeisA358684.oeis_358684_conjecture_0` against the imported FC declaration
itself (`FormalConjectures/OEIS/358684.lean`, vendored FC snapshot pin
9097e2f90e66d2f6244209cb1c07f7120d17ec53, file md5
8539c1608b19e09d4973a1b112b53ec5, sha256
12443a5a3dfe51b9c988a2271f60baa0029ec6c03ff647fa9761834fd33fc730, 168
lines; the `oeis_358684_conjecture_0` segment is FC lines 141–166 —
docstring 141–150, attribute 151, statement 152–153, proof 154–166). The
proof body below is ported verbatim from FC lines 154–166
(script-spliced, diff-verified byte-identical; proof-body sha256
b9a707d95b49b3739e8dca150a27634cfdc8193b868545a5d9ef56a979f137ae).

Proof route (as recorded in the FC file): the dyadic valuation bound
`padicValNat 2 (minFac (fermatNumber n) − 1) ≤ 2^n − a n`. After
unfolding `fermatNumber` and the closed-form definition `a` (FC lines
49–51, the only needed in-file helper — used from the imported FC
module, exactly as the FC proof does; not re-declared here), the
subtraction chain reduces the goal to `Nat.log 2 (minFac …)`, and the
bound closes via `Nat.le_log_of_pow_le` over `Nat.ordProj_le`, with the
side condition discharged by the primality of `minFac`. Closure: 1 node,
depth 0 (DISC-SCAN5 record).

Helper audit (comment-stripped, whole dependency segment): the needed
segment — `a` (FC lines 49–51) and the target proof (FC lines 154–166) —
contains 0 `sorry`/`admit`/`native_decide`/`decide +native` tokens. The
target proof uses one plain kernel `decide` (FC line 157, the `1 < 2`
side condition of `Nat.le_log_of_pow_le`), so `Lean.ofReduceBool` is NOT
expected in the axiom closure of `OMA.solution`. NATIVE-CODE NOTE
(P2R4-02 discipline; no AUDIT-FLAG applies to the dependency segment):
the only native-code token in the whole FC file is `decide +native` at
FC line 135, in the proof of the SIBLING test declaration `a_6` — not a
dependency of `oeis_358684_conjecture_0`. If `Lean.ofReduceBool`
nevertheless appears in the `#print axioms OMA.solution` line, the
verdict is AUDIT-FLAG, not a clean PASS.

SIBLING-SORRY NOTE (read before judging the module build): the FC file
contains exactly one `sorry` token (comment-stripped), at FC line 139 —
the proof body of the SIBLING test declaration `a_7` (`a 7 = 73`). It is
not a helper of `oeis_358684_conjecture_0`, so it contributes no
`sorryAx` to `OMA.solution`; the wrapper's plain module build is
expected to exit 0 while emitting a "declaration uses 'sorry'" warning
for that sibling only — that warning is expected and is not part of
this draft; the axiom-audit line is the decisive check.

Compile note: this draft imports the FC module, so the queue wrapper
first builds that module (`lake build 'FormalConjectures.OEIS.«358684»'`,
plain build — not `--wfail`, per the sibling-sorry note). No `358684`
olean exists yet in the vendored tree, so the module build is required,
not optional.

AI disclosure: this draft was produced by an AI agent (Bucephalus fleet, Muse)
under the program's standing rules. The proof is a port of the complete proof
already present in the FC file, not a new mathematical result.
-/

@[expose] public section

open OeisA358684
open Nat

/--
Conjecture: the dyadic valuation of A93179(n) - 1 does not exceed 2^n - a(n).

A93179(n) is minFac(fermatNumber n), the smallest prime factor of the n-th Fermat number.
The conjecture states that if $P_n$ is the smallest prime factor of the $n$-th Fermat number,
then $\nu_2(P_n - 1) \le 2^n - a(n)$.
Substituting the definition of $a(n)$, this is equivalent to $\nu_2(P_n - 1) \le \lfloor \log_2(P_n) \rfloor$.

This is Conjecture 3.4 in [SA22].
-/
theorem OMA.solution : type_of% @OeisA358684.oeis_358684_conjecture_0 := by
  delta fermatNumber and a
  rw [Nat.sub_sub_self]
  · rw [Nat.log2_eq_log_two]
    apply Nat.le_log_of_pow_le (by decide)
    refine le_trans ?_ <| sub_le _ 1
    apply Nat.ordProj_le 2
    exact Nat.sub_ne_zero_of_lt (Nat.minFac_prime (by norm_num)).one_lt
  · rw [Nat.log2_eq_log_two]
    have : (2 ^ 2 ^ n) + 1 < 2 ^ ((2 ^ n) + 1) := by
      simp [pow_add, mul_two]
    refine Nat.le_of_lt_succ <| (2).log_lt_of_lt_pow ?_ ?_
    · exact Nat.minFac_pos _|>.ne'
    · exact (Nat.minFac_le (by bound)).trans_lt this
