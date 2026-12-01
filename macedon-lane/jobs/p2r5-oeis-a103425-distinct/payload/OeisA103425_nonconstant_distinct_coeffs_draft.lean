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

public import FormalConjectures.OEIS.«103425»

/-!
# OEIS A103425 — nonconstant, distinct-coefficients variant, draft for
`OeisA103425.conjecture.variants.nonconstant_distinct_coeffs` (P2R5-25)

*References:*
- [A103425](https://oeis.org/A103425)

DRAFT — agent-produced formalization of a published result; no discovery
credit is claimed. The statement of
`conjecture.variants.nonconstant_distinct_coeffs` is NOT re-declared
here: it is pinned by `type_of%
@OeisA103425.conjecture.variants.nonconstant_distinct_coeffs` against
the imported FC declaration itself (`FormalConjectures/OEIS/103425.lean`,
vendored FC snapshot pin 9097e2f90e66d2f6244209cb1c07f7120d17ec53, file
md5 2515b0d6e7c0b3be8bd6cd8382da3a1c, sha256
7a718897abad9a0687fa22796d117f8fa5a9eaa36a2d8979064958f0d05b6cab, 118
lines; the target segment is FC lines 99–116 — docstring 99–104,
attribute 105, statement 106–112, proof 113–116). The proof body below
is ported verbatim from FC lines 113–116 (script-spliced, diff-verified
byte-identical; proof-body sha256
a1912072b7421a3932121d65bec6ed848cc33384496edf10a944c33e3a37375e).

Proof route (as recorded in the FC file): witness coefficients
$(a, b, c) = (3, -3, 1)$ (pairwise distinct, gcd 1) and the nonconstant
sequence $x(n) = (n + 2)^2$, which satisfies the weighted-tribonacci
recurrence for those coefficients (`push_cast; ring`); $x(n)$ is never
prime because $|x(n)| = (n+2)^2$ is a prime power with exponent $2 \ge 2$
(`Int.natAbs_pow` + `Nat.Prime.not_prime_pow`). The only in-file
dependency is the definition `OeisA103425.IsWeightedTribonacci` (FC
lines 58–59, sorry-free), used from the imported FC module exactly as
the FC proof does; closure is 1 node per the round-5 scan.

Native-code audit: zero `native` occurrences in the whole FC file and
in the needed dependency segment — no `native_decide`, no
`decide +native` — so no `Lean.ofReduceBool` is expected in the axiom
closure of `OMA.solution`, and no AUDIT-FLAG applies to this item.

Sibling note: the same FC file's parent declaration
`OeisA103425.conjecture` (FC lines 74–79) still carries a placeholder
proof body (`sorry`, FC line 79), and the sibling variant
`conjecture.variants.nonconstant` (FC lines 88–97, a separate target,
P2R5-31) is proved in-file. Neither is a dependency of this target.
Consequently the queue wrapper builds the FC module with a plain
`lake build` (NOT `--wfail`): the build is expected to exit 0 while
emitting a sorry warning for the sibling `conjecture` declaration
only; that warning is not part of this draft, and `OMA.solution` does
not transitively depend on the placeholder, so no `sorryAx` is
expected in its axiom closure.

Compile note: this draft imports the FC module, so the queue wrapper
first builds that module (`lake build
'FormalConjectures.OEIS.«103425»'`, plain build — not `--wfail`). No
`103425` olean exists yet in the vendored tree, so the module build is
required, not optional.

AI disclosure: this draft was produced by an AI agent (Bucephalus fleet, Muse)
under the program's standing rules. The proof is a port of the complete proof
already present in the FC file, not a new mathematical result.
-/

@[expose] public section

/-- OEIS [A103425](https://oeis.org/A103425): there is a non-constant
$(a, b, c)$ weighted tribonacci sequence with $a, b, c$ relatively prime
and pairwise distinct which is prime-free — witness $(3, -3, 1)$ and
$x(n) = (n + 2)^2$. -/
theorem OMA.solution : type_of% @OeisA103425.conjecture.variants.nonconstant_distinct_coeffs := by
  refine ⟨3, -3, 1, fun n ↦ (n + 2) ^ 2, by norm_num, by norm_num, by norm_num, by norm_num,
    fun n ↦ by push_cast; ring, ⟨0, 1, by norm_num⟩, fun n ↦ ?_⟩
  rw [Int.natAbs_pow]
  exact Nat.Prime.not_prime_pow le_rfl
