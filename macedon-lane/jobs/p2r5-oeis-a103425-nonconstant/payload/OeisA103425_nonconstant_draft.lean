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
# OEIS A103425 — nonconstant variant, draft for
`OeisA103425.conjecture.variants.nonconstant` (P2R5-31)

*References:*
- [A103425](https://oeis.org/A103425)

DRAFT — agent-produced formalization of a published result; no discovery
credit is claimed. The statement of `conjecture.variants.nonconstant` is
NOT re-declared here: it is pinned by `type_of%
@OeisA103425.conjecture.variants.nonconstant` against the imported FC
declaration itself (`FormalConjectures/OEIS/103425.lean`, vendored FC
snapshot pin 9097e2f90e66d2f6244209cb1c07f7120d17ec53, file md5
2515b0d6e7c0b3be8bd6cd8382da3a1c, sha256
7a718897abad9a0687fa22796d117f8fa5a9eaa36a2d8979064958f0d05b6cab, 118
lines; the target segment is FC lines 81–97 — docstring 81–86,
attribute 87, statement 88–93, proof 94–97; segment sha256
72a1856c6b6935496eef05727b8f06d0fe3591513dce971194756e9ec6e9bf30).
The proof body below is ported verbatim from FC lines 94–97
(script-spliced, diff-verified byte-identical; proof-body sha256
ecbea1ee71d48ad4053db7abbba0899d5916c230a42c1396f7b9621dfc812757).

Proof route (as recorded in the FC file): witness coefficients
$(a, b, c) = (1, 1, -1)$ (relatively prime, gcd 1) and the nonconstant
sequence $x(n) = 4(n + 1)$, which satisfies the weighted-tribonacci
recurrence for those coefficients (`push_cast; ring`); nonconstancy is
witnessed by $x(0) = 4 \ne 8 = x(1)$ (`norm_num`); and $x(n)$ is never
prime because $|x(n)| = 4(n+1)$ is a product of two integers each
greater than 1 (`Nat.prime_mul_iff` + `norm_num`, after rewriting
$(4((n : \mathbb{Z}) + 1)).natAbs = 4(n+1)$ by `omega`). The only
in-file dependency is the definition `OeisA103425.IsWeightedTribonacci`
(FC lines 58–59, sorry-free), used from the imported FC module exactly
as the FC proof does; closure is 1 node, depth 0 per the round-5 scan.

Native-code audit: zero `native` occurrences in the whole FC file and
in the needed dependency segment — no `native_decide`, no
`decide +native` — so no `Lean.ofReduceBool` is expected in the axiom
closure of `OMA.solution`, and no AUDIT-FLAG applies to this item. (If
it nevertheless appears in the audit log, the verdict is AUDIT-FLAG,
not a clean PASS, per the P2R4-02 discipline.)

Sibling note: the same FC file's parent declaration
`OeisA103425.conjecture` (FC lines 74–79) still carries a placeholder
proof body (`sorry`, FC line 79 — the file's only `sorry` token), and
the sibling variant `conjecture.variants.nonconstant_distinct_coeffs`
(FC lines 99–116, a separate target, P2R5-25) is proved in-file.
Neither is a dependency of this target. Consequently the queue wrapper
builds the FC module with a plain `lake build` (NOT `--wfail`): the
build is expected to exit 0 while emitting a sorry warning for the
sibling `conjecture` declaration only; that warning is not part of
this draft, and `OMA.solution` does not transitively depend on the
placeholder, so no `sorryAx` is expected in its axiom closure.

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
which is prime-free — witness $(1, 1, -1)$ and $x(n) = 4(n + 1)$. -/
theorem OMA.solution : type_of% @OeisA103425.conjecture.variants.nonconstant := by
  refine ⟨1, 1, -1, fun n ↦ 4 * (n + 1), by norm_num, fun n ↦ by push_cast; ring,
    ⟨0, 1, by norm_num⟩, fun n ↦ ?_⟩
  rw [show (4 * ((n : ℤ) + 1)).natAbs = 4 * (n + 1) by omega, Nat.prime_mul_iff]
  norm_num
