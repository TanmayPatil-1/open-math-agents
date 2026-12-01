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

public import FormalConjectures.ErdosProblems.«69»

/-!
# Erdős Problem 69 — draft for `erdos_69.variants.specialisation_of_erdos_257` (P2R5-18)

*Reference:* [erdosproblems.com/69](https://www.erdosproblems.com/69)

DRAFT — agent-produced formalization of a published result; no discovery
credit is claimed. The statement of
`erdos_69.variants.specialisation_of_erdos_257` is NOT re-declared here:
it is pinned by `type_of%
@Erdos69.erdos_69.variants.specialisation_of_erdos_257` against the
imported FC declaration itself (`FormalConjectures/ErdosProblems/69.lean`,
vendored FC snapshot pin 9097e2f90e66d2f6244209cb1c07f7120d17ec53, file md5
b845cc04f3ce3769a9565c6b69c4b9e1, sha256
bd29a6bc085e202d95886ad1d1443c88ef1f30572e819890244c34ab750f6771, 58
lines; the target segment is FC lines 43–56 — docstring 43–48, attribute
49, statement 50–52, proof 53–56). The proof body below is ported
verbatim from FC lines 53–56 (script-spliced, diff-verified
byte-identical).

Segment / helper audit: the target proof has NO in-file helpers. Its two
external lemmas, `ArithmeticFunction.tsum_cardDistinctFactors_div_two_pow`
and `ArithmeticFunction.summable_cardDistinctFactors_div_two_pow`, live
in `FormalConjecturesForMathlib/NumberTheory/ArithmeticFunction/PrimeSeries.lean`
(lines 143 and 137 respectively; file md5
47f8961d172a45fd515e07403a2412d9, 160 lines). The whole dependency
segment was audited comment-stripped: 0 `sorry`/`admit` tokens in the
target segment (FC lines 43–56) and 0 in the whole PrimeSeries.lean file,
and 0 `native_decide` / `decide +native` occurrences in either file, so
NO `Lean.ofReduceBool` is expected in the axiom closure of
`OMA.solution` — a clean PASS is expected (any `Lean.ofReduceBool`
appearing in the audit would be an AUDIT-FLAG, per the P2R4-02
discipline). The sibling declaration `erdos_69` in the same FC file IS
unproved (placeholder body, FC line 41); it is a separate target, is NOT
a dependency of this proof, and does not affect the axiom audit of
`OMA.solution`.

Proof route (as recorded in the FC file): Tao observed that `erdos_69`
is a special case of `erdos_257`. The proof unfolds the `let`, rewrites
backwards with `ArithmeticFunction.tsum_cardDistinctFactors_div_two_pow`,
then backwards with the summable-shift lemma
(`summable_cardDistinctFactors_div_two_pow.sum_add_tsum_nat_add 2`), and
closes by `simp [Finset.sum_range_succ]`.

Compile note: this draft imports the FC module, so the queue wrapper
first builds that module (`lake build
'FormalConjectures.ErdosProblems.«69»'`, plain build — not `--wfail`,
since the module contains the unproved sibling `erdos_69`, whose
placeholder warning is not part of this draft). No `69.olean` exists yet
in the vendored tree, so the module build is required, not optional.

AI disclosure: this draft was produced by an AI agent (Bucephalus fleet, Muse)
under the program's standing rules. The proof is a port of the complete proof
already present in the FC file, not a new mathematical result.
-/

@[expose] public section

open scoped ArithmeticFunction.omega

/-- Tao observed that `erdos_69` is a special case of `erdos_257`, since
$$
\sum_{n\geq 2}\frac{\omega(n)}{2^n} = \sum_p \frac{1}{2^p - 1}.
$$
(Erdős Problem 69, specialisation of Erdős 257.) -/
theorem OMA.solution : type_of% @Erdos69.erdos_69.variants.specialisation_of_erdos_257 := by
  dsimp only
  rw [← ArithmeticFunction.tsum_cardDistinctFactors_div_two_pow]
  rw [← ArithmeticFunction.summable_cardDistinctFactors_div_two_pow.sum_add_tsum_nat_add 2]
  simp [Finset.sum_range_succ]
