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

public import FormalConjecturesUtil

/-!
# Erdős Problem 931 — draft for `erdos_931.variants.additional_condition_nonempty` (P2R2-11)

*Reference:* [erdosproblems.com/931](https://www.erdosproblems.com/931)

DRAFT — verified port of a FormalConjectures proof (Macedon filler P2,
Class A; Bucephalus fleet, Muse). No discovery credit is claimed: the
counterexample below is the one recorded in the FC file as found by
AlphaProof, and the proof below is ported verbatim from
`FormalConjectures/ErdosProblems/931.lean` (vendored FC snapshot,
file md5 fe7b39e1316c9b9004921d17bb2a8236). The statement of
`erdos_931.variants.additional_condition_nonempty` below is byte-identical
to the FC declaration (script-diffed against the pinned snapshot, segment
lines 46–55); the proof body is likewise verbatim from the FC file.

Attribution: Erdős Problem 931; the nonemptiness witness (k₁, k₂) = (10, 3),
(n₁, n₂) = (0, 13) is the FC file's counterexample to the additional
condition (the two products of 10 and 3 consecutive integers starting at
0 and 13 have the same prime factors). AI disclosure: this draft was
assembled by an AI agent (Muse) by porting the FC proof; no new
mathematics was introduced.

The proof is a finite computation: the witness is exhibited explicitly and
the prime-factor equality is closed by kernel `decide` (never the native
variant), after unfolding the products with `Finset.prod_Icc_succ_top`.
The FC file's own segment for this declaration contains no unfinished
proofs; the three unfinished proofs in the FC file belong to the sibling
declarations `erdos_931`, `erdos_931.variants.additional_condition`, and
`erdos_931.variants.exists_prime`, none of which is touched here.

Fresh duplicate/occupancy re-screen at staffing time (2026-11-30 ~00:00 ET,
local OMA clone `event-nov28/repo`): FREE — no file
`proofs/Erdos931.erdos_931.variants.additional_condition_nonempty*.lean`
exists, no content hit for `additional_condition_nonempty` anywhere in
`proofs/` + `statements/` + `reductions/`; the only `Erdos931` files in
`proofs/` are the R1.H1 reduction steps for the main declaration and for
the `exists_prime` variant (different targets). Screen expires 2026-12-06;
re-screen again at ship time.
-/

@[expose] public section

namespace Erdos931

/--
In fact there exist counterexamples, like this one found by AlphaProof.
-/
@[category research solved, AMS 11]
theorem erdos_931.variants.additional_condition_nonempty : ∃ (k₁ k₂ : ℕ), ∃ (_h₁ : k₂ ≤ k₁), ∃ (_h₂ : 3 ≤ k₂),
  {(n₁, n₂) | n₁ + k₁ ≤ n₂ ∧ n₂ ≤ 2 * (n₁ + k₁) ∧
      (∏ i ∈ Finset.Icc 1 k₁, (n₁ + i)).primeFactors =
      (∏ j ∈ Finset.Icc 1 k₂, (n₂ + j)).primeFactors}.Nonempty := by
  use 10, 3, (by norm_num), (by norm_num)
  use (0, 13)
  norm_num [Finset.prod_Icc_succ_top]
  norm_num +decide [Nat.primeFactors, Nat.primeFactorsList]

end Erdos931
