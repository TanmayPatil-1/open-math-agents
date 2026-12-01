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

public import FormalConjectures.ErdosProblems.«686»

/-!
# Erdős Problem 686 — draft for `erdos_686.variants.four_two` (P2R3-08)

*References:*
 - [erdosproblems.com/686](https://www.erdosproblems.com/686)
 - [Er79d] Erdős, P., *Some unconventional problems in number theory*. Acta Math.
   Acad. Sci. Hungar. (1979), 71-80.

DRAFT — agent-produced port of the proof already recorded in the Formal
Conjectures file (see below); no discovery credit is claimed. The statement
of `erdos_686.variants.four_two` is NOT re-declared here: it is pinned by
`type_of% @Erdos686.erdos_686.variants.four_two` against the imported FC
declaration itself (`FormalConjectures/ErdosProblems/686.lean`, vendored FC
snapshot pin 9097e2f90e66d2f6244209cb1c07f7120d17ec53, file md5
61b955fdfff429ffc3b1feb44aaf4c29, 194 lines; the `four_two` segment is FC
lines 66–83 — docstring 66–70, attribute 71, statement 72–74, proof
75–83). The proof body below is ported byte-identically from FC lines
75–83 (proof-body sha256
6cc620797a83babf6155b70360bb5e07f92b4718cffe2642ad6e68e417293116;
declaration-span sha256
48cfd389f17e2821d6ddee6cc4ff8fa08275feedce530541e297d282a1a0a869).
The sibling declarations of that file (`erdos_686`, `erdos_686.variants.square`,
`erdos_686.variants.four`, `erdos_686.variants.four_three`,
`erdos_686.variants.nine`, `erdos_686.variants.twenty_five`,
`erdos_686.variants.non_square`) are separate targets and are not
included here. Note: the sibling P2R2-10 draft
(`work-p2-erdos686-nine/Erdos686_variants_nine_draft.lean`) cites FC file
md5 7c1debd51f24ed427c9c0bfbfb5e3958 for the same pin; the file at that pin
in this snapshot hashes to 61b955fdfff429ffc3b1feb44aaf4c29 (verified clean
against HEAD, no local modifications), so the P2R2-10 figure appears stale
and the md5 recorded here is the verified one.

Proof route (as recorded in the FC file): clear denominators (the
denominator `(n+1)(n+2)` is nonzero), cast to `ℚ`, and close by a case
split on `m < 2 * (n + 1)` with `nlinarith` on both sides.

Compile note: this draft imports the FC module, so the queue wrapper
first builds that module (`lake build
'FormalConjectures.ErdosProblems.«686»'`, plain build — not `--wfail`,
since the module contains unproved sibling variants whose placeholder
proofs would fail `--wfail`; there is also no built olean
for the 686 module in this snapshot, so the plain module build is
required before the draft can be checked). The imported module's
placeholder warnings are not part of this draft and do not affect the
axiom audit of `OMA.solution` below.

AI disclosure: this draft was produced by an AI agent (Bucephalus fleet, Muse)
under the program's standing rules. The proof is a port of the complete proof
already present in the FC file, not a new mathematical result.
-/

@[expose] public section

/-- The number `4` cannot be written as
`4 = ((m+1)(m+2)) / ((n+1)(n+2))` for `m ≥ n + 2`. (Erdős Problem 686,
the `(4, 2)` case.) -/
theorem OMA.solution : type_of% @Erdos686.erdos_686.variants.four_two := by
  simp only [Finset.prod_Icc_succ_top (by decide : 1 ≤ 2), Finset.Icc_self,
    Finset.prod_singleton]
  push Not
  intro n m hm
  rw [ne_eq, eq_div_iff (by positivity : (↑((n + 1) * (n + (1 + 1))) : ℚ) ≠ 0)]
  push_cast
  intro h
  have h' : 4 * ((n + 1) * (n + 2)) = (m + 1) * (m + 2) := by exact_mod_cast h
  by_cases hc : m < 2 * (n + 1) <;> nlinarith
