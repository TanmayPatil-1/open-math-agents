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
# Erdős Problem 686 — draft for `erdos_686.variants.nine` (P2R2-10)

*Reference:*
 - [erdosproblems.com/686](https://www.erdosproblems.com/686)
 - [Er79d] Erdős, P., *Some unconventional problems in number theory*. Acta Math.
   Acad. Sci. Hungar. (1979), 71-80.

DRAFT — agent-produced port of the proof already recorded in the Formal
Conjectures file (see below); no discovery credit is claimed. The statement
of `erdos_686.variants.nine` below is byte-identical to
`FormalConjectures/ErdosProblems/686.lean` (vendored FC snapshot, FC pin
`9097e2f90e66d2f6244209cb1c07f7120d17ec53`, file md5
`7c1debd51f24ed427c9c0bfbfb5e3958`, declaration at lines 88–94; statement
span sha256 `5d10f9cea7caef24a6b4426084e5760bcd96714e390b85bad06e794cce5753cf`).
The sibling variants in that file (`four`, `four_two`, `four_three`,
`twenty_five`, `non_square`, and the open main `erdos_686`) are separate
targets and are not included here.

Proof route (as recorded in the FC file): explicit witness k = 3, n = 11,
m = 25, since (26·27·28)/(12·13·14) = 19656/2184 = 9, closed by `norm_num`.

Value: an in-tree reduction of the main #686 problem
(`reductions/Erdos686.erdos_686.R1.H2.R1.lean`, line 38) already invokes this
exact declaration as a step — proving it discharges that step.

AI disclosure: this draft was produced by an AI agent (Bucephalus fleet,
Muse) under the Macedon program's standing rules.
-/

@[expose] public section

namespace Erdos686

/--
Can $9$ be written as
$$9=\frac{\prod_{1\leq i\leq k}(m+i)}{\prod_{1\leq i\leq k}(n+i)}$$
for some $k≥2$ and $m≥n+k$?
-/
@[category research solved, question, AMS 11]
theorem erdos_686.variants.nine :
    ∃ᵉ (k ≥ 2) (n : ℕ) (m ≥ n + k),
      (9 : ℚ) = (∏ i ∈ Finset.Icc 1 k, (m + i)) / (∏ i ∈ Finset.Icc 1 k, (n + i)) := by
  -- Witness: k = 3, n = 11, m = 25, since (26·27·28)/(12·13·14) = 19656/2184 = 9.
  refine ⟨3, by norm_num, 11, 25, by norm_num, ?_⟩
  norm_num [Finset.prod_Icc_succ_top, Finset.Icc_self, Finset.prod_singleton]

end Erdos686
