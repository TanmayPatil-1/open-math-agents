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

public import FormalConjectures.ErdosProblems.«210»

/-!
# Erdős Problem 210 — draft for `erdos_210.upper_bound` (P2R3-10)

*References:*
 - [erdosproblems.com/210](https://www.erdosproblems.com/210)
 - [Mo51] Motzkin, T. S., *The lines and planes connecting the points of a finite set*.
   Transactions of the American Mathematical Society 70 (1951), 451–464.
 - [KeMo58] Kelly, L. M. and Moser, W. O. J., *On the number of ordinary lines determined by
   n points*. Canadian Journal of Mathematics 10 (1958), 210–219.

DRAFT — agent-produced formalization of a published result; no discovery
credit is claimed. The statement of `erdos_210.upper_bound` is NOT re-declared
here: it is pinned by `type_of% @Erdos210.erdos_210.upper_bound` against the
imported FC declaration itself
(`FormalConjectures/ErdosProblems/210.lean`, vendored FC snapshot pin
9097e2f90e66d2f6244209cb1c07f7120d17ec53, file md5
683dbc5b2391efa0bca49290be34c0b1, 395 lines; the `upper_bound` segment is FC
lines 276–280 — docstring 276, attribute 277, statement 278, proof
279–280). The proof body below is ported verbatim from FC lines 279–280,
introduced after `intro n hn` under the `type_of%` pin (the FC proof is a
term over the bound binders `{n : ℕ} (hn : 3 ≤ n)`).

The proof is a one-line assembly over four helpers proved in the same FC
file, all available to this draft through the import (no separate copy is
needed, and none is a dependency of any unproved declaration):
 - `Erdos210.f_le` (FC lines 93–96): a configuration bounds `f n` from above.
 - `Erdos210.nearPencil_card` (FC lines 210–220): the near-pencil has
   cardinality `n`.
 - `Erdos210.nearPencil_not_collinear` (FC lines 222–240): the near-pencil
   is noncollinear for `n ≥ 3`.
 - `Erdos210.ordinaryLines_nearPencil_le` (FC lines 264–274): the near-pencil
   has at most `n` ordinary lines.
Their dependency closure in the FC file — the definitions `f` (43–46),
`axisPoint` (176), `apex` (179), `nearPencil` (182–186) and the lemmas
`triangle_not_collinear` (99–113), `axisPoint_injective` (188–193),
`apex_ne_axisPoint` (195–200), `axisPoint_mem` (202–208),
`ordinaryLines_nearPencil_subset` (242–262) — is likewise proved in the
FC file. The file's 8 placeholder-tactic tokens are lines 53, 59, 64, 69,
76, 83, 89, 287 — all in the main/variant declarations (`parts.i`,
`lower_bound`, `csima_sawyer`, `green_tao`, `green_tao_odd`,
`even_upper_bound`, `seven`, `parts.ii`), none inside this declaration or
its helper closure. The sibling declarations of that file are separate
targets and are not included here.

Proof route (as recorded in the FC file): the Kelly–Moser [KeMo58]
near-pencil construction — `n - 1` points on the horizontal axis plus an
apex — has `n` points, is noncollinear, and has at most `n` ordinary
lines, so `f n ≤ n` for `n ≥ 3`.

Compile note: this draft imports the FC module, so the queue wrapper
first builds that module (`lake build
'FormalConjectures.ErdosProblems.«210»'`, plain build — not `--wfail`,
since the module contains unproved sibling declarations whose
placeholders would fail `--wfail`; a plain build exits 0 with warnings).
The FC module has no built olean in the vendored tree (only
ErdosProblems 1052 and 19 are built), so the module-build step is
required, not optional. The imported module's placeholder warnings are
not part of this draft and do not affect the axiom audit of `OMA.solution`
below.

AI disclosure: this draft was produced by an AI agent (Bucephalus fleet, Muse)
under the program's standing rules. The proof is a port of the complete proof
already present in the FC file, not a new mathematical result.
-/

@[expose] public section

open Erdos210

/-- An explicit near-pencil gives the linear upper bound `f n ≤ n` for
`n ≥ 3`. (Erdős Problem 210; Kelly–Moser [KeMo58] near-pencil
construction.) -/
theorem OMA.solution : type_of% @Erdos210.erdos_210.upper_bound := by
  intro n hn
  exact (f_le (nearPencil_card (by omega)) (nearPencil_not_collinear hn)).trans
    (ordinaryLines_nearPencil_le (by omega))
