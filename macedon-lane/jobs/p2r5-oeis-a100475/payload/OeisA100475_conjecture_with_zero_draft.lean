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

public import FormalConjectures.OEIS.«100475»

/-!
# OEIS A100475 — draft for `OeisA100475.conjecture_with_zero` (P2R5-23)

*Reference:*
- [A100475](https://oeis.org/A100475)

DRAFT — agent-produced formalization of a published result; no discovery
credit is claimed. The statement of `conjecture_with_zero` is NOT
re-declared here: it is pinned by `type_of%
@OeisA100475.conjecture_with_zero` against the imported FC declaration
itself (`FormalConjectures/OEIS/100475.lean`, vendored FC snapshot pin
9097e2f90e66d2f6244209cb1c07f7120d17ec53, file md5
a7c2ed002a55f0e1a1cf49ee61a9851d, 130 lines; the
`conjecture_with_zero` segment is FC lines 107–117 — docstring 107–111,
attribute 112, statement 113–114, proof 115–117). The proof body below
is ported verbatim from FC lines 115–117 (script-spliced, diff-verified
byte-identical).

Proof route (as recorded in the FC file): witness `x = 0`. The
generalized sequence `aStartAt 0` is constantly `0` by the in-file
helper `aStartAt_zero` (FC lines 98–105), so it is ultimately periodic
with `N = 0`, `P = 1`; the two `omega` side goals discharge `0 ≠ 1`
and `1 > 0`, and the periodicity goal closes by rewriting both sides
with `aStartAt_zero`. The needed in-file dependency segment is:
`aStartAt` (FC lines 85–91), `IsUltimatelyPeriodic` (FC lines 93–96),
and `aStartAt_zero` (FC lines 98–105) — all used from the imported FC
module, exactly as the FC proof does; none is re-declared here.
Closure: 4 nodes, depth 3 (DISC-SCAN5 record).

Helper audit: the whole FC file contains zero `native` occurrences —
no `native_decide`, no `decide +native` — in the target proof body,
in the needed helpers, or anywhere else in the file (grep-verified).
The target segment and its helpers are sorry-free (comment-stripped,
nesting-aware check): the only `sorry` token in the FC file is at
line 128, the body of the SIBLING declaration `conjecture` (the open
positive-start question), which is NOT a dependency of
`conjecture_with_zero`. Therefore no AUDIT-FLAG applies to this item:
`#print axioms OMA.solution` is expected to list only `propext` /
`Classical.choice` / `Quot.sound` (no `sorryAx`, no
`Lean.ofReduceBool`).

Compile note: this draft imports the FC module, so the queue wrapper
first builds that module (`lake build
'FormalConjectures.OEIS.«100475»'`, plain build — NOT `--wfail`,
because the module contains the unproved sibling `conjecture` at FC
line 128, whose placeholder body would fail `--wfail`; a plain build
is expected to exit 0 with a sorry warning for that sibling only,
which is not part of this draft and does not enter the axiom closure
of `OMA.solution`).

AI disclosure: this draft was produced by an AI agent (Bucephalus fleet, Muse)
under the program's standing rules. The proof is a port of the complete proof
already present in the FC file, not a new mathematical result.
-/

@[expose] public section

open OeisA100475

/--
If zero is admitted as a starting value, then a start other than $1$ does go into a loop: the
sequence starting at zero is constant. This records the degenerate answer created by totalizing
the one-based prime recurrence at index zero.
-/
theorem OMA.solution : type_of% @OeisA100475.conjecture_with_zero := by
  refine ⟨0, by omega, 0, 1, by omega, ?_⟩
  intro n _
  rw [aStartAt_zero, aStartAt_zero]
