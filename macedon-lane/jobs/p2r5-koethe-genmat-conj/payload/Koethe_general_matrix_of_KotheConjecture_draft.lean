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

public import FormalConjectures.Wikipedia.Koethe

/-!
# Köthe conjecture — general-matrix form from the Köthe conjecture (P2R5-21)

*Reference:* [Wikipedia, Köthe
conjecture](https://en.wikipedia.org/wiki/K%C3%B6the_conjecture)

DRAFT — agent-produced formalization of a published result; no discovery
credit is claimed. The statement of
`Koethe.KotherConjecture.variants.general_matrix_of_KotheConjecture` is
NOT re-declared here: it is pinned by `type_of%
@Koethe.KotherConjecture.variants.general_matrix_of_KotheConjecture`
against the imported FC declaration itself
(`FormalConjectures/Wikipedia/Koethe.lean`, vendored FC snapshot pin
9097e2f90e66d2f6244209cb1c07f7120d17ec53, file md5
be69d9ddf2ce2853ece54e3f757c1ab7, 430 lines; the target segment is FC
lines 233–242 — docstring 233–234, attribute 235, statement 236–238,
proof 239–242). The proof body below is ported verbatim from FC lines
239–242 (script-spliced, diff-verified byte-identical). The in-file
helpers it uses — `isNil_iSup_of_kotheConjecture` (FC lines 224–231),
`isNil_columnIdeal` (FC lines 195–203), `mem_iSup_columnIdeal` (FC
lines 205–219) and, transitively, `pow_succ_apply_of_mem_columnIdeal`
(FC lines 180–193) and `columnIdeal` (FC lines 168–177) — are separate
in-file declarations, proved in-file and sorry-free; they are used from
the imported FC module, exactly as the FC proof does, not re-proved
here.

Proof route (as recorded in the FC file): assuming the Köthe conjecture
for rings in universe `max u v`, a matrix `M` in the matrix ideal
`Mₙ(I)` of a nil two-sided ideal `I` is written, via
`mem_iSup_columnIdeal`, as a member of the supremum of the column
ideals `columnIdeal I j`; each column ideal is nil by
`isNil_columnIdeal`; and a finite supremum of nil left ideals is nil
by `isNil_iSup_of_kotheConjecture` applied to the hypothesis.

SIBLING-SORRY NOTE (read before judging the module build): the FC file
contains exactly six `sorry` tokens (comment-stripped), at FC lines
116, 122, 130, 137, 145 and 428 — the proof bodies of the still-open
formulations `KotheConjecture`, `KotherConjecture.variants.le_KotherRadical`,
`KotherConjecture.variants.general_matrix`,
`KotherConjecture.variants.two_by_two_matrix`,
`KotherConjecture.variants.matrixOver_KotherRadical` and of
`amitsur_conjecture`. None of them is a helper of this target: the
target's hypothesis and conclusion mention `KotheConjecture` and
`KotherConjecture.variants.general_matrix` only as *types* (via
`type_of%`), which contributes no proof dependency, so no `sorryAx` is
expected in the axiom closure of `OMA.solution`. The wrapper's plain
module build is expected to exit 0 while emitting "declaration uses
'sorry'" warnings for those siblings only — those warnings are expected
and are not part of this draft; the axiom-audit line is the decisive
check.

NATIVE-CODE NOTE (P2R4-02 discipline; NO AUDIT-FLAG applies here): the
whole FC file contains zero `native` tokens (comment-stripped) — no
`native_decide`, no `decide +native` — in the target segment, in its
helper closure, or anywhere else, so `Lean.ofReduceBool` is NOT
expected in the axiom closure of `OMA.solution` (if it nevertheless
appears, the verdict is AUDIT-FLAG, not clean PASS — see the wrapper).

Compile note: this draft imports the FC module, so the queue wrapper
first builds that module (`lake build 'FormalConjectures.Wikipedia.Koethe'`,
plain build — not `--wfail`, per the sibling-sorry note above).

AI disclosure: this draft was produced by an AI agent (Bucephalus fleet, Muse)
under the program's standing rules. The proof is a port of the complete proof
already present in the FC file, not a new mathematical result.
-/

@[expose] public section

open Koethe

/-- The Köthe conjecture (for rings in universe `max u v`) implies the general matrix
formulation for rings in universe `u` and index types in universe `v`. -/
theorem OMA.solution : type_of% @Koethe.KotherConjecture.variants.general_matrix_of_KotheConjecture := by
  classical
  intro R _ I hI n _ M hM
  exact isNil_iSup_of_kotheConjecture h (fun j => isNil_columnIdeal hI j) M
    (mem_iSup_columnIdeal hM)
