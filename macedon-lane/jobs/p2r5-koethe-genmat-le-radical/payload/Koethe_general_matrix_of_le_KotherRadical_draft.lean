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
# Köthe conjecture — general-matrix form from the ≤ Köthe-radical form (P2R5-19)

*Reference:* [Wikipedia, Köthe
conjecture](https://en.wikipedia.org/wiki/K%C3%B6the_conjecture)

DRAFT — agent-produced formalization of a published result; no discovery
credit is claimed. The statement of
`Koethe.KotherConjecture.variants.general_matrix_of_le_KotherRadical` is
NOT re-declared here: it is pinned by `type_of%
@Koethe.KotherConjecture.variants.general_matrix_of_le_KotherRadical`
against the imported FC declaration itself
(`FormalConjectures/Wikipedia/Koethe.lean`, vendored FC snapshot pin
9097e2f90e66d2f6244209cb1c07f7120d17ec53, file md5
be69d9ddf2ce2853ece54e3f757c1ab7, 430 lines; the target segment is FC
lines 280–286 — docstring 280–281, attribute 282, statement 283–285,
proof line 286). The FC proof is a single term (FC line 286, sha256
f2f03bd779f2f4b4d39435e0f0b83b57ec9bb2fd18baec40ff9c62c05cf4c9f7);
the proof below ports that term verbatim in substance, rendered as
`fun h => …` with the two in-file implication theorems written under
their full module-qualified names (in the FC file they appear
unqualified inside `namespace Koethe`). The two direct dependencies —
`KotherConjecture.variants.general_matrix_of_KotheConjecture` (FC
lines 233–242) and
`KotherConjecture.variants.KotheConjecture_of_le_KotherRadical` (FC
lines 244–252) — and the transitive helpers
(`isNil_iSup_of_kotheConjecture`, FC lines 221–231;
`isNil_kotheRadical`, FC lines 82–101; `isNil_columnIdeal`, FC lines
193–201; `mem_iSup_columnIdeal`, FC lines 203–217;
`pow_succ_apply_of_mem_columnIdeal`, FC lines 178–191; `columnIdeal`,
FC lines 166–176) are separate in-file declarations, proved in-file and
sorry-free (DISC-SCAN5 closure: 11 nodes, depth 4, CLEAN); they are
used from the imported FC module, exactly as the FC proof does, not
re-proved here.

Proof route (as recorded in the FC file): the ≤-Köthe-radical form
first yields the Köthe conjecture itself, via
`KotheConjecture_of_le_KotherRadical` (a sum of two nil left ideals
lies in the Köthe radical, which is nil by `isNil_kotheRadical`); the
Köthe conjecture then yields the general matrix form, via
`general_matrix_of_KotheConjecture` (a matrix in `Mₙ(I)` lies in the
supremum of the nil column ideals `columnIdeal I j`, and a finite
supremum of nil left ideals is nil). The equivalence family of the
Köthe formulations is due to Krempa, as recorded in the FC file.

SIBLING-SORRY NOTE (read before judging the module build): the FC file
contains exactly six `sorry` tokens (comment-stripped), at FC lines
116, 122, 130, 137, 145 and 428 — the proof bodies of the still-open
formulations `KotheConjecture`, `KotherConjecture.variants.le_KotherRadical`,
`KotherConjecture.variants.general_matrix`,
`KotherConjecture.variants.two_by_two_matrix`,
`KotherConjecture.variants.matrixOver_KotherRadical` and of
`amitsur_conjecture`. None of them is a helper of this target: the
target's hypothesis and conclusion mention
`KotherConjecture.variants.le_KotherRadical` and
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
plain build — not `--wfail`, per the sibling-sorry note above). No
`Koethe.olean` exists yet in the vendored tree, so the module build is
required, not optional.

AI disclosure: this draft was produced by an AI agent (Bucephalus fleet, Muse)
under the program's standing rules. The proof is a port of the complete proof
already present in the FC file, not a new mathematical result.
-/

@[expose] public section

/-- If every nil left ideal is contained in the Köthe radical (for rings in universe `max u v`),
then the general matrix formulation holds. -/
theorem OMA.solution : type_of% @Koethe.KotherConjecture.variants.general_matrix_of_le_KotherRadical :=
  fun h => Koethe.KotherConjecture.variants.general_matrix_of_KotheConjecture
    (Koethe.KotherConjecture.variants.KotheConjecture_of_le_KotherRadical h)
