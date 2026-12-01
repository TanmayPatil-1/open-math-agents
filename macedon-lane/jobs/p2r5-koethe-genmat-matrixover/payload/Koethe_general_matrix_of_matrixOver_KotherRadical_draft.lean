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
# Köthe conjecture — general-matrix form from the matrix-over-Köthe-radical form (P2R5-27)

*Reference:* [Wikipedia, Köthe
conjecture](https://en.wikipedia.org/wiki/K%C3%B6the_conjecture)

DRAFT — agent-produced formalization of a published result; no discovery
credit is claimed. The statement of
`Koethe.KotherConjecture.variants.general_matrix_of_matrixOver_KotherRadical`
is NOT re-declared here: it is pinned by `type_of%
@Koethe.KotherConjecture.variants.general_matrix_of_matrixOver_KotherRadical`
against the imported FC declaration itself
(`FormalConjectures/Wikipedia/Koethe.lean`, vendored FC snapshot pin
9097e2f90e66d2f6244209cb1c07f7120d17ec53, file md5
be69d9ddf2ce2853ece54e3f757c1ab7, 430 lines; the target segment is FC
lines 365–375 — docstring 365–366, attribute 367, statement 368–370,
proof 371–375; segment 572 chars, sha256
0c2c78d9ece68258ca2c6c97ff33716fa2d30742f147571964b5beee051de20f).
The proof body below is ported from FC lines 371–375
(sha256 be590c7795a4603b9ebdddd7edbca1254b0b7c77725f1dd1dbbbd4034f8f941c),
with exactly one adaptation line, `intro h`, inserted before it: in FC
the hypothesis `h` is a signature binder of the declaration and is
therefore already in scope in its proof body, whereas in this draft the
whole implication is the *type* of `OMA.solution`, so `h` must be
introduced explicitly before the FC tactic sequence can run verbatim.
Every subsequent line is byte-identical to FC lines 371–375. The
in-file helpers the proof uses — `Koethe.isNil_kotheRadical` (FC lines
85–102) and `Koethe.IsNil.mono` (FC lines 57–59), and transitively
`Koethe.IsNil.sup` (FC lines 69–82) and `Koethe.isNil_bot` (FC lines
63–65) — are separate in-file declarations, proved in-file and
sorry-free; they are used from the imported FC module, exactly as the
FC proof does, not re-proved here. (DISC-SCAN5 closure: 5 nodes,
depth 3, CLEAN.)

Proof route (as recorded in the FC file): assuming the
matrix-over-Köthe-radical formulation, a nil two-sided ideal `I`
satisfies `I ⊆ Nil* R` (`le_sSup hI`); by monotonicity of the matrix
ideal construction (`TwoSidedIdeal.matrix_monotone`), `Mₙ(I) ⊆
Mₙ(Nil* R)`; the hypothesis `h n` rewrites `Mₙ(Nil* R)` to
`Nil* (Matrix n n R)`; and the Köthe radical of the matrix ring is nil
by `isNil_kotheRadical`, so `Mₙ(I)` is nil by `IsNil.mono`.

SIBLING-SORRY NOTE (read before judging the module build): the FC file
contains exactly six `sorry` tokens (comment-stripped), at FC lines
116, 122, 130, 137, 145 and 428 — the proof bodies of the still-open
formulations `KotheConjecture`,
`KotherConjecture.variants.le_KotherRadical`,
`KotherConjecture.variants.general_matrix`,
`KotherConjecture.variants.two_by_two_matrix`,
`KotherConjecture.variants.matrixOver_KotherRadical` and of
`amitsur_conjecture`. None of them is a helper of this target: the
target's hypothesis and conclusion mention
`KotherConjecture.variants.matrixOver_KotherRadical` and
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
first builds that module (`lake build
'FormalConjectures.Wikipedia.Koethe'`, plain build — not `--wfail`, per
the sibling-sorry note above). No `Koethe.olean` exists yet in the
vendored tree, so the module build is required, not optional.

AI disclosure: this draft was produced by an AI agent (Bucephalus fleet, Muse)
under the program's standing rules. The proof is a port of the complete proof
already present in the FC file, not a new mathematical result.
-/

@[expose] public section

open Koethe

/-- The formulation of the Köthe conjecture in terms of the Köthe radical of matrix rings implies
the general matrix formulation. -/
theorem OMA.solution : type_of% @Koethe.KotherConjecture.variants.general_matrix_of_matrixOver_KotherRadical := by
  intro h
  classical
  intro R _ I hI n _
  refine (isNil_kotheRadical (Matrix n n R)).mono ?_
  rw [← h n]
  exact TwoSidedIdeal.le_iff.mp (TwoSidedIdeal.matrix_monotone n (le_sSup hI))
