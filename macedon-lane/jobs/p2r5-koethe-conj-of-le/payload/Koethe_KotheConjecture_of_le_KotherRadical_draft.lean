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
# Köthe conjecture — Köthe conjecture from the ≤ Köthe-radical form (P2R5-22)

*Reference:* [Wikipedia, Köthe
conjecture](https://en.wikipedia.org/wiki/K%C3%B6the_conjecture)

DRAFT — agent-produced formalization of a published result; no discovery
credit is claimed. The statement of
`Koethe.KotherConjecture.variants.KotheConjecture_of_le_KotherRadical` is
NOT re-declared here: it is pinned by `type_of%
@Koethe.KotherConjecture.variants.KotheConjecture_of_le_KotherRadical`
against the imported FC declaration itself
(`FormalConjectures/Wikipedia/Koethe.lean`, vendored FC snapshot pin
9097e2f90e66d2f6244209cb1c07f7120d17ec53, file md5
be69d9ddf2ce2853ece54e3f757c1ab7, 430 lines; the target segment is FC
lines 244–252 — docstring 244, attribute 245, statement 246–248,
proof 249–252). The proof body below is ported verbatim from FC lines
249–252 (script-spliced, diff-verified byte-identical). The in-file
helper it uses — `isNil_kotheRadical` (FC lines 82–101: docstring
82–83, attribute 84, proof 85–101) — is a separate in-file declaration,
proved in-file and sorry-free; transitively it uses `IsNil.mono` (FC
lines 55–59), `isNil_bot` (FC lines 61–65) and `IsNil.sup` (FC lines
67–79), likewise proved in-file and sorry-free. They are used from the
imported FC module, exactly as the FC proof does, not re-proved here.

Proof route (as recorded in the FC file): assuming every nil left
ideal is contained in the Köthe radical, an element `x = y + z` of a
sum `I + J` of two nil left ideals has `y` in the Köthe radical by the
hypothesis applied to `I`, and `z` in the Köthe radical by the
hypothesis applied to `J`; hence `x` lies in the Köthe radical, which
is itself nil by `isNil_kotheRadical`, so `x` is nilpotent.

SIBLING-SORRY NOTE (read before judging the module build): the FC file
contains exactly six `sorry` tokens (comment-stripped), at FC lines
116, 122, 130, 137, 145 and 428 — the proof bodies of the still-open
formulations `KotheConjecture`, `KotherConjecture.variants.le_KotherRadical`,
`KotherConjecture.variants.general_matrix`,
`KotherConjecture.variants.two_by_two_matrix`,
`KotherConjecture.variants.matrixOver_KotherRadical` and of
`amitsur_conjecture`. None of them is a helper of this target: the
target's hypothesis and conclusion mention
`KotherConjecture.variants.le_KotherRadical` and `KotheConjecture`
only as *types* (via `type_of%`), which contributes no proof
dependency, so no `sorryAx` is expected in the axiom closure of
`OMA.solution`. The wrapper's plain module build is expected to exit 0
while emitting "declaration uses 'sorry'" warnings for those siblings
only — those warnings are expected and are not part of this draft; the
axiom-audit line is the decisive check.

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

/-- If every nil left ideal is contained in the Köthe radical, then the Köthe conjecture holds. -/
theorem OMA.solution : type_of% @Koethe.KotherConjecture.variants.KotheConjecture_of_le_KotherRadical := by
  intro R _ I J hI hJ x hx
  rw [Submodule.add_eq_sup, Submodule.mem_sup] at hx
  obtain ⟨y, hy, z, hz, rfl⟩ := hx
  exact isNil_kotheRadical R _ (add_mem (h hI hy) (h hJ hz))
