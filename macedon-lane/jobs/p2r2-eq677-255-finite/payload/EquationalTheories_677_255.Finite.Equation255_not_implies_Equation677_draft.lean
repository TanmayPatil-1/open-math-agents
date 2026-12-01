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
# Equational Theories 677/255 — draft for `Finite.Equation255_not_implies_Equation677` (P2R2-07)

*Reference:* [Equational Theories project](https://teorth.github.io/equational_theories/implications/?677&finite)

DRAFT — agent-produced port of a proof already present in the Formal Conjectures
file; no discovery credit is claimed. The `Magma` class, the `◇` notation, the
`Equation255` / `Equation677` abbreviations and the target theorem below are
byte-identical to `FormalConjectures/Other/EquationalTheories_677_255.lean`
(vendored FC snapshot, file md5 `e06a15387baf263a5d6a041c9b836f8f`); the proof is
the FC file's proof verbatim. Statement fidelity was checked by script-diff
(see `CHECKPOINT.md` §3).

Attribution: the Equational Theories project
(teorth.github.io/equational_theories) — the Fin 3 magma witness with operation
table `![![1, 2, 0], ![2, 0, 1], ![0, 1, 2]]` and the proof are the project's,
as recorded in the Formal Conjectures file. The sibling non-finite direction
`Equation255_not_implies_Equation677` is the separate target P2R2-06; the
reverse direction `Equation677_not_implies_Equation255` is already proved
in-tree (`proofs/EquationalTheories_677_255.Equation677_not_implies_Equation255.lean`).

AI disclosure: this draft was produced by an AI agent (Bucephalus fleet, Muse)
under the Macedon program's standing rules.

Proof route (the FC proof, unchanged): the witness is `Fin 3` with the table
above. Equation 255 holds by `fin_cases` + `rfl` on each of the three elements;
Equation 677 fails by `of_decide_eq_false rfl` (the universal statement over
`Fin 3` is decidable and evaluates to false). Finiteness is
`Finite.intro (Fintype.equivFin _)`. Fully decidable; no `sorry`, no
`native_decide`, no extra axioms expected beyond `propext` / `Classical.choice` /
`Quot.sound`.

Environment note: the declarations are restated in-file (rather than imported
from `FormalConjectures.Other.EquationalTheories_677_255`) because the vendored
FC tree's build cache contains no olean for that module (only two
`ErdosProblems` oleans are built), so an import would fail at the import step
under `lake env lean`. At ship time this file is repackaged into the OMA
proof-file form — `import FormalConjectures.Other.EquationalTheories_677_255`
plus an `OMA.solution : type_of% @EquationalTheories_677_255.Finite.Equation255_not_implies_Equation677`
pin — where the statement is referenced, not restated, so no drift is possible.
-/

@[expose] public section

namespace EquationalTheories_677_255

class Magma (α : Type) where
  op : α → α → α

infix:65 " ◇ " => Magma.op

abbrev Equation255 (G: Type) [Magma G] := ∀ x : G, x = ((x ◇ x) ◇ x) ◇ x

abbrev Equation677 (G: Type) [Magma G] := ∀ x y : G, x = y ◇ (x ◇ ((y ◇ x) ◇ y))

/-- Note that this is a stronger form of `Equation255_not_implies_Equation677`. -/
@[category research solved, AMS 8]
theorem Finite.Equation255_not_implies_Equation677 :
    ∃ (G : Type) (_ : Magma G), Finite G ∧ Equation255 G ∧ ¬ Equation677 G :=
  ⟨Fin 3, ⟨![![1, 2, 0], ![2, 0, 1], ![0, 1, 2]]⟩, Finite.intro (Fintype.equivFin _),
    fun x ↦ by fin_cases x <;> rfl, of_decide_eq_false rfl⟩

end EquationalTheories_677_255
