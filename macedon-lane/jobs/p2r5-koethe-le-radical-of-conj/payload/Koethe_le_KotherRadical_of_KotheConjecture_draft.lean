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
# Köthe conjecture — ≤ Köthe-radical form from the Köthe conjecture (P2R5-48)

*Reference:* [Wikipedia, Köthe
conjecture](https://en.wikipedia.org/wiki/K%C3%B6the_conjecture)

DRAFT — agent-produced formalization of a published result; no discovery
credit is claimed. The statement of
`Koethe.KotherConjecture.variants.le_KotherRadical_of_KotheConjecture` is
NOT re-declared here: it is pinned by `type_of%
@Koethe.KotherConjecture.variants.le_KotherRadical_of_KotheConjecture`
against the imported FC declaration itself
(`FormalConjectures/Wikipedia/Koethe.lean`, vendored FC snapshot pin
9097e2f90e66d2f6244209cb1c07f7120d17ec53, file md5
be69d9ddf2ce2853ece54e3f757c1ab7, 430 lines; the target segment is FC
lines 254–278 — docstring 254, attribute 255, statement 256–258,
proof 259–278). The proof body below is ported verbatim from FC lines
259–278 (script-spliced, diff-verified byte-identical), with exactly ONE
adaptation line, `intro h`, inserted before the spliced body: in FC the
hypothesis `h` is a signature binder of the declaration and is already in
scope in its proof body, whereas in the draft the whole implication is the
type of `OMA.solution`, so `h` must be introduced explicitly before the FC
tactic sequence runs verbatim. The in-file helper it uses —
`IsNil.map_mulRight` (FC lines 105–111, proved in-file and sorry-free) — is a separate in-file
declaration, used from the imported FC module exactly as the FC proof does,
not re-proved here; it in turn uses only Mathlib lemmas
(`Submodule.mem_map`, `L.mul_mem_left`, `LinearMap.mulRight_apply`,
`pow_succ`, `mul_assoc`, `mul_pow_mul`). The `IsNil` predicate (FC line
41) is used as a type. Closure: 3 nodes, depth 1 (per DISC-SCAN5), CLEAN.

Proof route (as recorded in the FC file): the union of all nil left ideals
is a nil two-sided ideal. Let `K` be the two-sided ideal whose carrier is
that union, as a set `{x | ∃ L : Ideal R, IsNil L ∧ x ∈ L}`; it is closed
under addition because the sum `L + L'` of two nil left ideals is nil by
the hypothesis `h` (the Köthe conjecture), closed under negation and
under left and right multiplication (right multiplication via
`IsNil.map_mulRight`), and every element of `K` lies in some nil left
ideal, so `K` itself is nil (`hK`). An element `x` of a nil left ideal `I`
lies in `K`, and `K ≤` the Köthe radical (`le_sSup hK`), so `x`
lies in the Köthe radical.

SIBLING-SORRY NOTE (read before judging the module build): the FC file
contains exactly six `sorry` tokens (comment-stripped), at FC lines
116, 122, 130, 137, 145 and 428 — the proof bodies of the still-open
formulations `KotheConjecture`, `KotherConjecture.variants.le_KotherRadical`,
`KotherConjecture.variants.general_matrix`,
`KotherConjecture.variants.two_by_two_matrix`,
`KotherConjecture.variants.matrixOver_KotherRadical` and of
`amitsur_conjecture`. None of them is a helper of this target: the
target's hypothesis and conclusion mention `KotheConjecture` and
`KotherConjecture.variants.le_KotherRadical` only as *types* (via
`type_of%`), which contributes no proof dependency, so no `sorryAx` is
expected in the axiom closure of `OMA.solution`. The wrapper's plain
module build is expected to exit 0 while emitting "declaration uses
'sorry'" warnings for those siblings only — those warnings are
expected and are not part of this draft; the axiom-audit line is the
decisive check.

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

open Koethe

/-- The Köthe conjecture implies that every nil left ideal is contained in the Köthe radical. -/
theorem OMA.solution : type_of% @Koethe.KotherConjecture.variants.le_KotherRadical_of_KotheConjecture := by
  intro h
  intro R _ I hI
  -- The union of all nil left ideals is a nil two-sided ideal.
  let K : TwoSidedIdeal R := .mk' {x | ∃ L : Ideal R, IsNil L ∧ x ∈ L}
    ⟨⊥, fun x hx => by rw [Ideal.mem_bot] at hx; exact hx ▸ IsNilpotent.zero,
      Submodule.zero_mem _⟩
    (by
      rintro x y ⟨L, hL, hx⟩ ⟨L', hL', hy⟩
      exact ⟨L + L', h L L' hL hL', Submodule.add_mem_sup hx hy⟩)
    (by rintro x ⟨L, hL, hx⟩; exact ⟨L, hL, neg_mem hx⟩)
    (by rintro x y ⟨L, hL, hy⟩; exact ⟨L, hL, L.mul_mem_left _ hy⟩)
    (by
      rintro x y ⟨L, hL, hx⟩
      exact ⟨Submodule.map (LinearMap.mulRight R y) L, hL.map_mulRight y,
        Submodule.mem_map_of_mem hx⟩)
  have hK : IsNil K := fun x hx => by
    obtain ⟨L, hL, hx⟩ := (TwoSidedIdeal.mem_mk' _ _ _ _ _ _ x).mp hx
    exact hL x hx
  intro x hx
  have hxK : x ∈ K := (TwoSidedIdeal.mem_mk' _ _ _ _ _ _ x).mpr ⟨I, hI, hx⟩
  exact TwoSidedIdeal.le_iff.mp (le_sSup hK) hxK
