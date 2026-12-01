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

public import FormalConjectures.Wikipedia.UnionClosed

/-!
# Union-closed sets conjecture — draft for `singleton_mem` (P2R5-42)

*Reference:*
[Wikipedia, Union-closed sets conjecture](https://en.wikipedia.org/wiki/Union-closed_sets_conjecture)
(the reference recorded in the FC file itself)

DRAFT — agent-produced formalization of a published result; no discovery
credit is claimed. The statement of
`union_closed.variants.singleton_mem` is NOT re-declared here: it is
pinned by `type_of%
@UnionClosed.union_closed.variants.singleton_mem` against the imported
FC declaration itself (`FormalConjectures/Wikipedia/UnionClosed.lean`,
vendored FC snapshot pin 9097e2f90e66d2f6244209cb1c07f7120d17ec53, file md5
f36e84b860b5d31ff7e01ac4d3f2f85e, sha256
2eed6f767e60e2103c3edb55d74416ab58961129cf89edcb0f9861b47698a265, 225
lines; the `singleton_mem` segment is FC lines 121–148 — docstring
121–124, attribute 125, statement 126–129, proof 130–148; segment
sha256 5f63fb3fbc1ec6902d941d707d73e3852915e1aee1a77224062c9c1afa10a661,
proof-body sha256
34164718e4c962ea7bd34cb45fb2b702332a2cdb59f7f35ae7aabc91bd8f12d1).

Proof route (as recorded in the FC file): the union-closed 1/2 bound
for a family `A` containing a singleton `{i}`. Take the witness `i`
itself (`use i`). Split `A` into `B` (sets not containing `i`) and `C`
(sets containing `i`). The map `insert i` injects `B` into `C`: it is
injective on `B` (erase `i` recovers the preimage) and it lands in `C`
because `insert i x = {i} ∪ x`, which is in `A` by union-closure with
the singleton `{i}`. Hence `#B ≤ #C`, and `#C + #B = #A`, so
`#A ≤ 2 * #C`, which is the claimed `(1 / 2 : ℚ) * #A ≤ #C` after
`cancel_denoms` / `norm_cast`.

Pin-form note: the pinned type carries the section variables as leading
binders (`{n : Type*}`, `[DecidableEq n]`, `{A : Finset (Finset n)}`)
followed by the hypotheses `(h_union_closed : IsUnionClosed A)`,
`(i : n)`, `(hi : {i} ∈ A)`. The proof below introduces them explicitly
(`intro n inst A h_union_closed i hi` — the instance-implicit binder
is introduced as the local instance `inst`, so `insert` / `erase` keep
their `DecidableEq` instance) and then runs the FC proof body
verbatim (script-spliced, diff-verified byte-identical to FC lines
130–148; the only added line is the `intro`). The declaration needs NO
in-file helper theorems: its transitive closure inside the FC file is
itself alone (DISC-SCAN5 closure: 1 node, depth 0, CLEAN); the only
other FC declaration it touches is the `IsUnionClosed` abbrev, a
definition in the imported module, not a theorem. The sibling
declarations of the FC file (the open `union_closed` conjecture, the
`solved` variants `yu`, `univ_card`, `family_card`, `univ_card_two`,
`sharpness`, and the open `cardinality_even_of_union_closed_tight`)
are separate declarations, not dependencies, and are not re-proved
here.

Native-code audit (P2R4-02 discipline, recorded explicitly): the whole
FC file contains ZERO `native` tokens (comment-stripped check) — no
`native_decide`, no `decide +native`, no `ofReduceBool` — in the
target segment or anywhere else. The target proof itself uses no
`decide` at all. The file's only `decide` token is the SIBLING
`univ_card_two` proof's `decide +revert +kernel` (FC line 119): a
kernel `decide`, not a native-code proof, and not a dependency of this
target. NO AUDIT-FLAG applies to this item: `#print axioms
OMA.solution` is expected to list only `propext` / `Classical.choice`
/ `Quot.sound`, with no `Lean.ofReduceBool` and no `sorryAx`. (If
`Lean.ofReduceBool` nevertheless appears, the verdict is AUDIT-FLAG,
not a clean PASS — see the wrapper / queue request.)

Sibling-`sorry` note (read before judging the module build): the FC
file contains exactly five `sorry` tokens (comment-stripped), at FC
lines 64, 77, 91, 108, 223 — the proof bodies of the SIBLING
declarations `union_closed` (the still-open conjecture, line 64),
`union_closed.variants.yu` (77), `union_closed.variants.univ_card`
(91), `union_closed.variants.family_card` (108), and
`union_closed.variants.cardinality_even_of_union_closed_tight` (223).
None is a helper of `singleton_mem` and this proof does not depend on
any of them, so none contributes `sorryAx` to `OMA.solution`. The queue
wrapper's plain module build (NOT `--wfail`) is therefore expected to
exit 0 while emitting "declaration uses 'sorry'" warnings for those
siblings; those warnings are expected and are not part of this draft.
The axiom-audit line is the decisive check.

Compile note: this draft imports the FC module, so the queue wrapper
first builds that module (`lake build
'FormalConjectures.Wikipedia.UnionClosed'`, plain build — not
`--wfail`, per the sibling-`sorry` note above). No
`UnionClosed.olean` exists yet in the vendored tree, so the module
build is required, not optional.

AI disclosure: this draft was produced by an AI agent (Bucephalus
fleet, Muse) under the program's standing rules. The proof is a port of
the complete proof already present in the FC file, not a new
mathematical result.
-/

@[expose] public section

open Finset

theorem OMA.solution : type_of% @UnionClosed.union_closed.variants.singleton_mem := by
  intro n inst A h_union_closed i hi
  use i
  set B : Finset (Finset n) := {x ∈ A | i ∉ x}
  set C : Finset (Finset n) := {x ∈ A | i ∈ x}
  have h₁ : (B : Set <| Finset n).InjOn (insert i) := by
    simp only [Set.InjOn, coe_filter, Set.mem_ofPred_eq, and_imp, B]
    rintro x - hx y - hy hxy
    have := congr(($hxy).erase i)
    rwa [erase_insert hx, erase_insert hy] at this
  have h₂ : (B : Set <| Finset n).MapsTo (insert i) C := by
    simp only [Set.MapsTo, coe_filter, Set.mem_ofPred_eq, mem_insert, true_or, and_true,
      and_imp, B, C]
    intro x hx hix
    rw [Finset.insert_eq]
    exact h_union_closed _ hi _ hx
  have h₃ : #B ≤ #C := Finset.card_le_card_of_injOn _ h₂ h₁
  have h₄ : #C + #B = #A := by rw [card_filter_add_card_filter_not]
  have : #A ≤ 2 * #C := by omega
  cancel_denoms
  norm_cast
