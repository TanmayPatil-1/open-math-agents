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
# Union-closed sets conjecture — draft for `sharpness` (R2-ALT-UC-SHARPNESS)

*Reference:*
[Wikipedia, Union-closed sets conjecture](https://en.wikipedia.org/wiki/Union-closed_sets_conjecture)
(the reference recorded in the FC file itself)

DRAFT — agent-produced formalization of a published result; no discovery
credit is claimed. The statement of
`union_closed.variants.sharpness` is NOT re-declared here: it is
pinned by `type_of%
@UnionClosed.union_closed.variants.sharpness` against the imported
FC declaration itself (`FormalConjectures/Wikipedia/UnionClosed.lean`,
vendored FC snapshot pin 9097e2f90e66d2f6244209cb1c07f7120d17ec53, file md5
f36e84b860b5d31ff7e01ac4d3f2f85e, sha256
2eed6f767e60e2103c3edb55d74416ab58961129cf89edcb0f9861b47698a265, 225
lines; the `sharpness` segment is FC lines 150–202 — docstring
150–153, attribute 154, statement 155–157, proof 158–202; segment
sha256 d907940d97090fbcdab9a6b19a83d8fdd4263f9ab67516f99794eddf410636f0,
proof-body sha256
c464394819b30d48baa55b3ead8fae89f2c31c6ab416c3f29d802639e769053d).

Proof route (as recorded in the FC file): the union-closed sets
conjecture is sharp — replacing the constant `1/2` by any larger `c`
makes the statement false. Witness: the full powerset family `A = univ`
(`#A = 2 ^ Fintype.card n`), which is not the singleton-empty family
and is union-closed (`isUnionClosed_univ`). For any `i`, exactly
`2 ^ (Fintype.card n - 1)` members of `univ` contain `i` (they are the
image of `(univ.erase i).powerset` under `insert i`, injective by
erasing `i`), so `c * #A` exceeds that count whenever `c > 1/2` — a
contradiction via `linear_combination`. The empty-`n` case is
discharged first by specializing `h` to `∅`.

Pin-form note: the pinned type carries the section variables as leading
binders (`{n : Type*}`, `[DecidableEq n]`) followed by the theorem's own
`[Fintype n]` instance and the explicit binders `(c : ℝ)`,
`(hc : 1 / 2 < c)`. The section variable `{A : Finset (Finset n)}` is
NOT a binder of the pinned type: Lean variable-inclusion drops it,
because the statement quantifies its own `∀ A` (shadowing, not using,
the section variable) and neither the statement nor the FC proof body
references section-`A`. The proof below therefore introduces
(`intro n instDec instF c hc` — the instance-implicit binders are
introduced as the local instances `instDec` / `instF`, so `univ` /
`Fintype.card` resolve) and then runs the FC proof body verbatim
(script-spliced, diff-verified byte-identical to FC lines 158–202; the
only added line is the `intro`). The body's `let A := univ` introduces
its own local `A` exactly as in the FC file. The declaration needs NO
other in-file helper theorem: its only in-file dependencies are the
`IsUnionClosed` abbrev (a definition in the imported module, FC lines
40–41) and the proved `isUnionClosed_univ` lemma (FC lines 44–46). The
sibling declarations of the FC file (the open `union_closed`
conjecture, the `solved` variants `yu`, `univ_card`, `family_card`,
`univ_card_two`, `singleton_mem`, and the open
`cardinality_even_of_union_closed_tight`) are separate declarations,
not dependencies, and are not re-proved here.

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
None is a helper of `sharpness` and this proof does not depend on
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

theorem OMA.solution : type_of% @UnionClosed.union_closed.variants.sharpness := by
  intro n instDec instF c hc
  intro h
  -- We can safely assume `n` is nonempty.
  obtain hn | hn := isEmpty_or_nonempty n
  · specialize h ∅
    simp only [ne_eq, card_empty, CharP.cast_eq_zero, mul_zero, filter_empty, le_refl,
      IsEmpty.exists_iff, imp_false, not_forall, notMem_empty, exists_const, Decidable.not_not] at h
    have : ∅ ∈ (∅ : Finset (Finset n)) := by simp [h]
    simp at this
  -- Use A as the set of all subsets of `n`, which is not singleton empty and is union-closed.
  let A : Finset (Finset n) := univ
  have h_ne_singleton_empty : A ≠ {∅} := by
    have : #A = 2 ^ Fintype.card n := by simp [A]
    have : 1 < #A := by simp [this]
    intro h
    simp [h] at this
  obtain ⟨i, hi⟩ := h univ h_ne_singleton_empty (isUnionClosed_univ n)
  have hn : 1 ≤ Fintype.card n := by
    rw [Nat.add_one_le_iff]
    exact Fintype.card_pos
  -- Now the number of sets containing `i` is `2 ^ (Fintype.card n - 1)`
  have : #{x : Finset n | i ∈ x} = 2 ^ (Fintype.card n - 1) := by
    have : ({x : Finset n | i ∈ x} : Finset _) = (univ.erase i).powerset.image (insert i) := by
      ext x
      simp only [mem_filter, mem_univ, true_and, mem_image, mem_powerset, subset_erase, subset_univ]
      constructor
      · intro h
        use x.erase i
        simp [h]
      · rintro ⟨_, _, rfl⟩
        simp
    rw [this, card_image_of_injOn, card_powerset]
    · simp
    intro a ha b hb h
    simp only [coe_powerset, coe_erase, coe_univ, Set.mem_preimage, Set.mem_powerset_iff,
      Set.subset_sdiff, Set.subset_univ, Set.disjoint_singleton_right, mem_coe, true_and] at ha hb
    have := congr(($h).erase i)
    rwa [erase_insert ha, erase_insert hb] at this
  simp only [card_univ, Fintype.card_finset, Nat.cast_pow, Nat.cast_ofNat, this] at hi
  rw [pow_sub₀ _ (by simp) hn] at hi
  -- which is a contradiction.
  have : (1 / 2 : ℚ) * 2 ^ (Fintype.card n) < c * 2 ^ (Fintype.card n) := by
    gcongr
    simpa using hc
  have : (0 : ℝ) < 0 := by linear_combination this + hi
  simp at this
