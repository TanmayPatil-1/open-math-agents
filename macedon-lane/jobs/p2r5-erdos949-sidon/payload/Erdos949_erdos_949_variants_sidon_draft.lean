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

public import FormalConjectures.ErdosProblems.«949»

/-!
# Erd\u0151s Problem 949 — the Sidon-set variant, draft for
`erdos_949.variants.sidon` (P2R5-65)

*Reference:* [erdosproblems.com/949](https://www.erdosproblems.com/949)

DRAFT — agent-produced formalization of a published result; no discovery
credit is claimed. The statement of
`erdos_949.variants.sidon` is NOT re-declared here: it is pinned by
`type_of% @Erdos949.erdos_949.variants.sidon` against the imported FC
declaration itself
(`FormalConjectures/ErdosProblems/949.lean`, vendored FC snapshot pin
9097e2f90e66d2f6244209cb1c07f7120d17ec53, file md5
8853e1cb44b11ab03b03ac5609a7c162, 115 lines; the `sidon` segment is FC
lines 44–113 — docstring 44–45, attribute 46, statement 47–48, proof
49–113). The proof body below is ported verbatim from FC lines 49–113
(script-spliced, diff-verified byte-identical). The target needs NO
in-file helpers (DISC-SCAN5 closure: 1 node, depth 0, CLEAN): its named
lemmas (`zorn_subset`, `mk_real`, `mk_compl_of_infinite`,
`mk_subtype_mono`, `add_lt_of_lt`, `mul_lt_of_lt`, `mk_sdiff_eq_left_of_finite'`,
`mk_image_le`, `mk_union_le`, `mk_biUnion_le`) come from the imported
libraries, exactly as the FC proof uses them.

Proof route (as recorded in the FC file): case on whether `#S < \u1d520`
or `#S = \u1d520`. If `#S < \u1d520`, take by Zorn a maximal `A \u2286 S\u1d9c`
with `A + A` disjoint from `S`; maximality puts
`S\u1d9c \u2229 (S / 2)\u1d9c \u2286 A \u222a \u22c3 a \u2208 A, (S - a)`, and the
cardinality estimate `\u1d520 \u2264 #A + #A * #S < \u1d520` forces
`#A = \u1d520`. If `#S = \u1d520`, pick `a \u2260 0` in `S` and set
`A := (S \\ {a} - a / 2) \\ S`; Sidon-ness makes the overlap with `S`
at most a singleton, so `#A = \u1d520`, and `A + A` stays disjoint from
`S` by the Sidon property.

SIBLING-SORRY NOTE (read before judging the module build): the FC file
contains exactly one `sorry` token (comment-stripped), at FC line 42 —
the proof body of the SIBLING declaration `erdos_949` (the open parent
conjecture). It is not a helper of `erdos_949.variants.sidon`, so it
contributes no `sorryAx` to `OMA.solution`; the wrapper's plain module
build is expected to exit 0 while emitting a "declaration uses 'sorry'"
warning for that sibling only — that warning is expected and is not part
of this draft; the axiom-audit line is the decisive check.

NATIVE-CODE NOTE (P2R4-02 discipline; NO AUDIT-FLAG applies here): the
whole FC file contains zero `native` tokens (comment-stripped) — no
`native_decide`, no `decide +native` — in the target segment or anywhere
else, and the target proof uses no `decide` at all, so
`Lean.ofReduceBool` is NOT expected in the axiom closure of
`OMA.solution` (if it nevertheless appears, the verdict is AUDIT-FLAG,
not clean PASS — see the wrapper's PASS condition).

Compile note: this draft imports the FC module, so the queue wrapper
first builds that module (`lake build
'FormalConjectures.ErdosProblems.«949»'`, plain build — not `--wfail`,
per the sibling-sorry note above). No `949.olean` exists yet in the
vendored tree, so the module build is required, not optional.

AI disclosure: this draft was produced by an AI agent (Bucephalus fleet, Muse)
under the program's standing rules. The proof is a port of the complete proof
already present in the FC file, not a new mathematical result.
-/

@[expose] public section

open Cardinal Filter
open scoped Pointwise Topology

/-- Let $S\subseteq \mathbb{R}$ be a Sidon set. Must there be a set $A\subseteq \mathbb{R}\u2216S$
of cardinality continuum such that $A + A \subseteq \mathbb{R}\u2216S$? -/
theorem OMA.solution : type_of% @Erdos949.erdos_949.variants.sidon := by
  simp only [Set.add_subset_iff]
  rintro S hS
  -- We case on whether `S` has cardinality the continuum or strictly less.
  obtain hS𝔠 | hS𝔠 : #S < 𝔠 ∨ #S = 𝔠 := lt_or_eq_of_le <| by simpa using mk_set_le S
  -- If `S` has cardinality strictly less than the continuum, then we pick by Zorn `A` maximal
  -- such that both `A` and `A + A` are disjoint from `S`.
  · obtain ⟨A, ⟨hAS, hAAS⟩, hAmax⟩ := by
      refine zorn_subset {A ⊆ Sᶜ | ∀ x ∈ A,∀ y ∈ A, x + y ∉ S} ?_
      simp only [Set.ofPred_and, Set.subset_inter_iff, Set.mem_inter_iff, Set.mem_ofPred_eq, and_imp,
        and_assoc]
      refine fun C hCS hSC hC ↦ ⟨_, Set.iUnion₂_subset hCS, ?_, Set.subset_iUnion₂⟩
      simp only [Set.mem_iUnion, exists_prop, forall_exists_index, and_imp]
      rintro x A hA hx y B hB hy
      obtain ⟨D, hD, hAD, hBD⟩ := hC.directedOn _ hA _ hB
      exact hSC hD _ (hAD hx) _ (hBD hy)
    -- By construction, `A` satisfies all properties except possibly for having size the continuum.
    refine ⟨A, hAS, ?_, hAAS⟩
    -- By maximality, `Sᶜ ∩ (S / 2)ᶜ ⊆ A ∪ ⋃ a ∈ A, (S - a)`.
    replace hAmax : Sᶜ ∩ ((· / 2) '' S)ᶜ ⊆ A ∪ ⋃ a ∈ A, (· - a) '' S
    · simp only [Set.subset_def, Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_image, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, div_eq_iff_mul_eq, mul_two, exists_eq_right',
      Set.mem_union, Set.mem_iUnion, sub_eq_iff_eq_add, exists_eq_right, exists_prop,
      or_iff_not_imp_left, and_imp]
      rintro x hxS hxxS hxA
      by_contra! hxAS
      refine hxA <| hAmax ?_ (Set.subset_insert ..) (Set.mem_insert ..)
      simpa [Set.insert_subset_iff, forall_and, add_comm _ x, *] using ⟨hxAS, hAAS⟩
    -- By assumption, `#(Sᶜ ∩ (S / 2)ᶜ) = 𝔠`.
    have hS𝔠' : #↑(Sᶜ ∩ ((· / 2) '' S)ᶜ) = 𝔠
    · rw [← Set.compl_union, mk_compl_of_infinite, mk_real]
      grw [mk_union_le, Cardinal.mk_real]
      refine add_lt_of_lt aleph0_le_continuum hS𝔠 ?_
      grw [mk_image_le]
      exact hS𝔠
    -- If `#A < 𝔠`, we would then have
    -- `𝔠 = #(Sᶜ ∩ (S / 2)ᶜ) ≤ #(A ∪ ⋃ a ∈ A, (S - a)) ≤ #A + #A * #S < 𝔠`, contradiction.
    refine (mk_real ▸ mk_set_le _).eq_of_not_lt fun hA𝔠 ↦ lt_irrefl 𝔠 ?_
    calc
      𝔠 = #↑(Sᶜ ∩ ((· / 2) '' S)ᶜ) := by rw [hS𝔠']
      _ ≤ #↑(A ∪ ⋃ a ∈ A, (· - a) '' S) := mk_subtype_mono hAmax
      _ ≤ #A + #A * #S := by
        obtain rfl | hA := A.eq_empty_or_nonempty
        · simp
        have : Nonempty A := hA.coe_sort
        grw [mk_union_le, mk_biUnion_le, ciSup_le fun _ ↦ mk_image_le]
      _ < 𝔠 := add_lt_of_lt aleph0_le_continuum hA𝔠 <| mul_lt_of_lt aleph0_le_continuum hA𝔠 hS𝔠
  -- If `S` has cardinality the continuum, then we pick some `a ≠ 0` in `S` and set
  -- `A := (S \ {a} - a / 2) \ S`.
  have hSinf : S.Infinite := by simpa using aleph0_le_continuum.trans_eq hS𝔠.symm
  obtain ⟨a, ha, ha₀⟩ : ∃ a ∈ S, a ≠ 0 := (hSinf.sdiff <| Set.finite_singleton 0).nonempty
  refine ⟨(· - a / 2) '' (S \ {a}) \ S, Set.sdiff_subset_compl .., ?_, ?_⟩
  -- Since `S` is Sidon and `a ≠ 0`, `(S - a / 2) ∩ S ⊇ (S \ {a} - a / 2) ∩ S` has at most one
  -- element. In particular, `#A = #(S \ {a} - a / 2) = #S = 𝔠` as wanted.
  · rw [mk_sdiff_eq_left_of_finite' ((hSinf.sdiff <| Set.finite_singleton _).image
      sub_left_injective.injOn)]
    · simp [Cardinal.mk_image_eq sub_left_injective, *]
    · refine Set.Subsingleton.finite ?_
      rintro _ ⟨⟨x, ⟨hx, -⟩, rfl⟩, hxa⟩ _ ⟨⟨y, ⟨hy, -⟩, rfl⟩, hya⟩
      obtain rfl : x = y := by
        simpa [ha₀, eq_comm (b := x - _)] using hS _ hya _ hxa _ hx _ hy (by ring)
      rfl
  -- Since `S` is Sidon, `S \ {a} + S \ {a} - a ⊇ A + A` is disjoint from `S`, as wanted.
  · rintro _ ⟨⟨x, ⟨hx, hxa⟩, rfl⟩, -⟩ _ ⟨⟨y, ⟨hy, hya⟩, rfl⟩, -⟩ hxy
    have := hS _ hx _ ha _ hy _ hxy (by ring)
    simp_all
