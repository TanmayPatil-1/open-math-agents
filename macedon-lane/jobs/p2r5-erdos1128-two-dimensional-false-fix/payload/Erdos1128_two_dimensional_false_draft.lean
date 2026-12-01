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

public import FormalConjectures.ErdosProblems.«1128»

/-!
# Erdős Problem 1128 — two-dimensional falsity, draft for
`Erdos1128.erdos_1128.variants.two_dimensional_false` (P2R5-63)

*Reference:* [erdosproblems.com/1128](https://www.erdosproblems.com/1128);
Prikry–Mills (1978, unpublished) for the three-dimensional problem;
the two-dimensional falsity here is proved directly by the ordering
colouring (Sierpiński's $\omega_1 \not\to (\omega_1)^2_2$ is the
pairs analogue; Erdős–Rado gives
$(2^{\aleph_0})^+ \to (\aleph_1)^2_{\aleph_0}$ instead).

DRAFT — agent-produced formalization of a published result; no discovery
credit is claimed. The statement of `two_dimensional_false` is NOT
re-declared here: it is pinned by
`type_of% @Erdos1128.erdos_1128.variants.two_dimensional_false`
against the imported FC declaration itself
(`FormalConjectures/ErdosProblems/1128.lean`, vendored FC snapshot pin
9097e2f90e66d2f6244209cb1c07f7120d17ec53, file md5
a586d1a5ff82eefb8666e01661f4e7f2, sha256
e8bf2b994f3d3f12036ad59f70460e695e622f0b49ad4b47e09c2769d40e9bf1,
301 lines; the target segment is FC lines 213–299 — docstring
213–229, attribute 230, statement 231–236, proof body 237–299).

Proof route (as recorded in the FC file): the FC proof of
`two_dimensional_false` is complete in-file (63-line proof body, FC
lines 237–299), and the draft proof body below is that body spliced
verbatim (script-spliced, diff-verified byte-identical). Its only
in-file dependency is the `private` lemma `countable_Iio_omega1`
(FC lines 58–73), which is not available to an importing file, so the
draft re-declares it locally — together with its own sole in-file
dependency, the `private` lemma `countable_Iio_of_lt_omega1`
(FC lines 49–52) — both with statement + proof body spliced verbatim
from the FC file. The FC `@[category API, AMS 5]` attribute lines
(48, 57) are dropped on the two local re-declarations (FC-repo-only
annotation; not needed for the proof). The `set_option ... in`
prefix (FC line 54) is kept on the second helper exactly as in the
FC file. Everything else the proof uses is Mathlib, or the public
`Omega1` abbreviation (FC line 45) used from the imported FC module
via `open Erdos1128`, exactly as the FC proof does. The sibling
`countable_subset_bdd` (FC lines 76–104) is NOT a dependency of this
target (it serves only the Prikry–Mills sketches) and is not
re-declared.

Proof idea (FC docstring): the ordering colouring
$f(\alpha, \beta) = 0$ iff $\alpha < \beta$ has no uncountable
monochromatic product rectangle $A_1 \times B_1$ — colour 0 would
force every element of $A_1$ strictly below every element of $B_1$,
bounding $A_1$ (hence countable, since initial segments of $\omega_1$
are countable); colour 1 is symmetric with the roles swapped, using
unboundedness of $B_1$ above the successor of a point of $A_1$.

Helper / native-code audit: the whole dependency segment (helpers
FC lines 47–73; target FC lines 213–299) is free of placeholder and
native-code tokens — comment-stripped check (nesting-aware strip):
0 placeholders, 0 `admit`, 0 `native_decide`, and the word `native`
occurs nowhere in the entire FC file. The target proof body contains
exactly two plain kernel `decide`s (FC lines 274, 298 — closing
`(0 : Fin 2) ≠ 1` / `(1 : Fin 2) ≠ 0` side-goals); these are kernel
`decide`, NOT native code, so NO AUDIT-FLAG applies:
`#print axioms OMA.solution` is expected to list only `propext` /
`Classical.choice` / `Quot.sound` (no placeholder axiom, no
`Lean.ofReduceBool`).

Sibling-placeholder note (read before the module build): the FC file
contains exactly two placeholder proofs in sibling declarations that
are NOT dependencies of `two_dimensional_false`:
`erdos_1128.prikryMills` (FC line 134) and
`erdos_1128.variants.prikryMills_explicit` (FC line 211). A plain
module build therefore exits 0 WITH declaration-placeholder warnings
for those two siblings; the wrapper uses a plain build (NOT `--wfail`)
for that reason. Those warnings are expected and are not part of this
draft; the axiom audit on `OMA.solution` is the provenance check that
none of them enters this proof's closure.

Compile note: this draft imports the FC module, so the queue wrapper
first builds that module (`lake build
'FormalConjectures.ErdosProblems.«1128»'`, plain build — not
`--wfail`, per the sibling-placeholder note above). No `1128.olean`
exists yet in the vendored tree, so the module build is required, not
optional.

AI disclosure: this draft was produced by an AI agent (Bucephalus fleet, Muse)
under the program's standing rules. The proof is a port of the complete proof
already present in the FC file, not a new mathematical result.
-/

@[expose] public section

open Cardinal Set Ordinal Order

open Erdos1128

/-- The set of ordinals strictly below any $\gamma < \omega_1$ is countable. -/
private lemma countable_Iio_of_lt_omega1 {γ : Ordinal} (hγ : γ < ω_ 1) :
    (Set.Iio γ).Countable := by
  rwa [← le_aleph0_iff_set_countable, Cardinal.mk_Iio_ordinal, lift_le_aleph0,
    ← lt_aleph_one_iff, ← lt_omega_iff_card_lt]

set_option backward.isDefEq.respectTransparency false in
/-- Initial segments of ω₁ (as sets of `Omega1` elements) are countable.
This is the subtype-order version of `countable_Iio_of_lt_omega1`. -/
private lemma countable_Iio_omega1 (γ : Omega1) : (Set.Iio γ : Set Omega1).Countable := by
  -- The injection a ↦ ⟨a.1.val, a.2⟩ sends ↑(Iio γ : Set Omega1) into ↑(Iio γ.val : Set Ord)
  -- and the codomain is countable by countable_Iio_of_lt_omega1.
  have hcount := (countable_Iio_of_lt_omega1 γ.2).to_subtype
  -- Goal: (Set.Iio γ : Set Omega1).Countable = Set.Countable (Set.Iio γ)
  -- = Countable ↥(Set.Iio γ : Set Omega1) (by definition of Set.Countable)
  show Countable ↑(Set.Iio γ : Set Omega1)
  -- Use Function.Injective.countable with the injection a ↦ ⟨a.1.val, a.2⟩.
  apply Function.Injective.countable (β := ↑(Set.Iio γ.val : Set Ordinal.{0}))
    (f := fun (a : ↑(Set.Iio γ : Set Omega1)) => (⟨a.1.val, a.2⟩ : ↑(Set.Iio γ.val)))
  -- `h` arrives as an unreduced application of the injection.
  intro ⟨⟨av, hav_ω₁⟩, hav_γ⟩ ⟨⟨bv, hbv_ω₁⟩, hbv_γ⟩ h
  simp only [Subtype.mk.injEq] at h
  exact Subtype.ext (Subtype.ext h)

/-- Any countable subset of $\omega_1$ is bounded strictly below some element of $\omega_1$. -/

/--
**Two-dimensional falsity**: no 2-colouring of $\omega_1 \times \omega_1$
is guaranteed an uncountable monochromatic product rectangle. The
ordering colouring $f(\alpha, \beta) = 0$ iff $\alpha < \beta$ is
the counterexample: colour 0 would bound $A_1$ (hence countable) and
colour 1 is symmetric.
-/
theorem OMA.solution : type_of% @Erdos1128.erdos_1128.variants.two_dimensional_false := by
  -- Introduce the negation: assume every colouring has an uncountable monochromatic rectangle.
  intro h
  -- Instantiate h with the ordering colouring f(α, β) = if α < β then 0 else 1.
  specialize h (fun a b => if a.val < b.val then 0 else 1)
  obtain ⟨A₁, B₁, hA_unc, hB_unc, c, hcol⟩ := h
  -- Key tool: bounded subsets of ω₁ (Omega1) are countable.
  -- Proof: if A₁ ⊆ Iio γ for some γ : Omega1, then A₁ ⊆ Iio γ and Iio γ is countable.
  -- Contrapositive: uncountable subsets of ω₁ are not bounded (i.e., cofinal in ω₁).
  have A₁_unbdd : ∀ γ : Omega1, ∃ a ∈ A₁, γ ≤ a := by
    intro γ
    by_contra! hbdd
    exact hA_unc (Set.Countable.mono (fun a ha => hbdd a ha) (countable_Iio_omega1 γ))
  have B₁_unbdd : ∀ γ : Omega1, ∃ b ∈ B₁, γ ≤ b := by
    intro γ
    by_contra! hbdd
    exact hB_unc (Set.Countable.mono (fun b hb => hbdd b hb) (countable_Iio_omega1 γ))
  -- A₁ and B₁ are both nonempty (since uncountable sets are nonempty).
  have hA_ne : A₁.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    exact hA_unc (hemp ▸ Set.countable_empty)
  have hB_ne : B₁.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    exact hB_unc (hemp ▸ Set.countable_empty)
  -- Case analysis on the colour c.
  fin_cases c
  · -- c = 0: ∀ a ∈ A₁, ∀ b ∈ B₁, a.val < b.val (since f a b = 0 iff a.val < b.val)
    -- A₁ is unbounded, so pick a ∈ A₁ with a ≥ b₀ for some b₀ ∈ B₁.
    obtain ⟨b₀, hb₀⟩ := hB_ne
    obtain ⟨a, haA, hba⟩ := A₁_unbdd b₀
    -- hcol a haA b₀ hb₀ says f a b₀ = 0, i.e., a.val < b₀.val.
    have hcol_val : a.val < b₀.val := by
      have h0 := hcol a haA b₀ hb₀
      simp only [Fin.isValue] at h0
      split_ifs at h0 with hlt
      · exact hlt
      · exact absurd h0 (by decide)
    -- But hba : b₀ ≤ a (as Omega1 elements), so b₀.val ≤ a.val. Contradiction.
    exact absurd hcol_val (not_lt.mpr (Subtype.mk_le_mk.mp hba))
  · -- c = 1: ∀ a ∈ A₁, ∀ b ∈ B₁, f a b = 1, i.e., ¬(a.val < b.val).
    -- B₁ is unbounded. Use B₁_unbdd with the successor of some a₀ ∈ A₁.
    obtain ⟨a₀, ha₀⟩ := hA_ne
    -- The successor a₀.val + 1 is still below ω₁ (since ω₁ is a limit ordinal).
    have ha₀_succ_lt : a₀.val + 1 < ω_ 1 := by
      rw [← succ_eq_add_one]; exact (isSuccLimit_omega 1).succ_lt a₀.2
    obtain ⟨b', hb'B, hb'_ge⟩ := B₁_unbdd ⟨a₀.val + 1, ha₀_succ_lt⟩
    -- hb'_ge : ⟨a₀.val + 1, _⟩ ≤ b', so a₀.val + 1 ≤ b'.val, so a₀.val < b'.val.
    have hlt : a₀.val < b'.val := by
      have hle := Subtype.mk_le_mk.mp hb'_ge
      -- a₀.val < a₀.val + 1 ≤ b'.val
      have h_lt_succ : a₀.val < a₀.val + 1 := by
        rw [← succ_eq_add_one]; exact lt_succ a₀.val
      exact lt_of_lt_of_le h_lt_succ hle
    -- But hcol a₀ ha₀ b' hb'B = 1 means f a₀ b' = 1, i.e., ¬(a₀.val < b'.val).
    have hcol_val : ¬ (a₀.val < b'.val) := by
      have h1 := hcol a₀ ha₀ b' hb'B
      -- h1 : (if a₀.val < b'.val then 0 else 1) = 1
      simp only [Fin.isValue] at h1
      by_contra h_lt
      simp only [h_lt, ↓reduceIte] at h1
      exact absurd h1 (by decide)
    exact absurd hlt hcol_val
