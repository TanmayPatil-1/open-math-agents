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

public import FormalConjectures.Wikipedia.InvariantSubspaceProblem

/-!
# Invariant subspace — non-separable case, draft for
`InvariantSubspaceProblem.Invariant_subspace_problem_non_separable` (R3-A16)

*References:*
- [Wikipedia, Invariant subspace problem](https://en.wikipedia.org/wiki/Invariant_subspace_problem)
- [Chalendar-Partington](https://arxiv.org/abs/2507.21834) (cited in the FC file)

DRAFT — agent-produced formalization of a published result; no discovery
credit is claimed. The statement of
`Invariant_subspace_problem_non_separable` is NOT re-declared here:
it is pinned by `type_of%
@InvariantSubspaceProblem.Invariant_subspace_problem_non_separable`
against the imported FC declaration itself
(`FormalConjectures/Wikipedia/InvariantSubspaceProblem.lean`, vendored
FC snapshot pin 9097e2f90e66d2f6244209cb1c07f7120d17ec53, file md5
fb7ac1bdd0b6520eb978764f648818ac, sha256
d0bd49d69338850165bdc0173f12c702488a7680271148bf8f23d2702c6a2460,
156 lines; the target segment is FC lines 88–127 — helper lemma 88–93,
docstring 95–98, attribute 99, statement 100–102, proof body 103–127).
The proof body below is ported verbatim from FC lines 103–127
(script-spliced, diff-verified byte-identical), preceded by exactly one
added line, `intro H _ _ _ h T`: under the pin, the FC statement binders
(`H`, the `NormedAddCommGroup` / `InnerProductSpace` / `CompleteSpace`
instances, `h`, `T`) are part of the goal's pi-type rather than named
hypotheses as in the FC file, so they are introduced under their FC names
before the FC body (the Selfridge P2R5-29 precedent for the same pin
pattern, as in the sibling P2R5-45 draft).

INTRO-LINE CORRECTION to STEP0.md: STEP0 recorded the added line as
`intro H _ _ h T` (two underscores). That is WRONG — the pinned type
has THREE instance binders after `H` (`NormedAddCommGroup`,
`InnerProductSpace`, `CompleteSpace`), so two underscores would bind
`h` to the `CompleteSpace` instance and `T` to the non-separable
hypothesis, leaving the operator unintroduced and breaking the body.
The draft uses `intro H _ _ _ h T` (three underscores, six names for
six binders). The GO verdict is unaffected.

Proof route (as recorded in the FC file): let `W` be the closure of the
span of the orbit `{x, Tx, T^2 x, ...}` of any non-zero vector `x`
(such an `x` exists since a non-separable space is non-trivial, via the
in-file helper lemma below). Then `W` is non-zero since `x ∈ W`
(`Submodule.le_topologicalClosure`, `Submodule.subset_span`); it is
not `⊤` since it is separable (the orbit is countable, `Set.countable_range`,
and separability survives `span` and `closure`) while `H` is not; it is
closed (`isClosed_closure`); and it is invariant since `T` maps the
orbit into itself (`pow_succ'`), hence the span into the span, hence
the closure into the closure (`Submodule.topologicalClosure_map`,
`Submodule.topologicalClosure_mono`, `Submodule.map_span`).

In-file dependencies, carried by the import (NOT re-proved here, exactly
as the sibling P2R5-45 draft carries the `ClosedInvariantSubspace`
structure): `InvariantSubspaceProblem.ClosedInvariantSubspace`
(structure, FC lines 35–40 — a definition, no proof body), used as the
`refine ⟨⟨W, ?_, ?_, isClosed_closure, ?_⟩⟩` target; and
`TopologicalSpace.nontrivial_of_not_separableSpace` (lemma, FC lines
88–93 — proved, sorry-free), used as `have :=
TopologicalSpace.nontrivial_of_not_separableSpace h` to get
`Nontrivial H`. Everything else is standard Mathlib, each name
declaration-pinned in the vendored Mathlib (v4.33.1) by STEP0 §3
(`not_subsingleton_iff_nontrivial`, `exists_ne`,
`Submodule.le_topologicalClosure`, `Submodule.subset_span`,
`Submodule.mem_bot`, `Set.countable_range`, `Set.Countable.isSeparable`,
`TopologicalSpace.IsSeparable.span`, `TopologicalSpace.IsSeparable.closure`,
`TopologicalSpace.isSeparable_univ_iff`, `isClosed_closure`,
`Submodule.topologicalClosure_map`, `Submodule.topologicalClosure_mono`,
`Submodule.map_span`, `pow_succ'`). Tactics used: `grind` (Lean core),
`gcongr`, `contrapose!`, `simpa`, `calc`, `rintro`, `set`, `refine`,
`obtain`, `have` — all standard. No `FormalConjecturesForMathlib`
helper, no private in-file lemma.

Helper audit (comment-stripped): the target segment (FC 88–127)
contains zero `sorry` / `admit` / `native_decide` / `decide` / `native`
tokens, and the whole FC file contains zero `decide` / `native` tokens
at all — so NO AUDIT-FLAG applies: `#print axioms OMA.solution` is
expected to list only `propext` / `Classical.choice` / `Quot.sound`,
with no `Lean.ofReduceBool` and no `sorryAx` from the dependency
closure.

SIBLING-SORRY NOTE (read before judging the module build): the FC
file contains exactly three `sorry` tokens (comment-stripped), at FC
lines 51, 141, 154 — the proof bodies of the SIBLING declarations
`Invariant_subspace_problem` (the open problem itself),
`Invariant_subspace_problem_normal_operator` and
`Invariant_subspace_problem_l1`. None is a dependency of this target,
so none contributes `sorryAx` to `OMA.solution`; the wrapper's plain
module build is expected to exit 0 while emitting "declaration uses
'sorry'" warnings for those siblings only — those warnings are expected
and are not part of this draft; the axiom-audit line is the decisive
check.

Compile note: this draft imports the FC module, so the queue wrapper
first builds that module (`lake build
'FormalConjectures.Wikipedia.InvariantSubspaceProblem'`, plain build —
not `--wfail`, per the sibling-sorry note above). No
`InvariantSubspaceProblem.olean` exists yet in the vendored tree, so
the module build is required, not optional.

AI disclosure: this draft was produced by an AI agent (Bucephalus fleet, Muse)
under the program's standing rules. The proof is a port of the complete proof
already present in the FC file, not a new mathematical result.
-/

@[expose] public section

open InvariantSubspaceProblem

/--
Every bounded linear operator `T : H → H` on a non-separable Hilbert space `H` has a
non-trivial closed `T`-invariant subspace. Such an invariant space is given by considering the
closure of the linear span of the orbit of any single non-zero vector. -/
theorem OMA.solution : type_of% @InvariantSubspaceProblem.Invariant_subspace_problem_non_separable := by
  -- Added line (not in FC): under the pin the FC statement binders are part of
  -- the goal's pi-type, so introduce them under their FC names before the FC body.
  -- THREE underscores: H is followed by three instance binders
  -- (NormedAddCommGroup, InnerProductSpace, CompleteSpace) — see the
  -- INTRO-LINE CORRECTION in the header.
  intro H _ _ _ h T
  have := TopologicalSpace.nontrivial_of_not_separableSpace h
  obtain ⟨x, hx⟩ := exists_ne (0 : H)
  -- W = closure of span of orbit {x, Tx, T²x, ...}
  set S := Set.range (fun n : ℕ => (T ^ n) x) with hS_def
  set W := (Submodule.span ℂ S).topologicalClosure with hW_def
  refine ⟨⟨W, ?_, ?_, isClosed_closure, ?_⟩⟩
  · -- x ∈ W and x ≠ 0
    have : x ∈ (W : Submodule ℂ H) :=
      Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨0, by simp⟩)
    grind [Submodule.mem_bot]
  · --W is separable (orbit countable → span separable → closure separable) but H isn't
    have hsep : TopologicalSpace.IsSeparable (W : Set H) :=
      ((Set.countable_range _).isSeparable).span.closure
    contrapose h
    simpa [h, TopologicalSpace.isSeparable_univ_iff] using hsep
  · -- T maps orbit into orbit, hence span into span, hence closure into closure
    calc Submodule.map T.toLinearMap (Submodule.span ℂ S).topologicalClosure
        ≤ (Submodule.map T.toLinearMap (Submodule.span ℂ S)).topologicalClosure :=
          Submodule.topologicalClosure_map T _
      _ ≤ (Submodule.span ℂ S).topologicalClosure := by
            apply Submodule.topologicalClosure_mono
            rw [Submodule.map_span]
            gcongr
            rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
            exact ⟨n + 1, by simp [pow_succ']⟩
