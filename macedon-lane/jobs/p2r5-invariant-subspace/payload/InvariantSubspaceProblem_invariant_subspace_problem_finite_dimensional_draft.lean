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
# Invariant subspace — finite-dimensional case, draft for
`InvariantSubspaceProblem.Invariant_subspace_problem_finite_dimensional` (P2R5-45)

*References:*
- [Wikipedia, Invariant subspace problem](https://en.wikipedia.org/wiki/Invariant_subspace_problem)
- [Chalendar–Partington](https://arxiv.org/abs/2507.21834) (cited in the FC file)

DRAFT — agent-produced formalization of a published result; no discovery
credit is claimed. The statement of
`Invariant_subspace_problem_finite_dimensional` is NOT re-declared here:
it is pinned by `type_of%
@InvariantSubspaceProblem.Invariant_subspace_problem_finite_dimensional`
against the imported FC declaration itself
(`FormalConjectures/Wikipedia/InvariantSubspaceProblem.lean`, vendored
FC snapshot pin 9097e2f90e66d2f6244209cb1c07f7120d17ec53, file md5
fb7ac1bdd0b6520eb978764f648818ac, sha256
d0bd49d69338850165bdc0173f12c702488a7680271148bf8f23d2702c6a2460,
156 lines; the target segment is FC lines 53–86 — docstring 53–59,
attribute 60, statement 61–62, proof 63–86). The proof body below is
ported verbatim from FC lines 63–86 (script-spliced, diff-verified
byte-identical), preceded by exactly one added line, `intro H _ _ h
hdim T`: under the pin, the FC statement binders (`H`, the
`NormedAddCommGroup` / `NormedSpace` instances, `h`, `hdim`, `T`) are
part of the goal's pi-type rather than named hypotheses as in the FC
file, so they are introduced under their FC names before the FC body
(the Selfridge P2R5-29 precedent for the same pin pattern).

Proof route (as recorded in the FC file): since `ℂ` is algebraically
closed, `T` has an eigenvalue `c` with eigenvector `v ≠ 0` (Mathlib
`Module.End.exists_eigenvalue`), and the line `ℂ ∙ v` is a non-trivial
closed `T`-invariant subspace: it is non-zero since `v ≠ 0`
(`Submodule.span_singleton_eq_bot`); it is not `⊤` since its finrank
is 1 while `2 ≤ finrank ℂ H` (`finrank_span_singleton`, `finrank_top`);
it is closed since it is finite-dimensional
(`Submodule.closed_of_finiteDimensional`); and it is invariant since
`T v = c • v` (`hv.apply_eq_smul`) stays in the span
(`Submodule.map_le_iff_le_comap`, `Submodule.span_le`). The
`ClosedInvariantSubspace` structure is FC lines 33–40 (a definition,
no proof body). The target's `[NormedSpace ℂ H]` + `FiniteDimensional`
hypotheses are what make the finite-dimensional subspaces closed (per
the FC docstring). No in-file helper lemma is used — closure CLEAN,
1 node, depth 0 per DISC-SCAN5.

Helper audit (comment-stripped): the target segment (FC 53–86) contains
zero `sorry` / `admit` tokens, and the whole FC file contains zero
`native_decide` tokens, zero `decide +native` occurrences and zero
`decide` / `native` tokens at all — so NO AUDIT-FLAG applies: `#print
axioms OMA.solution` is expected to list only `propext` /
`Classical.choice` / `Quot.sound`, with no `Lean.ofReduceBool` and
no `sorryAx` from the dependency closure.

SIBLING-SORRY NOTE (read before judging the module build): the FC
file contains exactly three `sorry` tokens (comment-stripped), at FC
lines 51, 141, 154 — the proof bodies of the SIBLING declarations
`Invariant_subspace_problem` (the open problem itself),
`Invariant_subspace_problem_normal_operator` and
`Invariant_subspace_problem_l1`. None is a dependency of this target
(the non-separable sibling is proved, sorry-free), so none contributes
`sorryAx` to `OMA.solution`; the wrapper's plain module build is
expected to exit 0 while emitting "declaration uses 'sorry'" warnings
for those siblings only — those warnings are expected and are not part
of this draft; the axiom-audit line is the decisive check.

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
Every (bounded) linear operator `T : H → H` on a finite-dimensional normed space `H` of dimension
at least 2 has a non-trivial (closed) `T`-invariant subspace. Since `ℂ` is algebraically closed,
`T` has an eigenvector `v ≠ 0`, and the line `ℂ ∙ v` is such a subspace.

`H` is a complex normed space: with a bare `Module ℂ H` unrelated to the norm, finite-dimensional
subspaces need not be closed, and the statement fails already in complex dimension `2`. -/
theorem OMA.solution : type_of% @InvariantSubspaceProblem.Invariant_subspace_problem_finite_dimensional := by
  -- Added line (not in FC): under the pin the FC statement binders are part of
  -- the goal's pi-type, so introduce them under their FC names before the FC body.
  intro H _ _ h hdim T
  have hnt : Nontrivial H := by
    rw [← rank_pos_iff_nontrivial (R := ℂ)]
    exact lt_of_lt_of_le (by norm_num) hdim
  obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue (T : H →ₗ[ℂ] H)
  obtain ⟨v, hv⟩ := hc.exists_hasEigenvector
  have hv0 : v ≠ 0 := hv.2
  have h2 : 2 ≤ Module.finrank ℂ H := by
    have := hdim
    rw [← Module.finrank_eq_rank] at this
    exact_mod_cast this
  refine ⟨⟨Submodule.span ℂ {v}, ?_, ?_, Submodule.closed_of_finiteDimensional _, ?_⟩⟩
  · rw [Ne, Submodule.span_singleton_eq_bot]
    exact hv0
  · intro htop
    have h1 := finrank_span_singleton (K := ℂ) hv0
    rw [htop, finrank_top] at h1
    omega
  · rw [Submodule.map_le_iff_le_comap, Submodule.span_le]
    intro x hx
    rw [Set.mem_singleton_iff] at hx
    rw [hx]
    show T v ∈ Submodule.span ℂ {v}
    rw [show T v = c • v from hv.apply_eq_smul]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self v)
