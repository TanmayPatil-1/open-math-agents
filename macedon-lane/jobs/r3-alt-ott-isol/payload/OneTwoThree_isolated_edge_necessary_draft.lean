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

public import FormalConjectures.Paper.OneTwoThreeConjecture

/-!
# The 1-2-3 conjecture — draft for `one_two_three_conjecture.variants.isolated_edge_necessary` (R3-A18)

*References:*
 - [KLT04] Karoński, M., Łuczak, T. and Thomason, A. (2004). "Edge weights and vertex colours."
   *J. Combin. Theory Ser. B* 91, pp. 151--157.
 - [Ke24] Keusch, R. (2024). "A solution to the 1-2-3 conjecture."
   *J. Combin. Theory Ser. B* 166, pp. 183--202.
   [arXiv:2303.02611](https://arxiv.org/abs/2303.02611)

DRAFT — agent-produced formalization of a published result; no discovery
credit is claimed. The statement of
`one_two_three_conjecture.variants.isolated_edge_necessary` is NOT
re-declared here: it is pinned by
`type_of% @OneTwoThreeConjecture.one_two_three_conjecture.variants.isolated_edge_necessary`
against the imported FC declaration itself
(`FormalConjectures/Paper/OneTwoThreeConjecture.lean`, vendored FC snapshot
pin 9097e2f90e66d2f6244209cb1c07f7120d17ec53, file md5
808ecd3fbc81ea1efe840747e054066f, 155 lines; the `isolated_edge_necessary`
segment is FC lines 101–124 — docstring 101–106, attribute 107, statement
108–109, proof 110–124). The proof body below is ported verbatim from FC
lines 110–124, and the docstring above `OMA.solution` is ported verbatim
from FC lines 101–106. The sibling declarations of that file (the main
`one_two_three_conjecture`, `variants.one_to_five`,
`variants.one_to_thirty`, `variants.two_weights_insufficient`) are separate
targets and are not included here; the main conjecture and the
`one_to_five` / `one_to_thirty` variants are unproved in the FC file
(placeholder proof bodies) and are not dependencies of this proof.

Proof route (as recorded in the FC file): a single edge `K₂` has no
vertex-colouring edge weighting at all — both endpoints receive the weight
of the unique edge as their weighted degree, so the two weighted degrees
can never differ. Formally: incidence finsets by finite case analysis,
weighted-degree equations closed by `simp only`.

Compile note: this draft imports the FC module, so the queue wrapper
first builds that module (`lake build
'FormalConjectures.Paper.OneTwoThreeConjecture'`, plain build — not
`--wfail`, since the module contains the unproved main conjecture and
`one_to_five` / `one_to_thirty` variants, whose placeholder proofs
would fail `--wfail`; a plain build exits 0 with warnings). The imported
module's placeholder warnings are not part of this draft and do not
affect the axiom audit of `OMA.solution` below.

AI disclosure: this draft was produced by an AI agent (Bucephalus fleet, Muse)
under the program's standing rules. The proof is a port of the complete proof
already present in the FC file, not a new mathematical result.
-/

@[expose] public section

open SimpleGraph Finset OneTwoThreeConjecture

/--
**The hypothesis "no isolated edge" is necessary.**

A single edge `K₂` has no vertex-colouring edge weighting at all: both endpoints receive the
weight of the unique edge as their weighted degree.
-/
theorem OMA.solution : type_of% @OneTwoThreeConjecture.one_two_three_conjecture.variants.isolated_edge_necessary := by
  rintro ⟨w, hw⟩
  refine hw 0 1 (by decide) ?_
  have h : ∀ v : Fin 2, (completeGraph (Fin 2)).incidenceFinset v = {s(0, 1)} := by
    intro v
    ext e
    rw [mem_incidenceFinset, Finset.mem_singleton]
    refine ⟨fun ⟨he, hv⟩ => ?_, fun he => ?_⟩
    · induction e with
      | h a b =>
        rw [mem_edgeSet, completeGraph_eq_top, top_adj] at he
        fin_cases a <;> fin_cases b <;> first | exact absurd rfl he | rfl | exact Sym2.eq_swap
    · subst he
      refine ⟨by rw [mem_edgeSet, completeGraph_eq_top, top_adj]; decide, ?_⟩
      fin_cases v <;> simp
  simp only [weightedDegree, h, Finset.sum_singleton]
