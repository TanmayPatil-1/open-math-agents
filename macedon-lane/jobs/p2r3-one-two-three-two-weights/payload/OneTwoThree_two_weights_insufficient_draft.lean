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
# The 1-2-3 conjecture — draft for `one_two_three_conjecture.variants.two_weights_insufficient` (P2R3-13)

*References:*
 - [KLT04] Karoński, M., Łuczak, T. and Thomason, A. (2004). "Edge weights and vertex colours."
   *J. Combin. Theory Ser. B* 91, pp. 151--157.
 - [Ke24] Keusch, R. (2024). "A solution to the 1-2-3 conjecture."
   *J. Combin. Theory Ser. B* 166, pp. 183--202.
   [arXiv:2303.02611](https://arxiv.org/abs/2303.02611)

DRAFT — agent-produced formalization of a published result; no discovery
credit is claimed. The statement of
`one_two_three_conjecture.variants.two_weights_insufficient` is NOT
re-declared here: it is pinned by
`type_of% @OneTwoThreeConjecture.one_two_three_conjecture.variants.two_weights_insufficient`
against the imported FC declaration itself
(`FormalConjectures/Paper/OneTwoThreeConjecture.lean`, vendored FC snapshot
pin 9097e2f90e66d2f6244209cb1c07f7120d17ec53, file md5
808ecd3fbc81ea1efe840747e054066f, 155 lines; the `two_weights_insufficient`
segment is FC lines 126–153 — docstring 126–132, attribute 133, statement
134–136, proof 137–153). The proof body below is ported verbatim from FC
lines 137–153. The sibling declarations of that file (the main
`one_two_three_conjecture`, `variants.one_to_five`,
`variants.one_to_thirty`, `variants.isolated_edge_necessary`) are separate
targets and are not included here; the main conjecture and the
`one_to_five` / `one_to_thirty` variants are unproved in the FC file
(placeholder proof bodies) and are not dependencies of this proof.

Proof route (as recorded in the FC file): in `K₃` the three vertex sums are
`a + b`, `a + c`, `b + c` for the three edge weights `a, b, c`, and they are
pairwise distinct only if `a, b, c` are, which is impossible with two
available weights; hence the constant `3` in the conjecture cannot be
lowered to `2`. Formally: incidence sets by `decide`, weighted-degree
equations closed by `omega`.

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

/-- Weights `{1, 2}` do not suffice: the triangle. No `{1, 2}`-weighting of
`K₃` is a vertex-colouring weighting. (1-2-3 conjecture, Karoński–Łuczak–Thomason.) -/
theorem OMA.solution : type_of% @OneTwoThreeConjecture.one_two_three_conjecture.variants.two_weights_insufficient := by
  rintro ⟨w, hw, hcol⟩
  have h0 : (completeGraph (Fin 3)).incidenceFinset 0 = {s(0, 1), s(0, 2)} := by decide
  have h1 : (completeGraph (Fin 3)).incidenceFinset 1 = {s(0, 1), s(1, 2)} := by decide
  have h2 : (completeGraph (Fin 3)).incidenceFinset 2 = {s(0, 2), s(1, 2)} := by decide
  have e01 : s((0 : Fin 3), 1) ∈ (completeGraph (Fin 3)).edgeFinset := by decide
  have e02 : s((0 : Fin 3), 2) ∈ (completeGraph (Fin 3)).edgeFinset := by decide
  have e12 : s((1 : Fin 3), 2) ∈ (completeGraph (Fin 3)).edgeFinset := by decide
  have ha := hw _ e01
  have hb := hw _ e02
  have hc := hw _ e12
  have d01 := hcol 0 1 (by decide)
  have d02 := hcol 0 2 (by decide)
  have d12 := hcol 1 2 (by decide)
  simp only [weightedDegree, h0, h1, h2, Finset.sum_pair (by decide : s((0 : Fin 3), 1) ≠ s(0, 2)),
    Finset.sum_pair (by decide : s((0 : Fin 3), 1) ≠ s(1, 2)),
    Finset.sum_pair (by decide : s((0 : Fin 3), 2) ≠ s(1, 2))] at d01 d02 d12
  omega
