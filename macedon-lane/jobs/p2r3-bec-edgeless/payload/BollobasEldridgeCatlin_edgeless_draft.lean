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

public import FormalConjectures.Paper.BollobasEldridgeCatlinConjecture

/-!
# Bollobás–Eldridge–Catlin conjecture — draft for `variants.edgeless` (P2R3-12)

*References:*
 - [BE78] Bollobás, B. and Eldridge, S. E. (1978). "Packings of graphs and
   applications to computational complexity." *J. Combin. Theory Ser. B* 25,
   pp. 105--124.
 - [Ca74] Catlin, P. A. (1974). "Subgraphs of graphs, I." *Discrete Math.* 10,
   pp. 225--233.

DRAFT — agent-produced formalization of a published result; no discovery
credit is claimed. The statement of
`bollobas_eldridge_catlin_conjecture.variants.edgeless` is NOT re-declared
here: it is pinned by
`type_of% @BollobasEldridgeCatlinConjecture.bollobas_eldridge_catlin_conjecture.variants.edgeless`
against the imported FC declaration itself
(`FormalConjectures/Paper/BollobasEldridgeCatlinConjecture.lean`, vendored FC
snapshot pin 9097e2f90e66d2f6244209cb1c07f7120d17ec53, file md5
87439f4936d002a8506ee0b56af76ce7, 134 lines; the `variants.edgeless` segment
is FC lines 119–132 — docstring 119–123, attribute 124, statement 125–127,
proof 128–132). The proof body below is ported verbatim from FC lines
128–132. The sibling declarations of that file (the main conjecture,
`variants.sauer_spencer`, `variants.maxDegree_le_two`,
`variants.maxDegree_three_large_n`) are separate targets and are not
included here; all four are unproved in the FC file (placeholder proof
bodies) and none is a dependency of this proof.

Proof route (as recorded in the FC file): the edgeless graph packs via the
constant-1 (identity) labelling. If `G₂` had an edge `u — v` then
`G₂.degree u ≠ 0`, contradicting `G₂.maxDegree = 0`
(`card_neighborFinset_eq_degree`, `Finset.card_ne_zero`,
`G₂.degree_le_maxDegree`).

Compile note: this draft imports the FC module, so the queue wrapper first
builds that module (`lake build
'FormalConjectures.Paper.BollobasEldridgeCatlinConjecture'`, plain build —
not `--wfail`, since the module contains the four unproved sibling variants
above, whose placeholder proof bodies would fail `--wfail`; a plain build
exits 0 with warnings). The FC module has no built olean in the vendored
tree (only `ErdosProblems` modules are built there), so the module build is
required, not optional. The imported module's placeholder warnings are not
part of this draft and must not affect the axiom audit of `OMA.solution`
below.

AI disclosure: this draft was produced by an AI agent (Bucephalus fleet, Muse)
under the program's standing rules. The proof is a port of the complete proof
already present in the FC file, not a new mathematical result.
-/

@[expose] public section

open SimpleGraph

/-- If `G₂` has maximum degree `0` then `G₁` packs into `G₂`: the edgeless
graph packs via the identity labelling. (Bollobás–Eldridge–Catlin
conjecture, edgeless case.) -/
theorem OMA.solution : type_of% @BollobasEldridgeCatlinConjecture.bollobas_eldridge_catlin_conjecture.variants.edgeless := by
  refine ⟨1, fun u v _ huv => ?_⟩
  have : G₂.degree (u) ≠ 0 := by
    rw [← card_neighborFinset_eq_degree]
    exact Finset.card_ne_zero.mpr ⟨v, by simpa using huv⟩
  exact this (Nat.le_zero.mp (h ▸ G₂.degree_le_maxDegree u))
