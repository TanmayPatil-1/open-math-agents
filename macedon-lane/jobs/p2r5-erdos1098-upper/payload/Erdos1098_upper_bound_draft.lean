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

public import FormalConjectures.ErdosProblems.«1098»

/-!
# Erdős Problem 1098 — `erdos_1098.variants.upper_bound`, draft (P2R5-39)

*References:*
- [erdosproblems.com/1098](https://www.erdosproblems.com/1098)
- [Ne76] Neumann, B. H., *A problem of Paul Erdős on groups*. J. Austral. Math. Soc. Ser. A
  (1976), 467-472.

DRAFT — agent-produced formalization of a published result; no discovery
credit claimed. The statement of `erdos_1098.variants.upper_bound` is NOT
re-declared here: it is pinned by
`type_of% @Erdos1098.erdos_1098.variants.upper_bound` against the imported
FC declaration itself (`FormalConjectures/ErdosProblems/1098.lean`,
vendored FC snapshot pin 9097e2f90e66d2f6244209cb1c07f7120d17ec53, file md5
d62387f4da4727c7661dfcf12e7ca20d, sha256
ad01c6701b32d532c229842d1756937579af68e90330a671795cf5f44b8f5864, 95 lines;
the `upper_bound` segment is FC lines 72–93 — docstring 72–75, attribute
76, statement 77–79, proof 80–93). The proof body below is ported verbatim
from FC lines 80–93 (script-spliced, diff-verified byte-identical).

Proof route (as recorded in the FC file): Neumann [Ne76] noted that if
the centre has index `n` then the non-commuting graph contains no complete
subgraph on `> n` vertices. The proof injects a clique `s` into the centre
quotient `G ⧸ Subgroup.center G` (two clique elements with the same image
differ by a central element, hence commute, contradicting clique
adjacency), uses `Subgroup.finite_quotient_of_finiteIndex` for finiteness
of the quotient, bounds `s.card` by the quotient cardinality via
`Finset.card_le_card_of_injOn`, rewrites that cardinality as
`(Subgroup.center G).index`, and closes by `omega` against the
`CliqueFree (index + 1)` bound.

Helper audit: the target needs NO in-file helper lemmas — its only in-file
dependency is the definition `Erdos1098.nonCommutingGraph` (FC lines
33–37), used from the imported FC module, exactly as the FC proof does;
all other names are Mathlib. The whole FC file was audited
(comment-stripped, nesting-aware): the target segment (lines 72–93) has
zero placeholder / native-code tokens, and the whole file has zero
`native` tokens — no `native_decide`, no `decide +native` — so no
AUDIT-FLAG applies and `Lean.ofReduceBool` is NOT expected in the axiom
closure of `OMA.solution` (if it nevertheless appears, the verdict is
AUDIT-FLAG, not clean PASS). Sibling declarations in the same FC file
(`erdos_1098`, FC line 60, and `erdos_1098.variants.center_finiteIndex`,
FC line 70) are placeholder-bodied in FC and are NOT dependencies of this
target; they contribute no placeholder axiom to `OMA.solution`, but the
plain module build is expected to emit "declaration uses 'sorry'"
warnings for those siblings only — those warnings are expected and are
not part of this draft.

Compile note: this draft imports the FC module, so the queue wrapper
first builds that module (`lake build
'FormalConjectures.ErdosProblems.«1098»'`, plain build — not `--wfail`,
per the sibling-placeholder note above). No `1098.olean` exists yet in
the vendored tree, so the module build is required, not optional.

AI disclosure: this draft was produced by an AI agent (Bucephalus fleet, Muse)
under the program's standing rules. The proof is a port of the complete proof
already present in the FC file, not a new mathematical result.
-/

@[expose] public section

/-- Neumann [Ne76] noted that if the centre has index $n$ then $\Gamma$ contains no complete
subgraph on $>n$ vertices. -/
theorem OMA.solution : type_of% @Erdos1098.erdos_1098.variants.upper_bound := by
  intro s hs
  have hinj : Set.InjOn (fun g : G => (QuotientGroup.mk g : G ⧸ Subgroup.center G)) s := by
    intro x hx y hy hxy
    by_contra hne
    apply hs.isClique hx hy hne
    obtain ⟨z, hz, rfl⟩ : ∃ z ∈ Subgroup.center G, y = x * z :=
      ⟨x⁻¹ * y, QuotientGroup.eq.mp hxy, by group⟩
    rw [mul_assoc, Subgroup.mem_center_iff.mp hz x, ← mul_assoc]
  have : Finite (G ⧸ Subgroup.center G) := Subgroup.finite_quotient_of_finiteIndex
  let _ := Fintype.ofFinite (G ⧸ Subgroup.center G)
  have h1 := Finset.card_le_card_of_injOn _ (t := Finset.univ)
    (fun x _ => Finset.mem_coe.2 (Finset.mem_univ _)) hinj
  rw [hs.card_eq, Finset.card_univ, ← Nat.card_eq_fintype_card, ← Subgroup.index] at h1
  omega
