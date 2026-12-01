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

public import FormalConjectures.ErdosProblems.«816»

/-!
# Erdős Problem 816 — draft for `erdos_816.variants.complete_bipartite` (P2R5-46)

*References:*
 - [erdosproblems.com/816](https://www.erdosproblems.com/816)
 - [Er91] Erdős, P., *Problems and results in combinatorial analysis and combinatorial number
   theory*. Graph theory, combinatorics, and applications, Vol. 1 (Kalamazoo, MI, 1988) (1991),
   397-406.
 - [ChMa25] K. Chen and J. Ma, *A problem of Erdős and Hajnal on paths with equal-degree
   endpoints*. arXiv:2503.19569 (2025).

DRAFT — agent-produced formalization of a published result; no discovery
credit is claimed. The statement of `erdos_816.variants.complete_bipartite`
is NOT re-declared here: it is pinned by `type_of%
@Erdos816.erdos_816.variants.complete_bipartite` against the imported FC
declaration itself (`FormalConjectures/ErdosProblems/816.lean`, vendored FC
snapshot pin 9097e2f90e66d2f6244209cb1c07f7120d17ec53, file md5
a6df71f08ee2a353b914c8d9f7f82e8a, 138 lines; the `complete_bipartite`
segment is FC lines 105–136 — docstring 105–106, attribute 107, statement
108–110, proof 111–136). The proof body below is ported verbatim from FC
lines 111–136 (script-spliced, diff-verified byte-identical), with NO
pin-adaptation line: the FC statement is a `∀ n : ℕ, ...` whose binder `n`
the FC proof itself introduces with `intro n` (FC line 112), so under the
`type_of%` pin that line works unchanged. The FC file's context
(`open SimpleGraph`, namespace `Erdos816`) is reproduced below via
`open SimpleGraph Erdos816` so the body stays byte-identical (in
particular `erdos_816.degree_inl` / `erdos_816.degree_inr` resolve to the
in-file helpers, and `sum_degrees_eq_twice_card_edges` /
`completeBipartiteGraph_adj` resolve under `open SimpleGraph`).

Proof route (as recorded in the FC file): the edge count of `K_{n,n+1}`
is a degree-sum computation — every vertex in the part of size `n` has
degree `n + 1` (`degree_inl`) and every vertex in the part of size `n + 1`
has degree `n` (`degree_inr`), so twice the edge count is
`n * (n + 1) + (n + 1) * n = 2 * (n ^ 2 + n)` — and the no-equal-degree-
path-of-length-3 claim is a case analysis on the walk: a length-3 walk in
a bipartite graph alternates sides, so its endpoints lie on opposite
sides and have degrees `n + 1` vs `n`, which are never equal.

SIBLING-SORRY NOTE (read before judging the queue log; flagged, not a
defect): the FC file contains exactly 2 placeholder tokens
(comment-stripped, nesting-aware strip) — FC line 64, the proof body of
the main open question `erdos_816`, and FC line 77, the proof body of the
sibling `variants.chen_ma` (the Chen–Ma strengthening). NEITHER is a
dependency of this proof, so no sorryAx is expected in the axiom closure
of `OMA.solution`; if sorryAx appears, the verdict is AUDIT-FLAG, not
clean PASS. The two helpers this proof DOES use,
`erdos_816.degree_inl` (FC lines 82–90) and `erdos_816.degree_inr` (FC
lines 95–103), are proved in-file and sorry-free. The wrapper's audit
copy therefore also prints the axioms of both helpers so the
queue-master can verify provenance in the log: the expected axiom set
for `OMA.solution` is `propext` / `Classical.choice` / `Quot.sound`
only.

Native-code check (recorded explicitly; contrast the P2R4-02
AUDIT-FLAG pattern — no such flag applies here): the whole dependency
segment (FC lines 79–136: both helpers and the target proof) and indeed
the whole FC file contain zero `native` occurrences — no native-code
proofs, no `decide +native` — so no `Lean.ofReduceBool` is expected in
the axiom closure of `OMA.solution`. If `Lean.ofReduceBool`
nevertheless appears, the verdict is AUDIT-FLAG, not a clean PASS.

Compile note: this draft imports the FC module, so the queue wrapper
first builds that module (`lake build
'FormalConjectures.ErdosProblems.«816»'`, plain build — not `--wfail`:
the module contains the two placeholder-bodied siblings above, whose
warnings a plain build tolerates). No `816.olean` exists yet in the
vendored tree, so the module build is required, not optional.

AI disclosure: this draft was produced by an AI agent (Bucephalus fleet, Muse)
under the program's standing rules. The proof is a port of the complete proof
already present in the FC file, not a new mathematical result.
-/

@[expose] public section

open SimpleGraph Erdos816

/-- The example of $K_{n,n+1}$ shows that this fails if we only have $n^2+n$ edges. -/
theorem OMA.solution : type_of% @Erdos816.erdos_816.variants.complete_bipartite := by
  classical
  intro n
  refine ⟨?_, ?_⟩
  · have h := sum_degrees_eq_twice_card_edges (completeBipartiteGraph (Fin n) (Fin (n + 1)))
    rw [Fintype.sum_sum_type] at h
    simp only [erdos_816.degree_inl, erdos_816.degree_inr, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul] at h
    nlinarith
  · rintro ⟨u, v, -, hdeg, p, -, hlen⟩
    cases p with
    | nil => simp at hlen
    | cons h1 p =>
      cases p with
      | nil => simp at hlen
      | cons h2 p =>
        cases p with
        | nil => simp at hlen
        | cons h3 p =>
          cases p with
          | nil =>
            rename_i a b
            rcases u with x | x <;> rcases a with y | y <;> rcases b with z | z <;>
              rcases v with w | w <;>
              simp [completeBipartiteGraph_adj, erdos_816.degree_inl,
                erdos_816.degree_inr] at h1 h2 h3 hdeg
          | cons _ _ => simp at hlen
