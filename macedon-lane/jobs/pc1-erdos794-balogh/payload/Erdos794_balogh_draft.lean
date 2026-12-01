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

public import FormalConjectures.ErdosProblems.«794»

/-!
# Erdős Problem 794 — draft for `erdos_794.variants.balogh` (PC1-ERDOS794-BALOGH)

*References:*
 - [erdosproblems.com/794](https://www.erdosproblems.com/794)
 - [Er69] Erdős, Paul, *Some applications of graph theory to number theory*.
   The Many Facets of Graph Theory (Proc. Conf., Western Mich. Univ.,
   Kalamazoo, Mich., 1968) (1969), 77-82.
 - [FrFu84] Frankl, P. and Füredi, Z., *An exact result for $3$-graphs*.
   Discrete Math. (1984), 323-328.

DRAFT — agent-produced formalization of a published result; no discovery
credit is claimed. Attribution as recorded in the FC file: Balogh observed
that this problem is probably misstated by Erdős — every $5$-vertex graph
spanning $7$ edges contains a $4$-vertex graph spanning $3$ edges, so the
second condition in the problem as stated can be dropped. The statement of
`erdos_794.variants.balogh` is NOT re-declared here: it is pinned by
`type_of% @Erdos794.erdos_794.variants.balogh` against the imported FC
declaration itself (`FormalConjectures/ErdosProblems/794.lean`, vendored FC
snapshot pin 9097e2f90e66d2f6244209cb1c07f7120d17ec53, file md5
1d1d4c887458f9fa3d7ed3734124ee91, sha256
f73646f2317febe74d02a9f4e9add7f8854ee19e68a8977c9e17e03bad20138a, 128 lines;
the `balogh` segment is FC lines 64–101 — docstring 64–68, attribute 69,
statement 70–71, proof 72–101; declaration span 64–101 sha256
7b5ebf6811ee6690770076241ecb8bd2ad26ec2d119395c3ea141eb909255585,
proof-body span 72–101 sha256
85746ad41f2ca21e4aae3492c7d60838ca6b98b27da988cc01615339f6012dc8).
The proof body below is ported verbatim from FC lines 72–101. This is the
OMA.solution assembly pattern of the already-filed harris sibling
(`contribution-lane/work-p2-erdos794-harris/`).

Proof route (as recorded in the FC file): elementary double-counting over
`S.powersetCard 4`, where `S` is the $5$-vertex witness of the assumed
$5$-subgraph on $7$ edges. Each of the five $4$-subsets of `S` spans at most
$2$ edges (otherwise the target $4$-subgraph on $3$ edges exists), so the
double count is at most $10$; each edge inside `S` lies in exactly two of
the $4$-subsets (via
`Finset.card_filter_subset_powersetCard_card_add_one`), so the same count
is at least $2 \cdot 7 = 14$; `omega` closes the contradiction.

Sibling declarations in the same FC file are separate targets and are not
included here and are not dependencies of this proof: the main `erdos_794`
and `erdos_794.variants.frankl_furedi` are unproved in the FC file
(placeholder proof bodies, FC lines 62 and 126); `erdos_794.variants.harris`
is proved in the FC file and is likewise not a dependency. No FC dependency
of this proof is placeholder-bodied, so no pin transplant (Green19 pattern)
was needed and there is no audit flag on this draft.

Compile note: this draft imports the FC module, so the queue wrapper first
builds that module (`lake build
'FormalConjectures.ErdosProblems.«794»'`, plain build — not `--wfail`,
since the module contains the unproved sibling variants). The imported
module's placeholder warnings are not part of this draft and must not
appear in the axiom audit of `OMA.solution` below. No built olean for the
794 module exists in the vendored tree at filing time, so the plain module
build is required (harris / P2R3-04 pattern).

AI disclosure: this draft was produced by an AI agent (Bucephalus fleet, Muse)
under the program's standing rules. The proof is a port of the complete proof
already present in the FC file, not a new mathematical result.
-/

@[expose] public section

open Finset Filter

/-- Every $3$-uniform hypergraph that contains a subgraph on $5$ vertices
with $7$ edges also contains a subgraph on $4$ vertices with $3$ edges, so
the second condition in Erdős Problem 794 as stated can be dropped
(Balogh's observation). -/
theorem OMA.solution : type_of% @Erdos794.erdos_794.variants.balogh := by
  obtain ⟨S, hS, hk⟩ := h
  by_contra hcon
  simp only [Finset.ContainsSubgraph, not_exists, not_and, not_le] at hcon
  -- Each of the five `4`-subsets of `S` spans at most `2` edges.
  have hub : ∑ T ∈ S.powersetCard 4, (H.filter (· ⊆ T)).card ≤ 10 := by
    calc ∑ T ∈ S.powersetCard 4, (H.filter (· ⊆ T)).card ≤ ∑ T ∈ S.powersetCard 4, 2 :=
          Finset.sum_le_sum fun T hT => by
            have := hcon T (Finset.mem_powersetCard.1 hT).2
            omega
      _ = 10 := by simp [Finset.card_powersetCard, hS]
  -- Each edge inside `S` lies in two of the `4`-subsets of `S`, so the double count is at
  -- least `2 * 7`.
  have hlb : 2 * (H.filter (· ⊆ S)).card ≤ ∑ T ∈ S.powersetCard 4, (H.filter (· ⊆ T)).card := by
    calc 2 * (H.filter (· ⊆ S)).card = ∑ e ∈ H.filter (· ⊆ S), 2 := by simp [mul_comm]
      _ ≤ ∑ e ∈ H.filter (· ⊆ S), ((S.powersetCard 4).filter (e ⊆ ·)).card := by
          refine Finset.sum_le_sum fun e he => ?_
          obtain ⟨heH, heS⟩ := Finset.mem_filter.1 he
          have he3 := hH e heH
          rw [show 4 = e.card + 1 by omega, Finset.card_filter_subset_powersetCard_card_add_one heS]
          omega
      _ = ∑ T ∈ S.powersetCard 4, (H.filter (· ⊆ T)).card := by
          simp only [Finset.card_filter]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun T hT => ?_
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun e _ => ?_
          by_cases heT : e ⊆ T
          · simp [heT, heT.trans (Finset.mem_powersetCard.1 hT).1]
          · simp [heT]
  omega
