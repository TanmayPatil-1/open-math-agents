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
# Erdős Problem 794 — draft for `erdos_794.variants.harris` (P2R3-09)

*References:*
 - [erdosproblems.com/794](https://www.erdosproblems.com/794)
 - [Er69] Erdős, Paul, *Some applications of graph theory to number theory*.
   The Many Facets of Graph Theory (Proc. Conf., Western Mich. Univ.,
   Kalamazoo, Mich., 1968) (1969), 77-82.
 - [FrFu84] Frankl, P. and Füredi, Z., *An exact result for $3$-graphs*.
   Discrete Math. (1984), 323-328.

DRAFT — agent-produced formalization of a published result; no discovery
credit is claimed. Attribution as recorded in the FC file: Harris provided
this explicit counterexample hypergraph to the problem as stated. The
statement of `erdos_794.variants.harris` is NOT re-declared here: it is
pinned by `type_of% @Erdos794.erdos_794.variants.harris` against the
imported FC declaration itself
(`FormalConjectures/ErdosProblems/794.lean`, vendored FC snapshot pin
9097e2f90e66d2f6244209cb1c07f7120d17ec53, file md5
1d1d4c887458f9fa3d7ed3734124ee91, 128 lines; the `harris` segment is FC
lines 103–113 — docstring 103–108, attribute 109 (shared with the
statement), statement 109–111, proof 112–113). The proof body below is
ported verbatim from FC lines 112–113.

The in-file `harrisHypergraph` definition (FC lines 41–47, def span
sha256 112511fc854d8b65ca8d1f1e7cb343394864cb356f0ba3f8fee9e8a0842d256b)
is used from the imported FC module, NOT re-declared: the pinned
statement refers to the FC constant `Erdos794.harrisHypergraph` itself,
and a second definition in namespace `Erdos794` would collide with the
import. The proof body (`unfold`, then kernel `decide`) operates on
that statement directly and needs no local copy of the definition.

Proof route (as recorded in the FC file): the explicit 28-edge
3-uniform hypergraph on `{1, …, 9}` — 27 triples choosing one element
from each of `{1,2,3}`, `{4,5,6}`, `{7,8,9}`, plus the edge `{1,2,3}`
— is uniform, has card 28, and contains no 4-subgraph on 3 edges and
no 5-subgraph on 7 edges; a finite kernel `decide` over the explicit
definition closes all four conjuncts at once.

Sibling declarations in the same FC file are separate targets and are
not included here: the main `erdos_794` and `erdos_794.variants.frankl_furedi`
are unproved in the FC file (placeholder proof bodies, lines 62 and
126) and are not dependencies of this proof; `erdos_794.variants.balogh`
is proved in the FC file and is likewise not a dependency. The
`frankl_furedi` variant is already proved in the local OMA tree
(`proofs/Erdos794.erdos_794.variants.frankl_furedi.lean`) — a different
declaration, not occupancy of this one.

Compile note: this draft imports the FC module, so the queue wrapper
first builds that module (`lake build
'FormalConjectures.ErdosProblems.«794»'`, plain build — not `--wfail`,
since the module contains the unproved sibling variants). The imported
module's placeholder warnings are not part of this draft and do not
affect the axiom audit of `OMA.solution` below. No built olean for the
794 module exists in the vendored tree at filing time, so the plain
module build is required (P2R3-04 pattern).

AI disclosure: this draft was produced by an AI agent (Bucephalus fleet, Muse)
under the program's standing rules. The proof is a port of the complete proof
already present in the FC file, not a new mathematical result.
-/

@[expose] public section

open Finset Filter

/-- The explicit 28-edge 3-uniform hypergraph on `{1, …, 9}` given by
Harris is uniform, has card 28, and contains no 4-subgraph on 3 edges
and no 5-subgraph on 7 edges. (Erdős Problem 794, Harris variant.) -/
theorem OMA.solution : type_of% @Erdos794.erdos_794.variants.harris := by
  unfold Finset.IsUniform Finset.ContainsSubgraph
  decide +kernel
