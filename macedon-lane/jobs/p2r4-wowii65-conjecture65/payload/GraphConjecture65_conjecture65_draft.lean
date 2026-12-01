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

public import FormalConjectures.WrittenOnTheWallII.GraphConjecture65

/-!
# Written on the Wall II — Conjecture 65 — draft for `conjecture65` (P2R4-03)

*Reference:*
[E. DeLaVina, Written on the Wall II, Conjectures of Graffiti.pc](http://cms.dt.uh.edu/faculty/delavinae/research/wowII/)

DRAFT — agent-produced formalization of a published result; no discovery
credit is claimed. The statement of `conjecture65` is NOT re-declared
here: it is pinned by `type_of%
@WrittenOnTheWallII.GraphConjecture65.conjecture65` against the imported
FC declaration itself
(`FormalConjectures/WrittenOnTheWallII/GraphConjecture65.lean`, vendored FC
snapshot pin 9097e2f90e66d2f6244209cb1c07f7120d17ec53, file md5
4f3553e72f97595b3c9957c46b651377, 232 lines; the `conjecture65` segment is
FC lines 162–191 — docstring 162–173, attribute 174, statement 175–181,
proof 182–191). The proof body below is ported verbatim from FC lines
182–191. All nine `Counterexample.*` helpers (graph abbrev + 8 lemmas, FC
lines 56–159, namespace lines 52–160) are proved in the FC file, with no placeholders, and are used
from the imported module, not re-declared. The
five `example` sanity checks at the end of the FC file (lines ~194–230)
are separate targets and are not included here; all are proved in-file
and none is a dependency of this proof.

Proof route (as recorded in the FC file): explicit Fin 17 counterexample
graph — the path `v₀-v₁-⋯-v₁₂` with a triangle attached at `v₁` and
another at `v₁₁` (`Counterexample.graph`, Graph₆ string
`PhCGGC@?G?_@?@O?G?G?G?@C`). The only minimum-degree vertices are `v₀`
and `v₁₂`, at distance 12; the only maximum-degree vertices are `v₁` and
`v₁₁`, at distance 10 — so the conjectured lower bound is
`12 + ⌈10/3⌉ = 16`. Every induced forest omits at least one vertex from
each of the two vertex-disjoint triangles, so it has at most 15 vertices
(`largest_induced_forest_le_fifteen`). The proof instantiates the
hypothesis at the counterexample, rewrites with the `Counterexample.*`
helper values, and closes by `norm_num` + `omega` against the forest
bound 15 vs claimed 16.

Compile note: this draft imports the FC module, so the queue wrapper
first builds that module (`lake build
'FormalConjectures.WrittenOnTheWallII.GraphConjecture65'`, plain build —
not `--wfail`). The module has no built olean in the vendored tree (no
`WrittenOnTheWallII` olean directory under
`.lake/build/lib/lean/FormalConjectures/`; only `ErdosProblems` oleans are
present), and it contains no unproved siblings in the whole FC file (verified by
token scan) — so no placeholder warnings
are expected from the module build. `open
WrittenOnTheWallII.GraphConjecture65` below lets the ported proof body
refer to `Counterexample.*` exactly as written in the FC file.

AI disclosure: this draft was produced by an AI agent (Bucephalus fleet, Muse)
under the program's standing rules. The proof is a port of the complete proof
already present in the FC file, not a new mathematical result.
-/

@[expose] public section

open WrittenOnTheWallII.GraphConjecture65

/-- Written on the Wall II, Conjecture 65, is false: the explicit Fin 17
counterexample graph has conjectured lower bound `16` but largest induced
forest size at most `15`. -/
theorem OMA.solution : type_of% @WrittenOnTheWallII.GraphConjecture65.conjecture65 := by
  intro h
  have hc := h (Fin 17) Counterexample.graph Counterexample.connected
  dsimp only at hc
  rw [Counterexample.min_degree_vertices, Counterexample.max_degree_vertices,
    Counterexample.distMin_min_degree_vertices,
    Counterexample.distMin_max_degree_vertices] at hc
  have hf := Counterexample.largest_induced_forest_le_fifteen
  norm_num at hc
  exact (by omega : ¬(16 : ℕ) ≤ Counterexample.graph.largestInducedForestSize)
    (by exact_mod_cast hc)
