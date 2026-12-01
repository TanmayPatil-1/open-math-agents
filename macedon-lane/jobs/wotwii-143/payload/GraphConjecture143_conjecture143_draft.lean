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

public import FormalConjectures.WrittenOnTheWallII.GraphConjecture143

/-!
# Written on the Wall II — Conjecture 143 — draft for `conjecture143` (WOTWII-143)

*Reference:*
[E. DeLaVina, Written on the Wall II, Conjectures of Graffiti.pc](http://cms.dt.uh.edu/faculty/delavinae/research/wowII/)

DRAFT — agent-produced formalization of a published result; no discovery
credit is claimed. The statement of `conjecture143` is NOT re-declared
here: it is pinned by `type_of%
@WrittenOnTheWallII.GraphConjecture143.conjecture143` against the
imported FC declaration itself
(`FormalConjectures/WrittenOnTheWallII/GraphConjecture143.lean`, vendored
FC snapshot pin 9097e2f90e66d2f6244209cb1c07f7120d17ec53, file md5
8167f70e72d5eb622f6f6f6e8fddcc5c, sha256
0753a490e83e334f8c61c500fe5f938154566f4e64bb4edf231df6580f2fbd55,
96 lines; the `conjecture143` segment is FC lines 54–82 — attribute 54,
statement 55–57, proof 58–82). The proof body below is ported verbatim
from FC lines 58–82, preceded by one added line
`intro α _ _ _ G _ h hσ` introducing the FC statement's binders (same
intro pattern as the landed in-tree GraphConjecture16 proof).

Proof route (as recorded in the FC file): for a simple connected graph
`G` with `0 < secondSmallestDegree G`, `girth(G) + 1 ≤
largestInducedTreeSize(G) * secondSmallestDegree(G)` (denominator-free
form of `tree(G) ≥ (girth(G) + 1) / σ(G)`). The proof splits into the
acyclic case (girth 0; a singleton is a tree, σ ≥ 1) and two cyclic
cases: σ = 1 (two degree-one vertices force an induced tree on
girth + 1 vertices) and σ ≥ 2 (deleting one vertex from a shortest
cycle leaves an induced tree on girth − 1 vertices; girth ≥ 3 gives
girth + 1 ≤ 2 * (girth − 1) ≤ 2 * tree ≤ σ * tree).

Helpers (all in `FormalConjecturesForMathlib`, same FC pin — NOT in the
FC statement file, which is why the round-4 memo recorded them as
"defined in no FC file in the snapshot": the round-4 extraction covered
`FormalConjectures/` only, not the `FormalConjecturesForMathlib/`
library target; see STEP0.md §3.0):
`SimpleGraph.one_le_largestInducedTreeSize`
(`FormalConjecturesForMathlib/Combinatorics/SimpleGraph/LargestInducedTree.lean:57`),
`SimpleGraph.girth_sub_one_le_largestInducedTreeSize` (same file:200),
`SimpleGraph.girth_add_one_le_largestInducedTreeSize_of_two_leaves`
(same file:413),
`SimpleGraph.exists_distinct_degree_one_of_secondSmallestDegree_eq_one`
(`FormalConjecturesForMathlib/Combinatorics/SimpleGraph/Degrees.lean:95`).
All four are proved, sorry-free (both files: 0 `sorry`/`admit`/`native`/
`decide`/`axiom` tokens, comment-stripped), and resolve in the OMA
statement environment through the public import chain the FC module
itself uses (FC module → `FormalConjecturesUtil` →
`FormalConjecturesForMathlib` root → both lemma files); precedent: the
landed in-tree `proofs/WrittenOnTheWallII.GraphConjecture16.conjecture16.lean`
uses the ForMathlib helper `SimpleGraph.indepNeighborsCard` after
importing only its FC module. Honest caveat (STEP0.md §3.3): no in-tree
item uses these four specific helpers yet, so the queue compile is the
decisive check. No other declarations live in the FC file (two trailing
`example` sanity checks, FC lines 86–93, not ported), so there are no
unproved siblings. The whole FC file contains zero placeholder-tactic
tokens, raw grep-verified; the proof body uses no `decide` at all, so
no `Lean.ofReduceBool` is expected in the axiom closure (if it
nevertheless appears, the verdict is AUDIT-FLAG, not clean PASS —
P2R4-02 discipline). The wrapper's axiom audit confirms the closure of
`OMA.solution`.

Compile note: this draft imports the FC module, so the queue wrapper
first builds that module (`lake build
'FormalConjectures.WrittenOnTheWallII.GraphConjecture143'`, plain build —
the FC module has no built olean in the vendored tree). The imported
module's declarations are all proved, so no placeholder warning from it
is expected.

AI disclosure: this draft was produced by an AI agent (Bucephalus fleet, Muse)
under the program's standing rules. The proof is a port of the complete proof
already present in the FC file, not a new mathematical result.
-/

@[expose] public section

open SimpleGraph

/-- For a simple connected graph `G` with positive second-smallest degree,
`girth(G) + 1 ≤ largestInducedTreeSize(G) * secondSmallestDegree(G)`.
(Written on the Wall II, Conjecture 143.) -/
theorem OMA.solution : type_of% @WrittenOnTheWallII.GraphConjecture143.conjecture143 := by
  intro α _ _ _ G _ h hσ
  have hnat : G.girth + 1 ≤
      largestInducedTreeSize G * secondSmallestDegree G := by
    by_cases hacyc : G.IsAcyclic
    · have htpos : 0 < largestInducedTreeSize G := one_le_largestInducedTreeSize G
      rw [hacyc.girth_eq_zero]
      exact Nat.mul_pos htpos hσ
    · have hgirth : 3 ≤ G.girth := G.three_le_girth hacyc
      by_cases hσ1 : secondSmallestDegree G = 1
      · obtain ⟨x, y, hxy, hx, hy⟩ :=
          exists_distinct_degree_one_of_secondSmallestDegree_eq_one G
            h.preconnected hσ1
        simpa [hσ1] using
          girth_add_one_le_largestInducedTreeSize_of_two_leaves
            G h hacyc hxy hx hy
      · have hσ2 : 2 ≤ secondSmallestDegree G := by omega
        have htreebound : G.girth - 1 ≤ largestInducedTreeSize G :=
          girth_sub_one_le_largestInducedTreeSize G hacyc
        calc
          G.girth + 1 ≤ 2 * (G.girth - 1) := by omega
          _ ≤ 2 * largestInducedTreeSize G :=
            Nat.mul_le_mul_left 2 htreebound
          _ = largestInducedTreeSize G * 2 := by omega
          _ ≤ largestInducedTreeSize G * secondSmallestDegree G :=
            Nat.mul_le_mul_left _ hσ2
  exact_mod_cast hnat
