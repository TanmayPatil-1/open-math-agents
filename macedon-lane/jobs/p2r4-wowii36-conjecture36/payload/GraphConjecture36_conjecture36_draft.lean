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

public import FormalConjectures.WrittenOnTheWallII.GraphConjecture36

/-!
# Written on the Wall II — Conjecture 36, draft for `conjecture36` (P2R4-02)

*Reference:*
[E. DeLaVina, Written on the Wall II, Conjectures of Graffiti.pc](http://cms.dt.uh.edu/faculty/delavinae/research/wowII/)

DRAFT — agent-produced formalization of a published result; no discovery
credit is claimed. The statement of `conjecture36` is NOT re-declared
here: it is pinned by `type_of%
@WrittenOnTheWallII.GraphConjecture36.conjecture36` against the imported
FC declaration itself (`FormalConjectures/WrittenOnTheWallII/
GraphConjecture36.lean`, vendored FC snapshot pin
9097e2f90e66d2f6244209cb1c07f7120d17ec53, file md5
f94ee1e33cf926d15af5e40f6ffbcd7a, 138 lines; the `conjecture36`
segment is FC lines 106–130 — docstring 106–117, attribute 118,
statement 119–122, proof 123–130). The proof body below is ported
verbatim from FC lines 123–130 (script-spliced, diff-verified
byte-identical). The sibling declarations of that file (the five
`wowii36Counterexample*` helpers and the trailing `example` sanity
check) are separate in-file declarations and are not re-proved here;
they are used from the imported FC module, exactly as the FC proof
does.

Proof route (as recorded in the FC file): explicit Fin 10
counterexample (`wowii36Counterexample`: a subdivided triangle on
vertices 0, 1, 9; vertices 7, 8 adjacent to all three triangle
vertices; leaves 3, 2 attached to 7, 8, respectively). It has radius
three, one diametrical pair (`{2, 3}`), and largest induced-path
order five, so `(2 * 3) / 1 = 6 > 5 = path G` refutes the claimed
bound. The in-file proof instantiates the hypothesis at the
counterexample, rewrites with the helper values (radius, dp, path),
and closes by `norm_num`.

DISCREPANCY FLAG (read before the axiom audit): the round-4 scan memo
(§3, P2R4-02) and the task record state "No native_decide" for this
item. That holds ONLY for the `conjecture36` proof body itself (FC
lines 123–130: 0 `sorry`/`admit`/`native_decide` tokens). It does NOT
hold for the helper segment: the in-file helper proofs use
`decide +native` (FC lines 58, 64, 94) and `native_decide` (FC lines
72, 84, 104). All five helpers are proved in-file and sorry-free, but
they are native-code proofs, so `OMA.solution` transitively depends on
them and `#print axioms OMA.solution` is EXPECTED to list
`Lean.ofReduceBool` in addition to `propext` / `Classical.choice` /
`Quot.sound`. The queue-master / GPT adjudicates: either accept
`Lean.ofReduceBool`, or re-classify this item to Class B and replace
the native helpers with kernel `decide` (P2R4-07 discipline). This
filing does not prejudge that call; the wrapper's PASS condition
records the flag explicitly.

Compile note: this draft imports the FC module, so the queue wrapper
first builds that module (`lake build
'FormalConjectures.WrittenOnTheWallII.GraphConjecture36'`, plain build
— not `--wfail`). No `GraphConjecture36.olean` exists yet in the
vendored tree, so the module build is required, not optional. The
module has no unproved siblings (0 `sorry` tokens in the whole FC
file), so a plain build is expected to exit 0 with no warnings.

AI disclosure: this draft was produced by an AI agent (Bucephalus fleet, Muse)
under the program's standing rules. The proof is a port of the complete proof
already present in the FC file, not a new mathematical result.
-/

@[expose] public section

open WrittenOnTheWallII.GraphConjecture36

/-- WOWII [Conjecture 36](http://cms.uhd.edu/faculty/delavinae/research/wowII/all.html#conj36):

For every finite simple connected graph $G$,
$\operatorname{path}(G) \ge 2 \cdot \operatorname{rad}(G) / \operatorname{dp}(G)$,
where $\operatorname{path}(G)$ is the number of vertices in a largest induced path,
$\operatorname{rad}(G)$ is the radius of $G$, and $\operatorname{dp}(G)$ is the number
of *diametrical pairs* of $G$ — that is, the number of pairs of vertices at distance
$\operatorname{diam}(G)$.

Disproved by Waller in Oct 2003 (counterexample: path number 5, radius 3, dp 1).
-/
theorem OMA.solution : type_of% @WrittenOnTheWallII.GraphConjecture36.conjecture36 := by
  intro h
  have hbad := h (α := Fin 10) wowii36Counterexample
    wowii36Counterexample_connected (by
      rw [wowii36Counterexample_dp]
      norm_num)
  rw [wowii36Counterexample_radius, wowii36Counterexample_dp,
    wowii36Counterexample_path] at hbad
  norm_num at hbad
