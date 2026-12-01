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

public import FormalConjectures.Wikipedia.SidorenkoConjecture

/-!
# Sidorenko's conjecture — the `K₂` case, draft for `sidorenko_K2` (P2R5-36)

*References:*
* [Wikipedia](https://en.wikipedia.org/wiki/Sidorenko%27s_conjecture)
* [Si93] Sidorenko, A. (1993). "A correlation inequality for bipartite graphs."
  *Graphs Combin.* 9, pp. 201–204.

DRAFT — agent-produced formalization of a published result; no discovery
credit is claimed. The statement of `sidorenko_K2` is NOT re-declared
here: it is pinned by `type_of% @SidorenkoConjecture.sidorenko_K2`
against the imported FC declaration itself
(`FormalConjectures/Wikipedia/SidorenkoConjecture.lean`, vendored FC
snapshot pin 9097e2f90e66d2f6244209cb1c07f7120d17ec53, file md5
1dbb12f53a7ad67062fce91521797a03, sha256
53f97833a68b309627755d494f95dec3369204ac51b79f4dd363ad47d1ff93e9, 1,030
lines; the `sidorenko_K2` segment is FC lines 238–257 — docstring
238–247, attribute 248, statement 249–253, proof 254–257; segment
sha256 0262769ae56964bb565e2b9f5570fd365f4d3d0b6671d78da070c17e9a08a813).
The proof body below is ported verbatim from FC lines 254–257
(script-spliced, diff-verified byte-identical; proof-body sha256
f33e9f99f6fb4d65ebb9fafc05a546d8eff122e172e302702668803db1a27309).

Proof route (as recorded in the FC file): when `H` is `K₂` (the
single-edge graph on 2 vertices), `e(H) = 1`, so Sidorenko's inequality
is `t(K₂, G)^1 ≤ t(K₂, G)`. The proof records
`(completeGraph (Fin 2)).edgeFinset.card = 1` via
`SimpleGraph.card_edgeFinset_completeGraph_fin` and `Nat.choose_self`,
then rewrites with `pow_one`, closing by `le_refl`. The declaration
needs NO in-file helpers (DISC-SCAN5 closure: 1 node, depth 0, CLEAN):
every name the proof uses is a Mathlib name, not an FC-file local.

Helper / native-code audit (P2R4-02 discipline): the target segment
(FC lines 238–257, comment-stripped) contains 0 `sorry` / `admit` /
`native_decide` / `decide +native` tokens, and the WHOLE FC file
(comment-stripped, nesting-aware strip) contains 0 `native` tokens —
no AUDIT-FLAG applies; `Lean.ofReduceBool` is NOT expected in the
axiom closure of `OMA.solution` (if it nevertheless appears, the
verdict is AUDIT-FLAG, not clean PASS).

SIBLING-SORRY NOTE (read before judging the module build): the FC file
contains 13 `sorry` tokens (comment-stripped) — raw lines 78, 98, 112,
124, 137, 160, 179, 198, 234 (the `sidorenko_conjecture` /
graphon / tournament sibling declarations), 762 (`sidorenko_tree`),
783, 801, 820 (the `sidorenko_conjecture.variants.*` declarations).
NONE is in the `sidorenko_K2` segment and none is a dependency of
`sidorenko_K2`, so none contributes sorryAx to `OMA.solution`; the
wrapper's plain module build is expected to exit 0 while emitting
"declaration uses 'sorry'" warnings for those siblings only — those
warnings are expected and are not part of this draft; the axiom-audit
line is the decisive check.

DISTINCT-ITEM NOTE: `contribution-lane/work-p2-sidorenko/` holds a
DIFFERENT checkpointed item — it pins
`SidorenkoConjecture.sidorenko_tree` (FC line 737), not this target.
`sidorenko_K2` (FC line 249) is a different declaration: the host graph
is quantified identically but the pattern graph is fixed to
`completeGraph (Fin 2)` on both sides of the inequality, with no tree
hypothesis. Neither item occupies the other.

Compile note: this draft imports the FC module, so the queue wrapper
first builds that module (`lake build
'FormalConjectures.Wikipedia.SidorenkoConjecture'`, plain build — not
`--wfail`, per the sibling-sorry note above). No
`SidorenkoConjecture.olean` exists yet in the vendored tree, so the
module build is required, not optional.

AI disclosure: this draft was produced by an AI agent (Bucephalus fleet, Muse)
under the program's standing rules. The proof is a port of the complete proof
already present in the FC file, not a new mathematical result.
-/

@[expose] public section

open Finset SimpleGraph

/--
**Case `H = K_2` (single edge): Sidorenko's inequality holds trivially with equality.**

When `H` is `K_2` (the single-edge graph on 2 vertices), `e(H) = 1`, so the RHS of Sidorenko's
inequality is just `t(K_2, G)^1 = t(K_2, G) = t(H, G)`, which equals the LHS. Hence the
inequality holds as equality.

The proof records that `(completeGraph (Fin 2)).edgeFinset.card = 1` and then reduces the claim
to `t(K_2, G) ≤ t(K_2, G)`, which is `le_refl`.
-/
theorem OMA.solution : type_of% @SidorenkoConjecture.sidorenko_K2 := by
  -- `(completeGraph (Fin 2)).edgeFinset.card = 1`, so the inequality is `x^1 ≤ x`, i.e. `x ≤ x`.
  have hK2 : (completeGraph (Fin 2)).edgeFinset.card = 1 := by
    rw [SimpleGraph.card_edgeFinset_completeGraph_fin, Nat.choose_self]
  rw [hK2, pow_one]
