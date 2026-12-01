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
# Sidorenko's conjecture — the tree subsingleton base case, draft for `sidorenko_tree_subsingleton` (R2-ALT-SID-TREE-SUB)

*References:*
* [Wikipedia](https://en.wikipedia.org/wiki/Sidorenko%27s_conjecture)
* [Si93] Sidorenko, A. (1993). "A correlation inequality for bipartite graphs."
  *Graphs Combin.* 9, pp. 201–204.

DRAFT — agent-produced formalization of a published result; no discovery
credit is claimed. The statement of `sidorenko_tree_subsingleton` is NOT
re-declared here: it is pinned by
`type_of% @SidorenkoConjecture.sidorenko_tree_subsingleton` against the
imported FC declaration itself
(`FormalConjectures/Wikipedia/SidorenkoConjecture.lean`, vendored FC
snapshot pin 9097e2f90e66d2f6244209cb1c07f7120d17ec53, file md5
1dbb12f53a7ad67062fce91521797a03, sha256
53f97833a68b309627755d494f95dec3369204ac51b79f4dd363ad47d1ff93e9, 1,030
lines; the `sidorenko_tree_subsingleton` segment is FC lines 703–717 —
docstring 699–702, attribute 703, statement 704–708, proof 709–717;
segment sha256
90b8bdaa3579c60878e4e7c4ad7d76d865c7d22bf03d0c1f63a283a675724c36,
760 chars measured; statement lines 704–708 sha256
70582bef44cfea16b95845ea9b7f0a0d4fc71e965ae2810fd6c1e4730393a52a;
statement + proof lines 704–717 sha256
5bd004f1bf5cafd1230e2b573caf1491603ac39698a593512dbcaa5f35a8d6c2).
The proof body below is ported verbatim from FC lines 709–717
(script-spliced, diff-verified byte-identical; proof-body sha256
1b262b7db65f80e7b299722bc520dac3d506d93663411b36ca3af2823ff5f93e,
408 chars, on both sides).

Proof route (as recorded in the FC file): when the tree `H` has at most
one vertex, both sides of Sidorenko's inequality evaluate to `1` — there
are no edges (`edgeCount_eq_zero_of_subsingleton`), and every function
is a homomorphism (`homCount_eq_of_subsingleton`), so
`homDensity H G = |W|^|V| / |W|^|V| = 1`. The inequality is `1 ≤ 1`.

In-file helpers used from the imported FC module, NOT re-declared
(DISC-SCAN5-style closure: 3 nodes — the target + 2 helpers — depth 1,
CLEAN; both helpers proved in the FC file, 0 sorry/admit/native tokens
in their spans, comment-stripped):
* `SidorenkoConjecture.edgeCount_eq_zero_of_subsingleton` (FC lines
  664–673; segment sha256
  73721a65a011f6d26ef493fd921b20ece0dac32f1d479c57a83490fe5e53d035).
* `SidorenkoConjecture.homCount_eq_of_subsingleton` (FC lines 682–696;
  segment sha256
  716fd832da21b9125c2f9e86ad6f5536030b66538b85ccbd25f153a4eb1bacf7).
NAMESPACE-BRIDGE NOTE: the FC proof body refers to both helpers by
their bare names, which resolve inside the FC file's
`namespace SidorenkoConjecture` (+ `open Finset SimpleGraph`, FC line
41); the draft keeps the body byte-identical and adds
`open SidorenkoConjecture` so the same bare names resolve exactly as
in the FC file — the same bridge the P2R5-53 non_bipartite filing used.
`homDensity` resolves via `open SimpleGraph`.

Helper / native-code audit (P2R4-02 discipline): the target segment
(FC lines 703–717, comment-stripped) contains 0 `sorry` / `admit` /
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
NONE is in the `sidorenko_tree_subsingleton` segment (FC lines 703–717)
and none is a dependency of it or of its two helpers, so none
contributes sorryAx to `OMA.solution`; the wrapper's plain module
build is expected to exit 0 while emitting "declaration uses 'sorry'"
warnings for those siblings only — those warnings are expected and are
not part of this draft; the axiom-audit line is the decisive check.

DISTINCT-ITEM NOTE: `contribution-lane/work-p2-sidorenko/` holds a
DIFFERENT checkpointed item — it pins `SidorenkoConjecture.sidorenko_tree`
(FC line 737), the full tree case with an arbitrary finite tree and a
tree hypothesis, whose proof case-splits on `Subsingleton V` and leaves
exactly one `sorry` (FC line 762) for the `|V| ≥ 2` inductive step.
`sidorenko_tree_subsingleton` (FC line 704) is a different declaration:
it requires `[Subsingleton V]`, has NO tree hypothesis, and is the
`|V(T)| ≤ 1` base case itself, proved in full in the FC file. The
sibling draft's line 842 (`exact sidorenko_tree_subsingleton H G`) is
a USE of the imported FC declaration inside its own proof — use, not
occupancy (R2 memo §5.2 adjudication rule). Neither item occupies the
other; this filing discharges the base case the sibling's proof invokes.

Compile note: this draft imports the FC module, so the queue wrapper
first builds that module (`lake build
'FormalConjectures.Wikipedia.SidorenkoConjecture'`, plain build — not
`--wfail`, per the sibling-sorry note above). No
`SidorenkoConjecture.olean` exists yet in the vendored tree, so the
module build is required, not optional.

STEP0 probe: `contribution-lane/work-r2-sidorenko-tree-subsingleton/STEP0.md`
(verdict GO — Class A drafting; STEP0 md5
44e81ff2473057abaf1cd34ad9a493a4). Staffing-time re-screen 2026-11-30
~14:15 ET: FREE (OMA HEAD 80a35e8e350ac442046231a08b9cf836a650d347;
screen expiry 2026-12-06; ship-time re-screen still mandatory).

AI disclosure: this draft was produced by an AI agent (Bucephalus fleet, Muse)
under the program's standing rules. The proof is a port of the complete proof
already present in the FC file, not a new mathematical result.
-/

@[expose] public section

open Finset SimpleGraph
open SidorenkoConjecture

/--
**Base case of Sidorenko for trees.** When the tree `H` has at most one vertex,
both sides of Sidorenko's inequality evaluate to `1` (there are no edges, and every
function is a homomorphism). Thus the inequality `1 ≤ 1` holds trivially.

This covers the `|V(T)| = 1` base case of the induction on tree size.
-/
theorem OMA.solution : type_of% @SidorenkoConjecture.sidorenko_tree_subsingleton := by
  -- `H.edgeFinset.card = 0`, so LHS = `_ ^ 0 = 1`.
  rw [edgeCount_eq_zero_of_subsingleton H, pow_zero]
  -- `homDensity H G = |W|^|V| / |W|^|V| = 1`.
  have hWpos : 0 < Fintype.card W := Fintype.card_pos
  have hWpow : (0 : ℝ) < (Fintype.card W : ℝ) ^ Fintype.card V :=
    pow_pos (by exact_mod_cast hWpos) _
  rw [homDensity, homCount_eq_of_subsingleton H G]
  push_cast
  rw [div_self (ne_of_gt hWpow)]
