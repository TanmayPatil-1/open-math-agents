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

public import FormalConjectures.Wikipedia.UnionClosed

/-!
# Union-closed sets conjecture — draft for `univ_card_two` (P2R5-67)

*Reference:*
[Wikipedia, Union-closed sets conjecture](https://en.wikipedia.org/wiki/Union-closed_sets_conjecture)
(the reference recorded in the FC file itself)

DRAFT — agent-produced formalization of a published result; no discovery
credit is claimed. The statement of
`union_closed.variants.univ_card_two` is NOT re-declared here: it is
pinned by `type_of%
@UnionClosed.union_closed.variants.univ_card_two` against the imported
FC declaration itself (`FormalConjectures/Wikipedia/UnionClosed.lean`,
vendored FC snapshot pin 9097e2f90e66d2f6244209cb1c07f7120d17ec53, file md5
f36e84b860b5d31ff7e01ac4d3f2f85e, sha256
2eed6f767e60e2103c3edb55d74416ab58961129cf89edcb0f9861b47698a265, 225
lines; the `univ_card_two` segment is FC lines 110–119 — docstring
110–113, attribute 114, statement 115–118, proof 119; segment sha256
c79967849028d611b2db308570caccbdb314eb0a862dca47a4a092e637fdc189,
proof-body sha256
3b5227ebaa00df5fcbd12034bb46cd858852c0b732a2bd2dae2e762ed0376d41).

Proof route (as recorded in the FC file): the union-closed 1/2 bound
for the 2-element universe, by brute force. `Finset (Finset (Fin 2))`
has 2^4 = 16 families; after `+revert`, kernel `decide` evaluates the
decidable proposition over all 16 families × 2 choices of `i`, each
check being small `Finset` card/filter operations plus small-`ℚ`
arithmetic. No `intro` line is needed: the FC statement's binders are
explicit theorem binders (the section variables `n`, `A` do not occur
in the `Fin 2` statement), so the pinned `type_of%` goal is exactly the
FC statement and the proof body below is ported byte-identical
(script-spliced, diff-verified) from FC line 119, with no added lines.
The declaration needs NO in-file helper theorems: its transitive
closure inside the FC file is itself alone (DISC-SCAN5 closure: 1 node,
depth 0, CLEAN); the only other FC declaration it touches is the
`IsUnionClosed` abbrev (FC lines 40–41), a definition in the imported
module, not a theorem.

Kernel-`decide` feasibility (P2R2-15 discipline; probe verdict GO,
STEP0.md): the enumeration is tiny (16 families) against the
discipline's motivating case (Steiner S(5,6,12), ~50× the enumeration
and far heavier per check). Residual kernel-cost risk is bounded and
observable at queue-compile time; this draft's first queue run IS the
bounded kernel-decide probe — kill or split into explicit family cases
if the log shows a kernel timeout. Expected axiom set at audit time is
the standard kernel-`decide` set (propext / Classical.choice /
Quot.sound only).

Sibling-`sorry` note (read before judging the module build): the FC
file contains exactly five `sorry` tokens (comment-stripped), at FC
lines 64, 77, 91, 108, 223 — the proof bodies of the SIBLING
declarations `union_closed` (the still-open conjecture, line 64),
`union_closed.variants.yu` (77), `union_closed.variants.univ_card`
(91), `union_closed.variants.family_card` (108), and
`union_closed.variants.cardinality_even_of_union_closed_tight` (223).
None is a helper of `univ_card_two` and this proof does not depend on
any of them, so none contributes `sorryAx` to `OMA.solution`. The queue
wrapper's plain module build (NOT `--wfail`) is therefore expected to
exit 0 while emitting "declaration uses 'sorry'" warnings for those
siblings; those warnings are expected and are not part of this draft.
The axiom-audit line is the decisive check.

Native-code audit (P2R4-02 discipline, recorded explicitly): the whole
FC file contains ZERO `native` tokens (comment-stripped check) — no
`native_decide`, no `decide +native`, no `ofReduceBool` — in the
target segment or anywhere else. The file's only `decide` token is
this target's own `decide +revert +kernel` (FC line 119): a kernel
`decide`, not a native-code proof. NO AUDIT-FLAG applies to this item:
`#print axioms OMA.solution` is expected to list only `propext` /
`Classical.choice` / `Quot.sound`, with no `Lean.ofReduceBool` and no
`sorryAx`. (If `Lean.ofReduceBool` nevertheless appears, the verdict is
AUDIT-FLAG, not a clean PASS — see the wrapper / queue request.)

Compile note: this draft imports the FC module, so the queue wrapper
first builds that module (`lake build
'FormalConjectures.Wikipedia.UnionClosed'`, plain build — not
`--wfail`, per the sibling-sorry note above). No
`UnionClosed.olean` exists yet in the vendored tree (the
`.lake/build/lib/lean/FormalConjectures/Wikipedia/` directory does not
exist), so the module build is required, not optional.

AI disclosure: this draft was produced by an AI agent (Bucephalus
fleet, Muse) under the program's standing rules. The proof is a port of
the complete proof already present in the FC file, not a new
mathematical result.
-/

@[expose] public section

open Finset

theorem OMA.solution : type_of% @UnionClosed.union_closed.variants.univ_card_two := by
  decide +revert +kernel
