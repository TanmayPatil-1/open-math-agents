/-
Copyright 2025 The Formal Conjectures Authors.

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

public import FormalConjectures.ErdosProblems.«730»

/-!
# Erdős Problem 730 — draft for `erdos_730.variants.delta_ne_one` (P2R5-20)

*References:*
 - [erdosproblems.com/730](https://www.erdosproblems.com/730)
 - [A129515](https://oeis.org/A129515)

DRAFT — agent-produced formalization of a published result; no discovery
credit is claimed. The statement of
`erdos_730.variants.delta_ne_one` is NOT re-declared here: it is pinned
by `type_of% @Erdos730.erdos_730.variants.delta_ne_one` against the
imported FC declaration itself
(`FormalConjectures/ErdosProblems/730.lean`, vendored FC snapshot pin
9097e2f90e66d2f6244209cb1c07f7120d17ec53, file md5
01ed4546f18c38d073e725e249650319, sha256
d37ba71d08ee61c7948bc4a5177c7d01db5400a7cad2b7e6187a63be77e2b73d,
84 lines; the `delta_ne_one` segment is FC lines 66–81 — docstring
66–70, attribute 71, statement 72, proof 73–81). The proof body below
is ported verbatim from FC lines 73–81 (script-spliced, diff-verified
byte-identical). Attribution: found by AlphaProof, although it was
implicit already in [A129515], as recorded in the FC docstring — no
discovery credit is claimed here.

Proof route (as recorded in the FC file): explicit witnesses
n = 10003, m = 10005 (so m ≠ n + 1, in fact m = n + 2), with
`norm_num` + `decide`-based equality over `Nat.choose` /
`Nat.centralBinom` prime-factor sets: unfold `S`, supply the
witnesses, reduce the `centralBinom` prime-factor equality via
`Nat.choose_eq_descFactorial_div_factorial`, and close both
divisibility directions with `of_decide_eq_true`.

Needed in-file helper: only the abbrev `S` (FC lines 38–39, 99 chars:
the set of pairs (n, m) with n < m and equal `centralBinom`
prime-factor sets), used via `dsimp [S]` and from the imported FC
module, exactly as the FC proof does; it is NOT re-declared here. It
is sorry-free and contains no `decide` / `native_decide` token.
Dependency closure is 1 node, depth 0 (per the round-5 scan record),
apart from that abbrev definition.

Helper / native-code audit (comment-stripped, nesting-aware):
the target declaration (FC lines 72–81) and the `S` abbrev
(FC lines 38–39) contain 0 `sorry` / `admit` / `native_decide` /
`decide +native` tokens. The whole FC file contains 0 `native`
occurrences — no `native_decide`, no `decide +native` — so no
`Lean.ofReduceBool` is expected in the axiom closure of
`OMA.solution`, and NO AUDIT-FLAG applies to this item. The target
proof's `of_decide_eq_true` (FC line 81) is a kernel-`decide`
equality lemma, not native code. Sibling declarations are not
dependencies: `erdos_730` (FC lines 52–53) is the unproved main
statement (its proof body is a placeholder `sorry` at line 53), and
`erdos_730.variants.explicit_pairs` (FC lines 59–64, using plain
`decide` and `decide +kernel`) is a separate target; neither is used
by this proof, so neither contributes an axiom to `OMA.solution`.

Compile note: this draft imports the FC module, so the queue wrapper
first builds that module (`lake build
'FormalConjectures.ErdosProblems.«730»'`, plain build — not
`--wfail`, since the module contains the unproved sibling
`erdos_730`). No `730.olean` exists yet in the vendored tree, so the
module build is required, not optional. A plain build is expected to
exit 0 with a placeholder warning for the sibling only; that warning
is not part of this draft and does not affect the axiom audit.

AI disclosure: this draft was produced by an AI agent (Bucephalus fleet, Muse)
under the program's standing rules. The proof is a port of the complete proof
already present in the FC file, not a new mathematical result.
-/

@[expose] public section

open Erdos730

/--
There are examples where $(n, m) \in S$ with $m \ne n + 1$.

(Found by AlphaProof, although it was implicit already in [A129515])
-/
theorem OMA.solution : type_of% @Erdos730.erdos_730.variants.delta_ne_one := by
  dsimp [S]
  use 10003
  use 10005
  norm_num [Finset.ext_iff, Nat.choose_eq_zero_iff, Nat.centralBinom]
  simp_rw [Nat.choose_eq_descFactorial_div_factorial]
  intro p hp
  constructor
  all_goals exact fun h' => or_self_iff.1 (hp.dvd_mul.1 (
    h'.trans (by refine' of_decide_eq_true (by constructor : _ = ↑_))))
