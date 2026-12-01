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

public import FormalConjectures.ErdosProblems.«939»

/-!
# Erdős Problem 939 — draft for `erdos_939.variants.euler` (P2R5-10)

*References:*
- [erdosproblems.com/939](https://www.erdosproblems.com/939)
- [LaPa67] Lander, L. J. and Parkin, T. R., _A counterexample to Euler's sum of powers
  conjecture_. Math. Comp. (1967), 101-103.

DRAFT — agent-produced formalization of a published result; no discovery
credit is claimed. The statement of `erdos_939.variants.euler` is NOT
re-declared here: it is pinned by `type_of%
@Erdos939.erdos_939.variants.euler` against the imported FC declaration
itself (`FormalConjectures/ErdosProblems/939.lean`, vendored FC snapshot
pin 9097e2f90e66d2f6244209cb1c07f7120d17ec53, file md5
9c8f2737df2787c11e2ff2d0526690bc, sha256
d0be86b6940893ffd1a73a25597187ab3625578889ceeddeb3348eba14a7a180, 164
lines; the `euler` segment is FC lines 146–162 — docstring 146–154,
attribute 155, statement 156–157, proof 158–162; segment sha256
7fab8a55ab5c9a50a2ad295c77580ca4a4a5baacd0cfc16faa4772ca7a66ba86). The
proof body below is ported verbatim from FC lines 158–162
(script-spliced, diff-verified byte-identical; proof-body sha256
c134f4a7e57db6c84443cca157c53777572db7440eb81d8dba33a2503ced243d).

Proof route (as recorded in the FC file): Euler's sum-of-powers
conjecture — that the sum of `k - 1` many `k`-th powers is never a
`k`-th power — is false for `k = 5`, as Lander and Parkin [LaPa67]
found `27^5 + 84^5 + 110^5 + 133^5 = 144^5`. The proof pushes the
negation, instantiates `k = 5` and the witness set `{27, 84, 110, 133}`,
and closes the cardinality / positivity goals by kernel `decide` and
the sum identity by `norm_num` with witness `144`.

Helper / dependency audit: the target proof needs NO in-file helper
declarations — its dependency segment is the single declaration itself
(closure CLEAN, 1 node, depth 0, per the round-5 scan). Comment-stripped
audit of the segment (FC lines 146–162): 0 placeholder tokens, 0
`native_decide`, 0 `decide +native`, 0 `native` occurrences at all; the
only `decide` uses are the two plain kernel `decide`s in the closing
`refine` (FC line 162). NO AUDIT-FLAG applies: `Lean.ofReduceBool` is
NOT expected in the axiom closure of `OMA.solution`. The sibling
declarations of the same FC file (`erdos_939`, `variants.finite`,
`variants.infinite_of_six_le`, `variants.triples`, `variants.seven`,
`variants.eight`) are separate targets, are not dependencies of this
proof, and are not re-proved here; several are unproved in the FC file
(placeholder bodies at FC lines 62, 78, 93, 109, 133, 144 — all outside
this segment), which is why the module build in the wrapper is a plain
build, not `--wfail`. Those placeholders are not referenced by the
`euler` proof, so no `sorryAx` is expected in its axiom closure either.

Compile note: this draft imports the FC module, so the queue wrapper
first builds that module (`lake build
'FormalConjectures.ErdosProblems.«939»'`, plain build — not `--wfail`).
No `939.olean` exists yet in the vendored tree (the ErdosProblems build
dir holds 26 other modules), so the module build is required, not
optional; a plain build is expected to exit 0 with placeholder warnings
from the unproved siblings, which are not part of this draft.

AI disclosure: this draft was produced by an AI agent (Bucephalus fleet, Muse)
under the program's standing rules. The proof is a port of the complete proof
already present in the FC file, not a new mathematical result.
-/

@[expose] public section

open Nat

/--
Euler had conjectured that the sum of $k - 1$ many $k$-th powers is never a
$k$-th power, but this is false for $k=5$, as Lander and Parkin [LaPa67] found
$$27^5+84^5+110^5+133^5=144^5$$.

The summands must be positive. Without that condition a set containing `0` would count, so the
negation would be satisfied by a sum of fewer than $k-1$ powers and would claim less than the
refutation of Euler's conjecture that this theorem records.
-/
theorem OMA.solution : type_of% @Erdos939.erdos_939.variants.euler := by
  push Not
  use 5
  norm_num
  use {27, 84, 110, 133}
  refine ⟨by decide, by decide, 144, by norm_num⟩
