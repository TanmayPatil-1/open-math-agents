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

public import FormalConjectures.Mathoverflow.«75792»

/-!
# MathOverflow 75792 — draft for `Mathoverflow75792.complexity_five_pow` (R2-ALT-COMPLEXITY5)

*Reference:*
- [MathOverflow 75792](https://mathoverflow.net/questions/75792) — integer
  complexity of powers of 5.

DRAFT — agent-produced formalization of a published result; no discovery
credit is claimed. The statement of `complexity_five_pow` is NOT
re-declared here: it is pinned by `type_of%
@Mathoverflow75792.complexity_five_pow` against the imported FC declaration
itself (`FormalConjectures/Mathoverflow/75792.lean`, vendored FC snapshot
pin 9097e2f90e66d2f6244209cb1c07f7120d17ec53, file md5
7cc16cad824d26b4f647a3592a6f60e7, sha256
4a73aa79ccc157ba16b112ed7471f465042117a76844ff572cba9310dac6c625, 221
lines; the `complexity_five_pow` segment is FC lines 202–206 — docstring 202,
attribute 203, statement 204, proof 205–206; segment sha256
8c4a90613b02e09a09b4b4c6e3445ec0bba660d2f9bad27ee83b77dde9e1f36f).
The proof body below is ported verbatim from FC lines 205–206
(script-spliced, diff-verified byte-identical; proof-body sha256
1b143a5a5f85d39809453b653a0d929d96f402bd4345a62a57de37c546933b73).

Proof route (as recorded in the FC file): the claim `complexity (5 ^ n) =
5 * n` for all `0 < n` is false at `n = 6`: `5 ^ 6 = 15625` is reachable
in 29 steps (`Reachable.five_pow_six`, FC lines 195–200 — `5^6 = 1 + 2^3 *
3^2 * (1 + 2^3 * 3^3)`), so `complexity (5 ^ 6) ≤ 29 < 30 = 5 * 6`.
Instantiate the hypothesis at 6 and derive the contradiction by `decide`.

Helper audit (comment-stripped, nesting-aware strip of the whole FC
file): the target proof body (FC lines 205–206) and the needed helper
segment (FC lines 195–200, with its dependencies `Reachable.pow'`
FC lines 191–193, `Reachable.pow` FC lines 185–190,
`Reachable.complexity_le` FC lines 144–149, the `complexity` definition
FC lines 141–142, and `not_reachable_zero_fst` FC lines 55–60) contain 0
`sorry` / `admit` / `native_decide` / `decide +native` tokens, and the whole
FC file contains 0 `native` occurrences (comment-stripped). The proof's
two `by decide` occurrences (FC line 206 — `0 < 6` and `¬ (30 ≤ 29)`) are
plain kernel `decide`, not native code — so `Lean.ofReduceBool` is NOT
expected in the axiom closure of `OMA.solution`, and no AUDIT-FLAG
applies. The whole FC file's placeholder tokens (comment-stripped) sit at
FC lines 214 and 219, in the sibling declarations `complexity_three_pow`
(already PROVED in-tree: `proofs/Mathoverflow75792.complexity_three_pow.lean`)
and `complexity_two_pow`, which are NOT dependencies of this proof and must
NOT contribute `sorryAx` to its axiom closure.

Compile note: this draft imports the FC module, so the queue wrapper
first builds that module (`lake build
'FormalConjectures.Mathoverflow.«75792»'`, plain build — not `--wfail`,
since the module contains the unproved sibling declarations
`complexity_three_pow` / `complexity_two_pow`, whose placeholder warnings
a plain build tolerates; those warnings are not part of this draft). No
`75792.olean` exists yet in the vendored tree, so the module build is
required, not optional.

AI disclosure: this draft was produced by an AI agent (Bucephalus fleet, Muse)
under the program's standing rules. The proof is a port of the complete proof
already present in the FC file, not a new mathematical result.
-/

@[expose] public section

open Mathoverflow75792

/-- Is `5n` the complexity of `5^n` for `0 < n`? Answer: No. -/
theorem OMA.solution : type_of% @Mathoverflow75792.complexity_five_pow := by
  simp [not_forall]
  exact ⟨6, by decide, fun h ↦ absurd (h ▸ Reachable.five_pow_six.complexity_le) (by decide)⟩
