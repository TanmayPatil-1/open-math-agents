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

public import FormalConjectures.Wikipedia.EulerSumOfPowers

/-!
# Euler's sum of powers conjecture — draft for `false_for_k5` (P2R5-08)

*Reference:*
[Wikipedia, Euler's sum of powers conjecture](https://en.wikipedia.org/wiki/Euler's_sum_of_powers_conjecture)
(the reference recorded in the FC file itself)

DRAFT — agent-produced formalization of a published result; no discovery
credit is claimed. The statement of
`eulers_sum_of_powers_conjecture.false_for_k5` is NOT re-declared here:
it is pinned by `type_of%
@EulerSumOfPowers.eulers_sum_of_powers_conjecture.false_for_k5` against
the imported FC declaration itself
(`FormalConjectures/Wikipedia/EulerSumOfPowers.lean`, vendored FC
snapshot pin 9097e2f90e66d2f6244209cb1c07f7120d17ec53, file md5
04fe434bdee847b5911ed9d21da97438, sha256
16b818cb980657bca388796e4a6f80aa47681f1c2c0dd81eb5bec127102c30fd, 63
lines; the `false_for_k5` segment is FC lines 53–61 — docstring 53,
attribute 54, statement 55–56, proof 57–61). The proof body below is
ported verbatim from FC lines 57–61 (script-spliced, diff-verified
byte-identical; proof-body sha256
b1df93f5bf7de861d374edc476ed8cea07dba81938916ab6f6d718234e823d3b).

Proof route (as recorded in the FC file): explicit counterexample
27^5 + 84^5 + 110^5 + 133^5 = 144^5 (both sides 61917364224, checked
arithmetically at draft time). The proof pushes the negation, supplies
n = 4 and b = 144, discharges the side conditions by `norm_num`,
supplies the witness vector `![27, 84, 110, 133]`, and closes the
remaining finite goals by plain kernel `decide`. The declaration needs
NO in-file helpers: its transitive closure inside the FC file is
itself alone (DISC-SCAN5 closure: 1 node, depth 0, CLEAN). The sibling
declarations of the FC file (the parent
`eulers_sum_of_powers_conjecture`, research open, and
`eulers_sum_of_powers_conjecture.false_for_k4`) are separate
declarations and are not re-proved here and are not dependencies of
this proof.

Native-code audit (P2R4-02 discipline, recorded explicitly): the whole
FC file contains ZERO `native` tokens (comment-stripped check) — no
`native_decide`, no `decide +native` — in the target segment or
anywhere else. The target proof's closing `decide` (FC line 61) is
plain kernel `decide`. NO AUDIT-FLAG applies to this item:
`#print axioms OMA.solution` is expected to list only `propext` /
`Classical.choice` / `Quot.sound`, with no `Lean.ofReduceBool` and no
`sorryAx`.

Sibling-`sorry` note (read before judging the module build): the FC
file contains exactly one `sorry` token (comment-stripped), at FC line
41 — the proof body of the SIBLING parent declaration
`eulers_sum_of_powers_conjecture` (the still-open k ≥ 6 statement,
`@[category research open]`). It is not a helper of `false_for_k5` and
this proof does not depend on it, so it contributes no `sorryAx` to
`OMA.solution`. The queue wrapper's plain module build (NOT `--wfail`)
is therefore expected to exit 0 while emitting a "declaration uses
'sorry'" warning for that sibling; that warning is expected and is not
part of this draft. The axiom-audit line is the decisive check.

Compile note: this draft imports the FC module, so the queue wrapper
first builds that module (`lake build
'FormalConjectures.Wikipedia.EulerSumOfPowers'`, plain build — not
`--wfail`, per the sibling-`sorry` note above). No
`EulerSumOfPowers.olean` exists yet in the vendored tree, so the module
build is required, not optional.

AI disclosure: this draft was produced by an AI agent (Bucephalus fleet, Muse)
under the program's standing rules. The proof is a port of the complete proof
already present in the FC file, not a new mathematical result.
-/

@[expose] public section

/-- Euler's sum of powers conjecture is false for $k=5$ (counterexample exists). -/
theorem OMA.solution : type_of% @EulerSumOfPowers.eulers_sum_of_powers_conjecture.false_for_k5 := by
  push Not
  use 4, 144
  norm_num
  use ![27, 84, 110, 133]
  decide
