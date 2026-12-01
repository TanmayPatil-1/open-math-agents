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

public import FormalConjectures.Wikipedia.Selfridge

/-!
# Selfridge sequence conjecture — sufficient condition, draft for
`selfridge_seq_conjecture.variants.sufficient_condition` (P2R5-29)

*Reference:*
[Wikipedia — John Selfridge](https://en.wikipedia.org/wiki/John_Selfridge#Selfridge's_conjecture_about_primality_testing)

DRAFT — agent-produced formalization of a published result; no discovery
credit is claimed. The statement of
`selfridge_seq_conjecture.variants.sufficient_condition` is NOT
re-declared here: it is pinned by `type_of%
@Selfridge.selfridge_seq_conjecture.variants.sufficient_condition`
against the imported FC declaration itself
(`FormalConjectures/Wikipedia/Selfridge.lean`, vendored FC snapshot pin
9097e2f90e66d2f6244209cb1c07f7120d17ec53, file md5
547b392e5a01d893dbd7f42fc88db301, sha256
a849ad63f1f1cb2584c00763ef0d05ac959b990de4b0132d837f34dc9ab3b3c3, 159
lines; the target segment is FC lines 139–155 — docstring 139–145,
attribute 146, statement 147–148, proof 149–155). The proof body below
is FC lines 149–155 verbatim (script-spliced, diff-verified
byte-identical), preceded by exactly one added line, `intro n hn hn'`:
under the `type_of%` pin the statement binders `(n : ℕ) (hn : Prime
n.fermatNumber) (hn' : n ≥ 5)` are part of the goal's pi-type rather
than named hypotheses as in the FC file, so they must be introduced
under their FC names before the FC body (whose first line, `intro
hmono`, then introduces the monotonicity hypothesis of the target
proposition `¬ Monotone fermatFactors`). No other change is made. The only in-file helper is the definition
`fermatFactors` (FC line 129, `n.fermatNumber.primeFactors.card`), used
from the imported FC module, exactly as the FC proof does; it is a
definition with no proof body, hence sorry-free by construction.
DISC-SCAN5 closure: CLEAN, 2 nodes, depth 1.

Proof route (as recorded in the FC file): assume a Fermat prime
`n.fermatNumber` with `n ≥ 5`. Then `fermatFactors n = 1` (a prime has
exactly one prime factor, via `hn.nat_prime`), while `fermatFactors 5
= 2` because the fifth Fermat number factors as `F₅ = 641 * 6700417`
(both factors prime, checked by `norm_num`; arithmetic re-checked at
draft time: `641 * 6700417 = 4294967297 = 2^32 + 1`). Monotonicity of
`fermatFactors` at `5 ≤ n` would force `2 ≤ 1`, closed by `omega` —
so the parent conjecture `¬ Monotone fermatFactors` holds.

Native-code check (P2R4-02 discipline; NO AUDIT-FLAG applies here):
zero `native` occurrences in the whole FC file (comment-stripped,
nesting-aware) — no `native_decide`, no `decide +native` — in the
target segment or anywhere else, so `Lean.ofReduceBool` is NOT
expected in the axiom closure of `OMA.solution`; if it nevertheless
appears, the verdict is AUDIT-FLAG, not clean PASS.

Sibling-placeholder note (flagged, not a defect): the FC file contains
exactly two placeholder tokens (comment-stripped), at FC lines 74 and
137 — the proof bodies of the SIBLING open declarations
`selfridge_conjecture` (primality testing) and the parent
`selfridge_seq_conjecture` itself. Neither is a proof dependency of
this target: the target's statement merely *states* the parent
proposition via `type_of% selfridge_seq_conjecture` inside its own FC
statement, and its proof derives that proposition from the hypotheses;
it never uses the parent's placeholder proof. The wrapper's plain
module build is therefore expected to exit 0 while emitting
"declaration uses 'sorry'" warnings for those two siblings only —
those warnings are expected and are not part of this draft; the
axiom-audit line is the decisive check (`sorryAx` must NOT appear).

Compile note: this draft imports the FC module, so the queue wrapper
first builds that module (`lake build
'FormalConjectures.Wikipedia.Selfridge'`, plain build — not
`--wfail`, per the sibling-placeholder note). No `Selfridge.olean`
exists yet in the vendored tree, so the module build is required, not
optional.

AI disclosure: this draft was produced by an AI agent (Bucephalus fleet, Muse)
under the program's standing rules. The proof is a port of the complete proof
already present in the FC file, not a new mathematical result.
-/

@[expose] public section

open Selfridge

/--
Selfridge conjectured that the number of prime factors of the `n`-th Fermat number does not grow
monotonically in $n$.

A sufficient condition for this conjecture to hold is that there exists a Fermat prime larger than
65537.
-/
theorem OMA.solution : type_of% @Selfridge.selfridge_seq_conjecture.variants.sufficient_condition := by
  intro n hn hn'
  intro hmono
  have h1 : fermatFactors n = 1 := by simp [fermatFactors, hn.nat_prime]
  have h5 : fermatFactors 5 = 2 := by
    have hf : Nat.fermatNumber 5 = 641 * 6700417 := by norm_num [Nat.fermatNumber]
    rw [fermatFactors, hf, Nat.primeFactors_mul (by norm_num) (by norm_num)]
    norm_num [show Nat.Prime 641 by norm_num, show Nat.Prime 6700417 by norm_num]
  have := hmono hn'; omega
