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

public import FormalConjectures.OEIS.«190363»

/-!
# OEIS A190363 — draft for `OeisA190363.conjecture` (P2R5-37)

*Reference:*
- [A190363](https://oeis.org/A190363)

DRAFT — agent-produced formalization of a published result; no discovery
credit is claimed. The statement of `conjecture` is NOT re-declared
here: it is pinned by `type_of% @OeisA190363.conjecture` against the
imported FC declaration itself (`FormalConjectures/OEIS/190363.lean`,
vendored FC snapshot pin 9097e2f90e66d2f6244209cb1c07f7120d17ec53, file
md5 6061bf6ee26cf38808509b80066c5881, sha256
d9e6663925894a57b78f786da5e801e824651b35a5292e0a40464ae33b5af33a,
136 lines; the `conjecture` segment is FC lines 94–134 — docstring
94–108, attribute 109, statement 110–111, proof 112–134). The proof
body below is ported verbatim from FC lines 112–134 (script-spliced,
diff-verified byte-identical).

Proof route (as recorded in the FC file): the conjectured recurrence
$a(n + 21) = a(n + 17) + a(n + 4) - a(n)$ (Harvey P. Dale, Jan 28 2025)
is false; it first fails at $n = 140$. The proof computes four values
of the sequence $a(n) = 2n + \lfloor n\sqrt{5/4}\rfloor + \lfloor n/4\rfloor$
via the in-file helper `floor_mul_sqrt_five_div_four` (FC lines
35–51, a `private lemma` in the FC module, used from the imported
module exactly as the FC proof does): $a(161) = 542$, $a(157) = 528$,
$a(144) = 484$, $a(140) = 471$. Instantiating the hypothesis at
$n = 140$ gives $542 = 528 + 484 - 471 = 541$, closed by `norm_num`.
The other needed in-file dependency is the definition `a` (FC lines
53–57). Closure: 2 nodes, depth 1 (DISC-SCAN5 record). The sibling
test theorems `a_1`–`a_5` (FC lines 59–92) are separate declarations,
not dependencies, and are not re-proved here.

Helper audit: the whole FC file contains zero `native` occurrences —
no `native_decide`, no `decide +native` — and zero `sorry`/`admit`
tokens (comment-stripped, nesting-aware check) in the target proof
body, in the needed helper segment, or anywhere else in the file.
Therefore no AUDIT-FLAG applies to this item: `#print axioms
OMA.solution` is expected to list only `propext` / `Classical.choice`
/ `Quot.sound` (no `sorryAx`, no `Lean.ofReduceBool`). If
`Lean.ofReduceBool` nevertheless appears, the verdict is AUDIT-FLAG,
not a clean PASS.

Compile note: this draft imports the FC module, so the queue wrapper
first builds that module (`lake build
'FormalConjectures.OEIS.«190363»'`, plain build — not `--wfail`). No
`190363.olean` exists yet in the vendored tree, so the module build is
required, not optional. The module has no unproved siblings (0 `sorry`
tokens in the whole FC file), so a plain build is expected to exit 0
with no warnings.

AI disclosure: this draft was produced by an AI agent (Bucephalus fleet, Muse)
under the program's standing rules. The proof is a port of the complete proof
already present in the FC file, not a new mathematical result.
-/

@[expose] public section

open OeisA190363

/--
Conjecture: $a(n)$ satisfies the linear recurrence with constant coefficients
$0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, -1$, i.e.,
$a(n + 21) = a(n + 17) + a(n + 4) - a(n)$ for $n \ge 1$.
- _Harvey P. Dale_, Jan 28 2025

The conjecture is false: the recurrence first fails at $n = 140$, i.e. for the term
$a(140 + 21) = a(161) = 542 \ne 541 = a(157) + a(144) - a(140)$.
-/
theorem OMA.solution : type_of% @OeisA190363.conjecture := by
  intro h
  have h161 : a 161 = 542 := by
    have h := floor_mul_sqrt_five_div_four 161 180 (by norm_num) (by norm_num)
    unfold a
    rw [h]
    rfl
  have h157 : a 157 = 528 := by
    have h := floor_mul_sqrt_five_div_four 157 175 (by norm_num) (by norm_num)
    unfold a
    rw [h]
    rfl
  have h144 : a 144 = 484 := by
    have h := floor_mul_sqrt_five_div_four 144 160 (by norm_num) (by norm_num)
    unfold a
    rw [h]
    rfl
  have h140 : a 140 = 471 := by
    have h := floor_mul_sqrt_five_div_four 140 156 (by norm_num) (by norm_num)
    unfold a
    rw [h]
    rfl
  have h' := h 140 (by norm_num)
  norm_num [h161, h157, h144, h140] at h'
