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

public import FormalConjectures.OEIS.«113019»

/-!
# OEIS A113019 — draft for `OeisA113019.conjecture` (P2R5-05)

*References:*
- [A113019](https://oeis.org/A113019)

DRAFT — agent-produced formalization of a published result; no discovery
credit is claimed. The statement of `conjecture` is NOT re-declared
here: it is pinned by `type_of% @OeisA113019.conjecture` against the
imported FC declaration itself (`FormalConjectures/OEIS/113019.lean`,
vendored FC snapshot pin 9097e2f90e66d2f6244209cb1c07f7120d17ec53, file
md5 6237d79852c24b2a68b69e86cba65e73, 75 lines; the `conjecture`
segment is FC lines 63–73 — docstring 63–67, attribute 68, statement
69, proof 70–73). The proof body below is ported verbatim from FC
lines 70–73 (script-spliced, diff-verified byte-identical).

The only in-file dependency of the proof is the definition
`OeisA113019.a` (FC lines 34–46: docstring 34–37, def 38–46) — the
number of digits of `n` raised to the power of the digital root of
`n`. It is used from the imported FC module, exactly as the FC proof
does, and is not re-declared here. The sibling test theorems
`a_0`–`a_4` (FC lines 48–61, plain kernel `decide`) are separate
in-file declarations, not dependencies of `conjecture`, and are not
included here.

Proof route (as recorded in the FC file): the claim that the only
fixed points of `a` are 1 and 32 is FALSE — the explicit witness
`n = 387420489 = 9^9` is also a fixed point (9 digits, digital root
9, so `a 387420489 = 9^9 = 387420489`, by `simp [a]`; credit in the
FC docstring: Kenta Kitamura, Aug 14 2026). The proof instantiates
the hypothesis at the witness and closes by `omega`.

Native-code check (recorded explicitly; contrast the P2R4-02
AUDIT-FLAG — no flag applies here): zero `native` occurrences in the
whole FC file and in the needed dependency segment — no
`native_decide`, no `decide +native`. The needed helper `a` is a
plain definition, and the proof uses only `simp` / `rcases` /
`omega`, so no `Lean.ofReduceBool` is expected in the axiom closure
of `OMA.solution`. The whole FC file is sorry-free (0 `sorry` /
`admit` tokens, comment-stripped check).

Compile note: this draft imports the FC module, so the queue wrapper
first builds that module (`lake build
'FormalConjectures.OEIS.«113019»'`, plain build — not `--wfail`).
No `113019` olean exists yet in the vendored tree, so the module
build is required, not optional. The module has no unproved siblings
(0 `sorry` tokens in the whole FC file), so a plain build is
expected to exit 0 with no warnings.

AI disclosure: this draft was produced by an AI agent (Bucephalus fleet, Muse)
under the program's standing rules. The proof is a port of the complete proof
already present in the FC file, not a new mathematical result.
-/

@[expose] public section

open OeisA113019

/--
$n=1$ and $32$ are fixed points. Are there any others?

Yes: 9^9 = 387420489 is also a fixed point. - [Kenta Kitamura](https://oeis.org/wiki/User:Kenta_Kitamura), Aug 14 2026
-/
theorem OMA.solution : type_of% @OeisA113019.conjecture := by
  intro h
  have hfixed : a 387420489 = 387420489 := by
    simp [a]
  rcases h 387420489 hfixed with h | h <;> omega
