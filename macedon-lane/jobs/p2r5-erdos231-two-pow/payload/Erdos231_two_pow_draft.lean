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

public import FormalConjectures.ErdosProblems.«231»

/-!
# Erdős Problem 231 — draft for `erdos_231.variants.two_pow` (P2R5-15)

*References:*
- [erdosproblems.com/231](https://www.erdosproblems.com/231)
- [Er57] Erdős, Paul, *Some unsolved problems*. Michigan Math. J. (1957), 291-300.
- [Ke92] Keränen, Veikko, *Abelian squares are avoidable on $4$ letters*. Automata,
  languages and programming (Vienna, 1992) (1992), 41-52.
- [FiPu23] Fici, Gabriele and Puzynina, Svetlana, *Abelian combinatorics on words:
  a survey*. Comput. Sci. Rev. (2023), Paper No. 100532, 21.

DRAFT — agent-produced formalization of a published result; no discovery
credit is claimed. The statement of `erdos_231.variants.two_pow` is NOT
re-declared here: it is pinned by `type_of%
@Erdos231.erdos_231.variants.two_pow` against the imported FC declaration
itself (`FormalConjectures/ErdosProblems/231.lean`, vendored FC snapshot
pin 9097e2f90e66d2f6244209cb1c07f7120d17ec53, file md5
565328f55e852b0860c82d845ee9f6da, sha256
1140278949ca0b71052f1ab4e0f688b2b0b7f7d090d4c62d2b904ba4bcd40f50, 150
lines; the `two_pow` segment is FC lines 126–136 — docstring 126–131,
attribute 132, statement 133–134, proof 135–136; segment sha256
2b0500e02c64c0a0491aee2ae40152f534447b9248a69ef4557e0729d1a0cb7d).
The proof body below is ported verbatim from FC lines 135–136
(script-spliced, diff-verified byte-identical; proof-body sha256
0395cbe3cb16c71ffc4ebcec09ea82f8abb7842481aa1924b4bb3319c16b8b34).

Proof route (as recorded in the FC file): the $2^k$ variant is false at
$k = 4$: instantiate the hypothesis at $k = 4$ and apply the in-file
helper `not_containsAbelianSquare_example` — the explicit string
$1213121412132124$ (as the `List (Fin 4)` literal
`[0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 1, 0, 1, 3]`) of length $2^4 = 16$
contains no abelian square. The helper is a separate in-file declaration
(FC lines 78–83 — docstring 78–79, attribute 80, statement 81–82, proof
line 83) and is used from the imported FC module, exactly as the FC proof
does; it is not re-proved here. Its own dependencies are the in-file
definition `ContainsAbelianSquare` (FC lines 40–41) and the decidable
instance (FC lines 75–76, via `containsAbelianSquare_iff`, FC lines
46–73).

Helper audit (comment-stripped, nesting-aware strip of the whole FC
file): the target proof body (FC lines 135–136) and the needed helper
segment (FC lines 78–83, with its dependencies at lines 40–41, 46–73,
75–76) contain 0 `sorry` / `admit` / `native_decide` / `decide +native`
tokens, and the whole FC file contains 0 `native` occurrences
(comment-stripped). The helper's proof is `decide +kernel` (FC line 83)
— a kernel `decide`, not native code — so `Lean.ofReduceBool` is NOT
expected in the axiom closure of `OMA.solution`, and no AUDIT-FLAG
applies (contrast the P2R4-02 native-helper flag). The whole FC file's
single placeholder token (comment-stripped) sits at FC line 124, in the
sibling main declaration `erdos_231` (the $2^k - 1$ form), which is NOT
a dependency of this proof and must NOT contribute `sorryAx` to its
axiom closure. The sibling `erdos_231.variants.two_pow_small` (FC lines
138–148) is a separate target (staffed by a sibling cell) and is not
included here.

Compile note: this draft imports the FC module, so the queue wrapper
first builds that module (`lake build
'FormalConjectures.ErdosProblems.«231»'`, plain build — not `--wfail`,
since the module contains the unproved sibling main declaration
`erdos_231`, whose placeholder warning a plain build tolerates; that
warning is not part of this draft). No `231.olean` exists yet in the
vendored tree, so the module build is required, not optional.

AI disclosure: this draft was produced by an AI agent (Bucephalus fleet, Muse)
under the program's standing rules. The proof is a port of the complete proof
already present in the FC file, not a new mathematical result.
-/

@[expose] public section

open Erdos231

/-- Perhaps Erdős meant $2^k$, where indeed there is an example for $k=4$:
$$1213121412132124.$$
Every string of length $2^k$ over $k$ characters contains an abelian square
for $k = 2, 3$, but not for $k \geq 4$. (Erdős Problem 231, `two_pow` variant.) -/
theorem OMA.solution : type_of% @Erdos231.erdos_231.variants.two_pow := by
  intro h
  exact not_containsAbelianSquare_example (h 4 (by norm_num) _ rfl)
