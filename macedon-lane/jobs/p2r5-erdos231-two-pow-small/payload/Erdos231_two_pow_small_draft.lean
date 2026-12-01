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
# Erdős Problem 231 — draft for `erdos_231.variants.two_pow_small` (P2R5-26)

*References:*
- [erdosproblems.com/231](https://www.erdosproblems.com/231)
- [Er57] Erdős, Paul, *Some unsolved problems*. Michigan Math. J. (1957), 291-300.
- [Er61] Erdős, Paul, *Some unsolved problems*. Magyar Tud. Akad. Mat. Kutató Int. Közl. (1961),
  221-254.
- [Ke92] Keränen, Veikko, *Abelian squares are avoidable on $4$ letters*. Automata, languages and
  programming (Vienna, 1992) (1992), 41-52.
- [FiPu23] Fici, Gabriele and Puzynina, Svetlana, *Abelian combinatorics on words: a survey*.
  Comput. Sci. Rev. (2023), Paper No. 100532, 21.

DRAFT — agent-produced formalization of a published result; no discovery
credit is claimed. The statement of `erdos_231.variants.two_pow_small` is
NOT re-declared here: it is pinned by `type_of%
@Erdos231.erdos_231.variants.two_pow_small` against the imported FC
declaration itself (`FormalConjectures/ErdosProblems/231.lean`, vendored
FC snapshot pin 9097e2f90e66d2f6244209cb1c07f7120d17ec53, file md5
565328f55e852b0860c82d845ee9f6da, sha256
1140278949ca0b71052f1ab4e0f688b2b0b7f7d090d4c62d2b904ba4bcd40f50, 150
lines; the `two_pow_small` segment is FC lines 138–148 — docstring 138,
attribute 139, statement 140–141, proof 142–148). The proof body below
is ported verbatim from FC lines 142–148 (script-spliced, diff-verified
byte-identical).

Proof route (as recorded in the FC file): case split on `hk : k = 2 ∨
k = 3`; in each case the list `S` of length `2 ^ k` is repackaged as
`List.ofFn f` (local `key` lemma via `List.ofFn_get`), and the in-file
helper `containsAbelianSquare_of_length_four` (FC lines 85–90, for
`k = 2`) resp. `containsAbelianSquare_of_length_eight` (FC lines 92–98,
for `k = 3`) closes the case. Both helpers are proved in-file by
`decide +kernel` over the `ContainsAbelianSquare` definition (FC lines
40–42) and its decidable instance (FC line 82, via
`containsAbelianSquare_iff`, FC lines 46–80). All helpers are used from
the imported FC module, exactly as the FC proof does; none is
re-declared here. Closure: 3 nodes, depth 1 (per DISC-SCAN5).

Native-code audit (P2R4-02 discipline, recorded explicitly): the whole
FC file contains ZERO `native` occurrences (grep-verified) — no
`native_decide`, no `decide +native` anywhere, and the two needed
helpers use `decide +kernel` (kernel reduction), so NO
`Lean.ofReduceBool` is expected in the axiom closure of `OMA.solution`
and no AUDIT-FLAG applies to this item. The target segment and both
helper segments are sorry-free (comment-stripped check: the only
`sorry` token in the whole FC file is at line 124).

Sibling note: that single FC `sorry` (line 124) is the proof body of
the sibling declaration `erdos_231` (the length-`2^k - 1` statement),
which is NOT a dependency of `two_pow_small`; the other sibling,
`erdos_231.variants.two_pow` (FC lines 131–136), is a separate target
(a sibling cell's assignment) and is likewise not a dependency. The
imported module therefore builds with one placeholder warning, which
is not part of this draft and does not affect the axiom audit of
`OMA.solution`.

Compile note: this draft imports the FC module, so the queue wrapper
first builds that module (`lake build
'FormalConjectures.ErdosProblems.«231»'`, plain build — not `--wfail`,
since the module contains the unproved sibling `erdos_231`). No
`231.olean` exists yet in the vendored tree, so the module build is
required, not optional.

AI disclosure: this draft was produced by an AI agent (Bucephalus fleet, Muse)
under the program's standing rules. The proof is a port of the complete proof
already present in the FC file, not a new mathematical result.
-/

@[expose] public section

open Erdos231

/-- Every string of length $2^k$ over $k$ characters contains an abelian square for $k = 2, 3$. -/
theorem OMA.solution : type_of% @Erdos231.erdos_231.variants.two_pow_small := by
  have key : ∀ {α : Type} (S : List α) {n : ℕ}, S.length = n → ∃ f : Fin n → α, S = List.ofFn f :=
    fun S n h => by subst h; exact ⟨S.get, (List.ofFn_get S).symm⟩
  rcases hk with rfl | rfl
  · obtain ⟨f, rfl⟩ := key S hS
    exact containsAbelianSquare_of_length_four f
  · obtain ⟨f, rfl⟩ := key S hS
    exact containsAbelianSquare_of_length_eight f

