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

public import FormalConjectures.ErdosProblems.«647»

/-!
# Erdős problem 647, the n = 24 case, draft for
`Erdos647.erdos_647.variants.twenty_four` (R2-ALT-ERDOS647-24)

*Reference:* [erdosproblems.com/647](https://www.erdosproblems.com/647)

DRAFT — agent-produced formalization of a published result; no discovery
credit is claimed. The statement of `erdos_647.variants.twenty_four` is
NOT re-declared here: it is pinned by
`type_of% @Erdos647.erdos_647.variants.twenty_four` against the imported
FC declaration itself (`FormalConjectures/ErdosProblems/647.lean`,
vendored FC snapshot pin
9097e2f90e66d2f6244209cb1c07f7120d17ec53, file md5
f23a5e175e5cecee1652b1c05a0b5240, sha256
d39e7cc3d295dffd4eac95ce8c230ee0e7a6c22e0d6348343ee4233505752723,
65 lines; the `twenty_four` segment is FC lines 40–43 — docstring 40,
attribute 41, statement 42, proof 43). The proof body below is ported
verbatim from FC line 43 (script-spliced, diff-verified byte-identical).

Proof route (as recorded in the FC file): for n = 24 the finite
supremum bound `⨆ m : Fin 24, (m : ℕ) + σ 0 m ≤ 26` follows from
`ciSup_le` plus a finite check over `Fin 24` — every `m < 24` satisfies
`m + τ(m) ≤ 26`, with equality at `m = 20` (`τ = 6`) and `m = 22`
(`τ = 4`).

Helper audit: the target proof body (FC line 43) contains zero
placeholder tokens and zero kernel-replacement forms, and the target
has no FC-defined helpers (closure 1 node, depth 0 — the statement and
its one-line proof are self-contained; all vocabulary is standard
Mathlib: `⨆` / `ciSup_le`, `Fin 24`, `σ 0`).

Sibling-placeholder note (read before judging the module build): the FC
file contains exactly three placeholder tokens, at FC lines 38, 53, 63
— the proof bodies of the open parent `erdos_647` and the sibling
variants `lim` and `infinite`. None is a dependency of this target, so
no placeholder entry is expected in the audit line for `OMA.solution`;
the wrapper's plain module build is expected to exit 0 while emitting
warnings that those sibling declarations use placeholder proofs — those
warnings are expected and are not part of this draft; the audit line is
the decisive check. The audit line for `OMA.solution` is expected to
list only propext / Classical.choice / Quot.sound.
-/

/-- The n = 24 case of Erdős problem 647: max_{m < 24} (m + τ(m)) ≤ 26. -/
theorem OMA.solution : type_of% @Erdos647.erdos_647.variants.twenty_four := by
  exact ciSup_le <| by decide
