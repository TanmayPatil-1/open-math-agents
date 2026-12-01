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

public import FormalConjectures.ErdosProblems.«885»

/-!
# Erdős Problem 885 — draft for `erdos_885.variants.k_eq_2` (P2R5-40)

*References:*
 - [erdosproblems.com/885](https://www.erdosproblems.com/885)
 - [ErRo97] Erdős, P. and Rosenfeld, M., The factor-difference set of
   integers. (1997)

DRAFT — agent-produced formalization of a published result; no discovery
credit is claimed. The statement of
`erdos_885.variants.k_eq_2` is NOT re-declared here: it is pinned
by `type_of% @Erdos885.erdos_885.variants.k_eq_2` against the
imported FC declaration itself
(`FormalConjectures/ErdosProblems/885.lean`, vendored FC snapshot pin
9097e2f90e66d2f6244209cb1c07f7120d17ec53, file md5
3511190abbd5f9128f9dc8418f08d2bc, sha256
e656e948f8f036c6af8980efcb21495b970973922dbe8affc5fe687a466fdebf,
169 lines; the `k_eq_2` segment is FC lines 72–94 — docstring
72–74, attribute 75, statement 76–80, proof 81–94). The proof body below
is ported verbatim from FC lines 81–94 (script-spliced, diff-verified
byte-identical). Attribution: Erdős and Rosenfeld [ErRo97] proved this
for k = 2, as recorded in the FC docstring — no discovery credit is
claimed here.

Proof route (as recorded in the FC file): witness Ns = {12, 42}; the
intersection D(12) ∩ D(42) contains {1, 11} — 1 = |3 − 4| = |6 − 7|
and 11 = |1 − 12| = |3 − 14| — so its ncard is ≥ 2, via
`Set.ncard_pair` and `Set.ncard_le_ncard`; finiteness of the
intersection comes from `factorDifferenceSet_finite` applied at 12.

Needed in-file helpers: the definition `factorDifferenceSet`
(FC lines 40–41, 98 chars, sha256
119d3c0c1fa64934284673ae66f613e7d34a2da565e7e9a0deb54572b396babf)
and the lemma `factorDifferenceSet_finite` (FC lines 50–58, 548 chars,
sha256 2fa80a76e05aaef0ee22004dab09122198e67b2540d1bf3605d1726dd38701a3),
used from the imported FC module, exactly as the FC proof does; neither
is re-declared here. Both are sorry-free and contain no `decide` /
`native_decide` token. Dependency closure is 3 nodes, depth 1 (per the
round-5 scan record).

Helper / native-code audit (comment-stripped, nesting-aware):
the target declaration (FC lines 76–94) and the two needed helpers
contain 0 `sorry` / `admit` / `native_decide` / `decide +native`
tokens. The whole FC file contains 0 `native` occurrences — no
`native_decide`, no `decide +native` — so no `Lean.ofReduceBool`
is expected in the axiom closure of `OMA.solution`, and NO
AUDIT-FLAG applies to this item. The target proof's plain `decide`
(FC line 81, twice — the `Finset.card` and positivity side-goals of
the `refine`) is kernel-`decide`, not native code. Sibling
declarations are not dependencies: `erdos_885` (FC lines 65–70) is
the unproved main statement (its proof body is a placeholder `sorry`
at line 70, the file's only stripped `sorry`), and
`erdos_885.variants.k_eq_3` (FC lines 100–127) and
`erdos_885.variants.k_eq_4` (FC lines 130–167) are separate targets;
none is used by this proof, so none contributes an axiom to
`OMA.solution`.

Compile note: this draft imports the FC module, so the queue wrapper
first builds that module (`lake build
'FormalConjectures.ErdosProblems.«885»'`, plain build — not
`--wfail`, since the module contains the unproved sibling
`erdos_885`). No `885.olean` exists yet in the vendored tree, so the
module build is required, not optional. A plain build is expected to
exit 0 with a placeholder warning for the sibling only; that warning
is not part of this draft and does not affect the axiom audit.

AI disclosure: this draft was produced by an AI agent (Bucephalus fleet, Muse)
under the program's standing rules. The proof is a port of the complete proof
already present in the FC file, not a new mathematical result.
-/

@[expose] public section

open Erdos885

/--
Erdős and Rosenfeld [ErRo97] proved this is true for $k=2$.
-/
theorem OMA.solution : type_of% @Erdos885.erdos_885.variants.k_eq_2 := by
  refine ⟨{12, 42}, by decide, by decide, ?_⟩
  have hsub : ({1, 11} : Set ℕ) ⊆
      ⋂ n ∈ ({12, 42} : Finset ℕ), factorDifferenceSet n := by
    simp only [Set.subset_def, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_iInter,
      Finset.mem_insert, Finset.mem_singleton]
    rintro d (rfl | rfl) n (rfl | rfl)
    · exact ⟨3, 4, by norm_num, by norm_num⟩
    · exact ⟨6, 7, by norm_num, by norm_num⟩
    · exact ⟨1, 12, by norm_num, by norm_num⟩
    · exact ⟨3, 14, by norm_num, by norm_num⟩
  have hfin : (⋂ n ∈ ({12, 42} : Finset ℕ), factorDifferenceSet n).Finite :=
    (factorDifferenceSet_finite (by norm_num)).subset (Set.iInter₂_subset 12 (by simp))
  have h2 : ({1, 11} : Set ℕ).ncard = 2 := Set.ncard_pair (by norm_num)
  exact h2 ▸ Set.ncard_le_ncard hsub hfin
