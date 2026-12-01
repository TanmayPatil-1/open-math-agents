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
# Erdős Problem 885 — draft for `erdos_885.variants.k_eq_4` (P2R5-57)

*References:*
 - [erdosproblems.com/885](https://www.erdosproblems.com/885)
 - [Br19] Bremner, A., On a problem of Erdős related to common factor
   differences. (2019)

DRAFT — agent-produced formalization of a published result; no discovery
credit is claimed. The statement of
`erdos_885.variants.k_eq_4` is NOT re-declared here: it is pinned
by `type_of% @Erdos885.erdos_885.variants.k_eq_4` against the
imported FC declaration itself
(`FormalConjectures/ErdosProblems/885.lean`, vendored FC snapshot pin
9097e2f90e66d2f6244209cb1c07f7120d17ec53, file md5
3511190abbd5f9128f9dc8418f08d2bc, sha256
e656e948f8f036c6af8980efcb21495b970973922dbe8affc5fe687a466fdebf,
169 lines; the `k_eq_4` segment is FC lines 126–167 — docstring
126–128, attribute 129, statement 130–134, proof 135–167). The proof body below
is ported verbatim from FC lines 135–167 (script-spliced, diff-verified
byte-identical). Attribution: Bremner [Br19] proved this
for k = 4, as recorded in the FC docstring — no discovery credit is
claimed here.

Proof route (as recorded in the FC file): witness Ns =
{65984625, 508032000, 1578963456, 2505664000}; the intersection of the
four factor-difference sets contains {5040, 27720, 68880, 164976} — each
difference d in each D(N) via `mem_factorDifferenceSet_of_eq` with an
explicit b such that N = b * (b + d) (16 cases, each closed by
`norm_num`); finiteness of the intersection comes from
`factorDifferenceSet_finite` applied at 65984625; the ncard bound closes
by a `calc` over `Set.ncard_coe_finset` + `decide` and
`Set.ncard_le_ncard`.

Needed in-file helpers: the definition `factorDifferenceSet`
(FC lines 40–41, 97 chars, sha256
0a7235c98ec4d5c4b65f5ffa27e7ae4d269cfb7138c42c6365ad3a28145731b1),
the lemma `mem_factorDifferenceSet_of_eq` (FC lines 44–47, 221 chars,
sha256 259bb859b8d0e4200535ca8e14102d566f1dad9a939798723caa7526964aa110)
and the lemma `factorDifferenceSet_finite` (FC lines 50–58, 547 chars,
sha256 1636ce0f2fd421ebde318e8df2505e2e35c85c8ff03034d19918fe6d7144f8f6),
used from the imported FC module, exactly as the FC proof does; none
is re-declared here. Dependency closure is 4 nodes, depth 1 (per the
round-5 scan record: the target + these three helpers).

Helper / native-code audit (comment-stripped, nesting-aware, newlines
preserved): the target declaration (FC lines 130–167) and all three
needed helpers contain 0 `sorry` / `admit` / `native_decide` /
`decide +native` tokens. The whole FC file contains 0 `native`
occurrences — no `native_decide`, no `decide +native` — so no
`Lean.ofReduceBool` is expected in the axiom closure of
`OMA.solution`, and NO AUDIT-FLAG applies to this item. The target
proof's plain `decide`s (FC line 135, positivity side-goal of the
`refine`, and FC line 166, the `Finset.card` computation) are
kernel-`decide`, not native code; the `by simp` on FC line 135 closes
the `Ns.card = 4` side-goal. Sibling declarations are not
dependencies: `erdos_885` (FC lines 65–70) is the unproved main
statement (its proof body is a placeholder `sorry` at line 70, the
file's only stripped `sorry`), and `erdos_885.variants.k_eq_2`
(FC lines 76–94) and `erdos_885.variants.k_eq_3` (FC lines 100–124)
are separate targets; none is used by this proof, so none contributes
an axiom to `OMA.solution`.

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
Bremner [Br19] proved this for $k=4$.
-/
theorem OMA.solution : type_of% @Erdos885.erdos_885.variants.k_eq_4 := by
  refine ⟨{65984625, 508032000, 1578963456, 2505664000}, by simp, by decide, ?_⟩
  have hsub : (↑({5040, 27720, 68880, 164976} : Finset ℕ) : Set ℕ) ⊆
      ⋂ n ∈ ({65984625, 508032000, 1578963456, 2505664000} : Finset ℕ),
        factorDifferenceSet n := by
    intro d hd
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hd
    simp only [Set.mem_iInter, Finset.mem_insert, Finset.mem_singleton]
    rintro n (rfl | rfl | rfl | rfl) <;> rcases hd with rfl | rfl | rfl | rfl
    -- `N = b * (b + d)`, with `b` listed per `N` in the order `d = 5040, 27720, 68880, 164976`
    exacts [mem_factorDifferenceSet_of_eq (b := 5985) (by norm_num),
      mem_factorDifferenceSet_of_eq (b := 2205) (by norm_num),
      mem_factorDifferenceSet_of_eq (b := 945) (by norm_num),
      mem_factorDifferenceSet_of_eq (b := 399) (by norm_num),
      mem_factorDifferenceSet_of_eq (b := 20160) (by norm_num),
      mem_factorDifferenceSet_of_eq (b := 12600) (by norm_num),
      mem_factorDifferenceSet_of_eq (b := 6720) (by norm_num),
      mem_factorDifferenceSet_of_eq (b := 3024) (by norm_num),
      mem_factorDifferenceSet_of_eq (b := 37296) (by norm_num),
      mem_factorDifferenceSet_of_eq (b := 28224) (by norm_num),
      mem_factorDifferenceSet_of_eq (b := 18144) (by norm_num),
      mem_factorDifferenceSet_of_eq (b := 9072) (by norm_num),
      mem_factorDifferenceSet_of_eq (b := 47600) (by norm_num),
      mem_factorDifferenceSet_of_eq (b := 38080) (by norm_num),
      mem_factorDifferenceSet_of_eq (b := 26320) (by norm_num),
      mem_factorDifferenceSet_of_eq (b := 14000) (by norm_num)]
  have hfin : (⋂ n ∈ ({65984625, 508032000, 1578963456, 2505664000} : Finset ℕ),
      factorDifferenceSet n).Finite :=
    (factorDifferenceSet_finite (by norm_num : 1 ≤ 65984625)).subset
      (Set.iInter₂_subset 65984625 (by simp))
  calc 4 = (↑({5040, 27720, 68880, 164976} : Finset ℕ) : Set ℕ).ncard := by
        rw [Set.ncard_coe_finset]; decide
    _ ≤ _ := Set.ncard_le_ncard hsub hfin
