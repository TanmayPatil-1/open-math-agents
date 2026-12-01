-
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
# Erdős Problem 885 — `erdos_885.variants.k_eq_3`, draft (P2R5-49)

*References:*
- [erdosproblems.com/885](https://www.erdosproblems.com/885)
- [Ji99] Jiménez-Urroz, J., *A note on a conjecture of Erdős and {R}osenfeld*.
  (1999).

DRAFT — agent-produced formalization of a published result; no discovery
credit claimed. The statement of `erdos_885.variants.k_eq_3` is NOT
re-declared here: it is pinned by
`type_of% @Erdos885.erdos_885.variants.k_eq_3` against the imported
FC declaration itself (`FormalConjectures/ErdosProblems/885.lean`,
vendored FC snapshot pin 9097e2f90e66d2f6244209cb1c07f7120d17ec53, file md5
3511190abbd5f9128f9dc8418f08d2bc, sha256
e656e948f8f036c6af8980efcb21495b970973922dbe8affc5fe687a466fdebf, 169 lines;
the `k_eq_3` segment is FC lines 96–124 — docstring 96–98, attribute
99, statement 100–104, proof 105–124). The proof body below is ported
verbatim from FC lines 105–124 (script-spliced, diff-verified
byte-identical).

Proof route (as recorded in the FC file): Jiménez-Urroz [Ji99] proved the
$k = 3$ case with the witness $\{1936, 4900, 32400\}$. The three
differences $\{0, 105, 480\}$ lie in each factor-difference set $D(N)$:
$0$ via the squares $44^2 = 1936$, $70^2 = 4900$, $180^2 = 32400$;
$105$ via $16 \cdot 121 = 1936$, $35 \cdot 140 = 4900$,
$135 \cdot 240 = 32400$; $480$ via $4 \cdot 484 = 1936$,
$10 \cdot 490 = 4900$, $60 \cdot 540 = 32400$ — nine cases, each an
explicit factor pair $(a, b)$ with $a \cdot b = N$ and $|a - b| = d$,
both side goals closed by `norm_num`. Finiteness of the intersection comes
from `factorDifferenceSet_finite` (FC line 50); `Set.ncard_eq_three`
gives $\mathrm{ncard}\,\{0, 105, 480\} = 3$; `Set.ncard_le_ncard`
closes the bound.

Helper audit: the target needs NO in-file helper lemmas of its own — its
only in-file dependencies are the definition `factorDifferenceSet`
(FC line 40) and the lemma `factorDifferenceSet_finite` (FC line 50),
both used from the imported FC module, exactly as the FC proof does; all
other names are Mathlib (`Set.ncard_eq_three`, `Set.ncard_le_ncard`,
`Set.iInter₂_subset`). The sibling helper `mem_factorDifferenceSet_of_eq`
(FC line 44) is the $k = 4$ route's tool and is NOT used here. The whole
FC file was audited (comment-stripped, nesting-aware): the target segment
(lines 96–124) has zero placeholder / native-code tokens, and the whole
file has zero `native` tokens — no `native_decide`, no `decide +native` —
so no AUDIT-FLAG applies and `Lean.ofReduceBool` is NOT expected in the
axiom closure of `OMA.solution` (if it nevertheless appears, the verdict
is AUDIT-FLAG, not clean PASS). The two `decide`s in the proof (FC line
105) are plain kernel `decide`, not `decide +kernel`. Sibling
declaration in the same FC file: the main `erdos_885` (FC line 65) is
still open (`sorry`, FC line 70) — the only `sorry` in the file; it is
not a dependency of `k_eq_3`, so it contributes no sorryAx to
`OMA.solution`, and the wrapper's plain module build is expected to exit
0 while emitting a "declaration uses 'sorry'" warning for that sibling
only — that warning is expected and is not part of this draft; the
axiom-audit line is the decisive check.

AI disclosure: this draft was produced by an AI agent (Bucephalus fleet, Muse)
under the program's standing rules. The proof is a port of the complete proof
already present in the FC file, not a new mathematical result.
-/

@[expose] public section

/-- Jiménez-Urroz [Ji99] proved the $k = 3$ case: the witness
$\{1936, 4900, 32400\}$ has $|\cap_i D(N_i)| \geq 3$. -/
theorem OMA.solution : type_of% @Erdos885.erdos_885.variants.k_eq_3 := by
  refine ⟨{1936, 4900, 32400}, by decide, by decide, ?_⟩
  have hsub : ({0, 105, 480} : Set ℕ) ⊆
      ⋂ n ∈ ({1936, 4900, 32400} : Finset ℕ), factorDifferenceSet n := by
    simp only [Set.subset_def, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_iInter,
      Finset.mem_insert, Finset.mem_singleton]
    rintro d (rfl | rfl | rfl) n (rfl | rfl | rfl)
    · exact ⟨44, 44, by norm_num, by norm_num⟩
    · exact ⟨70, 70, by norm_num, by norm_num⟩
    · exact ⟨180, 180, by norm_num, by norm_num⟩
    · exact ⟨16, 121, by norm_num, by norm_num⟩
    · exact ⟨35, 140, by norm_num, by norm_num⟩
    · exact ⟨135, 240, by norm_num, by norm_num⟩
    · exact ⟨4, 484, by norm_num, by norm_num⟩
    · exact ⟨10, 490, by norm_num, by norm_num⟩
    · exact ⟨60, 540, by norm_num, by norm_num⟩
  have hfin : (⋂ n ∈ ({1936, 4900, 32400} : Finset ℕ), factorDifferenceSet n).Finite :=
    (factorDifferenceSet_finite (by norm_num)).subset (Set.iInter₂_subset 1936 (by simp))
  have h3 : ({0, 105, 480} : Set ℕ).ncard = 3 :=
    Set.ncard_eq_three.mpr ⟨0, 105, 480, by norm_num, by norm_num, by norm_num, rfl⟩
  exact h3 ▸ Set.ncard_le_ncard hsub hfin
