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

public import FormalConjectures.ErdosProblems.«1062»

/-!
# Erdős Problem 1062 — draft for `erdos_1062.variants.lower_bound` (P2R3-15)

*References:*
 - [erdosproblems.com/1062](https://www.erdosproblems.com/1062)
 - Lebensold bounds as recorded in the FC file (sibling declaration
   `erdos_1062.variants.lebensold_bounds`).

DRAFT — agent-produced formalization of a published result; no discovery
credit is claimed. The statement of `erdos_1062.variants.lower_bound` is NOT re-declared
here: it is pinned by `type_of% @Erdos1062.erdos_1062.variants.lower_bound` against the
imported FC declaration itself
(`FormalConjectures/ErdosProblems/1062.lean`, vendored FC snapshot pin
9097e2f90e66d2f6244209cb1c07f7120d17ec53, file md5
880aea4ba7d54af2a50b6681ed4d3fec, 86 lines; the `lower_bound` segment is FC
lines 53–77 — docstring 53, attribute 54, statement 55, proof
56–77). The proof body below is ported verbatim from FC lines 56–77.
The sibling declarations of that file (`erdos_1062.parts.ii`,
`erdos_1062.variants.lebensold_bounds`) are separate targets and are not
included here; both are unproved in the FC file (placeholder proof bodies,
lines 51 and 84 — the file's only placeholder tokens, both outside this
declaration) and are not dependencies of this proof.

Proof route (as recorded in the FC file): the interval `[⌊n/3⌋, n]` is
fork-free, and therefore `f n` is at least `⌈2n / 3⌉`. Explicit interval
construction A = [b+1, n] with b = n/3, fork-free by a short parity/omega
argument; elementary finite-set reasoning.

Compile note: this draft imports the FC module, so the queue wrapper
first builds that module (`lake build
'FormalConjectures.ErdosProblems.«1062»'`, plain build — not `--wfail`,
since the module contains the two unproved sibling declarations). The
imported module's placeholder warnings are not part of this draft and do
not affect the axiom audit of `OMA.solution` below.

AI disclosure: this draft was produced by an AI agent (Bucephalus fleet, Muse)
under the program's standing rules. The proof is a port of the complete proof
already present in the FC file, not a new mathematical result.
-/

@[expose] public section

open Erdos1062

/-- The interval `[⌊n/3⌋, n]` is fork-free, and therefore `f n` is at least
`⌈2n / 3⌉`. (Erdős Problem 1062, lower bound.) -/
theorem OMA.solution : type_of% @Erdos1062.erdos_1062.variants.lower_bound := by
  classical
  set b : ℕ := n / 3 with hb
  let A : Finset ℕ := .Icc (b + 1) n
  calc
    ⌈(2 * n / 3 : ℝ)⌉₊
      ≤ n - b := by
      grw [Nat.ceil_le, Nat.cast_sub (by omega), le_sub_iff_add_le, hb, Nat.cast_div_le]
      -- FIXME: `ring` should have some basic inequality support.
      apply le_of_eq
      ring
    _ ≤ f n := Nat.le_findGreatest (by omega)
      ⟨A, by simp only [Finset.coe_Icc, A]; gcongr; omega, ?_, by
        simp [A, -Finset.coe_Icc]⟩
  simp only [ForkFree, Finset.coe_Icc, Set.mem_Icc, Set.mem_sdiff, Set.mem_singleton_iff, and_assoc,
    and_imp, A]
  rintro a ha -
  refine Set.subsingleton_of_forall_eq (a * 2) ?_
  simp only [Set.mem_ofPred_eq, and_imp]
  rintro _ _ hk _ ⟨k, rfl⟩
  match k with
  | 0 | 1 | 2 => simp_all
  | k + 3 => grw [← le_add_self] at hk; omega
