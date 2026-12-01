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

public import FormalConjectures.ErdosProblems.«1193»

/-!
# Erdős Problem 1193 — draft for `erdos_1193.parts.ii` (P2R3-04)

*References:*
 - [erdosproblems.com/1193](https://www.erdosproblems.com/1193)
 - [Er80] Erdős, Paul, *A survey of problems in combinatorial number theory*.
   Ann. Discrete Math. (1980), 89-115.

DRAFT — agent-produced formalization of a published result; no discovery
credit is claimed. The statement of `erdos_1193.parts.ii` is NOT re-declared
here: it is pinned by `type_of% @Erdos1193.erdos_1193.parts.ii` against the
imported FC declaration itself
(`FormalConjectures/ErdosProblems/1193.lean`, vendored FC snapshot pin
9097e2f90e66d2f6244209cb1c07f7120d17ec53, file md5
4dd9b4e0aab657c3c0ff80545a29d422, 103 lines; the `parts.ii` segment is FC
lines 58–79 — docstring 58–68, attribute 69, statement 70–72, proof
73–79). The proof body below is ported verbatim from FC lines 73–79.
The sibling declarations of that file (`erdos_1193.parts.i`,
`erdos_1193.variants.sumRep_univ`,
`erdos_1193.variants.upper_density_pos`) are separate targets and are not
included here; `sumRep_univ` is unproved in the FC file (its proof body
is a placeholder, line 87) and is not a dependency of this proof.

Proof route (as recorded in the FC file): trivial counterexample A = ℕ
(then `sumRep = n + 1`, upper density 1), so no constant `c < 1` bounds
the upper density of `{n | sumRep A n = g n}` for all `A, g`; a short
density computation over `Set.univ`
(`HasDensity.univ_nat_hasDensity_one`, `Filter.Tendsto.limsup_eq`,
`linarith`).

Compile note: this draft imports the FC module, so the queue wrapper
first builds that module (`lake build
'FormalConjectures.ErdosProblems.«1193»'`, plain build — not `--wfail`,
since the module contains the unproved sibling variant). The imported
module's placeholder warning is not part of this draft and does not
affect the axiom audit of `OMA.solution` below.

AI disclosure: this draft was produced by an AI agent (Bucephalus fleet, Muse)
under the program's standing rules. The proof is a port of the complete proof
already present in the FC file, not a new mathematical result.
-/

@[expose] public section

open AdditiveCombinatorics Set

/-- No constant `c < 1` bounds the upper density of
`{n | sumRep A n = g n}` for all `A` and `g`: for `A = ℕ` the upper
density is `1`. (Erdős Problem 1193, part (ii).) -/
theorem OMA.solution : type_of% @Erdos1193.erdos_1193.parts.ii := by
  have hset : {n : ℕ | sumRep Set.univ n = n + 1} = Set.univ := by ext n; simp [sumRep_def]

  rintro ⟨c, hc, h⟩
  have := h Set.univ (fun n => n + 1) (fun _ _ h => by simpa using h) (fun n => Nat.succ_pos n)
  rw [hset, show (Set.univ : Set ℕ).upperDensity = 1 from
    Filter.Tendsto.limsup_eq HasDensity.univ_nat_hasDensity_one] at this
  linarith
