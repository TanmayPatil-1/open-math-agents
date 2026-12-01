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
# Erdős Problem 1193 — draft for `erdos_1193.variants.upper_density_pos` (P2R5-24)

*References:*
 - [erdosproblems.com/1193](https://www.erdosproblems.com/1193)
 - [Er80] Erdős, Paul, *A survey of problems in combinatorial number theory*.
   Ann. Discrete Math. (1980), 89-115.

DRAFT — agent-produced formalization of a published result; no discovery
credit is claimed. The statement of `erdos_1193.variants.upper_density_pos`
is NOT re-declared here: it is pinned by
`type_of% @Erdos1193.erdos_1193.variants.upper_density_pos` against the
imported FC declaration itself
(`FormalConjectures/ErdosProblems/1193.lean`, vendored FC snapshot pin
9097e2f90e66d2f6244209cb1c07f7120d17ec53, file md5
4dd9b4e0aab657c3c0ff80545a29d422, 103 lines; the `upper_density_pos`
segment is FC lines 89–101 — docstring 89–91, attribute 92, statement
93–95, proof 96–101). The proof body below is ported verbatim from FC
lines 96–101 (script-spliced, diff-verified byte-identical). The sibling
declarations of that file (`erdos_1193.parts.i`, `erdos_1193.parts.ii`,
`erdos_1193.variants.sumRep_univ`) are separate targets and are not
included here; `sumRep_univ` is unproved in the FC file (its proof body
is a placeholder, line 87) and is NOT a dependency of this proof — the
proof works directly with `sumRep_def`, `Filter.Tendsto.limsup_eq` and
`HasDensity.univ_nat_hasDensity_one`, exactly as in FC (closure: 1 node,
depth 0, per the round-5 scan record).

Proof route (as recorded in the FC file): witness A = ℕ (i.e.
`Set.univ`) and g(n) = n + 1; then `sumRep A n = n + 1` for all n, so
`{n | sumRep A n = g n} = Set.univ`, whose upper density is 1 > 0
(`HasDensity.univ_nat_hasDensity_one`, `Filter.Tendsto.limsup_eq`).
Erdős writes the upper density can be positive, but he believes it is
bounded away from 1.

Helper audit (comment-stripped): the target segment (FC lines 89–101)
and its proof body (96–101) contain 0 `sorry` / `admit` /
`native_decide` / `decide` tokens and no `+native`; the whole FC file
contains no `native_decide` / `decide` / `+native` either (its single
placeholder token is the sibling `sumRep_univ` at line 87, not a
dependency). No AUDIT-FLAG: `#print axioms OMA.solution` is expected to
list only `propext` / `Classical.choice` / `Quot.sound`.

Compile note: this draft imports the FC module, so the queue wrapper
first builds that module (`lake build
'FormalConjectures.ErdosProblems.«1193»'`, plain build — not `--wfail`,
since the module contains the unproved sibling variant
`erdos_1193.variants.sumRep_univ`). The imported module's placeholder
warning is not part of this draft and does not affect the axiom audit
of `OMA.solution` below.

AI disclosure: this draft was produced by an AI agent (Bucephalus fleet, Muse)
under the program's standing rules. The proof is a port of the complete proof
already present in the FC file, not a new mathematical result.
-/

@[expose] public section

open AdditiveCombinatorics Set

/-- Erdős writes the upper density can be positive, but he believes it is
bounded away from $1$: indeed for `A = ℕ` and `g(n) = n + 1` the set
`{n | sumRep A n = g n}` is all of `ℕ`, of upper density `1 > 0`.
(Erdős Problem 1193, `upper_density_pos` variant.) -/
theorem OMA.solution : type_of% @Erdos1193.erdos_1193.variants.upper_density_pos := by
  have hset : {n : ℕ | sumRep Set.univ n = n + 1} = Set.univ := by ext n; simp [sumRep_def]

  refine ⟨Set.univ, fun n => n + 1, fun _ _ h => by simpa using h, fun n => Nat.succ_pos n, ?_⟩
  rw [hset, show (Set.univ : Set ℕ).upperDensity = 1 from
    Filter.Tendsto.limsup_eq HasDensity.univ_nat_hasDensity_one]
  norm_num
