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

public import FormalConjecturesUtil

/-!
# Erdős Problem 1193 — draft for `erdos_1193.parts.i` (P2R3-03)

*References:*
 - [erdosproblems.com/1193](https://www.erdosproblems.com/1193)
 - [Er80] Erdős, Paul, *A survey of problems in combinatorial number theory*.
   Ann. Discrete Math. (1980), 89-115.

DRAFT — agent-produced formalization of a published result; no discovery
credit is claimed. The statement of `erdos_1193.parts.i` below is byte-identical to
`FormalConjectures/ErdosProblems/1193.lean` (vendored FC snapshot, pin
9097e2f90e66d2f6244209cb1c07f7120d17ec53, file md5
4dd9b4e0aab657c3c0ff80545a29d422). The sibling declarations of that file
(`erdos_1193.parts.ii`, `erdos_1193.variants.sumRep_univ`,
`erdos_1193.variants.upper_density_pos`) are separate targets and are not
included here; `sumRep_univ` is unproved in the FC file (its proof body
is a placeholder, line 87) and is not a dependency of this proof.

Proof route (as recorded in the FC file): trivial counterexample A = ℕ
(then `sumRep = n + 1`, lower density 1), so the claimed universal
statement fails; a short density computation over `Set.univ`
(`HasDensity.univ_nat_hasDensity_one`, `Filter.Tendsto.liminf_eq`).
The FC file's own Lean proof is ported verbatim below.

AI disclosure: this draft was produced by an AI agent (Bucephalus fleet, Muse)
under the program's standing rules. The proof is a port of the complete proof
already present in the FC file, not a new mathematical result.
-/

@[expose] public section

open AdditiveCombinatorics Set

namespace Erdos1193

/--
Let $A\subset \mathbb{N}$ and let $g(n)$ be a non-decreasing function of $n$ which is always $>0$.

Is the lower density of
$$\{ n : 1_A\ast 1_A(n)=g(n)\}$$
always $0$?

The answer is trivially no to both questions: indeed if $A=\mathbb{N}$ (assuming $0\in\mathbb{N}$)
then $1_A\ast 1_A(n)=n+1$ for all $n$. Presumably Erdős had some additional restrictions on either
$g$ or $A$ in mind, but these are not recorded in [Er80].
-/
@[category research solved, question, AMS 5 11]
theorem erdos_1193.parts.i :
    ¬ ∀ (A : Set ℕ) (g : ℕ → ℕ), Monotone g → (∀ n, 0 < g n) →
      {n : ℕ | sumRep A n = g n}.lowerDensity = 0 := by
  have hset : {n : ℕ | sumRep Set.univ n = n + 1} = Set.univ := by ext n; simp [sumRep_def]

  intro h
  have := h Set.univ (fun n => n + 1) (fun _ _ h => by simpa using h) (fun n => Nat.succ_pos n)
  rw [hset, show (Set.univ : Set ℕ).lowerDensity = 1 from
    Filter.Tendsto.liminf_eq HasDensity.univ_nat_hasDensity_one] at this
  norm_num at this

end Erdos1193
