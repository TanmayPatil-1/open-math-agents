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
import FormalConjectures.ErdosProblems.«387»
import Mathlib

/-!
# Erdős Problem 387 — draft for `erdos_387.variants.easy` (P2R3-06)

*References:*
 - [erdosproblems.com/387](https://www.erdosproblems.com/387)
 - [Gu04] Guy, Richard K., *Unsolved problems in number theory* (2004).
 - [BNPZ26] Bui, H., Naprienko, S., Pratt, K., and Zaharescu, A.,
   *Binomial coefficients with divisors avoiding an interval*.
   arXiv:2605.21221 (2026).
   (References as recorded in the FC file.)

DRAFT — agent-produced formalization of a published result; no discovery
credit is claimed. The statement below is NOT re-declared: the closing
theorem pins `type_of% @Erdos387.erdos_387.variants.easy` against the
imported FC declaration itself, so statement fidelity holds by
construction. The FC file `FormalConjectures/ErdosProblems/387.lean`
(vendored FC snapshot, pin 9097e2f90e66d2f6244209cb1c07f7120d17ec53, file
md5 d3741040bd39f0e046ae2e3354d76a9c, 92 lines) already contains a complete
proof of this declaration (declaration span lines 66–78, span sha256
8c69df4df52b9cfbb249b1fd2c0cb5400aab8618faee3f03c21d3fba80199441;
statement signature lines 68–69, sha256
e6b5520424feb3f264f92e25cc9b31afc85d8522e456c4f53f2ebf0d90df2827);
the proof body below is that proof, verbatim, after introducing the
declaration's binders.

The statement (FC lines 68–69): for 1 ≤ n and k ≤ n, there is a divisor
d of `n.choose k` with `(d : ℝ) ∈ Set.Icc (n / k : ℝ) n` — i.e. a divisor
in the closed interval [n/k, n], as the FC docstring states (note: the
closed interval, not the half-open (n/k, n] of the problem's main
question).

Proof route (as recorded in the FC file): explicit witness
`d = gcd (n.choose k) n`. The lower bound clears the division
(`div_le_iff₀`), rewrites with `Nat.gcd_mul_right`, and shows `n`
divides both factors — the first via `(n - 1).choose (k - 1)`, using
`Nat.add_one_mul_choose_eq`; the upper bound is `gcd ≤ n`
(`Nat.le_of_dvd` + `gcd_dvd_right`). Sibling declarations in the same FC
file (the main `erdos_387`, `erdos_387.variants.schinzel`,
`erdos_387.variants.guy`, and the standalone finite-check `example`) are
separate targets and are not included here; none is a dependency of this
proof.

AI disclosure: this draft was produced by an AI agent (Bucephalus fleet,
Muse) under the program's standing rules. The proof is a port of the
complete proof already present in the FC file, not a new mathematical
result.
-/

theorem OMA.solution : type_of% @Erdos387.erdos_387.variants.easy := by
  intro n k hn hk
  by_cases k = 0 <;> simp_all
  refine ⟨(n.choose k).gcd n, ⟨?_, ?_⟩, gcd_dvd_left _ _⟩
  · rw [div_le_iff₀ (by positivity)]
    norm_cast
    rw [← Nat.gcd_mul_right]
    refine Nat.le_of_dvd ?_ (Nat.dvd_gcd ⟨(n - 1).choose (k - 1), ?_⟩ (dvd_mul_right _ _))
    · exact Nat.gcd_pos_of_pos_right _ (by positivity)
    · cases n <;> cases k <;> simp_all [Nat.add_one_mul_choose_eq]
  · exact Nat.le_of_dvd (by linarith) (gcd_dvd_right _ _)
