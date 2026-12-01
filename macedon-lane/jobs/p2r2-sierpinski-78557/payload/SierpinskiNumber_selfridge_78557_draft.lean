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
# Sierpiński number 78557 — draft for `SierpinskiNumber.selfridge_78557` (P2R2-03)

*References:*
- [Wikipedia, Sierpiński number](https://en.wikipedia.org/wiki/Sierpi%C5%84ski_number)
- [Si60] Sierpiński, W., Elementary Theory of Numbers. Państwowe Wydawnictwo Naukowe,
  Warsaw (1960).

DRAFT — agent-produced port of a published proof (Selfridge 1962); no discovery
credit is claimed. The declaration `SierpinskiNumber.selfridge_78557` below —
docstring, attribute, statement, and proof body — is byte-identical to
`FormalConjectures/Wikipedia/SierpinskiNumber.lean` (vendored FC snapshot, file
md5 c6b6a0b0f3c9c976515ebccbdf531dc4). The proof is Selfridge's covering-set
argument: every number of the form `78557 * 2 ^ n + 1` has a factor in the
covering set `{3, 5, 7, 13, 19, 37, 73}`; the period-36 covering check is a
finite `decide`, lifted to all `n` by `Nat.ModEq`. The three sibling
declarations of that file (`selfridge_conjecture`, `prime_sierpinski_problem`,
`extended_sierpinski_problem`) are open problems and are not included here.

AI disclosure: this draft was produced by an AI agent (Bucephalus fleet, Muse)
under the program's standing rules. It ports a complete proof that already
exists in the Formal Conjectures file; the staffing job is a verified port to
the open-math-agents tree, not a de novo formalization.

Value: two in-tree OMA reduction trees already consume this exact declaration
as a hypothesis — `reductions/SierpinskiNumber.extended_sierpinski_problem.R1/R2.lean`
and `reductions/SierpinskiNumber.selfridge_conjecture.R1.lean` — so proving it
discharges steps in both. Those files are consumers, not occupancy: no proof,
statement, or reduction file in the local OMA clone (HEAD
80a35e8e350ac442046231a08b9cf836a650d347) targets this declaration (fresh
re-screen 2026-11-29 ~23:52 ET, full id `SierpinskiNumber.selfridge_78557`).
-/

namespace SierpinskiNumber

/--
Selfridge proved in 1962 that 78557 is a Sierpiński number by showing that all numbers of the
form $78557 \cdot 2^n + 1$ have a factor in the covering set $\{3, 5, 7, 13, 19, 37, 73\}$.
-/
@[category research solved, AMS 11]
theorem selfridge_78557 : Nat.IsSierpinskiNumber 78557 := by
  refine ⟨by decide, fun n => ⟨?_, ?_⟩⟩
  · have h : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by norm_num)
    nlinarith [h]
  · have hcov : ∃ p ∈ ([3,5,7,13,19,37,73] : List ℕ), p ∣ (78557 * 2 ^ n + 1) := by
      have base : ∀ r, r < 36 → ∃ p ∈ ([3,5,7,13,19,37,73] : List ℕ),
          p ∣ (78557 * 2 ^ r + 1) := by decide
      obtain ⟨p, hpmem, hpdvd⟩ := base (n % 36) (Nat.mod_lt _ (by norm_num))
      refine ⟨p, hpmem, ?_⟩
      have hp36 : (2 : ℕ) ^ 36 ≡ 1 [MOD p] := by fin_cases hpmem <;> decide
      have e2 : (2 : ℕ) ^ n ≡ 2 ^ (n % 36) [MOD p] := by
        conv_lhs => rw [← Nat.div_add_mod n 36, pow_add, pow_mul]
        calc ((2 : ℕ) ^ 36) ^ (n / 36) * 2 ^ (n % 36)
            ≡ 1 ^ (n / 36) * 2 ^ (n % 36) [MOD p] := Nat.ModEq.mul_right _ (hp36.pow _)
          _ = 2 ^ (n % 36) := by rw [one_pow, one_mul]
      have e3 : 78557 * 2 ^ n + 1 ≡ 78557 * 2 ^ (n % 36) + 1 [MOD p] :=
        (e2.mul_left 78557).add_right 1
      exact (Nat.modEq_zero_iff_dvd).mp
        (e3.trans ((Nat.modEq_zero_iff_dvd).mpr hpdvd))
    intro hprime
    obtain ⟨p, hpmem, hpdvd⟩ := hcov
    rcases hprime.eq_one_or_self_of_dvd p hpdvd with h | h <;> fin_cases hpmem <;> omega

end SierpinskiNumber
