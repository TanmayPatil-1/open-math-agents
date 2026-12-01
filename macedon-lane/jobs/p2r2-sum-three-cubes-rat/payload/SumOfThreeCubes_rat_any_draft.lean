/-
Copyright 2025 The Formal Conjectures Authors.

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
# Sum of three cubes — draft for `isSumOfThreeCubesRat_any` (P2R2-08)

*References:*
 - [Wikipedia](https://en.wikipedia.org/wiki/Sums_of_three_cubes)
 - [Ri1930] Richmond, H. W. "On Rational Solutions of $x^3 + y^3 + z^3 = R$."
   Proceedings of the Edinburgh Mathematical Society 2.2 (1930): 92-100.
 - [MSE] Kieren MacMillan, Proving that any rational number can be represented
   as the sum of the cubes of three rational numbers,
   https://math.stackexchange.com/q/4480969

DRAFT — agent-produced formalization of a published proof (Ryley 1825, via
Richmond 1930); no discovery credit is claimed. The statements of
`IsSumOfThreeCubes` and `isSumOfThreeCubesRat_any` below are byte-identical to
`FormalConjectures/Wikipedia/SumOfThreeCubes.lean` (vendored FC snapshot, file
md5 782332412e2fe28251e6e724207021de). The sibling declarations of that file
(`isSumOfThreeCubes_2`, `isSumOfThreeCubes_33`, `isSumOfThreeCubes_42`,
`mod_9_of_isSumOfThreeCubes`, `isSumOfThreeCubes_iff_mod_9`) are separate
targets and are not included here.

Proof route (Ryley parametrization, as recorded in the FC file): for `r ≠ 0`,
the explicit rational triple
  x = (r^6 + 45 r^4 - 81 r^2 + 27) / (6 r (r^2 + 3)^2),
  y = (3 - r^2) (6 r) / (r^2 + 3)^2,
  z = (r^2 + 6 r + 3)(-r^2 + 6 r - 3) / (6 r (r^2 + 3))
satisfies `r = x^3 + y^3 + z^3`, checked by `field_simp` + `ring` — a pure
algebraic identity. The `r = 0` case is the zero triple.

AI disclosure: this draft was produced by an AI agent (Bucephalus fleet, Muse)
under the program's standing rules. The proof is a port of the complete proof
already present in the FC file, not a new mathematical result.
-/

@[expose] public section

namespace SumOfThreeCubes

variable {R : Type*} [Ring R]

/-- The predicate that `n : R` is a sum of three cubes. -/
def IsSumOfThreeCubes (n : R) : Prop :=
  ∃ x y z : R, n = x^3 + y^3 + z^3

/--
Any rational number is a sum of three rational cubes.

First proved by Ryley in 1825, which can be found in [Ri1930].
The below parametrization is brought from the MSE answer [MSE].

[Ri1930] Richmond, H. W. "On Rational Solutions of $x^3 + y^3 + z^3 = R$." Proceedings of the Edinburgh Mathematical Society 2.2 (1930): 92-100.
[MSE] Kieren MacMillan, Proving that any rational number can be represented as the sum of the cubes of three rational numbers, https://math.stackexchange.com/q/4480969
-/
@[category research solved, AMS 11]
theorem isSumOfThreeCubesRat_any (r : ℚ) : IsSumOfThreeCubes r := by
  by_cases h : r = 0
  · exact ⟨0, 0, 0, by norm_num; exact h⟩
  · let x := (r ^ 6 + 45 * r ^ 4 - 81 * r ^ 2 + 27) / (6 * r * (r ^ 2 + 3) ^ 2)
    let y := (3 - r ^ 2) * (6 * r) / (r ^ 2 + 3) ^ 2
    let z := (r ^ 2 + 6 * r + 3) * (- r ^ 2 + 6 * r - 3) / (6 * r * (r ^ 2 + 3))
    use x, y, z
    simp only [x, y, z]
    field_simp
    ring

end SumOfThreeCubes
