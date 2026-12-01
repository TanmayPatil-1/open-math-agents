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

public import FormalConjectures.ErdosProblems.«399»

/-!
# Erdős Problem 399 — draft for `erdos_399.variants.cambie` (P2R3-14)

*References:*
 - [erdosproblems.com/399](https://www.erdosproblems.com/399)
 - [ErOb37] Erdős, P. and Obláth, R., "Über diophantische Gleichungen der Form
   $n!=x^p+y^p$ und $n!±m!=x^p$." Acta Litt. ac Sci. Reg. Univ. Hung.
   Fr.-Jos., Sect. Sci. Math. (1937), 241-255.
 - [Br32] Breusch, Robert, Zur Verallgemeinerung des Bertrandschen Postulates.
   Math. Z. (1932), 505--526.
 - [Gu04] Guy, Richard K., Unsolved problems in number theory. (2004).

DRAFT — agent-produced formalization of a published result; no discovery
credit is claimed. The statement of `erdos_399.variants.cambie` is NOT
re-declared here: it is pinned by `type_of%
@Erdos399.erdos_399.variants.cambie` against the imported FC declaration
itself (`FormalConjectures/ErdosProblems/399.lean`, vendored FC snapshot
pin 9097e2f90e66d2f6244209cb1c07f7120d17ec53, file md5
3261d009b9d064c3983c18fe52dd53ec, 135 lines; the `cambie` segment is FC
lines 71–121 — docstring 71–74, attribute 75, statement 76–77,
proof 78–121). The proof body below is ported verbatim from FC lines
78–121 (script-spliced, diff-verified byte-identical). The sibling
declarations of that file (`erdos_399`, `erdos_399.variants.erdos_oblath`,
`erdos_399.variants.pollack_shapiro`,
`erdos_399.variants.sum_two_squares`) are separate targets and are not
included here; `erdos_oblath` is already proved in the OMA tree and
CONSUMES this declaration (its proof uses
`Erdos399.erdos_399.variants.cambie` at
`proofs/Erdos399.erdos_399.variants.erdos_oblath.lean:1112`), so proving
it discharges that step.

Proof route (as recorded in the FC file): Cambie's mod-8 observation.
For `n ≤ 3`, `n! ≤ 6` while `xy > 1` forces `x^4 + y^4 ≥ 16`.
For `4 ≤ n`, `8 ∣ n!`, hence `8 ∣ x^4 + y^4`; coprimality
forces one of `x, y` odd, and `z^4 % 8 = z % 2`, so
`(x^4 + y^4) % 8 ∈ {1, 2}` — contradiction. Elementary case
analysis + ring identities; no helpers.

Compile note: this draft imports the FC module, so the queue wrapper
first builds that module (`lake build
'FormalConjectures.ErdosProblems.«399»'`, plain build — not `--wfail`,
since the module contains the unproved sibling variants
`erdos_oblath`, `pollack_shapiro`, `sum_two_squares`, whose placeholder
proofs would fail `--wfail`; a plain build exits 0 with warnings, and
those warnings are not part of this draft). No `399.olean` exists yet in
the vendored tree, so the module build is required, not optional. The
imported module's placeholder warnings do not affect the axiom audit of
`OMA.solution` below.

AI disclosure: this draft was produced by an AI agent (Bucephalus fleet, Muse)
under the program's standing rules. The proof is a port of the complete proof
already present in the FC file, not a new mathematical result.
-/

@[expose] public section

open Nat

/-- Cambie has also observed that considerations modulo $8$ rule out any
solutions to $n!=x^4+y^4$ with $(x,y)=1$ and $xy>1$. (Erdős Problem
399, Cambie variant; cf. Erdős--Obláth [ErOb37].) -/
theorem OMA.solution : type_of% @Erdos399.erdos_399.variants.cambie := by
  intro hxy h1 heq
  rcases Nat.lt_or_ge n 4 with hn | hn
  · -- n ≤ 3: n! ≤ 6, but x*y > 1 forces max x y ≥ 2, so x^4 + y^4 ≥ 16.
    have hfact_le : n ! ≤ 6 := by
      interval_cases n <;> decide
    have hxy2 : 2 ≤ x ∨ 2 ≤ y := by
      by_contra hc
      simp only [not_or, not_le] at hc
      obtain ⟨hx, hy⟩ := hc
      interval_cases x <;> interval_cases y <;> omega
    have hbig : 16 ≤ x ^ 4 + y ^ 4 := by
      rcases hxy2 with hx | hy
      · have h16 : (2 : ℕ) ^ 4 ≤ x ^ 4 := Nat.pow_le_pow_left hx 4
        omega
      · have h16 : (2 : ℕ) ^ 4 ≤ y ^ 4 := Nat.pow_le_pow_left hy 4
        omega
    omega
  · -- 4 ≤ n: 8 ∣ n!, but coprimality ⇒ not both even ⇒ (x^4 + y^4) % 8 ∈ {1,2}.
    have h4le : (4 : ℕ) ! ∣ n ! := Nat.factorial_dvd_factorial hn
    have h8 : (8 : ℕ) ∣ n ! := dvd_trans (by decide) h4le
    have h8' : (8 : ℕ) ∣ (x ^ 4 + y ^ 4) := by rw [← heq]; exact h8
    have hnotboth2 : x % 2 = 1 ∨ y % 2 = 1 := by
      by_contra hc
      simp only [not_or] at hc
      obtain ⟨hx0, hy0⟩ := hc
      have hx0' : x % 2 = 0 := by omega
      have hy0' : y % 2 = 0 := by omega
      have hx2 : (2 : ℕ) ∣ x := Nat.dvd_of_mod_eq_zero hx0'
      have hy2 : (2 : ℕ) ∣ y := Nat.dvd_of_mod_eq_zero hy0'
      have hg : (2 : ℕ) ∣ Nat.gcd x y := Nat.dvd_gcd hx2 hy2
      rw [(hxy : Nat.gcd x y = 1)] at hg
      norm_num at hg
    have parity4 : ∀ z : ℕ, z ^ 4 % 8 = z % 2 := by
      intro z
      rcases Nat.even_or_odd z with ⟨k, hk⟩ | ⟨k, hk⟩
      · subst hk
        have heqz : (k + k) ^ 4 = 8 * (2 * k ^ 4) := by ring
        rw [heqz]; omega
      · subst hk
        have heqz : (2 * k + 1) ^ 4 = 8 * (2 * k ^ 4 + 4 * k ^ 3 + 3 * k ^ 2 + k) + 1 := by ring
        rw [heqz]; omega
    have hx4 := parity4 x
    have hy4 := parity4 y
    omega
