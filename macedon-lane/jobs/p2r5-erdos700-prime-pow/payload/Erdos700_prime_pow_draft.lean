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

public import FormalConjectures.ErdosProblems.«700»

/-!
# Erdős Problem 700 — draft for `Erdos700.erdos_700.variants.prime_pow` (P2R5-61)

*References:*
- [erdosproblems.com/700](https://www.erdosproblems.com/700)
- Erdős, P. and Szekeres, G., _Some number theoretic problems on binomial
  coefficients_, Austral. Math. Soc. Gaz. (1978), 97-99 [ErSz78].

DRAFT — agent-produced formalization of a published result; no discovery
credit is claimed. The statement of `prime_pow` is NOT re-declared
here: it is pinned by `type_of% @Erdos700.erdos_700.variants.prime_pow`
against the imported FC declaration itself
(`FormalConjectures/ErdosProblems/700.lean`, vendored FC snapshot pin
9097e2f90e66d2f6244209cb1c07f7120d17ec53, file md5
6e6a6785d721b0b39b2736fafe69fe54, 288 lines; the `prime_pow` segment
is FC lines 155–207 — docstring 155–157, attribute 158, statement
159, proof 160–207). The proof body below is ported verbatim from FC
lines 160–207 (script-spliced, diff-verified byte-identical), preceded
by one pin-adaptation line `intro p a hp ha` introducing the FC
statement's binders (declared before `:= by` in the FC file; the same
adaptation the in-tree `isSidon'` proof makes for P2R5-04).

The in-file dependencies of the proof are the definitions `f` (FC
lines 42–44), `fSet` (line 53) and the proved API lemmas `f_eq`
(line 57, `rfl`), `f_mem` (lines 61–63) and `f_le` (lines 66–67) —
all proved in the FC file, none placeholder-bodied. They are used
from the imported FC module, exactly as the FC proof does, and are
not re-declared here. The sibling declarations `P` / `Q` (lines 46,
50), `prime_dvd_of_not_dvd_choose` (lines 142–153, used only by the
sibling `prime_mul`) and `prime_power_divisor_separation` (lines
101–112) are not dependencies of `prime_pow` and are not included.
The remaining Mathlib dependencies are `Nat.factorization_choose_prime_pow`,
`Nat.dvd_prime_pow`, `Nat.pow_dvd_pow_iff_le_right` and
`Nat.Prime.dvd_choose_pow`.

Proof route (as recorded in the FC file): for prime `p` and `a ≥ 2`,
take the witness `k = p ^ (a - 1)`; `Nat.factorization_choose_prime_pow`
gives `(C(p^a, k)).factorization p = 1`, so `gcd(p^a, C(p^a, k)) = p`
and `f (p^a) ≤ p` by `f_le`; conversely every `gcd(p^a, C(p^a, j))`
with `1 < j ≤ p^a / 2` is divisible by `p` (Lucas / `dvd_choose_pow`),
so `p ≤ f (p^a)` by `Nat.sInf_mem`, and `omega` closes.

Native-code check (recorded explicitly; contrast the P2R4-02
AUDIT-FLAG — no flag applies here): zero `native` occurrences in the
whole FC file and in the target segment — no `native_decide`, no
`decide +native`. The target segment itself contains no `decide` at
all (the file's 7 `decide` uses sit entirely in the sibling
`prime_power_divisor_separation` (FC lines 103–111, incl. two plain
`decide +kernel` uses), not a dependency), so no `Lean.ofReduceBool` is expected in the
axiom closure of `OMA.solution`. The target segment is placeholder-free
(0 `sorry` / `admit` tokens, comment-stripped check); the whole FC
file carries 6 `sorry` tokens, all in sibling declarations (lines 69,
86, 88, 97, 123, 136), none a dependency of `prime_pow`, so no
`sorryAx` is expected either.

Compile note: this draft imports the FC module, so the queue wrapper
first builds that module (`lake build
'FormalConjectures.ErdosProblems.«700»'`, plain build — not `--wfail`,
because of the 6 unproved sibling declarations, whose warnings would
fail `--wfail`; a plain build is expected to exit 0 with warnings
that are not part of this draft). No `700.olean` exists yet in the
vendored tree, so the module build is required, not optional.

AI disclosure: this draft was produced by an AI agent (Bucephalus fleet, Muse)
under the program's standing rules. The proof is a port of the complete proof
already present in the FC file, not a new mathematical result.
-/

@[expose] public section

open Erdos700

/-- `f(p^a) = p` for a prime `p` and `a ≥ 2` (recorded by Erdős–Szekeres [ErSz78]). In particular,
since `(p^a) / P(p^a) = p^{a-1}`, the prime power `p^a` is a "hit" (`f(n) = n / P(n)`) if and only
if `a = 2`. -/
theorem OMA.solution : type_of% @Erdos700.erdos_700.variants.prime_pow := by
  intro p a hp ha
  have hp2 : 2 ≤ p := hp.two_le
  set k := p ^ (a - 1) with hk
  have hk0 : k ≠ 0 := (pow_pos hp.pos _).ne'
  have hkn : k ≤ p ^ a := Nat.pow_le_pow_right hp.pos (by omega)
  have hk1 : 1 < k := by
    calc 1 < p := hp.one_lt
      _ ≤ k := Nat.le_self_pow (by omega) p
  have hk2 : k ≤ p ^ a / 2 := by
    have hpa : p ^ a = p * k := by rw [hk, ← pow_succ']; congr 1; omega
    have : 2 * k ≤ p ^ a := by rw [hpa]; exact Nat.mul_le_mul_right _ hp2
    omega
  have hknne : k ≠ p ^ a := by
    rw [hk]; intro h; exact absurd (Nat.pow_right_injective hp2 h) (by omega)
  have hcpos : 0 < (p ^ a).choose k := Nat.choose_pos hkn
  have hkfact : k.factorization p = a - 1 := by
    rw [hk, Nat.factorization_pow, Nat.Prime.factorization hp]; simp
  have hvp : ((p ^ a).choose k).factorization p = 1 := by
    rw [Nat.factorization_choose_prime_pow hp hkn hk0, hkfact]; omega
  have hgcd : Nat.gcd (p ^ a) ((p ^ a).choose k) = p := by
    obtain ⟨j, hja, hjeq⟩ := (Nat.dvd_prime_pow hp).1 (Nat.gcd_dvd_left (p ^ a) ((p ^ a).choose k))
    have hpC : p ∣ (p ^ a).choose k := hp.dvd_choose_pow hk0 hknne
    have hpg : p ∣ p ^ j := by
      rw [← hjeq]; exact Nat.dvd_gcd (dvd_pow_self p (by omega)) hpC
    have hp2C : ¬ (p ^ 2 ∣ (p ^ a).choose k) := by
      rw [hp.pow_dvd_iff_le_factorization hcpos.ne', hvp]; omega
    have hp2g : ¬ (p ^ 2 ∣ p ^ j) := by
      rw [← hjeq]; exact fun h => hp2C (h.trans (Nat.gcd_dvd_right _ _))
    have hj1 : 1 ≤ j := by
      rcases Nat.eq_zero_or_pos j with rfl | hj0
      · rw [pow_zero, Nat.dvd_one] at hpg; omega
      · exact hj0
    have hj2 : j ≤ 1 := by
      by_contra! h
      exact hp2g ((Nat.pow_dvd_pow_iff_le_right hp.one_lt).2 h)
    rw [hjeq, show j = 1 from by omega, pow_one]
  have hle : f (p ^ a) ≤ p := by
    have hh := f_le (p ^ a) k hk1 hk2; rwa [hgcd] at hh
  have hge : p ≤ f (p ^ a) := by
    have hne : (fSet (p ^ a)).Nonempty := ⟨_, f_mem (p ^ a) k hk1 hk2⟩
    obtain ⟨j, hj1, hj2, hjeq⟩ := Nat.sInf_mem hne
    have hjne : j ≠ p ^ a := by rintro rfl; omega
    have hpdvd : p ∣ Nat.gcd (p ^ a) ((p ^ a).choose j) :=
      Nat.dvd_gcd (dvd_pow_self p (by omega)) (hp.dvd_choose_pow (by omega) hjne)
    calc p ≤ Nat.gcd (p ^ a) ((p ^ a).choose j) :=
            Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ (pow_pos hp.pos a)) hpdvd
      _ = sInf (fSet (p ^ a)) := hjeq.symm
      _ = f (p ^ a) := (f_eq _).symm
  omega
