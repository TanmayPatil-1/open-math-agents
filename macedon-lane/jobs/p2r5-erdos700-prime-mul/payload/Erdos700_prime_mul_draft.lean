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
# Erdős Problem 700 — draft for `Erdos700.erdos_700.variants.prime_mul` (P2R5-64)

*References:*
- [erdosproblems.com/700](https://www.erdosproblems.com/700)
- Erdős, P. and Szekeres, G., _Some number theoretic problems on binomial
  coefficients_, Austral. Math. Soc. Gaz. (1978), 97-99 [ErSz78].

DRAFT — agent-produced formalization of a published result; no discovery
credit is claimed. The statement of `prime_mul` is NOT re-declared
here: it is pinned by `type_of% @Erdos700.erdos_700.variants.prime_mul`
against the imported FC declaration itself
(`FormalConjectures/ErdosProblems/700.lean`, vendored FC snapshot pin
9097e2f90e66d2f6244209cb1c07f7120d17ec53, file md5
6e6a6785d721b0b39b2736fafe69fe54, 288 lines; the `prime_mul` segment
is FC lines 209–286 — docstring 209–213, attribute 214, statement
215–216, proof 217–286). The proof body below is ported verbatim from FC
lines 217–286 (script-spliced, diff-verified byte-identical), preceded
by one pin-adaptation line `intro p q hp hq hpq` introducing the FC
statement's binders (declared before `:= by` in the FC file; the same
adaptation the in-tree `isSidon'` proof makes for P2R5-04).

The in-file dependencies of the proof are the definitions `f` (FC
lines 42–44) and `fSet` (line 53), the proved API lemmas `f_eq`
(line 57, `rfl`), `f_mem` (lines 61–63) and `f_le` (lines 66–67), and
the Lucas-step lemma `prime_dvd_of_not_dvd_choose` (FC lines 140–157:
docstring 140–141, statement 142–143, proof 144–157) — all proved in
the FC file, none placeholder-bodied. They are used from the imported
FC module, exactly as the FC proof does, and are not re-declared here.
The sibling declarations `P` / `Q` (lines 46, 50),
`prime_power_divisor_separation` (lines 101–112) and `prime_pow`
(lines 155–207, sibling target P2R5-61) are not dependencies of
`prime_mul` and are not included. The remaining Mathlib dependencies
are `Choose.choose_modEq_choose_mod_mul_choose_div_nat` (Lucas),
`Nat.Prime.dvd_choose_pow`, `Nat.Coprime.mul_dvd_of_dvd_of_dvd` and
`Nat.exists_prime_and_dvd`.

Proof route (as recorded in the FC file): for distinct primes `p < q`,
the witness `k = q` gives `gcd(pq, C(pq,q)) = p` (Lucas: `p ∣ C(pq,q)`
but `q ∤ C(pq,q)`, so the gcd is a divisor of `pq` that is `p`, not
`q`), hence `f (pq) ≤ p` by `f_le`; conversely any `k` with
`gcd(pq, C(pq,k)) = 1` would be a multiple of both `p` and `q` (Lucas
again), hence of `pq`, of which there are none in `(1, pq/2]`, so every
such gcd has a prime divisor `p` or `q` and `p ≤ f (pq)` by
`Nat.sInf_mem`, and `omega` closes.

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
86, 88, 97, 123, 136), none a dependency of `prime_mul`, so no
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

/-- `f(pq) = p` for distinct primes `p < q` (recorded by Erdős–Szekeres [ErSz78]); in particular
`pq` is always a "hit" (`f(pq) = pq / P(pq) = p`). Proof via Lucas' theorem:
`p ∤ C(pq,k) ⟹ p ∣ k` (and the same for `q`),
so any `k` with `gcd(pq, C(pq,k)) = 1` must be a multiple of `pq`, of which there are none in
`(1, pq/2]`; the witness `k = q` gives `gcd(pq, C(pq,q)) = p`. -/
theorem OMA.solution : type_of% @Erdos700.erdos_700.variants.prime_mul := by
  intro p q hp hq hpq
  have := Fact.mk hp
  have := Fact.mk hq
  have hp2 : 2 ≤ p := hp.two_le
  have hq2 : 2 ≤ q := hq.two_le
  have hpndq : ¬ p ∣ q := fun h => by
    have := (Nat.prime_dvd_prime_iff_eq hp hq).1 h; omega
  have hk1 : 1 < q := by omega
  have hk2 : q ≤ p * q / 2 := by
    have : 2 * q ≤ p * q := by nlinarith
    omega
  have hpC : p ∣ (p * q).choose q := by
    by_contra h
    exact hpndq (prime_dvd_of_not_dvd_choose p (p * q) q hp ⟨q, rfl⟩ h)
  have hqC : ¬ q ∣ (p * q).choose q := by
    have hmod : (p * q).choose q ≡
        ((p * q) % q).choose (q % q) * ((p * q) / q).choose (q / q) [MOD q] :=
      Choose.choose_modEq_choose_mod_mul_choose_div_nat
    rw [Nat.mul_mod_left, Nat.mod_self, Nat.choose_zero_right,
        Nat.mul_div_cancel _ (by omega : 0 < q), Nat.div_self (by omega : 0 < q),
        Nat.choose_one_right, one_mul] at hmod
    intro hdvd
    have h0 : (p * q).choose q ≡ 0 [MOD q] := (Nat.modEq_zero_iff_dvd).2 hdvd
    have hp0 : q ∣ p := (Nat.modEq_zero_iff_dvd).1 (hmod.symm.trans h0)
    have := Nat.le_of_dvd (by omega) hp0
    omega
  have hgcd : Nat.gcd (p * q) ((p * q).choose q) = p := by
    have hpg : p ∣ Nat.gcd (p * q) ((p * q).choose q) := Nat.dvd_gcd ⟨q, rfl⟩ hpC
    obtain ⟨e, he⟩ := hpg
    have hgdvd : Nat.gcd (p * q) ((p * q).choose q) ∣ p * q := Nat.gcd_dvd_left _ _
    rw [he] at hgdvd
    have hedvd : e ∣ q := (Nat.mul_dvd_mul_iff_left (by omega : 0 < p)).1 hgdvd
    rcases (Nat.Prime.eq_one_or_self_of_dvd hq e hedvd) with he1 | heq
    · rw [he, he1, mul_one]
    · exfalso
      have hqg : q ∣ Nat.gcd (p * q) ((p * q).choose q) := by rw [he, heq]; exact ⟨p, by ring⟩
      exact hqC (hqg.trans (Nat.gcd_dvd_right _ _))
  have hle : f (p * q) ≤ p := by have := f_le (p * q) q hk1 hk2; rwa [hgcd] at this
  have hge : p ≤ f (p * q) := by
    have hne : (fSet (p * q)).Nonempty := ⟨_, f_mem (p * q) q hk1 hk2⟩
    obtain ⟨k, hk1', hk2', hkeq⟩ := Nat.sInf_mem hne
    rw [f_eq, hkeq]
    set g := Nat.gcd (p * q) ((p * q).choose k) with hgdef
    have hgpos : 0 < g := Nat.gcd_pos_of_pos_left _ (by positivity)
    have hg1 : g ≠ 1 := by
      intro hg
      have hpnd : ¬ p ∣ (p * q).choose k := fun hd => by
        have : p ∣ g := Nat.dvd_gcd ⟨q, rfl⟩ hd
        rw [hg] at this; exact absurd (Nat.le_of_dvd one_pos this) (by omega)
      have hqnd : ¬ q ∣ (p * q).choose k := fun hd => by
        have : q ∣ g := Nat.dvd_gcd ⟨p, by ring⟩ hd
        rw [hg] at this; exact absurd (Nat.le_of_dvd one_pos this) (by omega)
      have hpk : p ∣ k := prime_dvd_of_not_dvd_choose p (p * q) k hp ⟨q, rfl⟩ hpnd
      have hqk : q ∣ k := prime_dvd_of_not_dvd_choose q (p * q) k hq ⟨p, by ring⟩ hqnd
      have hpqk : p * q ∣ k := Nat.Coprime.mul_dvd_of_dvd_of_dvd
        ((Nat.coprime_primes hp hq).2 (by omega)) hpk hqk
      have hkpos : 0 < k := by omega
      have h1 : p * q ≤ k := Nat.le_of_dvd hkpos hpqk
      have h2 : k ≤ p * q / 2 := hk2'
      omega
    have hgdvd : g ∣ p * q := Nat.gcd_dvd_left _ _
    obtain ⟨P, hP, hPg⟩ := Nat.exists_prime_and_dvd hg1
    have hPpq : P ∣ p * q := hPg.trans hgdvd
    have hPpq2 : P = p ∨ P = q := by
      rcases (hP.dvd_mul.1 hPpq) with h | h
      · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hP hp).1 h)
      · exact Or.inr ((Nat.prime_dvd_prime_iff_eq hP hq).1 h)
    have hPge : p ≤ P := by rcases hPpq2 with rfl | rfl <;> omega
    have hPleg : P ≤ g := Nat.le_of_dvd hgpos hPg
    omega
  omega
