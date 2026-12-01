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
# Erdős Problem 273 — draft for `erdos_273.variants.three` (P2-FORM-273)

*Reference:* [erdosproblems.com/273](https://www.erdosproblems.com/273)

DRAFT — agent-produced formalization (Bucephalus / Macedon fleet, Muse);
no discovery credit is claimed. The statement of `erdos_273.variants.three`
below is byte-identical to `FormalConjectures/ErdosProblems/273.lean`
(vendored FC snapshot, file md5 c2f6fc72630c2703f5227a1c77b67d9e).
Attribution: FC-declared variant, no journal citation in FC (the FC file
carries "TODO: find reference for this"); the fleet's contribution is the
explicit construction below plus its verification.

The explicit strict covering system over ℕ (residue mod modulus), found by
bounded exact search (see this work dir's SEARCH_BOUNDS_*.md) and verified
independently over the full period (lcm of the moduli is 2520):

  1 mod 2, 0 mod 4, 4 mod 6, 8 mod 10, 6 mod 12, 14 mod 18, 20 mod 30,
  26 mod 36, 26 mod 40, 14 mod 60, 38 mod 72, 2 mod 180, 116 mod 210,
  246 mod 280

Every modulus is `p - 1` for a prime `p ≥ 3`:
  2=3-1, 4=5-1, 6=7-1, 10=11-1, 12=13-1, 18=19-1, 30=31-1, 36=37-1,
  40=41-1, 60=61-1, 72=73-1, 180=181-1, 210=211-1, 280=281-1,
and the moduli are pairwise distinct (strictness).
-/

@[expose] public section

namespace Erdos273

/-- Residues of the exhibited system, indexed by `Fin 14`. -/
private def resVec : Fin 14 → ℕ :=
  ![1, 0, 4, 8, 6, 14, 20, 26, 26, 14, 38, 2, 116, 246]

/-- Moduli of the exhibited system, indexed by `Fin 14`. -/
private def modVec : Fin 14 → ℕ :=
  ![2, 4, 6, 10, 12, 18, 30, 36, 40, 60, 72, 180, 210, 280]

/-- The prime `p` with `modVec i = p - 1` for each index. -/
private def primeVec : Fin 14 → ℕ :=
  ![3, 5, 7, 11, 13, 19, 31, 37, 41, 61, 73, 181, 211, 281]

private theorem modVec_pos : ∀ i, 0 < modVec i := by decide

private theorem modVec_two_le : ∀ i, 2 ≤ modVec i := by decide

private theorem primeVec_prime : ∀ i, (primeVec i).Prime ∧ 3 ≤ primeVec i := by decide

private theorem modVec_eq : ∀ i, modVec i = primeVec i - 1 := by decide

private theorem modVec_inj : ∀ i j, modVec i = modVec j → i = j := by decide

/-- The finite covering check over one period (lcm of the moduli is 2520). -/
private theorem cover_2520 : ∀ x : ℕ, x < 2520 →
    x % 2 = 1 ∨ x % 4 = 0 ∨ x % 6 = 4 ∨ x % 10 = 8 ∨ x % 12 = 6 ∨
    x % 18 = 14 ∨ x % 30 = 20 ∨ x % 36 = 26 ∨ x % 40 = 26 ∨ x % 60 = 14 ∨
    x % 72 = 38 ∨ x % 180 = 2 ∨ x % 210 = 116 ∨ x % 280 = 246 := by
  decide

/-- If `n % m = r` then `n` lies in the coset `r + (m)` of `ℕ`. -/
private theorem mem_cover_of_mod {n r m : ℕ} (h : n % m = r) :
    n ∈ ({r} : Set ℕ) + ↑(Ideal.span {m}) := by
  refine Set.mem_add.mpr ⟨r, Set.mem_singleton r, m * (n / m), ?_, ?_⟩
  · rw [Ideal.mem_span_singleton]
    exact ⟨n / m, rfl⟩
  · have h2 := Nat.mod_add_div n m
    rw [h] at h2
    exact h2

private theorem span_ne_bot_of_ne_zero {m : ℕ} (hm : m ≠ 0) :
    Ideal.span {m} ≠ (⊥ : Ideal ℕ) := by
  intro hcon
  have h1 : m ∈ Ideal.span {m} :=
    Ideal.subset_span (Set.mem_singleton_iff.mpr rfl)
  rw [hcon] at h1
  exact hm (Submodule.mem_bot.mp h1)

private theorem span_ne_top_of_two_le {m : ℕ} (hm : 2 ≤ m) :
    Ideal.span {m} ≠ (⊤ : Ideal ℕ) := by
  intro hcon
  have h1 : (1 : ℕ) ∈ Ideal.span {m} := by
    rw [hcon]
    exact Submodule.mem_top
  rw [Ideal.mem_span_singleton] at h1
  have hle := Nat.le_of_dvd (by norm_num) h1
  omega

private theorem span_inj {a b : ℕ} (h : Ideal.span {a} = Ideal.span {b}) :
    a = b := by
  have hab : b ∣ a := by
    have h1 : a ∈ Ideal.span {a} :=
      Ideal.subset_span (Set.mem_singleton_iff.mpr rfl)
    rw [h] at h1
    rwa [Ideal.mem_span_singleton] at h1
  have hba : a ∣ b := by
    have h1 : b ∈ Ideal.span {b} :=
      Ideal.subset_span (Set.mem_singleton_iff.mpr rfl)
    rw [← h] at h1
    rwa [Ideal.mem_span_singleton] at h1
  exact Nat.dvd_antisymm hba hab

/--
Is there a covering system all of whose moduli are of the form $p-1$ for some primes $p \geq 3$?
-/
@[category research solved, question, AMS 5 11]
theorem erdos_273.variants.three : ∃ c : StrictCoveringSystem ℕ, ∀ i, ∃ p, p.Prime ∧ 3 ≤ p ∧
    c.moduli i = Ideal.span {↑(p - 1)} := by
  refine ⟨{ ι := Fin 14
            residue := resVec
            moduli := fun i => Ideal.span {modVec i}
            unionCovers := ?_
            ne_bot := ?_
            ne_top := ?_
            injective_moduli := ?_ }, ?_⟩
  · -- The exhibited classes cover every natural number.
    apply Set.eq_univ_of_forall
    intro n
    rw [Set.mem_iUnion]
    have h := cover_2520 (n % 2520) (Nat.mod_lt n (by norm_num))
    rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h
    · refine ⟨⟨0, by norm_num⟩, ?_⟩
      rw [Nat.mod_mod_of_dvd n (show (2 : ℕ) ∣ 2520 by norm_num)] at h
      exact mem_cover_of_mod h
    · refine ⟨⟨1, by norm_num⟩, ?_⟩
      rw [Nat.mod_mod_of_dvd n (show (4 : ℕ) ∣ 2520 by norm_num)] at h
      exact mem_cover_of_mod h
    · refine ⟨⟨2, by norm_num⟩, ?_⟩
      rw [Nat.mod_mod_of_dvd n (show (6 : ℕ) ∣ 2520 by norm_num)] at h
      exact mem_cover_of_mod h
    · refine ⟨⟨3, by norm_num⟩, ?_⟩
      rw [Nat.mod_mod_of_dvd n (show (10 : ℕ) ∣ 2520 by norm_num)] at h
      exact mem_cover_of_mod h
    · refine ⟨⟨4, by norm_num⟩, ?_⟩
      rw [Nat.mod_mod_of_dvd n (show (12 : ℕ) ∣ 2520 by norm_num)] at h
      exact mem_cover_of_mod h
    · refine ⟨⟨5, by norm_num⟩, ?_⟩
      rw [Nat.mod_mod_of_dvd n (show (18 : ℕ) ∣ 2520 by norm_num)] at h
      exact mem_cover_of_mod h
    · refine ⟨⟨6, by norm_num⟩, ?_⟩
      rw [Nat.mod_mod_of_dvd n (show (30 : ℕ) ∣ 2520 by norm_num)] at h
      exact mem_cover_of_mod h
    · refine ⟨⟨7, by norm_num⟩, ?_⟩
      rw [Nat.mod_mod_of_dvd n (show (36 : ℕ) ∣ 2520 by norm_num)] at h
      exact mem_cover_of_mod h
    · refine ⟨⟨8, by norm_num⟩, ?_⟩
      rw [Nat.mod_mod_of_dvd n (show (40 : ℕ) ∣ 2520 by norm_num)] at h
      exact mem_cover_of_mod h
    · refine ⟨⟨9, by norm_num⟩, ?_⟩
      rw [Nat.mod_mod_of_dvd n (show (60 : ℕ) ∣ 2520 by norm_num)] at h
      exact mem_cover_of_mod h
    · refine ⟨⟨10, by norm_num⟩, ?_⟩
      rw [Nat.mod_mod_of_dvd n (show (72 : ℕ) ∣ 2520 by norm_num)] at h
      exact mem_cover_of_mod h
    · refine ⟨⟨11, by norm_num⟩, ?_⟩
      rw [Nat.mod_mod_of_dvd n (show (180 : ℕ) ∣ 2520 by norm_num)] at h
      exact mem_cover_of_mod h
    · refine ⟨⟨12, by norm_num⟩, ?_⟩
      rw [Nat.mod_mod_of_dvd n (show (210 : ℕ) ∣ 2520 by norm_num)] at h
      exact mem_cover_of_mod h
    · refine ⟨⟨13, by norm_num⟩, ?_⟩
      rw [Nat.mod_mod_of_dvd n (show (280 : ℕ) ∣ 2520 by norm_num)] at h
      exact mem_cover_of_mod h
  · intro i
    exact span_ne_bot_of_ne_zero (m := modVec i) (modVec_pos i).ne'
  · intro i
    exact span_ne_top_of_two_le (modVec_two_le i)
  · intro i j h
    exact modVec_inj i j (span_inj h)
  · intro i
    exact ⟨primeVec i, (primeVec_prime i).1, (primeVec_prime i).2, by
      show Ideal.span {modVec i} = Ideal.span {↑(primeVec i - 1)}
      rw [modVec_eq i]⟩

end Erdos273
