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
# Erdős Problem 697 — draft for `erdos_697.variants.delta_lt` (P2-FORM-697)

*Reference:*
 - [erdosproblems.com/697](https://www.erdosproblems.com/697)
 - [Ha92] Hall, R. R., On some conjectures of Erdős in Astérisque. I. J. Number Theory (1992),
    313--319.

DRAFT — agent-produced formalization of a published proof (Hall 1992); no discovery
credit is claimed. The statements of `density_exists`, `δ` and
`erdos_697.variants.delta_lt` below are byte-identical to
`FormalConjectures/ErdosProblems/697.lean` (vendored FC snapshot, file md5
d196302391bc2d9f349ec9e5c4ddcc38). The `parts.i` / `parts.ii` declarations of that
file are separate targets (P2-FILL-07/08) and are not included here.

The proof of `density_exists` (and of the auxiliary `hasDensity_period_value`,
which is the same argument packaged at its explicit value) is ported from the
in-tree OMA proof `proofs/Erdos697.density_exists.lean` (md5
554d69d67ec4a8914cd2f7c61f425ddb), whose header credits the periodicity argument
to @VinnyMo's proof in PR #752 of lefttosolve2/open-math-agents. That credit is
preserved here. `density_exists` must be proved in-file: `δ` is defined as its
`Classical.choose`, so any proof of `delta_lt` that relied on the FC file's
sorry-bodied `density_exists` would inherit `sorryAx` in the axiom audit.

Proof route for `delta_lt` (Hall's elementary union bound): the set is periodic
with period `(⌈exp (m ^ α)⌉₊)!`, which is divisible by every admissible `d`;
uniqueness of density gives `δ = count period / period`; counting the period by
the union bound over the admissible divisors gives `δ ≤ ∑ d ∈ D, 1 / d`; writing
`d = 1 + j * m` and using `harmonic ⌊B / m⌋₊ ≤ 1 + log (B / m)` with
`log B = m ^ α` gives `∑ d ∈ D, 1 / d < (m ^ α + 1) / m`.
-/

@[expose] public section

open Filter Set Real
open scoped Topology

namespace Erdos697

/-- Auxiliary (not part of the FC file): the density of the Erdős 697 set exists
at the explicit value `(period)⁻¹ * count period`, where
`period = (⌈exp (m ^ α)⌉₊)!`. Periodicity argument after @VinnyMo (PR #752). -/
theorem hasDensity_period_value (m : ℕ) (α : ℝ) :
    HasDensity {n : ℕ | ∃ d, d ≡ 1 [MOD m] ∧ (d : ℝ) ∈ Set.Ioo 1 (exp (m ^ α)) ∧ d ∣ n}
      ((Nat.factorial (⌈exp (m ^ α)⌉₊) : ℝ)⁻¹ *
        Nat.count (fun n : ℕ => ∃ d, d ≡ 1 [MOD m] ∧
          (d : ℝ) ∈ Set.Ioo 1 (exp (m ^ α)) ∧ d ∣ n) (Nat.factorial (⌈exp (m ^ α)⌉₊))) := by
  classical
  let B := Real.exp ((m : ℝ) ^ α)
  let period := (⌈B⌉₊).factorial
  let p (n : ℕ) := ∃ d : ℕ, d ≡ 1 [MOD m] ∧ (d : ℝ) ∈ Ioo 1 B ∧ d ∣ n
  let count := Nat.count p
  have hp (n : ℕ) : p (n + period) ↔ p n := by
    refine exists_congr fun d => and_congr_right fun _ => and_congr_right fun hd => ?_
    have hdiv : d ∣ period :=
      Nat.dvd_factorial (by exact_mod_cast zero_lt_one.trans hd.1) (Nat.lt_ceil.mpr hd.2).le
    exact (Nat.dvd_add_iff_left hdiv).symm
  have shift (n : ℕ) : Nat.count (fun k => p (k + period)) n = count n := by
    simp only [count, Nat.count_eq_card_filter_range]
    congr 1
    ext k
    simp [hp]
  have blocks (q r : ℕ) : count (q * period + r) = q * count period + count r := by
    induction q with
    | zero => simp
    | succ q ih =>
      change Nat.count p ((q + 1) * period + r) = _
      rw [Nat.succ_mul, add_right_comm, Nat.count_add', shift]
      rw [ih, Nat.succ_mul, add_right_comm]
  have decompose (n : ℕ) : count n = n / period * count period + count (n % period) := by
    simpa [Nat.div_add_mod, mul_comm] using blocks (n / period) (n % period)
  have full : Tendsto (fun n : ℕ => ((n / period : ℕ) : ℝ) / n) atTop (𝓝 (period : ℝ)⁻¹) := by
    simpa only [Function.comp_def, ← div_eq_inv_mul, Nat.floor_div_eq_div] using
      (tendsto_nat_floor_mul_div_atTop (a := (period : ℝ)⁻¹) (by positivity)).comp
        tendsto_natCast_atTop_atTop
  have rest : Tendsto (fun n : ℕ => (count (n % period) : ℝ) / n) atTop (𝓝 0) :=
    squeeze_zero (fun _ => by positivity)
      (fun n => div_le_div_of_nonneg_right (by exact_mod_cast Nat.count_le (p := p)) (by positivity))
      (tendsto_mod_div_atTop_nhds_zero_nat (Nat.factorial_pos _))
  have limit := (full.mul_const (count period : ℝ)).add rest
  rw [add_zero] at limit
  refine limit.congr fun n => ?_
  have hcard : ({k | p k} ∩ Iio n).ncard = count n := by
    rw [show {k | p k} ∩ Iio n = ↑((Finset.range n).filter p) by ext k; simp [and_comm],
      Set.ncard_coe_finset, ← Nat.count_eq_card_filter_range]
  change _ = (({k | p k} ∩ univ ∩ Iio n).ncard : ℝ) / ((univ ∩ Iio n).ncard : ℝ)
  rw [inter_univ, univ_inter, ncard_Iio_nat, hcard, decompose n, Nat.cast_add,
    Nat.cast_mul, add_div, div_mul_eq_mul_div]

/-- For each $m$ and $\alpha$, the density of the set of integers which are divisible by
some $d \equiv 1 \pmod{m}$ with $1 < d < \exp (m ^ \alpha)$ exists. -/
@[category research solved, AMS 11]
theorem density_exists (m : ℕ) (α : ℝ) : ∃ δ, HasDensity
    {n : ℕ | ∃ d, d ≡ 1 [MOD m] ∧ (d : ℝ) ∈ Set.Ioo 1 (exp (m ^ α)) ∧ d ∣ n} δ :=
  ⟨_, hasDensity_period_value m α⟩

/-- For each $m$ and $\alpha$, $\delta (m, \alpha)$ is the density of the set of integers which are
divisible by some $d \equiv 1 \pmod{m}$ with $1 < d < exp (m ^ \alpha)$ exists. -/
noncomputable def δ (m : ℕ) (α : ℝ) : ℝ := (density_exists m α).choose

/-- Auxiliary (not part of the FC file): the reciprocal sum over the admissible
divisors is strictly below `(log B + 1) / m`. Elementary: write `d = 1 + j * m`,
bound termwise by `1 / (j * m)`, and apply `harmonic ⌊B / m⌋₊ ≤ 1 + log (B / m)`. -/
theorem sum_recip_lt (m : ℕ) (hm : 0 < m) (B : ℝ) (hB : 1 < B) (D : Finset ℕ)
    (hD : ∀ d ∈ D, d ≡ 1 [MOD m] ∧ (d : ℝ) ∈ Set.Ioo 1 B) :
    ∑ d ∈ D, (1 : ℝ) / d < (Real.log B + 1) / m := by
  classical
  -- Each `d ∈ D` is `1 + j * m` for a unique `j ≥ 1`.
  have hdvd : ∀ d ∈ D, m ∣ d - 1 := by
    intro d hd
    have h1 : (1 : ℝ) < d := (hD d hd).2.1
    have hd1 : 1 ≤ d := by exact_mod_cast h1.le
    exact (Nat.modEq_iff_dvd' hd1).mp (hD d hd).1.symm
  have hform : ∀ d ∈ D, d = 1 + (d - 1) / m * m := by
    intro d hd
    have hd1 : 1 ≤ d := by exact_mod_cast (hD d hd).2.1.le
    calc d = (d - 1) + 1 := (Nat.sub_add_cancel hd1).symm
      _ = 1 + (d - 1) / m * m := by
        rw [Nat.div_mul_cancel (hdvd d hd)]; exact add_comm _ _
  have hj1 : ∀ d ∈ D, 1 ≤ (d - 1) / m := by
    intro d hd
    have h2n : 2 ≤ d := by
      have h1 : (1 : ℝ) < d := (hD d hd).2.1
      have : 1 < d := by exact_mod_cast h1
      omega
    exact Nat.div_pos (Nat.le_of_dvd (by omega) (hdvd d hd)) hm
  -- Reindex the sum by `j = (d - 1) / m`.
  set J := D.image (fun d => (d - 1) / m) with hJ
  have hinj : ∀ x ∈ D, ∀ y ∈ D, (x - 1) / m = (y - 1) / m → x = y := by
    intro a ha b hb hab
    have ha' : a = 1 + (a - 1) / m * m := hform a ha
    have hb' : b = 1 + (b - 1) / m * m := hform b hb
    rw [ha', hb', hab]
  have hsum_eq : ∑ d ∈ D, (1 : ℝ) / d
      = ∑ j ∈ J, (1 : ℝ) / ((1 + j * m : ℕ) : ℝ) := by
    rw [hJ, Finset.sum_image hinj]
    exact Finset.sum_congr rfl fun d hd => by rw [hform d hd]
  rw [hsum_eq]
  have hRHSpos : (0 : ℝ) < (Real.log B + 1) / m := by
    apply div_pos _ (by exact_mod_cast hm)
    have : 0 < Real.log B := Real.log_pos hB
    linarity
  rcases J.eq_empty_or_nonempty with hJe | hJne
  · simp [hJe, hRHSpos]
  · -- Termwise strict bound `1 / (1 + j * m) < (1 / m) * (1 / j)`.
    have hterm : ∀ j ∈ J, (1 : ℝ) / ((1 + j * m : ℕ) : ℝ) < (1 / m) * (1 / j) := by
      intro j hj
      obtain ⟨d, hdD, rfl⟩ := Finset.mem_image.mp hj
      have hmpos : (0 : ℝ) < m := by exact_mod_cast hm
      have hjpos : (0 : ℝ) < (((d - 1) / m : ℕ) : ℝ) := by
        have h1le : 1 ≤ (d - 1) / m := hj1 d hdD
        exact_mod_cast (by omega : 0 < (d - 1) / m)
      have hprod : (0 : ℝ) < (((d - 1) / m : ℕ) : ℝ) * m := mul_pos hjpos hmpos
      have hlt : (((d - 1) / m : ℕ) : ℝ) * m
          < 1 + (((d - 1) / m : ℕ) : ℝ) * m := by linarity
      calc (1 : ℝ) / ((1 + (d - 1) / m * m : ℕ) : ℝ)
          = (1 + (((d - 1) / m : ℕ) : ℝ) * m)⁻¹ := by
            simp only [one_div, Nat.cast_add, Nat.cast_one, Nat.cast_mul]
        _ < ((((d - 1) / m : ℕ) : ℝ) * m)⁻¹ := inv_lt_inv_of_lt₀ hprod hlt
        _ = (1 / m) * (1 / (((d - 1) / m : ℕ) : ℝ)) := by
            rw [one_div, one_div, mul_inv]
    have hsum_lt : ∑ j ∈ J, (1 : ℝ) / ((1 + j * m : ℕ) : ℝ)
        < ∑ j ∈ J, (1 / m) * (1 / j) :=
      Finset.sum_lt_sum (fun j hj => (hterm j hj).le) (by
        obtain ⟨j, hj⟩ := hJne
        exact ⟨j, hj, hterm j hj⟩)
    refine hsum_lt.trans_le ?_
    rw [← Finset.mul_sum]
    -- `∑ j ∈ J, (1:ℝ) / j ≤ harmonic ⌊B / m⌋₊ ≤ 1 + log (B / m)`.
    have hJsub : J ⊆ Finset.Icc 1 ⌊B / (m : ℝ)⌋₊ := by
      intro j hj
      obtain ⟨d, hdD, rfl⟩ := Finset.mem_image.mp hj
      have hj1' : 1 ≤ (d - 1) / m := hj1 d hdD
      have hdB : (d : ℝ) < B := (hD d hdD).2.2
      have hjm : ((d - 1) / m : ℕ) * (m : ℝ) < B := by
        have hle : ((d - 1) / m : ℕ) * m ≤ d - 1 := Nat.div_mul_le_self _ _
        have hcast : (((d - 1) / m : ℕ) * (m : ℝ)) = (((d - 1) / m * m : ℕ) : ℝ) := by push_cast; ring
        rw [hcast]
        have : (((d - 1) / m * m : ℕ) : ℝ) ≤ (d - 1 : ℕ) := by exact_mod_cast hle
        refine this.trans_lt ?_
        have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (hD d hdD).2.1.le
        have : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
          rw [Nat.cast_sub (by exact_mod_cast (hD d hdD).2.1.le)]; simp
        rw [this]; linarity
      have hjB : (((d - 1) / m : ℕ) : ℝ) ≤ B / m := by
        rw [le_div_iff₀ (by exact_mod_cast hm : (0 : ℝ) < m)]
        exact hjm.le
      exact Finset.mem_Icc.mpr ⟨hj1', Nat.le_floor hjB⟩
    have hHarm : ∑ j ∈ J, (1 : ℝ) / j ≤ 1 + Real.log (B / m) := by
      have hsub := Finset.sum_le_sum_of_subset_of_nonneg hJsub
        (fun j _ _ => by positivity)
      refine hsub.trans ?_
      have h1m : (1 : ℝ) ≤ B / m := by
        obtain ⟨j, hj⟩ := hJne
        have hjI := hJsub hj
        have : 1 ≤ ⌊B / (m : ℝ)⌋₊ := (Finset.mem_Icc.mp hjI).1
        have hfl : ((⌊B / (m : ℝ)⌋₊ : ℕ) : ℝ) ≤ B / m := Nat.floor_le (by positivity)
        have : (1 : ℝ) ≤ ((⌊B / (m : ℝ)⌋₊ : ℕ) : ℝ) := by exact_mod_cast this
        linarity
      have hcast : ∑ j ∈ Finset.Icc 1 ⌊B / (m : ℝ)⌋₊, (1 : ℝ) / j
          = ((harmonic ⌊B / (m : ℝ)⌋₊ : ℚ) : ℝ) := by
        rw [harmonic_eq_sum_Icc]
        rw [Rat.cast_sum]
        exact Finset.sum_congr rfl fun j _ => by
          rw [Rat.cast_inv, Rat.cast_natCast]; exact one_div _
      rw [hcast]
      exact harmonic_floor_le_one_add_log _ h1m
    have hlog : Real.log (B / m) ≤ Real.log B := by
      have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
      have : Real.log (B / m) = Real.log B - Real.log m :=
        Real.log_div (by positivity) (by positivity)
      rw [this]
      have hlogm : 0 ≤ Real.log m := Real.log_nonneg hm1
      linarity
    have hmpos : (0 : ℝ) < m := by exact_mod_cast hm
    calc (1 / m) * ∑ j ∈ J, (1 : ℝ) / j
        ≤ (1 / m) * (1 + Real.log (B / m)) := by
          apply mul_le_mul_of_nonneg_left hHarm (by positivity)
      _ ≤ (1 / m) * (1 + Real.log B) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity); linarity [hlog]
      _ = (Real.log B + 1) / m := by field_simp; ring

/-- $\delta < \frac{m ^ \alpha + 1}{m}$. This shows that
$lim_{m\rightarrow\infty} \delta (m, \alpha) = 0$ for $\alpha < 1$.
At $m = 0$, both sides are 0, so the strict bound requires $m > 0$.
#TODO: prove this theorem. -/
@[category research solved, AMS 11]
theorem erdos_697.variants.delta_lt (m : ℕ) (α : ℝ) (hm : 0 < m) : δ m α < (m ^ α + 1) / m := by
  classical
  set B := Real.exp ((m : ℝ) ^ α) with hBdef
  set period := (⌈B⌉₊).factorial with hpdef
  set p (n : ℕ) := ∃ d, d ≡ 1 [MOD m] ∧ (d : ℝ) ∈ Set.Ioo 1 B ∧ d ∣ n with hp
  have hB : 1 < B := by
    rw [hBdef]; exact Real.one_lt_exp_iff.mpr (by positivity)
  have hperiod_pos : 0 < period := Nat.factorial_pos _
  -- `δ m α` is the chosen density; the period value is the same density.
  have hδ : HasDensity {n : ℕ | ∃ d, d ≡ 1 [MOD m] ∧ (d : ℝ) ∈ Set.Ioo 1 B ∧ d ∣ n}
      (δ m α) := (density_exists m α).choose_spec
  have hval : HasDensity {n : ℕ | ∃ d, d ≡ 1 [MOD m] ∧ (d : ℝ) ∈ Set.Ioo 1 B ∧ d ∣ n}
      ((period : ℝ)⁻¹ * Nat.count p period) := hasDensity_period_value m α
  have hδeq : δ m α = (period : ℝ)⁻¹ * Nat.count p period := by
    rw [HasDensity] at hδ hval
    exact tendsto_nhds_unique hδ hval
  -- The admissible divisors, as a finset.
  set D := (Finset.range (period + 1)).filter
    (fun d => d ≡ 1 [MOD m] ∧ (d : ℝ) ∈ Set.Ioo 1 B) with hDdef
  have hD : ∀ d ∈ D, d ≡ 1 [MOD m] ∧ (d : ℝ) ∈ Set.Ioo 1 B := by
    intro d hd
    exact (Finset.mem_filter.mp hd).2
  have hdvd_period : ∀ d ∈ D, d ∣ period := by
    intro d hd
    have hdB : (d : ℝ) < B := (hD d hd).2.2
    have hdpos : 0 < d := by
      have h2 : 1 < d := by exact_mod_cast (hD d hd).2.1
      omega
    exact Nat.dvd_factorial hdpos (Nat.lt_ceil.mpr hdB).le
  -- Counting bound: `count period ≤ ∑ d ∈ D, period / d`.
  have hcount : Nat.count p period ≤ ∑ d ∈ D, period / d := by
    have hsub : (Finset.range period).filter p ⊆
        D.biUnion (fun d => (Finset.range period).filter (fun k => d ∣ k)) := by
      intro k hk
      rw [Finset.mem_filter] at hk
      obtain ⟨d, hd1, hd2, hd3⟩ := hk.2
      have hdD : d ∈ D := by
        rw [hDdef, Finset.mem_filter]
        refine ⟨Finset.mem_range.mpr ?_, hd1, hd2⟩
        have hdper : d ∣ period := by
          have hdpos : 0 < d := by
            have h2 : 1 < d := by exact_mod_cast hd2.1
            omega
          exact Nat.dvd_factorial hdpos (Nat.lt_ceil.mpr hd2.2).le
        have : d ≤ period := Nat.le_of_dvd hperiod_pos hdper
        omega
      rw [Finset.mem_biUnion]
      exact ⟨d, hdD, Finset.mem_filter.mpr ⟨hk.1, hd3⟩⟩
    have hcard : ∀ d ∈ D, ((Finset.range period).filter (fun k => d ∣ k)).card
        = period / d := by
      intro d hd
      have hdpos : 0 < d := by
        have h2 : 1 < d := by exact_mod_cast (hD d hd).2.1
        omega
      have hdvdp : d ∣ period := hdvd_period d hd
      have himg : (Finset.range period).filter (fun k => d ∣ k)
          = (Finset.range (period / d)).image (· * d) := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
        constructor
        · rintro ⟨hk, ⟨j, rfl⟩⟩
          refine ⟨j, ?_, rfl⟩
          have hper : period = period / d * d := (Nat.div_mul_cancel hdvdp).symm
          rw [hper] at hk
          exact lt_of_mul_lt_mul_right hk (Nat.zero_le d)
        · rintro ⟨j, hj, rfl⟩
          refine ⟨?_, j, rfl⟩
          have hper : period = period / d * d := (Nat.div_mul_cancel hdvdp).symm
          rw [hper]
          exact (mul_lt_mul_right hdpos).mpr hj
      rw [himg, Finset.card_image_of_injective _ (fun a b hab =>
        Nat.eq_of_mul_eq_mul_right hdpos hab), Finset.card_range]
    rw [Nat.count_eq_card_filter_range]
    exact (Finset.card_le_card hsub).trans
      ((Finset.card_biUnion_le _ _).trans_eq
        (Finset.sum_congr rfl fun d hd => hcard d hd))
  -- Assemble: `δ = count period / period ≤ ∑ d ∈ D, 1 / d < (m ^ α + 1) / m`.
  have hδle : δ m α ≤ ∑ d ∈ D, (1 : ℝ) / d := by
    rw [hδeq]
    have hstep : ((period : ℝ)⁻¹ * Nat.count p period) ≤ ∑ d ∈ D, (1 : ℝ) / d := by
      have h1 : (Nat.count p period : ℝ) ≤ ∑ d ∈ D, (period / d : ℕ) := by
        exact_mod_cast hcount
      have h2 : ∀ d ∈ D, ((period / d : ℕ) : ℝ) / period ≤ (1 : ℝ) / d := by
        intro d hd
        have hdpos : (0 : ℝ) < d := by
          have h2 : 1 < d := by exact_mod_cast (hD d hd).2.1
          exact_mod_cast h2
        have hppos : (0 : ℝ) < period := by exact_mod_cast hperiod_pos
        have hle : ((period / d : ℕ) : ℝ) ≤ (period : ℝ) / d := Nat.cast_div_le
        calc ((period / d : ℕ) : ℝ) / period ≤ ((period : ℝ) / d) / period :=
              div_le_div_of_nonneg_right hle (by positivity)
          _ = (1 : ℝ) / d := by field_simp
      have h3 : (Nat.count p period : ℝ) / period ≤ ∑ d ∈ D, (1 : ℝ) / d :=
        (div_le_div_right (by exact_mod_cast hperiod_pos : (0 : ℝ) < period)).mpr h1 |>.trans
          (by
            rw [Finset.sum_div]
            exact Finset.sum_le_sum fun d hd => h2 d hd)
      calc (period : ℝ)⁻¹ * Nat.count p period
          = (Nat.count p period : ℝ) / period := by rw [div_eq_inv_mul]; ring
        _ ≤ ∑ d ∈ D, (1 : ℝ) / d := h3
    exact hstep
  refine hδle.trans_lt ?_
  have hsum := sum_recip_lt m hm B hB D hD
  have hlogB : Real.log B = (m : ℝ) ^ α := by rw [hBdef, Real.log_exp]
  rw [hlogB] at hsum
  exact hsum

end Erdos697
