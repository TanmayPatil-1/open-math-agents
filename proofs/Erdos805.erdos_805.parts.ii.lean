import FormalConjectures.ErdosProblems.«805»
import Mathlib
-- SPDX-License-Identifier: Apache-2.0

/-
Erdős 805(ii). The answer is negative.

This file adapts the lower-bound proof of József Balogh, Matija Bucić,
Haoran Luo and Abhishek Methuku, Upper and lower bounds for locally
Ramsey graphs (December 2026). The Lean sources are from Abhishek
Methuku's project, developed under his direction with OpenAI Codex.
https://github.com/methuku-git-hub/locally-ramsey-lean/tree/8b73c26e8647dc9347a6f5165e4deb59e7c8128d
The source and this adaptation are licensed under Apache 2.0.
https://www.apache.org/licenses/LICENSE-2.0

Modified for the Open Math Agents statement by @TanmayPatil-1 with Codex.
Module labels identify the adapted source sections. They have been
combined into one file, ported to Lean 4.33.1, and specialized to the
natural logarithm throughout. The tree needs only red cliques and the
distribution lemma needs only blue ones. Keeping these requirements
separate gives two different subset sizes. Adjusting the cutoff for
branching patterns also lowers both required orders from r to the
ceiling of r^(1/100), where r = ceil(ln n). See small_orders.
The final argument derives an obstruction for every fixed power and
transfers exact cliques to the minimum sizes of Formal Conjectures.
-/

/- Adapted from LocallyRamsey.FiniteProbability -/
section

namespace LocallyRamsey

open scoped BigOperators

/-- A probability distribution on a finite type, with real-valued masses. -/
structure FiniteLaw (Ω : Type*) [Fintype Ω] where
  prob : Ω → ℝ
  nonneg : ∀ ω, 0 ≤ prob ω
  total : ∑ ω, prob ω = 1

namespace FiniteLaw

variable {Ω : Type*} [Fintype Ω]

def mean (μ : FiniteLaw Ω) (X : Ω → ℝ) : ℝ := ∑ ω, μ.prob ω * X ω

theorem mean_mono (μ : FiniteLaw Ω) {X Y : Ω → ℝ} (h : ∀ ω, X ω ≤ Y ω) :
    μ.mean X ≤ μ.mean Y := by
  exact Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (h ω) (μ.nonneg ω)

theorem mean_nonneg (μ : FiniteLaw Ω) {X : Ω → ℝ} (h : ∀ ω, 0 ≤ X ω) :
    0 ≤ μ.mean X := Finset.sum_nonneg fun ω _ => mul_nonneg (μ.nonneg ω) (h ω)

theorem mean_add (μ : FiniteLaw Ω) (X Y : Ω → ℝ) :
    μ.mean (fun ω => X ω + Y ω) = μ.mean X + μ.mean Y := by
  simp [mean, mul_add, Finset.sum_add_distrib]

theorem mean_mul_const (μ : FiniteLaw Ω) (a : ℝ) (X : Ω → ℝ) :
    μ.mean (fun ω => a * X ω) = a * μ.mean X := by
  simp [mean, Finset.mul_sum, mul_left_comm]

theorem mean_sum {κ : Type*} (μ : FiniteLaw Ω) (A : Finset κ) (X : κ → Ω → ℝ) :
    μ.mean (fun ω => ∑ x ∈ A, X x ω) = ∑ x ∈ A, μ.mean (X x) := by
  simp only [mean, Finset.mul_sum]
  rw [Finset.sum_comm]

/-- Probability of any event in a finite law. -/
noncomputable def event (μ : FiniteLaw Ω) (P : Ω → Prop) : ℝ := by
  classical
  exact ∑ ω ∈ Finset.univ.filter P, μ.prob ω

theorem event_mono (μ : FiniteLaw Ω) {P Q : Ω → Prop} (h : ∀ ω, P ω → Q ω) :
    μ.event P ≤ μ.event Q := by
  classical
  apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun ω _ _ => μ.nonneg ω)
  intro ω hω
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ ω, h ω (Finset.mem_filter.mp hω).2⟩

theorem mean_indicator (μ : FiniteLaw Ω) (P : Ω → Prop) [DecidablePred P] :
    μ.mean (fun ω => if P ω then 1 else 0) = μ.event P := by
  classical
  simp only [mean, event, Finset.sum_filter, mul_ite, mul_one, mul_zero]
  apply Finset.sum_congr rfl
  intro ω _
  by_cases h : P ω <;> simp [h]

theorem mean_const (μ : FiniteLaw Ω) (a : ℝ) : μ.mean (fun _ => a) = a := by
  rw [mean, ← Finset.sum_mul, μ.total, one_mul]

theorem sq_mean_le_mean_sq (μ : FiniteLaw Ω) (X : Ω → ℝ) :
    μ.mean X ^ 2 ≤ μ.mean (fun ω => X ω ^ 2) := by
  let m := μ.mean X
  have h := μ.mean_nonneg (X := fun ω => (X ω - m) ^ 2) (fun ω => sq_nonneg _)
  have hid : (fun ω => (X ω - m) ^ 2) =
      fun ω => (X ω ^ 2 + (-2 * m) * X ω) + m ^ 2 := by
    funext ω
    ring
  rw [hid, μ.mean_add, μ.mean_add, μ.mean_mul_const, μ.mean_const] at h
  change m ^ 2 ≤ _
  nlinarith only [h]

/-- Markov's inequality for the mass of a threshold event. -/
theorem prob_ge_le (μ : FiniteLaw Ω) {X : Ω → ℝ} (hX : ∀ ω, 0 ≤ X ω)
    {a : ℝ} (ha : 0 < a) :
    (∑ ω ∈ Finset.univ.filter (fun ω => a ≤ X ω), μ.prob ω) ≤ μ.mean X / a := by
  classical
  rw [le_div_iff₀ ha, Finset.sum_mul]
  calc
    _ ≤ ∑ ω ∈ Finset.univ.filter (fun ω => a ≤ X ω), μ.prob ω * X ω :=
      Finset.sum_le_sum fun ω hω =>
        mul_le_mul_of_nonneg_left (Finset.mem_filter.mp hω).2 (μ.nonneg ω)
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      fun ω _ _ => mul_nonneg (μ.nonneg ω) (hX ω)

/-- Taking an exponential moment of a variable valued in `[0,1]`. -/
theorem mean_exp_le (μ : FiniteLaw Ω) (X : Ω → ℝ)
    (hX : ∀ ω, X ω ∈ Set.Icc (0 : ℝ) 1) (t : ℝ) :
    μ.mean (fun ω => Real.exp (t * X ω)) ≤
      Real.exp ((Real.exp t - 1) * μ.mean X) := by
  have hchord (ω : Ω) : Real.exp (t * X ω) ≤
      1 + (Real.exp t - 1) * X ω := by
    have hx : 0 ≤ X ω ∧ X ω ≤ 1 := hX ω
    have hweights : 1 - X ω + X ω = 1 := sub_add_cancel _ _
    have h := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ t)
      (sub_nonneg.mpr hx.2) hx.1 hweights
    simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at h
    rw [mul_comm t]
    linarith
  calc
    _ ≤ μ.mean (fun ω => 1 + (Real.exp t - 1) * X ω) := μ.mean_mono hchord
    _ = ((Real.exp t - 1) * μ.mean X) + 1 := by
      rw [μ.mean_add, μ.mean_const, μ.mean_mul_const, add_comm]
    _ ≤ _ := Real.add_one_le_exp _

theorem event_ge_le (μ : FiniteLaw Ω) {X : Ω → ℝ} (hX : ∀ ω, 0 ≤ X ω)
    {a : ℝ} (ha : 0 < a) : μ.event (fun ω => a ≤ X ω) ≤ μ.mean X / a := by
  classical
  exact μ.prob_ge_le hX ha

/-- The union bound, with no independence restriction on the events. -/
theorem event_exists_le_sum {κ : Type*} [Fintype κ]
    (μ : FiniteLaw Ω) (P : κ → Ω → Prop) :
    μ.event (fun ω => ∃ k, P k ω) ≤ ∑ k, μ.event (P k) := by
  classical
  simp_rw [← μ.mean_indicator]
  rw [← μ.mean_sum]
  apply μ.mean_mono
  intro ω
  by_cases hex : ∃ k, P k ω
  · obtain ⟨k, hk⟩ := hex
    rw [if_pos ⟨k, hk⟩]
    have h := Finset.single_le_sum (s := Finset.univ)
      (f := fun j => if P j ω then (1 : ℝ) else 0)
      (fun j _ => by split <;> positivity) (Finset.mem_univ k)
    simpa [hk] using h
  · rw [if_neg hex]
    exact Finset.sum_nonneg fun k _ => by split <;> positivity

/-- The joint experiment of drawing a first observation and then choosing a
law for the remaining observation using the first. -/
def staged {Ω' : Type*} [Fintype Ω'] (μ : FiniteLaw Ω) (ν : Ω → FiniteLaw Ω') :
    FiniteLaw (Ω × Ω') where
  prob s := μ.prob s.1 * (ν s.1).prob s.2
  nonneg s := mul_nonneg (μ.nonneg s.1) ((ν s.1).nonneg s.2)
  total := by
    rw [Fintype.sum_prod_type]
    simp only [← Finset.mul_sum, fun ω => (ν ω).total, mul_one, μ.total]

theorem staged_mean {Ω' : Type*} [Fintype Ω'] (μ : FiniteLaw Ω)
    (ν : Ω → FiniteLaw Ω') (X : Ω × Ω' → ℝ) :
    (μ.staged ν).mean X = μ.mean (fun ω => (ν ω).mean (fun ω' => X (ω, ω'))) := by
  simp only [mean, staged, Fintype.sum_prod_type, Finset.mul_sum, mul_assoc]

/-- Conditioning on an exposed value of positive probability gives exactly
the indicated remaining law. In particular, drawing the remaining groups
from a product law independent of this observation preserves that law. -/
theorem staged_conditional_mass {Ω' : Type*} [Fintype Ω']
    (μ : FiniteLaw Ω) (ν : Ω → FiniteLaw Ω') (ω : Ω) (hω : 0 < μ.prob ω)
    (ω' : Ω') :
    (μ.staged ν).prob (ω, ω') / (μ.staged ν).event (fun s => s.1 = ω) =
      (ν ω).prob ω' := by
  classical
  have hfirst : (μ.staged ν).event (fun s => s.1 = ω) = μ.prob ω := by
    rw [← mean_indicator, staged_mean]
    have hmean (a : Ω) :
        (ν a).mean (fun _ => if a = ω then (1 : ℝ) else 0) = if a = ω then 1 else 0 :=
      (ν a).mean_const _
    simp_rw [hmean]
    simp [mean, mul_ite, Finset.sum_ite_eq']
  rw [hfirst]
  change (μ.prob ω * (ν ω).prob ω') / μ.prob ω = _
  field_simp

theorem event_nonneg (μ : FiniteLaw Ω) (P : Ω → Prop) : 0 ≤ μ.event P := by
  classical
  exact Finset.sum_nonneg fun ω _ => μ.nonneg ω

theorem event_not (μ : FiniteLaw Ω) (P : Ω → Prop) :
    μ.event (fun ω => ¬ P ω) = 1 - μ.event P := by
  classical
  rw [← mean_indicator, ← mean_indicator, eq_sub_iff_add_eq, ← mean_add]
  have hone : (fun ω => (if ¬ P ω then (1 : ℝ) else 0) + (if P ω then 1 else 0)) =
      fun _ => 1 := by
    funext ω
    by_cases h : P ω <;> simp [h]
  rw [hone, mean_const]

/-- Express the probability in a two-stage experiment as the first-stage
average of the conditional probabilities. -/
theorem staged_event {Ω' : Type*} [Fintype Ω']
    (μ : FiniteLaw Ω) (ν : Ω → FiniteLaw Ω') (P : Ω × Ω' → Prop) :
    (μ.staged ν).event P = μ.mean (fun ω => (ν ω).event (fun ω' => P (ω, ω'))) := by
  classical
  rw [← mean_indicator, staged_mean]
  simp_rw [mean_indicator]

theorem event_lt_one_exists_not (μ : FiniteLaw Ω) {P : Ω → Prop}
    (h : μ.event P < 1) : ∃ ω, ¬ P ω := by
  classical
  by_contra! he
  unfold event at h
  simp [he, μ.total] at h

/-- Control the inner averages simultaneously by bounding each outer
expectation, then applying Markov and the union bound. The inner draw
represents a random partition, and the outer draw the original data. -/
theorem bad_inner_mean_le {Ω' κ : Type*} [Fintype Ω'] [Fintype κ]
    (μ : FiniteLaw Ω) (ν : Ω → FiniteLaw Ω') (X : κ → Ω × Ω' → ℝ)
    {bound limit : ℝ} (hlimit : 0 < limit) (hX : ∀ k s, 0 ≤ X k s)
    (hmean : ∀ k, (μ.staged ν).mean (X k) ≤ bound) :
    μ.event (fun ω => ∃ k, limit < (ν ω).mean (fun ω' => X k (ω, ω'))) ≤
      (Fintype.card κ : ℝ) * (bound / limit) := by
  classical
  let Y := fun k ω => (ν ω).mean (fun ω' => X k (ω, ω'))
  calc
    _ ≤ ∑ k, μ.event (fun ω => limit < Y k ω) :=
      μ.event_exists_le_sum _
    _ ≤ ∑ _k : κ, bound / limit := by
      apply Finset.sum_le_sum
      intro k _
      have hnonneg (ω : Ω) : 0 ≤ Y k ω := (ν ω).mean_nonneg fun ω' => hX k (ω, ω')
      calc
        _ ≤ μ.event (fun ω => limit ≤ Y k ω) := μ.event_mono fun _ h => h.le
        _ ≤ μ.mean (Y k) / limit := μ.event_ge_le hnonneg hlimit
        _ ≤ _ := by
          rw [← μ.staged_mean ν (X k)]
          exact div_le_div_of_nonneg_right (hmean k) hlimit.le
    _ = _ := by simp

section Product

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {S : ι → Type*} [∀ i, Fintype (S i)]

/-- Independent draws at finitely many positions. -/
def product (μ : ∀ i, FiniteLaw (S i)) : FiniteLaw ((i : ι) → S i) where
  prob ω := ∏ i, (μ i).prob (ω i)
  nonneg ω := Finset.prod_nonneg fun i _ => (μ i).nonneg (ω i)
  total := by
    classical
    rw [← Fintype.prod_sum]
    simp [(μ _).total]

theorem mean_product (μ : ∀ i, FiniteLaw (S i)) (X : ∀ i, S i → ℝ) :
    (product μ).mean (fun ω => ∏ i, X i (ω i)) = ∏ i, (μ i).mean (X i) := by
  classical
  simp only [mean, product, ← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun i ω => (μ i).prob ω * X i ω)).symm

/-- Exponential moment bound for independent group contributions. -/
theorem mean_exp_sum_le (μ : ∀ i, FiniteLaw (S i)) (X : ∀ i, S i → ℝ)
    (hX : ∀ i ω, X i ω ∈ Set.Icc (0 : ℝ) 1) (t : ℝ) :
    (product μ).mean (fun ω => Real.exp (t * ∑ i, X i (ω i))) ≤
      Real.exp ((Real.exp t - 1) * ∑ i, (μ i).mean (X i)) := by
  have heq : (fun ω : (i : ι) → S i => Real.exp (t * ∑ i, X i (ω i))) =
      fun ω => ∏ i, Real.exp (t * X i (ω i)) := by
    funext ω
    rw [Finset.mul_sum, Real.exp_sum]
  rw [heq, mean_product μ (fun i ω => Real.exp (t * X i ω)), Finset.mul_sum, Real.exp_sum]
  exact Finset.prod_le_prod
    (fun i _ => (μ i).mean_nonneg (fun _ => (Real.exp_pos _).le))
    (fun i _ => (μ i).mean_exp_le _ (hX i) t)

/-- Exponential upper tail from the product moment and Markov's inequality. -/
theorem prob_sum_ge_le (μ : ∀ i, FiniteLaw (S i)) (X : ∀ i, S i → ℝ)
    (hX : ∀ i ω, X i ω ∈ Set.Icc (0 : ℝ) 1) {t : ℝ} (ht : 0 < t) (a : ℝ) :
    (product μ).event (fun ω => a ≤ ∑ i, X i (ω i)) ≤
      Real.exp ((Real.exp t - 1) * (∑ i, (μ i).mean (X i)) - t * a) := by
  classical
  let Y : ((i : ι) → S i) → ℝ := fun ω => Real.exp (t * ∑ i, X i (ω i))
  have hevent (ω : (i : ι) → S i) : Real.exp (t * a) ≤ Y ω ↔ a ≤ ∑ i, X i (ω i) := by
    dsimp [Y]
    rw [Real.exp_le_exp, mul_le_mul_iff_right₀ ht]
  have h := (product μ).prob_ge_le (X := Y) (fun _ => (Real.exp_pos _).le)
    (Real.exp_pos (t * a))
  simp only [hevent] at h
  unfold event
  refine h.trans ?_
  rw [Real.exp_sub]
  exact div_le_div_of_nonneg_right (mean_exp_sum_le μ X hX t) (Real.exp_pos _).le

/-- Lower tail estimate used when a fixed vertex has independent chances
of surviving the selections at several positions. -/
theorem prob_sum_le_half_mean (μ : ∀ i, FiniteLaw (S i)) (X : ∀ i, S i → ℝ)
    (hX : ∀ i ω, X i ω ∈ Set.Icc (0 : ℝ) 1) :
    (product μ).event (fun ω => ∑ i, X i (ω i) ≤ (∑ i, (μ i).mean (X i)) / 2) ≤
      Real.exp (-(∑ i, (μ i).mean (X i)) / 8) := by
  let m := ∑ i, (μ i).mean (X i)
  let Y : ((i : ι) → S i) → ℝ := fun ω => Real.exp (-(Real.log 2) * ∑ i, X i (ω i))
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hm : 0 ≤ m := Finset.sum_nonneg fun i _ =>
    (μ i).mean_nonneg fun ω => (show 0 ≤ X i ω ∧ X i ω ≤ 1 from hX i ω).1
  have hmarkov := (product μ).event_ge_le (X := Y) (fun _ => (Real.exp_pos _).le)
    (Real.exp_pos (-(Real.log 2) * (m / 2)))
  have hmoment := mean_exp_sum_le μ X hX (-(Real.log 2))
  have heq : Real.exp (-(Real.log 2)) = (1 : ℝ) / 2 := by
    rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2), one_div]
  rw [heq, show (1 : ℝ) / 2 - 1 = -1 / 2 by norm_num] at hmoment
  calc
    _ ≤ (product μ).event (fun ω => Real.exp (-(Real.log 2) * (m / 2)) ≤ Y ω) :=
      (product μ).event_mono fun ω hω =>
        Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hω (neg_nonpos.mpr hlog.le))
    _ ≤ _ := hmarkov
    _ ≤ Real.exp ((-1 / 2) * m) / Real.exp (-(Real.log 2) * (m / 2)) :=
      div_le_div_of_nonneg_right hmoment (Real.exp_pos _).le
    _ ≤ _ := by
      rw [← Real.exp_sub]
      apply Real.exp_le_exp.mpr
      have hlog' : Real.log 2 < 3 / 4 := by linarith [Real.log_two_lt_d9]
      nlinarith only [mul_nonneg (sub_nonneg.mpr hlog'.le) hm]

end Product

end FiniteLaw
end LocallyRamsey

end

/- Adapted from LocallyRamsey.Lower.Minimax -/
section

open scoped BigOperators

namespace LocallyRamsey

private theorem positive_part_sq_step (x y : ℝ) :
    max (x + y) 0 ^ 2 ≤ (max x 0) ^ 2 + 2 * max x 0 * y + y ^ 2 := by
  by_cases hx : 0 ≤ x
  · rw [max_eq_left hx]
    by_cases hxy : 0 ≤ x + y
    · rw [max_eq_left hxy]
      ring_nf
      rfl
    · rw [max_eq_right (le_of_not_ge hxy)]
      nlinarith only [sq_nonneg (x + y)]
  · rw [max_eq_right (le_of_not_ge hx)]
    by_cases hxy : 0 ≤ x + y
    · rw [max_eq_left hxy]
      have hpow := pow_le_pow_left₀ hxy (show x + y ≤ y by linarith) 2
      simpa using hpow
    · rw [max_eq_right (le_of_not_ge hxy)]
      simpa using sq_nonneg y

/-- A compact convex set of payoff vectors with a coordinate above (d)
at every point admits one distribution of coordinates with mean above (d)
at every point. Minimize the sum of squared positive parts, then compare
along a line segment through the minimizer. -/
theorem exists_mixed_response {I : Type*} [Fintype I] {X : Set (I → ℝ)}
    (hX : IsCompact X) (hXnonempty : X.Nonempty) (hXconvex : Convex ℝ X)
    (d : ℝ) (hcoords : ∀ z ∈ X, ∃ i, d < z i) :
    ∃ μ : FiniteLaw I, ∀ z ∈ X, d < μ.mean z := by
  let F := fun z : I → ℝ => ∑ i, (max (z i - d) 0) ^ 2
  have hF : Continuous F := by
    dsimp [F]
    fun_prop
  obtain ⟨v, hv, hmin⟩ := hX.exists_isMinOn hXnonempty hF.continuousOn
  let w := fun i => max (v i - d) 0
  let W := ∑ i, w i
  have hw (i : I) : 0 ≤ w i := le_max_right _ _
  obtain ⟨k, hk⟩ := hcoords v hv
  have hwk : 0 < w k := (sub_pos.mpr hk).trans_le (le_max_left _ _)
  have hW : 0 < W := hwk.trans_le (Finset.single_le_sum
    (fun i _ => hw i) (Finset.mem_univ k))
  let μ : FiniteLaw I := {
    prob := fun i => w i / W
    nonneg := fun i => div_nonneg (hw i) hW.le
    total := by simp only [← Finset.sum_div, show (∑ i, w i) = W from rfl, div_self hW.ne']
  }
  have hdir (z : I → ℝ) (hz : z ∈ X) : 0 ≤ ∑ i, w i * (z i - v i) := by
    let L := ∑ i, w i * (z i - v i)
    let Q := ∑ i, (z i - v i) ^ 2
    change 0 ≤ L
    by_contra! hL
    have hQ : 0 ≤ Q := Finset.sum_nonneg fun i _ => sq_nonneg _
    let t := min 1 (-L / (Q + 1))
    have ht : 0 < t := lt_min zero_lt_one (div_pos (neg_pos.mpr hL) (by linarith))
    have ht1 : t ≤ 1 := min_le_left _ _
    have htQ : t * (Q + 1) ≤ -L := (le_div_iff₀ (by linarith : 0 < Q + 1)).mp (min_le_right _ _)
    let y := (1 - t) • v + t • z
    have hy : y ∈ X := hXconvex hv hz (sub_nonneg.mpr ht1) ht.le (by ring)
    have hstep : F y ≤ F v + 2 * t * L + t ^ 2 * Q := by
      have hi (i : I) : y i - d = (v i - d) + t * (z i - v i) := by
        change (1 - t) * v i + t * z i - d = _
        ring
      calc
        _ ≤ ∑ i, (w i ^ 2 + 2 * t * (w i * (z i - v i)) + t ^ 2 * (z i - v i) ^ 2) := by
          refine Finset.sum_le_sum (fun i _ => ?_)
          rw [hi]
          refine (positive_part_sq_step (v i - d) (t * (z i - v i))).trans_eq ?_
          change w i ^ 2 + 2 * w i * (t * (z i - v i)) + (t * (z i - v i)) ^ 2 = _
          ring

        _ = _ := by
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum, F, w, L, Q]
    have hpress : 2 * L + t * Q < 0 := by nlinarith only [htQ, ht, hL]
    have hstrict : 2 * t * L + t ^ 2 * Q < 0 := by
      nlinarith only [mul_neg_of_pos_of_neg ht hpress]
    exact (not_lt_of_ge (hmin hy)) (hstep.trans_lt (by linarith))
  refine ⟨μ, fun z hz => ?_⟩
  have hpos : 0 < ∑ i, w i * (v i - d) := by
    have hs (i : I) : 0 ≤ w i * (v i - d) := by
      by_cases hi : 0 ≤ v i - d
      · exact mul_nonneg (hw i) hi
      · simp [w, max_eq_right (le_of_not_ge hi)]
    exact (mul_pos hwk (sub_pos.mpr hk)).trans_le (Finset.single_le_sum
      (fun i _ => hs i) (Finset.mem_univ k))
  have hsum : 0 < ∑ i, w i * (z i - d) := by
    have heq : (∑ i, w i * (z i - d)) = (∑ i, w i * (v i - d)) + ∑ i, w i * (z i - v i) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun i _ => by ring)
    rw [heq]
    exact add_pos_of_pos_of_nonneg hpos (hdir z hz)
  have hweighted : 0 < μ.mean (fun i => z i - d) := by
    change 0 < ∑ i, w i / W * (z i - d)
    simp_rw [div_mul_eq_mul_div, ← Finset.sum_div]
    exact div_pos hsum hW
  change 0 < μ.mean (fun i => z i + -d) at hweighted
  rw [μ.mean_add, μ.mean_const] at hweighted
  linarith

/-- Choose one distribution of responses against all distributions of
tests whose vertex marginals obey the specified caps. -/
theorem exists_common_response {I J V : Type*} [Fintype I] [Fintype J]
    (contains : V → J → Prop) [∀ x, DecidablePred (contains x)]
    (cap : V → ℝ) (payoff : I → J → ℝ) (d : ℝ)
    (hallowed : ∃ ν : FiniteLaw J, ∀ x, ν.event (contains x) ≤ cap x)
    (hresp : ∀ ν : FiniteLaw J, (∀ x, ν.event (contains x) ≤ cap x) →
      ∃ i, d < ν.mean (payoff i)) :
    ∃ μ : FiniteLaw I, ∀ ν : FiniteLaw J, (∀ x, ν.event (contains x) ≤ cap x) →
      d < μ.mean (fun i => ν.mean (payoff i)) := by
  let marginal (x : V) (p : J → ℝ) := ∑ j, p j * (if contains x j then (1 : ℝ) else 0)
  let D := stdSimplex ℝ J ∩ {p : J → ℝ | ∀ x, marginal x p ≤ cap x}
  let eval : (J → ℝ) →ₗ[ℝ] (I → ℝ) :=
    { toFun := fun p i => ∑ j, p j * payoff i j
      map_add' := by
        intro p q
        ext i
        simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
      map_smul' := by
        intro t p
        ext i
        simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc] }
  have hconv : Convex ℝ D := by
    refine (convex_stdSimplex ℝ J).inter ?_
    intro p hp q hq a b ha hb hab x
    change marginal x (a • p + b • q) ≤ cap x
    have heq : marginal x (a • p + b • q) = a * marginal x p + b * marginal x q := by
      simp only [marginal, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
        add_mul, Finset.sum_add_distrib, mul_assoc]
    rw [heq]
    have hBound := add_le_add (mul_le_mul_of_nonneg_left (hp x) ha)
      (mul_le_mul_of_nonneg_left (hq x) hb)
    rwa [← add_mul, hab, one_mul] at hBound
  have hcomp : IsCompact D := by
    apply (isCompact_stdSimplex ℝ J).inter_right
    rw [show {p : J → ℝ | ∀ x, marginal x p ≤ cap x} =
      ⋂ x, {p : J → ℝ | marginal x p ≤ cap x} by ext p; simp]
    apply isClosed_iInter
    intro x
    exact isClosed_le (by unfold marginal; fun_prop) continuous_const
  have hmem (ν : FiniteLaw J) (hν : ∀ x, ν.event (contains x) ≤ cap x) : ν.prob ∈ D := by
    refine ⟨⟨ν.nonneg, ν.total⟩, fun x => ?_⟩
    change ν.mean (fun j => if contains x j then 1 else 0) ≤ cap x
    rw [ν.mean_indicator]
    exact hν x
  have hcont : Continuous eval := by
    change Continuous (fun p : J → ℝ => fun i => ∑ j, p j * payoff i j)
    fun_prop
  obtain ⟨ν₀, hν₀⟩ := hallowed
  have hnonempty : D.Nonempty := ⟨ν₀.prob, hmem ν₀ hν₀⟩
  have hcoords (z : I → ℝ) (hz : z ∈ eval '' D) : ∃ i, d < z i := by
    obtain ⟨p, hp, rfl⟩ := hz
    have hpSimplex : p ∈ stdSimplex ℝ J := hp.1
    let ν : FiniteLaw J := ⟨p, hpSimplex.1, hpSimplex.2⟩
    have hν (x : V) : ν.event (contains x) ≤ cap x := by
      rw [← ν.mean_indicator]
      exact hp.2 x
    exact hresp ν hν
  obtain ⟨μ, hμ⟩ := exists_mixed_response (hcomp.image hcont)
    (hnonempty.image eval) (hconv.linear_image eval) d hcoords
  exact ⟨μ, fun ν hν => hμ (eval ν.prob) ⟨ν.prob, hmem ν hν, rfl⟩⟩

end LocallyRamsey

end

/- Adapted from LocallyRamsey.Power.Game -/
section

/- # A finite random test for a compact game

The pair argument uses a minimax statement twice. A strategy is a finite
random choice of points, subject to prescribed linear mean constraints.
Only the space of pure choices and the space of tests need be compact.
-/

namespace LocallyRamsey.Power
open Finset
open scoped Classical
noncomputable section

/-- A random element with an explicit finite sample space. -/
structure RandomElement (X : Type) where
  Ω : Type
  [finite : Fintype Ω]
  law : FiniteLaw Ω
  value : Ω → X

instance {X : Type} (p : RandomElement X) : Fintype p.Ω := p.finite

namespace RandomElement

variable {X Y : Type} {I : Type*}

def avg (p : RandomElement X) (f : X → ℝ) := p.law.mean fun i => f (p.value i)

theorem avg_mono (p : RandomElement X) {f g : X → ℝ} (h : ∀ x, f x ≤ g x) :
    p.avg f ≤ p.avg g := p.law.mean_mono fun i => h (p.value i)

@[simp] theorem avg_const (p : RandomElement X) (c : ℝ) : p.avg (fun _ => c) = c :=
  p.law.mean_const _

theorem avg_add (p : RandomElement X) (f g : X → ℝ) :
    p.avg (fun x => f x + g x) = p.avg f + p.avg g := p.law.mean_add _ _

theorem avg_mul (p : RandomElement X) (c : ℝ) (f : X → ℝ) :
    p.avg (fun x => c * f x) = c * p.avg f := p.law.mean_mul_const _ _

theorem avg_comm (p : RandomElement X) (q : RandomElement Y) (f : X → Y → ℝ) :
    p.avg (fun x => q.avg (f x)) = q.avg (fun y => p.avg (fun x => f x y)) := by
  simp only [avg, FiniteLaw.mean, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _

def pureChoice (x : X) : RandomElement X where
  Ω := Unit
  law := ⟨fun _ => 1, fun _ => zero_le_one, by simp⟩
  value := fun _ => x

@[simp] theorem avg_pure (x : X) (f : X → ℝ) : (pureChoice x).avg f = f x := by
  change (∑ _i : Unit, (1 : ℝ) * f x) = _
  simp

def mix (p q : RandomElement X) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1) : RandomElement X where
  Ω := p.Ω ⊕ q.Ω
  value := Sum.elim p.value q.value
  law := {
    prob := Sum.elim (fun i => a * p.law.prob i) (fun j => b * q.law.prob j)
    nonneg := by
      rintro (i|j)
      · exact mul_nonneg ha (p.law.nonneg i)
      · exact mul_nonneg hb (q.law.nonneg j)
    total := by
      rw [Fintype.sum_sum_type]
      simp only [Sum.elim_inl, Sum.elim_inr, ← mul_sum, p.law.total, q.law.total, mul_one, hab]
  }

@[simp] theorem avg_mix (p q : RandomElement X) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1) (f : X → ℝ) :
    (mix p q ha hb hab).avg f = a * p.avg f + b * q.avg f := by
  change (∑ ω : p.Ω ⊕ q.Ω, Sum.elim (fun i => a * p.law.prob i) (fun j => b * q.law.prob j) ω *
    f (Sum.elim p.value q.value ω)) = _
  rw [Fintype.sum_sum_type]
  simp only [avg, FiniteLaw.mean, Sum.elim_inl, Sum.elim_inr, mul_sum, mul_assoc]

/-- Each coordinate of the change has mean one. -/
def Balanced (v : I → X → ℝ) (p : RandomElement X) := ∀ i, p.avg (v i) = 1

theorem Balanced.mix {v : I → X → ℝ} {p q : RandomElement X}
    (hp : Balanced v p) (hq : Balanced v q) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    Balanced v (p.mix q ha hb hab) := by
  intro i
  rw [avg_mix, hp i, hq i, mul_one, mul_one, hab]

end RandomElement

open RandomElement
variable {X Y : Type} {I : Type*} [PseudoMetricSpace X] [CompactSpace X]
    [PseudoMetricSpace Y] [CompactSpace Y]

/-- One finite set of tests approximates the payoffs uniformly in
the strategy, regardless of the number of outcomes in its support. -/
private theorem finite_tests (u : X → Y → ℝ)
    (hu : Continuous (fun z : X × Y => u z.1 z.2)) {η : ℝ} (hη : 0 < η) :
    ∃ S : Set Y, S.Finite ∧ ∀ y, ∃ i : S, ∀ p : RandomElement X,
      p.avg (fun x => u x i) ≤ p.avg (fun x => u x y) + η := by
  have he := CompactSpace.uniformContinuous_of_continuous hu
  obtain ⟨δ, hδ, h⟩ := Metric.uniformContinuous_iff.mp he η hη
  obtain ⟨S, _, hfin, hcover⟩ := (isCompact_univ (X := Y)).finite_cover_balls hδ
  refine ⟨S, hfin, fun y => ?_⟩
  obtain ⟨z, hz⟩ := Set.mem_iUnion.mp (hcover (Set.mem_univ y))
  obtain ⟨hS, hdist⟩ := Set.mem_iUnion.mp hz
  refine ⟨⟨z, hS⟩, fun p => ?_⟩
  have hb (x : X) : u x z ≤ u x y + η := by
    have hd : dist (x,z) (x,y) < δ := by
      rw [Prod.dist_eq, dist_self, max_lt_iff]
      exact ⟨hδ, by rw [dist_comm]; exact hdist⟩
    have hh : dist (u x z) (u x y) < η := h hd
    rw [Real.dist_eq, abs_lt] at hh
    linarith
  simpa only [avg_add, avg_const] using p.avg_mono (g := fun x => u x y + η) hb

/-- Either one balanced change has payoff at least `a` against every
test, or one finite random test keeps every balanced change below `b`. -/
theorem compact_game (v : I → X → ℝ) (u : X → Y → ℝ)
    (hu : Continuous (fun z : X × Y => u z.1 z.2)) (hne : ∃ p, Balanced v p)
    {a b : ℝ} (hab : a < b) :
    (∃ p, Balanced v p ∧ ∀ y, a ≤ p.avg (fun x => u x y)) ∨
    ∃ t : RandomElement Y, ∀ p, Balanced v p → p.avg (fun x => t.avg (u x)) ≤ b := by
  apply or_iff_not_imp_left.mpr
  intro hfail
  push Not at hfail
  let η := (b-a)/3
  have hη : 0 < η := by unfold η; linarith
  obtain ⟨S, hfin, htest⟩ := finite_tests u hu hη
  let _ := hfin.fintype
  let score := fun (p : RandomElement X) (i : S) => -p.avg (fun x => u x i)
  let D : Set (S → ℝ) := {z | ∃ p, Balanced v p ∧ z = score p}
  have hn : D.Nonempty := by
    obtain ⟨p, hp⟩ := hne
    exact ⟨score p, p, hp, rfl⟩
  have hconv : Convex ℝ D := by
    rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ c d hc hd hcd
    refine ⟨p.mix q hc hd hcd, hp.mix hq hc hd hcd, ?_⟩
    funext i
    simp only [score, Pi.add_apply, Pi.smul_apply, smul_eq_mul, avg_mix]
    ring
  have hcomp : IsCompact (closure D) := by
    obtain ⟨M, hm⟩ := isCompact_univ.exists_bound_of_continuousOn hu.continuousOn
    apply (isCompact_Icc (a := fun _ : S => -M) (b := fun _ : S => M)).of_isClosed_subset isClosed_closure
    apply closure_minimal _ isClosed_Icc
    rintro _ ⟨p, _, rfl⟩
    have h (x : X) (i : S) : -M ≤ u x i ∧ u x i ≤ M := by
      have h' : ‖u x i‖ ≤ M := hm (x,i) (Set.mem_univ _)
      rwa [Real.norm_eq_abs, abs_le] at h'
    constructor
    · intro i
      have he := p.avg_mono (f := fun x => u x i) (g := fun _ => M) (fun x => (h x i).2)
      rw [avg_const] at he
      exact neg_le_neg he
    · intro i
      have he := p.avg_mono (f := fun _ => -M) (g := fun x => u x i) (fun x => (h x i).1)
      rw [avg_const] at he
      exact neg_le.mp he
  have hcoords : ∀ z ∈ closure D, ∃ i, -b < z i := by
    intro z hz
    obtain ⟨_, ⟨p, hp, rfl⟩, hdist⟩ := Metric.mem_closure_iff.mp hz η hη
    obtain ⟨y, hy⟩ := hfail p hp
    obtain ⟨i, hi⟩ := htest y
    refine ⟨i, ?_⟩
    have hh := lt_of_le_of_lt (dist_le_pi_dist z (score p) i) hdist
    rw [Real.dist_eq, abs_lt] at hh
    unfold score at hh
    unfold η at *
    linarith [hi p]
  obtain ⟨μ, hμ⟩ := exists_mixed_response hcomp hn.closure hconv.closure (-b) hcoords
  let t : RandomElement Y := ⟨S, μ, Subtype.val⟩
  refine ⟨t, fun p hp => ?_⟩
  rw [avg_comm p t u]
  have hx := hμ (score p) (subset_closure (show score p ∈ D from ⟨p, hp, rfl⟩))
  simp only [score, FiniteLaw.mean, mul_neg, sum_neg_distrib] at hx
  exact (neg_lt_neg_iff.mp hx).le

end
end LocallyRamsey.Power

end

/- Adapted from LocallyRamsey.Power.Densities -/
section

/- # Completing a partial random change of measure

The two sides of a pair are indexed by `Bool`. The probability measures
on the two sides may be different. A random change must preserve both
measures in expectation, at each individual vertex.
-/

namespace LocallyRamsey.Power
open Finset RandomElement
open scoped Classical
noncomputable section

namespace RandomElement

variable {X Y V : Type} [Fintype V]

theorem avg_sub (p : RandomElement X) (f g : X → ℝ) :
    p.avg (fun x => f x - g x) = p.avg f - p.avg g := by
  simp only [avg, FiniteLaw.mean, mul_sub, sum_sub_distrib]

theorem avg_neg (p : RandomElement X) (f : X → ℝ) :
    p.avg (fun x => - f x) = -p.avg f := by
  simp only [avg, FiniteLaw.mean, mul_neg, sum_neg_distrib]

theorem avg_mean (p : RandomElement X) (P : FiniteLaw V) (f : X → V → ℝ) :
    p.avg (fun x => P.mean (f x)) = P.mean (fun v => p.avg (fun x => f x v)) := by
  simp only [avg, FiniteLaw.mean, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem avg_le (p : RandomElement X) {f : X → ℝ} {r : ℝ} (h : ∀ x, f x ≤ r) :
    p.avg f ≤ r := (p.avg_mono h).trans_eq (p.avg_const r)

theorem le_avg (p : RandomElement X) {f : X → ℝ} {r : ℝ} (h : ∀ x, r ≤ f x) :
    r ≤ p.avg f := (p.avg_const r).symm.trans_le (p.avg_mono h)

/-- Complete the weights by giving the remaining mass to one outcome. -/
def extend (p : RandomElement X) (w : X → ℝ) (hw : ∀ x, 0 ≤ w x)
    (hm : p.avg w ≤ 1) (f : X → Y) (z : Y) : RandomElement Y where
  Ω := Option p.Ω
  value := fun i => Option.elim i z (fun j => f (p.value j))
  law := {
    prob := fun i => Option.elim i (1-p.avg w) (fun j => p.law.prob j * w (p.value j))
    nonneg := by
      rintro (_|i)
      · exact sub_nonneg.mpr hm
      · exact mul_nonneg (p.law.nonneg i) (hw _)
    total := by
      rw [Fintype.sum_option]
      change (1 - p.avg w) + p.avg w = 1
      ring
  }

theorem avg_extend (p : RandomElement X) (w : X → ℝ) (hw : ∀ x, 0 ≤ w x)
    (hm : p.avg w ≤ 1) (f : X → Y) (z : Y) (g : Y → ℝ) :
    (p.extend w hw hm f z).avg g =
      (1-p.avg w) * g z + p.avg (fun x => w x * g (f x)) := by
  change (∑ i : Option p.Ω, Option.elim i (1 - p.avg w) (fun j => p.law.prob j * w (p.value j)) *
    g (Option.elim i z (fun j => f (p.value j)))) = _
  rw [Fintype.sum_option]
  simp [avg, FiniteLaw.mean, mul_assoc]

def image (p : RandomElement X) (f : X → Y) : RandomElement Y where
  Ω := p.Ω
  law := p.law
  value := f ∘ p.value

@[simp] theorem avg_image (p : RandomElement X) (f : X → Y) (g : Y → ℝ) :
    (p.image f).avg g = p.avg (fun x => g (f x)) := rfl

end RandomElement

variable {V X : Type} [Fintype V]

abbrev PairVector (V : Type) := Bool → V → ℝ

def densities (P : Bool → FiniteLaw V) (R : ℝ) : Set (PairVector V) :=
  Set.Icc 0 (fun _ _ => R) ∩ {f | ∀ i, (P i).mean (f i) = 1}

abbrev Density (P : Bool → FiniteLaw V) (R : ℝ) := ↥(densities P R)

instance densityCompact (P : Bool → FiniteLaw V) (R : ℝ) : CompactSpace (Density P R) := by
  apply isCompact_iff_compactSpace.mp
  apply isCompact_Icc.inter_right
  simp only [Set.ofPred_forall]
  apply isClosed_iInter
  intro i
  apply isClosed_eq _ continuous_const
  unfold FiniteLaw.mean
  fun_prop

variable {P : Bool → FiniteLaw V} {R : ℝ}

theorem dens_nonneg (f : Density P R) (i : Bool) (v : V) : 0 ≤ f.val i v :=
  f.property.1.1 i v

theorem dens_le (f : Density P R) (i : Bool) (v : V) : f.val i v ≤ R :=
  f.property.1.2 i v

theorem dens_mean (f : Density P R) (i : Bool) : (P i).mean (f.val i) = 1 :=
  f.property.2 i

def unitDensity (P : Bool → FiniteLaw V) (hR : 1 ≤ R) : Density P R :=
  ⟨fun _ _ => 1, ⟨fun _ _ => zero_le_one, fun _ _ => hR⟩, fun i => (P i).mean_const _⟩

def coordinate (p : Bool × V) (f : Density P R) := f.val p.1 p.2

abbrev Preserves (a : RandomElement (Density P R)) := Balanced coordinate a

theorem exists_preserving (P : Bool → FiniteLaw V) (hR : 1 ≤ R) :
    ∃ a : RandomElement (Density P R), Preserves a := by
  exact ⟨pureChoice (unitDensity P hR), fun i => (avg_pure _ _).trans rfl⟩

/-- If the assigned weights leave mass `γ`, the residual density is
the pointwise deficit divided by `γ`. This is bounded by `1/γ`. -/
theorem complete_change (p : RandomElement X) (w : X → ℝ) (f : X → Density P R)
    (hw : ∀ x, 0 ≤ w x) (hγ : 0 < 1 - p.avg w) (hR : 1 ≤ R * (1 - p.avg w))
    (hcap : ∀ i v, p.avg (fun x => w x * (f x).val i v) ≤ 1) :
    ∃ a : RandomElement (Density P R), Preserves a ∧
      ∀ g : Density P R → ℝ, (∀ z, 0 ≤ g z) → (∀ z, g z ≤ 1) →
        p.avg (fun x => w x * g (f x)) ≤ a.avg g ∧
        a.avg g ≤ 1 - p.avg w + p.avg (fun x => w x * g (f x)) := by
  let u := fun i v => p.avg (fun x => w x * (f x).val i v)
  let γ := 1 - p.avg w
  have hu (i : Bool) : (P i).mean (u i) = p.avg w := by
    unfold u
    rw [← avg_mean p (P i) (fun x v => w x * (f x).val i v)]
    simp_rw [FiniteLaw.mean_mul_const, dens_mean, mul_one]
  let z : PairVector V := fun i v => (1 - u i v) / γ
  have hz : z ∈ densities P R := by
    refine ⟨⟨fun i v => div_nonneg (sub_nonneg.mpr (hcap i v)) hγ.le, ?_⟩, ?_⟩
    · intro i v
      have hn : 0 ≤ u i v := p.le_avg (fun x => mul_nonneg (hw x) (dens_nonneg _ _ _))
      exact (div_le_iff₀ hγ).mpr ((sub_le_self _ hn).trans hR)
    · intro i
      have he : z i = fun v => γ⁻¹ * (1 + -1 * u i v) := by
        funext v; unfold z; ring
      rw [he, FiniteLaw.mean_mul_const, FiniteLaw.mean_add, FiniteLaw.mean_const,
        FiniteLaw.mean_mul_const, hu, neg_one_mul, ← sub_eq_add_neg]
      exact inv_mul_cancel₀ hγ.ne'
  let g : Density P R := ⟨z, hz⟩
  refine ⟨p.extend w hw (by linarith) f g, ?_, ?_⟩
  · intro i
    rw [avg_extend]
    change γ * ((1-u i.1 i.2) / γ) + u i.1 i.2 = 1
    rw [mul_div_cancel₀ _ hγ.ne']
    ring
  · intro G h₀ h₁
    rw [avg_extend]
    exact ⟨le_add_of_nonneg_left (mul_nonneg hγ.le (h₀ g)),
      add_le_add_left (mul_le_of_le_one_right hγ.le (h₁ g)) _⟩

end
end LocallyRamsey.Power

end

/- Modified local definitions -/
section

namespace LocallyRamsey

/-- A one-sided local condition. A clique in the complement is an independent set. -/
def Forces {V : Type} (G : SimpleGraph V) (m r : ℕ) : Prop :=
  ∀ A : Finset V, A.card = m → ∃ K ⊆ A, G.IsNClique r K

theorem Forces.mono {V : Type} {G : SimpleGraph V} {m m' r : ℕ}
    (h : Forces G m r) (hm : m ≤ m') : Forces G m' r := by
  intro A hA
  obtain ⟨T, hT, hcard⟩ := Finset.exists_subset_card_eq (s := A) (hA ▸ hm)
  obtain ⟨K, hk, hcl⟩ := h T hcard
  exact ⟨K, hk.trans hT, hcl⟩

/-- Use the natural logarithm of the Formal Conjectures question throughout. -/
noncomputable def target (n : ℕ) : ℕ := ⌈Real.log (n : ℝ)⌉₊

end LocallyRamsey

end

/- Adapted from LocallyRamsey.Short.Pattern -/
section

namespace LocallyRamsey.Short
open Finset Real Power
open scoped Classical
noncomputable section

variable {V I : Type} {G : SimpleGraph V}

/-- We only need test functions taking values in the closed unit interval. -/
def UnitTest (f : V → ℝ) := ∀ x, 0 ≤ f x ∧ f x ≤ 1

def restrict (G : SimpleGraph V) (f : V → ℝ) (y x : V) : ℝ :=
  if G.Adj x y then f x else 0

theorem UnitTest.restrict {f : V → ℝ} (hf : UnitTest f) (G : SimpleGraph V) (y : V) :
    UnitTest (Short.restrict G f y) := by
  intro x
  unfold Short.restrict
  split
  · exact hf x
  · norm_num

/-- A pattern receives score one whenever the prescribed vertices are assigned weight one. -/
def Witness (F : (V → ℝ) → ℝ) (K : Finset V) :=
  ∀ f, UnitTest f → (∀ x ∈ K, f x = 1) → F f = 1

variable [Fintype I]

/-- A set of vertices together with one score for each possible pattern.
The invariant counts patterns common to all the tests covering a given clique. -/
structure Frame (G : SimpleGraph V) (I : Type) [Fintype I] where
  vertices : Finset V
  score : I → (V → ℝ) → ℝ
  unit : ∀ i f, UnitTest f → 0 ≤ score i f ∧ score i f ≤ 1
  covers : ∀ K ⊆ vertices, G.IsClique (K : Set V) →
    K.card ≤ ∑ i, if Witness (score i) K then 1 else 0

def leaf (G : SimpleGraph V) (x : V) : Frame G Unit where
  vertices := {x}
  score := fun _ f => f x
  unit := fun _ _ hf => hf x
  covers := by
    intro K hs _
    by_cases h : x ∈ K
    · have e : K = {x} := Subset.antisymm hs (singleton_subset_iff.mpr h)
      have hw : Witness (fun f => f x) K := fun _ _ ht => ht x h
      simp [hw, show K.card = 1 by rw [e, card_singleton]]
    · have e : K = ∅ := eq_empty_of_forall_notMem fun y hy =>
        h ((mem_singleton.mp (hs hy)) ▸ hy)
      rw [e, card_empty]
      exact Nat.zero_le _

def rightTest (L : Frame G I) (i : I) (f : V → ℝ) (y : V) : ℝ :=
  f y * L.score i (restrict G f y)

theorem unit_right (L : Frame G I) (i : I) {f : V → ℝ} (hf : UnitTest f) :
    UnitTest (rightTest L i f) := by
  intro y
  have h := L.unit i _ (hf.restrict G y)
  exact ⟨mul_nonneg (hf y).1 h.1, by simpa [rightTest] using mul_le_mul (hf y).2 h.2 h.1 zero_le_one⟩

/-- One selected child gives a maximum. For two children, evaluate the left
test in the neighbourhood of each right vertex before taking a square root. -/
def joinScore (L R : Frame G I) (i : I) (b : Bool) (f : V → ℝ) : ℝ :=
  if b then min (L.score i f) √(R.score i (rightTest L i f)) else max (L.score i f) (R.score i f)

theorem join_unit (L R : Frame G I) (i : I) (b : Bool) (f : V → ℝ) (hf : UnitTest f) :
    0 ≤ joinScore L R i b f ∧ joinScore L R i b f ≤ 1 := by
  cases b
  · exact ⟨le_max_of_le_left (L.unit i f hf).1, max_le (L.unit i f hf).2 (R.unit i f hf).2⟩
  · exact ⟨le_min (L.unit i f hf).1 (sqrt_nonneg _), min_le_of_left_le (L.unit i f hf).2⟩

theorem join_covers (L R : Frame G I) (K : Finset V) (hs : K ⊆ L.vertices ∪ R.vertices)
    (hK : G.IsClique (K : Set V)) :
    K.card ≤ ∑ j : I × Bool, if Witness (joinScore L R j.1 j.2) K then 1 else 0 := by
  let A := K ∩ L.vertices
  let B := K \ L.vertices
  have ha : A ⊆ K := inter_subset_left
  have hb : B ⊆ K := sdiff_subset
  have hb' : B ⊆ R.vertices := fun x hx =>
    (mem_union.mp (hs (hb hx))).resolve_left (mem_sdiff.mp hx).2
  have ca := L.covers A inter_subset_right (hK.subset (coe_subset.mpr ha))
  have cb := R.covers B hb' (hK.subset (coe_subset.mpr hb))
  have ce : K.card = A.card + B.card := (card_inter_add_card_sdiff K L.vertices).symm
  rw [ce, Fintype.sum_prod_type]
  refine (Nat.add_le_add ca cb).trans ?_
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro i _
  have one : Witness (L.score i) A ∨ Witness (R.score i) B →
      Witness (joinScore L R i false) K := by
    intro h f hf ht
    refine le_antisymm (join_unit L R i false f hf).2 ?_
    change 1 ≤ max _ _
    rcases h with h|h
    · exact le_max_of_le_left (h f hf fun x hx => ht x (ha hx)).ge
    · exact le_max_of_le_right (h f hf fun x hx => ht x (hb hx)).ge
  have both : Witness (L.score i) A → Witness (R.score i) B →
      Witness (joinScore L R i true) K := by
    intro l r f hf ht
    have he : R.score i (rightTest L i f) = 1 := by
      apply r _ (unit_right L i hf)
      intro y hy
      unfold rightTest
      rw [ht y (hb hy), one_mul]
      apply l _ (hf.restrict G y)
      intro x hx
      have hne : x ≠ y := fun he => (mem_sdiff.mp hy).2 (he ▸ (mem_inter.mp hx).2)
      exact (if_pos (hK (ha hx) (hb hy) hne)).trans (ht x (ha hx))
    have hl := l f hf fun x hx => ht x (ha hx)
    simp [joinScore, he, hl]
  rw [Fintype.sum_bool]
  split_ifs <;> first | omega | grind

def join (L R : Frame G I) : Frame G (I × Bool) where
  vertices := L.vertices ∪ R.vertices
  score := fun j => joinScore L R j.1 j.2
  unit := fun j => join_unit L R j.1 j.2
  covers := join_covers L R

end
end LocallyRamsey.Short

end

/- Adapted from LocallyRamsey.Short.Distribution -/
section

namespace LocallyRamsey.Short
open Finset Real Power
open scoped Classical
noncomputable section

variable {X Y : Type} {I V : Type} [Fintype I] [Fintype V] {G : SimpleGraph V}

/-- Conditional sampling, allowing a different finite space at each outcome. -/
def draw (p : RandomElement X) (q : X → RandomElement Y) : RandomElement Y where
  Ω := Σ i : p.Ω, (q (p.value i)).Ω
  value ij := (q (p.value ij.1)).value ij.2
  law := {
    prob := fun ij => p.law.prob ij.1 * (q (p.value ij.1)).law.prob ij.2
    nonneg := fun ij => mul_nonneg (p.law.nonneg _) ((q _).law.nonneg _)
    total := by
      rw [Fintype.sum_sigma]
      apply Eq.trans _ p.law.total
      apply sum_congr rfl
      intro i _
      change (∑ j, p.law.prob i * (q (p.value i)).law.prob j) = _
      rw [← mul_sum, (q (p.value i)).law.total, mul_one]
  }

theorem avg_draw (p : RandomElement X) (q : X → RandomElement Y) (f : Y → ℝ) :
    (draw p q).avg f = p.avg fun x => (q x).avg f := by
  unfold RandomElement.avg FiniteLaw.mean
  change (∑ ij : Σ i : p.Ω, (q (p.value i)).Ω, (p.law.prob ij.1 * (q (p.value ij.1)).law.prob ij.2) * f ((q (p.value ij.1)).value ij.2)) = _
  rw [Fintype.sum_sigma]
  simp only [mul_sum, mul_assoc]

omit [Fintype I] in
theorem avg_sum (p : RandomElement X) (S : Finset I) (f : I → X → ℝ) :
    p.avg (fun x => ∑ i ∈ S, f i x) = ∑ i ∈ S, p.avg (f i) :=
  p.law.mean_sum S fun i j => f i (p.value j)

theorem avg_sqrt (p : RandomElement X) (f : X → ℝ) (hn : ∀ x, 0 ≤ f x) :
    p.avg (fun x => √(f x)) ≤ √(p.avg f) := by
  have h := p.law.sq_mean_le_mean_sq (fun i => √(f (p.value i)))
  simp only [sq_sqrt (hn _)] at h
  exact (le_sqrt (p.le_avg (fun _ => sqrt_nonneg _)) (p.le_avg hn)).mpr h

def twins (p : RandomElement (Frame G I)) : RandomElement (Frame G (I × Bool)) :=
  draw p fun L => p.image (join L)

omit [Fintype V] in
theorem twins_avg (p : RandomElement (Frame G I)) (f : Frame G (I × Bool) → ℝ) :
    (twins p).avg f = p.avg fun L => p.avg fun R => f (join L R) := by
  rw [twins, avg_draw]
  rfl

def edge (G : SimpleGraph V) (P : FiniteLaw V) (f : V → ℝ) :=
  P.mean (fun y => f y * P.mean (restrict G f y))

theorem edge_nonneg (G : SimpleGraph V) (P : FiniteLaw V) {f : V → ℝ} (hf : UnitTest f) :
    0 ≤ edge G P f :=
  P.mean_nonneg fun y => mul_nonneg (hf y).1
    (P.mean_nonneg fun x => (hf.restrict G y x).1)

/-- The part of Lemma 2 used in the tree. Working with weights bounded by
one absorbs the normalization of each test into an additive error. -/
def ChangeAt (P : FiniteLaw V) (B : ℝ) :=
  {Q : FiniteLaw V // ∀ x, Q.prob x ≤ B * P.prob x}

structure Rule (G : SimpleGraph V) (P : FiniteLaw V) (B η t : ℝ) where
  law : RandomElement (ChangeAt P B)
  mean : ∀ x, law.avg (fun Q => Q.val.prob x) = P.prob x
  small : ∀ f, UnitTest f →
    law.avg (fun Q => √(edge G Q.val f)) ≤ η * P.mean f + exp (-t)

theorem Rule.avg_test {P : FiniteLaw V} {B η t : ℝ} (r : Rule G P B η t) (f : V → ℝ) :
    r.law.avg (fun Q => Q.val.mean f) = P.mean f := by
  simp only [RandomElement.avg, FiniteLaw.mean, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  rw [← r.mean x]
  simp only [RandomElement.avg, FiniteLaw.mean, sum_mul, mul_assoc]

def error (t : ℝ) (j : ℕ) : ℝ := exp (-t / 2^j)

theorem error_succ (t : ℝ) (j : ℕ) : error t j = error t (j+1) ^ 2 := by
  unfold error
  rw [sq, ← exp_add, pow_succ]
  congr 1
  ring

theorem error_mono {t : ℝ} (ht : 0 ≤ t) {j k : ℕ} (h : j ≤ k) :
    error t j ≤ error t k := by
  unfold error
  rw [exp_le_exp, neg_div, neg_div, neg_le_neg_iff]
  exact div_le_div_of_nonneg_left ht (by positivity) (pow_le_pow_right₀ (by norm_num) h)

end
end LocallyRamsey.Short

end

/- Adapted from LocallyRamsey.Short.Peel -/
section

namespace LocallyRamsey.Short
open Finset Real Power
open scoped Classical
noncomputable section

open RandomElement

variable {V : Type} [Fintype V]

def Dominated (Q P : FiniteLaw V) (B : ℝ) := ∀ x, Q.prob x ≤ B * P.prob x

theorem Dominated.trans {Q P R : FiniteLaw V} {a b : ℝ}
    (h : Dominated Q P a) (g : Dominated P R b) (ha : 0 ≤ a) :
    Dominated Q R (a*b) := by
  intro x
  rw [mul_assoc]
  exact (h x).trans (mul_le_mul_of_nonneg_left (g x) ha)

theorem Dominated.mono {Q P : FiniteLaw V} {a b : ℝ}
    (h : Dominated Q P a) (he : a ≤ b) : Dominated Q P b :=
  fun x => (h x).trans (mul_le_mul_of_nonneg_right he (P.nonneg x))

def Centered (p : RandomElement (FiniteLaw V)) (P : FiniteLaw V) :=
  ∀ x, p.avg (fun Q => Q.prob x) = P.prob x

def Within (p : RandomElement (FiniteLaw V)) (P : FiniteLaw V) (B : ℝ) :=
  ∀ i, Dominated (p.value i) P B

/-- If every decomposition of P has high average cost, one remainder
has nonnegative cost under every further bounded change of law. -/
theorem peel (P : FiniteLaw V) (F : FiniteLaw V → ℝ) {B L A c : ℝ}
    (hc : 0 < c) (ha : 1 ≤ A) (hl : 2 ≤ L) (hb : L*A ≤ B)
    (bd : ∀ Q, F Q ≤ c*A)
    (hard : ∀ p, Centered p P → Within p P B → c ≤ p.avg F) :
    ∃ R : FiniteLaw V, Dominated R P A ∧ ∀ Q : FiniteLaw V, Dominated Q R L → 0 ≤ F Q := by
  by_contra! hf
  have la : 0 < L := by linarith
  have aa : 0 < A := by linarith
  have ab : 2*A ≤ B := by linarith [mul_le_mul_of_nonneg_right hl aa.le]
  let e := L⁻¹
  have he : 0 < e := inv_pos.mpr la
  have he' : e ≤ 1/2 := by rw [show e = 1/L from (one_div L).symm]; gcongr
  have he1 : 0 < 1-e := by linarith
  let Good := fun (s : ℝ) (R : FiniteLaw V) =>
    0 < s ∧ (∀ x, s * R.prob x ≤ P.prob x) ∧ Dominated R P B ∧
    ∀ p, Centered p R → Within p P B → c ≤ s * p.avg F
  have low (s : ℝ) (R : FiniteLaw V) (h : Good s R) : 1 ≤ s*A := by
    have h' := h.2.2.2 (pureChoice R) (fun x => avg_pure R _) (fun _ => h.2.2.1)
    rw [avg_pure] at h'
    apply le_of_mul_le_mul_left _ hc
    linarith only [h', mul_le_mul_of_nonneg_left (bd R) h.1.le]
  have iter (j : ℕ) : ∃ s R, Good s R ∧ s*A ≤ A - j*e := by
    induction j with
    | zero =>
      refine ⟨1,P,⟨zero_lt_one, fun _ => by simp, fun x =>
        le_mul_of_one_le_left (P.nonneg x) (by linarith), ?_⟩, by simp⟩
      intro p hp hp'
      rw [one_mul]
      exact hard p hp hp'
    | succ j ih =>
      obtain ⟨s,R,g,h⟩ := ih
      have hs := g.1
      have hsA := low s R g
      have hr : Dominated R P A := by
        intro x
        apply le_of_mul_le_mul_left _ hs
        linarith only [g.2.1 x, mul_le_mul_of_nonneg_right hsA (P.nonneg x)]
      obtain ⟨Q,hq,hfQ⟩ := hf R hr
      have qle (x : V) : e * Q.prob x ≤ R.prob x := by
        rw [show e = L⁻¹ from rfl, inv_mul_le_iff₀ la]
        exact hq x
      let D : FiniteLaw V := {
        prob := fun x => (R.prob x - e * Q.prob x) / (1-e)
        nonneg := fun x => div_nonneg (sub_nonneg.mpr (qle x)) he1.le
        total := by
          rw [← sum_div, sum_sub_distrib, ← mul_sum, R.total, Q.total, mul_one, div_self he1.ne']
      }
      have hd (x : V) : (1-e)*D.prob x = R.prob x - e * Q.prob x :=
        mul_div_cancel₀ _ he1.ne'
      have hd' (x : V) : (1-e) * D.prob x ≤ R.prob x :=
        (hd x).le.trans (sub_le_self _ (mul_nonneg he.le (Q.nonneg x)))
      refine ⟨s*(1-e), D, ⟨mul_pos hs he1, ?_, ?_, ?_⟩, ?_⟩
      · intro x
        rw [mul_assoc]
        exact (mul_le_mul_of_nonneg_left (hd' x) hs.le).trans (g.2.1 x)
      · intro x
        linarith only [mul_le_mul_of_nonneg_right he' (D.nonneg x), hd' x, hr x,
          mul_le_mul_of_nonneg_right ab (P.nonneg x)]
      · intro p hp hp'
        let m := mix (pureChoice Q) p he.le he1.le (by ring)
        have hm : Centered m R := by
          intro x
          unfold m
          rw [avg_mix, avg_pure, hp x, hd x]
          ring
        have hw : Within m P B := by
          rintro (i|i)
          · exact (hq.trans hr la.le).mono hb
          · exact hp' i
        have h' := g.2.2.2 m hm hw
        unfold m at h'
        rw [avg_mix, avg_pure] at h'
        linarith only [h', mul_neg_of_pos_of_neg (mul_pos hs he) hfQ]
      · push_cast
        linarith only [h, mul_le_mul_of_nonneg_left hsA he.le]
  obtain ⟨j,hj⟩ := exists_nat_gt (A/e)
  obtain ⟨s,R,g,h⟩ := iter j
  linarith only [low s R g, h, (div_lt_iff₀ he).mp hj]

end
end LocallyRamsey.Short

end

/- Adapted from LocallyRamsey.Short.Dual -/
section

namespace LocallyRamsey.Short
open Finset Real Power
open scoped Classical
noncomputable section

open RandomElement
variable {V : Type} [Fintype V] {G : SimpleGraph V} {P : FiniteLaw V} {B η t : ℝ}

/-- The compact spaces of allowed measures and of tests. Adding one to
a test makes the pointwise normalization strictly positive everywhere. -/
def actions (P : FiniteLaw V) (B : ℝ) : Set (V → ℝ) :=
  Set.Icc 0 (fun x => B * P.prob x) ∩ {u | ∑ x, u x = 1}

def tests (P : FiniteLaw V) (T : ℝ) : Set (V → ℝ) :=
  Set.Icc 1 (fun _ => T) ∩ {f | P.mean f ≤ 2}

abbrev Action (P : FiniteLaw V) (B : ℝ) := ↥(actions P B)
abbrev Test (P : FiniteLaw V) (T : ℝ) := ↥(tests P T)

instance (P : FiniteLaw V) (B : ℝ) : CompactSpace (Action P B) := by
  apply isCompact_iff_compactSpace.mp
  exact isCompact_Icc.inter_right (isClosed_eq (by fun_prop) continuous_const)

instance (P : FiniteLaw V) (T : ℝ) : CompactSpace (Test P T) := by
  apply isCompact_iff_compactSpace.mp
  apply isCompact_Icc.inter_right
  apply isClosed_le _ continuous_const
  unfold FiniteLaw.mean
  fun_prop

def actionLaw (a : Action P B) : FiniteLaw V := ⟨a.val, a.property.1.1, a.property.2⟩

def actionAt (a : Action P B) : ChangeAt P B := ⟨actionLaw a, a.property.1.2⟩

def feature (P : FiniteLaw V) (B : ℝ) (x : V) (a : Action P B) :=
  a.val x + (1 - P.prob x)

theorem balanced_iff (p : RandomElement (Action P B)) :
    Balanced (feature P B) p ↔ ∀ x, p.avg (fun a => a.val x) = P.prob x := by
  unfold RandomElement.Balanced feature
  simp_rw [avg_add, avg_const]
  exact forall_congr' fun _ => by constructor <;> intro h <;> linarith

def reward (G : SimpleGraph V) {T : ℝ} (a : Action P B) (f : Test P T) :=
  -√(edge G (actionLaw a) f.val)

theorem continuous_reward (G : SimpleGraph V) (P : FiniteLaw V) (B T : ℝ) :
    Continuous (fun z : Action P B × Test P T => reward G z.1 z.2) := by
  unfold reward edge FiniteLaw.mean restrict
  simp only [actionLaw]
  apply Continuous.neg
  apply Continuous.sqrt
  apply continuous_finsetSum
  intro y _
  have h1 (x : V) : Continuous (fun z : Action P B × Test P T => z.1.val x) :=
    (continuous_apply x).comp (continuous_subtype_val.comp continuous_fst)
  have h2 (x : V) : Continuous (fun z : Action P B × Test P T => z.2.val x) :=
    (continuous_apply x).comp (continuous_subtype_val.comp continuous_snd)
  apply Continuous.mul (h1 y)
  apply Continuous.mul (h2 y)
  apply continuous_finsetSum
  intro x _
  apply Continuous.mul (h1 x)
  split
  · exact h2 x
  · exact continuous_const

theorem edge_upper (G : SimpleGraph V) (Q : FiniteLaw V) {f : V → ℝ}
    (hf : ∀ x, 0 ≤ f x) : √(edge G Q f) ≤ Q.mean f := by
  apply (sqrt_le_iff).mpr
  refine ⟨Q.mean_nonneg hf, ?_⟩
  unfold edge
  rw [sq]
  have eq : Q.mean f * Q.mean f = Q.mean (fun y => f y * Q.mean f) := by
    simp only [FiniteLaw.mean, sum_mul, mul_assoc]
  rw [eq]
  apply Q.mean_mono
  intro y
  apply mul_le_mul_of_nonneg_left _ (hf y)
  apply Q.mean_mono
  intro x
  unfold restrict
  split <;> simp [hf x]

theorem edge_compare (G : SimpleGraph V) (Q : FiniteLaw V) {f g : V → ℝ} {c : ℝ}
    (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x) (hc : 0 ≤ c)
    (h : ∀ x, f x ≤ c * g x) :
    √(edge G Q f) ≤ c * √(edge G Q g) := by
  rw [← sqrt_sq hc, ← sqrt_mul (sq_nonneg c)]
  apply sqrt_le_sqrt
  unfold edge
  rw [← Q.mean_mul_const]
  apply Q.mean_mono
  intro y
  rw [sq, mul_mul_mul_comm, ← Q.mean_mul_const c]
  apply mul_le_mul (h y) _ _ (mul_nonneg hc (hg y))
  · apply Q.mean_mono
    intro x
    unfold restrict
    split
    · exact h x
    · simp
  · apply Q.mean_nonneg
    intro x
    unfold restrict
    split <;> simp [hf x]

theorem rule_of_game (hη : η ≤ 1) (p : RandomElement (Action P B))
    (hp : Balanced (feature P B) p)
    (hs : ∀ g : Test P (1 + exp t), -η ≤ p.avg fun a => reward G a g) :
    Nonempty (Rule G P B η t) := by
  refine ⟨p.image actionAt, (balanced_iff p).mp hp, ?_⟩
  intro f hf
  let c := P.mean f + exp (-t)
  have h0 := P.mean_nonneg (X := f) fun x => (hf x).1
  have hc : 0 < c := add_pos_of_nonneg_of_pos h0 (exp_pos _)
  let g : Test P (1 + exp t) := ⟨fun x => 1 + c⁻¹ * f x, by
    refine ⟨⟨fun x => le_add_of_nonneg_right (mul_nonneg (by positivity) (hf x).1), ?_⟩, ?_⟩
    · intro x
      apply add_le_add_right
      apply (mul_le_of_le_one_right (inv_nonneg.mpr hc.le) (hf x).2).trans
      have hh := one_div_le_one_div_of_le (exp_pos (-t)) (le_add_of_nonneg_left h0)
      simpa only [c, one_div, exp_neg, inv_inv] using hh
    · change P.mean (fun x => 1 + c⁻¹ * f x) ≤ 2
      rw [FiniteLaw.mean_add, FiniteLaw.mean_const, FiniteLaw.mean_mul_const]
      have ht : c⁻¹ * P.mean f ≤ 1 := (inv_mul_le_iff₀ hc).mpr
        (by rw [mul_one]; exact le_add_of_nonneg_right (exp_pos _).le)
      linarith⟩
  have hsg := hs g
  unfold reward at hsg
  rw [avg_neg, neg_le_neg_iff] at hsg
  rw [avg_image]
  apply (p.avg_mono (g := fun a => c * √(edge G (actionLaw a) g.val)) (fun a =>
    edge_compare G (actionLaw a) (fun x => (hf x).1)
      (fun x => zero_le_one.trans (g.property.1.1 x)) hc.le (fun x => by
        change f x ≤ c * (1 + c⁻¹ * f x)
        rw [mul_add, mul_one, ← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul]
        exact le_add_of_nonneg_left hc.le))).trans
  rw [avg_mul]
  apply (mul_le_mul_of_nonneg_left hsg hc.le).trans
  unfold c
  linarith only [mul_le_of_le_one_left (exp_pos (-t)).le hη]

end
end LocallyRamsey.Short

end

/- Adapted from LocallyRamsey.Short.Hard -/
section

namespace LocallyRamsey.Short
open Finset Real Power
open scoped Classical
noncomputable section

open RandomElement
variable {V : Type} [Fintype V] {G : SimpleGraph V} {P : FiniteLaw V} {T B η t : ℝ}

def cost (G : SimpleGraph V) (p : RandomElement (Test P T)) (Q : FiniteLaw V) :=
  p.avg fun g => √(edge G Q g.val)

def bar (p : RandomElement (Test P T)) (x : V) := p.avg (fun g => g.val x)

theorem bar_bounds (p : RandomElement (Test P T)) (x : V) : 1 ≤ bar p x ∧ bar p x ≤ T :=
  ⟨p.le_avg fun g => g.property.1.1 x, p.avg_le fun g => g.property.1.2 x⟩

theorem bar_mean (p : RandomElement (Test P T)) : P.mean (bar p) ≤ 2 := by
  rw [show P.mean (bar p) = p.avg (fun g => P.mean g.val) from
    (avg_mean p P fun g => g.val).symm]
  exact p.avg_le fun g => g.property.2

theorem cost_bound (G : SimpleGraph V) (p : RandomElement (Test P T)) (Q : FiniteLaw V) :
    cost G p Q ≤ Q.mean (bar p) := by
  rw [show Q.mean (bar p) = p.avg (fun g => Q.mean g.val) from
    (avg_mean p Q fun g => g.val).symm]
  exact p.avg_mono fun g => edge_upper G Q fun x => zero_le_one.trans (g.property.1.1 x)

theorem centered_mean (p : RandomElement (FiniteLaw V)) (hp : Centered p P) (f : V → ℝ) :
    p.avg (fun Q => Q.mean f) = P.mean f := by
  simp only [RandomElement.avg, FiniteLaw.mean, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  rw [← hp x]
  simp only [RandomElement.avg, FiniteLaw.mean, sum_mul, mul_assoc]

theorem dual_law (hB : 1 ≤ B) (he : 0 < η) (he' : η ≤ 1)
    (fail : ¬ Nonempty (Rule G P B η t)) :
    ∃ p : RandomElement (Test P (1+exp t)),
      ∀ q, Centered q P → Within q P B → η/2 ≤ q.avg (cost G p) := by
  let u : Action P B := ⟨P.prob, ⟨P.nonneg, fun x =>
    le_mul_of_one_le_left (P.nonneg x) hB⟩, P.total⟩
  have hn : ∃ p, RandomElement.Balanced (feature P B) p :=
    ⟨pureChoice u, (balanced_iff _).mpr (fun x => avg_pure u _)⟩
  rcases compact_game (feature P B) (reward G) (continuous_reward G P B (1+exp t)) hn
    (show -η < -(η/2) by linarith) with ⟨q,hq,h⟩|⟨p,hp⟩
  · exact (fail (rule_of_game he' q hq h)).elim
  refine ⟨p, ?_⟩
  intro q hq hq'
  let q' : RandomElement (Action P B) := {
    Ω := q.Ω
    law := q.law
    value := fun i => ⟨(q.value i).prob, ⟨(q.value i).nonneg,hq' i⟩,(q.value i).total⟩
  }
  have h := hp q' ((balanced_iff _).mpr hq)
  unfold reward at h
  simp_rw [avg_neg, neg_le_neg_iff] at h
  exact h

/-- A common domain on which the weighted edge score is large for
every distribution below the new density cap. -/
theorem hard_domain {L A : ℝ} (hB : 1 ≤ B) (he : 0 < η) (he' : η ≤ 1)
    (ha : 1 ≤ A) (hl : 2 ≤ L) (hb : L*A ≤ B) (hta : 1+exp t ≤ η/4 * A)
    (fail : ¬ Nonempty (Rule G P B η t)) :
    ∃ (p : RandomElement (Test P (1+exp t))) (R : FiniteLaw V), Dominated R P A ∧
      ∀ Q : FiniteLaw V, Dominated Q R L → η/8 * Q.mean (bar p) ≤ cost G p Q := by
  obtain ⟨p,hp⟩ := dual_law hB he he' fail
  let F (Q : FiniteLaw V) := cost G p Q - η/8 * Q.mean (bar p)
  have bd (Q : FiniteLaw V) : F Q ≤ η/4 * A := by
    have hn : 0 ≤ Q.mean (bar p) :=
      Q.mean_nonneg fun x => zero_le_one.trans (bar_bounds p x).1
    have hu : Q.mean (bar p) ≤ 1 + exp t :=
      (Q.mean_mono (fun x => (bar_bounds p x).2)).trans_eq (Q.mean_const _)
    unfold F
    linarith only [cost_bound G p Q, hu, hta, mul_nonneg he.le hn]
  have hh (q : RandomElement (FiniteLaw V)) (hq : Centered q P) (h' : Within q P B) :
      η/4 ≤ q.avg F := by
    unfold F
    rw [avg_sub, avg_mul, centered_mean q hq]
    linarith only [hp q hq h', mul_le_mul_of_nonneg_left (bar_mean p) he.le]
  obtain ⟨R,hR,hr⟩ := peel P F (by positivity) ha hl hb bd hh
  exact ⟨p,R,hR,fun Q hQ => sub_nonneg.mp (hr Q hQ)⟩

end
end LocallyRamsey.Short

end

/- Adapted from LocallyRamsey.Short.Signals -/
section

namespace LocallyRamsey.Short
open Finset Real Power
open scoped Classical
noncomputable section

variable {V Z : Type} [Fintype V] [Fintype Z] {G : SimpleGraph V}
  {P Q : FiniteLaw V} {T B L : ℝ}

theorem mean_comm {Y : Type} [Fintype Y] (P : FiniteLaw V) (q : FiniteLaw Y) (f : V → Y → ℝ) :
    P.mean (fun x => q.mean (f x)) = q.mean (fun y => P.mean fun x => f x y) := by
  simp only [FiniteLaw.mean, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem mean_mass (P : FiniteLaw V) {f : V → ℝ} {a b : ℝ} (h : ∀ x, a ≤ f x ∧ f x ≤ b) :
    a ≤ P.mean f ∧ P.mean f ≤ b :=
  ⟨(P.mean_const a).symm.trans_le (P.mean_mono fun x => (h x).1),
   (P.mean_mono fun x => (h x).2).trans_eq (P.mean_const b)⟩

def reweight (P : FiniteLaw V) (f : V → ℝ) (h : ∀ x, 0 < f x)
    (hm : 0 < P.mean f) : FiniteLaw V where
  prob := fun x => P.prob x * f x / P.mean f
  nonneg := fun x => div_nonneg (mul_nonneg (P.nonneg x) (h x).le) hm.le
  total := by rw [← sum_div]; exact div_self hm.ne'

theorem reweight_mean (P : FiniteLaw V) (f : V → ℝ) (h : ∀ x, 0 < f x)
    (hm : 0 < P.mean f) (g : V → ℝ) :
    P.mean f * (reweight P f h hm).mean g = P.mean (fun x => f x * g x) := by
  unfold FiniteLaw.mean
  rw [mul_sum]
  apply sum_congr rfl
  intro x _
  change P.mean f * (P.prob x * f x / P.mean f * g x) = _
  rw [← mul_assoc, mul_div_cancel₀ _ hm.ne', mul_assoc]

theorem edge_scale {f g : V → ℝ} (G : SimpleGraph V) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ x, P.prob x * f x = c * (Q.prob x * g x)) :
    √(edge G P f) = c * √(edge G Q g) := by
  have e (y : V) : P.mean (restrict G f y) = c * Q.mean (restrict G g y) := by
    unfold FiniteLaw.mean
    rw [mul_sum]
    apply sum_congr rfl
    intro x _
    unfold restrict
    split
    · exact h x
    · simp
  rw [← sqrt_sq hc, ← sqrt_mul (sq_nonneg c)]
  congr 1
  unfold edge
  rw [← Q.mean_mul_const]
  unfold FiniteLaw.mean
  apply sum_congr rfl
  intro y _
  rw [← mul_assoc, h y]
  have hh := e y
  unfold FiniteLaw.mean at hh
  rw [hh]
  ring

/-- Given a vertex x, the probability of z is the reference mass times w z x. -/
structure Signal (V Z : Type) [Fintype Z] (T : ℝ) where
  law : FiniteLaw Z
  w : Z → V → ℝ
  scale : 1 ≤ T
  bounds : ∀ z x, T⁻¹ ≤ w z x ∧ w z x ≤ T
  balanced : ∀ x, law.mean (fun z => w z x) = 1

def Signal.dense (s : Signal V Z T) (G : SimpleGraph V) (R : FiniteLaw V) (L d : ℝ) :=
  ∀ U : FiniteLaw V, Dominated U R L → d ≤ s.law.mean (fun z => √(edge G U (s.w z)))

omit [Fintype V] in
theorem Signal.positive (s : Signal V Z T) (z : Z) (x : V) : 0 < s.w z x :=
  lt_of_lt_of_le (inv_pos.mpr (lt_of_lt_of_le zero_lt_one s.scale)) (s.bounds z x).1

def signalOf (p : RandomElement (Test P T)) (ht : 1 ≤ T) : Signal V p.Ω T where
  law := p.law
  w := fun i x => (p.value i).val x / bar p x
  scale := ht
  bounds := by
    intro i x
    have h := bar_bounds p x
    have hp : 0 < bar p x := by linarith
    have ht' : 0 < T := by linarith
    constructor
    · rw [← one_div]
      apply (one_div_le_one_div_of_le hp h.2).trans
      exact div_le_div_of_nonneg_right ((p.value i).property.1.1 x) hp.le
    · exact (div_le_self (zero_le_one.trans ((p.value i).property.1.1 x)) h.1).trans
        ((p.value i).property.1.2 x)
  balanced := by
    intro x
    simp only [FiniteLaw.mean, ← mul_div_assoc, ← sum_div]
    exact div_self (ne_of_gt (zero_lt_one.trans_le (bar_bounds p x).1))

theorem signal_dense {R : FiniteLaw V} {d : ℝ}
    (p : RandomElement (Test P T)) (ht : 1 ≤ T)
    (hf : ∀ Q, Dominated Q R (T*L) → d * Q.mean (bar p) ≤ cost G p Q) :
    (signalOf p ht).dense G R L d := by
  intro U hu
  have ht' : 0 < T := by linarith
  let f := fun x => (bar p x)⁻¹
  have hb (x : V) : 0 < bar p x := zero_lt_one.trans_le (bar_bounds p x).1
  have h (x : V) : T⁻¹ ≤ f x ∧ f x ≤ 1 :=
    ⟨inv_anti₀ (hb x) (bar_bounds p x).2,
      inv_le_one_of_one_le₀ (bar_bounds p x).1⟩
  have hm := (mean_mass U h).1
  have hp := (inv_pos.mpr ht').trans_le hm
  let Q := reweight U f (fun x => inv_pos.mpr (hb x)) hp
  have hq : Dominated Q U T := by
    intro x
    change U.prob x * f x / U.mean f ≤ _
    rw [div_le_iff₀ hp]
    have h1 := mul_le_mul_of_nonneg_left hm ht'.le
    rw [mul_inv_cancel₀ ht'.ne'] at h1
    linarith only [mul_le_mul_of_nonneg_left (h x).2 (U.nonneg x),
      mul_le_mul_of_nonneg_left h1 (U.nonneg x)]
  have hi := mul_le_mul_of_nonneg_left (hf Q (hq.trans hu ht'.le)) hp.le
  have he : U.mean f * Q.mean (bar p) = 1 := by
    unfold Q
    rw [reweight_mean]
    simp only [f, inv_mul_cancel₀ (hb _).ne', FiniteLaw.mean_const]
  rw [mul_left_comm, he, mul_one] at hi
  apply hi.trans_eq
  unfold cost RandomElement.avg
  rw [← FiniteLaw.mean_mul_const]
  apply congrArg p.law.mean
  funext z
  symm
  apply edge_scale G hp.le
  intro x
  change U.prob x * ((p.value z).val x / bar p x) =
    U.mean f * (U.prob x * f x / U.mean f * (p.value z).val x)
  rw [← mul_assoc, mul_div_cancel₀ _ hp.ne']
  unfold f
  ring

end
end LocallyRamsey.Short

end

/- Adapted from LocallyRamsey.Short.Refresh -/
section

namespace LocallyRamsey.Short
open Finset Real Power
open scoped Classical
noncomputable section

variable {I Z : Type} [Fintype I] [DecidableEq I] [Fintype Z]

def iid (I : Type) [Fintype I] [DecidableEq I] (p : FiniteLaw Z) :=
  FiniteLaw.product (fun _ : I => p)

/-- Refresh one coordinate of a product law. The proof swaps two independent
draws. It never divides by the probability of an observation. -/
theorem refresh (p : FiniteLaw Z) (i : I) (f : (I → Z) → ℝ) :
    (iid I p).mean f = (iid I p).mean fun z => p.mean fun u => f (Function.update z i u) := by
  let swap (a : (I → Z) × Z) := (Function.update a.1 i a.2, a.1 i)
  have hi : Function.Involutive swap := by
    rintro ⟨z,u⟩
    simp [swap]
  let E := hi.toPerm
  have prob (z : I → Z) (u : Z) :
      (iid I p).prob z * p.prob u = (iid I p).prob (Function.update z i u) * p.prob (z i) := by
    have hz (w : I → Z) : (iid I p).prob w =
        (∏ j ∈ univ.erase i, p.prob (w j)) * p.prob (w i) :=
      (prod_erase_mul _ _ (mem_univ i)).symm
    rw [hz, hz, Function.update_self]
    have he : (∏ j ∈ univ.erase i, p.prob (Function.update z i u j)) =
        ∏ j ∈ univ.erase i, p.prob (z j) := by
      exact prod_congr rfl fun j hj => by rw [Function.update_of_ne (mem_erase.mp hj).1]
    rw [he, mul_right_comm]
  have aux (g : ((I → Z) × Z) → ℝ) :
      ((iid I p).staged (fun _ => p)).mean g =
      ((iid I p).staged (fun _ => p)).mean (fun a => g (swap a)) := by
    apply Fintype.sum_equiv E
    intro a
    change ((iid I p).prob a.1 * p.prob a.2) * g a =
      ((iid I p).prob (swap a).1 * p.prob (swap a).2) * g (swap (swap a))
    rw [hi a, prob]
  have h := aux (fun a => f a.1)
  rw [FiniteLaw.staged_mean, FiniteLaw.staged_mean] at h
  simpa only [FiniteLaw.mean_const, swap] using h

/-- A product over an arbitrary fixed subset of the positions. -/
theorem iid_prod (p : FiniteLaw Z) (A : Finset I) (f : I → Z → ℝ) :
    (iid I p).mean (fun z => ∏ i ∈ A, f i (z i)) = ∏ i ∈ A, p.mean (f i) := by
  induction A using Finset.induction_on with
  | empty => simp [FiniteLaw.mean_const]
  | @insert i A hi ih =>
    rw [refresh _ i, prod_insert hi, ← ih]
    have eq (z : I → Z) (u : Z) : (∏ j ∈ insert i A, f j (Function.update z i u j)) =
        f i u * ∏ j ∈ A, f j (z j) := by
      rw [prod_insert hi, Function.update_self]
      congr 1
      exact prod_congr rfl fun j hj => by rw [Function.update_of_ne (by grind : j ≠ i)]
    simp_rw [eq]
    rw [← FiniteLaw.mean_mul_const]
    apply congrArg (iid I p).mean
    funext z
    simp only [FiniteLaw.mean, sum_mul, mul_assoc]

theorem iid_coord (p : FiniteLaw Z) (i : I) (f : Z → ℝ) :
    (iid I p).mean (fun z => f (z i)) = p.mean f := by
  simpa using iid_prod p {i} (fun _ => f)

end
end LocallyRamsey.Short

end

/- Adapted from LocallyRamsey.IndependentBlocks -/
section

namespace LocallyRamsey.FiniteLaw

open scoped BigOperators

/-- The law of a reversal with probability `p`. -/
def bernoulli (p : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1) : FiniteLaw Bool where
  prob b := if b then p else 1 - p
  nonneg b := by cases b <;> simp [hp, sub_nonneg.mpr hp']
  total := by rw [Fintype.sum_bool]; simp

@[simp]
theorem bernoulli_prob_true {p : ℝ} {hp hp'} : (bernoulli p hp hp').prob true = p := rfl

@[simp]
theorem bernoulli_prob_false {p : ℝ} {hp hp'} : (bernoulli p hp hp').prob false = 1 - p := rfl

variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
variable {S : I → Type*} [∀ i, Fintype (S i)]

/-- A partition of the coordinates of a finite product, represented by a
map sending each coordinate to its block. -/
abbrev Block (label : I → J) (j : J) (S : I → Type*) :=
  (i : {i // label i = j}) → S i.val

/-- Grouping product coordinates into blocks preserves the product law.
A block may be empty. -/
theorem mean_on_blocks (μ : ∀ i, FiniteLaw (S i)) (label : I → J)
    (X : ((j : J) → Block label j S) → ℝ) :
    (product μ).mean (fun ω => X (fun _ i => ω i.val)) =
      (product fun j => product (fun i : {i // label i = j} => μ i.val)).mean X := by
  classical
  let e : ((i : I) → S i) ≃ ((j : J) → Block label j S) :=
    Equiv.piCongrFiberwise (f := label) fun _ => Equiv.refl _
  simp only [mean]
  apply Fintype.sum_equiv e
  intro ω
  have hprod :
      (product μ).prob ω =
        (product fun j => product (fun i : {i // label i = j} => μ i.val)).prob (e ω) := by
    change (∏ i, (μ i).prob (ω i)) = ∏ j, ∏ i : {i // label i = j}, (μ i.val).prob (e ω j i)
    exact (Fintype.prod_fiberwise label (fun i => (μ i).prob (ω i))).symm
  rw [hprod]
  rfl

theorem event_all (μ : ∀ i, FiniteLaw (S i)) (P : ∀ i, S i → Prop) :
    (product μ).event (fun ω => ∀ i, P i (ω i)) = ∏ i, (μ i).event (P i) := by
  classical
  rw [← mean_indicator]
  have h (ω : (i : I) → S i) : (if ∀ i, P i (ω i) then (1 : ℝ) else 0) =
      ∏ i, if P i (ω i) then 1 else 0 := by
    by_cases h : ∀ i, P i (ω i)
    · simp [h]
    · obtain ⟨i, hi⟩ := not_forall.mp h
      rw [if_neg h]
      symm
      apply Finset.prod_eq_zero (i := i) (Finset.mem_univ i)
      simp [hi]
  simp_rw [h]
  rw [mean_product μ (fun i s => if P i s then 1 else 0)]
  simp_rw [mean_indicator]

/-- A failure event in each block gives a product of failure probabilities. -/
theorem event_all_blocks (μ : ∀ i, FiniteLaw (S i)) (label : I → J)
    (P : ∀ j, Block label j S → Prop) :
    (product μ).event (fun ω => ∀ j, P j (fun i => ω i.val)) =
      ∏ j, (product (fun i : {i // label i = j} => μ i.val)).event (P j) := by
  classical
  rw [← mean_indicator, mean_on_blocks μ label
    (fun ω => if ∀ j, P j (ω j) then 1 else 0), mean_indicator]
  exact event_all _ P

theorem event_no_success_in_coordinates_le (μ : ∀ i, FiniteLaw (S i))
    (active : Finset I) (good : ∀ i, S i → Prop)
    {p : ℝ} (h : ∀ i ∈ active, p ≤ (μ i).event (good i)) :
    (product μ).event (fun ω => ∀ i ∈ active, ¬ good i (ω i)) ≤
      (1 - p) ^ active.card := by
  classical
  rw [event_all μ (fun i w => i ∈ active → ¬ good i w)]
  have hterm (i : I) :
      (μ i).event (fun w => i ∈ active → ¬ good i w) ≤
        if i ∈ active then 1 - p else 1 := by
    by_cases hi : i ∈ active
    · simpa [hi, event_not] using sub_le_sub_left (h i hi) (1 : ℝ)
    · simp only [hi, ite_false]
      rw [← mean_indicator]
      simp [mean_const]
  refine (Finset.prod_le_prod
    (fun i _ => (μ i).event_nonneg _) (fun i _ => hterm i)).trans_eq ?_
  simp

/-- The product bound for failure in every block of a given collection.
No restrictions are placed on the other coordinates. -/
theorem event_no_success_in_blocks_le (μ : ∀ i, FiniteLaw (S i)) (label : I → J)
    (active : Finset J) (good : ∀ j, Block label j S → Prop)
    {p : ℝ}
    (h : ∀ j ∈ active, p ≤ (product (fun i : {i // label i = j} => μ i.val)).event (good j)) :
    (product μ).event (fun ω => ∀ j ∈ active, ¬ good j (fun i => ω i.val)) ≤
      (1 - p) ^ active.card := by
  classical
  rw [event_all_blocks μ label (fun j ω => j ∈ active → ¬ good j ω)]
  have hterm (j : J) : (product (fun i : {i // label i = j} => μ i.val)).event
      (fun ω => j ∈ active → ¬ good j ω) ≤ if j ∈ active then 1 - p else 1 := by
    by_cases hj : j ∈ active
    · simpa [hj, event_not] using sub_le_sub_left (h j hj) (1 : ℝ)
    · simp only [hj, ite_false]
      rw [← mean_indicator]
      simp [mean_const]
  have hproduct := Finset.prod_le_prod (s := (Finset.univ : Finset J))
    (fun j _ => event_nonneg _ (fun ω => j ∈ active → ¬ good j ω)) (fun j _ => hterm j)
  refine hproduct.trans_eq ?_
  simp

/-- Separating a coordinate from the others gives its original law and an
independent product of all remaining coordinates. -/
theorem mean_split_at (μ : ∀ i, FiniteLaw (S i)) (k : I)
    (X : S k × ((i : {i // i ≠ k}) → S i.val) → ℝ) :
    (product μ).mean (fun ω => X (ω k, fun i => ω i.val)) =
      ((μ k).staged (fun _ => product (fun i : {i // i ≠ k} => μ i.val))).mean X := by
  classical
  let e := Equiv.piSplitAt k S
  simp only [mean]
  apply Fintype.sum_equiv e
  intro ω
  congr 1
  change (∏ i, (μ i).prob (ω i)) = (μ k).prob (ω k) *
    ∏ i : {i // i ≠ k}, (μ i.val).prob (ω i.val)
  rw [← Finset.mul_prod_erase Finset.univ (fun i => (μ i).prob (ω i)) (Finset.mem_univ k)]
  congr 1
  exact Finset.prod_subtype _ (by simp) _

theorem mean_coordinate (μ : ∀ i, FiniteLaw (S i)) (k : I) (f : S k → ℝ) :
    (product μ).mean (fun ω => f (ω k)) = (μ k).mean f := by
  rw [mean_split_at μ k (fun pair => f pair.1), staged_mean]
  simp only [mean_const]

theorem event_coordinate (μ : ∀ i, FiniteLaw (S i)) (k : I) (P : S k → Prop) :
    (product μ).event (fun ω => P (ω k)) = (μ k).event P := by
  classical
  rw [← mean_indicator, ← mean_indicator, mean_coordinate μ k (fun x => if P x then 1 else 0)]

/-- After revealing one distinguished coordinate, all other coordinates
retain their product law, even when the success tests depend on the
revealed value. -/
theorem event_no_success_after_exposure {ι : Type*} [Fintype ι] [DecidableEq ι]
    {F : ι → Type*} [∀ i, Fintype (F i)]
    (μ : ∀ i, FiniteLaw (F i)) (k : ι) (active : Finset {i : ι // i ≠ k})
    (enabled : F k → Prop) (good : F k → (i : {i : ι // i ≠ k}) → F i.val → Prop)
    {p : ℝ} (hp : p ≤ 1)
    (h : ∀ x, enabled x → ∀ i ∈ active, p ≤ (μ i.val).event (good x i)) :
    (product μ).event (fun ω =>
      enabled (ω k) ∧ ∀ i ∈ active, ¬ good (ω k) i (ω i.val)) ≤ (1 - p) ^ active.card := by
  classical
  let P : F k × ((i : {i : ι // i ≠ k}) → F i.val) → Prop := fun pair =>
    enabled pair.1 ∧ ∀ i ∈ active, ¬ good pair.1 i (pair.2 i)
  rw [← mean_indicator,
    mean_split_at μ k (fun pair => if P pair then 1 else 0), staged_mean]
  let ν := product (fun i : {i : ι // i ≠ k} => μ i.val)
  have hstate (x : F k) : ν.mean (fun w => if P (x, w) then 1 else 0) =
      ν.event (fun w => P (x, w)) := mean_indicator _ _
  rw [← (μ k).mean_const ((1 - p) ^ active.card)]
  apply (μ k).mean_mono
  intro x
  rw [hstate x]
  by_cases hx : enabled x
  · have hP : (fun w => P (x, w)) = fun w => ∀ i, i ∈ active → ¬ good x i (w i) := by
      funext w
      simp [P, hx]
    rw [hP]
    exact event_no_success_in_coordinates_le (fun i => μ i.val) active (good x) (h x hx)
  · have hP : (fun w => P (x, w)) = fun _ => False := by funext w; simp [P, hx]
    rw [hP, ← mean_indicator]
    simpa only [ite_false, mean_const] using (pow_nonneg (sub_nonneg.mpr hp) active.card)

/-- Separating the gate coin from all other coins in an event. -/
theorem event_split_at (μ : I → FiniteLaw Bool) (k : I) (P : (I → Bool) → Prop) :
    (product μ).event P = (μ k).mean (fun b =>
      (product (fun i : {i // i ≠ k} => μ i.val)).event
        (fun w => P ((Equiv.funSplitAt k Bool).symm (b, w)))) := by
  classical
  let e := Equiv.funSplitAt k Bool
  let X : Bool × ({i // i ≠ k} → Bool) → ℝ := fun pair => if P (e.symm pair) then 1 else 0
  have heq : (fun ω => if P ω then (1 : ℝ) else 0) = fun ω => X (ω k, fun i => ω i.val) := by
    funext ω
    change (if P ω then (1 : ℝ) else 0) = if P (e.symm (e ω)) then 1 else 0
    rw [e.symm_apply_apply]
  rw [← mean_indicator, heq, mean_split_at μ k X, staged_mean]
  simp_rw [X, mean_indicator]
  rfl

/-- If one value of a gate coin gives a conditional success probability
of at least one half, and both coin outcomes have probability at least
`p`, the joint success probability is at least `p / 2`. -/
theorem event_ge_of_gate (μ : I → FiniteLaw Bool) (k : I) (b : Bool)
    (P : (I → Bool) → Prop) {p : ℝ}
    (hgate : p ≤ (μ k).prob b)
    (hcond : 1 / 2 ≤ (product (fun i : {i // i ≠ k} => μ i.val)).event
      (fun w => P ((Equiv.funSplitAt k Bool).symm (b, w)))) :
    p / 2 ≤ (product μ).event P := by
  rw [event_split_at μ k]
  let r : Bool → ℝ := fun c => (product (fun i : {i // i ≠ k} => μ i.val)).event
    (fun w => P ((Equiv.funSplitAt k Bool).symm (c, w)))
  change p / 2 ≤ (μ k).mean r
  have he : (μ k).prob b * r b ≤ (μ k).mean r :=
    Finset.single_le_sum (f := fun c => (μ k).prob c * r c)
      (fun c _ => mul_nonneg ((μ k).nonneg c) (by dsimp [r]; exact event_nonneg _ _))
      (Finset.mem_univ b)
  exact (show p / 2 ≤ (μ k).prob b * r b by
    rw [div_eq_mul_inv]
    exact mul_le_mul hgate (by simpa only [one_div, r] using hcond)
      (by norm_num) ((μ k).nonneg b)).trans he

end LocallyRamsey.FiniteLaw

end

/- Adapted from LocallyRamsey.Short.DesignMoment -/
section

namespace LocallyRamsey.Short
open Finset Real Power
open scoped Classical
noncomputable section

open FiniteLaw

variable {I : Type} [Fintype I] [DecidableEq I] {p : ℝ} {A : Finset I}

def chosen (A : Finset I) (x : I → Bool) := A.filter fun i => x i = true
def overflow (A : Finset I) (x : I → Bool) :=
  if (chosen A x).card ≤ 2 then 0 else (chosen A x).card

theorem count_generating (h0 : 0 ≤ p) (h1 : p ≤ 1) (c : ℝ) :
    (iid I (bernoulli p h0 h1)).mean (fun x => c^(chosen A x).card) =
      (p*c + (1-p))^A.card := by
  let f := fun (_ : I) (b : Bool) => if b then c else 1
  have he (x : I → Bool) : c^(chosen A x).card = ∏ i ∈ A, f i (x i) := by
    unfold chosen f
    rw [← prod_filter,prod_const]
  have hu (i : I) : (bernoulli p h0 h1).mean (f i) = p*c+(1-p) := by
    simp [f,FiniteLaw.mean]
  simp_rw [he,iid_prod _ A f,hu,prod_const]

theorem control_overflow (h0 : 0 ≤ p) (h1 : p ≤ 1) (c : ℝ)
    (hc : 3 ≤ c) (hp : A.card * (p*c) ≤ 1) :
    (iid I (bernoulli p h0 h1)).mean (fun x => exp (overflow A x : ℝ)) ≤
      exp (81 / c^3) := by
  let q := iid I (bernoulli p h0 h1)
  have hc' : 0 < c := by linarith
  have hpow : q.mean (fun x => c^(chosen A x).card) ≤ 3 := by
    rw [count_generating h0 h1]
    apply (pow_le_pow_left₀ (add_nonneg (mul_nonneg h0 hc'.le) (sub_nonneg.mpr h1))
      (show p*c+(1-p) ≤ exp (p*c) by linarith [add_one_le_exp (p*c)]) A.card).trans
    rw [← exp_nat_mul]
    exact (exp_le_exp.mpr hp).trans (by linarith [exp_one_lt_d9])
  have h (x : I → Bool) :
      exp (overflow A x : ℝ) ≤ 1 + (27 / c^3)*c^(chosen A x).card := by
    unfold overflow
    split
    · rw [Nat.cast_zero,exp_zero]; exact le_add_of_nonneg_right (by positivity)
    · rename_i h
      apply le_add_of_nonneg_of_le zero_le_one
      set b := (chosen A x).card
      have he : b = 3+(b-3) := by omega
      rw [← mul_one (b:ℝ),exp_nat_mul,he,pow_add,pow_add,
        ← mul_assoc,div_mul_cancel₀ _ (by positivity : c^3 ≠ 0)]
      have ht : exp 1 ≤ 3 := by linarith [exp_one_lt_d9]
      exact mul_le_mul (by linarith only [pow_le_pow_left₀ (exp_pos 1).le ht 3])
        (pow_le_pow_left₀ (exp_pos _).le (ht.trans hc) _) (by positivity) (by norm_num)
  apply (q.mean_mono h).trans
  rw [FiniteLaw.mean_add,FiniteLaw.mean_const,FiniteLaw.mean_mul_const]
  apply (add_le_add_right (mul_le_mul_of_nonneg_left hpow
    (show 0 ≤ 27 / c^3 by positivity)) _).trans
  calc
    _ = 81 / c^3 + 1 := by ring
    _ ≤ _ := add_one_le_exp _

theorem hit_pair (h0 : 0 ≤ p) (h1 : p ≤ 1) (hp : A.card * p ≤ 1/2)
    {i j : I} (hi : i ∈ A) (hj : j ∈ A) (hne : i ≠ j) :
    p^2/2 ≤ (iid I (bernoulli p h0 h1)).event (fun x => chosen A x = {i,j}) := by
  let H : Finset I := {i,j}
  have hH : H ⊆ A := insert_subset hi (singleton_subset_iff.mpr hj)
  let q := bernoulli p h0 h1
  let f := fun k (b : Bool) => if (b = true ↔ k ∈ H) then (1:ℝ) else 0
  have he (x : I → Bool) : (if chosen A x = H then (1:ℝ) else 0) = ∏ k ∈ A, f k (x k) := by
    by_cases hx : chosen A x = H
    · rw [if_pos hx]
      symm
      apply prod_eq_one
      intro k hk
      have h : k ∈ chosen A x ↔ k ∈ H := by rw [hx]
      exact if_pos (by simpa [chosen,hk] using h)
    rw [if_neg hx]
    symm
    have h' : ∃ k ∈ A, ¬ (x k = true ↔ k ∈ H) := by
      by_contra! h
      apply hx
      ext k
      by_cases hk : k ∈ A
      · simpa [chosen,hk] using h k hk
      · simp [chosen,hk,show k ∉ H from fun h => hk (hH h)]
    obtain ⟨k,hk,hkx⟩ := h'
    exact prod_eq_zero hk (if_neg hkx)
  rw [← FiniteLaw.mean_indicator]
  change p^2/2 ≤ (iid I q).mean (fun x => if chosen A x = H then 1 else 0)
  simp_rw [he,iid_prod q A f]
  rw [← prod_sdiff hH]
  have ht : (∏ k ∈ H, q.mean (f k)) = p^2 := by
    rw [prod_congr (rfl : H = H) (g := fun _ => p) (fun k hk => by
      simp [q,FiniteLaw.mean,f,hk]),prod_const]
    simp [H,hne]
  have hu : (∏ k ∈ A \ H, q.mean (f k)) = (1-p)^(A \ H).card := by
    rw [prod_congr (rfl : A \ H = A \ H) (g := fun _ => 1-p) (fun k hk => by
      simp [q,FiniteLaw.mean,f,(mem_sdiff.mp hk).2]),prod_const]
  rw [ht,hu]
  have hb : 1/2 ≤ (1-p)^(A \ H).card := by
    have h := one_add_mul_le_pow (show -2 ≤ -p by linarith) (A \ H).card
    rw [← sub_eq_add_neg] at h
    linarith only [h,hp,mul_le_mul_of_nonneg_right
      (Nat.cast_le (α := ℝ) |>.mpr (card_le_card (show A \ H ⊆ A from sdiff_subset))) h0]
  linarith only [mul_le_mul_of_nonneg_right hb (sq_nonneg p)]

end
end LocallyRamsey.Short

end

/- Adapted from LocallyRamsey.Short.Calibration -/
section

namespace LocallyRamsey.Short
open Finset Real Power
open scoped Classical
noncomputable section

/-- A scalar relative entropy estimate, with a free parameter for summation. -/
theorem entropy_gap {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (ε : ℝ) :
    ε * |x-y| ≤ x * log x - x * log y + (y-x) + ε^2 * (x+y) := by
  have sx := sqrt_pos.mpr hx
  have sy := sqrt_pos.mpr hy
  have hl := log_le_sub_one_of_pos (div_pos sy sx)
  rw [log_div sy.ne' sx.ne', log_sqrt hy.le, log_sqrt hx.le] at hl
  have hm := mul_le_mul_of_nonneg_left hl hx.le
  have he : √y / √x * x = √y * √x := by
    rw [div_mul_eq_mul_div, div_eq_iff sx.ne', mul_assoc, mul_self_sqrt hx.le]
  have hq : (√x-√y)^2 ≤ x * log x - x * log y + (y-x) := by
    rw [mul_sub x (√y / √x), mul_comm x (√y / √x), he] at hm
    linarith only [hm, sq_sqrt hx.le, sq_sqrt hy.le]
  have hb (z : ℝ) : z * (x-y) ≤ (√x-√y)^2 + z^2 * (x+y) := by
    have h := sq_nonneg ((√x-√y) - z/2*(√x+√y))
    have t := sq_nonneg (z*(√x-√y))
    have ht := mul_nonneg (sq_nonneg z) (add_nonneg hx.le hy.le)
    have u := sq_sqrt hx.le
    have v := sq_sqrt hy.le
    linarith only [h,t,ht,congrArg (fun b => z*b) u,congrArg (fun b => z*b) v,
      congrArg (fun b => z^2*b) u,congrArg (fun b => z^2*b) v]
  rcases le_total y x with h|h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    linarith only [hb ε,hq]
  · rw [abs_of_nonpos (sub_nonpos.mpr h)]
    linarith only [hb (-ε),hq]

namespace Signal
variable {V Z : Type} [Fintype V] [Fintype Z] {T : ℝ} (s : Signal V Z T)

def prediction (P : FiniteLaw V) (z : Z) := P.mean (s.w z)

theorem pred_bounds (P : FiniteLaw V) (z : Z) :
    T⁻¹ ≤ s.prediction P z ∧ s.prediction P z ≤ T := mean_mass P (s.bounds z)

theorem pred_pos (P : FiniteLaw V) (z : Z) : 0 < s.prediction P z :=
  (inv_pos.mpr (zero_lt_one.trans_le s.scale)).trans_le (s.pred_bounds P z).1

theorem pred_mean (P : FiniteLaw V) : s.law.mean (s.prediction P) = 1 := by
  unfold prediction
  rw [mean_comm s.law P s.w]
  simp_rw [s.balanced, FiniteLaw.mean_const]

def energy (P : FiniteLaw V) := s.law.mean fun z => s.prediction P z * log (s.prediction P z)

theorem energy_range (P : FiniteLaw V) : 0 ≤ s.energy P ∧ s.energy P ≤ log T := by
  have h1 (z : Z) : s.prediction P z - 1 ≤ s.prediction P z * log (s.prediction P z) := by
    have h := s.pred_pos P z
    have hh := mul_le_mul_of_nonneg_left (one_sub_inv_le_log_of_pos h) h.le
    rwa [mul_sub, mul_one, mul_inv_cancel₀ h.ne'] at hh
  have h2 (z : Z) : s.prediction P z * log (s.prediction P z) ≤ log T * s.prediction P z := by
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (log_le_log (s.pred_pos P z) (s.pred_bounds P z).2)
      (s.pred_pos P z).le
  have u := s.law.mean_mono h1
  have v := s.law.mean_mono h2
  rw [FiniteLaw.mean_mul_const, s.pred_mean, mul_one] at v
  have hsub : s.law.mean (fun z => s.prediction P z - 1) = 0 := by
    simp only [FiniteLaw.mean, mul_sub, mul_one, sum_sub_distrib, FiniteLaw.total]
    exact sub_eq_zero.mpr (s.pred_mean P)
  rw [hsub] at u
  exact ⟨u,v⟩

/-- Find a starting law at which no bounded change can increase the
entropy potential appreciably. This replaces the choice of a random history. -/
theorem stabilize (P : FiniteLaw V) (J : ℕ) {A ε : ℝ} (ha : 1 ≤ A)
    (hj : log T ≤ J * ε^2) :
    ∃ R, Dominated R P (A^J) ∧
      ∀ Q, Dominated Q R A → s.energy Q ≤ s.energy R + ε^2 := by
  by_contra! hf
  have aux (j : ℕ) (hle : j ≤ J) :
      ∃ R, Dominated R P (A^j) ∧ (j:ℝ) * ε^2 ≤ s.energy R := by
    induction j with
    | zero =>
      refine ⟨P,fun x => by simp, ?_⟩
      simpa using (s.energy_range P).1
    | succ j ih =>
      obtain ⟨R,hR,hr⟩ := ih (by omega)
      obtain ⟨Q,hQ,hq⟩ := hf R (hR.mono (pow_le_pow_right₀ ha (by omega)))
      rw [pow_succ']
      exact ⟨Q,hQ.trans hR (by linarith),by push_cast; linarith⟩
  obtain ⟨R,hR,hr⟩ := aux J le_rfl
  obtain ⟨Q,_,hq⟩ := hf R hR
  linarith [sq_nonneg ε,(s.energy_range Q).2]

def shiftedLaw (P : FiniteLaw V) : FiniteLaw Z where
  prob := fun z => s.law.prob z * s.prediction P z
  nonneg := fun z => mul_nonneg (s.law.nonneg z) (s.pred_pos P z).le
  total := s.pred_mean P

def shifted (P : FiniteLaw V) : Signal V Z (T^2) where
  law := s.shiftedLaw P
  w := fun z x => s.w z x / s.prediction P z
  scale := one_le_pow₀ s.scale
  bounds := by
    intro z x
    have ht := zero_lt_one.trans_le s.scale
    have hp := s.pred_pos P z
    have hw := s.bounds z x
    have hq := s.pred_bounds P z
    constructor
    · rw [sq, mul_inv, ← div_eq_mul_inv]
      apply (div_le_div_of_nonneg_right hw.1 ht.le).trans
      exact div_le_div_of_nonneg_left (s.positive z x).le hp hq.2
    · rw [div_le_iff₀ hp]
      have hh := mul_le_mul_of_nonneg_left hq.1 ht.le
      rw [mul_inv_cancel₀ ht.ne'] at hh
      linarith only [hw.2,mul_le_mul_of_nonneg_left hh ht.le]
  balanced := by
    intro x
    apply Eq.trans _ (s.balanced x)
    unfold FiniteLaw.mean
    apply sum_congr rfl
    intro z _
    change s.law.prob z * s.prediction P z * (s.w z x / s.prediction P z) = _
    rw [mul_assoc, mul_div_cancel₀ _ (s.pred_pos P z).ne']

theorem shifted_score (P U : FiniteLaw V) (G : SimpleGraph V) :
    (s.shifted P).law.mean (fun z => √(edge G U ((s.shifted P).w z))) =
      s.law.mean (fun z => √(edge G U (s.w z))) := by
  unfold FiniteLaw.mean
  apply sum_congr rfl
  intro z _
  change s.law.prob z * s.prediction P z * _ = _
  rw [mul_assoc]
  congr 1
  symm
  apply edge_scale G (s.pred_pos P z).le
  intro x
  change _ = _ * (U.prob x * (s.w z x / s.prediction P z))
  rw [mul_left_comm, mul_div_cancel₀ _ (s.pred_pos P z).ne']

end Signal
end
end LocallyRamsey.Short

end

/- Adapted from LocallyRamsey.Short.Stability -/
section

namespace LocallyRamsey.Short
open Finset Real Power
open scoped Classical
noncomputable section

variable {V Z I : Type} [Fintype V] [Fintype Z] [Fintype I] {T : ℝ}

theorem mean_sub (q : FiniteLaw I) (f g : I → ℝ) :
    q.mean (fun i => f i - g i) = q.mean f - q.mean g := by
  simp only [FiniteLaw.mean, mul_sub, sum_sub_distrib]

theorem mean_right (q : FiniteLaw I) (f : I → ℝ) (c : ℝ) :
    q.mean (fun i => f i * c) = q.mean f * c := by
  simp only [FiniteLaw.mean, sum_mul, mul_assoc]

namespace Signal
variable (s : Signal V Z T) {P : FiniteLaw V} {A ε : ℝ}

def linear (P : FiniteLaw V) (x : V) : ℝ :=
  s.law.mean fun z => s.w z x * log (s.prediction P z)

theorem linear_mean (P Q : FiniteLaw V) :
    Q.mean (s.linear P) =
    s.law.mean (fun z => s.prediction Q z * log (s.prediction P z)) := by
  unfold linear
  rw [mean_comm Q s.law (fun x z => s.w z x * log (s.prediction P z))]
  simp_rw [mean_right]
  rfl

theorem shifted_variation (P Q : FiniteLaw V) (ε : ℝ) :
    ε * (s.shifted P).law.mean (fun z => |Q.mean ((s.shifted P).w z) - 1|) ≤
      s.energy Q - Q.mean (s.linear P) + 2*ε^2 := by
  have eq : (s.shifted P).law.mean (fun z => |Q.mean ((s.shifted P).w z) - 1|) =
      s.law.mean (fun z => |s.prediction Q z - s.prediction P z|) := by
    have he (z : Z) : Q.mean ((s.shifted P).w z) = s.prediction Q z / s.prediction P z := by
      simp only [FiniteLaw.mean, shifted, prediction, ← mul_div_assoc, ← sum_div]
    simp_rw [he]
    unfold FiniteLaw.mean
    apply sum_congr rfl
    intro z _
    change s.law.prob z * s.prediction P z * _ = _
    rw [mul_assoc]
    have h := s.pred_pos P z
    dsimp only
    rw [div_sub_one h.ne', abs_div, abs_of_pos h, mul_div_cancel₀ _ h.ne']
  rw [eq, ← FiniteLaw.mean_mul_const]
  apply (s.law.mean_mono (fun z => entropy_gap (s.pred_pos Q z) (s.pred_pos P z) ε)).trans
  rw [FiniteLaw.mean_add, FiniteLaw.mean_add, mean_sub, mean_sub,
    FiniteLaw.mean_mul_const, FiniteLaw.mean_add, s.pred_mean, s.pred_mean,
    linear_mean, energy]
  linarith

/-- An arbitrary random likelihood of mean one at each vertex. The
reference law of the next observation hardly changes on average. -/
theorem stable_step (q : FiniteLaw I) (f : I → V → ℝ) (hf : ∀ i x, 0 < f i x)
    (hm : ∀ i, 0 < P.mean (f i)) (havg : ∀ x, q.mean (fun i => f i x) = 1)
    (hcap : ∀ i x, f i x ≤ A * P.mean (f i)) (he : 0 < ε)
    (hs : ∀ Q, Dominated Q P A → s.energy Q ≤ s.energy P + ε^2) :
    q.mean (fun i => (s.shifted P).law.mean (fun z =>
      |P.mean (fun x => f i x * (s.shifted P).w z x) - P.mean (f i)|)) ≤ 3*ε := by
  let Q (i : I) := reweight P (f i) (hf i) (hm i)
  have hd (i : I) : Dominated (Q i) P A := by
    intro x
    change P.prob x * f i x / P.mean (f i) ≤ _
    rw [div_le_iff₀ (hm i)]
    linarith only [mul_le_mul_of_nonneg_left (hcap i x) (P.nonneg x)]
  have eq (i : I) (g : V → ℝ) :
      P.mean (f i) * (Q i).mean g = P.mean (fun x => f i x * g x) :=
    reweight_mean P _ (hf i) (hm i) _
  have step (i : I) :
      ε * (s.shifted P).law.mean (fun z =>
        |P.mean (fun x => f i x * (s.shifted P).w z x) - P.mean (f i)|) ≤
      P.mean (f i) * (s.energy P + 3*ε^2) - P.mean (fun x => f i x * s.linear P x) := by
    have h := s.shifted_variation P (Q i) ε
    have h' := hs _ (hd i)
    have e (z : Z) :
        |P.mean (fun x => f i x * (s.shifted P).w z x) - P.mean (f i)| =
        P.mean (f i) * |(Q i).mean ((s.shifted P).w z) - 1| := by
      rw [← eq i ((s.shifted P).w z), ← mul_sub_one, abs_mul, abs_of_pos (hm i)]
    simp_rw [e]
    rw [FiniteLaw.mean_mul_const, mul_left_comm, ← eq i (s.linear P), ← mul_sub]
    apply mul_le_mul_of_nonneg_left _ (hm i).le
    linarith only [h,h']
  have aux := q.mean_mono step
  rw [FiniteLaw.mean_mul_const, mean_sub, mean_right, mean_comm q P f,
    mean_comm q P (fun i x => f i x * s.linear P x)] at aux
  simp_rw [mean_right, havg, one_mul, FiniteLaw.mean_const] at aux
  rw [s.linear_mean P P] at aux
  unfold energy at aux
  apply le_of_mul_le_mul_left _ he
  linarith only [aux]

end Signal
end
end LocallyRamsey.Short

end

/- Adapted from LocallyRamsey.Short.PairScore -/
section

namespace LocallyRamsey.Short
open Finset Real Power
open scoped Classical
noncomputable section

variable {V Z J : Type} [Fintype V] [Fintype Z] {T : ℝ}

theorem mean_cauchy (p : FiniteLaw Z) {x y z : Z → ℝ} (hx : ∀ i, 0 ≤ x i)
    (hy : ∀ i, 0 ≤ y i) (h : ∀ i, z i ^ 2 ≤ x i * y i) :
    p.mean z ^ 2 ≤ p.mean x * p.mean y := by
  have h1 : p.mean z ≤ √(p.mean x) * √(p.mean y) := by
    apply le_trans _ (Real.sum_sqrt_mul_sqrt_le univ
      (fun i => mul_nonneg (p.nonneg i) (hx i)) (fun i => mul_nonneg (p.nonneg i) (hy i)))
    apply sum_le_sum
    intro i _
    rw [← sqrt_mul (mul_nonneg (p.nonneg i) (hx i))]
    apply le_sqrt_of_sq_le
    rw [mul_pow,mul_mul_mul_comm (p.prob i) (x i),← sq]
    exact mul_le_mul_of_nonneg_left (h i) (sq_nonneg _)
  have h2 : -p.mean z ≤ √(p.mean x) * √(p.mean y) := by
    unfold FiniteLaw.mean
    rw [← sum_neg_distrib]
    apply le_trans _ (Real.sum_sqrt_mul_sqrt_le univ
      (fun i => mul_nonneg (p.nonneg i) (hx i)) (fun i => mul_nonneg (p.nonneg i) (hy i)))
    apply sum_le_sum
    intro i _
    rw [← sqrt_mul (mul_nonneg (p.nonneg i) (hx i))]
    apply le_sqrt_of_sq_le
    rw [neg_sq,mul_pow,mul_mul_mul_comm (p.prob i) (x i),← sq]
    exact mul_le_mul_of_nonneg_left (h i) (sq_nonneg _)
  have t := pow_le_pow_left₀ (abs_nonneg (p.mean z))
    (abs_le.mpr ⟨neg_le.mp h2,h1⟩) 2
  rwa [sq_abs, mul_pow, sq_sqrt (p.mean_nonneg hx), sq_sqrt (p.mean_nonneg hy)] at t

theorem mean_root_sum (p : FiniteLaw Z) {f g : Z → ℝ}
    (hf : ∀ i, 0 ≤ f i) (hg : ∀ i, 0 ≤ g i) :
    p.mean (fun i => √(f i)) ^ 2 + p.mean (fun i => √(g i)) ^ 2 ≤
    p.mean (fun i => √(f i + g i)) ^ 2 := by
  let x := fun i => √(f i + g i)
  have hn (i : Z) : 0 ≤ x i := sqrt_nonneg _
  have split (u : Z → ℝ) (hu : ∀ i, 0 ≤ u i) (h : ∀ i, u i ≤ f i + g i) :
      p.mean (fun i => √(u i))^2 ≤ p.mean x * p.mean (fun i => u i / x i) := by
    apply mean_cauchy p hn (fun i => div_nonneg (hu i) (hn i))
    intro i
    rw [sq_sqrt (hu i)]
    by_cases hx : 0 < f i + g i
    · exact (mul_div_cancel₀ _ (sqrt_pos.mpr hx).ne').ge
    · exact ((h i).trans (not_lt.mp hx)).trans (mul_nonneg (hn i) (div_nonneg (hu i) (hn i)))
  have he (i : Z) : f i / x i + g i / x i = x i := by
    rw [← add_div, ← show x i ^ 2 = f i + g i from sq_sqrt (add_nonneg (hf i) (hg i))]
    by_cases h : x i = 0
    · simp [h]
    · rw [sq, mul_div_cancel_right₀ _ h]
  have t := add_le_add (split f hf (fun i => le_add_of_nonneg_right (hg i)))
    (split g hg (fun i => le_add_of_nonneg_left (hf i)))
  rw [← mul_add, ← FiniteLaw.mean_add, show (fun i => f i / x i + g i / x i) = x from funext he,
    ← sq] at t
  exact t

namespace Signal
variable (s : Signal V Z T) (G : SimpleGraph V)

def avoid (Q : FiniteLaw V) (z : Z) (x : V) :=
  Q.mean fun y => if G.Adj y x then 0 else s.w z y

def cross (P Q : FiniteLaw V) (z : Z) :=
  P.mean fun x => s.w z x * s.avoid G Q z x

theorem avoid_nonneg (Q : FiniteLaw V) (z : Z) (x : V) : 0 ≤ s.avoid G Q z x :=
  Q.mean_nonneg fun y => by split; exact le_rfl; exact (s.positive z y).le

theorem cross_nonneg (P Q : FiniteLaw V) (z : Z) : 0 ≤ s.cross G P Q z :=
  P.mean_nonneg fun x => mul_nonneg (s.positive z x).le (s.avoid_nonneg G Q z x)

theorem cross_edge (P : FiniteLaw V) (z : Z) :
    s.cross G P P z + edge G P (s.w z) = s.prediction P z ^ 2 := by
  unfold cross edge prediction
  rw [← FiniteLaw.mean_add, sq, ← mean_right]
  apply congrArg P.mean
  funext x
  unfold avoid
  rw [← mul_add, ← FiniteLaw.mean_add]
  congr 1
  apply congrArg P.mean
  funext y
  unfold restrict
  split <;> simp

theorem cross_small {P : FiniteLaw V} {d : ℝ} (hd : 0 ≤ d)
    (hp : d ≤ s.law.mean (fun z => √(edge G P (s.w z)))) :
    s.law.mean (fun z => √(s.cross G P P z)) ≤ 1 - d^2/2 := by
  have h0 (z : Z) : 0 ≤ edge G P (s.w z) := by
    apply P.mean_nonneg
    intro x
    apply mul_nonneg (s.positive z x).le
    apply P.mean_nonneg
    intro y
    unfold restrict
    split; exact (s.positive z y).le; exact le_rfl
  have h := mean_root_sum s.law (s.cross_nonneg G P P) h0
  simp_rw [s.cross_edge G P, sqrt_sq (s.pred_pos P _).le, s.pred_mean P] at h
  linarith only [h,pow_le_pow_left₀ hd hp 2,
    sq_nonneg (s.law.mean (fun z => √(s.cross G P P z)) - 1)]

end Signal
end
end LocallyRamsey.Short

end

/- Adapted from LocallyRamsey.Short.ChooseRow -/
section

namespace LocallyRamsey.Short
open Finset Real Power
open scoped Classical
noncomputable section

variable {V Z J : Type} [Fintype V] [Fintype Z] {T : ℝ} {A : Finset J}

def uniformOn (A : Finset J) (ha : A.Nonempty) : FiniteLaw A where
  prob _ := (A.card : ℝ)⁻¹
  nonneg _ := by positivity
  total := by
    have h : 0 < (A.card : ℝ) := by exact_mod_cast card_pos.mpr ha
    simp [h.ne']

theorem uniformOn_mean (ha : A.Nonempty) (f : J → ℝ) :
    (uniformOn A ha).mean (fun i => f i.val) = (∑ i ∈ A, f i) / A.card := by
  rw [div_eq_inv_mul]
  unfold FiniteLaw.mean
  simp only [uniformOn, ← mul_sum]
  congr 1
  exact (sum_subtype A (fun _ => Iff.rfl) f).symm

def mixture {I : Type} [Fintype I] (p : FiniteLaw I) (U : I → FiniteLaw V) : FiniteLaw V where
  prob := fun x => p.mean (fun i => (U i).prob x)
  nonneg := fun x => p.mean_nonneg fun i => (U i).nonneg _
  total := by
    rw [← p.mean_sum univ (fun x i => (U i).prob x)]
    have he (i : I) : ∑ x, (U i).prob x = 1 := (U i).total
    simp_rw [he, FiniteLaw.mean_const]

theorem mixture_mean {I : Type} [Fintype I] (p : FiniteLaw I) (U : I → FiniteLaw V)
    (f : V → ℝ) : (mixture p U).mean f = p.mean (fun i => (U i).mean f) := by
  change (∑ x, (mixture p U).prob x * f x) = p.mean (fun i => ∑ x, (U i).prob x * f x)
  rw [p.mean_sum univ (fun x i => (U i).prob x * f x)]
  simp only [mean_right, mixture]

theorem mean_root (p : FiniteLaw Z) (f : Z → ℝ) (hf : ∀ z, 0 ≤ f z) :
    p.mean (fun z => √(f z)) ≤ √(p.mean f) := by
  have h := p.sq_mean_le_mean_sq fun z => √(f z)
  simp only [sq_sqrt (hf _)] at h
  exact le_sqrt_of_sq_le h

theorem some_le_mean (p : FiniteLaw Z) (f : Z → ℝ) :
    ∃ z, f z ≤ p.mean f := by
  by_contra! h
  have hp : ∃ z, 0 < p.prob z := by
    by_contra! hs
    have he := sum_nonpos (s := univ) (fun z _ => hs z)
    linarith [p.total]
  obtain ⟨i,hi⟩ := hp
  have ht : p.mean (fun _ => p.mean f) < p.mean f :=
    sum_lt_sum (fun z _ => mul_le_mul_of_nonneg_left (h z).le (p.nonneg z))
      ⟨i,mem_univ i,mul_lt_mul_of_pos_left (h i) hi⟩
  rw [p.mean_const] at ht
  exact lt_irrefl _ ht

namespace Signal
variable (s : Signal V Z T) (G : SimpleGraph V)

def pair (U V' : FiniteLaw V) (d : ℝ) (z : Z) := √(s.cross G U V' z) + d

theorem mix_cross {I : Type} [Fintype I] (p : FiniteLaw I) (U : I → FiniteLaw V)
    (z : Z) :
    s.cross G (mixture p U) (mixture p U) z =
      p.mean fun i => p.mean fun j => s.cross G (U i) (U j) z := by
  unfold cross avoid
  simp_rw [mixture_mean]
  apply congrArg p.mean
  funext i
  rw [mean_comm p (U i) (fun j x =>
    s.w z x * (U j).mean (fun y => if G.Adj y x then 0 else s.w z y))]
  simp_rw [FiniteLaw.mean_mul_const]

theorem mix_pair {I : Type} [Fintype I] (p : FiniteLaw I) (U : I → FiniteLaw V)
    (d : ℝ) :
    p.mean (fun i => p.mean fun j => s.law.mean (s.pair G (U i) (U j) d)) ≤
      s.law.mean (s.pair G (mixture p U) (mixture p U) d) := by
  have h (i : I) := mean_comm p s.law (fun j => s.pair G (U i) (U j) d)
  simp_rw [h]
  rw [mean_comm p s.law (fun i z => p.mean fun j => s.pair G (U i) (U j) d z)]
  apply s.law.mean_mono
  intro z
  unfold pair
  simp_rw [FiniteLaw.mean_add, FiniteLaw.mean_const]
  rw [s.mix_cross G p U]
  apply add_le_add_left
  apply le_trans _ (mean_root p _ (fun i => p.mean_nonneg fun j => s.cross_nonneg G (U i) (U j) z))
  exact p.mean_mono fun i => mean_root _ _ fun j => s.cross_nonneg G (U i) (U j) z

/-- Average over all the remaining positions first, then select a row.
Here d is the small deficit, and a is the lower bound on the edge score. -/
theorem choose_row [DecidableEq J] (U : J → FiniteLaw V)
    {R : FiniteLaw V} {M d a : ℝ} (hden : s.dense G R M a)
    (hU : ∀ i ∈ A, Dominated (U i) R M)
    (hd : 0 < d) (ha : 0 ≤ a) (hda : 8*d ≤ a^2) (hh : 1 ≤ A.card*d) :
    ∃ i ∈ A, (∑ j ∈ A.erase i, s.law.mean (s.pair G (U i) (U j) d)) ≤
      ((A.erase i).card : ℝ) - 2 * A.card*d := by
  have hn : A.Nonempty := by
    by_contra! h; simp [h] at hh; linarith
  let p := uniformOn A hn
  let f := fun i j => s.law.mean (s.pair G (U i) (U j) d)
  let u := fun i : A => U i.val
  have hu : Dominated (mixture p u) R M := fun x =>
    (p.mean_mono (fun i => hU i.val i.property x)).trans_eq (p.mean_const _)
  have hz := s.cross_small G ha (hden _ hu)
  have hm := s.mix_pair G p u d
  unfold pair at hm
  rw [FiniteLaw.mean_add,FiniteLaw.mean_const] at hm
  obtain ⟨i,hi⟩ := some_le_mean p (fun i : A => p.mean fun j : A => f i.val j.val)
  replace hi := hi.trans hm
  have h' : p.mean (fun j : A => f i.val j.val) ≤ 1 - 3*d := by
    apply hi.trans
    linarith only [hz,hda]
  rw [show p = uniformOn A hn from rfl,uniformOn_mean hn (f i.val)] at h'
  have hac : 0 < (A.card : ℝ) := by exact_mod_cast card_pos.mpr hn
  rw [div_le_iff₀ hac, ← add_sum_erase _ _ i.property] at h'
  have h0 : 0 ≤ f i.val i.val :=
    s.law.mean_nonneg fun z => add_nonneg (sqrt_nonneg _) hd.le
  refine ⟨i.val,i.property,?_⟩
  change (∑ j ∈ A.erase i.val, f i.val j) ≤ _
  rw [card_erase_of_mem i.property, Nat.cast_sub (card_pos.mpr hn), Nat.cast_one]
  linarith only [h',hh,h0]

end Signal
end
end LocallyRamsey.Short

end

/- Adapted from LocallyRamsey.Short.Row -/
section

namespace LocallyRamsey.Short
open Finset Real Power
open scoped Classical
noncomputable section

variable {V Z J : Type} [Fintype V] [Fintype Z] {T : ℝ} {A : Finset J}

theorem prod_exp_bound (f : J → ℝ) (h : ∀ j ∈ A, 0 ≤ f j) {c : ℝ}
    (hs : (∑ j ∈ A, f j) ≤ A.card + c) : (∏ j ∈ A, f j) ≤ exp c := by
  apply (prod_le_prod h (fun j _ => show f j ≤ exp (f j - 1) by
    linarith only [add_one_le_exp (f j-1)])).trans
  rw [← exp_sum, exp_le_exp, sum_sub_distrib]
  simpa using (sub_le_iff_le_add'.mpr hs : (∑ j ∈ A, f j) - (A.card:ℝ) ≤ c)

namespace Signal
variable (s : Signal V Z T) (G : SimpleGraph V) {d : ℝ}

def adjustment (U W : FiniteLaw V) (d : ℝ) (x : V) (z : Z) :=
  s.w z x * s.avoid G W z x / s.pair G U W d z

def good (U : FiniteLaw V) (W : J → FiniteLaw V) (A : Finset J) (d : ℝ) (x : V) :=
  (∑ j ∈ A, s.law.mean (s.adjustment G U (W j) d x)) ≤ A.card

theorem adjust_pos (U W : FiniteLaw V) (hd : 0 < d) (x : V) (z : Z) :
    0 ≤ s.adjustment G U W d x z := div_nonneg
  (mul_nonneg (s.positive z x).le (s.avoid_nonneg G W z x))
  (add_nonneg (sqrt_nonneg _) hd.le)

theorem adjust_mean (U W : FiniteLaw V) (hd : 0 < d) :
    U.mean (fun x => s.law.mean (s.adjustment G U W d x)) ≤ s.law.mean (s.pair G U W d) := by
  rw [mean_comm U s.law (s.adjustment G U W d)]
  apply s.law.mean_mono
  intro z
  have he : U.mean (fun x => s.adjustment G U W d x z) = s.cross G U W z / s.pair G U W d z := by
    simp only [adjustment, cross, FiniteLaw.mean, ← mul_div_assoc, ← sum_div]
  rw [he]
  have h := s.cross_nonneg G U W z
  apply (div_le_iff₀ (add_pos_of_nonneg_of_pos (sqrt_nonneg _) hd)).mpr
  unfold pair
  nlinarith only [sq_sqrt h, mul_nonneg hd.le (sqrt_nonneg (s.cross G U W z)), sq_nonneg d]

theorem bad_small (U : FiniteLaw V) (W : J → FiniteLaw V) (hd : 0 < d)
    (hs : (∑ j ∈ A, s.law.mean (s.pair G U (W j) d)) ≤
      (A.card:ℝ) - 2 * ((A.card:ℝ)+1)*d) :
    U.mean (fun x => if s.good G U W A d x then (0:ℝ) else 1) ≤ 1-2*d := by
  let a := fun j x => s.law.mean (s.adjustment G U (W j) d x)
  have h : U.mean (fun x => ∑ j ∈ A, a j x) ≤ (A.card:ℝ) - 2 * ((A.card:ℝ)+1)*d := by
    rw [U.mean_sum A a]
    exact (sum_le_sum fun j _ => s.adjust_mean G U (W j) hd).trans hs
  have h0 (x : V) : 0 ≤ ∑ j ∈ A, a j x :=
    sum_nonneg fun j _ => s.law.mean_nonneg (s.adjust_pos G U (W j) hd x)
  have ha : 0 < (A.card:ℝ) := by
    by_contra! ha
    linarith only [h,U.mean_nonneg h0,ha, mul_nonneg (Nat.cast_nonneg A.card) hd.le,hd]
  apply le_of_mul_le_mul_left _ ha
  rw [← FiniteLaw.mean_mul_const]
  apply le_trans _ (h.trans (by linarith))
  apply U.mean_mono
  intro x
  split
  · rw [mul_zero]; exact h0 x
  · rename_i hx
    rw [mul_one]
    exact (not_le.mp hx).le

/-- On each good vertex the product of the corrected row factors has
mean at most one. The factors used to correct it have exponentially
small product on average. -/
theorem row_bound [Fintype J] [DecidableEq J] (U : FiniteLaw V) (W : J → FiniteLaw V)
    (hd : 0 < d)
    (hs : (∑ j ∈ A, s.law.mean (s.pair G U (W j) d)) ≤
      (A.card:ℝ) - 2 * ((A.card:ℝ)+1)*d)
    (L : (J → Z) → V → ℝ) (h0 : ∀ z x, 0 ≤ L z x) (h1 : ∀ z, U.mean (L z) ≤ 1)
    {m : ℝ} (hm : 0 ≤ m) (hl : ∀ z x, L z x ≤ 2*m * ∏ j ∈ A, s.w (z j) x) :
    (iid J s.law).mean (fun z => U.mean (fun x =>
      if s.good G U W A d x then L z x * ∏ j ∈ A, √(s.avoid G (W j) (z j) x) else 0)) ≤
      √(2*m) * exp (-((A.card:ℝ)+1)*d) := by
  let p := iid J s.law
  let q := fun z : J → Z => ∏ j ∈ A, s.pair G U (W j) d (z j)
  let v := fun (z : J → Z) (x : V) => if s.good G U W A d x then
    2*m * ∏ j ∈ A, s.adjustment G U (W j) d x (z j) else 0
  let F := fun (z : J → Z) (x : V) => if s.good G U W A d x then
    L z x * ∏ j ∈ A, √(s.avoid G (W j) (z j) x) else 0
  have hq (j : J) (z : Z) : 0 < s.pair G U (W j) d z :=
    add_pos_of_nonneg_of_pos (sqrt_nonneg _) hd
  have q0 (z : J → Z) : 0 ≤ q z := prod_nonneg fun j _ => (hq j _).le
  have v0 (z : J → Z) (x : V) : 0 ≤ v z x := by
    unfold v; split
    · exact mul_nonneg (by positivity) (prod_nonneg fun j _ => s.adjust_pos G U _ hd _ _)
    · exact le_rfl
  have hq' : p.mean q ≤ exp (2 * (-((A.card:ℝ)+1)*d)) := by
    unfold p q
    rw [iid_prod s.law A (fun j => s.pair G U (W j) d)]
    exact prod_exp_bound _ (fun j _ => s.law.mean_nonneg fun z => (hq j z).le) (by linarith)
  have hv' : p.mean (fun z => U.mean (v z)) ≤ 2*m := by
    rw [mean_comm p U v]
    apply le_trans _ (U.mean_const (2*m)).le
    apply U.mean_mono
    intro x
    by_cases hx : s.good G U W A d x
    · simp only [v,hx,ite_true,FiniteLaw.mean_mul_const]
      unfold p
      rw [iid_prod s.law A (fun j => s.adjustment G U (W j) d x)]
      apply mul_le_of_le_one_right (by positivity)
      rw [← exp_zero]
      exact prod_exp_bound _ (fun j _ => s.law.mean_nonneg (s.adjust_pos G U _ hd x))
        (by rw [add_zero]; exact hx)
    · simp only [v,hx,ite_false,FiniteLaw.mean_const]
      positivity
  have bound (z : J → Z) (x : V) :
      F z x ^ 2 ≤ L z x * (q z * v z x) := by
    by_cases hx : s.good G U W A d x
    · simp only [v,F,hx,ite_true,mul_pow,← prod_pow]
      simp_rw [sq_sqrt (s.avoid_nonneg G _ _ _)]
      have eq : q z * (∏ j ∈ A, s.adjustment G U (W j) d x (z j)) =
          (∏ j ∈ A, s.w (z j) x) * ∏ j ∈ A, s.avoid G (W j) (z j) x := by
        unfold q
        rw [← prod_mul_distrib, ← prod_mul_distrib]
        exact prod_congr rfl fun j _ => mul_div_cancel₀ _ (hq j _).ne'
      rw [mul_left_comm (q z) (2*m), eq, ← mul_assoc (2*m), sq, mul_assoc (L z x)]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hl z x)
        (prod_nonneg fun j _ => s.avoid_nonneg G _ _ _)) (h0 z x)
    · simp [v,F,hx]
  have pt (z : J → Z) : U.mean (F z)^2 ≤ q z * U.mean (v z) := by
    have h := mean_cauchy U (h0 z) (fun x => mul_nonneg (q0 z) (v0 z x)) (bound z)
    rw [U.mean_mul_const] at h
    exact h.trans (mul_le_of_le_one_left (mul_nonneg (q0 z) (U.mean_nonneg (v0 z))) (h1 z))
  have h := (mean_cauchy p q0 (fun z => U.mean_nonneg (v0 z)) pt).trans
    (mul_le_mul hq' hv' (p.mean_nonneg fun z => U.mean_nonneg (v0 z)) (exp_pos _).le)
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, sq_sqrt (by positivity), ← exp_nat_mul, mul_comm]
  push_cast
  exact h

end Signal
end
end LocallyRamsey.Short

end

/- Adapted from LocallyRamsey.Short.Partition -/
section

namespace LocallyRamsey.Short
open Finset Real Power
open scoped Classical
noncomputable section

variable {V I : Type} [Fintype V] [Fintype I] [DecidableEq I]
  {A : Finset I} {i : I} {f g : I → V → ℝ}

def Free (G : SimpleGraph V) (A : Finset I) (x : I → V) :=
  ∀ i ∈ A, ∀ j ∈ A, i ≠ j → ¬ G.Adj (x j) (x i)

def cut (B : V → Prop) (u : V → ℝ) (x : V) := if B x then u x else 0

def normFactor (R : FiniteLaw V) (u : V → ℝ) : ℝ := max (1/2) (R.mean u)
def weight (R : FiniteLaw V) (u : V → ℝ) (x : V) := u x / normFactor R u

variable (G : SimpleGraph V) (R : FiniteLaw V)

theorem norm_pos (u : V → ℝ) : 0 < normFactor R u :=
  lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/2) (le_max_left _ _)

theorem weight_nonneg {u : V → ℝ} {x : V} (h : 0 ≤ u x) :
    0 ≤ weight R u x := div_nonneg h (norm_pos R u).le

theorem weight_le {u : V → ℝ} {x : V} (h : 0 ≤ u x) : weight R u x ≤ 2 * u x := by
  rw [weight,div_le_iff₀ (norm_pos R u)]
  have hh : 1/2 ≤ normFactor R u := le_max_left _ _
  linarith only [mul_le_mul_of_nonneg_right hh h]

theorem weight_mean (u : V → ℝ) : R.mean (weight R u) = R.mean u / normFactor R u := by
  simp only [weight, FiniteLaw.mean, ← mul_div_assoc, ← sum_div]

theorem weight_one (u : V → ℝ) : R.mean (weight R u) ≤ 1 := by
  rw [weight_mean]
  exact (div_le_one (norm_pos R u)).mpr (le_max_right _ _)

theorem restrict_weight {u : V → ℝ} {x : V} (hu : ∀ y, 0 ≤ u y) {B : V → Prop} (hx : B x) :
    weight R u x ≤ weight R (cut B u) x := by
  have he : cut B u x = u x := if_pos hx
  rw [weight, weight, he]
  apply div_le_div_of_nonneg_left (hu x) (norm_pos R _)
  apply max_le_max le_rfl
  apply R.mean_mono
  intro y
  unfold cut
  split; exact le_rfl; exact hu y

def integral (A : Finset I) (f : I → V → ℝ) : ℝ :=
  (iid I R).mean fun x => if Free G A x then ∏ j ∈ A, weight R (f j) (x j) else 0

theorem integral_le (hf : ∀ j ∈ A, ∀ x, 0 ≤ f j x) :
    integral G R A f ≤ ∏ j ∈ A, R.mean (weight R (f j)) := by
  rw [← iid_prod R A (fun j => weight R (f j))]
  apply FiniteLaw.mean_mono
  intro x
  split
  · exact le_rfl
  · exact prod_nonneg fun j hj => weight_nonneg R (hf j hj _)

theorem integral_unit (hf : ∀ j ∈ A, ∀ x, 0 ≤ f j x) : integral G R A f ≤ 1 :=
  (integral_le G R hf).trans (prod_le_one
    (fun j hj => R.mean_nonneg fun x => weight_nonneg R (hf j hj x))
    (fun j _ => weight_one R (f j)))

theorem integral_eq (h : ∀ i ∈ A, f i = g i) : integral G R A f = integral G R A g := by
  apply congrArg (iid I R).mean
  funext x
  congr 1
  exact prod_congr rfl fun i hi => by rw [h i hi]

/-- Split the integral according to a condition on one vertex. In either
part further restriction only decreases the normalizing denominator. -/
theorem integral_split (hi : i ∈ A) (hf : ∀ j ∈ A, ∀ x, 0 ≤ f j x) (B : V → Prop) :
    integral G R A f ≤ integral G R A (Function.update f i (cut (fun x => ¬ B x) (f i))) +
      R.mean (fun u => if B u then weight R (f i) u *
        integral G R (A.erase i) (fun j => cut (fun y => ¬ G.Adj y u) (f j)) else 0) := by
  let g := Function.update f i (cut (fun x => ¬ B x) (f i))
  let F := fun u j => cut (fun y => ¬ G.Adj y u) (f j)
  let term := fun (W : Finset I) (a : I → V → ℝ) (x : I → V) =>
    if Free G W x then ∏ j ∈ W, weight R (a j) (x j) else 0
  have hnn (j : I) (hj : j ∈ A) (x : V) : 0 ≤ g j x := by
    by_cases h : j = i
    · subst j
      unfold g; rw [Function.update_self]
      unfold cut; split; exact hf i hi x; exact le_rfl
    · unfold g; rw [Function.update_of_ne h]; exact hf j hj x
  have aux (x : I → V) (u : V) :
      term A f (Function.update x i u) ≤ term A g (Function.update x i u) +
      (if B u then weight R (f i) u * term (A.erase i) (F u) x else 0) := by
    let y := Function.update x i u
    have hg : 0 ≤ term A g y := by
      unfold term
      split
      · exact prod_nonneg fun j hj => weight_nonneg R (hnn j hj _)
      · exact le_rfl
    have hrest : 0 ≤ term (A.erase i) (F u) x := by
      unfold term
      split
      · apply prod_nonneg
        intro j hj
        apply weight_nonneg
        unfold F cut
        split; exact hf j (mem_erase.mp hj).2 _; exact le_rfl
      · exact le_rfl
    have hy (j : I) (hj : j ∈ A.erase i) : y j = x j :=
      Function.update_of_ne (mem_erase.mp hj).1 _ _
    have hyi : y i = u := Function.update_self _ _ _
    change term A f y ≤ term A g y + _
    by_cases hh : Free G A y
    · by_cases hB : B u
      · rw [if_pos hB]
        apply le_add_of_nonneg_of_le hg
        have he : Free G (A.erase i) x := by
          intro a ha b hb hab
          rw [← hy a ha,← hy b hb]
          exact hh a (mem_erase.mp ha).2 b (mem_erase.mp hb).2 hab
        unfold term
        rw [if_pos hh,if_pos he,← mul_prod_erase _ _ hi,hyi]
        apply mul_le_mul_of_nonneg_left _ (weight_nonneg R (hf i hi u))
        apply prod_le_prod (fun j hj => weight_nonneg R (hf j (mem_erase.mp hj).2 _))
        intro j hj
        rw [hy j hj]
        apply restrict_weight R (hf j (mem_erase.mp hj).2)
        rw [← hy j hj, ← hyi]
        exact hh i hi j (mem_erase.mp hj).2 (mem_erase.mp hj).1.symm
      · rw [if_neg hB,add_zero]
        unfold term
        rw [if_pos hh,if_pos hh]
        apply prod_le_prod (fun j hj => weight_nonneg R (hf j hj _))
        intro j hj
        unfold g
        by_cases h : j = i
        · subst j
          rw [Function.update_self,hyi]
          exact restrict_weight R (hf i hi) hB
        · rw [Function.update_of_ne h]
    · have hz : term A f y = 0 := if_neg hh
      rw [hz]
      apply add_nonneg hg
      split; exact mul_nonneg (weight_nonneg R (hf i hi _)) hrest; exact le_rfl
  change (iid I R).mean (term A f) ≤ (iid I R).mean (term A g) + _
  rw [refresh R i (term A f),refresh R i (term A g)]
  have h := (iid I R).mean_mono (fun x => R.mean_mono (aux x))
  simp_rw [FiniteLaw.mean_add] at h
  rw [mean_comm (iid I R) R (fun x u => if B u then
    weight R (f i) u * term (A.erase i) (F u) x else 0)] at h
  apply h.trans
  apply add_le_add_right
  apply R.mean_mono
  intro u
  by_cases hb : B u
  · simp only [hb,ite_true,FiniteLaw.mean_mul_const]; exact le_rfl
  · simp [hb,FiniteLaw.mean_const]

end
end LocallyRamsey.Short

end

/- Adapted from LocallyRamsey.Short.Patch -/
section

namespace LocallyRamsey.Short
open Finset Real Power
open scoped Classical
noncomputable section

variable {I J Z : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Fintype Z]
  {A : Finset I} {b : I → J}

def patch (A : Finset I) (b : I → J) (z : J → Z) (t : I → Z) (j : J) :=
  if h : ∃ i ∈ A, b i = j then t h.choose else z j

omit [Fintype I] [Fintype J] [DecidableEq I] [Fintype Z] in
theorem patch_on (hb : Set.InjOn b A) (z : J → Z) (t : I → Z) {i : I} (hi : i ∈ A) :
    patch A b z t (b i) = t i := by
  have h : ∃ k ∈ A, b k = b i := ⟨i,hi,rfl⟩
  rw [patch, dif_pos h, hb h.choose_spec.1 hi h.choose_spec.2]

omit [Fintype I] [Fintype J] [DecidableEq I] [Fintype Z] in
theorem patch_off (z : J → Z) (t : I → Z) {j : J} (hj : j ∉ A.image b) :
    patch A b z t j = z j := dif_neg (fun h => hj (mem_image.mpr h))

theorem refresh_many (p : FiniteLaw Z) (hb : Set.InjOn b A) (f : (J → Z) → ℝ) :
    (iid J p).mean f = (iid J p).mean fun z =>
      (iid I p).mean (fun t => f (patch A b z t)) := by
  induction A using Finset.induction_on generalizing f with
  | empty =>
    have he (z : J → Z) (t : I → Z) : patch ∅ b z t = z := by
      funext j
      exact patch_off z t (by simp)
    simp_rw [he,FiniteLaw.mean_const]
  | @insert i A hi ih =>
    have hs : Set.InjOn b A := hb.mono (fun k hk => mem_insert_of_mem hk)
    have e (z : J → Z) (t : I → Z) :
        patch (insert i A) b z t = Function.update (patch A b z t) (b i) (t i) := by
      funext j
      by_cases h : j = b i
      · subst j
        rw [Function.update_self, patch_on hb z t (mem_insert_self _ _)]
      rw [Function.update_of_ne h]
      by_cases hj : j ∈ A.image b
      · obtain ⟨k,hk,rfl⟩ := mem_image.mp hj
        rw [patch_on hs z t hk, patch_on hb z t (mem_insert_of_mem hk)]
      · rw [patch_off z t hj, patch_off z t (by simp [h,hj])]
    have e' (z : J → Z) (t : I → Z) (u : Z) :
        patch A b z (Function.update t i u) = patch A b z t := by
      funext j
      by_cases hj : j ∈ A.image b
      · obtain ⟨k,hk,rfl⟩ := mem_image.mp hj
        rw [patch_on hs _ _ hk, patch_on hs _ _ hk, Function.update_of_ne (by grind : k ≠ i)]
      rw [patch_off _ _ hj,patch_off _ _ hj]
    rw [refresh p (b i) f, ih hs]
    apply congrArg (iid J p).mean
    funext z
    symm
    rw [refresh p i]
    simp_rw [e,e',Function.update_self]

end
end LocallyRamsey.Short

end

/- Adapted from LocallyRamsey.Short.Product -/
section

namespace LocallyRamsey.Short
open Finset Real Power
open scoped Classical
noncomputable section

namespace Signal
variable {V Z I : Type} [Fintype V] [Fintype Z] [Fintype I] [DecidableEq I]
  {T : ℝ} (s : Signal V Z T)

def weights (A : Finset I) (z : I → Z) (x : V) := ∏ i ∈ A, s.w (z i) x

omit [Fintype V] [Fintype I] [DecidableEq I] in
theorem weight_bounds (A : Finset I) (z : I → Z) (x : V) :
    (T^A.card)⁻¹ ≤ s.weights A z x ∧ s.weights A z x ≤ T^A.card := by
  have ht := zero_lt_one.trans_le s.scale
  constructor
  · rw [← inv_pow, ← prod_const]
    exact prod_le_prod (fun _ _ => (inv_pos.mpr ht).le) fun i _ => (s.bounds (z i) x).1
  · rw [← prod_const]
    exact prod_le_prod (fun i _ => (s.positive (z i) x).le) fun i _ => (s.bounds (z i) x).2

omit [Fintype V] in
theorem weight_mean (A : Finset I) (x : V) :
    (iid I s.law).mean (fun z => s.weights A z x) = 1 := by
  unfold weights
  rw [iid_prod s.law A (fun _ z => s.w z x)]
  simp [s.balanced]

omit [Fintype V] [Fintype I] in
theorem update_weights {A : Finset I} {i : I} (hi : i ∉ A) (z : I → Z) (w : Z) (x : V) :
    s.weights A (Function.update z i w) x = s.weights A z x := by
  exact prod_congr rfl fun j hj => by rw [Function.update_of_ne (by grind : j ≠ i)]

omit [Fintype I] [DecidableEq I] in
theorem weight_cap (P : FiniteLaw V) {D : ℕ} {A : Finset I} (hA : A.card ≤ D)
    (z : I → Z) (x : V) : s.weights A z x ≤ (T^D)^2 * P.mean (s.weights A z) := by
  have ht := zero_lt_one.trans_le s.scale
  have hp : 0 < T^D := by positivity
  have h := pow_le_pow_right₀ s.scale hA
  have hm := (mean_mass P (s.weight_bounds A z)).1
  have h1 := mul_le_mul_of_nonneg_left ((inv_anti₀ (by positivity) h).trans hm) hp.le
  rw [mul_inv_cancel₀ hp.ne'] at h1
  linarith only [mul_le_mul_of_nonneg_left h1 hp.le, (s.weight_bounds A z x).2, h]

theorem variation {P : FiniteLaw V} {D : ℕ} {ε : ℝ} (he : 0 < ε)
    (hs : ∀ Q, Dominated Q P (((T^2)^D)^2) → s.energy Q ≤ s.energy P + ε^2)
    (A : Finset I) (hA : A.card ≤ D) :
    (iid I (s.shifted P).law).mean (fun z => |P.mean ((s.shifted P).weights A z) - 1|) ≤
      A.card * (3*ε) := by
  let g := s.shifted P
  induction A using Finset.induction_on with
  | empty =>
    have h (z : I → Z) : (s.shifted P).weights ∅ z = fun _ => 1 := by funext x; simp [weights]
    simp [h, FiniteLaw.mean_const]
  | @insert i A hi ih =>
    rw [card_insert_of_notMem hi] at hA ⊢
    have ha : A.card ≤ D := by omega
    have ht : 0 < T := zero_lt_one.trans_le s.scale
    have hm (z : I → Z) : 0 < P.mean (g.weights A z) :=
      lt_of_lt_of_le (by positivity : 0 < ((T^2)^A.card)⁻¹) (mean_mass P (g.weight_bounds A z)).1
    have hf (z : I → Z) (x : V) : 0 < g.weights A z x :=
      prod_pos fun j _ => g.positive (z j) x
    have hh := s.stable_step (iid I g.law) (g.weights A) hf hm (g.weight_mean A)
      (g.weight_cap P ha) he hs
    let M := fun z => P.mean (g.weights A z)
    have hd : (iid I g.law).mean (fun z => |P.mean (g.weights (insert i A) z) - M z|) ≤ 3*ε := by
      rw [refresh _ i]
      have h0 (z : I → Z) (w : Z) :
          g.weights (insert i A) (Function.update z i w) =
            fun x => g.weights A z x * g.w w x := by
        funext x
        unfold weights
        rw [prod_insert hi, Function.update_self, mul_comm]
        exact congrArg (fun a => a * g.w w x) (g.update_weights hi z w x)
      have h1 (z : I → Z) (w : Z) : M (Function.update z i w) = M z :=
        congrArg P.mean (funext (g.update_weights hi z w))
      simp_rw [h0,h1]
      exact hh
    push_cast
    rw [add_mul, one_mul, add_comm]
    apply le_trans _ (add_le_add hd (ih ha))
    rw [← FiniteLaw.mean_add]
    exact FiniteLaw.mean_mono _ fun z => abs_sub_le _ (M z) _

end Signal
end
end LocallyRamsey.Short

end

/- Adapted from LocallyRamsey.Short.Experiment -/
section

namespace LocallyRamsey.Short
open Finset Real Power
open scoped Classical
noncomputable section

variable {V I J Z : Type} [Fintype V] [Fintype I] [DecidableEq I] [Fintype J]
  [DecidableEq J] [Fintype Z] {T : ℝ} {A : Finset I} {i : I}
  {f : I → V → ℝ} {S : I → Finset J}

def mass (R : FiniteLaw V) (A : Finset I) (f : I → V → ℝ) :=
  ∏ i ∈ A, √(R.mean (f i))

def positiveLaw (R : FiniteLaw V) (u : V → ℝ) : FiniteLaw V :=
  if h : (∀ x, 0 ≤ u x) ∧ 0 < R.mean u then {
    prob := fun x => R.prob x * u x / R.mean u
    nonneg := fun x => div_nonneg (mul_nonneg (R.nonneg x) (h.1 x)) h.2.le
    total := by rw [← sum_div]; exact div_self h.2.ne'
  } else R

theorem law_mean {R : FiniteLaw V} {u : V → ℝ} (hu : ∀ x, 0 ≤ u x) (hm : 0 < R.mean u)
    (g : V → ℝ) : R.mean u * (positiveLaw R u).mean g = R.mean (fun x => u x * g x) := by
  rw [positiveLaw,dif_pos ⟨hu,hm⟩]
  unfold FiniteLaw.mean
  rw [mul_sum]
  apply sum_congr rfl
  intro x _
  change R.mean u * (R.prob x * u x / R.mean u * g x) = _
  rw [← mul_assoc, mul_div_cancel₀ _ hm.ne', mul_assoc]

omit [Fintype I] [DecidableEq I] in
theorem mass_nonneg (R : FiniteLaw V) (A : Finset I) (f : I → V → ℝ) :
    0 ≤ mass R A f := prod_nonneg fun _ _ => sqrt_nonneg _

namespace Signal
variable (s : Signal V Z T) (G : SimpleGraph V) (R : FiniteLaw V)

def fill (S : I → Finset J) (f : I → V → ℝ) (z : J → Z) (i : I) (x : V) :=
  f i x * s.weights (S i) z x

def experiment (A : Finset I) (S : I → Finset J) (f : I → V → ℝ) :=
  (iid J s.law).mean fun z => integral G R A (s.fill S f z)

omit [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Fintype V] in
theorem fill_nonneg (hf : ∀ j ∈ A, ∀ x, 0 ≤ f j x) (S : I → Finset J)
    (z : J → Z) : ∀ j ∈ A, ∀ x, 0 ≤ s.fill S f z j x :=
  fun j hj x => mul_nonneg (hf j hj x) (prod_nonneg fun _ _ => (s.positive _ x).le)

def core (A : Finset I) (S : I → Finset J) (i : I) (b : I → J) :=
  Set.InjOn b (A.erase i) ∧ S i = (A.erase i).image b ∧
    ∀ j ∈ A.erase i, S j ∩ S i = {b j}

omit [Fintype I] [Fintype J] [Fintype V] in
theorem pivot_fill {b : I → J} (hc : core A S i b) (z : J → Z) (t : I → Z) (x : V) :
    s.fill S f (patch (A.erase i) b z t) i x =
      f i x * ∏ j ∈ A.erase i, s.w (t j) x := by
  unfold fill weights
  rw [hc.2.1, prod_image hc.1]
  congr 1
  exact prod_congr rfl fun j hj => by rw [patch_on hc.1 z t hj]

omit [Fintype I] [Fintype J] [Fintype V] in
theorem rest_fill {b : I → J} (hc : core A S i b) (z : J → Z) (t : I → Z)
    {j : I} (hj : j ∈ A.erase i) (x : V) :
    s.fill S f (patch (A.erase i) b z t) j x =
      f j x * s.w (t j) x * s.weights (S j \ S i) z x := by
  unfold fill weights
  rw [← prod_inter_mul_prod_sdiff (S j) (S i), hc.2.2 j hj, prod_singleton,
    patch_on hc.1 z t hj, mul_assoc]
  congr 2
  exact prod_congr rfl fun k hk => by
    rw [patch_off _ _ (by rw [← hc.2.1]; exact (mem_sdiff.mp hk).2)]

def nextWeight (G : SimpleGraph V) (f : I → V → ℝ) (t : I → Z) (x : V) (j : I) (y : V) :=
  if G.Adj y x then 0 else f j y * s.w (t j) y

def rowWeight (f : I → V → ℝ) (A : Finset I) (i : I) (t : I → Z) (x : V) :=
  f i x * ∏ j ∈ A.erase i, s.w (t j) x

theorem experiment_split (hi : i ∈ A) (hf : ∀ j ∈ A, ∀ x, 0 ≤ f j x)
    {b : I → J} (hc : core A S i b) (B : V → Prop) :
    s.experiment G R A S f ≤
    s.experiment G R A S (Function.update f i (cut (fun x => ¬ B x) (f i))) +
    (iid I s.law).mean (fun t => R.mean (fun x => if B x then
      weight R (s.rowWeight f A i t) x *
      s.experiment G R (A.erase i) (fun j => S j \ S i) (s.nextWeight G f t x) else 0)) := by
  let g := Function.update f i (cut (fun x => ¬ B x) (f i))
  let D := A.erase i
  let S' := fun j => S j \ S i
  let F := fun z t => s.fill S f (patch D b z t)
  let tail₁ := fun z t x => if B x then weight R (s.rowWeight f A i t) x *
      integral G R D (s.fill S' (s.nextWeight G f t x) z) else 0
  have step (z : J → Z) (t : I → Z) :
      integral G R A (F z t) ≤ integral G R A (s.fill S g (patch D b z t)) +
        R.mean (tail₁ z t) := by
    apply (integral_split G R hi (s.fill_nonneg hf S _) B).trans_eq
    congr 1
    · apply integral_eq
      intro j _
      by_cases hj : j = i
      · subst j
        rw [Function.update_self]
        funext x
        unfold fill g
        rw [Function.update_self]
        unfold cut
        split <;> simp
      · rw [Function.update_of_ne hj]
        unfold fill g
        rw [Function.update_of_ne hj]
    · apply congrArg R.mean
      funext x
      unfold tail₁
      have hp : F z t i = s.rowWeight f A i t := funext (s.pivot_fill hc z t)
      have he : integral G R D (fun j => cut (fun y => ¬G.Adj y x) (F z t j)) =
          integral G R D (s.fill S' (s.nextWeight G f t x) z) := by
        apply integral_eq
        intro j hj
        funext y
        unfold cut F
        rw [s.rest_fill hc z t hj]
        unfold fill nextWeight
        by_cases hy : G.Adj y x <;> simp [hy,S']
      simp only [F,D] at hp he ⊢
      rw [hp,he]
  unfold experiment
  rw [refresh_many s.law hc.1, refresh_many s.law hc.1
    (fun z => integral G R A (s.fill S g z))]
  have hh := (iid J s.law).mean_mono fun z => (iid I s.law).mean_mono (step z)
  simp_rw [FiniteLaw.mean_add] at hh
  apply hh.trans_eq
  congr 1
  rw [mean_comm (iid J s.law) (iid I s.law) (fun z t => R.mean (tail₁ z t))]
  apply congrArg (iid I s.law).mean
  funext t
  rw [mean_comm (iid J s.law) R (fun z => tail₁ z t)]
  apply congrArg R.mean
  funext x
  unfold tail₁
  by_cases hx : B x
  · simp only [hx,ite_true,FiniteLaw.mean_mul_const]; rfl
  · simp [hx,FiniteLaw.mean_const]

end Signal
end
end LocallyRamsey.Short

end

/- Adapted from LocallyRamsey.Short.Pairing -/
section

namespace LocallyRamsey.Short
open Finset Real Power
open scoped Classical
noncomputable section

namespace Signal
variable {I J : Type} [DecidableEq I] [DecidableEq J] {A : Finset I} {S : I → Finset J}

def hits (A : Finset I) (S : I → Finset J) (j : J) := A.filter fun i => j ∈ S i

omit [DecidableEq I] in
@[simp] theorem mem_hits {j : J} {i : I} : i ∈ hits A S j ↔ i ∈ A ∧ j ∈ S i :=
  mem_filter

def coversPairs (A : Finset I) (S : I → Finset J) :=
  ∀ i ∈ A, ∀ j ∈ A, i ≠ j → ∃ k, hits A S k = {i,j}

def paired (A : Finset I) (S : I → Finset J) :=
  ∀ i ∈ A, ∃ b, core A S i b

theorem paired.erase (hp : paired A S) {i : I} (hi : i ∈ A) :
    paired (A.erase i) (fun j => S j \ S i) := by
  intro j hj
  obtain ⟨b,hb,hs,h⟩ := hp j (mem_erase.mp hj).2
  have hi' : i ∈ A.erase j := mem_erase.mpr ⟨(mem_erase.mp hj).1.symm,hi⟩
  have hsub : (A.erase i).erase j ⊆ A.erase j := erase_subset_erase _ (erase_subset _ _)
  refine ⟨b,hb.mono (coe_subset.mpr hsub),?_,?_⟩
  · ext k
    rw [mem_sdiff, hs, mem_image, mem_image]
    constructor
    · rintro ⟨⟨x,hx,rfl⟩,hn⟩
      have hne : x ≠ i := by
        rintro rfl
        have he : b x ∈ S x ∩ S j := by rw [h _ hi']; simp
        exact hn (mem_inter.mp he).1
      exact ⟨x,by simp at hx ⊢; tauto,rfl⟩
    · rintro ⟨x,hx,rfl⟩
      refine ⟨⟨x,hsub hx,rfl⟩,?_⟩
      intro hxi
      have hmem : b x ∈ S i ∩ S j := mem_inter.mpr
        ⟨hxi, by rw [hs]; exact mem_image_of_mem b (hsub hx)⟩
      rw [h _ hi',mem_singleton] at hmem
      exact (mem_erase.mp (mem_erase.mp hx).2).1 (hb (hsub hx) hi' hmem)
  · intro x hx
    have hi'' : b x ∉ S i := by
      intro hxi
      have hmem : b x ∈ S i ∩ S j := mem_inter.mpr
        ⟨hxi, by rw [hs]; exact mem_image_of_mem b (hsub hx)⟩
      rw [h _ hi',mem_singleton] at hmem
      exact (mem_erase.mp (mem_erase.mp hx).2).1 (hb (hsub hx) hi' hmem)
    have eq : (S x \ S i) ∩ (S j \ S i) = (S x ∩ S j) \ S i := by
      ext k
      simp only [mem_inter,mem_sdiff]
      tauto
    rw [eq,h x (hsub hx)]
    exact sdiff_eq_self_of_disjoint (disjoint_singleton_left.mpr hi'')

theorem paired.two (hp : paired A S) (k : J) : (hits A S k).card ≤ 2 := by
  by_cases h : (hits A S k).Nonempty
  · obtain ⟨i,hi⟩ := h
    obtain ⟨ha,hk⟩ := mem_hits.mp hi
    obtain ⟨b,hb,hs,h⟩ := hp i ha
    rw [hs] at hk
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hk
    have ht : hits A S (b j) ⊆ {i,j} := by
      intro x hx
      by_cases he : x = i
      · simp [he]
      obtain ⟨hx,hk⟩ := mem_hits.mp hx
      have hx' := mem_erase.mpr ⟨he,hx⟩
      have hh : b j ∈ S x ∩ S i :=
        mem_inter.mpr ⟨hk,by rw [hs]; exact mem_image_of_mem b hj⟩
      rw [h x hx',mem_singleton] at hh
      simp [hb hj hx' hh]
    exact (card_le_card ht).trans (by simpa using card_insert_le i ({j} : Finset I))
  · simp [not_nonempty_iff_eq_empty.mp h]

/-- Choose exactly one reserved observation for each unordered pair. -/
theorem reserve [Fintype J] [Nonempty J] (h : coversPairs A S) :
    ∃ M : Finset J, paired A (fun i => S i ∩ M) := by
  let C := fun k : J => hits A S k
  -- Choose one representative in every nonempty fibre of the map C.
  let pick := fun H : Finset I => if e : ∃ k, C k = H then {e.choose} else (∅ : Finset J)
  let M := univ.filter fun k => (C k).card = 2 ∧ k ∈ pick (C k)
  by_cases hj : Nonempty J
  · let b := fun i j : I => if e : ∃ k, C k = {i,j} then e.choose else Classical.choice hj
    have be (i j : I) (hi : i ∈ A) (hja : j ∈ A) (hne : i ≠ j) :
        C (b i j) = {i,j} ∧ b i j ∈ M := by
      have e : ∃ k, C k = {i,j} := h i hi j hja hne
      have eq : b i j = e.choose := dif_pos e
      refine ⟨by rw [eq]; exact e.choose_spec,?_⟩
      rw [eq,mem_filter,e.choose_spec]
      simp [pick,e,hne]
    refine ⟨M,?_⟩
    intro i hi
    have he (j : I) (hj : j ∈ A.erase i) := be i j hi (mem_erase.mp hj).2 (mem_erase.mp hj).1.symm
    have hb (j : I) (hj : j ∈ A.erase i) : b i j ∈ S j ∩ M ∧ b i j ∈ S i ∩ M := by
      have h1 : j ∈ C (b i j) := by rw [(he j hj).1]; simp
      have h2 : i ∈ C (b i j) := by rw [(he j hj).1]; simp
      exact ⟨mem_inter.mpr ⟨(mem_hits.mp h1).2,(he j hj).2⟩,
        mem_inter.mpr ⟨(mem_hits.mp h2).2,(he j hj).2⟩⟩
    have cover (k : J) (hk : k ∈ S i ∩ M) : ∃ j ∈ A.erase i, b i j = k := by
      obtain ⟨hk1,hk2⟩ := mem_inter.mp hk
      obtain ⟨_,hl,hp⟩ := mem_filter.mp hk2
      have hi' : i ∈ C k := mem_hits.mpr ⟨hi,hk1⟩
      obtain ⟨j,hj⟩ := card_eq_one.mp (show ((C k).erase i).card = 1 by
        rw [card_erase_of_mem hi',hl])
      have hc : C k = {i,j} := by rw [← hj,insert_erase hi']
      have hmem := mem_erase.mp (show j ∈ (C k).erase i by simp [hj])
      refine ⟨j,mem_erase.mpr ⟨hmem.1,(mem_hits.mp hmem.2).1⟩,?_⟩
      have h0 : ∃ l, C l = {i,j} := ⟨k,hc⟩
      rw [hc] at hp
      unfold pick at hp
      rw [dif_pos h0, mem_singleton] at hp
      exact (dif_pos h0).trans hp.symm
    refine ⟨b i,?_,?_,?_⟩
    · intro j hj l hl hbl
      have eq := (he j hj).1
      rw [hbl,(he l hl).1] at eq
      have hj' : j ∈ ({i,l} : Finset I) := by rw [eq]; simp
      exact mem_singleton.mp ((mem_insert.mp hj').resolve_left (mem_erase.mp hj).1)
    · exact Subset.antisymm (fun k hk => mem_image.mpr (cover k hk))
        (image_subset_iff.mpr (fun j hj => (hb j hj).2))
    · intro j hj
      apply Subset.antisymm _ (singleton_subset_iff.mpr (mem_inter.mpr (hb j hj)))
      intro k hk
      obtain ⟨hk',hk⟩ := mem_inter.mp hk
      obtain ⟨l,hl,rfl⟩ := cover k hk
      have hj' : j ∈ C (b i l) := mem_hits.mpr ⟨(mem_erase.mp hj).2,(mem_inter.mp hk').1⟩
      rw [(he l hl).1] at hj'
      have hje : j = l := mem_singleton.mp ((mem_insert.mp hj').resolve_left (mem_erase.mp hj).1)
      rw [hje]; simp
  · exact False.elim (hj inferInstance)

end Signal
end
end LocallyRamsey.Short

end

/- Adapted from LocallyRamsey.Short.Shared -/
section

namespace LocallyRamsey.Short
open Finset Real Power
open scoped Classical
noncomputable section

variable {V Z I J : Type} [Fintype V] [Fintype Z] [DecidableEq I] [Fintype J]
  [DecidableEq J] {T : ℝ} {A : Finset I} {S : I → Finset J}

omit [Fintype J] [DecidableEq J] in
theorem prod_mul_prod_sdiff {C A : Finset I} {f : I → ℝ} (h : C ⊆ A) :
    (∏ i ∈ C, f i) * (∏ i ∈ A \ C, f i) = ∏ i ∈ A, f i := by
  rw [mul_comm,prod_sdiff h]

theorem at_most_two (p : FiniteLaw Z) (f : I → Z → ℝ)
    (h : ∀ i ∈ A, ∀ z, 0 ≤ f i z) (ha : A.card ≤ 2) :
    p.mean (fun z => ∏ i ∈ A, √(f i z)) ≤ ∏ i ∈ A, √(p.mean (f i)) := by
  rcases A.eq_empty_or_nonempty with hA|hA
  · simp [hA,FiniteLaw.mean_const]
  obtain ⟨i,hi⟩ := hA
  have hlt : (A.erase i).card ≤ 1 := by rw [card_erase_of_mem hi]; omega
  simp_rw [← mul_prod_erase A _ hi]
  by_cases hz : A.erase i = ∅
  · simpa [hz] using mean_root p (f i) (h i hi)
  obtain ⟨j,hj⟩ := card_eq_one.mp (show (A.erase i).card = 1 from
    le_antisymm hlt (card_pos.mpr (nonempty_iff_ne_empty.mpr hz)))
  simp only [hj,prod_singleton]
  have hj' : j ∈ A := mem_of_mem_erase (show j ∈ A.erase i by simp [hj])
  rw [← sqrt_mul (p.mean_nonneg (h i hi))]
  apply le_sqrt_of_sq_le
  exact mean_cauchy p (h i hi) (h j hj') fun z => by
    rw [mul_pow, sq_sqrt (h i hi z), sq_sqrt (h j hj' z)]

namespace Signal
variable (s : Signal V Z T) (R : FiniteLaw V)

def toll (A : Finset I) (S : I → Finset J) (j : J) : ℕ :=
  if (hits A S j).card ≤ 2 then 0 else (hits A S j).card

def applySlot (S : I → Finset J) (f : I → V → ℝ) (j : J) (z : Z) (i : I) (x : V) :=
  if j ∈ S i then f i x * s.w z x else f i x

omit [Fintype J] in
theorem avg_slot {f : I → V → ℝ} (hf : ∀ i ∈ A, ∀ x, 0 ≤ f i x) (j : J) :
    s.law.mean (fun z => mass R A (s.applySlot S f j z)) ≤
      T^toll A S j * mass R A f := by
  let C := hits A S j
  let F := fun i z => R.mean (fun x => f i x * s.w z x)
  have hsub : C ⊆ A := filter_subset _ _
  have h0 (i : I) (hi : i ∈ C) (z : Z) : 0 ≤ F i z :=
    R.mean_nonneg fun x => mul_nonneg (hf i (hsub hi) x) (s.positive z x).le
  have he (i : I) : s.law.mean (F i) = R.mean (f i) := by
    rw [show F i = (fun z => R.mean fun x => f i x * s.w z x) from rfl,
      mean_comm _ R (fun z x => f i x * s.w z x)]
    simp_rw [FiniteLaw.mean_mul_const,s.balanced,mul_one]
  have split (z : Z) : mass R A (s.applySlot S f j z) =
      (∏ i ∈ C, √(F i z)) * mass R (A \ C) f := by
    unfold mass
    rw [← prod_mul_prod_sdiff hsub]
    congr 1
    · apply prod_congr rfl
      intro i hi
      have h1 := (mem_hits.mp hi).2
      unfold applySlot F
      simp only [h1, ite_true]
    · apply prod_congr rfl
      intro i hi
      have h1 : j ∉ S i := fun h => (mem_sdiff.mp hi).2
        (mem_hits.mpr ⟨(mem_sdiff.mp hi).1,h⟩)
      unfold applySlot
      simp only [h1, ite_false]
  have aux : s.law.mean (fun z => ∏ i ∈ C, √(F i z)) ≤ T^toll A S j * mass R C f := by
    by_cases hc : C.card ≤ 2
    · rw [show toll A S j = 0 from if_pos hc, pow_zero, one_mul]
      simpa only [he,mass] using at_most_two s.law F h0 hc
    rw [show toll A S j = C.card from if_neg hc,← prod_const,mass,← prod_mul_distrib]
    apply le_trans _ (s.law.mean_const _).le
    apply s.law.mean_mono
    intro z
    apply prod_le_prod (fun _ _ => sqrt_nonneg _)
    intro i hi
    have ht := s.scale
    have hm := R.mean_nonneg (hf i (hsub hi))
    have hle : F i z ≤ T * R.mean (f i) := by
      rw [← FiniteLaw.mean_mul_const]
      exact R.mean_mono fun x => by
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_right (s.bounds z x).2 (hf i (hsub hi) x)
    apply sqrt_le_iff.mpr
    refine ⟨mul_nonneg (by linarith) (sqrt_nonneg _),?_⟩
    rw [mul_pow, sq_sqrt hm]
    exact hle.trans (mul_le_mul_of_nonneg_right (by nlinarith) hm)
  simp_rw [split]
  rw [mean_right]
  apply (mul_le_mul_of_nonneg_right aux (mass_nonneg _ _ _)).trans_eq
  rw [mul_assoc]
  exact congrArg (_ * ·) (prod_mul_prod_sdiff hsub)

theorem avg_mass {f : I → V → ℝ} (hf : ∀ i ∈ A, ∀ x, 0 ≤ f i x) (U : Finset J) :
    (iid J s.law).mean (fun z => mass R A (s.fill (fun i => S i ∩ U) f z)) ≤
    T^(∑ j ∈ U, toll A S j) * mass R A f := by
  induction U using Finset.induction_on with
  | empty =>
    have h (z : J → Z) : s.fill (fun i => S i ∩ ∅) f z = f := by
      funext i x
      simp [fill,weights]
    simp_rw [h]
    simp [FiniteLaw.mean_const]
  | @insert j U hj ih =>
    let q := iid J s.law
    let g := s.fill (fun i => S i ∩ U) f
    have he (z : J → Z) (w : Z) :
        s.fill (fun i => S i ∩ insert j U) f (Function.update z j w) =
          s.applySlot S (g z) j w := by
      funext i x
      have hn : j ∉ S i ∩ U := fun h => hj (mem_inter.mp h).2
      unfold fill applySlot g
      dsimp only
      by_cases hk : j ∈ S i
      · have hi : S i ∩ insert j U = insert j (S i ∩ U) := by ext k; simp; grind
        rw [if_pos hk, hi]
        have hw : s.weights (insert j (S i ∩ U)) (Function.update z j w) x =
            s.w w x * s.weights (S i ∩ U) z x := by
          unfold weights
          rw [prod_insert hn,Function.update_self]
          exact congrArg (s.w w x * ·) (s.update_weights hn z w x)
        rw [hw,fill]; ring
      · have hi : S i ∩ insert j U = S i ∩ U := by ext k; simp; grind
        rw [hi,if_neg hk, s.update_weights hn z w x]; rfl
    rw [refresh _ j, sum_insert hj, pow_add, mul_assoc]
    simp_rw [he]
    have ht := zero_lt_one.trans_le s.scale
    apply le_trans _ (mul_le_mul_of_nonneg_left ih (by positivity))
    rw [← FiniteLaw.mean_mul_const]
    exact q.mean_mono fun z => s.avg_slot R (s.fill_nonneg hf _ z) j

end Signal
end
end LocallyRamsey.Short

end

/- Adapted from LocallyRamsey.Short.Design -/
section

namespace LocallyRamsey.Short
open Finset Real Power
open scoped Classical
noncomputable section

open FiniteLaw Signal
variable {I Z : Type} [Fintype I] [DecidableEq I] [Fintype Z] {p : ℝ} {A : Finset I}
  {D N k : ℕ}

theorem union_bound {B : Type} [Fintype B] (q : FiniteLaw Z)
    (f : B → Z → Prop) (c : ℝ) (h : ∀ b, q.event (f b) ≤ c) :
    q.event (fun z => ∃ b, f b z) ≤ Fintype.card B * c :=
  (q.event_exists_le_sum f).trans ((sum_le_sum fun i _ => h i).trans_eq (by simp))

theorem union_two (q : FiniteLaw Z) (f g : Z → Prop) :
    q.event (fun z => f z ∨ g z) ≤ q.event f + q.event g := by
  simp only [← FiniteLaw.mean_indicator,← FiniteLaw.mean_add]
  apply q.mean_mono
  intro z
  split_ifs <;> first | norm_num; done | tauto

theorem miss (q : FiniteLaw Z) (f : Z → Prop) {a : ℝ} (ha : a ≤ q.event f) :
    (iid (Fin D) q).event (fun z => ∀ j, ¬ f (z j)) ≤ exp (D * -a) := by
  let g := fun z => if ¬ f z then (1:ℝ) else 0
  have he (z : Fin D → Z) :
      (if ∀ j, ¬f (z j) then (1:ℝ) else 0) = ∏ j, g (z j) := by
    split
    · rename_i h
      exact (prod_eq_one (fun j _ => if_pos (h j))).symm
    · rename_i h
      push Not at h
      obtain ⟨j,hj⟩ := h
      exact (prod_eq_zero (mem_univ j) (by simp [g,hj])).symm
  rw [← FiniteLaw.mean_indicator]
  simp_rw [he,iid_prod q univ (fun _ => g),prod_const,card_univ,Fintype.card_fin]
  rw [exp_nat_mul]
  apply pow_le_pow_left₀ (q.mean_nonneg (fun z => by unfold g; split <;> norm_num))
  unfold g
  rw [q.mean_indicator,q.event_not]
  linarith [add_one_le_exp (-a)]

theorem mgf_tail (q : FiniteLaw Z) (f : Z → ℝ) {a : ℝ}
    (h : q.mean (fun z => exp (f z)) ≤ exp a) (b : ℝ) :
    (iid (Fin D) q).event (fun z => b ≤ ∑ j, f (z j)) ≤ exp (D*a-b) := by
  let g := fun z : Fin D → Z => ∏ j, exp (f (z j))
  have h1 : (iid (Fin D) q).mean g ≤ exp (D*a) := by
    unfold g
    rw [iid_prod q univ (fun _ z => exp (f z)),prod_const,card_univ,Fintype.card_fin,exp_nat_mul]
    exact pow_le_pow_left₀ (q.mean_nonneg fun z => (exp_pos _).le) h D
  rw [exp_sub]
  apply le_trans _ (div_le_div_of_nonneg_right h1 (exp_pos b).le)
  apply le_trans _ ((iid (Fin D) q).event_ge_le (X := g)
    (fun z => prod_nonneg fun _ _ => (exp_pos _).le) (exp_pos b))
  apply event_mono
  intro z hz
  unfold g
  rw [← exp_sum, exp_le_exp]
  exact hz

def subsets (N k : ℕ) := (univ : Finset (Fin N)).powersetCard k

theorem count_subsets (N k : ℕ) : (Fintype.card ↥(subsets N k) : ℝ) ≤ (N:ℝ)^k := by
  exact_mod_cast (show Fintype.card ↥(subsets N k) ≤ N^k by
    simpa [subsets] using Nat.choose_le_pow N k)

def system (z : Fin D → I → Bool) (i : I) := univ.filter fun j => z j i = true

omit [Fintype I] [DecidableEq I] in
theorem system_hit (z : Fin D → I → Bool) (A : Finset I) (j : Fin D) :
    hits A (system z) j = chosen A (z j) := by
  ext i
  simp [system,hits,chosen]

theorem design {c b : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1)
    (hp : k*p ≤ 1/2) (hc : 3 ≤ c) (hk : k*(p*c) ≤ 1)
    (h : (N:ℝ)^k * (N^2 * exp (D * -(p^2/2)) + exp (D * (81/c^3)-b)) < 1) :
    ∃ S : Fin N → Finset (Fin D), ∀ A : Finset (Fin N), A.card = k →
      coversPairs A S ∧ (∑ j, (toll A S j : ℝ)) < b := by
  let q := iid (Fin N) (bernoulli p h0 h1)
  let r := iid (Fin D) q
  let bad := fun (W : ↥(subsets N k)) (z : Fin D → Fin N → Bool) =>
    (¬coversPairs W.val (system z)) ∨ b ≤ ∑ j, (toll W.val (system z) j : ℝ)
  let B := (N:ℝ)^2 * exp (D * -(p^2/2)) + exp (D * (81/c^3)-b)
  have bound (W : ↥(subsets N k)) : r.event (bad W) ≤ B := by
    let A := W.val
    have ha : A.card = k := (mem_powersetCard.mp W.property).2
    let lost := fun (ij : Fin N × Fin N) (z : Fin D → Fin N → Bool) =>
      ij.1 ∈ A ∧ ij.2 ∈ A ∧ ij.1 ≠ ij.2 ∧ ∀ l, hits A (system z) l ≠ {ij.1,ij.2}
    have he (ij : Fin N × Fin N) : r.event (lost ij) ≤ exp (D * -(p^2/2)) := by
      by_cases hij : ij.1 ∈ A ∧ ij.2 ∈ A ∧ ij.1 ≠ ij.2
      · apply le_trans _ (miss q (fun x => chosen A x = {ij.1,ij.2})
          (hit_pair h0 h1 (by rw [ha];exact hp) hij.1 hij.2.1 hij.2.2))
        apply event_mono
        intro z hz j
        rw [← system_hit]
        exact hz.2.2.2 j
      · have eq (z : Fin D → Fin N → Bool) : ¬lost ij z := fun hz =>
          hij ⟨hz.1,hz.2.1,hz.2.2.1⟩
        rw [← r.mean_indicator]
        simp only [eq,ite_false,mean_const]
        exact (exp_pos _).le
    apply (union_two r _ _).trans
    apply add_le_add
    · have hv := union_bound r lost _ he
      rw [Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,← sq] at hv
      apply le_trans _ hv
      apply event_mono
      intro z hz
      unfold coversPairs at hz
      push Not at hz
      obtain ⟨i,hi,j,hj,hij,hz⟩ := hz
      exact ⟨(i,j),hi,hj,hij,hz⟩
    · have hm := mgf_tail (D := D) q (fun x => (overflow A x : ℝ))
        (control_overflow h0 h1 c hc (by rw [ha]; exact hk)) b
      simpa only [r,toll,overflow,system_hit] using hm
  have hv := (union_bound r bad B bound).trans_lt
    ((mul_le_mul_of_nonneg_right (count_subsets N k) (by unfold B; positivity)).trans_lt h)
  obtain ⟨z,hz⟩ := r.event_lt_one_exists_not hv
  refine ⟨system z,fun A ha => ?_⟩
  have hw := not_or.mp (fun hx => hz ⟨⟨A,mem_powersetCard.mpr ⟨subset_univ _,ha⟩⟩,hx⟩)
  exact ⟨not_not.mp hw.1,not_le.mp hw.2⟩

end
end LocallyRamsey.Short

end

/- Adapted from LocallyRamsey.Short.Contraction -/
section

namespace LocallyRamsey.Short
open Finset Real Power
open scoped Classical
noncomputable section

variable {V I : Type} [Fintype V] [Fintype I] {G : SimpleGraph V}
  {P : FiniteLaw V} {B η t : ℝ}

/-- A bound uniform in the weights, before revealing the subtree. -/
def Controls (p : RandomElement (Frame G I)) (P : FiniteLaw V) (i : I) (K a d : ℝ) :=
  ∀ f, UnitTest f → p.avg (fun L => L.score i f) ≤ K * (a * P.mean f + d)

theorem weighted_left {p : RandomElement (Frame G I)} {i : I} {K a d : ℝ}
    (h : Controls p P i K a d) (hd : 0 ≤ d) (hk : 0 ≤ K)
    {f : V → ℝ} (hf : UnitTest f) :
    p.avg (fun L => P.mean (rightTest L i f)) ≤ K * (a * edge G P f + d) := by
  rw [RandomElement.avg_mean]
  unfold edge
  rw [← P.mean_mul_const, ← P.mean_const d, ← P.mean_add, ← P.mean_mul_const]
  apply P.mean_mono
  intro y
  unfold rightTest
  rw [RandomElement.avg_mul]
  apply (mul_le_mul_of_nonneg_left (h _ (hf.restrict G y)) (hf y).1).trans
  linarith only [mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hd (hf y).2) hk]

private theorem scalar_step {z K a d e : ℝ}
    (hk : 1 ≤ K) (ha : 0 ≤ a) (ha' : a ≤ 1) (hd : 0 ≤ d) (he : 0 ≤ e)
    (hz : z ≤ K * (a * (K * (a*e + d^2)) + d^2)) :
    √z ≤ K * (a * √e + 2*d) := by
  have hk0 : 0 ≤ K := by linarith
  apply (sqrt_le_iff).mpr
  refine ⟨by positivity, hz.trans ?_⟩
  rw [mul_pow, add_sq, mul_pow, sq_sqrt he]
  have h₁ := mul_le_mul_of_nonneg_left ha' (show 0 ≤ K^2*d^2 by positivity)
  have h₂ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hk hk0) (sq_nonneg d)
  have h₃ : 0 ≤ K^2*(2*(a*√e)*(2*d)) := by positivity
  linarith only [h₁, h₂, h₃, show 0 ≤ K^2*d^2 by positivity]

/-- The two subtrees are independent after fixing the common law.
Cauchy–Schwarz introduces just one square root. -/
theorem branch_fixed {p : RandomElement (Frame G I)} {i : I} {K a d : ℝ}
    (h : Controls p P i K a (d^2)) (hk : 1 ≤ K) (ha : 0 ≤ a) (ha' : a ≤ 1)
    (hd : 0 ≤ d) {f : V → ℝ} (hf : UnitTest f) :
    (twins p).avg (fun T => T.score (i,true) f) ≤ K * (a * √(edge G P f) + 2*d) := by
  have hk0 : 0 ≤ K := by linarith
  let F := fun T : Frame G (I × Bool) => T.score (i,true) f
  have h0 := (twins p).law.sq_mean_le_mean_sq fun j => F ((twins p).value j)
  have h1 : (twins p).avg (fun T => F T ^ 2) ≤ K * (a * (K * (a*edge G P f + d^2)) + d^2) := by
    rw [twins_avg]
    calc
      _ ≤ p.avg (fun L => K * (a * P.mean (rightTest L i f) + d^2)) := by
        apply p.avg_mono
        intro L
        refine le_trans (p.avg_mono ?_) (h _ (unit_right L i hf))
        intro R
        have e := (join_unit L R i true f hf).1
        change joinScore L R i true f ^ 2 ≤ _
        have hu : joinScore L R i true f ≤ √(R.score i (rightTest L i f)) := min_le_right _ _
        exact (pow_le_pow_left₀ e hu 2).trans_eq (sq_sqrt (R.unit i _ (unit_right L i hf)).1)
      _ ≤ _ := by
        rw [RandomElement.avg_mul, RandomElement.avg_add, RandomElement.avg_mul,
          RandomElement.avg_const]
        exact mul_le_mul_of_nonneg_left (add_le_add_left
          (mul_le_mul_of_nonneg_left (weighted_left h (sq_nonneg d) hk0 hf) ha) _) hk0
  have hs := scalar_step hk ha ha' hd (edge_nonneg G P hf) h1
  exact le_trans (le_sqrt_of_sq_le h0) hs

theorem branch {j : ℕ} (r : Rule G P B η t) {K : ℝ}
    (p : ChangeAt P B → RandomElement (Frame G I)) (i : I)
    (h : ∀ Q, Controls (p Q) Q.val i K (η^j) (error t j))
    (hk : 1 ≤ K) (he : 0 ≤ η) (he' : η ≤ 1) (ht : 0 ≤ t) :
    Controls (draw r.law (fun Q => twins (p Q))) P (i,true) (K*4)
      (η^(j+1)) (error t (j+1)) := by
  intro f hf
  rw [avg_draw]
  have hk0 : 0 ≤ K := by linarith
  have hd : 0 ≤ error t (j+1) := (exp_pos _).le
  have hu := pow_le_one₀ he he' (n := j)
  calc
    _ ≤ r.law.avg (fun Q => K * (η^j * √(edge G Q.val f) + 2 * error t (j+1))) := by
      apply r.law.avg_mono
      intro Q
      have hh := h Q
      rw [error_succ t j] at hh
      exact branch_fixed hh hk (pow_nonneg he j) hu hd hf
    _ ≤ _ := by
      rw [RandomElement.avg_mul, RandomElement.avg_add, RandomElement.avg_mul,
        RandomElement.avg_const, pow_succ]
      apply (mul_le_mul_of_nonneg_left (add_le_add_left
        (mul_le_mul_of_nonneg_left (r.small f hf) (pow_nonneg he j)) _) hk0).trans
      have h0 : exp (-t) ≤ error t (j+1) := by
        simpa [error] using error_mono ht (Nat.zero_le (j+1))
      have h1 := mul_le_of_le_one_left (exp_pos (-t)).le hu
      have h2 := P.mean_nonneg (X := f) (fun x => (hf x).1)
      rw [mul_assoc K 4]
      apply mul_le_mul_of_nonneg_left _ hk0
      linarith only [h0,h1,hd,show 0 ≤ η^j * η * P.mean f by positivity]

end
end LocallyRamsey.Short

end

/- Adapted from LocallyRamsey.Short.Size -/
section

namespace LocallyRamsey.Short
open Finset Real Power
open scoped Classical
noncomputable section

variable {V I : Type} [Fintype V] [Fintype I] {G : SimpleGraph V}
  {P : FiniteLaw V} {B η t : ℝ}

def hit (x : V) (L : Frame G I) : ℝ := if x ∈ L.vertices then 1 else 0

omit [Fintype V] in
theorem hit_join (x : V) (L R : Frame G I) :
    hit x (join L R) = hit x L + hit x R - hit x L * hit x R := by
  simp only [hit, join, mem_union]
  split_ifs <;> first | norm_num; done | tauto

omit [Fintype V] in
theorem twins_hit (x : V) (p : RandomElement (Frame G I)) :
    (twins p).avg (hit x) = 2 * p.avg (hit x) - (p.avg (hit x))^2 := by
  rw [twins_avg]
  simp_rw [hit_join, RandomElement.avg_sub, RandomElement.avg_add,
    RandomElement.avg_const, RandomElement.avg_mul]
  have eq : p.avg (fun L => hit x L * p.avg (hit x)) = p.avg (hit x) * p.avg (hit x) := by
    simp only [RandomElement.avg, FiniteLaw.mean, sum_mul, mul_assoc]
  rw [eq]
  ring

/-- Two one-point bounds suffice to account for repeated vertices. -/
def Size (p : RandomElement (Frame G I)) (P : FiniteLaw V) (a δ : ℝ) : Prop :=
  ∀ x, (a - a^2*δ) * P.prob x ≤ p.avg (hit x) ∧ p.avg (hit x) ≤ a * P.prob x

theorem size_step {a δ : ℝ} (r : Rule G P B η t)
    (p : ChangeAt P B → RandomElement (Frame G I))
    (h : ∀ Q, Size (p Q) Q.val a δ)
    (hδ : ∀ Q : ChangeAt P B, ∀ x, Q.val.prob x ≤ δ) :
    Size (draw r.law (fun Q => twins (p Q))) P (a*2) δ := by
  intro x
  rw [avg_draw, ← r.mean x, ← RandomElement.avg_mul, ← RandomElement.avg_mul]
  constructor
  · apply r.law.avg_mono
    intro Q
    rw [twins_hit]
    have h₀ : 0 ≤ (p Q).avg (hit x) :=
      (p Q).le_avg fun L => by unfold hit; split <;> norm_num
    have h₁ := pow_le_pow_left₀ h₀ (h Q x).2 2
    have h₂ := mul_le_mul_of_nonneg_left (hδ Q x) (show 0 ≤ a^2 * Q.val.prob x by
      exact mul_nonneg (sq_nonneg _) (Q.val.nonneg _))
    have h₃ : 0 ≤ a^2 * Q.val.prob x * δ := mul_nonneg
      (mul_nonneg (sq_nonneg _) (Q.val.nonneg _)) ((Q.val.nonneg x).trans (hδ Q x))
    linarith only [h₁, h₂, h₃, (h Q x).1]
  · apply r.law.avg_mono
    intro Q
    rw [twins_hit]
    linarith only [(h Q x).2, sq_nonneg ((p Q).avg (hit x))]

theorem size_mean {a δ : ℝ} {p : RandomElement (Frame G I)} (h : Size p P a δ) :
    a - a^2 * δ ≤ p.avg (fun L => (L.vertices.card : ℝ)) := by
  have he (L : Frame G I) : (L.vertices.card : ℝ) = ∑ x, hit x L := by
    simp [hit]
  simp_rw [he]
  rw [avg_sum p univ hit]
  have hs := sum_le_sum (s := univ) fun x _ => (h x).1
  rwa [← mul_sum, P.total, mul_one] at hs

end
end LocallyRamsey.Short

end

/- Adapted from LocallyRamsey.Short.Tree -/
section

namespace LocallyRamsey.Short
open Finset Real Power
open scoped Classical
noncomputable section

/-- The polynomial counts patterns by their number of branching levels. -/
structure Patterns (h : ℕ) where
  ι : Type
  [fin : Fintype ι]
  count : ι → ℕ
  identity : ∀ y : ℝ, (∑ i, y ^ count i) = (1 + y)^h

instance {h : ℕ} (A : Patterns h) : Fintype A.ι := A.fin

def Patterns.base : Patterns 0 where
  ι := Unit
  count := fun _ => 0
  identity := by simp

def Patterns.next {h} (A : Patterns h) : Patterns (h+1) where
  ι := A.ι × Bool
  count := fun j => if j.2 then A.count j.1 + 1 else A.count j.1
  identity := by
    intro y
    rw [Fintype.sum_prod_type, pow_succ, ← A.identity, sum_mul]
    apply sum_congr rfl
    intro i _
    simp [pow_succ]
    ring

variable {V I : Type} [Fintype V] [Fintype I] {G : SimpleGraph V}
  {P : FiniteLaw V} {B η t δ : ℝ}

def Rules (G : SimpleGraph V) (B η t δ : ℝ) :=
  ∀ P : FiniteLaw V, (∀ x, P.prob x ≤ δ) → Nonempty (Rule G P B η t)

theorem no_gain (r : Rule G P B η t)
    (p : ChangeAt P B → RandomElement (Frame G I)) (i : I) (b : Bool)
    {K a d : ℝ} (h : ∀ Q, Controls (p Q) Q.val i K a d) :
    Controls (draw r.law (fun Q => twins (p Q))) P (i,b) (K*4) a d := by
  intro f hf
  rw [avg_draw]
  have h0 (Q : ChangeAt P B) : 0 ≤ (p Q).avg (fun L => L.score i f) :=
    (p Q).le_avg fun L => (L.unit i f hf).1
  calc
    _ ≤ r.law.avg (fun Q => 4 * (K * (a * Q.val.mean f + d))) := by
      apply r.law.avg_mono
      intro Q
      rw [twins_avg]
      have he (L R : Frame G I) : (join L R).score (i,b) f ≤ L.score i f + R.score i f := by
        have hl := le_add_of_nonneg_right (a := L.score i f) (R.unit i f hf).1
        cases b
        · exact max_le hl (le_add_of_nonneg_left (L.unit i f hf).1)
        · exact (min_le_left _ _).trans hl
      apply (p Q).avg_mono (f := fun L => (p Q).avg fun R => (join L R).score (i,b) f)
        (g := fun L => (p Q).avg fun R => L.score i f + R.score i f)
        (fun L => (p Q).avg_mono (he L)) |>.trans
      simp_rw [RandomElement.avg_add, RandomElement.avg_const]
      linarith only [h Q f hf, h0 Q]
    _ = _ := by
      rw [RandomElement.avg_mul, RandomElement.avg_mul, RandomElement.avg_add,
        RandomElement.avg_mul, r.avg_test, RandomElement.avg_const]
      ring

def leaves (G : SimpleGraph V) (P : FiniteLaw V) : RandomElement (Frame G Unit) where
  Ω := V
  law := P
  value := leaf G

theorem leaf_size (hδ : 0 ≤ δ) : Size (leaves G P) P 1 δ := by
  intro x
  have he : (leaves G P).avg (hit x) = P.prob x := by
    change (∑ y, P.prob y * hit x (leaf G y)) = _
    simp [hit, leaf, mul_ite]
  rw [he]
  constructor <;> linarith only [mul_nonneg hδ (P.nonneg x)]

theorem tree (h k : ℕ) (hB : 1 ≤ B) (he : 0 ≤ η) (he' : η ≤ 1) (ht : 0 ≤ t)
    (hδ : 0 ≤ δ) (rules : Rules G B η t δ) :
    ∃ A : Patterns h, ∀ P : FiniteLaw V, (∀ x, B^h * P.prob x ≤ δ) →
      ∃ p : RandomElement (Frame G A.ι), Size p P (2^h) δ ∧
        (∀ z : p.Ω, (p.value z).vertices.card ≤ 2^h) ∧
        ∀ i, Controls p P i (4^h) (η ^ min (A.count i) k) (error t (min (A.count i) k)) := by
  induction h with
  | zero =>
    refine ⟨Patterns.base, fun P _ => ⟨leaves G P, ?_, ?_, ?_⟩⟩
    · rw [pow_zero]; exact leaf_size hδ
    · intro z; exact (card_singleton _).le
    intro i f _
    change P.mean f ≤ (4:ℝ)^0 * (η ^ min 0 k * P.mean f + error t (min 0 k))
    simp only [Nat.zero_min, pow_zero, one_mul]
    exact le_add_of_nonneg_right (exp_pos _).le
  | succ h ih =>
    obtain ⟨A,ih⟩ := ih
    refine ⟨A.next, ?_⟩
    intro P hp
    have hb : 1 ≤ B^h := one_le_pow₀ hB
    obtain ⟨r⟩ := rules P fun x =>
      (le_mul_of_one_le_left (P.nonneg x) (one_le_pow₀ hB)).trans (hp x)
    have hQ (Q : ChangeAt P B) (x : V) : B^h * Q.val.prob x ≤ δ := by
      apply (mul_le_mul_of_nonneg_left (Q.property x) (by linarith : 0 ≤ B^h)).trans
      rw [← mul_assoc, ← pow_succ]
      exact hp x
    choose p hs hm hc using fun Q : ChangeAt P B => ih Q.val (hQ Q)
    refine ⟨draw r.law (fun Q => twins (p Q)), ?_, ?_, ?_⟩
    · rw [pow_succ]
      exact size_step r p hs (fun Q x => (le_mul_of_one_le_left (Q.val.nonneg x) hb).trans (hQ Q x))
    · rintro ⟨z,l,u⟩
      let Q := r.law.value z
      rw [pow_succ, Nat.mul_two]
      exact (card_union_le _ _).trans (Nat.add_le_add (hm Q l) (hm Q u))
    rintro ⟨i,b⟩
    rw [pow_succ]
    have hi := fun Q => hc Q i
    cases b
    · exact no_gain r p i false hi
    · change Controls _ _ _ _ (η ^ min (A.count i + 1) k) (error t (min (A.count i + 1) k))
      by_cases hl : A.count i < k
      · rw [min_eq_left (show A.count i + 1 ≤ k from hl)]
        simp only [min_eq_left hl.le] at hi
        exact branch r p i hi (one_le_pow₀ (by norm_num)) he he' ht
      · have eq : min (A.count i + 1) k = min (A.count i) k := by omega
        rw [eq]
        exact no_gain r p i true hi

end
end LocallyRamsey.Short

end

/- Adapted from LocallyRamsey.Short.Clique -/
section

namespace LocallyRamsey.Short
open Finset Real Power
open scoped Classical
noncomputable section

variable {V : Type} {G : SimpleGraph V} {k h r : ℕ} {A : Patterns h}

def high (A : Patterns h) (k : ℕ) (L : Frame G A.ι) : ℝ :=
  ∑ i, if k ≤ A.count i then L.score i (fun _ => 1) else 0

theorem high_nonneg (A : Patterns h) (k : ℕ) (L : Frame G A.ι) : 0 ≤ high A k L :=
  sum_nonneg fun i _ => by
    split
    · exact (L.unit i _ (fun _ => ⟨zero_le_one, le_rfl⟩)).1
    · exact le_rfl

/-- A generating function avoids a separate binomial sum estimate. -/
theorem high_of_clique (L : Frame G A.ι) {K : Finset V}
    (hs : K ⊆ L.vertices) (hc : G.IsNClique r K)
    {v : ℝ} (hv : 1 ≤ v) (hl : v^k * (1 + v⁻¹)^h + 1 ≤ (r : ℝ)) :
    1 ≤ high A k L := by
  have hw := L.covers K hs hc.isClique
  rw [hc.card_eq] at hw
  have hu : (r : ℝ) ≤ ∑ i, if Witness (L.score i) K then (1:ℝ) else 0 := by
    exact_mod_cast hw
  have hv0 : 0 < v := by linarith
  apply le_of_add_le_add_left (a := v^k * (1+v⁻¹)^h)
  apply (hl.trans hu).trans
  rw [← A.identity, mul_sum, high, ← sum_add_distrib]
  apply sum_le_sum
  intro i _
  have ht : UnitTest (fun _ : V => (1:ℝ)) := fun _ => ⟨zero_le_one, le_rfl⟩
  by_cases hki : k ≤ A.count i
  · rw [if_pos hki]
    apply le_add_of_nonneg_of_le (by positivity)
    split
    · rename_i hw
      exact (hw _ ht (fun _ _ => rfl)).ge
    · exact (L.unit i _ ht).1
  · rw [if_neg hki, add_zero, inv_pow, ← div_eq_mul_inv]
    have hu' : 1 ≤ v^k / v^A.count i :=
      (one_le_div (by positivity)).mpr (pow_le_pow_right₀ hv (by omega))
    split <;> linarith

variable [Fintype V] {P : FiniteLaw V} {B η t δ : ℝ}

theorem high_mean (p : RandomElement (Frame G A.ι))
    (hc : ∀ i, Controls p P i (4^h) (η ^ min (A.count i) k)
      (error t (min (A.count i) k))) (hη : 0 ≤ η) :
    p.avg (high A k) ≤ 2^h * (4^h * (η^k + error t k)) := by
  have hcount : ((Fintype.card A.ι : ℕ) : ℝ) = 2^h := by
    simpa [one_add_one_eq_two] using A.identity 1
  unfold high
  rw [avg_sum p univ (fun i L => if k ≤ A.count i then L.score i (fun _ => 1) else 0)]
  refine le_trans (b := ∑ _i : A.ι, (4:ℝ)^h * (η^k + error t k)) ?_ ?_
  · apply sum_le_sum
    intro i _
    by_cases hi : k ≤ A.count i
    · simp only [hi, ite_true]
      have hh := hc i (fun _ => 1) (fun _ => ⟨zero_le_one, le_rfl⟩)
      simpa only [min_eq_right hi, FiniteLaw.mean_const, mul_one] using hh
    · simp only [hi, ite_false, RandomElement.avg_const]
      unfold error
      positivity
  · simp [hcount]

/-- Finite form of the tree argument. All size and probability hypotheses
are explicit. No information-theoretic assumptions enter this step. -/
theorem no_local {m : ℕ} (localG : Forces G m r)
    (hB : 1 ≤ B) (he : 0 ≤ η) (he' : η ≤ 1) (ht : 0 ≤ t) (hδ : 0 ≤ δ)
    (rules : Rules G B η t δ) (hp : ∀ x, B^h * P.prob x ≤ δ)
    (hd : (2:ℝ)^h * δ ≤ 1/4) (hm : (m:ℝ) ≤ (2:ℝ)^h / 2)
    {v : ℝ} (hv : 1 ≤ v) (hl : v^k * (1 + v⁻¹)^h + 1 ≤ (r : ℝ))
    (hb : (2:ℝ)^h * (4^h * (η^k + error t k)) ≤ 1/8) : False := by
  obtain ⟨A,H⟩ := tree h k hB he he' ht hδ rules
  obtain ⟨p,hs,hmx,hc⟩ := H P hp
  have upper : p.avg (fun L => (L.vertices.card : ℝ)) ≤
      p.avg (fun L => (m:ℝ) + 2^h * high A k L) := by
    apply p.law.mean_mono
    intro z
    let L := p.value z
    change (L.vertices.card : ℝ) ≤ (m:ℝ) + 2^h * high A k L
    by_cases hL : m ≤ L.vertices.card
    · obtain ⟨K,hK,ck⟩ := localG.mono hL L.vertices rfl
      have hb' : (L.vertices.card : ℝ) ≤ 2^h := by exact_mod_cast hmx z
      exact le_add_of_nonneg_of_le (Nat.cast_nonneg _) (hb'.trans
        (le_mul_of_one_le_right (by positivity) (high_of_clique L hK ck hv hl)))
    · exact le_add_of_le_of_nonneg (by exact_mod_cast (not_le.mp hL).le)
        (mul_nonneg (by positivity) (high_nonneg _ _ _))
  rw [RandomElement.avg_add, RandomElement.avg_const, RandomElement.avg_mul] at upper
  have hs' := (size_mean hs).trans upper
  have hc' := (high_mean p hc he).trans hb
  have hpos : (0:ℝ) < 2^h := by positivity
  linarith only [hs', mul_le_mul_of_nonneg_left hd hpos.le,
    mul_le_mul_of_nonneg_left hc' hpos.le, hpos, hm]

end
end LocallyRamsey.Short

end

/- Adapted from LocallyRamsey.Short.Scale -/
section

namespace LocallyRamsey.Short
open Finset Real Power
open scoped Classical
noncomputable section

def height (u : ℝ) := ⌊u^2 / (10^8 * log u)⌋₊
def splits (u : ℝ) := ⌊u / (400 * log u)⌋₊
def change (u : ℝ) := exp (exp (u/2))
def rate (u : ℝ) := exp (-u/10000)
def cutoff (u : ℝ) := exp (u/1000)

structure Large (u : ℝ) : Prop where
  size : 10^9 ≤ u
  logs : 10000 ≤ log u
  gap : 100000 * log u ≤ u

namespace Large

variable {u : ℝ} (H : Large u)
include H

theorem pos : 0 < u := by linarith [H.size]
theorem logpos : 0 < log u := by linarith [H.logs]

omit H in
theorem height_lower : u^2 / (10^8 * log u) < (height u : ℝ) + 1 :=
  Nat.lt_floor_add_one _

theorem height_pos : 4 ≤ (height u : ℝ) := by
  have hu := H.pos
  have ht := H.logpos
  have h : 5 ≤ u^2 / (10^8 * log u) := by
    apply (le_div_iff₀ (by positivity)).mpr
    linarith only [mul_le_mul_of_nonneg_left H.gap hu.le,
      mul_le_mul_of_nonneg_right H.size ht.le, ht]
  linarith [height_lower (u := u)]

theorem height_upper : (height u : ℝ) * (10^8 * log u) ≤ u^2 := by
  have ht := H.logpos
  exact (le_div_iff₀ (by positivity)).mp (Nat.floor_le (by positivity))

theorem height_sq : (height u : ℝ) ≤ u^2 := by
  have h : 1 ≤ 10^8 * log u := by linarith [H.logs]
  exact (le_mul_of_one_le_right (Nat.cast_nonneg _) h).trans H.height_upper

theorem splits_upper : (splits u : ℝ) * (400 * log u) ≤ u := by
  have hu := H.pos
  have ht := H.logpos
  exact (le_div_iff₀ (by positivity)).mp (Nat.floor_le (by positivity))

theorem splits_lower : u ≤ (splits u : ℝ) * (800 * log u) := by
  have ht := H.logpos
  have h := (div_lt_iff₀ (show 0 < 400 * log u by positivity)).mp
    (show u / (400 * log u) < (splits u : ℝ) + 1 from Nat.lt_floor_add_one _)
  linarith only [h, H.gap, ht]

theorem pattern_bound :
    (u^2)^(splits u) * (1 + (u^2)⁻¹)^(height u) + 1 ≤ exp (u/100) := by
  have hu := H.pos
  have ha : (u^2)^(splits u) ≤ exp (u/200) := by
    rw [← exp_log (show 0 < (u^2)^(splits u) by positivity), log_pow, log_pow, exp_le_exp]
    push_cast
    linarith [H.splits_upper]
  have hb : (1 + (u^2)⁻¹)^(height u) ≤ exp 1 := by
    apply (pow_le_pow_left₀ (by positivity)
      (show 1 + (u^2)⁻¹ ≤ exp ((u^2)⁻¹) by rw [add_comm]; exact add_one_le_exp _) _).trans
    rw [← exp_nat_mul, exp_le_exp, ← div_eq_mul_inv]
    exact (div_le_one (by positivity)).mpr H.height_sq
  have hc := mul_le_mul ha hb (by positivity) (exp_pos _).le
  rw [← exp_add] at hc
  have h1 := one_le_exp_iff.mpr (show 0 ≤ u/200+1 by linarith)
  have h2 : 2 * exp (u/200+1) ≤ exp (u/100) := by
    apply (mul_le_mul_of_nonneg_right (show 2 ≤ exp 1 by linarith [exp_one_gt_d9])
      (exp_pos _).le).trans
    rw [← exp_add, exp_le_exp]
    linarith [H.size]
  linarith only [h1,h2,hc]

theorem small_power : rate u ^ splits u ≤ exp (-(4 * (height u : ℝ))) := by
  rw [rate, ← exp_nat_mul, exp_le_exp]
  apply le_of_mul_le_mul_right _ H.logpos
  linarith only [H.height_upper, mul_le_mul_of_nonneg_left H.splits_lower H.pos.le, sq_nonneg u]

theorem small_error : error (cutoff u) (splits u) ≤ exp (-(4 * (height u : ℝ))) := by
  have hu := H.pos
  have hx : (splits u : ℝ) * log 2 ≤ u / 2000 := by
    have he : log 2 ≤ (400 * log u) / 2000 := by linarith [log_two_lt_d9, H.logs]
    linarith only [mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (splits u)), H.splits_upper]
  rw [error, cutoff, exp_le_exp, neg_div, neg_le_neg_iff, le_div_iff₀ (by positivity)]
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left H.height_sq
    (by norm_num : (0:ℝ) ≤ 4)) (by positivity : (0:ℝ) ≤ 2^splits u)).trans
  rw [← exp_log (show 0 < 4*u^2*2^splits u by positivity), exp_le_exp,
    log_mul (by positivity) (by positivity), log_mul (by norm_num) (by positivity),
    log_pow, log_pow]
  have h4 : log 4 ≤ 4 := by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4)]
  push_cast
  linarith only [hx,h4,H.gap,H.size]

theorem rare :
    (2:ℝ) ^ height u * (4 ^ height u * (rate u ^ splits u + error (cutoff u) (splits u))) ≤ 1/8 := by
  have h := add_le_add H.small_power H.small_error
  rw [← mul_assoc, ← mul_pow]
  apply (mul_le_mul_of_nonneg_left h (by positivity)).trans
  rw [← two_mul, ← mul_assoc, le_div_iff₀ (by norm_num)]
  have h8 : (2:ℝ)*4 = 2^3 := by norm_num
  have h8' : (8:ℝ) = 2^3 := by norm_num
  rw [h8, h8', ← exp_log (show (0:ℝ) < 2 by norm_num),
    ← exp_nat_mul, ← exp_nat_mul, ← exp_add, ← exp_add, ← exp_add,
    exp_le_one_iff]
  push_cast
  have h₀ : log 2 ≤ 1 := by linarith [log_two_lt_d9]
  linarith only [H.height_pos,h₀, mul_le_mul_of_nonneg_left h₀ (Nat.cast_nonneg (height u))]

end Large
end
end LocallyRamsey.Short

end

/- Adapted from LocallyRamsey.Short.Threshold -/
section

namespace LocallyRamsey.Short
open Finset Real Power
open scoped Classical
noncomputable section

open Filter

def cap (n : ℕ) := exp (-(log (n : ℝ))/2)
def orderLog (n : ℕ) := log (target n : ℝ)
def testSize (u : ℝ) := ⌈exp (u^3)⌉₊

def LocalIndep {V : Type} (G : SimpleGraph V) (m r : ℕ) :=
  ∀ A : Finset V, A.card = m → ∃ I ⊆ A, Gᶜ.IsNClique r I

/-- Largest size allowed by the position count of the distribution argument. -/
def blueSize (u : ℝ) := ⌊exp (cutoff u) / 2⌋₊

/-- The number of vertices guaranteed by the clique argument. -/
def redSize (u : ℝ) := 2 ^ (height u - 1)

theorem large_eventually : ∀ᶠ u : ℝ in atTop, Large u := by
  filter_upwards [eventually_ge_atTop ((10:ℝ)^9), tendsto_log_atTop.eventually_ge_atTop 10000,
    isLittleO_log_id_atTop.bound (by norm_num : (0:ℝ) < 1/100000)] with u hu hl hb
  change ‖log u‖ ≤ _ * ‖u‖ at hb
  rw [norm_of_nonneg (by linarith : 0 ≤ log u), norm_of_nonneg (by linarith : 0 ≤ u)] at hb
  exact ⟨hu,hl,by linarith only [hb]⟩

theorem order_bounds {n : ℕ} (hn : 1 ≤ log (n : ℝ)) :
    log (n : ℝ) ≤ target n ∧ (target n : ℝ) ≤ 4 * log (n : ℝ) := by
  refine ⟨Nat.le_ceil _, ?_⟩
  unfold target
  linarith [Nat.ceil_lt_add_one (log_natCast_nonneg n)]

theorem order_grows : Tendsto orderLog atTop atTop := by
  have hg : Tendsto (fun n : ℕ => log (n : ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  apply tendsto_log_atTop.comp (show Tendsto (fun n : ℕ => (target n : ℝ)) atTop atTop from ?_)
  apply tendsto_atTop_mono' _ _ hg
  filter_upwards [hg.eventually_ge_atTop 1] with n hn using (order_bounds hn).1

namespace Large

variable {u : ℝ} (H : Large u)
include H

theorem mass_bound {n : ℕ} (hn : exp u ≤ 4 * log (n : ℝ)) :
    (height u : ℝ) * exp (u/2) ≤ log (n : ℝ)/2 := by
  have hu := H.pos
  have h : 8 * u^2 * exp (u/2) ≤ exp u := by
    rw [← exp_log (show 0 < 8 * u^2 * exp (u/2) by positivity), exp_le_exp,
      log_mul (by positivity) (by positivity), log_exp,
      log_mul (by norm_num) (by positivity), log_pow]
    push_cast
    linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<8), H.size, H.gap]
  linarith only [h, hn, mul_le_mul_of_nonneg_right H.height_sq (exp_pos (u/2)).le]

theorem cap_control {n : ℕ} (hn : exp u ≤ 4 * log (n : ℝ)) (hn' : 0 < (n:ℝ)) :
    change u ^ height u * (1/(n:ℝ)) ≤ cap n ∧ 2^height u * cap n ≤ 1/4 := by
  have hm := H.mass_bound hn
  constructor
  · rw [change, ← exp_nat_mul, one_div, ← exp_log hn', ← exp_neg, ← exp_add,
      cap, exp_le_exp]
    linarith
  · rw [le_div_iff₀ (by norm_num), ← exp_log (by norm_num : (0:ℝ)<2),
      ← exp_nat_mul, cap, ← exp_log (by norm_num : (0:ℝ)<4), ← exp_add, ← exp_add, exp_le_one_iff]
    have h1 : log 2 ≤ 1 := by linarith [log_two_lt_d9]
    have h2 : 2 ≤ exp (u/2) := by linarith [add_one_le_exp (u/2), H.size]
    linarith only [mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (height u)),
      mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (height u)), H.height_pos, hm,
      log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4)]

theorem test_le : (2:ℝ)^height u / 2 ≤ (testSize u : ℝ) := by
  apply le_trans _ (Nat.le_ceil _)
  apply le_trans (b := (2:ℝ) ^ height u)
  · linarith [show 0 < (2:ℝ)^height u by positivity]
  rw [← exp_log (by norm_num : (0:ℝ)<2), ← exp_nat_mul, exp_le_exp]
  have h1 : log 2 ≤ 1 := by linarith [log_two_lt_d9]
  linarith only [mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (height u)),
    H.height_sq, mul_le_mul_of_nonneg_right H.size (sq_nonneg u),sq_nonneg u]

end Large
end
end LocallyRamsey.Short

end

/- Adapted from LocallyRamsey.Lower.DeferredDraws -/
section

open scoped BigOperators

namespace LocallyRamsey.FiniteLaw

variable {I : Type*} [Fintype I] [DecidableEq I]
variable {S : I → Type*} [∀ i, Fintype (S i)]

/-- Revealing a fixed set of coordinates preserves independence and the
original laws at every other coordinate. -/
theorem mean_split_revealed (μ : (i : I) → FiniteLaw (S i)) (A : Finset I)
    (f : ((i : {i // i ∈ A}) → S i.val) × ((i : {i // i ∉ A}) → S i.val) → ℝ) :
    (product μ).mean (fun ω => f (fun i => ω i.val, fun i => ω i.val)) =
      ((product (fun i : {i // i ∈ A} => μ i.val)).staged
        (fun _ => product (fun i : {i // i ∉ A} => μ i.val))).mean f := by
  classical
  let e := Equiv.piEquivPiSubtypeProd (fun x => x ∈ A) S
  simp only [mean]
  apply Fintype.sum_equiv e
  intro ω
  congr 1
  change (∏ i, (μ i).prob (ω i)) =
    (∏ i : {i // i ∈ A}, (μ i.val).prob (ω i.val)) *
      (∏ i : {i // i ∉ A}, (μ i.val).prob (ω i.val))
  calc
    _ = (∏ i ∈ A, (μ i).prob (ω i)) * ∏ i ∈ Aᶜ, (μ i).prob (ω i) :=
      (Finset.prod_mul_prod_compl A (fun i => (μ i).prob (ω i))).symm
    _ = _ := by
      congr 1
      · exact Finset.prod_subtype (p := fun i => i ∈ A) A (fun _ => Iff.rfl) _
      · exact Finset.prod_subtype (p := fun i => i ∉ A) Aᶜ (by simp) _

/-- Exponential bound for a test chosen from the exposed draws. For each
description the exposed draws may differ, but every unexposed draw uses
its original distribution. -/
theorem event_deferred_test_le (μ : (i : I) → FiniteLaw (S i)) (A : Finset I)
    (enabled : ((i : {i // i ∈ A}) → S i.val) → Prop)
    (X : ((i : {i // i ∈ A}) → S i.val) → (i : {i // i ∉ A}) → S i.val → ℝ)
    (hX : ∀ e i s, X e i s ∈ Set.Icc (0 : ℝ) 1)
    (a b : ℝ)
    (hmeans : ∀ e, enabled e → (∑ i, (μ i.val).mean (X e i)) ≤ a) :
    (product μ).event (fun ω => enabled (fun i => ω i.val) ∧
      b ≤ ∑ i : {i // i ∉ A}, X (fun j => ω j.val) i (ω i.val)) ≤
      Real.exp (a - Real.log 2 * b) := by
  classical
  let μA := product (fun i : {i // i ∈ A} => μ i.val)
  let ν := product (fun i : {i // i ∉ A} => μ i.val)
  let P (s : ((i : {i // i ∈ A}) → S i.val) × ((i : {i // i ∉ A}) → S i.val)) :=
    enabled s.1 ∧ b ≤ ∑ i, X s.1 i (s.2 i)
  have hsplit :
      (product μ).event (fun ω => enabled (fun i => ω i.val) ∧
        b ≤ ∑ i : {i // i ∉ A}, X (fun j => ω j.val) i (ω i.val)) =
      (μA.staged (fun _ => ν)).event P := by
    rw [← mean_indicator, ← mean_indicator]
    exact mean_split_revealed μ A (fun s => if P s then 1 else 0)
  rw [hsplit, staged_event, ← μA.mean_const (Real.exp (a - Real.log 2 * b))]
  apply μA.mean_mono
  intro e
  by_cases he : enabled e
  · simp only [P, he, true_and]
    have h := prob_sum_ge_le (fun i : {i // i ∉ A} => μ i.val) (X e) (hX e)
      (Real.log_pos (by norm_num : (1 : ℝ) < 2)) b
    rw [Real.exp_log (by norm_num : (0 : ℝ) < 2), show (2 : ℝ) - 1 = 1 by norm_num, one_mul] at h
    exact h.trans (Real.exp_le_exp.mpr (sub_le_sub_right (hmeans e he) _))
  · rw [← ν.mean_indicator]
    simp only [P, he, false_and, ite_false, ν.mean_const]
    exact (Real.exp_pos _).le

/-- Union bound over descriptions for tests on draws that were left
unexposed. -/
theorem event_exists_deferred_test_le {D : Type*} [Fintype D]
    (μ : (i : I) → FiniteLaw (S i)) (A : D → Finset I)
    (enabled : (d : D) → ((i : {i // i ∈ A d}) → S i.val) → Prop)
    (X : (d : D) → ((i : {i // i ∈ A d}) → S i.val) → (i : {i // i ∉ A d}) → S i.val → ℝ)
    (hX : ∀ d e i s, X d e i s ∈ Set.Icc (0 : ℝ) 1)
    (a b : ℝ)
    (hmeans : ∀ d e, enabled d e → (∑ i, (μ i.val).mean (X d e i)) ≤ a) :
    (product μ).event (fun ω => ∃ d, enabled d (fun i => ω i.val) ∧
      b ≤ ∑ i : {i // i ∉ A d}, X d (fun j => ω j.val) i (ω i.val)) ≤
      (Fintype.card D : ℝ) * Real.exp (a - Real.log 2 * b) := by
  refine ((product μ).event_exists_le_sum (fun d ω => enabled d (fun i => ω i.val) ∧
    b ≤ ∑ i : {i // i ∉ A d}, X d (fun j => ω j.val) i (ω i.val))).trans ?_
  have h (d : D) := event_deferred_test_le μ (A d) (enabled d) (X d) (hX d) a b (hmeans d)
  simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using
    Finset.sum_le_sum (s := (Finset.univ : Finset D)) (fun d _ => h d)

/-- If successful draws have a short description with a large remaining
score, at least one admissible test has substantial expected score. This
is the contradiction step after decoding the few recorded vertices. -/
theorem exists_test_of_deferred_reconstruction {D Ω T : Type*} [Fintype D] [Fintype Ω]
    (μ : FiniteLaw Ω) (l : ℕ) (A : D → Finset (Fin l))
    (decode : (d : D) → ({i // i ∈ A d} → Ω) → T)
    (valid : T → Prop) (score : T → Ω → ℝ)
    (hscore : ∀ t ω, score t ω ∈ Set.Icc (0 : ℝ) 1)
    (successful : (Fin l → Ω) → Prop) {a b : ℝ} (ha : 0 ≤ a)
    (hcount : (Fintype.card D : ℝ) * Real.exp ((l : ℝ) * a - Real.log 2 * b) <
      (product (fun _ : Fin l => μ)).event successful)
    (hdecode : ∀ ω, successful ω → ∃ d,
      valid (decode d (fun i => ω i.val)) ∧
        b ≤ ∑ i : {i // i ∉ A d}, score (decode d (fun j => ω j.val)) (ω i.val)) :
    ∃ t, valid t ∧ a ≤ μ.mean (score t) := by
  classical
  by_contra! hbad
  let ν := product (fun _ : Fin l => μ)
  let enabled (d : D) (e : {i // i ∈ A d} → Ω) := valid (decode d e)
  let X (d : D) (e : {i // i ∈ A d} → Ω) (_ : {i // i ∉ A d}) (ω : Ω) := score (decode d e) ω
  have hm (d : D) (e : {i // i ∈ A d} → Ω) (h : enabled d e) :
      ∑ i : {i // i ∉ A d}, μ.mean (X d e i) ≤ (l : ℝ) * a := by
    have hc : (Fintype.card {i // i ∉ A d} : ℝ) ≤ l := by
      exact_mod_cast (Fintype.card_le_of_injective (fun i : {i // i ∉ A d} => i.val)
        Subtype.val_injective).trans_eq (Fintype.card_fin l)
    calc
      _ ≤ ∑ _i : {i // i ∉ A d}, a := Finset.sum_le_sum (fun _ _ => (hbad (decode d e) h).le)
      _ ≤ _ := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right hc ha
  have hprob := event_exists_deferred_test_le (fun _ : Fin l => μ) A enabled X
    (fun d e _ ω => hscore (decode d e) ω) ((l : ℝ) * a) b hm
  exact (not_lt_of_ge ((ν.event_mono hdecode).trans hprob)) hcount

end LocallyRamsey.FiniteLaw

end

/- Adapted from LocallyRamsey.Short.Draws -/
section

namespace LocallyRamsey.Short
open Finset Real Power
open scoped Classical
noncomputable section

open FiniteLaw

variable {V I : Type} [Fintype V] [Fintype I] [DecidableEq I] {N k m r : ℕ}

theorem repeated (p : Fin N → FiniteLaw V) {a : ℝ} (ha : 0 ≤ a)
    (h : ∀ i x, (p i).prob x ≤ a) :
    (product p).event (fun x => ¬ Function.Injective x) ≤ (N:ℝ)^2*a := by
  let bad := fun (ij : Fin N × Fin N) (x : Fin N → V) => ij.1 ≠ ij.2 ∧ x ij.1 = x ij.2
  have hm (ij : Fin N × Fin N) : (product p).event (bad ij) ≤ a := by
    obtain ⟨i,j⟩ := ij
    by_cases hij : i = j
    · rw [← mean_indicator]; simpa [bad,hij,mean_const] using ha
    let j' : {k : Fin N // k ≠ i} := ⟨j,Ne.symm hij⟩
    let f := fun u : V × ({k : Fin N // k ≠ i} → V) => if u.2 j' = u.1 then (1:ℝ) else 0
    let q := product (fun k : {k : Fin N // k ≠ i} => p k.val)
    have aux := mean_split_at (S := fun _ : Fin N => V) p i f
    rw [staged_mean] at aux
    rw [← mean_indicator]
    refine le_trans (b := (p i).mean (fun x => q.mean (fun y => f (x,y)))) ?_ ?_
    · apply le_trans _ aux.le
      apply mean_mono
      intro x
      change (if i ≠ j ∧ x i = x j then (1:ℝ) else 0) ≤ if x j = x i then 1 else 0
      split_ifs <;> first | norm_num; done | grind
    · apply le_trans _ ((p i).mean_const a).le
      apply mean_mono
      intro x
      unfold f q
      dsimp only
      rw [mean_coordinate (S := fun _ => V) (fun k : {k : Fin N // k ≠ i} => p k.val) j' (fun z : V => if z = x then (1:ℝ) else 0)]
      simpa [mean,mul_ite,j'] using h j x
  have he := union_bound (product p) bad a hm
  rw [Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,← sq] at he
  apply le_trans _ he
  apply event_mono
  intro x h
  by_contra! hn
  exact h fun {i j} heq => Classical.byContradiction fun hne => hn (i,j) ⟨hne,heq⟩

/-- A test depending only on the coordinates of A has the same expectation
under either product law if they agree there. -/
theorem marginal (p q : I → FiniteLaw V) (A : Finset I) (he : ∀ i ∈ A, p i = q i)
    (F : (A → V) → ℝ) :
    (product p).mean (fun z => F (fun i => z i.val)) =
      (product q).mean (fun z => F (fun i => z i.val)) := by
  have aux (u : I → FiniteLaw V) : (product u).mean (fun z => F (fun i => z i.val)) =
      (product (fun i : A => u i.val)).mean F := by
    rw [mean_split_revealed (S := fun _ => V) u A (fun z => F z.1),staged_mean]
    simp only [mean_const]
  rw [aux,aux,show (fun i : A => p i.val) = (fun i : A => q i.val) from
    funext (fun i => he _ i.property)]

def pick (R : FiniteLaw V) (u : V → ℝ) : FiniteLaw V := positiveLaw R u

theorem integral_event (G : SimpleGraph V) (R : FiniteLaw V)
    (f : I → V → ℝ) (A : Finset I) (hf : ∀ i ∈ A, ∀ x, 0 ≤ f i x)
    (hm : ∀ i ∈ A, 1/2 ≤ R.mean (f i)) :
    (product (fun i => pick R (f i))).event (Free G A) = integral G R A f := by
  let q := fun i => if i ∈ A then pick R (f i) else R
  let F := fun z : A → V => if (∀ i j : A, i ≠ j → ¬ G.Adj (z j) (z i)) then (1:ℝ) else 0
  have he (x : I → V) : (if Free G A x then (1:ℝ) else 0) = F (fun i => x i.val) := by
    unfold F
    congr 1
    apply propext
    constructor
    · exact fun h i j hij => h i.val i.property j.val j.property
        (fun eq => hij (Subtype.ext eq))
    · exact fun h i hi j hj hij => h ⟨i,hi⟩ ⟨j,hj⟩ (fun eq => hij (congrArg Subtype.val eq))
  rw [← FiniteLaw.mean_indicator]
  simp_rw [he]
  rw [marginal _ q A (fun i hi => (if_pos hi).symm)]
  unfold integral mean
  apply sum_congr rfl
  intro x _
  dsimp only
  rw [← he x]
  split
  · rw [mul_one]
    have hp (i : I) : (q i).prob (x i) =
        R.prob (x i) * (if i ∈ A then weight R (f i) (x i) else 1) := by
      by_cases hi : i ∈ A
      · have h := hm i hi
        unfold q
        rw [if_pos hi,if_pos hi,pick,positiveLaw,
          dif_pos ⟨hf i hi, by linarith⟩,weight,normFactor,max_eq_right h,← mul_div_assoc]
      · simp [q,hi]
    change (∏ i, (q i).prob (x i)) = (∏ i, R.prob (x i)) * _
    simp_rw [hp,prod_mul_distrib,← prod_filter]
    simp
  · simp

omit [Fintype V] in
theorem positions [DecidableEq V] {G : SimpleGraph V} (hG : LocalIndep G m r)
    (hk : k ≤ r) (U : Finset (Fin N)) (hu : m ≤ U.card)
    (x : Fin N → V) (hx : Function.Injective x) :
    ∃ A : ↥(subsets N k), A.val ⊆ U ∧ Free G A.val x := by
  have h : m ≤ (U.image x).card := by rw [card_image_of_injective _ hx]; exact hu
  obtain ⟨W,hw,hc⟩ := exists_subset_card_eq h
  obtain ⟨L,hl,hL⟩ := hG W hc
  obtain ⟨K,hk',hK⟩ := exists_subset_card_eq (s := L) (hL.card_eq.symm ▸ hk)
  let A := K.preimage x hx.injOn
  have hkU : K ⊆ U.image x := (hk'.trans hl).trans hw
  have ha : A ⊆ U := by
    intro i hi
    obtain ⟨j,hj,he⟩ := mem_image.mp (hkU (mem_preimage.mp hi))
    exact hx he ▸ hj
  have heq : A.image x = K := by
    ext v
    constructor
    · rintro h
      obtain ⟨i,hi,rfl⟩ := mem_image.mp h
      exact mem_preimage.mp hi
    · intro hv
      obtain ⟨i,_,rfl⟩ := mem_image.mp (hkU hv)
      exact mem_image.mpr ⟨i,mem_preimage.mpr hv,rfl⟩
  have hc' : A.card = k := by rw [← card_image_of_injective A hx,heq,hK]
  refine ⟨⟨A,mem_powersetCard.mpr ⟨subset_univ _,hc'⟩⟩,ha,?_⟩
  intro i hi j hj hij
  change j ∈ A at hj
  change i ∈ A at hi
  have h1 : x j ∈ L := hk' (mem_preimage.mp hj)
  have h2 : x i ∈ L := hk' (mem_preimage.mp hi)
  have had : Gᶜ.Adj (x j) (x i) := hL.isClique h1 h2 (hx.ne hij.symm)
  exact ((G.compl_adj _ _).mp had).2

end
end LocallyRamsey.Short

end

/- Adapted from LocallyRamsey.Short.Prepare -/
section

namespace LocallyRamsey.Short
open Finset Real Power
open scoped Classical
noncomputable section

variable {V Z : Type} [Fintype V] [Fintype Z] {G : SimpleGraph V}
  {P : FiniteLaw V} {T L : ℝ}

/-- The expected mass lost to fluctuations is small for every choice of slots. -/
def Stable (s : Signal V Z T) (R : FiniteLaw V) (D : ℕ) :=
  ∀ A : Finset (Fin D), (iid (Fin D) s.law).mean (fun z =>
    |R.mean (s.weights A z) - 1|) ≤ 1/16

theorem prepare (s : Signal V Z T) (P : FiniteLaw V) (D J : ℕ) {ε : ℝ}
    (he : 0 < ε) (hj : log T ≤ J * ε^2) (hd : (D:ℝ) * (3*ε) ≤ 1/16) :
    ∃ R, Dominated R P ((((T^2)^D)^2)^J) ∧ Stable (s.shifted R) R D := by
  obtain ⟨R,hR,hs⟩ := s.stabilize P J (A := ((T^2)^D)^2)
    (one_le_pow₀ (one_le_pow₀ (one_le_pow₀ s.scale))) hj
  refine ⟨R,hR,?_⟩
  intro A
  have ha : A.card ≤ D := by simpa using card_le_univ A
  exact (s.variation he hs A ha).trans ((mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr ha) (by positivity : 0 ≤ 3*ε)).trans hd)

/-- A counterexample produces the same signal for all subsequent positions,
with both stability and a uniform lower bound on the edge score. -/
theorem prepare_failure {t η B A M ε : ℝ} {D J : ℕ}
    (hB : 1 ≤ B) (he : 0 < η) (he' : η ≤ 1) (ha : 1 ≤ A)
    (ht : T = 1 + exp t) (hl : 2 ≤ T * L) (hb : T * L * A ≤ B)
    (hta : T ≤ η/4 * A) (heps : 0 < ε) (hj : log T ≤ J * ε^2)
    (hd : (D:ℝ) * (3*ε) ≤ 1/16) (hm : 0 ≤ M) (hM : M * (((T^2)^D)^2)^J ≤ L)
    (fail : ¬ Nonempty (Rule G P B η t)) :
    ∃ (Z : Type) (_inst : Fintype Z) (s : Signal V Z (T^2)) (R : FiniteLaw V),
      Dominated R P (((((T^2)^D)^2)^J) * A) ∧ Stable s R D ∧ s.dense G R M (η/8) := by
  subst T
  obtain ⟨p,R,hR,hprop⟩ := hard_domain hB he he' ha hl hb hta fail
  have ht' : 1 ≤ 1 + exp t := le_add_of_nonneg_right (exp_pos _).le
  let s := signalOf p ht'
  obtain ⟨U,hU,hs⟩ := prepare s R D J heps hj hd
  refine ⟨p.Ω, p.finite, s.shifted U, U, hU.trans hR (by positivity),hs,?_⟩
  intro Q hq
  rw [s.shifted_score]
  exact signal_dense p ht' hprop Q ((hq.trans hU hm).mono hM)

end
end LocallyRamsey.Short

end

/- Adapted from LocallyRamsey.Short.Unreserved -/
section

namespace LocallyRamsey.Short
open Finset Real Power
open scoped Classical
noncomputable section

variable {V Z I J : Type} [Fintype V] [Fintype Z] [Fintype I] [DecidableEq I] [Fintype J]
  [DecidableEq J] {T : ℝ} {A : Finset I} {S : I → Finset J}

theorem integral_mass (G : SimpleGraph V) (R : FiniteLaw V)
    {f : I → V → ℝ} (hf : ∀ j ∈ A, ∀ x, 0 ≤ f j x) : integral G R A f ≤ 2^A.card * mass R A f := by
  apply (integral_le G R hf).trans
  unfold mass
  rw [← prod_const,← prod_mul_distrib]
  apply prod_le_prod (fun j hj => R.mean_nonneg fun x => weight_nonneg R (hf j hj x))
  intro j hj
  have hle : R.mean (weight R (f j)) ≤ 2 * R.mean (f j) := by
    rw [← FiniteLaw.mean_mul_const]
    exact R.mean_mono fun x => weight_le R (hf j hj x)
  have hp := R.mean_nonneg (hf j hj)
  have h := sq_sqrt hp
  have hh := sqrt_nonneg (R.mean (f j))
  rcases le_total (√(R.mean (f j))) 1 with he|he
  · linarith only [hle,h,mul_le_mul_of_nonneg_left he hh]
  · linarith only [weight_one R (f j),he]

namespace Signal
variable (s : Signal V Z T) (G : SimpleGraph V) (R : FiniteLaw V)

theorem paired_base {f : I → V → ℝ} (hf : ∀ j ∈ A, ∀ x, 0 ≤ f j x) (hp : paired A S) :
    s.experiment G R A S f ≤ 2^A.card * mass R A f := by
  have h := s.avg_mass (S := S) R hf univ
  have h0 (j : J) : toll A S j = 0 := if_pos (hp.two j)
  simp only [h0,sum_const_zero,pow_zero,one_mul,inter_univ] at h
  apply le_trans _ (mul_le_mul_of_nonneg_left h (by positivity : (0:ℝ) ≤ 2^A.card))
  rw [← FiniteLaw.mean_mul_const]
  exact FiniteLaw.mean_mono _ fun z => integral_mass G R (s.fill_nonneg hf _ z)

theorem split_unreserved (A : Finset I) (S : I → Finset J) (M : Finset J) :
    s.experiment G R A S (fun _ _ => 1) =
    (iid J s.law).mean (fun z => s.experiment G R A (fun i => S i ∩ M)
      (fun i => s.weights (S i ∩ Mᶜ) z)) := by
  have hid : Set.InjOn (id : J → J) M := Set.injOn_id _
  unfold experiment
  rw [refresh_many _ hid]
  apply congrArg (iid J s.law).mean
  funext z
  apply congrArg (iid J s.law).mean
  funext t
  apply integral_eq
  intro i _
  funext x
  unfold fill
  dsimp only
  rw [one_mul, mul_comm (s.weights _ z _), show S i ∩ Mᶜ = S i \ M by ext; simp]
  unfold weights
  rw [← prod_inter_mul_prod_sdiff (S i) M]
  congr 1
  · apply prod_congr rfl
    intro j hj
    have he : patch M id z t j = t j := patch_on hid z t (mem_inter.mp hj).2
    rw [he]
  · apply prod_congr rfl
    intro j hj
    rw [patch_off z t (by simpa using (mem_sdiff.mp hj).2 : j ∉ M.image id)]

/-- After exposing all unreserved slots, pairs cost nothing in expectation.
Only the slots touching three or more positions contribute to the bound. -/
theorem unreserved [Nonempty J] (h : coversPairs A S) {K : ℝ} (hk : 0 ≤ K)
    (step : ∀ (U : I → Finset J) (f : I → V → ℝ), paired A U →
      (∀ i ∈ A, ∀ x, 0 ≤ f i x ∧ f i x * T^(U i).card ≤ T ^ Fintype.card J) →
      s.experiment G R A U f ≤ K * mass R A f) :
    s.experiment G R A S (fun _ _ => 1) ≤ K * T^(∑ j, toll A S j) := by
  obtain ⟨M,hM⟩ := reserve h
  rw [s.split_unreserved G R A S M]
  have ht := s.scale
  have hp := zero_lt_one.trans_le ht
  have hav := s.avg_mass (S := S) R (A := A) (f := fun _ _ => 1)
    (fun _ _ _ => zero_le_one) Mᶜ
  have h1 : mass R A (fun _ _ => 1) = 1 := by simp [mass, FiniteLaw.mean_const]
  have he (z : J → Z) :
      s.fill (fun i => S i ∩ Mᶜ) (fun _ _ => 1) z = fun i => s.weights (S i ∩ Mᶜ) z := by
    funext i x
    exact one_mul _
  simp_rw [he, h1, mul_one] at hav
  have hc : ∑ j ∈ Mᶜ, toll A S j ≤ ∑ j, toll A S j :=
    sum_le_sum_of_subset (subset_univ _)
  apply le_trans _ (mul_le_mul_of_nonneg_left (hav.trans (pow_le_pow_right₀ ht hc)) hk)
  rw [← FiniteLaw.mean_mul_const]
  apply FiniteLaw.mean_mono
  intro z
  apply step _ _ hM
  intro i _ x
  have hw := s.weight_bounds (S i ∩ Mᶜ) z x
  refine ⟨(by positivity : 0 ≤ (T^(S i ∩ Mᶜ).card)⁻¹).trans hw.1,?_⟩
  apply (mul_le_mul_of_nonneg_right hw.2 (by positivity)).trans
  rw [← pow_add,show S i ∩ Mᶜ = S i \ M by ext; simp,add_comm,card_inter_add_card_sdiff]
  exact pow_le_pow_right₀ ht (card_le_univ _)

end Signal
end
end LocallyRamsey.Short

end

/- Adapted from LocallyRamsey.Short.SmallMass -/
section

namespace LocallyRamsey.Short
open Finset Real Power
open scoped Classical
noncomputable section

namespace Signal
variable {V Z I J : Type} [Fintype V] [Fintype Z] [Fintype I] [DecidableEq I] [Fintype J]
  [DecidableEq J] {T : ℝ} {A : Finset I} {S : I → Finset J} {f : I → V → ℝ}

def allowed (T : ℝ) (A : Finset I) (S : I → Finset J) (f : I → V → ℝ) :=
  ∀ i ∈ A, ∀ x, 0 ≤ f i x ∧ f i x * T^(S i).card ≤ T ^ Fintype.card J

omit [Fintype V] [Fintype I] [DecidableEq I] [DecidableEq J] in
theorem allowed.le (hf : allowed T A S f) (ht : 1 ≤ T) {i : I} (hi : i ∈ A) (x : V) :
    f i x ≤ T ^ Fintype.card J :=
  (le_mul_of_one_le_right (hf i hi x).1 (one_le_pow₀ ht)).trans (hf i hi x).2

omit [Fintype V] [Fintype I] [DecidableEq I] [DecidableEq J] in
theorem allowed.nonneg (hf : allowed T A S f) : ∀ i ∈ A, ∀ x, 0 ≤ f i x :=
  fun i hi x => (hf i hi x).1

variable (s : Signal V Z T) (G : SimpleGraph V) (R : FiniteLaw V)

omit [Fintype V] [Fintype I] in
theorem allowed.next {i : I} {b : I → J} (hf : allowed T A S f)
    (hc : core A S i b) (t : I → Z) (x : V) :
    allowed T (A.erase i) (fun j => S j \ S i) (s.nextWeight G f t x) := by
  intro j hj y
  obtain ⟨ha,hu⟩ := hf j (mem_erase.mp hj).2 y
  have ht := zero_lt_one.trans_le s.scale
  unfold nextWeight
  dsimp only
  split
  · simp [pow_nonneg ht.le]
  refine ⟨mul_nonneg ha (s.positive _ _).le,?_⟩
  have he := card_inter_add_card_sdiff (S j) (S i)
  rw [hc.2.2 j hj, card_singleton] at he
  rw [← he,pow_add,pow_one,← mul_assoc] at hu
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (s.bounds _ _).2 ha)
    (pow_nonneg ht.le _)).trans hu

/-- If one conditional density would be too large, the corresponding
unnormalized mass is small enough to pay for all remaining positions. -/
theorem tiny {i : I} (hi : i ∈ A) (hf : allowed T A S f) {M K : ℝ}
    (hm : R.mean (f i) ≤ M)
    (hc : (2 * (T ^ Fintype.card J)^2)^A.card * √M ≤ K) :
    s.experiment G R A S f ≤ K * mass R A f := by
  let L := T ^ Fintype.card J
  let B := 2 * L^2
  have ht := zero_lt_one.trans_le s.scale
  have hl : 1 ≤ L := one_le_pow₀ s.scale
  have hl' : 0 < L := by linarith
  have hb : 0 ≤ B := by unfold B; positivity
  have hn := hf.nonneg
  have hL (j : I) (hj : j ∈ A) : R.mean (f j) ≤ L :=
    (R.mean_mono (fun x => hf.le s.scale hj x)).trans_eq (R.mean_const _)
  have hmass : (∏ j ∈ A, (2 * L * √(R.mean (f j)))) ≤ K := by
    calc
      _ ≤ (∏ j ∈ A, B * (if j = i then √M else 1)) := by
        apply prod_le_prod (fun _ _ => by positivity)
        intro j hj
        by_cases h : j = i
        · subst j
          rw [if_pos rfl]
          exact mul_le_mul (by unfold B; nlinarith) (sqrt_le_sqrt hm) (sqrt_nonneg _) hb
        · rw [if_neg h,mul_one]
          have h1 : √(R.mean (f j)) ≤ L := sqrt_le_iff.mpr
            ⟨hl'.le,(hL j hj).trans (by nlinarith)⟩
          unfold B
          linarith only [mul_le_mul_of_nonneg_left h1 hl'.le]
      _ ≤ K := by rw [prod_mul_distrib,prod_const,prod_ite_eq',if_pos hi]; exact hc
  unfold experiment
  apply le_trans _ ((iid J s.law).mean_const _).le
  apply FiniteLaw.mean_mono
  intro z
  apply (integral_le G R (s.fill_nonneg hn S z)).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right hmass (mass_nonneg R A f))
  unfold mass
  rw [← prod_mul_distrib]
  apply prod_le_prod (fun j hj => R.mean_nonneg fun x =>
    weight_nonneg R (s.fill_nonneg hn S z j hj x))
  intro j hj
  rw [mul_assoc,mul_self_sqrt (R.mean_nonneg (hn j hj)), ← FiniteLaw.mean_mul_const]
  apply R.mean_mono
  intro x
  apply (weight_le R (s.fill_nonneg hn S z j hj x)).trans
  have hle : s.weights (S j) z x ≤ L := (s.weight_bounds (S j) z x).2.trans
    (pow_le_pow_right₀ s.scale (card_le_univ _))
  unfold fill
  linarith only [mul_le_mul_of_nonneg_left hle (hn j hj x)]

end Signal
end
end LocallyRamsey.Short

end

/- Adapted from LocallyRamsey.Short.Elimination -/
section

namespace LocallyRamsey.Short
open Finset Real Power
open scoped Classical
noncomputable section

variable {V I J Z : Type} [Fintype V] [Fintype I] [DecidableEq I] [Fintype J]
  [DecidableEq J] [Fintype Z] {T d : ℝ} {A : Finset I} {i : I}
  {f : I → V → ℝ} {S : I → Finset J} {R : FiniteLaw V}

namespace Signal
variable (s : Signal V Z T) (G : SimpleGraph V)

omit [Fintype I] [DecidableEq I] in
theorem next_mass (hf : ∀ j ∈ A, ∀ x, 0 ≤ f j x) (hm : ∀ j ∈ A, 0 < R.mean (f j))
    (t : I → Z) (x : V) :
    mass R A (s.nextWeight G f t x) = mass R A f *
      ∏ j ∈ A, √(s.avoid G (positiveLaw R (f j)) (t j) x) := by
  unfold mass
  rw [← prod_mul_distrib]
  apply prod_congr rfl
  intro j hj
  rw [← sqrt_mul (hm j hj).le,avoid,law_mean (hf j hj) (hm j hj)]
  congr 2
  funext y
  unfold nextWeight
  split <;> simp

def chosen (R : FiniteLaw V) (A : Finset I) (i : I) (f : I → V → ℝ) (d : ℝ) :=
  s.good G (positiveLaw R (f i)) (fun j => positiveLaw R (f j)) (A.erase i) d

def bad (R : FiniteLaw V) (A : Finset I) (i : I) (f : I → V → ℝ) (d : ℝ) :=
  Function.update f i (cut (fun x => ¬s.chosen G R A i f d x) (f i))

def cheap (R : FiniteLaw V) (A : Finset I) (i : I) (f : I → V → ℝ) (d : ℝ) :=
  (∑ j ∈ A.erase i, s.law.mean (s.pair G (positiveLaw R (f i)) (positiveLaw R (f j)) d)) ≤
    ((A.erase i).card:ℝ) - 2 * (((A.erase i).card:ℝ)+1)*d

omit [Fintype I] in
theorem bad_mass (hi : i ∈ A) (hf : ∀ j ∈ A, ∀ x, 0 ≤ f j x)
    (hm : ∀ j ∈ A, 0 < R.mean (f j)) (hd : 0 < d) (hle : d ≤ 1)
    (hs : s.cheap G R A i f d) :
    (R.mean (s.bad G R A i f d i) < R.mean (f i)) ∧
    mass R A (s.bad G R A i f d) ≤ (1-d) * mass R A f := by
  let B := s.chosen G R A i f d
  have he : s.bad G R A i f d i = cut (fun x => ¬B x) (f i) := Function.update_self _ _ _
  have h := s.bad_small G (positiveLaw R (f i)) (fun j => positiveLaw R (f j)) hd hs
  have h1 := mul_le_mul_of_nonneg_left h (hm i hi).le
  rw [law_mean (hf i hi) (hm i hi)] at h1
  have h2 : R.mean (s.bad G R A i f d i) ≤ R.mean (f i) * (1-2*d) := by
    rw [he]
    apply le_trans _ h1
    apply R.mean_mono
    intro x
    unfold cut B chosen
    split_ifs <;> first | simp; done | grind
  constructor
  · linarith only [h2,mul_pos (hm i hi) hd]
  have h3 : √(R.mean (s.bad G R A i f d i)) ≤ (1-d)*√(R.mean (f i)) := by
    apply sqrt_le_iff.mpr
    refine ⟨mul_nonneg (by linarith) (sqrt_nonneg _),?_⟩
    rw [mul_pow,sq_sqrt (hm i hi).le]
    linarith only [h2, mul_nonneg (sq_nonneg d) (hm i hi).le]
  unfold mass
  rw [← mul_prod_erase _ _ hi,← mul_prod_erase _ (fun j => √(R.mean (f j))) hi,← mul_assoc]
  have he' : (∏ j ∈ A.erase i, √(R.mean (s.bad G R A i f d j))) =
      ∏ j ∈ A.erase i, √(R.mean (f j)) := by
    apply prod_congr rfl
    intro j hj
    unfold bad
    rw [Function.update_of_ne (mem_erase.mp hj).1]
  rw [he']
  exact mul_le_mul_of_nonneg_right h3 (mass_nonneg R (A.erase i) f)

/-- Remove a single position. The branch in which it fails the row test
is covered by a strict restriction at the same number of positions. -/
theorem eliminate {b : I → J} (hc : core A S i b) (hi : i ∈ A)
    (hf : ∀ j ∈ A, ∀ x, 0 ≤ f j x) (hm : ∀ j ∈ A, 0 < R.mean (f j))
    (hd : 0 < d) (hs : s.cheap G R A i f d)
    {K : ℝ} (hk : 0 ≤ K)
    (hnext : ∀ t x, s.experiment G R (A.erase i) (fun j => S j \ S i)
      (s.nextWeight G f t x) ≤ K * mass R (A.erase i) (s.nextWeight G f t x)) :
    s.experiment G R A S f ≤ s.experiment G R A S (s.bad G R A i f d) +
      (K * √2 * exp (-(A.card:ℝ)*d)) * mass R A f := by
  let D := A.erase i
  let P := positiveLaw R (f i)
  let W := fun j => positiveLaw R (f j)
  let B := s.chosen G R A i f d
  let a := fun t : I → Z => fun x : V => ∏ j ∈ D, s.w (t j) x
  let c := fun t => normFactor R (s.rowWeight f A i t)
  let L := fun t x => R.mean (f i) * a t x / c t
  have hp (t : I → Z) (x : V) : 0 ≤ a t x :=
    prod_nonneg fun j _ => (s.positive _ _).le
  have cp (t : I → Z) : 0 < c t := norm_pos R _
  have l0 (t : I → Z) (x : V) : 0 ≤ L t x := div_nonneg
    (mul_nonneg (hm i hi).le (hp t x)) (cp t).le
  have l1 (t : I → Z) : P.mean (L t) ≤ 1 := by
    have aux : P.mean (L t) = R.mean (weight R (s.rowWeight f A i t)) := by
      rw [Short.weight_mean]
      change (∑ x, P.prob x * (R.mean (f i) * a t x / c t)) =
        R.mean (fun x => f i x * a t x) / c t
      rw [← law_mean (hf i hi) (hm i hi)]
      change _ = (R.mean (f i) * ∑ x, P.prob x * a t x) / c t
      rw [mul_sum,sum_div]
      apply sum_congr rfl
      intro x _
      ring
    rw [aux]; exact weight_one R _
  have l2 (t : I → Z) (x : V) : L t x ≤ 2 * R.mean (f i) * a t x := by
    unfold L
    rw [div_le_iff₀ (cp t)]
    have he : 1/2 ≤ c t := le_max_left _ _
    linarith only [mul_le_mul_of_nonneg_left he (mul_nonneg (hm i hi).le (hp t x))]
  have bound := s.row_bound (A := D) G P W hd hs L l0 l1 (hm i hi).le l2
  let r := K * mass R D f
  have hD : (D.card:ℝ) + 1 = (A.card:ℝ) := by exact_mod_cast card_erase_add_one hi
  rw [hD] at bound
  have hb := mul_le_mul_of_nonneg_left bound (show 0 ≤ r from mul_nonneg hk (mass_nonneg _ _ _))
  have eq : r * (√(2 * R.mean (f i)) * exp (-(A.card:ℝ)*d)) =
      (K * √2 * exp (-(A.card:ℝ)*d)) * mass R A f := by
    rw [sqrt_mul (by norm_num),show mass R A f = √(R.mean (f i)) * mass R D f from
      (mul_prod_erase A _ hi).symm]
    unfold r
    ring
  rw [eq, ← FiniteLaw.mean_mul_const] at hb
  apply (s.experiment_split G R hi hf hc B).trans
  apply add_le_add_right
  apply le_trans _ hb
  apply FiniteLaw.mean_mono
  intro t
  have he (g : V → ℝ) : P.mean (fun x => L t x * g x) =
      R.mean (fun x => weight R (s.rowWeight f A i t) x * g x) := by
    have h := law_mean (hf i hi) (hm i hi) (fun x => a t x / c t * g x)
    rw [← FiniteLaw.mean_mul_const] at h
    apply Eq.trans _ (h.trans _)
    · apply congrArg P.mean
      funext x
      unfold L; ring
    · apply congrArg R.mean
      funext x
      change _ = f i x * a t x / c t * g x
      ring
  let v := fun x => ∏ j ∈ D, √(s.avoid G (W j) (t j) x)
  have e : P.mean (fun x => if B x then L t x * v x else 0) =
      R.mean (fun x => weight R (s.rowWeight f A i t) x * (if B x then v x else 0)) := by
    rw [← he (fun x => if B x then v x else 0)]
    simp only [mul_ite,mul_zero]
  change _ ≤ r * P.mean (fun x => if B x then L t x * v x else 0)
  rw [e, ← FiniteLaw.mean_mul_const]
  apply R.mean_mono
  intro x
  by_cases hx : B x
  · rw [if_pos hx,if_pos hx, mul_left_comm r]
    apply mul_le_mul_of_nonneg_left _ (weight_nonneg R (mul_nonneg (hf i hi x) (hp t x)))
    apply (hnext t x).trans_eq
    rw [s.next_mass G (fun j hj => hf j (mem_erase.mp hj).2)
      (fun j hj => hm j (mem_erase.mp hj).2),← mul_assoc]
  · simp [hx]

end Signal
end
end LocallyRamsey.Short

end

/- Adapted from LocallyRamsey.Short.Price -/
section

namespace LocallyRamsey.Short
open Finset Real Power
open scoped Classical
noncomputable section

namespace Signal

/-- Cost allowed for the remaining a positions out of a set of n.
The exponential saving starts when a exceeds n/2. -/
def price (n : ℕ) (d : ℝ) (a : ℕ) :=
  exp ((n:ℝ) + n*d/4*((n:ℝ)/2-a))

structure Costs (n : ℕ) (L M d : ℝ) : Prop where
  pos : 0 < d
  small : d ≤ 1
  many : 2 ≤ n*d
  saving : 2 * exp (-(n:ℝ)*d/4) ≤ d
  cap : 0 < M
  slack : (2 * L^2)^n * √(L/M) ≤ exp (-((n:ℝ)^2))

namespace Costs
variable {n a : ℕ} {L M d : ℝ} (c : Costs n L M d)
include c

theorem slack_le (ha : a ≤ n) (hL : 1 ≤ L) :
    (2 * L^2)^a * √(L/M) ≤ price n d a := by
  apply (mul_le_mul_of_nonneg_right (pow_le_pow_right₀
    (show 1 ≤ 2 * L^2 by nlinarith) ha) (sqrt_nonneg _)).trans
  apply c.slack.trans
  rw [price,exp_le_exp]
  have hu : (a:ℝ) ≤ n := by exact_mod_cast ha
  have hd := c.pos
  linarith only [mul_le_mul_of_nonneg_left hu (show 0 ≤ (n:ℝ)*d by positivity),
    mul_le_mul_of_nonneg_left c.small (sq_nonneg (n:ℝ)),
    show 0 ≤ (n:ℝ)^2*d by positivity, sq_nonneg (n:ℝ), Nat.cast_nonneg (α := ℝ) n]

theorem early (ha : (a:ℝ) ≤ (n:ℝ)/2) : (2:ℝ)^a ≤ price n d a := by
  have hd := c.pos
  apply (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2)
    (show 2 ≤ exp 1 by linarith [exp_one_gt_d9]) a).trans
  rw [← exp_nat_mul,price,exp_le_exp]
  linarith only [ha,Nat.cast_nonneg (α := ℝ) n, mul_nonneg (show 0 ≤ (n:ℝ)*d/4 by positivity)
    (sub_nonneg.mpr ha)]

theorem later (ha : (n:ℝ)/2 < (a:ℝ)) :
    price n d (a-1) * √2 * exp (-(a:ℝ)*d) ≤ price n d a * d := by
  have ha' : 1 ≤ a := by
    by_contra! h
    have : a = 0 := by omega
    rw [this,Nat.cast_zero] at ha
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have ht : √2 ≤ 2 := sqrt_le_iff.mpr (by norm_num)
  have e : price n d (a-1) * exp (-(a:ℝ)*d) ≤ price n d a * exp (-(n:ℝ)*d/4) := by
    rw [price,price,← exp_add,← exp_add,exp_le_exp,Nat.cast_sub ha',Nat.cast_one]
    linarith only [mul_le_mul_of_nonneg_right ha.le c.pos.le]
  rw [mul_right_comm]
  apply (mul_le_mul e ht (sqrt_nonneg _) (by unfold price; positivity)).trans
  rw [mul_assoc, mul_comm _ (2:ℝ)]
  exact mul_le_mul_of_nonneg_left c.saving (exp_pos _).le

end Costs

variable {V I J Z : Type} [Fintype V] [Fintype I] [DecidableEq I] [Fintype J]
  [DecidableEq J] [Fintype Z] {T d : ℝ} {A : Finset I} {i : I}
  {f : I → V → ℝ} {S : I → Finset J} {R : FiniteLaw V}
  (s : Signal V Z T) (G : SimpleGraph V)

def rank (A : Finset I) (f : I → V → ℝ) :=
  ∑ i ∈ A, (univ.filter (fun x => 0 < f i x)).card

omit [Fintype I] [DecidableEq J] in
theorem bad_allowed (hf : allowed T A S f) (hi : i ∈ A) (d : ℝ) (R : FiniteLaw V) :
    allowed T A S (s.bad G R A i f d) := by
  intro j hj x
  unfold bad
  by_cases h : j = i
  · subst j
    rw [Function.update_self]
    unfold cut
    split
    · exact hf i hi x
    · have ht := zero_lt_one.trans_le s.scale
      rw [zero_mul]
      exact ⟨le_rfl,by positivity⟩
  · rw [Function.update_of_ne h]
    exact hf j hj x

omit [Fintype I] in
theorem rank_lt (hi : i ∈ A)
    (hm : R.mean (s.bad G R A i f d i) < R.mean (f i)) :
    rank A (s.bad G R A i f d) < rank A f := by
  let g := s.bad G R A i f d
  let U := fun (a : V → ℝ) => univ.filter (fun x => 0 < a x)
  have hsub : U (g i) ⊆ U (f i) := by
    intro x hx
    have hh := (mem_filter.mp hx).2
    unfold g bad at hh
    rw [Function.update_self] at hh
    unfold cut at hh
    split at hh
    · exact mem_filter.mpr ⟨mem_univ _,hh⟩
    · exact (lt_irrefl _ hh).elim
  have hlt : (U (g i)).card < (U (f i)).card := by
    apply card_lt_card
    refine ⟨hsub,?_⟩
    intro hc
    apply hm.not_ge
    apply R.mean_mono
    intro x
    unfold bad
    rw [Function.update_self]
    unfold cut
    split
    · exact le_rfl
    · rename_i hx
      by_contra! h0
      have h1 := (mem_filter.mp (hc (mem_filter.mpr ⟨mem_univ x,h0⟩))).2
      unfold g bad at h1
      rw [Function.update_self] at h1
      unfold cut at h1
      rw [if_neg hx] at h1
      exact lt_irrefl _ h1
  apply sum_lt_sum _ ⟨i,hi,hlt⟩
  intro j _
  by_cases hj : j = i
  · subst j; exact hlt.le
  · unfold bad
    rw [Function.update_of_ne hj]

end Signal
end
end LocallyRamsey.Short

end

/- Adapted from LocallyRamsey.Short.Rows -/
section

namespace LocallyRamsey.Short
open Finset Real Power
open scoped Classical
noncomputable section

namespace Signal
variable {V I J Z : Type} [Fintype V] [Fintype I] [DecidableEq I] [Fintype J]
  [DecidableEq J] [Fintype Z] {T d M a : ℝ} {A : Finset I}
  {f : I → V → ℝ} {S : I → Finset J} {R : FiniteLaw V} {G : SimpleGraph V}
  {s : Signal V Z T} {n : ℕ}

theorem paired_step (c : Costs n (T ^ Fintype.card J) M d)
    (hden : s.dense G R M a) (ha : 0 ≤ a) (hda : 8*d ≤ a^2)
    (hn : A.card ≤ n) (hlarge : (n:ℝ)/2 < A.card) (hp : paired A S)
    (prev : ∀ i ∈ A, ∀ g, allowed T (A.erase i) (fun j => S j \ S i) g →
      s.experiment G R (A.erase i) (fun j => S j \ S i) g ≤
        price n d (A.card-1) * mass R (A.erase i) g)
    (hf : allowed T A S f) :
    s.experiment G R A S f ≤ price n d A.card * mass R A f := by
  let L := T ^ Fintype.card J
  have ht : 1 ≤ L := one_le_pow₀ s.scale
  have hl : 0 < L := by linarith
  have hm := c.cap
  have hd := c.pos
  have aux (k : ℕ) : ∀ g : I → V → ℝ, allowed T A S g → rank A g = k →
      s.experiment G R A S g ≤ price n d A.card * mass R A g := by
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro g hg he
      by_cases hsmall : ∃ i ∈ A, R.mean (g i) ≤ L/M
      · obtain ⟨i,hi,htiny⟩ := hsmall
        exact s.tiny G R hi hg htiny (c.slack_le hn ht)
      push Not at hsmall
      have hnz (i : I) (hi : i ∈ A) : 0 < R.mean (g i) :=
        (div_pos hl hm).trans (hsmall i hi)
      let U := fun i => positiveLaw R (g i)
      have hu (i : I) (hi : i ∈ A) : Dominated (U i) R M := by
        intro x
        have h0 := hnz i hi
        unfold U positiveLaw
        rw [dif_pos ⟨hg.nonneg i hi, h0⟩]
        change R.prob x * g i x / R.mean (g i) ≤ M * R.prob x
        rw [div_le_iff₀ h0, mul_assoc, mul_left_comm]
        apply mul_le_mul_of_nonneg_left _ (R.nonneg x)
        rw [mul_comm]
        exact (hg.le s.scale hi x).trans ((div_lt_iff₀ hm).mp (hsmall i hi)).le
      have hc : 1 ≤ (A.card:ℝ)*d := by
        linarith only [c.many,mul_lt_mul_of_pos_right hlarge hd]
      obtain ⟨i,hi,hs⟩ := s.choose_row G U hden hu hd ha hda hc
      have hc' : s.cheap G R A i g d := by
        unfold cheap
        have eq : ((A.erase i).card:ℝ)+1 = (A.card:ℝ) := by exact_mod_cast card_erase_add_one hi
        rw [eq]
        exact hs
      obtain ⟨b,hb⟩ := hp i hi
      obtain ⟨hlt,hbad⟩ := s.bad_mass G hi hg.nonneg hnz hd c.small hc'
      have hk : rank A (s.bad G R A i g d) < k := (s.rank_lt G hi hlt).trans_eq he
      have hbad' := ih _ hk _ (s.bad_allowed G hg hi d R) rfl
      have hv := s.eliminate G hb hi hg.nonneg hnz hd hc'
        (show 0 ≤ price n d (A.card-1) from (exp_pos _).le)
        (fun t x => prev i hi _ (allowed.next s G hg hb t x))
      have hk0 : 0 ≤ price n d A.card := (exp_pos _).le
      have h1 := hbad'.trans (mul_le_mul_of_nonneg_left hbad hk0)
      have h2 := mul_le_mul_of_nonneg_right (c.later hlarge) (mass_nonneg R A g)
      exact hv.trans ((add_le_add h1 h2).trans_eq (by ring))
  exact aux _ f hf rfl

theorem paired_bound (c : Costs n (T ^ Fintype.card J) M d)
    (hden : s.dense G R M a) (ha : 0 ≤ a) (hda : 8*d ≤ a^2)
    (hn : A.card ≤ n) (hp : paired A S) (hf : allowed T A S f) :
    s.experiment G R A S f ≤ price n d A.card * mass R A f := by
  induction A using Finset.strongInductionOn generalizing S f with
  | _ A ih =>
    by_cases h : (A.card:ℝ) ≤ (n:ℝ)/2
    · exact (s.paired_base G R hf.nonneg hp).trans
        (mul_le_mul_of_nonneg_right (c.early h) (mass_nonneg _ _ _))
    apply paired_step c hden ha hda hn (lt_of_not_ge h) hp _ hf
    intro i hi g hg
    rw [← card_erase_of_mem hi]
    exact ih (A.erase i) (erase_ssubset hi)
      ((card_le_card (erase_subset _ _)).trans hn) (hp.erase hi) hg

/-- Probability bound for any specified group of positions, keeping the
penalty from observations involving three or more positions explicit. -/
theorem fixed_group [Nonempty J] (c : Costs A.card (T ^ Fintype.card J) M d)
    (hden : s.dense G R M a) (ha : 0 ≤ a) (hda : 8*d ≤ a^2)
    (h : coversPairs A S) :
    s.experiment G R A S (fun _ _ => 1) ≤
      price A.card d A.card * T^(∑ j, toll A S j) :=
  s.unreserved G R h (exp_pos _).le fun _ _ hp hf =>
    paired_bound c hden ha hda le_rfl hp hf

end Signal
end
end LocallyRamsey.Short

end

/- Adapted from LocallyRamsey.Short.Sampling -/
section

namespace LocallyRamsey.Short
open Finset Real Power
open scoped Classical
noncomputable section

open FiniteLaw Signal
variable {V Z : Type} [Fintype V] [Fintype Z] {N k m r D : ℕ} {a d M T : ℝ}
  {G : SimpleGraph V} {R : FiniteLaw V} {S : Fin N → Finset (Fin D)}
  {s : Signal V Z T}

def missed (R : FiniteLaw V) (f : Fin N → V → ℝ) := ∑ i, |R.mean (f i) - 1|

def allFree (G : SimpleGraph V) (R : FiniteLaw V) (k : ℕ) (f : Fin N → V → ℝ) :=
  ∑ A : ↥(subsets N k), integral G R A.val f

theorem integral_nonneg {f : Fin N → V → ℝ} (hf : ∀ i x, 0 ≤ f i x) (A : Finset (Fin N)) :
    0 ≤ integral G R A f := by
  apply FiniteLaw.mean_nonneg
  intro x
  split
  · exact prod_nonneg fun i _ => weight_nonneg R (hf i _)
  · exact le_rfl

theorem enough {f : Fin N → V → ℝ} (hm : 2*m ≤ N)
    (h : missed R f ≤ N/8) :
    m ≤ (univ.filter (fun i => 1/2 ≤ R.mean (f i))).card := by
  let U := univ.filter (fun i => 1/2 ≤ R.mean (f i))
  have hu : (N:ℝ) ≤ (U.card:ℝ) + 2 * missed R f := by
    have he : (U.card:ℝ) = ∑ i, if 1/2 ≤ R.mean (f i) then (1:ℝ) else 0 := by
      simp [U]
    rw [he,missed,mul_sum,← sum_add_distrib]
    apply le_trans (b := ∑ _i : Fin N, (1:ℝ)) (by simp)
    apply sum_le_sum
    intro i _
    split
    · exact le_add_of_nonneg_right (by positivity)
    · rename_i hi
      linarith [neg_le_abs (R.mean (f i)-1)]
  change m ≤ U.card
  have hm' : 2*(m:ℝ) ≤ N := by exact_mod_cast hm
  exact Nat.cast_le (α := ℝ) |>.mp (by linarith)

theorem draw_contradiction [DecidableEq V] (hG : LocalIndep G m r)
    (hk : k ≤ r) (hm : 2*m ≤ N) {f : Fin N → V → ℝ}
    (hf : ∀ i x, 0 ≤ f i x) (hmiss : missed R f ≤ N/8)
    (hz : allFree G R k f ≤ 1/2) (ha : 0 ≤ a)
    (hp : ∀ i x, (pick R (f i)).prob x ≤ a) (hc : (N:ℝ)^2*a ≤ 1/4) : False := by
  let q := product fun i => pick R (f i)
  let U := univ.filter (fun i => 1/2 ≤ R.mean (f i))
  let bad := fun A : ↥(subsets N k) => fun x => A.val ⊆ U ∧ Free G A.val x
  have hb (A : ↥(subsets N k)) : q.event (bad A) ≤ integral G R A.val f := by
    by_cases hA : A.val ⊆ U
    · rw [← integral_event G R f A.val (fun i _ => hf i) (fun i hi => (mem_filter.mp (hA hi)).2)]
      exact q.event_mono fun _ h => h.2
    · rw [← mean_indicator]
      simpa only [bad,hA,false_and,ite_false,FiniteLaw.mean_const] using
        (integral_nonneg (G := G) (R := R) hf A.val)
  have h1 : q.event (fun x => ∃ A, bad A x) ≤ 1/2 :=
    (q.event_exists_le_sum bad).trans ((sum_le_sum fun A _ => hb A).trans hz)
  have h2 : q.event (fun x => ¬Function.Injective x) ≤ 1/4 :=
    (repeated _ ha hp).trans hc
  obtain ⟨x,hx⟩ := q.event_lt_one_exists_not
    ((union_two q (fun x => ¬Function.Injective x) (fun x => ∃ A, bad A x)).trans_lt
      (by linarith only [h1,h2]))
  exact (not_or.mp hx).2 (positions hG hk U (enough hm hmiss) x (not_not.mp (not_or.mp hx).1))

theorem choose_labels (h : Stable s R D) (hn : 0 < N)
    {B : ℝ} (hB : 0 ≤ B) (hb : (N:ℝ)^k * B ≤ 1/4)
    (ht : ∀ A : Finset (Fin N), A.card = k →
      s.experiment G R A S (fun _ _ => 1) ≤ B) :
    ∃ z : Fin D → Z, missed R (fun i => s.weights (S i) z) ≤ N/8 ∧
      allFree G R k (fun i => s.weights (S i) z) ≤ 1/2 := by
  let f := fun z i => s.weights (S i) z
  let q := iid (Fin D) s.law
  have h1 : q.mean (fun z => missed R (f z)) ≤ N/16 := by
    unfold missed
    rw [q.mean_sum univ (fun i z => |R.mean (f z i)-1|)]
    apply (sum_le_sum (fun i _ => h (S i))).trans
    simp
    linarith
  have h2 : q.mean (fun z => allFree G R k (f z)) ≤ 1/4 := by
    unfold allFree
    rw [q.mean_sum univ (fun (A : ↥(subsets N k)) z => integral G R A.val (f z))]
    apply le_trans _ ((mul_le_mul_of_nonneg_right (count_subsets N k) hB).trans hb)
    apply le_trans (b := ∑ _A : ↥(subsets N k), B) _ (by simp)
    apply sum_le_sum
    intro A _
    have he (z : Fin D → Z) : s.fill S (fun _ _ => 1) z = f z := by
      funext i x; exact one_mul _
    have hh := ht A.val (mem_powersetCard.mp A.property).2
    unfold experiment at hh
    simp_rw [he] at hh
    exact hh
  have hn' : (0:ℝ) < N := by exact_mod_cast hn
  obtain ⟨z,hz⟩ := some_le_mean q (fun z => 4 * missed R (f z) + N * allFree G R k (f z))
  rw [q.mean_add,q.mean_mul_const,q.mean_mul_const] at hz
  have hm : 0 ≤ missed R (f z) := sum_nonneg fun _ _ => abs_nonneg _
  have hf : 0 ≤ allFree G R k (f z) := sum_nonneg fun _ _ => integral_nonneg
    (fun i x => prod_nonneg fun j _ => (s.positive (z j) x).le) _
  refine ⟨z,?_,?_⟩
  · change missed R (f z) ≤ _
    linarith only [hz,h1,mul_le_mul_of_nonneg_left h2 hn'.le,mul_nonneg hn'.le hf]
  · change allFree G R k (f z) ≤ _
    apply le_of_mul_le_mul_left _ hn'
    linarith only [hz,h1,mul_le_mul_of_nonneg_left h2 hn'.le,hm]

end
end LocallyRamsey.Short

end

/- Adapted from LocallyRamsey.Short.Contradiction -/
section

namespace LocallyRamsey.Short
open Finset Real Power
open scoped Classical
noncomputable section

open Signal
variable {V Z : Type} [Fintype V] [Fintype Z] {N k m r D : ℕ} {a d M T : ℝ}
  {G : SimpleGraph V} {R : FiniteLaw V} {S : Fin N → Finset (Fin D)}
  {s : Signal V Z T}

theorem pick_bound (s : Signal V Z T) (R : FiniteLaw V)
    (A : Finset (Fin D)) (z : Fin D → Z) (x : V) :
    (pick R (s.weights A z)).prob x ≤ (T^D)^2 * R.prob x := by
  have h (x : V) : 0 ≤ s.weights A z x := prod_nonneg fun i _ => (s.positive _ _).le
  have ht := zero_lt_one.trans_le s.scale
  have hm := (mean_mass R (s.weight_bounds A z)).1
  have hp : 0 < R.mean (s.weights A z) := lt_of_lt_of_le (by positivity) hm
  have ha : A.card ≤ D := by simpa using card_le_univ A
  rw [pick,positiveLaw,dif_pos ⟨h,hp⟩]
  change R.prob x * s.weights A z x / R.mean (s.weights A z) ≤ _
  rw [div_le_iff₀ hp,mul_assoc,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (s.weight_cap R ha z x) (R.nonneg x)

theorem contradiction [DecidableEq V] [NeZero D]
    (c : Costs k (T^D) M d) (hden : s.dense G R M a) (hstable : Stable s R D)
    (ha : 0 ≤ a) (hda : 8*d ≤ a^2)
    (hG : LocalIndep G m r) (hk : k ≤ r) (hm : 2*m ≤ N) (hn : 0 < N)
    {b δ : ℝ}
    (hdesign : ∀ A : Finset (Fin N), A.card = k →
      coversPairs A S ∧ (∑ j, (toll A S j : ℝ)) < b)
    (hcost : (N:ℝ)^k * (price k d k * exp (b * log T)) ≤ 1/4)
    (hδ : 0 < δ) (hR : ∀ x, R.prob x ≤ δ)
    (hcoll : (N:ℝ)^2 * ((T^D)^2 * δ) ≤ 1/4) : False := by
  have ht := s.scale
  have hpos := zero_lt_one.trans_le ht
  have cc : Costs k (T^Fintype.card (Fin D)) M d := by simpa
  have hh (A : Finset (Fin N)) (h : A.card = k) :
      s.experiment G R A S (fun _ _ => 1) ≤ price k d k * exp (b * log T) := by
    obtain ⟨hp,htoll⟩ := hdesign A h
    have hc := fixed_group (show Costs A.card (T^Fintype.card (Fin D)) M d by rw [h];exact cc)
      hden ha hda hp
    rw [h] at hc
    apply hc.trans
    apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
    rw [← exp_log (show 0 < T^(∑ j, toll A S j) by positivity),log_pow,exp_le_exp,Nat.cast_sum]
    exact mul_le_mul_of_nonneg_right htoll.le (log_nonneg ht)
  obtain ⟨z,hz,hF⟩ := choose_labels hstable hn
    (show 0 ≤ price k d k * exp (b * log T) by unfold price; positivity) hcost hh
  exact draw_contradiction hG hk hm
    (fun _ _ => prod_nonneg fun _ _ => (s.positive _ _).le) hz hF
    (by positivity : 0 ≤ (T^D)^2 * δ)
    (fun i x => (pick_bound s R (S i) z x).trans
      (mul_le_mul_of_nonneg_left (hR x) (sq_nonneg _))) hcoll

end
end LocallyRamsey.Short

end

/- Adapted from LocallyRamsey.Short.Window -/
section

namespace LocallyRamsey.Short
open Finset Real Power
open scoped Classical
noncomputable section

open Signal

def factor (t : ℝ) := 1 + exp t

structure Window (t : ℝ) (k : ℕ) : Prop where
  big : 1000 ≤ t
  lo : t^10 ≤ (k:ℝ)
  hi : (k:ℝ) ≤ t^11

namespace Window

variable {t : ℝ} {k : ℕ} (w : Window t k)
include w

theorem pos : 0 < t := by linarith [w.big]
theorem unit : 1 ≤ t := by linarith [w.big]
theorem kbig : 1000 ≤ (k:ℝ) := by
  have hx : t ≤ t^10 := le_self_pow₀ w.unit (by norm_num)
  linarith [w.lo,w.big]

theorem gap {x : ℝ} {i j : ℕ} (hx : x ≤ 1000) (h : i < j) : x*t^i ≤ t^j := by
  apply (mul_le_mul_of_nonneg_right (hx.trans w.big) (pow_nonneg w.pos.le i)).trans
  rw [← pow_succ']
  exact pow_le_pow_right₀ w.unit h

theorem kpow (j : ℕ) : t^(10*j) ≤ (k:ℝ)^j ∧ (k:ℝ)^j ≤ t^(11*j) := by
  rw [pow_mul,pow_mul]
  exact ⟨pow_le_pow_left₀ (pow_nonneg w.pos.le _) w.lo j,
    pow_le_pow_left₀ (Nat.cast_nonneg _) w.hi j⟩

theorem factor_log : 0 ≤ log (factor t) ∧ log (factor t) ≤ 2*t := by
  have h : 1 ≤ factor t := le_add_of_nonneg_right (exp_pos _).le
  have hh : 1 ≤ exp t := one_le_exp_iff.mpr w.pos.le
  refine ⟨log_nonneg h,(log_le_iff_le_exp (zero_lt_one.trans_le h)).mpr ?_⟩
  rw [two_mul,exp_add]
  unfold factor
  nlinarith [add_one_le_exp t,w.big]

theorem noise :
    log (factor t) ≤ ((k^25:ℕ):ℝ) * (1/t^120)^2 ∧
      ((k^10:ℕ):ℝ) * (3*(1/t^120)) ≤ 1/16 := by
  have ht := w.pos
  push_cast
  constructor
  · rw [div_pow,one_pow,← mul_div_assoc,mul_one,le_div_iff₀ (by positivity),← pow_mul]
    refine le_trans (mul_le_mul_of_nonneg_right w.factor_log.2 (by positivity)) ?_
    apply le_trans _ (w.kpow 25).1
    rw [mul_assoc,← pow_succ']
    exact w.gap (by norm_num) (by norm_num)
  · rw [← mul_div_assoc, mul_one,← mul_div_assoc,div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith only [(w.kpow 10).2, w.gap (by norm_num : (48:ℝ) ≤ 1000)
      (by norm_num : 11*10 < 120)]

theorem big_cap :
    factor t * exp (t^400) * exp (3*t) ≤ exp (t^500) := by
  have ht := w.pos
  have h : 0 < factor t := by unfold factor; positivity
  rw [← exp_log h,← exp_add,← exp_add,exp_le_exp]
  have h1 : t ≤ t^400 := le_self_pow₀ w.unit (by norm_num)
  linarith only [h1,w.factor_log.2,w.gap (by norm_num : (6:ℝ) ≤ 1000)
    (by norm_num : 400 < 500)]

theorem cap_product :
    exp (t^200) * ((((factor t)^2)^(k^10))^2)^(k^25) ≤ exp (t^400) := by
  have ht := w.pos
  have hp : 0 < factor t := by unfold factor; positivity
  rw [← exp_log hp,← exp_nat_mul,← exp_nat_mul,← exp_nat_mul,← exp_nat_mul,← exp_add,exp_le_exp]
  push_cast
  have he : (k:ℝ)^25 * (k:ℝ)^10 ≤ t^(11*35) := by
    rw [← pow_add]; exact (w.kpow 35).2
  have he' := mul_le_mul he w.factor_log.2 w.factor_log.1 (by positivity)
  have h1 := w.gap (by norm_num : (9:ℝ) ≤ 1000) (by norm_num : 386 < 400)
  have h2 : t^200 ≤ t^386 := pow_le_pow_right₀ w.unit (by norm_num)
  have e : t^(11*35) * (2*t) = 2 * t^386 := by rw [mul_left_comm, ← pow_succ]
  rw [e] at he'
  linarith only [h1,h2,he']

theorem real_k : 0 < k := by
  have h := w.kbig
  exact_mod_cast (show (0:ℝ) < k by linarith)

theorem size_log :
    log (((factor t)^2)^(k^10)) ≤ 4 * t^111 := by
  rw [log_pow,log_pow]
  push_cast
  have h := mul_le_mul (w.kpow 10).2 w.factor_log.2 w.factor_log.1 (pow_nonneg w.pos.le _)
  have e : t^(11*10) * (2*t) = 2 * t^111 := by rw [mul_left_comm, ← pow_succ]
  rw [e] at h
  linarith only [h]

end Window
end
end LocallyRamsey.Short

end

/- Adapted from LocallyRamsey.Short.Costs -/
section

namespace LocallyRamsey.Short
open Finset Real Power
open scoped Classical
noncomputable section

namespace Window
open Signal
variable {t : ℝ} {k N : ℕ} (w : Window t k)
include w

theorem high : 1000 * t^3 ≤ (k:ℝ) :=
  (w.gap le_rfl (by norm_num : 3 < 10)).trans w.lo

theorem kdiv : 1000 * t^2 ≤ (k:ℝ) * (1/t) := by
  rw [← mul_div_assoc,mul_one,le_div_iff₀ w.pos]
  linarith only [w.high]

theorem data :
    Costs k (((factor t)^2)^(k^10)) (exp (t^200)) (1/t) := by
  have ht := w.pos
  have hh : 1 ≤ t^2 := one_le_pow₀ w.unit
  have hq := w.kdiv
  have hr : t ≤ t^2 := le_self_pow₀ w.unit (by norm_num)
  refine ⟨by positivity, (div_le_one ht).mpr w.unit, by linarith, ?_, exp_pos _, ?_⟩
  · rw [le_div_iff₀ ht,mul_right_comm,← exp_log (show 0 < 2*t by positivity),← exp_add,
      exp_le_one_iff]
    linarith only [log_le_sub_one_of_pos (show 0 < 2*t by positivity),hr,hq,hh]
  · let L := (factor t ^ 2)^(k^10)
    have hp : 0 < L := by unfold L factor; positivity
    have hu : log L ≤ t^112 := w.size_log.trans
      (w.gap (by norm_num) (by norm_num : 111 < 112))
    have hs : log (2*L^2) ≤ t^113 := by
      rw [log_mul (by norm_num) (by positivity),log_pow]
      push_cast
      linarith only [log_two_lt_d9,hu,one_le_pow₀ w.unit (n := 112),
        w.gap (by norm_num : (3:ℝ) ≤ 1000) (by norm_num : 112 < 113)]
    have h1 := mul_le_mul w.hi hs (by
      have hL : 1 ≤ L := one_le_pow₀ (one_le_pow₀ (le_add_of_nonneg_right (exp_pos _).le))
      exact log_nonneg (by nlinarith)) (by positivity)
    rw [← pow_add] at h1
    change (k:ℝ) * log (2*L^2) ≤ t^124 at h1
    have h2 : (k:ℝ)^2 ≤ t^124 :=
      (w.kpow 2).2.trans (pow_le_pow_right₀ w.unit (by norm_num))
    have h3 : log L ≤ t^124 := hu.trans (pow_le_pow_right₀ w.unit (by norm_num))
    change (2 * L^2)^k * √(L / exp (t^200)) ≤ _
    rw [← exp_log (show 0 < (2 * L^2)^k * √(L / exp (t^200)) by positivity),
      exp_le_exp, log_mul (by positivity) (by positivity), log_pow,log_sqrt (by positivity),
      log_div hp.ne' (exp_pos _).ne', log_exp]
    linarith only [h1,h2,h3,w.gap (by norm_num : (5:ℝ) ≤ 1000) (by norm_num : 124 < 200)]

theorem total_price (hN : (N:ℝ) ≤ exp t) :
    (N:ℝ)^k * (price k (1/t) k * exp ((k*10*t) * log ((factor t)^2))) ≤ 1/4 := by
  have ht := w.pos
  have hp := w.kbig
  have hp' : (0:ℝ) ≤ k := by positivity
  have hs : log ((factor t)^2) ≤ 4*t := by
    rw [log_pow]
    push_cast
    linarith only [w.factor_log.2]
  have hx := mul_le_mul_of_nonneg_left hs (show (0:ℝ) ≤ k*10*t by positivity)
  have hy := mul_le_mul_of_nonneg_left w.kdiv hp'
  have hz := mul_le_mul_of_nonneg_left (le_self_pow₀ w.unit (show 2 ≠ (0:ℕ) by norm_num)) hp'
  have hh := mul_le_mul_of_nonneg_left (one_le_pow₀ w.unit (n := 2)) hp'
  apply (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg N) hN k)
    (by unfold price; positivity)).trans
  rw [price,← exp_nat_mul,← exp_add,← exp_add, le_div_iff₀ (by norm_num),
    ← exp_log (show (0:ℝ) < 4 by norm_num), ← exp_add, exp_le_one_iff]
  rw [exp_log (by norm_num : (0:ℝ) < 4)]
  linarith only [hx,hy,hz,hh,hp,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4)]

theorem distinct (hN : (N:ℝ) ≤ exp t) {x : ℝ} (hx : t^1000 ≤ 4*x) :
    (N:ℝ)^2 * ((((factor t)^2)^(k^10))^2 *
      (((((factor t)^2)^(k^10))^2)^(k^25) * exp (3*t) * exp (-x/2))) ≤ 1/4 := by
  have ht := w.pos
  let L := ((factor t)^2)^(k^10)
  have hL : 0 < L := by unfold L factor; positivity
  have hc : (L^2)^(k^25) ≤ exp (t^400) :=
    (le_mul_of_one_le_left (by positivity) (one_le_exp_iff.mpr (by positivity))).trans w.cap_product
  have hp : L ≤ exp (4*t^111) := (log_le_iff_le_exp hL).mp w.size_log
  apply (mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg N) hN 2)
    (mul_le_mul (pow_le_pow_left₀ hL.le hp 2)
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc (exp_pos _).le)
        (exp_pos (-x/2)).le) (by positivity) (by positivity)) (by positivity) (by positivity)).trans
  rw [← exp_nat_mul, ← exp_nat_mul, ← exp_add, ← exp_add, ← exp_add, ← exp_add,
    le_div_iff₀ (by norm_num),← exp_log (by norm_num : (0:ℝ)<4),← exp_add,exp_le_one_iff]
  rw [exp_log (by norm_num : (0:ℝ) < 4)]
  push_cast
  have h1 : t ≤ t^400 := le_self_pow₀ w.unit (by norm_num)
  have h2 : t^111 ≤ t^400 := pow_le_pow_right₀ w.unit (by norm_num)
  linarith only [h1,h2,hx,w.big,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4),
    w.gap (by norm_num : (200:ℝ) ≤ 1000) (by norm_num : 400 < 1000)]

end Window
end
end LocallyRamsey.Short

end

/- Adapted from LocallyRamsey.Short.Slots -/
section

namespace LocallyRamsey.Short
open Finset Real Power
open scoped Classical
noncomputable section

namespace Window
open Signal
variable {t : ℝ} {k N : ℕ} (w : Window t k)

private theorem exp_small {y : ℝ} (hy : y ≤ -3) : exp y ≤ 1/4 := by
  apply (exp_le_exp.mpr hy).trans
  rw [exp_neg,← one_div]
  exact one_div_le_one_div_of_le (by norm_num) (by linarith [add_one_le_exp 3])

include w

theorem union_cost (hN : (N:ℝ) ≤ exp t) :
    (N:ℝ)^k * (N^2 * exp (-((k:ℝ)^2)/2) + exp (81*k - k*10*t)) < 1 := by
  have ht := w.pos
  have hk := w.kbig
  have hk' : (0:ℝ) ≤ k := by positivity
  have h1 : (N:ℝ)^k * ((N:ℝ)^2 * exp (-((k:ℝ)^2)/2)) ≤ 1/4 := by
    rw [← mul_assoc, ← pow_add]
    apply (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg N) hN _)
      (exp_pos _).le).trans
    rw [← exp_nat_mul, ← exp_add]
    apply exp_small
    push_cast
    have h : 1000 * t ≤ k := by
      linarith only [w.high,le_self_pow₀ w.unit (show (3:ℕ) ≠ 0 by norm_num)]
    linarith only [mul_le_mul_of_nonneg_left h hk',mul_le_mul_of_nonneg_right hk ht.le,w.big]
  have h2 : (N:ℝ)^k * exp (81*k - k*10*t) ≤ 1/4 := by
    apply (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg N) hN _)
      (exp_pos _).le).trans
    rw [← exp_nat_mul, ← exp_add]
    apply exp_small
    linarith only [mul_le_mul_of_nonneg_left w.big hk',hk]
  rw [mul_add]
  linarith only [h1,h2]

theorem slots (hN : (N:ℝ) ≤ exp t) :
    ∃ S : Fin N → Finset (Fin (k^10)), ∀ A : Finset (Fin N), A.card = k →
      coversPairs A S ∧ (∑ j, (toll A S j : ℝ)) < k*10*t := by
  let x := (k:ℝ)
  have hx : 1000 ≤ x := w.kbig
  have hp : 0 < x := by linarith
  have h1 : 1 ≤ x := by linarith
  have h3 : 3 ≤ x^3 := by linarith [le_self_pow₀ h1 (show (3:ℕ) ≠ 0 by norm_num)]
  apply design (p := 1/x^4) (c := x^3) (by positivity)
    ((div_le_one (by positivity)).mpr (one_le_pow₀ h1)) _ h3
  · change x * (1/x^4 * x^3) ≤ 1
    exact le_of_eq (by field_simp)
  · push_cast
    have hδ : x^10 * -((1/x^4)^2/2) = -(x^2)/2 := by field_simp
    have hβ : x^10 * (81 / (x^3)^3) = 81*x := by field_simp
    rw [hδ,hβ]
    exact w.union_cost hN
  · change x * (1/x^4) ≤ 1/2
    rw [← mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith only [mul_le_mul_of_nonneg_left h3 hp.le,hp]

end Window
end
end LocallyRamsey.Short

end

/- Adapted from LocallyRamsey.Short.LemmaTwo -/
section

namespace LocallyRamsey.Short
open Finset Real Power
open scoped Classical
noncomputable section

open Filter

namespace Window
variable {t η : ℝ} {k n m r : ℕ} (w : Window t k)
include w

theorem threshold_factor (hη : 1/t ≤ η) :
    factor t ≤ η/4 * exp (3*t) := by
  have ht := w.pos
  have h0 : 1 ≤ exp t := one_le_exp_iff.mpr ht.le
  have h1 : 8*t ≤ exp (2*t) := by
    rw [two_mul,exp_add]
    have hu := mul_le_mul_of_nonneg_right w.big ht.le
    linarith only [hu,ht,pow_le_pow_left₀ (by positivity) (add_one_le_exp t) 2]
  have h2 : 2 ≤ η/4 * exp (2*t) := by
    have hh := (div_le_iff₀ ht).mp hη
    linarith only [mul_le_mul_of_nonneg_left h1 ((by positivity : 0 ≤ 1/t).trans hη),hh]
  rw [show 3*t = 2*t+t by ring,exp_add,← mul_assoc]
  unfold factor
  linarith only [h0,mul_le_mul_of_nonneg_right h2 (exp_pos t).le]

theorem distribution {G : SimpleGraph (Fin n)} (hG : LocalIndep G m r)
    (hm : 0 < m) (hN : ((2*m:ℕ):ℝ) ≤ exp t) (hk : k ≤ r)
    (hn : t^1000 ≤ 4*log (n:ℝ)) (hη : 1/t ≤ η) (hη' : η ≤ 1)
    (hgap : 8*(1/t) ≤ (η/8)^2) :
    Rules G (exp (t^500)) η t (cap n) := by
  intro P hP
  by_contra hf
  have ht := w.pos
  have hp : 0 < η := lt_of_lt_of_le (by positivity) hη
  have hfac : 2 ≤ factor t := by unfold factor; linarith [add_one_le_exp t]
  have hfac' : 0 < factor t := by linarith
  have hL : 2 ≤ factor t * exp (t^400) :=
    hfac.trans (le_mul_of_one_le_right hfac'.le (one_le_exp_iff.mpr (by positivity)))
  obtain ⟨Z,inst,s,R,hR,hstable,hden⟩ := prepare_failure
    (D := k^10) (J := k^25) (A := exp (3*t)) (L := exp (t^400))
    (M := exp (t^200)) (T := factor t) (ε := 1/t^120)
    (one_le_exp_iff.mpr (by positivity)) hp hη' (one_le_exp_iff.mpr (by positivity))
    rfl hL w.big_cap (w.threshold_factor hη) (by positivity)
    w.noise.1 w.noise.2 (exp_pos _).le w.cap_product hf
  obtain ⟨S,hS⟩ := w.slots hN
  have : NeZero (k^10) := ⟨(pow_pos w.real_k _).ne'⟩
  let C := (((factor t)^2)^(k^10))^2
  have hC : 0 < C := by unfold C; positivity
  have hd : 0 < C^(k^25) * exp (3*t) * cap n := by unfold cap; positivity
  have he (x : Fin n) : R.prob x ≤ C^(k^25) * exp (3*t) * cap n :=
    (hR x).trans (mul_le_mul_of_nonneg_left (hP x) (by positivity))
  exact Short.contradiction w.data hden hstable (by positivity) hgap hG hk le_rfl
    (by omega) hS (w.total_price hN) hd he (w.distinct hN hn)

end Window

namespace Large
variable {u : ℝ} (H : Large u)
include H

theorem cutoff_big : 1000 ≤ cutoff u := by
  unfold cutoff
  linarith only [add_one_le_exp (u/1000),H.size]

theorem window : Window (cutoff u) ⌈cutoff u ^ 10⌉₊ := by
  have ht : 0 < cutoff u := exp_pos _
  have ht' : 1 ≤ cutoff u := by linarith [H.cutoff_big]
  refine ⟨H.cutoff_big,Nat.le_ceil _,?_⟩
  have he := Nat.ceil_lt_add_one (show 0 ≤ cutoff u ^ 10 by positivity)
  have hh := mul_le_mul_of_nonneg_left H.cutoff_big (pow_nonneg ht.le 10)
  rw [pow_succ (cutoff u) 10]
  linarith only [he,hh,one_le_pow₀ ht' (n:=10)]

theorem count_positions : ((2*testSize u:ℕ):ℝ) ≤ exp (cutoff u) := by
  have hu := H.pos
  have hs : 4 * u^3 ≤ cutoff u := by
    unfold cutoff
    rw [← log_le_iff_le_exp (by positivity : 0 < 4*u^3),log_mul (by norm_num) (by positivity),
      log_pow]
    push_cast
    linarith only [H.gap,H.size, log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4)]
  have he : 1 ≤ exp (u^3) := one_le_exp_iff.mpr (by positivity)
  have ht : 4 * exp (u^3) ≤ exp (cutoff u) := by
    rw [← exp_log (by norm_num : (0:ℝ)<4),← exp_add,exp_le_exp]
    have hc : 4 ≤ u^3 := by
      have h0 : 1 ≤ u := by linarith [H.size]
      linarith only [le_self_pow₀ h0 (by norm_num : (3:ℕ) ≠ 0),H.size]
    linarith only [hs,hc,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4)]
  unfold testSize
  push_cast
  linarith only [he,ht,Nat.ceil_lt_add_one (exp_pos (u^3)).le]

theorem rate_bounds : 1 / cutoff u ≤ rate u ∧ rate u ≤ 1 ∧
    8*(1/cutoff u) ≤ (rate u/8)^2 := by
  unfold rate cutoff
  rw [one_div,← exp_neg]
  have h : 512 * exp (-(u/1000)) ≤ exp (-u/10000)^2 := by
    rw [← exp_log (by norm_num : (0:ℝ)<512),← exp_add,← exp_nat_mul,exp_le_exp]
    push_cast
    linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<512),H.size]
  exact ⟨exp_le_exp.mpr (by linarith [H.pos]),exp_le_one_iff.mpr (by linarith [H.pos]),
    by linarith only [h]⟩

end Large

/-- The position count permits the larger independent-set test directly. -/
theorem blue_rules {n k : ℕ} {u : ℝ} (H : Large u)
    (hn : exp u ≤ 4 * log (n : ℝ)) (hk : exp (u/100) ≤ k)
    {G : SimpleGraph (Fin n)} (hG : Forces Gᶜ (blueSize u) k) :
    Rules G (change u) (rate u) (cutoff u) (cap n) := by
  have h1 : cutoff u ^ 1000 = exp u := by
    unfold cutoff
    rw [← exp_nat_mul]
    push_cast
    congr 1
    ring

  have h2 : exp (cutoff u ^ 500) = change u := by
    unfold cutoff change
    rw [← exp_nat_mul]
    push_cast
    congr 2
    ring
  have h3 : ⌈cutoff u ^ 10⌉₊ ≤ k := by
    apply Nat.ceil_le.mpr
    unfold cutoff
    rw [← exp_nat_mul]
    push_cast
    exact (exp_le_exp.mpr (by linarith : (10 : ℝ) * (u / 1000) ≤ u / 100)).trans hk
  have h4 : cutoff u ^ 1000 ≤ 4 * log (n:ℝ) := h1.le.trans hn

  have h5 : 0 < blueSize u := by
    apply Nat.floor_pos.mpr
    have hbig : 1000 ≤ cutoff u := H.cutoff_big
    linarith [add_one_le_exp (cutoff u)]
  have hb : ((2 * blueSize u : ℕ) : ℝ) ≤ exp (cutoff u) := by
    unfold blueSize
    push_cast
    linarith [Nat.floor_le (show 0 ≤ exp (cutoff u) / 2 by positivity)]
  have hh := H.window.distribution hG h5 hb h3 h4
    H.rate_bounds.1 H.rate_bounds.2.1 H.rate_bounds.2.2
  rw [← h2]
  exact hh

end
end LocallyRamsey.Short

end

/- Asymmetric consequence of the two separate size conditions. -/
namespace LocallyRamsey.Short

open Real Filter
noncomputable section

theorem Large.red_eq {u : ℝ} (H : Large u) :
    (redSize u : ℝ) = (2 : ℝ) ^ height u / 2 := by
  have hh : 1 ≤ height u := by
    have h1 : (1 : ℝ) ≤ height u := by linarith only [H.height_pos]
    exact_mod_cast h1
  unfold redSize
  push_cast
  rw [eq_div_iff (by norm_num : (2 : ℝ) ≠ 0), ← pow_succ, Nat.sub_add_cancel hh]

theorem Large.red_le_blue {u : ℝ} (H : Large u) : redSize u ≤ blueSize u := by
  apply Nat.le_floor
  have hb := H.count_positions
  push_cast at hb
  rw [H.red_eq]
  linarith only [H.test_le, hb]

/-- The tree and the distribution lemma have separate size requirements.
A smaller cutoff for the number of branchings lets each colour use order
as low as exp(u/100). The scale u can be chosen independently of n. -/
theorem obstruction_at {n r s : ℕ} {u : ℝ} (H : Large u)
    (hn : exp u ≤ 4 * log (n : ℝ)) (hr : exp (u/100) ≤ r) (hs : exp (u/100) ≤ s)
    (G : SimpleGraph (Fin n)) :
    ¬ (Forces G (redSize u) r ∧ Forces Gᶜ (blueSize u) s) := by
  rintro ⟨hred, hblue⟩
  have hn' : 0 < (n : ℝ) := by
    by_contra! h
    rw [le_antisymm h (by positivity), log_zero] at hn
    linarith [exp_pos u]
  let P : FiniteLaw (Fin n) := ⟨fun _ => 1 / (n : ℝ), fun _ => by positivity, by
    simp [hn'.ne']⟩
  have hcap := H.cap_control hn hn'
  have hv : 1 ≤ u^2 := one_le_pow₀ (by linarith [H.size])
  exact no_local (P := P) hred (one_le_exp_iff.mpr (exp_pos _).le) (exp_pos _).le
    (exp_le_one_iff.mpr (by linarith [H.pos])) (exp_pos _).le (exp_pos _).le
    (blue_rules H hn hs hblue) (fun _ => hcap.1) hcap.2 H.red_eq.le hv
    (H.pattern_bound.trans hr) H.rare

/-- For r = ⌈log n⌉, u = log r and h = ⌊u² / (10⁸ log u)⌋, the
clique test has size 2^(h-1). The independent-set test may have size
⌊exp(exp(u/1000))/2⌋. Even orders ⌈exp(u/100)⌉ cannot both be forced. -/
theorem small_orders :
    ∀ᶠ n : ℕ in atTop, ∀ G : SimpleGraph (Fin n),
      ¬ (Forces G (redSize (orderLog n)) ⌈exp (orderLog n / 100)⌉₊ ∧
        Forces Gᶜ (blueSize (orderLog n)) ⌈exp (orderLog n / 100)⌉₊) := by
  have hg : Tendsto (fun n : ℕ => log (n : ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hg.eventually_ge_atTop 1, order_grows.eventually large_eventually]
    with n hn H
  have eu : exp (orderLog n) = target n :=
    exp_log (zero_lt_one.trans_le (hn.trans (order_bounds hn).1))
  exact obstruction_at H (eu.le.trans (order_bounds hn).2) (Nat.le_ceil _) (Nat.le_ceil _)

/-- Specialization to the order in the catalogue. -/
theorem asymmetric_obstruction :
    ∀ᶠ n : ℕ in atTop, ∀ G : SimpleGraph (Fin n),
      ¬ (Forces G (redSize (orderLog n)) (target n) ∧
        Forces Gᶜ (blueSize (orderLog n)) (target n)) := by
  have hg : Tendsto (fun n : ℕ => log (n : ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hg.eventually_ge_atTop 1, order_grows.eventually large_eventually]
    with n hn H
  have eu : exp (orderLog n) = target n :=
    exp_log (zero_lt_one.trans_le (hn.trans (order_bounds hn).1))
  have hr : exp (orderLog n / 100) ≤ target n :=
    (exp_le_exp.mpr (by linarith [H.pos] : orderLog n / 100 ≤ orderLog n)).trans eu.le
  exact obstruction_at H (eu.le.trans (order_bounds hn).2) hr hr

/-- Even the smaller test size eventually dominates every fixed power. -/
theorem polylog_le_red (p : ℕ) :
    ∀ᶠ n : ℕ in atTop, ⌊(log (n : ℝ)) ^ p⌋₊ ≤ redSize (orderLog n) := by
  let D : ℝ := 4 * 10^8 * ((p : ℝ) + 1)
  have hd : 0 < D := by unfold D; positivity
  have hs := isLittleO_log_id_atTop.bound (show 0 < 1 / D by positivity)
  filter_upwards [order_grows.eventually large_eventually, order_grows.eventually hs]
    with n H hsmall
  set u := orderLog n
  have hu : 0 < u := H.pos
  have hl : 0 < log u := H.logpos
  change ‖log u‖ ≤ 1 / D * ‖u‖ at hsmall
  rw [norm_of_nonneg hl.le, norm_of_nonneg hu.le, div_mul_eq_mul_div, one_mul,
      le_div_iff₀ hd] at hsmall
  have hdiv : 4 * ((p : ℝ) + 1) * u ≤ u^2 / (10^8 * log u) := by
    rw [le_div_iff₀ (by positivity)]
    calc
      _ = log u * D * u := by unfold D; ring
      _ ≤ u^2 := by simpa [sq] using mul_le_mul_of_nonneg_right hsmall hu.le
  have hs' : (p : ℝ) * u + log 2 ≤ (height u : ℝ) * log 2 := by
    have hlo := mul_le_mul_of_nonneg_left
      (show (1:ℝ)/2 ≤ log 2 by linarith [log_two_gt_d9]) (Nat.cast_nonneg (height u))
    linarith only [hlo, H.size, hdiv, Large.height_lower (u := u), log_two_lt_d9,
      mul_nonneg (Nat.cast_nonneg p) hu.le]
  have hx : log (n : ℝ) ≤ exp u := by
    have ht : 0 < (target n : ℝ) := by
      by_contra! h
      have he := le_antisymm h (Nat.cast_nonneg _)
      unfold u orderLog at hu
      rw [he, log_zero] at hu
      exact lt_irrefl _ hu
    unfold u orderLog
    rw [exp_log ht]
    exact Nat.le_ceil _
  have hfinal : (log (n : ℝ)) ^ p ≤ (redSize u : ℝ) := by
    apply le_trans (pow_le_pow_left₀ (log_natCast_nonneg _) hx p)
    rw [H.red_eq, le_div_iff₀ (by norm_num : (0:ℝ) < 2), ← exp_nat_mul]
    calc
      _ = exp ((p : ℝ) * u + log 2) := by rw [exp_add, exp_log (by norm_num : (0:ℝ) < 2)]
      _ ≤ exp ((height u : ℝ) * log 2) := exp_le_exp.mpr hs'
      _ = (2 : ℝ)^height u := by rw [exp_nat_mul, exp_log (by norm_num : (0:ℝ) < 2)]
  exact_mod_cast (Nat.floor_le (pow_nonneg (log_natCast_nonneg n) p)).trans hfinal

theorem power_obstruction (p : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ G : SimpleGraph (Fin n),
      ¬ (Forces G ⌊log (n : ℝ) ^ p⌋₊ (target n) ∧
        Forces Gᶜ ⌊log (n : ℝ) ^ p⌋₊ (target n)) := by
  filter_upwards [asymmetric_obstruction, polylog_le_red p,
    order_grows.eventually large_eventually] with n h hl H
  rintro G ⟨h₁, h₂⟩
  exact h G ⟨h₁.mono hl, h₂.mono (hl.trans H.red_le_blue)⟩

end
end LocallyRamsey.Short

/- Transfer the exact finite formulation to the catalogue predicates. -/
namespace LocallyRamsey

theorem exact_witness {V : Type} {G : SimpleGraph V} {S : Finset V} {r : ℕ}
    (h : ∃ K ⊆ S, r ≤ K.card ∧ G.IsClique (K : Set V)) :
    ∃ K ⊆ S, G.IsNClique r K := by
  obtain ⟨K, hK, hk, hc⟩ := h
  obtain ⟨L, hL, hl⟩ := Finset.exists_subset_card_eq hk
  exact ⟨L, hL.trans hK, hc.subset (Finset.coe_subset.mpr hL), hl⟩

theorem from_catalogue {n m r : ℕ} {G : SimpleGraph (Fin n)}
    (h : Erdos805.IsLocallyRamsey G m r) :
    Forces G m r ∧ Forces Gᶜ m r := by
  constructor
  · intro S hS
    exact exact_witness (h S hS).1
  · intro S hS
    obtain ⟨K, hK, hk, hi⟩ := (h S hS).2
    exact exact_witness ⟨K, hK, hk, G.isClique_compl.mpr hi⟩

theorem eventually_no_graph (p : ℕ) :
    ∀ᶠ n : ℕ in Filter.atTop, ¬ ∃ G : SimpleGraph (Fin n),
      Erdos805.IsLocallyRamsey G ⌊Real.log (n : ℝ) ^ p⌋₊ ⌈Real.log (n : ℝ)⌉₊ := by
  filter_upwards [Short.power_obstruction p] with n hn
  rintro ⟨G, hG⟩
  exact hn G (from_catalogue hG)

end LocallyRamsey

theorem OMA.disproof : ¬ (type_of% @Erdos805.erdos_805.parts.ii) := by
  intro h
  have he : ∀ᶠ n : ℕ in Filter.atTop, ∃ G : SimpleGraph (Fin n),
      Erdos805.IsLocallyRamsey G ⌊Real.log (n : ℝ) ^ 3⌋₊ ⌈Real.log (n : ℝ)⌉₊ := h
  obtain ⟨n, h₁, h₂⟩ := (he.and (LocallyRamsey.eventually_no_graph 3)).exists
  exact h₂ h₁
