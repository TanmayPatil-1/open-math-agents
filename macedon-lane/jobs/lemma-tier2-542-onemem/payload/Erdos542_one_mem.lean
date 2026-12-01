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
# Erdős Problem 542 — the `1 ∈ A` case, standalone (LEMMA-TIER2)

Standalone extraction of the three 0-sorry auxiliaries of
`contribution-lane/work-p2-erdos542/Erdos542_chen_draft.lean`
(P2-FORM-542) that discharge the degenerate case `1 ∈ A` of Chen's
bound:

* `one_lt_chen_bound` — the Chen bound constant exceeds `1`
  (draft line 60).
* `eq_singleton_one_of_one_mem` — if `1 ∈ A` for an lcm-free `A`,
  then `A = {1}` (draft line 66).
* `chen_of_one_mem` — the `1 ∈ A` case of the target bound
  (draft line 84).

Statements and proofs are verbatim from the chen draft; the definition
`IsLcmFree` is reproduced verbatim from the same draft (which took it
byte-identically from `FormalConjectures/ErdosProblems/542.lean`).
The draft's remaining declarations (`sum_floor_div_le`,
`sum_recip_harmonic_le` — already filed standalone as
P3-LEMMA-542COVER — and the sorried `chen_core`) are NOT included.

Named consumer: the Erdos542 chen draft itself — its target theorem
`erdos_542.variants.chen` is assembled by the case split
`1 ∈ A → chen_of_one_mem`, `1 ∉ A → chen_core`; any future
reciprocal-bound proof over lcm-free sets needs this case split first
(chen draft CHECKPOINT.md §4, component (3)).

Environment: identical to the sibling 542 drafts — FC header/module
conventions (`module`, `public import FormalConjecturesUtil`), Lean
4.33.1 vendored FC snapshot. Mathlib duplicate screen (2026-11-29):
`IsLcmFree` is an FC-local definition, so no Mathlib statement of
these lemmas can exist; the ingredients (`Nat.lcm_one_left`,
`Finset.sum_singleton`) are Mathlib API, as expected.

DRAFT — agent-produced (Bucephalus fleet, Muse; AI disclosure).
Status: 0 sorries, filed for queue verification only; nothing
submitted. No discovery credit: formalization of Chen 1996 [Ch96].
-/

@[expose] public section

open Filter Real

namespace Erdos542

/-- A set `A ⊆ {1, …, n}` such that `lcm(a, b) > n` for all distinct `a, b ∈ A`. -/
def IsLcmFree (n : ℕ) (A : Finset ℕ) : Prop :=
  A ⊆ Finset.Icc 1 n ∧ (A : Set ℕ).Pairwise fun a b ↦ n < Nat.lcm a b

/-- Auxiliary (not part of the FC file): the Chen bound constant exceeds `1`.
Elementary arithmetic: `1/3 + 1/4 + 1/5 + 1/7 + 1/11 = 4699/4620`. -/
theorem one_lt_chen_bound :
    (1 : ℝ) < 1 / 3 + 1 / 4 + 1 / 5 + 1 / 7 + 1 / 11 := by norm_num

/-- Auxiliary (not part of the FC file): if `1 ∈ A` for an lcm-free `A`, then
`A = {1}` — any other element `b ∈ A` would give `lcm 1 b = b ≤ n`,
contradicting the lcm-free condition. -/
theorem eq_singleton_one_of_one_mem {n : ℕ} {A : Finset ℕ}
    (hA : IsLcmFree n A) (h1 : 1 ∈ A) : A = {1} := by
  ext b
  simp only [Finset.mem_singleton]
  constructor
  · intro hb
    by_contra hb1
    have hle : b ≤ n := (Finset.mem_Icc.mp (hA.1 hb)).2
    have hpair := hA.2 (Finset.mem_coe.mpr h1) (Finset.mem_coe.mpr hb)
      (fun h => hb1 h.symm)
    simp only [Nat.lcm_one_left] at hpair
    exact absurd hle (not_le_of_gt hpair)
  · intro hb
    rw [hb]
    exact h1

/-- Auxiliary (not part of the FC file): the case `1 ∈ A` of Chen's bound.
Then `A = {1}`, the reciprocal sum is `1`, and `1` is below the bound. -/
theorem chen_of_one_mem (n : ℕ) (A : Finset ℕ) (hA : IsLcmFree n A) (h1 : 1 ∈ A) :
    ∑ a ∈ A, (1 : ℝ) / a < 1 / 3 + 1 / 4 + 1 / 5 + 1 / 7 + 1 / 11 := by
  rw [eq_singleton_one_of_one_mem hA h1]
  simp only [Finset.sum_singleton, Nat.cast_one, div_one]
  exact one_lt_chen_bound

end Erdos542
