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

public import FormalConjectures.ErdosProblems.«840»

/-!
# Erdős Problem 840 — draft for `erdos_840.variants.erdos_freud_upper` (P2R5-60)

*References:*
- [erdosproblems.com/840](https://www.erdosproblems.com/840)
- [ErFr91] Erdős, P. and Freud, R., *On sums of a Sidon-sequence*.
  J. Number Theory 38 (1991), 196-205.
- [Er81h] Erdős, P., *Some problems and results on additive and
  multiplicative number theory*. Lecture Notes in Math. 899 (1981), 171-182.

DRAFT — agent-produced formalization of a published result; no discovery
credit is claimed. The statement of `erdos_840.variants.erdos_freud_upper`
is NOT re-declared here: it is pinned by `type_of%
@Erdos840.erdos_840.variants.erdos_freud_upper` against the imported FC
declaration itself (`FormalConjectures/ErdosProblems/840.lean`, vendored
FC snapshot pin 9097e2f90e66d2f6244209cb1c07f7120d17ec53, file md5
23a4e0737fee03e233e5f98bc3e6a22f, sha256
dc5e2ed339cd5f28ce59635c1a6986a15fd8ed9b4664900e83c70f2fc4a527ad, 145
lines; the `erdos_freud_upper` segment is FC lines 84–133 — docstring
84–90, attribute 91, statement 92, proof 93–133). The proof
body below is ported verbatim from FC lines 93–133 (script-spliced,
diff-verified byte-identical; proof-body sha256
612b34a39eaf8df23dee9052dd6defab3dc9e83110ff3334cba17e7e90544a4b).

Proof route (as recorded in the FC file): suppose `c > 2` for a
quasi-Sidon constant `c`, witnessed by sets `A N ⊆ {1, …, N}` with
`|A N| ~ c√N` and `|A N + A N| ~ (|A N| choose 2)`. Since `c√N → ∞`,
`|A N| - 1 ~ c√N`, so `(|A N| choose 2) = |A N|(|A N|-1)/2 ~
(c√N)²/2` and hence `|A N + A N| / N → c²/2`. But `A N + A N ⊆
[2, 2N]`, so `|A N + A N| / N ≤ 2` eventually, and `le_of_tendsto`
gives `c²/2 ≤ 2`, contradicting `c > 2` (`nlinarith`). The only
in-file dependency is the definition `IsQuasiSidonConstant` (FC lines
44–48), used from the imported FC module exactly as the FC proof does;
it is not re-proved here. DISC-SCAN5 closure: 1 node, depth 0, CLEAN.
All needed helpers are proved in-file and sorry-free
(comment-stripped check).

Native-code audit (P2R4-02 discipline, recorded explicitly): the whole
FC file contains ZERO `native` tokens (comment-stripped check) — no
`native_decide`, no `decide +native` — in the target segment, in the
helper segment, or anywhere else. NO AUDIT-FLAG applies to this item:
`#print axioms OMA.solution` is expected to list only `propext` /
`Classical.choice` / `Quot.sound`, with no `Lean.ofReduceBool` and no
`sorryAx`. (If `Lean.ofReduceBool` nevertheless appears, the verdict
is AUDIT-FLAG, not clean PASS — see the wrapper / queue request.)

Sibling-`sorry` note (read before judging the module build): the FC
file contains exactly four `sorry` tokens (comment-stripped), at FC
lines 57, 70, 82 and 143 — respectively the definition
`erdos_840.answer` (`:= sorry`), the SIBLING main declaration
`erdos_840` (`@[category research open]`, proof `by sorry`), the
SIBLING declaration `erdos_840.variants.erdos_freud_lower` (proof
`by sorry`), and the SIBLING declaration `erdos_840.variants.pikhurko`
(proof `by sorry`). None of them is a helper of `erdos_freud_upper`
and this proof does not depend on any of them, so they contribute no
`sorryAx` to `OMA.solution`. The queue wrapper's plain module build
(NOT `--wfail`) is therefore expected to exit 0 while emitting
"declaration uses 'sorry'" warnings for those siblings only; those
warnings are expected and are not part of this draft. The axiom-audit
line is the decisive check.

Compile note: this draft imports the FC module, so the queue wrapper
first builds that module (`lake build
'FormalConjectures.ErdosProblems.«840»'`, plain build — not `--wfail`,
per the sibling-`sorry` note above). No `840.olean` exists yet in the
vendored tree, so the module build is required, not optional.

AI disclosure: this draft was produced by an AI agent (Bucephalus fleet, Muse)
under the program's standing rules. The proof is a port of the complete proof
already present in the FC file, not a new mathematical result.
-/

@[expose] public section

open Filter Asymptotics Erdos840

open scoped Finset Pointwise

/--
Erdős and Freud [ErFr91] proved
$$\left(\frac{2}{\sqrt{3}}+o(1)\right)N^{1/2} \leq f(N) \leq \left(2+o(1)\right)N^{1/2}.$$
(Although both bounds were already given by Erdős in [Er81h].)

This is the upper bound.
-/
theorem OMA.solution : type_of% @Erdos840.erdos_840.variants.erdos_freud_upper := by
  by_contra! hlt
  have hc0 : 0 < c := by linarith
  obtain ⟨A, hAsub, hk, hs⟩ := hc
  -- $cN^{1/2} \to \infty$, so the constant $1$ is negligible: $|A_N| - 1 \sim cN^{1/2}$.
  have hsqrt : Tendsto (fun N : ℕ ↦ c * Real.sqrt N) atTop atTop :=
    Tendsto.const_mul_atTop hc0 (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have hk1 := hk.sub_isLittleO (w := fun _ ↦ (1 : ℝ))
    (isLittleO_const_left.2 (Or.inr (tendsto_norm_atTop_atTop.comp hsqrt)))
  -- $\binom{|A_N|}{2} = |A_N|(|A_N|-1)/2 \sim (cN^{1/2})^2/2$.
  have hC := ((hk.mul hk1).div (IsEquivalent.refl (u := fun _ : ℕ ↦ (2 : ℝ)))).congr_left
    (w := fun N ↦ ((#(A N)).choose 2 : ℝ))
    (Eventually.of_forall fun N ↦ by simp only [Pi.mul_apply, Pi.sub_apply, Pi.div_apply,
      Nat.cast_choose_two])
  -- Hence $|A_N + A_N|/N \to c^2/2$.
  have hlim : Tendsto (fun N : ℕ ↦ (#(A N + A N) : ℝ) / N) atTop (nhds (c ^ 2 / 2)) := by
    refine (((hs.trans hC).div (IsEquivalent.refl (u := fun N : ℕ ↦ (N : ℝ)))).congr_right
      (w := fun _ ↦ c ^ 2 / 2) ?_).tendsto_const
    filter_upwards [eventually_gt_atTop 0] with N hN
    have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
    have hsq : Real.sqrt N * Real.sqrt N = N := Real.mul_self_sqrt (Nat.cast_nonneg N)
    simp only [Pi.mul_apply, Pi.div_apply]
    rw [show c * Real.sqrt N * (c * Real.sqrt N) = c ^ 2 * (Real.sqrt N * Real.sqrt N) by ring,
      hsq]
    field_simp
  -- But $A_N + A_N \subseteq [2, 2N]$, so $|A_N + A_N|/N \leq 2$.
  have hbound : ∀ᶠ N : ℕ in atTop, (#(A N + A N) : ℝ) / N ≤ 2 := by
    filter_upwards [eventually_gt_atTop 0] with N hN
    have hsub : A N + A N ⊆ Finset.Icc 2 (2 * N) := by
      intro x hx
      obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.1 hx
      have ha' := Finset.mem_Icc.1 (hAsub N ha)
      have hb' := Finset.mem_Icc.1 (hAsub N hb)
      exact Finset.mem_Icc.2 ⟨by omega, by omega⟩
    have hcard : #(A N + A N) ≤ 2 * N := by
      have := Finset.card_le_card hsub
      rw [Nat.card_Icc] at this
      omega
    rw [div_le_iff₀ (by exact_mod_cast hN)]
    exact_mod_cast hcard
  have := le_of_tendsto hlim hbound
  nlinarith
