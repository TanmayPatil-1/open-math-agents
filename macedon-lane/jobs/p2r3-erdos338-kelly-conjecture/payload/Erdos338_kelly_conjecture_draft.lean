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

public import FormalConjectures.ErdosProblems.«338»

/-!
# Erdős Problem 338 — draft for `erdos_338.variants.kelly_conjecture` (P2R3-11)

*References:*
- [erdosproblems.com/338](https://www.erdosproblems.com/338)
- [Ke57] Kelly, John B., *Restricted bases*. Amer. J. Math. (1957), 258-264.
- [He05] Hennecart, François, *On the restricted order of asymptotic bases
  of order two*. Ramanujan J. (2005), 123–130.
- [Pa33] Pall, Gordon, *On Sums of Squares*. Amer. Math. Monthly (1933),
  10-18. (Cited in the FC file for the squares result: the set of squares
  has order 4 and restricted order 5 by Lagrange's four-square theorem.)

DRAFT — agent-produced verified port; NO discovery credit is claimed. The
statement of `erdos_338.variants.kelly_conjecture` is NOT re-declared here:
it is pinned by `type_of% @Erdos338.erdos_338.variants.kelly_conjecture`
against the imported FC declaration itself
(`FormalConjectures/ErdosProblems/338.lean`, vendored FC snapshot pin
9097e2f90e66d2f6244209cb1c07f7120d17ec53, file md5
94d88128123bc44e80a65b9cb2fec54c, 359 lines; the `kelly_conjecture`
segment is FC lines 310–319 — docstring 310–315, attribute 316,
statement 317–318, proof 319). The OMA-clone snapshot of the same file
(`event-nov28/repo/data/fc_files.json.gz`, 345 lines, md5
6e24184366fe81fe8dfa1066e698e9c6) is byte-identical to the vendored file
minus its 15-line Apache license header (segment sha256
8a4e86f28140b81ab93c3011246b2d6ae2fb30412ed7dee7939578cb3919bff9).

Proof route (as recorded in the FC file): Kelly [Ke57] conjectured that any
basis of order 2 has restricted order at most 3; Hennecart [He05] disproved
it with a basis of order 2 and restricted order 4. The FC proof is a
one-line assembly over the in-file private lemmas
`hasOrder_ternaryBasis` (FC lines 253–272: the ternary basis has order 2)
and `not_hasRestrictedOrder_ternaryBasis` (FC lines 274–306: it has no
restricted order 3), ported below together with their dependencies in the
`KellyConjecture` section (FC lines 186–308: `Ternary01` and its four
lemmas, `ternaryBasis`, `mem_ternaryBasis`). The whole section is
script-extracted byte-identical from the FC file; the two named lemmas and
the final proof line are likewise byte-identical to the FC file. The
supporting definitions `HasOrder` / `HasRestrictedOrder` are NOT
re-declared: they come from the imported FC module.

Sibling declarations in the same FC file (`erdos_338`,
`bounded_by_order`, `eq_order`, `basis_after_finite_removal`,
`same_order_after_finite_removal`, `lowerDensity_pos`, `bateman`, `kelly`,
`kelly_lowerDensity`, `squares`, `triangular`,
`hegyvari_hennecart_plagne`) are separate targets and are not included
here; several are unproved in the FC file and are not dependencies of this
proof. The in-tree OMA proofs
`proofs/Erdos338.erdos_338.variants.kelly.lean` and
`proofs/Erdos338.erdos_338.variants.kelly_lowerDensity.lean` prove
different declarations (Kelly's theorem and its positive-density
refinement), not this one.

Compile note: this draft imports the FC module, so the queue wrapper
first builds that module (`lake build
'FormalConjectures.ErdosProblems.«338»'`, plain build — not `--wfail`,
since the module contains unproved sibling declarations whose placeholder
proof bodies would fail `--wfail`; a plain build exits 0 with warnings,
and those warnings are not part of this draft). The FC module has no built
olean in the vendored tree (only ErdosProblems 1052 and 19 are built), so
the module-build step is required, not optional.

Fresh duplicate/occupancy re-screen at staffing time 2026-11-30 ~02:07 ET
against the local OMA clone (event-nov28/repo, HEAD
80a35e8e350ac442046231a08b9cf836a650d347, re-verified, UNCHANGED from the
Nov 28 snapshot the scan used): no exact-filename file for
`Erdos338.erdos_338.variants.kelly_conjecture` in proofs/ + statements/ +
reductions/ (incl. module-prefix variants and `.R*` suffixes; the
`Erdos338` neighbours present are the main `erdos_338` proof and the
`variants.kelly`, `variants.kelly_lowerDensity`, `variants.squares`,
`variants.triangular`, `variants.bateman`, `variants.bounded_by_order`,
`variants.basis_after_finite_removal`,
`variants.same_order_after_finite_removal` and
`variants.hegyvari_hennecart_plagne` proofs — different declarations);
distinctive-fragment filename search finds no file targeting this
declaration (the only `*kelly*` proof files are the `kelly` and
`kelly_lowerDensity` proofs, different declarations);
boundary-adjudicated full-id content search for
`Erdos338.erdos_338.variants.kelly_conjecture` returns ZERO hits in all
three trees and repo-wide (the only `Erdos338` hits are the sibling proofs
pinning their own declarations — neighbours, not occupancy); no
`OMA.solution` pin for this id; no BACKLOG.json collision (P2R3-11
absent; zero `kelly_conjecture` occurrences). Screen verdict: FREE
(screen expiry 2026-12-06; ship-time re-screen still mandatory).

AI disclosure: this draft was produced by an AI agent (Bucephalus fleet,
Muse) under the program's standing rules. The proof is a port of the
complete proof already present in the FC file, not a new mathematical
result.
-/

@[expose] public section

namespace Erdos338

open Filter

section KellyConjecture

/-- `Ternary01 a` means that all base-$3$ digits of $a$ are $0$ or $1$. -/
private inductive Ternary01 : ℕ → Prop
  | zero : Ternary01 0
  | three {a : ℕ} : Ternary01 a → Ternary01 (3 * a)
  | three_add_one {a : ℕ} : Ternary01 a → Ternary01 (3 * a + 1)

/-- The last base-$3$ digit of `a` is $0$ or $1$, and removing it gives a `Ternary01` number. -/
@[category API, AMS 11]
private lemma Ternary01.mod_div {a : ℕ} (h : Ternary01 a) : a % 3 ≤ 1 ∧ Ternary01 (a / 3) := by
  cases h with
  | zero => exact ⟨by norm_num, by rw [Nat.zero_div]; exact .zero⟩
  | @three a h => exact ⟨by omega, by rwa [show 3 * a / 3 = a by omega]⟩
  | @three_add_one a h => exact ⟨by omega, by rwa [show (3 * a + 1) / 3 = a by omega]⟩

/-- Every natural number is `a + b` with `a` and `b` in `Ternary01`. -/
@[category API, AMS 11]
private lemma Ternary01.exists_add (k : ℕ) : ∃ a b, Ternary01 a ∧ Ternary01 b ∧ a + b = k := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · exact ⟨0, 0, .zero, .zero, rfl⟩
    obtain ⟨a, b, ha, hb, hab⟩ := ih (k / 3) (by omega)
    rcases (by omega : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2) with h | h | h
    · exact ⟨3 * a, 3 * b, ha.three, hb.three, by omega⟩
    · exact ⟨3 * a + 1, 3 * b, ha.three_add_one, hb.three, by omega⟩
    · exact ⟨3 * a + 1, 3 * b + 1, ha.three_add_one, hb.three_add_one, by omega⟩

/-- Every natural number is `a + 2 * c` with `a` and `c` in `Ternary01`. -/
@[category API, AMS 11]
private lemma Ternary01.exists_add_two_mul (k : ℕ) :
    ∃ a c, Ternary01 a ∧ Ternary01 c ∧ a + 2 * c = k := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · exact ⟨0, 0, .zero, .zero, rfl⟩
    obtain ⟨a, c, ha, hc, hac⟩ := ih (k / 3) (by omega)
    rcases (by omega : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2) with h | h | h
    · exact ⟨3 * a, 3 * c, ha.three, hc.three, by omega⟩
    · exact ⟨3 * a + 1, 3 * c, ha.three_add_one, hc.three, by omega⟩
    · exact ⟨3 * a, 3 * c + 1, ha.three, hc.three_add_one, by omega⟩

/-- If `a`, `b` and `c` are in `Ternary01` and `a + b + 2 * c = 3 ^ j - 1`, then `a = b`. All
base-$3$ digits of $3^j-1$ are $2$, and comparing last digits shows that `a` and `b` have the
same last digit. -/
@[category API, AMS 11]
private lemma Ternary01.eq_of_add {a b c : ℕ} (ha : Ternary01 a) (hb : Ternary01 b)
    (hc : Ternary01 c) (j : ℕ) (h : a + b + 2 * c + 1 = 3 ^ j) : a = b := by
  induction j generalizing a b c with
  | zero => rw [pow_zero] at h; omega
  | succ j ih =>
    obtain ⟨ha3, ha'⟩ := ha.mod_div
    obtain ⟨hb3, hb'⟩ := hb.mod_div
    obtain ⟨hc3, hc'⟩ := hc.mod_div
    rw [pow_succ] at h
    have := ih ha' hb' hc' (by omega)
    omega

/-- The numbers `2 * a + 1` and `4 * a` with `a` in `Ternary01`. -/
private def ternaryBasis : Set ℕ := {m | ∃ a, Ternary01 a ∧ (m = 2 * a + 1 ∨ m = 4 * a)}

@[category API, AMS 11]
private lemma mem_ternaryBasis {m : ℕ} :
    m ∈ ternaryBasis ↔ ∃ a, Ternary01 a ∧ (m = 2 * a + 1 ∨ m = 4 * a) :=
  Iff.rfl

/-- Every positive integer is a sum of at most two elements of `ternaryBasis`. -/
@[category API, AMS 11]
private lemma hasOrder_ternaryBasis : HasOrder ternaryBasis 2 := by
  unfold HasOrder
  refine eventually_atTop.2 ⟨1, fun m hm ↦ ?_⟩
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' m
  · obtain ⟨a, b, ha, hb, hab⟩ := Ternary01.exists_add (k - 1)
    refine ⟨{2 * a + 1, 2 * b + 1}, ?_, by simp, ?_⟩
    · simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton]
      rintro x (rfl | rfl)
      exacts [mem_ternaryBasis.2 ⟨a, ha, .inl rfl⟩, mem_ternaryBasis.2 ⟨b, hb, .inl rfl⟩]
    · simp only [Multiset.insert_eq_cons, Multiset.sum_cons, Multiset.sum_singleton]
      omega
  · obtain ⟨a, c, ha, hc, rfl⟩ := Ternary01.exists_add_two_mul k
    refine ⟨{2 * a + 1, 4 * c}, ?_, by simp, ?_⟩
    · simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton]
      rintro x (rfl | rfl)
      exacts [mem_ternaryBasis.2 ⟨a, ha, .inl rfl⟩, mem_ternaryBasis.2 ⟨c, hc, .inr rfl⟩]
    · simp only [Multiset.insert_eq_cons, Multiset.sum_cons, Multiset.sum_singleton]
      omega

/-- `ternaryBasis` has no restricted order $3$: no number `2 * 3 ^ j` is a sum of at most three
distinct elements of `ternaryBasis`. -/
@[category API, AMS 11]
private lemma not_hasRestrictedOrder_ternaryBasis : ¬ HasRestrictedOrder ternaryBasis 3 := by
  intro hR
  unfold HasRestrictedOrder at hR
  obtain ⟨N, hN⟩ := eventually_atTop.1 hR
  obtain ⟨S, hSA, hS3, hSsum⟩ :=
    hN (2 * 3 ^ N) (by have := Nat.lt_pow_self (n := N) (by norm_num : 1 < 3); omega)
  have hP : 3 ^ N % 2 = 1 := Nat.odd_iff.1 (Odd.pow (by decide))
  interval_cases h : S.card
  · rw [Finset.card_eq_zero.1 h, Finset.sum_empty] at hSsum
    omega
  · obtain ⟨x, rfl⟩ := Finset.card_eq_one.1 h
    rw [Finset.sum_singleton] at hSsum
    obtain ⟨a, ha, rfl | rfl⟩ := mem_ternaryBasis.1 (hSA x (by simp)) <;> omega
  · obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.1 h
    rw [Finset.sum_pair hxy] at hSsum
    obtain ⟨a, ha, rfl | rfl⟩ := mem_ternaryBasis.1 (hSA x (by simp)) <;>
      obtain ⟨b, hb, rfl | rfl⟩ := mem_ternaryBasis.1 (hSA y (by simp)) <;>
      first
      | omega
      | (have := ha.eq_of_add hb .zero N (by omega); omega)
  · obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := Finset.card_eq_three.1 h
    rw [Finset.sum_insert (by simp [hxy, hxz]), Finset.sum_pair hyz] at hSsum
    obtain ⟨a, ha, rfl | rfl⟩ := mem_ternaryBasis.1 (hSA x (by simp)) <;>
      obtain ⟨b, hb, rfl | rfl⟩ := mem_ternaryBasis.1 (hSA y (by simp)) <;>
      obtain ⟨c, hc, rfl | rfl⟩ := mem_ternaryBasis.1 (hSA z (by simp)) <;>
      first
      | omega
      | (have := ha.eq_of_add hb hc N (by omega); omega)
      | (have := ha.eq_of_add hc hb N (by omega); omega)
      | (have := hb.eq_of_add hc ha N (by omega); omega)

end KellyConjecture

end Erdos338

open Erdos338

/-- Kelly's conjecture is false: not every set `A ⊆ ℕ` of order 2 has
restricted order 3. The ternary basis is a basis of order 2 with no
restricted order 3. (Erdős Problem 338; Kelly [Ke57], disproved by
Hennecart [He05].) -/
theorem OMA.solution : type_of% @Erdos338.erdos_338.variants.kelly_conjecture :=
  fun h ↦ not_hasRestrictedOrder_ternaryBasis (h _ hasOrder_ternaryBasis)
