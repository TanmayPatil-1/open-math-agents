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

public import FormalConjectures.OEIS.«193279»

/-!
# OEIS A193279 — draft for `OeisA193279.conjecture` (P2R5-69)

*References:*
- [A193279](https://oeis.org/A193279)

DRAFT — agent-produced formalization of a published result; no discovery
credit is claimed. The statement of `conjecture` is NOT re-declared
here: it is pinned by `type_of% @OeisA193279.conjecture` against the
imported FC declaration itself (`FormalConjectures/OEIS/193279.lean`,
vendored FC snapshot pin 9097e2f90e66d2f6244209cb1c07f7120d17ec53, file
md5 f5a4675a2be4bad30127e442c774ea73, 118 lines; the `conjecture`
segment is FC lines 84–116 — docstring 84–90, attribute 91, statement
92, proof 93–116). The proof body below is ported verbatim from FC
lines 93–116 (script-spliced, diff-verified byte-identical), and the
private helper `image_sum_powerset_union` is reproduced verbatim from
FC lines 69–82 (the FC `@[category API, AMS 11]` attribute on line 68
is dropped — it is FC metadata, not part of the proof; the helper is
`private` in the FC file and cannot be imported).

The only in-file dependencies of the proof are the definition
`OeisA193279.a` (FC lines 34–39: docstring 34–36, def 37–39) — the
number of distinct sums of non-empty subsets of the proper divisors
of `n`, minus 1 — and the helper above. Both are used from the
imported FC module / reproduced here, exactly as the FC proof does,
and neither is re-declared. The sibling test theorems `a_1`–`a_6`
(FC lines 40–56, plain kernel `decide`) are separate in-file
declarations, not dependencies of `conjecture`, and are not included
here.

Proof route (as recorded in the FC file): the converse of the
even-perfect characterisation is FALSE — the explicit witness
`n = 492 = 2^2 * 3 * 41` satisfies `a 492 = 492` but is abundant
(its proper divisors sum to 684, not 492). The subset sums of the
proper divisors of 492 are the numbers `i + 41 * j` with `i < 29`
and `j < 17`, via the helper applied to the split
`{1,2,3,4,6,12} ∪ {41,82,123,164,246}`; the count is then
`29 * 17 = 493`, minus 1 for the empty sum, giving `a 492 = 492`.
Attribution: OEIS A193279; the question and the 492 / 1652
counterexamples are credited in the FC docstring to Michael Engling,
Jul 20 2011 — NO discovery credit claimed. Header carries
"DRAFT — agent-produced formalization of a published result; no
discovery credit claimed" + AI disclosure.

Kernel-decide check (P2R2-15 discipline; the Class B gate): the FC
file itself uses `decide +kernel` 4× for this declaration — the FC
authors already demonstrate kernel checking at exactly this scale,
which is the P2R2-15 acceptance criterion. No `native_decide`
anywhere in the segment (the OMA axiom audit rejects `native_decide`;
nothing to replace here). All computations are bounded by inspection:
divisor enumeration over 492; powersets of 6- and 5-element sets
(64 / 32 subsets); final sum check 684 ≠ 492. Residual risk (low):
if any single `decide +kernel` is slow in the queue build, split it
per the candidate record (explicit `Finset` extensionality + `decide`
on smaller pieces) — a drafting fallback, not a blocker.

SIBLING-SORRY NOTE (read before judging the module build): the FC
file contains exactly one `sorry` token (comment-stripped), at FC
line 65 — the proof body of the sibling theorem
`a_eq_self_of_perfect_of_even` (the forward direction, still open
in FC). It is NOT a dependency of `conjecture`, so no sorryAx is
expected in the axiom closure of `OMA.solution`; the wrapper's plain
module build is expected to exit 0 while emitting a "declaration
uses 'sorry'" warning for that sibling only — that warning is
expected and is not part of this draft; the axiom-audit line is the
decisive check.

Native-code check (recorded explicitly; contrast the P2R4-02
AUDIT-FLAG — no flag applies here): zero `native` occurrences in
the whole FC file and in the needed dependency segment — no
`native_decide`, no `decide +native` — so no `Lean.ofReduceBool`
is expected in the axiom closure of `OMA.solution`; if it
nevertheless appears, the verdict is AUDIT-FLAG, not a clean PASS.

Compile note: this draft imports the FC module, so the queue wrapper
first builds that module (`lake build
'FormalConjectures.OEIS.«193279»'`, plain build — not `--wfail`,
per the sibling-sorry note). No `193279` olean exists yet in the
vendored tree, so the module build is required, not optional. The
module has one unproved sibling (the `sorry` above), so a plain
build is expected to exit 0 with exactly one sorry warning.

AI disclosure: this draft was produced by an AI agent (Bucephalus fleet, Muse)
under the program's standing rules. The proof is a port of the complete proof
already present in the FC file, not a new mathematical result.
-/

@[expose] public section

open OeisA193279

private lemma image_sum_powerset_union {s t : Finset ℕ} (h : Disjoint s t) :
    (s ∪ t).powerset.image (fun u => ∑ x ∈ u, x) =
      Finset.image₂ (· + ·) (s.powerset.image fun u => ∑ x ∈ u, x)
        (t.powerset.image fun u => ∑ x ∈ u, x) := by
  ext m
  simp only [Finset.mem_image, Finset.mem_powerset, Finset.mem_image₂]
  constructor
  · rintro ⟨u, hu, rfl⟩
    refine ⟨_, ⟨u ∩ s, Finset.inter_subset_right, rfl⟩, _,
      ⟨u ∩ t, Finset.inter_subset_right, rfl⟩, ?_⟩
    rw [← Finset.sum_union (h.mono Finset.inter_subset_right Finset.inter_subset_right),
      ← Finset.inter_union_distrib_left, Finset.inter_eq_left.mpr hu]
  · rintro ⟨_, ⟨u, hu, rfl⟩, _, ⟨v, hv, rfl⟩, rfl⟩
    exact ⟨u ∪ v, Finset.union_subset_union hu hv, Finset.sum_union (h.mono hu hv)⟩

/--
Is the converse true, i.e., if `a n = n`, is `n` necessarily an even perfect number?

No: `n = 492 = 2^2 * 3 * 41` satisfies `a n = n` but is abundant rather than
perfect. - _Michael Engling_, Jul 20 2011
-/
theorem OMA.solution : type_of% @OeisA193279.conjecture := by
  intro h
  -- `n = 492` has `a 492 = 492`, but its proper divisors sum to `684`. The subset sums of the
  -- proper divisors of `492` are the numbers `i + 41 * j` with `i < 29` and `j < 17`.
  have hdiv : Nat.properDivisors 492 = {1, 2, 3, 4, 6, 12} ∪ {41, 82, 123, 164, 246} := by
    decide +kernel
  have hdisj : Disjoint ({1, 2, 3, 4, 6, 12} : Finset ℕ) {41, 82, 123, 164, 246} := by decide
  have h1 : ({1, 2, 3, 4, 6, 12} : Finset ℕ).powerset.image (fun u => ∑ x ∈ u, x) =
      Finset.range 29 := by decide +kernel
  have h2 : ({41, 82, 123, 164, 246} : Finset ℕ).powerset.image (fun u => ∑ x ∈ u, x) =
      (Finset.range 17).image (41 * ·) := by decide +kernel
  have hinj : (Finset.range 29 ×ˢ Finset.range 17 : Set (ℕ × ℕ)).InjOn
      fun p => p.1 + 41 * p.2 := by
    rintro ⟨i, j⟩ hij ⟨i', j'⟩ hij' h
    simp only [Set.mem_prod, Finset.coe_range, Set.mem_Iio] at hij hij'
    simp only [Prod.mk.injEq]
    dsimp only at h
    omega
  have h492 : a 492 = 492 := by
    rw [a, hdiv, image_sum_powerset_union hdisj, h1, h2, Finset.image₂_image_right,
      Finset.card_image₂_iff.mpr hinj, Finset.card_range, Finset.card_range]
  have hperf := (h 492 (by norm_num) h492).1
  rw [Nat.perfect_iff_sum_properDivisors (by norm_num)] at hperf
  revert hperf
  decide +kernel
