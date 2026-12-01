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

public import FormalConjectures.ErdosProblems.«913»

/-!
# Erd\u0151s Problem 913 \u2014 draft for `erdos_913.variants.conditional` (P2R5-59)

*Reference:* [erdosproblems.com/913](https://www.erdosproblems.com/913)
(Reference as recorded in the FC file's docstring for this problem;
reviewed by @b-mehta on 2025-05-27, per the FC file header.)

DRAFT \u2014 agent-produced formalization of a published result; no discovery
credit is claimed. The statement of `erdos_913.variants.conditional` is NOT
re-declared here: it is pinned by `type_of%
@Erdos913.erdos_913.variants.conditional` against the imported FC declaration
itself (`FormalConjectures/ErdosProblems/913.lean`, vendored FC snapshot
pin 9097e2f90e66d2f6244209cb1c07f7120d17ec53, file md5
474fc02d83e64e43e5a992653d72622c, sha256
b53c40b9f4723d59355ab53e2cf5a9e5d877c8fb6ca2dc9d025c9dfc51566837, 100
lines; the `conditional` segment is FC lines 52\u201398 \u2014 docstring 52,
attribute 53, statement 54\u201355, proof body 56\u201398). The proof body below
is ported verbatim from FC lines 56\u201398 (script-spliced, diff-verified
byte-identical), preceded by a single pin-adaptation line `intro h` that
introduces the FC statement's hypothesis binder (in the FC file `h` is
declared in the signature before `:= by` and is already in context; under
the `type_of%` pin it must be introduced explicitly \u2014 the same adaptation
as the P2R5-50 of_shiu filing). No `open` commands are reproduced: the FC
file has none, and every name in the proof body is fully qualified or
global (`Set.InjOn`, `Finsupp.single`, `Nat.factorization_mul`, etc.).

This is a CONDITIONAL implication, not a proof of the underlying claim:
the hypothesis is that there are infinitely many primes `p` such that
`8p^2 - 1` is also prime (itself the open `variants.infinite_many_8p_sq_add_one_primes`,
FC lines 48\u201351, placeholder-bodied in FC and NOT a dependency of this
proof). The port proves only the implication, exactly as the FC file
states it (category `research solved` in FC).

Proof route (as recorded in the FC file): given such a prime `p \u2260 2`,
take `n = 8p^2 - 1`; then `n(n+1) = (8p^2 - 1) \u00b7 8p^2`, whose prime
factorization is `(8p^2 - 1)^1 \u00b7 p^2 \u00b7 2^3` \u2014 exponents 1, 2, 3,
pairwise distinct, computed with `Nat.factorization_mul`,
`Nat.factorization_pow` and `Nat.prime_two.factorization_pow`. The map
`p \u21a6 8p^2 - 1` is injective on the prime set, so the image of the
infinite set (minus 2) is infinite and lands inside the target set.

Sibling-sorry note (read before judging the module build): the FC file
contains exactly two placeholder tokens, at FC lines 42 and 50 \u2014 the
proof bodies of the open main question `erdos_913` and of
`variants.infinite_many_8p_sq_add_one_primes`. Neither is a dependency of
this proof (the hypothesis `h` is a *binder*, taken as given, not the
placeholder-bodied sibling declaration), so no `sorryAx` is expected in
the axiom closure of `OMA.solution`; the wrapper's plain module build is
expected to exit 0 while emitting "declaration uses 'sorry'" warnings
for those two siblings only. Closure: 1 node, depth 0 per DISC-SCAN5.

Native-code check (recorded explicitly; contrast the P2R4-02 AUDIT-FLAG
pattern \u2014 no such flag applies here): the whole FC file contains zero
`native` occurrences and zero `decide` tokens \u2014 no `native_decide`, no
`decide +native` \u2014 so no `Lean.ofReduceBool` is expected in the axiom
closure of `OMA.solution`. If it nevertheless appears, the verdict is
AUDIT-FLAG, not a clean PASS.

Compile note: this draft imports the FC module, so the queue wrapper
first builds that module (`lake build
'FormalConjectures.ErdosProblems.\u00ab913\u00bb'`, plain build \u2014 not `--wfail`:
the module contains the two placeholder-bodied siblings above, whose
warnings a plain build tolerates). No `913.olean` exists yet in the
vendored tree, so the module build is required, not optional.

AI disclosure: this draft was produced by an AI agent (Bucephalus fleet, Muse)
under the program's standing rules. The proof is a port of the complete proof
already present in the FC file, not a new mathematical result.
-/

@[expose] public section

/-- If there are infinitely many primes $p$ such that $8p^2 - 1$ is prime, then this is true. -/
theorem OMA.solution : type_of% @Erdos913.erdos_913.variants.conditional := by
  intro h
  set S := { p | p.Prime ∧ (8 * p ^ 2 - 1).Prime }
  let f : ℕ → ℕ := fun p ↦ 8 * p ^ 2 - 1
  have hS : ∀ p, p.Prime → 1 < 8 * p ^ 2 := by
    rintro p hp
    nlinarith [hp.two_le]
  have : S.InjOn f := by
    simp only [Set.InjOn, f]
    rintro a ha b hb h
    rw [tsub_left_inj (hS a ha.1).le (hS b hb.1).le] at h
    simpa using h
  refine ((h.sdiff (Set.finite_singleton 2)).image (this.mono Set.sdiff_subset)).mono ?_
  simp only [Set.image_subset_iff, Set.preimage_ofPred_eq, S]
  rintro p ⟨⟨hp, hp'⟩, hp''⟩
  simp only [Set.mem_singleton_iff] at hp''
  have fac : (f p * (f p + 1)).factorization =
      Finsupp.single (8 * p ^ 2 - 1) 1 + (Finsupp.single p 2 + Finsupp.single 2 3) := by
    simp only [f, Nat.sub_add_cancel (hS p hp).le]
    have : 2 ≤ p := hp.two_le
    rw [Nat.factorization_mul hp'.ne_zero (by positivity),
      Nat.factorization_mul (by positivity) (by positivity), hp'.factorization,
      hp.factorization_pow, (show 8 = 2 ^ 3 from rfl), Nat.prime_two.factorization_pow,
      add_comm (Finsupp.single 2 3)]
  have aux₂ : (fun₀ | 2 => 3).support = {2} := by simp
  have aux₁ : ((fun₀ | p => 2) + fun₀ | 2 => 3).support = {p, 2} := by
    rw [Finsupp.support_single_add (by simp [hp'']) (by simp), Finset.cons_eq_insert, aux₂]
  have aux₃ : p + 1 < 8 * p ^ 2 := by
    replace hp := hp.two_le
    zify at hp ⊢
    linear_combination (8 * p + 15 : ℤ) * hp
  have aux₄ : 8 * p ^ 2 - 1 ≠ p := by
    rw [ne_eq, tsub_eq_iff_eq_add_of_le (hS p hp).le]
    exact aux₃.ne'
  have aux₅ : 8 * p ^ 2 - 1 ≠ 2 := by
    omega
  have pf : (f p * (f p + 1)).primeFactors = {8 * p ^ 2 - 1, p, 2} := by
    rw [← Nat.support_factorization, fac, Finsupp.support_single_add _ (by simp),
      Finset.cons_eq_insert, aux₁]
    simp [*]
  simp only [Set.mem_ofPred_eq]
  rw [fac, pf]
  simp only [Finsupp.coe_add, Finset.coe_insert, Finset.coe_singleton]
  rw [Set.injOn_insert (by simp [*]), Set.injOn_insert (by simp [hp''])]
  simp [aux₄, hp'', Ne.symm, aux₅]
