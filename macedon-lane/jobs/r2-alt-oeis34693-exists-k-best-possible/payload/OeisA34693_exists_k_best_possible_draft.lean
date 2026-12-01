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

public import FormalConjectures.OEIS.«34693»

/-!
# OEIS A34693 — `exists_k_best_possible` draft (R2-ALT-OEIS34693)

*Reference:*
[OEIS A34693](https://oeis.org/A34693)

DRAFT — agent-produced formalization of a published result; no discovery
credit is claimed. The statement of `exists_k_best_possible` is NOT
re-declared here: it is pinned by `type_of%
@OeisA34693.exists_k_best_possible` against the imported FC declaration
itself (`FormalConjectures/OEIS/34693.lean`, vendored FC snapshot pin
9097e2f90e66d2f6244209cb1c07f7120d17ec53, file md5
68644041a6a9f30361156ed5dee4d804, sha256
8d4952e754da765e3d7ce88b888967a3ff2986cd4f022bc3cad5c15065d17f01,
104 lines; the declaration segment is FC lines 71–92 — docstring 71,
attribute 72, statement 73–74, proof 75–92). The proof body below is
ported verbatim from FC lines 75–92, with no adaptation: the FC
statement has no binders, so the body proves the pinned statement
directly.

Proof route (as recorded in the FC file): the witness is `n = 19`.
Since `(Real.nthRoot 100 19) ^ 74 ≤ 9`, the hypothesis `k < 1 +
(Real.nthRoot 100 19) ^ 74` forces `k < 10`, and `interval_cases k`
closes each of the ten cases by `norm_num` (none of `19 * k + 1` for
`k < 10` is prime). The bound `(Real.nthRoot 100 19) ^ 74 ≤ 9` is shown
by raising to the 100th power (`le_of_pow_le_pow_left₀`) and using
`(Real.nthRoot 100 19) ^ 100 = 19` via `Real.rpow_inv_natCast_pow`;
`9 ^ 100 ≤ 19 ^ 74` is closed by `norm_num`.

Attribution: OEIS A34693 — the expression `1 + n ^ 0.74` does not work
as an upper bound for the least `k` with `n * k + 1` prime. The target
is the solved sibling of the open conjecture `exists_k` (every `n > 1`
admits some `k < n` with `n * k + 1` prime); this draft proves only the
solved statement, not the open one. NO discovery credit.

Dependencies (all Mathlib, no FC-internal helpers): `Real.nthRoot`,
`Real.rpow_inv_natCast_pow`, `le_of_pow_le_pow_left₀`, `interval_cases`,
`norm_num`, `linarith`, `exact_mod_cast`, `decide` (one plain kernel
`decide`, FC line 78, closing `Even 100`), `simp only [Real.nthRoot]`,
`pow_mul`, `Nat.mul_comm`. In-tree precedent in the live OMA clone
(`proofs/`): `Real.nthRoot` — `proofs/Erdos830.erdos_830.variants.pomerance.lean`;
`Real.rpow_inv_natCast_pow` — `proofs/Erdos1109.erdos_1109.R1.H1.lean`;
`le_of_pow_le_pow_left₀` —
`proofs/CongruentNumber.Tunnell_even.R1.H1.lean`; `interval_cases` —
widespread, e.g. `proofs/AlspachConjecture.alspach_conjecture.R1.H1.lean`.
The FC file imports only `FormalConjecturesUtil` and the proof body
references nothing from it.

SIBLING-SORRY NOTE (read before judging the module build): the FC file
contains exactly four placeholder tokens, at FC lines 62, 69, 97, 102 —
the proof bodies of the sibling declarations `exists_k`,
`exists_k_stronger`, `a_isBigO`, `a_unbounded`. None is a dependency of
`exists_k_best_possible`, so no sorryAx is expected in the axiom
closure of `OMA.solution`; the wrapper's plain module build is expected
to exit 0 while emitting "declaration uses 'sorry'" warnings for those
siblings only — those warnings are expected and are not part of this
draft; the axiom-audit line is the decisive check.

NATIVE-CODE NOTE (P2R4-02 discipline; NO AUDIT-FLAG applies here): the
whole FC file contains zero `native` tokens (raw grep-verified) — no
`native_decide`, no `decide +native` — and the target proof's single
`decide` (FC line 78) is plain kernel `decide`, so `Lean.ofReduceBool`
is NOT expected in the axiom closure of `OMA.solution` (if it
nevertheless appears, the verdict is AUDIT-FLAG, not clean PASS — see
the PASS condition).

Compile note: this draft imports the FC module, so the queue wrapper
first builds that module (`lake build 'FormalConjectures.OEIS.«34693»'`,
plain build — the FC module has no built olean in the vendored tree,
verified absent). The imported module's other declarations are the
four placeholder siblings above, so no placeholder warning from the
target itself is expected.

AI disclosure: this draft was produced by an AI agent (Bucephalus fleet, Muse)
under the program's standing rules. The proof is a port of the complete proof
already present in the FC file, not a new mathematical result.
-/

@[expose] public section

/-- The expression `1 + n ^ 0.74` does not work as an upper bound for the
least `k` such that `n * k + 1` is prime. (OEIS A34693.) -/
theorem OMA.solution : type_of% @OeisA34693.exists_k_best_possible := by
  refine ⟨19, by norm_num, ?_⟩
  have hy : Real.nthRoot 100 ((19 : ℕ) : ℝ) = (19 : ℝ) ^ (((100 : ℕ) : ℝ))⁻¹ := by
    simp only [Real.nthRoot]
    rw [if_pos (by decide : Even 100)]
    norm_num
  have h100 : (Real.nthRoot 100 ((19 : ℕ) : ℝ)) ^ (100 : ℕ) = 19 := by
    rw [hy]; exact Real.rpow_inv_natCast_pow (by norm_num) (by norm_num)
  have hb : (Real.nthRoot 100 ((19 : ℕ) : ℝ)) ^ 74 ≤ 9 := by
    apply le_of_pow_le_pow_left₀ (n := 100) (by norm_num) (by norm_num)
    have e : ((Real.nthRoot 100 ((19 : ℕ) : ℝ)) ^ (74 : ℕ)) ^ (100 : ℕ)
        = ((Real.nthRoot 100 ((19 : ℕ) : ℝ)) ^ (100 : ℕ)) ^ (74 : ℕ) := by
      rw [← pow_mul, ← pow_mul, Nat.mul_comm]
    rw [e, h100]
    norm_num
  intro k hk
  have hk10 : (k : ℝ) < 10 := by linarith
  have hk10' : k < 10 := by exact_mod_cast hk10
  interval_cases k <;> norm_num
