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

public import FormalConjectures.ErdosProblems.«825»

/-!
# Erdős Problem 825 — the necessary condition `C > 2`, draft for
`erdos_825.variants.necessary_cond` (P2R5-68)

*Reference:* [erdosproblems.com/825](https://www.erdosproblems.com/825)

DRAFT — agent-produced formalization of a published result; no discovery
credit is claimed. The statement of
`erdos_825.variants.necessary_cond` is NOT re-declared here: it is pinned
by `type_of% @Erdos825.erdos_825.variants.necessary_cond` against the
imported FC declaration itself
(`FormalConjectures/ErdosProblems/825.lean`, vendored FC snapshot pin
9097e2f90e66d2f6244209cb1c07f7120d17ec53, file md5
93fd9f6c54d40be366c0f914cd49fecc, 72 lines; the `necessary_cond` segment is
FC lines 49–70 — docstring 49–53, attribute 54, statement 55–58, proof
59–70). The proof body below is ported verbatim from FC lines 59–70
(script-spliced, diff-verified byte-identical), preceded only by
`intro C _hC h` — the pinned type is a ∀-type, so the statement binders
must be introduced before the FC `by` block, which proves `2 < C` with
them in context (in-tree `type_of%` pattern, cf. the Agoh–Giuga proofs
`proofs/AgohGiuga.agoh_giuga.variants.*.lean`, which `intro` their binders
after the `type_of%` pin). The target needs NO in-file helpers
(DISC-SCAN5 closure: 1 node, depth 0, CLEAN).

Proof route (as recorded in the FC file): σ(70) = 144 > 2·70, so n = 70
triggers the hypothesis for any C ≤ 2; but no subset of the proper divisors
{1, 2, 5, 7, 10, 14, 35} of 70 sums to 70 — checked by a single
`decide +kernel` over the 2^7 = 128 subsets — contradiction. Hence 2 < C.

SIBLING-SORRY NOTE (read before judging the module build): the FC file
contains exactly one `sorry` token (comment-stripped), at FC line 47 — the
proof body of the SIBLING declaration `erdos_825` (the parent problem,
solved in the affirmative by Larsen but unformalized in FC). It is NOT a
helper of `necessary_cond`, so it contributes no `sorryAx` to
`OMA.solution`; the wrapper's plain module build is expected to exit 0
while emitting a "declaration uses 'sorry'" warning for that sibling only
— that warning is expected and is not part of this draft; the axiom-audit
line is the decisive check. Do NOT touch the sibling declaration.

NATIVE-CODE NOTE (P2R4-02 discipline; NO AUDIT-FLAG applies here): the
whole FC file contains zero `native` tokens (comment-stripped) — no
`native_decide`, no `decide +native` — and the target proof uses `decide`
(kernel) and `decide +kernel` only, never `native_decide`, so
`Lean.ofReduceBool` is NOT expected in the axiom closure of
`OMA.solution` (if it nevertheless appears, the verdict is AUDIT-FLAG,
not clean PASS — see the wrapper's PASS condition).

Compile note: this draft imports the FC module, so the queue wrapper
first builds that module (`lake build
'FormalConjectures.ErdosProblems.«825»'`, plain build — not `--wfail`, per
the sibling-sorry note above). No `ErdosProblems/825.olean` exists yet in
the vendored tree, so the module build is required, not optional.

AI disclosure: this draft was produced by an AI agent (Bucephalus fleet, Muse)
under the program's standing rules. The proof is a port of the complete proof
already present in the FC file, not a new mathematical result.
-/

@[expose] public section

open scoped ArithmeticFunction.sigma

/-- **Erdős Problem 825 — the necessary condition.**

If the constant $C > 0$ is such that every integer $n$ with $\sigma(n) > Cn$
is the distinct sum of proper divisors of $n$, then $C > 2$: at $n = 70$,
$\sigma(70) = 144 > 2 \cdot 70$, while no subset of the proper divisors of
$70$ sums to $70$.
-/
theorem OMA.solution : type_of% @Erdos825.erdos_825.variants.necessary_cond := by
  -- The pinned type is a ∀-type: introduce the statement binders first;
  -- the FC `by` block below proves `2 < C` with them in context.
  intro C _hC h
  by_contra hle
  have hC2 : C ≤ 2 := not_lt.mp hle
  have hsig : σ 1 70 = 144 := by
    rw [ArithmeticFunction.sigma_one_apply]
    decide
  have hgt : σ 1 70 > C * (70 : ℕ) := by
    rw [hsig]
    push_cast
    linarith
  obtain ⟨s, hs, hsum⟩ := h 70 hgt
  have hall : ∀ t ∈ (Nat.properDivisors 70).powerset, t.sum id ≠ 70 := by decide +kernel
  exact hall s (Finset.mem_powerset.mpr hs) hsum.symm
