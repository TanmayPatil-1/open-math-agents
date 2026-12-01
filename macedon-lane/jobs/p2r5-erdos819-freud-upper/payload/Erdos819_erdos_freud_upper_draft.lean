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

public import FormalConjectures.ErdosProblems.«819»

/-!
# Erdős Problem 819 — draft for `erdos_819.variants.erdos_freud_upper` (P2R5-32)

*References:*
- [erdosproblems.com/819](https://www.erdosproblems.com/819)
- [ErFr91] Erdős, P. and Freud, R., *On sums of a Sidon-sequence*.
  J. Number Theory 38 (1991), 196-205.

DRAFT — agent-produced formalization of a published result; no discovery
credit is claimed. The statement of `erdos_819.variants.erdos_freud_upper`
is NOT re-declared here: it is pinned by `type_of%
@Erdos819.erdos_819.variants.erdos_freud_upper` against the imported FC
declaration itself (`FormalConjectures/ErdosProblems/819.lean`, vendored
FC snapshot pin 9097e2f90e66d2f6244209cb1c07f7120d17ec53, file md5
0d54f3cd56ad396795c2a40aad7f4b94, sha256
6d005b2a178f3647e9924775b60a983e6dd52d93dcdf423d14d886d118bc4e24, 124
lines; the `erdos_freud_upper` segment is FC lines 103–122 — docstring
103–108, attribute 109, statement 110–111, proof 112–122). The proof
body below is ported verbatim from FC lines 112–122 (script-spliced,
diff-verified byte-identical; proof-body sha256
d6e3a443f2200962b958023dd916eb39800c933b19a60023f7c27ad38a62c19e).

Proof route (as recorded in the FC file): for `ε > 0` and
`N ≥ ⌈1 / (4ε²)⌉₊`, we have `1 ≤ 4ε²N`, hence
`√N ≤ 2εN` via `Real.sqrt_le_left`; combined with the in-file helper
`f_le_half_add_sqrt` (`(f N : ℝ) ≤ (N + √N) / 2`, FC lines 66–79),
`linarith` closes `(f N : ℝ) ≤ (1/2 + ε) * N`. The helper in turn rests
on the definition `f` (FC lines 39–45) and `card_add_self_le`
(`#(A + A) ≤ (#A + 1).choose 2`, FC lines 55–64). DISC-SCAN5 closure:
3 nodes, depth 2, CLEAN. All needed helpers are proved in-file and
sorry-free (comment-stripped check), and are used from the imported FC
module, exactly as the FC proof does; they are not re-proved here.

Native-code audit (P2R4-02 discipline, recorded explicitly): the whole
FC file contains ZERO `native` tokens (comment-stripped check) — no
`native_decide`, no `decide +native` — in the target segment, in the
helper segment, or anywhere else. NO AUDIT-FLAG applies to this item:
`#print axioms OMA.solution` is expected to list only `propext` /
`Classical.choice` / `Quot.sound`, with no `Lean.ofReduceBool` and no
`sorryAx`. (If `Lean.ofReduceBool` nevertheless appears, the verdict
is AUDIT-FLAG, not clean PASS — see the wrapper / queue request.)

Sibling-`sorry` note (read before judging the module build): the FC
file contains exactly three `sorry` tokens (comment-stripped), at FC
lines 81, 90 and 101 — respectively the definition
`erdos_819.answer` (`:= sorry`), the SIBLING main declaration
`erdos_819` (`@[category research open]`, proof `by sorry`), and the
SIBLING declaration `erdos_819.variants.erdos_freud_lower` (proof
`by sorry`). None of them is a helper of `erdos_freud_upper` and this
proof does not depend on any of them, so they contribute no `sorryAx`
to `OMA.solution`. The queue wrapper's plain module build (NOT
`--wfail`) is therefore expected to exit 0 while emitting
"declaration uses 'sorry'" warnings for those siblings only; those
warnings are expected and are not part of this draft. The axiom-audit
line is the decisive check.

Compile note: this draft imports the FC module, so the queue wrapper
first builds that module (`lake build
'FormalConjectures.ErdosProblems.«819»'`, plain build — not `--wfail`,
per the sibling-`sorry` note above). No `819.olean` exists yet in the
vendored tree, so the module build is required, not optional.

AI disclosure: this draft was produced by an AI agent (Bucephalus fleet, Muse)
under the program's standing rules. The proof is a port of the complete proof
already present in the FC file, not a new mathematical result.
-/

@[expose] public section

open Filter Erdos819

/--
Erdős and Freud [ErFr91] proved
$$\left(\frac{3}{8}-o(1)\right)N \leq f(N) \leq \left(\frac{1}{2}+o(1)\right)N.$$

This is the upper bound.
-/
theorem OMA.solution : type_of% @Erdos819.erdos_819.variants.erdos_freud_upper := by
  intro ε hε
  filter_upwards [eventually_ge_atTop ⌈1 / (4 * ε ^ 2)⌉₊] with N hN
  have hN' : 1 / (4 * ε ^ 2) ≤ (N : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hN)
  have h1 : 1 ≤ 4 * ε ^ 2 * N := by
    rw [div_le_iff₀ (by positivity)] at hN'
    linarith
  -- $\sqrt{N} \leq 2\varepsilon N$, since $N \leq (2\varepsilon N)^2$ once $4\varepsilon^2 N \geq 1$.
  have hs : Real.sqrt N ≤ 2 * ε * N := by
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
  linarith [f_le_half_add_sqrt N]
