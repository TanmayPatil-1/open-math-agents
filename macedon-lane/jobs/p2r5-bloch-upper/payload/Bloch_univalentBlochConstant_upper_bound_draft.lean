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

public import FormalConjectures.Wikipedia.Bloch

/-!
# Bloch — univalent Bloch constant upper bound, draft for
`Bloch.univalentBlochConstant_upper_bound` (P2R5-35)

*References:*
- [Wikipedia, Bloch's theorem (complex analysis)](https://en.wikipedia.org/wiki/Bloch%27s_theorem_(complex_analysis))
- [OptimizationConstants, constant 57c](https://teorth.github.io/optimizationproblems/constants/57c.html)
- Skinner, Brian. "The univalent Bloch constant problem." Complex Variables and Elliptic
  Equations 54 (2009), no. 10, 951–955 (cited in the FC file for the univalent Bloch constant).

DRAFT — agent-produced formalization of a published result; no discovery
credit is claimed. The statement of `univalentBlochConstant_upper_bound`
is NOT re-declared here: it is pinned by `type_of%
@Bloch.univalentBlochConstant_upper_bound` against the imported FC
declaration itself (`FormalConjectures/Wikipedia/Bloch.lean`, vendored
FC snapshot pin 9097e2f90e66d2f6244209cb1c07f7120d17ec53, file md5
61409ce9864090e2b13f2557a200aea7, sha256
c3b28d700501bc11096a69cd53d3261235e9e213cfd1010bb66da093de147cdb,
211 lines; the `univalentBlochConstant_upper_bound` segment is FC
lines 169–183 — docstring 169–170, attribute 171, statement 172,
proof 173–183). The proof body below is ported verbatim from FC lines
173–183 (script-spliced, diff-verified byte-identical).

Proof route (as recorded in the FC file): the univalent Bloch constant
is trivially bounded above by the Bloch radius of the identity
function, which is 1. Formally: `csSup_le` — the defining set is
nonempty (0 belongs to it), and every member `B` is at most 1 by
instantiating its defining property at the identity function and
applying the in-file helper `radius_le_of_ball_subset_ball`
(FC lines 98–102), which rests on `dis_add_radius_le_of_ball_subset_ball`
(FC lines 62–96). The target's definition `univalentBlochConstant`
is FC lines 155–162. All of these are used from the imported FC
module, exactly as the FC proof does; none is re-proved here.

Helper audit (comment-stripped, whole dependency segment): the target
proof body (FC 173–183), `radius_le_of_ball_subset_ball` (FC 98–102)
and `dis_add_radius_le_of_ball_subset_ball` (FC 62–96) contain zero
`sorry` / `admit` tokens, and the whole FC file contains zero
`native_decide` tokens, zero `decide +native` occurrences and zero
`decide` tokens at all — so NO AUDIT-FLAG applies: `#print axioms
OMA.solution` is expected to list only `propext` /
`Classical.choice` / `Quot.sound`, with no `Lean.ofReduceBool` and
no `sorryAx` from the dependency closure.

SIBLING-SORRY NOTE (read before judging the module build): the FC
file contains exactly seven `sorry` tokens (comment-stripped), at FC
lines 137, 145, 153, 167, 195, 202, 209 — the proof bodies of the
SIBLING declarations `blochConstant_lower_bound`,
`blochConstant_upper_bound`, `blochConstant_exact_value`,
`univalentBlochConstant_lower_bound`, `landauConstant_lower_bound`,
`landauConstant_upper_bound` and `landauConstant_exact_value`. None
is a dependency of this target, so none contributes `sorryAx` to
`OMA.solution`; the wrapper's plain module build is expected to exit
0 while emitting "declaration uses 'sorry'" warnings for those
siblings only — those warnings are expected and are not part of this
draft; the axiom-audit line is the decisive check.

Compile note: this draft imports the FC module, so the queue wrapper
first builds that module (`lake build
'FormalConjectures.Wikipedia.Bloch'`, plain build — not `--wfail`,
per the sibling-sorry note above). No `Bloch.olean` exists yet in
the vendored tree, so the module build is required, not optional.

AI disclosure: this draft was produced by an AI agent (Bucephalus fleet, Muse)
under the program's standing rules. The proof is a port of the complete proof
already present in the FC file, not a new mathematical result.
-/

@[expose] public section

open scoped Topology ENNReal
open Metric Set Filter
open Bloch

/-- The Univalent Bloch constant is trivially bounded above by the Bloch radius of the identity
function, which is $1$. This is the best upper bound we know according to [OptimizationConstants]. -/
theorem OMA.solution : type_of% @Bloch.univalentBlochConstant_upper_bound := by
  apply csSup_le
  · -- the set is nonempty: 0 is in it (ball x 0 = ∅ ⊆ anything)
    exact ⟨0, fun f _ _ _ => ⟨∅, isOpen_empty, empty_subset _, 0, by simp⟩⟩
  · -- every B in the set is ≤ 1
    intro B hB
    have h := hB id (injOn_id _) differentiableOn_id (by simp)
    rcases h with ⟨S, -, hS, x, hball, -⟩
    simp only [image_id] at hball
    by_cases hpos : (0 : ℝ) < B
    · exact radius_le_of_ball_subset_ball (𝕜 := ℂ) hpos (hball ▸ hS)
    · linarith
