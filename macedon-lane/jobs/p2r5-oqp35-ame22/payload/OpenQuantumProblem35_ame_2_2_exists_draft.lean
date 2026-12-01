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

public import FormalConjectures.OpenQuantumProblems.«35»

/-!
# Open Quantum Problem 35 — existence of an AME(2,2) state (P2R5-06)

*Reference:*
[IQOQI Vienna, Open Quantum Problems, Problem 35: Existence of absolutely
maximally entangled pure states](https://oqp.iqoqi.oeaw.ac.at/existence-of-absolutely-maximally-entangled-pure-states)

DRAFT — agent-produced formalization of a published result; no discovery
credit is claimed. The statement of `ame_2_2_exists` is NOT re-declared
here: it is pinned by `type_of% @OpenQuantumProblem35.ame_2_2_exists`
against the imported FC declaration itself
(`FormalConjectures/OpenQuantumProblems/35.lean`, vendored FC snapshot
pin 9097e2f90e66d2f6244209cb1c07f7120d17ec53, file md5
c7c6220e8197b031c2d910218f442fe4, 941 lines; the `ame_2_2_exists`
segment is FC lines 714–717 — docstring 714, attribute 715, statement
716, proof 717). The proof body below is ported verbatim from FC line
717 (script-spliced, diff-verified byte-identical). The in-file helper
it rests on, `ame_2_exists` (FC lines 646–647), and the whole
dependency segment above the target (FC lines 1–717: the
`Config` / `StateVector` / `IsAME` / `ExistsAME` API, the diagonal /
Bell-state constructions, `bellState_isAME` at FC lines 632–635 via
`diagonalState_isAME_of_div_two_eq_one` at FC lines 619–628), are
separate in-file declarations and are not re-proved here; they are
used from the imported FC module, exactly as the FC proof does. That
whole dependency segment is sorry-free (comment-stripped check,
nesting-aware strip, zero hits for the placeholder and native-code
tokens in FC lines 1–717).

Proof route (as recorded in the FC file): `simpa` over the in-file
`ame_2_exists` at `d = 2` (the `2 ≤ 2` side goal closed by kernel
`decide`); `ame_2_exists` itself is the explicit Bell-state witness
`⟨bellState d, bellState_isAME⟩`.

Native-code check (recorded explicitly; contrast the P2R4-02
AUDIT-FLAG case — no flag applies here): zero native-code occurrences
in the whole FC file — no `native_decide`, no `decide +native` — so
no `Lean.ofReduceBool` is expected in the axiom closure of
`OMA.solution`. If `Lean.ofReduceBool` nevertheless appears in the
audit line, the verdict is AUDIT-FLAG, not a clean PASS.

Compile note: this draft imports the FC module, so the queue wrapper
first builds that module (`lake build
'FormalConjectures.OpenQuantumProblems.«35»'`, plain build — not
`--wfail`). No `«35».olean` exists yet in the vendored tree, so the
module build is required, not optional. The module DOES contain
unproved sibling declarations after the target segment (FC lines
728–939: the `sorry`-bodied benchmark cases `ame_5_2_exists` and
onwards, the `oqp_35.answer` definition, and the final classification
theorem; 24 `sorry` tokens in the whole file, all at FC lines 728 and
later), so a plain build is expected to exit 0 WITH placeholder
warnings from those siblings; those warnings are not part of this
draft, and none of those siblings is a dependency of
`ame_2_2_exists`, so no `sorryAx` is expected in the axiom audit of
`OMA.solution`. If `sorryAx` does appear in the audit line, that is
unexpected and the filing FAILS (it is not a pre-declared flag).

AI disclosure: this draft was produced by an AI agent (Bucephalus fleet, Muse)
under the program's standing rules. The proof is a port of the complete proof
already present in the FC file, not a new mathematical result.
-/

@[expose] public section

open OpenQuantumProblem35

/-- Source-backed benchmark statement: the Bell state witnesses the existence of an $\mathrm{AME}(2,2)$ state. -/
theorem OMA.solution : type_of% @OpenQuantumProblem35.ame_2_2_exists := by
  simpa using ame_2_exists (d := 2) (by decide)
