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
# Open Quantum Problem 35 — existence of AME(3,d) states (P2R5-14)

*Reference:*
[IQOQI Vienna, Open Quantum Problems, Problem 35: Existence of absolutely
maximally entangled pure states](https://oqp.iqoqi.oeaw.ac.at/existence-of-absolutely-maximally-entangled-pure-states)

DRAFT — agent-produced formalization of a published result; no discovery
credit is claimed. The statement of `ame_3_exists` is NOT re-declared
here: it is pinned by `type_of% @OpenQuantumProblem35.ame_3_exists`
against the imported FC declaration itself
(`FormalConjectures/OpenQuantumProblems/35.lean`, vendored FC snapshot
pin 9097e2f90e66d2f6244209cb1c07f7120d17ec53, file md5
c7c6220e8197b031c2d910218f442fe4, 941 lines; the `ame_3_exists`
segment is FC lines 649–652 — docstring 649, attribute 650, statement
651, proof 652). The proof line below is ported verbatim from FC line
652 (script-spliced, diff-verified byte-identical); it is preceded only
by `intro d hd`, which brings the target's own binders (`{d : ℕ}`,
`hd : 2 ≤ d`) into context, exactly as they stand in context in the FC
declaration. The in-file helpers it rests on, the `ghzState` abbrev
(FC line 327) and `ghzState_isAME` (FC lines 637–642), and the whole
dependency segment above the target (FC lines 1–652: the `Config` /
`StateVector` / `IsAME` / `ExistsAME` API, the diagonal / GHZ state
constructions, and the generic completion criterion) are separate
in-file declarations and are not re-proved here; they are used from
the imported FC module, exactly as the FC proof does. That whole
dependency segment is sorry-free (comment-stripped check, nesting-aware
strip, zero hits for the placeholder and native-code tokens in FC
lines 1–652). Backlog closure: CLEAN, 40 nodes, depth 7.

Proof route (as recorded in the FC file): the three-party GHZ state
witnesses the existence: `ghzState d` is AME via `ghzState_isAME`,
itself `simpa` over `diagonalState_isAME_of_div_two_eq_one` (the
diagonal state is normalized and has maximally mixed one-party
reductions, by the generic completion criterion
`reducedDensityFirst_of_completion` applied to the constant
completion map).

Native-code check (recorded explicitly; contrast the P2R4-02
AUDIT-FLAG case — no flag applies here): zero native-code occurrences
in the whole FC file — no `native_decide`, no `decide +native` — so no
`Lean.ofReduceBool` is expected in the axiom closure of `OMA.solution`.
The dependency segment uses only plain kernel `decide` (FC lines
635, 642).

Compile note: this draft imports the FC module, so the queue wrapper
first builds that module (`lake build
'FormalConjectures.OpenQuantumProblems.«35»'`, plain build — not
`--wfail`). No `«35».olean` exists yet in the vendored tree, so the
module build is required, not optional. The module DOES contain
unproved sibling declarations after the target segment (FC lines
729–939: the `ame_5_2_exists` / `ame_6_2_exists` / negative and
classification benchmarks, the open `ame_*_open` family, `oqp_35.answer`
and `oqp_35`, all placeholder-bodied), so a plain build is expected to
exit 0 WITH placeholder warnings from those siblings; those warnings
are not part of this draft, and none of those siblings is a dependency
of `ame_3_exists`, so no `sorryAx` is expected in the axiom audit of
`OMA.solution`. If `sorryAx` does appear in the audit line, that is
unexpected and the filing FAILS (it is not a pre-declared flag).

AI disclosure: this draft was produced by an AI agent (Bucephalus fleet, Muse)
under the program's standing rules. The proof is a port of the complete proof
already present in the FC file, not a new mathematical result.
-/

@[expose] public section

open OpenQuantumProblem35

/-- The $3$-party GHZ state witnesses the existence of $\mathrm{AME}(3,d)$ for every local dimension $d \ge 2$. -/
theorem OMA.solution : type_of% @OpenQuantumProblem35.ame_3_exists := by
  intro d hd
  exact ⟨ghzState d, ghzState_isAME (d := d) hd⟩
