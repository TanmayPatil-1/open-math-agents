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
# Open Quantum Problem 35 — existence of AME(2,d) states for all d ≥ 2 (P2R5-07)

*Reference:*
[IQOQI Vienna, Open Quantum Problems, Problem 35: Existence of absolutely
maximally entangled pure states](https://oqp.iqoqi.oeaw.ac.at/existence-of-absolutely-maximally-entangled-pure-states);
W. Helwig, W. Cui, A. Riera, J. I. Latorre, and H.-K. Lo, *Absolute Maximal
Entanglement and Quantum Secret Sharing*, Phys. Rev. A 86, 052335 (2012).

DRAFT — agent-produced formalization of a published result; no discovery
credit is claimed. The statement of `ame_2_exists` is NOT re-declared
here: it is pinned by `type_of% @OpenQuantumProblem35.ame_2_exists`
against the imported FC declaration itself
(`FormalConjectures/OpenQuantumProblems/35.lean`, vendored FC snapshot
pin 9097e2f90e66d2f6244209cb1c07f7120d17ec53, file md5
c7c6220e8197b031c2d910218f442fe4, 941 lines; the `ame_2_exists`
segment is FC lines 644–647 — docstring 644, attribute 645, statement
646, proof 647). The proof body below is ported verbatim from FC line
647 (script-spliced, diff-verified byte-identical), preceded only by
`intro d hd` to expose the pinned statement's binders (the same pin
pattern as the sibling `ame_3_exists` filing). The in-file helper it
rests on, `bellState_isAME` (FC lines 630–635), the `bellState` abbrev
(FC lines 322–324), and the whole dependency segment above the target
(FC lines 1–647: the `Config` / `StateVector` / `IsAME` / `ExistsAME`
API, the diagonal-state construction, and the generic completion
criterion) are separate in-file declarations and are not re-proved here;
they are used from the imported FC module, exactly as the FC proof
does. That whole dependency segment is sorry-free (comment-stripped
check, zero hits for the placeholder and native-code tokens in FC lines
1–647). The round-5 closure for this target is CLEAN: 40 nodes,
depth 7.

Proof route (as recorded in the FC file): the anonymous constructor
`⟨bellState d, bellState_isAME⟩` packages the Bell-state witness:
`bellState d` (the diagonal state on 2 parties) is AME via
`bellState_isAME`, itself `simpa` over
`diagonalState_isAME_of_div_two_eq_one` (the diagonal state is
normalized and has maximally mixed one-party reductions, by the generic
completion criterion `reducedDensityFirst_of_completion` applied to the
constant completion map).

Native-code check (recorded explicitly; contrast the P2R4-02
AUDIT-FLAG case — no flag applies here): zero native-code occurrences
in the whole FC file — no `native_decide`, no `decide +native` — so no
`Lean.ofReduceBool` is expected in the axiom closure of `OMA.solution`.
The dependency segment uses only plain kernel `decide` (FC line 635).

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
of `ame_2_exists`, so no `sorryAx` is expected in the axiom audit of
`OMA.solution`. If `sorryAx` does appear in the audit line, that is
unexpected and the filing FAILS (it is not a pre-declared flag).

AI disclosure: this draft was produced by an AI agent (Bucephalus fleet, Muse)
under the program's standing rules. The proof is a port of the complete proof
already present in the FC file, not a new mathematical result.
-/

@[expose] public section

open OpenQuantumProblem35

/-- The Bell state witnesses the existence of $\mathrm{AME}(2,d)$ for every local dimension $d \ge 2$. -/
theorem OMA.solution : type_of% @OpenQuantumProblem35.ame_2_exists := by
  intro d hd
  exact ⟨bellState d, bellState_isAME (d := d) hd⟩
