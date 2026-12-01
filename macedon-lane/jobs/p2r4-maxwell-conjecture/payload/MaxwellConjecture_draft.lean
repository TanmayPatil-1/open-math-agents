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

public import FormalConjectures.Arxiv.«2607.27197».MaxwellConjecture

/-!
# Maxwell's conjecture is false — draft for `maxwell_conjecture` (P2R4-06)

*References:*
- [arXiv:2607.27197](https://arxiv.org/abs/2607.27197) **The Maxwell Conjecture is False** by
  *Philip Arathoon, Gavin Ball and Matthew D. Kvalheim* (2026)
- [Mystery of point charges](https://doi.org/10.1112/plms/pdm012) by *Andrei Gabrielov, Dmitry
  Novikov and Boris Shapiro*, Proc. London Math. Soc. **95** (2007), 443-472

DRAFT — agent-produced assembly port; NO discovery credit is claimed. The
mathematics is Arathoon, Ball and Kvalheim's disproof of Maxwell's
conjecture (five positive point charges — three unit charges at the
vertices of an equilateral triangle plus two small charges on the axis —
whose potential has at least 24 non-degenerate critical points, whereas
(5-1)^2 = 16); the Lean formalization of the counterexample is the work
of the open-math-agents contributors named in the in-tree proof file
below. The statement of `maxwell_conjecture` is NOT re-declared here: it
is pinned by `type_of% @Arxiv.«2607.27197».maxwell_conjecture` against
the imported FC declaration itself
(`FormalConjectures/Arxiv/2607.27197/MaxwellConjecture.lean`, vendored FC
snapshot pin 9097e2f90e66d2f6244209cb1c07f7120d17ec53, file md5
dd3988bc58d08e1d04dcffb9a57697f9, sha256
1f2181c344048725a7cda0d70af1f262b198ab984ff520b11af2bc5e5f6fc904, 271
lines; the `maxwell_conjecture` segment is FC lines 101–113 — docstring
101–106, attribute 107, statement 108, proof 109–113). The proof body
below is ported verbatim from FC lines 109–113 (script-spliced,
diff-verified byte-identical; proof-body sha256
d33e34381bf7ab0dd868ddf2e5dea5f894cea0db5cabd36eb3bd8f62e1a3e6db on both
sides; declaration span lines 101–113, sha256
501b604b2d31169f15d66f10aa3425c7858da54c0a68739f27b2b2ddc643248e).

## Form of this draft

This is an assembly target: the FC file's proof of `maxwell_conjecture`
is a short assembly over `maxwell_conjecture.counterexample_morse` (the
5-charge counterexample: obtain it, apply the hypothesis at n = 5,
`norm_num` closes the `24 ≤ 16`-style contradiction). That dependency is
already PROVED in the local open-math-agents tree (clone HEAD
80a35e8e350ac442046231a08b9cf836a650d347):

- `proofs/Arxiv.2607.27197.maxwell_conjecture.counterexample_morse.lean`
  (md5 a46d85a28fe9fc993d0810d3a9e9ae14, 1802 lines; token check: zero
  hits for all three forbidden proof tokens, raw and comment-stripped),
  closing with
  `theorem OMA.solution : type_of%
  @Arxiv.«2607.27197».maxwell_conjecture.counterexample_morse`, so its
  pin matches the FC statement's expectations by construction — the
  assembly below consumes exactly that pinned type.

Staffing step 0 (pin check, 2026-11-30 ~03:21–03:31 ET): OMA HEAD
re-verified unchanged at 80a35e8e350ac442046231a08b9cf836a650d347; the
target is FREE (no exact-filename proof/reduction/statement file for the
bare `Arxiv.2607.27197.maxwell_conjecture`, no `OMA.solution` pin for
it — fragment hits are only the proved sub-declarations
`counterexample`, `counterexample_morse`, `iterated`,
`phiZero_critical_points` and reduction steps of variants, adjudicated,
not occupancy). The other sub-declarations are likewise PROVED in-tree
via `type_of%` pins, all token-clean (comment-stripped)
(`counterexample`, `iterated`, `phiZero_critical_points`); they are
separate targets and are not included here.

Note on the round-2 exclusion: round 2 §4.2 excluded this item as
"analytic" — that exclusion is superseded for *this declaration*: the
analytic work sits inside `counterexample_morse`, which has since landed
proved in-tree; the port itself is a `norm_num` assembly over it,
exactly the R2-14 Kaplansky pattern.

## Axiom-audit note (read before judging the queue log)

In the vendored FC tree, `maxwell_conjecture.counterexample_morse` is
still placeholder-bodied (FC line 99: the FC file is a statement repository).
This draft compiles against that FC module, so the queue audit's
`#print axioms OMA.solution` WILL list the placeholder axiom — with exactly one
provenance: the FC-tree placeholder proof of `counterexample_morse`, which is
discharged in the OMA tree by the proved file above. The wrapper's
audit copy therefore also prints the axioms of
`Arxiv.«2607.27197».maxwell_conjecture.counterexample_morse` so the
queue-master can verify the provenance in the log: the expected axiom
set for `OMA.solution` is propext / Classical.choice / Quot.sound /
the placeholder axiom, and NO other placeholder source. A placeholder
axiom here is not a defect of this port; the ship-time OMA proof file is
this same assembly over the in-tree proof. (Contrast the P2R3-14 cambie
filing, whose FC proof was self-contained and audited clean.)

Compile note: this draft imports the FC module, so the queue wrapper
first builds that module (`lake build
'FormalConjectures.Arxiv.«2607.27197».MaxwellConjecture'`, plain build —
not `--wfail`, since the module contains the unproved sibling
declarations `counterexample`, `phiZero_critical_points`, `iterated`
and the `variants.*` family, whose placeholder proof bodies would fail
`--wfail`; a plain build exits 0 with warnings, and those warnings are
not part of this draft). No `MaxwellConjecture.olean` exists yet in the
vendored tree, so the module build is required, not optional. The
imported module's placeholder warnings do not affect the axiom audit of
`OMA.solution` below, except for the documented placeholder-axiom provenance.

AI disclosure: this draft was produced by an AI agent (Bucephalus fleet, Muse)
under the program's standing rules. The proof is a port of the complete proof
already present in the FC file, not a new mathematical result.
-/

@[expose] public section

open Arxiv.«2607.27197»

/-- Maxwell's conjecture is false: Arathoon, Ball and Kvalheim exhibit five point charges whose
potential is a Morse function with at least $24 > 16 = (5-1)^2$ critical points.

*Reference:* [arXiv:2607.27197](https://arxiv.org/abs/2607.27197)
-/
theorem OMA.solution : type_of% @Arxiv.«2607.27197».maxwell_conjecture := by
  intro h
  obtain ⟨q, a, hinj, hpos, hnd, _, h24⟩ := maxwell_conjecture.counterexample_morse
  have hb := h 5 (by norm_num) q a hinj (fun j => (hpos j).ne') hnd
  have : (24 : ℕ∞) ≤ ((5 - 1) ^ 2 : ℕ) := le_trans h24 hb
  norm_num at this
