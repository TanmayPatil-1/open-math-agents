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

public import FormalConjectures.OpenQuantumProblems.«13»

/-!
# Open Quantum Problem 13 — mutually unbiased bases in dimension 2 (P2R5-12)

*Reference:*
[IQOQI Vienna, Open Quantum Problems, Problem 13: Mutually unbiased bases](https://oqp.iqoqi.oeaw.ac.at/mutually-unbiased-bases)

DRAFT — agent-produced formalization of a published result; no discovery
credit is claimed. The statement of `mutuallyUnbiasedBases_dim2` is NOT
re-declared here: it is pinned by `type_of%
@OpenQuantumProblem13.mutuallyUnbiasedBases_dim2` against the imported
FC declaration itself (`FormalConjectures/OpenQuantumProblems/13.lean`,
vendored FC snapshot pin 9097e2f90e66d2f6244209cb1c07f7120d17ec53, file
md5 dadd22c5387ca672daab774be16d9198, 605 lines; the
`mutuallyUnbiasedBases_dim2` segment is FC lines 524–527 — docstring
524, attribute 525, statement 526, proof 527). The proof body below is
ported verbatim from FC line 527 (script-spliced, diff-verified
byte-identical). The in-file helper it rests on, `Qubit.qubit_maximal`
(FC lines 515–518), and the whole dependency segment above it (FC lines
1–527: the `UMat` / `relativeUnitary` / `IsUnbiased` / `IsMUBFamily` /
`HasMUBs` / `IsMaxMUBCount` API and the `Qubit` namespace, including
`qubitFamily_isMUB`, `qubit_hasThreeMUBs` and `qubit_upper_bound`), are
separate in-file declarations and are not re-proved here; they are used
from the imported FC module, exactly as the FC proof does. That whole
dependency segment is sorry-free (comment-stripped check, nesting-aware
strip, zero hits for the placeholder and native-code tokens).

Proof route (as recorded in the FC file): `simpa` over
`Qubit.qubit_maximal`, which packages the two halves of the qubit case
$\mu(2) = 3$: the explicit three-basis family $Z, X, Y$
(`qubit_hasThreeMUBs`, via the phase-matrix construction) and the
Bloch-vector upper bound `qubit_upper_bound` (pairwise-orthogonal
Bloch vectors in $\mathbb{R}^3$ are linearly independent, so no family
has more than three members).

Native-code check (recorded explicitly; contrast the P2R4-02
AUDIT-FLAG case — no flag applies here): zero native-code occurrences
in the whole FC file — no `native_decide`, no `decide +native` — so no
`Lean.ofReduceBool` is expected in the axiom closure of `OMA.solution`.

Compile note: this draft imports the FC module, so the queue wrapper
first builds that module (`lake build
'FormalConjectures.OpenQuantumProblems.«13»'`, plain build — not
`--wfail`). No `«13».olean` exists yet in the vendored tree, so the
module build is required, not optional. The module DOES contain
unproved sibling declarations after the target segment (FC lines
536–603: `mutuallyUnbiasedBases_dim6_bounds`, its `upper_five` variant,
and the open `mutuallyUnbiasedBases*` answer problems), so a plain
build is expected to exit 0 WITH placeholder warnings from those
siblings; those warnings are not part of this draft, and none of those
siblings is a dependency of `mutuallyUnbiasedBases_dim2`, so no
`sorryAx` is expected in the axiom audit of `OMA.solution`. If
`sorryAx` does appear in the audit line, that is unexpected and the
filing FAILS (it is not a pre-declared flag).

AI disclosure: this draft was produced by an AI agent (Bucephalus fleet, Muse)
under the program's standing rules. The proof is a port of the complete proof
already present in the FC file, not a new mathematical result.
-/

@[expose] public section

open OpenQuantumProblem13

/-- In dimension $2$, the maximum number of mutually unbiased orthonormal bases is $3$. -/
theorem OMA.solution : type_of% @OpenQuantumProblem13.mutuallyUnbiasedBases_dim2 := by
  simpa using Qubit.qubit_maximal
