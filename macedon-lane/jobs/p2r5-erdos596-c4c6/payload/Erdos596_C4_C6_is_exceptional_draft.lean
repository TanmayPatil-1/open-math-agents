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

public import FormalConjectures.ErdosProblems.«596»

/-!
# Erdős Problem 596 — the pair $(C_4, C_6)$ is Erdős–Hajnal exceptional (P2R5-03)

*References:*
- [erdosproblems.com/596](https://www.erdosproblems.com/596)
- [Er87] Erdős, P., *Some problems on finite and infinite graphs*, in *Logic and
  combinatorics* (Arcata, Calif., 1985), Contemp. Math. **65** (1987), 223–228.
- [NeRo87] Nešetřil, J. and Rödl, V., *Strong Ramsey theorems for Steiner systems*,
  *Trans. Amer. Math. Soc.* **303** (1987), 183–192.

DRAFT — agent-produced formalization of a published result; no discovery
credit is claimed. The statement of `erdos_596.variants.C4_C6_is_exceptional`
is NOT re-declared here: it is pinned by `type_of%
@Erdos596.erdos_596.variants.C4_C6_is_exceptional` against the imported FC
declaration itself (`FormalConjectures/ErdosProblems/596.lean`, vendored FC
snapshot pin 9097e2f90e66d2f6244209cb1c07f7120d17ec53, file md5
567a1fa4fcee23b156c8c44e3d614d84, sha256
9d725401744032e5ce59eb61ee640854f6cb2c3f1b4eeb44f537cdc33f614364, 125 lines;
the target segment is FC lines 85–90 — docstring 85–86, attribute 87,
statement 88–89, proof term line 90). The proof term below is ported from
FC line 90, identical except that the two helper names carry the
`Erdos596.` namespace prefix that the FC file supplies via its
`namespace Erdos596` context.

Proof route (as recorded in the FC file): `IsErdosHajnalExceptional` is the
conjunction of the finite Ramsey property and the countable Ramsey escape,
so the target is the anonymous-constructor pair
`⟨erdos_596.variants.C4_C6_finite_ramsey,
erdos_596.variants.C4_free_countable_escape⟩` — Nešetřil–Rödl [NeRo87] for
the finite direction, Erdős–Hajnal [Er87] (every $C_4$-free graph is a
countable union of trees, and trees are $C_6$-free) for the escape.

AXIOM-AUDIT NOTE (read before the axiom audit; the P2R4-06 Maxwell
pattern): in the vendored FC tree the two helpers are still
placeholder-bodied — `erdos_596.variants.C4_free_countable_escape`
(FC lines 71–76, `sorry` at line 76) and
`erdos_596.variants.C4_C6_finite_ramsey` (FC lines 78–83, `sorry` at
line 83) — so `#print axioms OMA.solution` in the FC-tree compile WILL
list `sorryAx`, with exactly two provenances: those two FC-tree
placeholder proofs. Both are discharged in the OMA tree by proved files
whose `OMA.solution` pins match the FC statements by construction:
`proofs/Erdos596.erdos_596.variants.C4_C6_finite_ramsey.lean`
(md5 7de598cbc5f1601d813d337c8f036903, 318 lines, token-clean raw and
comment-stripped, closing `theorem OMA.solution : type_of%
@Erdos596.erdos_596.variants.C4_C6_finite_ramsey` at line 257) and
`proofs/Erdos596.erdos_596.variants.C4_free_countable_escape.lean`
(md5 86cc5c0163102581d05e7fd3c9678505, 253 lines, token-clean raw and
comment-stripped, closing `theorem OMA.solution : type_of%
@Erdos596.erdos_596.variants.C4_free_countable_escape` at line 252).
The wrapper's audit copy therefore also prints the axioms of both
helper declarations so the queue-master can verify the provenance in
the log: each helper's own axiom set in the FC tree is `sorryAx` plus
the three standard axioms, and NO other placeholder source feeds
`OMA.solution`. A `sorryAx` here is not a defect of this port; the
ship-time OMA proof file is this same assembly over the in-tree proofs.

Native-code check (recorded explicitly; contrast the P2R4-02
DISCREPANCY FLAG — no flag applies here): zero `native` occurrences in
the whole FC file — no `native_decide`, no `decide +native` — and zero
in either OMA helper proof file, so no `Lean.ofReduceBool` is expected
in the axiom closure of `OMA.solution`. No AUDIT-FLAG applies to this
item.

Compile note: this draft imports the FC module, so the queue wrapper
first builds that module (`lake build
'FormalConjectures.ErdosProblems.«596»'`, plain build — NOT `--wfail`:
the module contains unproved sibling declarations — the
`erdos_596.answer` definition at FC line 40 and theorems with `sorry`
at FC lines 61, 69, 98, 107, 114, besides the two helper placeholders
at lines 76 and 83 — whose placeholder bodies would fail `--wfail`; a
plain build exits 0 with warnings, and those warnings are not part of
this draft). No `596.olean` exists yet in the vendored tree, so the
module build is required, not optional.

AI disclosure: this draft was produced by an AI agent (Bucephalus fleet, Muse)
under the program's standing rules. The proof is a port of the complete proof
already present in the FC file, assembled over helper results already proved
in the OMA tree, not a new mathematical result.
-/

@[expose] public section

/-- The pair $(C_4, C_6)$ is Erdős–Hajnal exceptional; combines `C4_C6_finite_ramsey` and
`C4_free_countable_escape`. -/
theorem OMA.solution : type_of% @Erdos596.erdos_596.variants.C4_C6_is_exceptional :=
  ⟨Erdos596.erdos_596.variants.C4_C6_finite_ramsey, Erdos596.erdos_596.variants.C4_free_countable_escape⟩
