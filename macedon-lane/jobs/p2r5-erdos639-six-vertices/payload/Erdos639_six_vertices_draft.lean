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

public import FormalConjectures.ErdosProblems.«639»

/-!
# Erdős Problem 639 — `erdos_639.variants.six_vertices`, draft (P2R5-34)

*References:*
- [erdosproblems.com/639](https://www.erdosproblems.com/639)
- [KeSu04] Keevash, Peter and Sudakov, Benny, *On the number of edges not covered by
  monochromatic copies of a fixed graph*. J. Combin. Theory Ser. B (2004), 41-53.

DRAFT — agent-produced formalization of a published result; no discovery
credit claimed. The statement of `erdos_639.variants.six_vertices` is NOT
re-declared here: it is pinned by `type_of%
@Erdos639.erdos_639.variants.six_vertices` against the imported FC
declaration itself (`FormalConjectures/ErdosProblems/639.lean`, vendored
FC snapshot pin 9097e2f90e66d2f6244209cb1c07f7120d17ec53, file md5
beda2c25897f1ec662ba131bc0af96d7, sha256
d68aef35b3bb5657e03f4f47717997bfc789798112c59caec10ca1d6f3e4f23c, 123
lines; the target segment is FC lines 106–121 — docstring 106, attribute
107, statement 108–110, proof 111–121). The proof body below is ported
verbatim from FC lines 111–121 (script-spliced, diff-verified
byte-identical).

Dependency segment (all in-file in FC, audited comment-stripped,
nesting-aware): `uncoveredEdges` (public def, FC lines 70–73) is used
from the imported FC module, exactly as the FC proof does. The two
witness definitions `sixColoring` and `sixUncovered` are `private def`s
in FC (FC lines 97–104, docstring line 97), so their names are not
available outside the FC module; following the P2R3-11 (Erdos338)
discipline for private FC helpers, they are ported verbatim below
(script-spliced, diff-verified byte-identical to FC lines 97–104) inside
`namespace Erdos639`, and the proof refers to the ported copies. The
whole dependency segment (FC lines 70–73 + 97–121) is sorry-free: 0
`sorry`/`admit` tokens.

Proof route (as recorded in the FC file): the explicit 2-colouring
`sixColoring` of $K_6$ (colour 0 on the 5-cycle
$\{0{,}1\}, \{1{,}2\}, \{2{,}3\}, \{3{,}4\}, \{4{,}0\}$ plus
$\{5{,}1\}, \{5{,}4\}, \{0{,}5\}$; colour 1 elsewhere) leaves exactly
the ten edges of `sixUncovered` in no monochromatic triangle, so
$(\text{uncoveredEdges sixColoring}).\text{ncard} = 10 > 6^2/4 = 9$,
attaining the $n = 6$ threshold of Keevash–Sudakov [KeSu04]. The proof
establishes `uncoveredEdges sixColoring = sixUncovered` by `Set.ext` +
`decide`, counts by `Set.ncard_coe_finset` + `decide`, and closes the
inequality by `decide`.

SIBLING-SORRY NOTE (read before judging the module build): the FC file
contains exactly three `sorry` tokens (comment-stripped), at FC lines
68, 85, 95 — the proof bodies of the SIBLING declarations `erdos_639`,
`erdos_639.variants.exact`, and `erdos_639.variants.ten_le`. None is a
dependency of `six_vertices`, so none contributes `sorryAx` to
`OMA.solution`; the wrapper's plain module build is expected to exit 0
while emitting "declaration uses 'sorry'" warnings for those siblings
only — those warnings are expected and are not part of this draft; the
axiom-audit line is the decisive check.

NATIVE-CODE NOTE (P2R4-02 discipline; NO AUDIT-FLAG applies here): the
whole FC file contains zero `native` tokens (comment-stripped) — no
`native_decide`, no `decide +native` — in the target segment, the
dependency segment, or anywhere else; the three `decide` uses (FC lines
116, 118, 121) are plain kernel `decide`, so `Lean.ofReduceBool` is NOT
expected in the axiom closure of `OMA.solution` (if it nevertheless
appears, the verdict is AUDIT-FLAG, not clean PASS — see the wrapper /
queue-request PASS condition).

Compile note: this draft imports the FC module, so the queue wrapper
first builds that module (`lake build
'FormalConjectures.ErdosProblems.«639»'`, plain build — not `--wfail`,
per the sibling-sorry note above). No `639.olean` exists yet in the
vendored tree, so the module build is required, not optional.

Fresh duplicate/occupancy re-screen at staffing time 2026-11-30
~11:05–11:15 ET against the local OMA clone (event-nov28/repo, HEAD
80a35e8e350ac442046231a08b9cf836a650d347, re-verified via
`git rev-parse HEAD`, UNCHANGED from the Nov 28 snapshot the scan used;
working tree has only two unrelated untracked reduction files —
reductions/Erdos19.erdos_19.R1.H1.R1.H1.R1.H3.R1.lean and
reductions/erdos-132.R2.H1.R1.lean): no exact-filename file for the FULL
module-qualified id `Erdos639.erdos_639.variants.six_vertices` in
proofs/ + statements/ + reductions/ (incl. module-prefix variants and
`.R*` suffixes; `find -name '*six_vertices*'` returns zero files);
distinctive-fragment filename search (`*Erdos639*`, `*six_vert*`)
returns only the sibling proof file
`proofs/Erdos639.erdos_639.variants.exact.lean` (a different
declaration); boundary-adjudicated full-id content search for
`six_vertices` across proofs/ + statements/ + reductions/ + scripts/
returns exactly ONE hit — `proofs/Erdos639.erdos_639.variants.exact.lean`
line 616, `obtain ⟨C, hC, _⟩ := Erdos639.erdos_639.variants.six_vertices`,
a *use* of the FC declaration inside the sibling `exact` proof,
adjudicated NOT occupancy (it pins `erdos_639.variants.exact`, not this
id; the bare last segment was never used as a search key on its own —
the `.variants.` trap); no `OMA.solution` pin for this id; no
BACKLOG.json collision (the single `P2R5-34` hit there is the ranked
candidate record itself, in discovery/P2_FILLER_CANDIDATES_R5.json /
throughput BACKLOG); no prior P2R5-34 entry in
QUEUE_REPAIR_REQUESTS.md (grep count 0 before filing). Screen verdict:
FREE (screen expiry 2026-12-06; ship-time re-screen still mandatory).

AI disclosure: this draft was produced by an AI agent (Bucephalus fleet, Muse)
under the program's standing rules. The proof is a port of the complete proof
already present in the FC file, not a new mathematical result.
-/

@[expose] public section

open Filter

namespace Erdos639

/-- A colouring of $K_6$ with exactly ten uncovered edges. -/
private def sixColoring (e : Sym2 (Fin 6)) : Fin 2 :=
  if e ∈ ({s(0, 1), s(1, 2), s(2, 3), s(3, 4), s(4, 0),
      s(5, 1), s(5, 4), s(0, 5)} : Finset (Sym2 (Fin 6))) then 0 else 1

private def sixUncovered : Finset (Sym2 (Fin 6)) :=
  {s(0, 2), s(0, 3), s(1, 2), s(1, 3), s(1, 4),
    s(2, 3), s(2, 4), s(2, 5), s(3, 4), s(3, 5)}

end Erdos639

open Erdos639

/-- There is a two-colouring of $K_6$ with ten uncovered edges, exceeding $6^2/4$. -/
theorem OMA.solution : type_of% @Erdos639.erdos_639.variants.six_vertices := by
  have h : (uncoveredEdges sixColoring).ncard = 10 := by
    have hs : uncoveredEdges sixColoring = (sixUncovered : Set (Sym2 (Fin 6))) := by
      unfold uncoveredEdges
      apply Set.ext
      simp only [Set.mem_ofPred_eq]
      decide
    rw [hs, Set.ncard_coe_finset]
    decide
  refine ⟨sixColoring, h, ?_⟩
  rw [h]
  decide
