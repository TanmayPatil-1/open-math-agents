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
import FormalConjectures.ErdosProblems.«627»

/-!
# Erdős Problem 627 — draft for `erdos_627.variants.tutte_zykov` (PC1-ERDOS627-TZ)

*References:*
 - [erdosproblems.com/627](https://www.erdosproblems.com/627)
 - [Zy52] Zykov, A. A., *On some properties of linear complexes*.
   Amer. Math. Soc. Translation (1952), 33.
 - [My55] Mycielski, J., *Sur le coloriage des graphs*.
   Colloquium Mathematicum 3 (1955), 161–162.

DRAFT — agent-produced formalization of a published result; no discovery
credit is claimed. The statement is NOT re-declared here: it is pinned by
`type_of% @Erdos627.erdos_627.variants.tutte_zykov` against the imported
FC declaration itself (`FormalConjectures/ErdosProblems/627.lean`,
vendored FC snapshot pin 9097e2f90e66d2f6244209cb1c07f7120d17ec53, file
md5 2d2c31748dec6b8f3617e69b743ce8d9, 167 lines; target declaration
lines 141–152: docstring 141–147, attribute 148, statement 149–151,
proof line 152).

Proof route (as recorded in the FC file): the FC proof is the one-line
term `exact exists_cliqueNum_eq_two_chromaticNumber_eq`, routed through
the FormalConjecturesForMathlib helper
`SimpleGraph.exists_cliqueNum_eq_two_chromaticNumber_eq`
(`FormalConjecturesForMathlib/Combinatorics/SimpleGraph/Mycielski.lean`
lines 174–205, file md5 168cb92f13f662493fd10111bbf50d72, 205 lines).
Helper check (STEP 0b, PC1): that file contains zero placeholder tokens
in code (comment-stripped census, verified by grep this run), and the
helper is available in the OMA statement environment through the public
import chain `FormalConjecturesForMathlib.lean` line 114 →
`FormalConjecturesUtil` → `FormalConjectures/ErdosProblems/627.lean`
line 18; the same helper is also used by existing OMA proofs
(`proofs/Erdos1013.erdos_1013.variants.graver_yackel.lean` line 654).
In the draft the helper name is fully qualified, since the FC file's
file-local `open SimpleGraph` is not in effect here; that qualification
is the only adaptation. The helper's statement is exactly the target
statement: for every `k` with `2 ≤ k` there are `n` and a graph on
`Fin n` with clique number `2` and chromatic number `k`, proved by
iterating the Mycielski construction.

Sibling declarations in the same FC file (the main `erdos_627` and the
variants `theta`, `lower`, `upper`, `limit_bounds`, `afm_upper`,
`conditional`, `erdos_1961`) are separate targets and are not included
here; none of them is a dependency of this proof. Their placeholder
proof bodies in the FC module are expected to produce warnings when the
imported module is built, but they contribute no proof dependency to
this target, so no extra axiom is expected in its axiom closure; the
wrapper's axiom-audit line is the decisive check.

AUDIT-FLAG (catalog): the target id is absent from the OMA clone's
`data/catalog.json` at clone HEAD 80a35e8e350ac442046231a08b9cf836a650d347
(fresh grep this run: zero hits; prior probe
`contribution-lane/work-r2-erdos627-tutte-zykov/STEP0.md` recorded the
same finding). A proof file submitted to the OMA tree would therefore
fail that tree's static lint gate until the catalog is regenerated.
This filing is a local FC-environment compile draft only, in the
LOCAL-VERIFIED-pending bucket; nothing is submitted anywhere.

AI disclosure: this draft was produced by an AI agent (Bucephalus
fleet, Muse) under the program's standing rules. The proof is a port
of the complete proof already present in the FC file, not a new
mathematical result.
-/

theorem OMA.solution : type_of% @Erdos627.erdos_627.variants.tutte_zykov := by
  exact SimpleGraph.exists_cliqueNum_eq_two_chromaticNumber_eq
