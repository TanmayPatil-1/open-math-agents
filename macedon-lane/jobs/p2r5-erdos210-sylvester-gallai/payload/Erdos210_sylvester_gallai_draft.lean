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

public import FormalConjectures.ErdosProblems.«210»

/-!
# Erdős Problem 210 — draft for `erdos_210.variants.sylvester_gallai` (P2R5-09)

*References:*
 - [erdosproblems.com/210](https://www.erdosproblems.com/210)
 - [Mo51] Motzkin, T. S., *The lines and planes connecting the points of a finite set*.
   Transactions of the American Mathematical Society 70 (1951), 451–464.
 - [KeMo58] Kelly, L. M. and Moser, W. O. J., *On the number of ordinary lines determined by
   n points*. Canadian Journal of Mathematics 10 (1958), 210–219.

DRAFT — agent-produced formalization of a published result; no discovery
credit is claimed. The statement of `erdos_210.variants.sylvester_gallai`
is NOT re-declared here: it is pinned by
`type_of% @Erdos210.erdos_210.variants.sylvester_gallai` against the
imported FC declaration itself
(`FormalConjectures/ErdosProblems/210.lean`, vendored FC snapshot pin
9097e2f90e66d2f6244209cb1c07f7120d17ec53, file md5
683dbc5b2391efa0bca49290be34c0b1, sha256
f9431b77545ea1cd4f67bf05af58967108ad18516b0de227357a8b71390e43a8,
395 lines; the `sylvester_gallai` segment is FC lines 149–154 —
docstring 149, attribute 150, statement 151, proof 152–154). The proof
body below is ported verbatim from FC lines 152–154, introduced after
`intro n hn` under the `type_of%` pin (the FC proof is a tactic block
over the bound binders `{n : ℕ} (hn : 3 ≤ n)`).

The proof is a 3-line assembly over two helpers, both available to this
draft through the import (no separate copy is needed):
 - `Erdos210.le_f_iff` (FC 210.lean lines 138–147; docstring 138,
   attribute 139, statement 140–142, proof 143–147): the infimum `f n`
   is exactly the largest uniform lower bound over all configurations,
   so `1 ≤ f n` reduces to `1 ≤ (ordinaryLines s).card` for every
   noncollinear configuration `s` of cardinality `n`.
 - `EuclideanGeometry.ordinaryLines_nonempty`
   (`FormalConjecturesForMathlib/Geometry/OrdinaryLines.lean` lines
   311–328; file md5 d4f8464dbb129e2a587338b72502feac, 330 lines):
   every noncollinear finite set has an ordinary line — the
   Sylvester–Gallai theorem, proved there over
   `SylvesterGallai.exists_ordinary_line` (same file, lines 214–247).
   `Finset.Nonempty.card_pos` then gives the cardinality bound.

Helper sorry/native audit (comment-stripped, verified 2026-11-30):
the whole dependency segment is sorry-free and native-free.
 - `le_f_iff`'s in-file closure — `f` (FC lines 43–45), `f_le`
   (91–95), `triangle_not_collinear` (97–110),
   `exists_configuration` (112–126), `f_attained` (128–136),
   `le_f_iff` itself (138–147) — contains no placeholder and no
   native-code token.
 - The whole FC 210.lean file contains zero `native` occurrences and
   zero `decide` occurrences, so no `Lean.ofReduceBool` is expected in
   the axiom closure of `OMA.solution` (no AUDIT-FLAG; contrast the
   P2R4-02 filing, whose helpers used native code).
 - `OrdinaryLines.lean` likewise contains zero placeholder/native
   tokens in the whole file.
 - The FC 210.lean file's 8 placeholder tokens are lines 53, 59, 64,
   69, 76, 83, 89, 287 — all in the sibling main/variant declarations
   (`parts.i`, `lower_bound`, `csima_sawyer`, `green_tao`,
   `green_tao_odd`, `even_upper_bound`, `seven`, `parts.ii`), none
   inside this declaration or its helper closure, so no `sorryAx` is
   expected in the axiom audit of `OMA.solution`. The sibling
   declarations are separate targets and are not included here.

Proof route (as recorded in the FC file): the Sylvester–Gallai theorem
states that every finite noncollinear point set determines an ordinary
line; hence every configuration counted by `f` has at least one
ordinary line, and `le_f_iff` lifts that uniform bound to `1 ≤ f n`
for `3 ≤ n`.

Compile note: this draft imports the FC module, so the queue wrapper
first builds that module (`lake build
'FormalConjectures.ErdosProblems.«210»'`, plain build — not `--wfail`,
since the module contains unproved sibling declarations whose
placeholders would fail `--wfail`; a plain build exits 0 with
warnings). No `210.olean` exists yet in the vendored tree, so the
module-build step is required, not optional. The imported module's
placeholder warnings are not part of this draft and do not affect the
axiom audit of `OMA.solution`.

AI disclosure: this draft was produced by an AI agent (Bucephalus fleet, Muse)
under the program's standing rules. The proof is a port of the complete proof
already present in the FC file, not a new mathematical result.
-/

@[expose] public section

open Erdos210 EuclideanGeometry

/-- The Sylvester–Gallai theorem states that $f(n)\geq1$ for $3 \leq n$:
every noncollinear configuration of $n$ points determines at least one
ordinary line. (Erdős Problem 210; Sylvester–Gallai theorem.) -/
theorem OMA.solution : type_of% @Erdos210.erdos_210.variants.sylvester_gallai := by
  intro n hn
  apply (le_f_iff hn).mpr
  intro s _ hs
  exact (ordinaryLines_nonempty hs).card_pos
