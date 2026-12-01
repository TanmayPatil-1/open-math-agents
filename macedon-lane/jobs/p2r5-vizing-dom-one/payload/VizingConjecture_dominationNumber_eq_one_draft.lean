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

public import FormalConjectures.Wikipedia.VizingConjecture

/-!
# Vizing's conjecture — the `γ(H) = 1` case, draft for
`vizing_conjecture.variants.dominationNumber_eq_one` (P2R5-33)

*References:*
* [Wikipedia](https://en.wikipedia.org/wiki/Vizing%27s_conjecture)
* [Vi68] Vizing, V. G. (1968). "Some unsolved problems in graph theory."
  *Uspekhi Mat. Nauk* 23, pp. 117--134.
* [BDGHHKR12] Brešar, B., Dorbec, P., Goddard, W., Hartnell, B. L., Henning, M. A., Klavžar, S.
  and Rall, D. F. (2012). "Vizing's conjecture: a survey and recent results."
  *J. Graph Theory* 69, pp. 46--76.

DRAFT — agent-produced formalization of a published result; no discovery
credit is claimed. The statement of
`vizing_conjecture.variants.dominationNumber_eq_one` is NOT re-declared
here: it is pinned by `type_of%
@VizingConjecture.vizing_conjecture.variants.dominationNumber_eq_one`
against the imported FC declaration itself
(`FormalConjectures/Wikipedia/VizingConjecture.lean`, vendored FC
snapshot pin 9097e2f90e66d2f6244209cb1c07f7120d17ec53, file md5
0cfd8f493e2f682eee059b473b655185, 111 lines; the
`dominationNumber_eq_one` segment is FC lines 88–109 — docstring
88–95, attribute 96, statement 97–100, proof 101–109). The proof body
below is ported verbatim from FC lines 101–109 (script-spliced,
diff-verified byte-identical). The target needs NO in-file helpers
(DISC-SCAN5 closure: 1 node, depth 0, CLEAN): its two named lemmas
(`dominationNumber_le_of_isDominating` and
`dominationNumber_le_dominationNumber_boxProd`) come from the imported
libraries, exactly as the FC proof uses them.

Proof route (as recorded in the FC file): if `γ(H) = 1` then `β` is
nonempty — the empty graph has `γ = 0`, via
`dominationNumber_le_of_isDominating` at the empty dominating set and
`omega` — so after rewriting `hH` and `mul_one`, Vizing's inequality
reduces to the projection bound
`dominationNumber_le_dominationNumber_boxProd`.

SIBLING-SORRY NOTE (read before judging the module build): the FC file
contains exactly three `sorry` tokens (comment-stripped), at FC lines
53, 69 and 86 — the proof bodies of the SIBLING declarations
`vizing_conjecture` (the open parent conjecture),
`vizing_conjecture.variants.clark_suen` and
`vizing_conjecture.variants.suen_tarr`. None of them is a helper of
`dominationNumber_eq_one`, so none contributes `sorryAx` to
`OMA.solution`; the wrapper's plain module build is expected to exit 0
while emitting "declaration uses 'sorry'" warnings for those siblings
only — those warnings are expected and are not part of this draft; the
axiom-audit line is the decisive check.

NATIVE-CODE NOTE (P2R4-02 discipline; NO AUDIT-FLAG applies here): the
whole FC file contains zero `native` tokens (comment-stripped) — no
`native_decide`, no `decide +native` — in the target segment or
anywhere else, and the target proof uses no `decide` at all, so
`Lean.ofReduceBool` is NOT expected in the axiom closure of
`OMA.solution` (if it nevertheless appears, the verdict is AUDIT-FLAG,
not clean PASS — see the wrapper's PASS condition).

Compile note: this draft imports the FC module, so the queue wrapper
first builds that module (`lake build
'FormalConjectures.Wikipedia.VizingConjecture'`, plain build — not
`--wfail`, per the sibling-sorry note above). No
`VizingConjecture.olean` exists yet in the vendored tree, so the module
build is required, not optional.

AI disclosure: this draft was produced by an AI agent (Bucephalus fleet, Muse)
under the program's standing rules. The proof is a port of the complete proof
already present in the FC file, not a new mathematical result.
-/

@[expose] public section

open SimpleGraph

/-- **Vizing's conjecture when `γ(H) = 1`.**

If `H` has a dominating vertex, so that $\gamma(H) = 1$, then Vizing's inequality reduces to
$\gamma(G) \le \gamma(G \,\square\, H)$, which is the projection bound
`dominationNumber_le_dominationNumber_boxProd`. This is the simplest of the known cases of the
conjecture (see [BDGHHKR12]).
-/
theorem OMA.solution : type_of% @VizingConjecture.vizing_conjecture.variants.dominationNumber_eq_one := by
  -- `γ(H) = 1` forces `H` to have a vertex: the empty graph has `γ = 0`.
  have hne : Nonempty β := by
    by_contra h
    rw [not_nonempty_iff] at h
    have : H.dominationNumber = 0 :=
      Nat.le_zero.mp (dominationNumber_le_of_isDominating H ∅ (fun v => (IsEmpty.false v).elim))
    omega
  rw [hH, mul_one]
  exact dominationNumber_le_dominationNumber_boxProd G H
