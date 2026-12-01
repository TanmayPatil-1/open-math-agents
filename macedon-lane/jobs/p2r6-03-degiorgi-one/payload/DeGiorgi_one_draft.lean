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

public import FormalConjectures.Paper.DeGiorgi

/-!
# De Giorgi's conjecture in dimension one, draft for
`DeGiorgi.DeGiorgi_one` (P2R6-03)

*References:*
- The FC file's own "Existing results" section: "The case $n = 1$
  trivially holds ($u$ is injective since $∂_1 u > 0$)."
- Ghoussoub and Gui (1998), https://doi.org/10.1007/s002080050196
  (the $n = 2$ case — a sibling declaration, not this target).
- Ambrosio and Cabré (2000), https://doi.org/10.1090/S0894-0347-00-00345-3
  (the $n = 3$ case — a sibling declaration, not this target).

DRAFT — agent-produced formalization of a published result; no discovery
credit is claimed. The statement of `DeGiorgi_one` is NOT re-declared
here: it is pinned by `type_of% @DeGiorgi.DeGiorgi_one` against the
imported FC declaration itself (`FormalConjectures/Paper/DeGiorgi.lean`,
vendored FC snapshot pin
9097e2f90e66d2f6244209cb1c07f7120d17ec53, file md5
8a00edc84ffa86d9abd16e65c6d070ba, sha256
95580d41b9d9c350d7e1985d28d4a9e562faa8221ce246bccdea2efbd174321f,
173 lines; the `DeGiorgi_one` segment is FC lines 104–122 — docstring
104–106, attribute 107, statement 108, proof 109–122). The proof
body below is ported verbatim from FC lines 109–122 (script-spliced,
diff-verified byte-identical).

Proof route (as recorded in the FC file): in dimension $n = 1$,
$∂_1 u > 0$ everywhere makes $u$ strictly monotone hence injective, so
each level set $u⁻¹' \{y\}$ is a singleton $\{x\}$; `affineSpan ℝ {x}`
is a point, whose direction has finrank $0 = 1 - 1$. Formally:
`strictMono_of_deriv_pos` gives injectivity of $u$ along the line
`EuclideanSpace.single 0`, `preimage_image_eq` identifies the level
set with the singleton, and `simp [direction_affineSpan]` closes the
finrank goal. The `IsBoundedSolution` hypothesis `hu_sol` is introduced
but never used — the $n = 1$ argument needs only monotonicity from
`hu_deriv`; the body is kept byte-identical (see unused-variable note
below).

Helper audit (comment-stripped, whole dependency segment): the target
proof body (FC 109–122) contains zero `sorry` / `admit` tokens, zero
`native_decide` tokens and zero `decide` tokens at all, and the target
has no FC-defined helpers (closure 1 node, depth 0 per DISC-SCAN6) —
all definitions (`DeGiorgi_conclusion`, `IsBoundedSolution`,
`HasPositiveDeriv`, `HasHyperplaneLevelSets`) are used from the
imported FC module, exactly as the FC proof does; none is re-proved
here. The whole FC file contains zero `native_decide` / `admit` /
`axiom` tokens and zero `decide` tokens at all — so NO AUDIT-FLAG
applies: `#print axioms OMA.solution` is expected to list only
`propext` / `Classical.choice` / `Quot.sound`, with no
`Lean.ofReduceBool` and no `sorryAx` from the dependency closure.

SIBLING-SORRY NOTE (read before judging the module build): the FC
file contains exactly nine `sorry` tokens (comment-stripped), at FC
lines 95, 102, 129, 136, 143, 150, 157, 164, 171 — the proof bodies of
the SIBLING declarations `DeGiorgi_le_eight`, `DeGiorgi_ge_nine`,
`DeGiorgi_two`, `DeGiorgi_three`, `DeGiorgi_four`, `DeGiorgi_five`,
`DeGiorgi_six`, `DeGiorgi_seven` and `DeGiorgi_eight`. None is a
dependency of this target, so none contributes `sorryAx` to
`OMA.solution`; the wrapper's plain module build is expected to exit
0 while emitting "declaration uses 'sorry'" warnings for those
siblings only — those warnings are expected and are not part of this
draft; the axiom-audit line is the decisive check.

UNUSED-VARIABLE NOTE: `hu_sol` is unused in the proof body. Under a
plain (non-`--wfail`) build this is at most a linter warning, not an
error, so the body is kept byte-identical to the FC proof. If the
queue log ever shows this promoted to an error, the repair is a
proof-internal rename (e.g. `_hu_sol`) — the statement is untouched.

Compile note: this draft imports the FC module, so the queue wrapper
first builds that module (`lake build
'FormalConjectures.Paper.DeGiorgi'`, plain build — not `--wfail`,
per the sibling-sorry note above). No `DeGiorgi.olean` exists yet in
the vendored tree, so the module build is required, not optional.

AI disclosure: this draft was produced by an AI agent (Bucephalus fleet, Muse)
under the program's standing rules. The proof is a port of the complete proof
already present in the FC file, not a new mathematical result.
-/

@[expose] public section

open ContDiff Set InnerProductSpace MeasureTheory EuclideanGeometry
open scoped Laplacian

/--
De Giorgi's conjecture trivially holds in dimension $n = 1$.
-/
theorem OMA.solution : type_of% @DeGiorgi.DeGiorgi_one := by
  intro u ⟨hu_sol, hu_deriv⟩ y hy
  obtain ⟨x, rfl⟩ := Set.mem_range.mp hy
  refine ⟨affineSpan ℝ {x}, ?_, ?_⟩
  · rw [AffineSubspace.coe_affineSpan_singleton, ← image_singleton]
    apply preimage_image_eq
    refine .of_comp_right (g := fun t ↦ EuclideanSpace.single 0 t) ?_ ?_
    · refine (strictMono_of_deriv_pos fun t ↦ ?_).injective
      specialize hu_deriv <| EuclideanSpace.single 0 t
      rw [(by simp : t = t + 0), ← deriv_comp_const_add, Function.comp_def]
      unfold lineDeriv at hu_deriv
      convert hu_deriv
      aesop
    · exact fun t ↦ ⟨t 0, by ext; simp; grind⟩
  · simp [direction_affineSpan]
