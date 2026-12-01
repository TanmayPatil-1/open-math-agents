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

public import FormalConjectures.Wikipedia.Koethe

/-!
# Köthe conjecture — matrix-over-Köthe-radical form from the general-matrix form (P2R5-54)

*Reference:* [Wikipedia, Köthe
conjecture](https://en.wikipedia.org/wiki/K%C3%B6the_conjecture)

DRAFT — agent-produced formalization of a published result; no discovery
credit is claimed. The statement of
`Koethe.KotherConjecture.variants.matrixOver_KotherRadical_of_general_matrix`
is NOT re-declared here: it is pinned by `type_of%
@Koethe.KotherConjecture.variants.matrixOver_KotherRadical_of_general_matrix`
against the imported FC declaration itself
(`FormalConjectures/Wikipedia/Koethe.lean`, vendored FC snapshot pin
9097e2f90e66d2f6244209cb1c07f7120d17ec53, file md5
be69d9ddf2ce2853ece54e3f757c1ab7, 430 lines; the target segment is FC
lines 377–414 — docstring 377–378, attribute 379, statement 380–382,
proof 383–414; segment 1648 chars, sha256
58e25b6fa75df836ebfa29b70a029a3feea9935d3e9ebc48b47668853f45796d;
proof body FC lines 383–414, 1253 chars, sha256
531079d46de946d075e20c76ddf4856e5f0653e300038d34fb781171b58efac4).
The proof below is ported from FC lines 383–414 with exactly two
adaptations, both documented here: (1) one line, `intro h`, is inserted
before the FC tactic sequence — in FC the hypothesis `h` is a signature
binder of the declaration and is therefore already in scope in its proof
body, whereas in this draft the whole implication is the *type* of
`OMA.solution`, so `h` must be introduced explicitly; (2) one token is
renamed at a single site, FC line 395: `Nil* (Matrix n n R)` becomes
`KotheRadical (Matrix n n R)` — FC's `local notation "Nil* "` is
file-local and is not available in an importing module, so the draft
uses the underlying definition `KotheRadical` (in scope via `open
Koethe`). Every other line is byte-identical to FC lines 383–414.

SEGMENT-LENGTH NOTE: the candidate record (P2_FILLER_CANDIDATES_R5.json,
P2R5-54) and the scan memo quote "FC segment 1906 chars". That figure is
the scan extractor's over-run segment (its stored `seg` starts with the
exact FC lines 380–414 and then continues past the end of the proof into
the TODO block, FC lines 416–419, and the Amitsur docstring/attribute,
FC lines 421–425); it is NOT the declaration span. The true declaration
span, lines 377–414 under the sibling-draft convention (lines joined with
`\n` plus a trailing newline), is 1648 chars, sha256 as above. The
proof body itself is unaffected: FC lines 383–414, 1253 chars, sha256 as
above. (DISC-SCAN5 closure: 6 nodes, depth 3, CLEAN.)

The in-file helpers the proof uses — `Koethe.isNil_kotheRadical` (FC
lines 85–102) and, transitively, `Koethe.IsNil.sup` (FC lines 69–82),
`Koethe.isNil_bot` (FC lines 63–65) and `Koethe.IsNil.mono` (FC lines
57–59), plus the definitions `Koethe.IsNil` (FC line 41) and
`Koethe.KotheRadical` (FC line 48) — are separate in-file declarations,
proved in-file and sorry-free; they are used from the imported FC module,
exactly as the FC proof does, not re-proved here.

Proof route (as recorded in the FC file): assuming the general-matrix
formulation, `Mₙ(Nil* R) ⊆ Nil* (Mₙ(R))` by `le_sSup` applied to `h`
at the nil Köthe radical (`isNil_kotheRadical R`). Conversely, every
two-sided ideal of `Matrix n n R` is of the form `Mₙ(J)` by the
matrix-ideal classification `TwoSidedIdeal.equivMatrix`, and that `J`
is nil: for `r ∈ J`, the single-entry matrix `Matrix.single i i r`
lies in `Nil* (Matrix n n R)` (entrywise, by `TwoSidedIdeal.mem_matrix`
and `Matrix.single_apply_of_ne`), hence is nilpotent by
`isNil_kotheRadical` of the matrix ring, and the power computation
`Matrix.single i i r ^ (k+1) = Matrix.single i i (r ^ (k+1))` transfers
nilpotence to `r`. Then `le_sSup hJnil` closes the second inclusion.

SIBLING-SORRY NOTE (read before judging the module build): the FC file
contains exactly six `sorry` tokens (comment-stripped), at FC lines
116, 122, 130, 137, 145 and 428 — the proof bodies of the still-open
formulations `KotheConjecture`,
`KotherConjecture.variants.le_KotherRadical`,
`KotherConjecture.variants.general_matrix`,
`KotherConjecture.variants.two_by_two_matrix`,
`KotherConjecture.variants.matrixOver_KotherRadical` and of
`amitsur_conjecture`. None of them is a helper of this target: the
target's hypothesis and conclusion mention
`KotherConjecture.variants.general_matrix` and
`KotherConjecture.variants.matrixOver_KotherRadical` only as *types*
(via `type_of%`), which contributes no proof dependency, so no `sorryAx`
is expected in the axiom closure of `OMA.solution`. The wrapper's plain
module build is expected to exit 0 while emitting "declaration uses
'sorry'" warnings for those siblings only — those warnings are expected
and are not part of this draft; the axiom-audit line is the decisive
check.

NATIVE-CODE NOTE (P2R4-02 discipline; NO AUDIT-FLAG applies here): the
whole FC file contains zero `native` tokens (comment-stripped) — no
`native_decide`, no `decide +native` — in the target segment, in its
helper closure, or anywhere else, so `Lean.ofReduceBool` is NOT
expected in the axiom closure of `OMA.solution` (if it nevertheless
appears, the verdict is AUDIT-FLAG, not clean PASS — see the wrapper).

Compile note: this draft imports the FC module, so the queue wrapper
first builds that module (`lake build
'FormalConjectures.Wikipedia.Koethe'`, plain build — not `--wfail`, per
the sibling-sorry note above). No `Koethe.olean` exists yet in the
vendored tree, so the module build is required, not optional.

AI disclosure: this draft was produced by an AI agent (Bucephalus fleet, Muse)
under the program's standing rules. The proof is a port of the complete proof
already present in the FC file, not a new mathematical result.
-/

@[expose] public section

open Koethe

/-- The general matrix formulation of the Köthe conjecture implies the formulation in terms of
the Köthe radical of matrix rings. -/
theorem OMA.solution : type_of% @Koethe.KotherConjecture.variants.matrixOver_KotherRadical_of_general_matrix := by
  intro h
  classical
  intro R _ n _
  refine le_antisymm (le_sSup (h (isNil_kotheRadical R) n)) ?_
  intro N hN i j
  have : Nonempty n := ⟨i⟩
  -- Every two-sided ideal of `Matrix n n R` is of the form `M_n(J)`.
  obtain ⟨J, hJ⟩ :
      ∃ J : TwoSidedIdeal R, KotheRadical (Matrix n n R) = TwoSidedIdeal.matrix n J :=
    ⟨TwoSidedIdeal.equivMatrix.symm _,
      ((TwoSidedIdeal.equivMatrix (n := n)).apply_symm_apply _).symm⟩
  have hJnil : IsNil J := by
    intro r hr
    have hmem : Matrix.single i i r ∈ KotheRadical (Matrix n n R) := by
      rw [hJ, TwoSidedIdeal.mem_matrix]
      intro a b
      by_cases hab : i = a ∧ i = b
      · obtain ⟨rfl, rfl⟩ := hab
        simpa using hr
      · rw [Matrix.single_apply_of_ne _ _ _ _ _ hab]
        exact J.zero_mem
    obtain ⟨k, hk⟩ := isNil_kotheRadical (Matrix n n R) _ hmem
    have hpow : ∀ k, Matrix.single i i r ^ (k + 1) = Matrix.single i i (r ^ (k + 1)) := by
      intro k
      induction k with
      | zero => simp
      | succ k ih => rw [pow_succ, ih, Matrix.single_mul_single_same, ← pow_succ]
    refine ⟨k + 1, ?_⟩
    have := congrFun (congrFun (hpow k) i) i
    rw [pow_succ, hk, zero_mul] at this
    simpa using this.symm
  rw [hJ] at hN
  exact TwoSidedIdeal.le_iff.mp (le_sSup hJnil) (hN i j)
