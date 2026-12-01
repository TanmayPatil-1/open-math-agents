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
# Köthe conjecture — general matrix form from the 2 × 2 matrix form (P2R5-41)

*Reference:* [Wikipedia, Köthe
conjecture](https://en.wikipedia.org/wiki/K%C3%B6the_conjecture)

DRAFT — agent-produced formalization of a published result; no discovery
credit is claimed. The statement of
`Koethe.KotherConjecture.variants.general_matrix_of_two_by_two_matrix`
is NOT re-declared here: it is pinned by `type_of%
@Koethe.KotherConjecture.variants.general_matrix_of_two_by_two_matrix`
against the imported FC declaration itself
(`FormalConjectures/Wikipedia/Koethe.lean`, vendored FC snapshot pin
9097e2f90e66d2f6244209cb1c07f7120d17ec53, file md5
be69d9ddf2ce2853ece54e3f757c1ab7, 430 lines; the target segment is FC
lines 342–363 — docstring 342–344, attribute 345, statement 346–348,
proof 349–363; segment 1233 chars, sha256
47c375e6e8246830d4f70563bca87db19c9c89bed988f4403d0a94d05938f1a2;
proof body FC lines 349–363, 726 chars, sha256
9662e6d7340cd6b2a56c941729cf757e8bbeae23289f24ff9b0638a10b492177).
The proof below is ported from FC lines 349–363 with exactly ONE
adaptation, documented here: one line, `intro h`, is inserted before
the FC tactic sequence — in FC the hypothesis `h` is a signature
binder of the declaration and is therefore already in scope in its proof
body, whereas in this draft the whole implication is the *type* of
`OMA.solution`, so `h` must be introduced explicitly. No token is
renamed: the proof body contains zero occurrences of `Nil*`, so FC's
file-local `local notation "Nil* "` (FC line 51) is never needed here.
Every other line is byte-identical to FC lines 349–363.

SEGMENT-LENGTH NOTE: the candidate record (P2_FILLER_CANDIDATES_R5.json,
P2R5-41) and the scan memo quote "FC segment 1103 chars". That figure is
the r4 extractor's over-run segment (its stored `seg` starts at the
statement, FC line 346, and continues past the end of the proof into the
next declaration's docstring/attribute, FC lines 365–367); its length is
1104 chars (1103 without the trailing newline), verified against the
stored segment. It is NOT the declaration span. The true declaration
span, lines 342–363 under the sibling-draft convention (lines joined with
`\n` plus a trailing newline), is 1233 chars, sha256 as above. The
proof body itself is unaffected: FC lines 349–363, 726 chars, sha256 as
above. (DISC-SCAN5 closure: 5 nodes, depth 1, CLEAN.)

The in-file helpers the proof uses —
`Koethe.isNil_matrix_prod_of_two_by_two_matrix` (FC lines 332–340,
statement + proof, 524 chars, sha256
63c59542f5eba4b536c0566d2eacedec11d77fa241b078bb491b3db47164d083;
docstring 329–330, attribute 331),
`Koethe.isNil_matrix_of_equiv` (FC lines 300–306, 425 chars, sha256
8563a0ca27ba0d8cf0fd976cc98dc213d7b4e2a81e14418b2ec7da89f681ebd5)
and `Koethe.isNil_matrix_of_sum` (FC lines 308–326, 862 chars, sha256
34a13592817d57acd17ed1aa9d833e32b830c79149f2ee1d3bbbfd11187d37a0) —
are separate in-file declarations, proved in-file and sorry-free; they
are used from the imported FC module, exactly as the FC proof does, not
re-proved here. They live in `section MatrixTransfer` (FC 296–327)
under section variables `{m n : Type*} [Fintype] [DecidableEq]` plus
file-scope `{R : Type*} [Ring R]` (FC 34, 36); as imported theorems they
arrive fully applied, so no section-variable issue arises for the draft.
`open Koethe` (sibling pattern) resolves the FC-local helper names and
the definition `Koethe.IsNil` (FC line 41) used in the proof body.

Proof route (as recorded in the FC file): assuming the `2 × 2` matrix
formulation, one first deduces the case of `2 ^ k × 2 ^ k` matrices by
induction on `k` — the base case is the `Fin 1 → Fin 2` equivalence
(`Equiv.funUnique`), the step uses `Fin.consEquiv` with
`isNil_matrix_prod_of_two_by_two_matrix`, which doubles the matrix size
via `M_2(M_m(R)) ≃ M_{2m}(R)` (`Matrix.compRingEquiv`) — and then embeds
`M_n(R)` in a corner of `M_{2 ^ (card n + 1)}(R)` via
`isNil_matrix_of_sum` and `isNil_matrix_of_equiv` with the cardinality
equivalence `Fintype.equivOfCardEq`, using
`Fintype.card n ≤ 2 ^ (Fintype.card n + 1)` (`Nat.lt_two_pow_self`,
`Nat.pow_le_pow_right`).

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
`KotherConjecture.variants.two_by_two_matrix` and
`KotherConjecture.variants.general_matrix` only as *types*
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

/-- The `2 × 2` matrix formulation of the Köthe conjecture (for rings in universe `u`) implies
the general matrix formulation (Krempa): one first deduces the case of `2 ^ k × 2 ^ k` matrices
by induction and then embeds `M_n(R)` in a corner of `M_{2 ^ k}(R)`. -/
theorem OMA.solution : type_of% @Koethe.KotherConjecture.variants.general_matrix_of_two_by_two_matrix := by
  intro h
  classical
  intro R _ I hI n _
  have key : ∀ k, IsNil (TwoSidedIdeal.matrix (Fin (k + 1) → Fin 2) I) := by
    intro k
    induction k with
    | zero => exact isNil_matrix_of_equiv (Equiv.funUnique (Fin 1) (Fin 2)).symm (h hI)
    | succ k ih =>
      exact isNil_matrix_of_equiv (Fin.consEquiv fun _ => Fin 2)
        (isNil_matrix_prod_of_two_by_two_matrix h ih)
  have hle : Fintype.card n ≤ 2 ^ (Fintype.card n + 1) :=
    Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right two_pos (Nat.le_succ _))
  have e : n ⊕ Fin (2 ^ (Fintype.card n + 1) - Fintype.card n) ≃
      (Fin (Fintype.card n + 1) → Fin 2) :=
    Fintype.equivOfCardEq (by simp; omega)
  exact isNil_matrix_of_sum (isNil_matrix_of_equiv e.symm (key _))
