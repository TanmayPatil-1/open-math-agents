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

import FormalConjectures.GreensOpenProblems.«66»
import Mathlib

/-!
# Ben Green's Open Problem 66, trivial bound -- draft for
`Green66.green_66.variants.trivial_bound` (PC1-GREEN66-TB)

DRAFT -- agent-produced formalization of a published result; no discovery
credit is claimed. The statement of `green_66.variants.trivial_bound` is
NOT re-declared here: it is pinned by
`type_of% @Green66.green_66.variants.trivial_bound` against the imported
FC declaration itself (`FormalConjectures/GreensOpenProblems/66.lean`,
vendored FC snapshot pin 9097e2f90e66d2f6244209cb1c07f7120d17ec53, file md5
6edf4ff6163c1321dc615c0e28d837de, sha256
3314d9ff72c489b57434ec24979ac9a87795b20bd7a7ecc8ec7bb135b59cebf6, 79
lines; the `trivial_bound` segment is FC lines 47-77 -- docstring
47-49, attribute line 50, theorem line 51, statement lines 52-54, proof
body lines 55-77). The proof body below is ported verbatim from FC
lines 55-77 (script-spliced, diff-verified byte-identical; see
CHECKPOINT.md). The docstring above `OMA.solution` is ported verbatim
from FC lines 47-49; the FC attribute `@[category research solved,
AMS 11]` (FC line 50) is NOT ported --
lint allows only `@[simp]` / `@[local simp]` attributes in a submission.

Proof route (as recorded in the FC file): witness C = 5; subtract the
greatest square below X, then the greatest square below the remainder
(a = floor of s^2 where s = X^(1/4), b = floor of sqrt (X - a^2));
floor/sqrt estimates via `nlinarith`, closed by `grind`. This is the
explicit a^2 + b^2 construction with floor/sqrt estimates named in the
scan memo. `open Filter` is carried over from the FC file (its line 28)
because the ported body uses `eventually_ge_atTop` unqualified.

Dependency audit: the only in-file dependency is
`Green66.IsSumOfTwoSquares` (FC 66.lean line 33, a plain definition, no
placeholder body), which travels with the statement import. Everything
else is standard Mathlib (`filter_upwards`, `eventually_ge_atTop`,
`Real.one_le_rpow`, `Real.rpow_natCast`, `Real.rpow_mul`, `Nat.floor_le`,
`Nat.lt_floor_add_one`, `Real.sqrt_nonneg`, `Real.sq_sqrt`) and the
tactics `norm_num`, `nlinarith`, `linarith`, `grind`. No FC dependency
of this target is placeholder- or sorry-bodied, so no AUDIT-FLAG
applies here.

SIBLING-SORRY NOTE (read before judging the module build): the FC file
contains exactly one `sorry` token, at FC line 45 -- the proof body of
the sibling parent declaration `green_66` (the open problem itself). It
is NOT a dependency of this target, so no sorryAx is expected in the
axiom closure of `OMA.solution`; the wrapper's plain module build is
expected to exit 0 while emitting a declaration-uses-sorry warning for
that sibling only -- that warning is expected and is not part of this
draft; the axiom-audit line is the decisive check.

NATIVE-CODE NOTE: the whole FC file and this draft contain zero
`native_decide` / `decide` tokens in code, so `Lean.ofReduceBool` is NOT
expected in the axiom closure of `OMA.solution`; if it nevertheless
appears, the verdict is AUDIT-FLAG, not clean PASS -- see the PASS
condition in the queue request.

CATALOG NOTE (read before queueing): the target id is ABSENT from
`data/catalog.json` at the screened OMA clone HEAD (verified fresh this
run: 0 hits for the full id; the only `green_66` catalog entry is the
parent `Green66.green_66`) and from every EXTRA source lint consults,
although the pinned FC commit 9097e2f90e66d2f6244209cb1c07f7120d17ec53
already contains the proved theorem -- a catalog-generation gap, not an
FC gap (first recorded in the R3-ALT-GREEN66-TB STEP0 probe,
contribution-lane/work-r3-green66-trivial-bound/STEP0.md, 2026-11-30).
`tools/lint.py` `describe_target` returns `None` for this id, so
`tools/check.sh` would reject a submission file for it at the lint
stage before any compilation. The queue wrapper in this filing compiles
the draft directly (with a plain module build first, since no 66.olean
exists in the vendored tree) and does NOT run lint, so the queue compile
+ axiom audit can still proceed and PASS locally; but the file cannot
be submitted to OMA until the catalog gains the row. DO NOT force it:
no catalog edit, no lint bypass, no submission until the row exists.
PASS = LOCAL VERIFIED at most.

DISTINCT-TARGET NOTE: this draft is for the direct FC theorem
`Green66.green_66.variants.trivial_bound`. It is NOT the step
`Green66.green_66.R1.H1` (a step in the Erdős #132 tree, drafted
separately at contribution-lane/work-r3-green66-r1h1-route/ as a one-line
term proof through the merged reduction); that file is not a draft of
this target and this file is not a draft of that step.

Duplicate screen FRESH (this worker, 2026-12-01 ~01:06 ET): verdict
FREE -- no exact-filename file for
`Green66.green_66.variants.trivial_bound.lean` in proofs/ + statements/
+ reductions/ of the local OMA clone (event-nov28/repo, HEAD
80a35e8e350ac442046231a08b9cf836a650d347); boundary-adjudicated content
search for the full id returns 0 hits in those trees (the sole
`variants.trivial_bound` fragment hit is a prose comment in
reductions/Green66.green_66.R1.lean line 5 referring to this theorem as
proved upstream -- a use/reference, not a proof file for this id); no
`OMA.solution` pin for this id; throughput/BACKLOG.json 0 hits for
Green66 / green_66 / trivial_bound; no existing draft of this exact
target in any contribution-lane/work-*/ dir (the
work-r3-green66-trivial-bound/ dir holds only the STEP0 probe, no Lean
draft; work-r3-green66-r1h1-route/ drafts the distinct R1.H1 step).
Screen expiry 2026-12-07; ship-time re-screen still mandatory.

AI disclosure: this draft was produced by an AI agent (Bucephalus fleet,
Muse) under the program's standing rules. The proof is a port of the
complete proof already present in the FC file, not a new mathematical
result.
-/

open Filter

/--
Green notes that a well-known, almost trivial argument gives an $O(X^{1/4})$ bound on the left.
-/
theorem OMA.solution : type_of% @Green66.green_66.variants.trivial_bound := by
  -- Subtract the greatest square `u ^ 2` below `X`, then the greatest square `v ^ 2`
  -- below `X - u ^ 2`.
  refine ⟨5, by norm_num, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with X hX
  set s : ℝ := X ^ (1 / 4 : ℝ) with hs
  have hs1 : 1 ≤ s := Real.one_le_rpow hX (by norm_num)
  have hs4 : s ^ 4 = X := by
    rw [hs, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
    norm_num
  obtain ⟨a, ha⟩ : ∃ a : ℕ, a = ⌊s ^ 2⌋₊ := ⟨_, rfl⟩
  have ha1 : (a : ℝ) ≤ s ^ 2 := ha ▸ Nat.floor_le (by nlinarith)
  have ha0 : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  set r : ℝ := X - (a : ℝ) ^ 2 with hr
  have hr0 : 0 ≤ r := by nlinarith
  obtain ⟨b, hb⟩ : ∃ b : ℕ, b = ⌊Real.sqrt r⌋₊ := ⟨_, rfl⟩
  have hbr : (b : ℝ) ^ 2 ≤ r := by
    nlinarith [Real.sqrt_nonneg r, Real.sq_sqrt hr0, hb ▸ Nat.floor_le (Real.sqrt_nonneg r)]
  have hrb : r < ((b : ℝ) + 1) ^ 2 := by
    nlinarith [Real.sqrt_nonneg r, Real.sq_sqrt hr0, hb ▸ Nat.lt_floor_add_one _]
  have hb3 : (b : ℝ) < 2 * s := by
    suffices (s ^ 2 - a) * (s ^ 2 + a) < 1 * (s ^ 2 + a) by nlinarith
    exact mul_lt_mul_of_pos_right (by linarith [ha ▸ Nat.lt_floor_add_one _]) (by nlinarith)
  refine ⟨a ^ 2 + b ^ 2, ⟨a, b, rfl⟩, ?_, ?_⟩ <;> grind
