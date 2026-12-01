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

public import FormalConjectures.ErdosProblems.«423»

/-!
# Erdős 423 nondecreasing gap, draft for
`Erdos423.erdos_423.variants.nondecreasing` (R3-ALT-ERDOS423-ND)

DRAFT — agent-produced formalization of a published result; no discovery
credit is claimed. The statement of `erdos_423.variants.nondecreasing` is
NOT re-declared here: it is pinned by
`type_of% @Erdos423.erdos_423.variants.nondecreasing` against the imported
FC declaration itself (`FormalConjectures/ErdosProblems/423.lean`,
vendored FC snapshot pin
9097e2f90e66d2f6244209cb1c07f7120d17ec53, file md5
d0ccc93033c7d9d101f817fff163dd76, sha256
de759a5ecce6be862d9e22869cad78217f004ebd5d81af177206dfda242e4231,
311 lines; the `nondecreasing` segment is FC lines 115–142 — docstring
115–117, statement 119–121, proof body 122–142). The proof body below is
ported verbatim from FC lines 122–142 (script-spliced, diff-verified
byte-identical; see CHECKPOINT.md).

LINE-NUMBER CORRECTION to STEP0.md: STEP0 recorded the segment as
"lines 119–146 (statement lines 119–121; proof body lines 122–146,
closing `omega`; next declaration `unbounded` line 148)". The ground
truth, re-verified this run by `sed -n`, is the closing `omega` at FC
line 142, blank line 143, the `unbounded` docstring at 144–146,
attribute 147, next theorem 148. The segment is FC lines 115–142.
The GO verdict is unaffected: the file's five `sorry`s sit at FC lines
113, 151, 160, 299, 309 — all outside 115–142 — and the segment itself
is sorry-free.

Proof route (as recorded in the FC file): short Hofstadter-sequence
induction — a `step` lemma (`a k + 1 ≤ a (k + 1)` from the defining
minimality clause) plus a `ge` lemma (`k ≤ a k`), closed by
`Nat.le_induction` + `omega`.

Dependency audit: `Erdos423.IsHofstadterSeq` (FC line 55) and
`Erdos423.IsConsecutiveBlockSum` (FC line 48) come from the imported FC
module; everything else is standard Mathlib (`Nat.lt_or_ge`,
`Nat.eq_zero_or_pos`, `Nat.le_induction`, `omega`, `simp` / `simpa`).
The ported body references no FC name directly — it works only through
the destructured hypothesis `⟨ha1, ha2, hk⟩` — so no `open Erdos423`
line is needed. No `FormalConjecturesForMathlib` helper, no private
in-file lemma, no `decide` / `native_decide` anywhere in the segment
(the file's eleven `decide` uses sit at FC lines 69–100, inside the
`a3`/`a4` test proofs, outside the segment and not dependencies of it).

SIBLING-SORRY NOTE (read before judging the module build): the FC
file contains exactly five `sorry` tokens, at FC lines 113, 151, 160,
299, 309 — the proof bodies of the sibling declarations `erdos_423`
(113), `unbounded` (151), `infinite_complement` (160), `upper_bound`
(299), `lower_bound` (309). None is a dependency of this target, so no
`sorryAx` is expected in the axiom closure of `OMA.solution`; the
wrapper's plain module build is expected to exit 0 while emitting
"declaration uses 'sorry'" warnings for those siblings only — those
warnings are expected and are not part of this draft; the axiom-audit
line is the decisive check.

NATIVE-CODE NOTE (P2R4-02 discipline; NO AUDIT-FLAG applies here):
the whole FC file contains zero `native` tokens (raw grep) and the
segment contains zero `decide` tokens, so `Lean.ofReduceBool` is NOT
expected in the axiom closure of `OMA.solution`; if it nevertheless
appears, the verdict is AUDIT-FLAG, not clean PASS — see the PASS
condition.

Compile note: this draft imports the FC module, so the queue wrapper
first builds that module (`lake build
'FormalConjectures.ErdosProblems.«423»'`, plain build — not `--wfail`,
per the sibling-sorry note above). No `423.olean` exists yet in the
vendored tree (verified absent this run), so the module build is
required, not optional.

Duplicate screen FRESH (this worker, 2026-11-30 ~14:47–14:50 ET):
verdict FREE — no exact-filename, content, or catalog hit for
`Erdos423.erdos_423.variants.nondecreasing` in the local OMA clone
(event-nov28/repo, HEAD 80a35e8e350ac442046231a08b9cf836a650d347,
re-verified via `git rev-parse HEAD`; working tree has only two
unrelated untracked reduction files); no `OMA.solution` pin for this
id (sibling pins target `infinite_complement`, `lower_bound`,
`unbounded`, `upper_bound` variants); no BACKLOG.json / queue.tsv /
QRR collision (grep count 0 for the full id in all three before
filing). Screen expiry 2026-12-06; ship-time re-screen still
mandatory. STEP0 probe:
contribution-lane/work-r3-erdos423-nondecreasing/STEP0.md (verdict GO —
Class A drafting, direct port); full run record:
contribution-lane/work-r3-erdos423-nondecreasing/CHECKPOINT.md.

AI disclosure: this draft was produced by an AI agent (Bucephalus fleet, Muse)
under the program's standing rules. The proof is a port of the complete proof
already present in the FC file, not a new mathematical result.
-/

@[expose] public section

/--
Bolan and Tang [Ta26] independently proved that $a_n-n$ is nondecreasing.
-/
theorem OMA.solution : type_of% @Erdos423.erdos_423.variants.nondecreasing := by
  intro a ⟨ha1, ha2, hk⟩ n m hn hnm
  have step : ∀ k, 1 ≤ k → a k + 1 ≤ a (k + 1) := by
    intro k hk1
    rcases Nat.lt_or_ge k 2 with h | h
    · obtain rfl : k = 1 := by omega
      rw [ha1, ha2]
    · simpa using (hk (k + 1) (by omega)).2.1
  have ge : ∀ k, 1 ≤ k → k ≤ a k := by
    intro k hk1
    induction k with
    | zero => omega
    | succ j ih =>
      rcases Nat.eq_zero_or_pos j with rfl | hj
      · simp [ha1]
      · have := step j hj; have := ih hj; omega
  induction m, hnm using Nat.le_induction with
  | base => exact le_rfl
  | succ m hnm ih =>
    have h1 := step m (by omega)
    have h2 := ge m (by omega)
    omega
