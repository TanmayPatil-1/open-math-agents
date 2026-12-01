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

public import FormalConjectures.ErdosProblems.«346»

open Erdos346

/-!
# Erdōs Problem 346 — `f` is not additively complete after removing
infinitely many terms, draft for
`Erdos346.erdos_346.variants.f_not_isAddComplete` (R3-ALT-ERDOS346-F)

*Reference:* [erdosproblems.com/346](https://www.erdosproblems.com/346)

DRAFT — agent-produced formalization of a published result; no discovery
credit is claimed. The statement of `erdos_346.variants.f_not_isAddComplete`
is NOT re-declared here: it is pinned by `type_of%
@Erdos346.erdos_346.variants.f_not_isAddComplete` against the imported FC
declaration itself (`FormalConjectures/ErdosProblems/346.lean`, vendored FC
snapshot pin 9097e2f90e66d2f6244209cb1c07f7120d17ec53, file md5
676877282fd1bb32a7c11f829de78616, sha256
fc64384f3da2f01d624692bacf1957fac937a1348cd1f369d0e203254903612c, 200 lines;
the target segment is FC lines 148–154 — docstring 148–149,
attribute 150, statement 151–152, proof body 153–154). The proof body
below is ported verbatim from FC lines 153–154 (script-spliced,
diff-verified; see CHECKPOINT.md). The draft's `exact` line is FC line 153
with the leading `exact ` prefix; the continuation line is FC line 154
byte-identical (same 4-space indent).

Proof route (as recorded in the FC file): Graham [Gr64d]. One application of
the helper `not_isAddComplete_range_diff_of_sum_range_le` at `n₀ := 4`,
with strict monotonicity from `n₀` on (`f_strictMono`) and the partial-sum
bound (`sum_range_f`, closed by `omega`).

The `open Erdos346` line above is load-bearing, not cosmetic: the ported body
names `erdos_346.variants.f_strictMono` and
`erdos_346.variants.sum_range_f`, which are `Erdos346`-namespaced in the FC
file. The landed sibling proof
`proofs/Erdos346.erdos_346.variants.f_isAddStronglyCompleteNatSeq.lean` uses
exactly this pattern (`open Finset Erdos346`, line 5) to reference the same
two theorems unqualified. No qualification of the body was needed and none
was made — the body is byte-identical to the FC segment (modulo the
`exact ` prefix on its first line).

Dependency audit: `Erdos346.f` (FC line 51), `f_strictMono` (FC lines
129–149, proved in-file), `sum_range_f` (FC lines 110–127, proved
in-file; its own dependency `f_add_two`, FC lines 93–108, likewise
proved in-file), and the helper
`not_isAddComplete_range_diff_of_sum_range_le`
(`FormalConjecturesForMathlib/NumberTheory/AdditivelyComplete.lean:212`,
root namespace, file 0 `sorry`; NOT in `FormalConjecturesUtil` itself —
correction to the R3 memo, verified by the STEP0 probe: the helper reaches
the OMA statement environment through `FormalConjecturesUtil`'s re-export
of `FormalConjecturesForMathlib`, and the landed OMA proof
`proofs/Erdos346.erdos_346.lean` already uses it unqualified at line 1126
with only the single `FormalConjectures.ErdosProblems.«346»`
import). Everything else is standard Mathlib (`Finset.range` sums, `omega`).
No private in-file lemma, no reference to any sorry-bodied sibling.

SIBLING-SORRY NOTE (read before judging the module build): the FC file
contains exactly three `sorry` tokens (raw grep), at FC lines 48, 88 and
198 — the proof bodies of the sibling declarations `erdos_346` (the main
open problem), `erdos_346.variants.f_isAddStronglyCompleteNatSeq` and
`erdos_346.variants.example`. None is a dependency of this target, so no
`sorryAx` is expected in the axiom closure of `OMA.solution`; the wrapper's
plain module build is expected to exit 0 while emitting "declaration uses
'sorry'" warnings for those three siblings only — those warnings are
expected and are not part of this draft; the axiom-audit line is the
decisive check.

NATIVE-CODE NOTE (P2R4-02 discipline): the whole FC file contains zero
`native` tokens (raw grep) — no `native_decide`, no `decide +native`,
no `decide +kernel` anywhere — so `Lean.ofReduceBool` is NOT expected
in the axiom closure of `OMA.solution`. The target's dependency chain does
contain three PLAIN kernel `decide`s: `sum_range_f` (FC line 116, `·
decide`) and `f_strictMono` (FC lines 134 and 140, `by decide` on closed
`Nat.fib` bounds). Plain kernel `decide` introduces no axiom; if
`Lean.ofReduceBool` nevertheless appears in the audit, the verdict is
AUDIT-FLAG, not clean PASS — see the PASS condition.

Compile note: this draft imports the FC module, so the queue wrapper
first builds that module (`lake build
'FormalConjectures.ErdosProblems.«346»'`, plain build — not
`--wfail`, per the sibling-sorry note above). No `346.olean` exists yet in
the vendored tree (verified absent this run), so the module build is
required, not optional.

Duplicate screen FRESH (this worker, 2026-11-30 ~15:20–15:35 ET):
verdict FREE — no exact-filename, content, or catalog hit for
`Erdos346.erdos_346.variants.f_not_isAddComplete` in the local OMA clone
(event-nov28/repo, HEAD 80a35e8e350ac442046231a08b9cf836a650d347,
re-verified via `git rev-parse HEAD`, unchanged from the STEP0 screen);
the three Erdos346 proof files present are the main theorem and two
distinct variants; no `OMA.solution` pin for this id; BACKLOG.json 0 hits,
queue.tsv 0 hits, no prior QRR entry (0 hits before filing). Screen
expiry 2026-12-06; ship-time re-screen still mandatory. STEP0 probe:
contribution-lane/work-r3-erdos346-f-not-isaddcomplete/STEP0.md (md5
1ef242acba1dd89fa29bd61a2a3ed288, re-verified this run; verdict GO —
Class A drafting, direct port); full run record:
contribution-lane/work-r3-erdos346-f-not-isaddcomplete/CHECKPOINT.md.

AI disclosure: this draft was produced by an AI agent (Bucephalus fleet, Muse)
under the program's standing rules. The proof is a port of the complete proof
already present in the FC file, not a new mathematical result.
-/

@[expose] public section

/-- The sequence `f` is not complete whenever infinitely many terms are removed from it, and this
is proved in [Gr64d]. -/
theorem OMA.solution : type_of% @Erdos346.erdos_346.variants.f_not_isAddComplete := by
  intro B h hB
  exact not_isAddComplete_range_diff_of_sum_range_le (n₀ := 4) erdos_346.variants.f_strictMono
    (fun m hm => by have := erdos_346.variants.sum_range_f m (by omega); omega) h hB
