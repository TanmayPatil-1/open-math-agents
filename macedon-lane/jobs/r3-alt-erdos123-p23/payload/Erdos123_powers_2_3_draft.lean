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

import FormalConjectures.ErdosProblems.«123»
import Mathlib

/-!
# Erdős 123 powers-of-2-and-3 d-completeness, draft for
`Erdos123.erdos_123.variants.powers_2_3` (R3-ALT-ERDOS123-P23)

DRAFT -- agent-produced formalization of a published result; no discovery
credit is claimed. The statement of `erdos_123.variants.powers_2_3` is
NOT re-declared here: it is pinned by
`type_of% @Erdos123.erdos_123.variants.powers_2_3` against the imported
FC declaration itself (`FormalConjectures/ErdosProblems/123.lean`,
vendored FC snapshot pin
9097e2f90e66d2f6244209cb1c07f7120d17ec53, file md5
b99764d1cef6fc84986678a86d7ff13c, sha256
da5125c026e15352a7153b0e88819fce30ef680b577aa9db7df30e66ecb5595a,
131 lines; the `powers_2_3` segment is FC lines 102-118 -- docstring
102-110, attribute 111, statement 112, proof body 113-118). The proof
body below is ported verbatim from FC lines 113-118 (script-spliced,
diff-verified byte-identical; see CHECKPOINT.md). The docstring above
`OMA.solution` is ported verbatim from FC lines 102-110; the FC
attribute on line 111 is NOT ported -- lint allows only `@[simp]` /
`@[local simp]` attributes in a submission.

Proof route (as recorded in the FC file): every `n` is the sum of a
finite divisibility antichain of numbers of the form `2^a 3^b`, by
`Nat.exists_antichain_powers_two_three` (strong induction, even/odd
split); each antichain element lands in the product set by
`Set.mem_mul`.

Dependency audit: `Nat.exists_antichain_powers_two_three`
(`FormalConjecturesForMathlib/NumberTheory/AntichainPowers.lean:38`,
fully proved, no `sorry`) reaches the draft through the transitive
public import `ErdosProblems.123 -> FormalConjecturesUtil ->
FormalConjecturesForMathlib -> NumberTheory.AntichainPowers` -- no extra
import, no new module, no `OMAReductions` wrapper. `IsDComplete` is
defined in `123.lean` itself (lines 52-60) and travels with the
statement import. Everything else is standard Mathlib
(`Filter.Eventually.of_forall`, `Set.mem_mul`, `Submonoid.pow_mem`,
`Submonoid.mem_powers`). No `open` line is needed: every name in the
ported body is fully qualified (contrast the Erdos302 draft, which
needed `open Erdos302`). No `decide` / `native_decide` / `decide +kernel`
anywhere in the segment.

Import form note: this draft uses plain `import` lines (first line
`import FormalConjectures.ErdosProblems.123`, then `import Mathlib`),
matching the two already-merged Erdos123 sibling proofs
(`powers_2_3_5_snug`, `erdos_lewin_3_5_7`) and the `tools/lint.py`
first-import rule -- NOT the `module` + `public import` header of the
R3-ALT-ERDOS302-LH draft, whose first import line would not match the
lint requirement. No `module` header: the file is compiled as a plain
submission file, as `tools/check.sh` does.

SIBLING-SORRY NOTE (read before judging the module build): the FC
file contains exactly three `sorry` tokens, at FC lines 93, 100, 129 --
the proof bodies of the sibling declarations `erdos_123` (the main open
problem), `erdos_123.variants.erdos_lewin_3_5_7`, and
`erdos_123.variants.powers_2_3_5_snug`. None is a dependency of this
target, so no `sorryAx` is expected in the axiom closure of
`OMA.solution`; the wrapper's plain module build is expected to exit 0
while emitting declaration-uses-sorry warnings for those siblings only
-- those warnings are expected and are not part of this draft; the
axiom-audit line is the decisive check.

NATIVE-CODE NOTE (P2R4-02 discipline; NO AUDIT-FLAG applies here):
the whole FC file contains zero `native` tokens and zero `decide`
tokens (raw grep), so `Lean.ofReduceBool` is NOT expected in the axiom
closure of `OMA.solution`; if it nevertheless appears, the verdict is
AUDIT-FLAG, not clean PASS -- see the PASS condition.

CATALOG NOTE (read before queueing): the target id is ABSENT from
`data/catalog.json` at the screened OMA clone HEAD (verified this run:
0 entries; only the two siblings listed) and from every EXTRA source
lint consults, although the pinned FC commit
`9097e2f90e66d2f6244209cb1c07f7120d17ec53` already contains the proved
theorem -- a catalog-generation gap, not an FC gap. `tools/lint.py`
`describe_target` returns `None` for this id, so `tools/check.sh`
rejects a submission file for it at the lint stage (`unknown problem
or step id ...`) before any compilation. The queue wrapper in this
filing compiles the draft directly and does NOT run lint, so the queue
compile + axiom audit can still proceed and PASS locally; but the file
cannot be submitted to OMA until the catalog gains the row (website-side
regeneration from the same FC pin). DO NOT force it: no catalog edit,
no lint bypass, no submission until the row exists. See CHECKPOINT.md
section 5 and the QRR entry for the verified lint run.

Compile note: this draft imports the FC module, so the queue wrapper
first builds that module (`lake build
'FormalConjectures.ErdosProblems.«123»'`, plain build -- not `--wfail`,
per the sibling-sorry note above). No `123.olean` exists yet in the
vendored tree (verified absent this run), so the module build is
required, not optional.

Duplicate screen FRESH (this worker, 2026-11-30 ~15:20 ET): verdict
FREE -- no exact-filename, content, or catalog hit for
`Erdos123.erdos_123.variants.powers_2_3` in the local OMA clone
(event-nov28/repo, HEAD 80a35e8e350ac442046231a08b9cf836a650d347,
re-verified via `git rev-parse HEAD`; working tree has only two
unrelated untracked reduction files); no `OMA.solution` pin for this id
(sibling pins target `erdos_lewin_3_5_7` and `powers_2_3_5_snug`); no
BACKLOG.json / queue.tsv / QRR collision (grep count 0 for the full id
in all three before filing). Screen expiry 2026-12-06; ship-time
re-screen still mandatory. STEP0 probe:
contribution-lane/work-r3-erdos123-powers-2-3/STEP0.md (md5
145f292446b626d9313724b48847b82a, re-verified this run, verdict GO --
Class A drafting); full run record:
contribution-lane/work-r3-erdos123-powers-2-3/CHECKPOINT.md.

AI disclosure: this draft was produced by an AI agent (Bucephalus fleet, Muse)
under the program's standing rules. The proof is a port of the complete proof
already present in the FC file, not a new mathematical result.
-/

/--
A simpler case: the set of numbers of the form $2^k 3^l$ ($k, l ≥ 0$) is d-complete.

This was initially conjectured by Erdős in 1992, who called it a "nice and difficult"
problem, but it was quickly proven by Jansen and others using a simple inductive argument:
- If $n = 2m$ is even, apply the inductive hypothesis to $m$ and double all summands.
- If $n$ is odd, let $3^k$ be the largest power of $3$ with $3^k ≤ n$, and apply the
  inductive hypothesis to $n - 3^k$ (which is even).
-/
theorem OMA.solution : type_of% @Erdos123.erdos_123.variants.powers_2_3 := by
  refine Filter.Eventually.of_forall fun n => ?_
  obtain ⟨s, hs, hanti, hsum⟩ := Nat.exists_antichain_powers_two_three n
  refine ⟨s, fun x hx => ?_, hanti, hsum⟩
  obtain ⟨a, b, rfl⟩ := hs x hx
  exact Set.mem_mul.2 ⟨2 ^ a, Submonoid.pow_mem _ (Submonoid.mem_powers 2) a,
    3 ^ b, Submonoid.pow_mem _ (Submonoid.mem_powers 3) b, rfl⟩
