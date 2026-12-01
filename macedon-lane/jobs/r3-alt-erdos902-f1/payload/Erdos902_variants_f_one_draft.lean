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

public import FormalConjectures.ErdosProblems.«902»

/-!
# Erdős 902 f_one, draft for
`Erdos902.erdos_902.variants.f_one` (R3-ALT-ERDOS902-F1)

DRAFT — agent-produced formalization; no discovery credit is claimed.
The statement of `erdos_902.variants.f_one` is NOT re-declared here: it
is pinned by `type_of% @Erdos902.erdos_902.variants.f_one` against the
imported FC declaration itself
(`FormalConjectures/ErdosProblems/902.lean`, vendored FC snapshot pin
9097e2f90e66d2f6244209cb1c07f7120d17ec53, file md5
9a98ed712d43df937552b5dbe7c374a6, sha256
28d16aaaec2a87aacdb5ba8b554ac799b3b6e168a1a1ff9a80431058fcb757e8,
176 lines; the `f_one` segment is FC lines 93–122 — docstring 93–97,
attribute 98, statement 99, proof body 100–122). The proof body below is
ported verbatim from FC lines 100–122 (script-spliced, diff-verified
byte-identical; see CHECKPOINT.md).

LINE-NUMBER CORRECTIONS to STEP0.md (verdict unaffected): STEP0
recorded the segment as "lines 99–128 (statement line 99; proof body
through line 128; next declaration `f_two` line 130)". Ground truth,
re-verified this run by `sed -n` / `grep -n`: the proof body closes at
FC line 122 (`exact h (hx1 1 (by simp))`), blank line 123, the `f_two`
docstring at 124–128, attribute 129, next theorem 130. The segment is
FC lines 93–122. STEP0 also recorded the `f_one_le` helper as "lines
55–66"; ground truth is statement 55, body 56–62, blank 63, the
`f_two_le` docstring at 64–65, attribute 66. The GO verdict is
unaffected: the file's seven `sorry`s sit at FC lines 82, 91, 131, 141,
153, 163, 174 — all outside 93–122 — and the segment itself is
sorry-free.

Proof route (as recorded in the FC file): `le_antisymm` — the upper
bound is the proved in-file helper `f_one_le` (the cyclic tournament on
three vertices has property $S_1$); the lower bound is a case analysis
over `m ∈ {1, 2}` (`interval_cases` after `by_contra!`): `m = 1` is the
subsingleton argument, `m = 2` the tournament argument (the two cases of
`G.Adj 0 1`).

Dependency audit: `Erdos902.f` (FC line 49), `Erdos902.HasPropertyS`
(FC line 42), `Erdos902.f_one_le` (FC lines 55–62, proved) come from the
imported FC module; everything else is standard Mathlib / core tactics
(`le_antisymm`, `le_csInf`, `by_contra!`, `interval_cases`, `fin_cases`,
`simp`, `simp_all`, `norm_num`, `Finset.card_eq_one`,
`Finset.mem_singleton`, `Subsingleton.elim`, kernel `decide` on `Fin 3`
propositions). The ported body references exactly one FC name directly
— bare `f_one_le` (FC line 100) — so one `open Erdos902` line is needed
(the `f_two` sibling in-tree already uses `open Erdos902 Finset`;
contrast the R3-ALT-ERDOS602-DISJ / R3-ALT-ERDOS423-ND drafts, which
needed no `open`). No `FormalConjecturesForMathlib` helper, no private
in-file lemma.

SIBLING-SORRY NOTE (read before judging the module build): the FC
file contains exactly seven `sorry` tokens, at FC lines 82, 91, 131,
141, 153, 163, 174 — the `answer` placeholder (82), the main open
problem `erdos_902` (91), and the sibling variants `f_two` (131),
`erdos_lower` (141), `erdos_upper` (153), `szekeres_f_three` (163),
`szekeres_lower` (174). None is a dependency of this target, so no
`sorryAx` is expected in the axiom closure of `OMA.solution`; the
wrapper's plain module build is expected to exit 0 while emitting
"declaration uses 'sorry'" warnings for those siblings only — those
warnings are expected and are not part of this draft; the axiom-audit
line is the decisive check.

NATIVE-CODE NOTE (P2R4-02 discipline): the target segment contains
plain kernel `decide`s (FC lines 101 (×2), 104, 113 — `(by decide)`
closing small `Fin 3` checks; the `f_one_le` helper itself uses
`by decide` at FC lines 56 (×2) and 59). The whole FC file contains
zero `native` tokens (raw grep) — no `native_decide`, no
`decide +native`, no `decide +kernel` — so `Lean.ofReduceBool` is NOT
expected in the axiom closure of `OMA.solution`; if it nevertheless
appears, the verdict is AUDIT-FLAG, not clean PASS — see the PASS
condition. The `decide`s here are the same pattern the lane already
treats as Class A (cf. R2-A9 `Erdos647.erdos_647.variants.twenty_four`,
`decide` over Fin 24; and the in-tree `f_two` sibling, which elaborates
`decide` over `Fin 7`).

Compile note: this draft imports the FC module, so the queue wrapper
first builds that module (`lake build
'FormalConjectures.ErdosProblems.«902»'`, plain build — not `--wfail`,
per the sibling-sorry note above). No `902.olean` exists yet in the
vendored tree (verified absent this run), so the module build is
required, not optional.

Duplicate screen FRESH (this worker, 2026-11-30 ~15:20–15:35 ET):
verdict FREE — no exact-filename, content, or catalog hit for
`Erdos902.erdos_902.variants.f_one` in the local OMA clone
(event-nov28/repo, HEAD 80a35e8e350ac442046231a08b9cf836a650d347,
re-verified via `git rev-parse HEAD`; working tree has only two
unrelated untracked reduction files); no `OMA.solution` pin for this
id (sibling pins target `erdos_lower`, `erdos_upper`, `f_two`,
`szekeres_f_three` + `.R1.H1`/`.R1.H2`, `szekeres_lower`); no
BACKLOG.json / queue.tsv / QRR collision (grep count 0 for the full id
in all three before filing). Screen expiry 2026-12-06; ship-time
re-screen still mandatory. STEP0 probe:
contribution-lane/work-r3-erdos902-f-one/STEP0.md (md5
c70aaeaba59fc3e475a30c0b74389c6b, re-verified this run; verdict GO —
Class A drafting, direct port); full run record:
contribution-lane/work-r3-erdos902-f-one/CHECKPOINT.md.

AI disclosure: this draft was produced by an AI agent (Bucephalus fleet, Muse)
under the program's standing rules. The proof is a port of the complete proof
already present in the FC file, not a new mathematical result.
-/

@[expose] public section

open Erdos902

/--
It is easy to check that $f(1)=3$ and $f(2)=7$.

This is the statement for $f(1)$.
-/
theorem OMA.solution : type_of% @Erdos902.erdos_902.variants.f_one := by
  refine le_antisymm f_one_le (le_csInf ⟨3, ?_⟩ ?_)
  · refine ⟨by norm_num, ⟨fun a b => b = a + 1⟩, ⟨by decide, by decide⟩, ?_⟩
    intro E hE
    obtain ⟨a, rfl⟩ := Finset.card_eq_one.1 hE
    have key : ∀ a : Fin 3, a + 2 ≠ a ∧ a = a + 2 + 1 := by decide
    refine ⟨a + 2, by simp [(key a).1], fun e he => ?_⟩
    rw [Finset.mem_singleton.1 he]
    exact (key a).2
  · rintro m ⟨hm, G, hG, hS⟩
    by_contra! hm3
    interval_cases m
    · obtain ⟨x, hx, -⟩ := hS {0} rfl
      exact hx (by simp [Subsingleton.elim x 0])
    · have h01 := hG.2 0 1 (by decide)
      by_cases h : G.Adj 0 1
      · obtain ⟨x, hx, hx0⟩ := hS {0} rfl
        have hx1 : x = 1 := by fin_cases x <;> simp_all
        subst hx1
        exact h01.1 h (hx0 0 (by simp))
      · obtain ⟨x, hx, hx1⟩ := hS {1} rfl
        have hx0 : x = 0 := by fin_cases x <;> simp_all
        subst hx0
        exact h (hx1 1 (by simp))
