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

public import FormalConjectures.ErdosProblems.«867»

/-!
# Erdős Problem 867 — plain lower_bound variant, draft for
`Erdos867.erdos_867.variants.lower_bound` (R3-ALT-ERDOS867-LB)

*Reference:* [erdosproblems.com/867](https://www.erdosproblems.com/867)

DRAFT — agent-produced formalization of a published result; no discovery
credit is claimed. The statement of `erdos_867.variants.lower_bound` is NOT
re-declared here: it is pinned by `type_of%
@Erdos867.erdos_867.variants.lower_bound` against the imported FC declaration
itself (`FormalConjectures/ErdosProblems/867.lean`, vendored FC snapshot pin
9097e2f90e66d2f6244209cb1c07f7120d17ec53, file md5
c46e180469d53b8d8c6dba21b182d28a, sha256
cd130052a4b570f3596cc11cf6c58cac9ca200365cacc6ac8f4e84cd7ac0fdc9, 136 lines;
the `lower_bound` segment is FC lines 62-92 — docstring 62-64, attribute 65,
statement 66-68, proof comment 69, proof body 70-92). The proof body below is
ported verbatim from FC lines 69-92 (script-spliced, diff-verified
byte-identical; see CHECKPOINT.md). ZERO token changes: the body contains no
bare reference to a namespace member (`ConsecutiveSumFree` occurs only in the
pinned statement line, FC line 67, which is not ported), so no qualification
was needed and no `open` line is needed — contrast the P2R5-43 disproof draft,
which needed one `Erdos602.HasPropertyB` qualification.

Proof route (as recorded in the FC file): take `A = (N/2, N]`, i.e.
`Finset.Icc (N / 2 + 1) N`, with witness `C = 0`. Any two elements of the
interval already sum to more than `N`, so no consecutive block of `≥ 2`
elements of `A` can sum back into `A`; and `|A| = N - N/2 ≥ N/2`.

Dependency audit: `Erdos867.ConsecutiveSumFree` (FC lines 41-42) comes from
the imported FC module; everything else is standard Mathlib
(`Finset.card_nsmul_le_sum`, `omega`, `simp`, `push_cast`, `linarith`,
`exact_mod_cast`, `Nat.card_Icc`). No `FormalConjecturesForMathlib` helper,
no private in-file lemma, no reference to any sorry-bodied sibling — the
proof does not use the main theorem (FC line 60) or any of the sorry
variants (`adenwalla` line 103, `freud` line 112,
`coppersmith_phillips_lower_bound` line 123,
`coppersmith_phillips_upper_bound` line 134).

SIBLING-SORRY NOTE (read before judging the module build): the FC file
contains exactly five `sorry` tokens (raw grep), at FC lines 60, 103, 112,
123 and 134 — the proof bodies of the sibling declarations `erdos_867` (the
main open problem) and the four sorry variants listed above. None is a
dependency of this target, so no `sorryAx` is expected in the axiom closure
of `OMA.solution`; the wrapper's plain module build is expected to exit 0
while emitting "declaration uses 'sorry'" warnings for those five siblings
only — those warnings are expected and are not part of this draft; the
axiom-audit line is the decisive check.

NATIVE-CODE NOTE (P2R4-02 discipline; NO AUDIT-FLAG applies here): the
whole FC file contains zero `decide` tokens and zero `native` tokens (raw
grep) — no `native_decide`, no `decide +native`, no `decide +kernel`
anywhere — so `Lean.ofReduceBool` is NOT expected in the axiom closure of
`OMA.solution`. If it nevertheless appears in the audit, the verdict is
AUDIT-FLAG, not clean PASS — see the PASS condition.

Compile note: this draft imports the FC module, so the queue wrapper
first builds that module (`lake build
'FormalConjectures.ErdosProblems.«867»'`, plain build — not `--wfail`,
per the sibling-sorry note above). No `867.olean` exists yet in the
vendored tree (verified absent this run), so the module build is
required, not optional.

Duplicate screen FRESH (this worker, 2026-11-30 ~15:20-15:35 ET):
verdict FREE — no exact-filename, content, or catalog hit for
`Erdos867.erdos_867.variants.lower_bound` in the local OMA clone
(event-nov28/repo, HEAD 80a35e8e350ac442046231a08b9cf836a650d347,
re-verified by reading `.git/refs/heads/main` directly, unchanged from
the STEP0 screen); only Erdos867 proof files present are the three distinct
sibling variants (`freud`, `coppersmith_phillips_lower_bound`,
`coppersmith_phillips_upper_bound`); no `OMA.solution` pin for this id
(the 75 `variants.lower_bound` hits in `proofs/` are other problems'
lower-bound variants — the sole `867` hit among them is a PR-number
reference, "PR #11867", in an Erdos241 file); no BACKLOG.json /
queue.tsv / QRR collision (0 hits for the target and for `Erdos867`
generally in all three before filing); the sole contribution-lane mention
is this work dir itself. Screen expiry 2026-12-06; ship-time re-screen
still mandatory. STEP0 probe:
contribution-lane/work-r3-erdos867-lower-bound/STEP0.md (md5
75ba2dfffa16ff0322e9c6e48211ee32, re-verified this run; verdict GO —
Class A drafting, direct port); full run record:
contribution-lane/work-r3-erdos867-lower-bound/CHECKPOINT.md.

AI disclosure: this draft was produced by an AI agent (Bucephalus fleet, Muse)
under the program's standing rules. The proof is a port of the complete proof
already present in the FC file, not a new mathematical result.
-/

@[expose] public section

/--
Taking $A=(N/2,N]\cap \mathbb{N}$ shows $\lvert A\rvert \geq N/2-O(1)$ is possible.
-/
theorem OMA.solution : type_of% @Erdos867.erdos_867.variants.lower_bound := by
  -- Take `A = (N/2, N]`: any two of its elements already sum to more than `N`.
  refine ⟨0, fun N => ⟨Finset.Icc (N / 2 + 1) N, ?_, ?_, ?_⟩⟩
  · intro x hx
    simp only [Finset.mem_Icc] at hx ⊢
    omega
  · intro m n hcard hmem
    set T := Finset.Icc m n ∩ Finset.Icc (N / 2 + 1) N with hT
    have hlow : ∀ x ∈ T, N / 2 + 1 ≤ x := by
      intro x hx
      simp only [hT, Finset.mem_inter, Finset.mem_Icc] at hx
      omega
    have hsum : T.card * (N / 2 + 1) ≤ ∑ a ∈ T, a := by
      simpa [mul_comm] using Finset.card_nsmul_le_sum T _ _ hlow
    have h2 : 2 * (N / 2 + 1) ≤ ∑ a ∈ T, a :=
      le_trans (Nat.mul_le_mul_right _ hcard) hsum
    simp only [Finset.mem_Icc] at hmem
    omega
  · rw [Nat.card_Icc, sub_zero]
    have h2 : N + 1 - (N / 2 + 1) = N - N / 2 := by omega
    rw [h2]
    have h3 : N ≤ 2 * (N - N / 2) := by omega
    have h4 : (N : ℝ) ≤ ((2 * (N - N / 2) : ℕ) : ℝ) := by exact_mod_cast h3
    push_cast at h4
    linarith
