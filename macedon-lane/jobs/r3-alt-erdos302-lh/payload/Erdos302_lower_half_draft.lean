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

public import FormalConjectures.ErdosProblems.«302»

/-!
# Erdős 302 lower-half bound, draft for
`Erdos302.erdos_302.variants.lower_half` (R3-ALT-ERDOS302-LH)

DRAFT — agent-produced formalization of a published result; no discovery
credit is claimed. The statement of `erdos_302.variants.lower_half` is
NOT re-declared here: it is pinned by
`type_of% @Erdos302.erdos_302.variants.lower_half` against the imported
FC declaration itself (`FormalConjectures/ErdosProblems/302.lean`,
vendored FC snapshot pin
9097e2f90e66d2f6244209cb1c07f7120d17ec53, file md5
4269a0a10e0903997f736296c01abf1f, sha256
e21d9ae799c5ff8b9d4e5bb7edf91e99b9ddd3f63c0c791e41e608a40ff14c27,
156 lines; the `lower_half` segment is FC lines 85–119 — docstring
80–83, statement 85–87, proof body 88–119). The proof body below is
ported verbatim from FC lines 88–119 (script-spliced, diff-verified
byte-identical; see CHECKPOINT.md).

LINE-NUMBER CORRECTION to STEP0.md: STEP0 recorded the proof body as
running "through `nlinarith`, line 125" (segment lines 85–126). The
ground truth, re-verified this run by `grep -n`, is `nlinarith` at FC
line 119, blank line 120, the `lower_five_eighths` docstring at
121–125, attribute 126, next theorem 127. The segment is FC lines
85–119. The GO verdict is unaffected: the six `sorry`s in the file sit
at FC lines 54, 67, 78, 130, 140, 154 — all outside 85–119 — and the
segment itself is sorry-free.

Proof route (as recorded in the FC file): take $A$ to be all odd
integers in $[1,N]$ — the image of `fun x => 2 * x + 1` on
`range ((N + 1) / 2)` — which has no unit-fraction triple by parity
(`field_simp` + `Nat.mul_mod` / `Nat.add_mod`), has cardinality
$(N+1)/2$, and is maximal-cardinality-witnessing via `(hf N).2`,
giving $(1/2 - \varepsilon) N \le f(N)$ eventually by `nlinarith`.

Dependency audit: `Erdos302.NoUnitFractionTriple` (FC line 43) and
`Erdos302.IsMaxNoTripleCard` (FC line 51) come from the imported FC
module; everything else is standard Mathlib (`Filter.Eventually`,
`Finset` API, `Nat.mul_mod`, `Nat.add_mod`, `Nat.cast_nonneg`,
`omega`, `positivity`, `field_simp`, `exact_mod_cast`, `simp`,
`nlinarith`). The draft opens `Erdos302` so the verbatim
`NoUnitFractionTriple` reference in the ported body resolves (P2R5-63
precedent). No `FormalConjecturesForMathlib` helper, no private
in-file lemma, no `decide` / `native_decide` anywhere in the FC file
(raw grep: zero `decide`, zero `native`).

SIBLING-SORRY NOTE (read before judging the module build): the FC
file contains exactly six `sorry` tokens, at FC lines 54, 67, 78, 130,
140, 154 — the proof bodies of the sibling declarations
`erdos_302.parts.i.answer`, `erdos_302.parts.i`, `erdos_302.parts.ii`,
`lower_five_eighths`, `upper_nine_tenths`,
`upper_0_8461739827964010`. None is a dependency of this target, so no
`sorryAx` is expected in the axiom closure of `OMA.solution`; the
wrapper's plain module build is expected to exit 0 while emitting
"declaration uses 'sorry'" warnings for those siblings only — those
warnings are expected and are not part of this draft; the axiom-audit
line is the decisive check.

NATIVE-CODE NOTE (P2R4-02 discipline; NO AUDIT-FLAG applies here):
the whole FC file contains zero `native` tokens and zero `decide`
tokens (raw grep), so `Lean.ofReduceBool` is NOT expected in the axiom
closure of `OMA.solution`; if it nevertheless appears, the verdict is
AUDIT-FLAG, not clean PASS — see the PASS condition.

Compile note: this draft imports the FC module, so the queue wrapper
first builds that module (`lake build
'FormalConjectures.ErdosProblems.«302»'`, plain build — not `--wfail`,
per the sibling-sorry note above). No `302.olean` exists yet in the
vendored tree (verified absent this run), so the module build is
required, not optional.

Duplicate screen FRESH (this worker, 2026-11-30 ~14:15–14:30 ET):
verdict FREE — no exact-filename, content, or catalog hit for
`Erdos302.erdos_302.variants.lower_half` in the local OMA clone
(event-nov28/repo, HEAD 80a35e8e350ac442046231a08b9cf836a650d347,
re-verified via `git rev-parse HEAD`; working tree has only two
unrelated untracked reduction files); no `OMA.solution` pin for this
id (sibling pins target `parts.ii`, `lower_five_eighths`,
`upper_nine_tenths`); no BACKLOG.json / queue.tsv / QRR collision
(grep count 0 for `erdos302` in all three before filing). Screen
expiry 2026-12-06; ship-time re-screen still mandatory. STEP0 probe:
contribution-lane/work-r3-erdos302-lower-half/STEP0.md (verdict GO —
Class A drafting, direct port); full run record:
contribution-lane/work-r3-erdos302-lower-half/CHECKPOINT.md.

AI disclosure: this draft was produced by an AI agent (Bucephalus fleet, Muse)
under the program's standing rules. The proof is a port of the complete proof
already present in the FC file, not a new mathematical result.
-/

@[expose] public section

open Erdos302

/--
One can take either $A$ to be all odd integers in $[1,N]$ or all integers in $[N/2,N]$ to show
$f(N)\geq (1/2+o(1))N$.
-/
theorem OMA.solution : type_of% @Erdos302.erdos_302.variants.lower_half := by
  intro f hf ε hε
  refine Filter.Eventually.of_forall fun N => ?_
  set A : Finset ℕ := (Finset.range ((N + 1) / 2)).image (fun x => 2 * x + 1) with hA
  have hsub : A ⊆ Finset.Icc 1 N := by
    intro a ha
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 ha
    rw [Finset.mem_range] at hx
    rw [Finset.mem_Icc]
    omega
  have hno : NoUnitFractionTriple A := by
    intro a ha b hb c hc _ _ _ h
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 ha
    obtain ⟨y, -, rfl⟩ := Finset.mem_image.1 hb
    obtain ⟨z, -, rfl⟩ := Finset.mem_image.1 hc
    have hx : ((2 * x + 1 : ℕ) : ℚ) ≠ 0 := by positivity
    have hy : ((2 * y + 1 : ℕ) : ℚ) ≠ 0 := by positivity
    have hz : ((2 * z + 1 : ℕ) : ℚ) ≠ 0 := by positivity
    field_simp at h
    have h' : (2 * y + 1) * (2 * z + 1) = (2 * x + 1) * (2 * z + 1 + (2 * y + 1)) := by
      exact_mod_cast h
    have := congrArg (· % 2) h'
    simp [Nat.mul_mod, Nat.add_mod] at this
  have hcard : A.card = (N + 1) / 2 := by
    rw [hA, Finset.card_image_of_injective _ (fun x y hxy => by simpa using hxy),
      Finset.card_range]
  have hle : (N + 1) / 2 ≤ f N := by
    rw [← hcard]
    exact (hf N).2 ⟨A, hsub, hno, rfl⟩
  have h1 : (N : ℝ) ≤ 2 * ((N + 1) / 2 : ℕ) := by
    exact_mod_cast (by omega : N ≤ 2 * ((N + 1) / 2))
  have h2 : (((N + 1) / 2 : ℕ) : ℝ) ≤ f N := by exact_mod_cast hle
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  nlinarith
