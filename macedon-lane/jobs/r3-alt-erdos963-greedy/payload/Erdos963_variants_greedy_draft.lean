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

public import FormalConjectures.ErdosProblems.«963»

/-!
# Erdős 963 greedy bound, draft for
`Erdos963.erdos_963.variants.greedy` (R3-ALT-ERDOS963-GREEDY)

DRAFT — agent-produced formalization of a published result; no discovery
credit is claimed. The statement of `erdos_963.variants.greedy` is
NOT re-declared here: it is pinned by
`type_of% @Erdos963.erdos_963.variants.greedy` against the imported
FC declaration itself (`FormalConjectures/ErdosProblems/963.lean`,
vendored FC snapshot pin
9097e2f90e66d2f6244209cb1c07f7120d17ec53, file md5
31573407a190f9fd0f10cbf0d5cabad4, sha256
6e2ad233b62429aaa5544ac2f59446404b8ad87b882919d4a234621ead2a99f8,
195 lines; the `greedy` segment is FC lines 149–182 — docstring
149–152, attribute 153, statement 154, proof body 155–182). The proof
body below is ported verbatim from FC lines 155–182 (script-spliced,
diff-verified byte-identical; see CHECKPOINT.md).

GREEDY-SECTION REPRODUCTION (read before judging the draft): the
proof body calls the Greedy-section helpers `signedSums`,
`card_signedSums_le`, `sum_sub_sum_mem_signedSums` and
`mem_signedSums_of_mem`, which are `private` in the FC file (lines
112, 117, 125, 139) and therefore NOT importable — private
declarations are module-scoped. The draft reproduces the whole
`section Greedy` verbatim (FC lines 109–147, script-spliced,
diff-verified byte-identical, including the three `@[category API,
AMS 5 11]` attributes) inside `namespace Erdos963`, so the helpers
resolve to the draft's own copies and the ported proof body needs no
qualification change. This is a copy of proved lemmas, not a proof
obligation. The helpers' full names match the FC ones; the private
name-mangling is per-module, so there is no clash with the FC
module's own private declarations. `f_le` (FC line 60) is not used
by the port and is left out.

Proof route (as recorded in the FC file): take a maximal dissociated
subset `B` of `A`; every element of `A` is a signed sum of `B`
(dissociatedness forces the greedy extension, else a signed-sum
witness), so `|A| ≤ 3 ^ |B|` and `Nat.log 3 n ≤ |B| ≤ f n` via
`le_f`.

Dependency audit: `Erdos963.f` (FC line 41) and `Erdos963.le_f`
(FC line 49) come from the imported FC module (public); the four
Greedy helpers come from the verbatim reproduction above; everything
else is standard Mathlib (`AddDissociated`,
`not_addDissociated_iff_exists_disjoint`, `Finset.exists_maximal`
(via `A.powerset.filter ... .exists_maximal`), `Nat.log`,
`Nat.log_mono_right`, `Nat.log_pow`, `Finset.card_le_card`,
`Finset.mem_filter`, `Finset.coe_subset`, and the tactics
`classical`, `refine`, `obtain`, `simp only`, `by_cases`, `rw`,
`exact`, `calc`, `absurd`). No `FormalConjecturesForMathlib` helper,
no `FormalConjecturesUtil` lemma beyond the file's single import
(`public import FormalConjecturesUtil`, FC line 18). No `decide` /
`native_decide` anywhere in FC lines 109–189 (Greedy section +
greedy theorem) or anywhere else in the file (raw grep: zero
`decide`, zero `native`). No kernel-`decide` replacement work is
needed.

SIBLING-SORRY NOTE (read before judging the module build): the FC
file contains exactly four `sorry` tokens, at FC lines 67, 83, 107,
193 — the proof bodies of the sibling declarations
`erdos_963.parts.i.answer`, `erdos_963.parts.i`,
`erdos_963.parts.ii`, `erdos_963.variants.positive`. None is a
dependency of this target, so no `sorryAx` is expected in the axiom
closure of `OMA.solution`; the wrapper's plain module build is
expected to exit 0 while emitting "declaration uses 'sorry'"
warnings for those siblings only — those warnings are expected and
are not part of this draft; the axiom-audit line is the decisive
check.

NATIVE-CODE NOTE (P2R4-02 discipline; NO AUDIT-FLAG applies here):
the whole FC file contains zero `native` tokens and zero `decide`
tokens (raw grep), so `Lean.ofReduceBool` is NOT expected in the axiom
closure of `OMA.solution`; if it nevertheless appears, the verdict is
AUDIT-FLAG, not clean PASS — see the PASS condition.

Compile note: this draft imports the FC module, so the queue wrapper
first builds that module (`lake build
'FormalConjectures.ErdosProblems.«963»'`, plain build — not `--wfail`,
per the sibling-sorry note above). No `963.olean` exists yet in the
vendored tree (verified absent this run), so the module build is
required, not optional.

Duplicate screen FRESH (this worker, 2026-11-30 ~15:20–15:35 ET):
verdict FREE — no exact-filename, content, or catalog hit for
`Erdos963.erdos_963.variants.greedy` in the local OMA clone
(event-nov28/repo, HEAD 80a35e8e350ac442046231a08b9cf836a650d347,
re-verified via `git rev-parse HEAD`; working tree has only two
unrelated untracked reduction files); no `OMA.solution` pin for this
id (sibling pin targets `parts.i` only); no BACKLOG.json / queue.tsv /
QRR collision (grep count 0 for `erdos_963` in all three before
filing). Screen expiry 2026-12-06; ship-time re-screen still
mandatory. STEP0 probe:
contribution-lane/work-r3-erdos963-greedy/STEP0.md (verdict GO —
Class A drafting, direct port); full run record:
contribution-lane/work-r3-erdos963-greedy/CHECKPOINT.md.

AI disclosure: this draft was produced by an AI agent (Bucephalus fleet, Muse)
under the program's standing rules. The proof is a port of the complete proof
already present in the FC file, not a new mathematical result.
-/

@[expose] public section

open Erdos963

namespace Erdos963

section Greedy

/-- The sums $\sum_{b\in B}\varepsilon_b b$ with all coefficients $\varepsilon_b\in\{-1,0,1\}$. -/
private noncomputable def signedSums (B : Finset ℝ) : Finset ℝ :=
  (Fintype.piFinset fun _ : B ↦ ({-1, 0, 1} : Finset ℝ)).image fun ε ↦ ∑ b : B, ε b * b

/-- There are at most $3^{\lvert B\rvert}$ signed sums of `B`. -/
@[category API, AMS 5 11]
private lemma card_signedSums_le (B : Finset ℝ) : (signedSums B).card ≤ 3 ^ B.card := by
  refine Finset.card_image_le.trans ?_
  rw [Fintype.card_piFinset]
  refine (Finset.prod_le_pow_card _ _ 3 fun _ _ ↦ Finset.card_le_three).trans ?_
  simp

/-- The difference of two subset sums of `B` is a signed sum of `B`. -/
@[category API, AMS 5 11]
private lemma sum_sub_sum_mem_signedSums {B t u : Finset ℝ} (ht : t ⊆ B) (hu : u ⊆ B) :
    ∑ x ∈ u, x - ∑ x ∈ t, x ∈ signedSums B := by
  classical
  refine Finset.mem_image.2 ⟨fun b ↦ (if (b : ℝ) ∈ u then 1 else 0) - if (b : ℝ) ∈ t then 1 else 0,
    Fintype.mem_piFinset.2 fun b ↦ ?_, ?_⟩
  · split_ifs <;> simp
  · simp only [sub_mul, ite_mul, one_mul, zero_mul, Finset.sum_sub_distrib]
    rw [Finset.sum_coe_sort B fun x ↦ if x ∈ u then x else 0,
      Finset.sum_coe_sort B fun x ↦ if x ∈ t then x else 0, Finset.sum_ite_mem,
      Finset.sum_ite_mem, Finset.inter_eq_right.2 hu, Finset.inter_eq_right.2 ht]

/-- If `t` and `u` are disjoint subsets of `insert a B` with the same sum and `a ∈ t`, then `a` is
a signed sum of `B`. -/
@[category API, AMS 5 11]
private lemma mem_signedSums_of_mem {B t u : Finset ℝ} {a : ℝ} (ht : t ⊆ insert a B)
    (hu : u ⊆ insert a B) (htu : Disjoint t u) (hsum : ∑ x ∈ t, x = ∑ x ∈ u, x) (ha : a ∈ t) :
    a ∈ signedSums B := by
  classical
  have h := sum_sub_sum_mem_signedSums (Finset.subset_insert_iff.1 ht)
    ((Finset.subset_insert_iff_of_notMem (Finset.disjoint_left.1 htu ha)).1 hu)
  rwa [← hsum, ← Finset.add_sum_erase t _ ha, add_sub_cancel_right] at h

end Greedy

end Erdos963

/--
Erdős noted that the greedy algorithm showed $f(n)\geq \lfloor \log_3 n\rfloor$
[Er65, p. 188].
-/
theorem OMA.solution : type_of% @Erdos963.erdos_963.variants.greedy := by
  classical
  refine le_f fun A hA ↦ ?_
  -- Take a maximal dissociated subset `B` of `A`.
  obtain ⟨B, hB⟩ :=
    (A.powerset.filter fun B : Finset ℝ ↦ AddDissociated (B : Set ℝ)).exists_maximal
      ⟨∅, Finset.mem_filter.2 ⟨Finset.empty_mem_powerset _, by simp⟩⟩
  simp only [Finset.mem_filter, Finset.mem_powerset] at hB
  -- Every element of `A` is a signed sum of `B`.
  have hAB : A ⊆ signedSums B := by
    intro a ha
    by_cases haB : a ∈ B
    · simpa using
        sum_sub_sum_mem_signedSums (Finset.empty_subset B) (Finset.singleton_subset_iff.2 haB)
    obtain ⟨t, u, ht, hu, htu, hne, hsum⟩ := not_addDissociated_iff_exists_disjoint.1 fun h ↦
      hB.not_gt ⟨Finset.insert_subset_iff.2 ⟨ha, hB.1.1⟩, h⟩ <| Finset.ssubset_insert haB
    rw [Finset.coe_subset] at ht hu
    by_cases hat : a ∈ t
    · exact mem_signedSums_of_mem ht hu htu hsum hat
    by_cases hau : a ∈ u
    · exact mem_signedSums_of_mem hu ht htu.symm hsum.symm hau
    rw [Finset.subset_insert_iff_of_notMem hat] at ht
    rw [Finset.subset_insert_iff_of_notMem hau] at hu
    exact absurd (hB.1.2 (Finset.coe_subset.2 ht) (Finset.coe_subset.2 hu) hsum) hne
  refine ⟨B, hB.1.1, ?_, hB.1.2⟩
  calc Nat.log 3 n = Nat.log 3 A.card := by rw [hA]
    _ ≤ Nat.log 3 (3 ^ B.card) :=
        Nat.log_mono_right ((Finset.card_le_card hAB).trans (card_signedSums_le B))
    _ = B.card := Nat.log_pow (by norm_num) _
