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

public import FormalConjectures.ErdosProblems.«602»

/-!
# Erdős Problem 602 — pairwise-disjoint variant, draft for
`Erdos602.erdos_602.variants.disjoint` (R3-ALT-ERDOS602-DISJ)

*Reference:* [erdosproblems.com/602](https://www.erdosproblems.com/602)

DRAFT — agent-produced formalization of a published result; no discovery
credit is claimed. The statement of `erdos_602.variants.disjoint` is NOT
re-declared here: it is pinned by `type_of%
@Erdos602.erdos_602.variants.disjoint` against the imported FC declaration
itself (`FormalConjectures/ErdosProblems/602.lean`, vendored FC snapshot pin
9097e2f90e66d2f6244209cb1c07f7120d17ec53, file md5
56dcf8039017b31ad6d4af6f4a9b3033, sha256
5a1ca006bd4ae65b609c60078806814452e966d0b4eb84a931940fd4f5307be0, 472 lines;
the `disjoint` segment is FC lines 99–146 — docstring 88–97, attribute 98,
statement 99–103, proof body 104–146). The proof body below is ported
verbatim from FC lines 104–146 (script-spliced, diff-verified byte-identical;
see CHECKPOINT.md). ZERO token changes: the body contains no bare reference
to a namespace member (`HasPropertyB` / `IsMonochromatic` occur only in the
pinned statement line, FC line 103, which is not ported), so no qualification
was needed and no `open` line is needed — contrast the P2R5-43 disproof draft,
which needed one `Erdos602.HasPropertyB` qualification.

Proof route (as recorded in the FC file): direct explicit 2-colouring. Each
`A i` is infinite, so pick two distinct elements `a_i, b_i ∈ A i` per set;
colour exactly the `b_i` with 1 and everything else with 0. Disjointness
guarantees the choices never conflict (`a_fn i ≠ b_fn j` for all `i, j`), so
no `A i` is monochromatic: `f (a_fn i) = 0 ≠ 1 = f (b_fn i)`.

CORRECTION (carried from the STEP0 probe): "Bernstein's lemma" belongs to
the sibling `countable_index` case — the FC file's own docstring says so —
and is NOT used here. The `disjoint` proof is a direct explicit 2-colouring
with no lemma invocation. Do not misattribute it.

Dependency audit: `Erdos602.IsMonochromatic` (FC lines 49–51) and
`Erdos602.HasPropertyB` (FC lines 55–57) come from the imported FC module;
everything else is standard Mathlib (`Set.Infinite.nonempty`,
`Set.Infinite.sdiff`, `Set.finite_singleton`, `Set.disjoint_left`,
`Classical.propDecidable` via `classical`, `choose`, `simp`). No
`FormalConjecturesForMathlib` helper, no private in-file lemma, no reference
to any sorry-bodied sibling — the proof does not use the main theorem
(FC line 84) or `countable_index` (FC line 162).

SIBLING-SORRY NOTE (read before judging the module build): the FC file
contains exactly three `sorry` tokens (raw grep), at FC lines 84, 162 and
325 — the proof bodies of the sibling declarations `erdos_602` (the main open
problem) and `erdos_602.variants.countable_index`, plus line 325, which is
inside a block comment ("All goals are fully closed: no `sorry`") and is
comment text, not code. None is a dependency of this target, so no `sorryAx`
is expected in the axiom closure of `OMA.solution`; the wrapper's plain
module build is expected to exit 0 while emitting "declaration uses
'sorry'" warnings for those two siblings only — those warnings are expected
and are not part of this draft; the axiom-audit line is the decisive check.

NATIVE-CODE NOTE (P2R4-02 discipline; NO AUDIT-FLAG applies here): the
whole FC file contains zero `native` tokens (raw grep) — no `native_decide`,
no `decide +native`, no `decide +kernel` anywhere — so `Lean.ofReduceBool`
is NOT expected in the axiom closure of `OMA.solution`. The target proof's
single `decide` (FC line 146, closing `(0 : Fin 2) ≠ 1`) is a plain kernel
`decide`; if `Lean.ofReduceBool` nevertheless appears in the audit, the
verdict is AUDIT-FLAG, not clean PASS — see the PASS condition.

Compile note: this draft imports the FC module, so the queue wrapper
first builds that module (`lake build
'FormalConjectures.ErdosProblems.«602»'`, plain build — not `--wfail`,
per the sibling-sorry note above). No `602.olean` exists yet in the
vendored tree (verified absent this run), so the module build is
required, not optional.

Duplicate screen FRESH (this worker, 2026-11-30 ~14:40–15:00 ET):
verdict FREE — no exact-filename, content, or catalog hit for
`Erdos602.erdos_602.variants.disjoint` in the local OMA clone
(event-nov28/repo, HEAD 80a35e8e350ac442046231a08b9cf836a650d347,
re-verified by reading `.git/refs/heads/main` directly, unchanged from
the STEP0 screen); only Erdos602 proof file present is the distinct
`countable_index.lean`; no `OMA.solution` pin for this id (the pin at
`countable_index.lean:9` targets the sibling); no BACKLOG.json /
queue.tsv / QRR collision (0 hits for the full id in all three before
filing; queue.tsv's sole `erdos602` row is the distinct P2R5-43
disproof); the sole contribution-lane mention is a "do not conflate"
line in the sibling two-sets STEP0. Screen expiry 2026-12-06;
ship-time re-screen still mandatory. STEP0 probe:
contribution-lane/work-r3-erdos602-disjoint/STEP0.md (md5
fe25b1b672d299da363b7e165eb237c1, re-verified this run; verdict GO —
Class A drafting, direct port); full run record:
contribution-lane/work-r3-erdos602-disjoint/CHECKPOINT.md.

AI disclosure: this draft was produced by an AI agent (Bucephalus fleet, Muse)
under the program's standing rules. The proof is a port of the complete proof
already present in the FC file, not a new mathematical result.
-/

@[expose] public section

/--
**Trivial case: pairwise disjoint families.**

If the `A_i` are pairwise disjoint (all intersections are empty, which in
particular satisfies `|A_i ∩ A_j| ≠ 1`), then Property B holds trivially.

**Proof sketch:** Since each `A_i` is infinite, it has (at least) two distinct elements
`a_i` and `b_i`. We can define a colouring that assigns colour 0 to `a_i` and colour 1
to `b_i` for each `i` (using disjointness, these choices don't conflict), and extend
arbitrarily elsewhere. Then no `A_i` is monochromatic. -/
theorem OMA.solution : type_of% @Erdos602.erdos_602.variants.disjoint := by
  intro α I A hInfinite hDisjoint
  -- For each i, pick two distinct elements a_fn i, b_fn i ∈ A i.
  have ha_b : ∀ i, ∃ a b : α, a ∈ A i ∧ b ∈ A i ∧ a ≠ b := by
    intro i
    obtain ⟨a, ha⟩ := (hInfinite i).nonempty
    have hA2 : (A i \ {a}).Nonempty := by
      apply Set.Infinite.nonempty
      exact (hInfinite i).sdiff (Set.finite_singleton a)
    obtain ⟨b, hbA, hba⟩ := hA2
    simp only [Set.mem_singleton_iff] at hba
    exact ⟨a, b, ha, hbA, fun h => hba h.symm⟩
  choose a_fn b_fn ha_mem hb_mem hab_ne using ha_b
  -- Key property: a_fn i ≠ b_fn j for any j.
  have key : ∀ i j, a_fn i ≠ b_fn j := by
    intro i j haj
    by_cases hij : i = j
    · subst hij; exact hab_ne i haj
    · have hdisj := hDisjoint i j hij
      rw [Set.disjoint_left] at hdisj
      have hbj : b_fn j ∈ A j := hb_mem j
      rw [← haj] at hbj
      exact hdisj (ha_mem i) hbj
  -- Define colouring: f n = 1 iff n = b_fn i for some i, else 0.
  -- Use Classical.propDecidable for the existential over I.
  classical
  let f : α → Fin 2 := fun n => if ∃ i, n = b_fn i then 1 else 0
  refine ⟨f, fun i => ?_⟩
  -- Show A i is not monochromatic under f.
  intro hMono
  -- f (a_fn i) = 0: ¬ ∃ j, a_fn i = b_fn j.
  have hfa : f (a_fn i) = 0 := by
    simp only [f]
    rw [if_neg]
    rintro ⟨j, hj⟩
    exact key i j hj
  -- f (b_fn i) = 1: witnessed by i itself.
  have hfb : f (b_fn i) = 1 := by
    simp only [f]
    rw [if_pos ⟨i, rfl⟩]
  -- hMono says f is constant on A i, but f (a_fn i) = 0 ≠ 1 = f (b_fn i).
  have hne := hMono (a_fn i) (ha_mem i) (b_fn i) (hb_mem i)
  rw [hfa, hfb] at hne
  exact absurd hne (by decide)
