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
# Erdős Problem 602 — the two-sets variant, draft for
`Erdos602.erdos_602.variants.two_sets` (R3-ALT-ERDOS602-TWO)

*Reference:* [erdosproblems.com/602](https://www.erdosproblems.com/602)

DRAFT — agent-produced formalization of a result already proved in
the Formal Conjectures file; no discovery credit is claimed. The
statement of `erdos_602.variants.two_sets` is NOT re-declared here:
it is pinned by `type_of% @Erdos602.erdos_602.variants.two_sets`
against the imported FC declaration itself
(`FormalConjectures/ErdosProblems/602.lean`, vendored FC snapshot pin
9097e2f90e66d2f6244209cb1c07f7120d17ec53, file md5
56dcf8039017b31ad6d4af6f4a9b3033, sha256
5a1ca006bd4ae65b609c60078806814452e966d0b4eb84a931940fd4f5307be0, 472
lines; the target segment is FC lines 243–319 — attribute 242,
statement 243–249, proof body 250–319).

Proof route (as recorded in the FC file): the FC proof is the complete
tactic proof at FC lines 250–319, reproduced below verbatim with ZERO
token changes. No qualification change is needed: the body never names
`HasPropertyB` or `IsMonochromatic` unqualified (both occur only in
the statement, which the pin carries), and every `Set.*` reference is
fully qualified, so no `open` is needed either — unlike the P2R5-43
disproof draft, which qualified one `HasPropertyB` occurrence. The
proof's dependencies are the definition `HasPropertyB` (FC line 56,
in the imported module) and standard Mathlib only
(`Set.Infinite.nonempty` / `Set.Infinite.sdiff`,
`Set.finite_singleton`, `Set.ncard_pos`, `Set.one_lt_ncard`,
`Set.nonempty_iff_ne_empty`, `fin_cases`, `omega`, `simp`,
`classical`).

Proof idea (FC docstring, lines 230–241): if the family consists of
exactly two countably infinite sets `A₀` and `A₁` with
`|A₀ ∩ A₁| ≠ 1` (and finite), then Property B holds. Case split on
whether the intersection is empty (disjoint case: colour one point of
each set with 1, everything else 0) or has size ≥ 2 (colour one
intersection point with 1, everything else 0); in each case both sets
contain a 0-point and a 1-point, so neither is monochromatic.

Helper / native-code audit: the target segment (FC lines 243–319) is
sorry-free and native-free — comment-stripped check (nesting-aware
strip, newlines preserved): 0 `sorry` / `admit` / `native_decide`
tokens, and the word `native` occurs nowhere in the entire FC file.
The segment contains exactly 4 plain kernel `decide`s (FC lines 286,
293, 312, 319), each `(by decide)` closing a closed `Fin 2`
disequality after `rw` — the same pattern the lane already treats as
Class A (cf. R2-A9 `Erdos647.erdos_647.variants.twenty_four`, `decide`
over Fin 24). Per the P2R5-43 discipline, the queue-time `#print
axioms OMA.solution` check is the arbiter: expected axioms
`propext` / `Classical.choice` / `Quot.sound`; if `Lean.ofReduceBool`
appears, that is an AUDIT-FLAG (not a clean PASS, not a FAIL);
`sorryAx` is a FAIL.

Sibling-placeholder note (read before the module build): the FC file
is a statement repository and contains two `sorry` placeholders in
sibling declarations that are NOT dependencies of this target:
`erdos_602` (the main open problem, line 84) and
`erdos_602.variants.countable_index` (line 162). A plain module build
therefore exits 0 WITH declaration-`sorry` warnings for those two
siblings; the wrapper uses a plain build (NOT `--wfail`) for that
reason. Those warnings are expected and are not part of this draft;
the axiom audit on `OMA.solution` is the provenance check that
neither of them enters this proof's closure.

Distinctness note: do NOT conflate with R3-A3
`Erdos602.erdos_602.variants.disjoint` (Bernstein's lemma,
pairwise-disjoint case) or with R5-43
`Erdos602.disjoint_without_infinite_claim.disproof` (the
false-relaxation disproof,
`contribution-lane/work-p2-erdos602-disproof/`). This target is the
Fin 2 case of the original `erdos_602` problem.

Compile note: this draft imports the FC module, so the queue wrapper
first builds that module (`lake build
'FormalConjectures.ErdosProblems.«602»'`, plain build — not
`--wfail`, per the sibling-placeholder note above). No `602.olean`
exists yet in the vendored tree, so the module build is required, not
optional.

AI disclosure: this draft was produced by an AI agent (Bucephalus
fleet, Muse) under the program's standing rules. The proof is a port
of the complete proof already present in the FC file, not a new
mathematical result.
-/

@[expose] public section

/--
**The two-sets variant of Erdős 602**: a family of exactly two
countably infinite sets whose (finite) intersection does not have
size 1 has Property B — some 2-colouring makes neither set
monochromatic.
-/
theorem OMA.solution : type_of% @Erdos602.erdos_602.variants.two_sets := by
  classical
  -- Case split: intersection empty or size ≥ 2.
  by_cases hEmpty : (A 0 ∩ A 1) = ∅
  · -- Disjoint case: A 0 and A 1 are disjoint.
    -- Pick distinct a, b from A 0.
    obtain ⟨a, ha0⟩ := (hInfinite 0).nonempty
    have hA0' : (A 0 \ {a}).Nonempty :=
      Set.Infinite.nonempty ((hInfinite 0).sdiff (Set.finite_singleton a))
    obtain ⟨b, hbA0, hba⟩ := hA0'
    simp only [Set.mem_singleton_iff] at hba
    -- Pick distinct c, d from A 1.
    obtain ⟨c, hc1⟩ := (hInfinite 1).nonempty
    have hA1' : (A 1 \ {c}).Nonempty :=
      Set.Infinite.nonempty ((hInfinite 1).sdiff (Set.finite_singleton c))
    obtain ⟨d, hd1, hdc⟩ := hA1'
    simp only [Set.mem_singleton_iff] at hdc
    -- Disjointness facts: A 0 and A 1 are disjoint.
    have hDisj : ∀ x, x ∈ A 0 → x ∉ A 1 := by
      intro x hx0 hx1
      have hmem : x ∈ A 0 ∩ A 1 := ⟨hx0, hx1⟩
      rw [hEmpty] at hmem
      exact hmem
    have hb_ne_c : b ≠ c := fun h => hDisj b hbA0 (h ▸ hc1)
    have hb_ne_d : b ≠ d := fun h => hDisj b hbA0 (h ▸ hd1)
    have ha_ne_c : a ≠ c := fun h => hDisj a ha0 (h ▸ hc1)
    -- Colour b with 1, c with 1, everything else with 0.
    -- A 0: f(a) = 0 (a ≠ b, a ≠ c), f(b) = 1. Non-mono.
    -- A 1: f(c) = 1, f(d) = 0 (d ≠ b, d ≠ c). Non-mono.
    refine ⟨fun n => if n = b ∨ n = c then 1 else 0, fun i => ?_⟩
    fin_cases i
    · -- A 0 is not monochromatic: f(a) = 0 ≠ 1 = f(b).
      intro hMono
      have hfa : (fun n => if n = b ∨ n = c then (1 : Fin 2) else 0) a = 0 := by
        simp [show a ≠ b from fun h => hba h.symm, ha_ne_c]
      have hfb : (fun n => if n = b ∨ n = c then (1 : Fin 2) else 0) b = 1 := by simp
      have := hMono a ha0 b hbA0
      rw [hfa, hfb] at this; exact absurd this (by decide)
    · -- A 1 is not monochromatic: f(c) = 1 ≠ 0 = f(d).
      intro hMono
      have hfc : (fun n => if n = b ∨ n = c then (1 : Fin 2) else 0) c = 1 := by simp
      have hfd : (fun n => if n = b ∨ n = c then (1 : Fin 2) else 0) d = 0 := by
        simp [hb_ne_d.symm, hdc]
      have := hMono c hc1 d hd1
      rw [hfc, hfd] at this; exact absurd this (by decide)
  · -- Intersection has size ≥ 2.
    have hge2 : 1 < Set.ncard (A 0 ∩ A 1) := by
      have hpos : 0 < Set.ncard (A 0 ∩ A 1) := by
        rw [Set.ncard_pos hFin]
        exact Set.nonempty_iff_ne_empty.mpr hEmpty
      omega
    -- Get two distinct elements x, y in the intersection.
    obtain ⟨x, hxI, y, hyI, hxy⟩ := (Set.one_lt_ncard hFin).mp hge2
    -- Colour y with 1, everything else with 0.
    -- x ∈ A 0 ∩ A 1, y ∈ A 0 ∩ A 1, x ≠ y.
    refine ⟨fun n => if n = y then 1 else 0, fun i => ?_⟩
    fin_cases i
    · -- A 0: f(x) = 0 ≠ 1 = f(y), x ≠ y, both in A 0.
      intro hMono
      have hfx : (fun n => if n = y then (1 : Fin 2) else 0) x = 0 := by
        simp [show x ≠ y from hxy]
      have hfy : (fun n => if n = y then (1 : Fin 2) else 0) y = 1 := by simp
      have := hMono x hxI.1 y hyI.1
      rw [hfx, hfy] at this; exact absurd this (by decide)
    · -- A 1: f(x) = 0 ≠ 1 = f(y), both in A 1.
      intro hMono
      have hfx : (fun n => if n = y then (1 : Fin 2) else 0) x = 0 := by
        simp [show x ≠ y from hxy]
      have hfy : (fun n => if n = y then (1 : Fin 2) else 0) y = 1 := by simp
      have := hMono x hxI.2 y hyI.2
      rw [hfx, hfy] at this; exact absurd this (by decide)
