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
# Erdős Problem 602 — disproof of the disjoint-without-infinite
variant, draft for `Erdos602.disjoint_without_infinite_claim.disproof`
(P2R5-43)

*Reference:* [erdosproblems.com/602](https://www.erdosproblems.com/602)

DRAFT — agent-produced formalization of a published result; no discovery
credit is claimed. The statement of
`disjoint_without_infinite_claim.disproof` is NOT re-declared here: it is
pinned by `type_of%
@Erdos602.disjoint_without_infinite_claim.disproof` against the imported
FC declaration itself (`FormalConjectures/ErdosProblems/602.lean`,
vendored FC snapshot pin 9097e2f90e66d2f6244209cb1c07f7120d17ec53, file
md5 56dcf8039017b31ad6d4af6f4a9b3033, sha256
5a1ca006bd4ae65b609c60078806814452e966d0b4eb84a931940fd4f5307be0, 472
lines; the disproof segment is FC lines 428–470 — section header
428–431, claim docstring 433–435, claim definition 436–439, disproof
docstring 441–447, attribute 448, statement + proof 449–470).

Proof route (as recorded in the FC file): the FC proof of the disproof
is the complete tactic proof at FC lines 451–470, reproduced below
verbatim except for the single documented change: the `have hApp`
annotation names `HasPropertyB` unqualified in the FC file (inside
`namespace Erdos602`), and the draft qualifies it as
`Erdos602.HasPropertyB`, since the draft sits outside that namespace.
No other token changes. The proof's dependencies are all in-file and
used from the imported FC module: the claim definition
`disjoint_without_infinite_claim` (FC lines 436–439) and the
definitions `IsMonochromatic` (FC lines 49–52) and `HasPropertyB`
(FC lines 54–57).

Proof idea (FC docstring on the disproof): the claim drops the
infiniteness hypothesis from `erdos_602.variants.disjoint`, so it is
false. Counterexample: `α = ℕ`, `I = Fin 2`, `A 0 = {0}`, `A 1 = {1}`.
The family is pairwise disjoint, satisfying the claim's only
hypothesis, but a singleton is monochromatic under any colouring, so
any colouring makes `A 0` monochromatic and `HasPropertyB` fails.

Helper / native-code audit: the whole dependency segment (claim
definition FC lines 436–439; disproof FC lines 449–470; supporting
definitions FC lines 49–57) is sorry-free and native-free —
comment-stripped check (nesting-aware strip): 0 `sorry` / `admit` /
`native_decide` tokens, and the word `native` occurs nowhere in the
entire FC file. So NO AUDIT-FLAG applies: `#print axioms OMA.solution`
is expected to list only `propext` / `Classical.choice` / `Quot.sound`
(no `sorryAx`, no `Lean.ofReduceBool`). If `Lean.ofReduceBool`
nevertheless appears, the verdict is AUDIT-FLAG (not a clean PASS),
per the P2R4-02 discipline.

Sibling-placeholder note (read before the module build): the FC file
is a statement repository and contains two `sorry` placeholders in
sibling declarations that are NOT dependencies of this disproof:
`erdos_602` (the main open problem, line 84) and
`erdos_602.variants.countable_index` (line 162). A plain module build
therefore exits 0 WITH declaration-`sorry` warnings for those two
siblings; the wrapper uses a plain build (NOT `--wfail`) for that
reason. Those warnings are expected and are not part of this draft;
the axiom audit on `OMA.solution` is the provenance check that
neither of them enters this proof's closure.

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

open Set

/--
**Disproof of the disjoint-without-infinite claim**: dropping the
infiniteness hypothesis from `erdos_602.variants.disjoint` makes the
claim false. The family `A 0 = {0}`, `A 1 = {1}` on `ℕ` is pairwise
disjoint, but a singleton is monochromatic under any colouring, so no
2-colouring has Property B for this family.
-/
theorem OMA.solution : type_of% @Erdos602.disjoint_without_infinite_claim.disproof := by
  -- We prove the negation by constructing an explicit counterexample.
  -- Specialize directly to α = ℕ, I = Fin 2, A k = if k = 0 then {0} else {1}.
  intro h
  -- Obtain a colouring from h applied to the concrete family.
  -- We need h to see it as a universally quantified statement.
  have hApp : Erdos602.HasPropertyB (Fin 2) (fun k : Fin 2 => if k = 0 then ({0} : Set ℕ) else {1}) :=
    h (fun k : Fin 2 => if k = 0 then ({0} : Set ℕ) else {1}) (by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all)
  obtain ⟨f, hf⟩ := hApp
  -- hf 0 : ¬ IsMonochromatic f ((fun k => if k = 0 then {0} else {1}) 0)
  -- (fun k => if k = 0 then {0} else {1}) 0 = {0}, a singleton.
  -- A singleton is monochromatic under any colouring. Contradiction.
  apply hf 0
  -- Goal: IsMonochromatic f ((fun k => if k = 0 then {0} else {1}) 0)
  -- which reduces to: IsMonochromatic f {0}
  simp only [Fin.isValue, ↓reduceIte]
  intro x hx y hy
  simp only [Set.mem_singleton_iff] at hx hy
  rw [hx, hy]
