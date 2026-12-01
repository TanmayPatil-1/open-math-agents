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

public import FormalConjectures.ErdosProblems.«865»

/-!
# Erdős Problem 865 — draft for `erdos_865.variants.k2` (R3-A7)

*References:*
 - [erdosproblems.com/865](https://www.erdosproblems.com/865)
 - [CES75] Choi, S. L. G. and Erdős, P. and Szemerédi, E., *Some additive and
   multiplicative problems in number theory*. Acta Arith. (1975), 37--50.

DRAFT — agent-produced formalization of a published result; no discovery
credit is claimed. The statement of `erdos_865.variants.k2` is NOT
re-declared here: it is pinned by `type_of%
@Erdos865.erdos_865.variants.k2` against the imported FC declaration itself
(`FormalConjectures/ErdosProblems/865.lean`, vendored FC snapshot pin
9097e2f90e66d2f6244209cb1c07f7120d17ec53, file md5
11b819440741f351619460c5f571ec9b, sha256
9ed8c231a7711faa53afe33378b5fa6ed458e8f8f0af703a89b0764533b63ba4, 127 lines;
the `k2` segment is FC lines 63–99 — docstring 63–66, attribute 67,
statement 68–70, `intro` line 71, proof body 72–99). The proof body below
is ported verbatim from FC lines 72–99 (script-spliced, diff-verified
byte-identical; proof-body sha256
13531f356d15914623fa5de663f34629e49bafefe848b8baba4bb4f4b78e2f22),
preceded by a single pin-adaptation line `intro N A hA hcard` that
introduces the FC statement's binders (in the FC file `N` is declared
before `:= by` and `A hA hcard` are introduced on line 71; under the
`type_of%` pin all four are part of the goal's pi-type and must be
introduced explicitly — the same adaptation the P2R5-04 isSidon and
P2R5-58 erdos_szekeres filings make). The FC file's context (`open
Finset Filter`) is reproduced below so the body stays byte-identical
(the body uses bare `Icc`, which needs `open Finset`).

Proof route (as recorded in the FC file): pigeonhole via
`Finset.exists_ne_map_eq_of_card_lt_of_maps_to` on the map
`x ↦ min x (m - x)`, where `m` is the maximum of `A`.

Consumer use (not occupancy — STEP0 §1, R3-14 precedent): proving `k2`
discharges a step of the in-tree `sos` R1 reduction
(`reductions/Erdos865.erdos_865.variants.sos.R1.lean` line 240 applies
`erdos_865.variants.k2` as a lemma). No OMA proof of `k2` exists anywhere
in the tree; the screen verdict is FREE-adjudicated.

No in-file dependencies: the proof uses only standard Mathlib Finset API
(`Finset.exists_ne_map_eq_of_card_lt_of_maps_to` — verified present in
the vendored Mathlib at `Mathlib/Data/Finset/Card.lean:456`,
`Finset.max'_mem`, `Finset.le_max'`, `Finset.card_erase_of_mem`,
`Nat.card_Icc`, `Finset.mem_erase`, `Finset.mem_Icc`) plus `omega` /
`rw` / `intro` / `obtain` / `refine` / `exact` / `have` / `set`. The FC
file's only in-file definition, `f` (FC lines 101–104), is defined *after*
`k2` and is not used by it. The FC file's three placeholder-bodied
siblings — the main question `erdos_865` (FC line 61), `erdos_865.variants.sos`
(FC line 116), and `erdos_865.variants.upper_bound` (FC line 125) — are
in OTHER declarations, none used by this proof, so no placeholder axiom
is expected in the dependency closure of `OMA.solution`. The expected
closure is propext / Classical.choice / Quot.sound only.

Native-code check (recorded explicitly; contrast the P2R4-02 AUDIT-FLAG
pattern — no such flag applies here): the target segment (FC lines
68–99) and the whole FC file contain zero `native` occurrences and zero
`decide` occurrences — no native-code proofs — so no `Lean.ofReduceBool`
is expected in the dependency closure of `OMA.solution`. If it
nevertheless appears, the verdict is AUDIT-FLAG, not a clean PASS.

Compile note: this draft imports the FC module, so the queue wrapper
first builds that module (`lake build
'FormalConjectures.ErdosProblems.«865»'`, plain build — not `--wfail`:
the module contains the three placeholder-bodied siblings above, whose
warnings a plain build tolerates). No `865.olean` exists yet in the
vendored tree, so the module build is required, not optional.

Screens expire 2026-12-06; ship-time re-screen is mandatory.

AI disclosure: this draft was produced by an AI agent (Bucephalus fleet, Muse)
under the program's standing rules. The proof is a port of the complete proof
already present in the FC file, not a new mathematical result.
-/

@[expose] public section

open Finset Filter

/--
It is a classical folklore fact that if $A\subseteq \{1,\ldots,2N\}$ has size $\geq N+2$ then
there are distinct $a,b\in A$ such that $a+b\in A$, which establishes the $k=2$ case.
-/
theorem OMA.solution : type_of% @Erdos865.erdos_865.variants.k2 := by
  intro N A hA hcard
  have hne : A.Nonempty := by
    rw [← Finset.card_pos]; omega
  set m := A.max' hne with hm
  have hmA : m ∈ A := Finset.max'_mem A hne
  have hmle : m ≤ 2 * N := by
    have := hA hmA
    rw [Finset.mem_Icc] at this
    omega
  have hcard' : (Icc 1 N).card < (A.erase m).card := by
    rw [Finset.card_erase_of_mem hmA, Nat.card_Icc]
    omega
  have hmaps : ∀ x ∈ A.erase m, min x (m - x) ∈ Icc 1 N := by
    intro x hx
    obtain ⟨hxm, hxA⟩ := Finset.mem_erase.mp hx
    have hxle : x ≤ m := Finset.le_max' A x hxA
    have hx1 := (Finset.mem_Icc.mp (hA hxA)).1
    rw [Finset.mem_Icc]
    omega
  obtain ⟨x, hx, y, hy, hxy, hxyeq⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard' hmaps
  obtain ⟨hxm, hxA⟩ := Finset.mem_erase.mp hx
  obtain ⟨hym, hyA⟩ := Finset.mem_erase.mp hy
  have hxle : x ≤ m := Finset.le_max' A x hxA
  have hyle : y ≤ m := Finset.le_max' A y hyA
  refine ⟨x, hxA, y, hyA, hxy, ?_⟩
  have : x + y = m := by omega
  rw [this]
  exact hmA
