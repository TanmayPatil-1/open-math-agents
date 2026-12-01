/-
Copyright 2025 The Formal Conjectures Authors.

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

public import FormalConjecturesUtil

/-!
# Erdős Problem 1 — draft for `erdos_1.variants.least_N_5` (P2R2-02)

*Reference:*
 - [erdosproblems.com/1](https://www.erdosproblems.com/1)
 - OEIS A276661 (recorded in the Formal Conjectures file)

DRAFT — verified port of a proof that already exists in full inside the
Formal Conjectures file (see provenance below); no discovery credit is
claimed. The statement of `erdos_1.variants.least_N_5` below is
byte-identical to `FormalConjectures/ErdosProblems/1.lean` (vendored FC
snapshot, file md5 a31e576f53f8dd2c56335c5f56fe345f), and its proof body is
ported verbatim from that file (lines 281–294: attribute, statement, proof).
The supporting definition
`IsSumDistinctSet` is likewise ported verbatim (FC lines 34–39); it is a
definition from the FC file, not part of the target declaration.

Proof route (Erdős Problem 1, sum-distinct sets / Conway–Guy; the
5-element case of OEIS A276661): the witness set {6, 9, 11, 12, 13} is
sum-distinct inside {1, …, 13} (closed by `decide`); minimality follows
from a finite kernel `decide` check that no 5-element subset of
{1, …, 12} is sum-distinct (over `powersetCard 5` of `Icc 1 12`,
C(12,5) = 792 families), exactly as in the FC file. The 4-element
sibling `least_N_4` is proved in the same file by the same method and is
a separate target, not included here.

AI disclosure: this draft was produced by an AI agent (Bucephalus fleet,
Muse) under the program's standing rules, by porting the complete
in-file FC proof; it was not compiled by the author (queue law reserves
compilation for the filed 0-sorry draft — see the queue wrapper and
filing). 0 `sorry` tactics, no `native_decide`, no `admit`.

Staffing screen (fresh, 2026-11-29 ~23:5x ET, at staffing time): FREE
under the corrected full id `Erdos1.erdos_1.variants.least_N_5`,
three-way against the local OMA clone
`~/workspace/lefttosolve/event-nov28/repo` (HEAD
80a35e8e350ac442046231a08b9cf836a650d347, the Nov 28 snapshot): no exact
filename in `proofs/`/`statements/`/`reductions/` (incl. module-prefix
variants and `.R*` suffixes), no `least_N_5` fragment filename, no
full-id content hit, no `OMA.solution` pin. Sibling files present are
for different declarations (`least_N_9` reductions, `lb` proof) and do
not occupy this target. No BACKLOG.json collision. Screen expiry
2026-12-06; re-screen again at ship time.
-/

@[expose] public section

open Filter

open scoped Topology Real

namespace Erdos1

/--
A finite set of naturals $A$ is said to be a sum-distinct set for $N \in \mathbb{N}$ if
$A\subseteq\{1, ..., N\}$ and the sums $\sum_{a\in S}a$ are distinct for all $S\subseteq A$
-/
abbrev IsSumDistinctSet (A : Finset ℕ) (N : ℕ) : Prop :=
    A ⊆ Finset.Icc 1 N ∧ (fun (⟨S, _⟩ : A.powerset) => S.sum id).Injective

/--
The minimal value of $N$ such that there exists a sum-distinct set with five
elements is $13$.

https://oeis.org/A276661
-/
@[category research solved, AMS 5 11]
theorem erdos_1.variants.least_N_5 :
    IsLeast { N | ∃ A, IsSumDistinctSet A N ∧ A.card = 5 } 13 := by
  refine ⟨⟨{6, 9, 11, 12, 13}, ⟨by decide, by decide⟩, by decide⟩, ?_⟩
  rintro N ⟨A, ⟨hA, hinj⟩, hcard⟩
  by_contra! hN
  have hA12 : A ∈ (Finset.Icc 1 12).powersetCard 5 :=
    Finset.mem_powersetCard.mpr ⟨fun x hx => by
      have := Finset.mem_Icc.mp (hA hx)
      exact Finset.mem_Icc.mpr ⟨this.1, by omega⟩, hcard⟩
  have key : ∀ B ∈ (Finset.Icc 1 12).powersetCard 5,
      ¬ (fun (⟨S, _⟩ : B.powerset) => S.sum id).Injective := by
    decide +kernel
  exact key A hA12 hinj

/-- OMA contribution pin: the statement above, as the target of the
open-math-agents proof file. (Convention of the P2R2 round, cf. the
P2R2-06 draft; not part of the FC file.) -/
theorem OMA.solution : type_of% @Erdos1.erdos_1.variants.least_N_5 :=
  @Erdos1.erdos_1.variants.least_N_5

end Erdos1
