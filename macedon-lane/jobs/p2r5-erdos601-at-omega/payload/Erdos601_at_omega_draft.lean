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

public import FormalConjectures.ErdosProblems.«601»

/-!
# Erdős Problem 601 — base case at ω, draft for
`Erdos601.erdos_601.variants.at_omega` (P2R5-13)

*Reference:* [erdosproblems.com/601](https://www.erdosproblems.com/601);
Erdős–Hajnal–Milner [EHM70], *Set mappings and polarized partition
relations*, Combinatorial theory and its applications, I–III
(Balatonfüred, 1969) (1970), 327–363; Larson [La90], *Martin's Axiom and
ordinal graphs*, Ann. Pure Appl. Logic 47 (1990), 31–39.

DRAFT — agent-produced formalization of a published result; no discovery
credit is claimed. The statement of `at_omega` is NOT re-declared here:
it is pinned by `type_of% @Erdos601.erdos_601.variants.at_omega`
against the imported FC declaration itself
(`FormalConjectures/ErdosProblems/601.lean`, vendored FC snapshot pin
9097e2f90e66d2f6244209cb1c07f7120d17ec53, file md5
352997e4827264fc26c209262940eef7, sha256
954a766a6773167982821c721563a3e356e21ce57662de270957564b8a92495b,
152 lines; the `at_omega` segment is FC lines 138–148 — docstring
138–145, attribute 146, statement + proof 147–148).

Proof route (as recorded in the FC file): the FC proof of `at_omega`
is the one-liner `:= at_omega_aux` (FC line 147–148), delegating to the
in-file `private theorem at_omega_aux` (FC lines 113–136 — docstring
113–115, attribute 116, statement 117, proof body 118–136). Because
`at_omega_aux` is `private` to the FC module, its name is not available
to an importing file, so the proof body below is the aux proof body
(FC lines 118–136) spliced verbatim (script-spliced, diff-verified
byte-identical), applied directly to the pinned goal — exactly the
proof the FC one-liner denotes. The only other in-file dependency is
the definition `HasPathOrIndepSetOfType` (FC lines 53–56, docstring
43–52), used from the imported FC module, exactly as the FC proof
does. The draft carries `universe u` because both the FC definition
and `at_omega` are universe-polymorphic (`HasPathOrIndepSetOfType.{u}
ω`); this matches the OMA in-tree pattern for universe-polymorphic
targets.

Proof idea (FC docstring on `at_omega_aux`): Ramsey for pairs along an
injective sequence (`exists_increasing_or_nonincreasing_subseq'`
applied to `G.Adj` along a `ℕ`-embedding of `ω.ToType`) gives either an
infinite path or an infinite independent set; an infinite subset of
`ω` has order type `ω` (the `typeLT` bound is closed by contradiction
via cardinality `< ℵ₀`).

Helper / native-code audit: the whole dependency segment (definition
FC lines 53–56; aux + target FC lines 113–148) is sorry-free and
native-free — comment-stripped check (nesting-aware strip): 0
`sorry` / `admit` / `native_decide` tokens, and the word `native`
occurs nowhere in the entire FC file. So NO AUDIT-FLAG applies:
`#print axioms OMA.solution` is expected to list only `propext` /
`Classical.choice` / `Quot.sound` (no `sorryAx`, no
`Lean.ofReduceBool`).

Sibling-placeholder note (read before the module build): the FC file
is a statement repository and contains five `sorry` placeholders in
sibling declarations that are NOT dependencies of `at_omega`:
`erdos_601.answer` (line 58), `erdos_601` (line 70),
`erdos_601.variants.universal` (line 78),
`erdos_hajnal_milner_1970` (line 93) and `omega_1_omega_plus_2`
(line 104). A plain module build therefore exits 0 WITH
declaration-`sorry` warnings for those five siblings; the wrapper
uses a plain build (NOT `--wfail`) for that reason. Those warnings
are expected and are not part of this draft; the axiom audit on
`OMA.solution` is the provenance check that none of them enters this
proof's closure.

Compile note: this draft imports the FC module, so the queue wrapper
first builds that module (`lake build
'FormalConjectures.ErdosProblems.«601»'`, plain build — not
`--wfail`, per the sibling-placeholder note above). No `601.olean`
exists yet in the vendored tree, so the module build is required, not
optional.

AI disclosure: this draft was produced by an AI agent (Bucephalus fleet, Muse)
under the program's standing rules. The proof is a port of the complete proof
already present in the FC file, not a new mathematical result.
-/

@[expose] public section

universe u

open Cardinal Ordinal SimpleGraph

/--
**Base case $\alpha = \omega$**: `HasPathOrIndepSetOfType ω` holds.

Every countably infinite graph on vertex set $\omega$ either contains an infinite path or
has an infinite independent set (and an infinite set has order type $\omega$). Follows from
Ramsey-theoretic arguments (or directly from the Erdős–Hajnal–Milner result since
$\omega < \omega_1^{\omega+2}$).
-/
theorem OMA.solution : type_of% @Erdos601.erdos_601.variants.at_omega := by
  intro G
  have : Infinite (ω : Ordinal.{u}).ToType :=
    Cardinal.infinite_iff.2 (le_of_eq (by rw [Cardinal.mk_toType, Ordinal.card_omega0]))
  let e := Infinite.natEmbedding (ω : Ordinal.{u}).ToType
  obtain ⟨g, hpath | hind⟩ := exists_increasing_or_nonincreasing_subseq' G.Adj e
  · exact Or.inl ⟨fun n => e (g n), e.injective.comp g.injective, hpath⟩
  have hinj : Function.Injective fun n => e (g n) := e.injective.comp g.injective
  refine Or.inr ⟨Set.range fun n => e (g n), (isIndepSet_iff G).2 ?_, le_antisymm ?_ ?_⟩
  · rintro _ ⟨m, rfl⟩ _ ⟨n, rfl⟩ hmn
    rcases lt_trichotomy m n with h | rfl | h
    · exact hind m n h
    · exact absurd rfl hmn
    · exact fun hadj => hind n m h hadj.symm
  · exact (Ordinal.type_set_le _).trans (Ordinal.type_toType ω).le
  · by_contra h
    have hcard := Ordinal.card_lt_aleph0.2 (not_le.1 h)
    rw [Ordinal.card_type] at hcard
    exact Set.infinite_range_of_injective hinj
      (Set.finite_coe_iff.1 (Cardinal.lt_aleph0_iff_finite.1 hcard))
