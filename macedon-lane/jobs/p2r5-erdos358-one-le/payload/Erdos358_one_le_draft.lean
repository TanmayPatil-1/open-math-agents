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

public import FormalConjectures.ErdosProblems.«358»

/-!
# Erdős Problem 358 — `erdos_358.variants.one_le`, draft (P2R5-11)

*References:*
- [erdosproblems.com/358](https://www.erdosproblems.com/358)
- [Ta26] T. Tao, Erdős problem 358 (2026)

DRAFT — agent-produced formalization of a published result; no discovery
credit is claimed. The statement of `erdos_358.variants.one_le` is NOT
re-declared here: it is pinned by `type_of%
@Erdos358.erdos_358.variants.one_le` against the imported FC declaration
itself (`FormalConjectures/ErdosProblems/358.lean`, vendored FC snapshot
pin 9097e2f90e66d2f6244209cb1c07f7120d17ec53, file md5
1cbd55e42eed5b283f859d18bf667486, 178 lines; the `one_le` segment is FC
lines 160–175 — docstring 160–168, attribute 169, statement 170–171,
proof 172–175). The proof body below is ported verbatim from FC lines
172–175 (script-spliced, diff-verified byte-identical).

Proof route (as recorded in the FC file): assembly over the in-file
`erdos_358.parts.ii` (which supplies a strictly monotone `A` with
`2 ≤ f A n` eventually, from Tao's construction [Ta26]) and the in-file
API lemma `one_le_g_of_two_le_f` (FC lines 119–158, proved in-file,
sorry-free: a strictly monotone `A` loses at most one single-term
representation, so `2 ≤ f A n` gives `1 ≤ g A n` for `0 < n`).
`filter_upwards` combines the eventual bound with `0 < n`.

AXIOM-AUDIT FLAG (read before the axiom audit; Maxwell P2R4-06
precedent): one of the two in-file dependencies, `erdos_358.parts.ii`,
is placeholder-bodied in the vendored FC tree (FC line 93: the
placeholder token; its `formal_proof` attribute points to the external
proof by plby at lean-proofs, Erdős 358, L9115). The other dependency,
`one_le_g_of_two_le_f`, is proved in-file and sorry-free, and the
target proof body itself (FC lines 172–175) contains no placeholder
or native-code tokens; the whole FC file contains zero `native`
occurrences, so no `Lean.ofReduceBool` is expected. In an FC-tree
compile, `#print axioms OMA.solution` is therefore EXPECTED to list
the placeholder axiom in addition to `propext` / `Classical.choice` /
`Quot.sound`, with exactly one provenance — the FC-tree placeholder
body of `erdos_358.parts.ii`. The wrapper's audit copy also prints
the axioms of `Erdos358.erdos_358.parts.ii` so the queue-master can
verify that provenance in the log. A placeholder axiom from that
provenance is not a defect of this port; it is NOT a clean PASS
either — record it as AUDIT-FLAG / sorryAx-provenance-noted, for the
queue-master / GPT to adjudicate (the ship-time OMA proof would need
`parts.ii` discharged in-tree or via its external proof). This
corrects the round-5 scan record, which called the closure CLEAN:
the target segment and `one_le_g_of_two_le_f` are clean, but
`parts.ii` is not proved in the FC file.

Compile note: this draft imports the FC module, so the queue wrapper
first builds that module (`lake build
'FormalConjectures.ErdosProblems.358'`, plain build — NOT `--wfail`,
because the FC file contains placeholder-bodied siblings: lines 67,
80, 93, 102, 111). No `358.olean` exists yet in the vendored tree, so
the module build is required, not optional; a plain build is expected
to exit 0 with placeholder warnings, which are not part of this draft.

AI disclosure: this draft was produced by an AI agent (Bucephalus fleet, Muse)
under the program's standing rules. The proof is a port of the complete proof
already present in the FC file, not a new mathematical result.
-/

@[expose] public section

open Erdos358 Filter Finset

/--
In [ErGr80] Erdős and Graham further asked whether there is an $A$ with $f(n)\geq 1$ for all
large $n$. Egami observed that this holds trivially for $a_n=n$, so they may have intended to
count only those representations $$n=\sum_{u\leq i\leq v}a_i$$ that use at least two consecutive
terms, which is what $g$ counts.

This follows from Tao's construction [Ta26], which gives $f(n)\gg\log n$: see
`erdos_358.parts.ii` and `one_le_g_of_two_le_f`.
-/
theorem OMA.solution : type_of% @Erdos358.erdos_358.variants.one_le := by
  obtain ⟨A, hA, hf⟩ := erdos_358.parts.ii
  refine ⟨A, hA, ?_⟩
  filter_upwards [hf, eventually_gt_atTop 0] with n hn hn₀
  exact one_le_g_of_two_le_f hA hn₀ hn
