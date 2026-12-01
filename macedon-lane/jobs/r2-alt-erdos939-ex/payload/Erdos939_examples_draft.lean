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

public import FormalConjectures.ErdosProblems.«939»

/-!
# Erdős Problem 939 — draft for `erdos_939.variants.examples` (R2-ALT-ERDOS939-EX)

*References:*
- [erdosproblems.com/939](https://www.erdosproblems.com/939)

DRAFT — agent-produced formalization of a published result; no discovery
credit is claimed. The statement of `erdos_939.variants.examples` is NOT
re-declared here: it is pinned by `type_of%
@Erdos939.erdos_939.variants.examples` against the imported FC declaration
itself (`FormalConjectures/ErdosProblems/939.lean`, vendored FC snapshot
pin 9097e2f90e66d2f6244209cb1c07f7120d17ec53, file md5
9c8f2737df2787c11e2ff2d0526690bc, sha256
d0be86b6940893ffd1a73a25597187ab3625578889ceeddeb3348eba14a7a180, 164
lines; the `examples` segment is FC lines 111–127 — docstring 111–115,
attribute 116, statement 117, proof 118–127; segment sha256
c8eb29045c5b4affd05a752cb8c54dc2a1029bfbd35ca791fb42fc7c0f77305f).
The proof body below is ported verbatim from FC lines 118–127
(script-spliced, diff-verified byte-identical; proof-body sha256
ab77676788f443a688a7e5514b0a290989707a9a0921718d223bf87fe7962042).

Proof route (as recorded in the FC file): Cambie found examples of the sum
of `r - 2` coprime `r`-powerful numbers being itself `r`-powerful. For
`r = 5`:
$$3^7\cdot 61^5 = 2^8\cdot3^{10}\cdot 5^7 + 2^{12}\cdot 23^6 + 11^5\cdot 13^5.$$
The proof instantiates `r = 5` and the witness set
`{2^8 * 3^10 * 5^7, 2^12 * 23^6, 11^5 * 13^5}`, discharges coprimality
(`Finset.Coprime`, via `aesop`) and the `5`-powerful conditions (`Nat.Full`,
via `norm_num [Nat.Full, Nat.primeFactors, Nat.primeFactorsList]`).

Namespace note (read before editing): the spliced proof body refers to the
bare identifier `Erdos939Sums` (FC line 120, `unfold Erdos939Sums`). In the
FC file that name resolves inside `namespace Erdos939` (the definition
`Erdos939Sums` is FC lines 53–56, full name `Erdos939.Erdos939Sums`), so
this draft opens that namespace (`open Erdos939` below) to keep the body
byte-identical to FC lines 118–127. Do NOT "fix" the body by qualifying the
name — the open is the port, and the byte-identity check in CHECKPOINT.md
covers the body. (Precedent for the alternative one-token qualification:
the Erdos602 disproof filing; here the open preserves byte-identity.)

Helper / dependency audit: the target proof needs NO in-file helper
declarations — its only in-file dependency is the definition
`Erdos939Sums` (FC lines 53–56), used in the statement itself (closure
CLEAN, 1 theorem node + the def, depth 0, per the step-0 probe).
Comment-stripped audit of the segment (FC lines 111–127): 0 placeholder
tokens, 0 `native_decide`, 0 `decide +native`, 0 `native` occurrences at
all. NO AUDIT-FLAG applies: `Lean.ofReduceBool` is NOT expected in the
axiom closure of `OMA.solution`. The sibling declarations of the same FC
file (`erdos_939`, `variants.finite`, `variants.infinite_of_six_le`,
`variants.triples`, `variants.seven`, `variants.eight`) are separate
targets, are not dependencies of this proof, and are not re-proved here;
several are unproved in the FC file (placeholder bodies at FC lines 62,
78, 93, 109, 133, 144 — all outside this segment), which is why the module
build in the wrapper is a plain build, not `--wfail`. Those placeholders
are not referenced by the `examples` proof, so no `sorryAx` is expected in
its axiom closure either.

Compile note: this draft imports the FC module, so the queue wrapper
first builds that module (`lake build
'FormalConjectures.ErdosProblems.«939»'`, plain build — not `--wfail`).
No `939.olean` exists yet in the vendored tree (the ErdosProblems build
dir holds 26 other modules), so the module build is required, not
optional; a plain build is expected to exit 0 with placeholder warnings
from the unproved siblings, which are not part of this draft.

AI disclosure: this draft was produced by an AI agent (Bucephalus fleet, Muse)
under the program's standing rules. The proof is a port of the complete proof
already present in the FC file, not a new mathematical result.
-/

@[expose] public section

open Nat

-- `open Erdos939`: the spliced body (below) uses the bare `Erdos939Sums`
-- (FC line 120), which is `Erdos939.Erdos939Sums` in the FC file
-- (defined FC lines 53–56 inside `namespace Erdos939`). The open keeps the
-- body byte-identical to FC lines 118–127; see the header note above.
open Erdos939

/--
Cambie has found several examples of the sum of $r - 2$ coprime $r$-powerful numbers being itself
$r$-powerful. For example when $r=5$ we have
$$3^7\cdot 61^5 = 2^8\cdot3^{10}\cdot 5^7 + 2^{12}\cdot 23^6 + 11^5\cdot 13^5$$.
-/
theorem OMA.solution : type_of% @Erdos939.erdos_939.variants.examples := by
  use 5
  simp only [ge_iff_le, reduceLeDiff, true_and]
  unfold Erdos939Sums
  simp [Set.Nonempty]
  use {2^8 * 3^10 * 5^7, 2^12 * 23^6, 11^5 * 13^5}
  simp
  constructor
  · unfold Finset.Coprime
    aesop
  · norm_num [Nat.Full, Nat.primeFactors, Nat.primeFactorsList]
