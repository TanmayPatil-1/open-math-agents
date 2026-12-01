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

public import FormalConjecturesUtil

/-!
# Erdős Problem 366 — draft for `erdos_366.variants.three_two` (P2R2-09)

*Reference:* [erdosproblems.com/366](https://www.erdosproblems.com/366)

DRAFT — agent-produced formalization (Bucephalus / Macedon fleet, Muse);
no discovery credit is claimed. The statement of `erdos_366.variants.three_two`
below is byte-identical to `FormalConjectures/ErdosProblems/366.lean`
(vendored FC snapshot, file md5 9650ad6a3519ab61aef3a5604c7e4c4a).

Attribution: Golomb [Go70] — 12167 = 23³ is 3-full and 12168 = 2³·3²·13²
is 2-full, so (8, 9) is not the unique consecutive 3-full/2-full pair.
The proof below is the FC file's own proof, ported verbatim.

Record correction (read from the FC file, 2026-11-29): the scan record
described the proof as "`norm_num` on the in-file `golomb_pair` test lemma".
The FC file contains NO `golomb_pair` lemma; the in-file proof is the
two-line `refine` / `norm_num +contextual` argument reproduced below, and
that is what this draft ports. No helper lemma ports alongside — the proof
is self-contained modulo the `Nat.Full` / `Nat.primeFactors` API in
`FormalConjecturesUtil`.
-/

@[expose] public section

namespace Erdos366

/--
Erdős and Graham asked whether $(8, 9)$ is the only pair of consecutive integers $n$, $n+1$
with $n$ $3$-full and $n+1$ $2$-full. The answer is no: $12167 = 23^3$ and
$12168 = 2^3 3^2 13^2$ is another such pair, already known to Golomb [Go70].
-/
@[category research solved, question, AMS 11]
theorem erdos_366.variants.three_two :
    ¬ ∀ n > 0, (3).Full n ∧ (2).Full (n + 1) → n = 8 := by
  refine fun h ↦ absurd (h 12167 (by norm_num) ?_) (by norm_num)
  norm_num +contextual [Nat.Full, Nat.primeFactors, Nat.primeFactorsList]

end Erdos366
