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
# Erdős Problem 399 — draft for `erdos_399` (P2R2-01)

*References:*
 - [erdosproblems.com/399](https://www.erdosproblems.com/399)
 - [ErOb37] Erdős, P. and Obláth, R., "Über diophantische Gleichungen der
   Form n!=x^p+y^p und n!±m!=x^p." Acta Litt. ac Sci. Reg. Univ. Hung.
   Fr.-Jos., Sect. Sci. Math. (1937), 241-255.
 - [Gu04] Guy, Richard K., Unsolved problems in number theory. (2004).

DRAFT — agent-produced formalization of a published result; no discovery
credit is claimed. The statement of `erdos_399` below is byte-identical to
`FormalConjectures/ErdosProblems/399.lean` (vendored FC snapshot, pin
9097e2f90e66d2f6244209cb1c07f7120d17ec53, file md5
3261d009b9d064c3983c18fe52dd53ec). The sibling declarations of that file
(`erdos_399.variants.erdos_oblath`, `erdos_399.variants.pollack_shapiro`,
`erdos_399.variants.cambie`, `erdos_399.variants.sum_two_squares`) are
separate targets and are not included here; the first, second and fourth
are already proved in the OMA tree.

Proof route (as recorded in the FC file): explicit witness
(n, x, y, k) = (10, 48, 36, 4), closed by `by decide`
(10! + 36^4 = 48^4; the counterexample is due to Jonas Barfield, as the
FC file records). The FC file's own Lean proof ("formalized in Lean by Lu
using Codex") is ported verbatim below.

AI disclosure: this draft was produced by an AI agent (Bucephalus fleet, Muse)
under the program's standing rules. The proof is a port of the complete proof
already present in the FC file, not a new mathematical result.
-/

@[expose] public section

open Nat

namespace Erdos399

/--
Is it true that there are no solutions to `n! = x^k ± y^k` with `x,y,n ∈ ℕ`, `x*y > 1`, and
`k > 2`?

The answer is no: Jonas Barfield found the counterexample `10! = 48^4 - 36^4` (equivalently,
`10! + 36^4 = 48^4`).

This is discussed in problem D2 of Guy's collection [Gu04].

This was formalized in Lean by Lu using Codex.
-/
@[category research solved, question, AMS 11]
theorem erdos_399 :
    ∃ (n x y k : ℕ), 1 < x * y ∧ 2 < k ∧ (n ! = x ^ k + y ^ k ∨ n ! + y ^ k = x ^ k) := by
  exact ⟨10, 48, 36, 4, by decide⟩

end Erdos399
