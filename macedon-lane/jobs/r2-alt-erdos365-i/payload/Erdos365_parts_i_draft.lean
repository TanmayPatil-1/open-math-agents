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

public import FormalConjectures.ErdosProblems.«365»

/-!
# Erdős Problem 365 — draft for `erdos_365.parts.i` (R2-ALT-ERDOS365-I)

*References:*
- [erdosproblems.com/365](https://www.erdosproblems.com/365)
- [Go70] Golomb, S. W., *Powerful numbers*. Amer. Math. Monthly (1970), 848-855.
- [Gu04] Guy, R. K., *Unsolved problems in number theory* (2004), Problem B16.
- [Wa76] Walker, D. T., *Consecutive integer pairs of powerful numbers and related
  Diophantine equations*. Fibonacci Quart. (1976), 111-116.

DRAFT — agent-produced formalization of a published result; no discovery
credit is claimed. The statement of `erdos_365.parts.i` is NOT
re-declared here: it is pinned by `type_of%
@Erdos365.erdos_365.parts.i` against the imported FC declaration
itself (`FormalConjectures/ErdosProblems/365.lean`, vendored FC snapshot
pin 9097e2f90e66d2f6244209cb1c07f7120d17ec53, file md5
54c5de3dba1bec876d4ac3a5ec5fedb5, sha256
1517c6455927b84159b07f4aa81a299bb4422923fec4da551b122237062e082a, 98
lines; the `parts.i` segment is FC lines 70–87 — docstring 70–78,
attribute 79, statement 80–82, proof 83–87; segment sha256
ea43eec53099d40bcfbb243ffdfb3fcb106caddd72d746af58ac5c1289b7f5a9). The
proof body below is ported verbatim from FC lines 83–87
(script-spliced, diff-verified byte-identical; proof-body sha256
61ef7be067ac3e4ceb3a6e7f096dfa449222004cdc28e6261980b206809c2fc1).

Proof route (as recorded in the FC file): Golomb [Go70] observed that
both $12167=23^3$ and $12168=2^3 3^2 13^2$ are powerful and neither is a
square, so not every consecutive powerful pair contains a square. The
proof takes the in-file helper `golomb_pair`, applies the assumed
universal statement at $n = 12167$, and discharges both cases with the
helper's non-square facts.

Helper / dependency audit: the target proof needs exactly one in-file
helper declaration, `Erdos365.golomb_pair` (FC lines 33–68, proved, no
`sorry`), which is public in the imported FC module and is referenced
unqualified in the ported body via `open Erdos365` in this draft. The
helper's own proof uses only `Nat.Powerful`, `Nat.mem_primeFactors`,
`Nat.prime_eq_prime_of_dvd_pow`, `IsSquare`, and the Mathlib tactics
`norm_num`, `nlinarith`, `omega` — all evidenced in-tree in the OMA
repo (see STEP0 §3). Comment-stripped audit of the target segment (FC
lines 70–87): 0 placeholder tokens, 0 `native_decide`, 0 `decide +native`,
0 `native` occurrences at all; the proof uses no `decide` at all. NO
AUDIT-FLAG applies: `Lean.ofReduceBool` is NOT expected in the axiom
closure of `OMA.solution`. The sibling declaration `erdos_365.parts.ii`
is a separate, still-open target (placeholder body at FC line 96); it is
not a dependency of this proof and is not re-proved here, which is why
the module build in the wrapper is a plain build, not `--wfail`. That
placeholder is not referenced by the `parts.i` proof, so no `sorryAx`
is expected in its axiom closure either.

Compile note: this draft imports the FC module, so the queue wrapper
first builds that module (`lake build
'FormalConjectures.ErdosProblems.«365»'`, plain build — not `--wfail`).
No `365.olean` exists yet in the vendored tree (the ErdosProblems build
dir holds 26 other modules), so the module build is required, not
optional; a plain build is expected to exit 0 with a placeholder warning
from the unproved sibling `parts.ii`, which is not part of this draft.

AI disclosure: this draft was produced by an AI agent (Bucephalus fleet, Muse)
under the program's standing rules. The proof is a port of the complete proof
already present in the FC file, not a new mathematical result.
-/

@[expose] public section

open Erdos365

/--
Do all pairs of consecutive powerful numbers $n$ and $n+1$ come from solutions to Pell
equations? In other words, must either $n$ or $n+1$ be a square?

The answer to the first question is no: Golomb [Go70] observed that both $12167=23^3$ and
$12168=2^3 3^2 13^2$ are powerful.

We require $n>0$ since `Nat.Powerful` also includes $0$.
-/
theorem OMA.solution : type_of% @Erdos365.erdos_365.parts.i := by
  intro h
  obtain ⟨hA, hB, hnA, hnB⟩ := golomb_pair
  rcases h 12167 (by norm_num) hA hB with hs | hs
  · exact hnA hs
  · exact hnB hs
