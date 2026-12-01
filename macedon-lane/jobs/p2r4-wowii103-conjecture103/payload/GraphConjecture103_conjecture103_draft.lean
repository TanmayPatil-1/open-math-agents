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

public import FormalConjectures.WrittenOnTheWallII.GraphConjecture103

/-!
# Written on the Wall II — Conjecture 103 — draft for `conjecture103` (P2R4-01)

*Reference:*
[E. DeLaVina, Written on the Wall II, Conjectures of Graffiti.pc](http://cms.dt.uh.edu/faculty/delavinae/research/wowII/)

DRAFT — agent-produced formalization of a published result; no discovery
credit is claimed. The statement of `conjecture103` is NOT re-declared
here: it is pinned by `type_of%
@WrittenOnTheWallII.GraphConjecture103.conjecture103` against the
imported FC declaration itself
(`FormalConjectures/WrittenOnTheWallII/GraphConjecture103.lean`, vendored
FC snapshot pin 9097e2f90e66d2f6244209cb1c07f7120d17ec53, file md5
bfa8caaf7cecb503a91d87aaa40ceeb0, 110 lines; the `conjecture103` segment
is FC lines 95–108 — attribute 95, statement 96–99, proof 100–108).
The proof body below is ported verbatim from FC lines 100–108.

Proof route (as recorded in the FC file): the conjecture — for a simple
connected graph `G`, `α(G) ≤ ⌊b(G) − ln(ecc_avg(G))⌋` — is false. The
explicit 11-vertex counterexample `wowii103Counterexample` (a triangle
with four leaves on each of two vertices) has independence number 9,
largest induced bipartite subgraph size 10, and average eccentricity
30/11; since `1 < ln(30/11) < 2`, the proposed upper bound is 8 < 9.
The proof instantiates the hypothesis at the counterexample, rewrites
with the helper values, and closes by `Int.floor_eq_iff` + `norm_num` +
`linarith` over `one_lt_log_thirty_eleven_and_lt_two`.

Helpers (all in the imported FC module, all proved in-file — the file
contains zero placeholder-tactic tokens, raw grep-verified):
`wowii103Counterexample` (abbrev, FC line 36),
`wowii103Counterexample_connected` (line 45),
`wowii103Counterexample_indepNum` (line 50),
`wowii103Counterexample_bipartiteSize` (line 56),
`wowii103Counterexample_averageEccentricity` (line 63),
`one_lt_log_thirty_eleven_and_lt_two` (line 74). No other declarations
live in the FC file, so there are no unproved siblings. Two helpers
(`wowii103Counterexample_indepNum`,
`wowii103Counterexample_bipartiteSize`) close their finite checks with
`decide +native` (FC lines 52 and 59); the ported proof body itself uses no
`decide` at all. AUDIT-FLAG (P2R4-02 LESSON, recorded — not a defect, do
not re-classify on the queue-master's or any worker's own authority): the
two `decide +native` helpers are native-code proofs, so `OMA.solution`
transitively depends on them and `#print axioms OMA.solution` is EXPECTED
to list `Lean.ofReduceBool` in addition to `propext` /
`Classical.choice` / `Quot.sound`. If it does, the verdict is AUDIT-FLAG
(not a clean PASS): the queue-master / GPT adjudicates whether to accept
`Lean.ofReduceBool` or re-classify to Class B and replace the native
helpers with kernel `decide` (P2R4-07 discipline). Do not record a clean
PASS while `Lean.ofReduceBool` is present. This flag is also recorded in
the wrapper header and the QRR entry.
The wrapper's axiom audit confirms the closure of `OMA.solution`.

Compile note: this draft imports the FC module, so the queue wrapper
first builds that module (`lake build
'FormalConjectures.WrittenOnTheWallII.GraphConjecture103'`, plain build —
the FC module has no built olean in the vendored tree). The imported
module's declarations are all proved, so no placeholder warning from it
is expected.

AI disclosure: this draft was produced by an AI agent (Bucephalus fleet, Muse)
under the program's standing rules. The proof is a port of the complete proof
already present in the FC file, not a new mathematical result.
-/

@[expose] public section

open SimpleGraph
open WrittenOnTheWallII.GraphConjecture103

/-- The independence-number bound `α(G) ≤ ⌊b(G) − ln(ecc_avg(G))⌋` fails
for connected graphs: the 11-vertex counterexample has `α = 9` but the
proposed bound is `8`. (Written on the Wall II, Conjecture 103.) -/
theorem OMA.solution : type_of% @WrittenOnTheWallII.GraphConjecture103.conjecture103 := by
  intro h
  have hbad := h (Fin 11) wowii103Counterexample wowii103Counterexample_connected
  rw [wowii103Counterexample_indepNum, b, wowii103Counterexample_bipartiteSize,
    wowii103Counterexample_averageEccentricity] at hbad
  have hfloor : ⌊(10 : ℝ) - Real.log (30 / 11 : ℝ)⌋ = (8 : ℤ) := by
    rw [Int.floor_eq_iff]
    constructor <;> norm_num <;> linarith [one_lt_log_thirty_eleven_and_lt_two.1,
      one_lt_log_thirty_eleven_and_lt_two.2]
  norm_num [hfloor] at hbad
