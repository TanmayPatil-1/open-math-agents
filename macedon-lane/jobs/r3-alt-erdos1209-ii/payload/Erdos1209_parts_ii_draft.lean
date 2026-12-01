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

public import FormalConjectures.ErdosProblems.«1209»

/-!
# Erd\u0151s Problem 1209 \u2014 part (ii), draft for
`Erdos1209.erdos_1209.parts.ii` (R3-ALT-ERDOS1209-II)

*References:*
- [erdosproblems.com/1209](https://www.erdosproblems.com/1209)
- [erdosproblems.com/429](https://www.erdosproblems.com/429)
- [erdosproblems.com/1102](https://www.erdosproblems.com/1102)
- [Er80] Erd\u0151s, Paul, *A survey of problems in combinatorial number theory*.
  Ann. Discrete Math. (1980), 89-115.

DRAFT \u2014 agent-produced formalization of a published result; no discovery
credit is claimed. The statement of `erdos_1209.parts.ii` is NOT re-declared
here: it is pinned by `type_of% @Erdos1209.erdos_1209.parts.ii` against the
imported FC declaration itself
(`FormalConjectures/ErdosProblems/1209.lean`, vendored FC snapshot pin
9097e2f90e66d2f6244209cb1c07f7120d17ec53, file md5
d42a0f3fb7865fe075513546fd4b2911, sha256
590753cec278df1bcaf4ac269dfbaa20bc8a859cd5d80e685c795640d28b2416,
225 lines; the `parts.ii` segment is FC lines 151\u2013182 \u2014 docstring
151\u2013155, attribute 156, statement 157\u2013160, proof 161\u2013182;
segment sha256
9021d34291cb0676cbd7d802b4bc84c389644e95c87807653d0d0924621ac027).
The proof body below is ported verbatim from FC lines 161\u2013182
(script-spliced, diff-verified byte-identical; proof-body sha256
b96155590c7dde72066ea084be02727f4aca9829598155bc07a8423d18768c3e).
The `open Erdos1209` below is what lets the spliced body resolve its
in-file helper names (`seq'`, `seq'_succ_spec`,
`exists_prime_gt_not_squarefree_add`) exactly as they resolve inside
the FC module's own namespace \u2014 the same device as the P2R5-47
Erdos1209 parts.i draft (`open Erdos1209 ...`).

LINE-RANGE CORRECTION (carried from STEP0.md): the P2R5-47 QRR filing
described `parts.ii` as "FC lines 151\u2013184". Direct read shows the
proof body ends at line 182
(`rwa [show n - 1 + 1 = n by omega]`), lines 183\u2013184 are blank, and
the next declaration block starts at line 185 (`set_option \u2026`).
The correct segment is 151\u2013182; no content difference.

Proof route (as recorded in the FC file): given any growth bound `f`,
build the counterexample sequence `seq' f` \u2014 `seq' f 0` a prime at
least `f 0`, and `seq' f (k + 1)` a prime larger than `seq' f k` and
`f (k + 1)` with `(k + 1) + seq' f (k + 1)` NOT squarefree (Dirichlet:
pick a prime `q > k`, then a prime `p \u2261 -k (mod q\u00b2)`, so
`q\u00b2 \u2223 k + p`). Then `seq' f` is strictly monotone, dominates
`f`, and consists of primes, so `n = 0` witnesses
`\u2203 n, \u2200 k, Squarefree (n + seq' f k)` \u2014 yet the set of
such `n` is contained in `{0}` (any `n \u2260 0` fails at `k = n - 1`,
since `(n - 1) + 1 + seq' f (n - 1) = n + seq' f (n - 1)` is not
squarefree), hence finite, contradicting the claimed infinitude.

In-file dependencies (closure 3 nodes, depth 2 per STEP0.md):
`Erdos1209.exists_prime_gt_not_squarefree_add` (FC lines 116\u2013136
\u2014 docstring 116\u2013117, attribute 118, declaration 119\u2013136;
Dirichlet step), `Erdos1209.seq'` (FC lines 137\u2013141 \u2014
docstring 137, definition 138\u2013141) and
`Erdos1209.seq'_succ_spec` (FC lines 143\u2013150 \u2014 docstring 143,
attribute 144, declaration 145\u2013150). The target uses `seq'` and
`seq'_succ_spec` directly (plus `Nat.exists_infinite_primes` inline
for the `k = 0` base case \u2014 there is no `seq'_zero_spec` helper;
unlike `parts.i`, the base case is inlined as
`h0 := Classical.choose_spec (Nat.exists_infinite_primes (f 0))`);
`seq'` and `seq'_succ_spec` in turn use
`exists_prime_gt_not_squarefree_add`. All three are used from the
imported FC module exactly as the FC proof does; everything else is
Mathlib (`Nat.exists_infinite_primes`, `strictMono_nat_of_lt_succ`,
`Set.finite_singleton`, `Set.mem_singleton_iff`,
`Nat.Prime.squarefree` (via `(hprime k).prime.squarefree`), `omega`,
`simpa`).

Helper audit: the target segment (FC lines 151\u2013182) and all three
dependency segments are sorry-free and native-free \u2014 comment-stripped
check (nesting-aware strip): 0 `sorry` / `admit` / `native_decide` /
`decide` tokens, and the word `native` occurs nowhere in the entire FC
file. No AUDIT-FLAG: `#print axioms OMA.solution` is expected to list
only `propext` / `Classical.choice` / `Quot.sound` (no `sorryAx`, no
`Lean.ofReduceBool`; if `Lean.ofReduceBool` nevertheless appears, the
verdict is AUDIT-FLAG, not a clean PASS, per the P2R4-02 discipline).

Sibling note: the same FC file's part (i) (`erdos_1209.parts.i`, FC
lines 76\u2013113, proved in-file \u2014 the prime variant, a separate
target already drafted as P2R5-47) and its helpers
(`exists_prime_gt_not_prime_add`, `seq`, `seq_zero_spec`,
`seq_succ_spec`, FC lines 37\u201374) are NOT dependencies of this
target. The file's only placeholder tokens are the four proofs
of part (iii) (`erdos_1209.parts.iii.a`\u2013`.d`, FC lines 197, 205,
213, 221 \u2014 one token each, lines 199, 207, 215, 223), none of them
a dependency. Consequently the queue wrapper builds the FC module with
a plain `lake build` (NOT `--wfail`): the build is expected to exit 0
while emitting sorry warnings for the four part-(iii) siblings only;
those warnings are not part of this draft, and `OMA.solution` does not
transitively depend on any placeholder, so no `sorryAx` is expected in
its axiom closure.

Compile note: this draft imports the FC module, so the queue wrapper
first builds that module (`lake build
'FormalConjectures.ErdosProblems.\u00ab1209\u00bb'`, plain build \u2014 not
`--wfail`, per the sibling note above). No `1209` olean exists yet in
the vendored tree, so the module build is required, not optional.

AI disclosure: this draft was produced by an AI agent (Bucephalus fleet, Muse)
under the program's standing rules. The proof is a port of the complete proof
already present in the FC file, not a new mathematical result.
-/

@[expose] public section

open Erdos1209

/--
What if we ask for $n+a_k$ to be squarefree instead of prime?

A similar construction provides a counterexample to the squarefree question.
-/
theorem OMA.solution : type_of% @Erdos1209.erdos_1209.parts.ii := by
  rintro ⟨f, hf⟩
  have h0 := Classical.choose_spec (Nat.exists_infinite_primes (f 0))
  have hmono : StrictMono (seq' f) :=
    strictMono_nat_of_lt_succ fun k => lt_of_le_of_lt (le_max_left _ _) (seq'_succ_spec f k).1
  have hbound : ∀ k, f k ≤ seq' f k := by
    intro k
    cases k with
    | zero => exact h0.1
    | succ k => exact (lt_of_le_of_lt (le_max_right _ _) (seq'_succ_spec f k).1).le
  have hprime : ∀ k, (seq' f k).Prime := by
    intro k
    cases k with
    | zero => exact h0.2
    | succ k => exact (seq'_succ_spec f k).2.1
  have hinf := hf (seq' f) hmono hbound
    ⟨0, fun k => by simpa using (hprime k).prime.squarefree⟩
  refine hinf ((Set.finite_singleton 0).subset fun n hn => ?_)
  rw [Set.mem_singleton_iff]
  by_contra hn0
  exact (seq'_succ_spec f (n - 1)).2.2 (by
    have := hn n
    rwa [show n - 1 + 1 = n by omega])
