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
# Erdős Problem 1209 — part (i), draft for
`Erdos1209.erdos_1209.parts.i` (P2R5-47)

*References:*
- [erdosproblems.com/1209](https://www.erdosproblems.com/1209)
- [erdosproblems.com/429](https://www.erdosproblems.com/429)
- [erdosproblems.com/1102](https://www.erdosproblems.com/1102)
- [Er80] Erdős, Paul, *A survey of problems in combinatorial number theory*.
  Ann. Discrete Math. (1980), 89-115.

DRAFT — agent-produced formalization of a published result; no discovery
credit is claimed. The statement of `erdos_1209.parts.i` is NOT re-declared
here: it is pinned by `type_of% @Erdos1209.erdos_1209.parts.i` against the
imported FC declaration itself
(`FormalConjectures/ErdosProblems/1209.lean`, vendored FC snapshot pin
9097e2f90e66d2f6244209cb1c07f7120d17ec53, file md5
d42a0f3fb7865fe075513546fd4b2911, sha256
590753cec278df1bcaf4ac269dfbaa20bc8a859cd5d80e685c795640d28b2416,
225 lines; the `parts.i` segment is FC lines 76–113 — docstring 76–87,
attribute 88, statement 89–92, proof 93–113; segment sha256
24a452cdcf780eb9be07a416c2dd41bc280b5dd2c8e2a17f1960566a0bb865e9).
The proof body below is ported verbatim from FC lines 93–113
(script-spliced, diff-verified byte-identical; proof-body sha256
5e426a10492265479095d03f8d6374a1da03462efde16a45e3c217f127e961ff).
The `open Erdos1209` below is what lets the spliced body resolve its
in-file helper names (`seq`, `seq_zero_spec`, `seq_succ_spec`) exactly
as they resolve inside the FC module's own namespace — the same device
as the P2R5-09 Erdos210 draft (`open Erdos210 ...`).

Proof route (as recorded in the FC file): given any growth bound `f`,
build the counterexample sequence `seq f` — `seq f 0` a prime at least
`f 0`, and `seq f (k + 1)` a prime larger than `seq f k` and `f (k + 1)`
with `(k + 1) + seq f (k + 1)` composite (Dirichlet: pick a prime
`q > k`, then a prime `p ≡ -k (mod q)`). Then `seq f` is strictly
monotone, dominates `f`, and consists of primes, so `n = 0` witnesses
`∃ n, ∀ k, (n + seq f k).Prime` — yet the set of such `n` is contained
in `{0}` (any `n ≠ 0` fails at `k = n - 1`, since
`(n - 1) + 1 + seq f (n - 1) = n + seq f (n - 1)` is composite), hence
finite, contradicting the claimed infinitude.

In-file dependencies (closure 4 nodes, depth 2 per DISC-SCAN5):
`Erdos1209.exists_prime_gt_not_prime_add` (FC lines 37–54 — docstring
37–38, attribute 39, declaration 40–54; Dirichlet step),
`Erdos1209.seq` (FC lines 56–61 — docstring 56–57, definition 58–61),
`Erdos1209.seq_zero_spec` (FC lines 63–66 — docstring 63, attribute 64,
declaration 65–66) and `Erdos1209.seq_succ_spec` (FC lines 68–74 —
docstring 68, attribute 69, declaration 70–74). The target uses `seq`,
`seq_zero_spec` and `seq_succ_spec` directly; `seq` and `seq_succ_spec`
in turn use `exists_prime_gt_not_prime_add`. All four are used from the
imported FC module exactly as the FC proof does; everything else is
Mathlib (`strictMono_nat_of_lt_succ`, `Set.finite_singleton`,
`Set.mem_singleton_iff`, `omega`, `simpa`).

Helper audit: the target segment (FC lines 76–113) and all four
dependency segments are sorry-free and native-free — comment-stripped
check (nesting-aware strip): 0 `sorry` / `admit` / `native_decide` /
`decide` tokens, and the word `native` occurs nowhere in the entire FC
file. No AUDIT-FLAG: `#print axioms OMA.solution` is expected to list
only `propext` / `Classical.choice` / `Quot.sound` (no `sorryAx`, no
`Lean.ofReduceBool`; if `Lean.ofReduceBool` nevertheless appears, the
verdict is AUDIT-FLAG, not a clean PASS, per the P2R4-02 discipline).

Sibling note: the same FC file's part (ii) (`erdos_1209.parts.ii`, FC
lines 151–184, proved in-file — the squarefree variant, a separate
target) and its helpers (`exists_prime_gt_not_squarefree_add`,
`seq'`, `seq'_succ_spec`, FC lines 116–149) are NOT dependencies of
this target. The file's only placeholder tokens are the four proofs
of part (iii) (`erdos_1209.parts.iii.a`–`.d`, FC lines 197, 205, 213,
221 — one token each, lines 199, 207, 215, 223), none of them a
dependency. Consequently the queue wrapper builds the FC module with
a plain `lake build` (NOT `--wfail`): the build is expected to exit 0
while emitting sorry warnings for the four part-(iii) siblings only;
those warnings are not part of this draft, and `OMA.solution` does not
transitively depend on any placeholder, so no `sorryAx` is expected in
its axiom closure.

Compile note: this draft imports the FC module, so the queue wrapper
first builds that module (`lake build
'FormalConjectures.ErdosProblems.«1209»'`, plain build — not
`--wfail`, per the sibling note above). No `1209` olean exists yet in
the vendored tree, so the module build is required, not optional.

AI disclosure: this draft was produced by an AI agent (Bucephalus fleet, Muse)
under the program's standing rules. The proof is a port of the complete proof
already present in the FC file, not a new mathematical result.
-/

@[expose] public section

open Erdos1209

/--
Let $A = \\{a_1 < a_2 < \\cdots\\}$ be a sequence of integers which tends
to infinity sufficiently fast. If there is an $n$ such that all $n + a_k$
are primes then must there exist infinitely many such $n$?

No: the sequence `seq f` built from any growth bound `f` is a
counterexample — it grows arbitrarily fast, yet the only $n$ with all
$n + a_k$ prime is $n = 0$.
-/
theorem OMA.solution : type_of% @Erdos1209.erdos_1209.parts.i := by
  rintro ⟨f, hf⟩
  have hmono : StrictMono (seq f) :=
    strictMono_nat_of_lt_succ fun k => lt_of_le_of_lt (le_max_left _ _) (seq_succ_spec f k).1
  have hbound : ∀ k, f k ≤ seq f k := by
    intro k
    cases k with
    | zero => exact (seq_zero_spec f).1
    | succ k => exact (lt_of_le_of_lt (le_max_right _ _) (seq_succ_spec f k).1).le
  have hprime : ∀ k, (seq f k).Prime := by
    intro k
    cases k with
    | zero => exact (seq_zero_spec f).2
    | succ k => exact (seq_succ_spec f k).2.1
  have hinf := hf (seq f) hmono hbound ⟨0, fun k => by simpa using hprime k⟩
  -- but the set is contained in `{0}`
  refine hinf ((Set.finite_singleton 0).subset fun n hn => ?_)
  rw [Set.mem_singleton_iff]
  by_contra hn0
  exact (seq_succ_spec f (n - 1)).2.2 (by
    have := hn n
    rwa [show n - 1 + 1 = n by omega] )
