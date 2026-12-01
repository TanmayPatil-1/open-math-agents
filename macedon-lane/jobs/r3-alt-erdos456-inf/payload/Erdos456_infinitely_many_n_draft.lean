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

public import FormalConjectures.ErdosProblems.«456»

/-!
# Erdős Problem 456 — infinitely-many-n variant, draft for
`Erdos456.erdos_456.variants.infinitely_many_n` (R3-ALT-ERDOS456-INF)

*Reference:* [erdosproblems.com/456](https://www.erdosproblems.com/456)

DRAFT — agent-produced formalization of a published result; no discovery
credit is claimed. The statement of `erdos_456.variants.infinitely_many_n`
is NOT re-declared here: it is pinned by `type_of%
@Erdos456.erdos_456.variants.infinitely_many_n` against the imported FC
declaration itself (`FormalConjectures/ErdosProblems/456.lean`, vendored FC
snapshot pin 9097e2f90e66d2f6244209cb1c07f7120d17ec53, file md5
776a7b194c7a49088ff054c8096a9852, sha256
2fb55ca466cab14893045a581f72171b51de8c84e71f0687d972d37778c805f8, 166 lines;
the `infinitely_many_n` segment is FC lines 110–154 — docstring 110–112,
attribute 113, statement 114–115, proof body 116–154). The proof body below
is ported verbatim from FC lines 116–154 (script-spliced, diff-verified
byte-identical; see CHECKPOINT.md).

PORT NOTE (one header line, zero body changes): inside the FC file the proof
sits under `namespace Erdos456`, so it names the definitions `m` and `p`
unqualified (`change m (2 ^ k) < p (2 ^ k)`, `unfold m`, `unfold p`). The
draft adds `open Erdos456 (m p)` before the theorem so those names resolve
exactly as in the FC file; the defs are NOT re-stated. The `change` /
`unfold` steps therefore unfold the same definitions as in FC. The sibling
in-tree proof `proofs/Erdos456.erdos_456.variants.m_div_n.lean` uses the same
device (`open Erdos456 (m)`) for this same FC file. No other `open` is
needed: the `[MOD n]` notation in the body is a global (unscoped) notation
in Mathlib (`Mathlib/Data/Nat/ModEq.lean:40`), and every other name in the
body is `Nat.*` / `Set.*` qualified or root-level (`sInf`, `Odd`).

Proof route (as recorded in the FC file): injective family
`j ↦ 2 ^ (2 * j + 3)` via `Set.infinite_of_injective_forall_mem`. For
`n = 2 ^ k` with `k = 2 * j + 3` (odd, `k ≥ 3`): `m n ≤ 2 ^ (k + 1)` from
`φ (2 ^ (k + 1)) = 2 ^ k`, while the least prime `q ≡ 1 [MOD 2 ^ k]`
satisfies `2 ^ k + 1 ≤ q ≤ 2 ^ (k + 1)`, forcing `q = 2 ^ k + 1`; but
`3 ∣ 2 ^ k + 1` for odd `k`, forcing `q = 3`, contradicting `2 ^ k ≥ 8`.
Hence `2 ^ (k + 1) + 1 ≤ p n` and `m n < p n`.

Dependency audit: `Erdos456.m` (FC line 44) and `Erdos456.p` (FC line 38),
both `sInf`-based noncomputable defs, come from the imported FC module;
everything else is standard Mathlib (`Nat.forall_exists_prime_gt_and_modEq`,
`Set.infinite_of_injective_forall_mem`, `Nat.pow_right_injective`,
`Nat.totient_prime_pow`, `Nat.sInf_mem`, `Nat.sInf_le`,
`Nat.add_modEq_left`, `Nat.ModEq.add_le_of_lt`, `Nat.ModEq.le_of_lt_add`,
`Odd.nat_add_dvd_pow_add_pow`, `Nat.pow_le_pow_right`, `Nat.prime_two`,
`Nat.coprime_one_left` — all verified present in the pinned Mathlib by the
STEP0 probe). Tactics used: `omega`, `norm_num`, `positivity`, `decide`,
`simp`, `dsimp`. No `FormalConjecturesUtil` or
`FormalConjecturesForMathlib` helper is used anywhere in the proof body
(the FC file itself imports `FormalConjecturesUtil` at its own top; that
comes transitively with the module import).

SIBLING-SORRY NOTE (read before judging the module build): the FC file
contains exactly five `sorry` tokens (raw grep), at FC lines 54, 64, 72, 80
and 164 — the proof bodies of the sibling declarations `erdos_456.parts.i`,
`erdos_456.parts.ii`, `erdos_456.parts.iii`, `linniks_theorem` and
`erdos_456.variants.m_div_n`. None is a dependency of this target, so no
`sorryAx` is expected in the axiom closure of `OMA.solution`; the wrapper's
plain module build is expected to exit 0 while emitting "declaration uses
'sorry'" warnings for those five siblings only — those warnings are expected
and are not part of this draft; the axiom-audit line is the decisive check.

NATIVE-CODE NOTE (P2R4-02 discipline; NO AUDIT-FLAG applies here): the
whole FC file contains zero `native` tokens (raw grep) — no `native_decide`,
no `decide +native`, no `decide +kernel` anywhere — so `Lean.ofReduceBool`
is NOT expected in the axiom closure of `OMA.solution`. The target proof's
four `decide`s (FC lines 118, 135, 147, 152) are plain kernel `decide`s on
closed propositions: `2 ≤ 2`, `2 ≠ 0`, `3 ≠ 1` (the `a ≠ 1` side of
`Nat.Prime.dvd_iff_eq` with `a = 3`), and `2 ≤ 2`. If `Lean.ofReduceBool`
nevertheless appears in the audit, the verdict is AUDIT-FLAG, not clean
PASS — see the PASS condition.

Compile note: this draft imports the FC module, so the queue wrapper
first builds that module (`lake build
'FormalConjectures.ErdosProblems.«456»'`, plain build — not `--wfail`,
per the sibling-sorry note above). No `456.olean` exists yet in the
vendored tree (verified absent this run), so the module build is
required, not optional.

Duplicate screen FRESH (this worker, 2026-11-30 ~15:20–15:35 ET):
verdict FREE — no exact-filename, content, or catalog hit for
`Erdos456.erdos_456.variants.infinitely_many_n` in the local OMA clone
(event-nov28/repo, HEAD 80a35e8e350ac442046231a08b9cf836a650d347,
re-verified via `git rev-parse HEAD`, unchanged from the STEP0 screen;
working tree has only the same two unrelated untracked reduction files);
the only repo-wide `infinitely_many_n` hit is the unrelated statement
`statements/wp-are-there-infinitely-many-newman-shanks-williams-primes.lean`;
adjacent occupied, distinct targets in the same FC file: `linniks_theorem`
and `m_div_n` (in-tree proofs exist for those only); no `OMA.solution` pin
for this id; no BACKLOG.json / queue.tsv / QRR collision (0 hits for the
full id in all three before filing). Screen expiry 2026-12-06;
ship-time re-screen still mandatory. STEP0 probe:
contribution-lane/work-r3-erdos456-infinitely-many-n/STEP0.md (md5
b8f71a0b63e03b261513ea381036d80e, re-verified this run; verdict GO —
Class A drafting, direct port); full run record:
contribution-lane/work-r3-erdos456-infinitely-many-n/CHECKPOINT.md.

AI disclosure: this draft was produced by an AI agent (Bucephalus fleet, Muse)
under the program's standing rules. The proof is a port of the complete proof
already present in the FC file, not a new mathematical result.
-/

@[expose] public section

open Erdos456 (m p)

/--
Erdős [Er79e] writes it is 'easy to show' that for infinitely many $n$ we have $m_n < p_n$.
-/
theorem OMA.solution : type_of% @Erdos456.erdos_456.variants.infinitely_many_n := by
  apply Set.infinite_of_injective_forall_mem (f := fun j : ℕ ↦ 2 ^ (2 * j + 3))
  · intro a b hab
    apply Nat.pow_right_injective (by decide) at hab
    omega
  · intro j
    let k := 2 * j + 3
    -- Witness n = 2^k for odd k ≥ 3; then m(n) ≤ 2n, while 3 ∣ n + 1 forces p(n) > 2n.
    change m (2 ^ k) < p (2 ^ k)
    have hm : m (2 ^ k) ≤ 2 ^ (k + 1) := by
      unfold m
      refine Nat.sInf_le ⟨by positivity, ?_⟩
      rw [Nat.totient_prime_pow Nat.prime_two (by omega)]
      norm_num
    have hp : 2 ^ (k + 1) + 1 ≤ p (2 ^ k) := by
      unfold p
      let q := sInf {x | x.Prime ∧ x ≡ 1 [MOD 2 ^ k]}
      change 2 ^ (k + 1) + 1 ≤ q
      have hne : {x | x.Prime ∧ x ≡ 1 [MOD 2 ^ k]}.Nonempty := by
        obtain ⟨r, _, hr, hmod⟩ := Nat.forall_exists_prime_gt_and_modEq 0
          (pow_ne_zero k (by decide)) (Nat.coprime_one_left (2 ^ k))
        exact ⟨r, hr, hmod⟩
      obtain ⟨hprime, hmod⟩ : q.Prime ∧ q ≡ 1 [MOD 2 ^ k] := Nat.sInf_mem hne
      rw [Nat.pow_succ]
      by_contra hbound
      have hxle : q ≤ 2 ^ k * 2 := by omega
      have hlower : 2 ^ k + 1 ≤ q := by
        simpa [add_comm] using hmod.symm.add_le_of_lt hprime.one_lt
      have hupper : q ≤ 2 ^ k + 1 :=
        (hmod.trans Nat.add_modEq_left.symm).le_of_lt_add (by omega)
      have hxeq : q = 2 ^ k + 1 := by omega
      have hkodd : Odd k := ⟨j + 1, by dsimp [k]; omega⟩
      have hxeqthree : q = 3 := (hprime.dvd_iff_eq (by decide)).mp (by
        rw [hxeq]
        simpa using hkodd.nat_add_dvd_pow_add_pow 2 1)
      have heighteen : 8 ≤ 2 ^ k := by
        change 2 ^ 3 ≤ 2 ^ k
        exact Nat.pow_le_pow_right (by decide) (by dsimp [k]; omega)
      omega
    omega
