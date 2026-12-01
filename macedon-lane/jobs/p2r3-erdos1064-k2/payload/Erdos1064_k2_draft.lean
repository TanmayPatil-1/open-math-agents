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
import FormalConjectures.ErdosProblems.«1064»
import Mathlib

/-!
# Erdős Problem 1064 — draft for `erdos_1064.variants.k2` (P2R3-05)

*References:*
- [erdosproblems.com/1064](https://www.erdosproblems.com/1064)
- [LuPo02] Luca, Florian and Pomerance, Carl, *On some problems of
  Mąkowski-Schinzel and Erdős concerning the arithmetical functions φ and σ*.
  Colloq. Math. (2002), 111–130. (The density-1 context of the main
  declaration, as recorded in the FC file.)
- [GLW01] Grytczuk, A. and Luca, F. and Wójtowicz, M., *A conjecture of Erdős
  concerning inequalities for the Euler totient function*. (The infinitude
  result ported here, as recorded in the FC file's docstring for `k2`.)

DRAFT — agent-produced verified port; NO discovery credit is claimed. The
mathematics is Luca–Pomerance / Grytczuk–Luca–Wójtowicz; the Lean proof below
is the complete proof already present in the FC file, ported verbatim.

## Form of this draft

The FC file `FormalConjectures/ErdosProblems/1064.lean` (vendored FC snapshot,
FC pin `9097e2f90e66d2f6244209cb1c07f7120d17ec53`) already contains a complete
proof of `Erdos1064.erdos_1064.variants.k2` — the set
`{n | φ n < φ (n - φ n)}` is infinite — via the explicit infinite family
`n = 30 * 2 ^ k` with the totient computations `φ (30 * 2 ^ k) = 8 * 2 ^ k`
and `φ (22 * 2 ^ k) = 10 * 2 ^ k`. The proof is self-contained: it does NOT
depend on the file's main declaration `erdos_1064` (unproved in the FC
file) or on the sibling `erdos_1064.variants.general_function` (also
unproved in the FC file, a separate target, not included here). This draft therefore
imports the FC module itself and closes with
`theorem OMA.solution : type_of% @Erdos1064.erdos_1064.variants.k2`, whose
proof is the FC file's own proof body, ported verbatim. Statement fidelity is
by the `type_of%` pin against the imported FC declaration itself — no
statement is re-declared.

Source pins: OMA-clone snapshot of the FC file
(`event-nov28/repo/data/fc_files.json.gz`, 79 lines, md5
`eb20b36682f3499159c819d990e0d33f`, sha256
`518e11dc3ca03afb531b9d17d74b9ac8e38666dd62d8940ef1e7308b1462536d`);
vendored FC tree file (`event-nov28/lean-proj/formal-conjectures/
FormalConjectures/ErdosProblems/1064.lean`, 93 lines, md5
`be424b287c3e249adf9d04ecd3f7c260`, sha256
`cb14f6e4a75a0027093423c62fbd8a9f58aaf1c4cc23d9f0db750b257548ef7a` —
differs from the snapshot ONLY by the 15-line Apache license header the
snapshot strips). The `k2` segment (docstring + statement + proof body:
snapshot lines 28–59, vendored lines 43–74) is script-diff-verified
byte-identical between the two (segment sha256
`f031fdbeed29f651154caf70a56e69fb534903c775db2d10c5f5c7d45afe5eb4`);
statement line sha256
`1613f039f4278d4d6514e553c835c584a2d0180196c4e6282c5579dc45bfd4ef`.
The segment contains no placeholder tactics.

Fresh duplicate/occupancy re-screen at staffing time 2026-11-30 ~01:50 ET
against the local OMA clone (event-nov28/repo, HEAD
`80a35e8e350ac442046231a08b9cf836a650d347`, re-verified, UNCHANGED from the
Nov 28 snapshot the scan used): no exact-filename file for
`Erdos1064.erdos_1064.variants.k2` in proofs/ + statements/ + reductions/
(incl. module-prefix variants and `.R*` suffixes; the `Erdos1064` neighbours
present are the main `erdos_1064` proof and the `variants.general_function`
proof — different declarations); distinctive-fragment filename search finds
no file targeting this declaration (the only `*k2*` proof file is
`Erdos979.erdos_979.variants.k2.lean`, a different problem); boundary-
adjudicated full-id content search for `Erdos1064.erdos_1064.variants.k2`
returns ZERO hits in all three trees (the only `erdos_1064` hits are the two
sibling proofs pinning their own declarations — dependencies/neighbours, not
occupancy); no `OMA.solution` pin for this id; no BACKLOG.json collision
(P2R3-05 absent; zero `erdos_1064` occurrences). Screen verdict: FREE
(screen expiry 2026-12-06; ship-time re-screen still mandatory).

AI disclosure: this draft was produced by an AI agent (Bucephalus fleet,
Muse) under the Macedon program's standing rules. It is a mechanical port of
a complete proof already present in the FC file, not a new mathematical
result.
-/

open Nat Filter Topology

theorem OMA.solution : type_of% @Erdos1064.erdos_1064.variants.k2 := by
  apply Set.infinite_of_injective_forall_mem (f := fun k : ℕ => 30 * 2 ^ k)
  · intro a b hab
    simp only at hab
    have : (2 : ℕ) ^ a = 2 ^ b := by omega
    exact Nat.pow_right_injective (le_refl 2) this
  · intro k
    simp only [Set.mem_ofPred_eq]
    have hφ : Nat.totient (30 * 2 ^ k) = 8 * 2 ^ k := by
      have h : 30 * 2 ^ k = 2 ^ (k + 1) * 15 := by ring
      rw [h, Nat.totient_mul (by norm_num),
        Nat.totient_prime_pow Nat.prime_two (by omega),
        show Nat.totient 15 = 8 from rfl, Nat.add_sub_cancel]
      ring
    have hsub : 30 * 2 ^ k - Nat.totient (30 * 2 ^ k) = 22 * 2 ^ k := by
      rw [hφ]
      omega
    have hφsub : Nat.totient (22 * 2 ^ k) = 10 * 2 ^ k := by
      rw [show 22 * 2 ^ k = 2 ^ (k + 1) * 11 by ring,
        Nat.totient_mul (by norm_num), Nat.totient_prime_pow (by norm_num) (by omega),
        show Nat.totient 11 = 10 from rfl, Nat.add_sub_cancel]
      ring
    rw [hsub, hφ, hφsub]
    have : (0 : ℕ) < 2 ^ k := pow_pos (by norm_num) k
    omega
