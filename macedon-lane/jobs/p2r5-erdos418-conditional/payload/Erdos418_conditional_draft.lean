/-
Copyright 2025 The Formal Conjectures Authors.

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

public import FormalConjectures.ErdosProblems.«418»

/-!
# Erdős Problem 418 — draft for `erdos_418.variants.conditional` (P2R5-44)

*References:*
- [erdosproblems.com/418](https://www.erdosproblems.com/418)
- [Wikipedia: Noncototient](https://en.wikipedia.org/wiki/Noncototient)
- [BrSc95] Browkin, J. and Schinzel, A., On integers not of the form {$n-\phi(n)$}. Colloq. Math.
  (1995), 55-58.
- [Er73b] Erdős, P., "Über die Zahlen der Form $\sigma (n)-n$ und $n-\phi(n)$. Elem. Math.
  (1973), 83-86.

DRAFT — agent-produced formalization of a published result; no discovery
credit is claimed. The statement of `erdos_418.variants.conditional` is
NOT re-declared here: it is pinned by `type_of%
@Erdos418.erdos_418.variants.conditional` against the imported FC
declaration itself (`FormalConjectures/ErdosProblems/418.lean`, vendored
FC snapshot pin 9097e2f90e66d2f6244209cb1c07f7120d17ec53, file md5
2040bbf59ba4fb6558f4197e481564a3, sha256
37a94483dcc6ef0599ffb603a4726b9972bf7484586266ab7c7608873823b207, 141
lines; the `conditional` segment is FC lines 60–87 — docstring 60–66,
attribute 67, statement 68–71, proof 72–87). The proof body below is
ported verbatim from FC lines 72–87 (script-spliced, diff-verified
byte-identical), preceded by a single pin-adaptation line
`intro goldbach m h` that introduces the FC statement's binders (in the
FC file they are declared before `:= by` and are already in context;
under the `type_of%` pin they must be introduced explicitly). The FC
file's context (namespace `Erdos418`) is reproduced below via
`open Erdos418` so the body stays byte-identical.

CONDITIONAL — read before judging what this proves: the Goldbach
strengthening (every even number greater than 6 is the sum of two
*distinct* primes) is a HYPOTHESIS of the declaration, not a proved
lemma. This port is an implication: *if* the strengthening holds,
*then* every odd `m` is of the form `n - φ(n)`. Nothing here proves
Goldbach, or the distinct-primes strengthening, or the unconditional
odd-noncototient claim (`erdos_418.variants.odd_noncototient`, FC lines
89–99, placeholder-bodied — NOT a dependency and NOT part of this
target).

Proof route (as recorded in the FC file): small odd cases `m = 1, 3, 5`
are witnessed directly (`n = 2, 9, 25`); for `m ≥ 7`, apply the
hypothesis to `m + 1` (even, greater than 6) to get distinct primes
`p, q` with `m + 1 = p + q`, and take `n = p * q`. Then
`φ(p * q) = (p - 1) * (q - 1)` by `Nat.totient_mul` +
`Nat.totient_prime` (`p, q` coprime as distinct primes), so
`m + φ(p * q) = (p + q - 1) + (p - 1) * (q - 1) = p * q`, closed by
`linear_combination`.

AXIOM-AUDIT NOTE: this proof has NO in-file dependencies — it uses only
the `goldbach` hypothesis and Mathlib lemmas (`Nat.totient_mul`,
`Nat.totient_prime`, `Nat.coprime_primes`, `linear_combination`,
`omega`, `simp`). The FC file's five placeholders (lines 58, 99, 122,
131, 139 — the main `erdos_418`, `odd_noncototient`, `sigma`, `soln`,
`density`) are all in OTHER declarations, none used by this proof, so
`#print axioms OMA.solution` is EXPECTED to list only `propext` /
`Classical.choice` / `Quot.sound` — NO `sorryAx`.

Native-code check (recorded explicitly; contrast the P2R4-02
AUDIT-FLAG pattern — no such flag applies here): the target segment
(FC lines 60–87) and the whole FC file contain zero `native`
occurrences — no native-code proofs, no `decide +native` — and the
target proof body contains no `decide` at all (the small cases close
by kernel `rfl`; the file's single `decide` is in the unrelated
`seven_mem_cototient` sanity check at FC line 108) — so no
`Lean.ofReduceBool` is expected in the axiom closure of
`OMA.solution`.

Compile note: this draft imports the FC module, so the queue wrapper
first builds that module (`lake build
'FormalConjectures.ErdosProblems.«418»'`, plain build — not `--wfail`:
the module contains the five placeholder-bodied siblings above, whose
warnings a plain build tolerates). No `418.olean` exists yet in the
vendored tree, so the module build is required, not optional.

AI disclosure: this draft was produced by an AI agent (Bucephalus
fleet, Muse) under the program's standing rules. The proof is a port of
the complete proof already present in the FC file, not a new
mathematical result.
-/

@[expose] public section

open Erdos418

/-- Conditional on a slight strengthening of the Goldbach conjecture (every even number
greater than 6 is the sum of two *distinct* primes), every odd number `m` can be written
as `n - φ(n)` for some `n`. -/
theorem OMA.solution : type_of% @Erdos418.erdos_418.variants.conditional := by
  intro goldbach m h
  obtain rfl | rfl | rfl | h7m : m = 1 ∨ m = 3 ∨ m = 5 ∨ 7 ≤ m := by
    obtain ⟨m, rfl⟩ := h
    omega
  · exact ⟨2, rfl⟩
  · exact ⟨9, rfl⟩
  · exact ⟨25, rfl⟩
  obtain ⟨p, q, hpq, hp, hq, hm⟩ := goldbach (m + 1) (by omega) (by simpa [parity_simps])
  use p * q
  have h2p : 2 ≤ p := hp.two_le
  have h2q : 2 ≤ q := hq.two_le
  rw [Nat.totient_mul, Nat.totient_prime hp, Nat.totient_prime hq]
  · obtain ⟨p, rfl⟩ := le_iff_exists_add'.1 h2p
    obtain ⟨q, rfl⟩ := le_iff_exists_add'.1 h2q
    simp only [Nat.add_one_sub_one]
    linear_combination hm
  rwa [Nat.coprime_primes hp hq]
