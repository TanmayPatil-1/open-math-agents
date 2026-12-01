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

public import FormalConjectures.ErdosProblems.«375»

/-!
# Erdős Problem 375 — draft for `erdos_375.variants.le_two` (P2R3-07)

*References:*
 - [erdosproblems.com/375](https://www.erdosproblems.com/375)
 - [ErGr80] Erdős, P. and Graham, R., *Old and new problems and results in combinatorial number
   theory*. Monographies de L'Enseignement Mathematique (1980).
 - [RST75] Ramachandra, K. and Shorey, T. N. and Tijdeman, R., *On Grimm's problem relating to
   factorisation of a block of consecutive integers*. J. Reine Angew. Math. (1975), 109-124.

DRAFT — agent-produced formalization of a published result; no discovery
credit is claimed. The statement of `erdos_375.variants.le_two` is NOT re-declared
here: it is pinned by `type_of% @Erdos375.erdos_375.variants.le_two` against the
imported FC declaration itself
(`FormalConjectures/ErdosProblems/375.lean`, vendored FC snapshot pin
9097e2f90e66d2f6244209cb1c07f7120d17ec53, file md5
b76ab28473748e954a174f22a0675eb4, 96 lines; the `le_two` segment is FC
lines 64–82 — docstring 64–65, attribute 66, statement 67–68, proof
69–82). The proof body below is ported verbatim from FC lines 69–82.
The sibling declarations of that file (`erdos_375`, `erdos_375.variants.bounded_gap`,
`erdos_375.variants.legendre`, `erdos_375.variants.log`) are separate targets and are not
included here; `erdos_375`, `bounded_gap`, and `log` are unproved in the FC file and are not
dependencies of this proof.

Proof route (as recorded in the FC file): `interval_cases` on k ∈ {0, 1, 2}, then one
prime divisor per term via `Nat.exists_prime_and_dvd`; the k = 2 injectivity argument
uses `Nat.dvd_sub` to force the two primes apart (`Nat.not_prime_one` closes the
degenerate case).

Compile note: this draft imports the FC module, so the queue wrapper
first builds that module (`lake build
'FormalConjectures.ErdosProblems.«375»'`, plain build — not `--wfail`,
since the module contains unproved sibling declarations). The imported
module's placeholder warnings are not part of this draft and do not
affect the axiom audit of `OMA.solution` below.

AI disclosure: this draft was produced by an AI agent (Bucephalus fleet, Muse)
under the program's standing rules. The proof is a port of the complete proof
already present in the FC file, not a new mathematical result.
-/

@[expose] public section

open Set Filter Topology Asymptotics

/-- For `k ≤ 2`, distinct primes divide the consecutive integers `n + 1, …, n + k`
whenever they are all composite. (Erdős Problem 375, `le_two` variant.) -/
theorem OMA.solution : type_of% @Erdos375.erdos_375.variants.le_two := by
  intro n hn k hk
  interval_cases k <;> intro h
  · simp_all; intro; grind
  · choose! p hp using (n + 1).exists_prime_and_dvd (by linarith)
    exact ⟨fun x => p, fun x => by grind, fun i => by simpa using hp⟩
  · choose! p hp using (fun i : Fin 2 => (n + i + 1).exists_prime_and_dvd (by linarith))
    refine ⟨p, fun x y hxy => ?_, hp⟩
    by_contra! hr
    wlog hq : x < y
    · exact this n hn k hk h p hp y x hxy.symm hr.symm (by grind)
    · have hy : y = x + 1 := by fin_cases x <;> fin_cases y <;> simp_all
      have := hy ▸ Nat.dvd_sub (hp y).2 (hxy ▸ (hp x).2)
      have := (hp 1).1
      simp_all [Nat.not_prime_one]
