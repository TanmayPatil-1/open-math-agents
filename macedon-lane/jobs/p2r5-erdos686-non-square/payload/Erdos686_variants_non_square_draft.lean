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

public import FormalConjectures.ErdosProblems.«686»

/-!
# Erdős Problem 686 — draft for `erdos_686.variants.non_square` (P2R5-70)

*References:*
 - [erdosproblems.com/686](https://www.erdosproblems.com/686)
 - [Er79d] Erdős, P., *Some unconventional problems in number theory*. Acta Math.
   Acad. Sci. Hungar. (1979), 71-80.

DRAFT — agent-produced port of the proof already recorded in the Formal
Conjectures file (see below); no discovery credit is claimed. The statement
of `erdos_686.variants.non_square` is NOT re-declared here: it is pinned by
`type_of% @Erdos686.erdos_686.variants.non_square` against the imported FC
declaration itself (`FormalConjectures/ErdosProblems/686.lean`, vendored FC
snapshot pin 9097e2f90e66d2f6244209cb1c07f7120d17ec53, file md5
61b955fdfff429ffc3b1feb44aaf4c29, 194 lines; the `non_square` segment is FC
lines 122–189 — docstring 122–126, attribute 127, statement 128–130, proof
131–189). The proof body below is ported from FC lines 131–189 (proof-body
sha256 50788e0f7e08b1e02a048d088b586bf33f8226d7ff3d8f055f4bbe033928a76c;
declaration-span lines 127–189 sha256
af9cc2e63c0b48b315d8814e6085e507638980d830a0534b707de765b0faec43) with
exactly two changes, both taken verbatim from the upstream proof of the
text-identical reduction hypothesis `Erdos686.erdos_686.R1.H1`
(`proofs/Erdos686.erdos_686.R1.H1.lean`, credit @anmolspace, local OMA
clone HEAD 80a35e8e350ac442046231a08b9cf836a650d347): the two small-case
bounded searches (N = 2, N = 3, over `Finset.range 30`) use
`decide +kernel` instead of the FC file's native-code decision procedure, under
`set_option maxRecDepth 100000` and `set_option maxHeartbeats 1000000`
(copied from that file). Kernel-decide feasibility is therefore
demonstrated in-tree, not hypothesized; the adapted proof body is
script-diffed byte-identical to R1.H1's proof body. The sibling
declarations of that file (`erdos_686`, `erdos_686.variants.square`,
`erdos_686.variants.four`, `erdos_686.variants.four_two`,
`erdos_686.variants.four_three`, `erdos_686.variants.nine`,
`erdos_686.variants.twenty_five`) are separate targets and are not
included here.

VALUE NOTE (do not over-claim): the mathematical content is already
upstream as reduction hypothesis H1 of `Erdos686.erdos_686.R1`; this
variant file's value is the pin to the FC `variants.non_square`
declaration, not new mathematics. Attribution: the Formal Conjectures
authors (FC proof), @anmolspace (upstream R1.H1 argument and the
`decide +kernel` replacements), and the FC authors' cited source [Er79d].

Proof route (as recorded in the FC file): k = 2 throughout; clear
denominators and simplify the two products; case-split on the existence
of small solutions (N = 2 and N = 3 settled by bounded search over
`Finset.range 30`); the general case reduces to Pell's equation via
`Pell.exists_of_not_isSquare`, with a parity analysis closing the
remaining goal.

Compile note: this draft imports the FC module, so the queue wrapper
first builds that module (`lake build
'FormalConjectures.ErdosProblems.«686»'`, plain build — not `--wfail`,
since the module contains unproved sibling variants whose placeholder
proofs would fail `--wfail`; there is also no built olean
for the 686 module in this snapshot, so the plain module build is
required before the draft can be checked). The imported module's
placeholder warnings are not part of this draft and do not affect the
axiom audit of `OMA.solution` below.

AI disclosure: this draft was produced by an AI agent (Bucephalus fleet, Muse)
under the program's standing rules. The proof is a port of the complete proof
already present in the FC file, with the two native-code search calls replaced
by kernel `decide` exactly as in the upstream R1.H1 proof; it is not a new
mathematical result.
-/

@[expose] public section

/-- Every non-square `N ≥ 2` can be written as
`N = ((m+1)(m+2)) / ((n+1)(n+2))` for some `k ≥ 2` and `m ≥ n + k`
(here `k = 2`). (Erdős Problem 686, the non-square case.) -/
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @Erdos686.erdos_686.variants.non_square := by
  intro N hN_ge_2 hN_not_square

  have hN_not_square' : ¬ ∃ s, s * s = N := fun ⟨s, hs⟩ => hN_not_square ⟨s, hs.symm⟩

  -- 1. Setup the existence for k = 2 and simplify the products
  exists 2, by valid
  field_simp
  simp [Finset.prod_Icc_succ_top, Finset.Icc_self, Finset.prod_singleton]

  -- 2. Case split on the existence of solutions for small bounds
  by_cases h : {n | ∃ k, N * ((n + 1) * (n + 2)) = (k + 1) * (k + 2)}.Nonempty
  · obtain rfl | hN_lt := hN_ge_2.eq_or_lt
    · exact mod_cast
        if a : ∃ a ∈ Finset.range 30, ∃ n ∈ Finset.range 30, _ then
          a.imp fun a s => s.2.imp fun and => And.right
        else
          by exact (a (by decide +kernel)).elim

    obtain rfl | hN_ne_3 := eq_or_ne N 3
    · exact mod_cast
        if a : ∃ a ∈ Finset.range 30, ∃ n ∈ Finset.range 30, _ then
          a.imp fun and μ => μ.2.imp fun and => And.right
        else
          by exact (a (by decide +kernel)).elim

    exact h.mono fun and =>
      .imp fun a s =>
        mod_cast (by refine ⟨by
            nlinarith only [pow_three and, s, show N > 3 by valid], ?_⟩; push_cast [s.symm]; field_simp)

  -- 3. Reduce the general case to Pell's Equation
  convert (Pell.exists_of_not_isSquare _)
  show @@_ ↔ ¬ IsSquare (N * 4 : ℤ) → _
  · use
      mod_cast h.elim ∘ .imp (fun n ⟨m, hle, heq⟩ => ⟨m, by
        push_cast at heq; rw [eq_div_iff (by positivity : ((n : ℚ) + 1) * (↑n + 2) ≠ 0)] at heq
        exact_mod_cast heq⟩),
      (. (mod_cast hN_not_square' ∘ .rec (by
          use . / 2
          norm_num [←., true, Nat.div_mul_div_comm _, ((2).pow_dvd_pow_iff two_ne_zero).1, false, sq]))
        |>.elim ↑? _)

    use fun and ⟨A, B, _⟩ =>
      absurd
        (eq_add_of_sub_eq B)
        (A.natAbs_sq ▸ and.natAbs_sq ▸ mod_cast fun and => h ?_)

    -- Parity analysis
    obtain ⟨l, hl⟩ | ⟨a, ha⟩ := ((by · bound : ℤ)).natAbs.even_or_odd
    · exact absurd
        (and.trans (by rw [mul_right_comm]) |>.symm.trans (by rw [(by valid :), sq, add_mul]))
        (by valid)

    match a with
    | 0 => simp_all
    | S + 1 =>
        use A.natAbs + S, N * A.natAbs + S, by nlinarith only [‹_› ▸ and]

  omega
