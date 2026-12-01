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

public import FormalConjectures.ErdosProblems.«698»

/-!
# Erdős Problem 698 — draft for `erdos_698.variants.erdos_szekeres_sharp` (R3-A6)

*References:*
 - [erdosproblems.com/698](https://www.erdosproblems.com/698)
 - [ErSz78] Erdős, P. and Szekeres, G., *Some number theoretic problems on binomial
   coefficients*. Austral. Math. Soc. Gaz. (1978), 97-99.
 - [Be11] Bergman, George M., *On common divisors of multinomial coefficients*. Bull. Aust.
   Math. Soc. (2011), 138--157.

DRAFT — agent-produced formalization of a published result; no discovery
credit is claimed. The statement of `erdos_698.variants.erdos_szekeres_sharp`
is NOT re-declared here: it is pinned by `type_of%
@Erdos698.erdos_698.variants.erdos_szekeres_sharp` against the imported FC
declaration itself (`FormalConjectures/ErdosProblems/698.lean`, vendored FC
snapshot pin 9097e2f90e66d2f6244209cb1c07f7120d17ec53, file md5
8991dd226e07bfe52b7b90b582cedf3f, sha256
ad9d22adf14ec81aaf69b97da52bc3744c3941dcadef8c33de460c754edf1cd6, 170 lines;
the `erdos_szekeres_sharp` segment is FC lines 114–155 — docstring 110–112,
attribute 113, statement 114–117, proof 118–155). The proof body below is
ported verbatim from FC lines 118–155 (script-spliced, diff-verified
byte-identical; proof-body sha256
6f0fc7b7147ed6d5c3956ec5201b6b38d52403e7e8ac64095a56fcb4656fff05), preceded
by a single pin-adaptation line `intro p hp hp2` that introduces
the FC statement's binders (in the FC file they are declared before
`:= by` and are already in context; under the `type_of%` pin they must be
introduced explicitly — the same adaptation the P2R5-04 isSidon and
P2R5-58 erdos_szekeres filings make). The FC file's context (`open Filter`,
namespace `Erdos698`) is reproduced below via `open Filter Erdos698` so the
body stays byte-identical.

Correction note: the sibling P2R5-58 draft's header note "FC lines 110–152"
for this target is inaccurate on both ends; the correct segment is
114–155 (STEP0 probe 2026-11-30 ~14:24 ET, re-verified by this cell).

Proof route (as recorded in the FC file): the sharp case i = 1, j = p,
n = 2p of the sibling inequality. Lucas' theorem gives
C(2p, p) ≡ 2 [MOD p], so p ∤ C(2p, p); the central binomial is even,
so 2 ∣ C(2p, p); hence gcd(C(2p, 1), C(2p, p)) = gcd(2p, C(2p, p)) = 2,
and the ratio (2p : ℝ) / (p : ℝ) equals (2 : ℝ) ^ 1.

Caveat (non-blocking, recorded in STEP0 §3): the hypothesis `hp2 : 2 < p`
is unused in the FC proof — the argument needs only primality. An unused
hypothesis is not a well-formedness defect; a drafter porting the proof
verbatim should expect a possible unused-variable linter note and must NOT
drop `hp2` from the statement (statement fidelity to the FC declaration
is the gate, not lint silence).

No in-file dependencies: the proof uses only Mathlib lemmas
(`Choose.choose_modEq_choose_mod_mul_choose_div_nat` (Lucas),
`Nat.two_dvd_centralBinom_of_one_le`, `Nat.modEq_zero_iff_dvd`,
`Nat.choose_one_right`, `Nat.Prime.coprime_iff_not_dvd`,
`Nat.Coprime.dvd_of_dvd_mul_right`, `Nat.Coprime.symm`,
`Nat.gcd_dvd_left/right`, `Nat.dvd_gcd`, `Nat.dvd_antisymm`,
`Nat.le_of_dvd`, `Nat.mul_div_cancel`, `Nat.div_self`, `Fact.mk`) plus
`omega`/`norm_num`/`field_simp`/`push_cast`/`exact_mod_cast`/`simp`/`simpa`/
`rw`/`refine`/`apply`/`exact`/`intro`/`have`. The FC file's two
placeholder-bodied siblings — the open main question `erdos_698` (FC line
56) and the Bergman bound `erdos_698.variants.bergman` (FC line 168) —
are in OTHER declarations, none used by this proof, so the expected
axiom set for `OMA.solution` is propext / Classical.choice /
Quot.sound with no placeholder axiom in the closure. (The sibling
`erdos_698.variants.erdos_szekeres`, FC lines 58–108, is a separate
target and is not a dependency either.)

Native-code check (recorded explicitly; contrast the P2R4-02
AUDIT-FLAG pattern — no such flag applies here): the target segment
(FC lines 114–155) and the whole FC file contain zero `native`
occurrences — no native-code proofs, no `decide +native` — and the
target proof body contains no `decide` at all, so no
`Lean.ofReduceBool` is expected in the axiom closure of
`OMA.solution`. If it nevertheless appears, the verdict is AUDIT-FLAG,
not a clean PASS.

Compile note: this draft imports the FC module, so the queue wrapper
first builds that module (`lake build
'FormalConjectures.ErdosProblems.«698»'`, plain build — not `--wfail`:
the module contains the two placeholder-bodied siblings above, whose
warnings a plain build tolerates). No `698.olean` exists yet in the
vendored tree, so the module build is required, not optional.

AI disclosure: this draft was produced by an AI agent (Bucephalus fleet, Muse)
under the program's standing rules. The proof is a port of the complete proof
already present in the FC file, not a new mathematical result.
-/

@[expose] public section

open Filter Erdos698

/--
This inequality is sharp for $i=1$, $j=p$, and $n=2p$.
-/
theorem OMA.solution : type_of% @Erdos698.erdos_698.variants.erdos_szekeres_sharp := by
  intro p hp hp2
  have := Fact.mk hp
  have hp0 : 0 < p := hp.pos
  -- `choose (2p) p ≡ 2 (mod p)` by Lucas' theorem
  have hlucas : (2 * p).choose p ≡ 2 [MOD p] := by
    have h := Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := p) (n := 2 * p) (k := p)
    have e1 : 2 * p % p = 0 := by simp
    have e2 : p % p = 0 := by simp
    have e3 : 2 * p / p = 2 := Nat.mul_div_cancel _ hp0
    have e4 : p / p = 1 := Nat.div_self hp0
    simpa [e1, e2, e3, e4, Nat.choose_one_right] using h
  have hpnd : ¬ p ∣ (2 * p).choose p := by
    intro hd
    have h0 : (2 * p).choose p ≡ 0 [MOD p] := (Nat.modEq_zero_iff_dvd).2 hd
    have h2 : 2 ≡ 0 [MOD p] := hlucas.symm.trans h0
    have : p ∣ 2 := (Nat.modEq_zero_iff_dvd).1 h2
    have := Nat.le_of_dvd (by norm_num) this
    omega
  have hev : 2 ∣ (2 * p).choose p := by
    have := Nat.two_dvd_centralBinom_of_one_le hp0
    simpa [Nat.centralBinom, two_mul] using this
  have hg : Nat.gcd ((2 * p).choose 1) ((2 * p).choose p) = 2 := by
    rw [Nat.choose_one_right]
    apply Nat.dvd_antisymm
    · have hg1 : Nat.gcd (2 * p) ((2 * p).choose p) ∣ 2 * p := Nat.gcd_dvd_left _ _
      have hcop : Nat.Coprime (Nat.gcd (2 * p) ((2 * p).choose p)) p := by
        apply Nat.Coprime.symm
        rw [Nat.Prime.coprime_iff_not_dvd hp]
        intro hd
        exact hpnd (hd.trans (Nat.gcd_dvd_right _ _))
      exact hcop.dvd_of_dvd_mul_right hg1
    · exact Nat.dvd_gcd (Dvd.intro _ rfl) hev
  have hpR : (p : ℝ) ≠ 0 := by exact_mod_cast hp0.ne'
  rw [hg]
  simp only [Nat.choose_one_right]
  push_cast
  refine ⟨?_, ?_⟩
  · field_simp
  · field_simp
