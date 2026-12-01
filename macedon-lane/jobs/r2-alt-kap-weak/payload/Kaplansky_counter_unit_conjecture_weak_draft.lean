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
import FormalConjectures.Wikipedia.Kaplansky

/-!
# Kaplansky's unit conjecture is false in any characteristic — draft for
# `Kaplansky.counter_unit_conjecture_weak` (R2-ALT-KAP-WEAK)

*References:*
- [Ga21] Gardam, G., *A counterexample to the unit conjecture for group rings*,
  Ann. of Math. 194 (2021).
- [Mu21] Murray, A. (2021). *More Counterexamples to the Unit Conjecture for
  Group Rings.*
- [Pa21] Passman, D. (2021). *On the counterexamples to the unit conjecture
  for group rings.*
- [Ga24] Gardam, G. (2024). *Non-trivial units of complex group rings.*
  (References [Mu21]/[Pa21]/[Ga24] as recorded in the FC file's docstring for
  this declaration.)

DRAFT — agent-produced assembly port; NO discovery credit is claimed. The
mathematics is Gardam's counterexample (2021) and its extensions by Murray
and Passman; the Lean formalizations assembled here are the work of the
authors of the three in-tree open-math-agents proof files named below
(`counterexamples.i` is credited in-file to @TheWaler; the other two files
carry no in-file credit line).

## Form of this draft

This is the weak sibling of the rank-14 target
`Kaplansky.counter_unit_conjecture` (P2R2-14): the FC file
`FormalConjectures/Wikipedia/Kaplansky.lean` (vendored FC snapshot, FC pin
`9097e2f90e66d2f6244209cb1c07f7120d17ec53`, file md5
`0cfa996acd20cf102334f4905a0c7976`) proves the weak variant at lines
147–151 (docstring lines 144–146) as a 2-line specialization of the
rank-14 proof (FC lines 135–142):

```lean
theorem counter_unit_conjecture_weak (p : ℕ) (hp : p = 0 ∨ p.Prime) :
    ∃ (G : Type) (_ : Group G) (_ : Monoid.IsTorsionFree G)
      (K : Type) (_ : Field K) (_ :  CharP K p) (u : (MonoidAlgebra K G)ˣ), ¬IsTrivialUnit u.val :=
  have ⟨G, _, _, hG⟩ := counter_unit_conjecture
  ⟨G, _, ‹_›, hG p hp⟩
```

The weak proof's only in-file dependency is `counter_unit_conjecture`
itself, which rests on three declarations that are `sorry`-bodied in the
FC file — `Kaplansky.promislow_group_is_torsionfree`,
`Kaplansky.UnitConjecture.counterexamples.i`, and
`Kaplansky.UnitConjecture.counterexamples.ii`. All three are already PROVED
in the local open-math-agents tree (clone HEAD
`80a35e8e350ac442046231a08b9cf836a650d347`):

- `proofs/Kaplansky.promislow_group_is_torsionfree.lean`
  (md5 `2a517cfc31a26bc2ad973e65b410ad6c`, 366 lines, 0 `sorry`)
- `proofs/Kaplansky.UnitConjecture.counterexamples.i.lean`
  (md5 `4cdbfc535c165e4cdb1ef6296c77b5d9`, 1459 lines; sole `sorry` token is
  a header comment)
- `proofs/Kaplansky.UnitConjecture.counterexamples.ii.lean`
  (md5 `880269f3fddb78784497d4402c338608`, 907 lines, 0 `sorry`)

Staffing step 0 (pin check): each of those files closes with
`theorem OMA.solution : type_of% @<the FC declaration>` against this same
imported FC module, so their pins match the FC statement's expectations by
construction — the assembly below consumes exactly those pinned types.

This draft is the STEP0 route (b) standalone assembly (STEP0 §5): the
rank-14 P2R2-14 draft's queue verdict has NOT landed (its QRR entry is
CONSUMED by QM-PICKUP-5 ~00:50 ET, queue.tsv row 39; the queue is PARKED,
runner dead), so the thin-layer route (a) is not available at staffing
time. The draft therefore transplants the three proof files VERBATIM (only
change: each file's `import` line is dropped — the import is the one at the
top of this file — and each closing `OMA.solution` theorem is renamed to a
unique `*_pin` name so all three can coexist in one file; each transplant
is wrapped in a `section` so the files' `open` commands stay local),
closes the rank-14 assembly as the named pin
`kaplansky_counter_unit_conjecture_pin` (the FC file's own assembly term,
FC lines 140–142, with the three dependency references replaced by the
transplanted pins), and closes with
`theorem OMA.solution : type_of% @Kaplansky.counter_unit_conjecture_weak`,
whose proof term is the FC file's own weak term (FC lines 150–151) with
the reference to `counter_unit_conjecture` replaced by that pin. The
statement is pinned by `type_of%` against the imported FC declaration
itself — the strongest statement-fidelity form available; no statement is
re-declared. The rank-14 sibling is a separate target (P2R2-14) and is
proved here only as a pin feeding the weak specialization.

AI disclosure: this draft was assembled by an AI agent (Bucephalus fleet,
Muse) under the Macedon program's standing rules. It is a mechanical
port/assembly of proofs that already exist; no new mathematics and no
discovery credit.
-/

/-! ## Transplant 1/3 — `proofs/Kaplansky.promislow_group_is_torsionfree.lean`
(md5 `2a517cfc31a26bc2ad973e65b410ad6c`, verbatim except the dropped import line
and the closing pin rename documented in the header.) -/

section TransplantPromislow


/-!
# Torsion-freeness of the Promislow group

The squares of the three nontrivial coset representatives generate the translation subgroup.
Three actions on the integers detect the translation coordinates and rule out torsion in the
other cosets.
-/

namespace OMA

abbrev rels : Set (FreeGroup (Fin 2)) :=
  let a := FreeGroup.of (0 : Fin 2)
  let b := FreeGroup.of (1 : Fin 2)
  {b⁻¹ * a * a * b * a * a, a⁻¹ * b * b * a * b * b}

abbrev P := PresentedGroup rels

def a : P := PresentedGroup.of (rels := rels) (0 : Fin 2)
def b : P := PresentedGroup.of (rels := rels) (1 : Fin 2)
def x : P := a * a
def y : P := b * b
def z : P := (a * b) * (a * b)

theorem relX : b⁻¹ * x * b = x⁻¹ := by
  have h : b⁻¹ * a * a * b * a * a = 1 := by
    have hmem : (FreeGroup.of (1 : Fin 2))⁻¹ * FreeGroup.of 0 * FreeGroup.of 0 *
        FreeGroup.of 1 * FreeGroup.of 0 * FreeGroup.of 0 ∈ rels := by simp [rels]
    simpa only [map_inv, map_mul, PresentedGroup.of, a, b] using PresentedGroup.one_of_mem hmem
  calc
    b⁻¹ * x * b = (b⁻¹ * a * a * b * a * a) * x⁻¹ := by unfold x; group
    _ = x⁻¹ := by rw [h, one_mul]

theorem relY : a⁻¹ * y * a = y⁻¹ := by
  have h : a⁻¹ * b * b * a * b * b = 1 := by
    have hmem : (FreeGroup.of (0 : Fin 2))⁻¹ * FreeGroup.of 1 * FreeGroup.of 1 *
        FreeGroup.of 0 * FreeGroup.of 1 * FreeGroup.of 1 ∈ rels := by simp [rels]
    simpa only [map_inv, map_mul, PresentedGroup.of, a, b] using PresentedGroup.one_of_mem hmem
  calc
    a⁻¹ * y * a = (a⁻¹ * b * b * a * b * b) * y⁻¹ := by unfold y; group
    _ = y⁻¹ := by rw [h, one_mul]

theorem reverse_conjugation (g h : P) (hh : g⁻¹ * h * g = h⁻¹) : g * h * g⁻¹ = h⁻¹ := by
  calc
    g * h * g⁻¹ = g * (h⁻¹)⁻¹ * g⁻¹ := by rw [inv_inv]
    _ = g * (g⁻¹ * h * g)⁻¹ * g⁻¹ := by rw [hh]
    _ = h⁻¹ := by group

theorem b_x : b * x * b⁻¹ = x⁻¹ := reverse_conjugation b x relX
theorem a_y : a * y * a⁻¹ = y⁻¹ := reverse_conjugation a y relY

theorem move_factor {g h k : P} (hh : g * h * g⁻¹ = k) : g * h = k * g := by
  calc
    g * h = (g * h * g⁻¹) * g := by group
    _ = k * g := by rw [hh]

theorem a_z : a * z * a⁻¹ = z⁻¹ := by
  have hxb : x * b = b * x⁻¹ := by
    calc
      x * b = b * (b⁻¹ * x * b) := by group
      _ = b * x⁻¹ := by rw [relX]
  have hya : y * a⁻¹ = a⁻¹ * y⁻¹ := by
    calc
      y * a⁻¹ = a⁻¹ * (a * y * a⁻¹) := by group
      _ = a⁻¹ * y⁻¹ := by rw [a_y]
  calc
    a * z * a⁻¹ = (x * b) * a * b * a⁻¹ := by unfold x z; group
    _ = b * a⁻¹ * b * a⁻¹ := by rw [hxb]; unfold x; group
    _ = b⁻¹ * (y * a⁻¹) * b * a⁻¹ := by unfold y; group
    _ = z⁻¹ := by rw [hya]; unfold y z; group

theorem b_z : b * z * b⁻¹ = z⁻¹ := by
  have ha : a⁻¹ * z * a = z⁻¹ :=
    reverse_conjugation a⁻¹ z (by simpa only [inv_inv] using a_z)
  calc
    b * z * b⁻¹ = a⁻¹ * ((a * b) * z * (a * b)⁻¹) * a := by group
    _ = a⁻¹ * z * a := by
      have hs : (a * b) * z * (a * b)⁻¹ = z := by unfold z; group
      rw [hs]
    _ = z⁻¹ := ha

theorem square_commutes (g h : P) (hh : g * h * g⁻¹ = h⁻¹) : Commute (g * g) h := by
  have htwo : g * (g * h * g⁻¹) * g⁻¹ = h := by
    calc
      g * (g * h * g⁻¹) * g⁻¹ = g * h⁻¹ * g⁻¹ := congrArg (fun u => g * u * g⁻¹) hh
      _ = (g * h * g⁻¹)⁻¹ := by group
      _ = h := by rw [hh, inv_inv]
  apply move_factor
  calc
    (g * g) * h * (g * g)⁻¹ = g * (g * h * g⁻¹) * g⁻¹ := by group
    _ = h := htwo

theorem xy : Commute x y := square_commutes a y a_y
theorem xz : Commute x z := square_commutes a z a_z
theorem yz : Commute y z := square_commutes b z b_z

def word (i j k : ℤ) : P := x ^ i * y ^ j * z ^ k

theorem word_mul (i j k i' j' k' : ℤ) :
    word i j k * word i' j' k' = word (i + i') (j + j') (k + k') := by
  have hx := (xz.zpow_zpow i' k).symm.eq
  have hy := (xy.zpow_zpow i' j).symm.eq
  have hz := (yz.zpow_zpow j' k).symm.eq
  calc
    word i j k * word i' j' k' = x ^ i * y ^ j * (z ^ k * x ^ i') * y ^ j' * z ^ k' := by
      simp only [word, mul_assoc]
    _ = x ^ i * (y ^ j * x ^ i') * (z ^ k * y ^ j') * z ^ k' := by
      simp only [hx, mul_assoc]
    _ = (x ^ i * x ^ i') * (y ^ j * y ^ j') * (z ^ k * z ^ k') := by
      simp only [hy, hz, mul_assoc]
    _ = _ := by simp only [word, zpow_add]

theorem conj_word (g : P) (i j k : ℤ) :
    g * word i j k * g⁻¹ = (g * x * g⁻¹) ^ i * (g * y * g⁻¹) ^ j * (g * z * g⁻¹) ^ k := by
  change MulAut.conj g (word i j k) = _
  simp only [word, map_mul, map_zpow, MulAut.conj_apply]

theorem a_word (i j k : ℤ) : a * word i j k = word i (-j) (-k) * a := by
  apply move_factor
  have hx : a * x * a⁻¹ = x := by unfold x; group
  rw [conj_word, hx, a_y, a_z]
  simp [word, zpow_neg]

theorem b_word (i j k : ℤ) : b * word i j k = word (-i) j (-k) * b := by
  apply move_factor
  have hy : b * y * b⁻¹ = y := by unfold y; group
  rw [conj_word, b_x, hy, b_z]
  simp [word, zpow_neg]

def rep : Fin 4 → P := ![1, a, b, a * b]

def NormalForm (g : P) : Prop := ∃ (i j k : ℤ) (r : Fin 4), g = word i j k * rep r

theorem word_normal {g : P} (hg : NormalForm g) (u v w : ℤ) :
    NormalForm (word u v w * g) := by
  obtain ⟨i, j, k, r, rfl⟩ := hg
  exact ⟨u + i, v + j, w + k, r, by rw [← mul_assoc, word_mul]⟩

theorem bab : b * (a * b) = word (-1) 0 (-1) * a := by
  have ha : a⁻¹ * z * a = z⁻¹ :=
    reverse_conjugation a⁻¹ z (by simpa only [inv_inv] using a_z)
  have ha' : a⁻¹ * z = z⁻¹ * a⁻¹ := move_factor (by simpa only [inv_inv] using ha)
  calc
    b * (a * b) = a⁻¹ * z := by unfold z; group
    _ = z⁻¹ * a⁻¹ := ha'
    _ = z⁻¹ * (x⁻¹ * a) := by unfold x; group
    _ = word (-1) 0 (-1) * a := by
      rw [← mul_assoc, (xz.inv_inv).symm.eq]
      simp [word]

theorem ba : b * a = word (-1) 1 (-1) * (a * b) := by
  have ha : a * y⁻¹ = y * a :=
    move_factor (by rw [show a * y⁻¹ * a⁻¹ = (a * y * a⁻¹)⁻¹ by group, a_y, inv_inv])
  calc
    b * a = (b * (a * b)) * b⁻¹ := by group
    _ = word (-1) 0 (-1) * (a * y⁻¹) * b := by rw [bab]; unfold y; group
    _ = (word (-1) 0 (-1) * word 0 1 0) * (a * b) := by rw [ha]; simp [word, mul_assoc]
    _ = word (-1) 1 (-1) * (a * b) := by rw [word_mul]; norm_num

theorem a_rep (r : Fin 4) : NormalForm (a * rep r) := by
  fin_cases r
  · exact ⟨0, 0, 0, 1, by simp [rep, word]⟩
  · exact ⟨1, 0, 0, 0, by simp [rep, word, x]⟩
  · exact ⟨0, 0, 0, 3, by simp [rep, word]⟩
  · exact ⟨1, 0, 0, 2, by simp [rep, word, x, mul_assoc]⟩

theorem b_rep (r : Fin 4) : NormalForm (b * rep r) := by
  fin_cases r
  · exact ⟨0, 0, 0, 2, by simp [rep, word]⟩
  · exact ⟨-1, 1, -1, 3, by simpa [rep] using ba⟩
  · exact ⟨0, 1, 0, 0, by simp [rep, word, y]⟩
  · exact ⟨-1, 0, -1, 1, by simpa [rep] using bab⟩

theorem left_a {g : P} (hg : NormalForm g) : NormalForm (a * g) := by
  obtain ⟨i, j, k, r, rfl⟩ := hg
  rw [← mul_assoc, a_word, mul_assoc]
  exact word_normal (a_rep r) i (-j) (-k)

theorem left_b {g : P} (hg : NormalForm g) : NormalForm (b * g) := by
  obtain ⟨i, j, k, r, rfl⟩ := hg
  rw [← mul_assoc, b_word, mul_assoc]
  exact word_normal (b_rep r) (-i) j (-k)

theorem left_a_inv {g : P} (hg : NormalForm g) : NormalForm (a⁻¹ * g) := by
  have he : word (-1) 0 0 * (a * g) = a⁻¹ * g := by
    simp only [word, zpow_neg_one, zpow_zero, mul_one, x]
    group
  exact he ▸ word_normal (left_a hg) (-1) 0 0

theorem left_b_inv {g : P} (hg : NormalForm g) : NormalForm (b⁻¹ * g) := by
  have he : word 0 (-1) 0 * (b * g) = b⁻¹ * g := by
    simp only [word, zpow_neg_one, zpow_zero, mul_one, one_mul, y]
    group
  exact he ▸ word_normal (left_b hg) 0 (-1) 0

def preservesForm : Subgroup P where
  carrier := {u | ∀ g, NormalForm g ↔ NormalForm (u * g)}
  one_mem' := by intro g; rw [one_mul]
  mul_mem' := by
    intro u v hu hv g
    rw [mul_assoc]
    exact (hv g).trans (hu (v * g))
  inv_mem' := by
    intro u hu g
    simpa only [mul_inv_cancel_left] using (hu (u⁻¹ * g)).symm

theorem all_normal (g : P) : NormalForm g := by
  have hg : g ∈ preservesForm := PresentedGroup.generated_by rels preservesForm (by
    intro i
    fin_cases i
    · change ∀ h, NormalForm h ↔ NormalForm (a * h)
      intro h
      exact ⟨left_a, fun hh => by simpa only [inv_mul_cancel_left] using left_a_inv hh⟩
    · change ∀ h, NormalForm h ↔ NormalForm (b * h)
      intro h
      exact ⟨left_b, fun hh => by simpa only [inv_mul_cancel_left] using left_b_inv hh⟩) g
  have h₁ : NormalForm 1 := ⟨0, 0, 0, 0, by simp [word, rep]⟩
  exact mul_one g ▸ (hg 1).mp h₁

def shift (d : ℤ) : Equiv.Perm ℤ where
  toFun t := t + d
  invFun t := t - d
  left_inv := by intro t; change t + d - d = t; omega
  right_inv := by intro t; change t - d + d = t; omega

def flip (d : ℤ) : Equiv.Perm ℤ where
  toFun t := d - t
  invFun t := d - t
  left_inv := by intro t; change d - (d - t) = t; omega
  right_inv := by intro t; change d - (d - t) = t; omega

theorem shift_apply (d t : ℤ) : shift d t = t + d := rfl
theorem shift_inv_apply (d t : ℤ) : (shift d)⁻¹ t = t - d := rfl
theorem flip_apply (d t : ℤ) : flip d t = d - t := rfl
theorem flip_inv_apply (d t : ℤ) : (flip d)⁻¹ t = d - t := rfl

@[simp] theorem shift_zero : shift 0 = 1 := by
  ext t
  simp [shift_apply]

theorem shift_mul (i j : ℤ) : shift i * shift j = shift (i + j) := by
  ext t
  simp only [Equiv.Perm.mul_apply, shift_apply]
  omega

theorem shift_mul_flip (i j : ℤ) : shift i * flip j = flip (i + j) := by
  ext t
  simp only [Equiv.Perm.mul_apply, shift_apply, flip_apply]
  omega

theorem flip_mul_shift (i j : ℤ) : flip i * shift j = flip (i - j) := by
  ext t
  simp only [Equiv.Perm.mul_apply, shift_apply, flip_apply]
  omega

theorem flip_mul_flip (i j : ℤ) : flip i * flip j = shift (i - j) := by
  ext t
  simp only [Equiv.Perm.mul_apply, shift_apply, flip_apply]
  omega

def shiftHom : Multiplicative ℤ →* Equiv.Perm ℤ where
  toFun t := shift t.toAdd
  map_one' := shift_zero
  map_mul' t u := (shift_mul t.toAdd u.toAdd).symm

theorem shift_zpow (d k : ℤ) : shift d ^ k = shift (k * d) := by
  calc
    shift d ^ k = shiftHom ((Multiplicative.ofAdd d) ^ k) := (shiftHom.map_zpow _ _).symm
    _ = shift (k * d) := by
      change shift (((Multiplicative.ofAdd d) ^ k).toAdd) = _
      simp

theorem shift_eq_zero_of_pow {d : ℤ} {n : ℕ} (hn : 0 < n) (h : shift d ^ n = 1) : d = 0 := by
  have he : shift d ^ n = shift ((n : ℤ) * d) := by simpa using shift_zpow d n
  rw [he] at h
  have hzero : (n : ℤ) * d = 0 := by
    simpa [shift_apply] using congrArg (fun f : Equiv.Perm ℤ => f 0) h
  exact (mul_eq_zero.mp hzero).resolve_left (by exact_mod_cast hn.ne')

def makeAxis (A B : Equiv.Perm ℤ) (hx : B⁻¹ * A * A * B * A * A = 1)
    (hy : A⁻¹ * B * B * A * B * B = 1) : P →* Equiv.Perm ℤ :=
  PresentedGroup.toGroup (rels := rels) (f := ![A, B]) (by
    intro r hr
    simp only [rels, Set.mem_insert_iff, Set.mem_singleton_iff] at hr
    rcases hr with rfl | rfl
    · simpa using hx
    · simpa using hy)

@[simp] theorem makeAxis_a (A B : Equiv.Perm ℤ) hx hy : makeAxis A B hx hy a = A := by
  simp [makeAxis, a, PresentedGroup.toGroup.of]

@[simp] theorem makeAxis_b (A B : Equiv.Perm ℤ) hx hy : makeAxis A B hx hy b = B := by
  simp [makeAxis, b, PresentedGroup.toGroup.of]

def axisX : P →* Equiv.Perm ℤ := makeAxis (shift 1) (flip 0)
  (by
    ext t
    simp only [Equiv.Perm.mul_apply, Equiv.Perm.one_apply, shift_apply, flip_apply, flip_inv_apply]
    omega)
  (by
    ext t
    simp only [Equiv.Perm.mul_apply, Equiv.Perm.one_apply, shift_apply, shift_inv_apply, flip_apply]
    omega)

def axisY : P →* Equiv.Perm ℤ := makeAxis (flip 0) (shift 1)
  (by
    ext t
    simp only [Equiv.Perm.mul_apply, Equiv.Perm.one_apply, shift_apply, shift_inv_apply, flip_apply]
    omega)
  (by
    ext t
    simp only [Equiv.Perm.mul_apply, Equiv.Perm.one_apply, shift_apply, flip_apply, flip_inv_apply]
    omega)

def axisZ : P →* Equiv.Perm ℤ := makeAxis (flip 0) (flip 1)
  (by
    ext t
    simp only [Equiv.Perm.mul_apply, Equiv.Perm.one_apply, flip_apply, flip_inv_apply]
    omega)
  (by
    ext t
    simp only [Equiv.Perm.mul_apply, Equiv.Perm.one_apply, flip_apply, flip_inv_apply]
    omega)

@[simp] theorem axisX_a : axisX a = shift 1 := by simp [axisX]
@[simp] theorem axisY_b : axisY b = shift 1 := by simp [axisY]
@[simp] theorem axisZ_a : axisZ a = flip 0 := by simp [axisZ]
@[simp] theorem axisZ_b : axisZ b = flip 1 := by simp [axisZ]

@[simp] theorem axisX_word (i j k : ℤ) : axisX (word i j k) = shift (i * 2) := by
  simp [word, x, y, z, axisX, shift_mul, shift_mul_flip, flip_mul_flip, shift_zpow]

@[simp] theorem axisY_word (i j k : ℤ) : axisY (word i j k) = shift (j * 2) := by
  simp [word, x, y, z, axisY, shift_mul, flip_mul_shift, flip_mul_flip, shift_zpow]

@[simp] theorem axisZ_word (i j k : ℤ) : axisZ (word i j k) = shift (k * (-2)) := by
  simp [word, x, y, z, axisZ, shift_mul, flip_mul_flip, shift_zpow]

end OMA

open OMA

theorem kaplansky_promislow_torsionfree_pin : type_of% @Kaplansky.promislow_group_is_torsionfree := by
  change Monoid.IsTorsionFree P
  apply Monoid.isTorsionFree_iff_forall_isOfFinOrder_imp_eq_one.mpr
  intro g hg
  obtain ⟨i, j, k, r, rfl⟩ := all_normal g
  obtain ⟨n, hn, hp⟩ := hg.exists_pow_eq_one
  have hzero (f : P →* Equiv.Perm ℤ) (d : ℤ) (he : f (word i j k * rep r) = shift d) : d = 0 := by
    apply shift_eq_zero_of_pow hn
    rw [← he, ← map_pow, hp, map_one]
  fin_cases r
  · have hi := hzero axisX (i * 2) (by simp [rep])
    have hj := hzero axisY (j * 2) (by simp [rep])
    have hk := hzero axisZ (k * (-2)) (by simp [rep])
    have hi' : i = 0 := by omega
    have hj' : j = 0 := by omega
    have hk' : k = 0 := by omega
    simp [word, rep, hi', hj', hk']
  · have h := hzero axisX (i * 2 + 1) (by simp [rep, shift_mul])
    omega
  · have h := hzero axisY (j * 2 + 1) (by simp [rep, shift_mul])
    omega
  · have h := hzero axisZ (k * (-2) + (-1)) (by simp [rep, flip_mul_flip, shift_mul])
    omega

end TransplantPromislow

/-! ## Transplant 2/3 — `proofs/Kaplansky.UnitConjecture.counterexamples.i.lean`
(md5 `4cdbfc535c165e4cdb1ef6296c77b5d9`, verbatim except the dropped import line
and the closing pin rename documented in the header.) -/

section TransplantCounterexamplesI


/-!
# Counterexample to Kaplansky's Unit Conjecture in every prime characteristic

We prove `Kaplansky.UnitConjecture.counterexamples.i`: for every prime `p`, the group ring
`MonoidAlgebra (ZMod p) PromislowGroup` contains a non-trivial unit.

## Proof outline
1. Let `gA, gB` be the generators of `PromislowGroup = ⟨a, b | b⁻¹a²ba², a⁻¹b²ab²⟩`, and set
   `gX = gA²`, `gY = gB²`, `gAB = gA * gB`, `gZ = gAB²`. From the two defining relations, `gX, gY, gZ`
   pairwise commute and are inverted/fixed under conjugation by `gA, gB, gAB`.
2. Let `N = Multiplicative (ℤ × ℤ × ℤ)` and `R = MonoidAlgebra (ZMod p) N` (a commutative ring of
   characteristic `p`). The group homomorphism `ι : N →* PromislowGroup` induces a ring embedding
   `embed : R →+* MonoidAlgebra (ZMod p) PromislowGroup` intertwined with three coordinate-flip
   automorphisms `σA, σB, σC` of `R`.
3. Following Murray (2021) and Passman (2021), put `H = (1 - Z) ^ (p - 2)` and
   `Ha = (1 - Z⁻¹) ^ (p - 2)` in `R`, and define `U = P + Q a + R b + S ab` and
   `V = P' + Q' a + R' b + S' ab` with `P' = X⁻¹ σA(P)`, `Q' = -X⁻¹ Q`, `R' = -Y⁻¹ R`,
   `S' = Z⁻¹ σA(S)`. The single Frobenius identity `(1 - Z)(Z - 1) H Ha = -Z² H - Ha` in
   characteristic `p` collapses all four components of `U * V` and `V * U` to `1` via cleared
   polynomial identities.
4. A concrete 4×4 integer matrix representation `φ : PromislowGroup →* (Matrix (Fin 4) (Fin 4) ℤ)ˣ`
   separates the four `N`-cosets and acts injectively on `N`, showing that the image of `U` has
   coefficient `1 ≠ 0` at both `φ(gX * gAB)` and `φ(gY * gAB)`. Hence `U` is not a trivial unit.
-/

-- Problem: Kaplansky's Conjectures — i
-- Upstream: formal-conjectures FormalConjectures/Wikipedia/Kaplansky.lean:114 (declaration Kaplansky.UnitConjecture.counterexamples.i)
-- Credit: @TheWaler (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace KaplanskyUnitCharP

open Kaplansky

noncomputable section

/- ### Relations in `PromislowGroup` -/

private abbrev P := PromislowGroup

private def gA : P := PresentedGroup.of (0 : Fin 2)
private def gB : P := PresentedGroup.of (1 : Fin 2)
private def gX : P := gA * gA
private def gY : P := gB * gB
private def gAB : P := gA * gB
private def gZ : P := gAB * gAB

private lemma rel_b_a2 : gB⁻¹ * gA * gA * gB * gA * gA = 1 := by
  let fa := FreeGroup.of (0 : Fin 2)
  let fb := FreeGroup.of (1 : Fin 2)
  have hmem : fb⁻¹ * fa * fa * fb * fa * fa ∈
      ({fb⁻¹ * fa * fa * fb * fa * fa, fa⁻¹ * fb * fb * fa * fb * fb} : Set (FreeGroup (Fin 2))) :=
    Set.mem_insert _ _
  have h := PresentedGroup.one_of_mem hmem
  simpa [gA, gB, fa, fb, PresentedGroup.of, map_mul, map_inv] using h

private lemma rel_a_b2 : gA⁻¹ * gB * gB * gA * gB * gB = 1 := by
  let fa := FreeGroup.of (0 : Fin 2)
  let fb := FreeGroup.of (1 : Fin 2)
  have hmem : fa⁻¹ * fb * fb * fa * fb * fb ∈
      ({fb⁻¹ * fa * fa * fb * fa * fa, fa⁻¹ * fb * fb * fa * fb * fb} : Set (FreeGroup (Fin 2))) :=
    Set.mem_insert_of_mem _ (Set.mem_singleton _)
  have h := PresentedGroup.one_of_mem hmem
  simpa [gA, gB, fa, fb, PresentedGroup.of, map_mul, map_inv] using h

private lemma gB_mul_gX : gB * gX = gX⁻¹ * gB := by
  have h : gB⁻¹ * gX * gB * gX = 1 := by
    simpa [gX, mul_assoc] using rel_b_a2
  calc
    gB * gX = gX⁻¹ * (gB * (gB⁻¹ * gX * gB * gX)) := by group
    _ = gX⁻¹ * (gB * 1) := by rw [h]
    _ = gX⁻¹ * gB := by group

private lemma gB_mul_gX_inv : gB * gX⁻¹ = gX * gB := by
  calc
    gB * gX⁻¹ = gX * (gX⁻¹ * gB) * gX⁻¹ := by group
    _ = gX * (gB * gX) * gX⁻¹ := by rw [← gB_mul_gX]
    _ = gX * gB := by group

private lemma gA_mul_gY : gA * gY = gY⁻¹ * gA := by
  have h : gA⁻¹ * gY * gA * gY = 1 := by
    simpa [gY, mul_assoc] using rel_a_b2
  calc
    gA * gY = gY⁻¹ * (gA * (gA⁻¹ * gY * gA * gY)) := by group
    _ = gY⁻¹ * (gA * 1) := by rw [h]
    _ = gY⁻¹ * gA := by group

private lemma gA_mul_gY_inv : gA * gY⁻¹ = gY * gA := by
  calc
    gA * gY⁻¹ = gY * (gY⁻¹ * gA) * gY⁻¹ := by group
    _ = gY * (gA * gY) * gY⁻¹ := by rw [← gA_mul_gY]
    _ = gY * gA := by group

private lemma gA_mul_gX : gA * gX = gX * gA := by
  simp only [gX, mul_assoc]

private lemma gA_mul_gX_inv : gA * gX⁻¹ = gX⁻¹ * gA := by
  calc
    gA * gX⁻¹ = gX⁻¹ * (gX * gA) * gX⁻¹ := by group
    _ = gX⁻¹ * (gA * gX) * gX⁻¹ := by rw [← gA_mul_gX]
    _ = gX⁻¹ * gA := by group

private lemma gB_mul_gY : gB * gY = gY * gB := by
  simp only [gY, mul_assoc]

private lemma gB_mul_gY_inv : gB * gY⁻¹ = gY⁻¹ * gB := by
  calc
    gB * gY⁻¹ = gY⁻¹ * (gY * gB) * gY⁻¹ := by group
    _ = gY⁻¹ * (gB * gY) * gY⁻¹ := by rw [← gB_mul_gY]
    _ = gY⁻¹ * gB := by group

private lemma gX_mul_gY : gX * gY = gY * gX := by
  calc
    gX * gY = gA * (gA * gY) := by simp only [gX, mul_assoc]
    _ = gA * (gY⁻¹ * gA) := by rw [gA_mul_gY]
    _ = (gA * gY⁻¹) * gA := by simp only [mul_assoc]
    _ = (gY * gA) * gA := by rw [gA_mul_gY_inv]
    _ = gY * gX := by simp only [gX, mul_assoc]

private lemma gA_mul_gZ : gA * gZ = gZ⁻¹ * gA := by
  have hprod : (gA * gZ * gA⁻¹) * gZ = 1 := by
    calc
      gA * gZ * gA⁻¹ * gZ
        = gX * gB * (gA * gY) * gA * gB := by simp only [gZ, gAB, gX, gY, mul_assoc]; group
      _ = gX * gB * (gY⁻¹ * gA) * gA * gB := by rw [gA_mul_gY]
      _ = gX * (gB * gY⁻¹) * gX * gB := by simp only [gX, mul_assoc]
      _ = gX * (gY⁻¹ * gB) * gX * gB := by rw [gB_mul_gY_inv]
      _ = gX * gY⁻¹ * (gB * gX) * gB := by simp only [mul_assoc]
      _ = gX * gY⁻¹ * (gX⁻¹ * gB) * gB := by rw [gB_mul_gX]
      _ = gX * gY⁻¹ * gX⁻¹ * gY := by simp only [gY, mul_assoc]
      _ = gX * gY⁻¹ * gX⁻¹ * (gX * gY * gX⁻¹) := by rw [gX_mul_gY]; group
      _ = 1 := by group
  calc
    gA * gZ = (gA * gZ * gA⁻¹ * gZ) * gZ⁻¹ * gA := by group
    _ = 1 * gZ⁻¹ * gA := by rw [hprod]
    _ = gZ⁻¹ * gA := by group

private lemma gB_mul_gZ : gB * gZ = gZ⁻¹ * gB := by
  have hprod : (gB * gZ * gB⁻¹) * gZ = 1 := by
    calc
      gB * gZ * gB⁻¹ * gZ
        = gB * gA * (gB * gX) * gB * gA * gB := by simp only [gZ, gAB, gX, mul_assoc]; group
      _ = gB * gA * (gX⁻¹ * gB) * gB * gA * gB := by rw [gB_mul_gX]
      _ = gB * (gA * gX⁻¹) * gY * gA * gB := by simp only [gY, mul_assoc]
      _ = gB * (gX⁻¹ * gA) * gY * gA * gB := by rw [gA_mul_gX_inv]
      _ = gB * gX⁻¹ * (gA * gY) * gA * gB := by simp only [mul_assoc]
      _ = gB * gX⁻¹ * (gY⁻¹ * gA) * gA * gB := by rw [gA_mul_gY]
      _ = (gB * gX⁻¹) * gY⁻¹ * gX * gB := by simp only [gX, mul_assoc]
      _ = (gX * gB) * gY⁻¹ * gX * gB := by rw [gB_mul_gX_inv]
      _ = gX * (gB * gY⁻¹) * gX * gB := by simp only [mul_assoc]
      _ = gX * (gY⁻¹ * gB) * gX * gB := by rw [gB_mul_gY_inv]
      _ = gX * gY⁻¹ * (gB * gX) * gB := by simp only [mul_assoc]
      _ = gX * gY⁻¹ * (gX⁻¹ * gB) * gB := by rw [gB_mul_gX]
      _ = gX * gY⁻¹ * gX⁻¹ * gY := by simp only [gY, mul_assoc]
      _ = gX * gY⁻¹ * gX⁻¹ * (gX * gY * gX⁻¹) := by rw [gX_mul_gY]; group
      _ = 1 := by group
  calc
    gB * gZ = (gB * gZ * gB⁻¹ * gZ) * gZ⁻¹ * gB := by group
    _ = 1 * gZ⁻¹ * gB := by rw [hprod]
    _ = gZ⁻¹ * gB := by group

private lemma gA_mul_gZ_inv : gA * gZ⁻¹ = gZ * gA := by
  calc
    gA * gZ⁻¹ = gZ * (gZ⁻¹ * gA) * gZ⁻¹ := by group
    _ = gZ * (gA * gZ) * gZ⁻¹ := by rw [← gA_mul_gZ]
    _ = gZ * gA := by group

private lemma gB_mul_gZ_inv : gB * gZ⁻¹ = gZ * gB := by
  calc
    gB * gZ⁻¹ = gZ * (gZ⁻¹ * gB) * gZ⁻¹ := by group
    _ = gZ * (gB * gZ) * gZ⁻¹ := by rw [← gB_mul_gZ]
    _ = gZ * gB := by group

private lemma gX_mul_gZ : gX * gZ = gZ * gX := by
  calc
    gX * gZ = gA * (gA * gZ) := by simp only [gX, mul_assoc]
    _ = gA * (gZ⁻¹ * gA) := by rw [gA_mul_gZ]
    _ = (gA * gZ⁻¹) * gA := by simp only [mul_assoc]
    _ = (gZ * gA) * gA := by rw [gA_mul_gZ_inv]
    _ = gZ * gX := by simp only [gX, mul_assoc]

private lemma gY_mul_gZ : gY * gZ = gZ * gY := by
  calc
    gY * gZ = gB * (gB * gZ) := by simp only [gY, mul_assoc]
    _ = gB * (gZ⁻¹ * gB) := by rw [gB_mul_gZ]
    _ = (gB * gZ⁻¹) * gB := by simp only [mul_assoc]
    _ = (gZ * gB) * gB := by rw [gB_mul_gZ_inv]
    _ = gZ * gY := by simp only [gY, mul_assoc]

private lemma gB_mul_gA : gB * gA = gX⁻¹ * gY * gZ⁻¹ * gAB := by
  have h1 : gA⁻¹ = gX⁻¹ * gA := by simp only [gX]; group
  have h2 : gB⁻¹ = gY⁻¹ * gB := by simp only [gY]; group
  calc
    gB * gA = gA⁻¹ * gZ * gB⁻¹ := by simp only [gZ, gAB, mul_assoc]; group
    _ = gX⁻¹ * (gA * gZ) * (gY⁻¹ * gB) := by rw [h1, h2]; simp only [mul_assoc]
    _ = gX⁻¹ * (gZ⁻¹ * gA) * (gY⁻¹ * gB) := by rw [gA_mul_gZ]
    _ = gX⁻¹ * gZ⁻¹ * (gA * gY⁻¹) * gB := by simp only [mul_assoc]
    _ = gX⁻¹ * gZ⁻¹ * (gY * gA) * gB := by rw [gA_mul_gY_inv]
    _ = gX⁻¹ * (gZ⁻¹ * gY) * gAB := by simp only [gAB, mul_assoc]
    _ = gX⁻¹ * (gY * gZ⁻¹) * gAB := by
          have hzy : gZ⁻¹ * gY = gY * gZ⁻¹ := by
            calc
              gZ⁻¹ * gY = gZ⁻¹ * (gY * gZ) * gZ⁻¹ := by group
              _ = gZ⁻¹ * (gZ * gY) * gZ⁻¹ := by rw [gY_mul_gZ]
              _ = gY * gZ⁻¹ := by group
          rw [hzy]
    _ = gX⁻¹ * gY * gZ⁻¹ * gAB := by simp only [mul_assoc]

private lemma gA_mul_gAB : gA * gAB = gX * gB := by
  simp only [gAB, gX, mul_assoc]

private lemma gB_mul_gAB : gB * gAB = gX⁻¹ * gZ⁻¹ * gA := by
  calc
    gB * gAB = (gB * gA) * gB := by simp only [gAB, mul_assoc]
    _ = (gX⁻¹ * gY * gZ⁻¹ * gAB) * gB := by rw [gB_mul_gA]
    _ = gX⁻¹ * gY * gZ⁻¹ * (gA * gY) := by simp only [gAB, gY, mul_assoc]
    _ = gX⁻¹ * gY * gZ⁻¹ * (gY⁻¹ * gA) := by rw [gA_mul_gY]
    _ = gX⁻¹ * gY * (gZ⁻¹ * gY⁻¹) * gA := by simp only [mul_assoc]
    _ = gX⁻¹ * gY * (gY⁻¹ * gZ⁻¹) * gA := by
          have h : gZ⁻¹ * gY⁻¹ = gY⁻¹ * gZ⁻¹ := by
            calc
              gZ⁻¹ * gY⁻¹ = (gY * gZ)⁻¹ := by group
              _ = (gZ * gY)⁻¹ := by rw [gY_mul_gZ]
              _ = gY⁻¹ * gZ⁻¹ := by group
          rw [h]
    _ = gX⁻¹ * gZ⁻¹ * gA := by group

private lemma gAB_mul_gA : gAB * gA = gY⁻¹ * gZ * gB := by
  calc
    gAB * gA = gA * (gB * gA) := by simp only [gAB, mul_assoc]
    _ = gA * (gX⁻¹ * gY * gZ⁻¹ * gAB) := by rw [gB_mul_gA]
    _ = (gA * gX⁻¹) * gY * gZ⁻¹ * gAB := by simp only [mul_assoc]
    _ = (gX⁻¹ * gA) * gY * gZ⁻¹ * gAB := by rw [gA_mul_gX_inv]
    _ = gX⁻¹ * (gA * gY) * gZ⁻¹ * gAB := by simp only [mul_assoc]
    _ = gX⁻¹ * (gY⁻¹ * gA) * gZ⁻¹ * gAB := by rw [gA_mul_gY]
    _ = gX⁻¹ * gY⁻¹ * (gA * gZ⁻¹) * gAB := by simp only [mul_assoc]
    _ = gX⁻¹ * gY⁻¹ * (gZ * gA) * gAB := by rw [gA_mul_gZ_inv]
    _ = gX⁻¹ * gY⁻¹ * gZ * (gA * gAB) := by simp only [mul_assoc]
    _ = gX⁻¹ * gY⁻¹ * gZ * (gX * gB) := by rw [gA_mul_gAB]
    _ = gX⁻¹ * gY⁻¹ * (gZ * gX) * gB := by simp only [mul_assoc]
    _ = gX⁻¹ * gY⁻¹ * (gX * gZ) * gB := by rw [gX_mul_gZ]
    _ = gX⁻¹ * (gY⁻¹ * gX) * gZ * gB := by simp only [mul_assoc]
    _ = gX⁻¹ * (gX * gY⁻¹) * gZ * gB := by
          have h : gY⁻¹ * gX = gX * gY⁻¹ := by
            calc
              gY⁻¹ * gX = gY⁻¹ * (gX * gY) * gY⁻¹ := by group
              _ = gY⁻¹ * (gY * gX) * gY⁻¹ := by rw [gX_mul_gY]
              _ = gX * gY⁻¹ := by group
          rw [h]
    _ = gY⁻¹ * gZ * gB := by group

private lemma gAB_mul_gB : gAB * gB = gY⁻¹ * gA := by
  calc
    gAB * gB = gA * gY := by simp only [gAB, gY, mul_assoc]
    _ = gY⁻¹ * gA := gA_mul_gY

private lemma gAB_mul_gAB : gAB * gAB = gZ := rfl

/- ### Commutative Laurent-polynomial subring `R` and coordinate-flip automorphisms -/

private abbrev N := Multiplicative (ℤ × ℤ × ℤ)

private def mkN (i j k : ℤ) : N := Multiplicative.ofAdd (i, j, k)

private lemma mkN_mul (i₁ j₁ k₁ i₂ j₂ k₂ : ℤ) :
    mkN i₁ j₁ k₁ * mkN i₂ j₂ k₂ = mkN (i₁ + i₂) (j₁ + j₂) (k₁ + k₂) := rfl

private lemma mkN_one : mkN 0 0 0 = 1 := rfl

private lemma commute_zpow {G : Type*} [Group G] {a b : G} (h : a * b = b * a) (m n : ℤ) :
    a ^ m * b ^ n = b ^ n * a ^ m :=
  (Commute.zpow_right (Commute.zpow_left h m) n).eq

private lemma conj_zpow_inv {G : Type*} [Group G] {g a : G} (h : g * a = a⁻¹ * g) (n : ℤ) :
    g * a ^ n = a ^ (-n) * g := by
  have h1 : g * a * g⁻¹ = a⁻¹ := by rw [h]; group
  have h2 : g * a ^ n * g⁻¹ = a ^ (-n) := by
    rw [← conj_zpow, h1, inv_zpow, zpow_neg]
  calc
    g * a ^ n = (g * a ^ n * g⁻¹) * g := by group
    _ = a ^ (-n) * g := by rw [h2]

private lemma conj_zpow_eq {G : Type*} [Group G] {g a : G} (h : g * a = a * g) (n : ℤ) :
    g * a ^ n = a ^ n * g :=
  (Commute.zpow_right h n).eq

private def ι : N →* P where
  toFun n :=
    let v := Multiplicative.toAdd n
    gX ^ v.1 * gY ^ v.2.1 * gZ ^ v.2.2
  map_one' := by simp
  map_mul' n₁ n₂ := by
    rcases n₁ with ⟨i₁, j₁, k₁⟩
    rcases n₂ with ⟨i₂, j₂, k₂⟩
    change gX ^ (i₁ + i₂) * gY ^ (j₁ + j₂) * gZ ^ (k₁ + k₂) =
      (gX ^ i₁ * gY ^ j₁ * gZ ^ k₁) * (gX ^ i₂ * gY ^ j₂ * gZ ^ k₂)
    have hxy := commute_zpow gX_mul_gY
    have hxz := commute_zpow gX_mul_gZ
    have hyz := commute_zpow gY_mul_gZ
    rw [zpow_add, zpow_add, zpow_add]
    calc
      gX ^ i₁ * gX ^ i₂ * (gY ^ j₁ * gY ^ j₂) * (gZ ^ k₁ * gZ ^ k₂)
        = gX ^ i₁ * (gX ^ i₂ * gY ^ j₁) * gY ^ j₂ * gZ ^ k₁ * gZ ^ k₂ := by simp only [mul_assoc]
      _ = gX ^ i₁ * (gY ^ j₁ * gX ^ i₂) * gY ^ j₂ * gZ ^ k₁ * gZ ^ k₂ := by rw [hxy i₂ j₁]
      _ = gX ^ i₁ * gY ^ j₁ * gX ^ i₂ * (gY ^ j₂ * gZ ^ k₁) * gZ ^ k₂ := by simp only [mul_assoc]
      _ = gX ^ i₁ * gY ^ j₁ * gX ^ i₂ * (gZ ^ k₁ * gY ^ j₂) * gZ ^ k₂ := by rw [hyz j₂ k₁]
      _ = gX ^ i₁ * gY ^ j₁ * (gX ^ i₂ * gZ ^ k₁) * gY ^ j₂ * gZ ^ k₂ := by simp only [mul_assoc]
      _ = gX ^ i₁ * gY ^ j₁ * (gZ ^ k₁ * gX ^ i₂) * gY ^ j₂ * gZ ^ k₂ := by rw [hxz i₂ k₁]
      _ = (gX ^ i₁ * gY ^ j₁ * gZ ^ k₁) * (gX ^ i₂ * gY ^ j₂ * gZ ^ k₂) := by simp only [mul_assoc]

private def flipA : N →* N where
  toFun n := let v := Multiplicative.toAdd n; mkN v.1 (-v.2.1) (-v.2.2)
  map_one' := rfl
  map_mul' n₁ n₂ := by
    rcases n₁ with ⟨i₁, j₁, k₁⟩; rcases n₂ with ⟨i₂, j₂, k₂⟩
    change mkN (i₁ + i₂) (-(j₁ + j₂)) (-(k₁ + k₂)) =
      mkN (i₁ + i₂) (-j₁ + -j₂) (-k₁ + -k₂)
    congr 1; ring; ring

private def flipB : N →* N where
  toFun n := let v := Multiplicative.toAdd n; mkN (-v.1) v.2.1 (-v.2.2)
  map_one' := rfl
  map_mul' n₁ n₂ := by
    rcases n₁ with ⟨i₁, j₁, k₁⟩; rcases n₂ with ⟨i₂, j₂, k₂⟩
    change mkN (-(i₁ + i₂)) (j₁ + j₂) (-(k₁ + k₂)) =
      mkN (-i₁ + -i₂) (j₁ + j₂) (-k₁ + -k₂)
    congr 1; ring; ring

private def flipC : N →* N where
  toFun n := let v := Multiplicative.toAdd n; mkN (-v.1) (-v.2.1) v.2.2
  map_one' := rfl
  map_mul' n₁ n₂ := by
    rcases n₁ with ⟨i₁, j₁, k₁⟩; rcases n₂ with ⟨i₂, j₂, k₂⟩
    change mkN (-(i₁ + i₂)) (-(j₁ + j₂)) (k₁ + k₂) =
      mkN (-i₁ + -i₂) (-j₁ + -j₂) (k₁ + k₂)
    congr 1; ring; ring

private lemma gA_mul_ι (n : N) : gA * ι n = ι (flipA n) * gA := by
  rcases n with ⟨i, j, k⟩
  change gA * (gX ^ i * gY ^ j * gZ ^ k) = gX ^ i * gY ^ (-j) * gZ ^ (-k) * gA
  calc
    gA * (gX ^ i * gY ^ j * gZ ^ k)
      = (gA * gX ^ i) * gY ^ j * gZ ^ k := by simp only [mul_assoc]
    _ = (gX ^ i * gA) * gY ^ j * gZ ^ k := by rw [conj_zpow_eq gA_mul_gX i]
    _ = gX ^ i * (gA * gY ^ j) * gZ ^ k := by simp only [mul_assoc]
    _ = gX ^ i * (gY ^ (-j) * gA) * gZ ^ k := by rw [conj_zpow_inv gA_mul_gY j]
    _ = gX ^ i * gY ^ (-j) * (gA * gZ ^ k) := by simp only [mul_assoc]
    _ = gX ^ i * gY ^ (-j) * (gZ ^ (-k) * gA) := by rw [conj_zpow_inv gA_mul_gZ k]
    _ = gX ^ i * gY ^ (-j) * gZ ^ (-k) * gA := by simp only [mul_assoc]

private lemma gB_mul_ι (n : N) : gB * ι n = ι (flipB n) * gB := by
  rcases n with ⟨i, j, k⟩
  change gB * (gX ^ i * gY ^ j * gZ ^ k) = gX ^ (-i) * gY ^ j * gZ ^ (-k) * gB
  calc
    gB * (gX ^ i * gY ^ j * gZ ^ k)
      = (gB * gX ^ i) * gY ^ j * gZ ^ k := by simp only [mul_assoc]
    _ = (gX ^ (-i) * gB) * gY ^ j * gZ ^ k := by rw [conj_zpow_inv gB_mul_gX i]
    _ = gX ^ (-i) * (gB * gY ^ j) * gZ ^ k := by simp only [mul_assoc]
    _ = gX ^ (-i) * (gY ^ j * gB) * gZ ^ k := by rw [conj_zpow_eq gB_mul_gY j]
    _ = gX ^ (-i) * gY ^ j * (gB * gZ ^ k) := by simp only [mul_assoc]
    _ = gX ^ (-i) * gY ^ j * (gZ ^ (-k) * gB) := by rw [conj_zpow_inv gB_mul_gZ k]
    _ = gX ^ (-i) * gY ^ j * gZ ^ (-k) * gB := by simp only [mul_assoc]

private lemma gAB_mul_ι (n : N) : gAB * ι n = ι (flipC n) * gAB := by
  rcases n with ⟨i, j, k⟩
  have hflip : flipA (flipB (mkN i j k)) = flipC (mkN i j k) := by
    change mkN (-i) (-j) (-(-k)) = mkN (-i) (-j) k
    simp
  calc
    gAB * ι (mkN i j k) = gA * (gB * ι (mkN i j k)) := by simp only [gAB, mul_assoc]
    _ = gA * (ι (flipB (mkN i j k)) * gB) := by rw [gB_mul_ι]
    _ = (gA * ι (flipB (mkN i j k))) * gB := by simp only [mul_assoc]
    _ = (ι (flipA (flipB (mkN i j k))) * gA) * gB := by rw [gA_mul_ι]
    _ = ι (flipC (mkN i j k)) * gAB := by rw [hflip]; simp only [gAB, mul_assoc]

/- ### Group algebra over `ZMod p` -/

section RingAlgebra

variable (p : ℕ) [hp : Fact p.Prime]

private abbrev R (p : ℕ) := MonoidAlgebra (ZMod p) N
private abbrev A (p : ℕ) := MonoidAlgebra (ZMod p) P

private def embed : R p →+* A p := MonoidAlgebra.mapDomainRingHom (ZMod p) ι
private def σA : R p →+* R p := MonoidAlgebra.mapDomainRingHom (ZMod p) flipA
private def σB : R p →+* R p := MonoidAlgebra.mapDomainRingHom (ZMod p) flipB
private def σC : R p →+* R p := MonoidAlgebra.mapDomainRingHom (ZMod p) flipC

private def eA : A p := MonoidAlgebra.single gA 1
private def eB : A p := MonoidAlgebra.single gB 1
private def eAB : A p := MonoidAlgebra.single gAB 1

private def rX : R p := MonoidAlgebra.single (mkN 1 0 0) 1
private def rXi : R p := MonoidAlgebra.single (mkN (-1) 0 0) 1
private def rY : R p := MonoidAlgebra.single (mkN 0 1 0) 1
private def rYi : R p := MonoidAlgebra.single (mkN 0 (-1) 0) 1
private def rZ : R p := MonoidAlgebra.single (mkN 0 0 1) 1
private def rZi : R p := MonoidAlgebra.single (mkN 0 0 (-1)) 1

private lemma rX_mul_rXi : rX p * rXi p = 1 := by
  simp [rX, rXi, MonoidAlgebra.single_mul_single, mkN_mul, mkN_one, MonoidAlgebra.one_def]

private lemma rY_mul_rYi : rY p * rYi p = 1 := by
  simp [rY, rYi, MonoidAlgebra.single_mul_single, mkN_mul, mkN_one, MonoidAlgebra.one_def]

private lemma rZ_mul_rZi : rZ p * rZi p = 1 := by
  simp [rZ, rZi, MonoidAlgebra.single_mul_single, mkN_mul, mkN_one, MonoidAlgebra.one_def]

private lemma embed_single (n : N) (c : ZMod p) :
    embed p (MonoidAlgebra.single n c) = MonoidAlgebra.single (ι n) c := by
  simp [embed]

private lemma σA_single (n : N) (c : ZMod p) :
    σA p (MonoidAlgebra.single n c) = MonoidAlgebra.single (flipA n) c := by
  simp [σA]

private lemma σB_single (n : N) (c : ZMod p) :
    σB p (MonoidAlgebra.single n c) = MonoidAlgebra.single (flipB n) c := by
  simp [σB]

private lemma σC_single (n : N) (c : ZMod p) :
    σC p (MonoidAlgebra.single n c) = MonoidAlgebra.single (flipC n) c := by
  simp [σC]

private lemma eA_mul_embed (f : R p) : eA p * embed p f = embed p (σA p f) * eA p := by
  refine MonoidAlgebra.induction_linear f ?_ ?_ ?_
  · simp
  · intro f₁ f₂ h₁ h₂
    simp only [map_add, mul_add, add_mul, h₁, h₂]
  · intro n c
    rw [embed_single, σA_single, embed_single]
    simp only [eA, MonoidAlgebra.single_mul_single, one_mul, mul_one, gA_mul_ι]

private lemma eB_mul_embed (f : R p) : eB p * embed p f = embed p (σB p f) * eB p := by
  refine MonoidAlgebra.induction_linear f ?_ ?_ ?_
  · simp
  · intro f₁ f₂ h₁ h₂
    simp only [map_add, mul_add, add_mul, h₁, h₂]
  · intro n c
    rw [embed_single, σB_single, embed_single]
    simp only [eB, MonoidAlgebra.single_mul_single, one_mul, mul_one, gB_mul_ι]

private lemma eAB_mul_embed (f : R p) : eAB p * embed p f = embed p (σC p f) * eAB p := by
  refine MonoidAlgebra.induction_linear f ?_ ?_ ?_
  · simp
  · intro f₁ f₂ h₁ h₂
    simp only [map_add, mul_add, add_mul, h₁, h₂]
  · intro n c
    rw [embed_single, σC_single, embed_single]
    simp only [eAB, MonoidAlgebra.single_mul_single, one_mul, mul_one, gAB_mul_ι]

private lemma eA_mul_eA : eA p * eA p = embed p (rX p) := by
  rw [rX, embed_single]
  simp only [eA, MonoidAlgebra.single_mul_single, one_mul, ι, mkN]
  simp [gX]

private lemma eA_mul_eB : eA p * eB p = eAB p := by
  simp [eA, eB, eAB, MonoidAlgebra.single_mul_single, gAB]

private lemma eA_mul_eAB : eA p * eAB p = embed p (rX p) * eB p := by
  rw [rX, embed_single]
  simp only [eA, eB, eAB, MonoidAlgebra.single_mul_single, one_mul, ι, mkN]
  simp [gA_mul_gAB]

private lemma eB_mul_eA : eB p * eA p = embed p (rXi p * rY p * rZi p) * eAB p := by
  have h1 : rXi p * rY p * rZi p = MonoidAlgebra.single (mkN (-1) 1 (-1)) 1 := by
    simp [rXi, rY, rZi, MonoidAlgebra.single_mul_single, mkN_mul]
  rw [h1, embed_single]
  simp only [eA, eB, eAB, MonoidAlgebra.single_mul_single, one_mul, ι, mkN]
  simp [gB_mul_gA]

private lemma eB_mul_eB : eB p * eB p = embed p (rY p) := by
  rw [rY, embed_single]
  simp only [eB, MonoidAlgebra.single_mul_single, one_mul, ι, mkN]
  simp [gY]

private lemma eB_mul_eAB : eB p * eAB p = embed p (rXi p * rZi p) * eA p := by
  have h1 : rXi p * rZi p = MonoidAlgebra.single (mkN (-1) 0 (-1)) 1 := by
    simp [rXi, rZi, MonoidAlgebra.single_mul_single, mkN_mul]
  rw [h1, embed_single]
  simp only [eA, eB, eAB, MonoidAlgebra.single_mul_single, one_mul, ι, mkN]
  simp [gB_mul_gAB]

private lemma eAB_mul_eA : eAB p * eA p = embed p (rYi p * rZ p) * eB p := by
  have h1 : rYi p * rZ p = MonoidAlgebra.single (mkN 0 (-1) 1) 1 := by
    simp [rYi, rZ, MonoidAlgebra.single_mul_single, mkN_mul]
  rw [h1, embed_single]
  simp only [eA, eB, eAB, MonoidAlgebra.single_mul_single, one_mul, ι, mkN]
  simp [gAB_mul_gA]

private lemma eAB_mul_eB : eAB p * eB p = embed p (rYi p) * eA p := by
  rw [rYi, embed_single]
  simp only [eA, eB, eAB, MonoidAlgebra.single_mul_single, one_mul, ι, mkN]
  simp [gAB_mul_gB]

private lemma eAB_mul_eAB : eAB p * eAB p = embed p (rZ p) := by
  rw [rZ, embed_single]
  simp only [eAB, MonoidAlgebra.single_mul_single, one_mul, ι, mkN]
  simp [gAB_mul_gAB]

private def quad (p1 q1 r1 s1 : R p) : A p :=
  embed p p1 + embed p q1 * eA p + embed p r1 * eB p + embed p s1 * eAB p

private lemma quad_one : quad p 1 0 0 0 = 1 := by
  simp [quad]

private lemma quad_mul (p1 q1 r1 s1 p2 q2 r2 s2 : R p) :
    quad p p1 q1 r1 s1 * quad p p2 q2 r2 s2 =
      quad p
        (p1 * p2 + q1 * σA p q2 * rX p + r1 * σB p r2 * rY p + s1 * σC p s2 * rZ p)
        (p1 * q2 + q1 * σA p p2 + r1 * σB p s2 * (rXi p * rZi p) + s1 * σC p r2 * rYi p)
        (p1 * r2 + q1 * σA p s2 * rX p + r1 * σB p p2 + s1 * σC p q2 * (rYi p * rZ p))
        (p1 * s2 + q1 * σA p r2 + r1 * σB p q2 * (rXi p * rY p * rZi p) + s1 * σC p p2) := by
  simp only [quad, add_mul, mul_add]
  have hA1 : ∀ f g : R p, embed p f * eA p * embed p g = embed p (f * σA p g) * eA p := by
    intro f g; rw [mul_assoc, eA_mul_embed, ← mul_assoc, ← map_mul]
  have hA2 : ∀ f g : R p, embed p f * eA p * (embed p g * eA p) = embed p (f * σA p g * rX p) := by
    intro f g
    rw [← mul_assoc, hA1, mul_assoc, eA_mul_eA, ← map_mul]
  have hA3 : ∀ f g : R p, embed p f * eA p * (embed p g * eB p) = embed p (f * σA p g) * eAB p := by
    intro f g
    rw [← mul_assoc, hA1, mul_assoc, eA_mul_eB]
  have hA4 : ∀ f g : R p, embed p f * eA p * (embed p g * eAB p) =
      embed p (f * σA p g * rX p) * eB p := by
    intro f g
    rw [← mul_assoc, hA1, mul_assoc, eA_mul_eAB, ← mul_assoc, ← map_mul]
  have hB1 : ∀ f g : R p, embed p f * eB p * embed p g = embed p (f * σB p g) * eB p := by
    intro f g; rw [mul_assoc, eB_mul_embed, ← mul_assoc, ← map_mul]
  have hB2 : ∀ f g : R p, embed p f * eB p * (embed p g * eA p) =
      embed p (f * σB p g * (rXi p * rY p * rZi p)) * eAB p := by
    intro f g
    rw [← mul_assoc, hB1, mul_assoc, eB_mul_eA, ← mul_assoc, ← map_mul]
  have hB3 : ∀ f g : R p, embed p f * eB p * (embed p g * eB p) = embed p (f * σB p g * rY p) := by
    intro f g
    rw [← mul_assoc, hB1, mul_assoc, eB_mul_eB, ← map_mul]
  have hB4 : ∀ f g : R p, embed p f * eB p * (embed p g * eAB p) =
      embed p (f * σB p g * (rXi p * rZi p)) * eA p := by
    intro f g
    rw [← mul_assoc, hB1, mul_assoc, eB_mul_eAB, ← mul_assoc, ← map_mul]
  have hC1 : ∀ f g : R p, embed p f * eAB p * embed p g = embed p (f * σC p g) * eAB p := by
    intro f g; rw [mul_assoc, eAB_mul_embed, ← mul_assoc, ← map_mul]
  have hC2 : ∀ f g : R p, embed p f * eAB p * (embed p g * eA p) =
      embed p (f * σC p g * (rYi p * rZ p)) * eB p := by
    intro f g
    rw [← mul_assoc, hC1, mul_assoc, eAB_mul_eA, ← mul_assoc, ← map_mul]
  have hC3 : ∀ f g : R p, embed p f * eAB p * (embed p g * eB p) =
      embed p (f * σC p g * rYi p) * eA p := by
    intro f g
    rw [← mul_assoc, hC1, mul_assoc, eAB_mul_eB, ← mul_assoc, ← map_mul]
  have hC4 : ∀ f g : R p, embed p f * eAB p * (embed p g * eAB p) =
      embed p (f * σC p g * rZ p) := by
    intro f g
    rw [← mul_assoc, hC1, mul_assoc, eAB_mul_eAB, ← map_mul]
  simp only [hA1, hA2, hA3, hA4, hB1, hB2, hB3, hB4, hC1, hC2, hC3, hC4,
    ← mul_assoc, ← map_mul, map_add, add_mul]
  abel

/- ### Murray–Passman unit in characteristic `p` -/

private lemma charP_R : CharP (R p) p := by
  have hinj : Function.Injective (algebraMap (ZMod p) (R p)) := by
    intro c₁ c₂ h
    have h1 := congr_arg (fun f : R p => f.coeff (1 : N)) h
    simpa [Algebra.algebraMap_eq_smul_one, MonoidAlgebra.coeff_smul_apply,
      MonoidAlgebra.coeff_one_one] using h1
  refine ⟨fun n => ?_⟩
  rw [← map_natCast (algebraMap (ZMod p) (R p)), ← map_zero (algebraMap (ZMod p) (R p)),
    hinj.eq_iff, CharP.cast_eq_zero_iff (ZMod p) p n]

private def rH : R p := (1 - rZ p) ^ (p - 2)
private def rHa : R p := (1 - rZi p) ^ (p - 2)

private lemma σA_rX : σA p (rX p) = rX p := by simp [σA_single, rX, flipA, mkN]
private lemma σA_rXi : σA p (rXi p) = rXi p := by simp [σA_single, rXi, flipA, mkN]
private lemma σA_rY : σA p (rY p) = rYi p := by simp [σA_single, rY, rYi, flipA, mkN]
private lemma σA_rYi : σA p (rYi p) = rY p := by simp [σA_single, rY, rYi, flipA, mkN]
private lemma σA_rZ : σA p (rZ p) = rZi p := by simp [σA_single, rZ, rZi, flipA, mkN]
private lemma σA_rZi : σA p (rZi p) = rZ p := by simp [σA_single, rZ, rZi, flipA, mkN]

private lemma σB_rX : σB p (rX p) = rXi p := by simp [σB_single, rX, rXi, flipB, mkN]
private lemma σB_rXi : σB p (rXi p) = rX p := by simp [σB_single, rX, rXi, flipB, mkN]
private lemma σB_rY : σB p (rY p) = rY p := by simp [σB_single, rY, flipB, mkN]
private lemma σB_rYi : σB p (rYi p) = rYi p := by simp [σB_single, rYi, flipB, mkN]
private lemma σB_rZ : σB p (rZ p) = rZi p := by simp [σB_single, rZ, rZi, flipB, mkN]
private lemma σB_rZi : σB p (rZi p) = rZ p := by simp [σB_single, rZ, rZi, flipB, mkN]

private lemma σC_rX : σC p (rX p) = rXi p := by simp [σC_single, rX, rXi, flipC, mkN]
private lemma σC_rXi : σC p (rXi p) = rX p := by simp [σC_single, rX, rXi, flipC, mkN]
private lemma σC_rY : σC p (rY p) = rYi p := by simp [σC_single, rY, rYi, flipC, mkN]
private lemma σC_rYi : σC p (rYi p) = rY p := by simp [σC_single, rY, rYi, flipC, mkN]
private lemma σC_rZ : σC p (rZ p) = rZ p := by simp [σC_single, rZ, flipC, mkN]
private lemma σC_rZi : σC p (rZi p) = rZi p := by simp [σC_single, rZi, flipC, mkN]

private lemma σA_rH : σA p (rH p) = rHa p := by
  simp [rH, rHa, map_pow, map_sub, map_one, σA_rZ]

private lemma σA_rHa : σA p (rHa p) = rH p := by
  simp [rH, rHa, map_pow, map_sub, map_one, σA_rZi]

private lemma σB_rH : σB p (rH p) = rHa p := by
  simp [rH, rHa, map_pow, map_sub, map_one, σB_rZ]

private lemma σB_rHa : σB p (rHa p) = rH p := by
  simp [rH, rHa, map_pow, map_sub, map_one, σB_rZi]

private lemma σC_rH : σC p (rH p) = rH p := by
  simp [rH, map_pow, map_sub, map_one, σC_rZ]

private lemma σC_rHa : σC p (rHa p) = rHa p := by
  simp [rHa, map_pow, map_sub, map_one, σC_rZi]

private lemma neg_one_pow_sub_two : (-1 : R p) ^ (p - 2) = -1 := by
  have : CharP (R p) p := charP_R p
  by_cases hp2 : p = 2
  · subst hp2
    have h2 : (2 : R 2) = 0 := CharP.cast_eq_zero (R 2) 2
    have hneg : (-1 : R 2) = 1 := by
      linear_combination -h2
    simp [hneg]
  · have hodd : Odd (p - 2) := by
      have hpodd : Odd p := hp.out.odd_of_ne_two hp2
      rcases hpodd with ⟨k, hk⟩
      have hk1 : 1 ≤ k := by have := hp.out.two_le; omega
      exact ⟨k - 1, by omega⟩
    exact hodd.neg_one_pow

private lemma frobenius_H_Ha_poly :
    (1 - rZ p) * (rZ p - 1) * rH p * rHa p = - (rZ p) ^ 2 * rH p - rHa p := by
  have : CharP (R p) p := charP_R p
  have hp2 : 2 ≤ p := hp.out.two_le
  have hzz : rZ p * rZi p = 1 := rZ_mul_rZi p
  have h1mzi : 1 - rZi p = - rZi p * (1 - rZ p) := by
    calc
      1 - rZi p = rZ p * rZi p - rZi p := by rw [hzz]
      _ = - rZi p * (1 - rZ p) := by ring
  have hHa_rel : rHa p = - (rZi p) ^ (p - 2) * rH p := by
    rw [rHa, h1mzi, mul_pow, neg_mul, neg_pow, neg_one_pow_sub_two]
    change (-1 : R p) * (rZi p) ^ (p - 2) * rH p = _
    ring
  have hfrob : (1 - rZ p) ^ p = 1 - (rZ p) ^ p := by
    simpa [one_pow] using sub_pow_char (1 : R p) (rZ p)
  have hpow2 : (1 - rZ p) ^ 2 * rH p = (1 - rZ p) ^ p := by
    rw [rH, ← pow_add, Nat.add_sub_of_le hp2]
  have hz_cancel : (rZ p) ^ p * (rZi p) ^ (p - 2) = (rZ p) ^ 2 := by
    have h1 : (rZ p) ^ p = (rZ p) ^ 2 * (rZ p) ^ (p - 2) := by
      rw [← pow_add, Nat.add_sub_of_le hp2]
    rw [h1, mul_assoc, ← mul_pow, hzz, one_pow, mul_one]
  calc
    (1 - rZ p) * (rZ p - 1) * rH p * rHa p
      = - ((1 - rZ p) ^ 2 * rH p) * rHa p := by ring
    _ = - (1 - (rZ p) ^ p) * rHa p := by rw [hpow2, hfrob]
    _ = (rZ p) ^ p * rHa p - rHa p := by ring
    _ = (rZ p) ^ p * (- (rZi p) ^ (p - 2) * rH p) - rHa p := by rw [hHa_rel]
    _ = - ((rZ p) ^ p * (rZi p) ^ (p - 2)) * rH p - rHa p := by ring
    _ = - (rZ p) ^ 2 * rH p - rHa p := by rw [hz_cancel]

private def uP : R p := (1 + rX p) * (1 + rY p) * (1 + rZ p) * rH p
private def uQ : R p := ((1 + rX p) * (rXi p + rYi p) + (1 + rYi p) * (1 + rZi p)) * rH p
private def uR : R p := ((1 + rYi p) * (rX p + rY p) + (1 + rX p) * (1 + rZ p)) * rH p
private def uS : R p := rZi p + (4 + rX p + rXi p + rY p + rYi p) * rH p

private def vP : R p := rXi p * σA p (uP p)
private def vQ : R p := - rXi p * uQ p
private def vR : R p := - rYi p * uR p
private def vS : R p := rZi p * σA p (uS p)

private def unitU : A p := quad p (uP p) (uQ p) (uR p) (uS p)
private def unitV : A p := quad p (vP p) (vQ p) (vR p) (vS p)

private lemma cancel_xyz {a b : R p}
    (h : (rX p * rY p * rZ p) ^ 4 * a = (rX p * rY p * rZ p) ^ 4 * b) : a = b := by
  have hinv : (rXi p * rYi p * rZi p) ^ 4 * (rX p * rY p * rZ p) ^ 4 = 1 := by
    rw [← mul_pow]
    have h1 : (rXi p * rYi p * rZi p) * (rX p * rY p * rZ p) =
        (rX p * rXi p) * (rY p * rYi p) * (rZ p * rZi p) := by ring
    rw [h1, rX_mul_rXi, rY_mul_rYi, rZ_mul_rZi]
    ring
  calc
    a = 1 * a := (one_mul a).symm
    _ = ((rXi p * rYi p * rZi p) ^ 4 * (rX p * rY p * rZ p) ^ 4) * a := by rw [hinv]
    _ = (rXi p * rYi p * rZi p) ^ 4 * ((rX p * rY p * rZ p) ^ 4 * a) := by ring
    _ = (rXi p * rYi p * rZi p) ^ 4 * ((rX p * rY p * rZ p) ^ 4 * b) := by rw [h]
    _ = ((rXi p * rYi p * rZi p) ^ 4 * (rX p * rY p * rZ p) ^ 4) * b := by ring
    _ = 1 * b := by rw [hinv]
    _ = b := one_mul b

private lemma clear_uP :
    rX p * rY p * rZ p * uP p =
      rX p * rY p * rZ p * ((1 + rX p) * (1 + rY p) * (1 + rZ p) * rH p) := rfl

private lemma clear_uQ :
    rX p * rY p * rZ p * uQ p =
      ((1 + rX p) * (rY p + rX p) * rZ p + rX p * (rY p + 1) * (rZ p + 1)) * rH p := by
  have hx := rX_mul_rXi p; have hy := rY_mul_rYi p; have hz := rZ_mul_rZi p
  simp only [uQ]
  linear_combination
    (1 + rX p) * rY p * rZ p * rH p * hx +
    ((1 + rX p) * rX p * rZ p + rX p * (rZ p + 1)) * rH p * hy +
    rX p * (1 + rYi p) * rY p * rH p * hz

private lemma clear_uR :
    rX p * rY p * rZ p * uR p =
      rX p * rZ p * ((rY p + 1) * (rX p + rY p) + (1 + rX p) * (1 + rZ p) * rY p) * rH p := by
  have hy := rY_mul_rYi p
  simp only [uR]
  linear_combination rX p * rZ p * (rX p + rY p) * rH p * hy

private lemma clear_uS :
    rX p * rY p * rZ p * uS p =
      rX p * rY p + (4 * rX p * rY p + rX p ^ 2 * rY p + rY p + rX p * rY p ^ 2 + rX p) * rZ p * rH p := by
  have hx := rX_mul_rXi p; have hy := rY_mul_rYi p; have hz := rZ_mul_rZi p
  simp only [uS]
  linear_combination rX p * rY p * hz + rY p * rZ p * rH p * hx + rX p * rZ p * rH p * hy

private lemma clear_vP :
    rX p * rY p * rZ p * vP p = (1 + rX p) * (rY p + 1) * (rZ p + 1) * rHa p := by
  have hx := rX_mul_rXi p; have hy := rY_mul_rYi p; have hz := rZ_mul_rZi p
  simp only [vP, uP, map_mul, map_add, map_one, σA_rX, σA_rY, σA_rZ, σA_rH]
  linear_combination
    (1 + rX p) * (1 + rYi p) * rY p * (1 + rZi p) * rZ p * rHa p * hx +
    (1 + rX p) * (1 + rZi p) * rZ p * rHa p * hy +
    (1 + rX p) * (rY p + 1) * rHa p * hz

private lemma clear_vQ :
    rX p ^ 2 * rY p * rZ p * vQ p =
      - ((1 + rX p) * (rY p + rX p) * rZ p + rX p * (rY p + 1) * (rZ p + 1)) * rH p := by
  have hx := rX_mul_rXi p
  have hq := clear_uQ p
  simp only [vQ]
  linear_combination - rX p * rY p * rZ p * uQ p * hx - hq

private lemma clear_vR :
    rX p * rY p ^ 2 * rZ p * vR p =
      - rX p * rZ p * ((rY p + 1) * (rX p + rY p) + (1 + rX p) * (1 + rZ p) * rY p) * rH p := by
  have hy := rY_mul_rYi p
  have hr := clear_uR p
  simp only [vR]
  linear_combination - rX p * rY p * rZ p * uR p * hy - hr

private lemma clear_vS :
    rX p * rY p * rZ p * vS p =
      rX p * rY p * rZ p +
        (4 * rX p * rY p + rX p ^ 2 * rY p + rY p + rX p * rY p ^ 2 + rX p) * rHa p := by
  have hx := rX_mul_rXi p; have hy := rY_mul_rYi p; have hz := rZ_mul_rZi p
  simp only [vS, uS, map_mul, map_add, map_ofNat, σA_rX, σA_rXi, σA_rY, σA_rYi, σA_rZi, σA_rH]
  linear_combination
    rX p * rY p * rZ p * hz +
    rX p * rY p * (4 + rX p + rXi p + rYi p + rY p) * rHa p * hz +
    rY p * rHa p * hx + rX p * rHa p * hy

private lemma clear_σA_uP :
    rX p * rY p * rZ p * σA p (uP p) = rX p * (1 + rX p) * (rY p + 1) * (rZ p + 1) * rHa p := by
  have hy := rY_mul_rYi p; have hz := rZ_mul_rZi p
  simp only [uP, map_mul, map_add, map_one, σA_rX, σA_rY, σA_rZ, σA_rH]
  linear_combination
    rX p * (1 + rX p) * (1 + rZi p) * rZ p * rHa p * hy +
    rX p * (1 + rX p) * (rY p + 1) * rHa p * hz

private lemma clear_σA_uQ :
    rX p * rY p * rZ p * σA p (uQ p) =
      rY p * rZ p * ((1 + rX p) * (1 + rX p * rY p) + rX p * (1 + rY p) * (1 + rZ p)) * rHa p := by
  have hx := rX_mul_rXi p
  simp only [uQ, map_mul, map_add, map_one, σA_rX, σA_rXi, σA_rYi, σA_rZi, σA_rH]
  linear_combination rY p * rZ p * (1 + rX p) * rHa p * hx

private lemma clear_σA_uR :
    rX p * rY p * rZ p * σA p (uR p) =
      rX p * ((1 + rY p) * (rX p * rY p + 1) * rZ p + (1 + rX p) * (rZ p + 1) * rY p) * rHa p := by
  have hy := rY_mul_rYi p; have hz := rZ_mul_rZi p
  simp only [uR, map_mul, map_add, map_one, σA_rX, σA_rY, σA_rYi, σA_rZ, σA_rH]
  linear_combination
    rX p * rZ p * (1 + rY p) * rHa p * hy +
    rX p * rY p * (1 + rX p) * rHa p * hz

private lemma clear_σA_uS :
    rX p * rY p * rZ p * σA p (uS p) =
      rX p * rY p * rZ p ^ 2 +
        (4 * rX p * rY p + rX p ^ 2 * rY p + rY p + rX p * rY p ^ 2 + rX p) * rZ p * rHa p := by
  have hx := rX_mul_rXi p; have hy := rY_mul_rYi p
  simp only [uS, map_mul, map_add, map_ofNat, σA_rX, σA_rXi, σA_rY, σA_rYi, σA_rZi, σA_rH]
  linear_combination rY p * rZ p * rHa p * hx + rX p * rZ p * rHa p * hy

private lemma clear_σB_uP :
    rX p * rY p * rZ p * σB p (uP p) = (rX p + 1) * (1 + rY p) * (rZ p + 1) * rY p * rHa p := by
  have hx := rX_mul_rXi p; have hz := rZ_mul_rZi p
  simp only [uP, map_mul, map_add, map_one, σB_rX, σB_rY, σB_rZ, σB_rH]
  linear_combination
    rY p * (1 + rY p) * (1 + rZi p) * rZ p * rHa p * hx +
    (rX p + 1) * rY p * (1 + rY p) * rHa p * hz

private lemma clear_σB_uQ :
    rX p * rY p * rZ p * σB p (uQ p) =
      rZ p * ((rX p + 1) * (rX p * rY p + 1) + rX p * (rY p + 1) * (1 + rZ p)) * rHa p := by
  have hx := rX_mul_rXi p; have hy := rY_mul_rYi p
  simp only [uQ, map_mul, map_add, map_one, σB_rX, σB_rXi, σB_rYi, σB_rZi, σB_rH]
  linear_combination
    rZ p * (rX p + rYi p) * rY p * rHa p * hx +
    rZ p * (rX p + 1) * rHa p * hy +
    rX p * rZ p * (1 + rZ p) * rHa p * hy

private lemma clear_σB_uR :
    rX p * rY p * rZ p * σB p (uR p) =
      ((rY p + 1) * (1 + rX p * rY p) * rZ p + (rX p + 1) * (rZ p + 1) * rY p) * rHa p := by
  have hx := rX_mul_rXi p; have hy := rY_mul_rYi p; have hz := rZ_mul_rZi p
  simp only [uR, map_mul, map_add, map_one, σB_rX, σB_rY, σB_rYi, σB_rZ, σB_rH]
  linear_combination
    (1 + rYi p) * rY p * rZ p * rHa p * hx +
    (1 + rX p * rY p) * rZ p * rHa p * hy +
    rY p * (1 + rZi p) * rZ p * rHa p * hx +
    rY p * (rX p + 1) * rHa p * hz

private lemma clear_σB_uS :
    rX p * rY p * rZ p * σB p (uS p) =
      rX p * rY p * rZ p ^ 2 +
        (4 * rX p * rY p + rX p ^ 2 * rY p + rY p + rX p * rY p ^ 2 + rX p) * rZ p * rHa p := by
  have hx := rX_mul_rXi p; have hy := rY_mul_rYi p
  simp only [uS, map_mul, map_add, map_ofNat, σB_rX, σB_rXi, σB_rY, σB_rYi, σB_rZi, σB_rH]
  linear_combination rY p * rZ p * rHa p * hx + rX p * rZ p * rHa p * hy

private lemma clear_σC_uP :
    rX p * rY p * rZ p * σC p (uP p) = (rX p + 1) * (rY p + 1) * (1 + rZ p) * rZ p * rH p := by
  have hx := rX_mul_rXi p; have hy := rY_mul_rYi p
  simp only [uP, map_mul, map_add, map_one, σC_rX, σC_rY, σC_rZ, σC_rH]
  linear_combination
    (1 + rYi p) * rY p * (1 + rZ p) * rZ p * rH p * hx +
    (rX p + 1) * (1 + rZ p) * rZ p * rH p * hy

private lemma clear_σC_uQ :
    rX p * rY p * rZ p * σC p (uQ p) =
      rY p * ((rX p + 1) * (rX p + rY p) * rZ p + rX p * (1 + rY p) * (rZ p + 1)) * rH p := by
  have hx := rX_mul_rXi p; have hz := rZ_mul_rZi p
  simp only [uQ, map_mul, map_add, map_one, σC_rX, σC_rXi, σC_rYi, σC_rZi, σC_rH]
  linear_combination
    rY p * (rX p + rY p) * rZ p * rH p * hx +
    rX p * rY p * (1 + rY p) * rH p * hz

private lemma clear_σC_uR :
    rX p * rY p * rZ p * σC p (uR p) =
      rZ p * ((1 + rY p) * (rY p + rX p) + (rX p + 1) * (1 + rZ p) * rY p) * rH p := by
  have hx := rX_mul_rXi p; have hy := rY_mul_rYi p
  simp only [uR, map_mul, map_add, map_one, σC_rX, σC_rY, σC_rYi, σC_rZ, σC_rH]
  linear_combination
    (1 + rY p) * rY p * rZ p * rH p * hx +
    (1 + rY p) * rX p * rZ p * rH p * hy +
    rY p * (1 + rZ p) * rZ p * rH p * hx

private lemma clear_σC_uS :
    rX p * rY p * rZ p * σC p (uS p) =
      rX p * rY p +
        (4 * rX p * rY p + rX p ^ 2 * rY p + rY p + rX p * rY p ^ 2 + rX p) * rZ p * rH p := by
  have hx := rX_mul_rXi p; have hy := rY_mul_rYi p; have hz := rZ_mul_rZi p
  simp only [uS, map_mul, map_add, map_ofNat, σC_rX, σC_rXi, σC_rY, σC_rYi, σC_rZi, σC_rH]
  linear_combination rX p * rY p * hz + rY p * rZ p * rH p * hx + rX p * rZ p * rH p * hy

private lemma clear_σA_vP :
    rX p ^ 2 * rY p * rZ p * σA p (vP p) =
      rX p * rY p * rZ p * ((1 + rX p) * (1 + rY p) * (1 + rZ p) * rH p) := by
  have hx := rX_mul_rXi p
  have h1 : σA p (vP p) = rXi p * uP p := by
    simp only [vP, uP, map_mul, map_add, map_one, σA_rX, σA_rXi, σA_rY, σA_rYi, σA_rZ, σA_rZi,
      σA_rH, σA_rHa]
  rw [h1, uP]
  linear_combination rX p * rY p * rZ p * ((1 + rX p) * (1 + rY p) * (1 + rZ p) * rH p) * hx

private lemma clear_σA_vQ :
    rX p ^ 2 * rY p * rZ p * σA p (vQ p) =
      - rY p * rZ p * ((1 + rX p) * (1 + rX p * rY p) + rX p * (1 + rY p) * (1 + rZ p)) * rHa p := by
  have hx := rX_mul_rXi p
  have hq := clear_σA_uQ p
  simp only [vQ, map_mul, map_neg, σA_rXi]
  linear_combination - rX p * rY p * rZ p * σA p (uQ p) * hx - hq

private lemma clear_σA_vR :
    rX p * rY p * rZ p * σA p (vR p) =
      - rX p * rY p * ((1 + rY p) * (rX p * rY p + 1) * rZ p + (1 + rX p) * (rZ p + 1) * rY p) * rHa p := by
  have hr := clear_σA_uR p
  simp only [vR, map_mul, map_neg, σA_rYi]
  linear_combination - rY p * hr

private lemma clear_σA_vS :
    rX p * rY p * rZ p * σA p (vS p) =
      rZ p * (rX p * rY p +
        (4 * rX p * rY p + rX p ^ 2 * rY p + rY p + rX p * rY p ^ 2 + rX p) * rZ p * rH p) := by
  have hs := clear_uS p
  have h1 : σA p (vS p) = rZ p * uS p := by
    simp only [vS, uS, map_mul, map_add, map_ofNat, σA_rX, σA_rXi, σA_rY, σA_rYi, σA_rZ, σA_rZi,
      σA_rH, σA_rHa]
  rw [h1]
  linear_combination rZ p * hs

private lemma clear_σB_vP :
    rX p * rY p * rZ p * σB p (vP p) =
      rX p * (rX p + 1) * (rY p + 1) * (1 + rZ p) * rZ p * rH p := by
  have hx := rX_mul_rXi p; have hy := rY_mul_rYi p
  simp only [vP, uP, map_mul, map_add, map_one, σA_rX, σA_rY, σA_rZ, σA_rH,
    σB_rX, σB_rXi, σB_rYi, σB_rZi, σB_rHa]
  linear_combination
    rX p * (1 + rYi p) * rY p * (1 + rZ p) * rZ p * rH p * hx +
    rX p * (rX p + 1) * (1 + rZ p) * rZ p * rH p * hy

private lemma clear_σB_vQ :
    rX p * rY p * rZ p * σB p (vQ p) =
      - rX p * rZ p * ((rX p + 1) * (rX p * rY p + 1) + rX p * (rY p + 1) * (1 + rZ p)) * rHa p := by
  have hq := clear_σB_uQ p
  simp only [vQ, map_mul, map_neg, σB_rXi]
  linear_combination - rX p * hq

private lemma clear_σB_vR :
    rX p * rY p ^ 2 * rZ p * σB p (vR p) =
      - ((rY p + 1) * (1 + rX p * rY p) * rZ p + (rX p + 1) * (rZ p + 1) * rY p) * rHa p := by
  have hy := rY_mul_rYi p
  have hr := clear_σB_uR p
  simp only [vR, map_mul, map_neg, σB_rYi]
  linear_combination - rX p * rY p * rZ p * σB p (uR p) * hy - hr

private lemma clear_σB_vS :
    rX p * rY p * rZ p * σB p (vS p) =
      rZ p * (rX p * rY p +
        (4 * rX p * rY p + rX p ^ 2 * rY p + rY p + rX p * rY p ^ 2 + rX p) * rZ p * rH p) := by
  have hx := rX_mul_rXi p; have hy := rY_mul_rYi p; have hz := rZ_mul_rZi p
  simp only [vS, uS, map_mul, map_add, map_ofNat, σA_rX, σA_rXi, σA_rY, σA_rYi, σA_rZi, σA_rH,
    σB_rX, σB_rXi, σB_rY, σB_rYi, σB_rZ, σB_rZi, σB_rHa]
  linear_combination
    rX p * rY p * rZ p * hz + rY p * rZ p ^ 2 * rH p * hx + rX p * rZ p ^ 2 * rH p * hy

private lemma clear_σC_vP :
    rX p * rY p * rZ p * σC p (vP p) =
      rX p * (rX p + 1) * (1 + rY p) * (rZ p + 1) * rY p * rHa p := by
  have hx := rX_mul_rXi p; have hz := rZ_mul_rZi p
  simp only [vP, uP, map_mul, map_add, map_one, σA_rX, σA_rY, σA_rZ, σA_rH,
    σC_rX, σC_rXi, σC_rYi, σC_rZi, σC_rHa]
  linear_combination
    rX p * rY p * (1 + rY p) * (1 + rZi p) * rZ p * rHa p * hx +
    rX p * (rX p + 1) * rY p * (1 + rY p) * rHa p * hz

private lemma clear_σC_vQ :
    rX p * rY p * rZ p * σC p (vQ p) =
      - rX p * rY p * ((rX p + 1) * (rX p + rY p) * rZ p + rX p * (1 + rY p) * (rZ p + 1)) * rH p := by
  have hq := clear_σC_uQ p
  simp only [vQ, map_mul, map_neg, σC_rXi]
  linear_combination - rX p * hq

private lemma clear_σC_vR :
    rX p * rY p * rZ p * σC p (vR p) =
      - rY p * rZ p * ((1 + rY p) * (rY p + rX p) + (rX p + 1) * (1 + rZ p) * rY p) * rH p := by
  have hr := clear_σC_uR p
  simp only [vR, map_mul, map_neg, σC_rYi]
  linear_combination - rY p * hr

private lemma clear_σC_vS :
    rX p * rY p * rZ p * σC p (vS p) =
      rX p * rY p * rZ p +
        (4 * rX p * rY p + rX p ^ 2 * rY p + rY p + rX p * rY p ^ 2 + rX p) * rHa p := by
  have hx := rX_mul_rXi p; have hy := rY_mul_rYi p; have hz := rZ_mul_rZi p
  simp only [vS, uS, map_mul, map_add, map_ofNat, σA_rX, σA_rXi, σA_rY, σA_rYi, σA_rZi, σA_rH,
    σC_rX, σC_rXi, σC_rY, σC_rYi, σC_rZ, σC_rZi, σC_rHa]
  linear_combination
    rX p * rY p * rZ p * hz +
    rX p * rY p * (4 + rXi p + rX p + rY p + rYi p) * rHa p * hz +
    rY p * rHa p * hx + rX p * rHa p * hy

private lemma unitU_mul_unitV : unitU p * unitV p = 1 := by
  rw [unitU, unitV, quad_mul, ← quad_one p]
  have hx := rX_mul_rXi p; have hy := rY_mul_rYi p; have hz := rZ_mul_rZi p
  have hfh := frobenius_H_Ha_poly p
  have huP := clear_uP p; have huQ := clear_uQ p; have huR := clear_uR p; have huS := clear_uS p
  have hvP := clear_vP p; have hvQ := clear_vQ p; have hvR := clear_vR p; have hvS := clear_vS p
  have hAvP := clear_σA_vP p; have hAvQ := clear_σA_vQ p
  have hAvR := clear_σA_vR p; have hAvS := clear_σA_vS p
  have hBvP := clear_σB_vP p; have hBvQ := clear_σB_vQ p
  have hBvR := clear_σB_vR p; have hBvS := clear_σB_vS p
  have hCvP := clear_σC_vP p; have hCvQ := clear_σC_vQ p
  have hCvR := clear_σC_vR p; have hCvS := clear_σC_vS p
  congr 1
  · apply cancel_xyz p
    linear_combination
      (rX p ^ 2 * rY p ^ 2 * rZ p ^ 2) * (rX p * rY p * rZ p * uP p) * hvP +
      (rX p ^ 2 * rY p ^ 2 * rZ p ^ 2) * ((1 + rX p) * (rY p + 1) * (rZ p + 1) * rHa p) * huP +
      (rX p ^ 2 * rY p ^ 2 * rZ p ^ 2) * (rX p * rY p * rZ p * uQ p) * hAvQ +
      (rX p ^ 2 * rY p ^ 2 * rZ p ^ 2) *
        (- rY p * rZ p * ((1 + rX p) * (1 + rX p * rY p) + rX p * (1 + rY p) * (1 + rZ p)) * rHa p) * huQ +
      (rX p ^ 2 * rY p ^ 2 * rZ p ^ 2) * (rX p * rY p * rZ p * uR p) * hBvR +
      (rX p ^ 2 * rY p ^ 2 * rZ p ^ 2) *
        (- ((rY p + 1) * (1 + rX p * rY p) * rZ p + (rX p + 1) * (rZ p + 1) * rY p) * rHa p) * huR +
      (rX p ^ 2 * rY p ^ 2 * rZ p ^ 3) * (rX p * rY p * rZ p * uS p) * hCvS +
      (rX p ^ 2 * rY p ^ 2 * rZ p ^ 3) *
        (rX p * rY p * rZ p + (4 * rX p * rY p + rX p ^ 2 * rY p + rY p + rX p * rY p ^ 2 + rX p) * rHa p) * huS +
      (rX p ^ 3 * rY p ^ 3 * rZ p ^ 3 * (4 * rX p * rY p + rX p ^ 2 * rY p + rY p + rX p * rY p ^ 2 + rX p)) * hfh
  · apply cancel_xyz p
    linear_combination
      (rX p * rY p ^ 2 * rZ p ^ 2) * (rX p * rY p * rZ p * uP p) * hvQ +
      (rX p * rY p ^ 2 * rZ p ^ 2) *
        (- ((1 + rX p) * (rY p + rX p) * rZ p + rX p * (rY p + 1) * (rZ p + 1)) * rH p) * huP +
      (rX p * rY p ^ 2 * rZ p ^ 2) * (rX p * rY p * rZ p * uQ p) * hAvP +
      (rX p * rY p ^ 2 * rZ p ^ 2) *
        (rX p * rY p * rZ p * ((1 + rX p) * (1 + rY p) * (1 + rZ p) * rH p)) * huQ +
      (rX p ^ 3 * rY p ^ 4 * rZ p ^ 4 * uR p * σB p (vS p) * rZi p) * hx +
      (rX p ^ 3 * rY p ^ 4 * rZ p ^ 3 * uR p * σB p (vS p)) * hz +
      (rX p * rY p ^ 2 * rZ p) * (rX p * rY p * rZ p * uR p) * hBvS +
      (rX p * rY p ^ 2 * rZ p) *
        (rZ p * (rX p * rY p + (4 * rX p * rY p + rX p ^ 2 * rY p + rY p + rX p * rY p ^ 2 + rX p) * rZ p * rH p)) * huR +
      (rX p ^ 4 * rY p ^ 3 * rZ p ^ 4 * uS p * σC p (vR p)) * hy +
      (rX p ^ 2 * rY p * rZ p ^ 2) * (rX p * rY p * rZ p * uS p) * hCvR +
      (rX p ^ 2 * rY p * rZ p ^ 2) *
        (- rY p * rZ p * ((1 + rY p) * (rY p + rX p) + (rX p + 1) * (1 + rZ p) * rY p) * rH p) * huS
  · apply cancel_xyz p
    linear_combination
      (rX p ^ 2 * rY p * rZ p ^ 2) * (rX p * rY p * rZ p * uP p) * hvR +
      (rX p ^ 2 * rY p * rZ p ^ 2) *
        (- rX p * rZ p * ((rY p + 1) * (rX p + rY p) + (1 + rX p) * (1 + rZ p) * rY p) * rH p) * huP +
      (rX p ^ 3 * rY p ^ 2 * rZ p ^ 2) * (rX p * rY p * rZ p * uQ p) * hAvS +
      (rX p ^ 3 * rY p ^ 2 * rZ p ^ 2) *
        (rZ p * (rX p * rY p + (4 * rX p * rY p + rX p ^ 2 * rY p + rY p + rX p * rY p ^ 2 + rX p) * rZ p * rH p)) * huQ +
      (rX p ^ 2 * rY p ^ 2 * rZ p ^ 2) * (rX p * rY p * rZ p * uR p) * hBvP +
      (rX p ^ 2 * rY p ^ 2 * rZ p ^ 2) *
        (rX p * (rX p + 1) * (rY p + 1) * (1 + rZ p) * rZ p * rH p) * huR +
      (rX p ^ 4 * rY p ^ 3 * rZ p ^ 5 * uS p * σC p (vQ p)) * hy +
      (rX p ^ 2 * rY p * rZ p ^ 3) * (rX p * rY p * rZ p * uS p) * hCvQ +
      (rX p ^ 2 * rY p * rZ p ^ 3) *
        (- rX p * rY p * ((rX p + 1) * (rX p + rY p) * rZ p + rX p * (1 + rY p) * (rZ p + 1)) * rH p) * huS
  · apply cancel_xyz p
    linear_combination
      (rX p ^ 2 * rY p ^ 2 * rZ p ^ 2) * (rX p * rY p * rZ p * uP p) * hvS +
      (rX p ^ 2 * rY p ^ 2 * rZ p ^ 2) *
        (rX p * rY p * rZ p + (4 * rX p * rY p + rX p ^ 2 * rY p + rY p + rX p * rY p ^ 2 + rX p) * rHa p) * huP +
      (rX p ^ 2 * rY p ^ 2 * rZ p ^ 2) * (rX p * rY p * rZ p * uQ p) * hAvR +
      (rX p ^ 2 * rY p ^ 2 * rZ p ^ 2) *
        (- rX p * rY p * ((1 + rY p) * (rX p * rY p + 1) * rZ p + (1 + rX p) * (rZ p + 1) * rY p) * rHa p) * huQ +
      (rX p ^ 3 * rY p ^ 5 * rZ p ^ 4 * uR p * σB p (vQ p) * rZi p) * hx +
      (rX p ^ 3 * rY p ^ 5 * rZ p ^ 3 * uR p * σB p (vQ p)) * hz +
      (rX p * rY p ^ 3 * rZ p) * (rX p * rY p * rZ p * uR p) * hBvQ +
      (rX p * rY p ^ 3 * rZ p) *
        (- rX p * rZ p * ((rX p + 1) * (rX p * rY p + 1) + rX p * (rY p + 1) * (1 + rZ p)) * rHa p) * huR +
      (rX p ^ 2 * rY p ^ 2 * rZ p ^ 2) * (rX p * rY p * rZ p * uS p) * hCvP +
      (rX p ^ 2 * rY p ^ 2 * rZ p ^ 2) *
        (rX p * (rX p + 1) * (1 + rY p) * (rZ p + 1) * rY p * rHa p) * huS +
      (rX p ^ 4 * rY p ^ 4 * rZ p ^ 2 * (1 + rX p) * (1 + rY p) * (rZ p + 1)) * hfh

private lemma unitV_mul_unitU : unitV p * unitU p = 1 := by
  rw [unitV, unitU, quad_mul, ← quad_one p]
  have hx := rX_mul_rXi p; have hy := rY_mul_rYi p; have hz := rZ_mul_rZi p
  have hfh := frobenius_H_Ha_poly p
  have huP := clear_uP p; have huQ := clear_uQ p; have huR := clear_uR p; have huS := clear_uS p
  have hvP := clear_vP p; have hvQ := clear_vQ p; have hvR := clear_vR p; have hvS := clear_vS p
  have hAuP := clear_σA_uP p; have hAuQ := clear_σA_uQ p
  have hAuR := clear_σA_uR p; have hAuS := clear_σA_uS p
  have hBuP := clear_σB_uP p; have hBuQ := clear_σB_uQ p
  have hBuR := clear_σB_uR p; have hBuS := clear_σB_uS p
  have hCuP := clear_σC_uP p; have hCuQ := clear_σC_uQ p
  have hCuR := clear_σC_uR p; have hCuS := clear_σC_uS p
  congr 1
  · apply cancel_xyz p
    linear_combination
      (rX p ^ 2 * rY p ^ 2 * rZ p ^ 2) * (rX p * rY p * rZ p * vP p) * huP +
      (rX p ^ 2 * rY p ^ 2 * rZ p ^ 2) *
        (rX p * rY p * rZ p * ((1 + rX p) * (1 + rY p) * (1 + rZ p) * rH p)) * hvP +
      (rX p ^ 2 * rY p ^ 2 * rZ p ^ 2) * (rX p ^ 2 * rY p * rZ p * vQ p) * hAuQ +
      (rX p ^ 2 * rY p ^ 2 * rZ p ^ 2) *
        (rY p * rZ p * ((1 + rX p) * (1 + rX p * rY p) + rX p * (1 + rY p) * (1 + rZ p)) * rHa p) * hvQ +
      (rX p ^ 2 * rY p ^ 2 * rZ p ^ 2) * (rX p * rY p ^ 2 * rZ p * vR p) * hBuR +
      (rX p ^ 2 * rY p ^ 2 * rZ p ^ 2) *
        (((rY p + 1) * (1 + rX p * rY p) * rZ p + (rX p + 1) * (rZ p + 1) * rY p) * rHa p) * hvR +
      (rX p ^ 2 * rY p ^ 2 * rZ p ^ 3) * (rX p * rY p * rZ p * vS p) * hCuS +
      (rX p ^ 2 * rY p ^ 2 * rZ p ^ 3) *
        (rX p * rY p + (4 * rX p * rY p + rX p ^ 2 * rY p + rY p + rX p * rY p ^ 2 + rX p) * rZ p * rH p) * hvS +
      (rX p ^ 3 * rY p ^ 3 * rZ p ^ 3 * (4 * rX p * rY p + rX p ^ 2 * rY p + rY p + rX p * rY p ^ 2 + rX p)) * hfh
  · apply cancel_xyz p
    linear_combination
      (rX p ^ 2 * rY p ^ 2 * rZ p ^ 2) * (rX p * rY p * rZ p * vP p) * huQ +
      (rX p ^ 2 * rY p ^ 2 * rZ p ^ 2) *
        (((1 + rX p) * (rY p + rX p) * rZ p + rX p * (rY p + 1) * (rZ p + 1)) * rH p) * hvP +
      (rX p * rY p ^ 2 * rZ p ^ 2) * (rX p ^ 2 * rY p * rZ p * vQ p) * hAuP +
      (rX p * rY p ^ 2 * rZ p ^ 2) *
        (rX p * (1 + rX p) * (rY p + 1) * (rZ p + 1) * rHa p) * hvQ +
      (rX p ^ 3 * rY p ^ 4 * rZ p ^ 4 * vR p * σB p (uS p) * rZi p) * hx +
      (rX p ^ 3 * rY p ^ 4 * rZ p ^ 3 * vR p * σB p (uS p)) * hz +
      (rX p * rY p * rZ p) * (rX p * rY p ^ 2 * rZ p * vR p) * hBuS +
      (rX p * rY p * rZ p) *
        (rX p * rY p * rZ p ^ 2 + (4 * rX p * rY p + rX p ^ 2 * rY p + rY p + rX p * rY p ^ 2 + rX p) * rZ p * rHa p) * hvR +
      (rX p ^ 4 * rY p ^ 3 * rZ p ^ 4 * vS p * σC p (uR p)) * hy +
      (rX p ^ 2 * rY p * rZ p ^ 2) * (rX p * rY p * rZ p * vS p) * hCuR +
      (rX p ^ 2 * rY p * rZ p ^ 2) *
        (rZ p * ((1 + rY p) * (rY p + rX p) + (rX p + 1) * (1 + rZ p) * rY p) * rH p) * hvS
  · apply cancel_xyz p
    linear_combination
      (rX p ^ 2 * rY p ^ 2 * rZ p ^ 2) * (rX p * rY p * rZ p * vP p) * huR +
      (rX p ^ 2 * rY p ^ 2 * rZ p ^ 2) *
        (rX p * rZ p * ((rY p + 1) * (rX p + rY p) + (1 + rX p) * (1 + rZ p) * rY p) * rH p) * hvP +
      (rX p ^ 2 * rY p ^ 2 * rZ p ^ 2) * (rX p ^ 2 * rY p * rZ p * vQ p) * hAuS +
      (rX p ^ 2 * rY p ^ 2 * rZ p ^ 2) *
        (rX p * rY p * rZ p ^ 2 + (4 * rX p * rY p + rX p ^ 2 * rY p + rY p + rX p * rY p ^ 2 + rX p) * rZ p * rHa p) * hvQ +
      (rX p ^ 2 * rY p * rZ p ^ 2) * (rX p * rY p ^ 2 * rZ p * vR p) * hBuP +
      (rX p ^ 2 * rY p * rZ p ^ 2) *
        ((rX p + 1) * (1 + rY p) * (rZ p + 1) * rY p * rHa p) * hvR +
      (rX p ^ 4 * rY p ^ 3 * rZ p ^ 5 * vS p * σC p (uQ p)) * hy +
      (rX p ^ 2 * rY p * rZ p ^ 3) * (rX p * rY p * rZ p * vS p) * hCuQ +
      (rX p ^ 2 * rY p * rZ p ^ 3) *
        (rY p * ((rX p + 1) * (rX p + rY p) * rZ p + rX p * (1 + rY p) * (rZ p + 1)) * rH p) * hvS
  · apply cancel_xyz p
    linear_combination
      (rX p ^ 2 * rY p ^ 2 * rZ p ^ 2) * (rX p * rY p * rZ p * vP p) * huS +
      (rX p ^ 2 * rY p ^ 2 * rZ p ^ 2) *
        (rX p * rY p + (4 * rX p * rY p + rX p ^ 2 * rY p + rY p + rX p * rY p ^ 2 + rX p) * rZ p * rH p) * hvP +
      (rX p * rY p ^ 2 * rZ p ^ 2) * (rX p ^ 2 * rY p * rZ p * vQ p) * hAuR +
      (rX p * rY p ^ 2 * rZ p ^ 2) *
        (rX p * ((1 + rY p) * (rX p * rY p + 1) * rZ p + (1 + rX p) * (rZ p + 1) * rY p) * rHa p) * hvQ +
      (rX p ^ 3 * rY p ^ 5 * rZ p ^ 4 * vR p * σB p (uQ p) * rZi p) * hx +
      (rX p ^ 3 * rY p ^ 5 * rZ p ^ 3 * vR p * σB p (uQ p)) * hz +
      (rX p * rY p ^ 2 * rZ p) * (rX p * rY p ^ 2 * rZ p * vR p) * hBuQ +
      (rX p * rY p ^ 2 * rZ p) *
        (rZ p * ((rX p + 1) * (rX p * rY p + 1) + rX p * (rY p + 1) * (1 + rZ p)) * rHa p) * hvR +
      (rX p ^ 2 * rY p ^ 2 * rZ p ^ 2) * (rX p * rY p * rZ p * vS p) * hCuP +
      (rX p ^ 2 * rY p ^ 2 * rZ p ^ 2) *
        ((rX p + 1) * (rY p + 1) * (1 + rZ p) * rZ p * rH p) * hvS +
      (rX p ^ 3 * rY p ^ 3 * rZ p ^ 2 * (rX p + 1) * (rY p + 1) * (rZ p + 1)) * hfh

/- ### Non-triviality via 4×4 integer matrix representation -/

private def mA_mat : Matrix (Fin 4) (Fin 4) ℤ :=
  !![1, 0, 0, 1; 0, -1, 0, 0; 0, 0, -1, 0; 0, 0, 0, 1]

private def mAi_mat : Matrix (Fin 4) (Fin 4) ℤ :=
  !![1, 0, 0, -1; 0, -1, 0, 0; 0, 0, -1, 0; 0, 0, 0, 1]

private def mB_mat : Matrix (Fin 4) (Fin 4) ℤ :=
  !![-1, 0, 0, 0; 0, 1, 0, 1; 0, 0, -1, 1; 0, 0, 0, 1]

private def mBi_mat : Matrix (Fin 4) (Fin 4) ℤ :=
  !![-1, 0, 0, 0; 0, 1, 0, -1; 0, 0, -1, 1; 0, 0, 0, 1]

private def mA : (Matrix (Fin 4) (Fin 4) ℤ)ˣ :=
  ⟨mA_mat, mAi_mat, by decide, by decide⟩

private def mB : (Matrix (Fin 4) (Fin 4) ℤ)ˣ :=
  ⟨mB_mat, mBi_mat, by decide, by decide⟩

private def φ : P →* (Matrix (Fin 4) (Fin 4) ℤ)ˣ :=
  PresentedGroup.toGroup (f := fun i : Fin 2 => if i = 0 then mA else mB) (by
    intro r hr
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hr
    rcases hr with rfl | rfl
    · simp only [map_mul, map_inv, FreeGroup.lift_apply_of]
      apply Units.ext
      decide
    · simp only [map_mul, map_inv, FreeGroup.lift_apply_of]
      apply Units.ext
      decide)

private lemma φ_gA : φ gA = mA := by
  simp [φ, gA, PresentedGroup.toGroup.of]

private lemma φ_gB : φ gB = mB := by
  simp [φ, gB, PresentedGroup.toGroup.of]

private def transMat (i j k : ℤ) : Matrix (Fin 4) (Fin 4) ℤ :=
  !![1, 0, 0, 2 * i; 0, 1, 0, 2 * j; 0, 0, 1, -2 * k; 0, 0, 0, 1]

private lemma transMat_mul (i₁ j₁ k₁ i₂ j₂ k₂ : ℤ) :
    transMat i₁ j₁ k₁ * transMat i₂ j₂ k₂ = transMat (i₁ + i₂) (j₁ + j₂) (k₁ + k₂) := by
  ext r c
  fin_cases r <;> fin_cases c <;>
    simp [transMat, Matrix.mul_apply, Fin.sum_univ_four] <;> ring

private lemma transMat_zero : transMat 0 0 0 = 1 := by decide

private def transUnit (i j k : ℤ) : (Matrix (Fin 4) (Fin 4) ℤ)ˣ :=
  ⟨transMat i j k, transMat (-i) (-j) (-k),
    by rw [transMat_mul]; simp [transMat_zero],
    by rw [transMat_mul]; simp [transMat_zero]⟩

private def transHom : N →* (Matrix (Fin 4) (Fin 4) ℤ)ˣ where
  toFun n := let v := Multiplicative.toAdd n; transUnit v.1 v.2.1 v.2.2
  map_one' := Units.ext transMat_zero
  map_mul' n₁ n₂ := by
    rcases n₁ with ⟨i₁, j₁, k₁⟩; rcases n₂ with ⟨i₂, j₂, k₂⟩
    exact Units.ext (transMat_mul i₁ j₁ k₁ i₂ j₂ k₂).symm

private lemma φ_gX : φ gX = transUnit 1 0 0 := by
  rw [gX, map_mul, φ_gA]
  apply Units.ext
  decide

private lemma φ_gY : φ gY = transUnit 0 1 0 := by
  rw [gY, map_mul, φ_gB]
  apply Units.ext
  decide

private lemma φ_gZ : φ gZ = transUnit 0 0 1 := by
  rw [gZ, gAB, map_mul, map_mul, φ_gA, φ_gB]
  apply Units.ext
  decide

private lemma φ_ι (n : N) : φ (ι n) = transHom n := by
  rcases n with ⟨i, j, k⟩
  have hsplit : mkN i j k = mkN 1 0 0 ^ i * mkN 0 1 0 ^ j * mkN 0 0 1 ^ k := by
    change Multiplicative.ofAdd (i, j, k) =
      Multiplicative.ofAdd (i • (1, 0, 0) + j • (0, 1, 0) + k • (0, 0, 1))
    simp
  have h1 : φ (ι (mkN 1 0 0)) = transHom (mkN 1 0 0) := by
    change φ (gX ^ (1 : ℤ) * gY ^ (0 : ℤ) * gZ ^ (0 : ℤ)) = transUnit 1 0 0
    simp [φ_gX]
  have h2 : φ (ι (mkN 0 1 0)) = transHom (mkN 0 1 0) := by
    change φ (gX ^ (0 : ℤ) * gY ^ (1 : ℤ) * gZ ^ (0 : ℤ)) = transUnit 0 1 0
    simp [φ_gY]
  have h3 : φ (ι (mkN 0 0 1)) = transHom (mkN 0 0 1) := by
    change φ (gX ^ (0 : ℤ) * gY ^ (0 : ℤ) * gZ ^ (1 : ℤ)) = transUnit 0 0 1
    simp [φ_gZ]
  change φ (ι (mkN i j k)) = transHom (mkN i j k)
  rw [hsplit]
  simp only [map_mul, map_zpow, h1, h2, h3]

private lemma φ_ι_injective : Function.Injective (fun n : N => φ (ι n)) := by
  intro n₁ n₂ h
  dsimp only at h
  rw [φ_ι, φ_ι] at h
  rcases n₁ with ⟨i₁, j₁, k₁⟩; rcases n₂ with ⟨i₂, j₂, k₂⟩
  have hm : transMat i₁ j₁ k₁ = transMat i₂ j₂ k₂ := congr_arg Units.val h
  have h0 : (transMat i₁ j₁ k₁) 0 3 = (transMat i₂ j₂ k₂) 0 3 := by rw [hm]
  have h1 : (transMat i₁ j₁ k₁) 1 3 = (transMat i₂ j₂ k₂) 1 3 := by rw [hm]
  have h2 : (transMat i₁ j₁ k₁) 2 3 = (transMat i₂ j₂ k₂) 2 3 := by rw [hm]
  change 2 * i₁ = 2 * i₂ at h0
  change 2 * j₁ = 2 * j₂ at h1
  change -2 * k₁ = -2 * k₂ at h2
  have hi : i₁ = i₂ := by omega
  have hj : j₁ = j₂ := by omega
  have hk : k₁ = k₂ := by omega
  subst hi; subst hj; subst hk
  rfl

private lemma diag_φ_ι (n : N) :
    ((φ (ι n) : Matrix (Fin 4) (Fin 4) ℤ) 0 0, (φ (ι n) : Matrix (Fin 4) (Fin 4) ℤ) 1 1) = (1, 1) := by
  rw [φ_ι]
  rcases n with ⟨i, j, k⟩
  change ((transMat i j k) 0 0, (transMat i j k) 1 1) = (1, 1)
  simp [transMat]

private lemma diag_φ_ι_gA (n : N) :
    ((φ (ι n * gA) : Matrix (Fin 4) (Fin 4) ℤ) 0 0,
      (φ (ι n * gA) : Matrix (Fin 4) (Fin 4) ℤ) 1 1) = (1, -1) := by
  rw [map_mul, φ_ι, φ_gA]
  rcases n with ⟨i, j, k⟩
  change ((transMat i j k * mA_mat) 0 0, (transMat i j k * mA_mat) 1 1) = (1, -1)
  simp [transMat, mA_mat, Matrix.mul_apply, Fin.sum_univ_four]

private lemma diag_φ_ι_gB (n : N) :
    ((φ (ι n * gB) : Matrix (Fin 4) (Fin 4) ℤ) 0 0,
      (φ (ι n * gB) : Matrix (Fin 4) (Fin 4) ℤ) 1 1) = (-1, 1) := by
  rw [map_mul, φ_ι, φ_gB]
  rcases n with ⟨i, j, k⟩
  change ((transMat i j k * mB_mat) 0 0, (transMat i j k * mB_mat) 1 1) = (-1, 1)
  simp [transMat, mB_mat, Matrix.mul_apply, Fin.sum_univ_four]

private lemma diag_φ_ι_gAB (n : N) :
    ((φ (ι n * gAB) : Matrix (Fin 4) (Fin 4) ℤ) 0 0,
      (φ (ι n * gAB) : Matrix (Fin 4) (Fin 4) ℤ) 1 1) = (-1, -1) := by
  rw [map_mul, gAB, map_mul, φ_ι, φ_gA, φ_gB]
  rcases n with ⟨i, j, k⟩
  change ((transMat i j k * (mA_mat * mB_mat)) 0 0,
    (transMat i j k * (mA_mat * mB_mat)) 1 1) = (-1, -1)
  simp [transMat, mA_mat, mB_mat, Matrix.mul_apply, Fin.sum_univ_four]

private lemma mkN_inj {a₁ b₁ c₁ a₂ b₂ c₂ : ℤ} :
    mkN a₁ b₁ c₁ = mkN a₂ b₂ c₂ ↔ a₁ = a₂ ∧ b₁ = b₂ ∧ c₁ = c₂ := by
  simp [mkN]

private lemma one_sub_rZ_pow_support (m : ℕ) :
    (∀ i j k : ℤ, (i ≠ 0 ∨ j ≠ 0 ∨ k < 0) → ((1 - rZ p) ^ m).coeff (mkN i j k) = 0) ∧
    ((1 - rZ p) ^ m).coeff (mkN 0 0 0) = 1 := by
  induction m with
  | zero =>
    constructor
    · intro i j k hne
      rw [pow_zero, MonoidAlgebra.one_def, ← mkN_one, MonoidAlgebra.coeff_single,
        Finsupp.single_apply, if_neg]
      rw [mkN_inj]
      omega
    · rw [pow_zero, MonoidAlgebra.one_def, ← mkN_one, MonoidAlgebra.coeff_single,
        Finsupp.single_apply, if_pos rfl]
  | succ m ih =>
    have hmul_z : ∀ (f : R p) (i j k : ℤ), (f * rZ p).coeff (mkN i j k) = f.coeff (mkN i j (k - 1)) := by
      intro f i j k
      refine MonoidAlgebra.induction_linear f ?_ ?_ ?_
      · simp
      · intro f₁ f₂ h₁ h₂
        simp only [add_mul, MonoidAlgebra.coeff_add, Finsupp.add_apply, h₁, h₂]
      · intro n c
        rcases n with ⟨a, b, d⟩
        change (MonoidAlgebra.single (mkN a b d) c * rZ p).coeff (mkN i j k) =
          (MonoidAlgebra.single (mkN a b d) c).coeff (mkN i j (k - 1))
        simp only [rZ, MonoidAlgebra.single_mul_single, mul_one, mkN_mul,
          MonoidAlgebra.coeff_single, Finsupp.single_apply, add_zero]
        have hiff : mkN a b (d + 1) = mkN i j k ↔ mkN a b d = mkN i j (k - 1) := by
          simp only [mkN_inj]; omega
        simp only [hiff]
    have hstep : ∀ i j k : ℤ,
        ((1 - rZ p) ^ (m + 1)).coeff (mkN i j k) =
          ((1 - rZ p) ^ m).coeff (mkN i j k) - ((1 - rZ p) ^ m).coeff (mkN i j (k - 1)) := by
      intro i j k
      rw [pow_succ, mul_sub, mul_one, MonoidAlgebra.coeff_sub, Finsupp.sub_apply, hmul_z]
    constructor
    · intro i j k hne
      rw [hstep, ih.1 i j k hne, ih.1 i j (k - 1) (by omega), sub_zero]
    · rw [hstep, ih.2, ih.1 0 0 (0 - 1) (by omega), sub_zero]

private lemma uS_eval_shift (a b d i j k : ℤ) (f : R p) :
    (MonoidAlgebra.single (mkN a b d) (1 : ZMod p) * f).coeff (mkN i j k) =
      f.coeff (mkN (i - a) (j - b) (k - d)) := by
  refine MonoidAlgebra.induction_linear f ?_ ?_ ?_
  · simp
  · intro f₁ f₂ h₁ h₂
    simp only [mul_add, MonoidAlgebra.coeff_add, Finsupp.add_apply, h₁, h₂]
  · intro n c
    rcases n with ⟨u, v, w⟩
    change (MonoidAlgebra.single (mkN a b d) 1 * MonoidAlgebra.single (mkN u v w) c).coeff (mkN i j k) =
      (MonoidAlgebra.single (mkN u v w) c).coeff (mkN (i - a) (j - b) (k - d))
    simp only [MonoidAlgebra.single_mul_single, one_mul, mkN_mul,
      MonoidAlgebra.coeff_single, Finsupp.single_apply]
    have hiff : mkN (a + u) (b + v) (d + w) = mkN i j k ↔
        mkN u v w = mkN (i - a) (j - b) (k - d) := by
      simp only [mkN_inj]; omega
    simp only [hiff]

private lemma uS_coeff_X : (uS p).coeff (mkN 1 0 0) = 1 := by
  have hH := one_sub_rZ_pow_support p (p - 2)
  change (rZi p + (4 + rX p + rXi p + rY p + rYi p) * rH p).coeff (mkN 1 0 0) = 1
  have hzi : (rZi p).coeff (mkN 1 0 0) = 0 := by
    simp only [rZi, MonoidAlgebra.coeff_single, Finsupp.single_apply]
    rw [if_neg]
    intro h
    have h' := congr_arg Multiplicative.toAdd h
    simp [mkN] at h'
  have hexp : (4 + rX p + rXi p + rY p + rYi p) * rH p =
      (4 : ZMod p) • rH p + rX p * rH p + rXi p * rH p + rY p * rH p + rYi p * rH p := by
    have h4 : (4 : R p) * rH p = (4 : ZMod p) • rH p := by
      rw [Algebra.smul_def, map_ofNat]
    linear_combination h4
  rw [MonoidAlgebra.coeff_add, Finsupp.add_apply, hzi, zero_add, hexp]
  simp only [MonoidAlgebra.coeff_add, Finsupp.add_apply, MonoidAlgebra.coeff_smul_apply,
    smul_eq_mul, rX, rXi, rY, rYi, uS_eval_shift]
  norm_num
  rw [rH, hH.1 1 0 0 (by omega), hH.2, hH.1 2 0 0 (by omega),
    hH.1 1 (-1) 0 (by omega), hH.1 1 1 0 (by omega)]
  ring

private lemma uS_coeff_Y : (uS p).coeff (mkN 0 1 0) = 1 := by
  have hH := one_sub_rZ_pow_support p (p - 2)
  change (rZi p + (4 + rX p + rXi p + rY p + rYi p) * rH p).coeff (mkN 0 1 0) = 1
  have hzi : (rZi p).coeff (mkN 0 1 0) = 0 := by
    simp only [rZi, MonoidAlgebra.coeff_single, Finsupp.single_apply]
    rw [if_neg]
    intro h
    have h' := congr_arg Multiplicative.toAdd h
    simp [mkN] at h'
  have hexp : (4 + rX p + rXi p + rY p + rYi p) * rH p =
      (4 : ZMod p) • rH p + rX p * rH p + rXi p * rH p + rY p * rH p + rYi p * rH p := by
    have h4 : (4 : R p) * rH p = (4 : ZMod p) • rH p := by
      rw [Algebra.smul_def, map_ofNat]
    linear_combination h4
  rw [MonoidAlgebra.coeff_add, Finsupp.add_apply, hzi, zero_add, hexp]
  simp only [MonoidAlgebra.coeff_add, Finsupp.add_apply, MonoidAlgebra.coeff_smul_apply,
    smul_eq_mul, rX, rXi, rY, rYi, uS_eval_shift]
  norm_num
  rw [rH, hH.1 0 1 0 (by omega), hH.1 (-1) 1 0 (by omega), hH.1 1 1 0 (by omega),
    hH.2, hH.1 0 2 0 (by omega)]
  ring

private lemma mapDomain_φ_vanish_of_diag_ne (f : R p) (g : P)
    (M : (Matrix (Fin 4) (Fin 4) ℤ)ˣ)
    (hne : ∀ n : N, φ (ι n * g) ≠ M) :
    (MonoidAlgebra.mapDomainRingHom (ZMod p) φ (embed p f * MonoidAlgebra.single g 1)).coeff M = 0 := by
  refine MonoidAlgebra.induction_linear f ?_ ?_ ?_
  · simp
  · intro f₁ f₂ h₁ h₂
    simp only [map_add, add_mul, MonoidAlgebra.coeff_add, Finsupp.add_apply, h₁, h₂, add_zero]
  · intro n c
    rw [embed_single, MonoidAlgebra.single_mul_single, mul_one]
    simp only [MonoidAlgebra.mapDomainRingHom_apply, MonoidAlgebra.mapDomain_single,
      MonoidAlgebra.coeff_single, Finsupp.single_apply, if_neg (hne n)]

private lemma mapDomain_φ_embed_mul_eAB (f : R p) (n₀ : N) :
    (MonoidAlgebra.mapDomainRingHom (ZMod p) φ (embed p f * eAB p)).coeff (φ (ι n₀ * gAB)) =
      f.coeff n₀ := by
  have hinj : Function.Injective (fun n : N => φ (ι n * gAB)) := by
    intro n₁ n₂ h
    simp only [map_mul] at h
    exact φ_ι_injective (mul_right_cancel h)
  refine MonoidAlgebra.induction_linear f ?_ ?_ ?_
  · simp
  · intro f₁ f₂ h₁ h₂
    simp only [map_add, add_mul, MonoidAlgebra.coeff_add, Finsupp.add_apply, h₁, h₂]
  · intro n c
    rw [embed_single, eAB, MonoidAlgebra.single_mul_single, mul_one]
    simp only [MonoidAlgebra.mapDomainRingHom_apply, MonoidAlgebra.mapDomain_single,
      MonoidAlgebra.coeff_single, Finsupp.single_apply, hinj.eq_iff]

private lemma unitU_not_trivial : ¬ IsTrivialUnit (unitU p) := by
  rintro ⟨k, g, hg⟩
  let Ψ := MonoidAlgebra.mapDomainRingHom (ZMod p) φ
  have hΨ_eval : ∀ n₀ : N, (Ψ (unitU p)).coeff (φ (ι n₀ * gAB)) = (uS p).coeff n₀ := by
    intro n₀
    have hM := diag_φ_ι_gAB n₀
    have hP0 : (Ψ (embed p (uP p))).coeff (φ (ι n₀ * gAB)) = 0 := by
      have h := mapDomain_φ_vanish_of_diag_ne p (uP p) 1 (φ (ι n₀ * gAB)) fun n heq => by
        rw [mul_one] at heq
        have h1 := diag_φ_ι n
        rw [heq, hM] at h1
        norm_num at h1
      rw [← MonoidAlgebra.one_def, mul_one] at h
      exact h
    have hQ0 : (Ψ (embed p (uQ p) * eA p)).coeff (φ (ι n₀ * gAB)) = 0 := by
      exact mapDomain_φ_vanish_of_diag_ne p (uQ p) gA (φ (ι n₀ * gAB)) fun n heq => by
        have h1 := diag_φ_ι_gA n
        rw [heq, hM] at h1
        norm_num at h1
    have hR0 : (Ψ (embed p (uR p) * eB p)).coeff (φ (ι n₀ * gAB)) = 0 := by
      exact mapDomain_φ_vanish_of_diag_ne p (uR p) gB (φ (ι n₀ * gAB)) fun n heq => by
        have h1 := diag_φ_ι_gB n
        rw [heq, hM] at h1
        norm_num at h1
    have hS := mapDomain_φ_embed_mul_eAB p (uS p) n₀
    simp only [unitU, quad, Ψ, map_add, MonoidAlgebra.coeff_add, Finsupp.add_apply]
    rw [hP0, hQ0, hR0, hS]
    ring
  have h1 : (Ψ (unitU p)).coeff (φ (ι (mkN 1 0 0) * gAB)) = 1 := by
    rw [hΨ_eval, uS_coeff_X]
  have h2 : (Ψ (unitU p)).coeff (φ (ι (mkN 0 1 0) * gAB)) = 1 := by
    rw [hΨ_eval, uS_coeff_Y]
  have htriv : Ψ (unitU p) = MonoidAlgebra.single (φ g) (k : ZMod p) := by
    rw [hg]
    simp [Ψ]
  rw [htriv, MonoidAlgebra.coeff_single, Finsupp.single_apply] at h1 h2
  have heq1 : φ g = φ (ι (mkN 1 0 0) * gAB) := by
    by_contra hne
    rw [if_neg hne] at h1
    exact zero_ne_one h1
  have heq2 : φ g = φ (ι (mkN 0 1 0) * gAB) := by
    by_contra hne
    rw [if_neg hne] at h2
    exact zero_ne_one h2
  have hsame : φ (ι (mkN 1 0 0) * gAB) = φ (ι (mkN 0 1 0) * gAB) := heq1.symm.trans heq2
  simp only [map_mul] at hsame
  have hn_eq : mkN 1 0 0 = mkN 0 1 0 := φ_ι_injective (mul_right_cancel hsame)
  have hadd := congr_arg Multiplicative.toAdd hn_eq
  simp [mkN] at hadd

end RingAlgebra

end

end KaplanskyUnitCharP

open Kaplansky KaplanskyUnitCharP

theorem kaplansky_counterexamples_i_pin : type_of% @Kaplansky.UnitConjecture.counterexamples.i := by
  intro p hp
  refine ⟨⟨unitU p, unitV p, unitU_mul_unitV p, unitV_mul_unitU p⟩, unitU_not_trivial p⟩

end TransplantCounterexamplesI

/-! ## Transplant 3/3 — `proofs/Kaplansky.UnitConjecture.counterexamples.ii.lean`
(md5 `880269f3fddb78784497d4402c338608`, verbatim except the dropped import line
and the closing pin rename documented in the header.) -/

section TransplantCounterexamplesII


/-!
# Counterexample to Kaplansky's Unit Conjecture over `ℂ`

We prove `Kaplansky.UnitConjecture.counterexamples.ii`: the complex group algebra
`MonoidAlgebra ℂ PromislowGroup` contains a non-trivial unit, formalizing Gardam's
explicit 21-term unit (arXiv:2312.05240).
-/

namespace KaplanskyUnitComplex

open Kaplansky

noncomputable section

/- ### Relations in `PromislowGroup` -/

private abbrev P := PromislowGroup

private def gA : P := PresentedGroup.of (0 : Fin 2)
private def gB : P := PresentedGroup.of (1 : Fin 2)
private def gX : P := gA * gA
private def gY : P := gB * gB
private def gAB : P := gA * gB
private def gZ : P := gAB * gAB

private lemma rel_b_a2 : gB⁻¹ * gA * gA * gB * gA * gA = 1 := by
  let fa := FreeGroup.of (0 : Fin 2)
  let fb := FreeGroup.of (1 : Fin 2)
  have hmem : fb⁻¹ * fa * fa * fb * fa * fa ∈
      ({fb⁻¹ * fa * fa * fb * fa * fa, fa⁻¹ * fb * fb * fa * fb * fb} : Set (FreeGroup (Fin 2))) :=
    Set.mem_insert _ _
  have h := PresentedGroup.one_of_mem hmem
  simpa [gA, gB, fa, fb, PresentedGroup.of, map_mul, map_inv] using h

private lemma rel_a_b2 : gA⁻¹ * gB * gB * gA * gB * gB = 1 := by
  let fa := FreeGroup.of (0 : Fin 2)
  let fb := FreeGroup.of (1 : Fin 2)
  have hmem : fa⁻¹ * fb * fb * fa * fb * fb ∈
      ({fb⁻¹ * fa * fa * fb * fa * fa, fa⁻¹ * fb * fb * fa * fb * fb} : Set (FreeGroup (Fin 2))) :=
    Set.mem_insert_of_mem _ (Set.mem_singleton _)
  have h := PresentedGroup.one_of_mem hmem
  simpa [gA, gB, fa, fb, PresentedGroup.of, map_mul, map_inv] using h

private lemma gB_mul_gX : gB * gX = gX⁻¹ * gB := by
  have h : gB⁻¹ * gX * gB * gX = 1 := by simpa [gX, mul_assoc] using rel_b_a2
  calc gB * gX = gX⁻¹ * (gB * (gB⁻¹ * gX * gB * gX)) := by group
    _ = gX⁻¹ * (gB * 1) := by rw [h]
    _ = gX⁻¹ * gB := by group

private lemma gB_mul_gX_inv : gB * gX⁻¹ = gX * gB := by
  calc gB * gX⁻¹ = gX * (gX⁻¹ * gB) * gX⁻¹ := by group
    _ = gX * (gB * gX) * gX⁻¹ := by rw [← gB_mul_gX]
    _ = gX * gB := by group

private lemma gA_mul_gY : gA * gY = gY⁻¹ * gA := by
  have h : gA⁻¹ * gY * gA * gY = 1 := by simpa [gY, mul_assoc] using rel_a_b2
  calc gA * gY = gY⁻¹ * (gA * (gA⁻¹ * gY * gA * gY)) := by group
    _ = gY⁻¹ * (gA * 1) := by rw [h]
    _ = gY⁻¹ * gA := by group

private lemma gA_mul_gY_inv : gA * gY⁻¹ = gY * gA := by
  calc gA * gY⁻¹ = gY * (gY⁻¹ * gA) * gY⁻¹ := by group
    _ = gY * (gA * gY) * gY⁻¹ := by rw [← gA_mul_gY]
    _ = gY * gA := by group

private lemma gA_mul_gX : gA * gX = gX * gA := by simp only [gX, mul_assoc]

private lemma gA_mul_gX_inv : gA * gX⁻¹ = gX⁻¹ * gA := by
  calc gA * gX⁻¹ = gX⁻¹ * (gX * gA) * gX⁻¹ := by group
    _ = gX⁻¹ * (gA * gX) * gX⁻¹ := by rw [← gA_mul_gX]
    _ = gX⁻¹ * gA := by group

private lemma gB_mul_gY : gB * gY = gY * gB := by simp only [gY, mul_assoc]

private lemma gB_mul_gY_inv : gB * gY⁻¹ = gY⁻¹ * gB := by
  calc gB * gY⁻¹ = gY⁻¹ * (gY * gB) * gY⁻¹ := by group
    _ = gY⁻¹ * (gB * gY) * gY⁻¹ := by rw [← gB_mul_gY]
    _ = gY⁻¹ * gB := by group

private lemma gX_mul_gY : gX * gY = gY * gX := by
  calc gX * gY = gA * (gA * gY) := by simp only [gX, mul_assoc]
    _ = gA * (gY⁻¹ * gA) := by rw [gA_mul_gY]
    _ = (gA * gY⁻¹) * gA := by simp only [mul_assoc]
    _ = (gY * gA) * gA := by rw [gA_mul_gY_inv]
    _ = gY * gX := by simp only [gX, mul_assoc]

private lemma gA_mul_gZ : gA * gZ = gZ⁻¹ * gA := by
  have hprod : (gA * gZ * gA⁻¹) * gZ = 1 := by
    calc gA * gZ * gA⁻¹ * gZ
        = gX * gB * (gA * gY) * gA * gB := by simp only [gZ, gAB, gX, gY, mul_assoc]; group
      _ = gX * gB * (gY⁻¹ * gA) * gA * gB := by rw [gA_mul_gY]
      _ = gX * (gB * gY⁻¹) * gX * gB := by simp only [gX, mul_assoc]
      _ = gX * (gY⁻¹ * gB) * gX * gB := by rw [gB_mul_gY_inv]
      _ = gX * gY⁻¹ * (gB * gX) * gB := by simp only [mul_assoc]
      _ = gX * gY⁻¹ * (gX⁻¹ * gB) * gB := by rw [gB_mul_gX]
      _ = gX * gY⁻¹ * gX⁻¹ * gY := by simp only [gY, mul_assoc]
      _ = gX * gY⁻¹ * gX⁻¹ * (gX * gY * gX⁻¹) := by rw [gX_mul_gY]; group
      _ = 1 := by group
  calc gA * gZ = (gA * gZ * gA⁻¹ * gZ) * gZ⁻¹ * gA := by group
    _ = 1 * gZ⁻¹ * gA := by rw [hprod]
    _ = gZ⁻¹ * gA := by group

private lemma gB_mul_gZ : gB * gZ = gZ⁻¹ * gB := by
  have hprod : (gB * gZ * gB⁻¹) * gZ = 1 := by
    calc gB * gZ * gB⁻¹ * gZ
        = gB * gA * (gB * gX) * gB * gA * gB := by simp only [gZ, gAB, gX, mul_assoc]; group
      _ = gB * gA * (gX⁻¹ * gB) * gB * gA * gB := by rw [gB_mul_gX]
      _ = gB * (gA * gX⁻¹) * gY * gA * gB := by simp only [gY, mul_assoc]
      _ = gB * (gX⁻¹ * gA) * gY * gA * gB := by rw [gA_mul_gX_inv]
      _ = gB * gX⁻¹ * (gA * gY) * gA * gB := by simp only [mul_assoc]
      _ = gB * gX⁻¹ * (gY⁻¹ * gA) * gA * gB := by rw [gA_mul_gY]
      _ = (gB * gX⁻¹) * gY⁻¹ * gX * gB := by simp only [gX, mul_assoc]
      _ = (gX * gB) * gY⁻¹ * gX * gB := by rw [gB_mul_gX_inv]
      _ = gX * (gB * gY⁻¹) * gX * gB := by simp only [mul_assoc]
      _ = gX * (gY⁻¹ * gB) * gX * gB := by rw [gB_mul_gY_inv]
      _ = gX * gY⁻¹ * (gB * gX) * gB := by simp only [mul_assoc]
      _ = gX * gY⁻¹ * (gX⁻¹ * gB) * gB := by rw [gB_mul_gX]
      _ = gX * gY⁻¹ * gX⁻¹ * gY := by simp only [gY, mul_assoc]
      _ = gX * gY⁻¹ * gX⁻¹ * (gX * gY * gX⁻¹) := by rw [gX_mul_gY]; group
      _ = 1 := by group
  calc gB * gZ = (gB * gZ * gB⁻¹ * gZ) * gZ⁻¹ * gB := by group
    _ = 1 * gZ⁻¹ * gB := by rw [hprod]
    _ = gZ⁻¹ * gB := by group

private lemma gA_mul_gZ_inv : gA * gZ⁻¹ = gZ * gA := by
  calc gA * gZ⁻¹ = gZ * (gZ⁻¹ * gA) * gZ⁻¹ := by group
    _ = gZ * (gA * gZ) * gZ⁻¹ := by rw [← gA_mul_gZ]
    _ = gZ * gA := by group

private lemma gB_mul_gZ_inv : gB * gZ⁻¹ = gZ * gB := by
  calc gB * gZ⁻¹ = gZ * (gZ⁻¹ * gB) * gZ⁻¹ := by group
    _ = gZ * (gB * gZ) * gZ⁻¹ := by rw [← gB_mul_gZ]
    _ = gZ * gB := by group

private lemma gX_mul_gZ : gX * gZ = gZ * gX := by
  calc gX * gZ = gA * (gA * gZ) := by simp only [gX, mul_assoc]
    _ = gA * (gZ⁻¹ * gA) := by rw [gA_mul_gZ]
    _ = (gA * gZ⁻¹) * gA := by simp only [mul_assoc]
    _ = (gZ * gA) * gA := by rw [gA_mul_gZ_inv]
    _ = gZ * gX := by simp only [gX, mul_assoc]

private lemma gY_mul_gZ : gY * gZ = gZ * gY := by
  calc gY * gZ = gB * (gB * gZ) := by simp only [gY, mul_assoc]
    _ = gB * (gZ⁻¹ * gB) := by rw [gB_mul_gZ]
    _ = (gB * gZ⁻¹) * gB := by simp only [mul_assoc]
    _ = (gZ * gB) * gB := by rw [gB_mul_gZ_inv]
    _ = gZ * gY := by simp only [gY, mul_assoc]

private lemma gB_mul_gA : gB * gA = gX⁻¹ * gY * gZ⁻¹ * gAB := by
  have h1 : gA⁻¹ = gX⁻¹ * gA := by simp only [gX]; group
  have h2 : gB⁻¹ = gY⁻¹ * gB := by simp only [gY]; group
  have hzy : gZ⁻¹ * gY = gY * gZ⁻¹ := by
    calc gZ⁻¹ * gY = gZ⁻¹ * (gY * gZ) * gZ⁻¹ := by group
      _ = gZ⁻¹ * (gZ * gY) * gZ⁻¹ := by rw [gY_mul_gZ]
      _ = gY * gZ⁻¹ := by group
  calc gB * gA = gA⁻¹ * gZ * gB⁻¹ := by simp only [gZ, gAB, mul_assoc]; group
    _ = gX⁻¹ * (gA * gZ) * (gY⁻¹ * gB) := by rw [h1, h2]; simp only [mul_assoc]
    _ = gX⁻¹ * (gZ⁻¹ * gA) * (gY⁻¹ * gB) := by rw [gA_mul_gZ]
    _ = gX⁻¹ * gZ⁻¹ * (gA * gY⁻¹) * gB := by simp only [mul_assoc]
    _ = gX⁻¹ * gZ⁻¹ * (gY * gA) * gB := by rw [gA_mul_gY_inv]
    _ = gX⁻¹ * (gZ⁻¹ * gY) * gAB := by simp only [gAB, mul_assoc]
    _ = gX⁻¹ * (gY * gZ⁻¹) * gAB := by rw [hzy]
    _ = gX⁻¹ * gY * gZ⁻¹ * gAB := by simp only [mul_assoc]

private lemma gA_mul_gAB : gA * gAB = gX * gB := by simp only [gAB, gX, mul_assoc]

private lemma gB_mul_gAB : gB * gAB = gX⁻¹ * gZ⁻¹ * gA := by
  have h : gZ⁻¹ * gY⁻¹ = gY⁻¹ * gZ⁻¹ := by
    calc gZ⁻¹ * gY⁻¹ = (gY * gZ)⁻¹ := by group
      _ = (gZ * gY)⁻¹ := by rw [gY_mul_gZ]
      _ = gY⁻¹ * gZ⁻¹ := by group
  calc gB * gAB = (gB * gA) * gB := by simp only [gAB, mul_assoc]
    _ = (gX⁻¹ * gY * gZ⁻¹ * gAB) * gB := by rw [gB_mul_gA]
    _ = gX⁻¹ * gY * gZ⁻¹ * (gA * gY) := by simp only [gAB, gY, mul_assoc]
    _ = gX⁻¹ * gY * gZ⁻¹ * (gY⁻¹ * gA) := by rw [gA_mul_gY]
    _ = gX⁻¹ * gY * (gZ⁻¹ * gY⁻¹) * gA := by simp only [mul_assoc]
    _ = gX⁻¹ * gY * (gY⁻¹ * gZ⁻¹) * gA := by rw [h]
    _ = gX⁻¹ * gZ⁻¹ * gA := by group

private lemma gAB_mul_gA : gAB * gA = gY⁻¹ * gZ * gB := by
  have h : gY⁻¹ * gX = gX * gY⁻¹ := by
    calc gY⁻¹ * gX = gY⁻¹ * (gX * gY) * gY⁻¹ := by group
      _ = gY⁻¹ * (gY * gX) * gY⁻¹ := by rw [gX_mul_gY]
      _ = gX * gY⁻¹ := by group
  calc gAB * gA = gA * (gB * gA) := by simp only [gAB, mul_assoc]
    _ = gA * (gX⁻¹ * gY * gZ⁻¹ * gAB) := by rw [gB_mul_gA]
    _ = (gA * gX⁻¹) * gY * gZ⁻¹ * gAB := by simp only [mul_assoc]
    _ = (gX⁻¹ * gA) * gY * gZ⁻¹ * gAB := by rw [gA_mul_gX_inv]
    _ = gX⁻¹ * (gA * gY) * gZ⁻¹ * gAB := by simp only [mul_assoc]
    _ = gX⁻¹ * (gY⁻¹ * gA) * gZ⁻¹ * gAB := by rw [gA_mul_gY]
    _ = gX⁻¹ * gY⁻¹ * (gA * gZ⁻¹) * gAB := by simp only [mul_assoc]
    _ = gX⁻¹ * gY⁻¹ * (gZ * gA) * gAB := by rw [gA_mul_gZ_inv]
    _ = gX⁻¹ * gY⁻¹ * gZ * (gA * gAB) := by simp only [mul_assoc]
    _ = gX⁻¹ * gY⁻¹ * gZ * (gX * gB) := by rw [gA_mul_gAB]
    _ = gX⁻¹ * gY⁻¹ * (gZ * gX) * gB := by simp only [mul_assoc]
    _ = gX⁻¹ * gY⁻¹ * (gX * gZ) * gB := by rw [gX_mul_gZ]
    _ = gX⁻¹ * (gY⁻¹ * gX) * gZ * gB := by simp only [mul_assoc]
    _ = gX⁻¹ * (gX * gY⁻¹) * gZ * gB := by rw [h]
    _ = gY⁻¹ * gZ * gB := by group

private lemma gAB_mul_gB : gAB * gB = gY⁻¹ * gA := by
  calc gAB * gB = gA * gY := by simp only [gAB, gY, mul_assoc]
    _ = gY⁻¹ * gA := gA_mul_gY

private lemma gAB_mul_gAB : gAB * gAB = gZ := rfl

private lemma conj_zpow_eq {g u : P} (h : g * u = u * g) (k : ℤ) :
    g * u ^ k = u ^ k * g := by
  have hc : Commute g u := h
  exact hc.zpow_right k

private lemma conj_zpow_inv {g u : P} (h : g * u = u⁻¹ * g) (k : ℤ) :
    g * u ^ k = u ^ (-k) * g := by
  have hconj : g * u * g⁻¹ = u⁻¹ := by rw [h]; group
  have hpow : g * u ^ k * g⁻¹ = u ^ (-k) := by
    calc g * u ^ k * g⁻¹ = (g * u * g⁻¹) ^ k := conj_zpow.symm
      _ = (u⁻¹) ^ k := by rw [hconj]
      _ = u ^ (-k) := by simp [zpow_neg]
  calc g * u ^ k = (g * u ^ k * g⁻¹) * g := by group
    _ = u ^ (-k) * g := by rw [hpow]

/- ### Free abelian subgroup `N = ℤ³` and group algebra `ℂ[P]` -/

private abbrev N := Multiplicative (ℤ × ℤ × ℤ)

private def mkN (i j k : ℤ) : N := Multiplicative.ofAdd (i, j, k)

private lemma mkN_mul (i₁ j₁ k₁ i₂ j₂ k₂ : ℤ) :
    mkN i₁ j₁ k₁ * mkN i₂ j₂ k₂ = mkN (i₁ + i₂) (j₁ + j₂) (k₁ + k₂) := rfl

private lemma mkN_one : mkN 0 0 0 = 1 := rfl

private def ι : N →* P where
  toFun n := let v := Multiplicative.toAdd n; gX ^ v.1 * gY ^ v.2.1 * gZ ^ v.2.2
  map_one' := by simp
  map_mul' n₁ n₂ := by
    rcases n₁ with ⟨i₁, j₁, k₁⟩; rcases n₂ with ⟨i₂, j₂, k₂⟩
    change gX ^ (i₁ + i₂) * gY ^ (j₁ + j₂) * gZ ^ (k₁ + k₂) =
      (gX ^ i₁ * gY ^ j₁ * gZ ^ k₁) * (gX ^ i₂ * gY ^ j₂ * gZ ^ k₂)
    have hxy : ∀ a b : ℤ, gY ^ b * gX ^ a = gX ^ a * gY ^ b := fun a b =>
      (Commute.zpow_zpow (gX_mul_gY.symm) b a)
    have hxz : ∀ a c : ℤ, gZ ^ c * gX ^ a = gX ^ a * gZ ^ c := fun a c =>
      (Commute.zpow_zpow (gX_mul_gZ.symm) c a)
    have hyz : ∀ b c : ℤ, gZ ^ c * gY ^ b = gY ^ b * gZ ^ c := fun b c =>
      (Commute.zpow_zpow (gY_mul_gZ.symm) c b)
    rw [zpow_add, zpow_add, zpow_add]
    calc gX ^ i₁ * gX ^ i₂ * (gY ^ j₁ * gY ^ j₂) * (gZ ^ k₁ * gZ ^ k₂)
        = gX ^ i₁ * (gX ^ i₂ * gY ^ j₁) * gY ^ j₂ * gZ ^ k₁ * gZ ^ k₂ := by simp only [mul_assoc]
      _ = gX ^ i₁ * (gY ^ j₁ * gX ^ i₂) * gY ^ j₂ * gZ ^ k₁ * gZ ^ k₂ := by rw [← hxy i₂ j₁]
      _ = gX ^ i₁ * gY ^ j₁ * gX ^ i₂ * (gY ^ j₂ * gZ ^ k₁) * gZ ^ k₂ := by simp only [mul_assoc]
      _ = gX ^ i₁ * gY ^ j₁ * gX ^ i₂ * (gZ ^ k₁ * gY ^ j₂) * gZ ^ k₂ := by rw [← hyz j₂ k₁]
      _ = gX ^ i₁ * gY ^ j₁ * (gX ^ i₂ * gZ ^ k₁) * gY ^ j₂ * gZ ^ k₂ := by simp only [mul_assoc]
      _ = gX ^ i₁ * gY ^ j₁ * (gZ ^ k₁ * gX ^ i₂) * gY ^ j₂ * gZ ^ k₂ := by rw [← hxz i₂ k₁]
      _ = (gX ^ i₁ * gY ^ j₁ * gZ ^ k₁) * (gX ^ i₂ * gY ^ j₂ * gZ ^ k₂) := by simp only [mul_assoc]

private def flipA : N →* N where
  toFun n := let v := Multiplicative.toAdd n; mkN v.1 (-v.2.1) (-v.2.2)
  map_one' := rfl
  map_mul' n₁ n₂ := by
    rcases n₁ with ⟨i₁, j₁, k₁⟩; rcases n₂ with ⟨i₂, j₂, k₂⟩
    change mkN (i₁ + i₂) (-(j₁ + j₂)) (-(k₁ + k₂)) = mkN (i₁ + i₂) (-j₁ + -j₂) (-k₁ + -k₂)
    congr 1; ring; ring

private def flipB : N →* N where
  toFun n := let v := Multiplicative.toAdd n; mkN (-v.1) v.2.1 (-v.2.2)
  map_one' := rfl
  map_mul' n₁ n₂ := by
    rcases n₁ with ⟨i₁, j₁, k₁⟩; rcases n₂ with ⟨i₂, j₂, k₂⟩
    change mkN (-(i₁ + i₂)) (j₁ + j₂) (-(k₁ + k₂)) = mkN (-i₁ + -i₂) (j₁ + j₂) (-k₁ + -k₂)
    congr 1; ring; ring

private def flipC : N →* N where
  toFun n := let v := Multiplicative.toAdd n; mkN (-v.1) (-v.2.1) v.2.2
  map_one' := rfl
  map_mul' n₁ n₂ := by
    rcases n₁ with ⟨i₁, j₁, k₁⟩; rcases n₂ with ⟨i₂, j₂, k₂⟩
    change mkN (-(i₁ + i₂)) (-(j₁ + j₂)) (k₁ + k₂) = mkN (-i₁ + -i₂) (-j₁ + -j₂) (k₁ + k₂)
    congr 1; ring; ring

private lemma gA_mul_ι (n : N) : gA * ι n = ι (flipA n) * gA := by
  rcases n with ⟨i, j, k⟩
  change gA * (gX ^ i * gY ^ j * gZ ^ k) = gX ^ i * gY ^ (-j) * gZ ^ (-k) * gA
  calc gA * (gX ^ i * gY ^ j * gZ ^ k)
      = (gA * gX ^ i) * gY ^ j * gZ ^ k := by simp only [mul_assoc]
    _ = (gX ^ i * gA) * gY ^ j * gZ ^ k := by rw [conj_zpow_eq gA_mul_gX i]
    _ = gX ^ i * (gA * gY ^ j) * gZ ^ k := by simp only [mul_assoc]
    _ = gX ^ i * (gY ^ (-j) * gA) * gZ ^ k := by rw [conj_zpow_inv gA_mul_gY j]
    _ = gX ^ i * gY ^ (-j) * (gA * gZ ^ k) := by simp only [mul_assoc]
    _ = gX ^ i * gY ^ (-j) * (gZ ^ (-k) * gA) := by rw [conj_zpow_inv gA_mul_gZ k]
    _ = gX ^ i * gY ^ (-j) * gZ ^ (-k) * gA := by simp only [mul_assoc]

private lemma gB_mul_ι (n : N) : gB * ι n = ι (flipB n) * gB := by
  rcases n with ⟨i, j, k⟩
  change gB * (gX ^ i * gY ^ j * gZ ^ k) = gX ^ (-i) * gY ^ j * gZ ^ (-k) * gB
  calc gB * (gX ^ i * gY ^ j * gZ ^ k)
      = (gB * gX ^ i) * gY ^ j * gZ ^ k := by simp only [mul_assoc]
    _ = (gX ^ (-i) * gB) * gY ^ j * gZ ^ k := by rw [conj_zpow_inv gB_mul_gX i]
    _ = gX ^ (-i) * (gB * gY ^ j) * gZ ^ k := by simp only [mul_assoc]
    _ = gX ^ (-i) * (gY ^ j * gB) * gZ ^ k := by rw [conj_zpow_eq gB_mul_gY j]
    _ = gX ^ (-i) * gY ^ j * (gB * gZ ^ k) := by simp only [mul_assoc]
    _ = gX ^ (-i) * gY ^ j * (gZ ^ (-k) * gB) := by rw [conj_zpow_inv gB_mul_gZ k]
    _ = gX ^ (-i) * gY ^ j * gZ ^ (-k) * gB := by simp only [mul_assoc]

private lemma gAB_mul_ι (n : N) : gAB * ι n = ι (flipC n) * gAB := by
  rcases n with ⟨i, j, k⟩
  have hflip : flipA (flipB (mkN i j k)) = flipC (mkN i j k) := by
    change mkN (-i) (-j) (-(-k)) = mkN (-i) (-j) k; simp
  calc gAB * ι (mkN i j k) = gA * (gB * ι (mkN i j k)) := by simp only [gAB, mul_assoc]
    _ = gA * (ι (flipB (mkN i j k)) * gB) := by rw [gB_mul_ι]
    _ = (gA * ι (flipB (mkN i j k))) * gB := by simp only [mul_assoc]
    _ = (ι (flipA (flipB (mkN i j k))) * gA) * gB := by rw [gA_mul_ι]
    _ = ι (flipC (mkN i j k)) * gAB := by rw [hflip]; simp only [gAB, mul_assoc]

private abbrev R := MonoidAlgebra ℂ N
private abbrev A := MonoidAlgebra ℂ P

private def embed : R →+* A := MonoidAlgebra.mapDomainRingHom ℂ ι
private def σA : R →+* R := MonoidAlgebra.mapDomainRingHom ℂ flipA
private def σB : R →+* R := MonoidAlgebra.mapDomainRingHom ℂ flipB
private def σC : R →+* R := MonoidAlgebra.mapDomainRingHom ℂ flipC

private def eA : A := MonoidAlgebra.single gA 1
private def eB : A := MonoidAlgebra.single gB 1
private def eAB : A := MonoidAlgebra.single gAB 1

private def rX : R := MonoidAlgebra.single (mkN 1 0 0) 1
private def rXi : R := MonoidAlgebra.single (mkN (-1) 0 0) 1
private def rY : R := MonoidAlgebra.single (mkN 0 1 0) 1
private def rYi : R := MonoidAlgebra.single (mkN 0 (-1) 0) 1
private def rZ : R := MonoidAlgebra.single (mkN 0 0 1) 1
private def rZi : R := MonoidAlgebra.single (mkN 0 0 (-1)) 1

private lemma rX_mul_rXi : rX * rXi = 1 := by
  simp [rX, rXi, MonoidAlgebra.single_mul_single, mkN_mul, mkN_one, MonoidAlgebra.one_def]

private lemma rY_mul_rYi : rY * rYi = 1 := by
  simp [rY, rYi, MonoidAlgebra.single_mul_single, mkN_mul, mkN_one, MonoidAlgebra.one_def]

private lemma rZ_mul_rZi : rZ * rZi = 1 := by
  simp [rZ, rZi, MonoidAlgebra.single_mul_single, mkN_mul, mkN_one, MonoidAlgebra.one_def]

private lemma embed_single (n : N) (c : ℂ) :
    embed (MonoidAlgebra.single n c) = MonoidAlgebra.single (ι n) c := by simp [embed]

private lemma σA_single (n : N) (c : ℂ) :
    σA (MonoidAlgebra.single n c) = MonoidAlgebra.single (flipA n) c := by simp [σA]

private lemma σB_single (n : N) (c : ℂ) :
    σB (MonoidAlgebra.single n c) = MonoidAlgebra.single (flipB n) c := by simp [σB]

private lemma σC_single (n : N) (c : ℂ) :
    σC (MonoidAlgebra.single n c) = MonoidAlgebra.single (flipC n) c := by simp [σC]

private lemma eA_mul_embed (f : R) : eA * embed f = embed (σA f) * eA := by
  refine MonoidAlgebra.induction_linear f ?_ ?_ ?_
  · simp
  · intro f₁ f₂ h₁ h₂; simp only [map_add, mul_add, add_mul, h₁, h₂]
  · intro n c
    rw [embed_single, σA_single, embed_single]
    simp only [eA, MonoidAlgebra.single_mul_single, one_mul, mul_one, gA_mul_ι]

private lemma eB_mul_embed (f : R) : eB * embed f = embed (σB f) * eB := by
  refine MonoidAlgebra.induction_linear f ?_ ?_ ?_
  · simp
  · intro f₁ f₂ h₁ h₂; simp only [map_add, mul_add, add_mul, h₁, h₂]
  · intro n c
    rw [embed_single, σB_single, embed_single]
    simp only [eB, MonoidAlgebra.single_mul_single, one_mul, mul_one, gB_mul_ι]

private lemma eAB_mul_embed (f : R) : eAB * embed f = embed (σC f) * eAB := by
  refine MonoidAlgebra.induction_linear f ?_ ?_ ?_
  · simp
  · intro f₁ f₂ h₁ h₂; simp only [map_add, mul_add, add_mul, h₁, h₂]
  · intro n c
    rw [embed_single, σC_single, embed_single]
    simp only [eAB, MonoidAlgebra.single_mul_single, one_mul, mul_one, gAB_mul_ι]

private lemma eA_mul_eA : eA * eA = embed rX := by
  rw [rX, embed_single]; simp only [eA, MonoidAlgebra.single_mul_single, one_mul, ι, mkN]; simp [gX]

private lemma eA_mul_eB : eA * eB = eAB := by
  simp [eA, eB, eAB, MonoidAlgebra.single_mul_single, gAB]

private lemma eA_mul_eAB : eA * eAB = embed rX * eB := by
  rw [rX, embed_single]; simp only [eA, eB, eAB, MonoidAlgebra.single_mul_single, one_mul, ι, mkN]
  simp [gA_mul_gAB]

private lemma eB_mul_eA : eB * eA = embed (rXi * rY * rZi) * eAB := by
  have h1 : rXi * rY * rZi = MonoidAlgebra.single (mkN (-1) 1 (-1)) 1 := by
    simp [rXi, rY, rZi, MonoidAlgebra.single_mul_single, mkN_mul]
  rw [h1, embed_single]; simp only [eA, eB, eAB, MonoidAlgebra.single_mul_single, one_mul, ι, mkN]
  simp [gB_mul_gA]

private lemma eB_mul_eB : eB * eB = embed rY := by
  rw [rY, embed_single]; simp only [eB, MonoidAlgebra.single_mul_single, one_mul, ι, mkN]; simp [gY]

private lemma eB_mul_eAB : eB * eAB = embed (rXi * rZi) * eA := by
  have h1 : rXi * rZi = MonoidAlgebra.single (mkN (-1) 0 (-1)) 1 := by
    simp [rXi, rZi, MonoidAlgebra.single_mul_single, mkN_mul]
  rw [h1, embed_single]; simp only [eA, eB, eAB, MonoidAlgebra.single_mul_single, one_mul, ι, mkN]
  simp [gB_mul_gAB]

private lemma eAB_mul_eA : eAB * eA = embed (rYi * rZ) * eB := by
  have h1 : rYi * rZ = MonoidAlgebra.single (mkN 0 (-1) 1) 1 := by
    simp [rYi, rZ, MonoidAlgebra.single_mul_single, mkN_mul]
  rw [h1, embed_single]; simp only [eA, eB, eAB, MonoidAlgebra.single_mul_single, one_mul, ι, mkN]
  simp [gAB_mul_gA]

private lemma eAB_mul_eB : eAB * eB = embed rYi * eA := by
  rw [rYi, embed_single]; simp only [eA, eB, eAB, MonoidAlgebra.single_mul_single, one_mul, ι, mkN]
  simp [gAB_mul_gB]

private lemma eAB_mul_eAB : eAB * eAB = embed rZ := by
  rw [rZ, embed_single]; simp only [eAB, MonoidAlgebra.single_mul_single, one_mul, ι, mkN]
  simp [gAB_mul_gAB]

private def quad (p1 q1 r1 s1 : R) : A :=
  embed p1 + embed q1 * eA + embed r1 * eB + embed s1 * eAB

private lemma quad_one : quad 1 0 0 0 = 1 := by simp [quad]

private lemma quad_mul (p1 q1 r1 s1 p2 q2 r2 s2 : R) :
    quad p1 q1 r1 s1 * quad p2 q2 r2 s2 =
      quad
        (p1 * p2 + q1 * σA q2 * rX + r1 * σB r2 * rY + s1 * σC s2 * rZ)
        (p1 * q2 + q1 * σA p2 + r1 * σB s2 * (rXi * rZi) + s1 * σC r2 * rYi)
        (p1 * r2 + q1 * σA s2 * rX + r1 * σB p2 + s1 * σC q2 * (rYi * rZ))
        (p1 * s2 + q1 * σA r2 + r1 * σB q2 * (rXi * rY * rZi) + s1 * σC p2) := by
  unfold quad
  simp only [mul_add, add_mul]
  have hA1 : ∀ f g : R, embed f * eA * embed g = embed (f * σA g) * eA := by
    intro f g; rw [mul_assoc, eA_mul_embed, ← mul_assoc, ← map_mul]
  have hA2 : ∀ f g : R, embed f * eA * (embed g * eA) = embed (f * σA g * rX) := by
    intro f g; rw [← mul_assoc, hA1, mul_assoc, eA_mul_eA, ← map_mul]
  have hA3 : ∀ f g : R, embed f * eA * (embed g * eB) = embed (f * σA g) * eAB := by
    intro f g; rw [← mul_assoc, hA1, mul_assoc, eA_mul_eB]
  have hA4 : ∀ f g : R, embed f * eA * (embed g * eAB) = embed (f * σA g * rX) * eB := by
    intro f g; rw [← mul_assoc, hA1, mul_assoc, eA_mul_eAB, ← mul_assoc, ← map_mul]
  have hB1 : ∀ f g : R, embed f * eB * embed g = embed (f * σB g) * eB := by
    intro f g; rw [mul_assoc, eB_mul_embed, ← mul_assoc, ← map_mul]
  have hB2 : ∀ f g : R, embed f * eB * (embed g * eA) = embed (f * σB g * (rXi * rY * rZi)) * eAB := by
    intro f g; rw [← mul_assoc, hB1, mul_assoc, eB_mul_eA, ← mul_assoc, ← map_mul]
  have hB3 : ∀ f g : R, embed f * eB * (embed g * eB) = embed (f * σB g * rY) := by
    intro f g; rw [← mul_assoc, hB1, mul_assoc, eB_mul_eB, ← map_mul]
  have hB4 : ∀ f g : R, embed f * eB * (embed g * eAB) = embed (f * σB g * (rXi * rZi)) * eA := by
    intro f g; rw [← mul_assoc, hB1, mul_assoc, eB_mul_eAB, ← mul_assoc, ← map_mul]
  have hC1 : ∀ f g : R, embed f * eAB * embed g = embed (f * σC g) * eAB := by
    intro f g; rw [mul_assoc, eAB_mul_embed, ← mul_assoc, ← map_mul]
  have hC2 : ∀ f g : R, embed f * eAB * (embed g * eA) = embed (f * σC g * (rYi * rZ)) * eB := by
    intro f g; rw [← mul_assoc, hC1, mul_assoc, eAB_mul_eA, ← mul_assoc, ← map_mul]
  have hC3 : ∀ f g : R, embed f * eAB * (embed g * eB) = embed (f * σC g * rYi) * eA := by
    intro f g; rw [← mul_assoc, hC1, mul_assoc, eAB_mul_eB, ← mul_assoc, ← map_mul]
  have hC4 : ∀ f g : R, embed f * eAB * (embed g * eAB) = embed (f * σC g * rZ) := by
    intro f g; rw [← mul_assoc, hC1, mul_assoc, eAB_mul_eAB, ← map_mul]
  simp only [hA1, hA2, hA3, hA4, hB1, hB2, hB3, hB4, hC1, hC2, hC3, hC4,
    ← mul_assoc, ← map_mul, map_add, add_mul]
  abel

/- ### Gardam's complex unit and inverse -/

private def cScalar (c : ℂ) : R := MonoidAlgebra.single (1 : N) c

private lemma cScalar_mul (c₁ c₂ : ℂ) : cScalar c₁ * cScalar c₂ = cScalar (c₁ * c₂) := by
  simp [cScalar, MonoidAlgebra.single_mul_single]

private lemma cScalar_one : cScalar 1 = 1 := by simp [cScalar, MonoidAlgebra.one_def]

private lemma cScalar_neg (c : ℂ) : cScalar (-c) = -cScalar c := by simp [cScalar]

private lemma σA_cScalar (c : ℂ) : σA (cScalar c) = cScalar c := by
  rw [cScalar, σA_single]; rfl

private lemma σB_cScalar (c : ℂ) : σB (cScalar c) = cScalar c := by
  rw [cScalar, σB_single]; rfl

private lemma σC_cScalar (c : ℂ) : σC (cScalar c) = cScalar c := by
  rw [cScalar, σC_single]; rfl

@[local simp] private lemma σA_rX : σA rX = rX := by simp [σA_single, rX, flipA, mkN]
@[local simp] private lemma σA_rXi : σA rXi = rXi := by simp [σA_single, rXi, flipA, mkN]
@[local simp] private lemma σA_rY : σA rY = rYi := by simp [σA_single, rY, rYi, flipA, mkN]
@[local simp] private lemma σA_rYi : σA rYi = rY := by simp [σA_single, rY, rYi, flipA, mkN]
@[local simp] private lemma σA_rZ : σA rZ = rZi := by simp [σA_single, rZ, rZi, flipA, mkN]
@[local simp] private lemma σA_rZi : σA rZi = rZ := by simp [σA_single, rZ, rZi, flipA, mkN]

@[local simp] private lemma σB_rX : σB rX = rXi := by simp [σB_single, rX, rXi, flipB, mkN]
@[local simp] private lemma σB_rXi : σB rXi = rX := by simp [σB_single, rX, rXi, flipB, mkN]
@[local simp] private lemma σB_rY : σB rY = rY := by simp [σB_single, rY, flipB, mkN]
@[local simp] private lemma σB_rYi : σB rYi = rYi := by simp [σB_single, rYi, flipB, mkN]
@[local simp] private lemma σB_rZ : σB rZ = rZi := by simp [σB_single, rZ, rZi, flipB, mkN]
@[local simp] private lemma σB_rZi : σB rZi = rZ := by simp [σB_single, rZ, rZi, flipB, mkN]

@[local simp] private lemma σC_rX : σC rX = rXi := by simp [σC_single, rX, rXi, flipC, mkN]
@[local simp] private lemma σC_rXi : σC rXi = rX := by simp [σC_single, rX, rXi, flipC, mkN]
@[local simp] private lemma σC_rY : σC rY = rYi := by simp [σC_single, rY, rYi, flipC, mkN]
@[local simp] private lemma σC_rYi : σC rYi = rY := by simp [σC_single, rY, rYi, flipC, mkN]
@[local simp] private lemma σC_rZ : σC rZ = rZ := by simp [σC_single, rZ, flipC, mkN]
@[local simp] private lemma σC_rZi : σC rZi = rZi := by simp [σC_single, rZi, flipC, mkN]

private def wC : ℂ := (1 + Complex.I) / (Real.sqrt 2 : ℂ)
private def wiC : ℂ := (1 - Complex.I) / (Real.sqrt 2 : ℂ)

private lemma sqrt2_sq : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
  exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)

private lemma sqrt2_ne : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by
  intro h
  have := sqrt2_sq
  rw [h] at this
  norm_num at this

private lemma wC_mul_wiC : wC * wiC = 1 := by
  unfold wC wiC
  field_simp [sqrt2_ne]
  rw [sqrt2_sq]
  ring_nf
  rw [Complex.I_sq]
  ring

private lemma wC_mul_wC : wC * wC = Complex.I := by
  unfold wC
  field_simp [sqrt2_ne]
  rw [sqrt2_sq]
  ring_nf
  rw [Complex.I_sq]
  ring

private lemma wiC_mul_wiC : wiC * wiC = -Complex.I := by
  unfold wiC
  field_simp [sqrt2_ne]
  rw [sqrt2_sq]
  ring_nf
  rw [Complex.I_sq]
  ring

private lemma wiC_eq : wiC = -Complex.I * wC := by
  unfold wC wiC
  field_simp [sqrt2_ne]
  ring_nf
  rw [Complex.I_sq]
  ring

private lemma wC_eq : wC = Complex.I * wiC := by
  unfold wC wiC
  field_simp [sqrt2_ne]
  ring_nf
  rw [Complex.I_sq]
  ring

private def cI : R := cScalar Complex.I
private def cw : R := cScalar wC
private def cwi : R := cScalar wiC

@[local simp] private lemma σA_cI : σA cI = cI := σA_cScalar _
@[local simp] private lemma σB_cI : σB cI = cI := σB_cScalar _
@[local simp] private lemma σC_cI : σC cI = cI := σC_cScalar _
@[local simp] private lemma σA_cw : σA cw = cw := σA_cScalar _
@[local simp] private lemma σB_cw : σB cw = cw := σB_cScalar _
@[local simp] private lemma σC_cw : σC cw = cw := σC_cScalar _
@[local simp] private lemma σA_cwi : σA cwi = cwi := σA_cScalar _
@[local simp] private lemma σB_cwi : σB cwi = cwi := σB_cScalar _
@[local simp] private lemma σC_cwi : σC cwi = cwi := σC_cScalar _

private lemma cI_sq : cI * cI = -1 := by
  rw [cI, cScalar_mul, Complex.I_mul_I, cScalar_neg, cScalar_one]

private lemma cw_mul_cwi : cw * cwi = 1 := by
  rw [cw, cwi, cScalar_mul, wC_mul_wiC, cScalar_one]

private lemma cw_mul_cw : cw * cw = cI := by
  rw [cw, cI, cScalar_mul, wC_mul_wC]

private lemma cwi_mul_cwi : cwi * cwi = -cI := by
  rw [cwi, cI, cScalar_mul, wiC_mul_wiC, cScalar_neg]

private lemma cwi_eq : cwi = -cI * cw := by
  rw [cwi, cI, cw, ← cScalar_neg, cScalar_mul, ← wiC_eq]

private lemma cw_eq : cw = cI * cwi := by
  rw [cw, cI, cwi, cScalar_mul, ← wC_eq]

private def uP : R := 1 - cI * rX + cI * rY + rX * rY - (1 + cI * rX - cI * rY + rX * rY) * rZi
private def uQ : R := rXi * rYi - cI * rX + cI * rYi * rZ - rZ
private def uR : R := 1 + cI * rX - cI * rYi * rZ - rX * rY * rZ
private def uS : R := 1 + cI * (rX - rXi - rY + rYi) * rZi

private def vP : R := cI * rXi + 1 + rXi * rYi - cI * rYi - (-cI * rXi + 1 + rXi * rYi + cI * rYi) * rZ
private def vQ : R := cI * rXi * rXi * rYi - 1 + rXi * rYi * rZ - cI * rXi * rZ
private def vR : R := -cI * rYi - rX * rYi + rYi * rYi * rZ + cI * rX * rZ
private def vS : R := rZi + cI * (rX - rXi + rYi - rY)

private def unitU : A := quad uP (cw * uQ) (cwi * uR) uS
private def unitV : A := quad vP (cw * vQ) (cwi * vR) vS

/- ### Verification of `unitU * unitV = 1` and `unitV * unitU = 1` -/

private lemma uv_1 :
    uP * vP + (cw * uQ) * σA (cw * vQ) * rX + (cwi * uR) * σB (cwi * vR) * rY + uS * σC vS * rZ = 1 := by
  have hx := rX_mul_rXi; have hy := rY_mul_rYi; have hz := rZ_mul_rZi
  have hi := cI_sq; have hww := cw_mul_cw; have hwii := cwi_mul_cwi
  simp [uP, uQ, uR, uS, vP, vQ, vR, vS]; grind

private lemma uv_2 :
    uP * (cw * vQ) + (cw * uQ) * σA vP + (cwi * uR) * σB vS * (rXi * rZi) + uS * σC (cwi * vR) * rYi = 0 := by
  have hx := rX_mul_rXi; have hy := rY_mul_rYi; have hz := rZ_mul_rZi
  have hi := cI_sq; have hwi := cwi_eq
  simp [uP, uQ, uR, uS, vP, vQ, vR, vS]; grind

private lemma uv_3 :
    uP * (cwi * vR) + (cw * uQ) * σA vS * rX + (cwi * uR) * σB vP + uS * σC (cw * vQ) * (rYi * rZ) = 0 := by
  have hx := rX_mul_rXi; have hy := rY_mul_rYi; have hz := rZ_mul_rZi
  have hi := cI_sq; have hw := cw_eq
  simp [uP, uQ, uR, uS, vP, vQ, vR, vS]; grind

private lemma uv_4 :
    uP * vS + (cw * uQ) * σA (cwi * vR) + (cwi * uR) * σB (cw * vQ) * (rXi * rY * rZi) + uS * σC vP = 0 := by
  have hx := rX_mul_rXi; have hy := rY_mul_rYi; have hz := rZ_mul_rZi
  have hi := cI_sq; have hwwi := cw_mul_cwi
  simp [uP, uQ, uR, uS, vP, vQ, vR, vS]; grind

private lemma vu_1 :
    vP * uP + (cw * vQ) * σA (cw * uQ) * rX + (cwi * vR) * σB (cwi * uR) * rY + vS * σC uS * rZ = 1 := by
  have hx := rX_mul_rXi; have hy := rY_mul_rYi; have hz := rZ_mul_rZi
  have hi := cI_sq; have hww := cw_mul_cw; have hwii := cwi_mul_cwi
  simp [uP, uQ, uR, uS, vP, vQ, vR, vS]; grind

private lemma vu_2 :
    vP * (cw * uQ) + (cw * vQ) * σA uP + (cwi * vR) * σB uS * (rXi * rZi) + vS * σC (cwi * uR) * rYi = 0 := by
  have hx := rX_mul_rXi; have hy := rY_mul_rYi; have hz := rZ_mul_rZi
  have hi := cI_sq; have hwi := cwi_eq
  simp [uP, uQ, uR, uS, vP, vQ, vR, vS]; grind

private lemma vu_3 :
    vP * (cwi * uR) + (cw * vQ) * σA uS * rX + (cwi * vR) * σB uP + vS * σC (cw * uQ) * (rYi * rZ) = 0 := by
  have hx := rX_mul_rXi; have hy := rY_mul_rYi; have hz := rZ_mul_rZi
  have hi := cI_sq; have hw := cw_eq
  simp [uP, uQ, uR, uS, vP, vQ, vR, vS]; grind

private lemma vu_4 :
    vP * uS + (cw * vQ) * σA (cwi * uR) + (cwi * vR) * σB (cw * uQ) * (rXi * rY * rZi) + vS * σC uP = 0 := by
  have hx := rX_mul_rXi; have hy := rY_mul_rYi; have hz := rZ_mul_rZi
  have hi := cI_sq; have hwwi := cw_mul_cwi
  simp [uP, uQ, uR, uS, vP, vQ, vR, vS]; grind

private lemma unitU_mul_unitV : unitU * unitV = 1 := by
  rw [unitU, unitV, quad_mul, uv_1, uv_2, uv_3, uv_4, quad_one]

private lemma unitV_mul_unitU : unitV * unitU = 1 := by
  rw [unitU, unitV, quad_mul, vu_1, vu_2, vu_3, vu_4, quad_one]

/- ### Non-triviality via the crystallographic action on `ℤ³` -/

private def actA : Equiv.Perm (ℤ × ℤ × ℤ) where
  toFun v := (v.1 + 1, -v.2.1, -v.2.2)
  invFun v := (v.1 - 1, -v.2.1, -v.2.2)
  left_inv v := by rcases v with ⟨x, y, z⟩; simp
  right_inv v := by rcases v with ⟨x, y, z⟩; simp

private def actB : Equiv.Perm (ℤ × ℤ × ℤ) where
  toFun v := (-v.1, v.2.1 + 1, 1 - v.2.2)
  invFun v := (-v.1, v.2.1 - 1, 1 - v.2.2)
  left_inv v := by rcases v with ⟨x, y, z⟩; simp
  right_inv v := by rcases v with ⟨x, y, z⟩; simp

private def φ : P →* Equiv.Perm (ℤ × ℤ × ℤ) :=
  PresentedGroup.toGroup (f := fun i : Fin 2 => if i = 0 then actA else actB) (by
    intro r hr
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hr
    rcases hr with rfl | rfl
    · simp only [map_mul, map_inv, FreeGroup.lift_apply_of]
      ext ⟨x, y, z⟩ <;> (simp [actA, actB, show (1 : Fin 2) ≠ 0 by decide]; try omega)
    · simp only [map_mul, map_inv, FreeGroup.lift_apply_of]
      ext ⟨x, y, z⟩ <;> (simp [actA, actB, show (1 : Fin 2) ≠ 0 by decide]; try omega))

private lemma φ_gA : φ gA = actA := by
  simp [φ, gA, PresentedGroup.toGroup.of]

private lemma φ_gB : φ gB = actB := by
  simp [φ, gB, PresentedGroup.toGroup.of]

private lemma φ_gX_apply (v : ℤ × ℤ × ℤ) : φ gX v = (v.1 + 2, v.2.1, v.2.2) := by
  rcases v with ⟨x, y, z⟩
  simp [gX, map_mul, φ_gA, actA]
  omega

private lemma φ_gY_apply (v : ℤ × ℤ × ℤ) : φ gY v = (v.1, v.2.1 + 2, v.2.2) := by
  rcases v with ⟨x, y, z⟩
  simp [gY, map_mul, φ_gB, actB]
  omega

private lemma φ_gAB_apply (v : ℤ × ℤ × ℤ) : φ gAB v = (1 - v.1, -1 - v.2.1, v.2.2 - 1) := by
  rcases v with ⟨x, y, z⟩
  simp [gAB, map_mul, φ_gA, φ_gB, actA, actB]
  omega

private lemma φ_gZ_apply (v : ℤ × ℤ × ℤ) : φ gZ v = (v.1, v.2.1, v.2.2 - 2) := by
  rcases v with ⟨x, y, z⟩
  simp [gZ, map_mul, φ_gAB_apply]
  omega

private lemma perm_apply_inv (f : Equiv.Perm (ℤ × ℤ × ℤ)) (w : ℤ × ℤ × ℤ) : f (f⁻¹ w) = w := by
  change (f * f⁻¹) w = w
  rw [mul_inv_cancel]; rfl

private lemma φ_gX_zpow (k : ℤ) (v : ℤ × ℤ × ℤ) :
    (φ gX ^ k) v = (v.1 + 2 * k, v.2.1, v.2.2) := by
  induction k using Int.induction_on generalizing v with
  | zero => rcases v with ⟨x, y, z⟩; simp
  | succ n ih =>
    have h1 : (φ gX ^ ((n : ℤ) + 1)) v = φ gX ((φ gX ^ (n : ℤ)) v) := by
      rw [add_comm, zpow_one_add]; rfl
    rw [h1, ih, φ_gX_apply]
    exact Prod.ext (by dsimp; omega) (Prod.ext rfl rfl)
  | pred n ih =>
    have hinv : ∀ w : ℤ × ℤ × ℤ, (φ gX)⁻¹ w = (w.1 - 2, w.2.1, w.2.2) := by
      intro w; apply (φ gX).injective
      rw [perm_apply_inv, φ_gX_apply]; rcases w with ⟨x, y, z⟩
      exact Prod.ext (by dsimp; omega) (Prod.ext rfl rfl)
    have h1 : (φ gX ^ (-(n : ℤ) - 1)) v = (φ gX)⁻¹ ((φ gX ^ (-(n : ℤ))) v) := by
      rw [sub_eq_add_neg, add_comm, zpow_add, zpow_neg_one]; rfl
    rw [h1, ih, hinv]
    exact Prod.ext (by dsimp; omega) (Prod.ext rfl rfl)

private lemma φ_gY_zpow (k : ℤ) (v : ℤ × ℤ × ℤ) :
    (φ gY ^ k) v = (v.1, v.2.1 + 2 * k, v.2.2) := by
  induction k using Int.induction_on generalizing v with
  | zero => rcases v with ⟨x, y, z⟩; simp
  | succ n ih =>
    have h1 : (φ gY ^ ((n : ℤ) + 1)) v = φ gY ((φ gY ^ (n : ℤ)) v) := by
      rw [add_comm, zpow_one_add]; rfl
    rw [h1, ih, φ_gY_apply]
    exact Prod.ext rfl (Prod.ext (by dsimp; omega) rfl)
  | pred n ih =>
    have hinv : ∀ w : ℤ × ℤ × ℤ, (φ gY)⁻¹ w = (w.1, w.2.1 - 2, w.2.2) := by
      intro w; apply (φ gY).injective
      rw [perm_apply_inv, φ_gY_apply]; rcases w with ⟨x, y, z⟩
      exact Prod.ext rfl (Prod.ext (by dsimp; omega) rfl)
    have h1 : (φ gY ^ (-(n : ℤ) - 1)) v = (φ gY)⁻¹ ((φ gY ^ (-(n : ℤ))) v) := by
      rw [sub_eq_add_neg, add_comm, zpow_add, zpow_neg_one]; rfl
    rw [h1, ih, hinv]
    exact Prod.ext rfl (Prod.ext (by dsimp; omega) rfl)

private lemma φ_gZ_zpow (k : ℤ) (v : ℤ × ℤ × ℤ) :
    (φ gZ ^ k) v = (v.1, v.2.1, v.2.2 - 2 * k) := by
  induction k using Int.induction_on generalizing v with
  | zero => rcases v with ⟨x, y, z⟩; simp
  | succ n ih =>
    have h1 : (φ gZ ^ ((n : ℤ) + 1)) v = φ gZ ((φ gZ ^ (n : ℤ)) v) := by
      rw [add_comm, zpow_one_add]; rfl
    rw [h1, ih, φ_gZ_apply]
    exact Prod.ext rfl (Prod.ext rfl (by dsimp; omega))
  | pred n ih =>
    have hinv : ∀ w : ℤ × ℤ × ℤ, (φ gZ)⁻¹ w = (w.1, w.2.1, w.2.2 + 2) := by
      intro w; apply (φ gZ).injective
      rw [perm_apply_inv, φ_gZ_apply]; rcases w with ⟨x, y, z⟩
      exact Prod.ext rfl (Prod.ext rfl (by dsimp; omega))
    have h1 : (φ gZ ^ (-(n : ℤ) - 1)) v = (φ gZ)⁻¹ ((φ gZ ^ (-(n : ℤ))) v) := by
      rw [sub_eq_add_neg, add_comm, zpow_add, zpow_neg_one]; rfl
    rw [h1, ih, hinv]
    exact Prod.ext rfl (Prod.ext rfl (by dsimp; omega))

private lemma φ_ι_apply (i j k : ℤ) (v : ℤ × ℤ × ℤ) :
    φ (ι (mkN i j k)) v = (v.1 + 2 * i, v.2.1 + 2 * j, v.2.2 - 2 * k) := by
  change (φ (gX ^ i * gY ^ j * gZ ^ k)) v = _
  simp only [map_mul, map_zpow, Equiv.Perm.mul_apply, φ_gX_zpow, φ_gY_zpow, φ_gZ_zpow]

private lemma φ_ι_injective : Function.Injective (fun n : N => φ (ι n)) := by
  rintro ⟨i₁, j₁, k₁⟩ ⟨i₂, j₂, k₂⟩ h
  have h0 := congr_arg (fun f : Equiv.Perm (ℤ × ℤ × ℤ) => f (0, 0, 0)) h
  change φ (ι (mkN i₁ j₁ k₁)) (0, 0, 0) = φ (ι (mkN i₂ j₂ k₂)) (0, 0, 0) at h0
  rw [φ_ι_apply, φ_ι_apply] at h0
  simp only [Prod.mk.injEq] at h0
  change mkN i₁ j₁ k₁ = mkN i₂ j₂ k₂
  congr 1 <;> omega

private def linear_diff (f : Equiv.Perm (ℤ × ℤ × ℤ)) : ℤ × ℤ × ℤ :=
  let a := f (1, 1, 1); let b := f (0, 0, 0)
  (a.1 - b.1, a.2.1 - b.2.1, a.2.2 - b.2.2)

private lemma diff_φ_ι (n : N) : linear_diff (φ (ι n)) = (1, 1, 1) := by
  rcases n with ⟨i, j, k⟩
  change linear_diff (φ (ι (mkN i j k))) = (1, 1, 1)
  simp only [linear_diff, φ_ι_apply]
  exact Prod.ext (by dsimp; omega) (Prod.ext (by dsimp; omega) (by dsimp; omega))

private lemma diff_φ_ι_gA (n : N) : linear_diff (φ (ι n * gA)) = (1, -1, -1) := by
  rcases n with ⟨i, j, k⟩
  change linear_diff (φ (ι (mkN i j k) * gA)) = (1, -1, -1)
  simp [linear_diff, map_mul, φ_gA, actA, φ_ι_apply]

private lemma diff_φ_ι_gB (n : N) : linear_diff (φ (ι n * gB)) = (-1, 1, -1) := by
  rcases n with ⟨i, j, k⟩
  change linear_diff (φ (ι (mkN i j k) * gB)) = (-1, 1, -1)
  simp [linear_diff, map_mul, φ_gB, actB, φ_ι_apply]; omega

private lemma diff_φ_ι_gAB (n : N) : linear_diff (φ (ι n * gAB)) = (-1, -1, 1) := by
  rcases n with ⟨i, j, k⟩
  change linear_diff (φ (ι (mkN i j k) * gAB)) = (-1, -1, 1)
  simp [linear_diff, map_mul, φ_gAB_apply, φ_ι_apply]; omega

private lemma mapDomain_φ_vanish (f : R) (g : P) (M : Equiv.Perm (ℤ × ℤ × ℤ))
    (hne : ∀ n : N, φ (ι n * g) ≠ M) :
    (MonoidAlgebra.mapDomainRingHom ℂ φ (embed f * MonoidAlgebra.single g 1)).coeff M = 0 := by
  classical
  refine MonoidAlgebra.induction_linear f ?_ ?_ ?_
  · simp
  · intro f₁ f₂ h₁ h₂
    simp only [map_add, add_mul, MonoidAlgebra.coeff_add, Finsupp.add_apply, h₁, h₂, add_zero]
  · intro n c
    rw [embed_single, MonoidAlgebra.single_mul_single, mul_one]
    simp only [MonoidAlgebra.mapDomainRingHom_apply, MonoidAlgebra.mapDomain_single,
      MonoidAlgebra.coeff_single, Finsupp.single_apply, if_neg (hne n)]

private lemma mapDomain_φ_embed_mul_eAB (f : R) (n₀ : N) :
    (MonoidAlgebra.mapDomainRingHom ℂ φ (embed f * eAB)).coeff (φ (ι n₀ * gAB)) = f.coeff n₀ := by
  classical
  have hinj : Function.Injective (fun n : N => φ (ι n * gAB)) := by
    intro n₁ n₂ h
    simp only [map_mul] at h
    exact φ_ι_injective (mul_right_cancel h)
  refine MonoidAlgebra.induction_linear f ?_ ?_ ?_
  · simp
  · intro f₁ f₂ h₁ h₂
    simp only [map_add, add_mul, MonoidAlgebra.coeff_add, Finsupp.add_apply, h₁, h₂]
  · intro n c
    rw [embed_single, eAB, MonoidAlgebra.single_mul_single, mul_one]
    simp only [MonoidAlgebra.mapDomainRingHom_apply, MonoidAlgebra.mapDomain_single,
      MonoidAlgebra.coeff_single, Finsupp.single_apply, hinj.eq_iff]

private lemma uS_expanded :
    uS = MonoidAlgebra.single (mkN 0 0 0) 1 +
         MonoidAlgebra.single (mkN 1 0 (-1)) Complex.I +
         MonoidAlgebra.single (mkN (-1) 0 (-1)) (-Complex.I) +
         MonoidAlgebra.single (mkN 0 1 (-1)) (-Complex.I) +
         MonoidAlgebra.single (mkN 0 (-1) (-1)) Complex.I := by
  unfold uS cI cScalar rX rXi rY rYi rZi
  have h1 : (1 : R) = MonoidAlgebra.single (mkN 0 0 0) 1 := by simp [mkN_one, MonoidAlgebra.one_def]
  rw [h1]
  simp only [mul_add, mul_sub, add_mul, sub_mul, MonoidAlgebra.single_mul_single,
    mkN_mul, one_mul, mul_one]
  norm_num
  abel

private lemma uS_coeff_0 : uS.coeff (mkN 0 0 0) = 1 := by
  rw [uS_expanded]
  simp [MonoidAlgebra.coeff_add, MonoidAlgebra.coeff_single, mkN]

private lemma uS_coeff_1 : uS.coeff (mkN 1 0 (-1)) = Complex.I := by
  rw [uS_expanded]
  simp [MonoidAlgebra.coeff_add, MonoidAlgebra.coeff_single, mkN]

private lemma unitU_not_trivial : ¬ IsTrivialUnit unitU := by
  classical
  rintro ⟨k, g, hg⟩
  let Ψ := MonoidAlgebra.mapDomainRingHom ℂ φ
  have hΨ_eval : ∀ n₀ : N, (Ψ unitU).coeff (φ (ι n₀ * gAB)) = uS.coeff n₀ := by
    intro n₀
    have hM := diff_φ_ι_gAB n₀
    have hP0 : (Ψ (embed uP)).coeff (φ (ι n₀ * gAB)) = 0 := by
      have h := mapDomain_φ_vanish uP 1 (φ (ι n₀ * gAB)) fun n heq => by
        rw [mul_one] at heq
        have h1 := diff_φ_ι n
        rw [heq, hM] at h1
        norm_num at h1
      rw [← MonoidAlgebra.one_def, mul_one] at h
      exact h
    have hQ0 : (Ψ (embed (cw * uQ) * eA)).coeff (φ (ι n₀ * gAB)) = 0 :=
      mapDomain_φ_vanish (cw * uQ) gA (φ (ι n₀ * gAB)) fun n heq => by
        have h1 := diff_φ_ι_gA n; rw [heq, hM] at h1; norm_num at h1
    have hR0 : (Ψ (embed (cwi * uR) * eB)).coeff (φ (ι n₀ * gAB)) = 0 :=
      mapDomain_φ_vanish (cwi * uR) gB (φ (ι n₀ * gAB)) fun n heq => by
        have h1 := diff_φ_ι_gB n; rw [heq, hM] at h1; norm_num at h1
    have hS := mapDomain_φ_embed_mul_eAB uS n₀
    simp only [unitU, quad, Ψ, map_add, MonoidAlgebra.coeff_add, Finsupp.add_apply]
    rw [hP0, hQ0, hR0, hS]
    ring
  have h1 : (Ψ unitU).coeff (φ (ι (mkN 0 0 0) * gAB)) = 1 := by
    rw [hΨ_eval, uS_coeff_0]
  have h2 : (Ψ unitU).coeff (φ (ι (mkN 1 0 (-1)) * gAB)) = Complex.I := by
    rw [hΨ_eval, uS_coeff_1]
  have htriv : Ψ unitU = MonoidAlgebra.single (φ g) (k : ℂ) := by
    rw [hg]; simp [Ψ]
  rw [htriv, MonoidAlgebra.coeff_single, Finsupp.single_apply] at h1 h2
  have heq1 : φ g = φ (ι (mkN 0 0 0) * gAB) := by
    by_contra hne
    rw [if_neg hne] at h1
    exact zero_ne_one h1
  have heq2 : φ g = φ (ι (mkN 1 0 (-1)) * gAB) := by
    by_contra hne
    rw [if_neg hne] at h2
    exact Complex.I_ne_zero h2.symm
  have hsame : φ (ι (mkN 0 0 0) * gAB) = φ (ι (mkN 1 0 (-1)) * gAB) := heq1.symm.trans heq2
  simp only [map_mul] at hsame
  have hn_eq : mkN 0 0 0 = mkN 1 0 (-1) := φ_ι_injective (mul_right_cancel hsame)
  have hadd := congr_arg Multiplicative.toAdd hn_eq
  simp [mkN] at hadd

end

end KaplanskyUnitComplex

open Kaplansky KaplanskyUnitComplex

theorem kaplansky_counterexamples_ii_pin : type_of% @Kaplansky.UnitConjecture.counterexamples.ii :=
  ⟨⟨unitU, unitV, unitU_mul_unitV, unitV_mul_unitU⟩, unitU_not_trivial⟩

end TransplantCounterexamplesII

/-! ## Assembly — the FC file's own proof term for
`Kaplansky.counter_unit_conjecture` (FC lines 140–142), with the three
dependency references replaced by the transplanted pins above. -/

theorem kaplansky_counter_unit_conjecture_pin : type_of% @Kaplansky.counter_unit_conjecture :=
  ⟨Kaplansky.PromislowGroup, _, kaplansky_promislow_torsionfree_pin, fun p hp ↦
    hp.by_cases (by rintro rfl; exact ⟨ℂ, _, inferInstance, kaplansky_counterexamples_ii_pin⟩)
      fun h ↦ have := Fact.mk h; ⟨ZMod p, _, inferInstance, kaplansky_counterexamples_i_pin p⟩⟩

/-! ## Weak specialization — the FC file's own proof term for
`Kaplansky.counter_unit_conjecture_weak` (FC lines 150–151), with the
reference to `counter_unit_conjecture` replaced by the pin above
(`kaplansky_counter_unit_conjecture_pin`). The statement is pinned by
`type_of%` against the imported FC declaration itself — no statement is
re-declared. -/

theorem OMA.solution : type_of% @Kaplansky.counter_unit_conjecture_weak :=
  fun p hp ↦
    have ⟨G, _, _, hG⟩ := kaplansky_counter_unit_conjecture_pin
    ⟨G, _, ‹_›, hG p hp⟩
