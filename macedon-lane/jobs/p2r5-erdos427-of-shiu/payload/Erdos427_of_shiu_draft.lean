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

public import FormalConjectures.ErdosProblems.«427»

/-!
# Erdős Problem 427 — conditional on Shiu's theorem, draft for
`Erdos427.erdos_427.variants.of_shiu` (P2R5-50)

*References:*
- [erdosproblems.com/427](https://www.erdosproblems.com/427)
- [Sh00] Shiu, D. K. L., _Strings of congruent primes_. J. London Math. Soc. (2) (2000), 359-373.

DRAFT — agent-produced formalization of a published result; no discovery
credit is claimed. The statement of `erdos_427.variants.of_shiu` is NOT
re-declared here: it is pinned by `type_of%
@Erdos427.erdos_427.variants.of_shiu` against the imported FC declaration
itself (`FormalConjectures/ErdosProblems/427.lean`, vendored FC snapshot
pin 9097e2f90e66d2f6244209cb1c07f7120d17ec53, file md5
e567b97fde1865eec195266efb741163, sha256
cb8da4a5f81e837e4bb810feaa429e19203a97161418633b7efceb7e4923f94f, 114
lines; the target segment is FC lines 83–112 — docstring 83–85,
attribute 86, statement 87, proof 88–112; segment sha256
e969b38b85be422af33ca72af603b202b145b67d8803c2804cb4c7de2b2fdd35).
The proof body below is ported verbatim from FC lines 88–112
(script-spliced, diff-verified byte-identical; proof-body sha256
5e8ab477b5967b86f83c067a01ec3aa56ac12eb34e0dee844fb4aa392a402c6d),
preceded by a single added line `intro H`: the FC theorem takes the
explicit hypothesis `(H : ShiuTheorem)`, which becomes part of the pinned
`type_of%` type, so the draft discharges it first and the goal is then
exactly `erdos427`, as in the FC file.

Proof route (as recorded in the FC file; Cedric Pilatte's observation that
a positive solution to Erdős Problem 427 follows from Shiu's theorem):
given `n` and `d ≠ 0`, apply Shiu's theorem with `k = d`, `a = 1`, `q = d`
to get infinitely many blocks of `d` consecutive primes all `≡ 1 [MOD d]`,
and pick such a block starting at `m > n`. Let `S` be the sum of the primes
before `m` and `j = d - S % d`; take `k = m - n + j` primes. Split the sum
at `m` (`Finset.sum_Ico_consecutive`); the `j` primes in the block are each
`≡ 1 [MOD d]`, so their sum is `≡ j [MOD d]`; the total is `≡ S + j ≡ 0
[MOD d]` (case split on whether `S % d = 0`). The only in-file dependencies
are the definitions `Erdos427.erdos427` (FC lines 37–41, sorry-free) and
`Erdos427.ShiuTheorem` (FC lines 50–51, sorry-free), used from the imported
FC module exactly as the FC proof does; closure is 1 node, depth 0 per the
round-5 scan.

Native-code audit: zero `native` occurrences in the whole FC file and zero
`decide` tokens in the whole file — no `native_decide`, no `decide +native`
— so no `Lean.ofReduceBool` is expected in the axiom closure of
`OMA.solution`, and no AUDIT-FLAG applies to this item. (If it nevertheless
appears in the audit log, the verdict is AUDIT-FLAG, not a clean PASS, per
the P2R4-02 discipline.)

Sibling note: the same FC file's sibling declarations
`Erdos427.erdos_427.variants.shiu` (FC lines 64–65) and
`Erdos427.erdos_427` (FC lines 79–80) still carry placeholder proof bodies
(`sorry`, FC lines 65 and 80 — the file's only `sorry` tokens). Neither is
a dependency of this target: `of_shiu` takes `ShiuTheorem` as a hypothesis
(a definition, not the sorry'd `variants.shiu` theorem) and concludes
`erdos427` (a definition). Consequently the queue wrapper builds the FC
module with a plain `lake build` (NOT `--wfail`): the build is expected to
exit 0 while emitting sorry warnings for the two sibling declarations only;
those warnings are not part of this draft, and `OMA.solution` does not
transitively depend on either placeholder, so no `sorryAx` is expected in
its axiom closure. Note the sibling `variants.shiu` is separately occupied
in the OMA tree by a reduction
(`reductions/Erdos427.erdos_427.variants.shiu.R1.lean`) and a step proof
(`proofs/Erdos427.erdos_427.variants.shiu.R1.H2.lean`) — a different target
from `variants.of_shiu`, adjudicated a non-hit in the fresh screen.

Compile note: this draft imports the FC module, so the queue wrapper first
builds that module (`lake build
'FormalConjectures.ErdosProblems.«427»'`, plain build — not `--wfail`). No
`427` olean exists yet in the vendored tree, so the module build is
required, not optional.

AI disclosure: this draft was produced by an AI agent (Bucephalus fleet, Muse)
under the program's standing rules. The proof is a port of the complete proof
already present in the FC file, not a new mathematical result.
-/

@[expose] public section

/-- Erdős Problem 427, conditional on Shiu's theorem: for every `n` and
`d ≠ 0` there is a `k ≠ 0` with `d` dividing the sum of the `k` primes
starting at `p_n`. (Cedric Pilatte's observation; Shiu's theorem carried
as the hypothesis `H`.) -/
theorem OMA.solution : type_of% @Erdos427.erdos_427.variants.of_shiu := by
  intro H
  intro n d hd
  obtain ⟨m, hm, hnm⟩ := (H d 1 d (by omega) (by omega) (by simp)).exists_gt n
  have hp : ∀ i < d, (m + i).nth Nat.Prime ≡ 1 [MOD d] := fun i hi =>
    hm _ (Finset.mem_image.2 ⟨m + i, Finset.mem_Ico.2 ⟨by omega, by omega⟩, rfl⟩)
  set S := ∑ i ∈ Finset.Ico n m, i.nth Nat.Prime
  set j := d - S % d with hj
  have hS := Nat.mod_lt S (by omega : 0 < d)
  refine ⟨m - n + j, by omega, ?_⟩
  have hsplit : ∑ i ∈ Finset.Ico n (n + (m - n + j)), i.nth Nat.Prime =
      S + ∑ i ∈ Finset.range j, (m + i).nth Nat.Prime := by
    rw [show n + (m - n + j) = m + j by omega,
      ← Finset.sum_Ico_consecutive _ hnm.le (by omega : m ≤ m + j)]
    congr 1
    rw [Finset.sum_Ico_eq_sum_range, show m + j - m = j by omega]
  have hmod : ∑ i ∈ Finset.range j, (m + i).nth Nat.Prime ≡ j [MOD d] := by
    calc ∑ i ∈ Finset.range j, (m + i).nth Nat.Prime
        ≡ ∑ i ∈ Finset.range j, 1 [MOD d] :=
          Nat.ModEq.sum fun i hi => hp i (by have := Finset.mem_range.1 hi; omega)
      _ = j := by simp
  rw [hsplit, Nat.dvd_iff_mod_eq_zero, Nat.add_mod, hmod]
  rcases Nat.eq_zero_or_pos (S % d) with h | h
  · rw [hj, h, Nat.sub_zero, Nat.mod_self]
    simp
  · rw [Nat.mod_eq_of_lt (by omega : j < d), hj, show S % d + (d - S % d) = d by omega,
      Nat.mod_self]
