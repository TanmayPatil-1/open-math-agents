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

public import FormalConjecturesUtil

/-!
# Green's Open Problem 24 — draft for `Green24.variants.upper_trivial` (P2R2-13)

DRAFT — agent-produced formalization (Bucephalus / Macedon fleet, Muse);
no discovery credit is claimed. The definition `max013AffineTranslates`
and the statement + proof of `Green24.variants.upper_trivial` below are
byte-identical to `FormalConjectures/GreensOpenProblems/24.lean`
(vendored FC snapshot, file md5 8f4248ca575bc4a5ff6bb96aa0998ab6).

Attribution (exactly as recorded in the FC file):
- [Green] Ben Green, "100 open problems" (2024), Problem 24.
- [Aa19] Aaronson, James. "Maximising the number of solutions to a linear
  equation in a set of integers." Bulletin of the London Mathematical
  Society 51.4 (2019): 577-594. The bound ported here is the trivial
  upper bound $n^2$ from [Aa19] p.577 (non asymptotic). The asymptotic
  bounds (1.2) in [Aa19] and the conjectured $(1/3 + o(1)) n^2$ constant
  are separate declarations in the FC file (`upper_HL`, `lower_HL`,
  `conjecture`) and are NOT claimed here.

The proof below is the FC file's own proof, ported verbatim: the set of
attainable counts is nonempty (witnessed by `A = {0, …, n-1}`) and every
attainable count is the cardinality of a filtered subset of `A ×ˢ A`,
hence at most `n * n = n ^ 2` by `csSup_le` + `Finset.card_filter_le` +
`Finset.card_product`. Elementary counting only; no helper ports
alongside — the proof is self-contained modulo the `FormalConjecturesUtil`
API.

Value note: two in-tree proof files already cite this bound as an FC
import (`proofs/Green24.variants.lower_HL.lean` and
`proofs/Green24.variants.conjecture.R1.H2.lean`, both sorry-free); this
port makes it a proved OMA-tree declaration. Those citations are *uses*,
not occupancy — see `CHECKPOINT.md` for the staffing-time re-screen.
-/

@[expose] public section

open Filter

namespace Green24

/--
The maximum number of $\lbrace 0,1,3 \rbrace$ affine translates that a set of size $n$ can
contain.
-/
noncomputable def max013AffineTranslates (n : ℕ) : ℕ :=
  sSup { k |
    ∃ A : Finset ℤ,
      A.card = n ∧
      -- Iterate over (x,y) = (a, a + d) in A × A (x ≠ y), and check if a + 3d = x + 3(y - x) ∈ A
      k = ((A ×ˢ A).filter (fun (x, y) ↦ x ≠ y ∧ x + 3 * (y - x) ∈ A)).card
  }

namespace variants

/-- From [Aa19] p.577: the trivial upper bound is $n^2$ (non asymptotic). -/
@[category research solved, AMS 5 11]
theorem upper_trivial {n : ℕ} : max013AffineTranslates n ≤ n ^ 2 := by
  apply csSup_le
  · exact ⟨_, ⟨(Finset.range n).image Int.ofNat, by
      rw [Finset.card_image_of_injective _ Int.ofNat_injective, Finset.card_range], rfl⟩⟩
  · rintro k ⟨A, hA, rfl⟩
    apply le_trans (Finset.card_filter_le _ _)
    rw [Finset.card_product, hA, pow_two]

end variants

end Green24
