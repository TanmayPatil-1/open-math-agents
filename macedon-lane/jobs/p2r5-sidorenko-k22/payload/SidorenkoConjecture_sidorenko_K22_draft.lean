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

public import FormalConjectures.Wikipedia.SidorenkoConjecture

/-!
# Sidorenko's conjecture — the `K_{2,2}` case, draft for `sidorenko_K22` (P2R5-66)

*References:*
* [Wikipedia](https://en.wikipedia.org/wiki/Sidorenko%27s_conjecture)
* [Si93] Sidorenko, A. (1993). "A correlation inequality for bipartite graphs."
  *Graphs Combin.* 9, pp. 201–204.

DRAFT — agent-produced formalization of a published result; no discovery
credit is claimed. The statement of `sidorenko_K22` is NOT re-declared
here: it is pinned by `type_of% @SidorenkoConjecture.sidorenko_K22`
against the imported FC declaration itself
(`FormalConjectures/Wikipedia/SidorenkoConjecture.lean`, vendored FC
snapshot pin 9097e2f90e66d2f6244209cb1c07f7120d17ec53, file md5
1dbb12f53a7ad67062fce91521797a03, sha256
53f97833a68b309627755d494f95dec3369204ac51b79f4dd363ad47d1ff93e9, 1,030
lines; the `sidorenko_K22` segment is FC lines 512–650 — docstring
512–533, attribute 534, statement 535–539, proof 540–643; segment
sha256 ce2f3f28256a312c3b5dad5b3a4b8760db97da9afff50da42a53fb3d9f60ccae,
6,968 chars; statement sha256
5bc259b7d89b357598e4f35b3382b9e9456511ed6428c409d77bb97a56565e7c).
The proof body below is ported verbatim from FC lines 540–643
(script-spliced, diff-verified byte-identical; proof-body sha256
4cdbc983903bfc2e375a6c22db0313325be26ec18c3e1932b9b75714b17ddb26,
5,389 chars).

Proof route (as recorded in the FC file): with `d(a) := G.degree a`,
`homCount(K_2, G) = ∑_a d(a)` (handshaking) and
`homCount(K_{2,2}, G) = ∑_{b₀, b₁} |N(b₀) ∩ N(b₁)|²`; swapping sums
gives `∑_{b₀, b₁} |N(b₀) ∩ N(b₁)| = ∑_a d(a)²`, and two applications
of discrete Cauchy–Schwarz (`Finset.sum_mul_sq_le_sq_mul_sq`) chain to
`(∑_a d(a))⁴ ≤ |W|⁴ · homCount(K_{2,2}, G)`; dividing by `|W|^8`
yields `t(K_2, G)^4 ≤ t(K_{2,2}, G)`. The empty-vertex-type case is
dispatched first (`homDensity = 0` on both sides).

In-file helpers (DISC-SCAN5 closure: 5 nodes, depth 1, CLEAN — the
target plus four public lemmas in `namespace SidorenkoConjecture`,
all in the same FC file, all sorry-free): `edgeCount_completeBipartiteGraph_fin_two`
(FC line 266, `e(K_{2,2}) = 4`), `homCount_completeGraph_fin_two_eq_two_mul_card_edgeFinset`
(FC line 315), `homCount_completeBipartiteGraph_fin_two_eq_sum_inter_sq`
(FC line 363), `sum_inter_card_eq_sum_degree_sq` (FC line 452).
Union span FC lines 260–510, comment-stripped: 0 `sorry` / `admit` /
`native` tokens. The draft opens `SidorenkoConjecture` (in addition to
`Finset SimpleGraph`, as in the FC file) so the ported body resolves
these four helper names unqualified, exactly as in the FC file; and it
carries `open scoped Classical in` on the theorem, mirroring FC line
511, because the proof's `by_cases hW : IsEmpty W` needs the
classical decidability instance. `homDensity` / `homCount` are
`SimpleGraph.homDensity` / `SimpleGraph.homCount`, resolved via
`open SimpleGraph`.

Helper / native-code audit (P2R4-02 discipline): the target segment
(FC lines 512–650, comment-stripped) contains 0 `sorry` / `admit` /
`native_decide` / `decide +native` tokens, and the WHOLE FC file
(comment-stripped, nesting-aware strip) contains 0 `native` tokens —
no AUDIT-FLAG applies; `Lean.ofReduceBool` is NOT expected in the
axiom closure of `OMA.solution` (if it nevertheless appears, the
verdict is AUDIT-FLAG, not clean PASS). Note: the proof uses kernel
`decide` three times (finite `Fintype.card` facts) — plain `decide`,
not `native_decide`, so it does not by itself introduce
`Lean.ofReduceBool`.

SIBLING-SORRY NOTE (read before judging the module build): the FC file
contains 13 `sorry` tokens (comment-stripped) — raw lines 78, 98, 112,
124, 137, 160, 179, 198, 234 (the `sidorenko_conjecture` /
graphon / tournament sibling declarations), 762 (`sidorenko_tree`),
783, 801, 820 (the `sidorenko_conjecture.variants.*` declarations).
NONE is in the `sidorenko_K22` segment and none is a dependency of
`sidorenko_K22` or of its four helpers, so none contributes sorryAx to
`OMA.solution`; the wrapper's plain module build is expected to exit 0
while emitting "declaration uses 'sorry'" warnings for those siblings
only — those warnings are expected and are not part of this draft; the
axiom-audit line is the decisive check.

DISTINCT-ITEM NOTE: `contribution-lane/work-p2-sidorenko/` pins a
DIFFERENT declaration (`SidorenkoConjecture.sidorenko_tree`, FC line
737; arbitrary tree pattern graph with a tree hypothesis) and
`contribution-lane/work-p2-sidorenko-k2/` pins `SidorenkoConjecture.sidorenko_K2`
(FC line 249; pattern graph fixed to `completeGraph (Fin 2)`, edge count
1). `sidorenko_K22` (FC line 535) is a third, different declaration:
the pattern graph is `completeBipartiteGraph (Fin 2) (Fin 2)` with edge
count 4. Note the prefix trap: `sidorenko_K2` is a string prefix of
`sidorenko_K22` — the duplicate screen was run on the FULL identifier
`sidorenko_K22` (see CHECKPOINT.md §1). Neither sibling item occupies
this target.

Compile note: this draft imports the FC module, so the queue wrapper
first builds that module (`lake build
'FormalConjectures.Wikipedia.SidorenkoConjecture'`, plain build — not
`--wfail`, per the sibling-sorry note above). No
`SidorenkoConjecture.olean` exists yet in the vendored tree, so the
module build is required, not optional.

AI disclosure: this draft was produced by an AI agent (Bucephalus fleet, Muse)
under the program's standing rules. The proof is a port of the complete proof
already present in the FC file, not a new mathematical result.
-/

@[expose] public section

open Finset SimpleGraph SidorenkoConjecture

/--
**Case `H = K_{2,2}` (four-cycle, also called `C_4`): Sidorenko's conjecture holds, by
Cauchy–Schwarz.**

The textbook statement at `H = K_{2,2}` is
`t(K_2, G)^{e(K_{2,2})} = t(K_2, G)^4 ≤ t(K_{2,2}, G)`.

Write `d(a) := G.degree a`. Then `homCount(K_2, G) = ∑_a d(a)` (handshaking)
and `homCount(K_{2,2}, G) = ∑_{b₀, b₁} |N(b₀) ∩ N(b₁)|²`; swapping sums gives
`∑_{b₀, b₁} |N(b₀) ∩ N(b₁)| = ∑_a d(a)²`, and two Cauchy–Schwarz steps chain
to `(∑_a d(a))⁴ ≤ |W|⁴ · homCount(K_{2,2}, G)`; dividing by `|W|^8` yields the
claimed density inequality.
-/
open scoped Classical in
theorem OMA.solution : type_of% @SidorenkoConjecture.sidorenko_K22 := by
  -- Unfold `edgeCount` to `4`.
  rw [edgeCount_completeBipartiteGraph_fin_two]
  -- Dispatch the empty-vertex-type case.
  by_cases hW : IsEmpty W
  · -- With `W` empty: `homCount K_2 G = 0` (no functions `Fin 2 → W`), hence `homDensity = 0`.
    -- `homCount K_{2,2} G = 0` as well, but division by `0^4 = 0` still gives `0`.
    simp only [homDensity]
    have hcardW : Fintype.card W = 0 := Fintype.card_eq_zero
    rw [hcardW]
    -- The goal now involves `0 ^ _` in denominators. Both sides reduce to `0`.
    simp only [Fintype.card_fin, pow_succ, pow_zero, one_mul]
    -- Fin 2 has 2 elements, (Fin 2 ⊕ Fin 2) has 4.
    rw [show Fintype.card (Fin 2 ⊕ Fin 2) = 4 by decide]
    norm_num
  -- Now `W` is nonempty.
  have : Nonempty W := not_isEmpty_iff.mp hW
  have hWpos : 0 < (Fintype.card W : ℝ) := by exact_mod_cast Fintype.card_pos
  -- Unfold densities.
  unfold homDensity
  set n : ℕ := Fintype.card W with hn
  have hn_pos : 0 < (n : ℝ) := hWpos
  -- Cardinalities of the two `V` sides of `homDensity`.
  have hFin2 : Fintype.card (Fin 2) = 2 := by decide
  have hFin2sum : Fintype.card (Fin 2 ⊕ Fin 2) = 4 := by decide
  rw [hFin2, hFin2sum]
  -- Notation.
  set N : ℕ := homCount (completeGraph (Fin 2)) G with hN
  set M : ℕ := homCount (completeBipartiteGraph (Fin 2) (Fin 2)) G with hM
  -- Goal: `((N : ℝ) / n^2)^4 ≤ (M : ℝ) / n^4`.
  -- Multiply through by `n^8`: `N^4 * n^0 ≤ M * n^4`... but power combining is tricky.
  -- Instead: express as `N^4 ≤ M * n^4` then divide by `n^8 = (n^2)^4`.
  have h_main : (N : ℝ) ^ 4 ≤ (M : ℝ) * (n : ℝ) ^ 4 := by
    -- Plan:
    -- (1) `N = ∑ a, deg(a)` (from K_2 bijection + handshaking).
    have hN_expand : (N : ℝ) = ∑ a : W, (G.degree a : ℝ) := by
      rw [hN, homCount_completeGraph_fin_two_eq_two_mul_card_edgeFinset]
      rw [← G.sum_degrees_eq_twice_card_edges]
      push_cast; rfl
    -- (2) `M = ∑ (b₀, b₁) : W × W, |N(b₀) ∩ N(b₁)|²` (Hom K_{2,2} decomposition).
    have hM_expand : (M : ℝ) =
        ∑ p : W × W, (((G.neighborFinset p.1) ∩ (G.neighborFinset p.2)).card : ℝ) ^ 2 :=
      homCount_completeBipartiteGraph_fin_two_eq_sum_inter_sq G
    -- Define `S := ∑ (b₀, b₁), |N(b₀) ∩ N(b₁)|`. Then:
    -- - C-S #1: `S² ≤ n² · M`.
    -- - `S = ∑ a, deg(a)²` (swap sums).
    -- - C-S #2: `N² = (∑_a deg a)² ≤ n · ∑_a deg(a)² = n · S`.
    -- Combining: `N⁴ = (N²)² ≤ (n · S)² = n² · S² ≤ n² · (n² · M) = n⁴ · M`.
    set S : ℝ := ∑ p : W × W, (((G.neighborFinset p.1) ∩ (G.neighborFinset p.2)).card : ℝ)
      with hS
    -- S_nonneg
    have hS_nonneg : 0 ≤ S := Finset.sum_nonneg fun _ _ => by positivity
    -- Step A: S = ∑ a, deg(a)².
    have hS_eq_sumdeg_sq : S = ∑ a : W, ((G.degree a : ℝ)) ^ 2 :=
      sum_inter_card_eq_sum_degree_sq G
    -- Step B: C-S #2: `(∑_a deg a)² ≤ n · ∑_a deg(a)²`.
    have hCS2 : (∑ a : W, (G.degree a : ℝ)) ^ 2 ≤ (n : ℝ) * ∑ a : W, ((G.degree a : ℝ)) ^ 2 := by
      have hraw := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset W)
        (fun a => (G.degree a : ℝ)) (fun _ => (1 : ℝ))
      -- hraw : (∑ a ∈ univ, deg(a) * 1)^2 ≤ (∑ a ∈ univ, deg(a)^2) * ∑ a ∈ univ, 1^2
      simp only [mul_one, one_pow] at hraw
      -- After simp: `(∑_a deg a)² ≤ (∑_a deg a ²) * ∑_a 1`.
      have hcard : (∑ _a : W, (1 : ℝ)) = (n : ℝ) := by
        simp [Finset.sum_const, Finset.card_univ, ← hn]
      rw [hcard] at hraw
      linarith [hraw]
    -- Step C: C-S #1: `(∑ p, x(p))² ≤ n² · ∑ p, x(p)²` where `p : W × W` and `|W × W| = n²`.
    have hCS1 : S ^ 2 ≤ (n : ℝ) ^ 2 * (M : ℝ) := by
      have hraw := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (W × W))
        (fun p => (((G.neighborFinset p.1) ∩ (G.neighborFinset p.2)).card : ℝ))
        (fun _ => (1 : ℝ))
      simp only [mul_one, one_pow] at hraw
      have hcard : (∑ _p : W × W, (1 : ℝ)) = (n : ℝ) ^ 2 := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, ← hn]
        ring
      rw [hcard] at hraw
      rw [hS, hM_expand]
      linarith [hraw]
    -- Now chain.
    have hN_eq : (N : ℝ) = ∑ a : W, (G.degree a : ℝ) := hN_expand
    have hN2_le : (N : ℝ) ^ 2 ≤ (n : ℝ) * S := by
      rw [hN_eq, hS_eq_sumdeg_sq]; exact hCS2
    have hN_nonneg : 0 ≤ (N : ℝ) := Nat.cast_nonneg _
    have hn_nonneg : 0 ≤ (n : ℝ) := hn_pos.le
    have hn2_nonneg : 0 ≤ (n : ℝ) ^ 2 := by positivity
    -- N^4 = (N^2)^2 ≤ (n·S)^2 = n²·S² ≤ n²·(n²·M) = n⁴·M.
    have hN4_le : (N : ℝ) ^ 4 ≤ (n : ℝ) ^ 2 * S ^ 2 := by
      have : ((N : ℝ) ^ 2) ^ 2 ≤ ((n : ℝ) * S) ^ 2 := by
        apply sq_le_sq' (by nlinarith [sq_nonneg ((N : ℝ)^2 + (n : ℝ)*S)]) hN2_le
      calc (N : ℝ) ^ 4 = ((N : ℝ) ^ 2) ^ 2 := by ring
        _ ≤ ((n : ℝ) * S) ^ 2 := this
        _ = (n : ℝ) ^ 2 * S ^ 2 := by ring
    calc (N : ℝ) ^ 4 ≤ (n : ℝ) ^ 2 * S ^ 2 := hN4_le
      _ ≤ (n : ℝ) ^ 2 * ((n : ℝ) ^ 2 * (M : ℝ)) := by
          apply mul_le_mul_of_nonneg_left hCS1 hn2_nonneg
      _ = (M : ℝ) * (n : ℝ) ^ 4 := by ring
  -- Turn `h_main : N^4 ≤ M * n^4` into the density inequality `(N/n²)^4 ≤ M/n⁴`.
  have hn4_pos : 0 < (n : ℝ) ^ 4 := by positivity
  have hn2_pos : 0 < (n : ℝ) ^ 2 := by positivity
  rw [div_pow, div_le_div_iff₀ (by positivity) hn4_pos]
  -- Goal: N^4 * n^4 ≤ M * (n^2)^4 = M * n^8.
  -- From h_main: N^4 ≤ M * n^4. Multiply both sides by n^4 > 0.
  have hmul := mul_le_mul_of_nonneg_right h_main hn4_pos.le
  -- hmul : N^4 * n^4 ≤ (M * n^4) * n^4
  nlinarith [hmul, sq_nonneg ((n : ℝ))]
