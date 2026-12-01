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
# Sidorenko's conjecture — non-bipartite necessity, draft for `sidorenko_conjecture.variants.non_bipartite_necessary` (P2R5-53)

*References:*
* [Wikipedia](https://en.wikipedia.org/wiki/Sidorenko%27s_conjecture)
* [Si93] Sidorenko, A. (1993). "A correlation inequality for bipartite graphs."
  *Graphs Combin.* 9, pp. 201–204.

DRAFT — agent-produced formalization of a published result; no discovery
credit is claimed. The statement of
`sidorenko_conjecture.variants.non_bipartite_necessary` is NOT re-declared
here: it is pinned by
`type_of% @SidorenkoConjecture.sidorenko_conjecture.variants.non_bipartite_necessary`
against the imported FC declaration itself
(`FormalConjectures/Wikipedia/SidorenkoConjecture.lean`, vendored FC
snapshot pin 9097e2f90e66d2f6244209cb1c07f7120d17ec53, file md5
1dbb12f53a7ad67062fce91521797a03, sha256
53f97833a68b309627755d494f95dec3369204ac51b79f4dd363ad47d1ff93e9, 1,030
lines; the target segment is FC lines 977–1029 — docstring 977–990,
attribute 991, statement 992–995, proof 996–1028; segment sha256
3fe6a43138a423a99e59905efe6f4206b83172b1510339a50c1dec0558899d93;
statement + proof lines 992–1028, 1,775 chars).
The proof body below is ported verbatim from FC lines 996–1028
(script-spliced, diff-verified byte-identical; proof-body sha256
3f6457b36034ec15a2b9500dd410737ba988b32ca5337f27f7da72064f3749c1).

Proof route (as recorded in the FC file): bipartiteness is necessary for
Sidorenko's inequality — the triangle `H = K_3` against the single edge
`G = K_2` is the counterexample. `e(K_3) = 3` and
`t(K_2, K_2) = homCount(K_2, K_2) / 2^2 = 2 / 4 = 1/2`, so the putative
lower bound is `(1/2)^3 = 1/8`, while `t(K_3, K_2) = 0` because there is
no homomorphism `K_3 →g K_2` (any such homomorphism would be injective
on adjacent — i.e. distinct — vertices, hence an injection
`Fin 3 ↪ Fin 2`, impossible by cardinality). So `0 < (1/2)^3`,
and `norm_num` closes the strict inequality.

Helper audit (DISC-SCAN5 closure: 2 nodes, depth 1, CLEAN — concurs):
the proof needs exactly ONE in-file helper,
`SidorenkoConjecture.homCount_completeGraph_fin_two_eq_two_mul_card_edgeFinset`
(FC line 315, proved in-tree, 0 sorry/admit/native tokens in its
lines 315–362); everything else the proof uses is a Mathlib name
(`SimpleGraph.card_edgeFinset_completeGraph_fin`, `Nat.choose_self`,
`completeGraph_eq_top`, `top_adj`, `Fintype.card_le_of_injective`,
`Fintype.card_fin`, `SimpleGraph.homCount` / `SimpleGraph.homDensity`
via `open SimpleGraph`).

NAMESPACE-BRIDGE NOTE: the FC proof body refers to the helper by its
bare name, which resolves inside the FC file because the declaration
sits in `namespace SidorenkoConjecture`. This draft keeps the proof
body byte-identical and instead adds `open SidorenkoConjecture` below,
so the same bare name resolves exactly as it does in the FC file.
No other FC-local name is used; the only other names are Mathlib /
core names. The statement pin itself is fully qualified and unaffected.

Helper / native-code audit (P2R4-02 discipline): the target segment
(FC lines 977–1029, comment-stripped) contains 0 `sorry` / `admit` /
`native_decide` / `decide +native` tokens, and the WHOLE FC file
(comment-stripped, nesting-aware strip) contains 0 `native` tokens —
no AUDIT-FLAG applies; `Lean.ofReduceBool` is NOT expected in the
axiom closure of `OMA.solution` (if it nevertheless appears, the
verdict is AUDIT-FLAG, not clean PASS). The plain `decide` used in
`hK3edges` (and inside the helper) is kernel reduction, not
`native_decide`, and needs no flag.

SIBLING-SORRY NOTE (read before judging the module build): the FC file
contains 13 `sorry` tokens (comment-stripped) — raw lines 78, 98, 112,
124, 137, 160, 179, 198, 234 (the `sidorenko_conjecture` /
graphon / tournament sibling declarations), 762 (`sidorenko_tree`),
783, 801, 820 (the `sidorenko_conjecture.variants.*` declarations).
NONE is in the target segment and none is a dependency of this
declaration (the sole helper, line 315, is sorry-free), so none
contributes sorryAx to `OMA.solution`; the wrapper's plain module
build is expected to exit 0 while emitting "declaration uses 'sorry'"
warnings for those siblings only — those warnings are expected and
are not part of this draft; the axiom-audit line is the decisive check.

DISTINCT-ITEM NOTE: `contribution-lane/work-p2-sidorenko/` holds a
DIFFERENT checkpointed item — it pins `SidorenkoConjecture.sidorenko_tree`
(FC line 737; arbitrary tree pattern graph with a tree hypothesis),
and `contribution-lane/work-p2-sidorenko-k2/` pins
`SidorenkoConjecture.sidorenko_K2` (FC line 249; pattern graph fixed to
`completeGraph (Fin 2)`). This target (FC line 992) is the
non-bipartite-necessity variant: fixed pattern `K_3` against fixed host
`K_2`, a strict inequality, no quantified host graph. Neither sibling
item occupies this target. The other `sidorenko_conjecture.variants.*`
siblings already proved in-tree (`complete_bipartite`, `even_cycle`,
`path_blakley_roy`) are different declarations by name and statement.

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

open Finset SimpleGraph
open SidorenkoConjecture

/--
**Bipartiteness is necessary: the triangle is not a Sidorenko graph.**

The hypothesis `H.IsBipartite` in `sidorenko_conjecture` cannot be dropped. For the
triangle `H = K_3` (chromatic number `3`, hence not bipartite) and the single edge
`G = K_2`, Sidorenko's inequality fails: the putative lower bound is
`t(K_2, K_2)^{e(K_3)} = (1/2)^3 = 1/8`, while the actual density is `t(K_3, K_2) = 0`,
because there is no graph homomorphism from `K_3` into the triangle-free graph `K_2`
(such a homomorphism would be an injection `Fin 3 ↪ Fin 2`). So the lower bound `1/8`
strictly exceeds the true value `0`.

More generally, any `H` containing an odd cycle fails Sidorenko's inequality against a
suitable bipartite `G`, since then `t(H, G) = 0 < t(K_2, G)^{e(H)}`.
-/
theorem OMA.solution : type_of% @SidorenkoConjecture.sidorenko_conjecture.variants.non_bipartite_necessary := by
  -- `e(K_3) = 3`.
  have hK3edges : (completeGraph (Fin 3)).edgeFinset.card = 3 := by
    rw [SimpleGraph.card_edgeFinset_completeGraph_fin]; decide
  -- `t(K_2, K_2) = homCount(K_2, K_2) / 2^2 = 2 / 4 = 1/2`.
  have hRHSbase : homDensity (completeGraph (Fin 2)) (completeGraph (Fin 2)) = 1 / 2 := by
    unfold homDensity
    rw [homCount_completeGraph_fin_two_eq_two_mul_card_edgeFinset,
      SimpleGraph.card_edgeFinset_completeGraph_fin]
    simp only [Fintype.card_fin, Nat.choose_self]
    norm_num
  -- `t(K_3, K_2) = 0`: there is no homomorphism `K_3 →g K_2`.
  have hLHS : homDensity (completeGraph (Fin 3)) (completeGraph (Fin 2)) = 0 := by
    have hempty : IsEmpty (completeGraph (Fin 3) →g completeGraph (Fin 2)) := by
      refine ⟨fun f => ?_⟩
      -- Any homomorphism into a complete graph is injective on adjacent (i.e. distinct) vertices.
      have hinj : Function.Injective (f : Fin 3 → Fin 2) := by
        intro a b hab
        by_contra hne
        have hadj : (completeGraph (Fin 3)).Adj a b := by
          rw [completeGraph_eq_top, top_adj]; exact hne
        have hadj' : (completeGraph (Fin 2)).Adj (f a) (f b) := f.map_adj hadj
        exact hadj'.ne hab
      have hle := Fintype.card_le_of_injective _ hinj
      simp only [Fintype.card_fin] at hle
      omega
    have hcount : homCount (completeGraph (Fin 3)) (completeGraph (Fin 2)) = 0 := by
      have := hempty
      simp [homCount]
    unfold homDensity
    rw [hcount]
    simp
  rw [hLHS, hK3edges, hRHSbase]
  norm_num
