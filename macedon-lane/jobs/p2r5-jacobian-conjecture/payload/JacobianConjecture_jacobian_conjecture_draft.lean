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

public import FormalConjectures.Wikipedia.JacobianConjecture

/-!
# Jacobian conjecture — disproof, draft for `jacobian_conjecture` (P2R5-28)

*Reference:* [Wikipedia](https://en.wikipedia.org/wiki/Jacobian_conjecture)

DRAFT — agent-produced formalization of a published result; no discovery
credit claimed. The statement of `jacobian_conjecture` is NOT re-declared
here: it is pinned by `type_of% @JacobianConjecture.jacobian_conjecture`
against the imported FC declaration itself
(`FormalConjectures/Wikipedia/JacobianConjecture.lean`, vendored FC
snapshot pin 9097e2f90e66d2f6244209cb1c07f7120d17ec53, file md5
d8921c303703423aad1bbe0fdb59a4d4, sha256
c4e293b3c6e508a473b815d0c735b0805ff3734b945a21bd3905e622114487cb,
150 lines; the `jacobian_conjecture` declaration span is FC lines
97–114 — docstring 97–103, attribute 104, statement 105–106, proof
107–114). The proof body below is ported verbatim from FC lines
107–114 (script-spliced, diff-verified byte-identical; proof-body
sha256 17773d8a3deca1196fb0c654a539cbb2443dec1e2ee6ebd20a22edd6c638b1ac).
The draft adds only `open JacobianConjecture` so the body's unqualified
names (`G`, `det_jacobian_G`, `aeval_G_eq`) resolve exactly as they do
inside the FC file's own namespace.

Proof route (as recorded in the FC file and the DISC-SCAN5 record,
closure CLEAN, 3 nodes, depth 1): the Jacobian conjecture as stated for
`JacobianConjectureProp` is FALSE in every characteristic. Instantiate
the hypothesis at the in-file counterexample `G k` (FC lines 46–51: a
variant of the Alpöge/Fable polynomial self-map of `k³`), whose
Jacobian determinant is `1` (`det_jacobian_G`, FC lines 67–74), hence a
unit. Any inverse `H` would make `H.aeval` a left inverse of
`(G k).aeval`, hence injective; but `aeval_G_eq` (FC lines 83–88) says
`G` identifies the distinct points `(1, 0, 1)` and `(0, 3, -71)`, so
injectivity at coordinate `0` forces `(1 : k) = 0`, contradicting
`Nontrivial k` via `norm_num`. The remaining in-file dependency is the
definition `JacobianConjectureProp` itself (FC lines 90–95). All
needed helpers are proved in-file and sorry-free (comment-stripped
audit: 0 `sorry`/`admit` tokens in the target segment and in each
helper segment), and they are used from the imported FC module, exactly
as the FC proof does — none is re-proved here.

Attribution: the counterexample is Alpöge/Fable's, as credited in the
FC file's docstrings for `F` and `G` (Levent Alpöge, 2026, using
Claude Fable 5, per the Wikipedia Jacobian-conjecture entry); the FC
formalization is by the Formal Conjectures authors. NO discovery
credit is claimed by this port.

Native-code audit (recorded explicitly; contrast the P2R4-02
AUDIT-FLAG): there are ZERO `native` occurrences in the whole FC file
— no `native_decide`, no `decide +native`, no plain `decide` either —
in the target segment or in any needed helper. `#print axioms
OMA.solution` is therefore expected to list ONLY `propext` /
`Classical.choice` / `Quot.sound`: a clean PASS is expected, and no
AUDIT-FLAG applies to this item. If `Lean.ofReduceBool` nevertheless
appears in the log, treat it as unexpected and adjudicate before
recording any PASS.

Sibling-placeholder note (flagged, not a defect): the FC module
contains ONE unproved sibling, `jacobian_conjecture_two_variables`
(FC lines 116–120, placeholder-bodied), which is NOT a dependency of
this proof (the target's closure is the 3 nodes above). The queue
wrapper therefore builds the FC module with a plain `lake build`
(NOT `--wfail`): the build is expected to exit 0 with a sorry warning
for that sibling only. `sorryAx` must NOT appear in the axiom closure
of `OMA.solution`; if it does, the port is defective and must not be
recorded as PASS. No `JacobianConjecture.olean` exists yet in the
vendored tree, so the module build is required, not optional.

AI disclosure: this draft was produced by an AI agent (Bucephalus fleet, Muse)
under the program's standing rules. The proof is a port of the complete proof
already present in the FC file, not a new mathematical result.
-/

@[expose] public section

open JacobianConjecture

/-- The **Jacobian Conjecture**: any regular function
(i.e. vector valued polynomial function from) `kⁿ → kᵐ`
whose Jacobian is a non-zero constant has an inverse that
is given by a regular function, where `k` is a field of characteristic `0`.

This is false: `G` has Jacobian determinant `1` but identifies
two distinct points, so it admits no inverse. This counterexample works in all characteristics. -/
theorem OMA.solution : type_of% @JacobianConjecture.jacobian_conjecture := by
  intro h
  obtain ⟨H, -, hGH⟩ := h (G k) (det_jacobian_G k ▸ isUnit_one)
  have hleft : Function.LeftInverse (H.aeval (S₁ := k)) ((G k).aeval) := fun a => by
    rw [← RegularFunction.comp_aeval, hGH]
    funext t
    simp [RegularFunction.aeval, RegularFunction.id]
  have h1 : (1 : k) = 0 := congrFun (hleft.injective (aeval_G_eq k)) 0
  norm_num at h1
