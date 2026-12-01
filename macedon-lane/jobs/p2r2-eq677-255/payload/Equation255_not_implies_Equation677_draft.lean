import FormalConjectures.Other.EquationalTheories_677_255

/-!
# Equation 255 does not imply Equation 677 — DRAFT, NOT VERIFIED

Target: `EquationalTheories_677_255.Equation255_not_implies_Equation677`
(FormalConjectures/Other/EquationalTheories_677_255.lean, lines 41–44 in the vendored
FC snapshot, pin `9097e2f90e66d2f6244209cb1c07f7120d17ec53`, file md5
`e06a15387baf263a5d6a041c9b836f8f`).

Attribution: Equational Theories project
(https://teorth.github.io/equational_theories/implications/?677&finite) — the
implication 255 ↛ 677 in the project's implications graph, as recorded in the FC
file. NO discovery credit: this is a formalization of the project's recorded
result.

Proof/method: the explicit Fin 3 magma with operation table
`![![1, 2, 0], ![2, 0, 1], ![0, 1, 2]]`, closed by `fin_cases`/`rfl` +
`of_decide_eq_false rfl` — fully decidable. The FC file already contains a
complete proof of this declaration (segment-verified, no `sorry` in its own
body); this job is a *verified port* of that proof to the OMA target, not de
novo formalization. The statement (lines 41–42) and proof term (lines 43–44)
below are copied byte-for-byte from the FC declaration; the only additions are
this header, the docstring, and the `OMA.solution` pin. The sibling reverse
direction `Equation677_not_implies_Equation255` is already PROVED in-tree
(`proofs/EquationalTheories_677_255.Equation677_not_implies_Equation255.lean`,
0 sorry tactics); this completes the pair's negative side.

DRAFT — agent-produced port; UNVERIFIED until the compile queue compiles it
(queue law: verdict from log content only). No sorry, no native_decide, no admit.

AI disclosure: this draft was produced by an AI agent (Bucephalus fleet, Muse)
under the Macedon program's standing rules.
-/

namespace EquationalTheories_677_255

/-- Equation 255 does not imply Equation 677. -/
theorem Equation255_not_implies_Equation677 :
    ∃ (G : Type) (_ : Magma G), Equation255 G ∧ ¬ Equation677 G :=
  ⟨Fin 3, ⟨![![1, 2, 0], ![2, 0, 1], ![0, 1, 2]]⟩,
    fun x ↦ by fin_cases x <;> rfl, of_decide_eq_false rfl⟩

theorem OMA.solution : type_of% @EquationalTheories_677_255.Equation255_not_implies_Equation677 :=
  @EquationalTheories_677_255.Equation255_not_implies_Equation677

end EquationalTheories_677_255
