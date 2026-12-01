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

public import FormalConjectures.ErdosProblems.«158»

/-!
# Erdős Problem 158 — draft for `erdos_158.variants.isSidon` (P2R5-04)

*References:*
 - [erdosproblems.com/158](https://www.erdosproblems.com/158)
 - [ESS94] Erdős, P. and Sárközy, A. and Sós, T., On Sum Sets of Sidon Sets, I.
   Journal of Number Theory (1994), 329-347.

DRAFT — agent-produced formalization of a published result; no discovery
credit is claimed. The statement of `erdos_158.variants.isSidon` is NOT
re-declared here: it is pinned by `type_of%
@Erdos158.erdos_158.variants.isSidon` against the imported FC declaration
itself (`FormalConjectures/ErdosProblems/158.lean`, vendored FC snapshot
pin 9097e2f90e66d2f6244209cb1c07f7120d17ec53, file md5
457c626a4f0fdb3816b85b4b09e1c3b3, 96 lines; the `isSidon` segment is FC
lines 72–94 — docstring 72–73, attribute 74, statement 75–76, proof
77–94). The proof body below is ported verbatim from FC lines 77–94
(script-spliced, diff-verified byte-identical), preceded by a single
pin-adaptation line `intro A hAinf hAsid` that introduces the FC
statement's binders (in the FC file they are declared before `:= by`
and are already in context; under the `type_of%` pin they must be
introduced explicitly — the same adaptation the in-tree `isSidon'`
proof makes). The FC file's context
(`open Filter Real`, namespace `Erdos158`) is reproduced below via
`open Filter Real Erdos158` so the body stays byte-identical.

Proof route (as recorded in the FC file): corollary of
`erdos_158.variants.isSidon'` ([ESS94]: for an infinite Sidon set, the
liminf of `|A ∩ {1, ..., N}| * N ^ (-1/2) * (log N) ^ (1/2)` is finite).
The proof argues by contraposition: if the liminf of
`|A ∩ {1, ..., N}| * N ^ (-1/2)` were positive, some constant `c > 0`
would eventually bound that quantity below, and multiplying by
`(log N) ^ (1/2) → ∞` would force the `isSidon'` liminf to `⊤`,
contradicting `isSidon'`.

AXIOM-AUDIT NOTE (read before judging the queue log; flagged, not a
defect — the P2R4-06 Maxwell pattern): the sole dependency,
`erdos_158.variants.isSidon'` (FC lines 64–70), is placeholder-bodied
in the vendored FC tree (FC line 70), so `#print axioms OMA.solution`
in the vendored tree is EXPECTED to list `sorryAx`, with exactly one
provenance — that FC placeholder. The placeholder is discharged in the
local open-math-agents tree by the proved file
`proofs/Erdos158.erdos_158.variants.isSidon-prime.lean` (md5
832e29b2f4766cb85439b5a68dcd6f64, 606 lines, 0 placeholder/native
tokens comment-stripped), which closes with `theorem OMA.solution :
type_of% @Erdos158.erdos_158.variants.isSidon'` — so its pin matches
the FC statement's expectations by construction, and the ship-time OMA
proof file is this same assembly over that in-tree proof. The wrapper's
audit copy therefore also prints the axioms of
`Erdos158.erdos_158.variants.isSidon'` so the queue-master can verify
the provenance in the log: the expected axiom set for `OMA.solution`
is `propext` / `Classical.choice` / `Quot.sound` / `sorryAx`, and NO
other placeholder source (the FC file's only other placeholder, the
open main question `erdos_158` at FC line 62, is NOT a dependency of
this proof and must not appear in its closure).

Native-code check (recorded explicitly; contrast the P2R4-02
AUDIT-FLAG pattern — no such flag applies here): the whole dependency
segment (FC lines 64–94: the `isSidon'` declaration and the target
proof) and indeed the whole FC file contain zero `native` occurrences
— no native-code proofs, no `decide +native` — so no
`Lean.ofReduceBool` is expected in the axiom closure of
`OMA.solution`.

Compile note: this draft imports the FC module, so the queue wrapper
first builds that module (`lake build
'FormalConjectures.ErdosProblems.«158»'`, plain build — not `--wfail`:
the module contains the two placeholder-bodied siblings above, whose
warnings a plain build tolerates). No `158.olean` exists yet in the
vendored tree, so the module build is required, not optional.

AI disclosure: this draft was produced by an AI agent (Bucephalus fleet, Muse)
under the program's standing rules. The proof is a port of the complete proof
already present in the FC file, not a new mathematical result.
-/

@[expose] public section

open Filter Real Erdos158

/-- As a corollary of `erdos_158.isSidon'`, we can prove that
`liminf |A ∩ {1, ..., N}| * N ^ (- 1 / 2) = 0` for any infinite Sidon set `A`. -/
theorem OMA.solution : type_of% @Erdos158.erdos_158.variants.isSidon := by
  intro A hAinf hAsid
  have := erdos_158.variants.isSidon' hAinf hAsid
  contrapose! this with h
  rw [Tendsto.liminf_eq]
  refine ENNReal.tendsto_ofReal_atTop.comp ?_
  obtain ⟨c, hc_pos, hc⟩ :
      ∃ c > (0 : ℝ), ∀ᶠ N in atTop, c ≤ (A ∩ .Iio N).ncard * N ^ (- 1 / 2 : ℝ) := by
    suffices
      ∃ a ∈ {a | ∃ c : ℕ, ∀ b ≥ c, a ≤ ↑(A ∩ .Iio b).ncard * (b : ℝ) ^ (-1 / 2 : ℝ)}, 0 < a by aesop
    by_contra! ha
    simp only [liminf_eq, eventually_atTop] at h
    exact h <| le_antisymm (csSup_le ⟨0, 0, fun n hn => by positivity⟩ ha) <|
      (le_csSup ⟨0, ha⟩ ⟨0, fun n hn => by positivity⟩)
  refine tendsto_atTop_mono' atTop (f₁ := fun N : ℕ => c * log N ^ (1 / 2 : ℝ)) ?_ ?_
  · filter_upwards [hc] with n hn
    grw [hn]
  · refine .const_mul_atTop hc_pos ?_
    simpa [Function.comp_def] using (tendsto_rpow_atTop (by linarith : 0 < 1 / (2 : ℝ))).comp
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
