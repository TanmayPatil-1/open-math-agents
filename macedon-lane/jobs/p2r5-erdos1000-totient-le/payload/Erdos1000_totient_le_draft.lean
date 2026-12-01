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

public import FormalConjectures.ErdosProblems.«1000»

/-!
# Erdős Problem 1000 — `erdos_1000.variants.totient_le`, draft (P2R5-52)

*References:*
- [erdosproblems.com/1000](https://www.erdosproblems.com/1000)
- [Ca50b] Cassels, J. W. S., *Some metrical theorems in Diophantine
  approximation. I*. Proc. Cambridge Philos. Soc. (1950), 209-218.
- [Er64b] Erdős, P., *Problems and results on diophantine approximations*.
  Compositio Math. (1964), 52-65.
- [Ha] Haight, J. A., *Metric Diophantine approximation and related topics*.
  PhD thesis.

DRAFT — agent-produced formalization of a published result; no discovery
credit is claimed. The statement of `erdos_1000.variants.totient_le` is NOT
re-declared here: it is pinned by
`type_of% @Erdos1000.erdos_1000.variants.totient_le` against the imported
FC declaration itself (`FormalConjectures/ErdosProblems/1000.lean`,
vendored FC snapshot pin 9097e2f90e66d2f6244209cb1c07f7120d17ec53, file md5
c98679f62c38845f3807a9fda73bc331, sha256
399a2fcc438918991e45d3f8f20a2a2a7ea228c3b4db2460c58ad584a6cdf7e0, 154
lines; the `totient_le` segment is FC lines 80–122 — docstring 80–82,
attribute 83, statement 84–86, proof 87–121; segment md5
4b299bf038e4175782123d8ef9171be7, sha256
19eeb1be11911d1af22e50f622fb9d3ac6425a6dc8da5de3c52bec6934b2b95a).
The proof body below is ported verbatim from FC lines 87–121
(script-spliced, diff-verified byte-identical; proof-body sha256
e1c6b144c3cf843486299404f72df906e9d4de57ee27c7e02616b15f0b8e1c58, md5
aa2ccf7017080d676d86db408b189824, 1325 chars; statement lines 84–86 sha256
dfa8ff754e185fbc14fa1c9158c2aad4f4c8006311e42cfb700a3bde552e2bd0).
The only adaptation is the leading `intro n hn hn0 k`: the FC proof
proves the goal for fixed `n hn hn0 k`, while `type_of%` exposes the
four binders, so they are introduced before the spliced body. The body
itself is untouched, including its two-space base indentation.

Proof route (as recorded in the FC file): it is trivial that
$\phi_A(k) \geq \phi(n_k)$. The map `a ↦ if a = 0 then n k else a`
injects the totient set `{a ∈ range (n k) : Coprime a (n k)}` into the
`phiSeq` filter set: for `a` coprime to `n k` the gcd of the image with
`n k` is 1, so `n k / gcd = n k`, which cannot divide any earlier `n j`
(strict monotonicity plus `0 < n 0` makes `n j < n k` for `j < k`, and
`n k ∤ n j` for a positive divisor smaller than `n k`); injectivity is
the `a = 0` edge case, which forces `n k = 1` (from coprimality) and
then closes by `omega`. The injection is closed by
`Finset.card_le_card_of_injOn` with gcd bookkeeping. The declaration
needs NO in-file helpers (DISC-SCAN5 closure: 2 nodes, depth 1, CLEAN):
the only FC-local name the proof uses is `phiSeq`, which comes from the
imported FC module, not re-declared here; every other name is Mathlib.

Helper / native-code audit (P2R4-02 discipline): the target segment
(FC lines 80–122, comment-stripped) contains 0 `sorry` / `admit` /
`native_decide` / `decide +native` tokens, and the WHOLE FC file
(comment-stripped, nesting-aware strip) contains 0 `native` tokens —
no AUDIT-FLAG applies; `Lean.ofReduceBool` is NOT expected in the
axiom closure of `OMA.solution` (if it nevertheless appears, the
verdict is AUDIT-FLAG, not clean PASS).

SIBLING-SORRY NOTE (read before judging the module build): the FC file
contains 4 `sorry` tokens (comment-stripped) — raw lines 78
(`erdos_1000`, the main existence theorem), 134
(`variants.liminf_eq_zero`), 142 (`variants.not_tendsto_zero`), 152
(`variants.limsup_eq_one`). NONE is in the `totient_le` segment and
none is a dependency of `totient_le`, so none contributes sorryAx to
`OMA.solution`; the wrapper's plain module build is expected to exit 0
while emitting "declaration uses 'sorry'" warnings for those siblings
only — those warnings are expected and are not part of this draft; the
axiom-audit line is the decisive check.

SCREEN (fresh, at staffing 2026-11-30 ~12:00 ET, local OMA clone
`event-nov28/repo`, HEAD 80a35e8e350ac442046231a08b9cf836a650d347,
re-verified via `git rev-parse HEAD`, UNCHANGED from the Nov 28
snapshot the scan used; working tree has only two unrelated untracked
reduction files — `reductions/Erdos19.erdos_19.R1.H1.R1.H1.R1.H3.R1.lean`
and `reductions/erdos-132.R2.H1.R1.lean`): FREE. No exact-filename file
for `Erdos1000.erdos_1000.variants.totient_le` in proofs/ + statements/
+ reductions/ (incl. module-prefix variants and `.R*` suffixes); no
`Erdos1000` files in statements/ or reductions/ at all; full-id content
search for `Erdos1000.erdos_1000.variants.totient_le` returns zero hits
across all three trees; the distinctive-fragment search for
`totient_le` returns only unrelated declarations (Artin primitive
roots, Elliott–Halberstam, Erdos1101/323/360) plus ONE consumer — the
sibling `proofs/Erdos1000.erdos_1000.variants.limsup_eq_one.lean:68`,
which CITES `erdos_1000.variants.totient_le` as a lemma (via the FC
import) rather than proving it; no `OMA.solution` pin exists for this
id; `data/catalog.json` lists only the three sibling variants
(`liminf_eq_zero`, `limsup_eq_one`, `not_tendsto_zero`) — `totient_le`
is absent from the catalog snapshot, which is not occupancy. No prior
P2R5-52 entry in QUEUE_REPAIR_REQUESTS.md; the single `totient_le`
hit in BACKLOG.json is the P2R5-52 candidate record itself. Screen
expiry 2026-12-06; ship-time re-screen still mandatory.

CHAR-COUNT NOTE: the candidate record states "FC segment 1688 chars";
the measured segment (FC lines 80–122, docstring through proof end,
boundaries above) is 1597 chars. No nearby span reproduces 1688
(lines 79–122: 1598; 78–122: 1606; 80–123: 1601), so the 1688 figure
is a boundary-convention difference in the scan record, not a content
difference — the segment md5 above pins the content exactly.

Compile note: this draft imports the FC module, so the queue wrapper
first builds that module (`lake build
'FormalConjectures.ErdosProblems.«1000»'`, plain build — not `--wfail`,
per the sibling-sorry note above). No `1000.olean` exists yet in the
vendored tree, so the module build is required, not optional.

A8 bucket: Class A filler-formalization production, LOCAL-VERIFIED-pending
bucket — NOT a campaign artifact. PASS (if the queue verifies it) =
LOCAL VERIFIED at most; nothing is submitted anywhere by this filing.

AI disclosure: this draft was produced by an AI agent (Bucephalus fleet, Muse)
under the program's standing rules. The proof is a port of the complete proof
already present in the FC file, not a new mathematical result.
-/

@[expose] public section

open Erdos1000

/--
It is trivial that $\phi_A(k) \geq \phi(n_k)$, where $\phi$ is the Euler
totient function.
-/
theorem OMA.solution : type_of% @Erdos1000.erdos_1000.variants.totient_le := by
  intro n hn hn0 k
  rw [Nat.totient, phiSeq]
  apply Finset.card_le_card_of_injOn (fun a => if a = 0 then n k else a)
  · intro a ha
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at ha ⊢
    obtain ⟨ha1, ha2⟩ := ha
    have hgcd : Nat.gcd (if a = 0 then n k else a) (n k) = 1 := by
      by_cases h : a = 0
      · subst h
        have : n k = 1 := by simpa [Nat.coprime_zero_right] using ha2
        simp [this]
      · simp only [h, if_false]
        rw [Nat.gcd_comm]; exact ha2
    have hpos : 0 < n k := lt_of_le_of_lt (Nat.zero_le a) ha1
    have hmem : 1 ≤ (if a = 0 then n k else a) ∧ (if a = 0 then n k else a) ≤ n k := by
      by_cases h : a = 0
      · subst h
        rw [if_pos rfl]
        omega
      · rw [if_neg h]
        omega
    simp only [Finset.mem_Icc]
    refine ⟨hmem, ?_⟩
    intro j hj
    rw [hgcd, Nat.div_one]
    exact Nat.not_dvd_of_pos_of_lt (hn0.trans_le (hn.monotone (Nat.zero_le j))) (hn hj)
  · intro a ha b hb hab
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at ha hb
    simp only at hab
    by_cases h1 : a = 0 <;> by_cases h2 : b = 0
    · simp [h1, h2]
    · have : n k = 1 := by simpa [h1, Nat.coprime_zero_right] using ha.2
      omega
    · have : n k = 1 := by simpa [h2, Nat.coprime_zero_right] using hb.2
      omega
    · simpa [h1, h2] using hab
