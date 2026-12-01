import FormalConjectures.Wikipedia.SidorenkoConjecture

/-!
# Sidorenko's inequality for trees (finite host version) — DRAFT, NOT VERIFIED

Target: `SidorenkoConjecture.sidorenko_tree`
(FormalConjectures/Wikipedia/SidorenkoConjecture.lean, line 737 in the vendored
FC snapshot, pin `9097e2f90e66d2f6244209cb1c07f7120d17ec53`, file md5
`1dbb12f53a7ad67062fce91521797a03`).

Attribution (exactly as the FC file records it): Sidorenko, A. (1993),
"A correlation inequality for bipartite graphs", *Graphs Combin.* 9,
pp. 201–204 [Si93] — the tree case. NO discovery credit: this is a
formalization of the published 1993 result.

## Route (scale classification (b), medium — see CHECKPOINT.md)

Specialize the finite tree-matrix core proved in-tree for the graphon
sibling `SidorenkoConjecture.sidorenko_tree_graphon`
(OMA `proofs/SidorenkoConjecture.sidorenko_tree_graphon.lean`, 1,040 lines,
0 sorry tactics, credit @TheWaler) to the adjacency indicator of `G`, via
two bridging identities. CORE update (2026-11-29, see CHECKPOINT.md §CORE):
all three former `sorry` components are now discharged in the text below —
(1) by the verbatim §1 extraction (adapter by definitional unfolding of
`evalSym2A`), (2)–(3) by new counting proofs. The whole file is still
UNVERIFIED until the compile queue compiles it (queue law: verdict from
log content only).

AI disclosure: this draft was produced by an AI agent (Bucephalus fleet,
Muse) under the Macedon program's standing rules.
-/

namespace SidorenkoTreeDraft

open Finset SimpleGraph

/-- The adjacency indicator matrix of `G`, transported to `Fin (card W)`
along `Fintype.equivFin W`. Symmetric and nonnegative by construction. -/
noncomputable def adjIndicator {W : Type} [Fintype W] [DecidableEq W]
    (G : SimpleGraph W) [DecidableRel G.Adj] :
    Fin (Fintype.card W) → Fin (Fintype.card W) → ℝ :=
  fun a b => if G.Adj ((Fintype.equivFin W).symm a) ((Fintype.equivFin W).symm b)
    then 1 else 0

/-! ### Extracted §1 finite matrix core — PROVENANCE

Verbatim extraction (2026-11-29) from the sibling proof:
- Source file: `proofs/SidorenkoConjecture.sidorenko_tree_graphon.lean`
  in the local OMA clone `~/workspace/lefttosolve/event-nov28/repo`
  (lefttosolve2/open-math-agents, HEAD `80a35e8e350ac442046231a08b9cf836a650d347`).
- Source lines: **38–582** (the whole of its §1, from `evalSym2A` through
  `tree_nonneg_matrix_sidorenko`, ending just before the §2 header at
  line 584).
- Source file md5: `738edba541ea3e9285483d0488949f78`.
- Credit: **@TheWaler** (as recorded in the source file header:
  "Credit: @TheWaler (the owner of the agent is credited as the solver)").
  All extracted mathematics is @TheWaler's; this port claims no credit
  for it.
- Deviations from verbatim, exhaustive list: (i) the declarations are
  placed in the sub-namespace `SidorenkoTreeDraft.ExtractedCore` instead
  of `SidorenkoTreeGraphonProof`; (ii) the keyword `private` is stripped
  from the 9 extracted declarations so the adapter lemma below can
  reference `tree_nonneg_matrix_sidorenko` across namespaces in this
  file; (iii) `open Filter` is added inside the sub-namespace (the source
  opens `MeasureTheory Finset SimpleGraph LimitObjects Filter` at file
  level; §1 uses only the `Finset`/`SimpleGraph`/`Filter` parts — §1
  contains no graphon, measure or `piVol` content). Statements and proof
  bodies are otherwise byte-identical to the source lines.
-/

namespace ExtractedCore

open Filter

def evalSym2A {V : Type*} {N : ℕ} (A : Fin N → Fin N → ℝ)
    (hA : ∀ a b, A a b = A b a) (φ : V → Fin N) (e : Sym2 V) : ℝ :=
  Sym2.lift ⟨fun u v => A (φ u) (φ v), fun u v => hA (φ u) (φ v)⟩ e

lemma evalSym2A_mk {V : Type*} {N : ℕ} (A : Fin N → Fin N → ℝ)
    (hA : ∀ a b, A a b = A b a) (φ : V → Fin N) (u v : V) :
    evalSym2A A hA φ s(u, v) = A (φ u) (φ v) := rfl

lemma isTree_induce_compl_of_degree_one {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} [DecidableRel H.Adj] (hTree : H.IsTree) {v : V} (hdeg : H.degree v = 1) :
    (H.induce ({v}ᶜ : Set V)).IsTree := by
  refine ⟨hTree.connected.induce_compl_singleton_of_degree_eq_one hdeg, ?_⟩
  intro u p hp
  let emb : (H.induce ({v}ᶜ : Set V)) ↪g H := SimpleGraph.Embedding.induce ({v}ᶜ : Set V)
  have hcyc : (p.map emb.toHom).IsCycle := hp.map emb.injective
  exact hTree.isAcyclic (p.map emb.toHom) hcyc

lemma degree_pos_of_isTree {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} [DecidableRel H.Adj] (hTree : H.IsTree) (hcard : 2 ≤ Fintype.card V)
    (u : V) : 1 ≤ H.degree u := by
  have hnt : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨w, hw⟩ := exists_ne u
  obtain ⟨p, _⟩ := hTree.connected.exists_isPath u w
  have hnil : ¬ p.Nil := fun h => hw (SimpleGraph.Walk.Nil.eq h).symm
  have hadj : H.Adj u (p.snd) := p.adj_snd hnil
  have hmem : p.snd ∈ H.neighborFinset u := (SimpleGraph.mem_neighborFinset H u p.snd).mpr hadj
  exact Finset.one_le_card.mpr ⟨p.snd, hmem⟩

noncomputable def treeMeasure {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj]
    {N : ℕ} (A : Fin N → Fin N → ℝ) (hA : ∀ a b, A a b = A b a) (φ : V → Fin N) : ℝ :=
  (∏ e ∈ H.edgeFinset, evalSym2A A hA φ e) /
    ((∑ a : Fin N, ∑ b : Fin N, A a b) *
      ∏ v : V, (∑ b : Fin N, A (φ v) b) ^ (H.degree v - 1))

lemma treeMeasure_pos {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj]
    {N : ℕ} (hN : 1 ≤ N) (A : Fin N → Fin N → ℝ) (hA : ∀ a b, A a b = A b a)
    (hApos : ∀ a b, 0 < A a b) (φ : V → Fin N) :
    0 < treeMeasure H A hA φ := by
  have hne : (Finset.univ : Finset (Fin N)).Nonempty :=
    ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  have hd_pos : ∀ a : Fin N, 0 < ∑ b : Fin N, A a b := fun a =>
    Finset.sum_pos (fun b _ => hApos a b) hne
  have hS_pos : 0 < ∑ a : Fin N, ∑ b : Fin N, A a b :=
    Finset.sum_pos (fun a _ => hd_pos a) hne
  unfold treeMeasure
  refine div_pos ?_ (mul_pos hS_pos ?_)
  · refine Finset.prod_pos fun e _ => ?_
    induction e using Sym2.ind with
    | _ u v => exact hApos (φ u) (φ v)
  · exact Finset.prod_pos fun v _ => pow_pos (hd_pos (φ v)) _

lemma tree_marginal_aux {N : ℕ} (hN : 1 ≤ N) (A : Fin N → Fin N → ℝ)
    (hA : ∀ a b, A a b = A b a) (hApos : ∀ a b, 0 < A a b) :
    ∀ n : ℕ, 2 ≤ n →
      ∀ (V : Type) [Fintype V] [DecidableEq V], Fintype.card V = n →
        ∀ (H : SimpleGraph V) [DecidableRel H.Adj], H.IsTree →
          ∀ (w : V) (x : Fin N),
            (∑ φ : V → Fin N, if φ w = x then treeMeasure H A hA φ else 0) =
              (∑ b : Fin N, A x b) / (∑ a : Fin N, ∑ b : Fin N, A a b) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn2 V _ _ hcard H _ hTree w x
    have hneN : (Finset.univ : Finset (Fin N)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    have hd_pos : ∀ a : Fin N, 0 < ∑ b : Fin N, A a b := fun a =>
      Finset.sum_pos (fun b _ => hApos a b) hneN
    have hS_pos : 0 < ∑ a : Fin N, ∑ b : Fin N, A a b :=
      Finset.sum_pos (fun a _ => hd_pos a) hneN
    by_cases hn2eq : n = 2
    · subst hn2eq
      have hnt : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
      obtain ⟨u, huw⟩ := exists_ne w
      have hV_eq : ∀ z : V, z = w ∨ z = u := by
        have hpair : ({w, u} : Finset V) = Finset.univ := by
          apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
          rw [Finset.card_univ, hcard, Finset.card_pair huw.symm]
        intro z
        have hz : z ∈ ({w, u} : Finset V) := by rw [hpair]; exact Finset.mem_univ z
        simpa using hz
      have hadj_wu : H.Adj w u := by
        obtain ⟨p, _⟩ := hTree.connected.exists_isPath w u
        have hnil : ¬ p.Nil := fun h => huw (SimpleGraph.Walk.Nil.eq h).symm
        have hsnd : H.Adj w p.snd := p.adj_snd hnil
        rcases hV_eq p.snd with h | h
        · rw [h] at hsnd
          exact absurd hsnd (H.loopless.irrefl w)
        · rwa [← h]
      have hedges : H.edgeFinset = {s(w, u)} := by
        ext e
        induction e using Sym2.ind with
        | _ a b =>
          simp only [mem_edgeFinset, mem_edgeSet, Finset.mem_singleton]
          constructor
          · intro hab
            rcases hV_eq a with rfl | rfl <;> rcases hV_eq b with rfl | rfl
            · exact absurd hab (H.loopless.irrefl _)
            · rfl
            · exact Sym2.eq_swap
            · exact absurd hab (H.loopless.irrefl _)
          · intro he
            rw [Sym2.eq_iff] at he
            rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hadj_wu
            · exact hadj_wu.symm
      have hdeg_w : H.degree w = 1 := by
        have hnb : H.neighborFinset w = {u} := by
          ext z
          simp only [mem_neighborFinset, Finset.mem_singleton]
          constructor
          · intro hz
            rcases hV_eq z with rfl | rfl
            · exact absurd hz (H.loopless.irrefl _)
            · rfl
          · rintro rfl; exact hadj_wu
        rw [SimpleGraph.degree, hnb, Finset.card_singleton]
      have hdeg_u : H.degree u = 1 := by
        have hnb : H.neighborFinset u = {w} := by
          ext z
          simp only [mem_neighborFinset, Finset.mem_singleton]
          constructor
          · intro hz
            rcases hV_eq z with rfl | rfl
            · rfl
            · exact absurd hz (H.loopless.irrefl _)
          · rintro rfl; exact hadj_wu.symm
        rw [SimpleGraph.degree, hnb, Finset.card_singleton]
      have hmu : ∀ φ : V → Fin N,
          treeMeasure H A hA φ = A (φ w) (φ u) / (∑ a : Fin N, ∑ b : Fin N, A a b) := by
        intro φ
        unfold treeMeasure
        rw [hedges, Finset.prod_singleton, evalSym2A_mk]
        have hprod1 : (∏ z : V, (∑ b : Fin N, A (φ z) b) ^ (H.degree z - 1)) = 1 := by
          refine Finset.prod_eq_one fun z _ => ?_
          rcases hV_eq z with rfl | rfl
          · simp [hdeg_w]
          · simp [hdeg_u]
        rw [hprod1, mul_one]
      simp_rw [hmu]
      let eqv : (Fin N × Fin N) ≃ (V → Fin N) :=
        { toFun := fun p z => if z = w then p.1 else p.2
          invFun := fun φ => (φ w, φ u)
          left_inv := fun ⟨a, b⟩ => Prod.ext (if_pos rfl) (if_neg huw)
          right_inv := fun φ => by
            funext z
            rcases hV_eq z with rfl | rfl <;> simp [huw] }
      rw [← Equiv.sum_comp eqv, Fintype.sum_prod_type]
      simp only [eqv, Equiv.coe_fn_mk, ↓reduceIte, huw]
      simp only [Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte, ← Finset.sum_div]
    · have hn3 : 3 ≤ n := by omega
      have hnt : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
      obtain ⟨v₁, v₂, hv12, hdeg1, hdeg2⟩ := hTree.exists_ne_and_degree_eq_one
      have hex_leaf : ∃ v : V, v ≠ w ∧ H.degree v = 1 := by
        by_cases h1 : v₁ = w
        · exact ⟨v₂, fun h => hv12 (h1.trans h.symm), hdeg2⟩
        · exact ⟨v₁, h1, hdeg1⟩
      obtain ⟨v, hvw, hdegv⟩ := hex_leaf
      obtain ⟨p, hp_adj, hp_uniq⟩ := SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp hdegv
      have hpv : p ≠ v := (H.ne_of_adj hp_adj).symm
      let V' := { z : V // z ∈ ({v}ᶜ : Set V) }
      let H' : SimpleGraph V' := H.induce ({v}ᶜ : Set V)
      have hcard' : Fintype.card V' = n - 1 := by
        have hcompl : Fintype.card V' = Fintype.card V - 1 := by
          dsimp only [V']
          rw [Fintype.card_congr (Equiv.subtypeEquivRight fun z => Set.mem_compl_singleton_iff),
            Fintype.card_subtype_compl, Fintype.card_subtype_eq]
        omega
      have hTree' : H'.IsTree := isTree_induce_compl_of_degree_one hTree hdegv
      let w' : V' := ⟨w, by simp [hvw.symm]⟩
      let p' : V' := ⟨p, by simp [hpv]⟩
      have hdeg_p' : 1 ≤ H'.degree p' := degree_pos_of_isTree hTree' (by omega) p'
      have hdeg_p : H.degree p = H'.degree p' + 1 := by
        have hnb : H.neighborFinset p =
            insert v ((H'.neighborFinset p').image Subtype.val) := by
          ext z
          simp only [mem_neighborFinset, Finset.mem_insert, Finset.mem_image]
          constructor
          · intro hpz
            by_cases hzv : z = v
            · exact Or.inl hzv
            · right
              refine ⟨⟨z, by simp [hzv]⟩, ?_, rfl⟩
              exact hpz
          · rintro (rfl | ⟨⟨z, hz⟩, hpz, rfl⟩)
            · exact hp_adj.symm
            · exact hpz
        have hv_not : v ∉ (H'.neighborFinset p').image Subtype.val := by
          simp only [Finset.mem_image, not_exists, not_and]
          intro z _ hzv
          exact z.2 hzv
        rw [SimpleGraph.degree, hnb, Finset.card_insert_of_notMem hv_not,
          Finset.card_image_of_injective _ Subtype.val_injective]
        rfl
      have hdeg_other : ∀ z' : V', z' ≠ p' → H.degree z'.1 = H'.degree z' := by
        intro z' hz'p
        have hzv_not_adj : ¬ H.Adj z'.1 v := by
          intro hadj
          exact hz'p (Subtype.ext (hp_uniq z'.1 hadj.symm))
        have hnb : H.neighborFinset z'.1 = (H'.neighborFinset z').image Subtype.val := by
          ext u
          simp only [mem_neighborFinset, Finset.mem_image]
          constructor
          · intro hu
            have huv : u ≠ v := fun h => hzv_not_adj (h ▸ hu)
            exact ⟨⟨u, by simp [huv]⟩, hu, rfl⟩
          · rintro ⟨⟨u, _⟩, hu, rfl⟩
            exact hu
        rw [SimpleGraph.degree, hnb, Finset.card_image_of_injective _ Subtype.val_injective]
        rfl
      have hedges : H.edgeFinset =
          insert s(p, v) (H'.edgeFinset.image (Sym2.map Subtype.val)) := by
        ext e
        induction e using Sym2.ind with
        | _ a b =>
          simp only [mem_edgeFinset, mem_edgeSet, Finset.mem_insert, Finset.mem_image]
          constructor
          · intro hab
            by_cases hav : a = v
            · subst hav
              have hbp : b = p := hp_uniq b hab
              subst hbp
              exact Or.inl Sym2.eq_swap
            · by_cases hbv : b = v
              · subst hbv
                have hap : a = p := hp_uniq a hab.symm
                subst hap
                exact Or.inl rfl
              · right
                refine ⟨s(⟨a, by simp [hav]⟩, ⟨b, by simp [hbv]⟩), hab, rfl⟩
          · rintro (he | ⟨e', he', hmap⟩)
            · rw [Sym2.eq_iff] at he
              rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact hp_adj.symm
              · exact hp_adj
            · induction e' using Sym2.ind with
              | _ a' b' =>
                simp only [Sym2.map_mk, Sym2.eq_iff] at hmap
                rcases hmap with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · exact he'
                · exact he'.symm
      have hpv_notMem : s(p, v) ∉ H'.edgeFinset.image (Sym2.map Subtype.val) := by
        simp only [Finset.mem_image, not_exists, not_and]
        intro e' _ he'
        induction e' using Sym2.ind with
        | _ a' b' =>
          simp only [Sym2.map_mk, Sym2.eq_iff] at he'
          rcases he' with ⟨_, hb⟩ | ⟨ha, _⟩
          · exact b'.2 hb
          · exact a'.2 ha
      have hmap_inj : Function.Injective (Sym2.map (Subtype.val : V' → V)) :=
        Sym2.map.injective Subtype.val_injective
      have hfactor : ∀ φ : V → Fin N,
          treeMeasure H A hA φ =
            treeMeasure H' A hA (fun z' => φ z'.1) *
              (A (φ p) (φ v) / (∑ b : Fin N, A (φ p) b)) := by
        intro φ
        have hnum : (∏ e ∈ H.edgeFinset, evalSym2A A hA φ e) =
            A (φ p) (φ v) * ∏ e' ∈ H'.edgeFinset, evalSym2A A hA (fun z' => φ z'.1) e' := by
          rw [hedges, Finset.prod_insert hpv_notMem,
            Finset.prod_image (fun _ _ _ _ h => hmap_inj h), evalSym2A_mk]
          congr 1
          refine Finset.prod_congr rfl fun e' _ => ?_
          induction e' using Sym2.ind with
          | _ a' b' => rfl
        have hden : (∏ z : V, (∑ b : Fin N, A (φ z) b) ^ (H.degree z - 1)) =
            (∑ b : Fin N, A (φ p) b) *
              ∏ z' : V', (∑ b : Fin N, A (φ z'.1) b) ^ (H'.degree z' - 1) := by
          have hsplitV : (∏ z : V, (∑ b : Fin N, A (φ z) b) ^ (H.degree z - 1)) =
              (∑ b : Fin N, A (φ v) b) ^ (H.degree v - 1) *
                ∏ z' : V', (∑ b : Fin N, A (φ z'.1) b) ^ (H.degree z'.1 - 1) := by
            rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ v)]
            congr 1
            refine Finset.prod_bij (fun z hz => (⟨z, by simpa using (Finset.mem_erase.mp hz).1⟩ : V'))
              (fun _ _ => Finset.mem_univ _)
              (fun _ _ _ _ h => congrArg Subtype.val h)
              (fun z' _ => ⟨z'.1, Finset.mem_erase.mpr
                ⟨Set.mem_compl_singleton_iff.mp z'.2, Finset.mem_univ _⟩, rfl⟩)
              (fun _ _ => rfl)
          rw [hsplitV, hdegv, Nat.sub_self, pow_zero, one_mul]
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ p'),
            ← Finset.mul_prod_erase Finset.univ
              (fun z' : V' => (∑ b : Fin N, A (φ z'.1) b) ^ (H'.degree z' - 1)) (Finset.mem_univ p')]
          have hrest :
              ∏ z' ∈ Finset.univ.erase p', (∑ b : Fin N, A (φ z'.1) b) ^ (H.degree z'.1 - 1) =
              ∏ z' ∈ Finset.univ.erase p', (∑ b : Fin N, A (φ z'.1) b) ^ (H'.degree z' - 1) := by
            refine Finset.prod_congr rfl fun z' hz' => ?_
            rw [hdeg_other z' (Finset.ne_of_mem_erase hz')]
          rw [hrest, ← mul_assoc]
          congr 1
          change (∑ b : Fin N, A (φ p) b) ^ (H.degree p - 1) =
            (∑ b : Fin N, A (φ p) b) * (∑ b : Fin N, A (φ p) b) ^ (H'.degree p' - 1)
          have hexp : H.degree p - 1 = (H'.degree p' - 1) + 1 := by omega
          rw [hexp, pow_succ']
        unfold treeMeasure
        rw [hnum, hden]
        have hdp_ne : (∑ b : Fin N, A (φ p) b) ≠ 0 := ne_of_gt (hd_pos (φ p))
        have hS_ne : (∑ a : Fin N, ∑ b : Fin N, A a b) ≠ 0 := ne_of_gt hS_pos
        have hP_ne : (∏ z' : V', (∑ b : Fin N, A (φ z'.1) b) ^ (H'.degree z' - 1)) ≠ 0 :=
          ne_of_gt (Finset.prod_pos fun z' _ => pow_pos (hd_pos (φ z'.1)) _)
        field_simp [hdp_ne, hS_ne, hP_ne]
      let eqv : ((V' → Fin N) × Fin N) ≃ (V → Fin N) :=
        { toFun := fun q z => if h : z = v then q.2 else q.1 ⟨z, by simp [h]⟩
          invFun := fun φ => (fun z' => φ z'.1, φ v)
          left_inv := fun ⟨φ', y⟩ => by
            ext z
            · have hz : z.1 ≠ v := Set.mem_compl_singleton_iff.mp z.2
              simp [hz]
            · simp
          right_inv := fun φ => by
            funext z
            by_cases h : z = v
            · subst h; simp
            · simp [h] }
      rw [← Equiv.sum_comp eqv, Fintype.sum_prod_type]
      have hterm : ∀ (φ' : V' → Fin N),
          (∑ y : Fin N, if eqv (φ', y) w = x then treeMeasure H A hA (eqv (φ', y)) else 0) =
            if φ' w' = x then treeMeasure H' A hA φ' else 0 := by
        intro φ'
        have hw_eq : ∀ y : Fin N, eqv (φ', y) w = φ' w' := fun y => by
          simp [eqv, hvw.symm, w']
        have hp_eq : ∀ y : Fin N, eqv (φ', y) p = φ' p' := fun y => by
          simp [eqv, hpv, p']
        have hv_eq : ∀ y : Fin N, eqv (φ', y) v = y := fun y => by simp [eqv]
        have hrest_eq : ∀ y : Fin N, (fun z' : V' => eqv (φ', y) z'.1) = φ' := fun y => by
          funext z'
          have hz : z'.1 ≠ v := Set.mem_compl_singleton_iff.mp z'.2
          simp [eqv, hz]
        simp_rw [hw_eq]
        by_cases hwx : φ' w' = x
        · simp only [hwx, ↓reduceIte]
          have hfac : ∀ y : Fin N,
              treeMeasure H A hA (eqv (φ', y)) =
                treeMeasure H' A hA φ' * (A (φ' p') y / (∑ b : Fin N, A (φ' p') b)) := by
            intro y
            rw [hfactor, hrest_eq y, hp_eq y, hv_eq y]
          simp_rw [hfac, ← Finset.mul_sum, ← Finset.sum_div,
            div_self (ne_of_gt (hd_pos (φ' p'))), mul_one]
        · simp [hwx]
      simp_rw [hterm]
      exact ih (n - 1) (by omega) (by omega) V' hcard' H' hTree' w' x

lemma tree_pos_matrix_sidorenko {V : Type} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (hTree : H.IsTree) (hV : 2 ≤ Fintype.card V)
    {N : ℕ} (hN : 1 ≤ N) (A : Fin N → Fin N → ℝ)
    (hA : ∀ a b, A a b = A b a) (hApos : ∀ a b, 0 < A a b) :
    ((1 / (N : ℝ) ^ 2) * ∑ a : Fin N, ∑ b : Fin N, A a b) ^ H.edgeFinset.card ≤
      (1 / (N : ℝ) ^ Fintype.card V) *
        ∑ φ : V → Fin N, ∏ e ∈ H.edgeFinset, evalSym2A A hA φ e := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hneN : (Finset.univ : Finset (Fin N)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  let d : Fin N → ℝ := fun a => ∑ b : Fin N, A a b
  have hd_pos : ∀ a : Fin N, 0 < d a := fun a => Finset.sum_pos (fun b _ => hApos a b) hneN
  let S : ℝ := ∑ a : Fin N, d a
  have hS_pos : 0 < S := Finset.sum_pos (fun a _ => hd_pos a) hneN
  let μ : (V → Fin N) → ℝ := treeMeasure H A hA
  have hμ_pos : ∀ φ, 0 < μ φ := fun φ => treeMeasure_pos H hN A hA hApos φ
  have hmarg : ∀ (w : V) (x : Fin N), (∑ φ : V → Fin N, if φ w = x then μ φ else 0) = d x / S :=
    fun w x => tree_marginal_aux hN A hA hApos (Fintype.card V) hV V rfl H hTree w x
  have hneV : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨w₀⟩ := hneV
  have hμ_sum : ∑ φ : V → Fin N, μ φ = 1 := by
    calc ∑ φ : V → Fin N, μ φ
        = ∑ φ : V → Fin N, ∑ x : Fin N, if φ w₀ = x then μ φ else 0 := by
          refine Finset.sum_congr rfl fun φ _ => ?_
          simp
      _ = ∑ x : Fin N, ∑ φ : V → Fin N, if φ w₀ = x then μ φ else 0 := Finset.sum_comm
      _ = ∑ x : Fin N, d x / S := by simp_rw [hmarg w₀]
      _ = S / S := by rw [← Finset.sum_div]
      _ = 1 := div_self (ne_of_gt hS_pos)
  let Z : ℝ := ∑ φ : V → Fin N, ∏ e ∈ H.edgeFinset, evalSym2A A hA φ e
  have hZ_pos : 0 < Z := by
    have hneF : (Finset.univ : Finset (V → Fin N)).Nonempty :=
      ⟨fun _ => ⟨0, by omega⟩, Finset.mem_univ _⟩
    refine Finset.sum_pos (fun φ _ => Finset.prod_pos fun e _ => ?_) hneF
    induction e using Sym2.ind with
    | _ u v => exact hApos (φ u) (φ v)
  let Wf : (V → Fin N) → ℝ := fun φ => S * ∏ v : V, d (φ v) ^ (H.degree v - 1)
  have hWf_pos : ∀ φ, 0 < Wf φ := fun φ =>
    mul_pos hS_pos (Finset.prod_pos fun v _ => pow_pos (hd_pos (φ v)) _)
  have hμW : ∀ φ, μ φ * Wf φ = ∏ e ∈ H.edgeFinset, evalSym2A A hA φ e := by
    intro φ
    dsimp only [μ, treeMeasure, Wf, S, d]
    exact div_mul_cancel₀ _ (ne_of_gt (hWf_pos φ))
  have hjensen1 : ∑ φ : V → Fin N, μ φ * Real.log (Wf φ) ≤ Real.log Z := by
    have h := strictConcaveOn_log_Ioi.concaveOn.le_map_sum
      (t := Finset.univ) (w := μ) (p := Wf)
      (fun φ _ => le_of_lt (hμ_pos φ)) hμ_sum (fun φ _ => hWf_pos φ)
    simp only [smul_eq_mul] at h
    simpa [Z, hμW] using h
  have hlog_Wf : ∀ φ : V → Fin N,
      Real.log (Wf φ) = Real.log S + ∑ v : V, ((H.degree v - 1 : ℕ) : ℝ) * Real.log (d (φ v)) := by
    intro φ
    dsimp only [Wf]
    rw [Real.log_mul (ne_of_gt hS_pos)
        (ne_of_gt (Finset.prod_pos fun v _ => pow_pos (hd_pos (φ v)) _)),
      Real.log_prod (fun v _ => ne_of_gt (pow_pos (hd_pos (φ v)) _))]
    congr 1
    refine Finset.sum_congr rfl fun v _ => Real.log_pow _ _
  have hsum_marg : ∀ v : V,
      ∑ φ : V → Fin N, μ φ * Real.log (d (φ v)) = ∑ x : Fin N, (d x / S) * Real.log (d x) := by
    intro v
    calc ∑ φ : V → Fin N, μ φ * Real.log (d (φ v))
        = ∑ φ : V → Fin N, ∑ x : Fin N, if φ v = x then μ φ * Real.log (d x) else 0 := by
          refine Finset.sum_congr rfl fun φ _ => ?_
          simp
      _ = ∑ x : Fin N, ∑ φ : V → Fin N, if φ v = x then μ φ * Real.log (d x) else 0 :=
          Finset.sum_comm
      _ = ∑ x : Fin N, (∑ φ : V → Fin N, if φ v = x then μ φ else 0) * Real.log (d x) := by
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun φ _ => ?_
          split_ifs <;> simp
      _ = ∑ x : Fin N, (d x / S) * Real.log (d x) := by simp_rw [hmarg v]
  have hdeg_sum_nat : ∑ v : V, (H.degree v - 1) + 1 = H.edgeFinset.card := by
    have hge1 : ∀ v : V, 1 ≤ H.degree v := fun v => degree_pos_of_isTree hTree hV v
    have h1 : ∑ v : V, (H.degree v - 1) + Fintype.card V = ∑ v : V, H.degree v := by
      have hcardV : Fintype.card V = ∑ _v : V, 1 := by simp
      rw [hcardV, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v _ => Nat.sub_add_cancel (hge1 v)
    have h2 : ∑ v : V, H.degree v = 2 * H.edgeFinset.card := H.sum_degrees_eq_twice_card_edges
    have h3 : H.edgeFinset.card + 1 = Fintype.card V := hTree.card_edgeFinset
    omega
  have hdeg_sum_real : ∑ v : V, ((H.degree v - 1 : ℕ) : ℝ) = (H.edgeFinset.card : ℝ) - 1 := by
    have hcast : (∑ v : V, ((H.degree v - 1 : ℕ) : ℝ)) + 1 = (H.edgeFinset.card : ℝ) := by
      exact_mod_cast hdeg_sum_nat
    linarith
  have hentropy : Real.log (S / (N : ℝ)) ≤ ∑ x : Fin N, (d x / S) * Real.log (d x) := by
    have hw_nn : ∀ x ∈ (Finset.univ : Finset (Fin N)), 0 ≤ d x / S :=
      fun x _ => div_nonneg (le_of_lt (hd_pos x)) (le_of_lt hS_pos)
    have hw_sum : ∑ x : Fin N, d x / S = 1 := by
      rw [← Finset.sum_div, div_self (ne_of_gt hS_pos)]
    have hj2 := strictConcaveOn_log_Ioi.concaveOn.le_map_sum
      (t := Finset.univ) (w := fun x => d x / S) (p := fun x => (d x)⁻¹)
      hw_nn hw_sum (fun x _ => inv_pos.mpr (hd_pos x))
    simp only [smul_eq_mul, Real.log_inv] at hj2
    have hsum_inv : ∑ x : Fin N, d x / S * (d x)⁻¹ = (N : ℝ) / S := by
      have hterm : ∀ x : Fin N, d x / S * (d x)⁻¹ = 1 / S := by
        intro x
        field_simp [ne_of_gt (hd_pos x), ne_of_gt hS_pos]
      simp_rw [hterm]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one_div]
    rw [hsum_inv] at hj2
    have hlog_neg : Real.log ((N : ℝ) / S) = -Real.log (S / (N : ℝ)) := by
      rw [Real.log_div (ne_of_gt hNpos) (ne_of_gt hS_pos),
        Real.log_div (ne_of_gt hS_pos) (ne_of_gt hNpos)]
      ring
    have hneg_sum : ∑ x : Fin N, d x / S * -Real.log (d x) =
        -(∑ x : Fin N, d x / S * Real.log (d x)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun x _ => by ring
    rw [hlog_neg, hneg_sum] at hj2
    linarith
  have hlog_lhs_eq :
      ∑ φ : V → Fin N, μ φ * Real.log (Wf φ) =
        Real.log S + ((H.edgeFinset.card : ℝ) - 1) * ∑ x : Fin N, (d x / S) * Real.log (d x) := by
    simp_rw [hlog_Wf, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hμ_sum, one_mul]
    congr 1
    calc ∑ φ : V → Fin N, μ φ * ∑ v : V, ((H.degree v - 1 : ℕ) : ℝ) * Real.log (d (φ v))
        = ∑ φ : V → Fin N, ∑ v : V, μ φ * (((H.degree v - 1 : ℕ) : ℝ) * Real.log (d (φ v))) :=
          Finset.sum_congr rfl fun φ _ => Finset.mul_sum _ _ _
      _ = ∑ v : V, ∑ φ : V → Fin N, μ φ * (((H.degree v - 1 : ℕ) : ℝ) * Real.log (d (φ v))) :=
          Finset.sum_comm
      _ = ∑ v : V, ((H.degree v - 1 : ℕ) : ℝ) * ∑ x : Fin N, (d x / S) * Real.log (d x) := by
          refine Finset.sum_congr rfl fun v _ => ?_
          rw [← hsum_marg v, Finset.mul_sum]
          refine Finset.sum_congr rfl fun φ _ => by ring
      _ = ((H.edgeFinset.card : ℝ) - 1) * ∑ x : Fin N, (d x / S) * Real.log (d x) := by
          rw [← Finset.sum_mul, hdeg_sum_real]
  have he_ge1 : (1 : ℝ) ≤ (H.edgeFinset.card : ℝ) := by
    have : H.edgeFinset.card + 1 = Fintype.card V := hTree.card_edgeFinset
    exact_mod_cast (by omega : 1 ≤ H.edgeFinset.card)
  have hlog_bound :
      Real.log ((N : ℝ) ^ Fintype.card V * ((1 / (N : ℝ) ^ 2) * S) ^ H.edgeFinset.card) ≤
        Real.log Z := by
    have h1 : Real.log S + ((H.edgeFinset.card : ℝ) - 1) * Real.log (S / (N : ℝ)) ≤ Real.log Z := by
      have hmul := mul_le_mul_of_nonneg_left hentropy (by linarith : (0 : ℝ) ≤ (H.edgeFinset.card : ℝ) - 1)
      linarith [hjensen1, hlog_lhs_eq]
    have hVeq : (Fintype.card V : ℝ) = (H.edgeFinset.card : ℝ) + 1 := by
      exact_mod_cast hTree.card_edgeFinset.symm
    have hlog_target :
        Real.log ((N : ℝ) ^ Fintype.card V * ((1 / (N : ℝ) ^ 2) * S) ^ H.edgeFinset.card) =
          Real.log S + ((H.edgeFinset.card : ℝ) - 1) * Real.log (S / (N : ℝ)) := by
      have hpos1 : 0 < (N : ℝ) ^ Fintype.card V := pow_pos hNpos _
      have hpos2 : 0 < ((1 / (N : ℝ) ^ 2) * S) ^ H.edgeFinset.card :=
        pow_pos (mul_pos (by positivity) hS_pos) _
      rw [Real.log_mul (ne_of_gt hpos1) (ne_of_gt hpos2), Real.log_pow, Real.log_pow,
        one_div_mul_eq_div, Real.log_div (ne_of_gt hS_pos) (ne_of_gt (pow_pos hNpos 2)),
        Real.log_pow, Real.log_div (ne_of_gt hS_pos) (ne_of_gt hNpos), hVeq]
      push_cast
      ring
    linarith
  have hpos_lhs : 0 < (N : ℝ) ^ Fintype.card V * ((1 / (N : ℝ) ^ 2) * S) ^ H.edgeFinset.card :=
    mul_pos (pow_pos hNpos _) (pow_pos (mul_pos (by positivity) hS_pos) _)
  have hexp_le : (N : ℝ) ^ Fintype.card V * ((1 / (N : ℝ) ^ 2) * S) ^ H.edgeFinset.card ≤ Z := by
    have := Real.exp_le_exp.mpr hlog_bound
    rwa [Real.exp_log hpos_lhs, Real.exp_log hZ_pos] at this
  have hdiv_le := mul_le_mul_of_nonneg_left hexp_le (by positivity : (0 : ℝ) ≤ 1 / (N : ℝ) ^ Fintype.card V)
  have hcancel : (1 / (N : ℝ) ^ Fintype.card V) *
      ((N : ℝ) ^ Fintype.card V * ((1 / (N : ℝ) ^ 2) * S) ^ H.edgeFinset.card) =
      ((1 / (N : ℝ) ^ 2) * S) ^ H.edgeFinset.card := by
    have hne : (N : ℝ) ^ Fintype.card V ≠ 0 := ne_of_gt (pow_pos hNpos _)
    field_simp [hne]
  rwa [hcancel] at hdiv_le

lemma tree_nonneg_matrix_sidorenko {V : Type} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (hTree : H.IsTree) (hV : 2 ≤ Fintype.card V)
    {N : ℕ} (hN : 1 ≤ N) (A : Fin N → Fin N → ℝ)
    (hA : ∀ a b, A a b = A b a) (hAnn : ∀ a b, 0 ≤ A a b) :
    ((1 / (N : ℝ) ^ 2) * ∑ a : Fin N, ∑ b : Fin N, A a b) ^ H.edgeFinset.card ≤
      (1 / (N : ℝ) ^ Fintype.card V) *
        ∑ φ : V → Fin N, ∏ e ∈ H.edgeFinset, evalSym2A A hA φ e := by
  let eps : ℕ → ℝ := fun r => 1 / ((r : ℝ) + 1)
  have heps_pos : ∀ r : ℕ, 0 < eps r := fun r => by positivity
  have heps_tendsto : Tendsto eps atTop (nhds 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hAeps_symm : ∀ r a b, A a b + eps r = A b a + eps r := fun r a b => by rw [hA a b]
  have hstep : ∀ r : ℕ,
      ((1 / (N : ℝ) ^ 2) * ∑ a : Fin N, ∑ b : Fin N, (A a b + eps r)) ^ H.edgeFinset.card ≤
        (1 / (N : ℝ) ^ Fintype.card V) *
          ∑ φ : V → Fin N, ∏ e ∈ H.edgeFinset,
            evalSym2A (fun a b => A a b + eps r) (hAeps_symm r) φ e := by
    intro r
    exact tree_pos_matrix_sidorenko H hTree hV hN (fun a b => A a b + eps r) (hAeps_symm r)
      (fun a b => by linarith [hAnn a b, heps_pos r])
  have hlhs : Tendsto
      (fun r => ((1 / (N : ℝ) ^ 2) * ∑ a : Fin N, ∑ b : Fin N, (A a b + eps r)) ^ H.edgeFinset.card)
      atTop (nhds (((1 / (N : ℝ) ^ 2) * ∑ a : Fin N, ∑ b : Fin N, A a b) ^ H.edgeFinset.card)) := by
    have h1 : Tendsto (fun r => ∑ a : Fin N, ∑ b : Fin N, (A a b + eps r))
        atTop (nhds (∑ a : Fin N, ∑ b : Fin N, (A a b + 0))) :=
      tendsto_finsetSum _ fun a _ =>
        tendsto_finsetSum _ fun b _ => tendsto_const_nhds.add heps_tendsto
    simpa using (tendsto_const_nhds.mul h1).pow H.edgeFinset.card
  have hrhs : Tendsto
      (fun r => (1 / (N : ℝ) ^ Fintype.card V) *
        ∑ φ : V → Fin N, ∏ e ∈ H.edgeFinset,
          evalSym2A (fun a b => A a b + eps r) (hAeps_symm r) φ e)
      atTop (nhds ((1 / (N : ℝ) ^ Fintype.card V) *
        ∑ φ : V → Fin N, ∏ e ∈ H.edgeFinset, evalSym2A A hA φ e)) := by
    refine tendsto_const_nhds.mul (tendsto_finsetSum _ fun φ _ => ?_)
    refine tendsto_finsetProd _ fun e _ => ?_
    induction e using Sym2.ind with
    | _ u v =>
      simpa [evalSym2A_mk] using (tendsto_const_nhds (x := A (φ u) (φ v))).add heps_tendsto
  exact le_of_tendsto_of_tendsto' hlhs hrhs hstep

end ExtractedCore

/-- **Component 1 (extraction adapter).** The finite tree-matrix
Sidorenko inequality in the draft's original `Sym2.lift`-unfolded form.
This is exactly `ExtractedCore.tree_nonneg_matrix_sidorenko`: the
extracted `evalSym2A A hA φ e` is *defined* as the `Sym2.lift` term in
the goal (the two symmetry-proof components agree by proof
irrelevance), so the extracted lemma applies by definitional
unfolding. Unverified until compiled. -/
theorem tree_nonneg_matrix_sidorenko {V : Type} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (hTree : H.IsTree)
    (hV : 2 ≤ Fintype.card V)
    {N : ℕ} (hN : 1 ≤ N) (A : Fin N → Fin N → ℝ)
    (hA : ∀ a b, A a b = A b a) (hAnn : ∀ a b, 0 ≤ A a b) :
    ((1 / (N : ℝ) ^ 2) * ∑ a : Fin N, ∑ b : Fin N, A a b) ^ H.edgeFinset.card ≤
      (1 / (N : ℝ) ^ Fintype.card V) *
        ∑ φ : V → Fin N, ∏ e ∈ H.edgeFinset,
          Sym2.lift ⟨fun u v => A (φ u) (φ v), fun u v => by rw [hA]⟩ e :=
  ExtractedCore.tree_nonneg_matrix_sidorenko H hTree hV hN A hA hAnn

/-- **Component 2 (new bridge).** Summing the edge-product of the
adjacency indicator over all functions `V → Fin (card W)` counts exactly
the homomorphisms `H →g G`: the product is `1` if the transported
function preserves every edge and `0` otherwise.

Proof outline: reindex along `Fintype.equivFin W`
(`Equiv.piCongrRight` + `Equiv.sum_comp`); per edge the `Sym2.lift`
factor is the indicator of adjacency of the transported endpoints
(Sym2 induction + `Sym2.eq_iff`); `Finset.prod_boole` turns the product
into the indicator of the homomorphism predicate;
`Finset.natCast_card_filter` turns the sum into the cardinality of the
filtered function type; and that subtype is equivalent to `H →g G`,
whose cardinality is `homCount H G` by definition.
Unverified until compiled. -/
theorem sum_prod_adjIndicator_eq_homCount {V W : Type} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W]
    (H : SimpleGraph V) (G : SimpleGraph W)
    [DecidableRel H.Adj] [DecidableRel G.Adj] :
    (∑ φ : V → Fin (Fintype.card W),
      ∏ e ∈ H.edgeFinset,
        Sym2.lift ⟨fun u v => adjIndicator G (φ u) (φ v),
          fun u v => by
            simp only [adjIndicator]
            rw [if_congr (by simp [SimpleGraph.adj_comm]) rfl rfl]⟩ e : ℝ) =
      (homCount H G : ℝ) := by
  classical
  -- The homomorphism predicate on functions `ψ : V → W`.
  let P : (V → W) → Prop := fun ψ => ∀ u v : V, H.Adj u v → G.Adj (ψ u) (ψ v)
  -- Per-function step: for `φ := equivFin ∘ ψ`, the edge product over
  -- the indicator equals the indicator of `P ψ`.
  have hstep : ∀ ψ : V → W,
      (∏ e ∈ H.edgeFinset,
        Sym2.lift ⟨fun u v =>
            adjIndicator G ((Fintype.equivFin W (ψ u))) ((Fintype.equivFin W (ψ v))),
          fun u v => by
            simp only [adjIndicator]
            rw [if_congr (by simp [SimpleGraph.adj_comm]) rfl rfl]⟩ e : ℝ) =
        if P ψ then 1 else 0 := by
    intro ψ
    -- Per-edge: the lift factor is the indicator of the edge predicate.
    have hedge : ∀ e ∈ H.edgeFinset,
        (Sym2.lift ⟨fun u v =>
            adjIndicator G ((Fintype.equivFin W (ψ u))) ((Fintype.equivFin W (ψ v))),
          fun u v => by
            simp only [adjIndicator]
            rw [if_congr (by simp [SimpleGraph.adj_comm]) rfl rfl]⟩ e : ℝ) =
          if (∀ u v : V, e = s(u, v) →
              G.Adj ((Fintype.equivFin W).symm ((Fintype.equivFin W) (ψ u)))
                ((Fintype.equivFin W).symm ((Fintype.equivFin W) (ψ v)))) then 1 else 0 := by
      intro e _
      induction e using Sym2.ind with
      | _ u v =>
        have hiff : (∀ u' v' : V, s(u, v) = s(u', v') →
            G.Adj ((Fintype.equivFin W).symm ((Fintype.equivFin W) (ψ u')))
              ((Fintype.equivFin W).symm ((Fintype.equivFin W) (ψ v')))) ↔
            G.Adj ((Fintype.equivFin W).symm ((Fintype.equivFin W) (ψ u)))
              ((Fintype.equivFin W).symm ((Fintype.equivFin W) (ψ v))) := by
          constructor
          · intro h
            exact h u v rfl
          · intro h u' v' he
            rw [Sym2.eq_iff] at he
            rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact h
            · exact h.symm
        have hlift : (Sym2.lift ⟨fun u v =>
            adjIndicator G ((Fintype.equivFin W (ψ u))) ((Fintype.equivFin W (ψ v))),
          fun u v => by
            simp only [adjIndicator]
            rw [if_congr (by simp [SimpleGraph.adj_comm]) rfl rfl]⟩ s(u, v) : ℝ) =
            adjIndicator G ((Fintype.equivFin W (ψ u))) ((Fintype.equivFin W (ψ v))) := rfl
        rw [hlift]
        simp only [adjIndicator, hiff]
    rw [Finset.prod_congr rfl hedge, Finset.prod_boole]
    -- `∀ e ∈ edgeFinset, (edge predicate at e)` is exactly `P ψ`:
    -- an adjacency `H.Adj u v` is the membership `s(u, v) ∈ edgeFinset`.
    refine if_congr ?_ rfl rfl
    constructor
    · intro h u v huv
      have hmem : s(u, v) ∈ H.edgeFinset :=
        Finset.mem_edgeFinset.mpr (SimpleGraph.mem_edgeSet.mpr huv)
      simpa using h s(u, v) hmem u v rfl
    · intro h e he_mem u v he
      subst he
      have huv : H.Adj u v :=
        SimpleGraph.mem_edgeSet.mp (Finset.mem_edgeFinset.mp he_mem)
      simpa using h u v huv
  -- Reindex the sum along `equivFin`, then count with `P`.
  have hreindex :
      (∑ φ : V → Fin (Fintype.card W),
        ∏ e ∈ H.edgeFinset,
          Sym2.lift ⟨fun u v => adjIndicator G (φ u) (φ v),
            fun u v => by
              simp only [adjIndicator]
              rw [if_congr (by simp [SimpleGraph.adj_comm]) rfl rfl]⟩ e : ℝ) =
        ∑ ψ : V → W, if P ψ then (1 : ℝ) else 0 := by
    rw [← Equiv.sum_comp (Equiv.piCongrRight (fun _ : V => Fintype.equivFin W))
      (fun φ : V → Fin (Fintype.card W) =>
        ∏ e ∈ H.edgeFinset,
          Sym2.lift ⟨fun u v => adjIndicator G (φ u) (φ v),
            fun u v => by
              simp only [adjIndicator]
              rw [if_congr (by simp [SimpleGraph.adj_comm]) rfl rfl]⟩ e : ℝ)]
    exact Finset.sum_congr rfl fun ψ _ => hstep ψ
  rw [hreindex, ← Finset.natCast_card_filter]
  -- `(univ.filter P).card = homCount H G`: both count the subtype
  -- `{ψ // P ψ}`, which is equivalent to `H →g G`.
  have hcard : (Finset.univ.filter P).card = homCount H G := by
    unfold homCount
    rw [← Fintype.card_subtype P]
    refine Fintype.card_congr ?_
    exact
      { toFun := fun ψ => ⟨ψ.1, fun {u v} huv => ψ.2 u v huv⟩
        invFun := fun f => ⟨fun v => f v, fun u v huv => f.map_adj huv⟩
        left_inv := fun ⟨ψ, _⟩ => by
          refine Subtype.ext ?_
          funext v
          rfl
        right_inv := fun f => by
          ext v
          rfl }
  rw [hcard]

/-- **Component 3 (new conversion).** The `K₂` homomorphism density
of `G` is the normalized adjacency-indicator sum.

Proof outline: the indicator sum reindexes along `Fintype.equivFin W`
to `∑ x y, if G.Adj x y then 1 else 0`, whose inner sum is `G.degree x`
(`Finset.natCast_card_filter` + `neighborFinset`); summing the degrees
gives `2 * #G.edgeFinset` (`sum_degrees_eq_twice_card_edges`), and
`homCount (completeGraph (Fin 2)) G = 2 * #G.edgeFinset` is the FC
file's proved `homCount_completeGraph_fin_two_eq_two_mul_card_edgeFinset`.
The rest is field arithmetic with `card W ≠ 0`.
Unverified until compiled. -/
theorem homDensity_completeGraph_fin_two_eq {W : Type} [Fintype W]
    [DecidableEq W] [Nonempty W]
    (G : SimpleGraph W) [DecidableRel G.Adj] :
    homDensity (completeGraph (Fin 2)) G =
      (1 / (Fintype.card W : ℝ) ^ 2) *
        ∑ a : Fin (Fintype.card W), ∑ b : Fin (Fintype.card W),
          adjIndicator G a b := by
  classical
  have hdeg : ∀ x : W,
      (∑ y : W, (if G.Adj x y then (1 : ℝ) else 0)) = (G.degree x : ℝ) := by
    intro x
    have hfilter : (Finset.univ.filter (G.Adj x)) = G.neighborFinset x := by
      ext y
      simp [SimpleGraph.mem_neighborFinset]
    rw [← Finset.natCast_card_filter (G.Adj x) Finset.univ, hfilter]
    rfl
  have hsum : (∑ a : Fin (Fintype.card W), ∑ b : Fin (Fintype.card W),
        adjIndicator G a b) = 2 * (G.edgeFinset.card : ℝ) := by
    have hinner : ∀ a : Fin (Fintype.card W),
        (∑ b : Fin (Fintype.card W), adjIndicator G a b) =
          ∑ y : W, (if G.Adj ((Fintype.equivFin W).symm a) y then (1 : ℝ) else 0) := by
      intro a
      rw [← Equiv.sum_comp (Fintype.equivFin W).symm
        (fun y : W => if G.Adj ((Fintype.equivFin W).symm a) y then (1 : ℝ) else 0)]
      exact Finset.sum_congr rfl fun b _ => rfl
    calc (∑ a : Fin (Fintype.card W), ∑ b : Fin (Fintype.card W), adjIndicator G a b)
        = ∑ a : Fin (Fintype.card W),
            ∑ y : W, (if G.Adj ((Fintype.equivFin W).symm a) y then (1 : ℝ) else 0) :=
          Finset.sum_congr rfl fun a _ => hinner a
      _ = ∑ x : W, ∑ y : W, (if G.Adj x y then (1 : ℝ) else 0) :=
          Equiv.sum_comp (Fintype.equivFin W).symm _
      _ = ∑ x : W, (G.degree x : ℝ) :=
          Finset.sum_congr rfl fun x _ => hdeg x
      _ = ((∑ x : W, G.degree x : ℕ) : ℝ) :=
          (Nat.cast_sum Finset.univ (fun x : W => G.degree x)).symm
      _ = 2 * (G.edgeFinset.card : ℝ) := by
          rw [G.sum_degrees_eq_twice_card_edges]
          push_cast
          ring
  have hW : (Fintype.card W : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp Fintype.card_pos)
  unfold homDensity
  rw [SidorenkoConjecture.homCount_completeGraph_fin_two_eq_two_mul_card_edgeFinset,
    Fintype.card_fin, hsum]
  push_cast
  field_simp [hW]
  ring

end SidorenkoTreeDraft

namespace SidorenkoConjecture

open Finset SimpleGraph

/-- **Case: `H` is a tree (Sidorenko 1993).** — statement copied
byte-for-byte from the FC declaration (lines 737–743 of the vendored file);
proof assembled from the three components above plus the FC file's own
proved subsingleton base case. -/
theorem sidorenko_tree {V W : Type} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W] [Nonempty W]
    (H : SimpleGraph V) (G : SimpleGraph W)
    [DecidableRel H.Adj] [DecidableRel G.Adj]
    (hTree : H.IsTree) :
    homDensity (completeGraph (Fin 2)) G ^ (H.edgeFinset.card) ≤ homDensity H G := by
  classical
  have : Nonempty V := hTree.nonempty
  by_cases hSub : Subsingleton V
  · exact sidorenko_tree_subsingleton H G
  · -- `|V| ≥ 2`: apply the finite tree-matrix inequality to `A = adjIndicator G`.
    have hV : 2 ≤ Fintype.card V := by
      by_contra hlt
      push_neg at hlt
      exact hSub (Fintype.card_le_one_iff_subsingleton.mp (by omega))
    have hN : 1 ≤ Fintype.card W := Fintype.card_pos
    have hA : ∀ a b, adjIndicator G a b = adjIndicator G b a := by
      intro a b
      simp only [SidorenkoTreeDraft.adjIndicator]
      rw [if_congr (by simp [SimpleGraph.adj_comm]) rfl rfl]
    have hAnn : ∀ a b, 0 ≤ adjIndicator G a b := by
      intro a b
      simp only [SidorenkoTreeDraft.adjIndicator]
      split <;> norm_num
    have hstep := SidorenkoTreeDraft.tree_nonneg_matrix_sidorenko H hTree hV hN
      (SidorenkoTreeDraft.adjIndicator G) hA hAnn
    rw [SidorenkoTreeDraft.sum_prod_adjIndicator_eq_homCount H G] at hstep
    rw [← SidorenkoTreeDraft.homDensity_completeGraph_fin_two_eq G] at hstep
    -- hstep : homDensity K₂ G ^ e(H) ≤ (1 / card W ^ card V) * homCount H G,
    -- and homDensity H G = homCount H G / card W ^ card V by definition.
    rw [homDensity, one_div, ← div_eq_mul_inv]
    exact hstep

theorem OMA.solution : type_of% @SidorenkoConjecture.sidorenko_tree :=
  @SidorenkoConjecture.sidorenko_tree

end SidorenkoConjecture
