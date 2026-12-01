import C6LovaszBase

/-!
# Erdős Problem 583 — Minimal Counterexample Structural Theorems (Coworker 6)

Zero-sorry Lean 4 formalization of deep structural reductions for Gallai's Conjecture:
1. `strip_empty_subgraphs`: removing edge-empty subgraphs preserves `IsDecomposition`.
2. `leaf_attachment_endpoint`: for ANY odd-order connected graph `H` on `m` vertices and any
   vertex `x`, assuming Gallai's conjecture at order `m + 1`, either `H` decomposes into `≤ m / 2`
   paths OR `H` decomposes into `≤ (m + 1) / 2` paths with `x` as an endpoint of a non-trivial path!
3. `odd_order_cut_vertex_reduces` (**Odd-Order 2-Connectivity**):
   any odd-order connected graph `G` splitting at a cut-vertex `x` into two connected sides
   `G₁, G₂` of sizes `≥ 2` reduces unconditionally to strictly smaller orders!
-/

set_option linter.style.moduleDocstring false

open SimpleGraph Erdos583.C6Api Erdos583.C6Lovasz

namespace Erdos583.C6MinCE

/-- Gallai's path decomposition predicate for a graph `G` with budget `k`. -/
def HasPathDecomp {V : Type*} (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ D : Finset G.Subgraph,
    (∀ H ∈ D, Erdos583.IsPathSubgraph H) ∧
    IsDecomposition G D ∧
    D.card ≤ k

/-! ## 1. Stripping Edge-Empty Subgraphs -/

lemma strip_empty_subgraphs {V : Type*} {G : SimpleGraph V} {D : Finset G.Subgraph}
    (hD : IsDecomposition G D) :
    ∃ D' : Finset G.Subgraph,
      D' ⊆ D ∧
      (∀ H ∈ D', H.edgeSet.Nonempty) ∧
      IsDecomposition G D' ∧
      D'.card ≤ D.card := by
  classical
  let D' := D.filter (fun H => H.edgeSet.Nonempty)
  refine ⟨D', Finset.filter_subset _ D, fun H hH => (Finset.mem_filter.mp hH).2, ?_,
    Finset.card_filter_le _ _⟩
  constructor
  · intro H₁ hH₁ H₂ hH₂ hne
    exact hD.1 (Finset.filter_subset _ D hH₁) (Finset.filter_subset _ D hH₂) hne
  · rw [← hD.2]
    ext e
    simp only [D', Set.mem_iUnion, Finset.mem_filter, exists_prop]
    constructor
    · rintro ⟨H, ⟨hHD, _⟩, he⟩; exact ⟨H, hHD, he⟩
    · rintro ⟨H, hHD, he⟩; exact ⟨H, ⟨hHD, ⟨e, he⟩⟩, he⟩

/-! ## 2. Leaf-Attachment Endpoint Theorem for Odd-Order Graphs -/

/-- Graph `H` with a single new pendant leaf `none` attached to `some x`. -/
def attachLeaf {W : Type*} (H : SimpleGraph W) (x : W) : SimpleGraph (Option W) where
  Adj a b := match a, b with
    | some u, some v => H.Adj u v
    | none, some v => v = x
    | some u, none => u = x
    | none, none => False
  symm := ⟨by
    rintro (_ | u) (_ | v) h
    · exact h
    · exact h
    · exact h
    · exact h.symm⟩
  loopless := ⟨by
    rintro (_ | u) h
    · exact h
    · exact H.loopless.irrefl u h⟩

lemma attachLeaf_connected {W : Type*} {H : SimpleGraph W} (hH : H.Connected) (x : W) :
    (attachLeaf H x).Connected := by
  have : Nonempty (Option W) := ⟨none⟩
  refine SimpleGraph.Connected.mk fun a b => ?_
  have hreach_x : ∀ w : Option W, (attachLeaf H x).Reachable (some x) w := by
    rintro (_ | u)
    · exact Adj.reachable (show (attachLeaf H x).Adj (some x) none from rfl)
    · obtain ⟨p⟩ := hH x u
      let f : H →g attachLeaf H x := ⟨some, fun h => h⟩
      exact ⟨p.map f⟩
  exact (hreach_x a).symm.trans (hreach_x b)

/-- Embedding `H →g attachLeaf H x`. -/
def attachLeafHom {W : Type*} (H : SimpleGraph W) (x : W) : H →g attachLeaf H x where
  toFun := some
  map_rel' h := h

/-- Pullback of a walk in `attachLeaf H x` avoiding `none` to a walk in `H`. -/
def walkPullback {W : Type*} {H : SimpleGraph W} {x : W} :
    ∀ {u v : W} (p : (attachLeaf H x).Walk (some u) (some v)),
      none ∉ p.support → H.Walk u v
  | _, _, Walk.nil, _ => Walk.nil
  | _, _, @Walk.cons _ _ _ none _ _ _, hnone =>
      False.elim (hnone (by simp [Walk.support_cons]))
  | _, _, @Walk.cons _ _ _ (some _) _ h p', hnone =>
      Walk.cons h (walkPullback p' (fun hm => hnone (by simp [Walk.support_cons, hm])))

lemma walkPullback_map {W : Type*} {H : SimpleGraph W} {x : W} :
    ∀ {u v : W} (p : (attachLeaf H x).Walk (some u) (some v)) (hn : none ∉ p.support),
      (walkPullback p hn).map (attachLeafHom H x) = p
  | _, _, Walk.nil, _ => by rw [walkPullback]; rfl
  | _, _, @Walk.cons _ _ _ none _ _ _, hn => False.elim (hn (by simp [Walk.support_cons]))
  | _, _, @Walk.cons _ _ _ (some _) _ h p', hn => by
    simp only [walkPullback]
    exact congrArg (Walk.cons h) (walkPullback_map p' _)

lemma walkPullback_isPath {W : Type*} {H : SimpleGraph W} {x : W}
    {u v : W} (p : (attachLeaf H x).Walk (some u) (some v)) (hn : none ∉ p.support)
    (hp : p.IsPath) : (walkPullback p hn).IsPath := by
  have hmap := walkPullback_map p hn
  have hnodup : (walkPullback p hn).support.Nodup := by
    have hsup : ((walkPullback p hn).map (attachLeafHom H x)).support =
        (walkPullback p hn).support.map some := Walk.support_map _ _
    rw [hmap] at hsup
    exact List.Nodup.of_map some (hsup ▸ hp.support_nodup)
  exact (Walk.isPath_def _).mpr hnodup

lemma walkPullback_edgeSet {W : Type*} {H : SimpleGraph W} {x : W}
    {u v : W} (p : (attachLeaf H x).Walk (some u) (some v)) (hn : none ∉ p.support) :
    Sym2.map some '' (walkPullback p hn).toSubgraph.edgeSet = p.toSubgraph.edgeSet := by
  have h := walkPullback_map p hn
  change Sym2.map (attachLeafHom H x) '' (walkPullback p hn).toSubgraph.edgeSet = p.toSubgraph.edgeSet
  rw [← Subgraph.edgeSet_map, ← Walk.toSubgraph_map, h]
  rfl

/-- **Leaf-Attachment Endpoint Lemma**:
For any connected graph `H` on ODD order `m` and any vertex `x`, if Gallai's conjecture holds for
`attachLeaf H x` (order `m + 1`), then EITHER `H` decomposes into `≤ m / 2` paths (saving 1 path!),
OR `H` decomposes into `≤ (m + 1) / 2` paths with `x` as an endpoint of a non-trivial path. -/
theorem leaf_attachment_endpoint {W : Type*} [Fintype W]
    (H : SimpleGraph W) (x : W)
    (hodd : Odd (Fintype.card W))
    (hplus : HasPathDecomp (attachLeaf H x) ((Fintype.card W + 1 + 1) / 2)) :
    HasPathDecomp H (Fintype.card W / 2) ∨
    (∃ D : Finset H.Subgraph,
      (∀ K ∈ D, Erdos583.IsPathSubgraph K) ∧
      IsDecomposition H D ∧
      D.card ≤ (Fintype.card W + 1) / 2 ∧
      ∃ (y : W) (p : H.Walk x y), p.IsPath ∧ x ≠ y ∧ p.toSubgraph ∈ D) := by
  classical
  have hbud : (Fintype.card W + 1 + 1) / 2 = (Fintype.card W + 1) / 2 := by
    rcases hodd with ⟨k, hk⟩; omega
  rw [hbud] at hplus
  obtain ⟨D₀, hP₀, hDec₀, hCard₀⟩ := hplus
  obtain ⟨D, hDsub, hDne, hDec, hDle⟩ := strip_empty_subgraphs hDec₀
  have hP : ∀ K ∈ D, Erdos583.IsPathSubgraph K := fun K hK => hP₀ K (hDsub hK)
  have hCard : D.card ≤ (Fintype.card W + 1) / 2 := le_trans hDle hCard₀
  -- The pendant edge `e₀ = s(none, some x)` belongs to some `K₀ ∈ D`.
  have he₀ : s((none : Option W), some x) ∈ (attachLeaf H x).edgeSet := rfl
  rw [← hDec.2] at he₀
  rcases Set.mem_iUnion₂.mp he₀ with ⟨K₀, hK₀D, he₀K₀⟩
  -- Every `K ∈ D.erase K₀` avoids `e₀`, hence avoids `none` completely!
  have havoid_other : ∀ K ∈ D.erase K₀, ∃ K' : H.Subgraph,
      Erdos583.IsPathSubgraph K' ∧
      Sym2.map some '' K'.edgeSet = K.edgeSet := by
    intro K hK
    rcases Finset.mem_erase.mp hK with ⟨hKne, hKD⟩
    have hdisj : Disjoint K.edgeSet K₀.edgeSet := hDec.1 hKD hK₀D hKne
    have he₀_not : s((none : Option W), some x) ∉ K.edgeSet :=
      fun hm => Set.disjoint_left.mp hdisj hm he₀K₀
    rcases hP K hKD with ⟨a, b, p, hp, rfl⟩
    have hnone_not : none ∉ p.support := by
      intro hmem
      have hne_edges := hDne p.toSubgraph hKD
      have hnil : ¬p.Nil := by
        intro hn
        cases p with
        | nil =>
          rcases hne_edges with ⟨e, he⟩
          simp at he
        | cons _ _ => exact absurd hn (by intro h; cases h)
      rw [Walk.mem_support_iff_exists_mem_edges_of_not_nil hnil] at hmem
      rcases hmem with ⟨e, he_p, hnone_e⟩
      induction e using Sym2.ind with | _ u₁ u₂ =>
      have hadj : (attachLeaf H x).Adj u₁ u₂ := p.adj_of_mem_edges he_p
      simp only [Sym2.mem_iff] at hnone_e
      rcases hnone_e with rfl | rfl
      · cases u₂ with
        | none => exact hadj
        | some v₂ =>
          have hv₂ : v₂ = x := hadj
          subst hv₂
          exact he₀_not ((Walk.mem_edges_toSubgraph p).mpr he_p)
      · cases u₁ with
        | none => exact hadj
        | some v₁ =>
          have hv₁ : v₁ = x := hadj
          subst hv₁
          rw [Sym2.eq_swap] at he_p
          exact he₀_not ((Walk.mem_edges_toSubgraph p).mpr he_p)
    cases a with
    | none => exact absurd (Walk.start_mem_support p) hnone_not
    | some u =>
      cases b with
      | none => exact absurd (Walk.end_mem_support p) hnone_not
      | some v =>
        refine ⟨(walkPullback p hnone_not).toSubgraph,
          ⟨u, v, walkPullback p hnone_not, walkPullback_isPath p hnone_not hp, rfl⟩,
          walkPullback_edgeSet p hnone_not⟩
  -- Analyze `K₀`: `none` has degree 1 in `attachLeaf H x`, so `none` MUST be an endpoint of `K₀`!
  have hK₀_path : ∃ (z : W) (p₁ : H.Walk x z), p₁.IsPath ∧
      K₀.edgeSet = insert s((none : Option W), some x) (Sym2.map some '' p₁.toSubgraph.edgeSet) := by
    rcases hP K₀ hK₀D with ⟨a, b, p, hp, rfl⟩
    have hnone_end : a = none ∨ b = none := by
      by_contra hne
      push Not at hne
      have hdeg := even_incEdges_of_isPath_of_ne_endpoints hp (Ne.symm hne.1) (Ne.symm hne.2)
      have hcard1 : (incEdges p.toSubgraph none).card = 1 := by
        have hsub_eq : incEdges p.toSubgraph none = {s((none : Option W), some x)} := by
          ext e
          induction e using Sym2.ind with | _ u₁ u₂ =>
          simp only [incEdges, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
            Subgraph.mem_edgeSet, Sym2.mem_iff]
          constructor
          · rintro ⟨hadj_sub, rfl | rfl⟩
            · have hadj := p.toSubgraph.adj_sub hadj_sub
              cases u₂ with
              | none => exact False.elim hadj
              | some v₂ => have hv₂ : v₂ = x := hadj; subst hv₂; rfl
            · have hadj := p.toSubgraph.adj_sub hadj_sub
              cases u₁ with
              | none => exact False.elim hadj
              | some v₁ => have hv₁ : v₁ = x := hadj; subst hv₁; exact Sym2.eq_swap
          · intro heq
            simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at heq
            rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact ⟨he₀K₀, Or.inl rfl⟩
            · exact ⟨p.toSubgraph.adj_symm he₀K₀, Or.inr rfl⟩
        rw [hsub_eq, Finset.card_singleton]
      rw [hcard1] at hdeg
      exact (by decide : ¬Even (1 : ℕ)) hdeg
    have horient : ∃ (c : Option W) (q : (attachLeaf H x).Walk none c),
        q.IsPath ∧ q.toSubgraph.edgeSet = p.toSubgraph.edgeSet := by
      rcases hnone_end with rfl | rfl
      · exact ⟨b, p, hp, rfl⟩
      · exact ⟨a, p.reverse, hp.reverse, by rw [Walk.toSubgraph_reverse]⟩
    rcases horient with ⟨c, q, hq, hq_edge⟩
    cases q with
    | nil =>
      rw [← hq_edge] at he₀K₀
      simp at he₀K₀
    | cons hstep q' =>
      rename_i mid
      cases mid with
      | none => exact False.elim hstep
      | some w =>
        have hwx : w = x := hstep
        subst hwx
        have hq'_iff := (Walk.cons_isPath_iff hstep q').mp hq
        have hq'_path : q'.IsPath := hq'_iff.1
        have hnone_not_q' : none ∉ q'.support := hq'_iff.2
        cases c with
        | none => exact absurd (Walk.end_mem_support q') hnone_not_q'
        | some z =>
          refine ⟨z, walkPullback q' hnone_not_q', walkPullback_isPath q' hnone_not_q' hq'_path, ?_⟩
          rw [← hq_edge, walkPullback_edgeSet q' hnone_not_q']
          ext e
          simp only [Walk.mem_edges_toSubgraph, Walk.edges_cons, List.mem_cons, Set.mem_insert_iff]
  -- Pull back all paths in `D.erase K₀` to `H`:
  choose pull hpull_P hpull_edge using fun (K : {K // K ∈ D.erase K₀}) => havoid_other K.val K.property
  let D_rest : Finset H.Subgraph := (D.erase K₀).attach.image pull
  have hD_rest_card : D_rest.card ≤ D.card - 1 := by
    calc D_rest.card ≤ (D.erase K₀).attach.card := Finset.card_image_le
      _ = (D.erase K₀).card := Finset.card_attach
      _ = D.card - 1 := Finset.card_erase_of_mem hK₀D
  have hD_rest_disj : (D_rest : Set H.Subgraph).PairwiseDisjoint (fun K => K.edgeSet) := by
    intro M₁ hM₁ M₂ hM₂ hne
    simp only [D_rest, Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_attach,
      true_and] at hM₁ hM₂
    rcases hM₁ with ⟨K₁, rfl⟩
    rcases hM₂ with ⟨K₂, rfl⟩
    have hKne : K₁.val ≠ K₂.val := fun h => hne (by congr 1; exact Subtype.ext h)
    have hd := hDec.1 (Finset.mem_of_mem_erase K₁.property) (Finset.mem_of_mem_erase K₂.property) hKne
    change Disjoint (pull K₁).edgeSet (pull K₂).edgeSet
    rw [Set.disjoint_left]
    intro e he₁ he₂
    have hm1 : Sym2.map some e ∈ K₁.val.edgeSet := by rw [← hpull_edge K₁]; exact ⟨e, he₁, rfl⟩
    have hm2 : Sym2.map some e ∈ K₂.val.edgeSet := by rw [← hpull_edge K₂]; exact ⟨e, he₂, rfl⟩
    exact Set.disjoint_left.mp hd hm1 hm2
  -- Helper: `Sym2.map some e ≠ s(none, some x)`.
  have hne_e₀ : ∀ e : Sym2 W, Sym2.map some e ≠ s((none : Option W), some x) := by
    intro e h
    induction e using Sym2.ind with | _ u v =>
    simp only [Sym2.map_mk, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at h
    rcases h with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact absurd h1 (Option.some_ne_none u)
    · exact absurd h2 (Option.some_ne_none v)
  -- Split on whether `p₁ : H.Walk x z` is trivial (`x = z`) or non-trivial (`x ≠ z`)!
  rcases hK₀_path with ⟨z, p₁, hp₁, hK₀_edge⟩
  by_cases hxz : x = z
  · subst hxz
    have hnil : p₁ = Walk.nil := by
      cases p₁ with
      | nil => rfl
      | cons h p' => exfalso; exact ((Walk.cons_isPath_iff h p').mp hp₁).2 (Walk.end_mem_support p')
    subst hnil
    left
    refine ⟨D_rest, ?_, ⟨hD_rest_disj, ?_⟩, ?_⟩
    · intro M hM
      rcases Finset.mem_image.mp hM with ⟨K, _, rfl⟩
      exact hpull_P K
    · ext e
      have hsym_inj := sym2_map_injective (Option.some_injective W)
      simp only [D_rest, Set.mem_iUnion, Finset.mem_image, Finset.mem_attach, true_and, exists_prop]
      constructor
      · rintro ⟨_, ⟨K, rfl⟩, he⟩
        have hm : Sym2.map some e ∈ K.val.edgeSet := by rw [← hpull_edge K]; exact ⟨e, he, rfl⟩
        have hmG : Sym2.map some e ∈ (attachLeaf H x).edgeSet := by
          rw [← hDec.2]
          exact Set.mem_iUnion₂.mpr ⟨K.val, Finset.mem_of_mem_erase K.property, hm⟩
        induction e using Sym2.ind with | _ u v => exact hmG
      · intro heH
        have hmG : Sym2.map some e ∈ (attachLeaf H x).edgeSet := by
          induction e using Sym2.ind with | _ u v => exact heH
        rw [← hDec.2] at hmG
        rcases Set.mem_iUnion₂.mp hmG with ⟨K, hKD, heK⟩
        have hKne : K ≠ K₀ := by
          intro hEq; subst hEq
          rw [hK₀_edge] at heK
          have hnil_e : (Walk.nil : H.Walk x x).toSubgraph.edgeSet = ∅ := by ext y; simp
          rw [hnil_e, Set.image_empty, Set.mem_insert_iff] at heK
          rcases heK with hEq | hmem
          · exact hne_e₀ e hEq
          · exact hmem
        let K' : {K // K ∈ D.erase K₀} := ⟨K, Finset.mem_erase.mpr ⟨hKne, hKD⟩⟩
        rw [← hpull_edge K'] at heK
        rcases heK with ⟨e', he', heq⟩
        rw [← hsym_inj heq]
        exact ⟨pull K', ⟨K', rfl⟩, he'⟩
    · have : (Fintype.card W + 1) / 2 - 1 = Fintype.card W / 2 := by
        rcases hodd with ⟨k, hk⟩; omega
      omega
  · right
    have hp₁_disj_rest : ∀ M ∈ D_rest, Disjoint p₁.toSubgraph.edgeSet M.edgeSet := by
      intro M hM
      rcases Finset.mem_image.mp hM with ⟨K, _, rfl⟩
      have hd := hDec.1 hK₀D (Finset.mem_of_mem_erase K.property) (Finset.ne_of_mem_erase K.property).symm
      rw [Set.disjoint_left]
      intro e he1 he2
      have hm1 : Sym2.map some e ∈ K₀.edgeSet := by
        rw [hK₀_edge]; exact Set.mem_insert_of_mem _ ⟨e, he1, rfl⟩
      have hm2 : Sym2.map some e ∈ K.val.edgeSet := by
        rw [← hpull_edge K]; exact ⟨e, he2, rfl⟩
      exact Set.disjoint_left.mp hd hm1 hm2
    refine ⟨insert p₁.toSubgraph D_rest, ?_, ⟨?_, ?_⟩, ?_, ⟨z, p₁, hp₁, hxz, Finset.mem_insert_self _ _⟩⟩
    · intro M hM
      rcases Finset.mem_insert.mp hM with rfl | hMrest
      · exact ⟨x, z, p₁, hp₁, rfl⟩
      · rcases Finset.mem_image.mp hMrest with ⟨K, _, rfl⟩
        exact hpull_P K
    · intro M₁ hM₁ M₂ hM₂ hne
      simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hM₁ hM₂
      rcases hM₁ with rfl | h1 <;> rcases hM₂ with rfl | h2
      · exact absurd rfl hne
      · exact hp₁_disj_rest M₂ h2
      · exact (hp₁_disj_rest M₁ h1).symm
      · exact hD_rest_disj h1 h2 hne
    · ext e
      have hsym_inj := sym2_map_injective (Option.some_injective W)
      simp only [Set.mem_iUnion, Finset.mem_insert, exists_prop]
      constructor
      · rintro ⟨M, rfl | hMrest, he⟩
        · have hmG : Sym2.map some e ∈ (attachLeaf H x).edgeSet := by
            rw [← hDec.2]
            exact Set.mem_iUnion₂.mpr ⟨K₀, hK₀D, by rw [hK₀_edge]; exact Set.mem_insert_of_mem _ ⟨e, he, rfl⟩⟩
          induction e using Sym2.ind with | _ u v => exact hmG
        · rcases Finset.mem_image.mp hMrest with ⟨K, _, rfl⟩
          have hmG : Sym2.map some e ∈ (attachLeaf H x).edgeSet := by
            rw [← hDec.2]
            exact Set.mem_iUnion₂.mpr ⟨K.val, Finset.mem_of_mem_erase K.property,
              by rw [← hpull_edge K]; exact ⟨e, he, rfl⟩⟩
          induction e using Sym2.ind with | _ u v => exact hmG
      · intro heH
        have hmG : Sym2.map some e ∈ (attachLeaf H x).edgeSet := by
          induction e using Sym2.ind with | _ u v => exact heH
        rw [← hDec.2] at hmG
        rcases Set.mem_iUnion₂.mp hmG with ⟨K, hKD, heK⟩
        by_cases hKK₀ : K = K₀
        · subst hKK₀
          rw [hK₀_edge] at heK
          rcases Set.mem_insert_iff.mp heK with hEq | ⟨e', he', hEq⟩
          · exact absurd hEq (hne_e₀ e)
          · rw [← hsym_inj hEq]
            exact ⟨p₁.toSubgraph, Or.inl rfl, he'⟩
        · let K' : {K // K ∈ D.erase K₀} := ⟨K, Finset.mem_erase.mpr ⟨hKK₀, hKD⟩⟩
          rw [← hpull_edge K'] at heK
          rcases heK with ⟨e', he', hEq⟩
          rw [← hsym_inj hEq]
          exact ⟨pull K', Or.inr (Finset.mem_image.mpr ⟨K', Finset.mem_attach _ _, rfl⟩), he'⟩
    · have h1 : (insert p₁.toSubgraph D_rest).card ≤ D_rest.card + 1 := Finset.card_insert_le _ _
      have hDpos : 1 ≤ D.card := Finset.one_le_card.mpr ⟨K₀, hK₀D⟩
      omega

/-! ## 3. Odd-Order 2-Connectivity Theorem -/

/-- Helper: lifting two decompositions of `G.induce S₁` and `G.induce S₂` (where `S₁ ∩ S₂ = {x}`
and every edge of `G` lies in `S₁` or `S₂`) yields a decomposition of `G` of size `≤ D₁.card + D₂.card`. -/
lemma combine_cut_vertex_decomps {V : Type*}
    {G : SimpleGraph V} {S₁ S₂ : Set V} {x : V}
    (hinter : S₁ ∩ S₂ = {x})
    (hsplit : ∀ u v : V, G.Adj u v → (u ∈ S₁ ∧ v ∈ S₁) ∨ (u ∈ S₂ ∧ v ∈ S₂))
    {D₁ : Finset (G.induce S₁).Subgraph} {D₂ : Finset (G.induce S₂).Subgraph}
    (hP₁ : ∀ H ∈ D₁, Erdos583.IsPathSubgraph H)
    (hP₂ : ∀ H ∈ D₂, Erdos583.IsPathSubgraph H)
    (hDec₁ : IsDecomposition (G.induce S₁) D₁)
    (hDec₂ : IsDecomposition (G.induce S₂) D₂) :
    HasPathDecomp G (D₁.card + D₂.card) := by
  classical
  let f₁ := indHom G S₁
  let f₂ := indHom G S₂
  have hf₁ := indHom_injective G S₁
  have hf₂ := indHom_injective G S₂
  let E₁ := D₁.image (Subgraph.map f₁)
  let E₂ := D₂.image (Subgraph.map f₂)
  -- No edge can belong to both `G.induce S₁` and `G.induce S₂` since `S₁ ∩ S₂ = {x}` and `G` is loopless!
  have hdisj_sides : ∀ H₁ ∈ D₁, ∀ H₂ ∈ D₂,
      Disjoint (H₁.map f₁).edgeSet (H₂.map f₂).edgeSet := by
    intro H₁ hH₁ H₂ hH₂
    rw [Subgraph.edgeSet_map, Subgraph.edgeSet_map, Set.disjoint_left]
    rintro e ⟨e₁, he₁, rfl⟩ ⟨e₂, he₂, hEq⟩
    induction e₁ using Sym2.ind with | _ a₁ b₁ =>
    induction e₂ using Sym2.ind with | _ a₂ b₂ =>
    have hadj₁ : G.Adj a₁.val b₁.val := H₁.adj_sub he₁
    simp only [Sym2.map_mk, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at hEq
    have ha_in : a₁.val ∈ S₁ ∩ S₂ := by
      rcases hEq with ⟨ha, _⟩ | ⟨_, ha⟩
      · change a₂.val = a₁.val at ha; exact ⟨a₁.property, ha ▸ a₂.property⟩
      · change b₂.val = a₁.val at ha; exact ⟨a₁.property, ha ▸ b₂.property⟩
    have hb_in : b₁.val ∈ S₁ ∩ S₂ := by
      rcases hEq with ⟨_, hb⟩ | ⟨hb, _⟩
      · change b₂.val = b₁.val at hb; exact ⟨b₁.property, hb ▸ b₂.property⟩
      · change a₂.val = b₁.val at hb; exact ⟨b₁.property, hb ▸ a₂.property⟩
    rw [hinter, Set.mem_singleton_iff] at ha_in hb_in
    exact hadj₁.ne (ha_in.trans hb_in.symm)
  refine ⟨E₁ ∪ E₂, ?_, ⟨?_, ?_⟩, ?_⟩
  · intro H hH
    rcases Finset.mem_union.mp hH with h1 | h2
    · rcases Finset.mem_image.mp h1 with ⟨K, hK, rfl⟩
      exact IsPathSubgraph.map_induce G S₁ (hP₁ K hK)
    · rcases Finset.mem_image.mp h2 with ⟨K, hK, rfl⟩
      exact IsPathSubgraph.map_induce G S₂ (hP₂ K hK)
  · intro H₁ hH₁ H₂ hH₂ hne
    simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe] at hH₁ hH₂
    rcases hH₁ with h1 | h1 <;> rcases hH₂ with h2 | h2
    · rcases Finset.mem_image.mp h1 with ⟨K₁, hK₁, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨K₂, hK₂, rfl⟩
      have hKne : K₁ ≠ K₂ := fun h => hne (by subst h; rfl)
      change Disjoint (K₁.map f₁).edgeSet (K₂.map f₁).edgeSet
      rw [Subgraph.edgeSet_map, Subgraph.edgeSet_map]
      exact Set.disjoint_image_of_injective (sym2_map_injective hf₁) (hDec₁.1 hK₁ hK₂ hKne)
    · rcases Finset.mem_image.mp h1 with ⟨K₁, hK₁, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨K₂, hK₂, rfl⟩
      exact hdisj_sides K₁ hK₁ K₂ hK₂
    · rcases Finset.mem_image.mp h1 with ⟨K₁, hK₁, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨K₂, hK₂, rfl⟩
      exact (hdisj_sides K₂ hK₂ K₁ hK₁).symm
    · rcases Finset.mem_image.mp h1 with ⟨K₁, hK₁, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨K₂, hK₂, rfl⟩
      have hKne : K₁ ≠ K₂ := fun h => hne (by subst h; rfl)
      change Disjoint (K₁.map f₂).edgeSet (K₂.map f₂).edgeSet
      rw [Subgraph.edgeSet_map, Subgraph.edgeSet_map]
      exact Set.disjoint_image_of_injective (sym2_map_injective hf₂) (hDec₂.1 hK₁ hK₂ hKne)
  · ext e
    simp only [Set.mem_iUnion, Finset.mem_union, exists_prop]
    constructor
    · rintro ⟨H, h1 | h2, he⟩
      · rcases Finset.mem_image.mp h1 with ⟨K, _, rfl⟩
        rw [Subgraph.edgeSet_map] at he
        rcases he with ⟨e₀, he₀, rfl⟩
        induction e₀ using Sym2.ind with | _ a b => exact K.adj_sub he₀
      · rcases Finset.mem_image.mp h2 with ⟨K, _, rfl⟩
        rw [Subgraph.edgeSet_map] at he
        rcases he with ⟨e₀, he₀, rfl⟩
        induction e₀ using Sym2.ind with | _ a b => exact K.adj_sub he₀
    · intro heG
      induction e using Sym2.ind with | _ u v =>
      rcases hsplit u v heG with ⟨hu, hv⟩ | ⟨hu, hv⟩
      · have he1 : s((⟨u, hu⟩ : S₁), ⟨v, hv⟩) ∈ (G.induce S₁).edgeSet := heG
        rw [← hDec₁.2] at he1
        rcases Set.mem_iUnion₂.mp he1 with ⟨K, hK, heK⟩
        refine ⟨K.map f₁, Or.inl (Finset.mem_image.mpr ⟨K, hK, rfl⟩), ?_⟩
        rw [Subgraph.edgeSet_map]
        exact ⟨s(⟨u, hu⟩, ⟨v, hv⟩), heK, rfl⟩
      · have he2 : s((⟨u, hu⟩ : S₂), ⟨v, hv⟩) ∈ (G.induce S₂).edgeSet := heG
        rw [← hDec₂.2] at he2
        rcases Set.mem_iUnion₂.mp he2 with ⟨K, hK, heK⟩
        refine ⟨K.map f₂, Or.inr (Finset.mem_image.mpr ⟨K, hK, rfl⟩), ?_⟩
        rw [Subgraph.edgeSet_map]
        exact ⟨s(⟨u, hu⟩, ⟨v, hv⟩), heK, rfl⟩
  · calc (E₁ ∪ E₂).card ≤ E₁.card + E₂.card := Finset.card_union_le _ _
      _ ≤ D₁.card + D₂.card := Nat.add_le_add Finset.card_image_le Finset.card_image_le

/-- Helper: merging ONE pair of endpoint paths `p₁` (in `G.induce S₁`) and `p₂` (in `G.induce S₂`)
both starting at `x` saves 1 path, giving `HasPathDecomp G (D₁.card + D₂.card - 1)`! -/
lemma combine_cut_vertex_decomps_merge {V : Type*}
    {G : SimpleGraph V} {S₁ S₂ : Set V} {x : V}
    (hx₁ : x ∈ S₁) (hx₂ : x ∈ S₂)
    (hinter : S₁ ∩ S₂ = {x})
    (hsplit : ∀ u v : V, G.Adj u v → (u ∈ S₁ ∧ v ∈ S₁) ∨ (u ∈ S₂ ∧ v ∈ S₂))
    {D₁ : Finset (G.induce S₁).Subgraph} {D₂ : Finset (G.induce S₂).Subgraph}
    (hP₁ : ∀ H ∈ D₁, Erdos583.IsPathSubgraph H)
    (hP₂ : ∀ H ∈ D₂, Erdos583.IsPathSubgraph H)
    (hDec₁ : IsDecomposition (G.induce S₁) D₁)
    (hDec₂ : IsDecomposition (G.induce S₂) D₂)
    {y₁ : S₁} (p₁ : (G.induce S₁).Walk ⟨x, hx₁⟩ y₁) (hp₁ : p₁.IsPath)
    (hp₁_mem : p₁.toSubgraph ∈ D₁)
    {y₂ : S₂} (p₂ : (G.induce S₂).Walk ⟨x, hx₂⟩ y₂) (hp₂ : p₂.IsPath)
    (hp₂_mem : p₂.toSubgraph ∈ D₂) :
    HasPathDecomp G (D₁.card + D₂.card - 1) := by
  classical
  let f₁ := indHom G S₁
  let f₂ := indHom G S₂
  have hf₁ := indHom_injective G S₁
  have hf₂ := indHom_injective G S₂
  -- Merge `p₁.reverse` (from `y₁` to `x`) and `p₂` (from `x` to `y₂`) inside `G`!
  let q₁ := (p₁.reverse).map f₁
  let q₂ := p₂.map f₂
  have hq₁ : q₁.IsPath := hp₁.reverse.map hf₁
  have hq₂ : q₂.IsPath := hp₂.map hf₂
  have hdisj_sup : q₁.support.Disjoint q₂.support.tail := by
    intro v hv₁ hv₂
    have hv₁_S₁ : v ∈ S₁ := by
      dsimp only [q₁] at hv₁
      rw [Walk.support_map, List.mem_map] at hv₁
      rcases hv₁ with ⟨u, _, rfl⟩
      exact u.property
    have hv₂_S₂ : v ∈ S₂ := by
      dsimp only [q₂] at hv₂
      have hv₂' : v ∈ (p₂.map f₂).support := List.mem_of_mem_tail hv₂
      rw [Walk.support_map, List.mem_map] at hv₂'
      rcases hv₂' with ⟨u, _, rfl⟩
      exact u.property
    have hvx : v = x := by
      have : v ∈ S₁ ∩ S₂ := ⟨hv₁_S₁, hv₂_S₂⟩
      rw [hinter, Set.mem_singleton_iff] at this
      exact this
    subst hvx
    -- But `x` is the head of `q₂.support`, and `q₂.support.Nodup`, so `x ∉ q₂.support.tail`!
    have hnodup := hq₂.support_nodup
    cases hsup : q₂.support with
    | nil => simp [hsup] at hv₂
    | cons hd tl =>
      have hhd : hd = v := by
        have h1 : q₂.support.head? = some hd := by rw [hsup]; rfl
        have h2 : q₂.support.head? = some (f₂ ⟨v, hx₂⟩) := by
          rw [List.head?_eq_some_head (Walk.support_ne_nil q₂), Walk.head_support]
        exact Option.some.inj (h1.symm.trans h2)
      rw [hsup, hhd, List.nodup_cons] at hnodup
      rw [hsup, List.tail_cons] at hv₂
      exact hnodup.1 hv₂
  have hmerged := path_merge_at_common_endpoint hq₁ hq₂ hdisj_sup
  let M : G.Subgraph := (q₁.append q₂).toSubgraph
  have hM_edge : M.edgeSet = (p₁.toSubgraph.map f₁).edgeSet ∪ (p₂.toSubgraph.map f₂).edgeSet := by
    dsimp only [M]
    rw [hmerged.2]
    have h1 : q₁.toSubgraph.edgeSet = (p₁.toSubgraph.map f₁).edgeSet := by
      dsimp only [q₁]; rw [Walk.toSubgraph_map, Walk.toSubgraph_reverse]
    have h2 : q₂.toSubgraph.edgeSet = (p₂.toSubgraph.map f₂).edgeSet := by
      dsimp only [q₂]; rw [Walk.toSubgraph_map]
    exact congrArg₂ (· ∪ ·) h1 h2
  let E₁ := (D₁.erase p₁.toSubgraph).image (Subgraph.map f₁)
  let E₂ := (D₂.erase p₂.toSubgraph).image (Subgraph.map f₂)
  have hdisj_sides : ∀ H₁ ∈ D₁, ∀ H₂ ∈ D₂,
      Disjoint (H₁.map f₁).edgeSet (H₂.map f₂).edgeSet := by
    intro H₁ _ H₂ _
    rw [Subgraph.edgeSet_map, Subgraph.edgeSet_map, Set.disjoint_left]
    rintro e ⟨e₁, he₁, rfl⟩ ⟨e₂, he₂, hEq⟩
    induction e₁ using Sym2.ind with | _ a₁ b₁ =>
    induction e₂ using Sym2.ind with | _ a₂ b₂ =>
    have hadj₁ : G.Adj a₁.val b₁.val := H₁.adj_sub he₁
    simp only [Sym2.map_mk, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at hEq
    have ha_in : a₁.val ∈ S₁ ∩ S₂ := by
      rcases hEq with ⟨ha, _⟩ | ⟨_, ha⟩
      · change a₂.val = a₁.val at ha; exact ⟨a₁.property, ha ▸ a₂.property⟩
      · change b₂.val = a₁.val at ha; exact ⟨a₁.property, ha ▸ b₂.property⟩
    have hb_in : b₁.val ∈ S₁ ∩ S₂ := by
      rcases hEq with ⟨_, hb⟩ | ⟨hb, _⟩
      · change b₂.val = b₁.val at hb; exact ⟨b₁.property, hb ▸ b₂.property⟩
      · change a₂.val = b₁.val at hb; exact ⟨b₁.property, hb ▸ a₂.property⟩
    rw [hinter, Set.mem_singleton_iff] at ha_in hb_in
    exact hadj₁.ne (ha_in.trans hb_in.symm)
  have hM_disj_E₁ : ∀ H ∈ E₁, Disjoint M.edgeSet H.edgeSet := by
    intro H hH
    rcases Finset.mem_image.mp hH with ⟨K, hK, rfl⟩
    rcases Finset.mem_erase.mp hK with ⟨hKne, hKD⟩
    rw [hM_edge]
    refine Disjoint.union_left ?_ (hdisj_sides K hKD p₂.toSubgraph hp₂_mem).symm
    rw [Subgraph.edgeSet_map, Subgraph.edgeSet_map]
    exact Set.disjoint_image_of_injective (sym2_map_injective hf₁) (hDec₁.1 hp₁_mem hKD hKne.symm)
  have hM_disj_E₂ : ∀ H ∈ E₂, Disjoint M.edgeSet H.edgeSet := by
    intro H hH
    rcases Finset.mem_image.mp hH with ⟨K, hK, rfl⟩
    rcases Finset.mem_erase.mp hK with ⟨hKne, hKD⟩
    rw [hM_edge]
    refine Disjoint.union_left (hdisj_sides p₁.toSubgraph hp₁_mem K hKD) ?_
    rw [Subgraph.edgeSet_map, Subgraph.edgeSet_map]
    exact Set.disjoint_image_of_injective (sym2_map_injective hf₂) (hDec₂.1 hp₂_mem hKD hKne.symm)
  refine ⟨insert M (E₁ ∪ E₂), ?_, ⟨?_, ?_⟩, ?_⟩
  · intro H hH
    rcases Finset.mem_insert.mp hH with rfl | hU
    · exact ⟨f₁ y₁, f₂ y₂, q₁.append q₂, hmerged.1, rfl⟩
    · rcases Finset.mem_union.mp hU with h1 | h2
      · rcases Finset.mem_image.mp h1 with ⟨K, hK, rfl⟩
        exact IsPathSubgraph.map_induce G S₁ (hP₁ K (Finset.mem_of_mem_erase hK))
      · rcases Finset.mem_image.mp h2 with ⟨K, hK, rfl⟩
        exact IsPathSubgraph.map_induce G S₂ (hP₂ K (Finset.mem_of_mem_erase hK))
  · intro H₁ hH₁ H₂ hH₂ hne
    simp only [Finset.coe_insert, Finset.coe_union, Set.mem_insert_iff, Set.mem_union,
      Finset.mem_coe] at hH₁ hH₂
    rcases hH₁ with rfl | h1 | h1 <;> rcases hH₂ with rfl | h2 | h2
    · exact absurd rfl hne
    · exact hM_disj_E₁ H₂ h2
    · exact hM_disj_E₂ H₂ h2
    · exact (hM_disj_E₁ H₁ h1).symm
    · rcases Finset.mem_image.mp h1 with ⟨K₁, hK₁, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨K₂, hK₂, rfl⟩
      have hKne : K₁ ≠ K₂ := fun h => hne (by subst h; rfl)
      change Disjoint (K₁.map f₁).edgeSet (K₂.map f₁).edgeSet
      rw [Subgraph.edgeSet_map, Subgraph.edgeSet_map]
      exact Set.disjoint_image_of_injective (sym2_map_injective hf₁)
        (hDec₁.1 (Finset.mem_of_mem_erase hK₁) (Finset.mem_of_mem_erase hK₂) hKne)
    · rcases Finset.mem_image.mp h1 with ⟨K₁, hK₁, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨K₂, hK₂, rfl⟩
      exact hdisj_sides K₁ (Finset.mem_of_mem_erase hK₁) K₂ (Finset.mem_of_mem_erase hK₂)
    · exact (hM_disj_E₂ H₁ h1).symm
    · rcases Finset.mem_image.mp h1 with ⟨K₁, hK₁, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨K₂, hK₂, rfl⟩
      exact (hdisj_sides K₂ (Finset.mem_of_mem_erase hK₂) K₁ (Finset.mem_of_mem_erase hK₁)).symm
    · rcases Finset.mem_image.mp h1 with ⟨K₁, hK₁, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨K₂, hK₂, rfl⟩
      have hKne : K₁ ≠ K₂ := fun h => hne (by subst h; rfl)
      change Disjoint (K₁.map f₂).edgeSet (K₂.map f₂).edgeSet
      rw [Subgraph.edgeSet_map, Subgraph.edgeSet_map]
      exact Set.disjoint_image_of_injective (sym2_map_injective hf₂)
        (hDec₂.1 (Finset.mem_of_mem_erase hK₁) (Finset.mem_of_mem_erase hK₂) hKne)
  · ext e
    simp only [Set.mem_iUnion, Finset.mem_insert, Finset.mem_union, exists_prop]
    constructor
    · rintro ⟨H, rfl | h1 | h2, he⟩
      · rw [hM_edge] at he
        rcases he with he1 | he2
        · rw [Subgraph.edgeSet_map] at he1
          rcases he1 with ⟨e₀, he₀, rfl⟩
          induction e₀ using Sym2.ind with | _ a b => exact p₁.toSubgraph.adj_sub he₀
        · rw [Subgraph.edgeSet_map] at he2
          rcases he2 with ⟨e₀, he₀, rfl⟩
          induction e₀ using Sym2.ind with | _ a b => exact p₂.toSubgraph.adj_sub he₀
      · rcases Finset.mem_image.mp h1 with ⟨K, _, rfl⟩
        rw [Subgraph.edgeSet_map] at he
        rcases he with ⟨e₀, he₀, rfl⟩
        induction e₀ using Sym2.ind with | _ a b => exact K.adj_sub he₀
      · rcases Finset.mem_image.mp h2 with ⟨K, _, rfl⟩
        rw [Subgraph.edgeSet_map] at he
        rcases he with ⟨e₀, he₀, rfl⟩
        induction e₀ using Sym2.ind with | _ a b => exact K.adj_sub he₀
    · intro heG
      induction e using Sym2.ind with | _ u v =>
      rcases hsplit u v heG with ⟨hu, hv⟩ | ⟨hu, hv⟩
      · have he1 : s((⟨u, hu⟩ : S₁), ⟨v, hv⟩) ∈ (G.induce S₁).edgeSet := heG
        rw [← hDec₁.2] at he1
        rcases Set.mem_iUnion₂.mp he1 with ⟨K, hK, heK⟩
        by_cases hKp : K = p₁.toSubgraph
        · subst hKp
          refine ⟨M, Or.inl rfl, ?_⟩
          rw [hM_edge]; left; rw [Subgraph.edgeSet_map]
          exact ⟨s(⟨u, hu⟩, ⟨v, hv⟩), heK, rfl⟩
        · refine ⟨K.map f₁, Or.inr (Or.inl (Finset.mem_image.mpr ⟨K, Finset.mem_erase.mpr ⟨hKp, hK⟩, rfl⟩)), ?_⟩
          rw [Subgraph.edgeSet_map]
          exact ⟨s(⟨u, hu⟩, ⟨v, hv⟩), heK, rfl⟩
      · have he2 : s((⟨u, hu⟩ : S₂), ⟨v, hv⟩) ∈ (G.induce S₂).edgeSet := heG
        rw [← hDec₂.2] at he2
        rcases Set.mem_iUnion₂.mp he2 with ⟨K, hK, heK⟩
        by_cases hKp : K = p₂.toSubgraph
        · subst hKp
          refine ⟨M, Or.inl rfl, ?_⟩
          rw [hM_edge]; right; rw [Subgraph.edgeSet_map]
          exact ⟨s(⟨u, hu⟩, ⟨v, hv⟩), heK, rfl⟩
        · refine ⟨K.map f₂, Or.inr (Or.inr (Finset.mem_image.mpr ⟨K, Finset.mem_erase.mpr ⟨hKp, hK⟩, rfl⟩)), ?_⟩
          rw [Subgraph.edgeSet_map]
          exact ⟨s(⟨u, hu⟩, ⟨v, hv⟩), heK, rfl⟩
  · have hE1 : E₁.card ≤ D₁.card - 1 :=
      le_trans Finset.card_image_le (by rw [Finset.card_erase_of_mem hp₁_mem])
    have hE2 : E₂.card ≤ D₂.card - 1 :=
      le_trans Finset.card_image_le (by rw [Finset.card_erase_of_mem hp₂_mem])
    have hD1_pos : 1 ≤ D₁.card := Finset.one_le_card.mpr ⟨p₁.toSubgraph, hp₁_mem⟩
    have hD2_pos : 1 ≤ D₂.card := Finset.one_le_card.mpr ⟨p₂.toSubgraph, hp₂_mem⟩
    have hins := Finset.card_insert_le M (E₁ ∪ E₂)
    have huni := Finset.card_union_le E₁ E₂
    omega

/-- **Odd-Order 2-Connectivity Theorem (Leaf-Attachment Reduction)**:
If `G` has ODD order `n = 2k + 1` and splits at a cut-vertex `x` into two connected sides
`G.induce S₁`, `G.induce S₂` (each with `≥ 2` vertices, `S₁ ∪ S₂ = univ`, `S₁ ∩ S₂ = {x}`,
no cross-edges), AND Gallai's conjecture holds for all connected graphs on strictly fewer
than `n` vertices, then Gallai's conjecture holds for `G`! -/
theorem odd_order_cut_vertex_reduces {V : Type u} [Fintype V]
    (G : SimpleGraph V) (S₁ S₂ : Set V) (x : V)
    (hodd : Odd (Fintype.card V))
    (hunion : S₁ ∪ S₂ = Set.univ)
    (hinter : S₁ ∩ S₂ = {x})
    (hsplit : ∀ u v : V, G.Adj u v → (u ∈ S₁ ∧ v ∈ S₁) ∨ (u ∈ S₂ ∧ v ∈ S₂))
    (hconn₁ : (G.induce S₁).Connected) (hconn₂ : (G.induce S₂).Connected)
    (hge₁ : 2 ≤ S₁.ncard) (hge₂ : 2 ≤ S₂.ncard)
    (hIH : ∀ (m : ℕ), m < Fintype.card V → ∀ (H : SimpleGraph (Fin m)), H.Connected →
      HasPathDecomp H ((m + 1) / 2)) :
    HasPathDecomp G ((Fintype.card V + 1) / 2) := by
  classical
  have hx₁ : x ∈ S₁ := by
    have : x ∈ S₁ ∩ S₂ := by rw [hinter]; exact Set.mem_singleton x
    exact this.1
  have hx₂ : x ∈ S₂ := by
    have : x ∈ S₁ ∩ S₂ := by rw [hinter]; exact Set.mem_singleton x
    exact this.2
  have hs1 : S₁.ncard = Fintype.card S₁ := by
    rw [Set.ncard_eq_toFinset_card' S₁, Set.toFinset_card]
  have hs2 : S₂.ncard = Fintype.card S₂ := by
    rw [Set.ncard_eq_toFinset_card' S₂, Set.toFinset_card]
  have hcard_sum : Fintype.card S₁ + Fintype.card S₂ = Fintype.card V + 1 := by
    have h1 := Set.ncard_union_add_ncard_inter S₁ S₂ (Set.toFinite S₁) (Set.toFinite S₂)
    rw [hunion, hinter, Set.ncard_singleton, Set.ncard_univ, Nat.card_eq_fintype_card, hs1, hs2] at h1
    omega
  have h1_ge2 : 2 ≤ Fintype.card S₁ := by omega
  have h2_ge2 : 2 ≤ Fintype.card S₂ := by omega
  -- Helper: transfer `hIH` to any `[Fintype W]` in the same universe `u` with `card W < card V`.
  have hIH_any : ∀ (W : Type u) [Fintype W] (H : SimpleGraph W),
      Fintype.card W < Fintype.card V → H.Connected → HasPathDecomp H ((Fintype.card W + 1) / 2) := by
    intro W _ H hlt hH
    let eqv : W ≃ Fin (Fintype.card W) := Fintype.equivFin W
    let H' : SimpleGraph (Fin (Fintype.card W)) := H.comap eqv.symm
    let iso : H ≃g H' := { toEquiv := eqv, map_rel_iff' := by intro a b; simp [H'] }
    obtain ⟨D', hP', hDec', hCard'⟩ := hIH (Fintype.card W) hlt H' (hH.map iso.toHom iso.surjective)
    refine ⟨D'.image (Subgraph.map iso.symm.toHom), ?_, isDecomposition_map_iso iso.symm hDec',
      le_trans Finset.card_image_le hCard'⟩
    intro K hK
    rcases Finset.mem_image.mp hK with ⟨K', hK', rfl⟩
    exact IsPathSubgraph.map_of_injective iso.symm.toHom iso.symm.injective (hP' K' hK')
  -- Split on the parity of `Fintype.card S₁` (same parity as `Fintype.card S₂` since sum is even!).
  rcases Nat.even_or_odd (Fintype.card S₁) with heven₁ | hodd₁
  · -- Case 1: Both `S₁` and `S₂` are EVEN! No merge needed: `a + b = (n + 1) / 2`!
    obtain ⟨D₁, hP₁, hDec₁, hC₁⟩ := hIH_any S₁ (G.induce S₁) (by omega) hconn₁
    obtain ⟨D₂, hP₂, hDec₂, hC₂⟩ := hIH_any S₂ (G.induce S₂) (by omega) hconn₂
    obtain ⟨D, hP, hDec, hC⟩ := combine_cut_vertex_decomps hinter hsplit hP₁ hP₂ hDec₁ hDec₂
    refine ⟨D, hP, hDec, le_trans hC ?_⟩
    rcases heven₁ with ⟨a, ha⟩
    rcases hodd with ⟨k, hk⟩
    omega
  · -- Case 2: Both `S₁` and `S₂` are ODD (hence both `≥ 3`, so `|S₁| + 1 < n` and `|S₂| + 1 < n`)!
    have hodd₂ : Odd (Fintype.card S₂) := by
      rcases hodd₁ with ⟨a, ha⟩
      rcases hodd with ⟨k, hk⟩
      exact ⟨k - a, by omega⟩
    have h1_ge3 : 3 ≤ Fintype.card S₁ := by rcases hodd₁ with ⟨a, ha⟩; omega
    have h2_ge3 : 3 ≤ Fintype.card S₂ := by rcases hodd₂ with ⟨b, hb⟩; omega
    have hplus₁ : HasPathDecomp (attachLeaf (G.induce S₁) ⟨x, hx₁⟩)
        ((Fintype.card S₁ + 1 + 1) / 2) := by
      have hcard_opt : Fintype.card (Option S₁) = Fintype.card S₁ + 1 := Fintype.card_option
      simpa [hcard_opt] using
        hIH_any (Option S₁) (attachLeaf (G.induce S₁) ⟨x, hx₁⟩) (by omega)
          (attachLeaf_connected hconn₁ ⟨x, hx₁⟩)
    have hplus₂ : HasPathDecomp (attachLeaf (G.induce S₂) ⟨x, hx₂⟩)
        ((Fintype.card S₂ + 1 + 1) / 2) := by
      have hcard_opt : Fintype.card (Option S₂) = Fintype.card S₂ + 1 := Fintype.card_option
      simpa [hcard_opt] using
        hIH_any (Option S₂) (attachLeaf (G.induce S₂) ⟨x, hx₂⟩) (by omega)
          (attachLeaf_connected hconn₂ ⟨x, hx₂⟩)
    rcases leaf_attachment_endpoint (G.induce S₁) ⟨x, hx₁⟩ hodd₁ hplus₁ with hsave₁ | hend₁
    · -- Side 1 saves 1 path: combine directly!
      obtain ⟨D₁, hP₁, hDec₁, hC₁⟩ := hsave₁
      obtain ⟨D₂, hP₂, hDec₂, hC₂⟩ := hIH_any S₂ (G.induce S₂) (by omega) hconn₂
      obtain ⟨D, hP, hDec, hC⟩ := combine_cut_vertex_decomps hinter hsplit hP₁ hP₂ hDec₁ hDec₂
      refine ⟨D, hP, hDec, le_trans hC ?_⟩
      rcases hodd₁ with ⟨a, ha⟩; rcases hodd₂ with ⟨b, hb⟩; rcases hodd with ⟨k, hk⟩; omega
    · rcases leaf_attachment_endpoint (G.induce S₂) ⟨x, hx₂⟩ hodd₂ hplus₂ with hsave₂ | hend₂
      · -- Side 2 saves 1 path: combine directly!
        obtain ⟨D₁, hP₁, hDec₁, hC₁⟩ := hIH_any S₁ (G.induce S₁) (by omega) hconn₁
        obtain ⟨D₂, hP₂, hDec₂, hC₂⟩ := hsave₂
        obtain ⟨D, hP, hDec, hC⟩ := combine_cut_vertex_decomps hinter hsplit hP₁ hP₂ hDec₁ hDec₂
        refine ⟨D, hP, hDec, le_trans hC ?_⟩
        rcases hodd₁ with ⟨a, ha⟩; rcases hodd₂ with ⟨b, hb⟩; rcases hodd with ⟨k, hk⟩; omega
      · -- BOTH sides have a path ending at `x`: MERGE THEM AT `x`!
        rcases hend₁ with ⟨D₁, hP₁, hDec₁, hC₁, y₁, p₁, hp₁, _, hp₁_mem⟩
        rcases hend₂ with ⟨D₂, hP₂, hDec₂, hC₂, y₂, p₂, hp₂, _, hp₂_mem⟩
        obtain ⟨D, hP, hDec, hC⟩ :=
          combine_cut_vertex_decomps_merge hx₁ hx₂ hinter hsplit hP₁ hP₂ hDec₁ hDec₂
            p₁ hp₁ hp₁_mem p₂ hp₂ hp₂_mem
        refine ⟨D, hP, hDec, le_trans hC ?_⟩
        rcases hodd₁ with ⟨a, ha⟩; rcases hodd₂ with ⟨b, hb⟩; rcases hodd with ⟨k, hk⟩; omega

end Erdos583.C6MinCE
