import C6MinCE

/-!
# Erdős Problem 583 — `P(G, u)` Equivalence, 50-50 Bridge Theorem, Structural Eliminations & `K_n`/`C_n` (Coworker 2)

Built directly on `C6Api` and `C6MinCE` (zero duplication, zero `sorry`, standard axioms only):
1. `bridge_doubling_endpoint` & `gallai_iff_P_endpoint`:
   Gallai's conjecture for all connected graphs ⇔ `P(G, u)` for all connected graphs (`n ≥ 2`).
2. `min_ce_bridge_split`: Exact 50-50 Bridge Theorem (no non-pendant bridge on odd `n` or
   `n ≡ 2 (mod 4)`, and only an exact 50-50 split `|A| = |B| = 2a` on `n = 4a`).
3. `min_ce_no_leaf_even_nbr`: No degree-1 vertex adjacent to an even-degree vertex.
4. `min_ce_no_adj_deg2`: No two adjacent degree-2 vertices.
5. `min_ce_no_deg2_false_twins`: No two non-adjacent degree-2 vertices sharing the same two neighbors.
6. `min_ce_odd_min_deg_ge_3`: Minimum degree `δ(G) ≥ 3` on odd `n`.
7. Explicit `HasPathDecomp` for all cycle graphs and all complete graphs `K_n` (Walecki).
-/

set_option linter.style.moduleDocstring false

open SimpleGraph Erdos583.C6Api Erdos583.C6MinCE

namespace Erdos583.C2MinCE

/-! ## 1. Core Predicates & Reusable Transfer / Pullback Primitives -/

/-- `G` satisfies Gallai's path decomposition bound `≤ (|V| + 1) / 2`. -/
def HasGallaiDecomp {V : Type*} [Fintype V] (G : SimpleGraph V) : Prop :=
  HasPathDecomp G ((Fintype.card V + 1) / 2)

/-- `P(G, u, k)`: `G` admits a decomposition into at most `k` simple paths such that
`u` is an endpoint of at least one non-trivial path in the decomposition. -/
def HasEndpointPathDecomp {V : Type*} (G : SimpleGraph V) (u : V) (k : ℕ) : Prop :=
  ∃ D : Finset G.Subgraph,
    (∀ H ∈ D, Erdos583.IsPathSubgraph H) ∧
    IsDecomposition G D ∧
    D.card ≤ k ∧
    ∃ (w : V) (p : G.Walk u w), p.IsPath ∧ u ≠ w ∧ p.toSubgraph ∈ D

/-- `G` is a vertex-minimal counterexample to Gallai's conjecture. -/
def IsVertexMinimalCE {V : Type*} [Fintype V] (G : SimpleGraph V) : Prop :=
  G.Connected ∧ ¬ HasGallaiDecomp G ∧
  ∀ (m : ℕ) (H : SimpleGraph (Fin m)),
    m < Fintype.card V → H.Connected → HasGallaiDecomp H

lemma HasPathDecomp.mono {V : Type*} {G : SimpleGraph V} {k₁ k₂ : ℕ}
    (h : HasPathDecomp G k₁) (hle : k₁ ≤ k₂) : HasPathDecomp G k₂ := by
  rcases h with ⟨D, hP, hD, hC⟩
  exact ⟨D, hP, hD, le_trans hC hle⟩

lemma HasEndpointPathDecomp.toHasPathDecomp {V : Type*} {G : SimpleGraph V} {u : V} {k : ℕ}
    (h : HasEndpointPathDecomp G u k) : HasPathDecomp G k := by
  rcases h with ⟨D, hP, hD, hC, _⟩
  exact ⟨D, hP, hD, hC⟩

lemma HasEndpointPathDecomp.mono {V : Type*} {G : SimpleGraph V} {u : V} {k₁ k₂ : ℕ}
    (h : HasEndpointPathDecomp G u k₁) (hle : k₁ ≤ k₂) : HasEndpointPathDecomp G u k₂ := by
  rcases h with ⟨D, hP, hD, hC, hE⟩
  exact ⟨D, hP, hD, le_trans hC hle, hE⟩

lemma HasPathDecomp.of_iso {V W : Type*} {G : SimpleGraph V} {G' : SimpleGraph W}
    (e : G ≃g G') {k : ℕ} (h : HasPathDecomp G k) : HasPathDecomp G' k := by
  classical
  rcases h with ⟨D, hP, hD, hC⟩
  refine ⟨D.image (Subgraph.map e.toHom), ?_, isDecomposition_map_iso e hD,
    le_trans Finset.card_image_le hC⟩
  intro H hH
  rcases Finset.mem_image.mp hH with ⟨H', hH', rfl⟩
  exact IsPathSubgraph.map_of_injective e.toHom e.injective (hP H' hH')

lemma HasGallaiDecomp.of_iso {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {G' : SimpleGraph W}
    (e : G ≃g G') (h : HasGallaiDecomp G) : HasGallaiDecomp G' := by
  unfold HasGallaiDecomp at *
  rw [← Fintype.card_congr e.toEquiv]
  exact HasPathDecomp.of_iso e h

lemma HasEndpointPathDecomp.of_iso {V W : Type*} {G : SimpleGraph V} {G' : SimpleGraph W}
    (e : G ≃g G') {u : V} {k : ℕ} (h : HasEndpointPathDecomp G u k) :
    HasEndpointPathDecomp G' (e u) k := by
  classical
  rcases h with ⟨D, hP, hD, hC, w, p, hp, huw, hpD⟩
  refine ⟨D.image (Subgraph.map e.toHom), ?_, isDecomposition_map_iso e hD,
    le_trans Finset.card_image_le hC, ?_⟩
  · intro H hH
    rcases Finset.mem_image.mp hH with ⟨H', hH', rfl⟩
    exact IsPathSubgraph.map_of_injective e.toHom e.injective (hP H' hH')
  · refine ⟨e w, p.map e.toHom, hp.map e.injective, fun heq => huw (e.injective heq), ?_⟩
    rw [Walk.toSubgraph_map]
    exact Finset.mem_image_of_mem _ hpD

lemma HasGallaiDecomp.of_all_fin
    (hFin : ∀ (m : ℕ) (H : SimpleGraph (Fin m)), H.Connected → HasGallaiDecomp H)
    {W : Type*} [Fintype W] (H : SimpleGraph W) (hH : H.Connected) :
    HasGallaiDecomp H := by
  let eqv : W ≃ Fin (Fintype.card W) := Fintype.equivFin W
  let H' : SimpleGraph (Fin (Fintype.card W)) := H.comap eqv.symm
  let iso : H ≃g H' := { toEquiv := eqv, map_rel_iff' := by intro a b; simp [H'] }
  exact HasGallaiDecomp.of_iso iso.symm (hFin (Fintype.card W) H' (hH.map iso.toHom iso.surjective))

lemma IsVertexMinimalCE.smaller {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} (hmin : IsVertexMinimalCE G)
    {H : SimpleGraph W} (hcard : Fintype.card W < Fintype.card V) (hH : H.Connected) :
    HasGallaiDecomp H := by
  let eqv : W ≃ Fin (Fintype.card W) := Fintype.equivFin W
  let H' : SimpleGraph (Fin (Fintype.card W)) := H.comap eqv.symm
  let iso : H ≃g H' := { toEquiv := eqv, map_rel_iff' := by intro a b; simp [H'] }
  exact HasGallaiDecomp.of_iso iso.symm (hmin.2.2 (Fintype.card W) H' hcard (hH.map iso.toHom iso.surjective))

lemma hasGallaiDecomp_of_card_le_one {V : Type*} [Fintype V]
    (G : SimpleGraph V) (hn : Fintype.card V ≤ 1) : HasGallaiDecomp G := by
  refine ⟨∅, by simp, ⟨by simp, ?_⟩, by simp⟩
  ext e
  induction e using Sym2.ind with | _ a b =>
  simp only [Finset.notMem_empty, Set.iUnion_of_empty, Set.iUnion_empty, Set.mem_empty_iff_false,
    SimpleGraph.mem_edgeSet, false_iff]
  intro hadj
  have hsub : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp hn
  exact hadj.ne (Subsingleton.elim a b)

lemma IsVertexMinimalCE.two_le_card {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hmin : IsVertexMinimalCE G) : 2 ≤ Fintype.card V := by
  by_contra hlt
  push Not at hlt
  exact hmin.2.1 (hasGallaiDecomp_of_card_le_one G (by omega))

lemma ne_of_isPath_nonempty_edgeSet {V : Type*} {G : SimpleGraph V} {a b : V}
    {p : G.Walk a b} (hp : p.IsPath) (hne : p.toSubgraph.edgeSet.Nonempty) : a ≠ b := by
  rintro rfl
  cases p with
  | nil =>
    rcases hne with ⟨e, he⟩
    simp at he
  | cons h p' =>
    exact ((Walk.cons_isPath_iff h p').mp hp).2 (Walk.end_mem_support p')

/-- If `G` is connected, `2 ≤ |V|`, and `HasPathDecomp G (k - 1)`, then `HasEndpointPathDecomp G u k`
for EVERY vertex `u` (split a path visiting `u` at `u` if `u` is internal). -/
lemma hasEndpointPathDecomp_of_strict_lt {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hG : G.Connected) (hn : 2 ≤ Fintype.card V)
    (u : V) {k : ℕ} (h : HasPathDecomp G (k - 1)) (hk : 1 ≤ k) :
    HasEndpointPathDecomp G u k := by
  classical
  rcases h with ⟨D₀, hP₀, hD₀, hC₀⟩
  obtain ⟨D, hDsub, hne, hD, hCD⟩ := strip_empty_subgraphs hD₀
  have hP : ∀ H ∈ D, Erdos583.IsPathSubgraph H := fun H hH => hP₀ H (hDsub hH)
  have hC : D.card ≤ k - 1 := le_trans hCD hC₀
  have hne_v : ∃ v : V, v ≠ u := by
    by_contra hall; push Not at hall
    have : Fintype.card V ≤ 1 := Fintype.card_le_one_iff_subsingleton.mpr ⟨fun a b => by rw [hall a, hall b]⟩
    omega
  rcases hne_v with ⟨v₀, hv₀⟩
  obtain ⟨w₀, huw₀⟩ : ∃ w₀ : V, G.Adj u w₀ := by
    obtain ⟨w⟩ := hG u v₀
    cases w with
    | nil => exact absurd rfl hv₀.symm
    | cons hadj _ => exact ⟨_, hadj⟩
  have hemem : s(u, w₀) ∈ ⋃ H ∈ D, H.edgeSet := by rw [hD.2]; exact huw₀
  simp only [Set.mem_iUnion, exists_prop] at hemem
  rcases hemem with ⟨H₀, hH₀D, heH₀⟩
  rcases hP H₀ hH₀D with ⟨a, b, p, hp, rfl⟩
  have hu_supp : u ∈ p.support := Walk.fst_mem_support_of_mem_edges p ((Walk.mem_edges_toSubgraph p).mp heH₀)
  by_cases hua : u = a
  · subst hua
    exact ⟨D, hP, hD, by omega, b, p, hp, ne_of_isPath_nonempty_edgeSet hp (hne _ hH₀D), hH₀D⟩
  · by_cases hub : u = b
    · subst hub
      refine ⟨D, hP, hD, by omega, a, p.reverse, hp.reverse,
        (ne_of_isPath_nonempty_edgeSet hp (hne _ hH₀D)).symm, ?_⟩
      rwa [Walk.toSubgraph_reverse]
    · obtain ⟨hp₁, hp₂, hdisj₁₂, hunion₁₂⟩ := path_split_at_vertex p hp hu_supp
      let H₁ := (p.takeUntil u hu_supp).toSubgraph
      let H₂ := (p.dropUntil u hu_supp).toSubgraph
      let D' := insert H₁ (insert H₂ (D.erase p.toSubgraph))
      have hH₁_sub : H₁.edgeSet ⊆ p.toSubgraph.edgeSet := by rw [← hunion₁₂]; exact Set.subset_union_left
      have hH₂_sub : H₂.edgeSet ⊆ p.toSubgraph.edgeSet := by rw [← hunion₁₂]; exact Set.subset_union_right
      refine ⟨D', ?_, ⟨?_, ?_⟩, ?_, b, p.dropUntil u hu_supp, hp₂, hub,
        Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)⟩
      · intro H hH
        simp only [D', Finset.mem_insert, Finset.mem_erase] at hH
        rcases hH with rfl | rfl | ⟨_, hHD⟩
        · exact ⟨a, u, p.takeUntil u hu_supp, hp₁, rfl⟩
        · exact ⟨u, b, p.dropUntil u hu_supp, hp₂, rfl⟩
        · exact hP H hHD
      · intro K₁ hK₁ K₂ hK₂ hneK
        simp only [D', Finset.mem_coe, Finset.mem_insert, Finset.mem_erase] at hK₁ hK₂
        rcases hK₁ with rfl | rfl | ⟨hK₁ne, hK₁D⟩ <;>
        rcases hK₂ with rfl | rfl | ⟨hK₂ne, hK₂D⟩
        · exact absurd rfl hneK
        · exact hdisj₁₂
        · exact (hD.1 hH₀D hK₂D (Ne.symm hK₂ne)).mono_left hH₁_sub
        · exact hdisj₁₂.symm
        · exact absurd rfl hneK
        · exact (hD.1 hH₀D hK₂D (Ne.symm hK₂ne)).mono_left hH₂_sub
        · exact (hD.1 hK₁D hH₀D hK₁ne).mono_right hH₁_sub
        · exact (hD.1 hK₁D hH₀D hK₁ne).mono_right hH₂_sub
        · exact hD.1 hK₁D hK₂D hneK
      · ext e
        rw [← hD.2]
        simp only [D', Set.mem_iUnion, Finset.mem_insert, Finset.mem_erase, exists_prop]
        constructor
        · rintro ⟨K, rfl | rfl | ⟨_, hKD⟩, he⟩
          · exact ⟨p.toSubgraph, hH₀D, hH₁_sub he⟩
          · exact ⟨p.toSubgraph, hH₀D, hH₂_sub he⟩
          · exact ⟨K, hKD, he⟩
        · rintro ⟨K, hKD, he⟩
          by_cases hKp : K = p.toSubgraph
          · subst hKp
            rw [← hunion₁₂, Set.mem_union] at he
            rcases he with he₁ | he₂
            · exact ⟨H₁, Or.inl rfl, he₁⟩
            · exact ⟨H₂, Or.inr (Or.inl rfl), he₂⟩
          · exact ⟨K, Or.inr (Or.inr ⟨hKp, hKD⟩), he⟩
      · have hcard_er : (D.erase p.toSubgraph).card = D.card - 1 := Finset.card_erase_of_mem hH₀D
        have h1 : D'.card ≤ (insert H₂ (D.erase p.toSubgraph)).card + 1 := Finset.card_insert_le _ _
        have h2 : (insert H₂ (D.erase p.toSubgraph)).card ≤ (D.erase p.toSubgraph).card + 1 :=
          Finset.card_insert_le _ _
        have hpos : 1 ≤ D.card := Finset.card_pos.mpr ⟨_, hH₀D⟩
        omega

/-- Pulling back a walk whose support stays inside a subset `S` to `G.induce S`. -/
lemma walk_pullback_induce {V : Type*} {G : SimpleGraph V} {S : Set V}
    {a b : V} (p : G.Walk a b) (hS : ∀ x ∈ p.support, x ∈ S) :
    ∃ (ha : a ∈ S) (hb : b ∈ S) (q : (G.induce S).Walk ⟨a, ha⟩ ⟨b, hb⟩),
      q.map (indHom G S) = p := by
  induction p with
  | nil =>
    rename_i a
    have ha : a ∈ S := hS a (by simp)
    exact ⟨ha, ha, Walk.nil, rfl⟩
  | @cons a b c hadj p' ih =>
    have ha : a ∈ S := hS a (by simp)
    have hS' : ∀ x ∈ p'.support, x ∈ S := fun x hx => hS x (List.mem_cons_of_mem a hx)
    obtain ⟨hb, hc, q', hq'⟩ := ih hS'
    have hadj' : (G.induce S).Adj ⟨a, ha⟩ ⟨b, hb⟩ := hadj
    refine ⟨ha, hc, Walk.cons hadj' q', ?_⟩
    rw [Walk.map_cons, hq']
    rfl

lemma isPath_of_map_indHom {V : Type*} {G : SimpleGraph V} {S : Set V}
    {a b : S} {q : (G.induce S).Walk a b} (hp : (q.map (indHom G S)).IsPath) :
    q.IsPath := by
  rw [Walk.isPath_def] at hp ⊢
  rw [Walk.support_map] at hp
  exact List.Nodup.of_map _ hp

lemma subgraph_pullback_induce {V : Type*} {G : SimpleGraph V} {S : Set V}
    {a b : V} {p : G.Walk a b} (hp : p.IsPath) (hS : ∀ x ∈ p.support, x ∈ S) :
    ∃ (ha : a ∈ S) (hb : b ∈ S) (q : (G.induce S).Walk ⟨a, ha⟩ ⟨b, hb⟩),
      q.IsPath ∧ q.toSubgraph.map (indHom G S) = p.toSubgraph := by
  obtain ⟨ha, hb, q, hq⟩ := walk_pullback_induce p hS
  refine ⟨ha, hb, q, isPath_of_map_indHom (hq ▸ hp), ?_⟩
  exact (Walk.toSubgraph_map (indHom G S) q).symm.trans (congrArg Walk.toSubgraph hq)

/-- General pullback of a family of paths in `G` whose edges lie inside `G.induce S` and
partition `Sym2.map Subtype.val '' (G.induce S).edgeSet`. -/
lemma decomp_pullback_induce {V : Type*} {G : SimpleGraph V} {S : Set V}
    (D : Finset G.Subgraph)
    (hP : ∀ H ∈ D, ∃ (a b : V) (p : G.Walk a b), p.IsPath ∧ H = p.toSubgraph ∧ ∀ x ∈ p.support, x ∈ S)
    (hdisj : (D : Set G.Subgraph).PairwiseDisjoint (fun H => H.edgeSet))
    (hunion : (⋃ H ∈ D, H.edgeSet) = Sym2.map Subtype.val '' (G.induce S).edgeSet) :
    ∃ D' : Finset (G.induce S).Subgraph,
      (∀ K ∈ D', Erdos583.IsPathSubgraph K) ∧
      IsDecomposition (G.induce S) D' ∧
      D'.card ≤ D.card ∧
      (∀ H ∈ D, ∃ K ∈ D', K.map (indHom G S) = H) := by
  classical
  have hex : ∀ H : G.Subgraph, H ∈ D → ∃ K : (G.induce S).Subgraph,
      Erdos583.IsPathSubgraph K ∧ K.map (indHom G S) = H := by
    intro H hHD
    rcases hP H hHD with ⟨a, b, p, hp, rfl, hS⟩
    obtain ⟨ha, hb, q, hqp, hmap⟩ := subgraph_pullback_induce hp hS
    exact ⟨q.toSubgraph, ⟨⟨a, ha⟩, ⟨b, hb⟩, q, hqp, rfl⟩, hmap⟩
  let f : G.Subgraph → (G.induce S).Subgraph := fun H =>
    if h : H ∈ D then (hex H h).choose else ⊥
  let D' := D.image f
  have hf_map : ∀ H (h : H ∈ D), (f H).map (indHom G S) = H := by
    intro H h; simp only [f, dif_pos h]; exact (hex H h).choose_spec.2
  have hf_path : ∀ H (h : H ∈ D), Erdos583.IsPathSubgraph (f H) := by
    intro H h; simp only [f, dif_pos h]; exact (hex H h).choose_spec.1
  refine ⟨D', ?_, ⟨?_, ?_⟩, Finset.card_image_le, ?_⟩
  · intro K hK
    rcases Finset.mem_image.mp hK with ⟨H, hHD, rfl⟩
    exact hf_path H hHD
  · intro K₁ hK₁ K₂ hK₂ hne
    rcases Finset.mem_image.mp hK₁ with ⟨H₁, hH₁, rfl⟩
    rcases Finset.mem_image.mp hK₂ with ⟨H₂, hH₂, rfl⟩
    have hHne : H₁ ≠ H₂ := fun h => hne (by subst h; rfl)
    have hd : Disjoint H₁.edgeSet H₂.edgeSet := hdisj hH₁ hH₂ hHne
    rw [← hf_map H₁ hH₁, ← hf_map H₂ hH₂, Subgraph.edgeSet_map, Subgraph.edgeSet_map] at hd
    change Disjoint (f H₁).edgeSet (f H₂).edgeSet
    rw [Set.disjoint_left]
    intro e he₁ he₂
    exact Set.disjoint_left.mp hd ⟨e, he₁, rfl⟩ ⟨e, he₂, rfl⟩
  · ext e
    have hinj := sym2_map_injective (indHom_injective G S)
    have hiff : e ∈ (⋃ K ∈ D', K.edgeSet) ↔
        Sym2.map (indHom G S) e ∈ Sym2.map (indHom G S) '' (⋃ K ∈ D', K.edgeSet) :=
      (hinj.mem_set_image).symm
    have hiff2 : e ∈ (G.induce S).edgeSet ↔
        Sym2.map (indHom G S) e ∈ Sym2.map (indHom G S) '' (G.induce S).edgeSet :=
      (hinj.mem_set_image).symm
    rw [hiff, hiff2, ← biUnion_edgeSet_image_map (indHom G S) D']
    have himg : D'.image (Subgraph.map (indHom G S)) = D := by
      ext H
      simp only [D', Finset.mem_image]
      constructor
      · rintro ⟨K, ⟨H₀, hH₀, rfl⟩, rfl⟩; rwa [hf_map H₀ hH₀]
      · intro hHD; exact ⟨f H, ⟨H, hHD, rfl⟩, hf_map H hHD⟩
    rw [himg]
    exact Set.ext_iff.mp hunion (Sym2.map (indHom G S) e)
  · intro H hHD
    exact ⟨f H, Finset.mem_image_of_mem f hHD, hf_map H hHD⟩

/-! ## 2. Bridge-Doubling Graph & Half-Size Endpoint Amplifier (`gallai_iff_P_endpoint`) -/

/-- Two disjoint copies of `H` joined by a single bridge edge between `Sum.inl u` and `Sum.inr u`. -/
def bridgeDouble {V : Type*} (H : SimpleGraph V) (u : V) : SimpleGraph (V ⊕ V) where
  Adj x y :=
    match x, y with
    | Sum.inl a, Sum.inl b => H.Adj a b
    | Sum.inr a, Sum.inr b => H.Adj a b
    | Sum.inl a, Sum.inr b => a = u ∧ b = u
    | Sum.inr a, Sum.inl b => a = u ∧ b = u
  symm := ⟨by
    rintro (a | a) (b | b) h
    · exact h.symm
    · exact ⟨h.2, h.1⟩
    · exact ⟨h.2, h.1⟩
    · exact h.symm⟩
  loopless := ⟨by
    rintro (a | a) h
    · exact H.loopless.irrefl a h
    · exact H.loopless.irrefl a h⟩

lemma bridgeDouble_connected {V : Type*} {H : SimpleGraph V} (hH : H.Connected) (u : V) :
    (bridgeDouble H u).Connected := by
  have : Nonempty (V ⊕ V) := ⟨Sum.inl u⟩
  refine ⟨fun x y => ?_⟩
  have reach_l : ∀ z : V ⊕ V, (bridgeDouble H u).Reachable z (Sum.inl u) := by
    rintro (a | a)
    · obtain ⟨w⟩ := hH a u
      exact ⟨w.map ⟨Sum.inl, fun h => h⟩⟩
    · obtain ⟨w⟩ := hH a u
      have hw : (bridgeDouble H u).Reachable (Sum.inr a) (Sum.inr u) :=
        ⟨w.map ⟨Sum.inr, fun h => h⟩⟩
      exact hw.trans (Adj.reachable (by simp [bridgeDouble]))
  exact (reach_l x).trans (reach_l y).symm

/-- A walk in `bridgeDouble H u` that does not use the bridge edge stays on one side. -/
lemma bridgeDouble_walk_stays_side {V : Type*} {H : SimpleGraph V} {u : V}
    {x y : V ⊕ V} (p : (bridgeDouble H u).Walk x y)
    (hno : s(Sum.inl u, Sum.inr u) ∉ p.toSubgraph.edgeSet) :
    (∀ z ∈ p.support, z.isLeft) ∨ (∀ z ∈ p.support, z.isRight) := by
  induction p with
  | nil =>
    rename_i x
    cases x with
    | inl a => left; intro z hz; simp at hz; subst hz; rfl
    | inr a => right; intro z hz; simp at hz; subst hz; rfl
  | @cons a b c hadj p' ih =>
    have hno' : s(Sum.inl u, Sum.inr u) ∉ p'.toSubgraph.edgeSet := by
      intro hm; apply hno
      rw [Walk.mem_edges_toSubgraph] at hm ⊢
      exact List.mem_cons_of_mem _ hm
    have hne_br : s(a, b) ≠ s(Sum.inl u, Sum.inr u) := by
      intro heq; apply hno
      rw [Walk.mem_edges_toSubgraph, ← heq]
      exact List.mem_cons_self
    have hsame : (a.isLeft ∧ b.isLeft) ∨ (a.isRight ∧ b.isRight) := by
      cases a <;> cases b
      · exact Or.inl ⟨rfl, rfl⟩
      · exfalso
        rcases hadj with ⟨rfl, rfl⟩
        exact hne_br rfl
      · exfalso
        rcases hadj with ⟨rfl, rfl⟩
        exact hne_br Sym2.eq_swap
      · exact Or.inr ⟨rfl, rfl⟩
    rcases ih hno' with hl | hr
    · have hb : b.isLeft := hl b (Walk.start_mem_support p')
      have ha : a.isLeft := by rcases hsame with ⟨ha, _⟩ | ⟨_, hbr⟩; exact ha; cases b <;> simp at hb hbr
      left
      intro z hz
      simp only [Walk.support_cons, List.mem_cons] at hz
      rcases hz with rfl | hz'
      · exact ha
      · exact hl z hz'
    · have hb : b.isRight := hr b (Walk.start_mem_support p')
      have ha : a.isRight := by rcases hsame with ⟨_, hbl⟩ | ⟨ha, _⟩; cases b <;> simp at hb hbl; exact ha
      right
      intro z hz
      simp only [Walk.support_cons, List.mem_cons] at hz
      rcases hz with rfl | hz'
      · exact ha
      · exact hr z hz'

/-- **Half-Size Bridge-Doubling Endpoint Theorem:**
If `H` is connected on `n ≥ 2` vertices and `bridgeDouble H u` decomposes into `≤ 2 * a` paths,
then `H` admits an `a`-path decomposition having `u` as an endpoint (`HasEndpointPathDecomp H u a`)!
(Applies in particular to every even-order `n = 2a` graph assuming Gallai at order `2n = 4a`!) -/
theorem bridge_doubling_endpoint {V : Type*} [Fintype V]
    {H : SimpleGraph V} (hH : H.Connected) (hn : 2 ≤ Fintype.card V)
    (u : V) {a : ℕ} (ha : 1 ≤ a)
    (h2 : HasPathDecomp (bridgeDouble H u) (2 * a)) :
    HasEndpointPathDecomp H u a := by
  classical
  let G₂ := bridgeDouble H u
  rcases h2 with ⟨D₀, hP₀, hD₀, hC₀⟩
  obtain ⟨D, hDsub, hne, hD, hCD⟩ := strip_empty_subgraphs hD₀
  have hP : ∀ K ∈ D, Erdos583.IsPathSubgraph K := fun K hK => hP₀ K (hDsub hK)
  have hC : D.card ≤ 2 * a := le_trans hCD hC₀
  -- Find the unique path K* ∈ D containing the bridge edge s(inl u, inr u)
  have hbr : G₂.Adj (Sum.inl u) (Sum.inr u) := ⟨rfl, rfl⟩
  have hbr_mem : s(Sum.inl u, Sum.inr u) ∈ ⋃ K ∈ D, K.edgeSet := by rw [hD.2]; exact hbr
  simp only [Set.mem_iUnion, exists_prop] at hbr_mem
  rcases hbr_mem with ⟨Kstar, hKsD, hbr_Ks⟩
  -- Every K ∈ D.erase Kstar avoids the bridge edge, hence stays completely on the Left or Right!
  let DL := (D.erase Kstar).filter (fun K => ∃ e ∈ K.edgeSet, ∀ x ∈ e, x.isLeft)
  let DR := (D.erase Kstar).filter (fun K => ∃ e ∈ K.edgeSet, ∀ x ∈ e, x.isRight)
  have h_edge_side : ∀ e ∈ G₂.edgeSet, e ≠ s(Sum.inl u, Sum.inr u) →
      (∀ x ∈ e, x.isLeft) ∨ (∀ x ∈ e, x.isRight) := by
    intro e he hne_br
    induction e using Sym2.ind with | _ x y =>
    simp only [SimpleGraph.mem_edgeSet] at he
    cases x <;> cases y
    · left; intro z hz; simp only [Sym2.mem_iff] at hz; rcases hz with rfl | rfl <;> rfl
    · exfalso; rcases he with ⟨rfl, rfl⟩; exact hne_br rfl
    · exfalso; rcases he with ⟨rfl, rfl⟩; exact hne_br Sym2.eq_swap
    · right; intro z hz; simp only [Sym2.mem_iff] at hz; rcases hz with rfl | rfl <;> rfl
  have h_path_side : ∀ K ∈ D.erase Kstar,
      (∀ x y (q : G₂.Walk x y), q.IsPath → K = q.toSubgraph →
        (∀ z ∈ q.support, z.isLeft) ∨ (∀ z ∈ q.support, z.isRight)) := by
    intro K hKer x y q _ hKq
    have hKD := (Finset.mem_erase.mp hKer).2
    have hKne := (Finset.mem_erase.mp hKer).1
    have hno : s(Sum.inl u, Sum.inr u) ∉ q.toSubgraph.edgeSet := fun hm =>
      Set.disjoint_left.mp (hD.1 hKD hKsD hKne) (hKq ▸ hm) hbr_Ks
    exact bridgeDouble_walk_stays_side q hno
  -- DL and DR are disjoint and cover D.erase Kstar
  have hdisj_LR : Disjoint DL DR := by
    rw [Finset.disjoint_left]
    intro K hKL hKR
    have hKer := (Finset.mem_filter.mp hKL).1
    have hKD := (Finset.mem_erase.mp hKer).2
    rcases (Finset.mem_filter.mp hKL).2 with ⟨eL, heL, hL⟩
    rcases (Finset.mem_filter.mp hKR).2 with ⟨eR, heR, hR⟩
    rcases hP K hKD with ⟨x, y, q, hq, hKq⟩
    rcases h_path_side K hKer x y q hq hKq with hallL | hallR
    · induction eR using Sym2.ind with | _ a' b' =>
      rw [hKq, Walk.mem_edges_toSubgraph] at heR
      have haL := hallL a' (Walk.fst_mem_support_of_mem_edges q heR)
      have haR := hR a' (Sym2.mem_mk_left a' b')
      cases a' <;> simp at haL haR
    · induction eL using Sym2.ind with | _ a' b' =>
      rw [hKq, Walk.mem_edges_toSubgraph] at heL
      have haR := hallR a' (Walk.fst_mem_support_of_mem_edges q heL)
      have haL := hL a' (Sym2.mem_mk_left a' b')
      cases a' <;> simp at haL haR
  have hunion_LR : DL ∪ DR = D.erase Kstar := by
    ext K
    simp only [DL, DR, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro hKer
      have hKD := (Finset.mem_erase.mp hKer).2
      have hKne := (Finset.mem_erase.mp hKer).1
      rcases hne K hKD with ⟨e, heK⟩
      have heG : e ∈ G₂.edgeSet := by rw [← hD.2]; exact Set.mem_biUnion hKD heK
      have hne_br : e ≠ s(Sum.inl u, Sum.inr u) := fun h =>
        Set.disjoint_left.mp (hD.1 hKD hKsD hKne) (h ▸ heK) hbr_Ks
      rcases h_edge_side e heG hne_br with hL | hR
      · exact Or.inl ⟨hKer, e, heK, hL⟩
      · exact Or.inr ⟨hKer, e, heK, hR⟩
  have hsum_LR : DL.card + DR.card ≤ 2 * a - 1 := by
    rw [← Finset.card_union_of_disjoint hdisj_LR, hunion_LR, Finset.card_erase_of_mem hKsD]
    have hpos : 1 ≤ D.card := Finset.card_pos.mpr ⟨Kstar, hKsD⟩
    omega
  -- Helper: extract HasEndpointPathDecomp H u a from EITHER side `S_side` whose subset `D_side` has card ≤ a - 1!
  -- By symmetry, we can swap Left and Right via the involution `swapIso : G₂ ≃g G₂`!
  -- So it suffices to prove extraction from the Left side assuming `DL.card ≤ a - 1`!
  suffices hExtract : ∀ (D_cur : Finset G₂.Subgraph) (K_cur : G₂.Subgraph),
      (∀ K ∈ D_cur, Erdos583.IsPathSubgraph K) →
      (∀ K ∈ D_cur, K.edgeSet.Nonempty) →
      IsDecomposition G₂ D_cur →
      K_cur ∈ D_cur →
      s(Sum.inl u, Sum.inr u) ∈ K_cur.edgeSet →
      ((D_cur.erase K_cur).filter (fun K => ∃ e ∈ K.edgeSet, ∀ x ∈ e, x.isLeft)).card ≤ a - 1 →
      HasEndpointPathDecomp H u a by
    by_cases hLle : DL.card ≤ a - 1
    · exact hExtract D Kstar hP hne hD hKsD hbr_Ks hLle
    · have hRle : DR.card ≤ a - 1 := by omega
      -- Swap left and right sides of G₂ using `Equiv.sumComm`!
      let sw : G₂ ≃g G₂ :=
        { toEquiv := Equiv.sumComm V V
          map_rel_iff' := by rintro (x | x) (y | y) <;> simp [G₂, bridgeDouble] }
      let D_sw := D.image (Subgraph.map sw.toHom)
      let K_sw := Kstar.map sw.toHom
      have hP_sw : ∀ K ∈ D_sw, Erdos583.IsPathSubgraph K := by
        intro K hK
        rcases Finset.mem_image.mp hK with ⟨K', hK', rfl⟩
        exact IsPathSubgraph.map_of_injective sw.toHom sw.injective (hP K' hK')
      have hne_sw : ∀ K ∈ D_sw, K.edgeSet.Nonempty := by
        intro K hK
        rcases Finset.mem_image.mp hK with ⟨K', hK', rfl⟩
        rcases hne K' hK' with ⟨e, he⟩
        exact ⟨Sym2.map sw.toHom e, by rw [Subgraph.edgeSet_map]; exact ⟨e, he, rfl⟩⟩
      have hD_sw : IsDecomposition G₂ D_sw := isDecomposition_map_iso sw hD
      have hKs_sw : K_sw ∈ D_sw := Finset.mem_image_of_mem _ hKsD
      have hbr_sw : s(Sum.inl u, Sum.inr u) ∈ K_sw.edgeSet := by
        rw [Subgraph.edgeSet_map]
        exact ⟨s(Sum.inl u, Sum.inr u), hbr_Ks, by simp [sw, Sym2.eq_swap]⟩
      have hcard_sw :
          ((D_sw.erase K_sw).filter (fun K => ∃ e ∈ K.edgeSet, ∀ x ∈ e, x.isLeft)).card ≤ a - 1 := by
        have hsub : (D_sw.erase K_sw).filter (fun K => ∃ e ∈ K.edgeSet, ∀ x ∈ e, x.isLeft) ⊆
            DR.image (Subgraph.map sw.toHom) := by
          intro K hK
          rcases Finset.mem_filter.mp hK with ⟨hKer, e, heK, hL⟩
          rcases Finset.mem_erase.mp hKer with ⟨hKne, hKD⟩
          rcases Finset.mem_image.mp hKD with ⟨K', hK'D, rfl⟩
          have hK'ne : K' ≠ Kstar := fun h => hKne (by subst h; rfl)
          rw [Subgraph.edgeSet_map] at heK
          rcases heK with ⟨e', he'K', rfl⟩
          refine Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hK'ne, hK'D⟩, e', he'K', ?_⟩)
          intro x hx
          have hLx := hL (sw x) (Sym2.mem_map.mpr ⟨x, hx, rfl⟩)
          cases x <;> simp [sw] at hLx ⊢
        exact le_trans (Finset.card_le_card hsub) (le_trans Finset.card_image_le hRle)
      exact hExtract D_sw K_sw hP_sw hne_sw hD_sw hKs_sw hbr_sw hcard_sw
  -- Now prove `hExtract`: extract `HasEndpointPathDecomp H u a` from the Left side!
  intro D_cur K_cur hP_c _ hD_c hKcD hbr_Kc hDL_le
  let SL : Set (V ⊕ V) := {x | x.isLeft}
  let DL_c := (D_cur.erase K_cur).filter (fun K => ∃ e ∈ K.edgeSet, ∀ x ∈ e, x.isLeft)
  let hisoL : H ≃g G₂.induce SL :=
    { toFun := fun v => ⟨Sum.inl v, rfl⟩
      invFun := fun x => match x with | ⟨Sum.inl v, _⟩ => v | ⟨Sum.inr _, h⟩ => absurd h (by simp [SL])
      left_inv := fun v => rfl
      right_inv := by
        rintro ⟨v | v, hv⟩
        · rfl
        · simp [SL] at hv
      map_rel_iff' := by intro x y; rfl }
  -- Decompose `K_cur` at `Sum.inl u`: `K_cur = p.toSubgraph` with `s(inl u, inr u) ∈ p.edges`!
  rcases hP_c K_cur hKcD with ⟨x₀, y₀, p₀, hp₀, rfl⟩
  have huL_supp : Sum.inl u ∈ p₀.support :=
    Walk.fst_mem_support_of_mem_edges p₀ ((Walk.mem_edges_toSubgraph p₀).mp hbr_Kc)
  obtain ⟨hp1, hp2, hdisj12, hunion12⟩ := path_split_at_vertex p₀ hp₀ huL_supp
  -- Exactly ONE of `p1 = p₀.takeUntil (inl u)` or `p2 = p₀.dropUntil (inl u)` contains `s(inl u, inr u)`!
  -- The OTHER avoids the bridge edge AND contains `Sum.inl u`, hence lies ENTIRELY in `SL` with endpoint `Sum.inl u`!
  have hbr_split : s(Sum.inl u, Sum.inr u) ∈ (p₀.takeUntil (Sum.inl u) huL_supp).toSubgraph.edgeSet ∨
      s(Sum.inl u, Sum.inr u) ∈ (p₀.dropUntil (Sum.inl u) huL_supp).toSubgraph.edgeSet := by
    rw [← Set.mem_union, hunion12]; exact hbr_Kc
  obtain ⟨w_L, pL, hpL, hno_br_pL, hpL_sub_p₀, hpL_cover⟩ :
      ∃ (w_L : V ⊕ V) (pL : G₂.Walk (Sum.inl u) w_L),
        pL.IsPath ∧
        s(Sum.inl u, Sum.inr u) ∉ pL.toSubgraph.edgeSet ∧
        pL.toSubgraph.edgeSet ⊆ p₀.toSubgraph.edgeSet ∧
        (∀ e ∈ p₀.toSubgraph.edgeSet, (∀ z ∈ e, z.isLeft) → e ∈ pL.toSubgraph.edgeSet) := by
    rcases hbr_split with h1 | h2
    · -- Bridge is in takeUntil -> dropUntil avoids the bridge AND has ALL left edges of p₀!
      have hno2 : s(Sum.inl u, Sum.inr u) ∉ (p₀.dropUntil (Sum.inl u) huL_supp).toSubgraph.edgeSet :=
        fun hm => Set.disjoint_left.mp hdisj12 h1 hm
      refine ⟨y₀, p₀.dropUntil (Sum.inl u) huL_supp, hp2, hno2,
        by rw [← hunion12]; exact Set.subset_union_right, ?_⟩
      intro e he hL
      rw [← hunion12, Set.mem_union] at he
      rcases he with he1 | he2
      · -- Show p1 = takeUntil cannot contain any left edge! Wait: p1 starts at x₀, ends at inl u,
        -- and contains the bridge s(inl u, inr u) -> since p1 is simple, the bridge must be its LAST edge!
        -- So the prefix of p1 before inl u avoids the bridge and hits inr u -> stays ENTIRELY on the RIGHT!
        exfalso
        let q1 := (p₀.takeUntil (Sum.inl u) huL_supp).reverse
        have hq1_path : q1.IsPath := hp1.reverse
        have hq1_edges : q1.toSubgraph.edgeSet = (p₀.takeUntil (Sum.inl u) huL_supp).toSubgraph.edgeSet := by
          rw [Walk.toSubgraph_reverse]
        cases hq1_eq : q1 with
        | nil =>
          rw [← hq1_edges, hq1_eq] at h1
          simp at h1
        | @cons _ b _ hadj tail =>
          have hiff := (Walk.cons_isPath_iff hadj tail).mp (hq1_eq ▸ hq1_path)
          -- Can s(inl u, inr u) be in tail? NO, because inl u ∉ tail.support!
          have hbr_not_tail : s(Sum.inl u, Sum.inr u) ∉ tail.toSubgraph.edgeSet := fun hm =>
            hiff.2 (Walk.fst_mem_support_of_mem_edges tail ((Walk.mem_edges_toSubgraph tail).mp hm))
          -- Therefore the first edge s(inl u, b) MUST be the bridge s(inl u, inr u), so b = inr u!
          have hb_eq : b = Sum.inr u := by
            rw [← hq1_edges, hq1_eq, Walk.mem_edges_toSubgraph, Walk.edges_cons, List.mem_cons] at h1
            rcases h1 with heq | hmtail
            · simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at heq
              rcases heq with ⟨_, rfl⟩ | ⟨_, hbad⟩
              · rfl
              · cases hbad
            · exact absurd ((Walk.mem_edges_toSubgraph tail).mpr hmtail) hbr_not_tail
          subst hb_eq
          -- Now `tail` starts at `Sum.inr u` and avoids the bridge -> ALL of `tail.support` is Right!
          have htail_R : ∀ z ∈ tail.support, z.isRight := by
            rcases bridgeDouble_walk_stays_side tail hbr_not_tail with htl | htr
            · have := htl (Sum.inr u) (Walk.start_mem_support tail); simp at this
            · exact htr
          -- Check `e ∈ q1.toSubgraph.edgeSet`: either `e = s(inl u, inr u)` or `e ∈ tail.edges`!
          rw [← hq1_edges, hq1_eq, Walk.mem_edges_toSubgraph, Walk.edges_cons, List.mem_cons] at he1
          rcases he1 with rfl | hetail
          · have := hL (Sum.inr u) (Sym2.mem_mk_right _ _); simp at this
          · induction e using Sym2.ind with | _ a' b' =>
            have haR := htail_R a' (Walk.fst_mem_support_of_mem_edges tail hetail)
            have haL := hL a' (Sym2.mem_mk_left a' b')
            cases a' <;> simp at haL haR
      · exact he2
    · -- Symmetric: bridge is in dropUntil -> (takeUntil).reverse avoids bridge and has ALL left edges!
      have hno1 : s(Sum.inl u, Sum.inr u) ∉ (p₀.takeUntil (Sum.inl u) huL_supp).reverse.toSubgraph.edgeSet := by
        rw [Walk.toSubgraph_reverse]
        exact fun hm => Set.disjoint_left.mp hdisj12 hm h2
      refine ⟨x₀, (p₀.takeUntil (Sum.inl u) huL_supp).reverse, hp1.reverse, hno1,
        by rw [Walk.toSubgraph_reverse, ← hunion12]; exact Set.subset_union_left, ?_⟩
      intro e he hL
      rw [Walk.toSubgraph_reverse]
      rw [← hunion12, Set.mem_union] at he
      rcases he with he1 | he2
      · exact he1
      · exfalso
        let q2 := p₀.dropUntil (Sum.inl u) huL_supp
        cases hq2_eq : q2 with
        | nil =>
          change s(Sum.inl u, Sum.inr u) ∈ q2.toSubgraph.edgeSet at h2
          rw [hq2_eq] at h2; simp at h2
        | @cons _ b _ hadj tail =>
          have hiff := (Walk.cons_isPath_iff hadj tail).mp (hq2_eq ▸ hp2)
          have hbr_not_tail : s(Sum.inl u, Sum.inr u) ∉ tail.toSubgraph.edgeSet := fun hm =>
            hiff.2 (Walk.fst_mem_support_of_mem_edges tail ((Walk.mem_edges_toSubgraph tail).mp hm))
          have hb_eq : b = Sum.inr u := by
            change s(Sum.inl u, Sum.inr u) ∈ q2.toSubgraph.edgeSet at h2
            rw [hq2_eq, Walk.mem_edges_toSubgraph, Walk.edges_cons, List.mem_cons] at h2
            rcases h2 with heq | hmtail
            · simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at heq
              rcases heq with ⟨_, rfl⟩ | ⟨_, hbad⟩
              · rfl
              · cases hbad
            · exact absurd ((Walk.mem_edges_toSubgraph tail).mpr hmtail) hbr_not_tail
          subst hb_eq
          have htail_R : ∀ z ∈ tail.support, z.isRight := by
            rcases bridgeDouble_walk_stays_side tail hbr_not_tail with htl | htr
            · have := htl (Sum.inr u) (Walk.start_mem_support tail); simp at this
            · exact htr
          change e ∈ q2.toSubgraph.edgeSet at he2
          rw [hq2_eq, Walk.mem_edges_toSubgraph, Walk.edges_cons, List.mem_cons] at he2
          rcases he2 with rfl | hetail
          · have := hL (Sum.inr u) (Sym2.mem_mk_right _ _); simp at this
          · induction e using Sym2.ind with | _ a' b' =>
            have haR := htail_R a' (Walk.fst_mem_support_of_mem_edges tail hetail)
            have haL := hL a' (Sym2.mem_mk_left a' b')
            cases a' <;> simp at haL haR
  -- `pL` stays entirely on the Left!
  have hpL_supp : ∀ z ∈ pL.support, z ∈ SL := by
    rcases bridgeDouble_walk_stays_side pL hno_br_pL with htl | htr
    · exact htl
    · have := htr (Sum.inl u) (Walk.start_mem_support pL); simp at this
  -- Every `K ∈ DL_c` stays entirely on the Left!
  have hDL_path_SL : ∀ K ∈ DL_c, ∃ (x y : V ⊕ V) (q : G₂.Walk x y),
      q.IsPath ∧ K = q.toSubgraph ∧ ∀ z ∈ q.support, z ∈ SL := by
    intro K hKL
    rcases Finset.mem_filter.mp hKL with ⟨hKer, e₀, he₀K, he₀L⟩
    rcases Finset.mem_erase.mp hKer with ⟨hKne, hKD⟩
    rcases hP_c K hKD with ⟨x, y, q, hq, hKq⟩
    have hno : s(Sum.inl u, Sum.inr u) ∉ q.toSubgraph.edgeSet := fun hm =>
      Set.disjoint_left.mp (hD_c.1 hKD hKcD hKne) (hKq ▸ hm) hbr_Kc
    refine ⟨x, y, q, hq, hKq, ?_⟩
    rcases bridgeDouble_walk_stays_side q hno with htl | htr
    · exact htl
    · exfalso
      induction e₀ using Sym2.ind with | _ a' b' =>
      rw [hKq, Walk.mem_edges_toSubgraph] at he₀K
      have haR := htr a' (Walk.fst_mem_support_of_mem_edges q he₀K)
      have haL := he₀L a' (Sym2.mem_mk_left a' b')
      cases a' <;> simp at haL haR
  have hSL_edges : Sym2.map Subtype.val '' (G₂.induce SL).edgeSet =
      {e ∈ G₂.edgeSet | ∀ z ∈ e, z.isLeft} := by
    ext e
    induction e using Sym2.ind with | _ x y =>
    simp only [Set.mem_image, SimpleGraph.mem_edgeSet, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨e', he', hmap⟩
      induction e' using Sym2.ind with | _ x' y' =>
      simp only [SimpleGraph.mem_edgeSet] at he'
      simp only [Sym2.map_mk, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at hmap
      rcases hmap with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · refine ⟨he', fun z hz => ?_⟩
        simp only [Sym2.mem_iff] at hz; rcases hz with rfl | rfl; exact x'.2; exact y'.2
      · refine ⟨he'.symm, fun z hz => ?_⟩
        simp only [Sym2.mem_iff] at hz; rcases hz with rfl | rfl; exact y'.2; exact x'.2
    · rintro ⟨hxy, hL⟩
      have hx : x ∈ SL := hL x (Sym2.mem_mk_left x y)
      have hy : y ∈ SL := hL y (Sym2.mem_mk_right x y)
      exact ⟨s(⟨x, hx⟩, ⟨y, hy⟩), hxy, rfl⟩
  -- Now split on whether `pL` is trivial (`Sum.inl u = w_L`) or non-trivial!
  by_cases htriv : Sum.inl u = w_L
  · -- `pL` has 0 edges -> `DL_c` alone decomposes `G₂.induce SL` in `≤ a - 1` paths!
    have hpL_emp : pL.toSubgraph.edgeSet = ∅ := by
      subst htriv
      cases pL with
      | nil => ext e; simp
      | cons h _ => exact absurd (Walk.end_mem_support _) ((Walk.cons_isPath_iff h _).mp hpL).2
    have hdisj_DL : (DL_c : Set G₂.Subgraph).PairwiseDisjoint (fun K => K.edgeSet) := by
      intro K₁ hK₁ K₂ hK₂ hneK
      exact hD_c.1 (Finset.mem_erase.mp (Finset.mem_filter.mp hK₁).1).2
                   (Finset.mem_erase.mp (Finset.mem_filter.mp hK₂).1).2 hneK
    have hunion_DL : (⋃ K ∈ DL_c, K.edgeSet) = Sym2.map Subtype.val '' (G₂.induce SL).edgeSet := by
      rw [hSL_edges]
      ext e
      simp only [Set.mem_iUnion, exists_prop, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨K, hKL, heK⟩
        rcases hDL_path_SL K hKL with ⟨x, y, q, _, rfl, hqSL⟩
        refine ⟨by rw [← hD_c.2]; exact Set.mem_biUnion (Finset.mem_erase.mp (Finset.mem_filter.mp hKL).1).2 heK, ?_⟩
        induction e using Sym2.ind with | _ a' b' =>
        rw [Walk.mem_edges_toSubgraph] at heK
        intro z hz; simp only [Sym2.mem_iff] at hz
        rcases hz with rfl | rfl
        · exact hqSL z (Walk.fst_mem_support_of_mem_edges q heK)
        · exact hqSL z (Walk.snd_mem_support_of_mem_edges q heK)
      · rintro ⟨heG, hL⟩
        rw [← hD_c.2] at heG
        simp only [Set.mem_iUnion, exists_prop] at heG
        rcases heG with ⟨K, hKD, heK⟩
        have hKne : K ≠ p₀.toSubgraph := by
          intro h; subst h
          have := hpL_cover e heK hL
          rw [hpL_emp] at this; exact this
        exact ⟨K, Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hKne, hKD⟩, e, heK, hL⟩, heK⟩
    obtain ⟨D_S, hP_S, hD_S, hC_S, _⟩ := decomp_pullback_induce DL_c hDL_path_SL hdisj_DL hunion_DL
    have hH_lt : HasPathDecomp H (a - 1) :=
      HasPathDecomp.of_iso hisoL.symm ⟨D_S, hP_S, hD_S, le_trans hC_S hDL_le⟩
    exact hasEndpointPathDecomp_of_strict_lt hH hn u hH_lt ha
  · -- `pL` is non-trivial -> `insert pL.toSubgraph DL_c` decomposes `G₂.induce SL` in `≤ a` paths ending at `Sum.inl u`!
    let DL₁ := insert pL.toSubgraph DL_c
    have hP_DL₁ : ∀ K ∈ DL₁, ∃ (x y : V ⊕ V) (q : G₂.Walk x y),
        q.IsPath ∧ K = q.toSubgraph ∧ ∀ z ∈ q.support, z ∈ SL := by
      intro K hK
      rcases Finset.mem_insert.mp hK with rfl | hKL
      · exact ⟨Sum.inl u, w_L, pL, hpL, rfl, hpL_supp⟩
      · exact hDL_path_SL K hKL
    have hdisj_DL₁ : (DL₁ : Set G₂.Subgraph).PairwiseDisjoint (fun K => K.edgeSet) := by
      intro K₁ hK₁ K₂ hK₂ hneK
      simp only [DL₁, Finset.mem_coe, Finset.mem_insert] at hK₁ hK₂
      rcases hK₁ with rfl | h1 <;> rcases hK₂ with rfl | h2
      · exact absurd rfl hneK
      · have h2er := (Finset.mem_filter.mp h2).1
        exact (hD_c.1 hKcD (Finset.mem_erase.mp h2er).2 (Ne.symm (Finset.mem_erase.mp h2er).1)).mono_left hpL_sub_p₀
      · have h1er := (Finset.mem_filter.mp h1).1
        exact (hD_c.1 (Finset.mem_erase.mp h1er).2 hKcD (Finset.mem_erase.mp h1er).1).mono_right hpL_sub_p₀
      · exact hD_c.1 (Finset.mem_erase.mp (Finset.mem_filter.mp h1).1).2
                     (Finset.mem_erase.mp (Finset.mem_filter.mp h2).1).2 hneK
    have hunion_DL₁ : (⋃ K ∈ DL₁, K.edgeSet) = Sym2.map Subtype.val '' (G₂.induce SL).edgeSet := by
      rw [hSL_edges]
      ext e
      simp only [DL₁, Set.mem_iUnion, Finset.mem_insert, exists_prop, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨K, rfl | hKL, heK⟩
        · refine ⟨by rw [← hD_c.2]; exact Set.mem_biUnion hKcD (hpL_sub_p₀ heK), ?_⟩
          induction e using Sym2.ind with | _ a' b' =>
          rw [Walk.mem_edges_toSubgraph] at heK
          intro z hz; simp only [Sym2.mem_iff] at hz
          rcases hz with rfl | rfl
          · exact hpL_supp z (Walk.fst_mem_support_of_mem_edges pL heK)
          · exact hpL_supp z (Walk.snd_mem_support_of_mem_edges pL heK)
        · rcases hDL_path_SL K hKL with ⟨x, y, q, _, rfl, hqSL⟩
          refine ⟨by rw [← hD_c.2]; exact Set.mem_biUnion (Finset.mem_erase.mp (Finset.mem_filter.mp hKL).1).2 heK, ?_⟩
          induction e using Sym2.ind with | _ a' b' =>
          rw [Walk.mem_edges_toSubgraph] at heK
          intro z hz; simp only [Sym2.mem_iff] at hz
          rcases hz with rfl | rfl
          · exact hqSL z (Walk.fst_mem_support_of_mem_edges q heK)
          · exact hqSL z (Walk.snd_mem_support_of_mem_edges q heK)
      · rintro ⟨heG, hL⟩
        rw [← hD_c.2] at heG
        simp only [Set.mem_iUnion, exists_prop] at heG
        rcases heG with ⟨K, hKD, heK⟩
        by_cases hKp : K = p₀.toSubgraph
        · subst hKp
          exact ⟨pL.toSubgraph, Or.inl rfl, hpL_cover e heK hL⟩
        · exact ⟨K, Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hKp, hKD⟩, e, heK, hL⟩), heK⟩
    obtain ⟨D_S, hP_S, hD_S, hC_S, hcov_S⟩ := decomp_pullback_induce DL₁ hP_DL₁ hdisj_DL₁ hunion_DL₁
    have hcard_DL₁ : DL₁.card ≤ a := by
      have hDLc : DL_c.card ≤ a - 1 := hDL_le
      have hins : DL₁.card ≤ DL_c.card + 1 := Finset.card_insert_le pL.toSubgraph DL_c
      omega
    obtain ⟨huS, hwS, q_S, hq_S_path, hq_S_map⟩ := subgraph_pullback_induce hpL hpL_supp
    obtain ⟨K_q, hK_q_mem, hK_q_eq⟩ := hcov_S pL.toSubgraph (Finset.mem_insert_self _ _)
    have hK_q_is : K_q = q_S.toSubgraph :=
      subgraph_map_injective (indHom G₂ SL) (indHom_injective G₂ SL) (hK_q_eq.trans hq_S_map.symm)
    have hEnd_S : HasEndpointPathDecomp (G₂.induce SL) ⟨Sum.inl u, huS⟩ a :=
      ⟨D_S, hP_S, hD_S, le_trans hC_S hcard_DL₁, ⟨w_L, hwS⟩, q_S, hq_S_path,
        fun h => htriv (congrArg Subtype.val h), hK_q_is ▸ hK_q_mem⟩
    have hEnd_H := HasEndpointPathDecomp.of_iso hisoL.symm hEnd_S
    have hEq_u : hisoL.symm ⟨Sum.inl u, huS⟩ = u := rfl
    rwa [hEq_u] at hEnd_H

/-- **Exact Equivalence (`gallai_iff_P_endpoint`):**
Gallai's Path Decomposition Conjecture for all connected graphs is equivalent to the
endpoint-prescribed strengthening `P(G, u)` for all connected graphs on `n ≥ 2` vertices! -/
theorem gallai_iff_P_endpoint :
    (∀ (n : ℕ) (G : SimpleGraph (Fin n)), G.Connected → HasGallaiDecomp G) ↔
    (∀ (n : ℕ) (G : SimpleGraph (Fin n)), 2 ≤ n → G.Connected →
      ∀ u : Fin n, HasEndpointPathDecomp G u ((n + 1) / 2)) := by
  constructor
  · intro hGallai n G hn hG u
    rcases Nat.even_or_odd n with ⟨a, rfl⟩ | hodd
    · -- Even `n = a + a`: apply `bridge_doubling_endpoint` on `bridgeDouble G u` (order `4a`)!
      have ha : 1 ≤ a := by omega
      have h2G : HasGallaiDecomp (bridgeDouble G u) :=
        HasGallaiDecomp.of_all_fin hGallai (bridgeDouble G u) (bridgeDouble_connected hG u)
      have hcard : Fintype.card (Fin (a + a) ⊕ Fin (a + a)) = 4 * a := by
        simp [Fintype.card_sum]; omega
      unfold HasGallaiDecomp at h2G
      rw [hcard] at h2G
      have hbud : (4 * a + 1) / 2 = 2 * a := by omega
      rw [hbud] at h2G
      have hres := bridge_doubling_endpoint hG (by simp; omega) u ha h2G
      have hbud2 : (a + a + 1) / 2 = a := by omega
      rwa [hbud2]
    · -- Odd `n`: apply `C6MinCE.leaf_attachment_endpoint` on `attachLeaf G u` (order `n + 1`)!
      have hL : HasGallaiDecomp (attachLeaf G u) :=
        HasGallaiDecomp.of_all_fin hGallai (attachLeaf G u) (attachLeaf_connected hG u)
      unfold HasGallaiDecomp at hL
      have hcard_opt : Fintype.card (Option (Fin n)) = Fintype.card (Fin n) + 1 := Fintype.card_option
      rw [hcard_opt] at hL
      rcases leaf_attachment_endpoint G u (by simpa using hodd) hL with hlt | ⟨D, hP, hD, hC, y, p, hp, huy, hpD⟩
      · have hbud : Fintype.card (Fin n) / 2 = (n + 1) / 2 - 1 := by
          simp; rcases hodd with ⟨k, rfl⟩; omega
        rw [hbud] at hlt
        exact hasEndpointPathDecomp_of_strict_lt hG (by simpa using hn) u hlt (by omega)
      · exact ⟨D, hP, hD, by simpa using hC, y, p, hp, huy, hpD⟩
  · intro hP n G hG
    by_cases hn : 2 ≤ n
    · simpa [HasGallaiDecomp] using (hP n G hn hG ⟨0, by omega⟩).toHasPathDecomp
    · exact hasGallaiDecomp_of_card_le_one G (by simp; omega)

/-! ## 3. Reusable Decomposition Gluing Helpers -/

/-- Gluing two edge-disjoint path decompositions on `G.induce A` and `G.induce B` across a bridge
`s(u, v)` by extending a `u`-ending path in `A` along `s(u, v)` (zero extra paths!). -/
lemma combine_bridge_extend {V : Type*} {G : SimpleGraph V}
    {A B : Set V} (hdisj : Disjoint A B) (hcov : A ∪ B = Set.univ)
    {u v : V} (hu : u ∈ A) (hv : v ∈ B) (huv : G.Adj u v)
    (honly : ∀ x ∈ A, ∀ y ∈ B, G.Adj x y → x = u ∧ y = v)
    {k₁ k₂ : ℕ}
    (hA : HasEndpointPathDecomp (G.induce A) ⟨u, hu⟩ k₁)
    (hB : HasPathDecomp (G.induce B) k₂) :
    HasPathDecomp G (k₁ + k₂) := by
  classical
  rcases hA with ⟨DA, hPA, hDA, hCA, wA, pA, hpA, _, hpAD⟩
  rcases hB with ⟨DB, hPB, hDB, hCB⟩
  let fA := indHom G A
  let fB := indHom G B
  -- Map `pA.reverse` into `G` and extend by `huv : G.Adj u v` (`v ∉ A` so `v` is fresh!)
  let pA_G : G.Walk wA.1 u := pA.reverse.map fA
  have hpA_G : pA_G.IsPath := hpA.reverse.map (indHom_injective G A)
  have hv_not_supp : v ∉ pA_G.support := by
    intro hm
    have hm' : v ∈ (pA.reverse.map fA).support := hm
    rw [Walk.support_map, List.mem_map] at hm'
    rcases hm' with ⟨x, _, hxv⟩
    exact Set.disjoint_left.mp hdisj (hxv ▸ x.2) hv
  obtain ⟨hext_path, _, hext_edges⟩ := extend_path_by_fresh_vertex pA_G hpA_G huv hv_not_supp
  let Hext : G.Subgraph := (pA_G.concat huv).toSubgraph
  have hpA_map_edges : pA_G.toSubgraph.edgeSet = (pA.toSubgraph.map fA).edgeSet := by
    change (pA.reverse.map fA).toSubgraph.edgeSet = _
    rw [Walk.toSubgraph_map, Walk.toSubgraph_reverse]
  have hHext_edges : Hext.edgeSet = insert s(u, v) (pA.toSubgraph.map fA).edgeSet := by
    rw [hext_edges, hpA_map_edges]
  let DA' : Finset G.Subgraph := insert Hext ((DA.erase pA.toSubgraph).image (Subgraph.map fA))
  let DB' : Finset G.Subgraph := DB.image (Subgraph.map fB)
  have hA_edge_in : ∀ K ∈ DA, ∀ e ∈ (K.map fA).edgeSet, ∀ z ∈ e, z ∈ A := by
    intro K _ e he z hz
    rw [Subgraph.edgeSet_map] at he
    rcases he with ⟨e', _, rfl⟩
    rcases Sym2.mem_map.mp hz with ⟨x, _, rfl⟩
    exact x.2
  have hB_edge_in : ∀ K ∈ DB, ∀ e ∈ (K.map fB).edgeSet, ∀ z ∈ e, z ∈ B := by
    intro K _ e he z hz
    rw [Subgraph.edgeSet_map] at he
    rcases he with ⟨e', _, rfl⟩
    rcases Sym2.mem_map.mp hz with ⟨x, _, rfl⟩
    exact x.2
  have hdisj_AB_edge : ∀ K₁ ∈ DA, ∀ K₂ ∈ DB, Disjoint (K₁.map fA).edgeSet (K₂.map fB).edgeSet := by
    intro K₁ hK₁ K₂ hK₂
    rw [Set.disjoint_left]
    intro e he₁ he₂
    induction e using Sym2.ind with | _ a b =>
    exact Set.disjoint_left.mp hdisj (hA_edge_in K₁ hK₁ _ he₁ a (Sym2.mem_mk_left a b))
                                     (hB_edge_in K₂ hK₂ _ he₂ a (Sym2.mem_mk_left a b))
  have huv_not_A : ∀ K ∈ DA, s(u, v) ∉ (K.map fA).edgeSet := by
    intro K hK hm
    exact Set.disjoint_left.mp hdisj (hA_edge_in K hK _ hm v (Sym2.mem_mk_right u v)) hv
  have huv_not_B : ∀ K ∈ DB, s(u, v) ∉ (K.map fB).edgeSet := by
    intro K hK hm
    exact Set.disjoint_left.mp hdisj hu (hB_edge_in K hK _ hm u (Sym2.mem_mk_left u v))
  refine ⟨DA' ∪ DB', ?_, ⟨?_, ?_⟩, ?_⟩
  · intro H hH
    rcases Finset.mem_union.mp hH with h1 | h2
    · rcases Finset.mem_insert.mp h1 with rfl | himg
      · exact ⟨wA.1, v, pA_G.concat huv, hext_path, rfl⟩
      · rcases Finset.mem_image.mp himg with ⟨K, hKer, rfl⟩
        exact IsPathSubgraph.map_induce G A (hPA K (Finset.mem_erase.mp hKer).2)
    · rcases Finset.mem_image.mp h2 with ⟨K, hKDB, rfl⟩
      exact IsPathSubgraph.map_induce G B (hPB K hKDB)
  · intro H₁ hH₁ H₂ hH₂ hne
    have hdisj_A : ∀ K₁ ∈ DA, ∀ K₂ ∈ DA, K₁ ≠ K₂ → Disjoint (K₁.map fA).edgeSet (K₂.map fA).edgeSet := by
      intro K₁ h1 K₂ h2 hneK
      rw [Subgraph.edgeSet_map, Subgraph.edgeSet_map]
      exact Set.disjoint_image_of_injective (sym2_map_injective (indHom_injective G A)) (hDA.1 h1 h2 hneK)
    have hdisj_B : ∀ K₁ ∈ DB, ∀ K₂ ∈ DB, K₁ ≠ K₂ → Disjoint (K₁.map fB).edgeSet (K₂.map fB).edgeSet := by
      intro K₁ h1 K₂ h2 hneK
      rw [Subgraph.edgeSet_map, Subgraph.edgeSet_map]
      exact Set.disjoint_image_of_injective (sym2_map_injective (indHom_injective G B)) (hDB.1 h1 h2 hneK)
    simp only [Finset.mem_coe, Finset.mem_union, DA', DB', Finset.mem_insert,
      Finset.mem_image, Finset.mem_erase] at hH₁ hH₂
    rcases hH₁ with (rfl | ⟨K₁, ⟨h1ne, h1D⟩, rfl⟩) | ⟨K₁, h1D, rfl⟩ <;>
    rcases hH₂ with (rfl | ⟨K₂, ⟨h2ne, h2D⟩, rfl⟩) | ⟨K₂, h2D, rfl⟩
    · exact absurd rfl hne
    · change Disjoint Hext.edgeSet (K₂.map fA).edgeSet
      rw [hHext_edges, Set.disjoint_insert_left]
      exact ⟨huv_not_A K₂ h2D, hdisj_A pA.toSubgraph hpAD K₂ h2D (Ne.symm h2ne)⟩
    · change Disjoint Hext.edgeSet (K₂.map fB).edgeSet
      rw [hHext_edges, Set.disjoint_insert_left]
      exact ⟨huv_not_B K₂ h2D, hdisj_AB_edge pA.toSubgraph hpAD K₂ h2D⟩
    · change Disjoint (K₁.map fA).edgeSet Hext.edgeSet
      rw [hHext_edges, Set.disjoint_insert_right]
      exact ⟨huv_not_A K₁ h1D, hdisj_A K₁ h1D pA.toSubgraph hpAD h1ne⟩
    · exact hdisj_A K₁ h1D K₂ h2D (fun h => hne (by subst h; rfl))
    · exact hdisj_AB_edge K₁ h1D K₂ h2D
    · change Disjoint (K₁.map fB).edgeSet Hext.edgeSet
      rw [hHext_edges, Set.disjoint_insert_right]
      exact ⟨huv_not_B K₁ h1D, (hdisj_AB_edge pA.toSubgraph hpAD K₁ h1D).symm⟩
    · exact (hdisj_AB_edge K₂ h2D K₁ h1D).symm
    · exact hdisj_B K₁ h1D K₂ h2D (fun h => hne (by subst h; rfl))
  · ext e
    induction e using Sym2.ind with | _ x y =>
    simp only [Set.mem_iUnion, Finset.mem_union, DA', DB', Finset.mem_insert, Finset.mem_image,
      Finset.mem_erase, exists_prop, SimpleGraph.mem_edgeSet]
    constructor
    · rintro ⟨H, (rfl | ⟨K, ⟨_, hKD⟩, rfl⟩) | ⟨K, hKD, rfl⟩, heH⟩
      · rw [hHext_edges, Set.mem_insert_iff] at heH
        rcases heH with heq | hmem
        · show s(x, y) ∈ G.edgeSet; rw [heq]; exact huv
        · rw [Subgraph.edgeSet_map] at hmem
          rcases hmem with ⟨e', he', heq⟩
          have : e' ∈ (G.induce A).edgeSet := by rw [← hDA.2]; exact Set.mem_biUnion hpAD he'
          show s(x, y) ∈ G.edgeSet; rw [← heq]
          induction e' using Sym2.ind with | _ a' b' => exact this
      · rw [Subgraph.edgeSet_map] at heH
        rcases heH with ⟨e', he', heq⟩
        have : e' ∈ (G.induce A).edgeSet := by rw [← hDA.2]; exact Set.mem_biUnion hKD he'
        show s(x, y) ∈ G.edgeSet; rw [← heq]
        induction e' using Sym2.ind with | _ a' b' => exact this
      · rw [Subgraph.edgeSet_map] at heH
        rcases heH with ⟨e', he', heq⟩
        have : e' ∈ (G.induce B).edgeSet := by rw [← hDB.2]; exact Set.mem_biUnion hKD he'
        show s(x, y) ∈ G.edgeSet; rw [← heq]
        induction e' using Sym2.ind with | _ a' b' => exact this
    · intro hxy
      have hx : x ∈ A ∨ x ∈ B := by rw [← Set.mem_union, hcov]; trivial
      have hy : y ∈ A ∨ y ∈ B := by rw [← Set.mem_union, hcov]; trivial
      rcases hx with hxA | hxB <;> rcases hy with hyA | hyB
      · have heA : s(⟨x, hxA⟩, ⟨y, hyA⟩) ∈ ⋃ K ∈ DA, K.edgeSet := by rw [hDA.2]; exact hxy
        simp only [Set.mem_iUnion, exists_prop] at heA
        rcases heA with ⟨K, hKD, heK⟩
        by_cases hKp : K = pA.toSubgraph
        · subst hKp
          refine ⟨Hext, Or.inl (Or.inl rfl), ?_⟩
          rw [hHext_edges, Set.mem_insert_iff]
          exact Or.inr (by rw [Subgraph.edgeSet_map]; exact ⟨_, heK, rfl⟩)
        · exact ⟨K.map fA, Or.inl (Or.inr ⟨K, ⟨hKp, hKD⟩, rfl⟩),
            by rw [Subgraph.edgeSet_map]; exact ⟨_, heK, rfl⟩⟩
      · rcases honly x hxA y hyB hxy with ⟨rfl, rfl⟩
        exact ⟨Hext, Or.inl (Or.inl rfl), by rw [hHext_edges]; exact Set.mem_insert _ _⟩
      · rcases honly y hyA x hxB hxy.symm with ⟨rfl, rfl⟩
        exact ⟨Hext, Or.inl (Or.inl rfl), by rw [hHext_edges, Sym2.eq_swap]; exact Set.mem_insert _ _⟩
      · have heB : s(⟨x, hxB⟩, ⟨y, hyB⟩) ∈ ⋃ K ∈ DB, K.edgeSet := by rw [hDB.2]; exact hxy
        simp only [Set.mem_iUnion, exists_prop] at heB
        rcases heB with ⟨K, hKD, heK⟩
        exact ⟨K.map fB, Or.inr ⟨K, hKD, rfl⟩, by rw [Subgraph.edgeSet_map]; exact ⟨_, heK, rfl⟩⟩
  · have h1 : (DA' ∪ DB').card ≤ DA'.card + DB'.card := Finset.card_union_le _ _
    have h2 : DA'.card ≤ ((DA.erase pA.toSubgraph).image (Subgraph.map fA)).card + 1 := Finset.card_insert_le _ _
    have h3 : ((DA.erase pA.toSubgraph).image (Subgraph.map fA)).card ≤ (DA.erase pA.toSubgraph).card :=
      Finset.card_image_le
    have h4 : (DA.erase pA.toSubgraph).card = DA.card - 1 := Finset.card_erase_of_mem hpAD
    have hpos : 1 ≤ DA.card := Finset.card_pos.mpr ⟨_, hpAD⟩
    have h5 : DB'.card ≤ DB.card := Finset.card_image_le
    omega

/-- Gluing two endpoint-prescribed path decompositions on `G.induce A` (ending at `u`) and
`G.induce B` (ending at `v`) across a bridge `s(u, v)` by MERGING both paths through `s(u, v)`
(saving 1 path: total `≤ k₁ + k₂ - 1`)! -/
lemma combine_bridge_merge {V : Type*} {G : SimpleGraph V}
    {A B : Set V} (hdisj : Disjoint A B) (hcov : A ∪ B = Set.univ)
    {u v : V} (hu : u ∈ A) (hv : v ∈ B) (huv : G.Adj u v)
    (honly : ∀ x ∈ A, ∀ y ∈ B, G.Adj x y → x = u ∧ y = v)
    {k₁ k₂ : ℕ}
    (hA : HasEndpointPathDecomp (G.induce A) ⟨u, hu⟩ k₁)
    (hB : HasEndpointPathDecomp (G.induce B) ⟨v, hv⟩ k₂) :
    HasPathDecomp G (k₁ + k₂ - 1) := by
  classical
  rcases hA with ⟨DA, hPA, hDA, hCA, wA, pA, hpA, _, hpAD⟩
  rcases hB with ⟨DB, hPB, hDB, hCB, wB, pB, hpB, _, hpBD⟩
  let fA := indHom G A
  let fB := indHom G B
  let pA_G : G.Walk wA.1 u := pA.reverse.map fA
  let pB_G : G.Walk v wB.1 := pB.map fB
  have hpA_G : pA_G.IsPath := hpA.reverse.map (indHom_injective G A)
  have hpB_G : pB_G.IsPath := hpB.map (indHom_injective G B)
  -- Merge `pA_G` (in A) with `Walk.cons huv pB_G` (u followed by vertices in B)!
  have hu_not_B : u ∉ pB_G.support := by
    intro hm
    have hm' : u ∈ (pB.map fB).support := hm
    rw [Walk.support_map, List.mem_map] at hm'
    rcases hm' with ⟨x, _, hxu⟩
    exact Set.disjoint_left.mp hdisj hu (hxu ▸ x.2)
  have hq_path : (Walk.cons huv pB_G).IsPath := (Walk.cons_isPath_iff huv pB_G).mpr ⟨hpB_G, hu_not_B⟩
  have hdisj_supp : pA_G.support.Disjoint (Walk.cons huv pB_G).support.tail := by
    intro z hzA hzB
    have hzA' : z ∈ (pA.reverse.map fA).support := hzA
    have hzB' : z ∈ (pB.map fB).support := by
      rw [Walk.support_cons, List.tail_cons] at hzB; exact hzB
    rw [Walk.support_map, List.mem_map] at hzA' hzB'
    rcases hzA' with ⟨x, _, rfl⟩
    rcases hzB' with ⟨y, _, hxy⟩
    change y.1 = x.1 at hxy
    exact Set.disjoint_left.mp hdisj x.2 (hxy ▸ y.2)
  obtain ⟨hmerge_path, hmerge_edges⟩ := path_merge_at_common_endpoint hpA_G hq_path hdisj_supp
  let Hmerge : G.Subgraph := (pA_G.append (Walk.cons huv pB_G)).toSubgraph
  have hHmerge_edges : Hmerge.edgeSet =
      insert s(u, v) ((pA.toSubgraph.map fA).edgeSet ∪ (pB.toSubgraph.map fB).edgeSet) := by
    rw [hmerge_edges]
    have h1 : pA_G.toSubgraph.edgeSet = (pA.toSubgraph.map fA).edgeSet := by
      change (pA.reverse.map fA).toSubgraph.edgeSet = _
      rw [Walk.toSubgraph_map, Walk.toSubgraph_reverse]
    have h2 : (Walk.cons huv pB_G).toSubgraph.edgeSet = insert s(u, v) (pB.toSubgraph.map fB).edgeSet := by
      ext e
      have hpB_eq : pB_G.toSubgraph.edgeSet = (pB.toSubgraph.map fB).edgeSet := by
        change (pB.map fB).toSubgraph.edgeSet = _; rw [Walk.toSubgraph_map]
      rw [← hpB_eq]
      simp only [Walk.mem_edges_toSubgraph, Walk.edges_cons, List.mem_cons, Set.mem_insert_iff]
    rw [h1, h2]
    ext e; simp only [Set.mem_union, Set.mem_insert_iff]; tauto
  let DA' : Finset G.Subgraph := (DA.erase pA.toSubgraph).image (Subgraph.map fA)
  let DB' : Finset G.Subgraph := (DB.erase pB.toSubgraph).image (Subgraph.map fB)
  have hA_edge_in : ∀ K ∈ DA, ∀ e ∈ (K.map fA).edgeSet, ∀ z ∈ e, z ∈ A := by
    intro K _ e he z hz
    rw [Subgraph.edgeSet_map] at he; rcases he with ⟨e', _, rfl⟩
    rcases Sym2.mem_map.mp hz with ⟨x, _, rfl⟩; exact x.2
  have hB_edge_in : ∀ K ∈ DB, ∀ e ∈ (K.map fB).edgeSet, ∀ z ∈ e, z ∈ B := by
    intro K _ e he z hz
    rw [Subgraph.edgeSet_map] at he; rcases he with ⟨e', _, rfl⟩
    rcases Sym2.mem_map.mp hz with ⟨x, _, rfl⟩; exact x.2
  have hdisj_AB_edge : ∀ K₁ ∈ DA, ∀ K₂ ∈ DB, Disjoint (K₁.map fA).edgeSet (K₂.map fB).edgeSet := by
    intro K₁ hK₁ K₂ hK₂
    rw [Set.disjoint_left]
    intro e he₁ he₂
    induction e using Sym2.ind with | _ a b =>
    exact Set.disjoint_left.mp hdisj (hA_edge_in K₁ hK₁ _ he₁ a (Sym2.mem_mk_left a b))
                                     (hB_edge_in K₂ hK₂ _ he₂ a (Sym2.mem_mk_left a b))
  have huv_not_A : ∀ K ∈ DA, s(u, v) ∉ (K.map fA).edgeSet := fun K hK hm =>
    Set.disjoint_left.mp hdisj (hA_edge_in K hK _ hm v (Sym2.mem_mk_right u v)) hv
  have huv_not_B : ∀ K ∈ DB, s(u, v) ∉ (K.map fB).edgeSet := fun K hK hm =>
    Set.disjoint_left.mp hdisj hu (hB_edge_in K hK _ hm u (Sym2.mem_mk_left u v))
  refine ⟨insert Hmerge (DA' ∪ DB'), ?_, ⟨?_, ?_⟩, ?_⟩
  · intro H hH
    rcases Finset.mem_insert.mp hH with rfl | hU
    · exact ⟨wA.1, wB.1, pA_G.append (Walk.cons huv pB_G), hmerge_path, rfl⟩
    · rcases Finset.mem_union.mp hU with h1 | h2
      · rcases Finset.mem_image.mp h1 with ⟨K, hKer, rfl⟩
        exact IsPathSubgraph.map_induce G A (hPA K (Finset.mem_erase.mp hKer).2)
      · rcases Finset.mem_image.mp h2 with ⟨K, hKer, rfl⟩
        exact IsPathSubgraph.map_induce G B (hPB K (Finset.mem_erase.mp hKer).2)
  · intro H₁ hH₁ H₂ hH₂ hne
    have hdisj_A : ∀ K₁ ∈ DA, ∀ K₂ ∈ DA, K₁ ≠ K₂ → Disjoint (K₁.map fA).edgeSet (K₂.map fA).edgeSet := by
      intro K₁ h1 K₂ h2 hneK
      rw [Subgraph.edgeSet_map, Subgraph.edgeSet_map]
      exact Set.disjoint_image_of_injective (sym2_map_injective (indHom_injective G A)) (hDA.1 h1 h2 hneK)
    have hdisj_B : ∀ K₁ ∈ DB, ∀ K₂ ∈ DB, K₁ ≠ K₂ → Disjoint (K₁.map fB).edgeSet (K₂.map fB).edgeSet := by
      intro K₁ h1 K₂ h2 hneK
      rw [Subgraph.edgeSet_map, Subgraph.edgeSet_map]
      exact Set.disjoint_image_of_injective (sym2_map_injective (indHom_injective G B)) (hDB.1 h1 h2 hneK)
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_union, DA', DB',
      Finset.mem_image, Finset.mem_erase] at hH₁ hH₂
    rcases hH₁ with rfl | (⟨K₁, ⟨h1ne, h1D⟩, rfl⟩ | ⟨K₁, ⟨h1ne, h1D⟩, rfl⟩) <;>
    rcases hH₂ with rfl | (⟨K₂, ⟨h2ne, h2D⟩, rfl⟩ | ⟨K₂, ⟨h2ne, h2D⟩, rfl⟩)
    · exact absurd rfl hne
    · change Disjoint Hmerge.edgeSet (K₂.map fA).edgeSet
      rw [hHmerge_edges, Set.disjoint_insert_left]
      exact ⟨huv_not_A K₂ h2D, Disjoint.union_left
        (hdisj_A pA.toSubgraph hpAD K₂ h2D (Ne.symm h2ne))
        (hdisj_AB_edge K₂ h2D pB.toSubgraph hpBD).symm⟩
    · change Disjoint Hmerge.edgeSet (K₂.map fB).edgeSet
      rw [hHmerge_edges, Set.disjoint_insert_left]
      exact ⟨huv_not_B K₂ h2D, Disjoint.union_left
        (hdisj_AB_edge pA.toSubgraph hpAD K₂ h2D)
        (hdisj_B pB.toSubgraph hpBD K₂ h2D (Ne.symm h2ne))⟩
    · change Disjoint (K₁.map fA).edgeSet Hmerge.edgeSet
      rw [hHmerge_edges, Set.disjoint_insert_right]
      exact ⟨huv_not_A K₁ h1D, Disjoint.union_right
        (hdisj_A K₁ h1D pA.toSubgraph hpAD h1ne)
        (hdisj_AB_edge K₁ h1D pB.toSubgraph hpBD)⟩
    · exact hdisj_A K₁ h1D K₂ h2D (fun h => hne (by subst h; rfl))
    · exact hdisj_AB_edge K₁ h1D K₂ h2D
    · change Disjoint (K₁.map fB).edgeSet Hmerge.edgeSet
      rw [hHmerge_edges, Set.disjoint_insert_right]
      exact ⟨huv_not_B K₁ h1D, Disjoint.union_right
        (hdisj_AB_edge pA.toSubgraph hpAD K₁ h1D).symm
        (hdisj_B K₁ h1D pB.toSubgraph hpBD h1ne)⟩
    · exact (hdisj_AB_edge K₂ h2D K₁ h1D).symm
    · exact hdisj_B K₁ h1D K₂ h2D (fun h => hne (by subst h; rfl))
  · ext e
    induction e using Sym2.ind with | _ x y =>
    simp only [Set.mem_iUnion, Finset.mem_insert, Finset.mem_union, DA', DB',
      Finset.mem_image, Finset.mem_erase, exists_prop, SimpleGraph.mem_edgeSet]
    constructor
    · rintro ⟨H, rfl | (⟨K, ⟨_, hKD⟩, rfl⟩ | ⟨K, ⟨_, hKD⟩, rfl⟩), heH⟩
      · rw [hHmerge_edges, Set.mem_insert_iff, Set.mem_union] at heH
        rcases heH with heq | (hmem | hmem)
        · show s(x, y) ∈ G.edgeSet; rw [heq]; exact huv
        · rw [Subgraph.edgeSet_map] at hmem; rcases hmem with ⟨e', he', heq⟩
          have : e' ∈ (G.induce A).edgeSet := by rw [← hDA.2]; exact Set.mem_biUnion hpAD he'
          show s(x, y) ∈ G.edgeSet; rw [← heq]; induction e' using Sym2.ind with | _ a' b' => exact this
        · rw [Subgraph.edgeSet_map] at hmem; rcases hmem with ⟨e', he', heq⟩
          have : e' ∈ (G.induce B).edgeSet := by rw [← hDB.2]; exact Set.mem_biUnion hpBD he'
          show s(x, y) ∈ G.edgeSet; rw [← heq]; induction e' using Sym2.ind with | _ a' b' => exact this
      · rw [Subgraph.edgeSet_map] at heH; rcases heH with ⟨e', he', heq⟩
        have : e' ∈ (G.induce A).edgeSet := by rw [← hDA.2]; exact Set.mem_biUnion hKD he'
        show s(x, y) ∈ G.edgeSet; rw [← heq]; induction e' using Sym2.ind with | _ a' b' => exact this
      · rw [Subgraph.edgeSet_map] at heH; rcases heH with ⟨e', he', heq⟩
        have : e' ∈ (G.induce B).edgeSet := by rw [← hDB.2]; exact Set.mem_biUnion hKD he'
        show s(x, y) ∈ G.edgeSet; rw [← heq]; induction e' using Sym2.ind with | _ a' b' => exact this
    · intro hxy
      have hx : x ∈ A ∨ x ∈ B := by rw [← Set.mem_union, hcov]; trivial
      have hy : y ∈ A ∨ y ∈ B := by rw [← Set.mem_union, hcov]; trivial
      rcases hx with hxA | hxB <;> rcases hy with hyA | hyB
      · have heA : s(⟨x, hxA⟩, ⟨y, hyA⟩) ∈ ⋃ K ∈ DA, K.edgeSet := by rw [hDA.2]; exact hxy
        simp only [Set.mem_iUnion, exists_prop] at heA
        rcases heA with ⟨K, hKD, heK⟩
        by_cases hKp : K = pA.toSubgraph
        · subst hKp
          refine ⟨Hmerge, Or.inl rfl, ?_⟩
          rw [hHmerge_edges, Set.mem_insert_iff, Set.mem_union]
          exact Or.inr (Or.inl (by rw [Subgraph.edgeSet_map]; exact ⟨_, heK, rfl⟩))
        · exact ⟨K.map fA, Or.inr (Or.inl ⟨K, ⟨hKp, hKD⟩, rfl⟩),
            by rw [Subgraph.edgeSet_map]; exact ⟨_, heK, rfl⟩⟩
      · rcases honly x hxA y hyB hxy with ⟨rfl, rfl⟩
        exact ⟨Hmerge, Or.inl rfl, by rw [hHmerge_edges]; exact Set.mem_insert _ _⟩
      · rcases honly y hyA x hxB hxy.symm with ⟨rfl, rfl⟩
        exact ⟨Hmerge, Or.inl rfl, by rw [hHmerge_edges, Sym2.eq_swap]; exact Set.mem_insert _ _⟩
      · have heB : s(⟨x, hxB⟩, ⟨y, hyB⟩) ∈ ⋃ K ∈ DB, K.edgeSet := by rw [hDB.2]; exact hxy
        simp only [Set.mem_iUnion, exists_prop] at heB
        rcases heB with ⟨K, hKD, heK⟩
        by_cases hKp : K = pB.toSubgraph
        · subst hKp
          refine ⟨Hmerge, Or.inl rfl, ?_⟩
          rw [hHmerge_edges, Set.mem_insert_iff, Set.mem_union]
          exact Or.inr (Or.inr (by rw [Subgraph.edgeSet_map]; exact ⟨_, heK, rfl⟩))
        · exact ⟨K.map fB, Or.inr (Or.inr ⟨K, ⟨hKp, hKD⟩, rfl⟩),
            by rw [Subgraph.edgeSet_map]; exact ⟨_, heK, rfl⟩⟩
  · have h1 : (insert Hmerge (DA' ∪ DB')).card ≤ (DA' ∪ DB').card + 1 := Finset.card_insert_le _ _
    have h2 : (DA' ∪ DB').card ≤ DA'.card + DB'.card := Finset.card_union_le _ _
    have h3 : DA'.card ≤ (DA.erase pA.toSubgraph).card := Finset.card_image_le
    have h4 : DB'.card ≤ (DB.erase pB.toSubgraph).card := Finset.card_image_le
    have h5 : (DA.erase pA.toSubgraph).card = DA.card - 1 := Finset.card_erase_of_mem hpAD
    have h6 : (DB.erase pB.toSubgraph).card = DB.card - 1 := Finset.card_erase_of_mem hpBD
    have hposA : 1 ≤ DA.card := Finset.card_pos.mpr ⟨_, hpAD⟩
    have hposB : 1 ≤ DB.card := Finset.card_pos.mpr ⟨_, hpBD⟩
    omega

/-- Connectivity of each side of a bridge split `V = A ⊔ B` with unique crossing edge `s(u, v)`. -/
lemma bridge_side_connected {V : Type*} {G : SimpleGraph V} (hG : G.Connected)
    {A B : Set V} (hdisj : Disjoint A B) (hcov : A ∪ B = Set.univ)
    {u v : V} (hu : u ∈ A) (_hv : v ∈ B)
    (honly : ∀ x ∈ A, ∀ y ∈ B, G.Adj x y → x = u ∧ y = v) :
    (G.induce A).Connected := by
  classical
  have : Nonempty A := ⟨⟨u, hu⟩⟩
  refine ⟨fun a₁ a₂ => ?_⟩
  obtain ⟨w⟩ := hG a₁.1 a₂.1
  let p := w.toPath
  have hp : p.1.IsPath := p.2
  -- A simple path starting and ending in `A` cannot visit `B` (since leaving `A` must use `u → v`
  -- and returning to `A` would have to revisit `u`, violating `p.IsPath`!).
  have hstay : ∀ z ∈ p.1.support, z ∈ A := by
    by_contra hnot
    push Not at hnot
    rcases hnot with ⟨z, hz_supp, hzA⟩
    have hzB : z ∈ B := by
      have : z ∈ A ∪ B := by rw [hcov]; trivial
      exact this.resolve_left hzA
    -- Split `p.1` at `z`: prefix goes `a₁ → z` (A to B) and suffix goes `z → a₂` (B to A)!
    -- Helper: any walk from `x ∈ A` to `y ∈ B` must contain `u` in its support!
    have hcross : ∀ {x y : V} (q : G.Walk x y), x ∈ A → y ∈ B → u ∈ q.support := by
      intro x y q hx hy
      induction q with
      | nil => exact absurd hy (Set.disjoint_left.mp hdisj hx)
      | @cons a b c hadj q' ih =>
        have hb : b ∈ A ∨ b ∈ B := by rw [← Set.mem_union, hcov]; trivial
        rcases hb with hbA | hbB
        · exact List.mem_cons_of_mem a (ih hbA hy)
        · rcases honly a hx b hbB hadj with ⟨rfl, _⟩
          exact List.mem_cons_self
    have hu_pre : u ∈ (p.1.takeUntil z hz_supp).support := hcross _ a₁.2 hzB
    have hu_suf : u ∈ (p.1.dropUntil z hz_supp).reverse.support := hcross _ a₂.2 hzB
    rw [Walk.support_reverse, List.mem_reverse] at hu_suf
    have hnodup := hp.support_nodup
    rw [← p.1.take_spec hz_supp, Walk.support_append, List.nodup_append] at hnodup
    have hu_ne_z : u ≠ z := fun h => hzA (h ▸ hu)
    have hu_tail : u ∈ (p.1.dropUntil z hz_supp).support.tail := by
      cases hd_eq : (p.1.dropUntil z hz_supp).support with
      | nil => rw [hd_eq] at hu_suf; cases hu_suf
      | cons h t =>
        have hh : h = z := by
          have h1 := Walk.head_support (p.1.dropUntil z hz_supp)
          simp [hd_eq] at h1
          exact h1
        rw [hd_eq, List.mem_cons] at hu_suf
        rcases hu_suf with rfl | ht
        · exact absurd hh hu_ne_z
        · exact ht
    exact hnodup.2.2 u hu_pre u hu_tail rfl
  obtain ⟨_, _, q, hq⟩ := walk_pullback_induce p.1 hstay
  exact ⟨q⟩

/-! ## 4. Exact 50-50 Bridge Theorem (`min_ce_bridge_split`) -/

/-- **Exact 50-50 Bridge Theorem:**
In ANY vertex-minimal counterexample `G`, if a non-pendant bridge `s(u, v)` separates `V` into
two sides `A` (`|A| ≥ 2`) and `B` (`|B| ≥ 2`), then BOTH sides have EVEN order and EQUAL size
`|A| = |B|`! Consequently:
- NO odd-order vertex-minimal counterexample has a non-pendant bridge,
- NO `n ≡ 2 (mod 4)` vertex-minimal counterexample has a non-pendant bridge, and
- Every non-pendant bridge on `n = 4a` splits the graph into two `2a`-vertex halves! -/
theorem min_ce_bridge_split {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hmin : IsVertexMinimalCE G)
    {A B : Set V} [Fintype A] [Fintype B]
    (hdisj : Disjoint A B) (hcov : A ∪ B = Set.univ)
    {u v : V} (hu : u ∈ A) (hv : v ∈ B) (huv : G.Adj u v)
    (honly : ∀ x ∈ A, ∀ y ∈ B, G.Adj x y → x = u ∧ y = v)
    (hA2 : 2 ≤ Fintype.card A) (hB2 : 2 ≤ Fintype.card B) :
    Even (Fintype.card A) ∧ Even (Fintype.card B) ∧ Fintype.card A = Fintype.card B := by
  classical
  have hsum : Fintype.card A + Fintype.card B = Fintype.card V := by
    have heqv : (A ⊕ B) ≃ V :=
      { toFun := Sum.elim Subtype.val Subtype.val
        invFun := fun x => if hx : x ∈ A then Sum.inl ⟨x, hx⟩
                           else Sum.inr ⟨x, (hcov.symm ▸ Set.mem_univ x).resolve_left hx⟩
        left_inv := by
          rintro (⟨x, hx⟩ | ⟨x, hx⟩)
          · simp [hx]
          · have hxA : x ∉ A := fun h => Set.disjoint_left.mp hdisj h hx
            simp [hxA]
        right_inv := by
          intro x; by_cases hx : x ∈ A <;> simp [hx] }
    rw [← Fintype.card_sum, Fintype.card_congr heqv]
  have hA_conn : (G.induce A).Connected := bridge_side_connected hmin.1 hdisj hcov hu hv honly
  have hB_conn : (G.induce B).Connected :=
    bridge_side_connected hmin.1 hdisj.symm (Set.union_comm A B ▸ hcov) hv hu
      (fun y hy x hx hadj => (honly x hx y hy hadj.symm).symm)
  have hA_lt : Fintype.card A < Fintype.card V := by omega
  have hB_lt : Fintype.card B < Fintype.card V := by omega
  -- Helper: any ODD side `S` with `|S| + 1 < |V|` gets `HasEndpointPathDecomp` via leaf attachment!
  have hOddSide : ∀ (S : Set V) [Fintype S] (s₀ : S),
      2 ≤ Fintype.card S → Fintype.card S + 1 < Fintype.card V →
      (G.induce S).Connected → Odd (Fintype.card S) →
      HasEndpointPathDecomp (G.induce S) s₀ ((Fintype.card S + 1) / 2) := by
    intro S _ s₀ hS2 hS1lt hSc hSodd
    have hL : HasGallaiDecomp (attachLeaf (G.induce S) s₀) :=
      hmin.smaller (by rw [Fintype.card_option]; exact hS1lt) (attachLeaf_connected hSc s₀)
    unfold HasGallaiDecomp at hL
    rw [Fintype.card_option] at hL
    rcases leaf_attachment_endpoint (G.induce S) s₀ hSodd hL with hlt | ⟨D, hP, hD, hC, y, p, hp, hne, hpD⟩
    · have hbud : Fintype.card S / 2 = (Fintype.card S + 1) / 2 - 1 := by
        rcases hSodd with ⟨k, hk⟩; omega
      rw [hbud] at hlt
      exact hasEndpointPathDecomp_of_strict_lt hSc hS2 s₀ hlt (by omega)
    · exact ⟨D, hP, hD, hC, y, p, hp, hne, hpD⟩
  -- Check parities of |A| and |B|!
  rcases Nat.even_or_odd (Fintype.card A) with ⟨a, ha⟩ | hAodd <;>
  rcases Nat.even_or_odd (Fintype.card B) with ⟨b, hb⟩ | hBodd
  · -- Both even (`|A| = 2a`, `|B| = 2b`): prove `|A| = |B|`!
    refine ⟨⟨a, ha⟩, ⟨b, hb⟩, ?_⟩
    by_contra hne_ab
    -- WLOG one side is strictly smaller: `2 * |smaller| < |V|`, so bridge-doubling applies!
    rcases lt_or_gt_of_ne hne_ab with hlt | hgt
    · -- |A| < |B| -> 2 * |A| < |V| -> bridgeDouble (G.induce A) u has HasGallaiDecomp!
      have h2A_lt : Fintype.card (A ⊕ A) < Fintype.card V := by rw [Fintype.card_sum]; omega
      have h2A : HasGallaiDecomp (bridgeDouble (G.induce A) ⟨u, hu⟩) :=
        hmin.smaller h2A_lt (bridgeDouble_connected hA_conn ⟨u, hu⟩)
      unfold HasGallaiDecomp at h2A
      have hcard2 : (Fintype.card (A ⊕ A) + 1) / 2 = 2 * a := by rw [Fintype.card_sum]; omega
      rw [hcard2] at h2A
      have hEndA : HasEndpointPathDecomp (G.induce A) ⟨u, hu⟩ a :=
        bridge_doubling_endpoint hA_conn hA2 ⟨u, hu⟩ (by omega) h2A
      have hGB : HasPathDecomp (G.induce B) b := by
        have := hmin.smaller hB_lt hB_conn
        unfold HasGallaiDecomp at this
        have hbb : (Fintype.card B + 1) / 2 = b := by omega
        rwa [hbb] at this
      have hG := combine_bridge_extend hdisj hcov hu hv huv honly hEndA hGB
      exact hmin.2.1 (HasPathDecomp.mono hG (by omega))
    · -- |B| < |A| -> symmetric!
      have h2B_lt : Fintype.card (B ⊕ B) < Fintype.card V := by rw [Fintype.card_sum]; omega
      have h2B : HasGallaiDecomp (bridgeDouble (G.induce B) ⟨v, hv⟩) :=
        hmin.smaller h2B_lt (bridgeDouble_connected hB_conn ⟨v, hv⟩)
      unfold HasGallaiDecomp at h2B
      have hcard2 : (Fintype.card (B ⊕ B) + 1) / 2 = 2 * b := by rw [Fintype.card_sum]; omega
      rw [hcard2] at h2B
      have hEndB : HasEndpointPathDecomp (G.induce B) ⟨v, hv⟩ b :=
        bridge_doubling_endpoint hB_conn hB2 ⟨v, hv⟩ (by omega) h2B
      have hGA : HasPathDecomp (G.induce A) a := by
        have := hmin.smaller hA_lt hA_conn
        unfold HasGallaiDecomp at this
        have haa : (Fintype.card A + 1) / 2 = a := by omega
        rwa [haa] at this
      have hG := combine_bridge_extend hdisj.symm (Set.union_comm A B ▸ hcov) hv hu huv.symm
        (fun y hy x hx hadj => (honly x hx y hy hadj.symm).symm) hEndB hGA
      exact hmin.2.1 (HasPathDecomp.mono hG (by omega))
  · -- |A| even (`2a`), |B| odd (`2b+1`) -> extend B's endpoint path across bridge!
    exfalso
    have hEndB := hOddSide B ⟨v, hv⟩ hB2 (by omega) hB_conn hBodd
    have hGA := hmin.smaller hA_lt hA_conn
    have hG := combine_bridge_extend hdisj.symm (Set.union_comm A B ▸ hcov) hv hu huv.symm
      (fun y hy x hx hadj => (honly x hx y hy hadj.symm).symm) hEndB hGA
    rcases hBodd with ⟨b, hb⟩
    exact hmin.2.1 (HasPathDecomp.mono hG (by omega))
  · -- |A| odd (`2a+1`), |B| even (`2b`) -> extend A's endpoint path across bridge!
    exfalso
    have hEndA := hOddSide A ⟨u, hu⟩ hA2 (by omega) hA_conn hAodd
    have hGB := hmin.smaller hB_lt hB_conn
    have hG := combine_bridge_extend hdisj hcov hu hv huv honly hEndA hGB
    rcases hAodd with ⟨a, ha⟩
    exact hmin.2.1 (HasPathDecomp.mono hG (by omega))
  · -- Both |A|, |B| odd -> MERGE both endpoint paths across the bridge (saving 1 path)!
    exfalso
    have hEndA := hOddSide A ⟨u, hu⟩ hA2 (by omega) hA_conn hAodd
    have hEndB := hOddSide B ⟨v, hv⟩ hB2 (by omega) hB_conn hBodd
    have hG := combine_bridge_merge hdisj hcov hu hv huv honly hEndA hEndB
    rcases hAodd with ⟨a, ha⟩
    rcases hBodd with ⟨b, hb⟩
    exact hmin.2.1 (HasPathDecomp.mono hG (by omega))

/-- Corollary: NO non-pendant bridge exists in any vertex-minimal counterexample of odd order
or order `n ≡ 2 (mod 4)`. -/
theorem min_ce_no_bridge_odd_or_mod4 {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hmin : IsVertexMinimalCE G)
    (hmod : Fintype.card V % 4 ≠ 0)
    {A B : Set V} [Fintype A] [Fintype B]
    (hdisj : Disjoint A B) (hcov : A ∪ B = Set.univ)
    {u v : V} (hu : u ∈ A) (hv : v ∈ B) (huv : G.Adj u v)
    (honly : ∀ x ∈ A, ∀ y ∈ B, G.Adj x y → x = u ∧ y = v)
    (hA2 : 2 ≤ Fintype.card A) (hB2 : 2 ≤ Fintype.card B) : False := by
  classical
  obtain ⟨⟨a, ha⟩, _, heq⟩ := min_ce_bridge_split hmin hdisj hcov hu hv huv honly hA2 hB2
  have hsum : Fintype.card A + Fintype.card B = Fintype.card V := by
    have heqv : (A ⊕ B) ≃ V :=
      { toFun := Sum.elim Subtype.val Subtype.val
        invFun := fun x => if hx : x ∈ A then Sum.inl ⟨x, hx⟩
                           else Sum.inr ⟨x, (hcov.symm ▸ Set.mem_univ x).resolve_left hx⟩
        left_inv := by
          rintro (⟨x, hx⟩ | ⟨x, hx⟩)
          · simp [hx]
          · have hxA : x ∉ A := fun h => Set.disjoint_left.mp hdisj h hx
            simp [hxA]
        right_inv := by intro x; by_cases hx : x ∈ A <;> simp [hx] }
    rw [← Fintype.card_sum, Fintype.card_congr heqv]
  omega

/-! ## 5. Leaf Even-Neighbor Elimination (`min_ce_no_leaf_even_nbr`) -/

/-- Deleting a degree-1 vertex preserves connectivity. -/
lemma connected_induce_compl_leaf {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected)
    {v u : V} (hdeg : G.degree v = 1) (hvu : G.Adj v u) :
    (G.induce {x : V | x ≠ v}).Connected := by
  classical
  have hunique : ∀ w : V, G.Adj v w → w = u := by
    intro w hvw
    have hu_mem : u ∈ G.neighborFinset v := (mem_neighborFinset G v u).mpr hvu
    have hw_mem : w ∈ G.neighborFinset v := (mem_neighborFinset G v w).mpr hvw
    have hcard : (G.neighborFinset v).card = 1 := by rwa [G.card_neighborFinset_eq_degree]
    rcases Finset.card_eq_one.mp hcard with ⟨a, ha⟩
    rw [ha, Finset.mem_singleton] at hu_mem hw_mem
    exact hw_mem.trans hu_mem.symm
  have : Nonempty {x : V | x ≠ v} := ⟨⟨u, hvu.ne.symm⟩⟩
  refine ⟨fun a b => ?_⟩
  obtain ⟨w⟩ := hG a.1 b.1
  let p := w.toPath
  have hstay : ∀ z ∈ p.1.support, z ≠ v := by
    intro z hz hzv
    rw [hzv] at hz
    rw [Walk.mem_support_iff_exists_getVert] at hz
    rcases hz with ⟨i, hi_eq, hi_le⟩
    have hi0 : i ≠ 0 := by intro h0; subst h0; simp at hi_eq; exact a.2 hi_eq
    have hil : i ≠ p.1.length := by intro hl; subst hl; simp at hi_eq; exact b.2 hi_eq
    have h2 : (p.1.toSubgraph.neighborSet (p.1.getVert i)).ncard = 2 :=
      p.2.ncard_neighborSet_toSubgraph_internal_eq_two hi0 (lt_of_le_of_ne hi_le hil)
    rw [hi_eq] at h2
    have hsub : p.1.toSubgraph.neighborSet v ⊆ {u} := fun w hw =>
      Set.mem_singleton_iff.mpr (hunique w (p.1.toSubgraph.adj_sub hw))
    have hle1 : (p.1.toSubgraph.neighborSet v).ncard ≤ 1 :=
      le_trans (Set.ncard_le_ncard hsub (Set.toFinite _)) (by rw [Set.ncard_singleton])
    omega
  obtain ⟨_, _, q, _⟩ := walk_pullback_induce p.1 hstay
  exact ⟨q⟩

/-- **Leaf Even-Neighbor Elimination:**
In ANY vertex-minimal counterexample `G`, no degree-1 vertex `v` is adjacent to an even-degree
vertex `u` (equivalently: every neighbor of a leaf has ODD degree!). -/
theorem min_ce_no_leaf_even_nbr {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hmin : IsVertexMinimalCE G)
    {v u : V} (hdeg : G.degree v = 1) (hvu : G.Adj v u) :
    Odd (G.degree u) := by
  classical
  by_contra hnot_odd
  have heven : Even (G.degree u) := Nat.not_odd_iff_even.mp hnot_odd
  let S : Set V := {x : V | x ≠ v}
  have hS_conn : (G.induce S).Connected := connected_induce_compl_leaf hmin.1 hdeg hvu
  have hS_card : Fintype.card S = Fintype.card V - 1 := by
    have h1 : Fintype.card S + 1 = Fintype.card V := by
      have heqv : Option S ≃ V :=
        { toFun := Option.elim' v Subtype.val
          invFun := fun x => if hx : x = v then none else some ⟨x, hx⟩
          left_inv := by
            rintro (_ | ⟨x, hx⟩)
            · simp
            · have hxv : x ≠ v := hx; simp [hxv]
          right_inv := by intro x; by_cases hx : x = v <;> simp [hx] }
      rw [← Fintype.card_option, Fintype.card_congr heqv]
    omega
  have h2 : 2 ≤ Fintype.card V := hmin.two_le_card
  have hG' : HasGallaiDecomp (G.induce S) := hmin.smaller (by omega) hS_conn
  rcases hG' with ⟨D', hP', hD', hC'⟩
  -- In `G.induce S`, `⟨u, huv⟩` has degree `G.degree u - 1`, which is ODD!
  have huS : u ∈ S := hvu.ne.symm
  have hdeg_u' : (G.induce S).degree ⟨u, huS⟩ + 1 = G.degree u := by
    rw [← (G.induce S).card_neighborFinset_eq_degree, ← G.card_neighborFinset_eq_degree]
    have hv_mem : v ∈ G.neighborFinset u := (mem_neighborFinset G u v).mpr hvu.symm
    have hbij : ((G.induce S).neighborFinset ⟨u, huS⟩).card = ((G.neighborFinset u).erase v).card := by
      refine Finset.card_bij (fun x _ => x.1) ?_ ?_ ?_
      · intro x hx
        rw [mem_neighborFinset] at hx
        exact Finset.mem_erase.mpr ⟨x.2, (mem_neighborFinset G u x.1).mpr hx⟩
      · intro x₁ _ x₂ _ h; exact Subtype.ext h
      · intro w hw
        rcases Finset.mem_erase.mp hw with ⟨hwv, hwu⟩
        exact ⟨⟨w, hwv⟩, (mem_neighborFinset (G.induce S) ⟨u, huS⟩ ⟨w, hwv⟩).mpr
          ((mem_neighborFinset G u w).mp hwu), rfl⟩
    rw [hbij, Finset.card_erase_of_mem hv_mem]
    have hpos : 1 ≤ (G.neighborFinset u).card := Finset.card_pos.mpr ⟨v, hv_mem⟩
    omega
  have hodd_u' : Odd ((G.induce S).degree ⟨u, huS⟩) := by
    rcases heven with ⟨m, hm⟩
    exact ⟨m - 1, by omega⟩
  -- By `C6Api.exists_path_endpoint_of_odd_degree`, some path in `D'` ends at `⟨u, huS⟩`!
  obtain ⟨H₀, hH₀D, w, p, hp, huw, rfl⟩ := exists_path_endpoint_of_odd_degree
    (fun K hK => Or.inl (hP' K hK)) hD' hodd_u'
  have hEnd' : HasEndpointPathDecomp (G.induce S) ⟨u, huS⟩ ((Fintype.card S + 1) / 2) :=
    ⟨D', hP', hD', hC', w, p, hp, huw, hH₀D⟩
  -- Now apply `combine_bridge_extend` with `A = S`, `B = {v}` (0-edge graph, `HasPathDecomp 0`)!
  have hdisj : Disjoint S {v} := Set.disjoint_singleton_right.mpr (by simp [S])
  have hcov : S ∪ {v} = Set.univ := by ext x; simp [S]; tauto
  have hunique : ∀ w : V, G.Adj v w → w = u := by
    intro w hvw
    have hu_mem : u ∈ G.neighborFinset v := (mem_neighborFinset G v u).mpr hvu
    have hw_mem : w ∈ G.neighborFinset v := (mem_neighborFinset G v w).mpr hvw
    have hcard : (G.neighborFinset v).card = 1 := by rwa [G.card_neighborFinset_eq_degree]
    rcases Finset.card_eq_one.mp hcard with ⟨a, ha⟩
    rw [ha, Finset.mem_singleton] at hu_mem hw_mem
    exact hw_mem.trans hu_mem.symm
  have honly : ∀ x ∈ S, ∀ y ∈ ({v} : Set V), G.Adj x y → x = u ∧ y = v := by
    intro x _ y hy hxy
    have hy_eq : y = v := Set.mem_singleton_iff.mp hy
    subst hy_eq
    exact ⟨hunique x hxy.symm, rfl⟩
  have hB0 : HasPathDecomp (G.induce ({v} : Set V)) 0 := by
    refine ⟨∅, by simp, ⟨by simp, ?_⟩, by simp⟩
    ext e
    induction e using Sym2.ind with | _ a b =>
    simp only [Finset.notMem_empty, Set.iUnion_of_empty, Set.iUnion_empty,
      Set.mem_empty_iff_false, SimpleGraph.mem_edgeSet, false_iff]
    intro hadj
    exact hadj.ne (Subtype.ext ((Set.mem_singleton_iff.mp a.2).trans (Set.mem_singleton_iff.mp b.2).symm))
  have hG := combine_bridge_extend hdisj hcov huS (Set.mem_singleton v) hvu.symm honly hEnd' hB0
  exact hmin.2.1 (HasPathDecomp.mono hG (by omega))

/-! ## 6. Odd-Order 2-Connectivity Corollary & `δ(G) ≥ 3` (`min_ce_odd_min_deg_ge_3`) -/

/-- Adding a single simple path `p` covering all edges of `G` outside `G.induce S` increases
the decomposition size by at most 1. -/
lemma add_path_to_induce_decomp {V : Type*} {G : SimpleGraph V} {S : Set V}
    {k : ℕ} (hS : HasPathDecomp (G.induce S) k)
    {a b : V} (p : G.Walk a b) (hp : p.IsPath)
    (hdisj : Disjoint p.toSubgraph.edgeSet (Sym2.map Subtype.val '' (G.induce S).edgeSet))
    (hunion : p.toSubgraph.edgeSet ∪ (Sym2.map Subtype.val '' (G.induce S).edgeSet) = G.edgeSet) :
    HasPathDecomp G (k + 1) := by
  classical
  rcases hS with ⟨DS, hPS, hDS, hCS⟩
  let fS := indHom G S
  let D' : Finset G.Subgraph := insert p.toSubgraph (DS.image (Subgraph.map fS))
  have himg_sub : ∀ K ∈ DS, (K.map fS).edgeSet ⊆ Sym2.map Subtype.val '' (G.induce S).edgeSet := by
    intro K hKD e he
    rw [Subgraph.edgeSet_map] at he
    rcases he with ⟨e', he', rfl⟩
    exact ⟨e', by rw [← hDS.2]; exact Set.mem_biUnion hKD he', rfl⟩
  refine ⟨D', ?_, ⟨?_, ?_⟩, ?_⟩
  · intro H hH
    rcases Finset.mem_insert.mp hH with rfl | himg
    · exact ⟨a, b, p, hp, rfl⟩
    · rcases Finset.mem_image.mp himg with ⟨K, hKD, rfl⟩
      exact IsPathSubgraph.map_induce G S (hPS K hKD)
  · intro H₁ hH₁ H₂ hH₂ hne
    simp only [D', Finset.mem_coe, Finset.mem_insert, Finset.mem_image] at hH₁ hH₂
    rcases hH₁ with rfl | ⟨K₁, h1D, rfl⟩ <;> rcases hH₂ with rfl | ⟨K₂, h2D, rfl⟩
    · exact absurd rfl hne
    · exact hdisj.mono_right (himg_sub K₂ h2D)
    · exact (hdisj.mono_right (himg_sub K₁ h1D)).symm
    · have hKne : K₁ ≠ K₂ := fun h => hne (by subst h; rfl)
      change Disjoint (K₁.map fS).edgeSet (K₂.map fS).edgeSet
      rw [Subgraph.edgeSet_map, Subgraph.edgeSet_map]
      exact Set.disjoint_image_of_injective (sym2_map_injective (indHom_injective G S)) (hDS.1 h1D h2D hKne)
  · rw [← hunion]
    ext e
    simp only [D', Set.mem_iUnion, Finset.mem_insert, Finset.mem_image, exists_prop, Set.mem_union]
    constructor
    · rintro ⟨H, rfl | ⟨K, hKD, rfl⟩, heH⟩
      · exact Or.inl heH
      · exact Or.inr (himg_sub K hKD heH)
    · rintro (hep | heS)
      · exact ⟨p.toSubgraph, Or.inl rfl, hep⟩
      · rcases heS with ⟨e', he', rfl⟩
        rw [← hDS.2] at he'
        simp only [Set.mem_iUnion, exists_prop] at he'
        rcases he' with ⟨K, hKD, he'K⟩
        exact ⟨K.map fS, Or.inr ⟨K, hKD, rfl⟩, by rw [Subgraph.edgeSet_map]; exact ⟨e', he'K, rfl⟩⟩
  · have h1 : D'.card ≤ (DS.image (Subgraph.map fS)).card + 1 := Finset.card_insert_le _ _
    have h2 : (DS.image (Subgraph.map fS)).card ≤ DS.card := Finset.card_image_le
    omega

/-- Replacing one path `H₀ ∈ DS` of a decomposition of `G.induce S` with two edge-disjoint
paths `p₁, p₂` in `G` that cover `(H₀.map (indHom G S)).edgeSet` plus all edges outside `G.induce S`
produces a path decomposition of `G` of size `≤ DS.card + 1`. -/
lemma replace_path_by_two_in_induce {V : Type*} {G : SimpleGraph V} {S : Set V}
    {DS : Finset (G.induce S).Subgraph}
    (hPS : ∀ K ∈ DS, Erdos583.IsPathSubgraph K)
    (hDS : IsDecomposition (G.induce S) DS)
    {H₀ : (G.induce S).Subgraph} (hH₀ : H₀ ∈ DS)
    {a₁ b₁ a₂ b₂ : V} (p₁ : G.Walk a₁ b₁) (p₂ : G.Walk a₂ b₂)
    (hp₁ : p₁.IsPath) (hp₂ : p₂.IsPath)
    (hdisj₁₂ : Disjoint p₁.toSubgraph.edgeSet p₂.toSubgraph.edgeSet)
    (hcover : p₁.toSubgraph.edgeSet ∪ p₂.toSubgraph.edgeSet =
      (H₀.map (indHom G S)).edgeSet ∪ (G.edgeSet \ (Sym2.map Subtype.val '' (G.induce S).edgeSet))) :
    HasPathDecomp G (DS.card + 1) := by
  classical
  let fS := indHom G S
  let rest := (DS.erase H₀).image (Subgraph.map fS)
  let D' : Finset G.Subgraph := insert p₁.toSubgraph (insert p₂.toSubgraph rest)
  have hrest_disj_union : ∀ K ∈ DS.erase H₀,
      Disjoint (K.map fS).edgeSet
        ((H₀.map fS).edgeSet ∪ (G.edgeSet \ (Sym2.map Subtype.val '' (G.induce S).edgeSet))) := by
    intro K hKer
    rcases Finset.mem_erase.mp hKer with ⟨hKne, hKD⟩
    apply Disjoint.union_right
    · rw [Subgraph.edgeSet_map, Subgraph.edgeSet_map]
      exact Set.disjoint_image_of_injective (sym2_map_injective (indHom_injective G S)) (hDS.1 hKD hH₀ hKne)
    · rw [Set.disjoint_left]
      intro e heK hediff
      apply hediff.2
      rw [Subgraph.edgeSet_map] at heK
      rcases heK with ⟨e', he', rfl⟩
      exact ⟨e', by rw [← hDS.2]; exact Set.mem_biUnion hKD he', rfl⟩
  have hp₁_sub : p₁.toSubgraph.edgeSet ⊆
      (H₀.map fS).edgeSet ∪ (G.edgeSet \ (Sym2.map Subtype.val '' (G.induce S).edgeSet)) := by
    rw [← hcover]; exact Set.subset_union_left
  have hp₂_sub : p₂.toSubgraph.edgeSet ⊆
      (H₀.map fS).edgeSet ∪ (G.edgeSet \ (Sym2.map Subtype.val '' (G.induce S).edgeSet)) := by
    rw [← hcover]; exact Set.subset_union_right
  refine ⟨D', ?_, ⟨?_, ?_⟩, ?_⟩
  · intro H hH
    simp only [D', rest, Finset.mem_insert, Finset.mem_image, Finset.mem_erase] at hH
    rcases hH with rfl | rfl | ⟨K, ⟨_, hKD⟩, rfl⟩
    · exact ⟨a₁, b₁, p₁, hp₁, rfl⟩
    · exact ⟨a₂, b₂, p₂, hp₂, rfl⟩
    · exact IsPathSubgraph.map_induce G S (hPS K hKD)
  · intro H₁ hH₁ H₂ hH₂ hne
    simp only [D', rest, Finset.mem_coe, Finset.mem_insert, Finset.mem_image, Finset.mem_erase] at hH₁ hH₂
    rcases hH₁ with rfl | rfl | ⟨K₁, ⟨h1ne, h1D⟩, rfl⟩ <;>
    rcases hH₂ with rfl | rfl | ⟨K₂, ⟨h2ne, h2D⟩, rfl⟩
    · exact absurd rfl hne
    · exact hdisj₁₂
    · exact ((hrest_disj_union K₂ (Finset.mem_erase.mpr ⟨h2ne, h2D⟩)).mono_right hp₁_sub).symm
    · exact hdisj₁₂.symm
    · exact absurd rfl hne
    · exact ((hrest_disj_union K₂ (Finset.mem_erase.mpr ⟨h2ne, h2D⟩)).mono_right hp₂_sub).symm
    · exact (hrest_disj_union K₁ (Finset.mem_erase.mpr ⟨h1ne, h1D⟩)).mono_right hp₁_sub
    · exact (hrest_disj_union K₁ (Finset.mem_erase.mpr ⟨h1ne, h1D⟩)).mono_right hp₂_sub
    · have hKne : K₁ ≠ K₂ := fun h => hne (by subst h; rfl)
      change Disjoint (K₁.map fS).edgeSet (K₂.map fS).edgeSet
      rw [Subgraph.edgeSet_map, Subgraph.edgeSet_map]
      exact Set.disjoint_image_of_injective (sym2_map_injective (indHom_injective G S)) (hDS.1 h1D h2D hKne)
  · ext e
    simp only [D', rest, Set.mem_iUnion, Finset.mem_insert, Finset.mem_image, Finset.mem_erase, exists_prop]
    constructor
    · rintro ⟨H, rfl | rfl | ⟨K, ⟨_, hKD⟩, rfl⟩, heH⟩
      · rcases hp₁_sub heH with hH₀e | hediff
        · rw [Subgraph.edgeSet_map] at hH₀e; rcases hH₀e with ⟨e', he', rfl⟩
          have : e' ∈ (G.induce S).edgeSet := by rw [← hDS.2]; exact Set.mem_biUnion hH₀ he'
          induction e' using Sym2.ind with | _ x y => exact this
        · exact hediff.1
      · rcases hp₂_sub heH with hH₀e | hediff
        · rw [Subgraph.edgeSet_map] at hH₀e; rcases hH₀e with ⟨e', he', rfl⟩
          have : e' ∈ (G.induce S).edgeSet := by rw [← hDS.2]; exact Set.mem_biUnion hH₀ he'
          induction e' using Sym2.ind with | _ x y => exact this
        · exact hediff.1
      · rw [Subgraph.edgeSet_map] at heH; rcases heH with ⟨e', he', rfl⟩
        have : e' ∈ (G.induce S).edgeSet := by rw [← hDS.2]; exact Set.mem_biUnion hKD he'
        induction e' using Sym2.ind with | _ x y => exact this
    · intro heG
      by_cases heS : e ∈ Sym2.map Subtype.val '' (G.induce S).edgeSet
      · rcases heS with ⟨e', he', rfl⟩
        rw [← hDS.2] at he'
        simp only [Set.mem_iUnion, exists_prop] at he'
        rcases he' with ⟨K, hKD, he'K⟩
        by_cases hKH : K = H₀
        · subst hKH
          have hm : Sym2.map Subtype.val e' ∈ p₁.toSubgraph.edgeSet ∪ p₂.toSubgraph.edgeSet := by
            rw [hcover]; exact Or.inl (by rw [Subgraph.edgeSet_map]; exact ⟨e', he'K, rfl⟩)
          rcases hm with h1 | h2
          · exact ⟨p₁.toSubgraph, Or.inl rfl, h1⟩
          · exact ⟨p₂.toSubgraph, Or.inr (Or.inl rfl), h2⟩
        · exact ⟨K.map fS, Or.inr (Or.inr ⟨K, ⟨hKH, hKD⟩, rfl⟩),
            by rw [Subgraph.edgeSet_map]; exact ⟨e', he'K, rfl⟩⟩
      · have hm : e ∈ p₁.toSubgraph.edgeSet ∪ p₂.toSubgraph.edgeSet := by
          rw [hcover]; exact Or.inr ⟨heG, heS⟩
        rcases hm with h1 | h2
        · exact ⟨p₁.toSubgraph, Or.inl rfl, h1⟩
        · exact ⟨p₂.toSubgraph, Or.inr (Or.inl rfl), h2⟩
  · have h1 : D'.card ≤ (insert p₂.toSubgraph rest).card + 1 := Finset.card_insert_le _ _
    have h2 : (insert p₂.toSubgraph rest).card ≤ rest.card + 1 := Finset.card_insert_le _ _
    have h3 : rest.card ≤ (DS.erase H₀).card := Finset.card_image_le
    have h4 : (DS.erase H₀).card = DS.card - 1 := Finset.card_erase_of_mem hH₀
    have hpos : 1 ≤ DS.card := Finset.card_pos.mpr ⟨H₀, hH₀⟩
    omega

/-- In any odd-order vertex-minimal counterexample `G`, deleting ANY single vertex `v` leaves a
connected graph (immediate consequence of `C6MinCE.odd_order_cut_vertex_reduces`). -/
theorem min_ce_odd_induce_compl_connected {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hmin : IsVertexMinimalCE G)
    (hodd : Odd (Fintype.card V)) (v : V) :
    (G.induce {w : V | w ≠ v}).Connected := by
  classical
  have hcard2 : 2 ≤ Fintype.card V := hmin.two_le_card
  by_contra hnot_conn
  let U : Set V := {w : V | w ≠ v}
  have hex_x0 : ∃ x₀ : V, x₀ ≠ v := by
    by_contra hall; push Not at hall
    have : Fintype.card V ≤ 1 := Fintype.card_le_one_iff_subsingleton.mpr ⟨fun a b => by rw [hall a, hall b]⟩
    omega
  rcases hex_x0 with ⟨x₀, hx₀⟩
  let A : Set V := {w : V | ∃ hw : w ≠ v, (G.induce U).Reachable ⟨x₀, hx₀⟩ ⟨w, hw⟩}
  let B : Set V := {w : V | w ≠ v ∧ w ∉ A}
  have hB_ne : B.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    apply hnot_conn
    have : Nonempty U := ⟨⟨x₀, hx₀⟩⟩
    refine ⟨fun a b => ?_⟩
    have haA : a.1 ∈ A := by
      by_contra hna
      have : a.1 ∈ B := ⟨a.2, hna⟩
      rw [hemp] at this; exact this
    have hbA : b.1 ∈ A := by
      by_contra hnb
      have : b.1 ∈ B := ⟨b.2, hnb⟩
      rw [hemp] at this; exact this
    rcases haA with ⟨_, hxa⟩
    rcases hbA with ⟨_, hxb⟩
    exact hxa.symm.trans hxb
  rcases hB_ne with ⟨y₀, hy₀_ne, hy₀_nA⟩
  let S₁ : Set V := A ∪ {v}
  let S₂ : Set V := B ∪ {v}
  have hv_nA : v ∉ A := by rintro ⟨h, _⟩; exact h rfl
  have hv_nB : v ∉ B := by rintro ⟨h, _⟩; exact h rfl
  have hAB_disj : Disjoint A B := Set.disjoint_left.mpr (fun _ hA hB => hB.2 hA)
  have hunion : S₁ ∪ S₂ = Set.univ := by
    ext w
    simp only [S₁, S₂, Set.mem_union, Set.mem_singleton_iff, Set.mem_univ, iff_true]
    by_cases hwv : w = v
    · exact Or.inl (Or.inr hwv)
    · by_cases hwA : w ∈ A
      · exact Or.inl (Or.inl hwA)
      · exact Or.inr (Or.inl ⟨hwv, hwA⟩)
  have hinter : S₁ ∩ S₂ = {v} := by
    ext w
    simp only [S₁, S₂, Set.mem_inter_iff, Set.mem_union, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hwA | hw1, hwB | hw2⟩
      · exact absurd hwA hwB.2
      · exact hw2
      · exact hw1
      · exact hw1
    · rintro rfl; exact ⟨Or.inr rfl, Or.inr rfl⟩
  have hno_cross : ∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b := by
    intro a haA b hbB hab
    apply hbB.2
    rcases haA with ⟨ha_ne, hreach⟩
    exact ⟨hbB.1, hreach.trans (Adj.reachable hab)⟩
  have hsplit : ∀ a b : V, G.Adj a b → (a ∈ S₁ ∧ b ∈ S₁) ∨ (a ∈ S₂ ∧ b ∈ S₂) := by
    intro a b hab
    by_cases hav : a = v
    · subst hav
      by_cases hbA : b ∈ A
      · exact Or.inl ⟨Or.inr rfl, Or.inl hbA⟩
      · exact Or.inr ⟨Or.inr rfl, Or.inl ⟨hab.ne.symm, hbA⟩⟩
    · by_cases hbv : b = v
      · subst hbv
        by_cases haA : a ∈ A
        · exact Or.inl ⟨Or.inl haA, Or.inr rfl⟩
        · exact Or.inr ⟨Or.inl ⟨hav, haA⟩, Or.inr rfl⟩
      · by_cases haA : a ∈ A
        · have hbA : b ∈ A := by
            by_contra hbB
            exact hno_cross a haA b ⟨hbv, hbB⟩ hab
          exact Or.inl ⟨Or.inl haA, Or.inl hbA⟩
        · have hbB : b ∈ B := by
            refine ⟨hbv, fun hbA => hno_cross b hbA a ⟨hav, haA⟩ hab.symm⟩
          exact Or.inr ⟨Or.inl ⟨hav, haA⟩, Or.inl hbB⟩
  -- Helper: any vertex in `C ∪ {v}` reaches `v` inside `G.induce (C ∪ {v})`!
  have hreach_v : ∀ (C D_other : Set V), (∀ a ∈ C, ∀ b ∈ D_other, ¬ G.Adj a b) →
      (∀ w, w = v ∨ w ∈ C ∨ w ∈ D_other) →
      (G.induce (C ∪ {v})).Connected := by
    intro C D_other hnc hpart
    have : Nonempty (C ∪ {v} : Set V) := ⟨⟨v, Or.inr rfl⟩⟩
    refine ⟨fun x y => ?_⟩
    have to_v : ∀ {a b : V} (q : G.Walk a b), b = v → ∀ (ha : a ∈ C ∪ {v}),
        (G.induce (C ∪ {v})).Reachable ⟨a, ha⟩ ⟨v, Or.inr rfl⟩ := by
      intro a b q
      induction q with
      | nil =>
        rintro rfl ha
        exact Reachable.refl _
      | @cons a b c hadj q' ih =>
        intro hc ha
        rcases ha with haC | hav
        · have hb : b ∈ C ∪ {v} := by
            rcases hpart b with hbv | hbC | hbD
            · exact Or.inr hbv
            · exact Or.inl hbC
            · exact absurd hadj (hnc a haC b hbD)
          exact (Adj.reachable (show (G.induce (C ∪ {v})).Adj ⟨a, Or.inl haC⟩ ⟨b, hb⟩ from hadj)).trans (ih hc hb)
        · have hav' : a = v := hav
          subst hav'
          exact Reachable.refl _
    have hx : (G.induce (C ∪ {v})).Reachable x ⟨v, Or.inr rfl⟩ := by
      obtain ⟨w⟩ := hmin.1 x.1 v
      exact to_v w rfl x.2
    have hy : (G.induce (C ∪ {v})).Reachable y ⟨v, Or.inr rfl⟩ := by
      obtain ⟨w⟩ := hmin.1 y.1 v
      exact to_v w rfl y.2
    exact hx.trans hy.symm
  have hpart : ∀ w, w = v ∨ w ∈ A ∨ w ∈ B := by
    intro w
    by_cases hwv : w = v
    · exact Or.inl hwv
    · by_cases hwA : w ∈ A
      · exact Or.inr (Or.inl hwA)
      · exact Or.inr (Or.inr ⟨hwv, hwA⟩)
  have hconn₁ : (G.induce S₁).Connected := hreach_v A B hno_cross hpart
  have hconn₂ : (G.induce S₂).Connected :=
    hreach_v B A (fun b hb a ha hba => hno_cross a ha b hb hba.symm)
      (fun w => by rcases hpart w with h | h | h; exact Or.inl h; exact Or.inr (Or.inr h); exact Or.inr (Or.inl h))
  have hx₀A : x₀ ∈ A := ⟨hx₀, Reachable.refl _⟩
  have hge₁ : 2 ≤ S₁.ncard := by
    have hsub : ({x₀, v} : Set V) ⊆ S₁ := by
      intro w hw; rcases hw with rfl | rfl
      · exact Or.inl hx₀A
      · exact Or.inr rfl
    calc 2 = ({x₀, v} : Set V).ncard := (Set.ncard_pair hx₀).symm
      _ ≤ S₁.ncard := Set.ncard_le_ncard hsub (Set.toFinite _)
  have hge₂ : 2 ≤ S₂.ncard := by
    have hsub : ({y₀, v} : Set V) ⊆ S₂ := by
      intro w hw; rcases hw with rfl | rfl
      · exact Or.inl ⟨hy₀_ne, hy₀_nA⟩
      · exact Or.inr rfl
    calc 2 = ({y₀, v} : Set V).ncard := (Set.ncard_pair hy₀_ne).symm
      _ ≤ S₂.ncard := Set.ncard_le_ncard hsub (Set.toFinite _)
  have hG := odd_order_cut_vertex_reduces G S₁ S₂ v hodd hunion hinter hsplit hconn₁ hconn₂ hge₁ hge₂
    (fun m hm H hH => by simpa [HasGallaiDecomp] using hmin.2.2 m H hm hH)
  exact hmin.2.1 hG

lemma degree_eq_two_iff_exists_pair {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {v : V} (hdeg : G.degree v = 2) :
    ∃ x y : V, x ≠ y ∧ G.Adj v x ∧ G.Adj v y ∧ ∀ w : V, G.Adj v w → w = x ∨ w = y := by
  classical
  have hcard : (G.neighborFinset v).card = 2 := by rwa [G.card_neighborFinset_eq_degree]
  rcases Finset.card_eq_two.mp hcard with ⟨x, y, hxy, heq⟩
  refine ⟨x, y, hxy, ?_, ?_, ?_⟩
  · exact (mem_neighborFinset G v x).mp (by rw [heq]; simp)
  · exact (mem_neighborFinset G v y).mp (by rw [heq]; simp)
  · intro w hvw
    have hw : w ∈ G.neighborFinset v := (mem_neighborFinset G v w).mpr hvw
    rw [heq, Finset.mem_insert, Finset.mem_singleton] at hw
    exact hw

/-- **Odd-Order Minimum Degree `δ(G) ≥ 3`:**
Every vertex of an odd-order vertex-minimal counterexample has degree at least 3. -/
theorem min_ce_odd_min_deg_ge_3 {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hmin : IsVertexMinimalCE G)
    (hodd : Odd (Fintype.card V)) (v : V) :
    3 ≤ G.degree v := by
  classical
  have hcard2 : 2 ≤ Fintype.card V := hmin.two_le_card
  let S : Set V := {w : V | w ≠ v}
  have hS_conn : (G.induce S).Connected := min_ce_odd_induce_compl_connected hmin hodd v
  have hS_card : Fintype.card S = Fintype.card V - 1 := by
    have h1 : Fintype.card S + 1 = Fintype.card V := by
      have heqv : Option S ≃ V :=
        { toFun := Option.elim' v Subtype.val
          invFun := fun x => if hx : x = v then none else some ⟨x, hx⟩
          left_inv := by
            rintro (_ | ⟨x, hx⟩)
            · simp
            · have hxv : x ≠ v := hx; simp [hxv]
          right_inv := by intro x; by_cases hx : x = v <;> simp [hx] }
      rw [← Fintype.card_option, Fintype.card_congr heqv]
    omega
  have hS_decomp : HasPathDecomp (G.induce S) ((Fintype.card S + 1) / 2) :=
    hmin.smaller (by omega) hS_conn
  have hbud : (Fintype.card S + 1) / 2 + 1 = (Fintype.card V + 1) / 2 := by
    rcases hodd with ⟨k, hk⟩; omega
  have hS_edges : ∀ e : Sym2 V, e ∈ Sym2.map Subtype.val '' (G.induce S).edgeSet ↔
      e ∈ G.edgeSet ∧ v ∉ e := by
    intro e
    induction e using Sym2.ind with | _ a b =>
    simp only [Set.mem_image, SimpleGraph.mem_edgeSet, Sym2.mem_iff, not_or]
    constructor
    · rintro ⟨e', he', hmap⟩
      induction e' using Sym2.ind with | _ a' b' =>
      simp only [SimpleGraph.mem_edgeSet] at he'
      simp only [Sym2.map_mk, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at hmap
      rcases hmap with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨he', a'.2.symm, b'.2.symm⟩
      · exact ⟨he'.symm, b'.2.symm, a'.2.symm⟩
    · rintro ⟨hab, hva, hvb⟩
      exact ⟨s(⟨a, Ne.symm hva⟩, ⟨b, Ne.symm hvb⟩), hab, rfl⟩
  by_contra hlt
  push Not at hlt
  have hdeg_le : G.degree v = 0 ∨ G.degree v = 1 ∨ G.degree v = 2 := by omega
  rcases hdeg_le with h0 | h1 | h2
  · -- deg v = 0 impossible in connected graph with |V| ≥ 2
    have hex : ∃ w : V, w ≠ v := by
      by_contra hall; push Not at hall
      have : Fintype.card V ≤ 1 := Fintype.card_le_one_iff_subsingleton.mpr ⟨fun a b => by rw [hall a, hall b]⟩
      omega
    rcases hex with ⟨w, hwv⟩
    obtain ⟨walk⟩ := hmin.1 v w
    cases walk with
    | nil => exact hwv rfl
    | cons hadj _ =>
      have : 0 < (G.neighborFinset v).card := Finset.card_pos.mpr ⟨_, (mem_neighborFinset G v _).mpr hadj⟩
      rw [G.card_neighborFinset_eq_degree, h0] at this; omega
  · -- deg v = 1: add single edge s(v, u) to G.induce S!
    have hcard1 : (G.neighborFinset v).card = 1 := by rwa [G.card_neighborFinset_eq_degree]
    rcases Finset.card_eq_one.mp hcard1 with ⟨u, hu_eq⟩
    have hvu : G.Adj v u := (mem_neighborFinset G v u).mp (by rw [hu_eq]; simp)
    have hunique : ∀ w : V, G.Adj v w → w = u := fun w hvw =>
      Finset.mem_singleton.mp (hu_eq ▸ (mem_neighborFinset G v w).mpr hvw)
    let p : G.Walk v u := Walk.cons hvu Walk.nil
    have hp : p.IsPath := Walk.IsPath.cons Walk.IsPath.nil (by simp [hvu.ne])
    have hp_edges : p.toSubgraph.edgeSet = {s(v, u)} := by
      ext e; simp [p]
    have hG := add_path_to_induce_decomp hS_decomp p hp
      (by rw [hp_edges, Set.disjoint_singleton_left, hS_edges]; intro h; exact h.2 (Sym2.mem_mk_left v u))
      (by
        ext e; rw [hp_edges, Set.mem_union, Set.mem_singleton_iff, hS_edges]
        induction e using Sym2.ind with | _ a b =>
        simp only [SimpleGraph.mem_edgeSet, Sym2.mem_iff, not_or]
        constructor
        · rintro (heq | ⟨hab, _⟩)
          · show s(a, b) ∈ G.edgeSet; rw [heq]; exact hvu
          · exact hab
        · intro hab
          by_cases hav : v = a
          · subst hav; left; rw [hunique b hab]
          · by_cases hbv : v = b
            · subst hbv; left; rw [hunique a hab.symm, Sym2.eq_swap]
            · exact Or.inr ⟨hab, hav, hbv⟩)
    exact hmin.2.1 (HasPathDecomp.mono hG (by omega))
  · -- deg v = 2 (neighbors x ≠ y): add 2-edge path x - v - y to G.induce S!
    obtain ⟨x, y, hxy, hvx, hvy, honly⟩ := degree_eq_two_iff_exists_pair h2
    let p : G.Walk x y := Walk.cons hvx.symm (Walk.cons hvy Walk.nil)
    have hp : p.IsPath := by
      refine (Walk.cons_isPath_iff hvx.symm _).mpr ⟨(Walk.cons_isPath_iff hvy Walk.nil).mpr ⟨Walk.IsPath.nil, by simp [hvy.ne]⟩, ?_⟩
      simp [hvx.ne.symm, hxy]
    have hp_edges : p.toSubgraph.edgeSet = {s(x, v), s(v, y)} := by
      ext e; simp [p]; tauto
    have hG := add_path_to_induce_decomp hS_decomp p hp
      (by
        rw [hp_edges, Set.disjoint_left]
        intro e he heS
        rw [hS_edges] at heS
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at he
        rcases he with rfl | rfl
        · exact heS.2 (Sym2.mem_mk_right x v)
        · exact heS.2 (Sym2.mem_mk_left v y))
      (by
        ext e; rw [hp_edges, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, hS_edges]
        induction e using Sym2.ind with | _ a b =>
        simp only [SimpleGraph.mem_edgeSet, Sym2.mem_iff, not_or]
        constructor
        · rintro ((heq | heq) | ⟨hab, _⟩)
          · show s(a, b) ∈ G.edgeSet; rw [heq]; exact hvx.symm
          · show s(a, b) ∈ G.edgeSet; rw [heq]; exact hvy
          · exact hab
        · intro hab
          by_cases hav : v = a
          · subst hav
            rcases honly b hab with rfl | rfl
            · exact Or.inl (Or.inl Sym2.eq_swap)
            · exact Or.inl (Or.inr rfl)
          · by_cases hbv : v = b
            · subst hbv
              rcases honly a hab.symm with rfl | rfl
              · exact Or.inl (Or.inl rfl)
              · exact Or.inl (Or.inr Sym2.eq_swap)
            · exact Or.inr ⟨hab, hav, hbv⟩)
    exact hmin.2.1 (HasPathDecomp.mono hG (by omega))

/-! ## 7. Degree-2 Independent Set (`min_ce_no_adj_deg2`) & False Twins (`min_ce_no_deg2_false_twins`) -/

lemma card_induce_compl_pair {V : Type*} [Fintype V] {u v : V} (huv : u ≠ v)
    [Fintype {w : V | w ≠ u ∧ w ≠ v}] :
    Fintype.card {w : V | w ≠ u ∧ w ≠ v} + 2 = Fintype.card V := by
  classical
  let S : Set V := {w : V | w ≠ u ∧ w ≠ v}
  have heqv : (Bool ⊕ S) ≃ V :=
    { toFun := fun z => match z with
        | Sum.inl false => u
        | Sum.inl true => v
        | Sum.inr x => x.1
      invFun := fun w =>
        if hwu : w = u then Sum.inl false
        else if hwv : w = v then Sum.inl true
        else Sum.inr ⟨w, hwu, hwv⟩
      left_inv := by
        rintro ((_ | _) | ⟨w, hwu, hwv⟩)
        · simp
        · simp [huv.symm]
        · simp [hwu, hwv]
      right_inv := by
        intro w
        by_cases hwu : w = u
        · simp [hwu]
        · by_cases hwv : w = v
          · subst hwv; simp [huv.symm]
          · simp [hwu, hwv] }
  have h := Fintype.card_congr heqv
  rw [Fintype.card_sum, Fintype.card_bool, add_comm] at h
  exact h

/-- If `G` is connected, `S = {w | w ≠ u ∧ w ≠ v}`, and every edge between `{u, v}` and `S`
only attaches at `{x, y} ⊆ S`, then every vertex of `S` reaches either `x` or `y` inside `G.induce S`.
Hence if `G.induce S` is disconnected, `S` splits into two disjoint connected components `C₁ ∋ x`
and `C₂ ∋ y` with no edges between them. -/
lemma two_comp_split_of_compl_pair {V : Type*} {G : SimpleGraph V} (hG : G.Connected)
    {u v x y : V} {S : Set V} (hS : S = {w : V | w ≠ u ∧ w ≠ v})
    (hxS : x ∈ S) (hyS : y ∈ S)
    (hattach : ∀ a ∈ S, (G.Adj a u ∨ G.Adj a v) → a = x ∨ a = y)
    (hnot : ¬ (G.induce S).Connected) :
    ∃ (C₁ C₂ : Set V),
      Disjoint C₁ C₂ ∧ C₁ ∪ C₂ = S ∧
      x ∈ C₁ ∧ y ∈ C₂ ∧
      (∀ a ∈ C₁, ∀ b ∈ C₂, ¬ G.Adj a b) ∧
      (G.induce C₁).Connected ∧ (G.induce C₂).Connected := by
  classical
  -- First show every `w ∈ S` reaches `x` or `y` inside `G.induce S`!
  have hreach_xy : ∀ (w : V) (hw : w ∈ S),
      (G.induce S).Reachable ⟨w, hw⟩ ⟨x, hxS⟩ ∨ (G.induce S).Reachable ⟨w, hw⟩ ⟨y, hyS⟩ := by
    have aux : ∀ {a b : V} (q : G.Walk a b), b = x → ∀ (ha : a ∈ S),
        (G.induce S).Reachable ⟨a, ha⟩ ⟨x, hxS⟩ ∨ (G.induce S).Reachable ⟨a, ha⟩ ⟨y, hyS⟩ := by
      intro a b q
      induction q with
      | nil => rintro rfl ha; exact Or.inl (Reachable.refl _)
      | @cons a b c hadj q' ih =>
        intro hc ha
        by_cases hbS : b ∈ S
        · rcases ih hc hbS with hrx | hry
          · exact Or.inl ((Adj.reachable (show (G.induce S).Adj ⟨a, ha⟩ ⟨b, hbS⟩ from hadj)).trans hrx)
          · exact Or.inr ((Adj.reachable (show (G.induce S).Adj ⟨a, ha⟩ ⟨b, hbS⟩ from hadj)).trans hry)
        · have hbuv : b = u ∨ b = v := by
            rw [hS] at hbS; simp only [Set.mem_ofPred_eq, not_and_or, not_not] at hbS; exact hbS
          have haxy : a = x ∨ a = y := hattach a ha (hbuv.elim (fun h => Or.inl (h ▸ hadj)) (fun h => Or.inr (h ▸ hadj)))
          rcases haxy with rfl | rfl
          · exact Or.inl (Reachable.refl _)
          · exact Or.inr (Reachable.refl _)
    intro w hw
    obtain ⟨q⟩ := hG w x
    exact aux q rfl hw
  let C₁ : Set V := {w : V | ∃ hw : w ∈ S, (G.induce S).Reachable ⟨w, hw⟩ ⟨x, hxS⟩}
  let C₂ : Set V := {w : V | ∃ hw : w ∈ S, (G.induce S).Reachable ⟨w, hw⟩ ⟨y, hyS⟩}
  have hnot_xy : ¬ (G.induce S).Reachable ⟨x, hxS⟩ ⟨y, hyS⟩ := by
    intro hxy
    apply hnot
    have : Nonempty S := ⟨⟨x, hxS⟩⟩
    refine ⟨fun a b => ?_⟩
    have ha : (G.induce S).Reachable a ⟨x, hxS⟩ :=
      (hreach_xy a.1 a.2).elim id (fun h => h.trans hxy.symm)
    have hb : (G.induce S).Reachable b ⟨x, hxS⟩ :=
      (hreach_xy b.1 b.2).elim id (fun h => h.trans hxy.symm)
    exact ha.trans hb.symm
  have hdisj : Disjoint C₁ C₂ := by
    rw [Set.disjoint_left]
    rintro w ⟨hw₁, hrx⟩ ⟨hw₂, hry⟩
    exact hnot_xy (hrx.symm.trans hry)
  have hunion : C₁ ∪ C₂ = S := by
    ext w
    simp only [C₁, C₂, Set.mem_union, Set.mem_ofPred_eq]
    constructor
    · rintro (⟨hw, _⟩ | ⟨hw, _⟩) <;> exact hw
    · intro hw
      rcases hreach_xy w hw with hrx | hry
      · exact Or.inl ⟨hw, hrx⟩
      · exact Or.inr ⟨hw, hry⟩
  have hno_cross : ∀ a ∈ C₁, ∀ b ∈ C₂, ¬ G.Adj a b := by
    rintro a ⟨haS, hrax⟩ b ⟨hbS, hrby⟩ hab
    exact hnot_xy (hrax.symm.trans ((Adj.reachable (show (G.induce S).Adj ⟨a, haS⟩ ⟨b, hbS⟩ from hab)).trans hrby))
  have hconn_comp : ∀ (z : V) (hzS : z ∈ S),
      (G.induce {w : V | ∃ hw : w ∈ S, (G.induce S).Reachable ⟨w, hw⟩ ⟨z, hzS⟩}).Connected := by
    intro z hzS
    let C : Set V := {w : V | ∃ hw : w ∈ S, (G.induce S).Reachable ⟨w, hw⟩ ⟨z, hzS⟩}
    have hzC : z ∈ C := ⟨hzS, Reachable.refl _⟩
    have : Nonempty C := ⟨⟨z, hzC⟩⟩
    refine ⟨fun a b => ?_⟩
    have to_z : ∀ w : C, (G.induce C).Reachable w ⟨z, hzC⟩ := by
      intro w
      rcases w.2 with ⟨hwS, hr⟩
      obtain ⟨q⟩ := hr
      have hstay : ∀ t ∈ q.support, t.1 ∈ C := fun t ht => ⟨t.2, ⟨q.dropUntil t ht⟩⟩
      have hq_pull : ∀ {p₁ p₂ : S} (r : (G.induce S).Walk p₁ p₂),
          (∀ t ∈ r.support, t.1 ∈ C) →
          ∃ (h₁ : p₁.1 ∈ C) (h₂ : p₂.1 ∈ C), (G.induce C).Reachable ⟨p₁.1, h₁⟩ ⟨p₂.1, h₂⟩ := by
        intro p₁ p₂ r
        induction r with
        | nil => intro hs; exact ⟨hs _ (by simp), hs _ (by simp), Reachable.refl _⟩
        | @cons p₁ p₂ p₃ hadj r' ih =>
          intro hs
          have h₁ : p₁.1 ∈ C := hs _ (by simp)
          obtain ⟨h₂, h₃, hr'⟩ := ih (fun t ht => hs t (List.mem_cons_of_mem _ ht))
          exact ⟨h₁, h₃, (Adj.reachable (show (G.induce C).Adj ⟨p₁.1, h₁⟩ ⟨p₂.1, h₂⟩ from hadj)).trans hr'⟩
      obtain ⟨_, _, hrz⟩ := hq_pull q hstay
      exact hrz
    exact (to_z a).trans (to_z b).symm
  exact ⟨C₁, C₂, hdisj, hunion, ⟨hxS, Reachable.refl _⟩, ⟨hyS, Reachable.refl _⟩,
    hno_cross, hconn_comp x hxS, hconn_comp y hyS⟩

/-- **Degree-2 Independent Set (`min_ce_no_adj_deg2`):**
In ANY vertex-minimal counterexample `G`, no two adjacent vertices both have degree 2! -/
theorem min_ce_no_adj_deg2 {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hmin : IsVertexMinimalCE G)
    {u v : V} (huv : G.Adj u v) (hu2 : G.degree u = 2) (hv2 : G.degree v = 2) : False := by
  classical
  -- Extract the unique other neighbor `x` of `u` and `y` of `v`!
  obtain ⟨u₁, u₂, hu12, huu1, huu2, huonly⟩ := degree_eq_two_iff_exists_pair hu2
  obtain ⟨v₁, v₂, hv12, hvv1, hvv2, hvonly⟩ := degree_eq_two_iff_exists_pair hv2
  obtain ⟨x, hxv, hux, hu_nbr⟩ : ∃ x : V, x ≠ v ∧ G.Adj u x ∧ ∀ w, G.Adj u w → w = v ∨ w = x := by
    rcases huonly v huv with rfl | rfl
    · exact ⟨u₂, hu12.symm, huu2, fun w hw => huonly w hw⟩
    · exact ⟨u₁, hu12, huu1, fun w hw => (huonly w hw).symm⟩
  obtain ⟨y, hyu, hvy, hv_nbr⟩ : ∃ y : V, y ≠ u ∧ G.Adj v y ∧ ∀ w, G.Adj v w → w = u ∨ w = y := by
    rcases hvonly u huv.symm with rfl | rfl
    · exact ⟨v₂, hv12.symm, hvv2, fun w hw => hvonly w hw⟩
    · exact ⟨v₁, hv12, hvv1, fun w hw => (hvonly w hw).symm⟩
  let S : Set V := {w : V | w ≠ u ∧ w ≠ v}
  have hxS : x ∈ S := ⟨hux.ne.symm, hxv⟩
  have hyS : y ∈ S := ⟨hyu, hvy.ne.symm⟩
  have hS_card : Fintype.card S + 2 = Fintype.card V := card_induce_compl_pair huv.ne
  have hS_edges : ∀ e : Sym2 V, e ∈ Sym2.map Subtype.val '' (G.induce S).edgeSet ↔
      e ∈ G.edgeSet ∧ u ∉ e ∧ v ∉ e := by
    intro e
    induction e using Sym2.ind with | _ a b =>
    simp only [Set.mem_image, SimpleGraph.mem_edgeSet, Sym2.mem_iff, not_or]
    constructor
    · rintro ⟨e', he', hmap⟩
      induction e' using Sym2.ind with | _ a' b' =>
      simp only [SimpleGraph.mem_edgeSet] at he'
      simp only [Sym2.map_mk, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at hmap
      rcases hmap with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨he', ⟨a'.2.1.symm, b'.2.1.symm⟩, ⟨a'.2.2.symm, b'.2.2.symm⟩⟩
      · exact ⟨he'.symm, ⟨b'.2.1.symm, a'.2.1.symm⟩, ⟨b'.2.2.symm, a'.2.2.symm⟩⟩
    · rintro ⟨hab, ⟨hua, hub⟩, ⟨hva, hvb⟩⟩
      exact ⟨s(⟨a, Ne.symm hua, Ne.symm hva⟩, ⟨b, Ne.symm hub, Ne.symm hvb⟩), hab, rfl⟩
  have houtside : G.edgeSet \ (Sym2.map Subtype.val '' (G.induce S).edgeSet) =
      {s(x, u), s(u, v), s(v, y)} := by
    ext e
    rw [Set.mem_sdiff, hS_edges]
    induction e using Sym2.ind with | _ a b =>
    simp only [SimpleGraph.mem_edgeSet, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hab, hnot⟩
      have huv_in : u ∈ s(a, b) ∨ v ∈ s(a, b) := by
        by_contra hno
        push Not at hno
        exact hnot ⟨hab, hno.1, hno.2⟩
      simp only [Sym2.mem_iff] at huv_in
      rcases huv_in with (rfl | rfl) | (rfl | rfl)
      · rcases hu_nbr b hab with rfl | rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl Sym2.eq_swap
      · rcases hu_nbr a hab.symm with rfl | rfl
        · exact Or.inr (Or.inl Sym2.eq_swap)
        · exact Or.inl rfl
      · rcases hv_nbr b hab with rfl | rfl
        · exact Or.inr (Or.inl Sym2.eq_swap)
        · exact Or.inr (Or.inr rfl)
      · rcases hv_nbr a hab.symm with rfl | rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr Sym2.eq_swap)
    · rintro (heq | heq | heq)
      · refine ⟨show s(a, b) ∈ G.edgeSet by rw [heq]; exact hux.symm, ?_⟩
        intro h; have := h.2.1; rw [heq] at this; exact this (Sym2.mem_mk_right x u)
      · refine ⟨show s(a, b) ∈ G.edgeSet by rw [heq]; exact huv, ?_⟩
        intro h; have := h.2.1; rw [heq] at this; exact this (Sym2.mem_mk_left u v)
      · refine ⟨show s(a, b) ∈ G.edgeSet by rw [heq]; exact hvy, ?_⟩
        intro h; have := h.2.2; rw [heq] at this; exact this (Sym2.mem_mk_left v y)
  -- Split into Case 1: `x = y` (triangle `{u, v, x}`) and Case 2: `x ≠ y`!
  by_cases hxy : x = y
  · subst hxy
    -- Case 1: `{u, v, x}` is a triangle!
    by_cases hS1 : Fintype.card S ≤ 1
    · -- `n = 3`, `G = K_3`: decompose into 2 paths `x - u - v` and `x - v`!
      have hcard3 : Fintype.card V = 3 := by
        have hpos : 1 ≤ Fintype.card S := Fintype.card_pos_iff.mpr ⟨⟨x, hxS⟩⟩
        omega
      have hS_emp : (G.induce S).edgeSet = ∅ := by
        ext e; induction e using Sym2.ind with | _ a b =>
        simp only [SimpleGraph.mem_edgeSet, Set.mem_empty_iff_false, iff_false]
        intro hadj
        have hsub : Subsingleton S := Fintype.card_le_one_iff_subsingleton.mp hS1
        exact hadj.ne (Subsingleton.elim a b)
      let p₁ : G.Walk x v := Walk.cons hux.symm (Walk.cons huv Walk.nil)
      let p₂ : G.Walk x v := Walk.cons hvy.symm Walk.nil
      have hp₁ : p₁.IsPath := (Walk.cons_isPath_iff hux.symm _).mpr
        ⟨(Walk.cons_isPath_iff huv Walk.nil).mpr ⟨Walk.IsPath.nil, by simp [huv.ne]⟩, by simp [hux.ne.symm, hxv]⟩
      have hp₂ : p₂.IsPath := (Walk.cons_isPath_iff hvy.symm Walk.nil).mpr ⟨Walk.IsPath.nil, by simp [hvy.ne.symm]⟩
      have hp₁e : p₁.toSubgraph.edgeSet = {s(x, u), s(u, v)} := by ext e; simp [p₁]; tauto
      have hp₂e : p₂.toSubgraph.edgeSet = {s(x, v)} := by ext e; simp [p₂]
      have hdisj : Disjoint p₁.toSubgraph.edgeSet p₂.toSubgraph.edgeSet := by
        rw [hp₁e, hp₂e, Set.disjoint_singleton_right]
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
        constructor <;> intro heq
        · simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at heq
          rcases heq with ⟨_, h⟩ | ⟨h, _⟩; exact huv.ne h.symm; exact hux.ne h.symm
        · simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at heq
          rcases heq with ⟨h, _⟩ | ⟨_, h⟩; exact hux.ne h.symm; exact huv.ne h.symm
      have hG3 : HasPathDecomp G 2 := by
        refine ⟨{p₁.toSubgraph, p₂.toSubgraph}, ?_, ⟨?_, ?_⟩, by simpa using Finset.card_insert_le p₁.toSubgraph {p₂.toSubgraph}⟩
        · intro H hH
          simp only [Finset.mem_insert, Finset.mem_singleton] at hH
          rcases hH with rfl | rfl
          · exact ⟨x, v, p₁, hp₁, rfl⟩
          · exact ⟨x, v, p₂, hp₂, rfl⟩
        · intro H₁ h1 H₂ h2 hne
          simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at h1 h2
          rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
          · exact absurd rfl hne
          · exact hdisj
          · exact hdisj.symm
          · exact absurd rfl hne
        · ext e
          have heG : e ∈ G.edgeSet ↔ e ∈ ({s(x, u), s(u, v), s(v, x)} : Set (Sym2 V)) := by
            rw [← houtside, hS_emp, Set.image_empty, Set.sdiff_empty]
          rw [heG]
          simp only [Set.mem_iUnion, Finset.mem_insert, Finset.mem_singleton, exists_prop]
          constructor
          · rintro ⟨H, rfl | rfl, heH⟩
            · rw [hp₁e] at heH; rcases heH with rfl | rfl; exact Or.inl rfl; exact Or.inr (Or.inl rfl)
            · rw [hp₂e] at heH; rw [heH]; exact Or.inr (Or.inr Sym2.eq_swap)
          · rintro (rfl | rfl | rfl)
            · exact ⟨p₁.toSubgraph, Or.inl rfl, by rw [hp₁e]; exact Or.inl rfl⟩
            · exact ⟨p₁.toSubgraph, Or.inl rfl, by rw [hp₁e]; exact Or.inr rfl⟩
            · exact ⟨p₂.toSubgraph, Or.inr rfl, by rw [hp₂e, Sym2.eq_swap]; rfl⟩
      exact hmin.2.1 (HasPathDecomp.mono hG3 (by omega))
    · -- `|S| ≥ 2` (`n ≥ 4`): `G.induce S` is connected!
      have hS_ge2 : 2 ≤ Fintype.card S := by omega
      have hS_conn : (G.induce S).Connected := by
        have : Nonempty S := ⟨⟨x, hxS⟩⟩
        refine ⟨fun a b => ?_⟩
        have to_x : ∀ {w₁ w₂ : V} (q : G.Walk w₁ w₂), w₂ = x → ∀ (hw : w₁ ∈ S),
            (G.induce S).Reachable ⟨w₁, hw⟩ ⟨x, hxS⟩ := by
          intro w₁ w₂ q
          induction q with
          | nil => rintro rfl hw; exact Reachable.refl _
          | @cons w₁ w₂ w₃ hadj q' ih =>
            intro h3 hw₁
            by_cases hw₂ : w₂ ∈ S
            · exact (Adj.reachable (show (G.induce S).Adj ⟨w₁, hw₁⟩ ⟨w₂, hw₂⟩ from hadj)).trans (ih h3 hw₂)
            · have h2uv : w₂ = u ∨ w₂ = v := by
                simp only [S, Set.mem_ofPred_eq, not_and_or, not_not] at hw₂; exact hw₂
              have hw₁x : w₁ = x := by
                rcases h2uv with rfl | rfl
                · rcases hu_nbr w₁ hadj.symm with rfl | rfl
                  · exact absurd hw₁.2 (by simp)
                  · rfl
                · rcases hv_nbr w₁ hadj.symm with rfl | rfl
                  · exact absurd hw₁.1 (by simp)
                  · rfl
              subst hw₁x; exact Reachable.refl _
        obtain ⟨qa⟩ := hmin.1 a.1 x
        obtain ⟨qb⟩ := hmin.1 b.1 x
        exact (to_x qa rfl a.2).trans (to_x qb rfl b.2).symm
      -- Get decomposition `DS` of `G.induce S` of size `≤ (|S| + 1) / 2 = (n + 1) / 2 - 1`!
      obtain ⟨DS, hPS, hDS, hCS⟩ := hmin.smaller (by omega) hS_conn
      -- Since `|S| ≥ 2` and `G.induce S` is connected, `⟨x, hxS⟩` has an incident edge in `G.induce S`!
      obtain ⟨z₀, hz₀⟩ : ∃ z₀ : S, (G.induce S).Adj ⟨x, hxS⟩ z₀ := by
        have hne_s : ∃ s' : S, s' ≠ ⟨x, hxS⟩ := by
          by_contra hall; push Not at hall
          have : Fintype.card S ≤ 1 := Fintype.card_le_one_iff_subsingleton.mpr ⟨fun a b => by rw [hall a, hall b]⟩
          omega
        rcases hne_s with ⟨s', hs'⟩
        obtain ⟨w⟩ := hS_conn ⟨x, hxS⟩ s'
        cases w with
        | nil => exact absurd rfl hs'.symm
        | cons hadj _ => exact ⟨_, hadj⟩
      have he_in : s(⟨x, hxS⟩, z₀) ∈ ⋃ K ∈ DS, K.edgeSet := by rw [hDS.2]; exact hz₀
      simp only [Set.mem_iUnion, exists_prop] at he_in
      rcases he_in with ⟨H₀, hH₀D, heH₀⟩
      rcases hPS H₀ hH₀D with ⟨a₀, b₀, p₀, hp₀, rfl⟩
      -- Map `p₀` into `G`, split at `x` into `p₁ (a₀ → x)` and `p₂ (x → b₀)`, and absorb `{xu, uv, vx}`!
      let fS := indHom G S
      let pG : G.Walk a₀.1 b₀.1 := p₀.map fS
      have hpG : pG.IsPath := hp₀.map (indHom_injective G S)
      have hx_supp : x ∈ pG.support := by
        have hx₀ : (⟨x, hxS⟩ : S) ∈ p₀.support :=
          Walk.fst_mem_support_of_mem_edges p₀ ((Walk.mem_edges_toSubgraph p₀).mp heH₀)
        change x ∈ (p₀.map fS).support
        rw [Walk.support_map]
        exact List.mem_map_of_mem hx₀
      obtain ⟨hp1, hp2, hdisj12, hunion12⟩ := path_split_at_vertex pG hpG hx_supp
      have hu_not_pG : u ∉ pG.support := by
        intro hm; change u ∈ (p₀.map fS).support at hm; rw [Walk.support_map, List.mem_map] at hm
        rcases hm with ⟨t, _, htu⟩; exact t.2.1 htu
      have hv_not_pG : v ∉ pG.support := by
        intro hm; change v ∈ (p₀.map fS).support at hm; rw [Walk.support_map, List.mem_map] at hm
        rcases hm with ⟨t, _, htv⟩; exact t.2.2 htv
      have hu_not_1 : u ∉ (pG.takeUntil x hx_supp).support := fun hm =>
        hu_not_pG (Walk.support_takeUntil_subset_support pG hx_supp hm)
      have hv_not_1 : v ∉ (pG.takeUntil x hx_supp).support := fun hm =>
        hv_not_pG (Walk.support_takeUntil_subset_support pG hx_supp hm)
      have hv_not_2 : v ∉ (pG.dropUntil x hx_supp).support := fun hm =>
        hv_not_pG (Walk.support_dropUntil_subset_support pG hx_supp hm)
      -- q₁ := (pG.takeUntil x).concat hux.symm |>.concat huv : G.Walk a₀.1 v
      obtain ⟨hq1a_path, _, hq1a_edges⟩ := extend_path_by_fresh_vertex _ hp1 hux.symm hu_not_1
      have hv_not_1u : v ∉ ((pG.takeUntil x hx_supp).concat hux.symm).support := by
        rw [Walk.support_concat, List.mem_append, List.mem_singleton]
        rintro (hm | rfl); exact hv_not_1 hm; exact huv.ne rfl
      obtain ⟨hq1_path, _, hq1_edges⟩ := extend_path_by_fresh_vertex _ hq1a_path huv hv_not_1u
      -- q₂ := Walk.cons hvy (pG.dropUntil x) : G.Walk v b₀.1
      let q₁ := ((pG.takeUntil x hx_supp).concat hux.symm).concat huv
      let q₂ := Walk.cons hvy (pG.dropUntil x hx_supp)
      have hq2_path : q₂.IsPath := (Walk.cons_isPath_iff hvy _).mpr ⟨hp2, hv_not_2⟩
      have hq2_edges : q₂.toSubgraph.edgeSet = insert s(v, x) (pG.dropUntil x hx_supp).toSubgraph.edgeSet := by
        ext e; simp only [q₂, Walk.mem_edges_toSubgraph, Walk.edges_cons, List.mem_cons, Set.mem_insert_iff]
      have hq1_edges' : q₁.toSubgraph.edgeSet =
          insert s(u, v) (insert s(x, u) (pG.takeUntil x hx_supp).toSubgraph.edgeSet) := by
        rw [hq1_edges, hq1a_edges]
      have hpG_edges : pG.toSubgraph.edgeSet = (p₀.toSubgraph.map fS).edgeSet := by
        change (p₀.map fS).toSubgraph.edgeSet = _; rw [Walk.toSubgraph_map]
      have hdisj_q12 : Disjoint q₁.toSubgraph.edgeSet q₂.toSubgraph.edgeSet := by
        rw [hq1_edges', hq2_edges, Set.disjoint_insert_left, Set.disjoint_insert_left, Set.disjoint_insert_right]
        have huv_ne_vx : s(u, v) ≠ s(v, x) := by
          intro h; simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at h
          rcases h with ⟨h1, _⟩ | ⟨h1, _⟩; exact huv.ne h1; exact hux.ne h1
        have hxu_ne_vx : s(x, u) ≠ s(v, x) := by
          intro h; simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at h
          rcases h with ⟨h1, _⟩ | ⟨_, h2⟩; exact hxv h1; exact huv.ne h2
        have h1_in : ∀ e ∈ (pG.takeUntil x hx_supp).toSubgraph.edgeSet, u ∉ e ∧ v ∉ e := by
          intro e he
          have he' : e ∈ (p₀.toSubgraph.map fS).edgeSet := by
            rw [← hpG_edges, ← hunion12]; exact Or.inl he
          rw [Subgraph.edgeSet_map] at he'
          rcases he' with ⟨e', he', rfl⟩
          have : e' ∈ (G.induce S).edgeSet := by rw [← hDS.2]; exact Set.mem_biUnion hH₀D he'
          exact ((hS_edges _).mp ⟨e', this, rfl⟩).2
        have h2_in : ∀ e ∈ (pG.dropUntil x hx_supp).toSubgraph.edgeSet, u ∉ e ∧ v ∉ e := by
          intro e he
          have he' : e ∈ (p₀.toSubgraph.map fS).edgeSet := by
            rw [← hpG_edges, ← hunion12]; exact Or.inr he
          rw [Subgraph.edgeSet_map] at he'
          rcases he' with ⟨e', he', rfl⟩
          have : e' ∈ (G.induce S).edgeSet := by rw [← hDS.2]; exact Set.mem_biUnion hH₀D he'
          exact ((hS_edges _).mp ⟨e', this, rfl⟩).2
        refine ⟨?_, ?_, ?_, hdisj12⟩
        · rw [Set.mem_insert_iff, not_or]
          exact ⟨huv_ne_vx, fun hm => (h2_in _ hm).1 (Sym2.mem_mk_left u v)⟩
        · rw [Set.mem_insert_iff, not_or]
          exact ⟨hxu_ne_vx, fun hm => (h2_in _ hm).1 (Sym2.mem_mk_right x u)⟩
        · exact fun hm => (h1_in _ hm).2 (Sym2.mem_mk_left v x)
      have hcov_q12 : q₁.toSubgraph.edgeSet ∪ q₂.toSubgraph.edgeSet =
          (p₀.toSubgraph.map fS).edgeSet ∪ (G.edgeSet \ (Sym2.map Subtype.val '' (G.induce S).edgeSet)) := by
        rw [hq1_edges', hq2_edges, ← hpG_edges, ← hunion12, houtside]
        ext e
        simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
        constructor
        · rintro ((rfl | rfl | h1) | (rfl | h2))
          · exact Or.inr (Or.inr (Or.inl rfl))
          · exact Or.inr (Or.inl rfl)
          · exact Or.inl (Or.inl h1)
          · exact Or.inr (Or.inr (Or.inr rfl))
          · exact Or.inl (Or.inr h2)
        · rintro ((h1 | h2) | (rfl | rfl | rfl))
          · exact Or.inl (Or.inr (Or.inr h1))
          · exact Or.inr (Or.inr h2)
          · exact Or.inl (Or.inr (Or.inl rfl))
          · exact Or.inl (Or.inl rfl)
          · exact Or.inr (Or.inl rfl)
      have hG := replace_path_by_two_in_induce hPS hDS hH₀D q₁ q₂ hq1_path hq2_path hdisj_q12 hcov_q12
      exact hmin.2.1 (HasPathDecomp.mono hG (by omega))
  · -- Case 2: `x ≠ y` (`x - u - v - y` is a 3-edge simple path!)
    let p₃ : G.Walk x y := Walk.cons hux.symm (Walk.cons huv (Walk.cons hvy Walk.nil))
    have hp₃ : p₃.IsPath := by
      refine (Walk.cons_isPath_iff hux.symm _).mpr ⟨?_, ?_⟩
      · refine (Walk.cons_isPath_iff huv _).mpr ⟨(Walk.cons_isPath_iff hvy Walk.nil).mpr ⟨Walk.IsPath.nil, by simp [hvy.ne]⟩, ?_⟩
        simp [huv.ne, hyu.symm]
      · simp [hux.ne.symm, hxv, hxy]
    have hp₃_edges : p₃.toSubgraph.edgeSet = {s(x, u), s(u, v), s(v, y)} := by
      ext e; simp [p₃]; tauto
    by_cases hS_conn : (G.induce S).Connected
    · -- Subcase 2a: `G.induce S` is connected -> add `p₃` directly!
      have hS_dec : HasPathDecomp (G.induce S) ((Fintype.card S + 1) / 2) :=
        hmin.smaller (by omega) hS_conn
      have hG := add_path_to_induce_decomp hS_dec p₃ hp₃
        (by
          rw [hp₃_edges, ← houtside]
          exact Set.disjoint_sdiff_left)
        (by
          rw [hp₃_edges, ← houtside]
          refine Set.sdiff_union_of_subset ?_
          intro e he
          exact ((hS_edges e).mp he).1)
      exact hmin.2.1 (HasPathDecomp.mono hG (by omega))
    · -- Subcase 2b: `G.induce S` is disconnected -> splits into `C₁ ∋ x` and `C₂ ∋ y`!
      have hattach : ∀ a ∈ S, (G.Adj a u ∨ G.Adj a v) → a = x ∨ a = y := by
        intro a haS hadj
        rcases hadj with hau | hav
        · rcases hu_nbr a hau.symm with rfl | rfl
          · exact absurd haS.2 (by simp)
          · exact Or.inl rfl
        · rcases hv_nbr a hav.symm with rfl | rfl
          · exact absurd haS.1 (by simp)
          · exact Or.inr rfl
      obtain ⟨C₁, C₂, hCdisj, hCunion₀, hxC₁, hyC₂, hCno, hC₁_conn, hC₂_conn⟩ :=
        two_comp_split_of_compl_pair hmin.1 (S := S) rfl hxS hyS hattach hS_conn
      have hCunion : C₁ ∪ C₂ = S := hCunion₀
      have hC_sum : Fintype.card C₁ + Fintype.card C₂ = Fintype.card S := by
        have heqv : (C₁ ⊕ C₂) ≃ S :=
          { toFun := fun z => match z with
              | Sum.inl a => ⟨a.1, hCunion ▸ Or.inl a.2⟩
              | Sum.inr b => ⟨b.1, hCunion ▸ Or.inr b.2⟩
            invFun := fun s =>
              if hs : s.1 ∈ C₁ then Sum.inl ⟨s.1, hs⟩
              else Sum.inr ⟨s.1, ((Set.ext_iff.mp hCunion s.1).mpr s.2).resolve_left hs⟩
            left_inv := by
              rintro (⟨a, ha⟩ | ⟨b, hb⟩)
              · simp [ha]
              · have hb1 : b ∉ C₁ := fun h => Set.disjoint_left.mp hCdisj h hb
                simp [hb1]
            right_inv := by intro s; by_cases hs : s.1 ∈ C₁ <;> simp [hs] }
        rw [← Fintype.card_sum, Fintype.card_congr heqv]
      have hC₁_pos : 1 ≤ Fintype.card C₁ := Fintype.card_pos_iff.mpr ⟨⟨x, hxC₁⟩⟩
      have hC₂_pos : 1 ≤ Fintype.card C₂ := Fintype.card_pos_iff.mpr ⟨⟨y, hyC₂⟩⟩
      -- Check if BOTH `|C₁|` and `|C₂|` are ODD, vs at least one EVEN!
      by_cases hboth_odd : Odd (Fintype.card C₁) ∧ Odd (Fintype.card C₂)
      · -- Both `|C₁|, |C₂|` odd -> apply `combine_bridge_merge` to `A = C₁ ∪ {u}` and `B = C₂ ∪ {v}`!
        -- Wait: `|A| = |C₁| + 1 < n` and `|B| = |C₂| + 1 < n`, BOTH have leaf `u` / `v` so automatically
        -- `HasEndpointPathDecomp` at `u` and `v`!
        let A : Set V := C₁ ∪ {u}
        let B : Set V := C₂ ∪ {v}
        have hu_nC₁ : u ∉ C₁ := fun h => (hCunion ▸ Or.inl h : u ∈ S).1 rfl
        have hv_nC₂ : v ∉ C₂ := fun h => (hCunion ▸ Or.inr h : v ∈ S).2 rfl
        have hu_nC₂ : u ∉ C₂ := fun h => (hCunion ▸ Or.inr h : u ∈ S).1 rfl
        have hv_nC₁ : v ∉ C₁ := fun h => (hCunion ▸ Or.inl h : v ∈ S).2 rfl
        have hAB_disj : Disjoint A B := by
          rw [Set.disjoint_left]
          rintro w (h1 | rfl) (h2 | rfl)
          · exact Set.disjoint_left.mp hCdisj h1 h2
          · exact hv_nC₁ h1
          · exact hu_nC₂ h2
          · exact huv.ne rfl
        have hAB_cov : A ∪ B = Set.univ := by
          ext w
          simp only [A, B, Set.mem_union, Set.mem_singleton_iff, Set.mem_univ, iff_true]
          by_cases hwu : w = u
          · exact Or.inl (Or.inr hwu)
          · by_cases hwv : w = v
            · exact Or.inr (Or.inr hwv)
            · have hwS : w ∈ C₁ ∪ C₂ := by rw [hCunion]; exact ⟨hwu, hwv⟩
              rcases hwS with h1 | h2
              · exact Or.inl (Or.inl h1)
              · exact Or.inr (Or.inl h2)
        have hAB_only : ∀ a ∈ A, ∀ b ∈ B, G.Adj a b → a = u ∧ b = v := by
          rintro a (ha1 | rfl) b (hb2 | rfl) hab
          · exact absurd hab (hCno a ha1 b hb2)
          · exfalso
            rcases hv_nbr a hab.symm with rfl | rfl
            · exact hu_nC₁ ha1
            · exact Set.disjoint_left.mp hCdisj ha1 hyC₂
          · exfalso
            rcases hu_nbr b hab with rfl | rfl
            · exact hv_nC₂ hb2
            · exact Set.disjoint_left.mp hCdisj hxC₁ hb2
          · exact ⟨rfl, rfl⟩
        have hA_card : Fintype.card A = Fintype.card C₁ + 1 := by
          have heqv : Option C₁ ≃ A :=
            { toFun := Option.elim' ⟨u, Or.inr rfl⟩ (fun c => ⟨c.1, Or.inl c.2⟩)
              invFun := fun a => if h : a.1 = u then none else some ⟨a.1, a.2.resolve_right h⟩
              left_inv := by
                rintro (_ | ⟨c, hc⟩)
                · simp
                · have hcu : c ≠ u := fun h => hu_nC₁ (h ▸ hc); simp [hcu]
              right_inv := by rintro ⟨a, ha⟩; by_cases h : a = u <;> simp [h] }
          rw [← Fintype.card_option, Fintype.card_congr heqv]
        have hB_card : Fintype.card B = Fintype.card C₂ + 1 := by
          have heqv : Option C₂ ≃ B :=
            { toFun := Option.elim' ⟨v, Or.inr rfl⟩ (fun c => ⟨c.1, Or.inl c.2⟩)
              invFun := fun b => if h : b.1 = v then none else some ⟨b.1, b.2.resolve_right h⟩
              left_inv := by
                rintro (_ | ⟨c, hc⟩)
                · simp
                · have hcv : c ≠ v := fun h => hv_nC₂ (h ▸ hc); simp [hcv]
              right_inv := by rintro ⟨b, hb⟩; by_cases h : b = v <;> simp [h] }
          rw [← Fintype.card_option, Fintype.card_congr heqv]
        have hA_conn : (G.induce A).Connected := bridge_side_connected hmin.1 hAB_disj hAB_cov (Or.inr rfl) (Or.inr rfl) hAB_only
        have hB_conn : (G.induce B).Connected :=
          bridge_side_connected hmin.1 hAB_disj.symm (Set.union_comm A B ▸ hAB_cov) (Or.inr rfl) (Or.inr rfl)
            (fun b hb a ha hba => (hAB_only a ha b hb hba.symm).symm)
        -- In `G.induce A`, `u` has degree 1 (ONLY neighbor `x`), so `Odd deg(u)` -> `HasEndpointPathDecomp`!
        obtain ⟨DA, hPA, hDA, hCA⟩ := hmin.smaller (by omega : Fintype.card A < Fintype.card V) hA_conn
        obtain ⟨DB, hPB, hDB, hCB⟩ := hmin.smaller (by omega : Fintype.card B < Fintype.card V) hB_conn
        have hdeg_uA : (G.induce A).degree ⟨u, Or.inr rfl⟩ = 1 := by
          rw [← (G.induce A).card_neighborFinset_eq_degree, Finset.card_eq_one]
          refine ⟨⟨x, Or.inl hxC₁⟩, ?_⟩
          ext w
          simp only [mem_neighborFinset, Finset.mem_singleton]
          constructor
          · intro huw
            rcases hu_nbr w.1 huw with h | h
            · exfalso; rcases w.2 with h1 | h2; exact hv_nC₁ (h ▸ h1); exact huv.ne (h ▸ h2).symm
            · exact Subtype.ext h
          · rintro rfl; exact hux
        have hdeg_vB : (G.induce B).degree ⟨v, Or.inr rfl⟩ = 1 := by
          rw [← (G.induce B).card_neighborFinset_eq_degree, Finset.card_eq_one]
          refine ⟨⟨y, Or.inl hyC₂⟩, ?_⟩
          ext w
          simp only [mem_neighborFinset, Finset.mem_singleton]
          constructor
          · intro hvw
            rcases hv_nbr w.1 hvw with h | h
            · exfalso; rcases w.2 with h1 | h2; exact hu_nC₂ (h ▸ h1); exact huv.ne (h ▸ h2)
            · exact Subtype.ext h
          · rintro rfl; exact hvy
        obtain ⟨_, hH₁D, w₁, p₁, hp₁, huw₁, rfl⟩ := exists_path_endpoint_of_odd_degree
          (fun K hK => Or.inl (hPA K hK)) hDA (by rw [hdeg_uA]; exact ⟨0, rfl⟩)
        obtain ⟨_, hH₂D, w₂, p₂, hp₂, hvw₂, rfl⟩ := exists_path_endpoint_of_odd_degree
          (fun K hK => Or.inl (hPB K hK)) hDB (by rw [hdeg_vB]; exact ⟨0, rfl⟩)
        have hEndA : HasEndpointPathDecomp (G.induce A) ⟨u, Or.inr rfl⟩ ((Fintype.card A + 1) / 2) :=
          ⟨DA, hPA, hDA, hCA, w₁, p₁, hp₁, huw₁, hH₁D⟩
        have hEndB : HasEndpointPathDecomp (G.induce B) ⟨v, Or.inr rfl⟩ ((Fintype.card B + 1) / 2) :=
          ⟨DB, hPB, hDB, hCB, w₂, p₂, hp₂, hvw₂, hH₂D⟩
        have hG := combine_bridge_merge hAB_disj hAB_cov (Or.inr rfl) (Or.inr rfl) huv hAB_only hEndA hEndB
        rcases hboth_odd.1 with ⟨a, ha⟩
        rcases hboth_odd.2 with ⟨b, hb⟩
        exact hmin.2.1 (HasPathDecomp.mono hG (by omega))
      · -- At least one of `|C₁|, |C₂|` is EVEN: `HasGallaiDecomp C₁` + `HasGallaiDecomp C₂` + `p₃` fits `≤ (n+1)/2`!
        obtain ⟨D₁, hP₁, hD₁, hC₁⟩ := hmin.smaller (by omega : Fintype.card C₁ < Fintype.card V) hC₁_conn
        obtain ⟨D₂, hP₂, hD₂, hC₂⟩ := hmin.smaller (by omega : Fintype.card C₂ < Fintype.card V) hC₂_conn
        -- Combine D₁, D₂ into a decomposition of `G.induce S` of size `≤ D₁.card + D₂.card`!
        have hS_dec : HasPathDecomp (G.induce S) ((Fintype.card C₁ + 1) / 2 + (Fintype.card C₂ + 1) / 2) := by
          let f₁ : G.induce C₁ →g G.induce S := ⟨fun a => ⟨a.1, hCunion ▸ Or.inl a.2⟩, fun h => h⟩
          let f₂ : G.induce C₂ →g G.induce S := ⟨fun b => ⟨b.1, hCunion ▸ Or.inr b.2⟩, fun h => h⟩
          have hf₁ : Function.Injective f₁ := fun a b h => Subtype.ext (congrArg (Subtype.val : S → V) h)
          have hf₂ : Function.Injective f₂ := fun a b h => Subtype.ext (congrArg (Subtype.val : S → V) h)
          let D₁' := D₁.image (Subgraph.map f₁)
          let D₂' := D₂.image (Subgraph.map f₂)
          have hdisj₁₂ : ∀ K₁ ∈ D₁, ∀ K₂ ∈ D₂, Disjoint (K₁.map f₁).edgeSet (K₂.map f₂).edgeSet := by
            intro K₁ _ K₂ _
            rw [Set.disjoint_left]
            intro e he₁ he₂
            rw [Subgraph.edgeSet_map] at he₁ he₂
            rcases he₁ with ⟨e₁, _, rfl⟩
            rcases he₂ with ⟨e₂, _, heq⟩
            induction e₁ using Sym2.ind with | _ a₁ b₁ =>
            induction e₂ using Sym2.ind with | _ a₂ b₂ =>
            simp only [Sym2.map_mk, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at heq
            rcases heq with ⟨h, _⟩ | ⟨h, _⟩
            · have hv : a₂.1 = a₁.1 := congrArg (Subtype.val : S → V) h
              exact Set.disjoint_left.mp hCdisj a₁.2 (hv ▸ a₂.2)
            · have hv : a₂.1 = b₁.1 := congrArg (Subtype.val : S → V) h
              exact Set.disjoint_left.mp hCdisj b₁.2 (hv ▸ a₂.2)
          refine ⟨D₁' ∪ D₂', ?_, ⟨?_, ?_⟩, ?_⟩
          · intro H hH
            rcases Finset.mem_union.mp hH with h1 | h2
            · rcases Finset.mem_image.mp h1 with ⟨K, hK, rfl⟩
              exact IsPathSubgraph.map_of_injective f₁ hf₁ (hP₁ K hK)
            · rcases Finset.mem_image.mp h2 with ⟨K, hK, rfl⟩
              exact IsPathSubgraph.map_of_injective f₂ hf₂ (hP₂ K hK)
          · intro H₁ h1 H₂ h2 hne
            simp only [Finset.mem_coe, Finset.mem_union, D₁', D₂', Finset.mem_image] at h1 h2
            rcases h1 with ⟨K₁, hK₁, rfl⟩ | ⟨K₁, hK₁, rfl⟩ <;>
            rcases h2 with ⟨K₂, hK₂, rfl⟩ | ⟨K₂, hK₂, rfl⟩
            · change Disjoint (K₁.map f₁).edgeSet (K₂.map f₁).edgeSet
              rw [Subgraph.edgeSet_map, Subgraph.edgeSet_map]
              exact Set.disjoint_image_of_injective (sym2_map_injective hf₁)
                (hD₁.1 hK₁ hK₂ (fun h => hne (by subst h; rfl)))
            · exact hdisj₁₂ K₁ hK₁ K₂ hK₂
            · exact (hdisj₁₂ K₂ hK₂ K₁ hK₁).symm
            · change Disjoint (K₁.map f₂).edgeSet (K₂.map f₂).edgeSet
              rw [Subgraph.edgeSet_map, Subgraph.edgeSet_map]
              exact Set.disjoint_image_of_injective (sym2_map_injective hf₂)
                (hD₂.1 hK₁ hK₂ (fun h => hne (by subst h; rfl)))
          · ext e
            induction e using Sym2.ind with | _ a b =>
            simp only [Set.mem_iUnion, Finset.mem_union, D₁', D₂', Finset.mem_image, exists_prop,
              SimpleGraph.mem_edgeSet]
            constructor
            · rintro ⟨H, ⟨K, hK, rfl⟩ | ⟨K, hK, rfl⟩, heH⟩
              · rw [Subgraph.edgeSet_map] at heH; rcases heH with ⟨e', he', heq⟩
                have : e' ∈ (G.induce C₁).edgeSet := by rw [← hD₁.2]; exact Set.mem_biUnion hK he'
                show s(a, b) ∈ (G.induce S).edgeSet; rw [← heq]
                induction e' using Sym2.ind with | _ x' y' => exact this
              · rw [Subgraph.edgeSet_map] at heH; rcases heH with ⟨e', he', heq⟩
                have : e' ∈ (G.induce C₂).edgeSet := by rw [← hD₂.2]; exact Set.mem_biUnion hK he'
                show s(a, b) ∈ (G.induce S).edgeSet; rw [← heq]
                induction e' using Sym2.ind with | _ x' y' => exact this
            · intro hab
              have ha : a.1 ∈ C₁ ∨ a.1 ∈ C₂ := (Set.ext_iff.mp hCunion a.1).mpr a.2
              have hb : b.1 ∈ C₁ ∨ b.1 ∈ C₂ := (Set.ext_iff.mp hCunion b.1).mpr b.2
              rcases ha with ha1 | ha2 <;> rcases hb with hb1 | hb2
              · have he1 : s(⟨a.1, ha1⟩, ⟨b.1, hb1⟩) ∈ ⋃ K ∈ D₁, K.edgeSet := by rw [hD₁.2]; exact hab
                simp only [Set.mem_iUnion, exists_prop] at he1
                rcases he1 with ⟨K, hKD, heK⟩
                exact ⟨K.map f₁, Or.inl ⟨K, hKD, rfl⟩, by rw [Subgraph.edgeSet_map]; exact ⟨_, heK, rfl⟩⟩
              · exact absurd hab (hCno a.1 ha1 b.1 hb2)
              · exact absurd hab.symm (hCno b.1 hb1 a.1 ha2)
              · have he2 : s(⟨a.1, ha2⟩, ⟨b.1, hb2⟩) ∈ ⋃ K ∈ D₂, K.edgeSet := by rw [hD₂.2]; exact hab
                simp only [Set.mem_iUnion, exists_prop] at he2
                rcases he2 with ⟨K, hKD, heK⟩
                exact ⟨K.map f₂, Or.inr ⟨K, hKD, rfl⟩, by rw [Subgraph.edgeSet_map]; exact ⟨_, heK, rfl⟩⟩
          · have h1 := Finset.card_union_le D₁' D₂'
            have h2 : D₁'.card ≤ D₁.card := Finset.card_image_le
            have h3 : D₂'.card ≤ D₂.card := Finset.card_image_le
            omega
        have hG := add_path_to_induce_decomp hS_dec p₃ hp₃
          (by rw [hp₃_edges, ← houtside]; exact Set.disjoint_sdiff_left)
          (by rw [hp₃_edges, ← houtside]; exact Set.sdiff_union_of_subset (fun e he => ((hS_edges e).mp he).1))
        have hle : (Fintype.card C₁ + 1) / 2 + (Fintype.card C₂ + 1) / 2 + 1 ≤ (Fintype.card V + 1) / 2 := by
          rcases Nat.even_or_odd (Fintype.card C₁) with ⟨a, ha⟩ | ho1 <;>
          rcases Nat.even_or_odd (Fintype.card C₂) with ⟨b, hb⟩ | ho2
          · omega
          · rcases ho2 with ⟨b, hb⟩; omega
          · rcases ho1 with ⟨a, ha⟩; omega
          · exact absurd ⟨ho1, ho2⟩ hboth_odd
        exact hmin.2.1 (HasPathDecomp.mono hG hle)

/-! ## 8. Degree-2 False Twins Elimination (`min_ce_no_deg2_false_twins`) -/

/-- Helper for `min_ce_no_deg2_false_twins`: given a path decomposition `DS` of `G.induce S`
where `S = {w | w ≠ u ∧ w ≠ v}`, `u, v` are non-adjacent degree-2 false twins with common
neighbors `x ≠ y` (`x, y ∈ S`), and `p₀ ∈ DS` is a path visiting `⟨x, hxS⟩`, we can split `p₀`
at `x` (orienting so `y` avoids the first half) and absorb all 4 twin edges `{xu, uy, xv, vy}`
into 2 edge-disjoint simple paths, yielding `HasPathDecomp G (DS.card + 1)`! -/
lemma false_twins_absorb_at_path {V : Type*} {G : SimpleGraph V}
    {u v x y : V} (huv_ne : u ≠ v) (hxy : x ≠ y)
    (hux : G.Adj u x) (huy : G.Adj u y) (hvx : G.Adj v x) (hvy : G.Adj v y)
    {S : Set V} (hS : S = {w : V | w ≠ u ∧ w ≠ v})
    (hxS : x ∈ S) (houtside : G.edgeSet \ (Sym2.map Subtype.val '' (G.induce S).edgeSet) =
      {s(x, u), s(u, y), s(x, v), s(v, y)})
    (DS : Finset (G.induce S).Subgraph)
    (hPS : ∀ K ∈ DS, Erdos583.IsPathSubgraph K)
    (hDS : IsDecomposition (G.induce S) DS)
    {a₀ b₀ : S} (p₀ : (G.induce S).Walk a₀ b₀) (hp₀ : p₀.IsPath)
    (hH₀D : p₀.toSubgraph ∈ DS) (hx_in : (⟨x, hxS⟩ : S) ∈ p₀.support) :
    HasPathDecomp G (DS.card + 1) := by
  classical
  subst hS
  let fS := indHom G {w : V | w ≠ u ∧ w ≠ v}
  have hS_edges : ∀ e : Sym2 V, e ∈ Sym2.map Subtype.val '' (G.induce {w : V | w ≠ u ∧ w ≠ v}).edgeSet → u ∉ e ∧ v ∉ e := by
    intro e he
    rcases he with ⟨e', _, rfl⟩
    induction e' using Sym2.ind with | _ a' b' =>
    have ha := a'.2; have hb := b'.2
    simp only [Sym2.map_mk, Sym2.mem_iff, not_or]
    exact ⟨⟨ha.1.symm, hb.1.symm⟩, ⟨ha.2.symm, hb.2.symm⟩⟩
  -- Orient `p₀` as `pG` in `G` so that `y ∉ (pG.takeUntil x).support`!
  -- Because `p₀` is a simple path and `y ≠ x`, `y` cannot belong to BOTH halves `takeUntil` and `dropUntil`!
  obtain ⟨a₁, b₁, pG, hpG, hpG_eq, hx_supp, hy_not_pre, hu_not_pG, hv_not_pG⟩ :
      ∃ (a₁ b₁ : V) (pG : G.Walk a₁ b₁) (hpG : pG.IsPath),
        pG.toSubgraph.edgeSet = (p₀.toSubgraph.map fS).edgeSet ∧
        ∃ (hx_supp : x ∈ pG.support),
          y ∉ (pG.takeUntil x hx_supp).support ∧
          u ∉ pG.support ∧ v ∉ pG.support := by
    let pF : G.Walk a₀.1 b₀.1 := p₀.map fS
    have hpF : pF.IsPath := hp₀.map (indHom_injective G _)
    have hpF_eq : pF.toSubgraph.edgeSet = (p₀.toSubgraph.map fS).edgeSet := by
      change (p₀.map fS).toSubgraph.edgeSet = _; rw [Walk.toSubgraph_map]
    have hxF : x ∈ pF.support := by
      change x ∈ (p₀.map fS).support; rw [Walk.support_map]; exact List.mem_map_of_mem hx_in
    have huF : u ∉ pF.support := by
      intro hm; change u ∈ (p₀.map fS).support at hm; rw [Walk.support_map, List.mem_map] at hm
      rcases hm with ⟨t, _, htu⟩; exact t.2.1 htu
    have hvF : v ∉ pF.support := by
      intro hm; change v ∈ (p₀.map fS).support at hm; rw [Walk.support_map, List.mem_map] at hm
      rcases hm with ⟨t, _, htv⟩; exact t.2.2 htv
    by_cases hy1 : y ∉ (pF.takeUntil x hxF).support
    · exact ⟨a₀.1, b₀.1, pF, hpF, hpF_eq, hxF, hy1, huF, hvF⟩
    · -- `y ∈ (pF.takeUntil x).support` -> so `y ∉ (pF.dropUntil x).support`! Use `pF.reverse`!
      push Not at hy1
      have hy_not_drop : y ∉ (pF.dropUntil x hxF).support := by
        intro hy2
        have hnodup := hpF.support_nodup
        rw [← pF.take_spec hxF, Walk.support_append, List.nodup_append] at hnodup
        cases hd : (pF.dropUntil x hxF).support with
        | nil => rw [hd] at hy2; cases hy2
        | cons h t =>
          have hh : h = x := by
            have h1 := Walk.head_support (pF.dropUntil x hxF); simp [hd] at h1; exact h1
          rw [hd, List.mem_cons] at hy2
          rcases hy2 with rfl | ht
          · exact hxy hh.symm
          · exact hnodup.2.2 y hy1 y (by rw [hd, List.tail_cons]; exact ht) rfl
      -- Construct `pR = (pF.dropUntil x hxF).reverse.append (pF.takeUntil x hxF).reverse` = `pF.reverse`!
      have hxR : x ∈ pF.reverse.support := by rw [Walk.support_reverse, List.mem_reverse]; exact hxF
      have hpR_eq : pF.reverse.toSubgraph.edgeSet = (p₀.toSubgraph.map fS).edgeSet := by
        rw [Walk.toSubgraph_reverse, hpF_eq]
      have huR : u ∉ pF.reverse.support := by rwa [Walk.support_reverse, List.mem_reverse]
      have hvR : v ∉ pF.reverse.support := by rwa [Walk.support_reverse, List.mem_reverse]
      -- Show `pF.reverse.takeUntil x hxR` has the same support as `(pF.dropUntil x hxF).reverse`!
      have hy_not_Rpre : y ∉ (pF.reverse.takeUntil x hxR).support := by
        intro hyR
        have hsub : (pF.reverse.takeUntil x hxR).support ⊆ (pF.dropUntil x hxF).reverse.support := by
          -- Both start at `b₀.1` and stop at the unique occurrence of `x` in `pF.reverse`!
          have hcat : pF.reverse = (pF.dropUntil x hxF).reverse.append (pF.takeUntil x hxF).reverse := by
            conv_lhs => rw [← pF.take_spec hxF, Walk.reverse_append]
          have hx_in_d : x ∈ (pF.dropUntil x hxF).reverse.support := by
            rw [Walk.support_reverse, List.mem_reverse]; exact Walk.start_mem_support _
          -- Every vertex of `pF.reverse.takeUntil x` appears before or at `x` in `pF.reverse`;
          -- if it were in `(pF.takeUntil x).reverse.support.tail`, it would follow `x`!
          intro z hz
          have hz_rev : z ∈ pF.reverse.support := Walk.support_takeUntil_subset_support _ hxR hz
          rw [hcat, Walk.support_append, List.mem_append] at hz_rev
          rcases hz_rev with h1 | h2
          · exact h1
          · -- Show `z` cannot be in `(pF.takeUntil x).reverse.support.tail` because `pF.reverse` is nodup and `x` separates them!
            exfalso
            have hnodup := hpF.reverse.support_nodup
            have htake_append : ∀ {w₁ w₂ w₃ : V} (q₁ : G.Walk w₁ w₂) (q₂ : G.Walk w₂ w₃)
                (hq : (q₁.append q₂).IsPath) (hw₂ : w₂ ∈ (q₁.append q₂).support),
                (q₁.append q₂).takeUntil w₂ hw₂ = q₁ := by
              intro w₁ w₂ w₃ q₁ q₂
              induction q₁ with
              | nil => intro _ _; simp
              | @cons a b c hadj q₁' ih =>
                intro hq hw₂
                have hiff := (Walk.cons_isPath_iff hadj (q₁'.append q₂)).mp hq
                have hac : a ≠ c := by
                  intro h; apply hiff.2
                  rw [h, Walk.support_append]
                  exact List.mem_append_left _ (Walk.end_mem_support q₁')
                change (Walk.cons hadj (q₁'.append q₂)).takeUntil c hw₂ = Walk.cons hadj q₁'
                rw [Walk.takeUntil_cons (by rw [Walk.support_append]; exact List.mem_append_left _ (Walk.end_mem_support q₁')) hac]
                congr 1
                exact ih q₂ hiff.1 _
            have hEq := htake_append (pF.dropUntil x hxF).reverse (pF.takeUntil x hxF).reverse
              (hcat ▸ hpF.reverse) (hcat ▸ hxR)
            -- Transfer `z ∈ (pF.reverse.takeUntil x hxR).support` across `hcat`!
            have hEq_supp : (pF.reverse.takeUntil x hxR).support = (pF.dropUntil x hxF).reverse.support := by
              have h1 : ∀ {w : G.Walk b₀.1 a₀.1} (hw : x ∈ w.support) (hweq : w = (pF.dropUntil x hxF).reverse.append (pF.takeUntil x hxF).reverse),
                  (w.takeUntil x hw).support = (pF.dropUntil x hxF).reverse.support := by
                intro w hw hweq; subst hweq; rw [hEq]
              exact h1 hxR hcat
            rw [hEq_supp] at hz
            rw [hcat, Walk.support_append, List.nodup_append] at hnodup
            exact hnodup.2.2 z hz z h2 rfl
        have hy_d := hsub hyR
        rw [Walk.support_reverse, List.mem_reverse] at hy_d
        exact hy_not_drop hy_d
      exact ⟨b₀.1, a₀.1, pF.reverse, hpF.reverse, hpR_eq, hxR, hy_not_Rpre, huR, hvR⟩
  -- Now split `pG` at `x`: `p1 (a₁ → x)` avoids `u, v, y`; `p2 (x → b₁)` avoids `u, v`!
  obtain ⟨hp1, hp2, hdisj12, hunion12⟩ := path_split_at_vertex pG hpG hx_supp
  have hu_not_1 : u ∉ (pG.takeUntil x hx_supp).support := fun hm =>
    hu_not_pG (Walk.support_takeUntil_subset_support pG hx_supp hm)
  have hv_not_1 : v ∉ (pG.takeUntil x hx_supp).support := fun hm =>
    hv_not_pG (Walk.support_takeUntil_subset_support pG hx_supp hm)
  have hv_not_2 : v ∉ (pG.dropUntil x hx_supp).support := fun hm =>
    hv_not_pG (Walk.support_dropUntil_subset_support pG hx_supp hm)
  -- Build `q₁ := p1 → u → y → v` (covers `p1` + `{xu, uy, yv}`) and `q₂ := v → x → p2` (covers `p2` + `{vx}`)!
  obtain ⟨hq1a, _, hq1a_e⟩ := extend_path_by_fresh_vertex _ hp1 hux.symm hu_not_1
  have hy_not_1u : y ∉ ((pG.takeUntil x hx_supp).concat hux.symm).support := by
    rw [Walk.support_concat, List.mem_append, List.mem_singleton]
    rintro (hm | rfl); exact hy_not_pre hm; exact huy.ne rfl
  obtain ⟨hq1b, _, hq1b_e⟩ := extend_path_by_fresh_vertex _ hq1a huy hy_not_1u
  have hv_not_1uy : v ∉ (((pG.takeUntil x hx_supp).concat hux.symm).concat huy).support := by
    rw [Walk.support_concat, Walk.support_concat, List.mem_append, List.mem_append,
      List.mem_singleton, List.mem_singleton]
    rintro ((hm | rfl) | rfl)
    · exact hv_not_1 hm
    · exact huv_ne rfl
    · exact hvy.ne rfl
  obtain ⟨hq1_path, _, hq1_e⟩ := extend_path_by_fresh_vertex _ hq1b hvy.symm hv_not_1uy
  let q₁ := (((pG.takeUntil x hx_supp).concat hux.symm).concat huy).concat hvy.symm
  let q₂ := Walk.cons hvx (pG.dropUntil x hx_supp)
  have hq2_path : q₂.IsPath := (Walk.cons_isPath_iff hvx _).mpr ⟨hp2, hv_not_2⟩
  have hq1_edges : q₁.toSubgraph.edgeSet =
      insert s(y, v) (insert s(u, y) (insert s(x, u) (pG.takeUntil x hx_supp).toSubgraph.edgeSet)) := by
    rw [hq1_e, hq1b_e, hq1a_e]
  have hq2_edges : q₂.toSubgraph.edgeSet = insert s(v, x) (pG.dropUntil x hx_supp).toSubgraph.edgeSet := by
    ext e; simp only [q₂, Walk.mem_edges_toSubgraph, Walk.edges_cons, List.mem_cons, Set.mem_insert_iff]
  have h1_in : ∀ e ∈ (pG.takeUntil x hx_supp).toSubgraph.edgeSet, u ∉ e ∧ v ∉ e := by
    intro e he
    have he' : e ∈ (p₀.toSubgraph.map fS).edgeSet := by rw [← hpG_eq, ← hunion12]; exact Or.inl he
    rw [Subgraph.edgeSet_map] at he'; rcases he' with ⟨e', he', rfl⟩
    exact hS_edges _ ⟨e', by rw [← hDS.2]; exact Set.mem_biUnion hH₀D he', rfl⟩
  have h2_in : ∀ e ∈ (pG.dropUntil x hx_supp).toSubgraph.edgeSet, u ∉ e ∧ v ∉ e := by
    intro e he
    have he' : e ∈ (p₀.toSubgraph.map fS).edgeSet := by rw [← hpG_eq, ← hunion12]; exact Or.inr he
    rw [Subgraph.edgeSet_map] at he'; rcases he' with ⟨e', he', rfl⟩
    exact hS_edges _ ⟨e', by rw [← hDS.2]; exact Set.mem_biUnion hH₀D he', rfl⟩
  have hdisj_q12 : Disjoint q₁.toSubgraph.edgeSet q₂.toSubgraph.edgeSet := by
    rw [hq1_edges, hq2_edges, Set.disjoint_insert_left, Set.disjoint_insert_left,
      Set.disjoint_insert_left, Set.disjoint_insert_right]
    have hyv_ne : s(y, v) ≠ s(v, x) := by
      intro h; simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at h
      rcases h with ⟨h1, _⟩ | ⟨h1, _⟩; exact hvy.ne.symm h1; exact hxy h1.symm
    have huy_ne : s(u, y) ≠ s(v, x) := by
      intro h; simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at h
      rcases h with ⟨h1, _⟩ | ⟨_, h2⟩; exact huv_ne h1; exact hvy.ne.symm h2
    have hxu_ne : s(x, u) ≠ s(v, x) := by
      intro h; simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at h
      rcases h with ⟨h1, _⟩ | ⟨_, h2⟩; exact hvx.ne.symm h1; exact huv_ne h2
    refine ⟨?_, ?_, ?_, ?_, hdisj12⟩
    · rw [Set.mem_insert_iff, not_or]; exact ⟨hyv_ne, fun hm => (h2_in _ hm).2 (Sym2.mem_mk_right y v)⟩
    · rw [Set.mem_insert_iff, not_or]; exact ⟨huy_ne, fun hm => (h2_in _ hm).1 (Sym2.mem_mk_left u y)⟩
    · rw [Set.mem_insert_iff, not_or]; exact ⟨hxu_ne, fun hm => (h2_in _ hm).1 (Sym2.mem_mk_right x u)⟩
    · exact fun hm => (h1_in _ hm).2 (Sym2.mem_mk_left v x)
  have hcov_q12 : q₁.toSubgraph.edgeSet ∪ q₂.toSubgraph.edgeSet =
      (p₀.toSubgraph.map fS).edgeSet ∪ (G.edgeSet \ (Sym2.map Subtype.val '' (G.induce {w : V | w ≠ u ∧ w ≠ v}).edgeSet)) := by
    rw [hq1_edges, hq2_edges, ← hpG_eq, ← hunion12, houtside]
    ext e
    simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ((rfl | rfl | rfl | h1) | (rfl | h2))
      · exact Or.inr (Or.inr (Or.inr (Or.inr Sym2.eq_swap)))
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl (Or.inl h1)
      · exact Or.inr (Or.inr (Or.inr (Or.inl Sym2.eq_swap)))
      · exact Or.inl (Or.inr h2)
    · rintro ((h1 | h2) | (rfl | rfl | rfl | rfl))
      · exact Or.inl (Or.inr (Or.inr (Or.inr h1)))
      · exact Or.inr (Or.inr h2)
      · exact Or.inl (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inl (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inl Sym2.eq_swap)
      · exact Or.inl (Or.inl Sym2.eq_swap)
  exact replace_path_by_two_in_induce hPS hDS hH₀D q₁ q₂ hq1_path hq2_path hdisj_q12 hcov_q12

/-- **Degree-2 False Twins Elimination (`min_ce_no_deg2_false_twins`):**
In ANY vertex-minimal counterexample `G`, no two non-adjacent degree-2 vertices `u ≠ v` share
the exact same two neighbors (`G.neighborSet u = G.neighborSet v`)! -/
theorem min_ce_no_deg2_false_twins {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hmin : IsVertexMinimalCE G)
    {u v : V} (huv_ne : u ≠ v) (huv_nadj : ¬ G.Adj u v)
    (hu2 : G.degree u = 2) (hv2 : G.degree v = 2)
    (htwins : G.neighborSet u = G.neighborSet v) : False := by
  classical
  obtain ⟨x, y, hxy, hux, huy, hu_nbr⟩ := degree_eq_two_iff_exists_pair hu2
  have hvx : G.Adj v x := by
    have : x ∈ G.neighborSet v := htwins ▸ hux; exact this
  have hvy : G.Adj v y := by
    have : y ∈ G.neighborSet v := htwins ▸ huy; exact this
  have hv_nbr : ∀ w, G.Adj v w → w = x ∨ w = y := fun w hw =>
    hu_nbr w (by have : w ∈ G.neighborSet u := htwins.symm ▸ hw; exact this)
  let S : Set V := {w : V | w ≠ u ∧ w ≠ v}
  have hxS : x ∈ S := ⟨hux.ne.symm, hvx.ne.symm⟩
  have hyS : y ∈ S := ⟨huy.ne.symm, hvy.ne.symm⟩
  have hS_card : Fintype.card S + 2 = Fintype.card V := card_induce_compl_pair huv_ne
  have hS_ge2 : 2 ≤ Fintype.card S :=
    Fintype.one_lt_card_iff.mpr ⟨(⟨x, hxS⟩ : S), (⟨y, hyS⟩ : S), fun h => hxy (congrArg Subtype.val h)⟩
  have hS_edges : ∀ e : Sym2 V, e ∈ Sym2.map Subtype.val '' (G.induce S).edgeSet ↔
      e ∈ G.edgeSet ∧ u ∉ e ∧ v ∉ e := by
    intro e
    induction e using Sym2.ind with | _ a b =>
    simp only [Set.mem_image, SimpleGraph.mem_edgeSet, Sym2.mem_iff, not_or]
    constructor
    · rintro ⟨e', he', hmap⟩
      induction e' using Sym2.ind with | _ a' b' =>
      simp only [SimpleGraph.mem_edgeSet] at he'
      simp only [Sym2.map_mk, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at hmap
      rcases hmap with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨he', ⟨a'.2.1.symm, b'.2.1.symm⟩, ⟨a'.2.2.symm, b'.2.2.symm⟩⟩
      · exact ⟨he'.symm, ⟨b'.2.1.symm, a'.2.1.symm⟩, ⟨b'.2.2.symm, a'.2.2.symm⟩⟩
    · rintro ⟨hab, ⟨hua, hub⟩, ⟨hva, hvb⟩⟩
      exact ⟨s(⟨a, Ne.symm hua, Ne.symm hva⟩, ⟨b, Ne.symm hub, Ne.symm hvb⟩), hab, rfl⟩
  have houtside : G.edgeSet \ (Sym2.map Subtype.val '' (G.induce S).edgeSet) =
      {s(x, u), s(u, y), s(x, v), s(v, y)} := by
    ext e
    rw [Set.mem_sdiff, hS_edges]
    induction e using Sym2.ind with | _ a b =>
    simp only [SimpleGraph.mem_edgeSet, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hab, hnot⟩
      have huv_in : u ∈ s(a, b) ∨ v ∈ s(a, b) := by
        by_contra hno; push Not at hno; exact hnot ⟨hab, hno.1, hno.2⟩
      simp only [Sym2.mem_iff] at huv_in
      rcases huv_in with (rfl | rfl) | (rfl | rfl)
      · rcases hu_nbr b hab with rfl | rfl
        · exact Or.inl Sym2.eq_swap
        · exact Or.inr (Or.inl rfl)
      · rcases hu_nbr a hab.symm with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inl Sym2.eq_swap)
      · rcases hv_nbr b hab with rfl | rfl
        · exact Or.inr (Or.inr (Or.inl Sym2.eq_swap))
        · exact Or.inr (Or.inr (Or.inr rfl))
      · rcases hv_nbr a hab.symm with rfl | rfl
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inr (Or.inr Sym2.eq_swap))
    · rintro (heq | heq | heq | heq)
      · refine ⟨show s(a, b) ∈ G.edgeSet by rw [heq]; exact hux.symm, ?_⟩
        intro h; have := h.2.1; rw [heq] at this; exact this (Sym2.mem_mk_right x u)
      · refine ⟨show s(a, b) ∈ G.edgeSet by rw [heq]; exact huy, ?_⟩
        intro h; have := h.2.1; rw [heq] at this; exact this (Sym2.mem_mk_left u y)
      · refine ⟨show s(a, b) ∈ G.edgeSet by rw [heq]; exact hvx.symm, ?_⟩
        intro h; have := h.2.2; rw [heq] at this; exact this (Sym2.mem_mk_right x v)
      · refine ⟨show s(a, b) ∈ G.edgeSet by rw [heq]; exact hvy, ?_⟩
        intro h; have := h.2.2; rw [heq] at this; exact this (Sym2.mem_mk_left v y)
  -- Case 1: `G.induce S` is connected!
  by_cases hS_conn : (G.induce S).Connected
  · obtain ⟨DS, hPS, hDS, hCS⟩ := hmin.smaller (by omega : Fintype.card S < Fintype.card V) hS_conn
    -- Since `|S| ≥ 2` and `G.induce S` is connected, `⟨x, hxS⟩` has an incident edge in `G.induce S`!
    obtain ⟨z₀, hz₀⟩ : ∃ z₀ : S, (G.induce S).Adj ⟨x, hxS⟩ z₀ := by
      obtain ⟨w⟩ := hS_conn ⟨x, hxS⟩ ⟨y, hyS⟩
      cases w with
      | nil => exact absurd rfl hxy
      | cons hadj _ => exact ⟨_, hadj⟩
    have he_in : s(⟨x, hxS⟩, z₀) ∈ ⋃ K ∈ DS, K.edgeSet := by rw [hDS.2]; exact hz₀
    simp only [Set.mem_iUnion, exists_prop] at he_in
    rcases he_in with ⟨H₀, hH₀D, heH₀⟩
    rcases hPS H₀ hH₀D with ⟨a₀, b₀, p₀, hp₀, rfl⟩
    have hx_in : (⟨x, hxS⟩ : S) ∈ p₀.support :=
      Walk.fst_mem_support_of_mem_edges p₀ ((Walk.mem_edges_toSubgraph p₀).mp heH₀)
    have hG := false_twins_absorb_at_path huv_ne hxy hux huy hvx hvy rfl hxS houtside DS hPS hDS p₀ hp₀ hH₀D hx_in
    exact hmin.2.1 (HasPathDecomp.mono hG (by omega))
  · -- Case 2: `G.induce S` is disconnected -> splits into `C₁ ∋ x` and `C₂ ∋ y`!
    have hattach : ∀ a ∈ S, (G.Adj a u ∨ G.Adj a v) → a = x ∨ a = y := by
      intro a _ hadj
      rcases hadj with hau | hav
      · exact hu_nbr a hau.symm
      · exact hv_nbr a hav.symm
    obtain ⟨C₁, C₂, hCdisj, hCunion₀, hxC₁, hyC₂, hCno, hC₁_conn, hC₂_conn⟩ :=
      two_comp_split_of_compl_pair hmin.1 (S := S) rfl hxS hyS hattach hS_conn
    have hCunion : C₁ ∪ C₂ = S := hCunion₀
    have hC_sum : Fintype.card C₁ + Fintype.card C₂ = Fintype.card S := by
      have heqv : (C₁ ⊕ C₂) ≃ S :=
        { toFun := fun z => match z with
            | Sum.inl a => ⟨a.1, hCunion ▸ Or.inl a.2⟩
            | Sum.inr b => ⟨b.1, hCunion ▸ Or.inr b.2⟩
          invFun := fun s =>
            if hs : s.1 ∈ C₁ then Sum.inl ⟨s.1, hs⟩
            else Sum.inr ⟨s.1, ((Set.ext_iff.mp hCunion s.1).mpr s.2).resolve_left hs⟩
          left_inv := by
            rintro (⟨a, ha⟩ | ⟨b, hb⟩)
            · simp [ha]
            · have hb1 : b ∉ C₁ := fun h => Set.disjoint_left.mp hCdisj h hb; simp [hb1]
          right_inv := by intro s; by_cases hs : s.1 ∈ C₁ <;> simp [hs] }
      rw [← Fintype.card_sum, Fintype.card_congr heqv]
    have hC₁_pos : 1 ≤ Fintype.card C₁ := Fintype.card_pos_iff.mpr ⟨⟨x, hxC₁⟩⟩
    have hC₂_pos : 1 ≤ Fintype.card C₂ := Fintype.card_pos_iff.mpr ⟨⟨y, hyC₂⟩⟩
    -- Helper: combine `DS₁` (on `C₁`) and `DS₂` (on `C₂`) into a decomposition of `G.induce S`!
    have hcombS : ∀ (D₁ : Finset (G.induce C₁).Subgraph) (D₂ : Finset (G.induce C₂).Subgraph),
        (∀ K ∈ D₁, Erdos583.IsPathSubgraph K) → IsDecomposition (G.induce C₁) D₁ →
        (∀ K ∈ D₂, Erdos583.IsPathSubgraph K) → IsDecomposition (G.induce C₂) D₂ →
        ∃ DS : Finset (G.induce S).Subgraph,
          (∀ K ∈ DS, Erdos583.IsPathSubgraph K) ∧ IsDecomposition (G.induce S) DS ∧
          DS.card ≤ D₁.card + D₂.card := by
      intro D₁ D₂ hP₁ hD₁ hP₂ hD₂
      let f₁ : G.induce C₁ →g G.induce S := ⟨fun a => ⟨a.1, hCunion ▸ Or.inl a.2⟩, fun h => h⟩
      let f₂ : G.induce C₂ →g G.induce S := ⟨fun b => ⟨b.1, hCunion ▸ Or.inr b.2⟩, fun h => h⟩
      have hf₁ : Function.Injective f₁ := fun a b h => Subtype.ext (congrArg (Subtype.val : S → V) h)
      have hf₂ : Function.Injective f₂ := fun a b h => Subtype.ext (congrArg (Subtype.val : S → V) h)
      let D₁' := D₁.image (Subgraph.map f₁)
      let D₂' := D₂.image (Subgraph.map f₂)
      have hdisj₁₂ : ∀ K₁ ∈ D₁, ∀ K₂ ∈ D₂, Disjoint (K₁.map f₁).edgeSet (K₂.map f₂).edgeSet := by
        intro K₁ _ K₂ _
        rw [Set.disjoint_left]
        intro e he₁ he₂
        rw [Subgraph.edgeSet_map] at he₁ he₂
        rcases he₁ with ⟨e₁, _, rfl⟩
        rcases he₂ with ⟨e₂, _, heq⟩
        induction e₁ using Sym2.ind with | _ a₁ b₁ =>
        induction e₂ using Sym2.ind with | _ a₂ b₂ =>
        simp only [Sym2.map_mk, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at heq
        rcases heq with ⟨h, _⟩ | ⟨h, _⟩
        · have hv : a₂.1 = a₁.1 := congrArg (Subtype.val : S → V) h
          exact Set.disjoint_left.mp hCdisj a₁.2 (hv ▸ a₂.2)
        · have hv : a₂.1 = b₁.1 := congrArg (Subtype.val : S → V) h
          exact Set.disjoint_left.mp hCdisj b₁.2 (hv ▸ a₂.2)
      refine ⟨D₁' ∪ D₂', ?_, ⟨?_, ?_⟩, ?_⟩
      · intro H hH
        rcases Finset.mem_union.mp hH with h1 | h2
        · rcases Finset.mem_image.mp h1 with ⟨K, hK, rfl⟩
          exact IsPathSubgraph.map_of_injective f₁ hf₁ (hP₁ K hK)
        · rcases Finset.mem_image.mp h2 with ⟨K, hK, rfl⟩
          exact IsPathSubgraph.map_of_injective f₂ hf₂ (hP₂ K hK)
      · intro H₁ h1 H₂ h2 hne
        simp only [Finset.mem_coe, Finset.mem_union, D₁', D₂', Finset.mem_image] at h1 h2
        rcases h1 with ⟨K₁, hK₁, rfl⟩ | ⟨K₁, hK₁, rfl⟩ <;>
        rcases h2 with ⟨K₂, hK₂, rfl⟩ | ⟨K₂, hK₂, rfl⟩
        · change Disjoint (K₁.map f₁).edgeSet (K₂.map f₁).edgeSet
          rw [Subgraph.edgeSet_map, Subgraph.edgeSet_map]
          exact Set.disjoint_image_of_injective (sym2_map_injective hf₁)
            (hD₁.1 hK₁ hK₂ (fun h => hne (by subst h; rfl)))
        · exact hdisj₁₂ K₁ hK₁ K₂ hK₂
        · exact (hdisj₁₂ K₂ hK₂ K₁ hK₁).symm
        · change Disjoint (K₁.map f₂).edgeSet (K₂.map f₂).edgeSet
          rw [Subgraph.edgeSet_map, Subgraph.edgeSet_map]
          exact Set.disjoint_image_of_injective (sym2_map_injective hf₂)
            (hD₂.1 hK₁ hK₂ (fun h => hne (by subst h; rfl)))
      · ext e
        induction e using Sym2.ind with | _ a b =>
        simp only [Set.mem_iUnion, Finset.mem_union, D₁', D₂', Finset.mem_image, exists_prop,
          SimpleGraph.mem_edgeSet]
        constructor
        · rintro ⟨H, ⟨K, hK, rfl⟩ | ⟨K, hK, rfl⟩, heH⟩
          · rw [Subgraph.edgeSet_map] at heH; rcases heH with ⟨e', he', heq⟩
            have : e' ∈ (G.induce C₁).edgeSet := by rw [← hD₁.2]; exact Set.mem_biUnion hK he'
            show s(a, b) ∈ (G.induce S).edgeSet; rw [← heq]
            induction e' using Sym2.ind with | _ x' y' => exact this
          · rw [Subgraph.edgeSet_map] at heH; rcases heH with ⟨e', he', heq⟩
            have : e' ∈ (G.induce C₂).edgeSet := by rw [← hD₂.2]; exact Set.mem_biUnion hK he'
            show s(a, b) ∈ (G.induce S).edgeSet; rw [← heq]
            induction e' using Sym2.ind with | _ x' y' => exact this
        · intro hab
          have ha : a.1 ∈ C₁ ∨ a.1 ∈ C₂ := (Set.ext_iff.mp hCunion a.1).mpr a.2
          have hb : b.1 ∈ C₁ ∨ b.1 ∈ C₂ := (Set.ext_iff.mp hCunion b.1).mpr b.2
          rcases ha with ha1 | ha2 <;> rcases hb with hb1 | hb2
          · have he1 : s(⟨a.1, ha1⟩, ⟨b.1, hb1⟩) ∈ ⋃ K ∈ D₁, K.edgeSet := by rw [hD₁.2]; exact hab
            simp only [Set.mem_iUnion, exists_prop] at he1
            rcases he1 with ⟨K, hKD, heK⟩
            exact ⟨K.map f₁, Or.inl ⟨K, hKD, rfl⟩, by rw [Subgraph.edgeSet_map]; exact ⟨_, heK, rfl⟩⟩
          · exact absurd hab (hCno a.1 ha1 b.1 hb2)
          · exact absurd hab.symm (hCno b.1 hb1 a.1 ha2)
          · have he2 : s(⟨a.1, ha2⟩, ⟨b.1, hb2⟩) ∈ ⋃ K ∈ D₂, K.edgeSet := by rw [hD₂.2]; exact hab
            simp only [Set.mem_iUnion, exists_prop] at he2
            rcases he2 with ⟨K, hKD, heK⟩
            exact ⟨K.map f₂, Or.inr ⟨K, hKD, rfl⟩, by rw [Subgraph.edgeSet_map]; exact ⟨_, heK, rfl⟩⟩
      · have h1 := Finset.card_union_le D₁' D₂'
        have h2 : D₁'.card ≤ D₁.card := Finset.card_image_le
        have h3 : D₂'.card ≤ D₂.card := Finset.card_image_le
        omega
    -- Check parities of `|C₁|` and `|C₂|`!
    rcases Nat.even_or_odd (Fintype.card C₁) with ⟨a, ha⟩ | ho1 <;>
    rcases Nat.even_or_odd (Fintype.card C₂) with ⟨b, hb⟩ | ho2
    · -- Both EVEN (`|C₁| = 2a ≥ 2`, `|C₂| = 2b ≥ 2`): `x` has an incident edge in `C₁`!
      -- Apply `false_twins_absorb_at_path` to the combined `DS` of `G.induce S` (`DS.card ≤ a + b`),
      -- yielding `a + b + 1 = (2a + 2b + 2 + 1) / 2 = (n + 1) / 2`!!
      obtain ⟨D₁, hP₁, hD₁, hC₁⟩ := hmin.smaller (by omega : Fintype.card C₁ < Fintype.card V) hC₁_conn
      obtain ⟨D₂, hP₂, hD₂, hC₂⟩ := hmin.smaller (by omega : Fintype.card C₂ < Fintype.card V) hC₂_conn
      obtain ⟨DS, hPS, hDS, hCS⟩ := hcombS D₁ D₂ hP₁ hD₁ hP₂ hD₂
      have hC₁_ge2 : 2 ≤ Fintype.card C₁ := by omega
      obtain ⟨z₀, hz₀⟩ : ∃ z₀ : S, (G.induce S).Adj ⟨x, hxS⟩ z₀ := by
        have hne : ∃ c : C₁, c ≠ ⟨x, hxC₁⟩ := by
          by_contra hall; push Not at hall
          have : Fintype.card C₁ ≤ 1 := Fintype.card_le_one_iff_subsingleton.mpr ⟨fun p q => by rw [hall p, hall q]⟩
          omega
        rcases hne with ⟨c, hc⟩
        obtain ⟨w⟩ := hC₁_conn ⟨x, hxC₁⟩ c
        cases w with
        | nil => exact absurd rfl hc.symm
        | cons hadj _ => exact ⟨⟨_, hCunion ▸ Or.inl (by exact Subtype.prop _)⟩, hadj⟩
      have he_in : s(⟨x, hxS⟩, z₀) ∈ ⋃ K ∈ DS, K.edgeSet := by rw [hDS.2]; exact hz₀
      simp only [Set.mem_iUnion, exists_prop] at he_in
      rcases he_in with ⟨H₀, hH₀D, heH₀⟩
      rcases hPS H₀ hH₀D with ⟨a₀, b₀, p₀, hp₀, rfl⟩
      have hx_in : (⟨x, hxS⟩ : S) ∈ p₀.support :=
        Walk.fst_mem_support_of_mem_edges p₀ ((Walk.mem_edges_toSubgraph p₀).mp heH₀)
      have hG := false_twins_absorb_at_path huv_ne hxy hux huy hvx hvy rfl hxS houtside DS hPS hDS p₀ hp₀ hH₀D hx_in
      exact hmin.2.1 (HasPathDecomp.mono hG (by omega))
    · -- `|C₁| = 2a ≥ 2` EVEN, `|C₂| = 2b + 1` ODD: exact same split at `x ∈ C₁`!
      -- `DS.card ≤ a + (b + 1)` -> `DS.card + 1 ≤ a + b + 2 = (2a + 2b + 3 + 1) / 2 = (n + 1) / 2`!
      obtain ⟨D₁, hP₁, hD₁, hC₁⟩ := hmin.smaller (by omega : Fintype.card C₁ < Fintype.card V) hC₁_conn
      obtain ⟨D₂, hP₂, hD₂, hC₂⟩ := hmin.smaller (by omega : Fintype.card C₂ < Fintype.card V) hC₂_conn
      obtain ⟨DS, hPS, hDS, hCS⟩ := hcombS D₁ D₂ hP₁ hD₁ hP₂ hD₂
      have hC₁_ge2 : 2 ≤ Fintype.card C₁ := by omega
      obtain ⟨z₀, hz₀⟩ : ∃ z₀ : S, (G.induce S).Adj ⟨x, hxS⟩ z₀ := by
        have hne : ∃ c : C₁, c ≠ ⟨x, hxC₁⟩ := by
          by_contra hall; push Not at hall
          have : Fintype.card C₁ ≤ 1 := Fintype.card_le_one_iff_subsingleton.mpr ⟨fun p q => by rw [hall p, hall q]⟩
          omega
        rcases hne with ⟨c, hc⟩
        obtain ⟨w⟩ := hC₁_conn ⟨x, hxC₁⟩ c
        cases w with
        | nil => exact absurd rfl hc.symm
        | cons hadj _ => exact ⟨⟨_, hCunion ▸ Or.inl (by exact Subtype.prop _)⟩, hadj⟩
      have he_in : s(⟨x, hxS⟩, z₀) ∈ ⋃ K ∈ DS, K.edgeSet := by rw [hDS.2]; exact hz₀
      simp only [Set.mem_iUnion, exists_prop] at he_in
      rcases he_in with ⟨H₀, hH₀D, heH₀⟩
      rcases hPS H₀ hH₀D with ⟨a₀, b₀, p₀, hp₀, rfl⟩
      have hx_in : (⟨x, hxS⟩ : S) ∈ p₀.support :=
        Walk.fst_mem_support_of_mem_edges p₀ ((Walk.mem_edges_toSubgraph p₀).mp heH₀)
      have hG := false_twins_absorb_at_path huv_ne hxy hux huy hvx hvy rfl hxS houtside DS hPS hDS p₀ hp₀ hH₀D hx_in
      rcases ho2 with ⟨b, hb⟩
      exact hmin.2.1 (HasPathDecomp.mono hG (by omega))
    · -- `|C₁| = 2a + 1` ODD, `|C₂| = 2b ≥ 2` EVEN: symmetric split at `y ∈ C₂`!
      obtain ⟨D₁, hP₁, hD₁, hC₁⟩ := hmin.smaller (by omega : Fintype.card C₁ < Fintype.card V) hC₁_conn
      obtain ⟨D₂, hP₂, hD₂, hC₂⟩ := hmin.smaller (by omega : Fintype.card C₂ < Fintype.card V) hC₂_conn
      obtain ⟨DS, hPS, hDS, hCS⟩ := hcombS D₁ D₂ hP₁ hD₁ hP₂ hD₂
      have hC₂_ge2 : 2 ≤ Fintype.card C₂ := by omega
      obtain ⟨z₀, hz₀⟩ : ∃ z₀ : S, (G.induce S).Adj ⟨y, hyS⟩ z₀ := by
        have hne : ∃ c : C₂, c ≠ ⟨y, hyC₂⟩ := by
          by_contra hall; push Not at hall
          have : Fintype.card C₂ ≤ 1 := Fintype.card_le_one_iff_subsingleton.mpr ⟨fun p q => by rw [hall p, hall q]⟩
          omega
        rcases hne with ⟨c, hc⟩
        obtain ⟨w⟩ := hC₂_conn ⟨y, hyC₂⟩ c
        cases w with
        | nil => exact absurd rfl hc.symm
        | cons hadj _ => exact ⟨⟨_, hCunion ▸ Or.inr (by exact Subtype.prop _)⟩, hadj⟩
      have he_in : s(⟨y, hyS⟩, z₀) ∈ ⋃ K ∈ DS, K.edgeSet := by rw [hDS.2]; exact hz₀
      simp only [Set.mem_iUnion, exists_prop] at he_in
      rcases he_in with ⟨H₀, hH₀D, heH₀⟩
      rcases hPS H₀ hH₀D with ⟨a₀, b₀, p₀, hp₀, rfl⟩
      have hy_in : (⟨y, hyS⟩ : S) ∈ p₀.support :=
        Walk.fst_mem_support_of_mem_edges p₀ ((Walk.mem_edges_toSubgraph p₀).mp heH₀)
      have houtside' : G.edgeSet \ (Sym2.map Subtype.val '' (G.induce S).edgeSet) =
          {s(y, u), s(u, x), s(y, v), s(v, x)} := by
        rw [houtside]; ext e; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
        constructor
        · rintro (rfl | rfl | rfl | rfl)
          · exact Or.inr (Or.inl Sym2.eq_swap)
          · exact Or.inl Sym2.eq_swap
          · exact Or.inr (Or.inr (Or.inr Sym2.eq_swap))
          · exact Or.inr (Or.inr (Or.inl Sym2.eq_swap))
        · rintro (rfl | rfl | rfl | rfl)
          · exact Or.inr (Or.inl Sym2.eq_swap)
          · exact Or.inl Sym2.eq_swap
          · exact Or.inr (Or.inr (Or.inr Sym2.eq_swap))
          · exact Or.inr (Or.inr (Or.inl Sym2.eq_swap))
      have hG := false_twins_absorb_at_path huv_ne hxy.symm huy hux hvy hvx rfl hyS houtside' DS hPS hDS p₀ hp₀ hH₀D hy_in
      rcases ho1 with ⟨a, ha⟩
      exact hmin.2.1 (HasPathDecomp.mono hG (by omega))
    · -- Both `|C₁| = 2a + 1` and `|C₂| = 2b + 1` ODD!
      -- Put `A = C₁ ∪ {u}` (`|A| = 2a + 2 < n`, `u` is a leaf!) and `B = C₂ ∪ {v}` (`|B| = 2b + 2 < n`, `v` is a leaf!).
      -- Decompose `A` in `≤ a + 1` paths (`p₁` ends at `u`), extend `p₁` by `s(u, y)` (fresh `y ∈ B`!).
      -- Decompose `B` in `≤ b + 1` paths (`p₂` ends at `v`), extend `p₂` by `s(v, x)` (fresh `x ∈ A`!).
      -- Total: `(a + 1) + (b + 1) = a + b + 2 = (2a + 2b + 4 + 1) / 2 = (n + 1) / 2`!!
      let A : Set V := C₁ ∪ {u}
      let B : Set V := C₂ ∪ {v}
      have hu_nC₁ : u ∉ C₁ := fun h => (hCunion ▸ Or.inl h : u ∈ S).1 rfl
      have hv_nC₂ : v ∉ C₂ := fun h => (hCunion ▸ Or.inr h : v ∈ S).2 rfl
      have hu_nC₂ : u ∉ C₂ := fun h => (hCunion ▸ Or.inr h : u ∈ S).1 rfl
      have hv_nC₁ : v ∉ C₁ := fun h => (hCunion ▸ Or.inl h : v ∈ S).2 rfl
      have hAB_disj : Disjoint A B := by
        rw [Set.disjoint_left]
        rintro w (h1 | rfl) (h2 | rfl)
        · exact Set.disjoint_left.mp hCdisj h1 h2
        · exact hv_nC₁ h1
        · exact hu_nC₂ h2
        · exact huv_ne rfl
      have hAB_cov : A ∪ B = Set.univ := by
        ext w
        simp only [A, B, Set.mem_union, Set.mem_singleton_iff, Set.mem_univ, iff_true]
        by_cases hwu : w = u
        · exact Or.inl (Or.inr hwu)
        · by_cases hwv : w = v
          · exact Or.inr (Or.inr hwv)
          · have hwS : w ∈ C₁ ∪ C₂ := by rw [hCunion]; exact ⟨hwu, hwv⟩
            rcases hwS with h1 | h2
            · exact Or.inl (Or.inl h1)
            · exact Or.inr (Or.inl h2)
      have hA_card : Fintype.card A = Fintype.card C₁ + 1 := by
        have heqv : Option C₁ ≃ A :=
          { toFun := Option.elim' ⟨u, Or.inr rfl⟩ (fun c => ⟨c.1, Or.inl c.2⟩)
            invFun := fun a => if h : a.1 = u then none else some ⟨a.1, a.2.resolve_right h⟩
            left_inv := by
              rintro (_ | ⟨c, hc⟩)
              · simp
              · have hcu : c ≠ u := fun h => hu_nC₁ (h ▸ hc); simp [hcu]
            right_inv := by rintro ⟨a, ha⟩; by_cases h : a = u <;> simp [h] }
        rw [← Fintype.card_option, Fintype.card_congr heqv]
      have hB_card : Fintype.card B = Fintype.card C₂ + 1 := by
        have heqv : Option C₂ ≃ B :=
          { toFun := Option.elim' ⟨v, Or.inr rfl⟩ (fun c => ⟨c.1, Or.inl c.2⟩)
            invFun := fun b => if h : b.1 = v then none else some ⟨b.1, b.2.resolve_right h⟩
            left_inv := by
              rintro (_ | ⟨c, hc⟩)
              · simp
              · have hcv : c ≠ v := fun h => hv_nC₂ (h ▸ hc); simp [hcv]
            right_inv := by rintro ⟨b, hb⟩; by_cases h : b = v <;> simp [h] }
        rw [← Fintype.card_option, Fintype.card_congr heqv]
      have hA_conn : (G.induce A).Connected := by
        have : Nonempty A := ⟨⟨u, Or.inr rfl⟩⟩
        refine ⟨fun a₁ a₂ => ?_⟩
        let fA₁ : G.induce C₁ →g G.induce A := ⟨fun t => ⟨t.1, Or.inl t.2⟩, fun h => h⟩
        have to_x : ∀ w : A, (G.induce A).Reachable w ⟨x, Or.inl hxC₁⟩ := by
          rintro ⟨w, hw1 | hwu⟩
          · obtain ⟨q⟩ := hC₁_conn ⟨w, hw1⟩ ⟨x, hxC₁⟩
            exact ⟨q.map fA₁⟩
          · have hweq : w = u := hwu
            subst w
            exact Adj.reachable (show (G.induce A).Adj ⟨u, Or.inr rfl⟩ ⟨x, Or.inl hxC₁⟩ from hux)
        exact (to_x a₁).trans (to_x a₂).symm
      have hB_conn : (G.induce B).Connected := by
        have : Nonempty B := ⟨⟨v, Or.inr rfl⟩⟩
        refine ⟨fun b₁ b₂ => ?_⟩
        let fB₁ : G.induce C₂ →g G.induce B := ⟨fun t => ⟨t.1, Or.inl t.2⟩, fun h => h⟩
        have to_y : ∀ w : B, (G.induce B).Reachable w ⟨y, Or.inl hyC₂⟩ := by
          rintro ⟨w, hw2 | hwv⟩
          · obtain ⟨q⟩ := hC₂_conn ⟨w, hw2⟩ ⟨y, hyC₂⟩
            exact ⟨q.map fB₁⟩
          · have hweq : w = v := hwv
            subst w
            exact Adj.reachable (show (G.induce B).Adj ⟨v, Or.inr rfl⟩ ⟨y, Or.inl hyC₂⟩ from hvy)
        exact (to_y b₁).trans (to_y b₂).symm
      obtain ⟨DA, hPA, hDA, hCA⟩ := hmin.smaller (by omega : Fintype.card A < Fintype.card V) hA_conn
      obtain ⟨DB, hPB, hDB, hCB⟩ := hmin.smaller (by omega : Fintype.card B < Fintype.card V) hB_conn
      have hdeg_uA : (G.induce A).degree ⟨u, Or.inr rfl⟩ = 1 := by
        rw [← (G.induce A).card_neighborFinset_eq_degree, Finset.card_eq_one]
        refine ⟨⟨x, Or.inl hxC₁⟩, ?_⟩
        ext w; simp only [mem_neighborFinset, Finset.mem_singleton]
        constructor
        · intro huw
          rcases hu_nbr w.1 huw with h | h
          · exact Subtype.ext h
          · exfalso; rcases w.2 with h1 | h2
            · exact Set.disjoint_left.mp hCdisj (h ▸ h1) hyC₂
            · exact huy.ne (h ▸ h2).symm
        · rintro rfl; exact hux
      have hdeg_vB : (G.induce B).degree ⟨v, Or.inr rfl⟩ = 1 := by
        rw [← (G.induce B).card_neighborFinset_eq_degree, Finset.card_eq_one]
        refine ⟨⟨y, Or.inl hyC₂⟩, ?_⟩
        ext w; simp only [mem_neighborFinset, Finset.mem_singleton]
        constructor
        · intro hvw
          rcases hv_nbr w.1 hvw with h | h
          · exfalso; rcases w.2 with h1 | h2
            · exact Set.disjoint_left.mp hCdisj hxC₁ (h ▸ h1)
            · exact hvx.ne (h ▸ h2).symm
          · exact Subtype.ext h
        · rintro rfl; exact hvy
      obtain ⟨_, hH₁D, w₁, p₁, hp₁, _, rfl⟩ := exists_path_endpoint_of_odd_degree
        (fun K hK => Or.inl (hPA K hK)) hDA (by rw [hdeg_uA]; exact ⟨0, rfl⟩)
      obtain ⟨_, hH₂D, w₂, p₂, hp₂, _, rfl⟩ := exists_path_endpoint_of_odd_degree
        (fun K hK => Or.inl (hPB K hK)) hDB (by rw [hdeg_vB]; exact ⟨0, rfl⟩)
      -- Extend `p₁.reverse` in `G` by `s(u, y)` and `p₂.reverse` in `G` by `s(v, x)`!
      let fA := indHom G A
      let fB := indHom G B
      let pA_G : G.Walk w₁.1 u := p₁.reverse.map fA
      let pB_G : G.Walk w₂.1 v := p₂.reverse.map fB
      have hpA_G : pA_G.IsPath := hp₁.reverse.map (indHom_injective G A)
      have hpB_G : pB_G.IsPath := hp₂.reverse.map (indHom_injective G B)
      have hy_not_A : y ∉ pA_G.support := by
        intro hm; have hm' : y ∈ (p₁.reverse.map fA).support := hm
        rw [Walk.support_map, List.mem_map] at hm'
        rcases hm' with ⟨t, _, hty⟩
        exact Set.disjoint_left.mp hAB_disj (hty ▸ t.2) (Or.inl hyC₂)
      have hx_not_B : x ∉ pB_G.support := by
        intro hm; have hm' : x ∈ (p₂.reverse.map fB).support := hm
        rw [Walk.support_map, List.mem_map] at hm'
        rcases hm' with ⟨t, _, htx⟩
        exact Set.disjoint_left.mp hAB_disj (Or.inl hxC₁) (htx ▸ t.2)
      obtain ⟨hextA_p, _, hextA_e⟩ := extend_path_by_fresh_vertex pA_G hpA_G huy hy_not_A
      obtain ⟨hextB_p, _, hextB_e⟩ := extend_path_by_fresh_vertex pB_G hpB_G hvx hx_not_B
      let HA : G.Subgraph := (pA_G.concat huy).toSubgraph
      let HB : G.Subgraph := (pB_G.concat hvx).toSubgraph
      have hHA_e : HA.edgeSet = insert s(u, y) (p₁.toSubgraph.map fA).edgeSet := by
        rw [hextA_e]; change insert _ (p₁.reverse.map fA).toSubgraph.edgeSet = _
        rw [Walk.toSubgraph_map, Walk.toSubgraph_reverse]
      have hHB_e : HB.edgeSet = insert s(v, x) (p₂.toSubgraph.map fB).edgeSet := by
        rw [hextB_e]; change insert _ (p₂.reverse.map fB).toSubgraph.edgeSet = _
        rw [Walk.toSubgraph_map, Walk.toSubgraph_reverse]
      let DA' : Finset G.Subgraph := insert HA ((DA.erase p₁.toSubgraph).image (Subgraph.map fA))
      let DB' : Finset G.Subgraph := insert HB ((DB.erase p₂.toSubgraph).image (Subgraph.map fB))
      have hA_in : ∀ K ∈ DA, ∀ e ∈ (K.map fA).edgeSet, ∀ z ∈ e, z ∈ A := by
        intro K _ e he z hz; rw [Subgraph.edgeSet_map] at he; rcases he with ⟨e', _, rfl⟩
        rcases Sym2.mem_map.mp hz with ⟨t, _, rfl⟩; exact t.2
      have hB_in : ∀ K ∈ DB, ∀ e ∈ (K.map fB).edgeSet, ∀ z ∈ e, z ∈ B := by
        intro K _ e he z hz; rw [Subgraph.edgeSet_map] at he; rcases he with ⟨e', _, rfl⟩
        rcases Sym2.mem_map.mp hz with ⟨t, _, rfl⟩; exact t.2
      have hdisj_AB_K : ∀ K₁ ∈ DA, ∀ K₂ ∈ DB, Disjoint (K₁.map fA).edgeSet (K₂.map fB).edgeSet := by
        intro K₁ h1 K₂ h2; rw [Set.disjoint_left]; intro e he1 he2
        induction e using Sym2.ind with | _ a' b' =>
        exact Set.disjoint_left.mp hAB_disj (hA_in K₁ h1 _ he1 a' (Sym2.mem_mk_left a' b'))
                                            (hB_in K₂ h2 _ he2 a' (Sym2.mem_mk_left a' b'))
      have huy_not_A : ∀ K ∈ DA, s(u, y) ∉ (K.map fA).edgeSet := fun K hK hm =>
        Set.disjoint_left.mp hAB_disj (hA_in K hK _ hm y (Sym2.mem_mk_right u y)) (Or.inl hyC₂)
      have huy_not_B : ∀ K ∈ DB, s(u, y) ∉ (K.map fB).edgeSet := fun K hK hm =>
        Set.disjoint_left.mp hAB_disj (Or.inr rfl) (hB_in K hK _ hm u (Sym2.mem_mk_left u y))
      have hvx_not_A : ∀ K ∈ DA, s(v, x) ∉ (K.map fA).edgeSet := fun K hK hm =>
        Set.disjoint_left.mp hAB_disj (hA_in K hK _ hm v (Sym2.mem_mk_left v x)) (Or.inr rfl)
      have hvx_not_B : ∀ K ∈ DB, s(v, x) ∉ (K.map fB).edgeSet := fun K hK hm =>
        Set.disjoint_left.mp hAB_disj (Or.inl hxC₁) (hB_in K hK _ hm x (Sym2.mem_mk_right v x))
      have huy_ne_vx : s(u, y) ≠ s(v, x) := by
        intro h; simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at h
        rcases h with ⟨h1, _⟩ | ⟨_, h2⟩; exact huv_ne h1; exact hvy.ne.symm h2
      have hG : HasPathDecomp G ((Fintype.card A + 1) / 2 + (Fintype.card B + 1) / 2) := by
        refine ⟨DA' ∪ DB', ?_, ⟨?_, ?_⟩, ?_⟩
        · intro H hH
          rcases Finset.mem_union.mp hH with h1 | h2
          · rcases Finset.mem_insert.mp h1 with rfl | himg
            · exact ⟨w₁.1, y, pA_G.concat huy, hextA_p, rfl⟩
            · rcases Finset.mem_image.mp himg with ⟨K, hKer, rfl⟩
              exact IsPathSubgraph.map_induce G A (hPA K (Finset.mem_erase.mp hKer).2)
          · rcases Finset.mem_insert.mp h2 with rfl | himg
            · exact ⟨w₂.1, x, pB_G.concat hvx, hextB_p, rfl⟩
            · rcases Finset.mem_image.mp himg with ⟨K, hKer, rfl⟩
              exact IsPathSubgraph.map_induce G B (hPB K (Finset.mem_erase.mp hKer).2)
        · intro H₁ h1 H₂ h2 hne
          have hdisj_A : ∀ K₁ ∈ DA, ∀ K₂ ∈ DA, K₁ ≠ K₂ → Disjoint (K₁.map fA).edgeSet (K₂.map fA).edgeSet := by
            intro K₁ hK₁ K₂ hK₂ hneK; rw [Subgraph.edgeSet_map, Subgraph.edgeSet_map]
            exact Set.disjoint_image_of_injective (sym2_map_injective (indHom_injective G A)) (hDA.1 hK₁ hK₂ hneK)
          have hdisj_B : ∀ K₁ ∈ DB, ∀ K₂ ∈ DB, K₁ ≠ K₂ → Disjoint (K₁.map fB).edgeSet (K₂.map fB).edgeSet := by
            intro K₁ hK₁ K₂ hK₂ hneK; rw [Subgraph.edgeSet_map, Subgraph.edgeSet_map]
            exact Set.disjoint_image_of_injective (sym2_map_injective (indHom_injective G B)) (hDB.1 hK₁ hK₂ hneK)
          simp only [Finset.mem_coe, Finset.mem_union, DA', DB', Finset.mem_insert,
            Finset.mem_image, Finset.mem_erase] at h1 h2
          rcases h1 with (rfl | ⟨K₁, ⟨h1ne, h1D⟩, rfl⟩) | (rfl | ⟨K₁, ⟨h1ne, h1D⟩, rfl⟩) <;>
          rcases h2 with (rfl | ⟨K₂, ⟨h2ne, h2D⟩, rfl⟩) | (rfl | ⟨K₂, ⟨h2ne, h2D⟩, rfl⟩)
          · exact absurd rfl hne
          · change Disjoint HA.edgeSet (K₂.map fA).edgeSet; rw [hHA_e, Set.disjoint_insert_left]
            exact ⟨huy_not_A K₂ h2D, hdisj_A _ hH₁D K₂ h2D (Ne.symm h2ne)⟩
          · change Disjoint HA.edgeSet HB.edgeSet
            rw [hHA_e, hHB_e, Set.disjoint_insert_left, Set.disjoint_insert_right]
            exact ⟨by rw [Set.mem_insert_iff, not_or]; exact ⟨huy_ne_vx, huy_not_B _ hH₂D⟩,
              hvx_not_A _ hH₁D, hdisj_AB_K _ hH₁D _ hH₂D⟩
          · change Disjoint HA.edgeSet (K₂.map fB).edgeSet; rw [hHA_e, Set.disjoint_insert_left]
            exact ⟨huy_not_B K₂ h2D, hdisj_AB_K _ hH₁D K₂ h2D⟩
          · change Disjoint (K₁.map fA).edgeSet HA.edgeSet; rw [hHA_e, Set.disjoint_insert_right]
            exact ⟨huy_not_A K₁ h1D, hdisj_A K₁ h1D _ hH₁D h1ne⟩
          · exact hdisj_A K₁ h1D K₂ h2D (fun h => hne (by subst h; rfl))
          · change Disjoint (K₁.map fA).edgeSet HB.edgeSet; rw [hHB_e, Set.disjoint_insert_right]
            exact ⟨hvx_not_A K₁ h1D, hdisj_AB_K K₁ h1D _ hH₂D⟩
          · exact hdisj_AB_K K₁ h1D K₂ h2D
          · change Disjoint HB.edgeSet HA.edgeSet
            rw [hHA_e, hHB_e, Set.disjoint_insert_left, Set.disjoint_insert_right]
            exact ⟨by rw [Set.mem_insert_iff, not_or]; exact ⟨huy_ne_vx.symm, hvx_not_A _ hH₁D⟩,
              huy_not_B _ hH₂D, (hdisj_AB_K _ hH₁D _ hH₂D).symm⟩
          · change Disjoint HB.edgeSet (K₂.map fA).edgeSet; rw [hHB_e, Set.disjoint_insert_left]
            exact ⟨hvx_not_A K₂ h2D, (hdisj_AB_K K₂ h2D _ hH₂D).symm⟩
          · exact absurd rfl hne
          · change Disjoint HB.edgeSet (K₂.map fB).edgeSet; rw [hHB_e, Set.disjoint_insert_left]
            exact ⟨hvx_not_B K₂ h2D, hdisj_B _ hH₂D K₂ h2D (Ne.symm h2ne)⟩
          · change Disjoint (K₁.map fB).edgeSet HA.edgeSet; rw [hHA_e, Set.disjoint_insert_right]
            exact ⟨huy_not_B K₁ h1D, (hdisj_AB_K _ hH₁D K₁ h1D).symm⟩
          · exact (hdisj_AB_K K₂ h2D K₁ h1D).symm
          · change Disjoint (K₁.map fB).edgeSet HB.edgeSet; rw [hHB_e, Set.disjoint_insert_right]
            exact ⟨hvx_not_B K₁ h1D, hdisj_B K₁ h1D _ hH₂D h1ne⟩
          · exact hdisj_B K₁ h1D K₂ h2D (fun h => hne (by subst h; rfl))
        · ext e
          induction e using Sym2.ind with | _ a' b' =>
          simp only [Set.mem_iUnion, Finset.mem_union, DA', DB', Finset.mem_insert,
            Finset.mem_image, Finset.mem_erase, exists_prop, SimpleGraph.mem_edgeSet]
          constructor
          · rintro ⟨H, (rfl | ⟨K, ⟨_, hKD⟩, rfl⟩) | (rfl | ⟨K, ⟨_, hKD⟩, rfl⟩), heH⟩
            · rw [hHA_e, Set.mem_insert_iff] at heH
              rcases heH with heq | hm
              · show s(a', b') ∈ G.edgeSet; rw [heq]; exact huy
              · rw [Subgraph.edgeSet_map] at hm; rcases hm with ⟨e', he', heq⟩
                have : e' ∈ (G.induce A).edgeSet := by rw [← hDA.2]; exact Set.mem_biUnion hH₁D he'
                show s(a', b') ∈ G.edgeSet; rw [← heq]; induction e' using Sym2.ind with | _ x' y' => exact this
            · rw [Subgraph.edgeSet_map] at heH; rcases heH with ⟨e', he', heq⟩
              have : e' ∈ (G.induce A).edgeSet := by rw [← hDA.2]; exact Set.mem_biUnion hKD he'
              show s(a', b') ∈ G.edgeSet; rw [← heq]; induction e' using Sym2.ind with | _ x' y' => exact this
            · rw [hHB_e, Set.mem_insert_iff] at heH
              rcases heH with heq | hm
              · show s(a', b') ∈ G.edgeSet; rw [heq]; exact hvx
              · rw [Subgraph.edgeSet_map] at hm; rcases hm with ⟨e', he', heq⟩
                have : e' ∈ (G.induce B).edgeSet := by rw [← hDB.2]; exact Set.mem_biUnion hH₂D he'
                show s(a', b') ∈ G.edgeSet; rw [← heq]; induction e' using Sym2.ind with | _ x' y' => exact this
            · rw [Subgraph.edgeSet_map] at heH; rcases heH with ⟨e', he', heq⟩
              have : e' ∈ (G.induce B).edgeSet := by rw [← hDB.2]; exact Set.mem_biUnion hKD he'
              show s(a', b') ∈ G.edgeSet; rw [← heq]; induction e' using Sym2.ind with | _ x' y' => exact this
          · intro hab
            have ha : a' ∈ A ∨ a' ∈ B := by rw [← Set.mem_union, hAB_cov]; trivial
            have hb : b' ∈ A ∨ b' ∈ B := by rw [← Set.mem_union, hAB_cov]; trivial
            rcases ha with haA | haB <;> rcases hb with hbA | hbB
            · have heA : s(⟨a', haA⟩, ⟨b', hbA⟩) ∈ ⋃ K ∈ DA, K.edgeSet := by rw [hDA.2]; exact hab
              simp only [Set.mem_iUnion, exists_prop] at heA
              rcases heA with ⟨K, hKD, heK⟩
              by_cases hKp : K = p₁.toSubgraph
              · subst hKp
                exact ⟨HA, Or.inl (Or.inl rfl), by rw [hHA_e]; exact Or.inr (by rw [Subgraph.edgeSet_map]; exact ⟨_, heK, rfl⟩)⟩
              · exact ⟨K.map fA, Or.inl (Or.inr ⟨K, ⟨hKp, hKD⟩, rfl⟩), by rw [Subgraph.edgeSet_map]; exact ⟨_, heK, rfl⟩⟩
            · -- Crossing edge from A to B: must be `s(u, y)` or `s(x, v)`!
              rcases haA with ha1 | rfl <;> rcases hbB with hb2 | rfl
              · exact absurd hab (hCno a' ha1 b' hb2)
              · rcases hv_nbr a' hab.symm with rfl | rfl
                · exact ⟨HB, Or.inr (Or.inl rfl), by rw [hHB_e, Sym2.eq_swap]; exact Set.mem_insert _ _⟩
                · exact absurd (Set.disjoint_left.mp hCdisj ha1 hyC₂) id
              · rcases hu_nbr b' hab with rfl | rfl
                · exact absurd (Set.disjoint_left.mp hCdisj hxC₁ hb2) id
                · exact ⟨HA, Or.inl (Or.inl rfl), by rw [hHA_e]; exact Set.mem_insert _ _⟩
              · exact absurd hab huv_nadj
            · -- Crossing edge from B to A: symmetric!
              rcases haB with ha2 | rfl <;> rcases hbA with hb1 | rfl
              · exact absurd hab.symm (hCno b' hb1 a' ha2)
              · rcases hu_nbr a' hab.symm with rfl | rfl
                · exact absurd (Set.disjoint_left.mp hCdisj hxC₁ ha2) id
                · exact ⟨HA, Or.inl (Or.inl rfl), by rw [hHA_e, Sym2.eq_swap]; exact Set.mem_insert _ _⟩
              · rcases hv_nbr b' hab with rfl | rfl
                · exact ⟨HB, Or.inr (Or.inl rfl), by rw [hHB_e]; exact Set.mem_insert _ _⟩
                · exact absurd (Set.disjoint_left.mp hCdisj hb1 hyC₂) id
              · exact absurd hab.symm huv_nadj
            · have heB : s(⟨a', haB⟩, ⟨b', hbB⟩) ∈ ⋃ K ∈ DB, K.edgeSet := by rw [hDB.2]; exact hab
              simp only [Set.mem_iUnion, exists_prop] at heB
              rcases heB with ⟨K, hKD, heK⟩
              by_cases hKp : K = p₂.toSubgraph
              · subst hKp
                exact ⟨HB, Or.inr (Or.inl rfl), by rw [hHB_e]; exact Or.inr (by rw [Subgraph.edgeSet_map]; exact ⟨_, heK, rfl⟩)⟩
              · exact ⟨K.map fB, Or.inr (Or.inr ⟨K, ⟨hKp, hKD⟩, rfl⟩), by rw [Subgraph.edgeSet_map]; exact ⟨_, heK, rfl⟩⟩
        · have h1 := Finset.card_union_le DA' DB'
          have h2 : DA'.card ≤ ((DA.erase p₁.toSubgraph).image (Subgraph.map fA)).card + 1 := Finset.card_insert_le _ _
          have h3 : ((DA.erase p₁.toSubgraph).image (Subgraph.map fA)).card ≤ (DA.erase p₁.toSubgraph).card := Finset.card_image_le
          have h4 : (DA.erase p₁.toSubgraph).card = DA.card - 1 := Finset.card_erase_of_mem hH₁D
          have h5 : DB'.card ≤ ((DB.erase p₂.toSubgraph).image (Subgraph.map fB)).card + 1 := Finset.card_insert_le _ _
          have h6 : ((DB.erase p₂.toSubgraph).image (Subgraph.map fB)).card ≤ (DB.erase p₂.toSubgraph).card := Finset.card_image_le
          have h7 : (DB.erase p₂.toSubgraph).card = DB.card - 1 := Finset.card_erase_of_mem hH₂D
          have hposA : 1 ≤ DA.card := Finset.card_pos.mpr ⟨_, hH₁D⟩
          have hposB : 1 ≤ DB.card := Finset.card_pos.mpr ⟨_, hH₂D⟩
          omega
      rcases ho1 with ⟨a, ha⟩
      rcases ho2 with ⟨b, hb⟩
      exact hmin.2.1 (HasPathDecomp.mono hG (by omega))

/-! ## 9. Explicit Decompositions for All Cycles `C_n` and All Complete Graphs `K_n` (Walecki) -/

/-- Every cycle graph on `n ≥ 3` vertices decomposes into at most `2 ≤ (n + 1) / 2` paths. -/
theorem hasGallaiDecomp_of_isCycle {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hn : 3 ≤ Fintype.card V)
    {u : V} (c : G.Walk u u) (hc : c.IsCycle) (hcov : c.toSubgraph.edgeSet = G.edgeSet) :
    HasGallaiDecomp G := by
  classical
  obtain ⟨v, huv, p, hp, _, huv_not_p, hopen⟩ := cycle_open_at_first_edge c hc
  let e_walk : G.Walk u v := Walk.cons huv Walk.nil
  have he_path : e_walk.IsPath := (Walk.cons_isPath_iff huv Walk.nil).mpr ⟨Walk.IsPath.nil, by simp [huv.ne]⟩
  have he_edges : e_walk.toSubgraph.edgeSet = {s(u, v)} := by ext e; simp [e_walk]
  have hdisj : Disjoint e_walk.toSubgraph.edgeSet p.toSubgraph.edgeSet := by
    rw [he_edges, Set.disjoint_singleton_left]; exact huv_not_p
  refine ⟨{e_walk.toSubgraph, p.toSubgraph}, ?_, ⟨?_, ?_⟩, ?_⟩
  · intro H hH
    simp only [Finset.mem_insert, Finset.mem_singleton] at hH
    rcases hH with rfl | rfl
    · exact ⟨u, v, e_walk, he_path, rfl⟩
    · exact ⟨v, u, p, hp, rfl⟩
  · intro H₁ h1 H₂ h2 hne
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at h1 h2
    rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
    · exact absurd rfl hne
    · exact hdisj
    · exact hdisj.symm
    · exact absurd rfl hne
  · rw [← hcov, hopen]
    ext e
    simp only [Set.mem_iUnion, Finset.mem_insert, Finset.mem_singleton, exists_prop,
      Set.mem_insert_iff]
    constructor
    · rintro ⟨H, rfl | rfl, heH⟩
      · rw [he_edges, Set.mem_singleton_iff] at heH; exact Or.inl heH
      · exact Or.inr heH
    · rintro (rfl | hep)
      · exact ⟨e_walk.toSubgraph, Or.inl rfl, by rw [he_edges]; rfl⟩
      · exact ⟨p.toSubgraph, Or.inr rfl, hep⟩
  · have hle : ({e_walk.toSubgraph, p.toSubgraph} : Finset G.Subgraph).card ≤ 2 := by
      simpa using Finset.card_insert_le e_walk.toSubgraph {p.toSubgraph}
    omega

/-- Build a walk in the complete graph `⊤` from a vertex sequence `f : ℕ → V` of length `len`
with distinct consecutive vertices. -/
def topWalkOfSeq {V : Type*} (f : ℕ → V) :
    ∀ (len : ℕ), (∀ i < len, f i ≠ f (i + 1)) →
      (⊤ : SimpleGraph V).Walk (f 0) (f len)
  | 0, _ => Walk.nil
  | len + 1, hne =>
    (topWalkOfSeq f len (fun i hi => hne i (by omega))).concat
      (show (⊤ : SimpleGraph V).Adj (f len) (f (len + 1)) from hne len (by omega))

lemma topWalkOfSeq_support {V : Type*} (f : ℕ → V) (len : ℕ)
    (hne : ∀ i < len, f i ≠ f (i + 1)) :
    (topWalkOfSeq f len hne).support = (List.range (len + 1)).map f := by
  induction len with
  | zero => simp [topWalkOfSeq]
  | succ len ih =>
    simp only [topWalkOfSeq, Walk.support_concat, ih (fun i hi => hne i (by omega)),
      List.range_succ, List.map_append, List.map_singleton]

lemma topWalkOfSeq_isPath {V : Type*} (f : ℕ → V) (len : ℕ)
    (hinj : ∀ i j, i ≤ len → j ≤ len → f i = f j → i = j) :
    (topWalkOfSeq f len (fun i hi h => by
      have := hinj i (i + 1) (by omega) (by omega) h; omega)).IsPath := by
  rw [Walk.isPath_def, topWalkOfSeq_support]
  refine (List.nodup_map_iff_inj_on List.nodup_range).mpr ?_
  intro i hi j hj h
  rw [List.mem_range] at hi hj
  exact hinj i j (by omega) (by omega) h

lemma topWalkOfSeq_mem_edgeSet {V : Type*} (f : ℕ → V) (len : ℕ)
    (hne : ∀ i < len, f i ≠ f (i + 1)) (e : Sym2 V) :
    e ∈ (topWalkOfSeq f len hne).toSubgraph.edgeSet ↔ ∃ i < len, e = s(f i, f (i + 1)) := by
  induction len with
  | zero =>
    simp [topWalkOfSeq]
  | succ len ih =>
    simp only [topWalkOfSeq, Walk.mem_edges_toSubgraph, Walk.edges_concat,
      List.concat_eq_append, List.mem_append, List.mem_singleton]
    have ih' := ih (fun i hi => hne i (by omega))
    rw [Walk.mem_edges_toSubgraph] at ih'
    rw [ih']
    constructor
    · rintro (⟨i, hi, rfl⟩ | rfl)
      · exact ⟨i, by omega, rfl⟩
      · exact ⟨len, by omega, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      by_cases hil : i < len
      · exact Or.inl ⟨i, hil, rfl⟩
      · have : i = len := by omega
        subst this; exact Or.inr rfl

/-- Walecki's zig-zag vertex sequence on `Fin (2 * k)` for path index `j : Fin k`. -/
def waleckiSeq (k : ℕ) (hk : 0 < k) (j : Fin k) (i : ℕ) : Fin (2 * k) :=
  if i % 2 = 0 then
    ⟨(j.val + 2 * k - (i / 2) % (2 * k)) % (2 * k), Nat.mod_lt _ (by omega)⟩
  else
    ⟨(j.val + i / 2 + 1) % (2 * k), Nat.mod_lt _ (by omega)⟩

lemma waleckiSeq_inj (k : ℕ) (hk : 0 < k) (j : Fin k) :
    ∀ i₁ i₂, i₁ ≤ 2 * k - 1 → i₂ ≤ 2 * k - 1 →
      waleckiSeq k hk j i₁ = waleckiSeq k hk j i₂ → i₁ = i₂ := by
  intro i₁ i₂ h1 h2 heq
  have hval : (waleckiSeq k hk j i₁).val = (waleckiSeq k hk j i₂).val := congrArg Fin.val heq
  have hj : j.val < k := j.isLt
  -- Helper: compute `(x % (2*k))` when `x < 4*k`!
  have hmod : ∀ x : ℕ, x < 4 * k → x % (2 * k) = if x < 2 * k then x else x - 2 * k := by
    intro x hx
    split_ifs with hlt
    · exact Nat.mod_eq_of_lt hlt
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
  unfold waleckiSeq at hval
  by_cases p1 : i₁ % 2 = 0 <;> by_cases p2 : i₂ % 2 = 0
  · simp only [p1, p2, ↓reduceIte] at hval
    rw [Nat.mod_eq_of_lt (by omega : i₁ / 2 < 2 * k),
        Nat.mod_eq_of_lt (by omega : i₂ / 2 < 2 * k),
        hmod _ (by omega), hmod _ (by omega)] at hval
    split_ifs at hval <;> omega
  · simp only [p1, p2, ↓reduceIte] at hval
    rw [Nat.mod_eq_of_lt (by omega : i₁ / 2 < 2 * k),
        hmod _ (by omega), hmod _ (by omega)] at hval
    split_ifs at hval <;> omega
  · simp only [p1, p2, ↓reduceIte] at hval
    rw [Nat.mod_eq_of_lt (by omega : i₂ / 2 < 2 * k),
        hmod _ (by omega), hmod _ (by omega)] at hval
    split_ifs at hval <;> omega
  · simp only [p1, p2, ↓reduceIte] at hval
    rw [hmod _ (by omega), hmod _ (by omega)] at hval
    split_ifs at hval <;> omega

lemma waleckiSeq_adj_sum (k : ℕ) (hk : 0 < k) (j : Fin k) {i : ℕ} (hi : i < 2 * k - 1) :
    (((waleckiSeq k hk j i).val + (waleckiSeq k hk j (i + 1)).val) % (2 * k)) / 2 = j.val := by
  have hj : j.val < k := j.isLt
  unfold waleckiSeq
  by_cases p : i % 2 = 0
  · have p1 : (i + 1) % 2 ≠ 0 := by omega
    simp only [p, p1, ↓reduceIte]
    have hr : i / 2 % (2 * k) = i / 2 := Nat.mod_eq_of_lt (by omega)
    have hd : (i + 1) / 2 = i / 2 := by omega
    rw [hr, hd]
    have hsum : ((j.val + 2 * k - i / 2) % (2 * k) + (j.val + i / 2 + 1) % (2 * k)) % (2 * k) =
        (2 * j.val + 1) % (2 * k) := by
      rw [Nat.add_mod_mod, Nat.mod_add_mod]
      have : j.val + 2 * k - i / 2 + (j.val + i / 2 + 1) = (2 * j.val + 1) + 2 * k := by omega
      rw [this, Nat.add_mod_right]
    rw [hsum, Nat.mod_eq_of_lt (by omega)]
    omega
  · have p1 : (i + 1) % 2 = 0 := by omega
    simp only [p, p1, ↓reduceIte]
    have hr : (i + 1) / 2 % (2 * k) = (i + 1) / 2 := Nat.mod_eq_of_lt (by omega)
    have hd : (i + 1) / 2 = i / 2 + 1 := by omega
    rw [hr, hd]
    have hsum : ((j.val + i / 2 + 1) % (2 * k) + (j.val + 2 * k - (i / 2 + 1)) % (2 * k)) % (2 * k) =
        (2 * j.val) % (2 * k) := by
      rw [Nat.add_mod_mod, Nat.mod_add_mod]
      have : j.val + i / 2 + 1 + (j.val + 2 * k - (i / 2 + 1)) = 2 * j.val + 2 * k := by omega
      rw [this, Nat.add_mod_right]
    rw [hsum, Nat.mod_eq_of_lt (by omega)]
    omega

lemma waleckiSeq_cover (k : ℕ) (hk : 0 < k) (a b : Fin (2 * k)) (hab : a ≠ b) :
    let j : Fin k := ⟨((a.val + b.val) % (2 * k)) / 2, Nat.div_lt_of_lt_mul (Nat.mod_lt _ (by omega))⟩
    ∃ i < 2 * k - 1, s(a, b) = s(waleckiSeq k hk j i, waleckiSeq k hk j (i + 1)) := by
  intro j
  have ha : a.val < 2 * k := a.isLt
  have hb : b.val < 2 * k := b.isLt
  have hne : a.val ≠ b.val := fun h => hab (Fin.ext h)
  have hj : j.val = ((a.val + b.val) % (2 * k)) / 2 := rfl
  have hjlt : j.val < k := j.isLt
  have hmod : ∀ x : ℕ, x < 4 * k → x % (2 * k) = if x < 2 * k then x else x - 2 * k := by
    intro x hx
    split_ifs with hlt
    · exact Nat.mod_eq_of_lt hlt
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
  let s := (a.val + b.val) % (2 * k)
  have hs_eq : s = if a.val + b.val < 2 * k then a.val + b.val else a.val + b.val - 2 * k :=
    hmod _ (by omega)
  let da := (a.val + 2 * k - j.val) % (2 * k)
  let db := (b.val + 2 * k - j.val) % (2 * k)
  have hda_eq : da = if a.val + 2 * k - j.val < 2 * k then a.val + 2 * k - j.val else a.val + 2 * k - j.val - 2 * k :=
    hmod _ (by omega)
  have hdb_eq : db = if b.val + 2 * k - j.val < 2 * k then b.val + 2 * k - j.val else b.val + 2 * k - j.val - 2 * k :=
    hmod _ (by omega)
  have hda_lt : da < 2 * k := Nat.mod_lt _ (by omega)
  have hdb_lt : db < 2 * k := Nat.mod_lt _ (by omega)
  have hwa_odd : ∀ r : ℕ, r < k → (waleckiSeq k hk j (2 * r + 1)).val =
      if j.val + r + 1 < 2 * k then j.val + r + 1 else j.val + r + 1 - 2 * k := by
    intro r hr
    unfold waleckiSeq
    have hp : (2 * r + 1) % 2 ≠ 0 := by omega
    have hd : (2 * r + 1) / 2 = r := by omega
    simp only [hp, ↓reduceIte, hd]
    exact hmod _ (by omega)
  have hwa_even : ∀ r : ℕ, r < k → (waleckiSeq k hk j (2 * r)).val =
      if j.val + 2 * k - r < 2 * k then j.val + 2 * k - r else j.val + 2 * k - r - 2 * k := by
    intro r hr
    unfold waleckiSeq
    have hp : (2 * r) % 2 = 0 := by omega
    have hd : (2 * r) / 2 = r := by omega
    simp only [hp, ↓reduceIte, hd, Nat.mod_eq_of_lt (by omega : r < 2 * k)]
    exact hmod _ (by omega)
  by_cases hs : s % 2 = 1
  · have hsum_odd : da + db = 1 ∨ da + db = 2 * k + 1 := by
      have hs_val : s = 2 * j.val + 1 := by omega
      split_ifs at hs_eq hda_eq hdb_eq <;> omega
    by_cases hda : 1 ≤ da ∧ da ≤ k
    · let r := da - 1
      have hr : r < k := by omega
      refine ⟨2 * r, by omega, ?_⟩
      rw [Sym2.eq_swap]
      have h1 : waleckiSeq k hk j (2 * r + 1) = a := by
        apply Fin.ext; rw [hwa_odd r hr]; split_ifs at hda_eq ⊢ <;> omega
      have h2 : waleckiSeq k hk j (2 * r) = b := by
        apply Fin.ext; rw [hwa_even r hr]; split_ifs at hda_eq hdb_eq ⊢ <;> omega
      rw [h1, h2]
    · have hdb : 1 ≤ db ∧ db ≤ k := by omega
      let r := db - 1
      have hr : r < k := by omega
      refine ⟨2 * r, by omega, ?_⟩
      have h1 : waleckiSeq k hk j (2 * r) = a := by
        apply Fin.ext; rw [hwa_even r hr]; split_ifs at hda_eq hdb_eq ⊢ <;> omega
      have h2 : waleckiSeq k hk j (2 * r + 1) = b := by
        apply Fin.ext; rw [hwa_odd r hr]; split_ifs at hdb_eq ⊢ <;> omega
      rw [h1, h2]
  · have hsum_even : da + db = 0 ∨ da + db = 2 * k := by
      have hs_val : s = 2 * j.val := by omega
      split_ifs at hs_eq hda_eq hdb_eq <;> omega
    have hda_ne_db : da ≠ db := by
      intro heq; split_ifs at hda_eq hdb_eq <;> omega
    by_cases hda : 1 ≤ da ∧ da ≤ k - 1
    · let r := da - 1
      have hr : r < k := by omega
      have hr1 : r + 1 < k := by omega
      refine ⟨2 * r + 1, by omega, ?_⟩
      have h1 : waleckiSeq k hk j (2 * r + 1) = a := by
        apply Fin.ext; rw [hwa_odd r hr]; split_ifs at hda_eq ⊢ <;> omega
      have h2 : waleckiSeq k hk j (2 * r + 2) = b := by
        apply Fin.ext
        have : 2 * r + 2 = 2 * (r + 1) := by omega
        rw [this, hwa_even (r + 1) hr1]; split_ifs at hda_eq hdb_eq ⊢ <;> omega
      rw [h1, h2]
    · have hdb : 1 ≤ db ∧ db ≤ k - 1 := by omega
      let r := db - 1
      have hr : r < k := by omega
      have hr1 : r + 1 < k := by omega
      refine ⟨2 * r + 1, by omega, ?_⟩
      rw [Sym2.eq_swap]
      have h1 : waleckiSeq k hk j (2 * r + 2) = a := by
        apply Fin.ext
        have : 2 * r + 2 = 2 * (r + 1) := by omega
        rw [this, hwa_even (r + 1) hr1]; split_ifs at hda_eq hdb_eq ⊢ <;> omega
      have h2 : waleckiSeq k hk j (2 * r + 1) = b := by
        apply Fin.ext; rw [hwa_odd r hr]; split_ifs at hdb_eq ⊢ <;> omega
      rw [h1, h2]

/-- Walecki's Hamiltonian path decomposition of `K_{2k}` into `k` paths. -/
lemma complete_even_hasPathDecomp (k : ℕ) (hk : 0 < k) :
    HasPathDecomp (⊤ : SimpleGraph (Fin (2 * k))) k := by
  classical
  let P : Fin k → (⊤ : SimpleGraph (Fin (2 * k))).Subgraph := fun j =>
    (topWalkOfSeq (waleckiSeq k hk j) (2 * k - 1)
      (fun i hi h => by have := waleckiSeq_inj k hk j i (i + 1) (by omega) (by omega) h; omega)).toSubgraph
  let D : Finset (⊤ : SimpleGraph (Fin (2 * k))).Subgraph := Finset.univ.image P
  refine ⟨D, ?_, ⟨?_, ?_⟩, ?_⟩
  · intro H hH
    rcases Finset.mem_image.mp hH with ⟨j, _, rfl⟩
    exact ⟨_, _, _, topWalkOfSeq_isPath (waleckiSeq k hk j) (2 * k - 1) (waleckiSeq_inj k hk j), rfl⟩
  · intro H₁ h1 H₂ h2 hne
    rcases Finset.mem_image.mp h1 with ⟨j₁, _, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨j₂, _, rfl⟩
    have hjne : j₁ ≠ j₂ := fun h => hne (by subst h; rfl)
    change Disjoint (P j₁).edgeSet (P j₂).edgeSet
    rw [Set.disjoint_left]
    intro e he₁ he₂
    rw [topWalkOfSeq_mem_edgeSet] at he₁ he₂
    rcases he₁ with ⟨i₁, hi₁, rfl⟩
    rcases he₂ with ⟨i₂, hi₂, heq⟩
    have hsum1 := waleckiSeq_adj_sum k hk j₁ hi₁
    have hsum2 := waleckiSeq_adj_sum k hk j₂ hi₂
    have heq_sum : (waleckiSeq k hk j₁ i₁).val + (waleckiSeq k hk j₁ (i₁ + 1)).val =
        (waleckiSeq k hk j₂ i₂).val + (waleckiSeq k hk j₂ (i₂ + 1)).val := by
      simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at heq
      rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, h2]
      · rw [h1, h2, Nat.add_comm]
    rw [heq_sum, hsum2] at hsum1
    exact hjne (Fin.ext hsum1.symm)
  · ext e
    induction e using Sym2.ind with | _ a b =>
    simp only [D, Set.mem_iUnion, Finset.mem_image, Finset.mem_univ, true_and, exists_prop,
      SimpleGraph.mem_edgeSet, top_adj]
    constructor
    · rintro ⟨_, ⟨j, rfl⟩, he⟩
      rw [topWalkOfSeq_mem_edgeSet] at he
      rcases he with ⟨i, hi, heq⟩
      intro hab; subst hab
      have hne : waleckiSeq k hk j i ≠ waleckiSeq k hk j (i + 1) :=
        fun h => by have := waleckiSeq_inj k hk j i (i + 1) (by omega) (by omega) h; omega
      simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at heq
      rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact hne (h1.symm.trans h2)
      · exact hne (h2.symm.trans h1)
    · intro hab
      let j : Fin k := ⟨((a.val + b.val) % (2 * k)) / 2, Nat.div_lt_of_lt_mul (Nat.mod_lt _ (by omega))⟩
      obtain ⟨i, hi, heq⟩ := waleckiSeq_cover k hk a b hab
      exact ⟨P j, ⟨j, rfl⟩, (topWalkOfSeq_mem_edgeSet _ _ _ _).mpr ⟨i, hi, heq⟩⟩
  · exact le_trans Finset.card_image_le (by simp)

/-- Walecki's opened-Hamiltonian-cycle sequence on `Fin (2 * k + 1)` for path index `j : Fin k`:
visits `waleckiSeq j 1, ..., waleckiSeq j (2k - 1), last, waleckiSeq j 0`. -/
def waleckiOddSeq (k : ℕ) (hk : 0 < k) (j : Fin k) (i : ℕ) : Fin (2 * k + 1) :=
  if i < 2 * k - 1 then Fin.castSucc (waleckiSeq k hk j (i + 1))
  else if i = 2 * k - 1 then Fin.last (2 * k)
  else Fin.castSucc (waleckiSeq k hk j 0)

lemma waleckiOddSeq_inj (k : ℕ) (hk : 0 < k) (j : Fin k) :
    ∀ i₁ i₂, i₁ ≤ 2 * k → i₂ ≤ 2 * k →
      waleckiOddSeq k hk j i₁ = waleckiOddSeq k hk j i₂ → i₁ = i₂ := by
  intro i₁ i₂ h1 h2 heq
  unfold waleckiOddSeq at heq
  split_ifs at heq with a1 a2 a3 a4 a5 a6
  · have h := waleckiSeq_inj k hk j (i₁ + 1) (i₂ + 1) (by omega) (by omega) (Fin.castSucc_injective _ heq)
    omega
  · exact absurd heq (Fin.castSucc_ne_last _)
  · have h := waleckiSeq_inj k hk j (i₁ + 1) 0 (by omega) (by omega) (Fin.castSucc_injective _ heq)
    omega
  · exact absurd heq.symm (Fin.castSucc_ne_last _)
  · omega
  · exact absurd heq.symm (Fin.castSucc_ne_last _)
  · have h := waleckiSeq_inj k hk j 0 (i₂ + 1) (by omega) (by omega) (Fin.castSucc_injective _ heq)
    omega
  · exact absurd heq (Fin.castSucc_ne_last _)
  · omega

/-- Walecki's `(k + 1)`-path decomposition of `K_{2k+1}` (`k` opened Hamiltonian cycles + spine `0-1-...-k`). -/
lemma complete_odd_hasPathDecomp (k : ℕ) (hk : 0 < k) :
    HasPathDecomp (⊤ : SimpleGraph (Fin (2 * k + 1))) (k + 1) := by
  classical
  let P : Fin k → (⊤ : SimpleGraph (Fin (2 * k + 1))).Subgraph := fun j =>
    (topWalkOfSeq (waleckiOddSeq k hk j) (2 * k)
      (fun i hi h => by have := waleckiOddSeq_inj k hk j i (i + 1) (by omega) (by omega) h; omega)).toSubgraph
  let spineF : ℕ → Fin (2 * k + 1) := fun i => ⟨i % (2 * k + 1), Nat.mod_lt _ (by omega)⟩
  have hspine_inj : ∀ i₁ i₂, i₁ ≤ k → i₂ ≤ k → spineF i₁ = spineF i₂ → i₁ = i₂ := by
    intro i₁ i₂ h1 h2 heq
    have hv := congrArg Fin.val heq
    dsimp only [spineF] at hv
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hv
    exact hv
  let S_path : (⊤ : SimpleGraph (Fin (2 * k + 1))).Subgraph :=
    (topWalkOfSeq spineF k (fun i hi h => by have := hspine_inj i (i + 1) (by omega) (by omega) h; omega)).toSubgraph
  let D : Finset (⊤ : SimpleGraph (Fin (2 * k + 1))).Subgraph := insert S_path (Finset.univ.image P)
  -- Key endpoint values of `waleckiSeq k hk j` at `0`, `1`, and `2 * k - 1`:
  have hw0 : ∀ j : Fin k, (waleckiSeq k hk j 0).val = j.val := by
    intro j; unfold waleckiSeq; simp [Nat.mod_eq_of_lt (by omega : j.val < 2 * k)]
  have hw1 : ∀ j : Fin k, (waleckiSeq k hk j 1).val = j.val + 1 := by
    intro j; unfold waleckiSeq; simp [Nat.mod_eq_of_lt (by omega : j.val + 1 < 2 * k)]
  have hwlast : ∀ j : Fin k, (waleckiSeq k hk j (2 * k - 1)).val = j.val + k := by
    intro j; unfold waleckiSeq
    have hp : (2 * k - 1) % 2 ≠ 0 := by omega
    have hd : (2 * k - 1) / 2 = k - 1 := by omega
    simp only [hp, ↓reduceIte, hd]
    have : j.val + (k - 1) + 1 = j.val + k := by omega
    rw [this, Nat.mod_eq_of_lt (by omega)]
  -- Characterize edges of `P j`!
  have hP_edges : ∀ j : Fin k, ∀ e : Sym2 (Fin (2 * k + 1)), e ∈ (P j).edgeSet ↔
      (∃ i, 1 ≤ i ∧ i < 2 * k - 1 ∧ e = s(Fin.castSucc (waleckiSeq k hk j i), Fin.castSucc (waleckiSeq k hk j (i + 1)))) ∨
      e = s(Fin.castSucc (waleckiSeq k hk j (2 * k - 1)), Fin.last (2 * k)) ∨
      e = s(Fin.last (2 * k), Fin.castSucc (waleckiSeq k hk j 0)) := by
    intro j e
    rw [topWalkOfSeq_mem_edgeSet]
    constructor
    · rintro ⟨i, hi, rfl⟩
      by_cases h1 : i < 2 * k - 2
      · left; refine ⟨i + 1, by omega, by omega, ?_⟩
        unfold waleckiOddSeq
        have ha : i < 2 * k - 1 := by omega
        have hb : i + 1 < 2 * k - 1 := by omega
        simp only [ha, hb, ↓reduceIte]
      · by_cases h2 : i = 2 * k - 2
        · right; left; subst h2
          unfold waleckiOddSeq
          have ha : 2 * k - 2 < 2 * k - 1 := by omega
          have hc : 2 * k - 2 + 1 = 2 * k - 1 := by omega
          simp only [ha, hc, lt_irrefl, ↓reduceIte]
        · right; right
          have h3 : i = 2 * k - 1 := by omega
          subst h3
          unfold waleckiOddSeq
          have ha : ¬ (2 * k - 1 < 2 * k - 1) := by omega
          have hc : ¬ (2 * k - 1 + 1 = 2 * k - 1) := by omega
          have hd : ¬ (2 * k - 1 + 1 < 2 * k - 1) := by omega
          simp only [ha, hc, hd, ↓reduceIte]
    · rintro (⟨i, hi1, hi2, rfl⟩ | rfl | rfl)
      · refine ⟨i - 1, by omega, ?_⟩
        unfold waleckiOddSeq
        have ha : i - 1 < 2 * k - 1 := by omega
        have hc : i - 1 + 1 = i := by omega
        simp only [ha, hc, hi2, ↓reduceIte]
      · refine ⟨2 * k - 2, by omega, ?_⟩
        unfold waleckiOddSeq
        have ha : 2 * k - 2 < 2 * k - 1 := by omega
        have hc : 2 * k - 2 + 1 = 2 * k - 1 := by omega
        simp only [ha, hc, lt_irrefl, ↓reduceIte]
      · refine ⟨2 * k - 1, by omega, ?_⟩
        unfold waleckiOddSeq
        have ha : ¬ (2 * k - 1 < 2 * k - 1) := by omega
        have hc : ¬ (2 * k - 1 + 1 = 2 * k - 1) := by omega
        have hd : ¬ (2 * k - 1 + 1 < 2 * k - 1) := by omega
        simp only [ha, hc, hd, ↓reduceIte]
  -- Characterize edges of `S_path`: exact `i = 0` edges of `waleckiSeq j`!
  have hS_edges : ∀ e : Sym2 (Fin (2 * k + 1)), e ∈ S_path.edgeSet ↔
      ∃ j : Fin k, e = s(Fin.castSucc (waleckiSeq k hk j 0), Fin.castSucc (waleckiSeq k hk j 1)) := by
    intro e
    rw [topWalkOfSeq_mem_edgeSet]
    constructor
    · rintro ⟨i, hi, rfl⟩
      refine ⟨⟨i, hi⟩, ?_⟩
      have h0 : spineF i = Fin.castSucc (waleckiSeq k hk ⟨i, hi⟩ 0) := by
        apply Fin.ext; simp [spineF, hw0, Nat.mod_eq_of_lt (by omega : i < 2 * k + 1)]
      have h1 : spineF (i + 1) = Fin.castSucc (waleckiSeq k hk ⟨i, hi⟩ 1) := by
        apply Fin.ext; simp [spineF, hw1, Nat.mod_eq_of_lt (by omega : i + 1 < 2 * k + 1)]
      rw [h0, h1]
    · rintro ⟨j, rfl⟩
      refine ⟨j.val, j.isLt, ?_⟩
      have h0 : spineF j.val = Fin.castSucc (waleckiSeq k hk j 0) := by
        apply Fin.ext; simp [spineF, hw0, Nat.mod_eq_of_lt (by omega : j.val < 2 * k + 1)]
      have h1 : spineF (j.val + 1) = Fin.castSucc (waleckiSeq k hk j 1) := by
        apply Fin.ext; simp [spineF, hw1, Nat.mod_eq_of_lt (by omega : j.val + 1 < 2 * k + 1)]
      rw [h0, h1]
  -- Helper: two `castSucc` edges from `(j₁, i₁)` and `(j₂, i₂)` can only be equal if `j₁ = j₂ ∧ i₁ = i₂`!
  have hedge_unique : ∀ (j₁ j₂ : Fin k) (i₁ i₂ : ℕ), i₁ < 2 * k - 1 → i₂ < 2 * k - 1 →
      s(Fin.castSucc (waleckiSeq k hk j₁ i₁), Fin.castSucc (waleckiSeq k hk j₁ (i₁ + 1))) =
      s(Fin.castSucc (waleckiSeq k hk j₂ i₂), Fin.castSucc (waleckiSeq k hk j₂ (i₂ + 1))) →
      j₁ = j₂ ∧ i₁ = i₂ := by
    intro j₁ j₂ i₁ i₂ hi₁ hi₂ heq
    have heq' : s(waleckiSeq k hk j₁ i₁, waleckiSeq k hk j₁ (i₁ + 1)) =
        s(waleckiSeq k hk j₂ i₂, waleckiSeq k hk j₂ (i₂ + 1)) :=
      sym2_map_injective (Fin.castSucc_injective (2 * k)) heq
    have hsum1 := waleckiSeq_adj_sum k hk j₁ hi₁
    have hsum2 := waleckiSeq_adj_sum k hk j₂ hi₂
    have heq_sum : (waleckiSeq k hk j₁ i₁).val + (waleckiSeq k hk j₁ (i₁ + 1)).val =
        (waleckiSeq k hk j₂ i₂).val + (waleckiSeq k hk j₂ (i₂ + 1)).val := by
      simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at heq'
      rcases heq' with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, h2]
      · rw [h1, h2, Nat.add_comm]
    have hj : j₁ = j₂ := Fin.ext (by rw [← hsum1, heq_sum, hsum2])
    subst hj
    refine ⟨rfl, ?_⟩
    simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at heq'
    rcases heq' with ⟨h1, _⟩ | ⟨h1, h2⟩
    · exact waleckiSeq_inj k hk j₁ i₁ i₂ (by omega) (by omega) h1
    · have ha := waleckiSeq_inj k hk j₁ i₁ (i₂ + 1) (by omega) (by omega) h1
      have hb := waleckiSeq_inj k hk j₁ (i₁ + 1) i₂ (by omega) (by omega) h2
      omega
  refine ⟨D, ?_, ⟨?_, ?_⟩, ?_⟩
  · intro H hH
    rcases Finset.mem_insert.mp hH with rfl | himg
    · exact ⟨_, _, _, topWalkOfSeq_isPath spineF k hspine_inj, rfl⟩
    · rcases Finset.mem_image.mp himg with ⟨j, _, rfl⟩
      exact ⟨_, _, _, topWalkOfSeq_isPath (waleckiOddSeq k hk j) (2 * k) (waleckiOddSeq_inj k hk j), rfl⟩
  · intro H₁ h1 H₂ h2 hne
    simp only [D, Finset.mem_coe, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at h1 h2
    have hS_disj_P : ∀ j : Fin k, Disjoint S_path.edgeSet (P j).edgeSet := by
      intro j
      rw [Set.disjoint_left]
      intro e heS heP
      rw [hS_edges] at heS; rcases heS with ⟨j₀, rfl⟩
      rw [hP_edges] at heP
      rcases heP with ⟨i, hi1, hi2, heq⟩ | heq | heq
      · have ⟨_, hi0⟩ := hedge_unique j₀ j 0 i (by omega) hi2 heq
        omega
      · simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at heq
        rcases heq with ⟨_, h⟩ | ⟨h, _⟩ <;> exact Fin.castSucc_ne_last _ h
      · simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at heq
        rcases heq with ⟨h, _⟩ | ⟨_, h⟩ <;> exact Fin.castSucc_ne_last _ h
    rcases h1 with rfl | ⟨j₁, rfl⟩ <;> rcases h2 with rfl | ⟨j₂, rfl⟩
    · exact absurd rfl hne
    · exact hS_disj_P j₂
    · exact (hS_disj_P j₁).symm
    · have hjne : j₁ ≠ j₂ := fun h => hne (by subst h; rfl)
      change Disjoint (P j₁).edgeSet (P j₂).edgeSet
      rw [Set.disjoint_left]
      intro e he1 he2
      rw [hP_edges] at he1 he2
      rcases he1 with ⟨i₁, hi1a, hi1b, rfl⟩ | rfl | rfl <;>
      rcases he2 with ⟨i₂, hi2a, hi2b, heq⟩ | heq | heq
      · exact hjne (hedge_unique j₁ j₂ i₁ i₂ hi1b hi2b heq).1
      · simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at heq
        rcases heq with ⟨_, h⟩ | ⟨h, _⟩ <;> exact Fin.castSucc_ne_last _ h
      · simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at heq
        rcases heq with ⟨h, _⟩ | ⟨_, h⟩ <;> exact Fin.castSucc_ne_last _ h
      · simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at heq
        rcases heq with ⟨_, h⟩ | ⟨_, h⟩ <;> exact Fin.castSucc_ne_last _ h.symm
      · simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at heq
        rcases heq with ⟨h, _⟩ | ⟨h, _⟩
        · have hv := congrArg Fin.val (Fin.castSucc_injective _ h)
          rw [hwlast, hwlast] at hv; exact hjne (Fin.ext (by omega))
        · exact Fin.castSucc_ne_last _ h
      · simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at heq
        rcases heq with ⟨h, _⟩ | ⟨h, _⟩
        · exact Fin.castSucc_ne_last _ h
        · have hv := congrArg Fin.val (Fin.castSucc_injective _ h)
          rw [hwlast, hw0] at hv; omega
      · simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at heq
        rcases heq with ⟨h, _⟩ | ⟨h, _⟩ <;> exact Fin.castSucc_ne_last _ h.symm
      · simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at heq
        rcases heq with ⟨h, _⟩ | ⟨_, h⟩
        · exact Fin.castSucc_ne_last _ h.symm
        · have hv := congrArg Fin.val (Fin.castSucc_injective _ h)
          rw [hw0, hwlast] at hv; omega
      · simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at heq
        rcases heq with ⟨_, h⟩ | ⟨_, h⟩
        · have hv := congrArg Fin.val (Fin.castSucc_injective _ h)
          rw [hw0, hw0] at hv; exact hjne (Fin.ext hv)
        · exact Fin.castSucc_ne_last _ h
  · ext e
    induction e using Sym2.ind with | _ a b =>
    simp only [D, Set.mem_iUnion, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and,
      exists_prop, SimpleGraph.mem_edgeSet, top_adj]
    constructor
    · rintro ⟨H, rfl | ⟨j, rfl⟩, he⟩
      · rw [hS_edges] at he; rcases he with ⟨j, heq⟩
        intro hab; subst hab
        have hne : waleckiSeq k hk j 0 ≠ waleckiSeq k hk j 1 :=
          fun h => by have := waleckiSeq_inj k hk j 0 1 (by omega) (by omega) h; omega
        simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at heq
        rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact hne (Fin.castSucc_injective _ (h1.symm.trans h2))
        · exact hne (Fin.castSucc_injective _ (h2.symm.trans h1))
      · rw [topWalkOfSeq_mem_edgeSet] at he; rcases he with ⟨i, hi, heq⟩
        intro hab; subst hab
        have hne : waleckiOddSeq k hk j i ≠ waleckiOddSeq k hk j (i + 1) :=
          fun h => by have := waleckiOddSeq_inj k hk j i (i + 1) (by omega) (by omega) h; omega
        simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at heq
        rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact hne (h1.symm.trans h2)
        · exact hne (h2.symm.trans h1)
    · -- Split on whether `a` or `b` is `Fin.last (2 * k)`!
      refine Fin.lastCases ?_ (fun a' => ?_) a
      · -- `a = last`: then `b = castSucc b'`!
        refine Fin.lastCases (fun h => absurd rfl h) (fun b' _ => ?_) b
        by_cases hbk : b'.val < k
        · let j : Fin k := ⟨b'.val, hbk⟩
          refine ⟨P j, Or.inr ⟨j, rfl⟩, (hP_edges j _).mpr (Or.inr (Or.inr ?_))⟩
          have hb' : b' = waleckiSeq k hk j 0 := Fin.ext (hw0 j).symm
          rw [hb']
        · let j : Fin k := ⟨b'.val - k, by omega⟩
          refine ⟨P j, Or.inr ⟨j, rfl⟩, (hP_edges j _).mpr (Or.inr (Or.inl ?_))⟩
          have hb' : b' = waleckiSeq k hk j (2 * k - 1) := Fin.ext (by rw [hwlast]; dsimp only [j]; omega)
          rw [hb', Sym2.eq_swap]
      · refine Fin.lastCases (fun _ => ?_) (fun b' hab' => ?_) b
        · -- `a = castSucc a'`, `b = last`!
          by_cases hak : a'.val < k
          · let j : Fin k := ⟨a'.val, hak⟩
            refine ⟨P j, Or.inr ⟨j, rfl⟩, (hP_edges j _).mpr (Or.inr (Or.inr ?_))⟩
            have ha' : a' = waleckiSeq k hk j 0 := Fin.ext (hw0 j).symm
            rw [ha', Sym2.eq_swap]
          · let j : Fin k := ⟨a'.val - k, by omega⟩
            refine ⟨P j, Or.inr ⟨j, rfl⟩, (hP_edges j _).mpr (Or.inr (Or.inl ?_))⟩
            have ha' : a' = waleckiSeq k hk j (2 * k - 1) := Fin.ext (by rw [hwlast]; dsimp only [j]; omega)
            rw [ha']
        · -- Both `a = castSucc a'`, `b = castSucc b'`!
          have ha'b' : a' ≠ b' := fun h => hab' (congrArg Fin.castSucc h)
          let j : Fin k := ⟨((a'.val + b'.val) % (2 * k)) / 2, Nat.div_lt_of_lt_mul (Nat.mod_lt _ (by omega))⟩
          obtain ⟨i, hi, heq⟩ := waleckiSeq_cover k hk a' b' ha'b'
          have hmap : s(Fin.castSucc a', Fin.castSucc b') =
              s(Fin.castSucc (waleckiSeq k hk j i), Fin.castSucc (waleckiSeq k hk j (i + 1))) :=
            congrArg (Sym2.map Fin.castSucc) heq
          by_cases hi0 : i = 0
          · subst hi0
            exact ⟨S_path, Or.inl rfl, (hS_edges _).mpr ⟨j, hmap⟩⟩
          · exact ⟨P j, Or.inr ⟨j, rfl⟩, (hP_edges j _).mpr (Or.inl ⟨i, by omega, hi, hmap⟩)⟩
  · change (insert S_path (Finset.univ.image P)).card ≤ k + 1
    have h1 := Finset.card_insert_le S_path (Finset.univ.image P)
    have h2 : (Finset.univ.image P).card ≤ k := le_trans Finset.card_image_le (by simp)
    omega

/-- **Complete Graphs (`complete_hasGallaiDecomp`):**
Every complete graph `K_n` (`⊤ : SimpleGraph (Fin n)`) satisfies Gallai's Path Decomposition
Conjecture (`HasGallaiDecomp ⊤`, i.e., `≤ (n + 1) / 2` paths) via Walecki's explicit construction! -/
theorem complete_hasGallaiDecomp (n : ℕ) :
    HasGallaiDecomp (⊤ : SimpleGraph (Fin n)) := by
  by_cases hn : n ≤ 1
  · exact hasGallaiDecomp_of_card_le_one ⊤ (by simp; omega)
  · rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · have hk : 0 < k := by omega
      have h2k : k + k = 2 * k := by omega
      have heq : (⊤ : SimpleGraph (Fin (k + k))) ≃g (⊤ : SimpleGraph (Fin (2 * k))) :=
        { toEquiv := finCongr h2k
          map_rel_iff' := by intro a b; simp }
      have hW := complete_even_hasPathDecomp k hk
      have hG := HasPathDecomp.of_iso heq.symm hW
      unfold HasGallaiDecomp
      exact HasPathDecomp.mono hG (by simp; omega)
    · have hk : 0 < k := by omega
      have hW := complete_odd_hasPathDecomp k hk
      unfold HasGallaiDecomp
      exact HasPathDecomp.mono hW (by simp; omega)

end Erdos583.C2MinCE
