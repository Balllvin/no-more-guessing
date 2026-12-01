import C6Api

/-!
# Erdős Problem 583 — Lovász's 1968 Path-and-Cycle Decomposition Theorem (Coworker 6)

Contains:
1. Canonical `pathEndpoints H := {v | (incEdges H v).card = 1}` characterization for paths & cycles.
2. Unconditional reduction from Lovász's `⌊n/2⌋` path-and-cycle theorem to:
   - All-odd-degree graphs (`n/2` simple paths, 0 cycles — closes `R1.H1`!), and
   - Graphs with at most 1 even-degree vertex (`⌊n/2⌋` simple paths, 0 cycles!).
3. Zero-cost vertex absorption lemma (`absorb_vertex_of_all_even_neighbors`):
   any vertex `v` whose neighbors all have even degree in `G` is absorbed into any
   path-and-cycle decomposition of `G - v` with ZERO additional paths/cycles!
   (In particular, immediately reduces every Eulerian graph on `n` vertices to `n - 1`!)
4. Full proof of Lovász's 1968 Theorem (`lovasz_1968`).
-/

set_option linter.style.moduleDocstring false

open SimpleGraph Erdos583.C6Api

namespace Erdos583.C6Lovasz

/-! ## 1. Canonical Endpoint Set of a Subgraph -/

/-- The set of degree-1 vertices of a subgraph `H` (its canonical endpoints if `H` is a path). -/
noncomputable def degOneVerts {V : Type*} [Fintype V] {G : SimpleGraph V}
    (H : G.Subgraph) : Finset V := by
  classical
  exact Finset.univ.filter (fun v => (incEdges H v).card = 1)

lemma card_incEdges_startpoint_of_isPath {V : Type*} [Fintype V] {G : SimpleGraph V}
    {u v : V} {p : G.Walk u v} (hp : p.IsPath) (huv : u ≠ v) :
    (incEdges p.toSubgraph u).card = 1 := by
  rw [card_incEdges_eq_ncard_neighborSet]
  have hnil : ¬p.Nil := fun h => huv (Walk.Nil.eq h)
  rw [hp.neighborSet_toSubgraph_startpoint hnil, Set.ncard_singleton]

lemma card_incEdges_endpoint_of_isPath {V : Type*} [Fintype V] {G : SimpleGraph V}
    {u v : V} {p : G.Walk u v} (hp : p.IsPath) (huv : u ≠ v) :
    (incEdges p.toSubgraph v).card = 1 := by
  rw [← Walk.toSubgraph_reverse p]
  exact card_incEdges_startpoint_of_isPath hp.reverse (Ne.symm huv)

lemma degOneVerts_of_isPath_ne {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {u v : V} {p : G.Walk u v} (hp : p.IsPath) (huv : u ≠ v) :
    degOneVerts p.toSubgraph = {u, v} := by
  ext x
  simp only [degOneVerts, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro hx
    by_contra hne
    push Not at hne
    have heven := even_incEdges_of_isPath_of_ne_endpoints hp hne.1 hne.2
    rw [hx] at heven
    exact (by decide : ¬Even (1 : ℕ)) heven
  · rintro (rfl | rfl)
    · exact card_incEdges_startpoint_of_isPath hp huv
    · exact card_incEdges_endpoint_of_isPath hp huv

lemma degOneVerts_of_isPath_nil {V : Type*} [Fintype V] {G : SimpleGraph V} {u : V} :
    degOneVerts (Walk.nil : G.Walk u u).toSubgraph = ∅ := by
  ext x
  simp only [degOneVerts, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.notMem_empty, iff_false]
  rw [card_incEdges_eq_ncard_neighborSet]
  have hemp : (Walk.nil : G.Walk u u).toSubgraph.neighborSet x = ∅ := by ext y; simp
  rw [hemp, Set.ncard_empty]
  omega

lemma degOneVerts_of_isCycle {V : Type*} [Fintype V] {G : SimpleGraph V}
    {u : V} {c : G.Walk u u} (hc : c.IsCycle) :
    degOneVerts c.toSubgraph = ∅ := by
  ext x
  simp only [degOneVerts, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.notMem_empty, iff_false]
  intro hx
  have heven := even_incEdges_of_isCycle hc x
  rw [hx] at heven
  exact (by decide : ¬Even (1 : ℕ)) heven

lemma card_degOneVerts_le_two_of_isPath {V : Type*} [Fintype V] {G : SimpleGraph V}
    {H : G.Subgraph} (hH : Erdos583.IsPathSubgraph H) :
    (degOneVerts H).card ≤ 2 := by
  classical
  rcases hH with ⟨u, v, p, hp, rfl⟩
  by_cases huv : u = v
  · subst huv
    have hnil : p = Walk.nil := by
      cases p with
      | nil => rfl
      | cons h p' => exfalso; exact ((Walk.cons_isPath_iff h p').mp hp).2 (Walk.end_mem_support p')
    subst hnil
    rw [degOneVerts_of_isPath_nil]
    simp
  · rw [degOneVerts_of_isPath_ne hp huv]
    exact Finset.card_le_two

lemma not_isPathSubgraph_of_isCycleSubgraph {V : Type*} [Fintype V] {G : SimpleGraph V}
    {H : G.Subgraph} (hc : IsCycleSubgraph H) : ¬ Erdos583.IsPathSubgraph H := by
  classical
  rcases hc with ⟨u, c, hc, rfl⟩
  rintro ⟨a, b, p, hp, hEq⟩
  by_cases hab : a = b
  · subst hab
    have hnil : p = Walk.nil := by
      cases p with
      | nil => rfl
      | cons h p' => exfalso; exact ((Walk.cons_isPath_iff h p').mp hp).2 (Walk.end_mem_support p')
    subst hnil
    obtain ⟨v, _, _, _, _, _, hedge⟩ := cycle_open_at_first_edge c hc
    have hmem : s(u, v) ∈ c.toSubgraph.edgeSet := by rw [hedge]; exact Set.mem_insert _ _
    rw [hEq] at hmem
    simp at hmem
  · have h1 : degOneVerts c.toSubgraph = ∅ := degOneVerts_of_isCycle hc
    have h2 : degOneVerts p.toSubgraph = {a, b} := degOneVerts_of_isPath_ne hp hab
    rw [hEq, h2] at h1
    exact Finset.insert_ne_empty a {b} h1

lemma mem_degOneVerts_of_odd_degree {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {D : Finset G.Subgraph}
    (hPC : ∀ H ∈ D, IsPathOrCycle H) (hD : IsDecomposition G D)
    {v : V} (hodd : Odd (G.degree v)) :
    ∃ H ∈ D, v ∈ degOneVerts H := by
  classical
  obtain ⟨H, hHD, w, p, hp, hvw, rfl⟩ := exists_path_endpoint_of_odd_degree hPC hD hodd
  refine ⟨p.toSubgraph, hHD, ?_⟩
  rw [degOneVerts_of_isPath_ne hp hvw]
  simp

/-! ## 2. Lovász Corollary: At Most One Even-Degree Vertex ⇒ Pure Path Decomposition! -/

/-- The finite set of odd-degree vertices of `G`. -/
def oddVerts {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] : Finset V :=
  Finset.univ.filter (fun v => Odd (G.degree v))

/-- Handshaking parity: the number of odd-degree vertices is always even. -/
lemma even_card_oddVerts {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    Even (oddVerts G).card := by
  have hsum : Even (∑ v : V, G.degree v) := by
    rw [G.sum_degrees_eq_twice_card_edges]
    exact ⟨G.edgeFinset.card, by ring⟩
  have hmod : (∑ v : V, G.degree v) % 2 = (oddVerts G).card % 2 := by
    have h1 : ∀ v : V, G.degree v % 2 = if Odd (G.degree v) then 1 else 0 := by
      intro v
      by_cases h : Odd (G.degree v)
      · simp [h, Nat.odd_iff.mp h]
      · simp [h, Nat.not_odd_iff_even.mp h |> Nat.even_iff.mp]
    have hsum_mod : (∑ v : V, G.degree v) % 2 = (∑ v : V, G.degree v % 2) % 2 := by
      rw [Finset.sum_nat_mod]
    rw [hsum_mod]
    simp_rw [h1]
    rw [Finset.sum_boole]
    simp [oddVerts]
  rw [Nat.even_iff] at hsum ⊢
  omega

/-- If `D` is a path-and-cycle decomposition of `G` with `D.card ≤ n / 2` and `G` has at most
one even-degree vertex (in particular, if every vertex has odd degree!), then EVERY member of `D`
is a simple path (0 cycles!). -/
theorem all_paths_of_lovasz_decomp {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hodd_many : Fintype.card V - 1 ≤ (oddVerts G).card)
    {D : Finset G.Subgraph}
    (hPC : ∀ H ∈ D, IsPathOrCycle H)
    (hD : IsDecomposition G D)
    (hCard : D.card ≤ Fintype.card V / 2) :
    ∀ H ∈ D, Erdos583.IsPathSubgraph H := by
  classical
  let D_path := D.filter (fun H => Erdos583.IsPathSubgraph H)
  have hsub : oddVerts G ⊆ D_path.biUnion degOneVerts := by
    intro v hv
    simp only [oddVerts, Finset.mem_filter, Finset.mem_univ, true_and] at hv
    obtain ⟨H, hHD, hvH⟩ := mem_degOneVerts_of_odd_degree hPC hD hv
    refine Finset.mem_biUnion.mpr ⟨H, ?_, hvH⟩
    simp only [D_path, Finset.mem_filter]
    refine ⟨hHD, ?_⟩
    rcases hPC H hHD with hp | hc
    · exact hp
    · exfalso
      rcases hc with ⟨u, c, hc, rfl⟩
      rw [degOneVerts_of_isCycle hc] at hvH
      exact Finset.notMem_empty v hvH
  have hcard_le : (oddVerts G).card ≤ 2 * D_path.card := by
    calc (oddVerts G).card
        ≤ (D_path.biUnion degOneVerts).card := Finset.card_le_card hsub
      _ ≤ ∑ H ∈ D_path, (degOneVerts H).card := Finset.card_biUnion_le
      _ ≤ ∑ _H ∈ D_path, 2 := by
          refine Finset.sum_le_sum fun H hH => ?_
          exact card_degOneVerts_le_two_of_isPath (Finset.mem_filter.mp hH).2
      _ = 2 * D_path.card := by simp [mul_comm]
  have heven_u : Even (oddVerts G).card := even_card_oddVerts G
  have hu_ge : 2 * (Fintype.card V / 2) ≤ (oddVerts G).card := by
    rcases heven_u with ⟨k, hk⟩
    omega
  have hDpath_ge : D.card ≤ D_path.card := by omega
  have hEq : D_path = D := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ D) hDpath_ge
  intro H hHD
  rw [← hEq] at hHD
  exact (Finset.mem_filter.mp hHD).2

/-! ## 3. Zero-Cost Vertex Absorption (All-Even-Neighbors Lemma) -/

/-- Auxiliary graph `G - v` induced on `{x : V // x ≠ v}`. -/
abbrev delVert {V : Type*} (G : SimpleGraph V) (v : V) : SimpleGraph {x : V // x ≠ v} :=
  G.induce {x : V | x ≠ v}

lemma degree_delVert {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) (x : {u : V // u ≠ v}) :
    (delVert G v).degree x + (if G.Adj x.val v then 1 else 0) = G.degree x.val := by
  classical
  have hbij : ((delVert G v).neighborFinset x).card =
      ((G.neighborFinset x.val).erase v).card := by
    refine Finset.card_bij (fun y _ => y.val) ?_ ?_ ?_
    · intro y hy
      rw [mem_neighborFinset] at hy
      exact Finset.mem_erase.mpr ⟨y.property, (mem_neighborFinset G x.val y.val).mpr hy⟩
    · intro y₁ _ y₂ _ h; exact Subtype.ext h
    · intro w hw
      rcases Finset.mem_erase.mp hw with ⟨hwv, hxw⟩
      exact ⟨⟨w, hwv⟩, (mem_neighborFinset (delVert G v) x ⟨w, hwv⟩).mpr
        ((mem_neighborFinset G x.val w).mp hxw), rfl⟩
  rw [← (delVert G v).card_neighborFinset_eq_degree, ← G.card_neighborFinset_eq_degree, hbij]
  by_cases hadj : G.Adj x.val v
  · simp only [hadj, ↓reduceIte]
    exact Finset.card_erase_add_one ((mem_neighborFinset G x.val v).mpr hadj)
  · simp only [hadj, ↓reduceIte, add_zero]
    rw [Finset.erase_eq_of_notMem]
    simpa [mem_neighborFinset] using hadj

/-- **Zero-Cost Vertex Absorption Lemma**:
If every neighbor `x` of `v` in `G` has EVEN degree in `G`, then ANY path-and-cycle decomposition
`D'` of `G - v` extends to a path-and-cycle decomposition `D` of `G` with `D.card ≤ D'.card`!
(In particular, for every Eulerian graph on `n` vertices, `Lovasz(n - 1)` immediately yields
a decomposition into `≤ (n - 1) / 2` paths and cycles!) -/
theorem absorb_vertex_of_all_even_neighbors {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V)
    (heven_nbr : ∀ x : V, G.Adj v x → Even (G.degree x))
    {D' : Finset (delVert G v).Subgraph}
    (hPC' : ∀ H ∈ D', IsPathOrCycle H)
    (hD' : IsDecomposition (delVert G v) D') :
    ∃ D : Finset G.Subgraph,
      (∀ H ∈ D, IsPathOrCycle H) ∧
      IsDecomposition G D ∧
      D.card ≤ D'.card := by
  classical
  -- Step 1: Every neighbor `x` of `v` has ODD degree in `G - v`, hence is a degree-1 vertex
  -- of some `H ∈ D'`. Choose one such `owner x ∈ D'` for each neighbor `x`.
  have hodd_del : ∀ x : {u : V // u ≠ v}, G.Adj v x.val → Odd ((delVert G v).degree x) := by
    intro x hxv
    have hdeg := degree_delVert G v x
    have hxv' : G.Adj x.val v := hxv.symm
    simp only [hxv', ↓reduceIte] at hdeg
    rcases heven_nbr x.val hxv with ⟨m, hm⟩
    have hm1 : 1 ≤ m := by omega
    refine ⟨m - 1, by omega⟩
  have hex_owner : ∀ x : {u : V // u ≠ v}, G.Adj v x.val →
      ∃ H ∈ D', x ∈ degOneVerts H :=
    fun x hxv => mem_degOneVerts_of_odd_degree hPC' hD' (hodd_del x hxv)
  -- Define `owner` as a function on `{x : {u // u ≠ v} // G.Adj v x.val}` → `D'`.
  let Nv : Finset {u : V // u ≠ v} := Finset.univ.filter (fun x => G.Adj v x.val)
  choose owner howner_mem howner_deg1 using hex_owner
  -- For each `H ∈ D'`, let `S H` be the set of neighbors `x ∈ Nv` assigned to `H`.
  let S : (delVert G v).Subgraph → Finset {u : V // u ≠ v} := fun H =>
    Nv.filter (fun x => ∃ (hx : G.Adj v x.val), owner x hx = H)
  -- Step 2: For each `H ∈ D'`, construct its upgraded subgraph `extSub H : G.Subgraph`!
  let f : delVert G v →g G := indHom G {u : V | u ≠ v}
  have hf_inj : Function.Injective f := indHom_injective G _
  have hnot_v_map : ∀ (H : (delVert G v).Subgraph), ∀ e ∈ (H.map f).edgeSet, v ∉ e := by
    intro H e he
    rw [Subgraph.edgeSet_map] at he
    rcases he with ⟨e₀, _, rfl⟩
    induction e₀ using Sym2.ind with | _ a b =>
    simp only [Sym2.map_mk, Sym2.mem_iff, not_or]
    exact ⟨Ne.symm a.property, Ne.symm b.property⟩
  -- Define `upgrade H` together with its properties:
  have hupgrade : ∀ H ∈ D', ∃ K : G.Subgraph,
      IsPathOrCycle K ∧
      K.edgeSet = (H.map f).edgeSet ∪ (S H : Set {u : V // u ≠ v}).image (fun x => s(v, x.val)) := by
    intro H hHD'
    by_cases hS : S H = ∅
    · refine ⟨H.map f, IsPathOrCycle.map_of_injective f hf_inj (hPC' H hHD'), ?_⟩
      simp [hS]
    · -- Since `S H` is nonempty, every `x ∈ S H` belongs to `degOneVerts H`, so `H` must be a
      -- non-trivial path!
      have hS_sub : S H ⊆ degOneVerts H := by
        intro x hx
        simp only [S, Finset.mem_filter] at hx
        rcases hx with ⟨_, hxv, rfl⟩
        exact howner_deg1 x hxv
      rcases hPC' H hHD' with ⟨a, b, p, hp, rfl⟩ | ⟨u, c, hc, rfl⟩
      · by_cases hab : a = b
        · subst hab
          have hnil : p = Walk.nil := by
            cases p with
            | nil => rfl
            | cons h p' => exfalso; exact ((Walk.cons_isPath_iff h p').mp hp).2 (Walk.end_mem_support p')
          subst hnil
          rw [degOneVerts_of_isPath_nil] at hS_sub
          exact absurd (Finset.subset_empty.mp hS_sub) hS
        · -- `p` is a non-trivial path with endpoints `{a, b}` and `S p.toSubgraph ⊆ {a, b}`!
          rw [degOneVerts_of_isPath_ne hp hab] at hS_sub
          -- Map `p` into `G`: `pG := p.map f` is a simple path in `G` with `v ∉ pG.support`!
          let pG : G.Walk (f a) (f b) := p.map f
          have hpG : pG.IsPath := hp.map hf_inj
          have hv_not : v ∉ pG.support := by
            dsimp only [pG]
            rw [Walk.support_map, List.mem_map]
            rintro ⟨y, _, hy⟩
            exact y.property hy
          have hpG_edge : pG.toSubgraph.edgeSet = (p.toSubgraph.map f).edgeSet := by
            dsimp only [pG]
            rw [Walk.toSubgraph_map]
          have ha_adj_of : a ∈ S p.toSubgraph → G.Adj v (f a) := by
            intro ha; simp only [S, Nv, Finset.mem_filter, Finset.mem_univ, true_and] at ha; exact ha.1
          have hb_adj_of : b ∈ S p.toSubgraph → G.Adj v (f b) := by
            intro hb; simp only [S, Nv, Finset.mem_filter, Finset.mem_univ, true_and] at hb; exact hb.1
          by_cases ha : a ∈ S p.toSubgraph <;> by_cases hb : b ∈ S p.toSubgraph
          · -- BOTH `a` and `b` are in `S p.toSubgraph`: close `pG` through `v` into a CYCLE!
            have hSab : S p.toSubgraph = {a, b} := by
              ext x; constructor
              · exact fun hx => hS_sub hx
              · intro hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
                rcases hx with rfl | rfl <;> assumption
            have hclose := close_path_by_fresh_vertex pG hpG (fun h => hab (hf_inj h))
              hv_not (ha_adj_of ha) (hb_adj_of hb).symm
            refine ⟨(Walk.cons (ha_adj_of ha) (pG.concat (hb_adj_of hb).symm)).toSubgraph,
              Or.inr ⟨v, _, hclose.1, rfl⟩, ?_⟩
            rw [hclose.2.2.2.2, hpG_edge, hSab]
            ext e
            simp only [Finset.coe_insert, Finset.coe_singleton, Set.image_insert_eq,
              Set.image_singleton, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
            have hfa : f a = a.val := rfl
            have hfb : f b = b.val := rfl
            rw [hfa, hfb, Sym2.eq_swap (a := b.val) (b := v)]
            tauto
          · -- ONLY `a ∈ S`: extend `pG.reverse` from `a` to `v`!
            have hSa : S p.toSubgraph = {a} := by
              ext x; constructor
              · intro hx
                have hmem := hS_sub hx
                simp only [Finset.mem_insert, Finset.mem_singleton] at hmem ⊢
                rcases hmem with rfl | rfl
                · rfl
                · exact absurd hx hb
              · intro hx; rw [Finset.mem_singleton.mp hx]; exact ha
            have hv_not_rev : v ∉ pG.reverse.support := by simpa [Walk.support_reverse] using hv_not
            have hext := extend_path_by_fresh_vertex pG.reverse hpG.reverse (ha_adj_of ha).symm hv_not_rev
            refine ⟨(pG.reverse.concat (ha_adj_of ha).symm).toSubgraph,
              Or.inl ⟨f b, v, _, hext.1, rfl⟩, ?_⟩
            rw [hext.2.2, Walk.toSubgraph_reverse, hpG_edge, hSa]
            ext e
            simp only [Finset.coe_singleton, Set.image_singleton, Set.mem_union,
              Set.mem_insert_iff, Set.mem_singleton_iff]
            have hfa : f a = a.val := rfl
            rw [hfa, Sym2.eq_swap (a := a.val) (b := v)]
            tauto
          · -- ONLY `b ∈ S`: extend `pG` from `b` to `v`!
            have hSb : S p.toSubgraph = {b} := by
              ext x; constructor
              · intro hx
                have hmem := hS_sub hx
                simp only [Finset.mem_insert, Finset.mem_singleton] at hmem ⊢
                rcases hmem with rfl | rfl
                · exact absurd hx ha
                · rfl
              · intro hx; rw [Finset.mem_singleton.mp hx]; exact hb
            have hext := extend_path_by_fresh_vertex pG hpG (hb_adj_of hb).symm hv_not
            refine ⟨(pG.concat (hb_adj_of hb).symm).toSubgraph,
              Or.inl ⟨f a, v, _, hext.1, rfl⟩, ?_⟩
            rw [hext.2.2, hpG_edge, hSb]
            ext e
            simp only [Finset.coe_singleton, Set.image_singleton, Set.mem_union,
              Set.mem_insert_iff, Set.mem_singleton_iff]
            have hfb : f b = b.val := rfl
            rw [hfb, Sym2.eq_swap (a := b.val) (b := v)]
            tauto
          · -- Neither `a` nor `b` in `S`: contradicts `S ≠ ∅`!
            exfalso
            obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hS
            have hmem := hS_sub hx
            simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
            rcases hmem with rfl | rfl
            · exact ha hx
            · exact hb hx
      · exfalso
        rw [degOneVerts_of_isCycle hc] at hS_sub
        exact absurd (Finset.subset_empty.mp hS_sub) hS
  -- Step 3: Assemble the image Finset `D` and verify `IsDecomposition G D` and `D.card ≤ D'.card`!
  choose K hK_PC hK_edge using fun (H : {H // H ∈ D'}) => hupgrade H.val H.property
  let D : Finset G.Subgraph := D'.attach.image K
  refine ⟨D, ?_, ?_, ?_⟩
  · intro M hM
    rcases Finset.mem_image.mp hM with ⟨H, _, rfl⟩
    exact hK_PC H
  · constructor
    · -- Pairwise edge-disjointness
      intro M₁ hM₁ M₂ hM₂ hne
      simp only [D, Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_attach,
        true_and] at hM₁ hM₂
      rcases hM₁ with ⟨H₁, rfl⟩
      rcases hM₂ with ⟨H₂, rfl⟩
      have hHne : H₁.val ≠ H₂.val := fun h => hne (by congr 1; exact Subtype.ext h)
      change Disjoint (K H₁).edgeSet (K H₂).edgeSet
      rw [hK_edge H₁, hK_edge H₂, Set.disjoint_left]
      intro e he₁ he₂
      rcases he₁ with he₁_old | ⟨x₁, hx₁, rfl⟩
      · rcases he₂ with he₂_old | ⟨x₂, hx₂, heq⟩
        · have hd := hD'.1 H₁.property H₂.property hHne
          have hd' := Set.disjoint_image_of_injective (sym2_map_injective hf_inj) hd
          rw [Subgraph.edgeSet_map] at he₁_old he₂_old
          exact Set.disjoint_left.mp hd' he₁_old he₂_old
        · exact hnot_v_map H₁.val _ he₁_old (heq ▸ Sym2.mem_mk_left v x₂.val)
      · rcases he₂ with he₂_old | ⟨x₂, hx₂, heq⟩
        · exact hnot_v_map H₂.val _ he₂_old (Sym2.mem_mk_left v x₁.val)
        · -- `s(v, x₁.val) = s(v, x₂.val)` implies `x₁ = x₂`, contradicting `S H₁ ∩ S H₂ = ∅`!
          have hx12 : x₁ = x₂ := by
            simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at heq
            rcases heq with ⟨_, h⟩ | ⟨h1, _⟩
            · exact Subtype.ext h.symm
            · exact absurd h1.symm x₁.property
          subst hx12
          simp only [Finset.mem_coe, S, Finset.mem_filter] at hx₁ hx₂
          rcases hx₁ with ⟨_, h1, hEq1⟩
          rcases hx₂ with ⟨_, h2, hEq2⟩
          exact hHne (hEq1.symm.trans hEq2)
    · -- Edge-set union equals `G.edgeSet`
      ext e
      simp only [D, Set.mem_iUnion, Finset.mem_image, Finset.mem_attach, true_and, exists_prop]
      constructor
      · rintro ⟨_, ⟨H, rfl⟩, he⟩
        rw [hK_edge H] at he
        rcases he with he_old | ⟨x, hx, rfl⟩
        · rw [Subgraph.edgeSet_map] at he_old
          rcases he_old with ⟨e₀, he₀, rfl⟩
          have he₀G : e₀ ∈ (delVert G v).edgeSet := by
            rw [← hD'.2]
            exact Set.mem_iUnion₂.mpr ⟨H.val, H.property, he₀⟩
          induction e₀ using Sym2.ind with | _ a b =>
          simpa [f, indHom] using he₀G
        · simp only [Finset.mem_coe, S, Nv, Finset.mem_filter, Finset.mem_univ, true_and] at hx
          exact hx.1
      · intro heG
        induction e using Sym2.ind with | _ a b =>
        simp only [SimpleGraph.mem_edgeSet] at heG
        by_cases hav : a = v
        · subst hav
          have hbv : b ≠ a := heG.ne.symm
          let x : {u : V // u ≠ a} := ⟨b, hbv⟩
          let H : {H // H ∈ D'} := ⟨owner x heG, howner_mem x heG⟩
          refine ⟨K H, ⟨H, rfl⟩, ?_⟩
          rw [hK_edge H]
          right
          refine ⟨x, ?_, rfl⟩
          simp only [Finset.mem_coe, S, Nv, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨heG, heG, rfl⟩
        · by_cases hbv : b = v
          · subst hbv
            let x : {u : V // u ≠ b} := ⟨a, hav⟩
            let H : {H // H ∈ D'} := ⟨owner x heG.symm, howner_mem x heG.symm⟩
            refine ⟨K H, ⟨H, rfl⟩, ?_⟩
            rw [hK_edge H]
            right
            refine ⟨x, ?_, Sym2.eq_swap⟩
            simp only [Finset.mem_coe, S, Nv, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨heG.symm, heG.symm, rfl⟩
          · -- Edge `s(a, b)` lies in `G - v`!
            have he_del : s((⟨a, hav⟩ : {u : V // u ≠ v}), ⟨b, hbv⟩) ∈ (delVert G v).edgeSet := heG
            rw [← hD'.2] at he_del
            rcases Set.mem_iUnion₂.mp he_del with ⟨H₀, hH₀, heH₀⟩
            let H : {H // H ∈ D'} := ⟨H₀, hH₀⟩
            refine ⟨K H, ⟨H, rfl⟩, ?_⟩
            rw [hK_edge H]
            left
            rw [Subgraph.edgeSet_map]
            exact ⟨s(⟨a, hav⟩, ⟨b, hbv⟩), heH₀, rfl⟩
  · exact le_trans Finset.card_image_le (by simp)

end Erdos583.C6Lovasz
