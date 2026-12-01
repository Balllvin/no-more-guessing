import C3Cactus

/-!
# Erdős Problem 583 — `PTree` for All 2-Connected Graphs with `Δ ≤ 2` (Coworker 3)

Proves (zero `sorry`, zero warnings, standard axioms `[propext, Classical.choice, Quot.sound]`):
1. `isCycleGraph_of_connected_two_regular`: Every finite connected 2-regular simple graph is a
   simple cycle graph (`IsCycleGraph B`, i.e., admits a Hamiltonian cycle containing all edges).
2. `pTree_of_connected_two_regular`: Every finite connected 2-regular graph satisfies
   `C5BlockReduction.PTree B`.
3. `pTree_of_two_connected_max_deg_le_two`: Every 2-connected graph `B` with `∀ v, B.degree v ≤ 2`
   satisfies `C5BlockReduction.PTree B` (immediately eliminates all `Δ(B) ≤ 2` blocks from any
   2-connected `PTree` reduction hypothesis!).
4. `erdos_583_of_max_deg_le_two`: Unconditional proof of `Erdos583.erdos_583` for all finite
   connected graphs with `Δ(G) ≤ 2`.
-/

set_option linter.style.moduleDocstring false

open SimpleGraph Erdos583.C6Api Erdos583.C5BlockReduction Erdos583.C5BlockExt Erdos583.C5K4
  Erdos583.C3Cactus

namespace Erdos583.C3Deg2Block

/-- In a simple path `Walk.cons h p'` starting at `a`, the unique edge of the path incident to `a`
is the first edge `s(a, b)`. -/
private lemma eq_of_mem_edges_cons_isPath {W : Type*} {B : SimpleGraph W}
    {a b c : W} {h : B.Adj a b} {p' : B.Walk b c}
    (hp : (Walk.cons h p').IsPath) {z : W} (hz : s(a, z) ∈ (Walk.cons h p').edges) :
    z = b := by
  rw [Walk.edges_cons, List.mem_cons] at hz
  rcases hz with heq | hmem
  · simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at heq
    rcases heq with ⟨_, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact absurd rfl h.ne
  · exfalso
    have ha_supp : a ∈ p'.support := Walk.fst_mem_support_of_mem_edges p' hmem
    have hnd := hp.support_nodup
    rw [Walk.support_cons, List.nodup_cons] at hnd
    exact hnd.1 ha_supp

/-- Every internal vertex `w` of a simple path `p : B.Walk u v` (`w ≠ u`, `w ≠ v`) has two
distinct neighbors `x, y` whose edges to `w` both belong to `p.edges`. -/
private lemma exists_two_edges_of_internal {W : Type*} {B : SimpleGraph W} :
    ∀ {u v : W} (p : B.Walk u v), p.IsPath →
      ∀ {w : W}, w ∈ p.support → w ≠ u → w ≠ v →
        ∃ x y : W, x ≠ y ∧ s(x, w) ∈ p.edges ∧ s(y, w) ∈ p.edges
  | _, _, Walk.nil, _, _, hw, hwu, _ => by
    simp only [Walk.support_nil, List.mem_singleton] at hw
    exact absurd hw hwu
  | u, v, Walk.cons (v := b) h_ub p', hp, w, hw, hwu, hwv => by
    have hnd := hp.support_nodup
    rw [Walk.support_cons, List.nodup_cons] at hnd
    rw [Walk.support_cons, List.mem_cons] at hw
    have hw' : w ∈ p'.support := hw.resolve_left hwu
    by_cases hwb : w = b
    · subst hwb
      cases p' with
      | nil => exact absurd rfl hwv
      | @cons _ c _ h_wc p'' =>
        refine ⟨u, c, ?_, ?_, ?_⟩
        · intro huc
          subst huc
          exact hnd.1 (by simp)
        · rw [Walk.edges_cons]; exact List.mem_cons_self
        · rw [Walk.edges_cons, Walk.edges_cons]
          exact List.mem_cons_of_mem _ (by rw [Sym2.eq_swap]; exact List.mem_cons_self)
    · obtain ⟨x, y, hxy, hx, hy⟩ :=
        exists_two_edges_of_internal p' hp.of_cons hw' hwb hwv
      exact ⟨x, y, hxy, List.mem_cons_of_mem _ hx, List.mem_cons_of_mem _ hy⟩

/-- Every finite connected 2-regular simple graph is a simple cycle graph (`IsCycleGraph`). -/
theorem isCycleGraph_of_connected_two_regular {W : Type*} [Fintype W] [DecidableEq W]
    (B : SimpleGraph W) [DecidableRel B.Adj]
    (hConn : B.Connected) (hDeg : ∀ v : W, B.degree v = 2) :
    IsCycleGraph B := by
  classical
  -- Step 1: Pick a longest simple path `p : B.Walk u v`.
  let P_len : ℕ → Prop := fun n => ∃ (u v : W) (p : B.Walk u v), p.IsPath ∧ p.length = n
  let S : Finset ℕ := (Finset.range (Fintype.card W)).filter P_len
  obtain ⟨v₀⟩ := hConn.nonempty
  have h0S : 0 ∈ S := by
    simp only [S, Finset.mem_filter, Finset.mem_range, P_len]
    exact ⟨Fintype.card_pos_iff.mpr ⟨v₀⟩, v₀, v₀, Walk.nil, Walk.IsPath.nil, rfl⟩
  obtain ⟨m, hmS, hmMax⟩ := S.exists_max_image id ⟨0, h0S⟩
  simp only [S, Finset.mem_filter, Finset.mem_range, P_len] at hmS
  obtain ⟨_, u, v, p, hp, hplen⟩ := hmS
  have hp_max : ∀ {a b : W} (q : B.Walk a b), q.IsPath → q.length ≤ p.length := by
    intro a b q hq
    have hq_lt : q.length < Fintype.card W := by
      have hcard : q.support.toFinset.card ≤ Fintype.card W := Finset.card_le_univ _
      rw [List.toFinset_card_of_nodup hq.support_nodup, Walk.length_support] at hcard
      omega
    have hqS : q.length ∈ S := by
      simp only [S, Finset.mem_filter, Finset.mem_range, P_len]
      exact ⟨hq_lt, a, b, q, hq, rfl⟩
    have := hmMax q.length hqS
    dsimp only [id] at this
    omega
  -- Step 2: `p.length ≥ 1` since `B.degree v = 2 > 0`.
  have hp_pos : 1 ≤ p.length := by
    by_contra h0
    have hlen0 : p.length = 0 := by omega
    have hcardv : (B.neighborFinset v).card = 2 := by
      rw [card_neighborFinset_eq_degree]; exact hDeg v
    obtain ⟨w, hw⟩ := Finset.card_pos.mp (by omega : 0 < (B.neighborFinset v).card)
    have hvw : B.Adj v w := (mem_neighborFinset B v w).mp hw
    have hq_path : (Walk.cons hvw Walk.nil).IsPath :=
      Walk.IsPath.cons Walk.IsPath.nil (by simp [hvw.ne])
    have := hp_max (Walk.cons hvw Walk.nil) hq_path
    simp only [Walk.length_cons, Walk.length_nil] at this
    omega
  -- Step 3: Decompose `p.reverse` at `v` to get `prev` with `s(v, prev) ∈ p.edges`.
  have hrev_path : p.reverse.IsPath := hp.reverse
  cases hrev : p.reverse with
  | nil =>
    have := congrArg Walk.length hrev
    simp only [Walk.length_reverse, Walk.length_nil] at this
    omega
  | @cons _ prev _ h_vp q' =>
    have hrev_path' : (Walk.cons h_vp q').IsPath := hrev ▸ hrev_path
    have hvp_mem : s(v, prev) ∈ p.edges := by
      rw [← List.mem_reverse, ← Walk.edges_reverse, hrev, Walk.edges_cons]
      exact List.mem_cons_self
    -- Pick the OTHER neighbor `w ≠ prev` of `v`.
    have hprev_nb : prev ∈ B.neighborFinset v := (mem_neighborFinset B v prev).mpr h_vp
    have herase_card : ((B.neighborFinset v).erase prev).card = 1 := by
      rw [Finset.card_erase_of_mem hprev_nb, card_neighborFinset_eq_degree, hDeg v]
    obtain ⟨w, hw_erase⟩ := Finset.card_pos.mp (by omega : 0 < ((B.neighborFinset v).erase prev).card)
    have hw_ne_prev : w ≠ prev := (Finset.mem_erase.mp hw_erase).1
    have h_vw : B.Adj v w := (mem_neighborFinset B v w).mp (Finset.mem_erase.mp hw_erase).2
    -- `w ∈ p.support`, otherwise `p.concat h_vw` beats `p.length`.
    have hw_supp : w ∈ p.support := by
      by_contra hnot
      have hcat : (p.concat h_vw).IsPath := by
        refine Walk.IsPath.mk' ?_
        rw [Walk.support_concat, List.nodup_append]
        refine ⟨hp.support_nodup, List.nodup_singleton _, fun x hx y hy hxy => ?_⟩
        simp only [List.mem_singleton] at hy
        subst hy; subst hxy
        exact hnot hx
      have := hp_max (p.concat h_vw) hcat
      rw [Walk.length_concat] at this
      omega
    -- `s(v, w) ∉ p.edges` since `w ≠ prev` and `s(v, prev)` is the unique edge of `p` at `v`.
    have hvw_not_edges : s(v, w) ∉ p.edges := by
      intro hmem
      have hmem' : s(v, w) ∈ (Walk.cons h_vp q').edges := by
        rw [← hrev, Walk.edges_reverse, List.mem_reverse]; exact hmem
      exact hw_ne_prev (eq_of_mem_edges_cons_isPath hrev_path' hmem')
    -- Therefore `w = u` (if `w` were internal, `w` would have 3 distinct neighbors in `B`).
    have hw_eq_u : w = u := by
      by_contra hwu
      have hwv : w ≠ v := h_vw.ne.symm
      obtain ⟨x, y, hxy, hxw, hyw⟩ := exists_two_edges_of_internal p hp hw_supp hwu hwv
      have hvx : v ≠ x := by
        intro h; subst h; exact hvw_not_edges hxw
      have hvy : v ≠ y := by
        intro h; subst h; exact hvw_not_edges hyw
      have hsub : ({x, y, v} : Finset W) ⊆ B.neighborFinset w := by
        intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rw [mem_neighborFinset]
        rcases hz with rfl | rfl | rfl
        · exact (Walk.adj_of_mem_edges p hxw).symm
        · exact (Walk.adj_of_mem_edges p hyw).symm
        · exact h_vw.symm
      have hcard3 : ({x, y, v} : Finset W).card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_pair (Ne.symm hvy)]
        simp [hxy, Ne.symm hvx]
      have hle : ({x, y, v} : Finset W).card ≤ (B.neighborFinset w).card :=
        Finset.card_le_card hsub
      rw [hcard3, card_neighborFinset_eq_degree, hDeg w] at hle
      omega
    subst hw_eq_u
    -- Step 4: Form the simple cycle `c := Walk.cons h_vw p` (`B.Walk v v`).
    let c : B.Walk v v := Walk.cons h_vw p
    have hc_cyc : c.IsCycle := by
      refine ⟨⟨⟨?_⟩, by simp [c]⟩, ?_⟩
      · rw [Walk.edges_cons, List.nodup_cons]
        exact ⟨hvw_not_edges, hp.edges_nodup⟩
      · rw [Walk.support_cons, List.tail_cons]
        exact hp.support_nodup
    -- Step 5: Every vertex `x ∈ c.support` has two distinct neighbors in `c.edges`, hence ALL
    -- its incident `B`-edges lie in `c.edges` and ALL its `B`-neighbors lie in `c.support`!
    have hclosed : ∀ {x y : W}, x ∈ c.support → B.Adj x y →
        s(x, y) ∈ c.edges ∧ y ∈ c.support := by
      intro x y hx hxy
      have htwo : ∃ a b : W, a ≠ b ∧ s(a, x) ∈ c.edges ∧ s(b, x) ∈ c.edges := by
        have hx_p : x ∈ p.support := by
          rw [Walk.support_cons, List.mem_cons] at hx
          rcases hx with rfl | h
          · exact Walk.end_mem_support p
          · exact h
        by_cases hxv : x = v
        · subst hxv
          refine ⟨prev, w, Ne.symm hw_ne_prev, ?_, ?_⟩
          · rw [Walk.edges_cons]; exact List.mem_cons_of_mem _ (by rw [Sym2.eq_swap]; exact hvp_mem)
          · rw [Walk.edges_cons]; rw [Sym2.eq_swap]; exact List.mem_cons_self
        · by_cases hxw : x = w
          · subst hxw
            cases hp_eq : p with
            | nil =>
              have := congrArg Walk.length hp_eq
              simp only [Walk.length_nil] at this; omega
            | @cons _ nxt _ h_wn p'' =>
              have hne_nv : nxt ≠ v := by
                intro h
                subst h
                apply hvw_not_edges
                rw [hp_eq, Walk.edges_cons, Sym2.eq_swap]
                exact List.mem_cons_self
              refine ⟨nxt, v, hne_nv, ?_, ?_⟩
              · rw [Walk.edges_cons]
                refine List.mem_cons_of_mem _ ?_
                rw [hp_eq, Walk.edges_cons, Sym2.eq_swap]
                exact List.mem_cons_self
              · rw [Walk.edges_cons]; exact List.mem_cons_self
          · obtain ⟨a, b, hab, ha, hb⟩ := exists_two_edges_of_internal p hp hx_p hxw hxv
            exact ⟨a, b, hab, List.mem_cons_of_mem _ ha, List.mem_cons_of_mem _ hb⟩
      obtain ⟨a, b, hab, hax, hbx⟩ := htwo
      have hsub : ({a, b} : Finset W) ⊆ B.neighborFinset x := by
        intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rw [mem_neighborFinset]
        rcases hz with rfl | rfl
        · exact (Walk.adj_of_mem_edges c hax).symm
        · exact (Walk.adj_of_mem_edges c hbx).symm
      have heq_nb : ({a, b} : Finset W) = B.neighborFinset x :=
        Finset.eq_of_subset_of_card_le hsub (by
          rw [Finset.card_pair hab, card_neighborFinset_eq_degree, hDeg x])
      have hy_ab : y ∈ ({a, b} : Finset W) := by
        rw [heq_nb, mem_neighborFinset]; exact hxy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy_ab
      rcases hy_ab with rfl | rfl
      · exact ⟨by rw [Sym2.eq_swap]; exact hax, Walk.fst_mem_support_of_mem_edges c hax⟩
      · exact ⟨by rw [Sym2.eq_swap]; exact hbx, Walk.fst_mem_support_of_mem_edges c hbx⟩
    -- Step 6: By connectivity of `B`, every vertex belongs to `c.support` and every edge to `c.edges`.
    have hsupp_all : ∀ z : W, z ∈ c.support := by
      have hwalk : ∀ {a b : W} (q : B.Walk a b), a ∈ c.support → b ∈ c.support := by
        intro a b q
        induction q with
        | nil => exact id
        | cons h_ab q' ih => intro ha; exact ih (hclosed ha h_ab).2
      intro z
      obtain ⟨q⟩ := hConn v z
      exact hwalk q (Walk.start_mem_support c)
    have hedge_all : c.toSubgraph.edgeSet = B.edgeSet := by
      ext e
      induction e using Sym2.ind with | _ x y =>
      rw [Walk.mem_edges_toSubgraph, SimpleGraph.mem_edgeSet]
      exact ⟨fun h => Walk.adj_of_mem_edges c h, fun h => (hclosed (hsupp_all x) h).1⟩
    exact ⟨v, c, hc_cyc, hedge_all, hsupp_all⟩

/-- Every finite connected 2-regular graph satisfies `C5BlockReduction.PTree`. -/
theorem pTree_of_connected_two_regular {W : Type*} [Fintype W] [DecidableEq W]
    (B : SimpleGraph W) [DecidableRel B.Adj]
    (hConn : B.Connected) (hDeg : ∀ v : W, B.degree v = 2) :
    Erdos583.C5BlockReduction.PTree B := by
  obtain ⟨v₀, c, hc, hedge, hsupp⟩ := isCycleGraph_of_connected_two_regular B hConn hDeg
  exact pTree_of_hamiltonianCycle_c5 c hc hedge hsupp

/-- **Every 2-connected graph with maximum degree `≤ 2` satisfies `C5BlockReduction.PTree`!**
(Directly eliminates all `Δ(B) ≤ 2` blocks from any 2-connected `PTree` reduction hypothesis.) -/
theorem pTree_of_two_connected_max_deg_le_two {W : Type*} [Fintype W] [DecidableEq W]
    (B : SimpleGraph W) [DecidableRel B.Adj]
    (h2c : IsTwoConnected B) (hMax : ∀ v : W, B.degree v ≤ 2) :
    Erdos583.C5BlockReduction.PTree B := by
  have hDeg : ∀ v : W, B.degree v = 2 := fun v =>
    le_antisymm (hMax v) (two_le_degree_of_isTwoConnected h2c v)
  exact pTree_of_connected_two_regular B h2c.2.1 hDeg

/-- **Unconditional Proof of Erdős Problem 583 for all connected graphs with `Δ(G) ≤ 2`:**
every finite connected graph of maximum degree `≤ 2` (i.e., paths and cycles) decomposes into at
most `⌈|V|/2⌉` edge-disjoint simple paths. -/
theorem erdos_583_of_max_deg_le_two {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : G.Connected) (hMax : ∀ v : V, G.degree v ≤ 2) :
    ∃ D : Finset G.Subgraph,
      (∀ H ∈ D, Erdos583.IsPathSubgraph H) ∧
      IsDecomposition G D ∧
      D.card ≤ ⌈(Fintype.card V : ℚ) / 2⌉₊ := by
  classical
  refine erdos_583_of_pTree_blocks_local G hG ?_
  intro S hBlk
  refine pTree_of_two_connected_max_deg_le_two (G.induce (S : Set V)) hBlk.1 ?_
  intro v
  rw [← card_neighborFinset_eq_degree]
  have hinj : Function.Injective (Subtype.val : S → V) := Subtype.val_injective
  have hcard : ((G.induce (S : Set V)).neighborFinset v).card ≤ (G.neighborFinset v.1).card := by
    calc ((G.induce (S : Set V)).neighborFinset v).card
        = (((G.induce (S : Set V)).neighborFinset v).image Subtype.val).card :=
          (Finset.card_image_of_injective _ hinj).symm
      _ ≤ (G.neighborFinset v.1).card := by
          refine Finset.card_le_card ?_
          intro x hx
          rcases Finset.mem_image.mp hx with ⟨u, hu, rfl⟩
          exact (mem_neighborFinset G v.1 u.1).mpr ((mem_neighborFinset _ v u).mp hu)
  rw [card_neighborFinset_eq_degree] at hcard
  exact le_trans hcard (hMax v.1)

end Erdos583.C3Deg2Block
