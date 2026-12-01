import C3H2BookProofs7And8

/-!
# Erdős Problem 583 — Stage 2 (`H2`: `Δ ≥ 6`) Apex-Forest & General Degree-6 Lifts (`C3H2Deg6Lifts`)

Builds on `C3H2BookProofs7And8` to deliver — with **0 `sorry`, 0 warnings, 0 `maxHeartbeats`,
strictly `[propext, Classical.choice, Quot.sound]`**:

1. **Book Proof #13 (`apex_forest_clean_decomp` & `erdos_583_of_apex_forest` — ARBITRARY `Δ`!):**
   Every finite simple graph `G` (arbitrary `Δ`!) having a vertex `v` of even degree such that
   every cycle of `evenSubgraph G` passes through `v` (`fvs(G[V_E]) ≤ 1`, i.e., `G[V_E] - v`
   is a forest) admits a clean pure-path decomposition `L` with:
   - `0 < G.degree v → endCount L v = 2`,
   - `2 * (((evenVerts G).erase v) ∩ evenSupport G L).card ≤ ((evenVerts G).erase v).card`,
   - `L.length ≤ (|V| + 1) / 2` ALWAYS, and `Even |V| → L.length ≤ |V| / 2`!

2. **Component Hall Matching (`exists_distinct_paths_O2_and_R` — ALL `Δ`!):**
   For any path list `L` and disjoint `O₂, R` with `endCount L = 2` on `O₂`, `endCount L = 1`
   on `R`, and `2 * need ≤ R.card + 1`, constructs `E ⊆ R` of size `need` and an injective
   endpoint-path assignment on `O₂ ∪ E` (via 8-line `O₂`-chain peeling).

3. **Book Proof #9 / #9B (`hall_lift_deg6_allnbrs_le5`, `halfClean_deg6_notB0_of_allnbrs_le5`,
   `halfClean_deg6_inB0_of_allnbrs_le5`):**
   Universal mixed-neighbor degree-6 lift across ALL `k ∈ {0, 1, 2, 3, 4, 5, 6}` even neighbors
   (when all 6 neighbors of `v` have `deg_G ≤ 5`, e.g., whenever `V_6` is an independent set /
   `|V_6| ≤ 1`), using the 2-line Hall 2×2 degree-4 avoidance bound + parity-slack `B₀_H` trick!
   - Unconditional `v ∉ B₀` lift for ALL `k ∈ {3, 4, 5, 6}` (ZERO exceptions!).
   - Unconditional `v ∈ B₀` lift for `Odd |B₀'|, k ∈ {4, 5, 6}` and `Even |B₀'|, k ∈ {3, 4, 5, 6}, Odd r`.

4. **Book Proof #14 Bridge (`erdos_583_of_deg6_allnbrs_le5_k_ge_three`):**
   Instant `|L| ≤ (|V| + 1) / 2` (and `Even |V| → |L| ≤ |V| / 2`) for ANY graph `G` with a
   degree-6 vertex `v` having all neighbors `deg ≤ 5`, `k ≥ 3` even neighbors, and
   `HalfClean (deleteVertexEdges G v)` (closing the `k ≥ 3` half of `Δ ≤ 6, |V_6| ≤ 1` directly
   on top of `H1`!).
-/

namespace Erdos583.C3H2Deg6Lifts

open SimpleGraph
open Erdos583.C6Api
open Erdos583.C5BlockReduction
open Erdos583.C5BlockExt
open Erdos583.C6AllOdd
open Erdos583.C5CleanPair
open Erdos583.C1LocalPivot
open Erdos583.C5TriFreeCactusPTree
open Erdos583.C3H2BookProofs7And8

/- ## Part 1: Book Proof #13 — All-`Δ` Apex-Forest Theorem (`erdos_583_of_apex_forest`) -/

/-- `G` is an **apex-forest** at vertex `v` (`fvs(G[V_E]) ≤ 1`) if every simple cycle of
`evenSubgraph G` passes through `v` (equivalently, `G[V_E] - v` is a forest). -/
def IsApexForest {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) : Prop :=
  ∀ {a : V} (c : (evenSubgraph G).Walk a a), c.IsCycle → v ∈ c.support

/-- The subgraph of `evenSubgraph G` obtained by deleting all edges incident to `v`. -/
private def apexForestSub {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    SimpleGraph V :=
  deleteVertexEdges (evenSubgraph G) v

private lemma apexForestSub_isAcyclic {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {v : V} (haf : IsApexForest G v) :
    (apexForestSub G v).IsAcyclic := by
  intro a c hc
  have hle : apexForestSub G v ≤ evenSubgraph G := deleteVertexEdges_le (evenSubgraph G) v
  let cE : (evenSubgraph G).Walk a a := c.map (homLe hle)
  have hcE : cE.IsCycle := hc.map (homLe_injective hle)
  have hv_in : v ∈ cE.support := haf cE hcE
  have hv_c : v ∈ c.support := by simpa [cE, Walk.support_map, homLe] using hv_in
  let cr := c.rotate v hv_c
  have hcr : cr.IsCycle := hc.rotate hv_c
  cases hcr_eq : cr with
  | nil => exact absurd hcr_eq hcr.ne_nil
  | @cons _ w _ hvw _ => exact (deleteVertexEdges_adj.mp hvw).2.1 rfl

/-- Any finite nonempty acyclic graph has a vertex of degree `1` (a leaf). -/
private lemma exists_leaf_of_acyclic_nonempty {V : Type*} [Fintype V] [DecidableEq V]
    (F : SimpleGraph V) [DecidableRel F.Adj]
    (hacyc : F.IsAcyclic) (hne : F.edgeFinset.Nonempty) :
    ∃ w p : V, F.Adj w p ∧ ∀ z : V, F.Adj w z → z = p := by
  classical
  -- Follow a maximal simple path starting from an edge of `F`!
  have hlen_bound : ∀ {a b : V} (p : F.Walk a b), p.IsPath → p.length ≤ Fintype.card V := by
    intro a b p hp
    have hnd : p.support.Nodup := hp.support_nodup
    have hle := List.Nodup.length_le_card hnd
    have hls := Walk.length_support p
    omega
  obtain ⟨e, he⟩ := hne
  induction e using Sym2.ind with
  | _ u₀ v₀ =>
    have huv₀ : F.Adj u₀ v₀ := mem_edgeFinset.mp he
    -- Find a path of maximum length ≥ 1 in `F`!
    let S := (Finset.range (Fintype.card V + 1)).filter
      (fun k => ∃ (a b : V) (p : F.Walk a b), p.IsPath ∧ p.length = k)
    have h1S : 1 ∈ S := by
      simp only [S, Finset.mem_filter, Finset.mem_range]
      refine ⟨?_, u₀, v₀, Walk.cons huv₀ Walk.nil, by simp [Walk.cons_isPath_iff, huv₀.ne], rfl⟩
      have hcard : 2 ≤ Fintype.card V := by
        have : ({u₀, v₀} : Finset V).card ≤ Fintype.card V := Finset.card_le_univ _
        rw [Finset.card_pair huv₀.ne] at this; omega
      omega
    let kmax := S.max' ⟨1, h1S⟩
    have hkmax_mem : kmax ∈ S := S.max'_mem ⟨1, h1S⟩
    have hkmax_ge1 : 1 ≤ kmax := S.le_max' 1 h1S
    simp only [S, Finset.mem_filter, Finset.mem_range] at hkmax_mem
    obtain ⟨_, a, b, p, hp, hplen⟩ := hkmax_mem
    -- Look at the first vertex `a` of `p`: `p = Walk.cons hac q`!
    cases hp_eq : p with
    | nil => rw [hp_eq] at hplen; simp at hplen; omega
    | @cons _ c _ hac q =>
      have hpc : (Walk.cons hac q).IsPath := hp_eq ▸ hp
      have hq_path : q.IsPath := ((Walk.cons_isPath_iff hac q).mp hpc).1
      have ha_notq : a ∉ q.support := ((Walk.cons_isPath_iff hac q).mp hpc).2
      refine ⟨a, c, hac, fun z haz => ?_⟩
      by_contra hzc
      -- If `z ∉ p.support`, we could prepend `z - a` to get a longer path (contradicting maximality)!
      -- If `z ∈ p.support` (so `z ∈ q.support`, `z ≠ c`), `z - a - c - ... - z` is a cycle (contradicting `hacyc`)!
      by_cases hz_in : z ∈ (Walk.cons hac q).support
      · simp only [Walk.support_cons, List.mem_cons] at hz_in
        have hz_q : z ∈ q.support := hz_in.resolve_left haz.ne.symm
        let qz := q.takeUntil z hz_q
        have hqz_path : qz.IsPath := hq_path.takeUntil hz_q
        have ha_notqz : a ∉ qz.support := fun hm => ha_notq (Walk.support_takeUntil_subset_support q hz_q hm)
        let cy : F.Walk z z := Walk.cons haz.symm (Walk.cons hac qz)
        have hcy_path : (Walk.cons hac qz).IsPath := (Walk.cons_isPath_iff hac qz).mpr ⟨hqz_path, ha_notqz⟩
        have hne_ac : s(z, a) ∉ (Walk.cons hac qz).edges := by
          simp only [Walk.edges_cons, List.mem_cons, not_or]
          refine ⟨?_, fun hm => ha_notqz (Walk.fst_mem_support_of_mem_edges qz (by rwa [Sym2.eq_swap] at hm))⟩
          intro heq
          rw [Sym2.eq_iff] at heq
          rcases heq with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact haz.ne.symm h1
          · exact hzc h1
        have hcy : cy.IsCycle := by
          refine ⟨⟨⟨?_⟩, by simp [cy]⟩, ?_⟩
          · change (Walk.cons haz.symm (Walk.cons hac qz)).edges.Nodup
            rw [Walk.edges_cons, List.nodup_cons]
            exact ⟨hne_ac, hcy_path.edges_nodup⟩
          · simp only [cy, Walk.support_cons, List.tail_cons]
            exact hcy_path.support_nodup
        exact hacyc cy hcy
      · let p' : F.Walk z b := Walk.cons haz.symm (Walk.cons hac q)
        have hp' : p'.IsPath := (Walk.cons_isPath_iff haz.symm _).mpr ⟨hpc, hz_in⟩
        have hlen' : p'.length = kmax + 1 := by simp [p', ← hp_eq, hplen]
        have hle_card : kmax + 1 ≤ Fintype.card V := hlen' ▸ hlen_bound p' hp'
        have hm' : kmax + 1 ∈ S := by
          simp only [S, Finset.mem_filter, Finset.mem_range]
          exact ⟨by omega, z, b, p', hp', hlen'⟩
        have hle_max := S.le_max' (kmax + 1) hm'
        omega

/-- Helper: `degree` after deleting a single edge `s(w, p)` (reused locally). -/
private lemma degree_delSingle {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {w p : V} (hwp : G.Adj w p)
    [DecidableRel (delEdges G {s(w, p)}).Adj] :
    (delEdges G {s(w, p)}).degree w + 1 = G.degree w ∧
    (delEdges G {s(w, p)}).degree p + 1 = G.degree p ∧
    ∀ z : V, z ≠ w → z ≠ p → (delEdges G {s(w, p)}).degree z = G.degree z := by
  let G' := delEdges G {s(w, p)}
  have hNw : G'.neighborFinset w = (G.neighborFinset w).erase p := by
    ext x; rw [mem_neighborFinset, Finset.mem_erase, mem_neighborFinset]
    simp only [G', delEdges, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hwx, hne⟩; exact ⟨fun hxp => hne (by subst hxp; rfl), hwx⟩
    · rintro ⟨hxp, hwx⟩
      refine ⟨hwx, fun h => ?_⟩
      rw [Sym2.eq_iff] at h
      rcases h with ⟨_, rfl⟩ | ⟨h1, _⟩
      · exact hxp rfl
      · exact hwp.ne h1
  have hNp : G'.neighborFinset p = (G.neighborFinset p).erase w := by
    ext x; rw [mem_neighborFinset, Finset.mem_erase, mem_neighborFinset]
    simp only [G', delEdges, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hpx, hne⟩; exact ⟨fun hxw => hne (by subst hxw; exact Sym2.eq_swap), hpx⟩
    · rintro ⟨hxw, hpx⟩
      refine ⟨hpx, fun h => ?_⟩
      rw [Sym2.eq_iff] at h
      rcases h with ⟨h1, _⟩ | ⟨_, rfl⟩
      · exact hwp.ne h1.symm
      · exact hxw rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [← G'.card_neighborFinset_eq_degree, ← G.card_neighborFinset_eq_degree, hNw]
    exact Finset.card_erase_add_one ((mem_neighborFinset G w p).mpr hwp)
  · rw [← G'.card_neighborFinset_eq_degree, ← G.card_neighborFinset_eq_degree, hNp]
    exact Finset.card_erase_add_one ((mem_neighborFinset G p w).mpr hwp.symm)
  · intro z hzw hzp
    rw [← G'.card_neighborFinset_eq_degree, ← G.card_neighborFinset_eq_degree]
    congr 1; ext x; rw [mem_neighborFinset, mem_neighborFinset]
    simp only [G', delEdges, Set.mem_singleton_iff]
    refine ⟨fun h => h.1, fun h => ⟨h, fun heq => ?_⟩⟩
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨rfl, _⟩ | ⟨rfl, _⟩
    · exact hzw rfl
    · exact hzp rfl

/-- **Book Proof #13 Core (`apex_forest_clean_decomp` — ARBITRARY `Δ`!):**
If `v` has even degree in `G` and `G[V_E] - v` is acyclic (`IsApexForest G v`), then `G` admits
a clean decomposition `L` with `0 < G.degree v → endCount L v = 2` and
`2 * (((evenVerts G).erase v) ∩ evenSupport G L).card ≤ ((evenVerts G).erase v).card`! -/
theorem apex_forest_clean_decomp {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {v : V} (hv_ev : Even (G.degree v)) (haf : IsApexForest G v) :
    ∃ L : List (PathPiece G),
      IsCleanDecomp G L ∧
      (0 < G.degree v → endCount L v = 2) ∧
      2 * (((Finset.univ.filter (fun z : V => Even (G.degree z))).erase v) ∩ evenSupport G L).card ≤
        ((Finset.univ.filter (fun z : V => Even (G.degree z))).erase v).card := by
  classical
  suffices ∀ (m : ℕ) (G : SimpleGraph V) [DecidableRel G.Adj],
      (apexForestSub G v).edgeFinset.card = m →
      Even (G.degree v) → IsApexForest G v →
      ∃ L : List (PathPiece G),
        IsCleanDecomp G L ∧
        (0 < G.degree v → endCount L v = 2) ∧
        2 * (((Finset.univ.filter (fun z : V => Even (G.degree z))).erase v) ∩ evenSupport G L).card ≤
          ((Finset.univ.filter (fun z : V => Even (G.degree z))).erase v).card from
    this (apexForestSub G v).edgeFinset.card G rfl hv_ev haf
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro G _ hm hv_ev haf
    let F := apexForestSub G v
    let B₀ := (Finset.univ.filter (fun z : V => Even (G.degree z))).erase v
    by_cases hne : F.edgeFinset.Nonempty
    · -- Inductive step: peel a leaf `w` of `F = G[V_E] - v` with unique `F`-neighbor `p`!
      obtain ⟨w, p, hwp_F, hleaf_F⟩ := exists_leaf_of_acyclic_nonempty F (apexForestSub_isAcyclic haf) hne
      obtain ⟨hwp_E, hwv, hpv⟩ := deleteVertexEdges_adj.mp hwp_F
      obtain ⟨hwp, hw_ev, hp_ev⟩ := hwp_E
      let G' := delEdges G {s(w, p)}
      have hle : G' ≤ G := delEdges_le G _
      obtain ⟨hdeg_w, hdeg_p, hdeg_other⟩ := degree_delSingle G hwp
      change G'.degree w + 1 = G.degree w at hdeg_w
      change G'.degree p + 1 = G.degree p at hdeg_p
      have hodd_w' : Odd (G'.degree w) := by rcases hw_ev with ⟨k, hk⟩; exact ⟨k - 1, by omega⟩
      have hodd_p' : Odd (G'.degree p) := by rcases hp_ev with ⟨k, hk⟩; exact ⟨k - 1, by omega⟩
      have hv_deg_eq : G'.degree v = G.degree v := hdeg_other v hwv.symm hpv.symm
      have hv_ev' : Even (G'.degree v) := by rwa [hv_deg_eq]
      -- `evenSubgraph G' ≤ evenSubgraph G` and `s(w, p) ∉ (apexForestSub G' v).edgeSet`!
      have hev_le : evenSubgraph G' ≤ evenSubgraph G := by
        intro x y ⟨hxy, hx_ev, hy_ev⟩
        have hxw : x ≠ w := fun h => by subst h; exact (Nat.not_even_iff_odd.mpr hodd_w') hx_ev
        have hxp : x ≠ p := fun h => by subst h; exact (Nat.not_even_iff_odd.mpr hodd_p') hx_ev
        have hyw : y ≠ w := fun h => by subst h; exact (Nat.not_even_iff_odd.mpr hodd_w') hy_ev
        have hyp : y ≠ p := fun h => by subst h; exact (Nat.not_even_iff_odd.mpr hodd_p') hy_ev
        exact ⟨hxy.1, by rwa [← hdeg_other x hxw hxp], by rwa [← hdeg_other y hyw hyp]⟩
      have haf' : IsApexForest G' v := by
        intro a c hc
        let cG : (evenSubgraph G).Walk a a := c.map (homLe hev_le)
        have hv_in := haf cG (hc.map (homLe_injective hev_le))
        simpa [cG, Walk.support_map, homLe] using hv_in
      have hF'_lt : (apexForestSub G' v).edgeFinset.card < m := by
        rw [← hm]
        refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩)
        · intro e he
          rw [mem_edgeFinset] at he ⊢
          induction e using Sym2.ind with
          | _ x y =>
            obtain ⟨hxy, hxv, hyv⟩ := deleteVertexEdges_adj.mp he
            exact deleteVertexEdges_adj.mpr ⟨hev_le hxy, hxv, hyv⟩
        · intro heq
          have hmem : s(w, p) ∈ (apexForestSub G' v).edgeFinset := by
            rw [heq, mem_edgeFinset]; exact hwp_F
          rw [mem_edgeFinset] at hmem
          exact (deleteVertexEdges_adj.mp hmem).1.1.2 rfl
      obtain ⟨L', hclean', hv_ec', hhalf'⟩ := ih _ hF'_lt G' rfl hv_ev' haf'
      -- Map `L'` into `G` and absorb `s(w, p)` via `C1LocalPivot.local_absorb_uncovered_edge`!
      let L_map : List (PathPiece G) := L'.map (PathPiece.map (homLe hle) (homLe_injective hle))
      have hL_map_pd : PairwiseEdgeDisj L_map := hclean'.1.1.map _ _
      have hL_map_end : ∀ z : V, endCount L_map z = endCount L' z :=
        fun z => endCount_map_apply (homLe hle) (homLe_injective hle) L' z
      have hL_map_union : edgeUnion L_map = G.edgeSet \ {s(w, p)} := by
        rw [edgeUnion_map, hclean'.1.2, delEdges_edgeSet]
        ext e; simp only [Set.mem_image]
        constructor
        · rintro ⟨e₀, he₀, rfl⟩
          have heq : Sym2.map (homLe hle) e₀ = e₀ := by induction e₀ using Sym2.ind with | _ a b => rfl
          rwa [heq]
        · intro he
          exact ⟨e, he, by induction e using Sym2.ind with | _ a b => rfl⟩
      have hnot_wp : s(w, p) ∉ edgeUnion L_map := by rw [hL_map_union]; simp
      have hp_pos : 1 ≤ endCount L_map p := by rw [hL_map_end p, hclean'.2.1 p hodd_p']
      have hnb_pos : ∀ z : V, s(w, z) ∈ edgeUnion L_map → 1 ≤ endCount L_map z := by
        intro z hz
        rw [hL_map_union, Set.mem_sdiff, Set.mem_singleton_iff] at hz
        have hwz : G.Adj w z := hz.1
        have hzp : z ≠ p := fun h => hz.2 (by subst h; rfl)
        rw [hL_map_end z]
        by_cases hzv : z = v
        · subst hzv
          have hpos_v : 0 < G'.degree z := by
            rw [hv_deg_eq, ← G.card_neighborFinset_eq_degree]
            exact Finset.card_pos.mpr ⟨w, (mem_neighborFinset G z w).mpr hwz.symm⟩
          have := hv_ec' hpos_v; omega
        · have hodd_z : Odd (G.degree z) := by
            by_contra hnot
            have hz_ev : Even (G.degree z) := Nat.not_odd_iff_even.mp hnot
            have hwz_F : F.Adj w z := deleteVertexEdges_adj.mpr ⟨⟨hwz, hw_ev, hz_ev⟩, hwv, hzv⟩
            exact hzp (hleaf_F z hwz_F)
          have hzw : z ≠ w := hwz.ne.symm
          have hodd_z' : Odd (G'.degree z) := by rwa [hdeg_other z hzw hzp]
          rw [hclean'.2.1 z hodd_z']
      obtain ⟨L, _, hL_pd, hL_union, hL_w, hL_p, hL_other⟩ :=
        local_absorb_uncovered_edge L_map hL_map_pd w p hwp hnot_wp hp_pos hnb_pos
      have hL_union_G : edgeUnion L = G.edgeSet := by
        rw [hL_union, hL_map_union]
        ext e; simp only [Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff]
        constructor
        · rintro (rfl | ⟨he, _⟩); exact hwp; exact he
        · intro he; by_cases h : e = s(w, p); exact Or.inl h; exact Or.inr ⟨he, h⟩
      have hw_ec : endCount L w = 2 := by
        have := hclean'.2.1 w hodd_w'; rw [hL_map_end w] at hL_w; omega
      have hp_ec : endCount L p = 0 := by
        have := hclean'.2.1 p hodd_p'; rw [hL_map_end p] at hL_p; omega
      have hclean_L : IsCleanDecomp G L := by
        refine ⟨⟨hL_pd, hL_union_G⟩, ?_, ?_⟩
        · intro z hodd_z
          have hzw : z ≠ w := fun h => by subst h; exact (Nat.not_even_iff_odd.mpr hodd_z) hw_ev
          have hzp : z ≠ p := fun h => by subst h; exact (Nat.not_even_iff_odd.mpr hodd_z) hp_ev
          rw [hL_other z hzw hzp, hL_map_end z, hclean'.2.1 z (by rwa [hdeg_other z hzw hzp])]
        · intro z hev_z
          by_cases hzw : z = w
          · subst hzw; exact Or.inr hw_ec
          · by_cases hzp : z = p
            · subst hzp; exact Or.inl hp_ec
            · rw [hL_other z hzw hzp, hL_map_end z]
              exact hclean'.2.2 z (by rwa [hdeg_other z hzw hzp])
      refine ⟨L, hclean_L, ?_, ?_⟩
      · intro hpos
        rw [hL_other v hwv.symm hpv.symm, hL_map_end v]
        exact hv_ec' (by omega)
      · let B₀' := (Finset.univ.filter (fun z : V => Even (G'.degree z))).erase v
        have hB0_eq : B₀ = insert w (insert p B₀') := by
          ext z
          simp only [B₀, B₀', Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_insert]
          constructor
          · rintro ⟨hzv, hz_ev⟩
            by_cases hzw : z = w
            · exact Or.inl hzw
            · by_cases hzp : z = p
              · exact Or.inr (Or.inl hzp)
              · exact Or.inr (Or.inr ⟨hzv, by rwa [hdeg_other z hzw hzp]⟩)
          · rintro (rfl | rfl | ⟨hzv, hz_ev'⟩)
            · exact ⟨hwv, hw_ev⟩
            · exact ⟨hpv, hp_ev⟩
            · have hzw : z ≠ w := fun h => by subst h; exact (Nat.not_even_iff_odd.mpr hodd_w') hz_ev'
              have hzp : z ≠ p := fun h => by subst h; exact (Nat.not_even_iff_odd.mpr hodd_p') hz_ev'
              exact ⟨hzv, by rwa [← hdeg_other z hzw hzp]⟩
        have hw_notB0' : w ∉ B₀' := by
          simp only [B₀', Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
          rintro ⟨_, hev⟩; exact (Nat.not_even_iff_odd.mpr hodd_w') hev
        have hp_notB0' : p ∉ B₀' := by
          simp only [B₀', Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
          rintro ⟨_, hev⟩; exact (Nat.not_even_iff_odd.mpr hodd_p') hev
        have hB0_card : B₀.card = B₀'.card + 2 := by
          rw [hB0_eq, Finset.card_insert_of_notMem (by simp [hwp.ne, hw_notB0']),
            Finset.card_insert_of_notMem hp_notB0']
        have hS_sub : B₀ ∩ evenSupport G L ⊆ insert w (B₀' ∩ evenSupport G' L') := by
          intro z hz
          simp only [Finset.mem_inter, mem_evenSupport, Finset.mem_insert] at hz ⊢
          by_cases hzw : z = w
          · exact Or.inl hzw
          · right
            have hzp : z ≠ p := fun h => by subst h; omega
            have hzB0' : z ∈ B₀' := by
              rw [hB0_eq] at hz
              simp only [Finset.mem_insert] at hz
              rcases hz.1 with rfl | rfl | hmem
              · exact absurd rfl hzw
              · exact absurd rfl hzp
              · exact hmem
            refine ⟨hzB0', by rw [hdeg_other z hzw hzp]; exact hz.2.1, ?_⟩
            rw [← hL_map_end z, ← hL_other z hzw hzp]; exact hz.2.2
        have hS_card : (B₀ ∩ evenSupport G L).card ≤ (B₀' ∩ evenSupport G' L').card + 1 := by
          have h1 := Finset.card_le_card hS_sub
          have h2 := Finset.card_insert_le w (B₀' ∩ evenSupport G' L')
          omega
        dsimp only [B₀, B₀'] at hhalf' hB0_card hS_card ⊢
        omega
    · -- Base case: `F = G[V_E] - v` has NO edges ⇒ `evenSubgraph G` is a star at `v`, hence `IsEvenForest G`!
      have hfor : IsEvenForest G := by
        intro a c hc
        have hv_c : v ∈ c.support := haf c hc
        let cr := c.rotate v hv_c
        have hcr : cr.IsCycle := hc.rotate hv_c
        have hge3 : 3 ≤ cr.length := hcr.three_le_length
        cases hcr_eq : cr with
        | nil => exact absurd hcr_eq hcr.ne_nil
        | @cons _ b _ hvb q =>
          cases q with
          | nil => rw [hcr_eq] at hge3; simp at hge3
          | @cons _ d _ hbd q' =>
            -- `s(b, d)` is an edge of `evenSubgraph G` with `b ≠ v` and `d ≠ v` (since `cr` is a cycle of length ≥ 3)!
            have hbv : b ≠ v := hvb.ne.symm
            have hdv : d ≠ v := by
              intro h; subst h
              have hnd := hcr.edges_nodup
              rw [hcr_eq] at hnd
              simp only [Walk.edges_cons, List.nodup_cons, List.mem_cons, not_or] at hnd
              exact hnd.1.1 Sym2.eq_swap
            have hbd_F : s(b, d) ∈ F.edgeFinset := by
              rw [mem_edgeFinset]; exact deleteVertexEdges_adj.mpr ⟨hbd, hbv, hdv⟩
            exact hne ⟨s(b, d), hbd_F⟩
      obtain ⟨L₀, hclean₀, hhalf₀⟩ :=
        halfClean_of_evenForest G hfor B₀ (fun z hz => (Finset.mem_filter.mp (Finset.mem_of_mem_erase hz)).2)
      by_cases hpos_v : 0 < G.degree v
      · rcases hclean₀.2.2 v hv_ev with hv0 | hv2
        · -- Split `L₀` at internal vertex `v`!
          have hex_nb : ∃ u : V, G.Adj v u := by
            have hcard : 0 < (G.neighborFinset v).card := by rwa [G.card_neighborFinset_eq_degree]
            obtain ⟨u, hu⟩ := Finset.card_pos.mp hcard
            exact ⟨u, (mem_neighborFinset G v u).mp hu⟩
          obtain ⟨u, hvu⟩ := hex_nb
          obtain ⟨L, hdec, hv2, hne_v⟩ := exists_split_at_internal hclean₀.1 hvu hv0
          have hclean_L : IsCleanDecomp G L := by
            refine ⟨hdec, ?_, ?_⟩
            · intro z hodd_z
              have hzv : z ≠ v := fun h => by subst h; exact (Nat.not_even_iff_odd.mpr hodd_z) hv_ev
              rw [hne_v z hzv]; exact hclean₀.2.1 z hodd_z
            · intro z hev_z
              by_cases hzv : z = v
              · subst hzv; exact Or.inr hv2
              · rw [hne_v z hzv]; exact hclean₀.2.2 z hev_z
          have heq_inter : B₀ ∩ evenSupport G L = B₀ ∩ evenSupport G L₀ := by
            ext z; simp only [Finset.mem_inter, mem_evenSupport]
            constructor
            · rintro ⟨hzB, hz_ev, hz_ec⟩
              have hzv : z ≠ v := Finset.ne_of_mem_erase hzB
              exact ⟨hzB, hz_ev, by rwa [← hne_v z hzv]⟩
            · rintro ⟨hzB, hz_ev, hz_ec⟩
              have hzv : z ≠ v := Finset.ne_of_mem_erase hzB
              exact ⟨hzB, hz_ev, by rwa [hne_v z hzv]⟩
          rw [← heq_inter] at hhalf₀
          exact ⟨L, hclean_L, fun _ => hv2, hhalf₀⟩
        · exact ⟨L₀, hclean₀, fun _ => hv2, hhalf₀⟩
      · exact ⟨L₀, hclean₀, fun h => absurd h hpos_v, hhalf₀⟩

/-- **Book Proof #13 (`erdos_583_of_apex_forest` — ARBITRARY `Δ`!):**
Every finite simple graph `G` (arbitrary `Δ`!) with a vertex `v` of even degree such that
`G[V_E] - v` is a forest (`IsApexForest G v`) admits a clean pure-path decomposition `L` with
`L.length ≤ (|V| + 1) / 2` ALWAYS, and `L.length ≤ |V| / 2` whenever `|V|` is even! -/
theorem erdos_583_of_apex_forest {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {v : V} (hv_ev : Even (G.degree v)) (haf : IsApexForest G v) :
    ∃ L : List (PathPiece G),
      IsCleanDecomp G L ∧
      L.length ≤ (Fintype.card V + 1) / 2 ∧
      (Even (Fintype.card V) → L.length ≤ Fintype.card V / 2) := by
  obtain ⟨L, hclean, _, hhalf⟩ := apex_forest_clean_decomp G hv_ev haf
  let evenG := Finset.univ.filter (fun z : V => Even (G.degree z))
  have hv_in : v ∈ evenG := by simp [evenG, hv_ev]
  have hsub : evenSupport G L ⊆ insert v ((evenG.erase v) ∩ evenSupport G L) := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_inter, Finset.mem_erase]
    by_cases hzv : z = v
    · exact Or.inl hzv
    · exact Or.inr ⟨⟨hzv, by simp [evenG, (mem_evenSupport.mp hz).1]⟩, hz⟩
  have hc1 := Finset.card_le_card hsub
  have hc2 := Finset.card_insert_le v ((evenG.erase v) ∩ evenSupport G L)
  have hc3 := Finset.card_erase_add_one hv_in
  have hS_bound : 2 * (evenSupport G L).card ≤ evenG.card + 1 := by
    dsimp only [evenG] at hhalf hc1 hc2 hc3 ⊢; omega
  obtain ⟨hb1, hb2⟩ := length_bounds_of_evenSupport_le hclean hS_bound
  exact ⟨L, hclean, hb1, hb2⟩

/- ## Part 2: Component Hall Matching (`exists_distinct_paths_O2_and_R`) & Hall 2×2 Degree Bounds -/

private def otherEnd' {V : Type*} [DecidableEq V] {G : SimpleGraph V} (P : PathPiece G) (w : V) : V :=
  if w = P.fst then P.snd else P.fst

private lemma otherEnd'_ne {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (P : PathPiece G) {w : V} (hw : w = P.fst ∨ w = P.snd) :
    otherEnd' P w ≠ w := by
  unfold otherEnd'
  split_ifs with h
  · rw [h]; exact P.ne_ends.symm
  · rcases hw with h1 | h2
    · exact absurd h1 h
    · rw [h2]; exact P.ne_ends

private lemma otherEnd'_mem_support {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (P : PathPiece G) (w : V) : otherEnd' P w ∈ P.walk.support := by
  unfold otherEnd'
  split_ifs
  · exact Walk.end_mem_support P.walk
  · exact Walk.start_mem_support P.walk

private lemma mem_ends_iff_otherEnd' {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (P : PathPiece G) {w : V} (hw : w = P.fst ∨ w = P.snd) (z : V) :
    (z = P.fst ∨ z = P.snd) ↔ (z = w ∨ z = otherEnd' P w) := by
  unfold otherEnd'
  split_ifs with h
  · subst h; rfl
  · rcases hw with h1 | h2
    · exact absurd h1 h
    · subst h2; exact or_comm

/-- Exact cardinality of the endpoint-index finset equals `endCount L w`. -/
private lemma card_endIndices_eq_endCount {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (L : List (PathPiece G)) (w : V) :
    (Finset.univ.filter (fun i : Fin L.length => w = (L[i.val]).fst ∨ w = (L[i.val]).snd)).card =
      endCount L w := by
  induction L with
  | nil => simp [endCount]
  | cons P rest ih =>
    rw [endCount_cons]
    let S := Finset.univ.filter (fun i : Fin (P :: rest).length =>
      w = ((P :: rest)[i.val]).fst ∨ w = ((P :: rest)[i.val]).snd)
    let S0 := Finset.univ.filter (fun i : Fin rest.length =>
      w = (rest[i.val]).fst ∨ w = (rest[i.val]).snd)
    let emb : Fin rest.length ↪ Fin (P :: rest).length :=
      ⟨Fin.succ, Fin.succ_injective _⟩
    have hmap : S.erase 0 = S0.map emb := by
      ext i
      simp only [S, S0, emb, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_map, Function.Embedding.coeFn_mk]
      refine Fin.cases ?_ (fun j => ?_) i
      · simp
      · constructor
        · intro ⟨_, h⟩; exact ⟨j, h, rfl⟩
        · rintro ⟨k, hk, hkj⟩
          have hke : k = j := Fin.succ_injective _ hkj
          subst hke
          exact ⟨Fin.succ_ne_zero k, hk⟩
    by_cases h0 : w = P.fst ∨ w = P.snd
    · have h0S : (0 : Fin (P :: rest).length) ∈ S := by simp [S, h0]
      have hc := Finset.card_erase_add_one h0S
      rw [hmap, Finset.card_map, ih] at hc
      change S.card = _
      simp only [if_pos h0]; omega
    · have h0nS : (0 : Fin (P :: rest).length) ∉ S := by simp [S, h0]
      have heq : S = S0.map emb := by rw [← Finset.erase_eq_of_notMem h0nS, hmap]
      change S.card = _
      rw [heq, Finset.card_map, ih, if_neg h0]; omega

/-- 8-line `O₂`-chain peeling engine for Component Hall! -/
private lemma peel_O2_chain {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (L : List (PathPiece G))
    (I : V → Finset (Fin L.length))
    (hI_def : ∀ w i, i ∈ I w ↔ (w = (L[i.val]).fst ∨ w = (L[i.val]).snd)) :
    ∀ (n : ℕ) (U : Finset (Fin L.length)) (O₂ R : Finset V),
      O₂.card = n → Disjoint O₂ R →
      (∀ w ∈ O₂, (I w).card = 2) →
      (∀ w ∈ O₂, I w ⊆ U) →
      (∀ w ∈ R, I w ⊆ U) →
      ∀ (start_v : V) (start_i : Fin L.length),
        start_i ∈ U → start_i ∈ I start_v → start_v ∉ O₂ → start_v ∉ R →
        ∃ (U' : Finset (Fin L.length)) (O₂' R' : Finset V) (f : V → Fin L.length),
          U' ⊆ U.erase start_i ∧
          O₂' ⊆ O₂ ∧ R' ⊆ R ∧
          R.card ≤ R'.card + 1 ∧
          (∀ w ∈ O₂', I w ⊆ U') ∧
          (∀ w ∈ R', I w ⊆ U') ∧
          (∀ w ∈ insert start_v (O₂ \ O₂'), f w ∈ U \ U' ∧ f w ∈ I w) ∧
          (∀ a ∈ insert start_v (O₂ \ O₂'), ∀ b ∈ insert start_v (O₂ \ O₂'), f a = f b → a = b) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro U O₂ R hn hdisj hO2_card hO2_sub hR_sub start_v start_i hsi_U hsi_I hsv_notO2 hsv_notR
    have hsv_end : start_v = (L[start_i.val]).fst ∨ start_v = (L[start_i.val]).snd :=
      (hI_def start_v start_i).mp hsi_I
    let x := otherEnd' (L[start_i.val]) start_v
    have hsi_ends : ∀ z : V, start_i ∈ I z ↔ (z = start_v ∨ z = x) := fun z =>
      (hI_def z start_i).trans (mem_ends_iff_otherEnd' (L[start_i.val]) hsv_end z)
    by_cases hxO2 : x ∈ O₂
    · -- Step along `x ∈ O₂` to its other path `j ≠ start_i`!
      have hsi_Ix : start_i ∈ I x := (hsi_ends x).mpr (Or.inr rfl)
      have hcard_er : ((I x).erase start_i).card = 1 := by
        have h1 := Finset.card_erase_add_one hsi_Ix
        have h2 := hO2_card x hxO2
        omega
      obtain ⟨j, hj_mem⟩ := Finset.card_pos.mp (show 0 < ((I x).erase start_i).card by omega)
      have hj_ne : j ≠ start_i := Finset.ne_of_mem_erase hj_mem
      have hj_Ix : j ∈ I x := Finset.mem_of_mem_erase hj_mem
      have hj_U' : j ∈ U.erase start_i := Finset.mem_erase.mpr ⟨hj_ne, hO2_sub x hxO2 hj_Ix⟩
      have hcard_lt : (O₂.erase x).card < n := by
        have := Finset.card_erase_add_one hxO2; omega
      have hO2_sub' : ∀ w ∈ O₂.erase x, I w ⊆ U.erase start_i := by
        intro w hw k hk
        refine Finset.mem_erase.mpr ⟨?_, hO2_sub w (Finset.mem_of_mem_erase hw) hk⟩
        intro hke; subst hke
        rcases (hsi_ends w).mp hk with rfl | rfl
        · exact hsv_notO2 (Finset.mem_of_mem_erase hw)
        · exact (Finset.notMem_erase x O₂) hw
      have hR_sub' : ∀ w ∈ R, I w ⊆ U.erase start_i := by
        intro w hw k hk
        refine Finset.mem_erase.mpr ⟨?_, hR_sub w hw hk⟩
        intro hke; subst hke
        rcases (hsi_ends w).mp hk with rfl | rfl
        · exact hsv_notR hw
        · exact Finset.disjoint_left.mp hdisj hxO2 hw
      have hx_notR : x ∉ R := Finset.disjoint_left.mp hdisj hxO2
      obtain ⟨U', O₂', R', f', hU'_sub, hO2'_sub, hR'_sub, hR_card, hO2'_U', hR'_U', hf'_mem, hf'_inj⟩ :=
        ih (O₂.erase x).card hcard_lt (U.erase start_i) (O₂.erase x) R rfl
          (hdisj.mono_left (Finset.erase_subset x O₂))
          (fun w hw => hO2_card w (Finset.mem_of_mem_erase hw))
          hO2_sub' hR_sub' x j hj_U' hj_Ix (Finset.notMem_erase x O₂) hx_notR
      have hset_eq : insert x ((O₂.erase x) \ O₂') = O₂ \ O₂' := by
        ext z; simp only [Finset.mem_insert, Finset.mem_sdiff, Finset.mem_erase]
        constructor
        · rintro (rfl | ⟨⟨_, hzO⟩, hz'⟩)
          · exact ⟨hxO2, fun hm => (Finset.notMem_erase x O₂) (hO2'_sub hm)⟩
          · exact ⟨hzO, hz'⟩
        · rintro ⟨hzO, hz'⟩
          by_cases hzx : z = x
          · exact Or.inl hzx
          · exact Or.inr ⟨⟨hzx, hzO⟩, hz'⟩
      rw [hset_eq] at hf'_mem hf'_inj
      let f : V → Fin L.length := fun z => if z = start_v then start_i else f' z
      have hU'_sub1 : U' ⊆ U.erase start_i := hU'_sub.trans (Finset.erase_subset j _)
      have hsi_notU' : start_i ∉ U' := fun hm => (Finset.notMem_erase start_i U) (hU'_sub1 hm)
      refine ⟨U', O₂', R', f, hU'_sub1, hO2'_sub.trans (Finset.erase_subset x O₂), hR'_sub, hR_card,
        hO2'_U', hR'_U', ?_, ?_⟩
      · intro w hw
        simp only [Finset.mem_insert] at hw
        rcases hw with rfl | hw'
        · simp only [f, if_pos rfl]
          exact ⟨Finset.mem_sdiff.mpr ⟨hsi_U, hsi_notU'⟩, hsi_I⟩
        · have hwne : w ≠ start_v := fun h => hsv_notO2 (h ▸ (Finset.mem_sdiff.mp hw').1)
          simp only [f, if_neg hwne]
          obtain ⟨h1, h2⟩ := hf'_mem w hw'
          simp only [Finset.mem_sdiff] at h1 ⊢
          exact ⟨⟨Finset.mem_of_mem_erase h1.1, h1.2⟩, h2⟩
      · intro a ha b hb hfab
        simp only [Finset.mem_insert] at ha hb
        rcases ha with ha_eq | ha' <;> rcases hb with hb_eq | hb'
        · rw [ha_eq, hb_eq]
        · have hbne : b ≠ start_v := fun h => hsv_notO2 (h ▸ (Finset.mem_sdiff.mp hb').1)
          simp only [f, if_pos ha_eq, if_neg hbne] at hfab
          have hmem := (hf'_mem b hb').1
          rw [Finset.mem_sdiff, ← hfab] at hmem
          exact absurd hmem.1 (Finset.notMem_erase start_i U)
        · have hane : a ≠ start_v := fun h => hsv_notO2 (h ▸ (Finset.mem_sdiff.mp ha').1)
          simp only [f, if_pos hb_eq, if_neg hane] at hfab
          have hmem := (hf'_mem a ha').1
          rw [Finset.mem_sdiff, hfab] at hmem
          exact absurd hmem.1 (Finset.notMem_erase start_i U)
        · have hane : a ≠ start_v := fun h => hsv_notO2 (h ▸ (Finset.mem_sdiff.mp ha').1)
          have hbne : b ≠ start_v := fun h => hsv_notO2 (h ▸ (Finset.mem_sdiff.mp hb').1)
          simp only [f, if_neg hane, if_neg hbne] at hfab
          exact hf'_inj a ha' b hb' hfab
    · -- Base case: `x ∉ O₂`! Stop chain immediately!
      refine ⟨U.erase start_i, O₂, R.erase x, fun _ => start_i, Finset.Subset.refl _,
        Finset.Subset.refl _, Finset.erase_subset x R, ?_, ?_, ?_, ?_, ?_⟩
      · by_cases hxR : x ∈ R
        · have := Finset.card_erase_add_one hxR; omega
        · rw [Finset.erase_eq_of_notMem hxR]; omega
      · intro w hw k hk
        refine Finset.mem_erase.mpr ⟨?_, hO2_sub w hw hk⟩
        intro hke; subst hke
        rcases (hsi_ends w).mp hk with rfl | rfl
        · exact hsv_notO2 hw
        · exact hxO2 hw
      · intro w hw k hk
        refine Finset.mem_erase.mpr ⟨?_, hR_sub w (Finset.mem_of_mem_erase hw) hk⟩
        intro hke; subst hke
        rcases (hsi_ends w).mp hk with rfl | rfl
        · exact hsv_notR (Finset.mem_of_mem_erase hw)
        · exact (Finset.notMem_erase x R) hw
      · intro w hw
        simp only [Finset.sdiff_self, Finset.mem_insert, Finset.notMem_empty, or_false] at hw
        subst hw
        exact ⟨Finset.mem_sdiff.mpr ⟨hsi_U, Finset.notMem_erase start_i U⟩, hsi_I⟩
      · intro a ha b hb _
        simp only [Finset.sdiff_self, Finset.mem_insert, Finset.notMem_empty, or_false] at ha hb
        rw [ha, hb]

/-- **Component Hall Theorem (`exists_distinct_paths_O2_and_R` — ALL `Δ`!):**
Given ANY path list `L` and disjoint finsets `O₂, R` with `endCount L = 2` on `O₂`,
`endCount L = 1` on `R`, and `2 * need ≤ R.card + 1`, there exists `E ⊆ R` with `E.card = need`
and a function `pid : V → Fin L.length` injective on `O₂ ∪ E` such that every `w ∈ O₂ ∪ E` is an
endpoint of `L[pid w]`! -/
theorem exists_distinct_paths_O2_and_R {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (L : List (PathPiece G)) {O₂ R : Finset V} (hdisj : Disjoint O₂ R)
    (hO2 : ∀ w ∈ O₂, endCount L w = 2) (hR : ∀ w ∈ R, endCount L w = 1)
    {need : ℕ} (hneed : 2 * need ≤ R.card + 1) :
    ∃ (E : Finset V) (pid : ∀ w, w ∈ O₂ ∪ E → Fin L.length),
      E ⊆ R ∧ E.card = need ∧
      (∀ w (hw : w ∈ O₂ ∪ E), w = (L[(pid w hw).val]).fst ∨ w = (L[(pid w hw).val]).snd) ∧
      (∀ a (ha : a ∈ O₂ ∪ E) b (hb : b ∈ O₂ ∪ E), pid a ha = pid b hb → a = b) := by
  classical
  by_cases hL : L.length = 0
  · have hO2e : O₂ = ∅ := by
      ext w; simp only [Finset.notMem_empty, iff_false]
      intro hw
      have h1 := hO2 w hw
      have hLnil : L = [] := List.eq_nil_of_length_eq_zero hL
      rw [hLnil] at h1; simp [endCount] at h1
    have hRe : R = ∅ := by
      ext w; simp only [Finset.notMem_empty, iff_false]
      intro hw
      have h1 := hR w hw
      have hLnil : L = [] := List.eq_nil_of_length_eq_zero hL
      rw [hLnil] at h1; simp [endCount] at h1
    have hneed0 : need = 0 := by rw [hRe, Finset.card_empty] at hneed; omega
    subst hO2e; subst hRe; subst hneed0
    exact ⟨∅, fun _ h => absurd h (by simp), Finset.Subset.refl _, rfl,
      fun _ h => absurd h (by simp), fun _ h => absurd h (by simp)⟩
  · have hL_pos : 0 < L.length := Nat.pos_of_ne_zero hL
    let I : V → Finset (Fin L.length) := fun w =>
      Finset.univ.filter (fun i : Fin L.length => w = (L[i.val]).fst ∨ w = (L[i.val]).snd)
    have hI_def : ∀ w i, i ∈ I w ↔ (w = (L[i.val]).fst ∨ w = (L[i.val]).snd) := by
      intro w i; simp [I]
    have hI_card : ∀ w, (I w).card = endCount L w := fun w => card_endIndices_eq_endCount L w
    -- Stronger inductive form matching ALL of `O₂` + at least `(R.card + 1) / 2` elements of `R` inside `U`!
    have hstrong : ∀ (s : ℕ) (U : Finset (Fin L.length)) (O₂ R : Finset V),
        O₂.card + R.card = s → Disjoint O₂ R →
        (∀ w ∈ O₂, (I w).card = 2) → (∀ w ∈ R, (I w).card = 1) →
        (∀ w ∈ O₂, I w ⊆ U) → (∀ w ∈ R, I w ⊆ U) →
        ∃ (E : Finset V) (pid : V → Fin L.length),
          E ⊆ R ∧ R.card ≤ 2 * E.card ∧
          (∀ w ∈ O₂ ∪ E, pid w ∈ U ∧ pid w ∈ I w) ∧
          (∀ a ∈ O₂ ∪ E, ∀ b ∈ O₂ ∪ E, pid a = pid b → a = b) := by
      intro s
      induction s using Nat.strong_induction_on with
      | h s ih =>
        intro U O₂ R hs hdisj' hO2c hRc hO2U hRU
        by_cases hRne : R.Nonempty
        · obtain ⟨w, hwR⟩ := hRne
          obtain ⟨i, hi_Iw⟩ := Finset.card_pos.mp (show 0 < (I w).card by rw [hRc w hwR]; omega)
          have hi_U : i ∈ U := hRU w hwR hi_Iw
          have hw_notO2 : w ∉ O₂ := Finset.disjoint_right.mp hdisj' hwR
          obtain ⟨U', O₂', R', f₁, hU'_sub, hO2'_sub, hR'_sub, hR_card, hO2'_U', hR'_U', hf1_mem, hf1_inj⟩ :=
            peel_O2_chain L I hI_def O₂.card U O₂ (R.erase w) rfl
              (hdisj'.mono_right (Finset.erase_subset w R)) hO2c hO2U
              (fun z hz => hRU z (Finset.mem_of_mem_erase hz)) w i hi_U hi_Iw hw_notO2 (Finset.notMem_erase w R)
          have hlt : O₂'.card + R'.card < s := by
            have h1 := Finset.card_le_card hO2'_sub
            have h2 := Finset.card_le_card hR'_sub
            have h3 := Finset.card_erase_add_one hwR
            omega
          obtain ⟨E', f₂, hE'_sub, hE'_card, hf2_mem, hf2_inj⟩ :=
            ih (O₂'.card + R'.card) hlt U' O₂' R' rfl
              (hdisj'.mono hO2'_sub (hR'_sub.trans (Finset.erase_subset w R)))
              (fun z hz => hO2c z (hO2'_sub hz))
              (fun z hz => hRc z (Finset.mem_of_mem_erase (hR'_sub hz)))
              hO2'_U' hR'_U'
          let E := insert w E'
          let pid : V → Fin L.length := fun z => if z ∈ O₂' ∪ E' then f₂ z else f₁ z
          have hw_notE' : w ∉ E' := fun hm => (Finset.notMem_erase w R) (hR'_sub (hE'_sub hm))
          have hU'_subU : U' ⊆ U := hU'_sub.trans (Finset.erase_subset i U)
          have hpart : ∀ z ∈ O₂ ∪ E, z ∈ O₂' ∪ E' ∨ z ∈ insert w (O₂ \ O₂') := by
            intro z hz
            simp only [E, Finset.mem_union, Finset.mem_insert, Finset.mem_sdiff] at hz ⊢
            rcases hz with hzO | rfl | hzE'
            · by_cases h : z ∈ O₂'; exact Or.inl (Or.inl h); exact Or.inr (Or.inr ⟨hzO, h⟩)
            · exact Or.inr (Or.inl rfl)
            · exact Or.inl (Or.inr hzE')
          refine ⟨E, pid, ?_, ?_, ?_, ?_⟩
          · exact Finset.insert_subset hwR (hE'_sub.trans (hR'_sub.trans (Finset.erase_subset w R)))
          · have h1 := Finset.card_insert_of_notMem hw_notE'
            have h2 := Finset.card_erase_add_one hwR
            dsimp only [E]; omega
          · intro z hz
            by_cases h1 : z ∈ O₂' ∪ E'
            · simp only [pid, if_pos h1]
              obtain ⟨hu, hi⟩ := hf2_mem z h1
              exact ⟨hU'_subU hu, hi⟩
            · have h2 : z ∈ insert w (O₂ \ O₂') := (hpart z hz).resolve_left h1
              simp only [pid, if_neg h1]
              obtain ⟨hu, hi⟩ := hf1_mem z h2
              exact ⟨(Finset.mem_sdiff.mp hu).1, hi⟩
          · intro a ha b hb hfab
            by_cases ha1 : a ∈ O₂' ∪ E' <;> by_cases hb1 : b ∈ O₂' ∪ E'
            · simp only [pid, if_pos ha1, if_pos hb1] at hfab; exact hf2_inj a ha1 b hb1 hfab
            · have hb2 := (hpart b hb).resolve_left hb1
              simp only [pid, if_pos ha1, if_neg hb1] at hfab
              have h1 := (hf2_mem a ha1).1
              have h2 := (hf1_mem b hb2).1
              rw [hfab] at h1; exact absurd h1 (Finset.mem_sdiff.mp h2).2
            · have ha2 := (hpart a ha).resolve_left ha1
              simp only [pid, if_neg ha1, if_pos hb1] at hfab
              have h1 := (hf1_mem a ha2).1
              have h2 := (hf2_mem b hb1).1
              rw [← hfab] at h2; exact absurd h2 (Finset.mem_sdiff.mp h1).2
            · have ha2 := (hpart a ha).resolve_left ha1
              have hb2 := (hpart b hb).resolve_left hb1
              simp only [pid, if_neg ha1, if_neg hb1] at hfab
              exact hf1_inj a ha2 b hb2 hfab
        · -- `R = ∅`! Match `O₂`!
          have hR_eq : R = ∅ := Finset.not_nonempty_iff_eq_empty.mp hRne
          subst hR_eq
          by_cases hO2ne : O₂.Nonempty
          · obtain ⟨o, hoO2⟩ := hO2ne
            obtain ⟨i, hi_Io⟩ := Finset.card_pos.mp (show 0 < (I o).card by rw [hO2c o hoO2]; omega)
            have hi_U : i ∈ U := hO2U o hoO2 hi_Io
            obtain ⟨U', O₂', _, f₁, hU'_sub, hO2'_sub, _, _, hO2'_U', _, hf1_mem, hf1_inj⟩ :=
              peel_O2_chain L I hI_def (O₂.erase o).card U (O₂.erase o) ∅ rfl (Finset.disjoint_empty_right _)
                (fun z hz => hO2c z (Finset.mem_of_mem_erase hz))
                (fun z hz => hO2U z (Finset.mem_of_mem_erase hz))
                (fun _ h => nomatch h) o i hi_U hi_Io (Finset.notMem_erase o O₂) (Finset.notMem_empty o)
            have hlt : O₂'.card + (∅ : Finset V).card < s := by
              have h1 := Finset.card_le_card hO2'_sub
              have h2 := Finset.card_erase_add_one hoO2
              simp at hs ⊢; omega
            obtain ⟨E', f₂, hE'_sub, _, hf2_mem, hf2_inj⟩ :=
              ih (O₂'.card + 0) hlt U' O₂' ∅ rfl (Finset.disjoint_empty_right _)
                (fun z hz => hO2c z (Finset.mem_of_mem_erase (hO2'_sub hz)))
                (fun _ h => nomatch h) hO2'_U' (fun _ h => nomatch h)
            have hE'_eq : E' = ∅ := Finset.subset_empty.mp hE'_sub
            subst hE'_eq
            have hset_eq : insert o ((O₂.erase o) \ O₂') = O₂ \ O₂' := by
              ext z; simp only [Finset.mem_insert, Finset.mem_sdiff, Finset.mem_erase]
              constructor
              · rintro (hzo | ⟨⟨_, hzO⟩, hz'⟩)
                · subst hzo; exact ⟨hoO2, fun hm => (Finset.notMem_erase z O₂) (hO2'_sub hm)⟩
                · exact ⟨hzO, hz'⟩
              · rintro ⟨hzO, hz'⟩
                by_cases hzo : z = o; exact Or.inl hzo; exact Or.inr ⟨⟨hzo, hzO⟩, hz'⟩
            rw [hset_eq] at hf1_mem hf1_inj
            simp only [Finset.union_empty] at hf2_mem hf2_inj
            let pid : V → Fin L.length := fun z => if z ∈ O₂' then f₂ z else f₁ z
            have hU'_subU : U' ⊆ U := hU'_sub.trans (Finset.erase_subset i U)
            refine ⟨∅, pid, Finset.Subset.refl _, by simp, ?_, ?_⟩
            · intro z hz
              rw [Finset.union_empty] at hz
              by_cases h1 : z ∈ O₂'
              · simp only [pid, if_pos h1]
                obtain ⟨hu, hi⟩ := hf2_mem z h1; exact ⟨hU'_subU hu, hi⟩
              · simp only [pid, if_neg h1]
                obtain ⟨hu, hi⟩ := hf1_mem z (Finset.mem_sdiff.mpr ⟨hz, h1⟩)
                exact ⟨(Finset.mem_sdiff.mp hu).1, hi⟩
            · intro a ha b hb hfab
              rw [Finset.union_empty] at ha hb
              by_cases ha1 : a ∈ O₂' <;> by_cases hb1 : b ∈ O₂'
              · simp only [pid, if_pos ha1, if_pos hb1] at hfab; exact hf2_inj a ha1 b hb1 hfab
              · simp only [pid, if_pos ha1, if_neg hb1] at hfab
                have h1 := (hf2_mem a ha1).1
                have h2 := (hf1_mem b (Finset.mem_sdiff.mpr ⟨hb, hb1⟩)).1
                rw [hfab] at h1; exact absurd h1 (Finset.mem_sdiff.mp h2).2
              · simp only [pid, if_neg ha1, if_pos hb1] at hfab
                have h1 := (hf1_mem a (Finset.mem_sdiff.mpr ⟨ha, ha1⟩)).1
                have h2 := (hf2_mem b hb1).1
                rw [← hfab] at h2; exact absurd h2 (Finset.mem_sdiff.mp h1).2
              · simp only [pid, if_neg ha1, if_neg hb1] at hfab
                exact hf1_inj a (Finset.mem_sdiff.mpr ⟨ha, ha1⟩) b (Finset.mem_sdiff.mpr ⟨hb, hb1⟩) hfab
          · have hO2_eq : O₂ = ∅ := Finset.not_nonempty_iff_eq_empty.mp hO2ne
            subst hO2_eq
            exact ⟨∅, fun _ => ⟨0, hL_pos⟩, Finset.Subset.refl _, by simp,
              fun _ h => by simp at h, fun _ h => by simp at h⟩
    obtain ⟨E_big, pid, hE_sub, hE_card, hpid_mem, hpid_inj⟩ :=
      hstrong (O₂.card + R.card) Finset.univ O₂ R rfl hdisj
        (fun w hw => (hI_card w).trans (hO2 w hw))
        (fun w hw => (hI_card w).trans (hR w hw))
        (fun _ _ => Finset.subset_univ _) (fun _ _ => Finset.subset_univ _)
    obtain ⟨E, hE_sub', hE_card'⟩ := Finset.exists_subset_card_eq (show need ≤ E_big.card by omega)
    refine ⟨E, fun w _ => pid w, hE_sub'.trans hE_sub, hE_card', ?_, ?_⟩
    · intro w hw
      have hw' : w ∈ O₂ ∪ E_big := Finset.union_subset_union_right hE_sub' hw
      exact (hI_def w (pid w)).mp (hpid_mem w hw').2
    · intro a ha b hb hEq
      exact hpid_inj a (Finset.union_subset_union_right hE_sub' ha)
        b (Finset.union_subset_union_right hE_sub' hb) hEq

/- ### Part 2B: Degree-4 Path-Support Bound (`≤ 2` paths) & Hall 2×2 Avoidance -/

private def singleEdgePiece' {V : Type*} {G : SimpleGraph V} {a b : V} (h : G.Adj a b) :
    PathPiece G where
  fst := a
  snd := b
  walk := Walk.cons h Walk.nil
  isPath := by simp [Walk.cons_isPath_iff, h.ne]
  ne_ends := h.ne

private lemma singleEdgePiece'_edgeSet {V : Type*} {G : SimpleGraph V} {a b : V} (h : G.Adj a b) :
    (singleEdgePiece' h).walk.toSubgraph.edgeSet = {s(a, b)} := by
  ext e; simp [singleEdgePiece']

private def twoEdgePiece' {V : Type*} {G : SimpleGraph V} {a v b : V}
    (h1 : G.Adj a v) (h2 : G.Adj v b) (hab : a ≠ b) : PathPiece G where
  fst := a
  snd := b
  walk := Walk.cons h1 (Walk.cons h2 Walk.nil)
  isPath := by
    rw [Walk.cons_isPath_iff]
    refine ⟨by simp [Walk.cons_isPath_iff, h2.ne], ?_⟩
    simp [h1.ne, hab]
  ne_ends := hab

private lemma twoEdgePiece'_edgeSet {V : Type*} {G : SimpleGraph V} {a v b : V}
    (h1 : G.Adj a v) (h2 : G.Adj v b) (hab : a ≠ b) :
    (twoEdgePiece' h1 h2 hab).walk.toSubgraph.edgeSet = {s(a, v), s(v, b)} := by
  ext e; simp [twoEdgePiece', or_comm]

private def extendPiece1' {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (P : PathPiece G) {w v : V} (hw : w = P.fst ∨ w = P.snd)
    (hwv : G.Adj w v) (hv : v ∉ P.walk.support) : PathPiece G :=
  if h : w = P.fst then
    { fst := v
      snd := P.snd
      walk := Walk.cons (h ▸ hwv.symm) P.walk
      isPath := (Walk.cons_isPath_iff _ _).mpr ⟨P.isPath, hv⟩
      ne_ends := fun heq => hv (heq ▸ Walk.end_mem_support P.walk) }
  else
    have h2 : w = P.snd := hw.resolve_left h
    { fst := v
      snd := P.fst
      walk := Walk.cons (h2 ▸ hwv.symm) P.walk.reverse
      isPath := (Walk.cons_isPath_iff _ _).mpr ⟨P.isPath.reverse, by simpa using hv⟩
      ne_ends := fun heq => hv (heq ▸ Walk.start_mem_support P.walk) }

private lemma extendPiece1'_ends {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (P : PathPiece G) {w v : V} (hw : w = P.fst ∨ w = P.snd)
    (hwv : G.Adj w v) (hv : v ∉ P.walk.support) :
    (extendPiece1' P hw hwv hv).fst = v ∧ (extendPiece1' P hw hwv hv).snd = otherEnd' P w := by
  unfold extendPiece1' otherEnd'
  split_ifs <;> exact ⟨rfl, rfl⟩

private lemma extendPiece1'_edgeSet {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (P : PathPiece G) {w v : V} (hw : w = P.fst ∨ w = P.snd)
    (hwv : G.Adj w v) (hv : v ∉ P.walk.support) :
    (extendPiece1' P hw hwv hv).walk.toSubgraph.edgeSet =
      insert s(v, w) P.walk.toSubgraph.edgeSet := by
  unfold extendPiece1'
  by_cases h : w = P.fst
  · rw [dif_pos h]; subst h; ext e; simp
  · rw [dif_neg h]; have h2 : w = P.snd := hw.resolve_left h; subst h2; ext e; simp

private def extendPiece2' {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (P : PathPiece G) {w v x : V} (hw : w = P.fst ∨ w = P.snd)
    (hwv : G.Adj w v) (hvx : G.Adj v x)
    (hv : v ∉ P.walk.support) (hx : x ∉ P.walk.support) : PathPiece G :=
  if h : w = P.fst then
    { fst := x
      snd := P.snd
      walk := Walk.cons hvx.symm (Walk.cons (h ▸ hwv.symm) P.walk)
      isPath := by
        rw [Walk.cons_isPath_iff]
        refine ⟨(Walk.cons_isPath_iff _ _).mpr ⟨P.isPath, hv⟩, ?_⟩
        simp [hvx.ne.symm, hx]
      ne_ends := fun heq => hx (heq ▸ Walk.end_mem_support P.walk) }
  else
    have h2 : w = P.snd := hw.resolve_left h
    { fst := x
      snd := P.fst
      walk := Walk.cons hvx.symm (Walk.cons (h2 ▸ hwv.symm) P.walk.reverse)
      isPath := by
        rw [Walk.cons_isPath_iff]
        refine ⟨(Walk.cons_isPath_iff _ _).mpr ⟨P.isPath.reverse, by simpa using hv⟩, ?_⟩
        simp [hvx.ne.symm, hx]
      ne_ends := fun heq => hx (heq ▸ Walk.start_mem_support P.walk) }

private lemma extendPiece2'_ends {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (P : PathPiece G) {w v x : V} (hw : w = P.fst ∨ w = P.snd)
    (hwv : G.Adj w v) (hvx : G.Adj v x)
    (hv : v ∉ P.walk.support) (hx : x ∉ P.walk.support) :
    (extendPiece2' P hw hwv hvx hv hx).fst = x ∧
    (extendPiece2' P hw hwv hvx hv hx).snd = otherEnd' P w := by
  unfold extendPiece2' otherEnd'
  split_ifs <;> exact ⟨rfl, rfl⟩

private lemma extendPiece2'_edgeSet {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (P : PathPiece G) {w v x : V} (hw : w = P.fst ∨ w = P.snd)
    (hwv : G.Adj w v) (hvx : G.Adj v x)
    (hv : v ∉ P.walk.support) (hx : x ∉ P.walk.support) :
    (extendPiece2' P hw hwv hvx hv hx).walk.toSubgraph.edgeSet =
      insert s(v, x) (insert s(v, w) P.walk.toSubgraph.edgeSet) := by
  unfold extendPiece2'
  by_cases h : w = P.fst
  · rw [dif_pos h]; subst h; ext e; simp [Sym2.eq_swap]; tauto
  · rw [dif_neg h]; have h2 : w = P.snd := hw.resolve_left h; subst h2; ext e; simp [Sym2.eq_swap]; tauto

private lemma exists_inc_edge_of_mem_support' {V : Type*} {H : SimpleGraph V}
    (P : PathPiece H) {x : V} (hx : x ∈ P.walk.support) :
    ∃ e ∈ P.walk.edges, x ∈ e := by
  rcases P with ⟨a, b, w, _, hne⟩
  have hex : ∀ {a b : V} (w : H.Walk a b), ¬ w.Nil → ∀ z ∈ w.support, ∃ e ∈ w.edges, z ∈ e := by
    intro a b w
    induction w with
    | nil => intro h; exact absurd Walk.Nil.nil h
    | @cons u v c huv w' ih =>
      intro _ z hz
      simp only [Walk.support_cons, List.mem_cons] at hz
      rcases hz with hzu | hz'
      · subst hzu; exact ⟨s(z, v), by simp, by simp⟩
      · cases w' with
        | nil =>
          simp only [Walk.support_nil, List.mem_singleton] at hz'
          subst hz'; exact ⟨s(u, z), by simp, by simp⟩
        | @cons _ v' _ hvv' w'' =>
          obtain ⟨e, he, hze⟩ := ih (by intro h; cases h) z hz'
          exact ⟨e, List.mem_cons_of_mem _ he, hze⟩
  exact hex w (by intro h; cases h; exact hne rfl) x hx

private lemma two_inc_edges_of_internal {V : Type*} [DecidableEq V] {H : SimpleGraph V}
    (P : PathPiece H) {x : V} (hx : x ∈ P.walk.support) (hx1 : x ≠ P.fst) (hx2 : x ≠ P.snd) :
    2 ≤ (P.walk.edges.toFinset.filter (fun e => x ∈ e)).card := by
  let A : PathPiece H :=
    { fst := P.fst, snd := x, walk := P.walk.takeUntil x hx,
      isPath := P.isPath.takeUntil hx, ne_ends := hx1.symm }
  let B : PathPiece H :=
    { fst := x, snd := P.snd, walk := P.walk.dropUntil x hx,
      isPath := P.isPath.dropUntil hx, ne_ends := hx2 }
  have hedg : A.walk.edges ++ B.walk.edges = P.walk.edges := by
    change (P.walk.takeUntil x hx).edges ++ (P.walk.dropUntil x hx).edges = P.walk.edges
    rw [← Walk.edges_append, P.walk.take_spec hx]
  obtain ⟨e1, he1, hxe1⟩ := exists_inc_edge_of_mem_support' A (Walk.end_mem_support A.walk)
  obtain ⟨e2, he2, hxe2⟩ := exists_inc_edge_of_mem_support' B (Walk.start_mem_support B.walk)
  have hne : e1 ≠ e2 := by
    intro heq; subst heq
    have hnd := P.isPath.edges_nodup
    rw [← hedg, List.nodup_append] at hnd
    exact hnd.2.2 e1 he1 e1 he2 rfl
  have hsub : ({e1, e2} : Finset (Sym2 V)) ⊆ P.walk.edges.toFinset.filter (fun e => x ∈ e) := by
    intro e he
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    simp only [Finset.mem_filter, List.mem_toFinset, ← hedg, List.mem_append]
    rcases he with rfl | rfl
    · exact ⟨Or.inl he1, hxe1⟩
    · exact ⟨Or.inr he2, hxe2⟩
  have h2 := Finset.card_pair hne
  have hle := Finset.card_le_card hsub
  omega

/-- **Degree-4 Path-Support Bound (`card_paths_containing_le_two`):**
In any pairwise edge-disjoint path list `L` on `H`, if either
`(H.degree x ≤ 3 ∧ endCount L x = 1)` or `(H.degree x ≤ 4 ∧ endCount L x = 0)`,
then `x` lies in the support of AT MOST `2` paths of `L`! -/
theorem card_paths_containing_le_two {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} [DecidableRel H.Adj]
    {L : List (PathPiece H)} (hpd : PairwiseEdgeDisj L) {x : V}
    (hdeg : (H.degree x ≤ 3 ∧ endCount L x = 1) ∨ (H.degree x ≤ 4 ∧ endCount L x = 0)) :
    (Finset.univ.filter (fun i : Fin L.length => x ∈ (L[i.val]).walk.support)).card ≤ 2 := by
  classical
  let S := Finset.univ.filter (fun i : Fin L.length => x ∈ (L[i.val]).walk.support)
  let S_end := S.filter (fun i : Fin L.length => x = (L[i.val]).fst ∨ x = (L[i.val]).snd)
  let S_int := S.filter (fun i : Fin L.length => ¬ (x = (L[i.val]).fst ∨ x = (L[i.val]).snd))
  have hSend_eq : S_end = Finset.univ.filter (fun i : Fin L.length => x = (L[i.val]).fst ∨ x = (L[i.val]).snd) := by
    ext i; simp only [S_end, S, Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
    rintro (h | h) <;> rw [h]
    · exact Walk.start_mem_support _
    · exact Walk.end_mem_support _
  have hSend_card : S_end.card = endCount L x := by
    rw [hSend_eq, card_endIndices_eq_endCount]
  have hS_union : S_end ∪ S_int = S := Finset.filter_union_filter_not_eq _ _
  have hS_disj : Disjoint S_end S_int := Finset.disjoint_filter_filter_not _ _ _
  have hS_card : S.card = S_end.card + S_int.card := by
    rw [← hS_union, Finset.card_union_of_disjoint hS_disj]
  let inc : Fin L.length → Finset (Sym2 V) :=
    fun i => (L[i.val]).walk.edges.toFinset.filter (fun e => x ∈ e)
  have hinc_sub : ∀ i ∈ S, inc i ⊆ H.incidenceFinset x := by
    intro i _ e he
    simp only [inc, Finset.mem_filter, List.mem_toFinset] at he
    rw [mem_incidenceFinset]
    exact ⟨Walk.edges_subset_edgeSet _ he.1, he.2⟩
  have hinc_disj : (S : Set (Fin L.length)).PairwiseDisjoint inc := by
    intro a _ b _ hab
    rw [Function.onFun, Finset.disjoint_left]
    intro e hea heb
    simp only [inc, Finset.mem_filter, List.mem_toFinset] at hea heb
    have hdisj : Disjoint (L[a.val]).walk.toSubgraph.edgeSet (L[b.val]).walk.toSubgraph.edgeSet := by
      rcases lt_or_gt_of_ne (fun h => hab (Fin.ext h)) with hlt | hgt
      · exact List.pairwise_iff_getElem.mp hpd a.val b.val a.isLt b.isLt hlt
      · exact (List.pairwise_iff_getElem.mp hpd b.val a.val b.isLt a.isLt hgt).symm
    exact Set.disjoint_left.mp hdisj ((Walk.mem_edges_toSubgraph _).mpr hea.1)
      ((Walk.mem_edges_toSubgraph _).mpr heb.1)
  have hsum_le : ∑ i ∈ S, (inc i).card ≤ H.degree x := by
    rw [← Finset.card_biUnion hinc_disj, ← H.card_incidenceFinset_eq_degree]
    exact Finset.card_le_card (Finset.biUnion_subset.mpr hinc_sub)
  have hsum_split : ∑ i ∈ S, (inc i).card = ∑ i ∈ S_end, (inc i).card + ∑ i ∈ S_int, (inc i).card := by
    rw [← hS_union, Finset.sum_union hS_disj]
  have h1 : S_end.card ≤ ∑ i ∈ S_end, (inc i).card := by
    calc S_end.card = ∑ _i ∈ S_end, 1 := by simp
      _ ≤ ∑ i ∈ S_end, (inc i).card := by
        refine Finset.sum_le_sum (fun i hi => ?_)
        have hxS : x ∈ (L[i.val]).walk.support := (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2
        obtain ⟨e, he, hxe⟩ := exists_inc_edge_of_mem_support' (L[i.val]) hxS
        exact Finset.card_pos.mpr ⟨e, by simp [inc, he, hxe]⟩
  have h2 : 2 * S_int.card ≤ ∑ i ∈ S_int, (inc i).card := by
    calc 2 * S_int.card = ∑ _i ∈ S_int, 2 := by simp [mul_comm]
      _ ≤ ∑ i ∈ S_int, (inc i).card := by
        refine Finset.sum_le_sum (fun i hi => ?_)
        have hiS := Finset.mem_filter.mp hi
        have hxS : x ∈ (L[i.val]).walk.support := (Finset.mem_filter.mp hiS.1).2
        push Not at hiS
        exact two_inc_edges_of_internal (L[i.val]) hxS hiS.2.1 hiS.2.2
  change S.card ≤ 2
  rcases hdeg with ⟨hd, hec⟩ | ⟨hd, hec⟩ <;> omega

/-- Corollary 1: Any `x` lying on `≤ 2` paths avoids at least one of any 3 distinct paths. -/
private lemma exists_avoid_of_three {V : Type*} [DecidableEq V] {H : SimpleGraph V}
    (L : List (PathPiece H)) {x : V}
    (hle : (Finset.univ.filter (fun i : Fin L.length => x ∈ (L[i.val]).walk.support)).card ≤ 2)
    {i₁ i₂ i₃ : Fin L.length} (h12 : i₁ ≠ i₂) (h13 : i₁ ≠ i₃) (h23 : i₂ ≠ i₃) :
    x ∉ (L[i₁.val]).walk.support ∨ x ∉ (L[i₂.val]).walk.support ∨ x ∉ (L[i₃.val]).walk.support := by
  by_contra hnot; push Not at hnot
  obtain ⟨hm1, hm2, hm3⟩ := hnot
  have hsub : ({i₁, i₂, i₃} : Finset (Fin L.length)) ⊆
      Finset.univ.filter (fun i : Fin L.length => x ∈ (L[i.val]).walk.support) := by
    intro i hi; simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hi with rfl | rfl | rfl <;> assumption
  have hc3 : ({i₁, i₂, i₃} : Finset (Fin L.length)).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [h12, h13]), Finset.card_pair h23]
  have := Finset.card_le_card hsub; omega

/-- Corollary 2 (**Hall 2×2 Avoidance**): Given 4 distinct paths and 2 vertices `x₁, x₂` each lying on
`≤ 2` paths of `L`, there exist DISTINCT `a ≠ b : Fin 4` with `x₁ ∉ V(L[f a])` and `x₂ ∉ V(L[f b])`! -/
private lemma exists_hall2x2_of_four {V : Type*} [DecidableEq V] {H : SimpleGraph V}
    (L : List (PathPiece H)) {x₁ x₂ : V}
    (hle1 : (Finset.univ.filter (fun i : Fin L.length => x₁ ∈ (L[i.val]).walk.support)).card ≤ 2)
    (hle2 : (Finset.univ.filter (fun i : Fin L.length => x₂ ∈ (L[i.val]).walk.support)).card ≤ 2)
    (f : Fin 4 → Fin L.length) (hf : Function.Injective f) :
    ∃ a b : Fin 4, a ≠ b ∧
      x₁ ∉ (L[(f a).val]).walk.support ∧ x₂ ∉ (L[(f b).val]).walk.support := by
  have havoid : ∀ x : V,
      (Finset.univ.filter (fun i : Fin L.length => x ∈ (L[i.val]).walk.support)).card ≤ 2 →
      2 ≤ (Finset.univ.filter (fun j : Fin 4 => x ∉ (L[(f j).val]).walk.support)).card := by
    intro x hle
    let hit := Finset.univ.filter (fun j : Fin 4 => x ∈ (L[(f j).val]).walk.support)
    let miss := Finset.univ.filter (fun j : Fin 4 => x ∉ (L[(f j).val]).walk.support)
    have hcard_sum : hit.card + miss.card = 4 := by
      rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter_filter_not _ _ _),
        Finset.filter_union_filter_not_eq]; simp
    have hhit_le : hit.card ≤ 2 := by
      have hmap : hit.image f ⊆ Finset.univ.filter (fun i : Fin L.length => x ∈ (L[i.val]).walk.support) := by
        intro i hi
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hi
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩
      have h1 := Finset.card_le_card hmap
      rw [Finset.card_image_of_injective _ hf] at h1
      omega
    dsimp only [miss] at hcard_sum; omega
  let A₁ := Finset.univ.filter (fun j : Fin 4 => x₁ ∉ (L[(f j).val]).walk.support)
  let A₂ := Finset.univ.filter (fun j : Fin 4 => x₂ ∉ (L[(f j).val]).walk.support)
  have hA1 : 2 ≤ A₁.card := havoid x₁ hle1
  have hA2 : 2 ≤ A₂.card := havoid x₂ hle2
  obtain ⟨a, ha⟩ := Finset.card_pos.mp (show 0 < A₁.card by omega)
  have hA2e : 0 < (A₂.erase a).card := by
    by_cases hm : a ∈ A₂
    · have := Finset.card_erase_add_one hm; omega
    · rw [Finset.erase_eq_of_notMem hm]; omega
  obtain ⟨b, hb⟩ := Finset.card_pos.mp hA2e
  exact ⟨a, b, (Finset.ne_of_mem_erase hb).symm,
    (Finset.mem_filter.mp ha).2, (Finset.mem_filter.mp (Finset.mem_of_mem_erase hb)).2⟩

/- ### Part 2C: Opaque List-Surgery Primitives & the 5 Clean `deg(v) = 6` Lifts (`a = 0, 1, 2, 3, 4`) -/

private lemma sym2_eq_self_iff' {V : Type*} {v a b : V} : s(v, a) = s(v, b) ↔ a = b := by
  rw [Sym2.eq_iff]
  constructor
  · rintro (⟨_, rfl⟩ | ⟨rfl, rfl⟩) <;> rfl
  · rintro rfl; exact Or.inl ⟨rfl, rfl⟩

private lemma edgeUnion_cons' {V : Type*} {G : SimpleGraph V}
    (Q : PathPiece G) (L : List (PathPiece G)) :
    edgeUnion (Q :: L) = Q.walk.toSubgraph.edgeSet ∪ edgeUnion L := by
  ext e
  simp only [edgeUnion, Set.mem_iUnion, List.mem_cons, Set.mem_union, exists_prop]
  constructor
  · rintro ⟨P, rfl | hPL, he⟩
    · exact Or.inl he
    · exact Or.inr ⟨P, hPL, he⟩
  · rintro (he | ⟨P, hPL, he⟩)
    · exact ⟨Q, Or.inl rfl, he⟩
    · exact ⟨P, Or.inr hPL, he⟩

private lemma endCount_set_extendPiece1' {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (L : List (PathPiece G)) (i : Fin L.length) {w v : V}
    (hw : w = (L[i.val]).fst ∨ w = (L[i.val]).snd)
    (hwv : G.Adj w v) (hv : v ∉ (L[i.val]).walk.support) (z : V) :
    endCount (L.set i.val (extendPiece1' (L[i.val]) hw hwv hv)) z + (if z = w then 1 else 0) =
      endCount L z + (if z = v then 1 else 0) := by
  have hset := endCount_set L i (extendPiece1' (L[i.val]) hw hwv hv) z
  have hends := extendPiece1'_ends (L[i.val]) hw hwv hv
  rw [hends.1, hends.2] at hset
  have hiff := mem_ends_iff_otherEnd' (L[i.val]) hw z
  simp only [hiff] at hset
  have hne1 : otherEnd' (L[i.val]) w ≠ w := otherEnd'_ne (L[i.val]) hw
  have hne2 : otherEnd' (L[i.val]) w ≠ v := fun h => hv (h ▸ otherEnd'_mem_support (L[i.val]) w)
  by_cases hz : z = otherEnd' (L[i.val]) w
  · rw [hz] at hset ⊢; simp [hne1, hne2] at hset ⊢; omega
  · simp [hz] at hset ⊢; omega

private lemma endCount_set_extendPiece2' {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (L : List (PathPiece G)) (i : Fin L.length) {w v x : V}
    (hw : w = (L[i.val]).fst ∨ w = (L[i.val]).snd)
    (hwv : G.Adj w v) (hvx : G.Adj v x)
    (hv : v ∉ (L[i.val]).walk.support) (hx : x ∉ (L[i.val]).walk.support) (z : V) :
    endCount (L.set i.val (extendPiece2' (L[i.val]) hw hwv hvx hv hx)) z + (if z = w then 1 else 0) =
      endCount L z + (if z = x then 1 else 0) := by
  have hset := endCount_set L i (extendPiece2' (L[i.val]) hw hwv hvx hv hx) z
  have hends := extendPiece2'_ends (L[i.val]) hw hwv hvx hv hx
  rw [hends.1, hends.2] at hset
  have hiff := mem_ends_iff_otherEnd' (L[i.val]) hw z
  simp only [hiff] at hset
  have hne1 : otherEnd' (L[i.val]) w ≠ w := otherEnd'_ne (L[i.val]) hw
  have hne2 : otherEnd' (L[i.val]) w ≠ x := fun h => hx (h ▸ otherEnd'_mem_support (L[i.val]) w)
  by_cases hz : z = otherEnd' (L[i.val]) w
  · rw [hz] at hset ⊢; simp [hne1, hne2] at hset ⊢; omega
  · simp [hz] at hset ⊢; omega

private lemma cons_piece_step' {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {L : List (PathPiece G)} (hpd : PairwiseEdgeDisj L) (Q : PathPiece G)
    (hdisj : Disjoint Q.walk.toSubgraph.edgeSet (edgeUnion L)) :
    PairwiseEdgeDisj (Q :: L) ∧
    edgeUnion (Q :: L) = Q.walk.toSubgraph.edgeSet ∪ edgeUnion L ∧
    ∀ z : V, endCount (Q :: L) z = endCount L z + (if z = Q.fst ∨ z = Q.snd then 1 else 0) := by
  refine ⟨?_, edgeUnion_cons' Q L, fun z => by rw [endCount_cons]; omega⟩
  rw [PairwiseEdgeDisj, List.pairwise_cons]
  refine ⟨fun P hPL => Set.disjoint_left.mpr (fun e heQ heP =>
    Set.disjoint_left.mp hdisj heQ (Set.mem_iUnion₂.mpr ⟨P, hPL, heP⟩)), hpd⟩

private lemma set_extend1_step' {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (L : List (PathPiece G)) (hpd : PairwiseEdgeDisj L)
    (i : Fin L.length) {w v : V}
    (hw : w = (L[i.val]).fst ∨ w = (L[i.val]).snd)
    (hwv : G.Adj w v) (hv : v ∉ (L[i.val]).walk.support)
    (hnot : s(v, w) ∉ edgeUnion L) :
    ∃ (L' : List (PathPiece G)) (hlen : L'.length = L.length),
      (∀ (j : ℕ) (hj : j < L.length), j ≠ i.val → L'[j]'(hlen ▸ hj) = L[j]) ∧
      PairwiseEdgeDisj L' ∧
      edgeUnion L' = insert s(v, w) (edgeUnion L) ∧
      ∀ z : V, endCount L' z + (if z = w then 1 else 0) =
        endCount L z + (if z = v then 1 else 0) := by
  let Q := extendPiece1' (L[i.val]) hw hwv hv
  have hQe : Q.walk.toSubgraph.edgeSet = insert s(v, w) (L[i.val]).walk.toSubgraph.edgeSet :=
    extendPiece1'_edgeSet _ hw hwv hv
  refine ⟨L.set i.val Q, List.length_set, ?_, ?_, ?_, fun z => endCount_set_extendPiece1' L i hw hwv hv z⟩
  · intro j hj hji; exact List.getElem_set_ne (Ne.symm hji) _
  · refine pairwiseEdgeDisj_set hpd i Q (fun j hji => ?_)
    rw [hQe, Set.disjoint_insert_left]
    refine ⟨fun hm => hnot (Set.mem_iUnion₂.mpr ⟨L[j.val], List.getElem_mem j.isLt, hm⟩), ?_⟩
    rcases lt_or_gt_of_ne (fun h => hji (Fin.ext h)) with hlt | hgt
    · exact (List.pairwise_iff_getElem.mp hpd j.val i.val j.isLt i.isLt hlt).symm
    · exact List.pairwise_iff_getElem.mp hpd i.val j.val i.isLt j.isLt hgt
  · rw [edgeUnion_set L i Q hpd, hQe]
    ext e; simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_sdiff]
    constructor
    · rintro ((rfl | heP) | ⟨he, _⟩)
      · exact Or.inl rfl
      · exact Or.inr (Set.mem_iUnion₂.mpr ⟨L[i.val], List.getElem_mem _, heP⟩)
      · exact Or.inr he
    · rintro (rfl | he)
      · exact Or.inl (Or.inl rfl)
      · by_cases hm : e ∈ (L[i.val]).walk.toSubgraph.edgeSet
        · exact Or.inl (Or.inr hm)
        · exact Or.inr ⟨he, hm⟩

private lemma set_extend2_step' {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (L : List (PathPiece G)) (hpd : PairwiseEdgeDisj L)
    (i : Fin L.length) {w v x : V}
    (hw : w = (L[i.val]).fst ∨ w = (L[i.val]).snd)
    (hwv : G.Adj w v) (hvx : G.Adj v x)
    (hv : v ∉ (L[i.val]).walk.support) (hx : x ∉ (L[i.val]).walk.support)
    (hnot1 : s(v, w) ∉ edgeUnion L) (hnot2 : s(v, x) ∉ edgeUnion L) :
    ∃ (L' : List (PathPiece G)) (hlen : L'.length = L.length),
      (∀ (j : ℕ) (hj : j < L.length), j ≠ i.val → L'[j]'(hlen ▸ hj) = L[j]) ∧
      PairwiseEdgeDisj L' ∧
      edgeUnion L' = insert s(v, x) (insert s(v, w) (edgeUnion L)) ∧
      ∀ z : V, endCount L' z + (if z = w then 1 else 0) =
        endCount L z + (if z = x then 1 else 0) := by
  let Q := extendPiece2' (L[i.val]) hw hwv hvx hv hx
  have hQe : Q.walk.toSubgraph.edgeSet = insert s(v, x) (insert s(v, w) (L[i.val]).walk.toSubgraph.edgeSet) :=
    extendPiece2'_edgeSet _ hw hwv hvx hv hx
  refine ⟨L.set i.val Q, List.length_set, ?_, ?_, ?_, fun z => endCount_set_extendPiece2' L i hw hwv hvx hv hx z⟩
  · intro j hj hji; exact List.getElem_set_ne (Ne.symm hji) _
  · refine pairwiseEdgeDisj_set hpd i Q (fun j hji => ?_)
    rw [hQe, Set.disjoint_insert_left, Set.disjoint_insert_left]
    refine ⟨fun hm => hnot2 (Set.mem_iUnion₂.mpr ⟨L[j.val], List.getElem_mem j.isLt, hm⟩),
      fun hm => hnot1 (Set.mem_iUnion₂.mpr ⟨L[j.val], List.getElem_mem j.isLt, hm⟩), ?_⟩
    rcases lt_or_gt_of_ne (fun h => hji (Fin.ext h)) with hlt | hgt
    · exact (List.pairwise_iff_getElem.mp hpd j.val i.val j.isLt i.isLt hlt).symm
    · exact List.pairwise_iff_getElem.mp hpd i.val j.val i.isLt j.isLt hgt
  · rw [edgeUnion_set L i Q hpd, hQe]
    ext e; simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_sdiff]
    constructor
    · rintro ((rfl | rfl | heP) | ⟨he, _⟩)
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Set.mem_iUnion₂.mpr ⟨L[i.val], List.getElem_mem _, heP⟩))
      · exact Or.inr (Or.inr he)
    · rintro (rfl | rfl | he)
      · exact Or.inl (Or.inl rfl)
      · exact Or.inl (Or.inr (Or.inl rfl))
      · by_cases hm : e ∈ (L[i.val]).walk.toSubgraph.edgeSet
        · exact Or.inl (Or.inr (Or.inr hm))
        · exact Or.inr ⟨he, hm⟩

private lemma edgeSet_eq_union_six_inc' {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {v w₁ w₂ w₃ w₄ w₅ w₆ : V}
    (hN : G.neighborFinset v = {w₁, w₂, w₃, w₄, w₅, w₆}) :
    G.edgeSet =
      {s(v, w₁), s(v, w₂), s(v, w₃), s(v, w₄), s(v, w₅), s(v, w₆)} ∪
      (G.edgeSet \ {e | v ∈ e}) := by
  have hadj : ∀ x ∈ ({w₁, w₂, w₃, w₄, w₅, w₆} : Finset V), G.Adj v x := fun x hx =>
    (mem_neighborFinset G v x).mp (hN ▸ hx)
  ext e
  simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_sdiff, Set.mem_ofPred_eq]
  constructor
  · intro he
    by_cases hv : v ∈ e
    · left
      induction e using Sym2.ind with
      | _ a b =>
        simp only [Sym2.mem_iff] at hv
        rcases hv with rfl | rfl
        · have hm : b ∈ G.neighborFinset v := (mem_neighborFinset G v b).mpr he
          rw [hN] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
        · have hm : a ∈ G.neighborFinset v := (mem_neighborFinset G v a).mpr he.symm
          rw [hN] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [Sym2.eq_swap]
    · exact Or.inr ⟨he, hv⟩
  · rintro ((rfl | rfl | rfl | rfl | rfl | rfl) | ⟨he, _⟩)
    · exact hadj w₁ (by simp)
    · exact hadj w₂ (by simp)
    · exact hadj w₃ (by simp)
    · exact hadj w₄ (by simp)
    · exact hadj w₅ (by simp)
    · exact hadj w₆ (by simp)
    · exact he

/-- Lift `a = 0`: add three 2-edge paths through `v`. (`endCount L v = 0`). -/
private lemma lift_deg6_a0 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {v r₁ r₂ r₃ r₄ r₅ r₆ : V}
    (hN : G.neighborFinset v = {r₁, r₂, r₃, r₄, r₅, r₆})
    (hnd : ([r₁, r₂, r₃, r₄, r₅, r₆] : List V).Nodup)
    {L₀ : List (PathPiece G)}
    (hpd₀ : PairwiseEdgeDisj L₀) (hu₀ : edgeUnion L₀ = G.edgeSet \ {e | v ∈ e}) :
    ∃ L : List (PathPiece G),
      IsPathListDecomp G L ∧
      ∀ z : V, endCount L z =
        endCount L₀ z + (if z ∈ ({r₁, r₂, r₃, r₄, r₅, r₆} : Finset V) then 1 else 0) := by
  have hadj : ∀ x ∈ ({r₁, r₂, r₃, r₄, r₅, r₆} : Finset V), G.Adj v x := fun x hx =>
    (mem_neighborFinset G v x).mp (hN ▸ hx)
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, not_false_eq_true, and_true] at hnd
  obtain ⟨⟨h12, h13, h14, h15, h16⟩, ⟨h23, h24, h25, h26⟩, ⟨h34, h35, h36⟩, ⟨h45, h46⟩, h56⟩ := hnd
  let Q1 := twoEdgePiece' (hadj r₁ (by simp)).symm (hadj r₂ (by simp)) h12
  let Q2 := twoEdgePiece' (hadj r₃ (by simp)).symm (hadj r₄ (by simp)) h34
  let Q3 := twoEdgePiece' (hadj r₅ (by simp)).symm (hadj r₆ (by simp)) h56
  have hQ1e : Q1.walk.toSubgraph.edgeSet = {s(v, r₁), s(v, r₂)} := by
    simpa [Q1, Sym2.eq_swap] using twoEdgePiece'_edgeSet (hadj r₁ (by simp)).symm (hadj r₂ (by simp)) h12
  have hQ2e : Q2.walk.toSubgraph.edgeSet = {s(v, r₃), s(v, r₄)} := by
    simpa [Q2, Sym2.eq_swap] using twoEdgePiece'_edgeSet (hadj r₃ (by simp)).symm (hadj r₄ (by simp)) h34
  have hQ3e : Q3.walk.toSubgraph.edgeSet = {s(v, r₅), s(v, r₆)} := by
    simpa [Q3, Sym2.eq_swap] using twoEdgePiece'_edgeSet (hadj r₅ (by simp)).symm (hadj r₆ (by simp)) h56
  obtain ⟨hpd1, hu1, hec1⟩ := cons_piece_step' hpd₀ Q3 (by
    rw [hQ3e, hu₀, Set.disjoint_left]; rintro e (rfl | rfl) ⟨_, hnv⟩ <;> exact hnv (by simp))
  obtain ⟨hpd2, hu2, hec2⟩ := cons_piece_step' hpd1 Q2 (by
    rw [hQ2e, hu1, hQ3e, hu₀, Set.disjoint_left]
    rintro e (rfl | rfl) ((heq | heq) | ⟨_, hnv⟩)
    · exact h35 (sym2_eq_self_iff'.mp heq)
    · exact h36 (sym2_eq_self_iff'.mp heq)
    · exact hnv (by simp)
    · exact h45 (sym2_eq_self_iff'.mp heq)
    · exact h46 (sym2_eq_self_iff'.mp heq)
    · exact hnv (by simp))
  obtain ⟨hpd3, hu3, hec3⟩ := cons_piece_step' hpd2 Q1 (by
    rw [hQ1e, hu2, hu1, hQ2e, hQ3e, hu₀, Set.disjoint_left]
    rintro e (rfl | rfl) ((heq | heq) | ((heq | heq) | ⟨_, hnv⟩))
    · exact h13 (sym2_eq_self_iff'.mp heq)
    · exact h14 (sym2_eq_self_iff'.mp heq)
    · exact h15 (sym2_eq_self_iff'.mp heq)
    · exact h16 (sym2_eq_self_iff'.mp heq)
    · exact hnv (by simp)
    · exact h23 (sym2_eq_self_iff'.mp heq)
    · exact h24 (sym2_eq_self_iff'.mp heq)
    · exact h25 (sym2_eq_self_iff'.mp heq)
    · exact h26 (sym2_eq_self_iff'.mp heq)
    · exact hnv (by simp))
  refine ⟨Q1 :: Q2 :: Q3 :: L₀, ⟨hpd3, ?_⟩, ?_⟩
  · rw [edgeSet_eq_union_six_inc' hN, ← hu₀, hu3, hu2, hu1, hQ1e, hQ2e, hQ3e]
    simp only [Set.insert_union, Set.singleton_union]
  · intro z
    rw [hec3 z, hec2 z, hec1 z]
    change endCount L₀ z + (if z = r₅ ∨ z = r₆ then 1 else 0) +
      (if z = r₃ ∨ z = r₄ then 1 else 0) + (if z = r₁ ∨ z = r₂ then 1 else 0) = _
    by_cases h1 : z = r₁; · subst h1; simp [h12, h13, h14, h15, h16]
    by_cases h2 : z = r₂; · subst h2; simp [Ne.symm h12, h23, h24, h25, h26]
    by_cases h3 : z = r₃; · subst h3; simp [Ne.symm h13, Ne.symm h23, h34, h35, h36]
    by_cases h4 : z = r₄; · subst h4; simp [Ne.symm h14, Ne.symm h24, Ne.symm h34, h45, h46]
    by_cases h5 : z = r₅; · subst h5; simp [Ne.symm h15, Ne.symm h25, Ne.symm h35, Ne.symm h45, h56]
    by_cases h6 : z = r₆; · subst h6; simp [Ne.symm h16, Ne.symm h26, Ne.symm h36, Ne.symm h46, Ne.symm h56]
    simp [h1, h2, h3, h4, h5, h6]

/-- Lift `a = 1`: extend `P₁` by `(u₁, v)`, add `(v, r₁)` + two 2-edge paths `(r₂-v-r₃), (r₄-v-r₅)`. -/
private lemma lift_deg6_a1 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {v u₁ r₁ r₂ r₃ r₄ r₅ : V}
    (hN : G.neighborFinset v = {u₁, r₁, r₂, r₃, r₄, r₅})
    (hnd : ([u₁, r₁, r₂, r₃, r₄, r₅] : List V).Nodup)
    {L₀ : List (PathPiece G)}
    (hpd₀ : PairwiseEdgeDisj L₀) (hu₀ : edgeUnion L₀ = G.edgeSet \ {e | v ∈ e})
    (hv_not : ∀ P ∈ L₀, v ∉ P.walk.support)
    (i₁ : Fin L₀.length) (hu₁ : u₁ = (L₀[i₁.val]).fst ∨ u₁ = (L₀[i₁.val]).snd) :
    ∃ L : List (PathPiece G),
      IsPathListDecomp G L ∧
      ∀ z : V, endCount L z + (if z = u₁ then 1 else 0) =
        endCount L₀ z + (if z = v then 2 else 0) +
          (if z ∈ ({r₁, r₂, r₃, r₄, r₅} : Finset V) then 1 else 0) := by
  have hadj : ∀ x ∈ ({u₁, r₁, r₂, r₃, r₄, r₅} : Finset V), G.Adj v x := fun x hx =>
    (mem_neighborFinset G v x).mp (hN ▸ hx)
  have hne_v : ∀ x ∈ ({u₁, r₁, r₂, r₃, r₄, r₅} : Finset V), x ≠ v := fun x hx => (hadj x hx).ne.symm
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, not_false_eq_true, and_true] at hnd
  obtain ⟨⟨h12, h13, h14, h15, h16⟩, ⟨h23, h24, h25, h26⟩, ⟨h34, h35, h36⟩, ⟨h45, h46⟩, h56⟩ := hnd
  have hnot_v : ∀ x, s(v, x) ∉ edgeUnion L₀ := fun x hm => by rw [hu₀] at hm; exact hm.2 (by simp)
  obtain ⟨L₁, _, _, hpd₁, hu₁e, hec₁⟩ := set_extend1_step' L₀ hpd₀ i₁ hu₁
    (hadj u₁ (by simp)).symm (hv_not _ (List.getElem_mem _)) (hnot_v u₁)
  let Q1 := singleEdgePiece' (hadj r₁ (by simp))
  let Q2 := twoEdgePiece' (hadj r₂ (by simp)).symm (hadj r₃ (by simp)) h34
  let Q3 := twoEdgePiece' (hadj r₄ (by simp)).symm (hadj r₅ (by simp)) h56
  have hQ1e : Q1.walk.toSubgraph.edgeSet = {s(v, r₁)} := singleEdgePiece'_edgeSet _
  have hQ2e : Q2.walk.toSubgraph.edgeSet = {s(v, r₂), s(v, r₃)} := by
    simpa [Q2, Sym2.eq_swap] using twoEdgePiece'_edgeSet (hadj r₂ (by simp)).symm (hadj r₃ (by simp)) h34
  have hQ3e : Q3.walk.toSubgraph.edgeSet = {s(v, r₄), s(v, r₅)} := by
    simpa [Q3, Sym2.eq_swap] using twoEdgePiece'_edgeSet (hadj r₄ (by simp)).symm (hadj r₅ (by simp)) h56
  obtain ⟨hpd2, hu2, hec2⟩ := cons_piece_step' hpd₁ Q3 (by
    rw [hQ3e, hu₁e, Set.disjoint_left]
    rintro e (rfl | rfl) (heq | hm)
    · exact h15 (sym2_eq_self_iff'.mp heq).symm
    · exact hnot_v r₄ hm
    · exact h16 (sym2_eq_self_iff'.mp heq).symm
    · exact hnot_v r₅ hm)
  obtain ⟨hpd3, hu3, hec3⟩ := cons_piece_step' hpd2 Q2 (by
    rw [hQ2e, hu2, hQ3e, hu₁e, Set.disjoint_left]
    rintro e (rfl | rfl) ((heq | heq) | (heq | hm))
    · exact h35 (sym2_eq_self_iff'.mp heq)
    · exact h36 (sym2_eq_self_iff'.mp heq)
    · exact h13 (sym2_eq_self_iff'.mp heq).symm
    · exact hnot_v r₂ hm
    · exact h45 (sym2_eq_self_iff'.mp heq)
    · exact h46 (sym2_eq_self_iff'.mp heq)
    · exact h14 (sym2_eq_self_iff'.mp heq).symm
    · exact hnot_v r₃ hm)
  obtain ⟨hpd4, hu4, hec4⟩ := cons_piece_step' hpd3 Q1 (by
    rw [hQ1e, hu3, hu2, hQ2e, hQ3e, hu₁e, Set.disjoint_left]
    rintro e rfl ((heq | heq) | ((heq | heq) | (heq | hm)))
    · exact h23 (sym2_eq_self_iff'.mp heq)
    · exact h24 (sym2_eq_self_iff'.mp heq)
    · exact h25 (sym2_eq_self_iff'.mp heq)
    · exact h26 (sym2_eq_self_iff'.mp heq)
    · exact h12 (sym2_eq_self_iff'.mp heq).symm
    · exact hnot_v r₁ hm)
  refine ⟨Q1 :: Q2 :: Q3 :: L₁, ⟨hpd4, ?_⟩, ?_⟩
  · rw [edgeSet_eq_union_six_inc' hN, ← hu₀, hu4, hu3, hu2, hQ1e, hQ2e, hQ3e, hu₁e]
    simp only [Set.insert_union, Set.singleton_union]
    ext e; simp only [Set.mem_insert_iff]
    constructor <;> rintro (rfl | rfl | rfl | rfl | rfl | rfl | he) <;>
      first | simp | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr he)))))
  · intro z
    have h1 := hec₁ z
    rw [hec4 z, hec3 z, hec2 z]
    change endCount L₁ z + (if z = r₄ ∨ z = r₅ then 1 else 0) +
      (if z = r₂ ∨ z = r₃ then 1 else 0) + (if z = v ∨ z = r₁ then 1 else 0) +
      (if z = u₁ then 1 else 0) = _
    by_cases hvz : z = v
    · subst hvz
      have hvu1 := (hadj u₁ (by simp)).ne; have hvr1 := (hadj r₁ (by simp)).ne
      have hvr2 := (hadj r₂ (by simp)).ne; have hvr3 := (hadj r₃ (by simp)).ne
      have hvr4 := (hadj r₄ (by simp)).ne; have hvr5 := (hadj r₅ (by simp)).ne
      simp [hvu1, hvr1, hvr2, hvr3, hvr4, hvr5] at h1 ⊢; omega
    by_cases hz1 : z = u₁; · subst hz1; simp [hvz, h12, h13, h14, h15, h16] at h1 ⊢; omega
    by_cases hz2 : z = r₁; · subst hz2; simp [hvz, Ne.symm h12, h23, h24, h25, h26] at h1 ⊢; omega
    by_cases hz3 : z = r₂; · subst hz3; simp [hvz, Ne.symm h13, Ne.symm h23, h34, h35, h36] at h1 ⊢; omega
    by_cases hz4 : z = r₃; · subst hz4; simp [hvz, Ne.symm h14, Ne.symm h24, Ne.symm h34, h45, h46] at h1 ⊢; omega
    by_cases hz5 : z = r₄; · subst hz5; simp [hvz, Ne.symm h15, Ne.symm h25, Ne.symm h35, Ne.symm h45, h56] at h1 ⊢; omega
    by_cases hz6 : z = r₅; · subst hz6; simp [hvz, Ne.symm h16, Ne.symm h26, Ne.symm h36, Ne.symm h46, Ne.symm h56] at h1 ⊢; omega
    simp [hvz, hz1, hz2, hz3, hz4, hz5, hz6] at h1 ⊢; omega

/-- Lift `a = 2`: extend `P₁, P₂` by `(u₁, v), (u₂, v)`, add two 2-edge paths `(r₁-v-r₂), (r₃-v-r₄)`. -/
private lemma lift_deg6_a2 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {v u₁ u₂ r₁ r₂ r₃ r₄ : V}
    (hN : G.neighborFinset v = {u₁, u₂, r₁, r₂, r₃, r₄})
    (hnd : ([u₁, u₂, r₁, r₂, r₃, r₄] : List V).Nodup)
    {L₀ : List (PathPiece G)}
    (hpd₀ : PairwiseEdgeDisj L₀) (hu₀ : edgeUnion L₀ = G.edgeSet \ {e | v ∈ e})
    (hv_not : ∀ P ∈ L₀, v ∉ P.walk.support)
    (i₁ i₂ : Fin L₀.length) (hi12 : i₁ ≠ i₂)
    (hu₁ : u₁ = (L₀[i₁.val]).fst ∨ u₁ = (L₀[i₁.val]).snd)
    (hu₂ : u₂ = (L₀[i₂.val]).fst ∨ u₂ = (L₀[i₂.val]).snd) :
    ∃ L : List (PathPiece G),
      IsPathListDecomp G L ∧
      ∀ z : V, endCount L z + (if z ∈ ({u₁, u₂} : Finset V) then 1 else 0) =
        endCount L₀ z + (if z = v then 2 else 0) +
          (if z ∈ ({r₁, r₂, r₃, r₄} : Finset V) then 1 else 0) := by
  have hadj : ∀ x ∈ ({u₁, u₂, r₁, r₂, r₃, r₄} : Finset V), G.Adj v x := fun x hx =>
    (mem_neighborFinset G v x).mp (hN ▸ hx)
  have hne_v : ∀ x ∈ ({u₁, u₂, r₁, r₂, r₃, r₄} : Finset V), x ≠ v := fun x hx => (hadj x hx).ne.symm
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, not_false_eq_true, and_true] at hnd
  obtain ⟨⟨h12, h13, h14, h15, h16⟩, ⟨h23, h24, h25, h26⟩, ⟨h34, h35, h36⟩, ⟨h45, h46⟩, h56⟩ := hnd
  have hnot_v : ∀ x, s(v, x) ∉ edgeUnion L₀ := fun x hm => by rw [hu₀] at hm; exact hm.2 (by simp)
  obtain ⟨L₁, hlen₁, hget₁, hpd₁, hu₁e, hec₁⟩ := set_extend1_step' L₀ hpd₀ i₁ hu₁
    (hadj u₁ (by simp)).symm (hv_not _ (List.getElem_mem _)) (hnot_v u₁)
  let j₂ : Fin L₁.length := ⟨i₂.val, by omega⟩
  have hj₂_eq : L₁[j₂.val] = L₀[i₂.val] := hget₁ i₂.val i₂.isLt (fun h => hi12 (Fin.ext h.symm))
  obtain ⟨L₂, _, _, hpd₂, hu₂e, hec₂⟩ := set_extend1_step' L₁ hpd₁ j₂ (hj₂_eq ▸ hu₂)
    (hadj u₂ (by simp)).symm (hj₂_eq ▸ hv_not _ (List.getElem_mem _)) (by
      rw [hu₁e, Set.mem_insert_iff]; rintro (heq | hm)
      · exact h12 (sym2_eq_self_iff'.mp heq).symm
      · exact hnot_v u₂ hm)
  let Q1 := twoEdgePiece' (hadj r₁ (by simp)).symm (hadj r₂ (by simp)) h34
  let Q2 := twoEdgePiece' (hadj r₃ (by simp)).symm (hadj r₄ (by simp)) h56
  have hQ1e : Q1.walk.toSubgraph.edgeSet = {s(v, r₁), s(v, r₂)} := by
    simpa [Q1, Sym2.eq_swap] using twoEdgePiece'_edgeSet (hadj r₁ (by simp)).symm (hadj r₂ (by simp)) h34
  have hQ2e : Q2.walk.toSubgraph.edgeSet = {s(v, r₃), s(v, r₄)} := by
    simpa [Q2, Sym2.eq_swap] using twoEdgePiece'_edgeSet (hadj r₃ (by simp)).symm (hadj r₄ (by simp)) h56
  obtain ⟨hpd3, hu3, hec3⟩ := cons_piece_step' hpd₂ Q2 (by
    rw [hQ2e, hu₂e, hu₁e, Set.disjoint_left]
    rintro e (rfl | rfl) (heq | heq | hm)
    · exact h25 (sym2_eq_self_iff'.mp heq).symm
    · exact h15 (sym2_eq_self_iff'.mp heq).symm
    · exact hnot_v r₃ hm
    · exact h26 (sym2_eq_self_iff'.mp heq).symm
    · exact h16 (sym2_eq_self_iff'.mp heq).symm
    · exact hnot_v r₄ hm)
  obtain ⟨hpd4, hu4, hec4⟩ := cons_piece_step' hpd3 Q1 (by
    rw [hQ1e, hu3, hQ2e, hu₂e, hu₁e, Set.disjoint_left]
    rintro e (rfl | rfl) ((heq | heq) | (heq | heq | hm))
    · exact h35 (sym2_eq_self_iff'.mp heq)
    · exact h36 (sym2_eq_self_iff'.mp heq)
    · exact h23 (sym2_eq_self_iff'.mp heq).symm
    · exact h13 (sym2_eq_self_iff'.mp heq).symm
    · exact hnot_v r₁ hm
    · exact h45 (sym2_eq_self_iff'.mp heq)
    · exact h46 (sym2_eq_self_iff'.mp heq)
    · exact h24 (sym2_eq_self_iff'.mp heq).symm
    · exact h14 (sym2_eq_self_iff'.mp heq).symm
    · exact hnot_v r₂ hm)
  refine ⟨Q1 :: Q2 :: L₂, ⟨hpd4, ?_⟩, ?_⟩
  · rw [edgeSet_eq_union_six_inc' hN, ← hu₀, hu4, hu3, hQ1e, hQ2e, hu₂e, hu₁e]
    simp only [Set.insert_union, Set.singleton_union]
    ext e; simp only [Set.mem_insert_iff]
    constructor <;> rintro (rfl | rfl | rfl | rfl | rfl | rfl | he) <;>
      first | simp | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr he)))))
  · intro z
    have h1 := hec₁ z; have h2 := hec₂ z
    rw [hec4 z, hec3 z]
    change endCount L₂ z + (if z = r₃ ∨ z = r₄ then 1 else 0) + (if z = r₁ ∨ z = r₂ then 1 else 0) +
      (if z ∈ ({u₁, u₂} : Finset V) then 1 else 0) = _
    by_cases hvz : z = v
    · subst hvz
      have hvu1 := (hadj u₁ (by simp)).ne; have hvu2 := (hadj u₂ (by simp)).ne
      have hvr1 := (hadj r₁ (by simp)).ne; have hvr2 := (hadj r₂ (by simp)).ne
      have hvr3 := (hadj r₃ (by simp)).ne; have hvr4 := (hadj r₄ (by simp)).ne
      simp [hvu1, hvu2, hvr1, hvr2, hvr3, hvr4] at h1 h2 ⊢; omega
    by_cases hz1 : z = u₁; · subst hz1; simp [hvz, h12, h13, h14, h15, h16] at h1 h2 ⊢; omega
    by_cases hz2 : z = u₂; · subst hz2; simp [hvz, Ne.symm h12, h23, h24, h25, h26] at h1 h2 ⊢; omega
    by_cases hz3 : z = r₁; · subst hz3; simp [hvz, Ne.symm h13, Ne.symm h23, h34, h35, h36] at h1 h2 ⊢; omega
    by_cases hz4 : z = r₂; · subst hz4; simp [hvz, Ne.symm h14, Ne.symm h24, Ne.symm h34, h45, h46] at h1 h2 ⊢; omega
    by_cases hz5 : z = r₃; · subst hz5; simp [hvz, Ne.symm h15, Ne.symm h25, Ne.symm h35, Ne.symm h45, h56] at h1 h2 ⊢; omega
    by_cases hz6 : z = r₄; · subst hz6; simp [hvz, Ne.symm h16, Ne.symm h26, Ne.symm h36, Ne.symm h46, Ne.symm h56] at h1 h2 ⊢; omega
    simp [hvz, hz1, hz2, hz3, hz4, hz5, hz6] at h1 h2 ⊢; omega

/-- Lift `a = 3`: extend `P₁` by `(u₁, v, r₁)` (given `r₁ ∉ V(P₁)`), extend `P₂, P₃` by `(u₂, v), (u₃, v)`,
and add one 2-edge path `(r₂-v-r₃)`. -/
private lemma lift_deg6_a3 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {v u₁ u₂ u₃ r₁ r₂ r₃ : V}
    (hN : G.neighborFinset v = {u₁, u₂, u₃, r₁, r₂, r₃})
    (hnd : ([u₁, u₂, u₃, r₁, r₂, r₃] : List V).Nodup)
    {L₀ : List (PathPiece G)}
    (hpd₀ : PairwiseEdgeDisj L₀) (hu₀ : edgeUnion L₀ = G.edgeSet \ {e | v ∈ e})
    (hv_not : ∀ P ∈ L₀, v ∉ P.walk.support)
    (i₁ i₂ i₃ : Fin L₀.length) (hi12 : i₁ ≠ i₂) (hi13 : i₁ ≠ i₃) (hi23 : i₂ ≠ i₃)
    (hu₁ : u₁ = (L₀[i₁.val]).fst ∨ u₁ = (L₀[i₁.val]).snd)
    (hu₂ : u₂ = (L₀[i₂.val]).fst ∨ u₂ = (L₀[i₂.val]).snd)
    (hu₃ : u₃ = (L₀[i₃.val]).fst ∨ u₃ = (L₀[i₃.val]).snd)
    (hr₁_not : r₁ ∉ (L₀[i₁.val]).walk.support) :
    ∃ L : List (PathPiece G),
      IsPathListDecomp G L ∧
      ∀ z : V, endCount L z + (if z ∈ ({u₁, u₂, u₃} : Finset V) then 1 else 0) =
        endCount L₀ z + (if z = v then 2 else 0) +
          (if z ∈ ({r₁, r₂, r₃} : Finset V) then 1 else 0) := by
  have hadj : ∀ x ∈ ({u₁, u₂, u₃, r₁, r₂, r₃} : Finset V), G.Adj v x := fun x hx =>
    (mem_neighborFinset G v x).mp (hN ▸ hx)
  have hne_v : ∀ x ∈ ({u₁, u₂, u₃, r₁, r₂, r₃} : Finset V), x ≠ v := fun x hx => (hadj x hx).ne.symm
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, not_false_eq_true, and_true] at hnd
  obtain ⟨⟨h12, h13, h14, h15, h16⟩, ⟨h23, h24, h25, h26⟩, ⟨h34, h35, h36⟩, ⟨h45, h46⟩, h56⟩ := hnd
  have hnot_v : ∀ x, s(v, x) ∉ edgeUnion L₀ := fun x hm => by rw [hu₀] at hm; exact hm.2 (by simp)
  obtain ⟨L₁, hlen₁, hget₁, hpd₁, hu₁e, hec₁⟩ := set_extend2_step' L₀ hpd₀ i₁ hu₁
    (hadj u₁ (by simp)).symm (hadj r₁ (by simp))
    (hv_not _ (List.getElem_mem _)) hr₁_not (hnot_v u₁) (hnot_v r₁)
  let j₂ : Fin L₁.length := ⟨i₂.val, by omega⟩
  have hj₂_eq : L₁[j₂.val] = L₀[i₂.val] := hget₁ i₂.val i₂.isLt (fun h => hi12 (Fin.ext h.symm))
  obtain ⟨L₂, hlen₂, hget₂, hpd₂, hu₂e, hec₂⟩ := set_extend1_step' L₁ hpd₁ j₂ (hj₂_eq ▸ hu₂)
    (hadj u₂ (by simp)).symm (hj₂_eq ▸ hv_not _ (List.getElem_mem _)) (by
      rw [hu₁e, Set.mem_insert_iff, Set.mem_insert_iff]; rintro (heq | heq | hm)
      · exact h24 (sym2_eq_self_iff'.mp heq)
      · exact h12 (sym2_eq_self_iff'.mp heq).symm
      · exact hnot_v u₂ hm)
  let j₃ : Fin L₂.length := ⟨i₃.val, by omega⟩
  have hj₃_eq : L₂[j₃.val] = L₀[i₃.val] :=
    (hget₂ i₃.val (by omega) (fun h => hi23 (Fin.ext h.symm))).trans
      (hget₁ i₃.val i₃.isLt (fun h => hi13 (Fin.ext h.symm)))
  obtain ⟨L₃, _, _, hpd₃, hu₃e, hec₃⟩ := set_extend1_step' L₂ hpd₂ j₃ (hj₃_eq ▸ hu₃)
    (hadj u₃ (by simp)).symm (hj₃_eq ▸ hv_not _ (List.getElem_mem _)) (by
      rw [hu₂e, hu₁e, Set.mem_insert_iff, Set.mem_insert_iff, Set.mem_insert_iff]
      rintro (heq | heq | heq | hm)
      · exact h23 (sym2_eq_self_iff'.mp heq).symm
      · exact h34 (sym2_eq_self_iff'.mp heq)
      · exact h13 (sym2_eq_self_iff'.mp heq).symm
      · exact hnot_v u₃ hm)
  let Q1 := twoEdgePiece' (hadj r₂ (by simp)).symm (hadj r₃ (by simp)) h56
  have hQ1e : Q1.walk.toSubgraph.edgeSet = {s(v, r₂), s(v, r₃)} := by
    simpa [Q1, Sym2.eq_swap] using twoEdgePiece'_edgeSet (hadj r₂ (by simp)).symm (hadj r₃ (by simp)) h56
  obtain ⟨hpd4, hu4, hec4⟩ := cons_piece_step' hpd₃ Q1 (by
    rw [hQ1e, hu₃e, hu₂e, hu₁e, Set.disjoint_left]
    rintro e (rfl | rfl) (heq | heq | heq | heq | hm)
    · exact h35 (sym2_eq_self_iff'.mp heq).symm
    · exact h25 (sym2_eq_self_iff'.mp heq).symm
    · exact h45 (sym2_eq_self_iff'.mp heq).symm
    · exact h15 (sym2_eq_self_iff'.mp heq).symm
    · exact hnot_v r₂ hm
    · exact h36 (sym2_eq_self_iff'.mp heq).symm
    · exact h26 (sym2_eq_self_iff'.mp heq).symm
    · exact h46 (sym2_eq_self_iff'.mp heq).symm
    · exact h16 (sym2_eq_self_iff'.mp heq).symm
    · exact hnot_v r₃ hm)
  refine ⟨Q1 :: L₃, ⟨hpd4, ?_⟩, ?_⟩
  · rw [edgeSet_eq_union_six_inc' hN, ← hu₀, hu4, hQ1e, hu₃e, hu₂e, hu₁e]
    simp only [Set.insert_union, Set.singleton_union]
    ext e; simp only [Set.mem_insert_iff]
    constructor <;> rintro (rfl | rfl | rfl | rfl | rfl | rfl | he) <;>
      first | simp | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr he)))))
  · intro z
    have h1 := hec₁ z; have h2 := hec₂ z; have h3 := hec₃ z
    rw [hec4 z]
    change endCount L₃ z + (if z = r₂ ∨ z = r₃ then 1 else 0) +
      (if z ∈ ({u₁, u₂, u₃} : Finset V) then 1 else 0) = _
    by_cases hvz : z = v
    · subst hvz
      have hvu1 := (hadj u₁ (by simp)).ne; have hvu2 := (hadj u₂ (by simp)).ne
      have hvu3 := (hadj u₃ (by simp)).ne; have hvr1 := (hadj r₁ (by simp)).ne
      have hvr2 := (hadj r₂ (by simp)).ne; have hvr3 := (hadj r₃ (by simp)).ne
      simp [hvu1, hvu2, hvu3, hvr1, hvr2, hvr3] at h1 h2 h3 ⊢; omega
    by_cases hz1 : z = u₁; · subst hz1; simp [hvz, h12, h13, h14, h15, h16] at h1 h2 h3 ⊢; omega
    by_cases hz2 : z = u₂; · subst hz2; simp [hvz, Ne.symm h12, h23, h24, h25, h26] at h1 h2 h3 ⊢; omega
    by_cases hz3 : z = u₃; · subst hz3; simp [hvz, Ne.symm h13, Ne.symm h23, h34, h35, h36] at h1 h2 h3 ⊢; omega
    by_cases hz4 : z = r₁; · subst hz4; simp [hvz, Ne.symm h14, Ne.symm h24, Ne.symm h34, h45, h46] at h1 h2 h3 ⊢; omega
    by_cases hz5 : z = r₂; · subst hz5; simp [hvz, Ne.symm h15, Ne.symm h25, Ne.symm h35, Ne.symm h45, h56] at h1 h2 h3 ⊢; omega
    by_cases hz6 : z = r₃; · subst hz6; simp [hvz, Ne.symm h16, Ne.symm h26, Ne.symm h36, Ne.symm h46, Ne.symm h56] at h1 h2 h3 ⊢; omega
    simp [hvz, hz1, hz2, hz3, hz4, hz5, hz6] at h1 h2 h3 ⊢; omega

/-- Lift `a = 4` (**Hall 2×2 Continuation Lift**, ZERO new paths!):
Extend `P₁` by `(u₁, v, r₁)` (`r₁ ∉ V(P₁)`), `P₂` by `(u₂, v, r₂)` (`r₂ ∉ V(P₂)`),
`P₃` by `(u₃, v)`, and `P₄` by `(u₄, v)`! -/
private lemma lift_deg6_a4 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {v u₁ u₂ u₃ u₄ r₁ r₂ : V}
    (hN : G.neighborFinset v = {u₁, u₂, u₃, u₄, r₁, r₂})
    (hnd : ([u₁, u₂, u₃, u₄, r₁, r₂] : List V).Nodup)
    {L₀ : List (PathPiece G)}
    (hpd₀ : PairwiseEdgeDisj L₀) (hu₀ : edgeUnion L₀ = G.edgeSet \ {e | v ∈ e})
    (hv_not : ∀ P ∈ L₀, v ∉ P.walk.support)
    (i₁ i₂ i₃ i₄ : Fin L₀.length)
    (hi12 : i₁ ≠ i₂) (hi13 : i₁ ≠ i₃) (hi14 : i₁ ≠ i₄)
    (hi23 : i₂ ≠ i₃) (hi24 : i₂ ≠ i₄) (hi34 : i₃ ≠ i₄)
    (hu₁ : u₁ = (L₀[i₁.val]).fst ∨ u₁ = (L₀[i₁.val]).snd)
    (hu₂ : u₂ = (L₀[i₂.val]).fst ∨ u₂ = (L₀[i₂.val]).snd)
    (hu₃ : u₃ = (L₀[i₃.val]).fst ∨ u₃ = (L₀[i₃.val]).snd)
    (hu₄ : u₄ = (L₀[i₄.val]).fst ∨ u₄ = (L₀[i₄.val]).snd)
    (hr₁_not : r₁ ∉ (L₀[i₁.val]).walk.support)
    (hr₂_not : r₂ ∉ (L₀[i₂.val]).walk.support) :
    ∃ L : List (PathPiece G),
      IsPathListDecomp G L ∧
      ∀ z : V, endCount L z + (if z ∈ ({u₁, u₂, u₃, u₄} : Finset V) then 1 else 0) =
        endCount L₀ z + (if z = v then 2 else 0) +
          (if z ∈ ({r₁, r₂} : Finset V) then 1 else 0) := by
  have hadj : ∀ x ∈ ({u₁, u₂, u₃, u₄, r₁, r₂} : Finset V), G.Adj v x := fun x hx =>
    (mem_neighborFinset G v x).mp (hN ▸ hx)
  have hne_v : ∀ x ∈ ({u₁, u₂, u₃, u₄, r₁, r₂} : Finset V), x ≠ v := fun x hx => (hadj x hx).ne.symm
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, not_false_eq_true, and_true] at hnd
  obtain ⟨⟨h12, h13, h14, h15, h16⟩, ⟨h23, h24, h25, h26⟩, ⟨h34, h35, h36⟩, ⟨h45, h46⟩, h56⟩ := hnd
  have hnot_v : ∀ x, s(v, x) ∉ edgeUnion L₀ := fun x hm => by rw [hu₀] at hm; exact hm.2 (by simp)
  obtain ⟨L₁, hlen₁, hget₁, hpd₁, hu₁e, hec₁⟩ := set_extend2_step' L₀ hpd₀ i₁ hu₁
    (hadj u₁ (by simp)).symm (hadj r₁ (by simp))
    (hv_not _ (List.getElem_mem _)) hr₁_not (hnot_v u₁) (hnot_v r₁)
  let j₂ : Fin L₁.length := ⟨i₂.val, by omega⟩
  have hj₂_eq : L₁[j₂.val] = L₀[i₂.val] := hget₁ i₂.val i₂.isLt (fun h => hi12 (Fin.ext h.symm))
  obtain ⟨L₂, hlen₂, hget₂, hpd₂, hu₂e, hec₂⟩ := set_extend2_step' L₁ hpd₁ j₂ (hj₂_eq ▸ hu₂)
    (hadj u₂ (by simp)).symm (hadj r₂ (by simp))
    (hj₂_eq ▸ hv_not _ (List.getElem_mem _)) (hj₂_eq ▸ hr₂_not)
    (by rw [hu₁e, Set.mem_insert_iff, Set.mem_insert_iff]; rintro (heq | heq | hm)
        · exact h25 (sym2_eq_self_iff'.mp heq)
        · exact h12 (sym2_eq_self_iff'.mp heq).symm
        · exact hnot_v u₂ hm)
    (by rw [hu₁e, Set.mem_insert_iff, Set.mem_insert_iff]; rintro (heq | heq | hm)
        · exact h56 (sym2_eq_self_iff'.mp heq).symm
        · exact h16 (sym2_eq_self_iff'.mp heq).symm
        · exact hnot_v r₂ hm)
  let j₃ : Fin L₂.length := ⟨i₃.val, by omega⟩
  have hj₃_eq : L₂[j₃.val] = L₀[i₃.val] :=
    (hget₂ i₃.val (by omega) (fun h => hi23 (Fin.ext h.symm))).trans
      (hget₁ i₃.val i₃.isLt (fun h => hi13 (Fin.ext h.symm)))
  obtain ⟨L₃, hlen₃, hget₃, hpd₃, hu₃e, hec₃⟩ := set_extend1_step' L₂ hpd₂ j₃ (hj₃_eq ▸ hu₃)
    (hadj u₃ (by simp)).symm (hj₃_eq ▸ hv_not _ (List.getElem_mem _)) (by
      rw [hu₂e, hu₁e, Set.mem_insert_iff, Set.mem_insert_iff, Set.mem_insert_iff, Set.mem_insert_iff]
      rintro (heq | heq | heq | heq | hm)
      · exact h36 (sym2_eq_self_iff'.mp heq)
      · exact h23 (sym2_eq_self_iff'.mp heq).symm
      · exact h35 (sym2_eq_self_iff'.mp heq)
      · exact h13 (sym2_eq_self_iff'.mp heq).symm
      · exact hnot_v u₃ hm)
  let j₄ : Fin L₃.length := ⟨i₄.val, by omega⟩
  have hj₄_eq : L₃[j₄.val] = L₀[i₄.val] :=
    (hget₃ i₄.val (by omega) (fun h => hi34 (Fin.ext h.symm))).trans
      ((hget₂ i₄.val (by omega) (fun h => hi24 (Fin.ext h.symm))).trans
        (hget₁ i₄.val i₄.isLt (fun h => hi14 (Fin.ext h.symm))))
  obtain ⟨L₄, _, _, hpd₄, hu₄e, hec₄⟩ := set_extend1_step' L₃ hpd₃ j₄ (hj₄_eq ▸ hu₄)
    (hadj u₄ (by simp)).symm (hj₄_eq ▸ hv_not _ (List.getElem_mem _)) (by
      rw [hu₃e, hu₂e, hu₁e, Set.mem_insert_iff, Set.mem_insert_iff, Set.mem_insert_iff,
        Set.mem_insert_iff, Set.mem_insert_iff]
      rintro (heq | heq | heq | heq | heq | hm)
      · exact h34 (sym2_eq_self_iff'.mp heq).symm
      · exact h46 (sym2_eq_self_iff'.mp heq)
      · exact h24 (sym2_eq_self_iff'.mp heq).symm
      · exact h45 (sym2_eq_self_iff'.mp heq)
      · exact h14 (sym2_eq_self_iff'.mp heq).symm
      · exact hnot_v u₄ hm)
  refine ⟨L₄, ⟨hpd₄, ?_⟩, ?_⟩
  · rw [edgeSet_eq_union_six_inc' hN, ← hu₀, hu₄e, hu₃e, hu₂e, hu₁e]
    simp only [Set.insert_union, Set.singleton_union]
    ext e; simp only [Set.mem_insert_iff]
    constructor <;> rintro (rfl | rfl | rfl | rfl | rfl | rfl | he) <;>
      first | simp | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr he)))))
  · intro z
    have h1 := hec₁ z; have h2 := hec₂ z; have h3 := hec₃ z; have h4 := hec₄ z
    by_cases hvz : z = v
    · subst hvz
      have hvu1 := (hadj u₁ (by simp)).ne; have hvu2 := (hadj u₂ (by simp)).ne
      have hvu3 := (hadj u₃ (by simp)).ne; have hvu4 := (hadj u₄ (by simp)).ne
      have hvr1 := (hadj r₁ (by simp)).ne; have hvr2 := (hadj r₂ (by simp)).ne
      simp [hvu1, hvu2, hvu3, hvu4, hvr1, hvr2] at h1 h2 h3 h4 ⊢; omega
    by_cases hz1 : z = u₁; · subst hz1; simp [hvz, h12, h13, h14, h15, h16] at h1 h2 h3 h4 ⊢; omega
    by_cases hz2 : z = u₂; · subst hz2; simp [hvz, Ne.symm h12, h23, h24, h25, h26] at h1 h2 h3 h4 ⊢; omega
    by_cases hz3 : z = u₃; · subst hz3; simp [hvz, Ne.symm h13, Ne.symm h23, h34, h35, h36] at h1 h2 h3 h4 ⊢; omega
    by_cases hz4 : z = u₄; · subst hz4; simp [hvz, Ne.symm h14, Ne.symm h24, Ne.symm h34, h45, h46] at h1 h2 h3 h4 ⊢; omega
    by_cases hz5 : z = r₁; · subst hz5; simp [hvz, Ne.symm h15, Ne.symm h25, Ne.symm h35, Ne.symm h45, h56] at h1 h2 h3 h4 ⊢; omega
    by_cases hz6 : z = r₂; · subst hz6; simp [hvz, Ne.symm h16, Ne.symm h26, Ne.symm h36, Ne.symm h46, Ne.symm h56] at h1 h2 h3 h4 ⊢; omega
    simp [hvz, hz1, hz2, hz3, hz4, hz5, hz6] at h1 h2 h3 h4 ⊢; omega

/- ### Part 2D: Book Proof #9 / #9B — Universal Mixed-Neighbor Degree-6 Hall Lift -/

/-- The finset of even-degree vertices of `G`. -/
abbrev evenVerts {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] : Finset V :=
  Finset.univ.filter (fun w => Even (G.degree w))

private lemma card_toList_decomp_1 {α : Type*} [DecidableEq α] {S : Finset α} (h : S.card = 1) :
    ∃ a : α, S.toList = [a] ∧ S = {a} := by
  have hl : S.toList.length = 1 := S.length_toList.trans h
  obtain ⟨a, ha⟩ := List.length_eq_one_iff.mp hl
  refine ⟨a, ha, ?_⟩
  ext x; rw [← Finset.mem_toList, ha]; simp

private lemma card_toList_decomp_2 {α : Type*} [DecidableEq α] {S : Finset α} (h : S.card = 2) :
    ∃ a b : α, S.toList = [a, b] ∧ S = {a, b} := by
  have hl : S.toList.length = 2 := S.length_toList.trans h
  obtain ⟨a, b, hab⟩ := List.length_eq_two.mp hl
  refine ⟨a, b, hab, ?_⟩
  ext x; rw [← Finset.mem_toList, hab]; simp

private lemma card_toList_decomp_3 {α : Type*} [DecidableEq α] {S : Finset α} (h : S.card = 3) :
    ∃ a b c : α, S.toList = [a, b, c] ∧ S = {a, b, c} := by
  have hl : S.toList.length = 3 := S.length_toList.trans h
  obtain ⟨a, b, c, habc⟩ := List.length_eq_three.mp hl
  refine ⟨a, b, c, habc, ?_⟩
  ext x; rw [← Finset.mem_toList, habc]; simp

private lemma card_toList_decomp_4 {α : Type*} [DecidableEq α] {S : Finset α} (h : S.card = 4) :
    ∃ a b c d : α, S.toList = [a, b, c, d] ∧ S = {a, b, c, d} := by
  have hl : S.toList.length = 4 := S.length_toList.trans h
  obtain ⟨a, b, c, d, habcd⟩ := List.length_eq_four.mp hl
  refine ⟨a, b, c, d, habcd, ?_⟩
  ext x; rw [← Finset.mem_toList, habcd]; simp

private lemma card_toList_decomp_5 {α : Type*} [DecidableEq α] {S : Finset α} (h : S.card = 5) :
    ∃ a b c d e : α, S.toList = [a, b, c, d, e] ∧ S = {a, b, c, d, e} := by
  have hl : S.toList.length = 5 := S.length_toList.trans h
  match hL : S.toList with
  | [a, b, c, d, e] =>
    refine ⟨a, b, c, d, e, rfl, ?_⟩
    ext x; rw [← Finset.mem_toList, hL]; simp
  | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | _ :: _ :: _ :: _ :: _ :: _ :: _ =>
    rw [hL] at hl; simp at hl

private lemma card_toList_decomp_6 {α : Type*} [DecidableEq α] {S : Finset α} (h : S.card = 6) :
    ∃ a b c d e f : α, S.toList = [a, b, c, d, e, f] ∧ S = {a, b, c, d, e, f} := by
  have hl : S.toList.length = 6 := S.length_toList.trans h
  match hL : S.toList with
  | [a, b, c, d, e, f] =>
    refine ⟨a, b, c, d, e, f, rfl, ?_⟩
    ext x; rw [← Finset.mem_toList, hL]; simp
  | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | [_, _, _, _, _] | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ =>
    rw [hL] at hl; simp at hl

/-- Standalone dispatcher for `ext_v.card = 3` in `hall_lift_deg6_allnbrs_le5`. -/
private lemma hall_dispatch_a3 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {v : V}
    {L₀ : List (PathPiece G)} (hpd₀ : PairwiseEdgeDisj L₀)
    (hu₀ : edgeUnion L₀ = G.edgeSet \ {e | v ∈ e})
    (hv₀ : ∀ P ∈ L₀, v ∉ P.walk.support) (hv_ec0 : endCount L₀ v = 0)
    {ext_v rest : Finset V} (hdisj_er : Disjoint ext_v rest)
    (hunion_er : ext_v ∪ rest = G.neighborFinset v)
    (ha : ext_v.card = 3) (hrc : rest.card = 3)
    (pid : ∀ w, w ∈ ext_v → Fin L₀.length)
    (hpid_end : ∀ w (hw : w ∈ ext_v), w = (L₀[(pid w hw).val]).fst ∨ w = (L₀[(pid w hw).val]).snd)
    (hpid_inj : ∀ a ha b hb, pid a ha = pid b hb → a = b)
    (hrest_le2 : ∀ x ∈ rest, (Finset.univ.filter (fun i : Fin L₀.length => x ∈ (L₀[i.val]).walk.support)).card ≤ 2) :
    ∃ L : List (PathPiece G), IsPathListDecomp G L ∧
      (endCount L v = 0 ∨ endCount L v = 2) ∧
      (∀ z ∈ ext_v, endCount L z + 1 = endCount L₀ z) ∧
      (∀ z ∈ rest, endCount L z = endCount L₀ z + 1) ∧
      (∀ z : V, z ∉ insert v (G.neighborFinset v) → endCount L z = endCount L₀ z) := by
  set N := G.neighborFinset v
  have hv_notN : v ∉ N := G.notMem_neighborFinset_self v
  have hext_sub : ext_v ⊆ N := fun z hz => hunion_er ▸ Finset.mem_union_left rest hz
  have hne_of_disj : ∀ z, z ∈ ext_v → z ∉ rest := fun z hz => Finset.disjoint_left.mp hdisj_er hz
  obtain ⟨a₁, a₂, a₃, huL, huS⟩ := card_toList_decomp_3 ha
  obtain ⟨r₁, r₂, r₃, hrL, hrS⟩ := card_toList_decomp_3 hrc
  have ha1_in : a₁ ∈ ext_v := by rw [huS]; simp
  have ha2_in : a₂ ∈ ext_v := by rw [huS]; simp
  have ha3_in : a₃ ∈ ext_v := by rw [huS]; simp
  have hnd_u : ([a₁, a₂, a₃] : List V).Nodup := by rw [← huL]; exact ext_v.nodup_toList
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, not_false_eq_true, and_true] at hnd_u
  obtain ⟨⟨ha12, ha13⟩, ha23⟩ := hnd_u
  have hi12 : pid a₁ ha1_in ≠ pid a₂ ha2_in := fun h => ha12 (hpid_inj a₁ ha1_in a₂ ha2_in h)
  have hi13 : pid a₁ ha1_in ≠ pid a₃ ha3_in := fun h => ha13 (hpid_inj a₁ ha1_in a₃ ha3_in h)
  have hi23 : pid a₂ ha2_in ≠ pid a₃ ha3_in := fun h => ha23 (hpid_inj a₂ ha2_in a₃ ha3_in h)
  have hr1_in : r₁ ∈ rest := by rw [hrS]; simp
  have hav := exists_avoid_of_three L₀ (hrest_le2 r₁ hr1_in) hi12 hi13 hi23
  have hdone3 : ∀ (u₁ u₂ u₃ : V) (h1 : u₁ ∈ ext_v) (h2 : u₂ ∈ ext_v) (h3 : u₃ ∈ ext_v),
      ext_v = {u₁, u₂, u₃} → ([u₁, u₂, u₃] : List V).Nodup →
      r₁ ∉ (L₀[(pid u₁ h1).val]).walk.support →
      ∃ L : List (PathPiece G), IsPathListDecomp G L ∧
        (endCount L v = 0 ∨ endCount L v = 2) ∧
        (∀ z ∈ ext_v, endCount L z + 1 = endCount L₀ z) ∧
        (∀ z ∈ rest, endCount L z = endCount L₀ z + 1) ∧
        (∀ z : V, z ∉ insert v N → endCount L z = endCount L₀ z) := by
    intro u₁ u₂ u₃ h1 h2 h3 hEqS hnd3 hr1not
    have hN6 : N = {u₁, u₂, u₃, r₁, r₂, r₃} := by
      rw [← hunion_er, hEqS, hrS]; ext x; simp [or_comm, or_left_comm]
    have hnd6 : ([u₁, u₂, u₃, r₁, r₂, r₃] : List V).Nodup := by
      change ([u₁, u₂, u₃] ++ [r₁, r₂, r₃]).Nodup
      rw [List.nodup_append]
      refine ⟨hnd3, by rw [← hrL]; exact rest.nodup_toList, fun x hx y hy hxy => ?_⟩
      subst hxy
      have hxE : x ∈ ext_v := by rw [hEqS]; simpa using hx
      have hxR : x ∈ rest := by rw [← Finset.mem_toList, hrL]; exact hy
      exact Finset.disjoint_left.mp hdisj_er hxE hxR
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, not_false_eq_true, and_true] at hnd3
    obtain ⟨⟨hu12, hu13⟩, hu23⟩ := hnd3
    obtain ⟨L, hdL, hecL⟩ := lift_deg6_a3 hN6 hnd6 hpd₀ hu₀ hv₀
      (pid u₁ h1) (pid u₂ h2) (pid u₃ h3)
      (fun h => hu12 (hpid_inj u₁ h1 u₂ h2 h))
      (fun h => hu13 (hpid_inj u₁ h1 u₃ h3 h))
      (fun h => hu23 (hpid_inj u₂ h2 u₃ h3 h))
      (hpid_end u₁ h1) (hpid_end u₂ h2) (hpid_end u₃ h3) hr1not
    refine ⟨L, hdL, ?_, ?_, ?_, ?_⟩
    · right; have h := hecL v; rw [← hEqS, ← hrS] at h
      have hv_ne : v ∉ ext_v := fun hm => hv_notN (hext_sub hm)
      have hv_nr : v ∉ rest := fun hm => hv_notN (hunion_er ▸ Finset.mem_union_right ext_v hm)
      simp [hv_ec0, hv_ne, hv_nr] at h; omega
    · intro z hz; have h := hecL z; rw [← hEqS, ← hrS] at h
      have hzv : z ≠ v := fun hEq => hv_notN (hEq ▸ hext_sub hz)
      simp [hz, hzv, hne_of_disj z hz] at h; omega
    · intro z hz; have h := hecL z; rw [← hEqS, ← hrS] at h
      have hzv : z ≠ v := fun hEq => hv_notN (hEq ▸ (hunion_er ▸ Finset.mem_union_right ext_v hz))
      have hzne : z ∉ ext_v := Finset.disjoint_right.mp hdisj_er hz
      simp [hz, hzv, hzne] at h; omega
    · intro z hz; simp only [Finset.mem_insert, not_or] at hz
      have h := hecL z; rw [← hEqS, ← hrS] at h
      have hzne : z ∉ ext_v := fun hm => hz.2 (hext_sub hm)
      have hzr : z ∉ rest := fun hm => hz.2 (hunion_er ▸ Finset.mem_union_right ext_v hm)
      simp [hz.1, hzne, hzr] at h; omega
  rcases hav with hav1 | hav2 | hav3
  · exact hdone3 a₁ a₂ a₃ ha1_in ha2_in ha3_in huS (by rw [← huL]; exact ext_v.nodup_toList) hav1
  · exact hdone3 a₂ a₁ a₃ ha2_in ha1_in ha3_in
      (by rw [huS]; ext x; simp [or_left_comm])
      (by simp [Ne.symm ha12, ha23, ha13]) hav2
  · exact hdone3 a₃ a₁ a₂ ha3_in ha1_in ha2_in
      (by rw [huS]; ext x; simp [or_comm, or_left_comm])
      (by simp [Ne.symm ha13, Ne.symm ha23, ha12]) hav3

/-- Standalone dispatcher for `ext_v.card = 4` in `hall_lift_deg6_allnbrs_le5`. -/
private lemma hall_dispatch_a4 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {v : V}
    {L₀ : List (PathPiece G)} (hpd₀ : PairwiseEdgeDisj L₀)
    (hu₀ : edgeUnion L₀ = G.edgeSet \ {e | v ∈ e})
    (hv₀ : ∀ P ∈ L₀, v ∉ P.walk.support) (hv_ec0 : endCount L₀ v = 0)
    {ext_v rest : Finset V} (hdisj_er : Disjoint ext_v rest)
    (hunion_er : ext_v ∪ rest = G.neighborFinset v)
    (ha : ext_v.card = 4) (hrc : rest.card = 2)
    (pid : ∀ w, w ∈ ext_v → Fin L₀.length)
    (hpid_end : ∀ w (hw : w ∈ ext_v), w = (L₀[(pid w hw).val]).fst ∨ w = (L₀[(pid w hw).val]).snd)
    (hpid_inj : ∀ a ha b hb, pid a ha = pid b hb → a = b)
    (hrest_le2 : ∀ x ∈ rest, (Finset.univ.filter (fun i : Fin L₀.length => x ∈ (L₀[i.val]).walk.support)).card ≤ 2) :
    ∃ L : List (PathPiece G), IsPathListDecomp G L ∧
      (endCount L v = 0 ∨ endCount L v = 2) ∧
      (∀ z ∈ ext_v, endCount L z + 1 = endCount L₀ z) ∧
      (∀ z ∈ rest, endCount L z = endCount L₀ z + 1) ∧
      (∀ z : V, z ∉ insert v (G.neighborFinset v) → endCount L z = endCount L₀ z) := by
  set N := G.neighborFinset v
  have hv_notN : v ∉ N := G.notMem_neighborFinset_self v
  have hext_sub : ext_v ⊆ N := fun z hz => hunion_er ▸ Finset.mem_union_left rest hz
  have hne_of_disj : ∀ z, z ∈ ext_v → z ∉ rest := fun z hz => Finset.disjoint_left.mp hdisj_er hz
  obtain ⟨a₁, a₂, a₃, a₄, huL, huS⟩ := card_toList_decomp_4 ha
  obtain ⟨r₁, r₂, hrL, hrS⟩ := card_toList_decomp_2 hrc
  have hnd_u : ([a₁, a₂, a₃, a₄] : List V).Nodup := by rw [← huL]; exact ext_v.nodup_toList
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, not_false_eq_true, and_true] at hnd_u
  obtain ⟨⟨ha12, ha13, ha14⟩, ⟨ha23, ha24⟩, ha34⟩ := hnd_u
  let us : Fin 4 → V := fun j => match j with | 0 => a₁ | 1 => a₂ | 2 => a₃ | 3 => a₄
  have ha_in : ∀ j : Fin 4, us j ∈ ext_v := by
    intro j; rw [huS]; fin_cases j <;> simp [us]
  have hus_inj : Function.Injective us := by
    intro ⟨x, hx⟩ ⟨y, hy⟩ hxy
    have hxy' : us ⟨x, hx⟩ = us ⟨y, hy⟩ := hxy
    match x, y with
    | 0, 0 | 1, 1 | 2, 2 | 3, 3 => rfl
    | 0, 1 => exact absurd hxy' ha12
    | 0, 2 => exact absurd hxy' ha13
    | 0, 3 => exact absurd hxy' ha14
    | 1, 0 => exact absurd hxy'.symm ha12
    | 1, 2 => exact absurd hxy' ha23
    | 1, 3 => exact absurd hxy' ha24
    | 2, 0 => exact absurd hxy'.symm ha13
    | 2, 1 => exact absurd hxy'.symm ha23
    | 2, 3 => exact absurd hxy' ha34
    | 3, 0 => exact absurd hxy'.symm ha14
    | 3, 1 => exact absurd hxy'.symm ha24
    | 3, 2 => exact absurd hxy'.symm ha34
  let f : Fin 4 → Fin L₀.length := fun j => pid (us j) (ha_in j)
  have hf_inj : Function.Injective f := fun x y hxy =>
    hus_inj (hpid_inj (us x) (ha_in x) (us y) (ha_in y) hxy)
  have hr1_in : r₁ ∈ rest := by rw [hrS]; simp
  have hr2_in : r₂ ∈ rest := by rw [hrS]; simp
  obtain ⟨p, q, hpq, hr1_not, hr2_not⟩ :=
    exists_hall2x2_of_four L₀ (hrest_le2 r₁ hr1_in) (hrest_le2 r₂ hr2_in) f hf_inj
  let remF : Finset (Fin 4) := (Finset.univ.erase p).erase q
  have hremF_card : remF.card = 2 := by
    have hq_in : q ∈ (Finset.univ : Finset (Fin 4)).erase p :=
      Finset.mem_erase.mpr ⟨hpq.symm, Finset.mem_univ q⟩
    have h1 := Finset.card_erase_add_one hq_in
    have h2 := Finset.card_erase_add_one (Finset.mem_univ p)
    have h3 : (Finset.univ : Finset (Fin 4)).card = 4 := by simp
    dsimp only [remF]; omega
  obtain ⟨s, t, hstL, hstS⟩ := card_toList_decomp_2 hremF_card
  have hst_ne : s ≠ t := by
    have h := remF.nodup_toList; rw [hstL] at h; simp at h; exact h
  have hs_rem : s ∈ remF := by rw [hstS]; simp
  have ht_rem : t ∈ remF := by rw [hstS]; simp
  have hsp : s ≠ p := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hs_rem)).1
  have hsq : s ≠ q := (Finset.mem_erase.mp hs_rem).1
  have htp : t ≠ p := (Finset.mem_erase.mp (Finset.mem_of_mem_erase ht_rem)).1
  have htq : t ≠ q := (Finset.mem_erase.mp ht_rem).1
  have hEqS : ext_v = {us p, us q, us s, us t} := by
    ext x
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hx
      rw [huS] at hx
      have hex : ∃ j : Fin 4, us j = x := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
        · exact ⟨2, rfl⟩
        · exact ⟨3, rfl⟩
      obtain ⟨j, rfl⟩ := hex
      by_cases hjp : j = p; · exact Or.inl (by rw [hjp])
      by_cases hjq : j = q; · exact Or.inr (Or.inl (by rw [hjq]))
      have hjr : j ∈ remF := Finset.mem_erase.mpr ⟨hjq, Finset.mem_erase.mpr ⟨hjp, Finset.mem_univ j⟩⟩
      rw [hstS, Finset.mem_insert, Finset.mem_singleton] at hjr
      rcases hjr with rfl | rfl
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr rfl))
    · rintro (rfl | rfl | rfl | rfl) <;> exact ha_in _
  have hN6 : N = {us p, us q, us s, us t, r₁, r₂} := by
    rw [← hunion_er, hEqS, hrS]; ext x; simp [or_left_comm]
  have hnd4 : ([us p, us q, us s, us t] : List V).Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, not_false_eq_true, and_true]
    refine ⟨⟨fun h => hpq (hus_inj h), fun h => hsp (hus_inj h).symm, fun h => htp (hus_inj h).symm⟩,
      ⟨fun h => hsq (hus_inj h).symm, fun h => htq (hus_inj h).symm⟩,
      fun h => hst_ne (hus_inj h)⟩
  have hnd6 : ([us p, us q, us s, us t, r₁, r₂] : List V).Nodup := by
    change ([us p, us q, us s, us t] ++ [r₁, r₂]).Nodup
    rw [List.nodup_append]
    refine ⟨hnd4, by rw [← hrL]; exact rest.nodup_toList, fun x hx y hy hxy => ?_⟩
    subst hxy
    have hxE : x ∈ ext_v := by rw [hEqS]; simpa using hx
    have hxR : x ∈ rest := by rw [← Finset.mem_toList, hrL]; exact hy
    exact Finset.disjoint_left.mp hdisj_er hxE hxR
  obtain ⟨L, hdL, hecL⟩ := lift_deg6_a4 hN6 hnd6 hpd₀ hu₀ hv₀
    (f p) (f q) (f s) (f t)
    (fun h => hpq (hf_inj h)) (fun h => hsp (hf_inj h).symm) (fun h => htp (hf_inj h).symm)
    (fun h => hsq (hf_inj h).symm) (fun h => htq (hf_inj h).symm) (fun h => hst_ne (hf_inj h))
    (hpid_end (us p) (ha_in p)) (hpid_end (us q) (ha_in q))
    (hpid_end (us s) (ha_in s)) (hpid_end (us t) (ha_in t))
    hr1_not hr2_not
  refine ⟨L, hdL, ?_, ?_, ?_, ?_⟩
  · right; have h := hecL v; rw [← hEqS, ← hrS] at h
    have hv_ne : v ∉ ext_v := fun hm => hv_notN (hext_sub hm)
    have hv_nr : v ∉ rest := fun hm => hv_notN (hunion_er ▸ Finset.mem_union_right ext_v hm)
    simp [hv_ec0, hv_ne, hv_nr] at h; omega
  · intro z hz; have h := hecL z; rw [← hEqS, ← hrS] at h
    have hzv : z ≠ v := fun hEq => hv_notN (hEq ▸ hext_sub hz)
    simp [hz, hzv, hne_of_disj z hz] at h; omega
  · intro z hz; have h := hecL z; rw [← hEqS, ← hrS] at h
    have hzv : z ≠ v := fun hEq => hv_notN (hEq ▸ (hunion_er ▸ Finset.mem_union_right ext_v hz))
    have hzne : z ∉ ext_v := Finset.disjoint_right.mp hdisj_er hz
    simp [hz, hzv, hzne] at h; omega
  · intro z hz; simp only [Finset.mem_insert, not_or] at hz
    have h := hecL z; rw [← hEqS, ← hrS] at h
    have hzne : z ∉ ext_v := fun hm => hz.2 (hext_sub hm)
    have hzr : z ∉ rest := fun hm => hz.2 (hunion_er ▸ Finset.mem_union_right ext_v hm)
    simp [hz.1, hzne, hzr] at h; omega

/-- **Universal Mixed-Neighbor Degree-6 Hall Lift (`hall_lift_deg6_allnbrs_le5`):**
Let `v : V` have `G.degree v = 6` with every neighbor of `v` having `G.degree w ≤ 5`.
Given ANY clean decomposition `L_H` of `H = deleteVertexEdges G v`, any `B₀ ⊆ evenVerts G`,
and any `need : ℕ` satisfying `2 * need ≤ R.card + 1` and `O₂.card + need ≤ 4`
(where `R = B₀ ∩ E_nbrs` and `O₂ = {w ∈ O_nbrs | endCount L_H w = 2}`),
`L_H` lifts to a clean decomposition `L` of `G` with:
  `(B₀ ∩ evenSupport G L).card ≤ (B₀' ∩ evenSupport H L_H).card + (if v ∈ B₀ then 1 else 0) + (R.card - need)`.
Works uniformly across ALL `k ∈ {0, 1, 2, 3, 4, 5, 6}` even neighbors! -/
theorem hall_lift_deg6_allnbrs_le5 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {v : V} (hdv : G.degree v = 6)
    (hnbr_le5 : ∀ w : V, G.Adj v w → G.degree w ≤ 5)
    {B₀ : Finset V} (hB0 : B₀ ⊆ evenVerts G)
    {L_H : List (PathPiece (deleteVertexEdges G v))}
    (hclean_H : IsCleanDecomp (deleteVertexEdges G v) L_H)
    {need : ℕ}
    (hneed_R : 2 * need ≤ (B₀ ∩ (G.neighborFinset v).filter (fun w => Even (G.degree w))).card + 1)
    (hsum_le4 : ((G.neighborFinset v).filter (fun w => Odd (G.degree w) ∧ endCount L_H w = 2)).card + need ≤ 4) :
    ∃ L : List (PathPiece G),
      IsCleanDecomp G L ∧
      (B₀ ∩ evenSupport G L).card ≤
        ((B₀ \ insert v (G.neighborFinset v)) ∩ evenSupport (deleteVertexEdges G v) L_H).card +
          (if v ∈ B₀ then 1 else 0) +
          ((B₀ ∩ (G.neighborFinset v).filter (fun w => Even (G.degree w))).card - need) := by
  classical
  let H := deleteVertexEdges G v
  have hle : H ≤ G := deleteVertexEdges_le G v
  let L₀ : List (PathPiece G) := L_H.map (PathPiece.map (homLe hle) (homLe_injective hle))
  have hpd₀ : PairwiseEdgeDisj L₀ := hclean_H.1.1.map _ _
  have hend₀ : ∀ z : V, endCount L₀ z = endCount L_H z :=
    fun z => endCount_map_apply (homLe hle) (homLe_injective hle) L_H z
  have hu₀ : edgeUnion L₀ = G.edgeSet \ {e | v ∈ e} := by
    rw [edgeUnion_map, hclean_H.1.2, deleteVertexEdges, delEdges_edgeSet]
    ext e; simp only [Set.mem_image]
    constructor
    · rintro ⟨e₀, he₀, rfl⟩
      have heq : Sym2.map (homLe hle) e₀ = e₀ := by
        induction e₀ using Sym2.ind with | _ a b => rfl
      rwa [heq]
    · intro he
      exact ⟨e, he, by induction e using Sym2.ind with | _ a b => rfl⟩
  have hv₀ : ∀ P ∈ L₀, v ∉ P.walk.support := by
    intro P hP
    rw [List.mem_map] at hP
    rcases hP with ⟨Q, _, rfl⟩
    have hns := not_mem_support_of_deleteVertexEdges Q
    simpa [PathPiece.map, Walk.support_map, homLe] using hns
  have hL0_len : L₀.length = L_H.length := List.length_map _
  have hL0_get : ∀ (i : Fin L₀.length),
      (L₀[i.val]).fst = (L_H[i.val]'(hL0_len ▸ i.isLt)).fst ∧
      (L₀[i.val]).snd = (L_H[i.val]'(hL0_len ▸ i.isLt)).snd ∧
      (L₀[i.val]).walk.support = (L_H[i.val]'(hL0_len ▸ i.isLt)).walk.support := by
    intro i
    have hg : L₀[i.val] = (L_H[i.val]'(hL0_len ▸ i.isLt)).map (homLe hle) (homLe_injective hle) :=
      List.getElem_map (f := PathPiece.map (homLe hle) (homLe_injective hle))
    rw [hg]
    refine ⟨rfl, rfl, ?_⟩
    change ((L_H[i.val]'(hL0_len ▸ i.isLt)).walk.map (homLe hle)).support = _
    rw [Walk.support_map]; simp [homLe]
  set N := G.neighborFinset v
  have hN_card : N.card = 6 := by rw [G.card_neighborFinset_eq_degree]; exact hdv
  have hv_notN : v ∉ N := G.notMem_neighborFinset_self v
  have hv_ec0 : endCount L₀ v = 0 := by
    rw [endCount, List.countP_eq_zero]
    intro P hP; simp only [decide_eq_true_eq, not_or]
    have hvP := hv₀ P hP
    exact ⟨fun h => hvP (h ▸ Walk.start_mem_support P.walk),
      fun h => hvP (h ▸ Walk.end_mem_support P.walk)⟩
  let E_nbrs := N.filter (fun w => Even (G.degree w))
  let O₂ := N.filter (fun w => Odd (G.degree w) ∧ endCount L_H w = 2)
  let R := B₀ ∩ E_nbrs
  have hE_ec1 : ∀ w ∈ E_nbrs, endCount L₀ w = 1 := by
    intro w hw
    have hwN := (Finset.mem_filter.mp hw).1
    have hwev := (Finset.mem_filter.mp hw).2
    have hadj := (mem_neighborFinset G v w).mp hwN
    have hd := deleteVertexEdges_degree_adj G hadj
    change H.degree w + 1 = G.degree w at hd
    have hodd : Odd (H.degree w) := by rcases hwev with ⟨k, hk⟩; exact ⟨k - 1, by omega⟩
    rw [hend₀ w]; exact hclean_H.2.1 w hodd
  have hO2_ec2 : ∀ w ∈ O₂, endCount L₀ w = 2 := by
    intro w hw; rw [hend₀ w]; exact (Finset.mem_filter.mp hw).2.2
  have hR_ec1 : ∀ w ∈ R, endCount L₀ w = 1 := fun w hw => hE_ec1 w (Finset.mem_inter.mp hw).2
  have hdisj_O2R : Disjoint O₂ R := by
    rw [Finset.disjoint_left]
    intro w hw1 hw2
    have hodd := (Finset.mem_filter.mp hw1).2.1
    have hev := (Finset.mem_filter.mp (Finset.mem_inter.mp hw2).2).2
    exact (Nat.not_even_iff_odd.mpr hodd) hev
  obtain ⟨E, pid, hE_sub, hE_card, hpid_end, hpid_inj⟩ :=
    exists_distinct_paths_O2_and_R L₀ hdisj_O2R hO2_ec2 hR_ec1 hneed_R
  let ext_v := O₂ ∪ E
  let rest := N \ ext_v
  have hdisj_O2E : Disjoint O₂ E := hdisj_O2R.mono_right hE_sub
  have hext_sub : ext_v ⊆ N := by
    refine Finset.union_subset (Finset.filter_subset _ N) ?_
    exact hE_sub.trans (Finset.inter_subset_right.trans (Finset.filter_subset _ N))
  have hext_card : ext_v.card = O₂.card + need := by
    rw [Finset.card_union_of_disjoint hdisj_O2E, hE_card]
  have hrest_card : rest.card = 6 - ext_v.card := by
    rw [Finset.card_sdiff_of_subset hext_sub, hN_card]
  have hdisj_er : Disjoint ext_v rest := Finset.disjoint_sdiff
  have hunion_er : ext_v ∪ rest = N := Finset.union_sdiff_of_subset hext_sub
  -- Every `x ∈ rest` lies in the support of AT MOST 2 paths of `L₀`!
  have hrest_le2 : ∀ x ∈ rest,
      (Finset.univ.filter (fun i : Fin L₀.length => x ∈ (L₀[i.val]).walk.support)).card ≤ 2 := by
    intro x hx
    have hxN : x ∈ N := (Finset.mem_sdiff.mp hx).1
    have hxnot : x ∉ ext_v := (Finset.mem_sdiff.mp hx).2
    have hadj := (mem_neighborFinset G v x).mp hxN
    have hd := deleteVertexEdges_degree_adj G hadj
    change H.degree x + 1 = G.degree x at hd
    have hdeg5 : G.degree x ≤ 5 := hnbr_le5 x hadj
    have hcond : (H.degree x ≤ 3 ∧ endCount L_H x = 1) ∨ (H.degree x ≤ 4 ∧ endCount L_H x = 0) := by
      rcases Nat.even_or_odd (G.degree x) with hev | hodd
      · left
        have hoddH : Odd (H.degree x) := by rcases hev with ⟨k, hk⟩; exact ⟨k - 1, by omega⟩
        have hd3 : H.degree x ≤ 3 := by rcases hoddH with ⟨k, hk⟩; omega
        exact ⟨hd3, hclean_H.2.1 x hoddH⟩
      · right
        have hevH : Even (H.degree x) := by rcases hodd with ⟨k, hk⟩; exact ⟨k, by omega⟩
        have hec02 := hclean_H.2.2 x hevH
        have hne2 : endCount L_H x ≠ 2 := fun h2 =>
          hxnot (Finset.mem_union_left E (Finset.mem_filter.mpr ⟨hxN, hodd, h2⟩))
        exact ⟨by omega, hec02.resolve_right hne2⟩
    have hH2 := card_paths_containing_le_two hclean_H.1.1 hcond
    -- Biject `Fin L₀.length ≃ Fin L_H.length` via `hL0_len`!
    have heq_card : (Finset.univ.filter (fun i : Fin L₀.length => x ∈ (L₀[i.val]).walk.support)).card =
        (Finset.univ.filter (fun i : Fin L_H.length => x ∈ (L_H[i.val]).walk.support)).card := by
      refine Finset.card_bij (fun (i : Fin L₀.length) _ => (⟨i.val, hL0_len ▸ i.isLt⟩ : Fin L_H.length))
        ?_ ?_ ?_
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        rw [← (hL0_get i).2.2]; exact hi
      · intro a _ b _ hab
        exact Fin.ext (by simpa using congrArg Fin.val hab)
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        let i : Fin L₀.length := ⟨j.val, hL0_len.symm ▸ j.isLt⟩
        refine ⟨i, ?_, Fin.ext rfl⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [(hL0_get i).2.2]; exact hj
    omega
  -- Core lift dispatch across `ext_v.card ∈ {0, 1, 2, 3, 4}`!
  have hcore : ∃ L : List (PathPiece G),
      IsPathListDecomp G L ∧
      (endCount L v = 0 ∨ endCount L v = 2) ∧
      (∀ z ∈ ext_v, endCount L z + 1 = endCount L₀ z) ∧
      (∀ z ∈ rest, endCount L z = endCount L₀ z + 1) ∧
      (∀ z : V, z ∉ insert v N → endCount L z = endCount L₀ z) := by
    have ha_le4 : ext_v.card ≤ 4 := by
      have : O₂.card + need ≤ 4 := hsum_le4
      omega
    have hnodup_app : ∀ {l1 l2 : List V}, l1 = ext_v.toList → l2 = rest.toList →
        (l1 ++ l2).Nodup := by
      intro l1 l2 h1 h2
      rw [h1, h2, List.nodup_append]
      refine ⟨ext_v.nodup_toList, rest.nodup_toList, fun a ha b hb hab => ?_⟩
      subst hab
      exact Finset.disjoint_left.mp hdisj_er (Finset.mem_toList.mp ha) (Finset.mem_toList.mp hb)
    have hne_of_disj : ∀ z, z ∈ ext_v → z ∉ rest := fun z hz => Finset.disjoint_left.mp hdisj_er hz
    match ha : ext_v.card with
    | 0 =>
      have hext_e : ext_v = ∅ := Finset.card_eq_zero.mp ha
      have hrc : rest.card = 6 := by omega
      obtain ⟨r₁, r₂, r₃, r₄, r₅, r₆, hrL, hrS⟩ := card_toList_decomp_6 hrc
      have hN6 : N = {r₁, r₂, r₃, r₄, r₅, r₆} := by rw [← hunion_er, hext_e, Finset.empty_union, hrS]
      have hnd : ([r₁, r₂, r₃, r₄, r₅, r₆] : List V).Nodup := by rw [← hrL]; exact rest.nodup_toList
      obtain ⟨L, hdL, hecL⟩ := lift_deg6_a0 hN6 hnd hpd₀ hu₀
      refine ⟨L, hdL, ?_, ?_, ?_, ?_⟩
      · left; rw [hecL v, hv_ec0, ← hN6, if_neg hv_notN]
      · intro z hz; rw [hext_e] at hz; exact absurd hz (Finset.notMem_empty z)
      · intro z hz; rw [hecL z, ← hrS, if_pos hz]
      · intro z hz; simp only [Finset.mem_insert, not_or] at hz
        rw [hecL z, ← hN6, if_neg hz.2]; omega
    | 1 =>
      have hrc : rest.card = 5 := by omega
      obtain ⟨u₁, huL, huS⟩ := card_toList_decomp_1 ha
      obtain ⟨r₁, r₂, r₃, r₄, r₅, hrL, hrS⟩ := card_toList_decomp_5 hrc
      have hN6 : N = {u₁, r₁, r₂, r₃, r₄, r₅} := by
        rw [← hunion_er, huS, hrS]; ext x; simp [or_left_comm]
      have hnd : ([u₁, r₁, r₂, r₃, r₄, r₅] : List V).Nodup := hnodup_app huL.symm hrL.symm
      have hu1_in : u₁ ∈ ext_v := by rw [huS]; simp
      have hu1_ne_v : u₁ ≠ v := fun h => hv_notN (h ▸ hext_sub hu1_in)
      obtain ⟨L, hdL, hecL⟩ := lift_deg6_a1 hN6 hnd hpd₀ hu₀ hv₀ (pid u₁ hu1_in) (hpid_end u₁ hu1_in)
      refine ⟨L, hdL, ?_, ?_, ?_, ?_⟩
      · right; have h := hecL v; rw [← hrS] at h
        have hv_nr : v ∉ rest := fun hm => hv_notN (Finset.mem_sdiff.mp hm).1
        simp [hv_ec0, Ne.symm hu1_ne_v, hv_nr] at h; omega
      · intro z hz; have h := hecL z; rw [← hrS] at h
        have hzu : z = u₁ := by rw [huS, Finset.mem_singleton] at hz; exact hz
        have hnr : z ∉ rest := hne_of_disj z hz
        subst hzu
        simp [hu1_ne_v, hnr] at h; omega
      · intro z hz; have h := hecL z; rw [← hrS] at h
        have hzv : z ≠ v := fun hEq => hv_notN (hEq ▸ (Finset.mem_sdiff.mp hz).1)
        have hzu : z ≠ u₁ := fun hEq => (Finset.mem_sdiff.mp hz).2 (hEq ▸ hu1_in)
        simp [hzu, hzv, hz] at h; omega
      · intro z hz; simp only [Finset.mem_insert, not_or] at hz
        have h := hecL z; rw [← hrS] at h
        have hzu : z ≠ u₁ := fun hEq => hz.2 (hEq ▸ hext_sub hu1_in)
        have hzr : z ∉ rest := fun hm => hz.2 (Finset.mem_sdiff.mp hm).1
        simp [hzu, hz.1, hzr] at h; omega
    | 2 =>
      have hrc : rest.card = 4 := by omega
      obtain ⟨u₁, u₂, huL, huS⟩ := card_toList_decomp_2 ha
      obtain ⟨r₁, r₂, r₃, r₄, hrL, hrS⟩ := card_toList_decomp_4 hrc
      have hN6 : N = {u₁, u₂, r₁, r₂, r₃, r₄} := by
        rw [← hunion_er, huS, hrS]; ext x; simp [or_left_comm]
      have hnd : ([u₁, u₂, r₁, r₂, r₃, r₄] : List V).Nodup := hnodup_app huL.symm hrL.symm
      have hu1_in : u₁ ∈ ext_v := by rw [huS]; simp
      have hu2_in : u₂ ∈ ext_v := by rw [huS]; simp
      have hu12 : u₁ ≠ u₂ := by
        have h := ext_v.nodup_toList; rw [huL] at h; simp at h; exact h
      have hi12 : pid u₁ hu1_in ≠ pid u₂ hu2_in := fun h => hu12 (hpid_inj u₁ hu1_in u₂ hu2_in h)
      obtain ⟨L, hdL, hecL⟩ := lift_deg6_a2 hN6 hnd hpd₀ hu₀ hv₀
        (pid u₁ hu1_in) (pid u₂ hu2_in) hi12 (hpid_end u₁ hu1_in) (hpid_end u₂ hu2_in)
      refine ⟨L, hdL, ?_, ?_, ?_, ?_⟩
      · right; have h := hecL v; rw [← huS, ← hrS] at h
        have hv_ne : v ∉ ext_v := fun hm => hv_notN (hext_sub hm)
        have hv_nr : v ∉ rest := fun hm => hv_notN (Finset.mem_sdiff.mp hm).1
        simp [hv_ec0, hv_ne, hv_nr] at h; omega
      · intro z hz; have h := hecL z; rw [← huS, ← hrS] at h
        have hzv : z ≠ v := fun hEq => hv_notN (hEq ▸ hext_sub hz)
        simp [hz, hzv, hne_of_disj z hz] at h; omega
      · intro z hz; have h := hecL z; rw [← huS, ← hrS] at h
        have hzv : z ≠ v := fun hEq => hv_notN (hEq ▸ (Finset.mem_sdiff.mp hz).1)
        have hzne : z ∉ ext_v := (Finset.mem_sdiff.mp hz).2
        simp [hz, hzv, hzne] at h; omega
      · intro z hz; simp only [Finset.mem_insert, not_or] at hz
        have h := hecL z; rw [← huS, ← hrS] at h
        have hzne : z ∉ ext_v := fun hm => hz.2 (hext_sub hm)
        have hzr : z ∉ rest := fun hm => hz.2 (Finset.mem_sdiff.mp hm).1
        simp [hz.1, hzne, hzr] at h; omega
    | 3 =>
      exact hall_dispatch_a3 hpd₀ hu₀ hv₀ hv_ec0 hdisj_er hunion_er ha (by omega)
        pid hpid_end hpid_inj hrest_le2
    | 4 =>
      exact hall_dispatch_a4 hpd₀ hu₀ hv₀ hv_ec0 hdisj_er hunion_er ha (by omega)
        pid hpid_end hpid_inj hrest_le2
    | _ + 5 => omega
  obtain ⟨L, hdL, hv_ec, hext_ec, hrest_ec, hout_ec⟩ := hcore
  -- Verify `IsCleanDecomp G L` uniformly across all cases!
  have hclean : IsCleanDecomp G L := by
    refine ⟨hdL, ?_, ?_⟩
    · intro z hz_odd
      by_cases hzv : z = v
      · subst hzv; rw [hdv] at hz_odd; exact absurd (show Even 6 from ⟨3, rfl⟩) (Nat.not_even_iff_odd.mpr hz_odd)
      · by_cases hzN : z ∈ N
        · by_cases hzE : z ∈ ext_v
          · have hzO2 : z ∈ O₂ := by
              rcases Finset.mem_union.mp hzE with h | h
              · exact h
              · have hev := (Finset.mem_filter.mp (Finset.mem_inter.mp (hE_sub h)).2).2
                exact absurd hev (Nat.not_even_iff_odd.mpr hz_odd)
            have h1 := hext_ec z hzE; have h2 := hO2_ec2 z hzO2; omega
          · have hzR : z ∈ rest := Finset.mem_sdiff.mpr ⟨hzN, hzE⟩
            have hadj := (mem_neighborFinset G v z).mp hzN
            have hd := deleteVertexEdges_degree_adj G hadj
            change H.degree z + 1 = G.degree z at hd
            have hevH : Even (H.degree z) := by rcases hz_odd with ⟨k, hk⟩; exact ⟨k, by omega⟩
            have h02 := hclean_H.2.2 z hevH
            have hne2 : endCount L_H z ≠ 2 := fun h2 =>
              hzE (Finset.mem_union_left E (Finset.mem_filter.mpr ⟨hzN, hz_odd, h2⟩))
            have h0 : endCount L₀ z = 0 := by rw [hend₀ z]; exact h02.resolve_right hne2
            have h1 := hrest_ec z hzR; omega
        · have hzout : z ∉ insert v N := by simp [hzv, hzN]
          have hd : H.degree z = G.degree z := deleteVertexEdges_degree_not_adj G hzv
            (fun h => hzN ((mem_neighborFinset G v z).mpr h))
          rw [hout_ec z hzout, hend₀ z]; exact hclean_H.2.1 z (hd ▸ hz_odd)
    · intro z hz_ev
      by_cases hzv : z = v
      · subst hzv; exact hv_ec
      · by_cases hzN : z ∈ N
        · have hzEn : z ∈ E_nbrs := Finset.mem_filter.mpr ⟨hzN, hz_ev⟩
          have h1 := hE_ec1 z hzEn
          by_cases hzE : z ∈ ext_v
          · have h2 := hext_ec z hzE; left; omega
          · have h2 := hrest_ec z (Finset.mem_sdiff.mpr ⟨hzN, hzE⟩); right; omega
        · have hzout : z ∉ insert v N := by simp [hzv, hzN]
          have hd : H.degree z = G.degree z := deleteVertexEdges_degree_not_adj G hzv
            (fun h => hzN ((mem_neighborFinset G v z).mpr h))
          rw [hout_ec z hzout, hend₀ z]; exact hclean_H.2.2 z (hd ▸ hz_ev)
  -- Verify the exact `evenSupport` cardinality bound!
  let B₀' := B₀ \ insert v N
  let Vset : Finset V := if v ∈ B₀ then {v} else ∅
  have hsub_es : B₀ ∩ evenSupport G L ⊆ (B₀' ∩ evenSupport H L_H) ∪ (R \ E) ∪ Vset := by
    intro z hz
    obtain ⟨hzB0, hzES⟩ := Finset.mem_inter.mp hz
    have hzev : Even (G.degree z) := (Finset.mem_filter.mp (hB0 hzB0)).2
    have hzec : endCount L z = 2 := (Finset.mem_filter.mp hzES).2.2
    by_cases hzv : z = v
    · subst hzv
      exact Finset.mem_union_right _ (by simp [Vset, hzB0])
    · by_cases hzN : z ∈ N
      · have hzR : z ∈ R := Finset.mem_inter.mpr ⟨hzB0, Finset.mem_filter.mpr ⟨hzN, hzev⟩⟩
        have hznotE : z ∉ E := by
          intro hzE
          have h1 := hext_ec z (Finset.mem_union_right O₂ hzE)
          have h2 := hR_ec1 z hzR
          omega
        exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hzR, hznotE⟩))
      · have hzout : z ∉ insert v N := by simp [hzv, hzN]
        have hd : H.degree z = G.degree z := deleteVertexEdges_degree_not_adj G hzv
          (fun h => hzN ((mem_neighborFinset G v z).mpr h))
        have hzecH : endCount L_H z = 2 := by rw [← hend₀ z, ← hout_ec z hzout]; exact hzec
        have hzESH : z ∈ evenSupport H L_H := by
          simp only [evenSupport, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨hd ▸ hzev, hzecH⟩
        exact Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_inter.mpr ⟨Finset.mem_sdiff.mpr ⟨hzB0, hzout⟩, hzESH⟩))
  have hc1 := Finset.card_le_card hsub_es
  have hc2 := Finset.card_union_le ((B₀' ∩ evenSupport H L_H) ∪ (R \ E)) Vset
  have hc3 := Finset.card_union_le (B₀' ∩ evenSupport H L_H) (R \ E)
  have hc4 : (R \ E).card = R.card - need := by rw [Finset.card_sdiff_of_subset hE_sub, hE_card]
  have hc5 : Vset.card = if v ∈ B₀ then 1 else 0 := by
    dsimp only [Vset]; split_ifs <;> simp
  refine ⟨L, hclean, ?_⟩
  change (B₀ ∩ evenSupport G L).card ≤ (B₀' ∩ evenSupport H L_H).card + (if v ∈ B₀ then 1 else 0) + (R.card - need)
  omega

/-- Helper: partition of `B₀ ⊆ evenVerts G` into `B₀ \ insert v N`, `B₀ ∩ E_nbrs`, and `{v}` (if `v ∈ B₀`). -/
private lemma card_B0_partition_deg6 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {v : V} {B₀ : Finset V} (hB0 : B₀ ⊆ evenVerts G) :
    B₀.card = (B₀ \ insert v (G.neighborFinset v)).card +
      (B₀ ∩ (G.neighborFinset v).filter (fun w => Even (G.degree w))).card +
      (if v ∈ B₀ then 1 else 0) := by
  set N := G.neighborFinset v
  let E_nbrs := N.filter (fun w => Even (G.degree w))
  have hBN : B₀ ∩ N = B₀ ∩ E_nbrs := by
    ext w; simp only [E_nbrs, Finset.mem_inter, Finset.mem_filter]
    constructor
    · rintro ⟨hwB, hwN⟩; exact ⟨hwB, hwN, (Finset.mem_filter.mp (hB0 hwB)).2⟩
    · rintro ⟨hwB, hwN, _⟩; exact ⟨hwB, hwN⟩
  have hv_notN : v ∉ N := G.notMem_neighborFinset_self v
  have h1 : B₀.card = (B₀ \ insert v N).card + (B₀ ∩ insert v N).card :=
    (Finset.card_sdiff_add_card_inter B₀ (insert v N)).symm
  have h2 : (B₀ ∩ insert v N).card = (B₀ ∩ N).card + (if v ∈ B₀ then 1 else 0) := by
    by_cases hvB : v ∈ B₀
    · have heq : B₀ ∩ insert v N = insert v (B₀ ∩ N) := by
        ext w; simp only [Finset.mem_inter, Finset.mem_insert]
        constructor
        · rintro ⟨hwB, rfl | hwN⟩; exact Or.inl rfl; exact Or.inr ⟨hwB, hwN⟩
        · rintro (rfl | ⟨hwB, hwN⟩); exact ⟨hvB, Or.inl rfl⟩; exact ⟨hwB, Or.inr hwN⟩
      rw [heq, Finset.card_insert_of_notMem (fun hm => hv_notN (Finset.mem_inter.mp hm).2), if_pos hvB]
    · have heq : B₀ ∩ insert v N = B₀ ∩ N := by
        ext w; simp only [Finset.mem_inter, Finset.mem_insert]
        constructor
        · rintro ⟨hwB, rfl | hwN⟩; exact absurd hwB hvB; exact ⟨hwB, hwN⟩
        · rintro ⟨hwB, hwN⟩; exact ⟨hwB, Or.inr hwN⟩
      rw [heq, if_neg hvB]; omega
  rw [h1, h2, hBN]; dsimp only [N, E_nbrs]; omega

/-- Helper: `B₀ \ insert v N ⊆ evenVerts (deleteVertexEdges G v)`. -/
private lemma sdiff_insert_sub_evenVerts_del {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {v : V} {B₀ : Finset V} (hB0 : B₀ ⊆ evenVerts G) :
    B₀ \ insert v (G.neighborFinset v) ⊆ evenVerts (deleteVertexEdges G v) := by
  intro w hw
  have hwB := (Finset.mem_sdiff.mp hw).1
  have hwn := (Finset.mem_sdiff.mp hw).2
  simp only [Finset.mem_insert, not_or] at hwn
  have hwev := (Finset.mem_filter.mp (hB0 hwB)).2
  have hd := deleteVertexEdges_degree_not_adj G hwn.1 (fun h => hwn.2 ((mem_neighborFinset G v w).mpr h))
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ w, hd.symm ▸ hwev⟩

/-- **Book Proof #9B — Unconditional `v ∉ B₀` Degree-6 `HalfClean` Lift (`k ∈ {3, 4, 5, 6}`):**
Let `v : V` have `G.degree v = 6`, every neighbor of `v` of degree `≤ 5` in `G`, and
AT LEAST `3` even-degree neighbors (`k ∈ {3, 4, 5, 6}`).
If `deleteVertexEdges G v` satisfies `HalfClean`, then for EVERY `B₀ ⊆ evenVerts G` with `v ∉ B₀`,
there exists a clean decomposition `L` of `G` with `2 * (B₀ ∩ evenSupport G L).card ≤ B₀.card`!
(Uses the parity-slack `B₀_H = insert o₁ B₀'` trick whenever `Even B₀'.card` and `k ≤ 5`!) -/
theorem halfClean_deg6_notB0_of_allnbrs_le5 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {v : V} (hdv : G.degree v = 6)
    (hnbr_le5 : ∀ w : V, G.Adj v w → G.degree w ≤ 5)
    (hk_ge3 : 3 ≤ ((G.neighborFinset v).filter (fun w => Even (G.degree w))).card)
    (hHC : ∀ B₀_H : Finset V, B₀_H ⊆ evenVerts (deleteVertexEdges G v) →
      ∃ L_H : List (PathPiece (deleteVertexEdges G v)),
        IsCleanDecomp (deleteVertexEdges G v) L_H ∧
        2 * (B₀_H ∩ evenSupport (deleteVertexEdges G v) L_H).card ≤ B₀_H.card)
    {B₀ : Finset V} (hB0 : B₀ ⊆ evenVerts G) (hv_notB0 : v ∉ B₀) :
    ∃ L : List (PathPiece G),
      IsCleanDecomp G L ∧
      2 * (B₀ ∩ evenSupport G L).card ≤ B₀.card := by
  classical
  set H := deleteVertexEdges G v
  set N := G.neighborFinset v
  set E_nbrs := N.filter (fun w => Even (G.degree w))
  set O_nbrs := N.filter (fun w => Odd (G.degree w))
  set B₀' := B₀ \ insert v N
  set R := B₀ ∩ E_nbrs
  have hN_card : N.card = 6 := by rw [G.card_neighborFinset_eq_degree]; exact hdv
  have hEO_sum : E_nbrs.card + O_nbrs.card = 6 := by
    have hdisj : Disjoint E_nbrs O_nbrs := by
      rw [Finset.disjoint_left]; intro w h1 h2
      exact (Nat.not_even_iff_odd.mpr (Finset.mem_filter.mp h2).2) (Finset.mem_filter.mp h1).2
    have hunion : E_nbrs ∪ O_nbrs = N := by
      ext w; simp only [E_nbrs, O_nbrs, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro h; rcases Nat.even_or_odd (G.degree w) with he | ho; exact Or.inl ⟨h, he⟩; exact Or.inr ⟨h, ho⟩
    rw [← Finset.card_union_of_disjoint hdisj, hunion, hN_card]
  have hR_le_E : R.card ≤ E_nbrs.card := Finset.card_le_card Finset.inter_subset_right
  have hB0_part : B₀.card = B₀'.card + R.card := by
    have h := card_B0_partition_deg6 (v := v) hB0
    rw [if_neg hv_notB0] at h
    change B₀.card = B₀'.card + R.card + 0 at h; omega
  have hB0'_sub : B₀' ⊆ evenVerts H := sdiff_insert_sub_evenVerts_del hB0
  rcases Nat.even_or_odd B₀'.card with hB0'_ev | hB0'_odd
  · -- `Even B₀'.card`!
    by_cases hO_ne : O_nbrs.Nonempty
    · -- `3 ≤ k ≤ 5`: pick `o₁ ∈ O_nbrs` and apply `HalfClean H` to `B₀_H = insert o₁ B₀'`!
      obtain ⟨o₁, ho₁O⟩ := hO_ne
      have ho₁N : o₁ ∈ N := (Finset.mem_filter.mp ho₁O).1
      have ho₁_odd : Odd (G.degree o₁) := (Finset.mem_filter.mp ho₁O).2
      have ho₁_notB0' : o₁ ∉ B₀' := fun hm => (Finset.mem_sdiff.mp hm).2 (Finset.mem_insert_of_mem ho₁N)
      have ho₁_evH : o₁ ∈ evenVerts H := by
        have hd := deleteVertexEdges_degree_adj G ((mem_neighborFinset G v o₁).mp ho₁N)
        change H.degree o₁ + 1 = G.degree o₁ at hd
        have hev : Even (H.degree o₁) := by rcases ho₁_odd with ⟨m, hm⟩; exact ⟨m, by omega⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ o₁, hev⟩
      set B₀_H := insert o₁ B₀'
      have hB0H_sub : B₀_H ⊆ evenVerts H := Finset.insert_subset ho₁_evH hB0'_sub
      obtain ⟨L_H, hclean_H, hhalf_H⟩ := hHC B₀_H hB0H_sub
      change 2 * (B₀_H ∩ evenSupport H L_H).card ≤ B₀_H.card at hhalf_H
      have hB0H_card : B₀_H.card = B₀'.card + 1 := Finset.card_insert_of_notMem ho₁_notB0'
      have hhalf_tight : 2 * (B₀_H ∩ evenSupport H L_H).card ≤ B₀'.card := by
        rcases hB0'_ev with ⟨m, hm⟩; omega
      set O₂ := N.filter (fun w => Odd (G.degree w) ∧ endCount L_H w = 2)
      have hO2_sub_O : O₂ ⊆ O_nbrs := fun w hw => by
        simp only [O₂, O_nbrs, Finset.mem_filter] at hw ⊢; exact ⟨hw.1, hw.2.1⟩
      by_cases ho₁_in : o₁ ∈ O₂
      · have ho₁_es : o₁ ∈ evenSupport H L_H := by
          simp only [evenSupport, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨(Finset.mem_filter.mp ho₁_evH).2, (Finset.mem_filter.mp ho₁_in).2.2⟩
        have hpart_es : B₀_H ∩ evenSupport H L_H = insert o₁ (B₀' ∩ evenSupport H L_H) := by
          ext z; simp only [B₀_H, Finset.mem_inter, Finset.mem_insert]
          constructor
          · rintro ⟨rfl | hzB, hzS⟩; exact Or.inl rfl; exact Or.inr ⟨hzB, hzS⟩
          · rintro (rfl | ⟨hzB, hzS⟩); exact ⟨Or.inl rfl, ho₁_es⟩; exact ⟨Or.inr hzB, hzS⟩
        have hnot_in : o₁ ∉ B₀' ∩ evenSupport H L_H := fun hm => ho₁_notB0' (Finset.mem_inter.mp hm).1
        have hs_plus : (B₀_H ∩ evenSupport H L_H).card = (B₀' ∩ evenSupport H L_H).card + 1 := by
          rw [hpart_es, Finset.card_insert_of_notMem hnot_in]
        have hO2_le : O₂.card ≤ O_nbrs.card := Finset.card_le_card hO2_sub_O
        have hneed1 : 2 * ((R.card - 1) / 2) ≤ R.card + 1 := by omega
        have hneed2 : O₂.card + (R.card - 1) / 2 ≤ 4 := by omega
        obtain ⟨L, hclean, hbound⟩ := hall_lift_deg6_allnbrs_le5 hdv hnbr_le5 hB0 hclean_H
          (need := (R.card - 1) / 2) hneed1 hneed2
        change (B₀ ∩ evenSupport G L).card ≤
          (B₀' ∩ evenSupport H L_H).card + (if v ∈ B₀ then 1 else 0) + (R.card - (R.card - 1) / 2) at hbound
        rw [if_neg hv_notB0] at hbound
        exact ⟨L, hclean, by omega⟩
      · have hO2_sub_er : O₂ ⊆ O_nbrs.erase o₁ := fun w hw =>
          Finset.mem_erase.mpr ⟨fun h => ho₁_in (h ▸ hw), hO2_sub_O hw⟩
        have hO2_le : O₂.card + 1 ≤ O_nbrs.card := by
          have h1 := Finset.card_le_card hO2_sub_er
          have h2 := Finset.card_erase_add_one ho₁O; omega
        have hs_le : (B₀' ∩ evenSupport H L_H).card ≤ (B₀_H ∩ evenSupport H L_H).card :=
          Finset.card_le_card (fun z hz =>
            Finset.mem_inter.mpr ⟨Finset.mem_insert_of_mem (Finset.mem_inter.mp hz).1, (Finset.mem_inter.mp hz).2⟩)
        have hneed1 : 2 * ((R.card + 1) / 2) ≤ R.card + 1 := by omega
        have hneed2 : O₂.card + (R.card + 1) / 2 ≤ 4 := by omega
        obtain ⟨L, hclean, hbound⟩ := hall_lift_deg6_allnbrs_le5 hdv hnbr_le5 hB0 hclean_H
          (need := (R.card + 1) / 2) hneed1 hneed2
        change (B₀ ∩ evenSupport G L).card ≤
          (B₀' ∩ evenSupport H L_H).card + (if v ∈ B₀ then 1 else 0) + (R.card - (R.card + 1) / 2) at hbound
        rw [if_neg hv_notB0] at hbound
        exact ⟨L, hclean, by omega⟩
    · -- `k = 6` (`O_nbrs = ∅`, `O₂ = ∅`)!
      have hO_empty : O_nbrs = ∅ := Finset.not_nonempty_iff_eq_empty.mp hO_ne
      obtain ⟨L_H, hclean_H, hhalf_H⟩ := hHC B₀' hB0'_sub
      change 2 * (B₀' ∩ evenSupport H L_H).card ≤ B₀'.card at hhalf_H
      set O₂ := N.filter (fun w => Odd (G.degree w) ∧ endCount L_H w = 2)
      have hO2_zero : O₂.card = 0 := by
        have hsub : O₂ ⊆ O_nbrs := fun w hw => by
          simp only [O₂, O_nbrs, Finset.mem_filter] at hw ⊢; exact ⟨hw.1, hw.2.1⟩
        have := Finset.card_le_card hsub; rw [hO_empty, Finset.card_empty] at this; omega
      have hneed1 : 2 * ((R.card + 1) / 2) ≤ R.card + 1 := by omega
      have hneed2 : O₂.card + (R.card + 1) / 2 ≤ 4 := by omega
      obtain ⟨L, hclean, hbound⟩ := hall_lift_deg6_allnbrs_le5 hdv hnbr_le5 hB0 hclean_H
        (need := (R.card + 1) / 2) hneed1 hneed2
      change (B₀ ∩ evenSupport G L).card ≤
        (B₀' ∩ evenSupport H L_H).card + (if v ∈ B₀ then 1 else 0) + (R.card - (R.card + 1) / 2) at hbound
      rw [if_neg hv_notB0] at hbound
      exact ⟨L, hclean, by omega⟩
  · -- `Odd B₀'.card`: `2 * s_other ≤ B₀'.card - 1`, pick `need = R.card / 2`!
    obtain ⟨L_H, hclean_H, hhalf_H⟩ := hHC B₀' hB0'_sub
    change 2 * (B₀' ∩ evenSupport H L_H).card ≤ B₀'.card at hhalf_H
    have hhalf_tight : 2 * (B₀' ∩ evenSupport H L_H).card + 1 ≤ B₀'.card := by
      rcases hB0'_odd with ⟨m, hm⟩; omega
    set O₂ := N.filter (fun w => Odd (G.degree w) ∧ endCount L_H w = 2)
    have hO2_le : O₂.card ≤ O_nbrs.card := Finset.card_le_card (fun w hw => by
      simp only [O₂, O_nbrs, Finset.mem_filter] at hw ⊢; exact ⟨hw.1, hw.2.1⟩)
    have hneed1 : 2 * (R.card / 2) ≤ R.card + 1 := by omega
    have hneed2 : O₂.card + R.card / 2 ≤ 4 := by omega
    obtain ⟨L, hclean, hbound⟩ := hall_lift_deg6_allnbrs_le5 hdv hnbr_le5 hB0 hclean_H
      (need := R.card / 2) hneed1 hneed2
    change (B₀ ∩ evenSupport G L).card ≤
      (B₀' ∩ evenSupport H L_H).card + (if v ∈ B₀ then 1 else 0) + (R.card - R.card / 2) at hbound
    rw [if_neg hv_notB0] at hbound
    exact ⟨L, hclean, by omega⟩

/-- **Book Proof #9B — `v ∈ B₀` Degree-6 `HalfClean` Lift:**
Let `v : V` have `G.degree v = 6` and every neighbor of `v` of degree `≤ 5` in `G`, with
`HalfClean (deleteVertexEdges G v)` and `B₀ ⊆ evenVerts G` containing `v`.
Then `G` admits a clean decomposition `L` with `2 * (B₀ ∩ evenSupport G L).card ≤ B₀.card`
whenever EITHER:
  (1) `Odd (B₀ \ insert v N).card ∧ 4 ≤ E_nbrs.card`, OR
  (2) `Even (B₀ \ insert v N).card ∧ 3 ≤ E_nbrs.card ∧ Odd (B₀ ∩ E_nbrs).card`! -/
theorem halfClean_deg6_inB0_of_allnbrs_le5 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {v : V} (hdv : G.degree v = 6)
    (hnbr_le5 : ∀ w : V, G.Adj v w → G.degree w ≤ 5)
    (hHC : ∀ B₀_H : Finset V, B₀_H ⊆ evenVerts (deleteVertexEdges G v) →
      ∃ L_H : List (PathPiece (deleteVertexEdges G v)),
        IsCleanDecomp (deleteVertexEdges G v) L_H ∧
        2 * (B₀_H ∩ evenSupport (deleteVertexEdges G v) L_H).card ≤ B₀_H.card)
    {B₀ : Finset V} (hB0 : B₀ ⊆ evenVerts G) (hv_inB0 : v ∈ B₀)
    (hcase :
      (Odd (B₀ \ insert v (G.neighborFinset v)).card ∧
        4 ≤ ((G.neighborFinset v).filter (fun w => Even (G.degree w))).card) ∨
      (Even (B₀ \ insert v (G.neighborFinset v)).card ∧
        3 ≤ ((G.neighborFinset v).filter (fun w => Even (G.degree w))).card ∧
        Odd (B₀ ∩ (G.neighborFinset v).filter (fun w => Even (G.degree w))).card)) :
    ∃ L : List (PathPiece G),
      IsCleanDecomp G L ∧
      2 * (B₀ ∩ evenSupport G L).card ≤ B₀.card := by
  classical
  set H := deleteVertexEdges G v
  set N := G.neighborFinset v
  set E_nbrs := N.filter (fun w => Even (G.degree w))
  set O_nbrs := N.filter (fun w => Odd (G.degree w))
  set B₀' := B₀ \ insert v N
  set R := B₀ ∩ E_nbrs
  have hN_card : N.card = 6 := by rw [G.card_neighborFinset_eq_degree]; exact hdv
  have hEO_sum : E_nbrs.card + O_nbrs.card = 6 := by
    have hdisj : Disjoint E_nbrs O_nbrs := by
      rw [Finset.disjoint_left]; intro w h1 h2
      exact (Nat.not_even_iff_odd.mpr (Finset.mem_filter.mp h2).2) (Finset.mem_filter.mp h1).2
    have hunion : E_nbrs ∪ O_nbrs = N := by
      ext w; simp only [E_nbrs, O_nbrs, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro h; rcases Nat.even_or_odd (G.degree w) with he | ho; exact Or.inl ⟨h, he⟩; exact Or.inr ⟨h, ho⟩
    rw [← Finset.card_union_of_disjoint hdisj, hunion, hN_card]
  have hR_le_E : R.card ≤ E_nbrs.card := Finset.card_le_card Finset.inter_subset_right
  have hB0_part : B₀.card = B₀'.card + R.card + 1 := by
    have h := card_B0_partition_deg6 (v := v) hB0
    rw [if_pos hv_inB0] at h
    change B₀.card = B₀'.card + R.card + 1 at h; exact h
  have hB0'_sub : B₀' ⊆ evenVerts H := sdiff_insert_sub_evenVerts_del hB0
  rcases hcase with ⟨hB0'_odd, hk4⟩ | ⟨hB0'_ev, hk3, hR_odd⟩
  · -- Regime 1: `Odd B₀'.card ∧ 4 ≤ E_nbrs.card`!
    obtain ⟨L_H, hclean_H, hhalf_H⟩ := hHC B₀' hB0'_sub
    change 2 * (B₀' ∩ evenSupport H L_H).card ≤ B₀'.card at hhalf_H
    have hhalf_tight : 2 * (B₀' ∩ evenSupport H L_H).card + 1 ≤ B₀'.card := by
      rcases hB0'_odd with ⟨m, hm⟩; omega
    set O₂ := N.filter (fun w => Odd (G.degree w) ∧ endCount L_H w = 2)
    have hO2_le : O₂.card ≤ O_nbrs.card := Finset.card_le_card (fun w hw => by
      simp only [O₂, O_nbrs, Finset.mem_filter] at hw ⊢; exact ⟨hw.1, hw.2.1⟩)
    have hneed1 : 2 * ((R.card + 1) / 2) ≤ R.card + 1 := by omega
    have hneed2 : O₂.card + (R.card + 1) / 2 ≤ 4 := by omega
    obtain ⟨L, hclean, hbound⟩ := hall_lift_deg6_allnbrs_le5 hdv hnbr_le5 hB0 hclean_H
      (need := (R.card + 1) / 2) hneed1 hneed2
    change (B₀ ∩ evenSupport G L).card ≤
      (B₀' ∩ evenSupport H L_H).card + (if v ∈ B₀ then 1 else 0) + (R.card - (R.card + 1) / 2) at hbound
    rw [if_pos hv_inB0] at hbound
    exact ⟨L, hclean, by omega⟩
  · -- Regime 2: `Even B₀'.card ∧ 3 ≤ E_nbrs.card ∧ Odd R.card`!
    rcases hR_odd with ⟨q, hq⟩
    by_cases hO_ne : O_nbrs.Nonempty
    · obtain ⟨o₁, ho₁O⟩ := hO_ne
      have ho₁N : o₁ ∈ N := (Finset.mem_filter.mp ho₁O).1
      have ho₁_odd : Odd (G.degree o₁) := (Finset.mem_filter.mp ho₁O).2
      have ho₁_notB0' : o₁ ∉ B₀' := fun hm => (Finset.mem_sdiff.mp hm).2 (Finset.mem_insert_of_mem ho₁N)
      have ho₁_evH : o₁ ∈ evenVerts H := by
        have hd := deleteVertexEdges_degree_adj G ((mem_neighborFinset G v o₁).mp ho₁N)
        change H.degree o₁ + 1 = G.degree o₁ at hd
        have hev : Even (H.degree o₁) := by rcases ho₁_odd with ⟨m, hm⟩; exact ⟨m, by omega⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ o₁, hev⟩
      set B₀_H := insert o₁ B₀'
      obtain ⟨L_H, hclean_H, hhalf_H⟩ := hHC B₀_H (Finset.insert_subset ho₁_evH hB0'_sub)
      change 2 * (B₀_H ∩ evenSupport H L_H).card ≤ B₀_H.card at hhalf_H
      have hB0H_card : B₀_H.card = B₀'.card + 1 := Finset.card_insert_of_notMem ho₁_notB0'
      have hhalf_tight : 2 * (B₀_H ∩ evenSupport H L_H).card ≤ B₀'.card := by
        rcases hB0'_ev with ⟨m, hm⟩; omega
      set O₂ := N.filter (fun w => Odd (G.degree w) ∧ endCount L_H w = 2)
      have hO2_sub_O : O₂ ⊆ O_nbrs := fun w hw => by
        simp only [O₂, O_nbrs, Finset.mem_filter] at hw ⊢; exact ⟨hw.1, hw.2.1⟩
      by_cases ho₁_in : o₁ ∈ O₂
      · have ho₁_es : o₁ ∈ evenSupport H L_H := by
          simp only [evenSupport, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨(Finset.mem_filter.mp ho₁_evH).2, (Finset.mem_filter.mp ho₁_in).2.2⟩
        have hpart_es : B₀_H ∩ evenSupport H L_H = insert o₁ (B₀' ∩ evenSupport H L_H) := by
          ext z; simp only [B₀_H, Finset.mem_inter, Finset.mem_insert]
          constructor
          · rintro ⟨rfl | hzB, hzS⟩; exact Or.inl rfl; exact Or.inr ⟨hzB, hzS⟩
          · rintro (rfl | ⟨hzB, hzS⟩); exact ⟨Or.inl rfl, ho₁_es⟩; exact ⟨Or.inr hzB, hzS⟩
        have hs_plus : (B₀_H ∩ evenSupport H L_H).card = (B₀' ∩ evenSupport H L_H).card + 1 := by
          rw [hpart_es, Finset.card_insert_of_notMem (fun hm => ho₁_notB0' (Finset.mem_inter.mp hm).1)]
        have hO2_le : O₂.card ≤ O_nbrs.card := Finset.card_le_card hO2_sub_O
        have hneed1 : 2 * (R.card / 2) ≤ R.card + 1 := by omega
        have hneed2 : O₂.card + R.card / 2 ≤ 4 := by omega
        obtain ⟨L, hclean, hbound⟩ := hall_lift_deg6_allnbrs_le5 hdv hnbr_le5 hB0 hclean_H
          (need := R.card / 2) hneed1 hneed2
        change (B₀ ∩ evenSupport G L).card ≤
          (B₀' ∩ evenSupport H L_H).card + (if v ∈ B₀ then 1 else 0) + (R.card - R.card / 2) at hbound
        rw [if_pos hv_inB0] at hbound
        exact ⟨L, hclean, by omega⟩
      · have hO2_le : O₂.card + 1 ≤ O_nbrs.card := by
          have h1 := Finset.card_le_card (show O₂ ⊆ O_nbrs.erase o₁ from fun w hw =>
            Finset.mem_erase.mpr ⟨fun h => ho₁_in (h ▸ hw), hO2_sub_O hw⟩)
          have h2 := Finset.card_erase_add_one ho₁O; omega
        have hs_le : (B₀' ∩ evenSupport H L_H).card ≤ (B₀_H ∩ evenSupport H L_H).card :=
          Finset.card_le_card (fun z hz =>
            Finset.mem_inter.mpr ⟨Finset.mem_insert_of_mem (Finset.mem_inter.mp hz).1, (Finset.mem_inter.mp hz).2⟩)
        have hneed1 : 2 * ((R.card + 1) / 2) ≤ R.card + 1 := by omega
        have hneed2 : O₂.card + (R.card + 1) / 2 ≤ 4 := by omega
        obtain ⟨L, hclean, hbound⟩ := hall_lift_deg6_allnbrs_le5 hdv hnbr_le5 hB0 hclean_H
          (need := (R.card + 1) / 2) hneed1 hneed2
        change (B₀ ∩ evenSupport G L).card ≤
          (B₀' ∩ evenSupport H L_H).card + (if v ∈ B₀ then 1 else 0) + (R.card - (R.card + 1) / 2) at hbound
        rw [if_pos hv_inB0] at hbound
        exact ⟨L, hclean, by omega⟩
    · have hO_empty : O_nbrs = ∅ := Finset.not_nonempty_iff_eq_empty.mp hO_ne
      obtain ⟨L_H, hclean_H, hhalf_H⟩ := hHC B₀' hB0'_sub
      change 2 * (B₀' ∩ evenSupport H L_H).card ≤ B₀'.card at hhalf_H
      set O₂ := N.filter (fun w => Odd (G.degree w) ∧ endCount L_H w = 2)
      have hO2_zero : O₂.card = 0 := by
        have hsub : O₂ ⊆ O_nbrs := fun w hw => by
          simp only [O₂, O_nbrs, Finset.mem_filter] at hw ⊢; exact ⟨hw.1, hw.2.1⟩
        have := Finset.card_le_card hsub; rw [hO_empty, Finset.card_empty] at this; omega
      have hneed1 : 2 * ((R.card + 1) / 2) ≤ R.card + 1 := by omega
      have hneed2 : O₂.card + (R.card + 1) / 2 ≤ 4 := by omega
      obtain ⟨L, hclean, hbound⟩ := hall_lift_deg6_allnbrs_le5 hdv hnbr_le5 hB0 hclean_H
        (need := (R.card + 1) / 2) hneed1 hneed2
      change (B₀ ∩ evenSupport G L).card ≤
        (B₀' ∩ evenSupport H L_H).card + (if v ∈ B₀ then 1 else 0) + (R.card - (R.card + 1) / 2) at hbound
      rw [if_pos hv_inB0] at hbound
      exact ⟨L, hclean, by omega⟩

/- ## Part 3: Book Proof #14 Bridges (`Δ = 6` Full Erdős #583 Bounds) -/

/-- **Book Proof #14 Bridge (`erdos_583_of_deg6_allnbrs_le5_k_ge_three`):**
Let `G` have a degree-6 vertex `v` whose 6 neighbors all have `G.degree w ≤ 5` and at least `3`
of which have even degree in `G`. If `deleteVertexEdges G v` satisfies `HalfClean`, then `G`
admits a clean pure-path decomposition `L` with:
  - `L.length ≤ (Fintype.card V + 1) / 2` ALWAYS, AND
  - `Even (Fintype.card V) → L.length ≤ Fintype.card V / 2`!
(Simply applies `halfClean_deg6_notB0_of_allnbrs_le5` to `B₀ := (evenVerts G).erase v`,
which automatically puts `v ∉ B₀` AND yields `2 * |evenSupport G L| ≤ |evenVerts G| + 1`!) -/
theorem erdos_583_of_deg6_allnbrs_le5_k_ge_three {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {v : V} (hdv : G.degree v = 6)
    (hnbr_le5 : ∀ w : V, G.Adj v w → G.degree w ≤ 5)
    (hk_ge3 : 3 ≤ ((G.neighborFinset v).filter (fun w => Even (G.degree w))).card)
    (hHC : ∀ B₀_H : Finset V, B₀_H ⊆ evenVerts (deleteVertexEdges G v) →
      ∃ L_H : List (PathPiece (deleteVertexEdges G v)),
        IsCleanDecomp (deleteVertexEdges G v) L_H ∧
        2 * (B₀_H ∩ evenSupport (deleteVertexEdges G v) L_H).card ≤ B₀_H.card) :
    ∃ L : List (PathPiece G),
      IsCleanDecomp G L ∧
      L.length ≤ (Fintype.card V + 1) / 2 ∧
      (Even (Fintype.card V) → L.length ≤ Fintype.card V / 2) := by
  let evenG := evenVerts G
  have hv_in : v ∈ evenG := Finset.mem_filter.mpr ⟨Finset.mem_univ v, by rw [hdv]; exact ⟨3, rfl⟩⟩
  let B₀ := evenG.erase v
  obtain ⟨L, hclean, hhalf⟩ := halfClean_deg6_notB0_of_allnbrs_le5 hdv hnbr_le5 hk_ge3 hHC
    (Finset.erase_subset v evenG) (Finset.notMem_erase v evenG)
  have hsub : evenSupport G L ⊆ insert v (B₀ ∩ evenSupport G L) := by
    intro w hw
    by_cases h : w = v
    · subst h; exact Finset.mem_insert_self w _
    · exact Finset.mem_insert_of_mem (Finset.mem_inter.mpr
        ⟨Finset.mem_erase.mpr ⟨h, Finset.mem_filter.mpr ⟨Finset.mem_univ w, (Finset.mem_filter.mp hw).2.1⟩⟩, hw⟩)
  have hc1 := Finset.card_le_card hsub
  have hc2 := Finset.card_insert_le v (B₀ ∩ evenSupport G L)
  have hc3 := Finset.card_erase_add_one hv_in
  have hS_bound : 2 * (evenSupport G L).card ≤ evenG.card + 1 := by
    dsimp only [B₀, evenG] at hhalf hc1 hc2 hc3 ⊢; omega
  obtain ⟨hb1, hb2⟩ := length_bounds_of_evenSupport_le hclean hS_bound
  exact ⟨L, hclean, hb1, hb2⟩

/-- **Book Proof #13 + #14 Combined `Δ ≤ 6`, Single-Degree-6 Theorem (Parameterized on `H1`):**
Let `G` have `Δ(G) ≤ 6` and a unique degree-6 vertex `v` (`∀ w ≠ v, G.degree w ≤ 5`).
Assuming `H1` (`HalfClean` on `deleteVertexEdges G v`, which has `Δ ≤ 5`!), whenever EITHER
`IsApexForest G v` (Book Proof #13) OR `3 ≤ k(v)` (Book Proof #9B / #14),
`G` satisfies the full Erdős–Gallai #583 bound (`≤ (n + 1) / 2`, and `≤ n / 2` for even `n`)! -/
theorem erdos_583_of_maxDeg6_single_v6_of_H1 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {v : V} (hdv : G.degree v = 6)
    (hother_le5 : ∀ w : V, w ≠ v → G.degree w ≤ 5)
    (hH1 : ∀ (H : SimpleGraph V) [DecidableRel H.Adj], (∀ w : V, H.degree w ≤ 5) →
      ∀ B₀_H : Finset V, B₀_H ⊆ evenVerts H →
        ∃ L_H : List (PathPiece H),
          IsCleanDecomp H L_H ∧
          2 * (B₀_H ∩ evenSupport H L_H).card ≤ B₀_H.card)
    (hcase : IsApexForest G v ∨ 3 ≤ ((G.neighborFinset v).filter (fun w => Even (G.degree w))).card) :
    ∃ L : List (PathPiece G),
      IsCleanDecomp G L ∧
      L.length ≤ (Fintype.card V + 1) / 2 ∧
      (Even (Fintype.card V) → L.length ≤ Fintype.card V / 2) := by
  rcases hcase with hapex | hk3
  · exact erdos_583_of_apex_forest G (by rw [hdv]; exact ⟨3, rfl⟩) hapex
  · have hdel_le5 : ∀ w : V, (deleteVertexEdges G v).degree w ≤ 5 := by
      intro w
      by_cases hwv : w = v
      · subst hwv; rw [deleteVertexEdges_degree_self]; omega
      · by_cases hadj : G.Adj v w
        · have hd := deleteVertexEdges_degree_adj G hadj
          have h5 := hother_le5 w hwv; omega
        · rw [deleteVertexEdges_degree_not_adj G hwv hadj]; exact hother_le5 w hwv
    exact erdos_583_of_deg6_allnbrs_le5_k_ge_three hdv
      (fun w hadj => hother_le5 w hadj.ne.symm) hk3 (hH1 (deleteVertexEdges G v) hdel_le5)

end Erdos583.C3H2Deg6Lifts
