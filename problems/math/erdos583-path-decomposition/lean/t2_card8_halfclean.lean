import T2Card8PTree
import T2AllG4PTree
import C1HCBase
import C3H2Deg6Lifts

/-!
# Extended H2/Small-Block Reduction (Module 1): Universal `HalfClean` for Connected 8-Vertex Graphs (`T2Card8HalfClean`)

Proves **unconditionally** (`[propext, Classical.choice, Quot.sound]`, zero hypotheses, zero `sorry`):
1. `halfClean_of_connected_even_g_le_four`: EVERY connected even-order graph `G` (ALL `n`, ALL `Δ`!)
   with `|V_E(G)| ≤ 4` satisfies `HalfClean G`.
2. `halfClean_of_six_regular_card_eight`: EVERY 6-regular 8-vertex graph (`K_8 - M_4`) satisfies
   `HalfClean G`.
3. `halfClean_of_twoConnected_card_eight`: EVERY 2-connected 8-vertex graph (ALL `Δ`) satisfies
   `HalfClean G`.
4. `halfClean_of_connected_card_eight`: EVERY connected 8-vertex graph (2-connected OR cut-vertex,
   ALL `Δ`, ALL `|V_E|`) satisfies `HalfClean G`.
-/

namespace Erdos583.T2Card8HalfClean

open SimpleGraph
open Erdos583.C6Api
open Erdos583.C6Lovasz
open Erdos583.C5BlockReduction
open Erdos583.C5CleanPair
open Erdos583.C5ForestCleanPair
open Erdos583.C5HalfCleanCore
open Erdos583.C5TriFreeCactusPTree
open Erdos583.C6AllOdd
open Erdos583.C1LocalPivot
open Erdos583.C1OrderedEvenMatching
open Erdos583.C6UncondG4AndTriangles
open Erdos583.C6UncondG6
open Erdos583.C3H2BookProofs7And8
open Erdos583.C4FullPTreeCard7
open Erdos583.T2Card7PTree
open Erdos583.T2EvenG4PTree
open Erdos583.T2AllG4PTree
open Erdos583.T2Card8AllEven
open Erdos583.T2Card8G6

/- ## 1. Universal `HalfClean` for Connected Even-Order Graphs with `|V_E(G)| ≤ 4` (ALL `n`, ALL `Δ`) -/

private lemma pos_deg_of_connected {W : Type*} [Fintype W] [DecidableEq W]
    {G : SimpleGraph W} [DecidableRel G.Adj]
    (hconn : G.Connected) (hcard : 2 ≤ Fintype.card W) (v : W) : 0 < G.degree v := by
  have hne : (Finset.univ.erase v).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ]; omega
  obtain ⟨u, hu⟩ := hne
  have huv : u ≠ v := (Finset.mem_erase.mp hu).1
  obtain ⟨p⟩ := hconn v u
  cases p with
  | nil => exact absurd rfl huv
  | @cons _ w _ hvw _ =>
    rw [← G.card_neighborFinset_eq_degree]
    exact Finset.card_pos.mpr ⟨w, (mem_neighborFinset G v w).mpr hvw⟩

private lemma degree_delSingle_hc {W : Type*} [Fintype W] [DecidableEq W]
    (G : SimpleGraph W) [DecidableRel G.Adj] {x y : W} (hxy : G.Adj x y)
    [DecidableRel (delEdges G {s(x, y)}).Adj] :
    (delEdges G {s(x, y)}).degree x + 1 = G.degree x ∧
    (delEdges G {s(x, y)}).degree y + 1 = G.degree y ∧
    ∀ z : W, z ≠ x → z ≠ y → (delEdges G {s(x, y)}).degree z = G.degree z := by
  let H := delEdges G {s(x, y)}
  have hNx : H.neighborFinset x = (G.neighborFinset x).erase y := by
    ext w; rw [mem_neighborFinset, Finset.mem_erase, mem_neighborFinset]
    simp only [H, delEdges, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hxw, hne⟩; exact ⟨fun hwy => hne (by subst hwy; rfl), hxw⟩
    · rintro ⟨hwy, hxw⟩; refine ⟨hxw, fun h => ?_⟩
      rw [Sym2.eq_iff] at h
      rcases h with ⟨_, rfl⟩ | ⟨h1, _⟩
      · exact hwy rfl
      · exact hxy.ne h1
  have hNy : H.neighborFinset y = (G.neighborFinset y).erase x := by
    ext w; rw [mem_neighborFinset, Finset.mem_erase, mem_neighborFinset]
    simp only [H, delEdges, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hyw, hne⟩; exact ⟨fun hwx => hne (by subst hwx; exact Sym2.eq_swap), hyw⟩
    · rintro ⟨hwx, hyw⟩; refine ⟨hyw, fun h => ?_⟩
      rw [Sym2.eq_iff] at h
      rcases h with ⟨h1, _⟩ | ⟨_, rfl⟩
      · exact hxy.ne h1.symm
      · exact hwx rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [← H.card_neighborFinset_eq_degree, ← G.card_neighborFinset_eq_degree, hNx]
    exact Finset.card_erase_add_one ((mem_neighborFinset G x y).mpr hxy)
  · rw [← H.card_neighborFinset_eq_degree, ← G.card_neighborFinset_eq_degree, hNy]
    exact Finset.card_erase_add_one ((mem_neighborFinset G y x).mpr hxy.symm)
  · intro z hzx hzy
    rw [← H.card_neighborFinset_eq_degree, ← G.card_neighborFinset_eq_degree]
    congr 1; ext w; rw [mem_neighborFinset, mem_neighborFinset]
    simp only [H, delEdges, Set.mem_singleton_iff]
    refine ⟨fun h => h.1, fun h => ⟨h, fun heq => ?_⟩⟩
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨rfl, _⟩ | ⟨rfl, _⟩
    · exact hzx rfl
    · exact hzy rfl

private def mapPieceHom {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G →g H) (hf : Function.Injective f) (P : PathPiece G) : PathPiece H :=
  ⟨f P.fst, f P.snd, P.walk.map f, P.isPath.map hf, fun h => P.ne_ends (hf h)⟩

private lemma mapPieceHom_edgeSet {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G →g H) (hf : Function.Injective f) (P : PathPiece G) :
    (mapPieceHom f hf P).walk.toSubgraph.edgeSet = Sym2.map f '' P.walk.toSubgraph.edgeSet := by
  ext e
  simp only [mapPieceHom, Walk.mem_edges_toSubgraph, Walk.edges_map, List.mem_map, Set.mem_image]

private lemma pairwiseEdgeDisj_mapPieceHom {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G →g H) (hf : Function.Injective f) {L : List (PathPiece G)}
    (hpw : PairwiseEdgeDisj L) :
    PairwiseEdgeDisj (L.map (mapPieceHom f hf)) := by
  induction L with
  | nil => exact List.Pairwise.nil
  | cons Q rest ih =>
    unfold PairwiseEdgeDisj at hpw ⊢
    rw [List.map_cons, List.pairwise_cons]
    rw [List.pairwise_cons] at hpw
    refine ⟨fun R hR => ?_, ih hpw.2⟩
    rcases List.mem_map.mp hR with ⟨Q', hQ', rfl⟩
    rw [Set.disjoint_left]; intro s hs1 hs2
    rw [mapPieceHom_edgeSet, Set.mem_image] at hs1 hs2
    rcases hs1 with ⟨s1, hs1m, hs1e⟩; rcases hs2 with ⟨s2, hs2m, hs2e⟩
    have hs_eq : s1 = s2 := Sym2.map.injective hf (hs1e.trans hs2e.symm)
    exact Set.disjoint_left.mp (hpw.1 Q' hQ') hs1m (hs_eq ▸ hs2m)

private lemma endCount_mapPieceHom_ofLE {W : Type*} [DecidableEq W]
    {G H : SimpleGraph W} (hle : G ≤ H) (L : List (PathPiece G)) (v : W) :
    endCount (L.map (mapPieceHom (SimpleGraph.Hom.ofLE hle) (fun _ _ h => h))) v = endCount L v := by
  induction L with
  | nil => rfl
  | cons Q t ih =>
    simp only [List.map_cons, endCount, List.countP_cons, mapPieceHom, SimpleGraph.Hom.ofLE] at ih ⊢
    rw [ih]; rfl

private lemma endCount_mapPieceHom_equiv {V W : Type*} [DecidableEq V] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W}
    (iso : G ≃g H) (L : List (PathPiece G)) (w : W) :
    endCount (L.map (mapPieceHom iso.toHom iso.injective)) w = endCount L (iso.symm w) := by
  induction L with
  | nil => rfl
  | cons Q t ih =>
    simp only [List.map_cons, endCount, List.countP_cons, mapPieceHom] at ih ⊢
    have h1 : (w = iso.toHom Q.fst ∨ w = iso.toHom Q.snd) ↔ (iso.symm w = Q.fst ∨ iso.symm w = Q.snd) := by
      constructor
      · rintro (h | h)
        · left; rw [h]; simp
        · right; rw [h]; simp
      · rintro (h | h)
        · left; rw [← h]; simp
        · right; rw [← h]; simp
    simp only [h1]
    exact congrArg (· + if decide (iso.symm w = Q.fst ∨ iso.symm w = Q.snd) = true then 1 else 0) ih

private lemma prepend_edge_clean_hc {W : Type*} [Fintype W] [DecidableEq W]
    {G : SimpleGraph W} [DecidableRel G.Adj] {x y : W} (hxy : G.Adj x y)
    (hx_ev : Even (G.degree x)) (hy_ev : Even (G.degree y))
    [DecidableRel (delEdges G {s(x, y)}).Adj]
    {L_H : List (PathPiece (delEdges G {s(x, y)}))}
    (hclean_H : IsCleanDecomp (delEdges G {s(x, y)}) L_H) :
    ∃ L : List (PathPiece G), IsCleanDecomp G L ∧
      ∀ v : W, v ≠ x → v ≠ y → endCount L v = endCount L_H v := by
  let H := delEdges G {s(x, y)}
  have hle : H ≤ G := delEdges_le G {s(x, y)}
  let f : H →g G := SimpleGraph.Hom.ofLE hle
  have hf_inj : Function.Injective f := fun _ _ h => h
  obtain ⟨hdx, hdy, hdo⟩ := degree_delSingle_hc G hxy
  change H.degree x + 1 = G.degree x at hdx
  change H.degree y + 1 = G.degree y at hdy
  change ∀ z : W, z ≠ x → z ≠ y → H.degree z = G.degree z at hdo
  let P0 : PathPiece G := ⟨x, y, Walk.cons hxy Walk.nil, by simp [Walk.cons_isPath_iff, hxy.ne], hxy.ne⟩
  let L_map : List (PathPiece G) := L_H.map (mapPieceHom f hf_inj)
  let L : List (PathPiece G) := P0 :: L_map
  have hP0_E : P0.walk.toSubgraph.edgeSet = {s(x, y)} := by
    ext e; simp [P0]
  have hmap_E : ∀ Q : PathPiece H, (mapPieceHom f hf_inj Q).walk.toSubgraph.edgeSet = Q.walk.toSubgraph.edgeSet := by
    intro Q; rw [mapPieceHom_edgeSet]
    have : Sym2.map f = id := by ext e; induction e using Sym2.ind with | _ a b => rfl
    rw [this, Set.image_id]
  have hLmap_E : edgeUnion L_map = H.edgeSet := by
    rw [← hclean_H.1.2]
    ext e; simp only [L_map, edgeUnion, Set.mem_iUnion, exists_prop, List.mem_map]
    constructor
    · rintro ⟨_, ⟨Q, hQ, rfl⟩, he⟩; exact ⟨Q, hQ, hmap_E Q ▸ he⟩
    · rintro ⟨Q, hQ, he⟩; exact ⟨mapPieceHom f hf_inj Q, ⟨Q, hQ, rfl⟩, (hmap_E Q).symm ▸ he⟩
  have hdisj_P0 : ∀ Q ∈ L_map, Disjoint P0.walk.toSubgraph.edgeSet Q.walk.toSubgraph.edgeSet := by
    intro Q hQ; rw [hP0_E, Set.disjoint_singleton_left]
    intro hmem
    have h1 : s(x, y) ∈ edgeUnion L_map := Set.mem_iUnion₂.mpr ⟨Q, hQ, hmem⟩
    rw [hLmap_E] at h1
    exact h1.2 (Set.mem_singleton _)
  have hdisj_map : PairwiseEdgeDisj L_map := pairwiseEdgeDisj_mapPieceHom f hf_inj hclean_H.1.1
  have hdisj : PairwiseEdgeDisj L := List.Pairwise.cons hdisj_P0 hdisj_map
  have hunion : edgeUnion L = G.edgeSet := by
    ext e; induction e using Sym2.ind with | _ u v =>
    simp only [L, edgeUnion, List.mem_cons, Set.mem_iUnion, exists_prop, mem_edgeSet]
    constructor
    · rintro ⟨Q, rfl | hQ, he⟩
      · rw [hP0_E, Set.mem_singleton_iff] at he
        rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hxy
        · exact hxy.symm
      · have h1 : s(u, v) ∈ edgeUnion L_map := Set.mem_iUnion₂.mpr ⟨Q, hQ, he⟩
        rw [hLmap_E] at h1; exact hle h1
    · intro huv
      by_cases hxy_e : s(u, v) = s(x, y)
      · exact ⟨P0, Or.inl rfl, hP0_E.symm ▸ hxy_e⟩
      · have hH : s(u, v) ∈ H.edgeSet := ⟨huv, hxy_e⟩
        rw [← hLmap_E] at hH
        rcases Set.mem_iUnion₂.mp hH with ⟨Q, hQ, hQe⟩
        exact ⟨Q, Or.inr hQ, hQe⟩
  have hmap_ec : ∀ v : W, endCount L_map v = endCount L_H v := endCount_mapPieceHom_ofLE hle L_H
  have hec_L : ∀ v : W, endCount L v = (if v = x ∨ v = y then 1 else 0) + endCount L_H v := by
    intro v
    have hm := hmap_ec v
    simp only [L, endCount, List.countP_cons, P0]
    simp only [endCount] at hm
    rw [hm]
    by_cases h : v = x ∨ v = y <;> simp [h, add_comm]
  refine ⟨L, ⟨⟨hdisj, hunion⟩, ?_, ?_⟩, ?_⟩
  · intro v hodd
    have hvx : v ≠ x := fun h => by subst h; exact Nat.not_even_iff_odd.mpr hodd hx_ev
    have hvy : v ≠ y := fun h => by subst h; exact Nat.not_even_iff_odd.mpr hodd hy_ev
    rw [hec_L v, if_neg (by tauto), zero_add]
    exact hclean_H.2.1 v (by rw [hdo v hvx hvy]; exact hodd)
  · intro v hev
    have hpos_x : 0 < G.degree x := by
      rw [← G.card_neighborFinset_eq_degree]
      exact Finset.card_pos.mpr ⟨y, (mem_neighborFinset G x y).mpr hxy⟩
    have hpos_y : 0 < G.degree y := by
      rw [← G.card_neighborFinset_eq_degree]
      exact Finset.card_pos.mpr ⟨x, (mem_neighborFinset G y x).mpr hxy.symm⟩
    by_cases hvx : v = x
    · subst v
      have hoddH : Odd (H.degree x) := by rcases hx_ev with ⟨k, hk⟩; exact ⟨k - 1, by omega⟩
      rw [hec_L x, if_pos (Or.inl rfl), hclean_H.2.1 x hoddH]; exact Or.inr rfl
    · by_cases hvy : v = y
      · subst v
        have hoddH : Odd (H.degree y) := by rcases hy_ev with ⟨k, hk⟩; exact ⟨k - 1, by omega⟩
        rw [hec_L y, if_pos (Or.inr rfl), hclean_H.2.1 y hoddH]; exact Or.inr rfl
      · rw [hec_L v, if_neg (by tauto), zero_add]
        exact hclean_H.2.2 v (by rw [hdo v hvx hvy]; exact hev)
  · intro v hvx hvy; rw [hec_L v, if_neg (by tauto), zero_add]

private lemma isEvenForest_of_star_hc {W : Type*} [Fintype W] [DecidableEq W]
    {G : SimpleGraph W} [DecidableRel G.Adj] {a b c d : W}
    (hVE : C1OrderedEvenMatching.evenVerts G = {a, b, c, d})
    (hbc : ¬ G.Adj b c) (hbd : ¬ G.Adj b d) (hcd : ¬ G.Adj c d) :
    IsEvenForest G := by
  have hedge_a : ∀ u v : W, (evenSubgraph G).Adj u v → u = a ∨ v = a := by
    intro u v huv
    have hu : u ∈ ({a, b, c, d} : Finset W) := hVE ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ u, huv.2.1⟩
    have hv : v ∈ ({a, b, c, d} : Finset W) := hVE ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ v, huv.2.2⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
    rcases hu with rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · rcases hv with rfl | rfl | rfl | rfl
      · exact Or.inr rfl
      · exact absurd huv.1 (G.loopless.irrefl _)
      · exact absurd huv.1 hbc
      · exact absurd huv.1 hbd
    · rcases hv with rfl | rfl | rfl | rfl
      · exact Or.inr rfl
      · exact absurd huv.1.symm hbc
      · exact absurd huv.1 (G.loopless.irrefl _)
      · exact absurd huv.1 hcd
    · rcases hv with rfl | rfl | rfl | rfl
      · exact Or.inr rfl
      · exact absurd huv.1.symm hbd
      · exact absurd huv.1.symm hcd
      · exact absurd huv.1 (G.loopless.irrefl _)
  intro v p hp
  have hge3 : 3 ≤ p.length := hp.three_le_length
  have hadj01 := p.adj_getVert_succ (show 0 < p.length by omega)
  have hadj12 := p.adj_getVert_succ (show 1 < p.length by omega)
  have hadj23 := p.adj_getVert_succ (show 2 < p.length by omega)
  have hnd := hp.support_nodup
  have htail_get : ∀ i : ℕ, (hi : i < p.length) →
      p.support.tail[i]'(by rw [List.length_tail, Walk.length_support]; omega) = p.getVert (i + 1) := by
    intro i hi; rw [List.getElem_tail, Walk.getVert_eq_support_getElem p (by omega)]
  have hne_get : ∀ i j : ℕ, i < p.length → j < p.length → i ≠ j → p.getVert (i + 1) ≠ p.getVert (j + 1) := by
    intro i j hi hj hij heqv
    have hlt1 : i < p.support.tail.length := by rw [List.length_tail, Walk.length_support]; omega
    have hlt2 : j < p.support.tail.length := by rw [List.length_tail, Walk.length_support]; omega
    exact hij (Fin.mk.inj ((List.nodup_iff_injective_getElem.mp hnd) (a₁ := ⟨i, hlt1⟩) (a₂ := ⟨j, hlt2⟩)
      (by simpa only [htail_get i hi, htail_get j hj] using heqv)))
  have hget0 : p.getVert 0 = p.getVert p.length := by rw [Walk.getVert_zero, Walk.getVert_length]
  rcases hedge_a _ _ hadj01 with h0 | h1
  · have h1ne : p.getVert 1 ≠ a := fun h => hadj01.1.ne (h0.trans h.symm)
    rcases hedge_a _ _ hadj12 with h1' | h2'
    · exact h1ne h1'
    · exact hne_get 1 (p.length - 1) (by omega) (by omega) (by omega)
        (by simpa [show p.length - 1 + 1 = p.length by omega] using h2'.trans (h0.symm.trans hget0))
  · have h2ne : p.getVert 2 ≠ a := fun h => hadj12.1.ne (h1.trans h.symm)
    rcases hedge_a _ _ hadj23 with h2' | h3
    · exact h2ne h2'
    · by_cases hlen3 : p.length = 3
      · exact hadj01.1.ne ((hlen3 ▸ hget0).trans (h1.trans h3.symm).symm)
      · exact hne_get 0 2 (by omega) (by omega) (by omega) (h1.trans h3.symm)

/-- **Universal Connected Even-Order `|V_E(G)| ≤ 4` `HalfClean` Theorem (ALL `n`, ALL `Δ`!):**
Every connected even-order graph `G` with `|V_E(G)| ≤ 4` satisfies `HalfClean G`. -/
theorem halfClean_of_connected_even_g_le_four {W : Type*} [Fintype W] [DecidableEq W]
    (G : SimpleGraph W) [DecidableRel G.Adj]
    (hconn : G.Connected) (heven : Even (Fintype.card W))
    (hle4 : (C1OrderedEvenMatching.evenVerts G).card ≤ 4) :
    HalfClean G := by
  classical
  by_cases hle2 : (C1OrderedEvenMatching.evenVerts G).card ≤ 2
  · exact halfClean_of_evenVerts_card_le_two G hle2
  -- Even `|W|` ⇒ `|V_E(G)|` is even (`4`)!
  have hodd_ev : Even (Finset.univ.filter (fun v : W => Odd (G.degree v))).card :=
    Erdos583.C3H2BookProofs7And8.even_card_oddVerts G
  have hpart : (Finset.univ.filter (fun v : W => Odd (G.degree v))).card +
      (C1OrderedEvenMatching.evenVerts G).card = Fintype.card W := by
    have hdisj : Disjoint (Finset.univ.filter (fun v : W => Odd (G.degree v)))
        (C1OrderedEvenMatching.evenVerts G) := by
      unfold C1OrderedEvenMatching.evenVerts
      rw [Finset.disjoint_filter]; intro v _ ho he; exact Nat.not_even_iff_odd.mpr ho he
    rw [← Finset.card_union_of_disjoint hdisj]
    have hu : (Finset.univ.filter (fun v : W => Odd (G.degree v))) ∪
        C1OrderedEvenMatching.evenVerts G = Finset.univ := by
      ext v; simp only [Finset.mem_union, C1OrderedEvenMatching.evenVerts, Finset.mem_filter,
        Finset.mem_univ, true_and, iff_true]
      exact (Nat.even_or_odd (G.degree v)).symm
    rw [hu, Finset.card_univ]
  have hg4 : (C1OrderedEvenMatching.evenVerts G).card = 4 := by
    rcases heven with ⟨m, hm⟩; rcases hodd_ev with ⟨k, hk⟩; omega
  have hcard_ge4 : 4 ≤ Fintype.card W := by
    have := Finset.card_le_univ (C1OrderedEvenMatching.evenVerts G); omega
  intro B₀ hB₀_ev
  have hB₀_sub : B₀ ⊆ C1OrderedEvenMatching.evenVerts G := fun u hu =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ u, hB₀_ev u hu⟩
  have hB₀_le4 : B₀.card ≤ 4 := hg4 ▸ Finset.card_le_card hB₀_sub
  by_cases h0 : B₀.card = 0
  · obtain ⟨L, hclean, _⟩ := clean_even_g_le_four_uncond G heven (by omega)
    have hBe : B₀ = ∅ := Finset.card_eq_zero.mp h0
    exact ⟨L, hclean, by simp [hBe]⟩
  by_cases h4 : B₀.card = 4
  · obtain ⟨L, hclean, hlen⟩ := clean_even_g_le_four_uncond G heven (by omega)
    have hS_le2 : 2 * (evenSupport G L).card ≤ 4 :=
      hg4 ▸ two_mul_evenSupport_le_of_clean_len heven hclean hlen
    have hinter : (B₀ ∩ evenSupport G L).card ≤ (evenSupport G L).card :=
      Finset.card_le_card Finset.inter_subset_right
    exact ⟨L, hclean, by omega⟩
  by_cases h1 : B₀.card = 1
  · obtain ⟨a, hB₀_eq⟩ := Finset.card_eq_one.mp h1
    have haE : a ∈ C1OrderedEvenMatching.evenVerts G := hB₀_sub (hB₀_eq ▸ Finset.mem_singleton_self a)
    set R3 := (C1OrderedEvenMatching.evenVerts G).erase a
    have hR3_card : R3.card = 3 := by rw [Finset.card_erase_of_mem haE, hg4]
    obtain ⟨b, c, d, hbc, hbd, hcd, hR3_eq⟩ := Finset.card_eq_three.mp hR3_card
    have hVE4 : C1OrderedEvenMatching.evenVerts G = {a, b, c, d} := by
      rw [← Finset.insert_erase haE]; exact congrArg (insert a) hR3_eq
    by_cases hedge : G.Adj b c ∨ G.Adj b d ∨ G.Adj c d
    · have hab_ne : a ≠ b := (Finset.mem_erase.mp (hR3_eq.symm ▸ (by simp : b ∈ ({b, c, d} : Finset W)))).1.symm
      have hac_ne : a ≠ c := (Finset.mem_erase.mp (hR3_eq.symm ▸ (by simp : c ∈ ({b, c, d} : Finset W)))).1.symm
      have had_ne : a ≠ d := (Finset.mem_erase.mp (hR3_eq.symm ▸ (by simp : d ∈ ({b, c, d} : Finset W)))).1.symm
      obtain ⟨p, q, r, hpq, hpa, hqa, hra, hpr, hqr, hperm⟩ :
          ∃ p q r : W, G.Adj p q ∧ p ≠ a ∧ q ≠ a ∧ r ≠ a ∧ p ≠ r ∧ q ≠ r ∧
            C1OrderedEvenMatching.evenVerts G = {a, p, q, r} := by
        rcases hedge with h | h | h
        · exact ⟨b, c, d, h, hab_ne.symm, hac_ne.symm, had_ne.symm, hbd, hcd, hVE4⟩
        · exact ⟨b, d, c, h, hab_ne.symm, had_ne.symm, hac_ne.symm, hbc, hcd.symm, by rw [hVE4]; ext u; simp [or_comm]⟩
        · exact ⟨c, d, b, h, hac_ne.symm, had_ne.symm, hab_ne.symm, hbc.symm, hbd.symm, by rw [hVE4]; ext u; simp [or_comm, or_left_comm]⟩
      have hp_ev : Even (G.degree p) := (Finset.mem_filter.mp (show p ∈ C1OrderedEvenMatching.evenVerts G by rw [hperm]; simp)).2
      have hq_ev : Even (G.degree q) := (Finset.mem_filter.mp (show q ∈ C1OrderedEvenMatching.evenVerts G by rw [hperm]; simp)).2
      set H := delEdges G {s(p, q)}
      obtain ⟨hdp, hdq, hdo⟩ := degree_delSingle_hc G hpq
      change H.degree p + 1 = G.degree p at hdp; change H.degree q + 1 = G.degree q at hdq
      change ∀ w : W, w ≠ p → w ≠ q → H.degree w = G.degree w at hdo
      have hVE_H : C1OrderedEvenMatching.evenVerts H = {r, a} := by
        ext w; simp only [C1OrderedEvenMatching.evenVerts, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
        by_cases hwp : w = p
        · subst w; have : ¬ Even (H.degree p) := by rcases hp_ev with ⟨k, hk⟩; intro ⟨m, hm⟩; omega
          simp [this, hpr, hpa]
        · by_cases hwq : w = q
          · subst w; have : ¬ Even (H.degree q) := by rcases hq_ev with ⟨k, hk⟩; intro ⟨m, hm⟩; omega
            simp [this, hqr, hqa]
          · rw [hdo w hwp hwq]
            have hm : Even (G.degree w) ↔ w ∈ ({a, p, q, r} : Finset W) := by
              rw [← hperm]; simp [C1OrderedEvenMatching.evenVerts]
            rw [hm]; simp [hwp, hwq, or_comm]
      have hr_pos : 0 < H.degree r := by
        rw [hdo r hpr.symm hqr.symm]
        exact pos_deg_of_connected hconn (by omega) r
      obtain ⟨L_H, hclean_H, _, _, heca_H⟩ := clean_even_g_two_choose_two H heven hra hVE_H hr_pos
      obtain ⟨L, hclean, hec_eq⟩ := prepend_edge_clean_hc hpq hp_ev hq_ev hclean_H
      refine ⟨L, hclean, ?_⟩
      have hemp : B₀ ∩ evenSupport G L = ∅ := by
        rw [hB₀_eq, Finset.eq_empty_iff_forall_notMem]; intro w hw
        rcases Finset.mem_inter.mp hw with ⟨hwa, hwS⟩
        rw [Finset.mem_singleton] at hwa; subst w
        have h2 := (mem_evenSupport.mp hwS).2; rw [hec_eq a hpa.symm hqa.symm, heca_H] at h2; omega
      rw [hemp, Finset.card_empty]; omega
    · push Not at hedge
      have hfor : IsEvenForest G := isEvenForest_of_star_hc hVE4 hedge.1 hedge.2.1 hedge.2.2
      exact halfClean_of_evenForest G hfor B₀ hB₀_ev
  · -- `B₀.card ∈ {2, 3}`: pick `v ∈ V_E \ B₀` and invoke `clean_even_g4_at_v_of_connected`!
    have hcomp_pos : 0 < (C1OrderedEvenMatching.evenVerts G \ B₀).card := by
      rw [Finset.card_sdiff_of_subset hB₀_sub, hg4]; omega
    obtain ⟨v, hv_diff⟩ := Finset.card_pos.mp hcomp_pos
    have hvE : v ∈ C1OrderedEvenMatching.evenVerts G := (Finset.mem_sdiff.mp hv_diff).1
    have hv_notB : v ∉ B₀ := (Finset.mem_sdiff.mp hv_diff).2
    have her3 : ((C1OrderedEvenMatching.evenVerts G).erase v).card = 3 := by
      rw [Finset.card_erase_of_mem hvE, hg4]
    obtain ⟨x, y, z, hxy, hxz, hyz, her_eq⟩ := Finset.card_eq_three.mp her3
    have hVE_eq : C1OrderedEvenMatching.evenVerts G = {v, x, y, z} := by
      rw [← Finset.insert_erase hvE]; exact congrArg (insert v) her_eq
    have hvx : v ≠ x := (Finset.mem_erase.mp (her_eq.symm ▸ (by simp : x ∈ ({x, y, z} : Finset W)))).1.symm
    have hvy : v ≠ y := (Finset.mem_erase.mp (her_eq.symm ▸ (by simp : y ∈ ({x, y, z} : Finset W)))).1.symm
    have hvz : v ≠ z := (Finset.mem_erase.mp (her_eq.symm ▸ (by simp : z ∈ ({x, y, z} : Finset W)))).1.symm
    obtain ⟨L, hclean, hlen, hecv⟩ :=
      clean_even_g4_at_v_of_connected G heven hconn hvx hvy hvz hxy hxz hyz hVE_eq
    have hS_le2 : 2 * (evenSupport G L).card ≤ 4 :=
      hg4 ▸ two_mul_evenSupport_le_of_clean_len heven hclean hlen
    have hvS : v ∈ evenSupport G L := mem_evenSupport.mpr ⟨(Finset.mem_filter.mp hvE).2, hecv⟩
    have hsub : B₀ ∩ evenSupport G L ⊆ (evenSupport G L).erase v := fun w hw =>
      Finset.mem_erase.mpr ⟨fun h => hv_notB (h ▸ (Finset.mem_inter.mp hw).1), (Finset.mem_inter.mp hw).2⟩
    have hcard_le : (B₀ ∩ evenSupport G L).card ≤ (evenSupport G L).card - 1 := by
      have hle := Finset.card_le_card hsub; rw [Finset.card_erase_of_mem hvS] at hle; exact hle
    exact ⟨L, hclean, by omega⟩

/- ## 2. `HalfClean` for 6-Regular 8-Vertex Graphs (`K_8 - M_4`) & ALL 2-Connected 8-Vertex Graphs -/

/-- Canonical 6-regular 8-vertex graph (`K_8 - M_4` with non-adjacent pairs `{0,1}, {2,3}, {4,5}, {6,7}`). -/
private def cpFin8 : SimpleGraph (Fin 8) where
  Adj i j := i ≠ j ∧ i.val / 2 ≠ j.val / 2
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private instance : DecidableRel cpFin8.Adj := fun i j =>
  inferInstanceAs (Decidable (i ≠ j ∧ i.val / 2 ≠ j.val / 2))

private def cpFin8Paths : List (List (Fin 8)) :=
  [[0, 3, 1, 4, 6, 2],
   [2, 5, 7, 0, 6, 3, 4],
   [4, 2, 0, 5, 3, 7, 1, 6],
   [6, 5, 1, 2, 7, 4, 0]]

private def pathListEdges (l : List (Fin 8)) : List (Sym2 (Fin 8)) :=
  match l with
  | [] => []
  | [_] => []
  | a :: b :: rest => s(a, b) :: pathListEdges (b :: rest)

private def pathListAdj : List (Fin 8) → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => decide (cpFin8.Adj a b) && pathListAdj (b :: rest)

private def cpFin8_valid_b : Bool :=
  cpFin8Paths.all (fun p => p.length ≥ 2 && p.Nodup && pathListAdj p) &&
  (cpFin8Paths.flatMap pathListEdges).Nodup &&
  (List.finRange 8).all (fun u => (List.finRange 8).all (fun v =>
    !decide (cpFin8.Adj u v) || (cpFin8Paths.flatMap pathListEdges).contains s(u, v)))

private lemma cpFin8_valid_true : cpFin8_valid_b = true := by decide

private def buildWalkFin8 : (l : List (Fin 8)) → (h : pathListAdj l = true) →
    (hne : l ≠ []) → cpFin8.Walk (l.head hne) (l.getLast hne)
  | [_], _, _ => Walk.nil
  | a :: b :: rest, h, _ =>
    have h1 : decide (cpFin8.Adj a b) = true := (Bool.and_eq_true _ _).mp h |>.1
    have h2 : pathListAdj (b :: rest) = true := (Bool.and_eq_true _ _).mp h |>.2
    Walk.cons (of_decide_eq_true h1) (buildWalkFin8 (b :: rest) h2 (List.cons_ne_nil b rest))

private lemma buildWalkFin8_support : ∀ (l : List (Fin 8))
    (h : pathListAdj l = true) (hne : l ≠ []), (buildWalkFin8 l h hne).support = l
  | [a], _, _ => rfl
  | a :: b :: rest, h, _ => by
    change a :: (buildWalkFin8 (b :: rest) _ _).support = a :: b :: rest
    rw [buildWalkFin8_support]

private lemma buildWalkFin8_edges : ∀ (l : List (Fin 8))
    (h : pathListAdj l = true) (hne : l ≠ []), (buildWalkFin8 l h hne).edges = pathListEdges l
  | [a], _, _ => rfl
  | a :: b :: rest, h, _ => by
    change s(a, b) :: (buildWalkFin8 (b :: rest) _ _).edges = s(a, b) :: pathListEdges (b :: rest)
    rw [buildWalkFin8_edges]

private lemma list_head_ne_getLast_of_nodup {α : Type*} :
    ∀ (p : List α) (hne : p ≠ []), 2 ≤ p.length → p.Nodup → p.head hne ≠ p.getLast hne
  | [], hne, _, _ => absurd rfl hne
  | [_], _, hlen, _ => by simp at hlen
  | a :: b :: rest, _, _, hnd => by
    rw [List.nodup_cons] at hnd
    simp only [List.head_cons, List.getLast_cons (List.cons_ne_nil b rest)]
    intro heq
    exact hnd.1 (heq ▸ List.getLast_mem (List.cons_ne_nil b rest))

private lemma cpFin8Paths_endCount_eval (i : Fin 8) :
    cpFin8Paths.countP (fun p => decide (i = p.head! ∨ i = p.getLast!)) =
      if i.val % 2 = 0 then 2 else 0 := by
  revert i; decide

private lemma cpFin8_mate_iff (i j : Fin 8) :
    (i ≠ j ∧ i.val / 2 ≠ j.val / 2) ↔
      (i ≠ j ∧ j ≠ ⟨if i.val % 2 = 0 then i.val + 1 else i.val - 1, by split_ifs <;> omega⟩) := by
  revert i j; decide

private lemma cpFin8_clean_decomp :
    ∃ L : List (PathPiece cpFin8), IsCleanDecomp cpFin8 L ∧
      ∀ i : Fin 8, endCount L i = if i.val % 2 = 0 then 2 else 0 := by
  have hv := cpFin8_valid_true
  simp only [cpFin8_valid_b, Bool.and_eq_true] at hv
  rcases hv with ⟨⟨hall_p, hnd_e⟩, hcov⟩
  have hmem_props : ∀ p ∈ cpFin8Paths, p.length ≥ 2 ∧ p.Nodup ∧ pathListAdj p = true := by
    intro p hp
    have h1 := List.all_eq_true.mp hall_p p hp
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
    exact ⟨h1.1.1, h1.1.2, h1.2⟩
  let mkPiece : (p : List (Fin 8)) → p ∈ cpFin8Paths → PathPiece cpFin8 := fun p hp =>
    let hne : p ≠ [] := fun h => by have := (hmem_props p hp).1; rw [h] at this; simp at this
    ⟨p.head hne, p.getLast hne, buildWalkFin8 p (hmem_props p hp).2.2 hne,
      (Walk.isPath_def _).mpr (by rw [buildWalkFin8_support]; exact (hmem_props p hp).2.1),
      list_head_ne_getLast_of_nodup p hne (hmem_props p hp).1 (hmem_props p hp).2.1⟩
  let L : List (PathPiece cpFin8) := cpFin8Paths.pmap mkPiece (fun _ h => h)
  have hL_edges_eq : ∀ (p : List (Fin 8)) (hp : p ∈ cpFin8Paths),
      (mkPiece p hp).walk.edges = pathListEdges p := fun p hp => buildWalkFin8_edges p _ _
  have hdisj : PairwiseEdgeDisj L := by
    have hnd_all : (cpFin8Paths.flatMap pathListEdges).Nodup := of_decide_eq_true (by simpa using hnd_e)
    have hpw : cpFin8Paths.Pairwise (fun p₁ p₂ => List.Disjoint (pathListEdges p₁) (pathListEdges p₂)) :=
      (List.nodup_flatMap.mp hnd_all).2
    have haux : ∀ (l : List (List (Fin 8))) (hl : ∀ p ∈ l, p ∈ cpFin8Paths),
        l.Pairwise (fun p₁ p₂ => List.Disjoint (pathListEdges p₁) (pathListEdges p₂)) →
        PairwiseEdgeDisj (l.pmap mkPiece hl) := by
      intro l hl hp
      induction l with
      | nil => exact List.Pairwise.nil
      | cons a t ih =>
        rw [List.pmap_cons]
        rw [List.pairwise_cons] at hp
        refine List.Pairwise.cons ?_ (ih (fun p h => hl p (List.mem_cons_of_mem a h)) hp.2)
        intro Q hQ
        rcases List.mem_pmap.mp hQ with ⟨b, hb, rfl⟩
        rw [Set.disjoint_left]; intro e he1 he2
        rw [Walk.mem_edges_toSubgraph, hL_edges_eq a (hl a List.mem_cons_self)] at he1
        rw [Walk.mem_edges_toSubgraph, hL_edges_eq b (hl b (List.mem_cons_of_mem a hb))] at he2
        exact hp.1 b hb he1 he2
    exact haux cpFin8Paths (fun _ h => h) hpw
  have hunion : edgeUnion L = cpFin8.edgeSet := by
    ext e
    induction e using Sym2.ind with | _ u v =>
    simp only [edgeUnion, Set.mem_iUnion, exists_prop, SimpleGraph.mem_edgeSet]
    constructor
    · rintro ⟨Q, _, hQe⟩
      exact Q.walk.toSubgraph.edgeSet_subset hQe
    · intro huv
      have h1 := List.all_eq_true.mp (List.all_eq_true.mp hcov u (List.mem_finRange u)) v (List.mem_finRange v)
      simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq,
        List.contains_eq_mem] at h1
      have hmem_flat : s(u, v) ∈ cpFin8Paths.flatMap pathListEdges :=
        h1.resolve_left (fun h => h huv)
      rcases List.mem_flatMap.mp hmem_flat with ⟨p, hp, hpe⟩
      refine ⟨mkPiece p hp, List.mem_pmap.mpr ⟨p, hp, rfl⟩, ?_⟩
      rw [Walk.mem_edges_toSubgraph, hL_edges_eq p hp]
      exact hpe
  have hec_eq : ∀ i : Fin 8, endCount L i = if i.val % 2 = 0 then 2 else 0 := by
    intro i
    rw [← cpFin8Paths_endCount_eval i]
    have haux : ∀ (l : List (List (Fin 8))) (hl : ∀ p ∈ l, p ∈ cpFin8Paths),
        endCount (l.pmap mkPiece hl) i = l.countP (fun p => decide (i = p.head! ∨ i = p.getLast!)) := by
      intro l hl
      induction l with
      | nil => rfl
      | cons p t ih =>
        rw [List.pmap_cons, endCount, List.countP_cons, List.countP_cons]
        have hp_ne : p ≠ [] := fun h => by have := (hmem_props p (hl p List.mem_cons_self)).1; rw [h] at this; simp at this
        have hhd : (mkPiece p (hl p List.mem_cons_self)).fst = p.head! := by
          change p.head hp_ne = p.head!
          cases p with
          | nil => exact absurd rfl hp_ne
          | cons _ _ => rfl
        have hlt : (mkPiece p (hl p List.mem_cons_self)).snd = p.getLast! := by
          change p.getLast hp_ne = p.getLast!
          cases p with
          | nil => exact absurd rfl hp_ne
          | cons a r => simp [List.getLast!_eq_getLast?_getD, List.getLast?_eq_some_getLast]
        rw [hhd, hlt]
        exact congrArg (· + _) (ih (fun q hq => hl q (List.mem_cons_of_mem p hq)))
    exact haux cpFin8Paths (fun _ h => h)
  have hdeg6 : ∀ i : Fin 8, cpFin8.degree i = 6 := by
    intro i; fin_cases i <;> dsimp only <;> decide
  refine ⟨L, ⟨⟨hdisj, hunion⟩, ?_, ?_⟩, hec_eq⟩
  · intro i hodd
    have h6 := hdeg6 i; rcases hodd with ⟨k, hk⟩; omega
  · intro i _
    rw [hec_eq i]; split_ifs <;> [exact Or.inr rfl; exact Or.inl rfl]

private lemma unique_nonAdj_of_deg6_hc {W : Type*} [Fintype W] [DecidableEq W]
    {G : SimpleGraph W} [DecidableRel G.Adj] (hcard : Fintype.card W = 8)
    {u : W} (hdu : G.degree u = 6) : ∃! w : W, w ≠ u ∧ ¬ G.Adj u w := by
  let S := (Finset.univ.erase u) \ G.neighborFinset u
  have hsub : G.neighborFinset u ⊆ Finset.univ.erase u := fun z hz =>
    Finset.mem_erase.mpr ⟨((mem_neighborFinset G u z).mp hz).ne.symm, Finset.mem_univ z⟩
  have hScard : S.card = 1 := by
    rw [Finset.card_sdiff_of_subset hsub, Finset.card_erase_of_mem (Finset.mem_univ u),
      Finset.card_univ, hcard, G.card_neighborFinset_eq_degree, hdu]
  obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hScard
  refine ⟨w, ?_, ?_⟩
  · have hwm : w ∈ S := hw.symm ▸ Finset.mem_singleton_self w
    simp only [S, Finset.mem_sdiff, Finset.mem_erase, Finset.mem_univ, and_true, mem_neighborFinset] at hwm
    exact hwm
  · intro z hz
    have hzm : z ∈ S := by
      simp only [S, Finset.mem_sdiff, Finset.mem_erase, Finset.mem_univ, and_true, mem_neighborFinset]
      exact hz
    rw [hw, Finset.mem_singleton] at hzm; exact hzm

/-- **Unconditional `HalfClean` for 6-Regular 8-Vertex Graphs (`K_8 - M_4`):**
Orients each of the 4 non-adjacent pairs `{a_i, b_i}` to avoid `B₀` whenever possible! -/
theorem halfClean_of_six_regular_card_eight {W : Type*} [Fintype W] [DecidableEq W]
    (G : SimpleGraph W) [DecidableRel G.Adj]
    (hcard : Fintype.card W = 8) (h6reg : ∀ v : W, G.degree v = 6) :
    HalfClean G := by
  classical
  -- Mate involution `mate : W → W` (the unique non-neighbor of each vertex).
  let mate : W → W := fun v => Classical.choose (unique_nonAdj_of_deg6_hc hcard (h6reg v))
  have hmate_ne : ∀ v : W, mate v ≠ v := fun v =>
    (Classical.choose_spec (unique_nonAdj_of_deg6_hc hcard (h6reg v))).1.1
  have hmate_na : ∀ v : W, ¬ G.Adj v (mate v) := fun v =>
    (Classical.choose_spec (unique_nonAdj_of_deg6_hc hcard (h6reg v))).1.2
  have hmate_uniq : ∀ v w : W, w ≠ v → ¬ G.Adj v w → w = mate v := fun v w hne hna =>
    (Classical.choose_spec (unique_nonAdj_of_deg6_hc hcard (h6reg v))).2 w ⟨hne, hna⟩
  have hmate_inv : ∀ v : W, mate (mate v) = v := fun v =>
    (hmate_uniq (mate v) v (hmate_ne v).symm (fun h => hmate_na v h.symm)).symm
  have hadj_iff : ∀ u v : W, G.Adj u v ↔ u ≠ v ∧ v ≠ mate u := fun u v => by
    constructor
    · intro huv; exact ⟨huv.ne, fun h => hmate_na u (h ▸ huv)⟩
    · rintro ⟨huv, hvm⟩; by_contra hna; exact hvm (hmate_uniq u v huv.symm hna)
  intro B₀ _
  -- Helper: pick 4 mate-pairs partitioning `Finset.univ`, orienting each pair `{a, b}` so
  -- `a ∈ B₀ → b ∈ B₀`!
  have horient : ∀ u : W, ∃ a b : W, ({a, b} : Finset W) = {u, mate u} ∧ b = mate a ∧ (a ∈ B₀ → b ∈ B₀) := by
    intro u
    by_cases h1 : u ∈ B₀
    · by_cases h2 : mate u ∈ B₀
      · exact ⟨u, mate u, rfl, rfl, fun _ => h2⟩
      · exact ⟨mate u, u, by rw [Finset.pair_comm], (hmate_inv u).symm, fun h => absurd h h2⟩
    · exact ⟨u, mate u, rfl, rfl, fun h => absurd h h1⟩
  have hpick : ∀ S : Finset W, (∀ v ∈ S, mate v ∈ S) → S.Nonempty →
      ∃ a b : W, a ∈ S ∧ b ∈ S ∧ b = mate a ∧ (a ∈ B₀ → b ∈ B₀) := by
    intro S hcl ⟨u, hu⟩
    obtain ⟨a, b, hpair, hbm, hor⟩ := horient u
    have haS : a ∈ S := by
      have : a ∈ ({u, mate u} : Finset W) := hpair ▸ Finset.mem_insert_self a {b}
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with rfl | rfl; exact hu; exact hcl u hu
    have hbS : b ∈ S := hbm ▸ hcl a haS
    exact ⟨a, b, haS, hbS, hbm, hor⟩
  have hcl_er : ∀ (S : Finset W) (a : W), (∀ v ∈ S, mate v ∈ S) →
      ∀ v ∈ (S.erase a).erase (mate a), mate v ∈ (S.erase a).erase (mate a) := by
    intro S a hcl v hv
    simp only [Finset.mem_erase] at hv ⊢
    refine ⟨fun h => hv.2.1 (by rw [← hmate_inv v, h, hmate_inv a]),
      fun h => hv.1 (by rw [← hmate_inv v, h]), hcl v hv.2.2⟩
  -- Pick 4 disjoint oriented pairs `(a0,b0), (a1,b1), (a2,b2), (a3,b3)`!
  have hS0_cl : ∀ v ∈ (Finset.univ : Finset W), mate v ∈ (Finset.univ : Finset W) := fun _ _ => Finset.mem_univ _
  have hS0_c : (Finset.univ : Finset W).card = 8 := by rw [Finset.card_univ, hcard]
  obtain ⟨a0, b0, ha0, hb0, hbm0, hor0⟩ := hpick Finset.univ hS0_cl (Finset.card_pos.mp (by omega))
  set S1 := ((Finset.univ : Finset W).erase a0).erase b0
  have hS1_cl : ∀ v ∈ S1, mate v ∈ S1 := by simpa only [S1, hbm0] using hcl_er Finset.univ a0 hS0_cl
  have hS1_c : S1.card = 6 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hbm0 ▸ hmate_ne a0, hb0⟩),
      Finset.card_erase_of_mem ha0, hS0_c]
  obtain ⟨a1, b1, ha1, hb1, hbm1, hor1⟩ := hpick S1 hS1_cl (Finset.card_pos.mp (by omega))
  set S2 := (S1.erase a1).erase b1
  have hS2_cl : ∀ v ∈ S2, mate v ∈ S2 := by simpa only [S2, hbm1] using hcl_er S1 a1 hS1_cl
  have hS2_c : S2.card = 4 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hbm1 ▸ hmate_ne a1, hb1⟩),
      Finset.card_erase_of_mem ha1, hS1_c]
  obtain ⟨a2, b2, ha2, hb2, hbm2, hor2⟩ := hpick S2 hS2_cl (Finset.card_pos.mp (by omega))
  set S3 := (S2.erase a2).erase b2
  have hS3_cl : ∀ v ∈ S3, mate v ∈ S3 := by simpa only [S3, hbm2] using hcl_er S2 a2 hS2_cl
  have hS3_c : S3.card = 2 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hbm2 ▸ hmate_ne a2, hb2⟩),
      Finset.card_erase_of_mem ha2, hS2_c]
  obtain ⟨a3, b3, ha3, hb3, hbm3, hor3⟩ := hpick S3 hS3_cl (Finset.card_pos.mp (by omega))
  -- Build `f : Fin 8 → W` mapping `2i ↦ a_i, 2i+1 ↦ b_i`!
  let f : Fin 8 → W := ![a0, b0, a1, b1, a2, b2, a3, b3]
  have hS3_sub_S2 : S3 ⊆ S2 := (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
  have hS2_sub_S1 : S2 ⊆ S1 := (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
  have hnot_in_S1 : ∀ x ∈ S1, x ≠ a0 ∧ x ≠ b0 := fun x hx =>
    ⟨(Finset.mem_erase.mp (Finset.mem_of_mem_erase hx)).1, (Finset.mem_erase.mp hx).1⟩
  have hnot_in_S2 : ∀ x ∈ S2, x ≠ a1 ∧ x ≠ b1 := fun x hx =>
    ⟨(Finset.mem_erase.mp (Finset.mem_of_mem_erase hx)).1, (Finset.mem_erase.mp hx).1⟩
  have hnot_in_S3 : ∀ x ∈ S3, x ≠ a2 ∧ x ≠ b2 := fun x hx =>
    ⟨(Finset.mem_erase.mp (Finset.mem_of_mem_erase hx)).1, (Finset.mem_erase.mp hx).1⟩
  have hab0 : a0 ≠ b0 := hbm0 ▸ (hmate_ne a0).symm
  have hab1 : a1 ≠ b1 := hbm1 ▸ (hmate_ne a1).symm
  have hab2 : a2 ≠ b2 := hbm2 ▸ (hmate_ne a2).symm
  have hab3 : a3 ≠ b3 := hbm3 ▸ (hmate_ne a3).symm
  have hnd_list : [a0, b0, a1, b1, a2, b2, a3, b3].Nodup := by
    have h1a := hnot_in_S1 a1 ha1; have h1b := hnot_in_S1 b1 hb1
    have h2a1 := hnot_in_S1 a2 (hS2_sub_S1 ha2); have h2b1 := hnot_in_S1 b2 (hS2_sub_S1 hb2)
    have h2a2 := hnot_in_S2 a2 ha2; have h2b2 := hnot_in_S2 b2 hb2
    have h3a1 := hnot_in_S1 a3 (hS2_sub_S1 (hS3_sub_S2 ha3)); have h3b1 := hnot_in_S1 b3 (hS2_sub_S1 (hS3_sub_S2 hb3))
    have h3a2 := hnot_in_S2 a3 (hS3_sub_S2 ha3); have h3b2 := hnot_in_S2 b3 (hS3_sub_S2 hb3)
    have h3a3 := hnot_in_S3 a3 ha3; have h3b3 := hnot_in_S3 b3 hb3
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true]
    exact ⟨⟨hab0, h1a.1.symm, h1b.1.symm, h2a1.1.symm, h2b1.1.symm, h3a1.1.symm, h3b1.1.symm⟩,
      ⟨h1a.2.symm, h1b.2.symm, h2a1.2.symm, h2b1.2.symm, h3a1.2.symm, h3b1.2.symm⟩,
      ⟨hab1, h2a2.1.symm, h2b2.1.symm, h3a2.1.symm, h3b2.1.symm⟩,
      ⟨h2a2.2.symm, h2b2.2.symm, h3a2.2.symm, h3b2.2.symm⟩,
      ⟨hab2, h3a3.1.symm, h3b3.1.symm⟩, ⟨h3a3.2.symm, h3b3.2.symm⟩, ⟨hab3, not_false⟩⟩
  have hf_get : ∀ i : Fin 8, f i = [a0, b0, a1, b1, a2, b2, a3, b3][i.val] := by
    intro i; fin_cases i <;> rfl
  have hf_inj : Function.Injective f := by
    intro i j hij
    rw [hf_get i, hf_get j] at hij
    exact Fin.ext ((List.nodup_iff_injective_getElem.mp hnd_list) (a₁ := ⟨i.val, i.isLt⟩) (a₂ := ⟨j.val, j.isLt⟩) hij |> Fin.mk.inj)
  let e : Fin 8 ≃ W := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, by simp [hcard]⟩)
  have he_adj : ∀ i j : Fin 8, cpFin8.Adj i j ↔ G.Adj (e i) (e j) := by
    intro i j
    rw [hadj_iff]
    have hmate_f : ∀ k : Fin 8, mate (f k) = f ⟨if k.val % 2 = 0 then k.val + 1 else k.val - 1, by split_ifs <;> omega⟩ := by
      intro k; fin_cases k <;> simp [f, hbm0, hbm1, hbm2, hbm3, hmate_inv]
    simp only [e, Equiv.ofBijective_apply, cpFin8]
    rw [hmate_f i, hf_inj.ne_iff, hf_inj.ne_iff]
    exact cpFin8_mate_iff i j
  let iso : cpFin8 ≃g G := ⟨e, fun {a b} => (he_adj a b).symm⟩
  obtain ⟨L0, hclean0, hec0⟩ := cpFin8_clean_decomp
  let L : List (PathPiece G) := L0.map (mapPieceHom iso.toHom iso.injective)
  have hclean : IsCleanDecomp G L := by
    have hdisj : PairwiseEdgeDisj L := pairwiseEdgeDisj_mapPieceHom iso.toHom iso.injective hclean0.1.1
    have hunion : edgeUnion L = G.edgeSet := by
      ext s; induction s using Sym2.ind with | _ u v =>
      simp only [edgeUnion, Set.mem_iUnion, exists_prop, mem_edgeSet]
      constructor
      · rintro ⟨Q, _, hQs⟩; exact Q.walk.toSubgraph.edgeSet_subset hQs
      · intro huv
        have huv' : cpFin8.Adj (iso.symm u) (iso.symm v) := by
          rw [← iso.map_adj_iff]; simpa using huv
        have hm : s(iso.symm u, iso.symm v) ∈ edgeUnion L0 := hclean0.1.2.symm ▸ huv'
        rcases Set.mem_iUnion₂.mp hm with ⟨Q, hQ, hQs⟩
        refine ⟨mapPieceHom iso.toHom iso.injective Q, List.mem_map.mpr ⟨Q, hQ, rfl⟩, ?_⟩
        rw [mapPieceHom_edgeSet]
        exact ⟨s(iso.symm u, iso.symm v), hQs, by simp [Sym2.map_mk]⟩
    refine ⟨⟨hdisj, hunion⟩, ?_, ?_⟩
    · intro w hodd; have := h6reg w; rcases hodd with ⟨k, hk⟩; omega
    · intro w _; rw [endCount_mapPieceHom_equiv iso L0 w, hec0 (iso.symm w)]; split_ifs <;> [exact Or.inr rfl; exact Or.inl rfl]
  have hec_L_val : ∀ w : W, endCount L w = if (iso.symm w).val % 2 = 0 then 2 else 0 := by
    intro w; rw [endCount_mapPieceHom_equiv iso L0 w, hec0]
  have hmate_B0 : ∀ w ∈ B₀ ∩ evenSupport G L, mate w ∈ B₀ \ evenSupport G L := by
    intro w hw
    rcases Finset.mem_inter.mp hw with ⟨hwB, hwS⟩
    have h2 := (mem_evenSupport.mp hwS).2
    rw [hec_L_val w] at h2
    have hev_idx : (iso.symm w).val % 2 = 0 := by by_contra h; rw [if_neg h] at h2; omega
    have hw_eq : w = f (iso.symm w) := by change w = e (e.symm w); simp
    have hm_in_B : mate w ∈ B₀ ∧ (iso.symm (mate w)).val % 2 = 1 := by
      generalize hk : iso.symm w = k at hev_idx hw_eq
      fin_cases k <;> dsimp only at hev_idx hw_eq <;> try omega
      · have hwa : w = a0 := hw_eq
        rw [hwa, ← hbm0]; refine ⟨hor0 (hwa ▸ hwB), ?_⟩
        have : iso.symm b0 = (1 : Fin 8) := iso.injective (by change e (e.symm b0) = f 1; simp [f])
        rw [this]; decide
      · have hwa : w = a1 := hw_eq
        rw [hwa, ← hbm1]; refine ⟨hor1 (hwa ▸ hwB), ?_⟩
        have : iso.symm b1 = (3 : Fin 8) := iso.injective (by change e (e.symm b1) = f 3; simp [f])
        rw [this]; decide
      · have hwa : w = a2 := hw_eq
        rw [hwa, ← hbm2]; refine ⟨hor2 (hwa ▸ hwB), ?_⟩
        have : iso.symm b2 = (5 : Fin 8) := iso.injective (by change e (e.symm b2) = f 5; simp [f])
        rw [this]; decide
      · have hwa : w = a3 := hw_eq
        rw [hwa, ← hbm3]; refine ⟨hor3 (hwa ▸ hwB), ?_⟩
        have : iso.symm b3 = (7 : Fin 8) := iso.injective (by change e (e.symm b3) = f 7; simp [f])
        rw [this]; decide
    refine Finset.mem_sdiff.mpr ⟨hm_in_B.1, fun hS => ?_⟩
    have h2' := (mem_evenSupport.mp hS).2
    rw [hec_L_val (mate w), if_neg (by omega)] at h2'; omega
  have hcard_le : (B₀ ∩ evenSupport G L).card ≤ (B₀ \ evenSupport G L).card := by
    refine Finset.card_le_card_of_injOn mate (fun w hw => hmate_B0 w hw) (fun u _ v _ huv => ?_)
    rw [← hmate_inv u, ← hmate_inv v, huv]
  have hsplit := Finset.card_inter_add_card_sdiff B₀ (evenSupport G L)
  exact ⟨L, hclean, by omega⟩

/-- **UNCONDITIONAL `HalfClean` for EVERY 2-Connected 8-Vertex Graph (ALL `Δ`, ZERO hypotheses!):** -/
theorem halfClean_of_twoConnected_card_eight {W : Type*} [Fintype W] [DecidableEq W]
    (B : SimpleGraph W) [DecidableRel B.Adj]
    (hcard : Fintype.card W = 8) (h2c : IsTwoConnected B) :
    HalfClean B := by
  classical
  have hodd_ev : Even (Finset.univ.filter (fun v : W => Odd (B.degree v))).card :=
    Erdos583.C3H2BookProofs7And8.even_card_oddVerts B
  have hpart : (Finset.univ.filter (fun v : W => Odd (B.degree v))).card +
      (C1OrderedEvenMatching.evenVerts B).card = 8 := by
    have hdisj : Disjoint (Finset.univ.filter (fun v : W => Odd (B.degree v)))
        (C1OrderedEvenMatching.evenVerts B) := by
      unfold C1OrderedEvenMatching.evenVerts
      rw [Finset.disjoint_filter]; intro v _ ho he; exact Nat.not_even_iff_odd.mpr ho he
    rw [← Finset.card_union_of_disjoint hdisj]
    have hu : (Finset.univ.filter (fun v : W => Odd (B.degree v))) ∪
        C1OrderedEvenMatching.evenVerts B = Finset.univ := by
      ext v; simp only [Finset.mem_union, C1OrderedEvenMatching.evenVerts, Finset.mem_filter,
        Finset.mem_univ, true_and, iff_true]
      exact (Nat.even_or_odd (B.degree v)).symm
    rw [hu, Finset.card_univ, hcard]
  have hcases : (C1OrderedEvenMatching.evenVerts B).card ≤ 4 ∨
      (C1OrderedEvenMatching.evenVerts B).card = 6 ∨
      (C1OrderedEvenMatching.evenVerts B).card = 8 := by
    rcases hodd_ev with ⟨k, hk⟩; omega
  rcases hcases with hle4 | hg6 | hg8
  · exact halfClean_of_connected_even_g_le_four B h2c.2.1 ⟨4, by omega⟩ hle4
  · exact halfClean_of_card_eight_six_even B hcard h2c hg6
  · have hall_ev : ∀ v : W, Even (B.degree v) := by
      have heq : C1OrderedEvenMatching.evenVerts B = Finset.univ :=
        Finset.eq_univ_of_card _ (by rw [hg8, hcard])
      intro v
      have hv : v ∈ C1OrderedEvenMatching.evenVerts B := heq ▸ Finset.mem_univ v
      exact (Finset.mem_filter.mp hv).2
    by_cases h6reg : ∀ v : W, B.degree v = 6
    · exact halfClean_of_six_regular_card_eight B hcard h6reg
    · exact halfClean_of_allEven_card_eight_not_six_reg B hcard h2c hall_ev h6reg

/- ## 3. Universal Cut-Vertex `HalfClean` Gluing (`halfClean_of_cutVertex_halfClean_halfCleanExc`) -/

/-- General path-list gluing at a shared cut-vertex `c`: given two vertex-disjoint-outside-`c`
edge-disjoint lists `M₁, M₂`, performs `k ≤ min (endCount M₁ c) (endCount M₂ c)` concatenations at `c`,
decreasing `endCount` at `c` by `2 * k` and preserving `endCount` at every `v ≠ c`. -/
private lemma glue_disjoint_at_c {W : Type*} [DecidableEq W] {G : SimpleGraph W}
    (c : W) :
    ∀ (k : ℕ) (M₁ M₂ : List (PathPiece G)),
      PairwiseEdgeDisj (M₁ ++ M₂) →
      (∀ P₁ ∈ M₁, ∀ P₂ ∈ M₂, ∀ z ∈ P₁.walk.support, z ∈ P₂.walk.support → z = c) →
      k ≤ endCount M₁ c → k ≤ endCount M₂ c →
      ∃ M : List (PathPiece G),
        PairwiseEdgeDisj M ∧
        edgeUnion M = edgeUnion M₁ ∪ edgeUnion M₂ ∧
        endCount M c + 2 * k = endCount M₁ c + endCount M₂ c ∧
        (∀ v : W, v ≠ c → endCount M v = endCount M₁ v + endCount M₂ v) := by
  intro k
  induction k with
  | zero =>
    intro M₁ M₂ hpw _ _ _
    refine ⟨M₁ ++ M₂, hpw, ?_, ?_, ?_⟩
    · ext e; simp only [edgeUnion, Set.mem_union, Set.mem_iUnion, exists_prop, List.mem_append]
      constructor
      · rintro ⟨Q, hQ | hQ, he⟩
        · exact Or.inl ⟨Q, hQ, he⟩
        · exact Or.inr ⟨Q, hQ, he⟩
      · rintro (⟨Q, hQ, he⟩ | ⟨Q, hQ, he⟩)
        · exact ⟨Q, Or.inl hQ, he⟩
        · exact ⟨Q, Or.inr hQ, he⟩
    · rw [mul_zero, add_zero, endCount, List.countP_append]; rfl
    · intro v _; rw [endCount, List.countP_append]; rfl
  | succ k ih =>
    intro M₁ M₂ hpw hinter hk1 hk2
    -- Extract a piece `P₁ ∈ M₁` with `c` as an endpoint and a piece `P₂ ∈ M₂` with `c` as an endpoint!
    have hex1 : ∃ P₁ ∈ M₁, P₁.fst = c ∨ P₁.snd = c := by
      have hpos : 0 < List.countP (fun P => decide (c = P.fst ∨ c = P.snd)) M₁ := by
        change 0 < endCount M₁ c; omega
      obtain ⟨P₁, hP1, hpred⟩ := List.countP_pos_iff.mp hpos
      exact ⟨P₁, hP1, by simpa [eq_comm] using of_decide_eq_true hpred⟩
    have hex2 : ∃ P₂ ∈ M₂, P₂.fst = c ∨ P₂.snd = c := by
      have hpos : 0 < List.countP (fun P => decide (c = P.fst ∨ c = P.snd)) M₂ := by
        change 0 < endCount M₂ c; omega
      obtain ⟨P₂, hP2, hpred⟩ := List.countP_pos_iff.mp hpos
      exact ⟨P₂, hP2, by simpa [eq_comm] using of_decide_eq_true hpred⟩
    obtain ⟨P₁, hP1, hP1c⟩ := hex1
    obtain ⟨P₂, hP2, hP2c⟩ := hex2
    obtain ⟨a₁, b₁, hM1_eq⟩ := List.append_of_mem hP1
    obtain ⟨a₂, b₂, hM2_eq⟩ := List.append_of_mem hP2
    let M₁' := a₁ ++ b₁
    let M₂' := a₂ ++ b₂
    have hsub1 : ∀ Q ∈ M₁', Q ∈ M₁ := fun Q hQ => by
      rw [hM1_eq]; rcases List.mem_append.mp hQ with h | h
      · exact List.mem_append_left _ h
      · exact List.mem_append_right _ (List.mem_cons_of_mem _ h)
    have hsub2 : ∀ Q ∈ M₂', Q ∈ M₂ := fun Q hQ => by
      rw [hM2_eq]; rcases List.mem_append.mp hQ with h | h
      · exact List.mem_append_left _ h
      · exact List.mem_append_right _ (List.mem_cons_of_mem _ h)
    -- PairwiseEdgeDisj on `M₁' ++ M₂'` (sublist of `M₁ ++ M₂`) and disjointness of `P₁, P₂` from `M₁' ++ M₂'`!
    have hsublist : (M₁' ++ M₂').Sublist (M₁ ++ M₂) := by
      rw [hM1_eq, hM2_eq]
      exact List.Sublist.append (List.Sublist.append (List.Sublist.refl a₁) (List.sublist_cons_self P₁ b₁))
        (List.Sublist.append (List.Sublist.refl a₂) (List.sublist_cons_self P₂ b₂))
    have hpw' : PairwiseEdgeDisj (M₁' ++ M₂') := hpw.sublist hsublist
    have hdisj_P1 : ∀ Q ∈ M₁' ++ M₂', Disjoint P₁.walk.toSubgraph.edgeSet Q.walk.toSubgraph.edgeSet := by
      have hpw_all : List.Pairwise (fun A B => Disjoint A.walk.toSubgraph.edgeSet B.walk.toSubgraph.edgeSet) (M₁ ++ M₂) := hpw
      rw [hM1_eq, List.append_assoc, List.cons_append, List.pairwise_append] at hpw_all
      have hpw_r := hpw_all.2.1
      rw [List.pairwise_cons] at hpw_r
      intro Q hQ
      rcases List.mem_append.mp hQ with hQ1 | hQ2
      · rcases List.mem_append.mp hQ1 with ha | hb
        · exact (hpw_all.2.2 Q ha P₁ List.mem_cons_self).symm
        · exact hpw_r.1 Q (List.mem_append_left _ hb)
      · exact hpw_r.1 Q (List.mem_append_right _ (hsub2 Q hQ2))
    have hdisj_P2 : ∀ Q ∈ M₁' ++ M₂', Disjoint P₂.walk.toSubgraph.edgeSet Q.walk.toSubgraph.edgeSet := by
      have hpw_all : List.Pairwise (fun A B => Disjoint A.walk.toSubgraph.edgeSet B.walk.toSubgraph.edgeSet) (M₁ ++ M₂) := hpw
      rw [hM2_eq, ← List.append_assoc, List.pairwise_append] at hpw_all
      have hpw_r := hpw_all.2.1
      rw [List.pairwise_cons] at hpw_r
      intro Q hQ
      rcases List.mem_append.mp hQ with hQ1 | hQ2
      · exact (hpw_all.2.2 Q (List.mem_append_left _ (hsub1 Q hQ1)) P₂ List.mem_cons_self).symm
      · rcases List.mem_append.mp hQ2 with ha | hb
        · exact (hpw_all.2.2 Q (List.mem_append_right _ ha) P₂ List.mem_cons_self).symm
        · exact hpw_r.1 Q hb
    -- `endCount` deltas for `M₁'` and `M₂'`
    have hec_split1 : ∀ v : W, endCount M₁ v = (if v = P₁.fst ∨ v = P₁.snd then 1 else 0) + endCount M₁' v := by
      intro v; simp only [endCount, hM1_eq, M₁', List.countP_append, List.countP_cons, decide_eq_true_eq]; omega
    have hec_split2 : ∀ v : W, endCount M₂ v = (if v = P₂.fst ∨ v = P₂.snd then 1 else 0) + endCount M₂' v := by
      intro v; simp only [endCount, hM2_eq, M₂', List.countP_append, List.countP_cons, decide_eq_true_eq]; omega
    have hk1' : k ≤ endCount M₁' c := by
      have h1 := hec_split1 c
      have hpc : c = P₁.fst ∨ c = P₁.snd := by rcases hP1c with h | h <;> [left; right] <;> exact h.symm
      rw [if_pos hpc] at h1; omega
    have hk2' : k ≤ endCount M₂' c := by
      have h2 := hec_split2 c
      have hpc : c = P₂.fst ∨ c = P₂.snd := by rcases hP2c with h | h <;> [left; right] <;> exact h.symm
      rw [if_pos hpc] at h2; omega
    obtain ⟨M', hpwM', hunionM', hecM'_c, hecM'_ne⟩ :=
      ih M₁' M₂' hpw' (fun Q₁ hQ₁ Q₂ hQ₂ => hinter Q₁ (hsub1 Q₁ hQ₁) Q₂ (hsub2 Q₂ hQ₂)) hk1' hk2'
    -- Concatenate `P₁` and `P₂` at `c`!
    let Pcat := concatPiecesAt P₁ P₂ hP1c hP2c (hinter P₁ hP1 P₂ hP2)
    have hPcat_E : Pcat.walk.toSubgraph.edgeSet = P₁.walk.toSubgraph.edgeSet ∪ P₂.walk.toSubgraph.edgeSet :=
      concatPiecesAt_edgeSet P₁ P₂ hP1c hP2c (hinter P₁ hP1 P₂ hP2)
    have hPcat_disj : ∀ Q ∈ M', Disjoint Pcat.walk.toSubgraph.edgeSet Q.walk.toSubgraph.edgeSet := by
      intro Q hQ
      rw [hPcat_E, Set.disjoint_union_left]
      have hQ_sub : Q.walk.toSubgraph.edgeSet ⊆ edgeUnion M₁' ∪ edgeUnion M₂' := by
        rw [← hunionM']; intro e he; exact Set.mem_iUnion₂.mpr ⟨Q, hQ, he⟩
      constructor
      · rw [Set.disjoint_left]; intro e he1 heQ
        rcases hQ_sub heQ with h1 | h2
        · rcases Set.mem_iUnion₂.mp h1 with ⟨R, hR, heR⟩
          exact Set.disjoint_left.mp (hdisj_P1 R (List.mem_append_left _ hR)) he1 heR
        · rcases Set.mem_iUnion₂.mp h2 with ⟨R, hR, heR⟩
          exact Set.disjoint_left.mp (hdisj_P1 R (List.mem_append_right _ hR)) he1 heR
      · rw [Set.disjoint_left]; intro e he2 heQ
        rcases hQ_sub heQ with h1 | h2
        · rcases Set.mem_iUnion₂.mp h1 with ⟨R, hR, heR⟩
          exact Set.disjoint_left.mp (hdisj_P2 R (List.mem_append_left _ hR)) he2 heR
        · rcases Set.mem_iUnion₂.mp h2 with ⟨R, hR, heR⟩
          exact Set.disjoint_left.mp (hdisj_P2 R (List.mem_append_right _ hR)) he2 heR
    refine ⟨Pcat :: M', List.Pairwise.cons hPcat_disj hpwM', ?_, ?_, ?_⟩
    · ext e
      simp only [edgeUnion, List.mem_cons, Set.mem_iUnion, exists_prop, Set.mem_union]
      constructor
      · rintro ⟨Q, rfl | hQ, he⟩
        · rw [hPcat_E] at he; rcases he with h1 | h2
          · exact Or.inl ⟨P₁, hP1, h1⟩
          · exact Or.inr ⟨P₂, hP2, h2⟩
        · have : e ∈ edgeUnion M' := Set.mem_iUnion₂.mpr ⟨Q, hQ, he⟩
          rw [hunionM'] at this
          rcases this with h1 | h2
          · rcases Set.mem_iUnion₂.mp h1 with ⟨R, hR, heR⟩; exact Or.inl ⟨R, hsub1 R hR, heR⟩
          · rcases Set.mem_iUnion₂.mp h2 with ⟨R, hR, heR⟩; exact Or.inr ⟨R, hsub2 R hR, heR⟩
      · rintro (⟨R, hR, he⟩ | ⟨R, hR, he⟩)
        · rw [hM1_eq] at hR
          rcases List.mem_append.mp hR with ha | hcr
          · have hm : e ∈ edgeUnion M' := hunionM'.symm ▸ Or.inl (Set.mem_iUnion₂.mpr ⟨R, List.mem_append_left _ ha, he⟩)
            rcases Set.mem_iUnion₂.mp hm with ⟨Q, hQ, heQ⟩; exact ⟨Q, Or.inr hQ, heQ⟩
          · rcases List.mem_cons.mp hcr with rfl | hb
            · exact ⟨Pcat, Or.inl rfl, hPcat_E.symm ▸ Or.inl he⟩
            · have hm : e ∈ edgeUnion M' := hunionM'.symm ▸ Or.inl (Set.mem_iUnion₂.mpr ⟨R, List.mem_append_right _ hb, he⟩)
              rcases Set.mem_iUnion₂.mp hm with ⟨Q, hQ, heQ⟩; exact ⟨Q, Or.inr hQ, heQ⟩
        · rw [hM2_eq] at hR
          rcases List.mem_append.mp hR with ha | hcr
          · have hm : e ∈ edgeUnion M' := hunionM'.symm ▸ Or.inr (Set.mem_iUnion₂.mpr ⟨R, List.mem_append_left _ ha, he⟩)
            rcases Set.mem_iUnion₂.mp hm with ⟨Q, hQ, heQ⟩; exact ⟨Q, Or.inr hQ, heQ⟩
          · rcases List.mem_cons.mp hcr with rfl | hb
            · exact ⟨Pcat, Or.inl rfl, hPcat_E.symm ▸ Or.inr he⟩
            · have hm : e ∈ edgeUnion M' := hunionM'.symm ▸ Or.inr (Set.mem_iUnion₂.mpr ⟨R, List.mem_append_right _ hb, he⟩)
              rcases Set.mem_iUnion₂.mp hm with ⟨Q, hQ, heQ⟩; exact ⟨Q, Or.inr hQ, heQ⟩
    · have hcontrib := concatPiecesAt_endContrib P₁ P₂ hP1c hP2c (hinter P₁ hP1 P₂ hP2) c
      have hpc1 : c = P₁.fst ∨ c = P₁.snd := by rcases hP1c with h | h <;> [left; right] <;> exact h.symm
      have hpc2 : c = P₂.fst ∨ c = P₂.snd := by rcases hP2c with h | h <;> [left; right] <;> exact h.symm
      have hP1_c : (if P₁.fst = c then 1 else 0) + (if P₁.snd = c then 1 else 0) = 1 := by
        rcases hP1c with h | h
        · rw [if_pos h, if_neg (fun h2 => P₁.ne_ends (h.trans h2.symm))]
        · rw [if_neg (fun h1 => P₁.ne_ends (h1.trans h.symm)), if_pos h]
      have hP2_c : (if P₂.fst = c then 1 else 0) + (if P₂.snd = c then 1 else 0) = 1 := by
        rcases hP2c with h | h
        · rw [if_pos h, if_neg (fun h2 => P₂.ne_ends (h.trans h2.symm))]
        · rw [if_neg (fun h1 => P₂.ne_ends (h1.trans h.symm)), if_pos h]
      have hPcat_nc : ¬ (c = Pcat.fst ∨ c = Pcat.snd) := by
        intro hc
        rw [hP1_c, hP2_c, if_pos rfl] at hcontrib
        rcases hc with h | h
        · rw [if_pos h.symm] at hcontrib; omega
        · rw [if_pos h.symm] at hcontrib; omega
      have hcons : endCount (Pcat :: M') c = endCount M' c := by
        simp only [endCount, List.countP_cons, decide_eq_true_eq, if_neg hPcat_nc, add_zero]
      have hs1 := hec_split1 c; have hs2 := hec_split2 c
      rw [if_pos hpc1] at hs1; rw [if_pos hpc2] at hs2
      omega
    · intro v hvc
      have hcontrib := concatPiecesAt_endContrib P₁ P₂ hP1c hP2c (hinter P₁ hP1 P₂ hP2) v
      rw [if_neg hvc, add_zero] at hcontrib
      have hbit : ∀ Q : PathPiece G, (if Q.fst = v then 1 else 0) + (if Q.snd = v then 1 else 0) =
          if v = Q.fst ∨ v = Q.snd then 1 else 0 := by
        intro Q
        by_cases h1 : Q.fst = v
        · rw [if_pos h1, if_neg (fun h2 => Q.ne_ends (h1.trans h2.symm)), if_pos (Or.inl h1.symm)]
        · by_cases h2 : Q.snd = v
          · rw [if_neg h1, if_pos h2, if_pos (Or.inr h2.symm)]
          · rw [if_neg h1, if_neg h2, if_neg (by rintro (h | h); exact h1 h.symm; exact h2 h.symm)]
      rw [hbit Pcat, hbit P₁, hbit P₂] at hcontrib
      have hcons : endCount (Pcat :: M') v = (if v = Pcat.fst ∨ v = Pcat.snd then 1 else 0) + endCount M' v := by
        simp only [endCount, List.countP_cons, decide_eq_true_eq]; omega
      have hs1 := hec_split1 v; have hs2 := hec_split2 v
      have hm' := hecM'_ne v hvc
      omega

private lemma path_start_incident_le_one {W : Type*} [DecidableEq W] {G : SimpleGraph W}
    {a b : W} (p : G.Walk a b) (hp : p.IsPath) (w₁ w₂ : W)
    (h1 : s(a, w₁) ∈ p.edges) (h2 : s(a, w₂) ∈ p.edges) : w₁ = w₂ := by
  cases p with
  | nil => simp at h1
  | @cons _ v _ hadj q =>
    have hnod := hp.support_nodup
    rw [Walk.support_cons, List.nodup_cons] at hnod
    have ha_not_q : ∀ e ∈ q.edges, a ∉ e := fun e he hae => by
      induction e using Sym2.ind with | _ x y =>
      rcases Sym2.mem_iff.mp hae with rfl | rfl
      · exact hnod.1 (Walk.fst_mem_support_of_mem_edges q he)
      · exact hnod.1 (Walk.snd_mem_support_of_mem_edges q he)
    rw [Walk.edges_cons, List.mem_cons] at h1 h2
    have he1 : s(a, w₁) = s(a, v) := h1.resolve_right (fun hm => ha_not_q _ hm (Sym2.mem_mk_left a w₁))
    have he2 : s(a, w₂) = s(a, v) := h2.resolve_right (fun hm => ha_not_q _ hm (Sym2.mem_mk_left a w₂))
    have hv1 : w₁ = v := by
      rcases Sym2.eq_iff.mp he1 with ⟨_, h⟩ | ⟨h, _⟩
      · exact h
      · exact absurd h.symm hadj.ne.symm
    have hv2 : w₂ = v := by
      rcases Sym2.eq_iff.mp he2 with ⟨_, h⟩ | ⟨h, _⟩
      · exact h
      · exact absurd h.symm hadj.ne.symm
    exact hv1.trans hv2.symm

/-- If `endCount L c < G.degree c` in any path decomposition `L` of `G`, then some piece in `L`
contains `c` strictly internally, and splitting that piece at `c` increases `endCount` at `c`
by `2` while leaving every other vertex's `endCount` unchanged! -/
private lemma split_at_internal_of_ec_lt_deg {W : Type*} [Fintype W] [DecidableEq W]
    {G : SimpleGraph W} [DecidableRel G.Adj]
    {L : List (PathPiece G)} (hdec : IsPathListDecomp G L)
    {c : W} (hlt : endCount L c < G.degree c) :
    ∃ L' : List (PathPiece G),
      IsPathListDecomp G L' ∧
      endCount L' c = endCount L c + 2 ∧
      (∀ v : W, v ≠ c → endCount L' v = endCount L v) := by
  classical
  have hex_int : ∃ Q ∈ L, c ∈ Q.walk.support ∧ c ≠ Q.fst ∧ c ≠ Q.snd := by
    by_contra hnone
    push Not at hnone
    let incQ : PathPiece G → Finset W := fun Q =>
      (G.neighborFinset c).filter (fun w => s(c, w) ∈ Q.walk.toSubgraph.edgeSet)
    have hcov : G.neighborFinset c ⊆ L.foldr (fun Q acc => incQ Q ∪ acc) ∅ := by
      intro w hw
      have hcw : G.Adj c w := (mem_neighborFinset G c w).mp hw
      have hm : s(c, w) ∈ edgeUnion L := hdec.2.symm ▸ hcw
      rcases Set.mem_iUnion₂.mp hm with ⟨Q, hQ, heQ⟩
      have hmem : ∀ l : List (PathPiece G), Q ∈ l → w ∈ incQ Q → w ∈ l.foldr (fun P acc => incQ P ∪ acc) ∅ := by
        intro l hl hwi
        induction l with
        | nil => cases hl
        | cons P t ih =>
          rcases List.mem_cons.mp hl with rfl | ht
          · exact Finset.mem_union_left _ hwi
          · exact Finset.mem_union_right _ (ih ht)
      exact hmem L hQ (Finset.mem_filter.mpr ⟨hw, heQ⟩)
    have hcard_inc : ∀ Q ∈ L, (incQ Q).card ≤ if decide (c = Q.fst ∨ c = Q.snd) then 1 else 0 := by
      intro Q hQ
      by_cases hmem_c : c ∈ Q.walk.support
      · have hend_c : c = Q.fst ∨ c = Q.snd := by
          by_contra hne; push Not at hne; exact hne.2 (hnone Q hQ hmem_c hne.1)
        rw [if_pos (decide_eq_true hend_c)]
        refine Finset.card_le_one.mpr (fun w₁ hw₁ w₂ hw₂ => ?_)
        have he1 : s(c, w₁) ∈ Q.walk.edges := (Walk.mem_edges_toSubgraph Q.walk).mp (Finset.mem_filter.mp hw₁).2
        have he2 : s(c, w₂) ∈ Q.walk.edges := (Walk.mem_edges_toSubgraph Q.walk).mp (Finset.mem_filter.mp hw₂).2
        rcases hend_c with rfl | rfl
        · exact path_start_incident_le_one Q.walk Q.isPath w₁ w₂ he1 he2
        · exact path_start_incident_le_one Q.walk.reverse Q.isPath.reverse w₁ w₂
            (by rw [Walk.edges_reverse, List.mem_reverse]; exact he1)
            (by rw [Walk.edges_reverse, List.mem_reverse]; exact he2)
      · have hne : ¬ (c = Q.fst ∨ c = Q.snd) := by
          rintro (rfl | rfl)
          · exact hmem_c Q.walk.start_mem_support
          · exact hmem_c Q.walk.end_mem_support
        rw [if_neg (by simp [hne])]
        have hemp : incQ Q = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]; intro w hw
          have he : s(c, w) ∈ Q.walk.edges := (Walk.mem_edges_toSubgraph Q.walk).mp (Finset.mem_filter.mp hw).2
          exact hmem_c (Walk.fst_mem_support_of_mem_edges Q.walk he)
        rw [hemp, Finset.card_empty]
    have hfold_le : ∀ l : List (PathPiece G), (∀ Q ∈ l, Q ∈ L) →
        (l.foldr (fun Q acc => incQ Q ∪ acc) ∅).card ≤
          l.countP (fun P => decide (c = P.fst ∨ c = P.snd)) := by
      intro l hl
      induction l with
      | nil => simp
      | cons Q t ih =>
        simp only [List.foldr_cons, List.countP_cons]
        calc (incQ Q ∪ t.foldr (fun Q acc => incQ Q ∪ acc) ∅).card
            ≤ (incQ Q).card + (t.foldr (fun Q acc => incQ Q ∪ acc) ∅).card := Finset.card_union_le _ _
          _ ≤ (if decide (c = Q.fst ∨ c = Q.snd) then 1 else 0) +
                t.countP (fun P => decide (c = P.fst ∨ c = P.snd)) :=
              Nat.add_le_add (hcard_inc Q (hl Q List.mem_cons_self)) (ih (fun P hP => hl P (List.mem_cons_of_mem Q hP)))
          _ = t.countP (fun P => decide (c = P.fst ∨ c = P.snd)) +
                if decide (c = Q.fst ∨ c = Q.snd) then 1 else 0 := add_comm _ _
    have hdeg_le : G.degree c ≤ endCount L c := by
      rw [← G.card_neighborFinset_eq_degree]
      exact (Finset.card_le_card hcov).trans (hfold_le L (fun _ h => h))
    omega
  obtain ⟨Q, hQ, hc_supp, hc_fst, hc_snd⟩ := hex_int
  obtain ⟨a, b, hL_eq⟩ := List.append_of_mem hQ
  obtain ⟨hp1, hp2, hdisj12, hunion12⟩ := path_split_at_vertex Q.walk Q.isPath hc_supp
  let Q₁ : PathPiece G := ⟨Q.fst, c, Q.walk.takeUntil c hc_supp, hp1, hc_fst.symm⟩
  let Q₂ : PathPiece G := ⟨c, Q.snd, Q.walk.dropUntil c hc_supp, hp2, hc_snd⟩
  let rest := a ++ b
  have hpw_rest : PairwiseEdgeDisj rest :=
    hdec.1.sublist (by rw [hL_eq]; exact List.Sublist.append (List.Sublist.refl a) (List.sublist_cons_self Q b))
  have hdisj_Q : ∀ R ∈ rest, Disjoint Q.walk.toSubgraph.edgeSet R.walk.toSubgraph.edgeSet := by
    have hpw : List.Pairwise (fun A B => Disjoint A.walk.toSubgraph.edgeSet B.walk.toSubgraph.edgeSet) L := hdec.1
    rw [hL_eq, List.pairwise_append] at hpw
    have hpw_r := hpw.2.1; rw [List.pairwise_cons] at hpw_r
    intro R hR; rcases List.mem_append.mp hR with ha | hb
    · exact (hpw.2.2 R ha Q List.mem_cons_self).symm
    · exact hpw_r.1 R hb
  have hdisj_Q1 : ∀ R ∈ Q₂ :: rest, Disjoint Q₁.walk.toSubgraph.edgeSet R.walk.toSubgraph.edgeSet := by
    intro R hR; rcases List.mem_cons.mp hR with rfl | hR'
    · exact hdisj12
    · exact (hdisj_Q R hR').mono_left (by rw [← hunion12]; exact Set.subset_union_left)
  have hdisj_Q2 : ∀ R ∈ rest, Disjoint Q₂.walk.toSubgraph.edgeSet R.walk.toSubgraph.edgeSet := by
    intro R hR; exact (hdisj_Q R hR).mono_left (by rw [← hunion12]; exact Set.subset_union_right)
  refine ⟨Q₁ :: Q₂ :: rest, ⟨List.Pairwise.cons hdisj_Q1 (List.Pairwise.cons hdisj_Q2 hpw_rest), ?_⟩, ?_, ?_⟩
  · rw [← hdec.2]; ext e
    simp only [edgeUnion, Set.mem_iUnion, exists_prop, List.mem_cons, hL_eq, List.mem_append, rest]
    constructor
    · rintro ⟨R, rfl | rfl | ha | hb, he⟩
      · exact ⟨Q, Or.inr (Or.inl rfl), hunion12 ▸ Or.inl he⟩
      · exact ⟨Q, Or.inr (Or.inl rfl), hunion12 ▸ Or.inr he⟩
      · exact ⟨R, Or.inl ha, he⟩
      · exact ⟨R, Or.inr (Or.inr hb), he⟩
    · rintro ⟨R, ha | rfl | hb, he⟩
      · exact ⟨R, Or.inr (Or.inr (Or.inl ha)), he⟩
      · rw [← hunion12] at he; rcases he with h1 | h2
        · exact ⟨Q₁, Or.inl rfl, h1⟩
        · exact ⟨Q₂, Or.inr (Or.inl rfl), h2⟩
      · exact ⟨R, Or.inr (Or.inr (Or.inr hb)), he⟩
  · simp only [endCount, hL_eq, rest, List.countP_cons, List.countP_append, Q₁, Q₂,
      hc_fst, hc_snd, or_true, true_or, decide_true, or_self, decide_false, Bool.false_eq_true, ite_true, ite_false]
    omega
  · intro v hvc
    simp only [endCount, hL_eq, rest, List.countP_cons, List.countP_append, Q₁, Q₂, hvc, or_false, false_or, decide_eq_true_eq]
    by_cases h1 : v = Q.fst
    · have h2 : v ≠ Q.snd := fun h => Q.ne_ends (h1.symm.trans h)
      rw [if_pos h1, if_neg h2, if_pos (Or.inl h1)]; omega
    · by_cases h2 : v = Q.snd
      · rw [if_neg h1, if_pos h2, if_pos (Or.inr h2)]; omega
      · rw [if_neg h1, if_neg h2, if_neg (by tauto)]; omega

/- Standalone `endCount = 2` helpers for `K₃`, `K₅`, and `K₅ - e` (keep main gluing theorem fast!). -/

private lemma k3_ec2_of_avoid {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hK3 : Erdos583.C3BPReductions.IsK3 G) {c w : V} (hwc : w ≠ c)
    {L : List (PathPiece G)} (hcl : IsCleanDecomp G L) (hw_notS : w ∉ evenSupport G L) :
    endCount L c = 2 := by
  have h2e : Even (G.degree c) := by rw [isK3_degree hK3 c]; exact ⟨1, rfl⟩
  rcases hcl.2.2 c h2e with h0 | h2
  · exfalso
    have hlen : 2 * L.length = ∑ v : V, endCount L v := (C5BlockReduction.sum_endCount_eq_two_mul_length L).symm
    have hother_card : ((Finset.univ.erase w).erase c).card = 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hwc.symm, Finset.mem_univ c⟩),
        Finset.card_erase_of_mem (Finset.mem_univ w), Finset.card_univ, hK3.1]
    obtain ⟨z, hz_eq⟩ := Finset.card_eq_one.mp hother_card
    have hw0 : endCount L w = 0 := by
      rcases hcl.2.2 w (by rw [isK3_degree hK3 w]; exact ⟨1, rfl⟩) with h | h
      · exact h
      · exact absurd (mem_evenSupport.mpr ⟨by rw [isK3_degree hK3 w]; exact ⟨1, rfl⟩, h⟩) hw_notS
    have hz_le2 : endCount L z ≤ 2 := by
      rcases hcl.2.2 z (by rw [isK3_degree hK3 z]; exact ⟨1, rfl⟩) with h | h <;> omega
    have hsum_le2 : ∑ v : V, endCount L v ≤ 2 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ w), hw0, zero_add,
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hwc.symm, Finset.mem_univ c⟩), h0, zero_add,
        hz_eq, Finset.sum_singleton]
      exact hz_le2
    have hlen_le1 : L.length ≤ 1 := by omega
    have hzc : z ≠ c := (Finset.mem_erase.mp (hz_eq.symm ▸ Finset.mem_singleton_self z)).1
    have hzw : z ≠ w := (Finset.mem_erase.mp (Finset.mem_of_mem_erase (hz_eq.symm ▸ Finset.mem_singleton_self z))).1
    have he1 : s(w, c) ∈ edgeUnion L := hcl.1.2.symm ▸ hK3.2 w c hwc
    have he2 : s(w, z) ∈ edgeUnion L := hcl.1.2.symm ▸ hK3.2 w z hzw.symm
    have he3 : s(c, z) ∈ edgeUnion L := hcl.1.2.symm ▸ hK3.2 c z hzc.symm
    cases hL : L with
    | nil => rw [hL] at he1; simp [edgeUnion] at he1
    | cons P rest =>
      have hrest : rest = [] := by rw [hL] at hlen_le1; cases rest <;> simp at hlen_le1 ⊢
      subst hrest
      have hle3 : P.walk.support.length ≤ 3 := hK3.1 ▸ List.Nodup.length_le_card P.isPath.support_nodup
      have hplen : P.walk.length ≤ 2 := by have := Walk.length_support P.walk; omega
      have hmem_e : ∀ e ∈ ({s(w, c), s(w, z), s(c, z)} : Finset (Sym2 V)), e ∈ P.walk.edges := by
        intro e he; simp only [Finset.mem_insert, Finset.mem_singleton] at he
        have hm : e ∈ edgeUnion [P] := by rcases he with rfl | rfl | rfl <;> exact hL ▸ ‹_›
        rcases Set.mem_iUnion₂.mp hm with ⟨Q, hQ, hQe⟩
        rw [List.mem_singleton.mp hQ] at hQe
        exact (Walk.mem_edges_toSubgraph P.walk).mp hQe
      have hsub : ({s(w, c), s(w, z), s(c, z)} : Finset (Sym2 V)) ⊆ P.walk.edges.toFinset :=
        fun e he => List.mem_toFinset.mpr (hmem_e e he)
      have hcard_e3 : ({s(w, c), s(w, z), s(c, z)} : Finset (Sym2 V)).card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_pair]
        · intro h; rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩; exact hwc h1; exact hzw.symm h1
        · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          refine ⟨fun h => ?_, fun h => ?_⟩
          · rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨h1, _⟩; exact hzc.symm h2; exact hzw.symm h1
          · rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩; exact hwc h1; exact hzw.symm h1
      have hle_e := (Finset.card_le_card hsub).trans (List.toFinset_card_le P.walk.edges)
      rw [hcard_e3, Walk.length_edges] at hle_e; omega
  · exact h2

private lemma edgeFinset_card_le_four_mul_length {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hcard5 : Fintype.card V = 5)
    {L : List (PathPiece G)} (hdec : IsPathListDecomp G L) :
    G.edgeFinset.card ≤ 4 * L.length := by
  classical
  let step : PathPiece G → Finset (Sym2 V) → Finset (Sym2 V) := fun P acc => P.walk.edges.toFinset ∪ acc
  have hcov_e : G.edgeFinset ⊆ L.foldr step ∅ := by
    intro e he
    have hm : e ∈ edgeUnion L := hdec.2.symm ▸ mem_edgeFinset.mp he
    rcases Set.mem_iUnion₂.mp hm with ⟨P, hP, hPe⟩
    have hmem : ∀ l : List (PathPiece G), P ∈ l → e ∈ P.walk.edges.toFinset →
        e ∈ l.foldr step ∅ := by
      intro l hl hpe; induction l with
      | nil => cases hl
      | cons Q t ih =>
        rcases List.mem_cons.mp hl with rfl | ht
        · exact Finset.mem_union_left _ hpe
        · exact Finset.mem_union_right _ (ih ht)
    exact hmem L hP (List.mem_toFinset.mpr ((Walk.mem_edges_toSubgraph P.walk).mp hPe))
  have hfold : ∀ l : List (PathPiece G), (l.foldr step ∅).card ≤ 4 * l.length := by
    intro l; induction l with
    | nil => simp
    | cons P t ih =>
      simp only [List.foldr_cons, List.length_cons, step]
      have hP4 : P.walk.edges.toFinset.card ≤ 4 := by
        have hle5 : P.walk.support.length ≤ 5 := hcard5 ▸ List.Nodup.length_le_card P.isPath.support_nodup
        have hws := Walk.length_support P.walk
        have hwe := Walk.length_edges P.walk
        exact (List.toFinset_card_le P.walk.edges).trans (by omega)
      calc (P.walk.edges.toFinset ∪ t.foldr step ∅).card
          ≤ P.walk.edges.toFinset.card + (t.foldr step ∅).card := Finset.card_union_le _ _
        _ ≤ 4 + 4 * t.length := Nat.add_le_add hP4 ih
        _ = 4 * (t.length + 1) := by omega
  exact (Finset.card_le_card hcov_e).trans (hfold L)

private lemma k5_ec2_of_avoid_two {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hK5 : IsK5 G) {c z₀ z₁ : V}
    (hz01 : z₀ ≠ z₁) (hz0c : z₀ ≠ c) (hz1c : z₁ ≠ c)
    {L : List (PathPiece G)} (hcl : IsCleanDecomp G L)
    (hz0_not : z₀ ∉ evenSupport G L) (hz1_not : z₁ ∉ evenSupport G L) :
    endCount L c = 2 := by
  classical
  have h2e : Even (G.degree c) := by rw [isK5_degree hK5 c]; exact ⟨2, rfl⟩
  rcases hcl.2.2 c h2e with h0 | h2
  · exfalso
    have hlen := C5BlockReduction.sum_endCount_eq_two_mul_length L
    have hS_sub : evenSupport G L ⊆ ((Finset.univ.erase z₀).erase z₁).erase c := fun x hx =>
      Finset.mem_erase.mpr ⟨fun h => by have := (mem_evenSupport.mp hx).2; rw [h, h0] at this; omega,
        Finset.mem_erase.mpr ⟨fun h => hz1_not (h ▸ hx),
          Finset.mem_erase.mpr ⟨fun h => hz0_not (h ▸ hx), Finset.mem_univ x⟩⟩⟩
    have hS_le2 : (evenSupport G L).card ≤ 2 := by
      calc (evenSupport G L).card ≤ (((Finset.univ.erase z₀).erase z₁).erase c).card := Finset.card_le_card hS_sub
        _ = 2 := by
          rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hz1c.symm, Finset.mem_erase.mpr ⟨hz0c.symm, Finset.mem_univ c⟩⟩),
            Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hz01.symm, Finset.mem_univ z₁⟩),
            Finset.card_erase_of_mem (Finset.mem_univ z₀), Finset.card_univ, hK5.1]
    have hsum_le4 : ∑ v : V, endCount L v ≤ 4 := by
      have h1 : ∀ v : V, endCount L v = if v ∈ evenSupport G L then 2 else 0 := fun v => by
        have hv_ev : Even (G.degree v) := by rw [isK5_degree hK5 v]; exact ⟨2, rfl⟩
        rcases hcl.2.2 v hv_ev with hv0 | hv2
        · rw [if_neg (fun hm => by have := (mem_evenSupport.mp hm).2; omega), hv0]
        · rw [if_pos (mem_evenSupport.mpr ⟨hv_ev, hv2⟩), hv2]
      simp only [h1, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, smul_eq_mul]; omega
    have hE := edgeFinset_card_le_four_mul_length hK5.1 hcl.1
    have hhs := G.sum_degrees_eq_twice_card_edges
    have hsum20 : ∑ v : V, G.degree v = 20 := by
      simp only [isK5_degree hK5, Finset.sum_const, Finset.card_univ, hK5.1, smul_eq_mul]
    omega
  · exact h2

private lemma k5MinusE_ec2_of_avoid {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hcard5 : Fintype.card V = 5) {o₁ o₂ c z₀ : V} (ho12 : o₁ ≠ o₂)
    (hadj5 : ∀ u v : V, u ≠ v → (G.Adj u v ↔ s(u, v) ≠ s(o₁, o₂)))
    (hc1 : c ≠ o₁) (hc2 : c ≠ o₂) (hz01 : z₀ ≠ o₁) (hz02 : z₀ ≠ o₂) (hz0c : z₀ ≠ c)
    {L : List (PathPiece G)} (hcl : IsCleanDecomp G L) (hz0_not : z₀ ∉ evenSupport G L) :
    endCount L c = 2 := by
  classical
  have h2e : Even (G.degree c) := by
    rw [isK5MinusE_degree hcard5 ho12 hadj5 c, if_neg (by tauto)]; exact ⟨2, rfl⟩
  rcases hcl.2.2 c h2e with h0 | h2
  · exfalso
    have hS_sub : evenSupport G L ⊆ (((Finset.univ.erase o₁).erase o₂).erase c).erase z₀ := by
      intro x hx
      have h2x := (mem_evenSupport.mp hx).2; have hvx := (mem_evenSupport.mp hx).1
      have hxo : x ≠ o₁ ∧ x ≠ o₂ := by
        have hd := isK5MinusE_degree hcard5 ho12 hadj5 x
        by_contra h; push Not at h
        have hor : x = o₁ ∨ x = o₂ := by by_cases h1 : x = o₁; exact Or.inl h1; exact Or.inr (h h1)
        rw [if_pos hor] at hd; rcases hvx with ⟨k, hk⟩; omega
      exact Finset.mem_erase.mpr ⟨fun h => hz0_not (h ▸ hx),
        Finset.mem_erase.mpr ⟨fun h => by rw [h, h0] at h2x; omega,
          Finset.mem_erase.mpr ⟨hxo.2, Finset.mem_erase.mpr ⟨hxo.1, Finset.mem_univ x⟩⟩⟩⟩
    have hE2_card : (((Finset.univ.erase o₁).erase o₂).erase c).card = 2 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hc2, Finset.mem_erase.mpr ⟨hc1, Finset.mem_univ c⟩⟩),
        Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨ho12.symm, Finset.mem_univ o₂⟩),
        Finset.card_erase_of_mem (Finset.mem_univ o₁), Finset.card_univ, hcard5]
    have hS_le1 : (evenSupport G L).card ≤ 1 := by
      calc (evenSupport G L).card ≤ ((((Finset.univ.erase o₁).erase o₂).erase c).erase z₀).card := Finset.card_le_card hS_sub
        _ = 1 := by
          rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hz0c, Finset.mem_erase.mpr ⟨hz02, Finset.mem_erase.mpr ⟨hz01, Finset.mem_univ z₀⟩⟩⟩), hE2_card]
    have h2len := Erdos583.C3H2BookProofs7And8.two_mul_length_of_clean hcl
    have hodd_eq : Finset.univ.filter (fun v : V => Odd (G.degree v)) = {o₁, o₂} := by
      ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
      rw [isK5MinusE_degree hcard5 ho12 hadj5 v]
      by_cases h : v = o₁ ∨ v = o₂
      · rw [if_pos h]; exact ⟨fun _ => h, fun _ => ⟨1, rfl⟩⟩
      · rw [if_neg h]; exact ⟨fun ho => absurd ⟨2, rfl⟩ (Nat.not_even_iff_odd.mpr ho), fun hm => absurd hm h⟩
    rw [hodd_eq, Finset.card_pair ho12] at h2len
    have hE := edgeFinset_card_le_four_mul_length hcard5 hcl.1
    have hhs := G.sum_degrees_eq_twice_card_edges
    have hsum18 : ∑ v : V, G.degree v = 18 := by
      have h2 : ∑ v : V, (G.degree v + if v = o₁ ∨ v = o₂ then 1 else 0) = 20 := by
        have hpt : ∀ v : V, G.degree v + (if v = o₁ ∨ v = o₂ then 1 else 0) = 4 := by
          intro v; rw [isK5MinusE_degree hcard5 ho12 hadj5 v]; split_ifs <;> omega
        simp only [hpt, Finset.sum_const, Finset.card_univ, hcard5, smul_eq_mul]
      rw [Finset.sum_add_distrib] at h2
      have h3 : ∑ v : V, (if v = o₁ ∨ v = o₂ then 1 else 0) = 2 := by
        rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
        have heq : Finset.univ.filter (fun v : V => v = o₁ ∨ v = o₂) = {o₁, o₂} := by ext v; simp
        rw [heq, Finset.card_pair ho12]
      omega
    omega
  · exact h2

/-- **Universal Cut-Vertex `HalfClean` Gluing Theorem (`halfClean_of_cutVertex_halfClean_halfCleanExc`):**
Given a graph `G` split at a cut-vertex `c` into `G₁ = G[S₁]` and `G₂ = G[S₂]` (`S₁ ∩ S₂ = {c}`,
no edges between `S₁ \ {c}` and `S₂ \ {c}`), if `HalfClean G₁` and `HalfCleanExc G₂`, AND
in the sole odd-cut `K₅ - e` case (`IsK5MinusE G₂ ∧ Odd (G₂.degree c)`) we have `2 ≤ G₁.degree c`,
then **FULL `HalfClean G`** holds! -/
theorem halfClean_of_cutVertex_halfClean_halfCleanExc {W : Type*} [Fintype W] [DecidableEq W]
    {G : SimpleGraph W} [DecidableRel G.Adj]
    (c : W) (P : W → Prop) [DecidablePred P] (hPc : P c)
    (hsep : ∀ x y : W, G.Adj x y → P x → ¬ P y → x = c)
    [DecidableRel (G.induce {x : W | P x}).Adj]
    [DecidableRel (G.induce {x : W | x = c ∨ ¬ P x}).Adj]
    (h1_pos : 0 < (G.induce {x : W | P x}).degree ⟨c, hPc⟩)
    (hhc1 : HalfClean (G.induce {x : W | P x}))
    (hhc2 : C5HalfCleanCore.HalfCleanExc (G.induce {x : W | x = c ∨ ¬ P x}))
    (hk5e_ok : IsK5MinusE (G.induce {x : W | x = c ∨ ¬ P x}) →
      Odd ((G.induce {x : W | x = c ∨ ¬ P x}).degree ⟨c, Or.inl rfl⟩) →
      2 ≤ (G.induce {x : W | P x}).degree ⟨c, hPc⟩) :
    HalfClean G := by
  classical
  let S₁ : Set W := {x : W | P x}
  let S₂ : Set W := {x : W | x = c ∨ ¬ P x}
  let G₁ := G.induce S₁
  let G₂ := G.induce S₂
  let c₁ : S₁ := ⟨c, hPc⟩
  let c₂ : S₂ := ⟨c, Or.inl rfl⟩
  change 0 < G₁.degree c₁ at h1_pos
  change HalfClean G₁ at hhc1
  change C5HalfCleanCore.HalfCleanExc G₂ at hhc2
  change IsK5MinusE G₂ → Odd (G₂.degree c₂) → 2 ≤ G₁.degree c₁ at hk5e_ok
  let emb₁ : G₁ →g G := SimpleGraph.Embedding.induce S₁ |>.toHom
  let emb₂ : G₂ →g G := SimpleGraph.Embedding.induce S₂ |>.toHom
  have hemb1_inj : Function.Injective emb₁ := Subtype.val_injective
  have hemb2_inj : Function.Injective emb₂ := Subtype.val_injective
  -- Degree identities at `c`, `S₁ \ {c}`, and `S₂ \ {c}`!
  have hdeg_c : G.degree c = G₁.degree c₁ + G₂.degree c₂ := by
    rw [← G.card_neighborFinset_eq_degree, ← G₁.card_neighborFinset_eq_degree, ← G₂.card_neighborFinset_eq_degree]
    have himg1 : (G₁.neighborFinset c₁).image Subtype.val = (G.neighborFinset c).filter P := by
      ext w; simp only [Finset.mem_image, Finset.mem_filter, mem_neighborFinset]
      constructor
      · rintro ⟨⟨x, hx⟩, hcx, rfl⟩; exact ⟨hcx, hx⟩
      · rintro ⟨hcw, hPw⟩; exact ⟨⟨w, hPw⟩, hcw, rfl⟩
    have himg2 : (G₂.neighborFinset c₂).image Subtype.val = (G.neighborFinset c).filter (fun w => ¬ P w) := by
      ext w; simp only [Finset.mem_image, Finset.mem_filter, mem_neighborFinset]
      constructor
      · rintro ⟨⟨x, hx⟩, hcx, rfl⟩
        rcases hx with hxc | hnx
        · have hcx' : G.Adj c x := hcx
          exact absurd (hxc ▸ hcx') (G.loopless.irrefl c)
        · exact ⟨hcx, hnx⟩
      · rintro ⟨hcw, hnPw⟩; exact ⟨⟨w, Or.inr hnPw⟩, hcw, rfl⟩
    rw [← Finset.card_image_of_injective _ Subtype.val_injective, himg1,
      ← Finset.card_image_of_injective _ Subtype.val_injective, himg2]
    have hdisj : Disjoint ((G.neighborFinset c).filter P) ((G.neighborFinset c).filter (fun w => ¬ P w)) := by
      rw [Finset.disjoint_filter]; intro _ _ h1 h2; exact h2 h1
    rw [← Finset.card_union_of_disjoint hdisj]
    congr 1; ext w; simp only [Finset.mem_union, Finset.mem_filter]; by_cases h : P w <;> tauto
  have hdeg_S1 : ∀ x : S₁, x.1 ≠ c → G₁.degree x = G.degree x.1 := by
    intro x hxc
    rw [← G₁.card_neighborFinset_eq_degree, ← G.card_neighborFinset_eq_degree]
    have himg : (G₁.neighborFinset x).image Subtype.val = G.neighborFinset x.1 := by
      ext w; simp only [Finset.mem_image, mem_neighborFinset]
      constructor
      · rintro ⟨⟨z, hz⟩, hxz, rfl⟩; exact hxz
      · intro hxw
        have hPw : P w := by by_contra hnw; exact hxc (hsep x.1 w hxw x.2 hnw)
        exact ⟨⟨w, hPw⟩, hxw, rfl⟩
    rw [← himg, Finset.card_image_of_injective _ Subtype.val_injective]
  have hdeg_S2 : ∀ x : S₂, x.1 ≠ c → G₂.degree x = G.degree x.1 := by
    intro x hxc
    have hnPx : ¬ P x.1 := x.2.resolve_left hxc
    rw [← G₂.card_neighborFinset_eq_degree, ← G.card_neighborFinset_eq_degree]
    have himg : (G₂.neighborFinset x).image Subtype.val = G.neighborFinset x.1 := by
      ext w; simp only [Finset.mem_image, mem_neighborFinset]
      constructor
      · rintro ⟨⟨z, hz⟩, hxz, rfl⟩; exact hxz
      · intro hxw
        have hS2w : w = c ∨ ¬ P w := by
          by_cases hPw : P w
          · exact Or.inl (hsep w x.1 hxw.symm hPw hnPx)
          · exact Or.inr hPw
        exact ⟨⟨w, hS2w⟩, hxw, rfl⟩
    rw [← himg, Finset.card_image_of_injective _ Subtype.val_injective]
  -- Lifting helper: turns `(L₁, L₂)` + `k` into a path decomp `M` of `G`!
  have hlift : ∀ (L₁ : List (PathPiece G₁)) (L₂ : List (PathPiece G₂))
      (hd1 : IsPathListDecomp G₁ L₁) (hd2 : IsPathListDecomp G₂ L₂)
      (k : ℕ), k ≤ endCount L₁ c₁ → k ≤ endCount L₂ c₂ →
      ∃ M : List (PathPiece G),
        IsPathListDecomp G M ∧
        endCount M c + 2 * k = endCount L₁ c₁ + endCount L₂ c₂ ∧
        (∀ x : S₁, x.1 ≠ c → endCount M x.1 = endCount L₁ x) ∧
        (∀ x : S₂, x.1 ≠ c → endCount M x.1 = endCount L₂ x) := by
    intro L₁ L₂ hd1 hd2 k hk1 hk2
    let M₁ := L₁.map (mapPieceHom emb₁ hemb1_inj)
    let M₂ := L₂.map (mapPieceHom emb₂ hemb2_inj)
    have hE1 : ∀ Q ∈ M₁, ∀ e ∈ Q.walk.toSubgraph.edgeSet, ∀ u ∈ e, P u := by
      intro Q hQ e he u hu
      rcases List.mem_map.mp hQ with ⟨P₁, _, rfl⟩
      rw [mapPieceHom_edgeSet, Set.mem_image] at he
      rcases he with ⟨e₁, _, rfl⟩
      induction e₁ using Sym2.ind with | _ a b =>
      rw [Sym2.map_mk] at hu; rcases Sym2.mem_iff.mp hu with rfl | rfl
      · exact a.2
      · exact b.2
    have hE2 : ∀ Q ∈ M₂, ∀ e ∈ Q.walk.toSubgraph.edgeSet, ∀ u ∈ e, u = c ∨ ¬ P u := by
      intro Q hQ e he u hu
      rcases List.mem_map.mp hQ with ⟨P₂, _, rfl⟩
      rw [mapPieceHom_edgeSet, Set.mem_image] at he
      rcases he with ⟨e₂, _, rfl⟩
      induction e₂ using Sym2.ind with | _ a b =>
      rw [Sym2.map_mk] at hu; rcases Sym2.mem_iff.mp hu with rfl | rfl
      · exact a.2
      · exact b.2
    have hdisj12 : ∀ Q₁ ∈ M₁, ∀ Q₂ ∈ M₂, Disjoint Q₁.walk.toSubgraph.edgeSet Q₂.walk.toSubgraph.edgeSet := by
      intro Q₁ hQ₁ Q₂ hQ₂; rw [Set.disjoint_left]; intro e he1 he2
      induction e using Sym2.ind with | _ u v =>
      have huv : G.Adj u v := Q₁.walk.toSubgraph.edgeSet_subset he1
      have hPu : P u := hE1 Q₁ hQ₁ s(u, v) he1 u (Sym2.mem_mk_left u v)
      have hPv : P v := hE1 Q₁ hQ₁ s(u, v) he1 v (Sym2.mem_mk_right u v)
      have h2u := hE2 Q₂ hQ₂ s(u, v) he2 u (Sym2.mem_mk_left u v)
      have h2v := hE2 Q₂ hQ₂ s(u, v) he2 v (Sym2.mem_mk_right u v)
      have huc : u = c := h2u.resolve_right (fun h => h hPu)
      have hvc : v = c := h2v.resolve_right (fun h => h hPv)
      exact huv.ne (huc.trans hvc.symm)
    have hpw : PairwiseEdgeDisj (M₁ ++ M₂) :=
      List.pairwise_append.mpr ⟨pairwiseEdgeDisj_mapPieceHom emb₁ hemb1_inj hd1.1,
        pairwiseEdgeDisj_mapPieceHom emb₂ hemb2_inj hd2.1, hdisj12⟩
    have hinter : ∀ Q₁ ∈ M₁, ∀ Q₂ ∈ M₂, ∀ z ∈ Q₁.walk.support, z ∈ Q₂.walk.support → z = c := by
      intro Q₁ hQ₁ Q₂ hQ₂ z hz1 hz2
      rcases List.mem_map.mp hQ₁ with ⟨P₁, _, rfl⟩
      rcases List.mem_map.mp hQ₂ with ⟨P₂, _, rfl⟩
      simp only [mapPieceHom, Walk.support_map, List.mem_map] at hz1 hz2
      rcases hz1 with ⟨a, _, rfl⟩; rcases hz2 with ⟨b, _, hba⟩
      have hba' : a.1 = b.1 := hba.symm
      have hPb : P b.1 := hba' ▸ a.2
      have hbc : b.1 = c := b.2.resolve_right (fun h => h hPb)
      exact hba'.trans hbc
    have hecM1 : ∀ w : W, endCount M₁ w = if h : P w then endCount L₁ ⟨w, h⟩ else 0 := by
      intro w
      have haux : ∀ l : List (PathPiece G₁),
          endCount (l.map (mapPieceHom emb₁ hemb1_inj)) w = if h : P w then endCount l ⟨w, h⟩ else 0 := by
        intro l; induction l with
        | nil => split_ifs <;> rfl
        | cons Q t ih =>
          simp only [List.map_cons, endCount, List.countP_cons, mapPieceHom] at ih ⊢
          rw [ih]
          by_cases hPw : P w
          · rw [dif_pos hPw, dif_pos hPw]
            have heq : (w = emb₁ Q.fst ∨ w = emb₁ Q.snd) ↔ (⟨w, hPw⟩ = Q.fst ∨ ⟨w, hPw⟩ = Q.snd) := by
              constructor
              · rintro (h | h) <;> [left; right] <;> exact Subtype.ext h
              · rintro (h | h) <;> [left; right] <;> exact congrArg Subtype.val h
            simp only [heq]
          · rw [dif_neg hPw, dif_neg hPw]
            have hne : ¬ (w = emb₁ Q.fst ∨ w = emb₁ Q.snd) := by
              rintro (rfl | rfl); exact hPw Q.fst.2; exact hPw Q.snd.2
            simp [hne]
      exact haux L₁
    have hecM2 : ∀ w : W, endCount M₂ w = if h : w = c ∨ ¬ P w then endCount L₂ ⟨w, h⟩ else 0 := by
      intro w
      have haux : ∀ l : List (PathPiece G₂),
          endCount (l.map (mapPieceHom emb₂ hemb2_inj)) w = if h : w = c ∨ ¬ P w then endCount l ⟨w, h⟩ else 0 := by
        intro l; induction l with
        | nil => split_ifs <;> rfl
        | cons Q t ih =>
          simp only [List.map_cons, endCount, List.countP_cons, mapPieceHom] at ih ⊢
          rw [ih]
          by_cases hSw : w = c ∨ ¬ P w
          · rw [dif_pos hSw, dif_pos hSw]
            have heq : (w = emb₂ Q.fst ∨ w = emb₂ Q.snd) ↔ (⟨w, hSw⟩ = Q.fst ∨ ⟨w, hSw⟩ = Q.snd) := by
              constructor
              · rintro (h | h) <;> [left; right] <;> exact Subtype.ext h
              · rintro (h | h) <;> [left; right] <;> exact congrArg Subtype.val h
            simp only [heq]
          · rw [dif_neg hSw, dif_neg hSw]
            have hne : ¬ (w = emb₂ Q.fst ∨ w = emb₂ Q.snd) := by
              rintro (rfl | rfl); exact hSw Q.fst.2; exact hSw Q.snd.2
            simp [hne]
      exact haux L₂
    have hm1c : endCount M₁ c = endCount L₁ c₁ := by rw [hecM1 c, dif_pos hPc]
    have hm2c : endCount M₂ c = endCount L₂ c₂ := by rw [hecM2 c, dif_pos (Or.inl rfl)]
    obtain ⟨M, hpwM, hunionM, hecM_c, hecM_ne⟩ :=
      glue_disjoint_at_c c k M₁ M₂ hpw hinter (hm1c.symm ▸ hk1) (hm2c.symm ▸ hk2)
    have hunionG : edgeUnion M = G.edgeSet := by
      rw [hunionM]; ext e; induction e using Sym2.ind with | _ u v =>
      simp only [edgeUnion, Set.mem_union, Set.mem_iUnion, exists_prop, mem_edgeSet]
      constructor
      · rintro (⟨Q, _, hQe⟩ | ⟨Q, _, hQe⟩) <;> exact Q.walk.toSubgraph.edgeSet_subset hQe
      · intro huv
        by_cases hPu : P u
        · by_cases hPv : P v
          · have hm : s(⟨u, hPu⟩, ⟨v, hPv⟩) ∈ edgeUnion L₁ := hd1.2.symm ▸ huv
            rcases Set.mem_iUnion₂.mp hm with ⟨Q, hQ, hQe⟩
            exact Or.inl ⟨mapPieceHom emb₁ hemb1_inj Q, List.mem_map.mpr ⟨Q, hQ, rfl⟩,
              mapPieceHom_edgeSet emb₁ hemb1_inj Q ▸ ⟨s(⟨u, hPu⟩, ⟨v, hPv⟩), hQe, by simp [Sym2.map_mk, emb₁]⟩⟩
          · have huc : u = c := hsep u v huv hPu hPv
            have hSu : u = c ∨ ¬ P u := Or.inl huc
            have hSv : v = c ∨ ¬ P v := Or.inr hPv
            have hm : s(⟨u, hSu⟩, ⟨v, hSv⟩) ∈ edgeUnion L₂ := hd2.2.symm ▸ huv
            rcases Set.mem_iUnion₂.mp hm with ⟨Q, hQ, hQe⟩
            exact Or.inr ⟨mapPieceHom emb₂ hemb2_inj Q, List.mem_map.mpr ⟨Q, hQ, rfl⟩,
              mapPieceHom_edgeSet emb₂ hemb2_inj Q ▸ ⟨s(⟨u, hSu⟩, ⟨v, hSv⟩), hQe, by simp [Sym2.map_mk, emb₂]⟩⟩
        · have hSu : u = c ∨ ¬ P u := Or.inr hPu
          have hSv : v = c ∨ ¬ P v := by
            by_cases hPv : P v
            · exact Or.inl (hsep v u huv.symm hPv hPu)
            · exact Or.inr hPv
          have hm : s(⟨u, hSu⟩, ⟨v, hSv⟩) ∈ edgeUnion L₂ := hd2.2.symm ▸ huv
          rcases Set.mem_iUnion₂.mp hm with ⟨Q, hQ, hQe⟩
          exact Or.inr ⟨mapPieceHom emb₂ hemb2_inj Q, List.mem_map.mpr ⟨Q, hQ, rfl⟩,
            mapPieceHom_edgeSet emb₂ hemb2_inj Q ▸ ⟨s(⟨u, hSu⟩, ⟨v, hSv⟩), hQe, by simp [Sym2.map_mk, emb₂]⟩⟩
    refine ⟨M, ⟨hpwM, hunionG⟩, by omega, ?_, ?_⟩
    · intro x hxc
      have h1 : endCount M₁ x.1 = endCount L₁ x := by rw [hecM1 x.1, dif_pos (show P x.1 from x.2)]
      have h2 : endCount M₂ x.1 = 0 := by rw [hecM2 x.1, dif_neg (by push Not; exact ⟨hxc, x.2⟩)]
      rw [hecM_ne x.1 hxc, h1, h2, add_zero]
    · intro x hxc
      have hnPx : ¬ P x.1 := x.2.resolve_left hxc
      have h1 : endCount M₁ x.1 = 0 := by rw [hecM1 x.1, dif_neg hnPx]
      have h2 : endCount M₂ x.1 = endCount L₂ x := by rw [hecM2 x.1, dif_pos (show x.1 = c ∨ ¬ P x.1 from x.2)]
      rw [hecM_ne x.1 hxc, h1, h2, zero_add]
  -- Helper: from `M` lifted from clean `(L₁, L₂)` (or `ec(c)` adjusted), prove `IsCleanDecomp G M`!
  have hmk_clean : ∀ (L₁ : List (PathPiece G₁)) (L₂ : List (PathPiece G₂))
      (hd1 : IsPathListDecomp G₁ L₁) (hd2 : IsPathListDecomp G₂ L₂)
      (h1_other_o : ∀ x : S₁, x.1 ≠ c → Odd (G₁.degree x) → endCount L₁ x = 1)
      (h1_other_e : ∀ x : S₁, x.1 ≠ c → Even (G₁.degree x) → endCount L₁ x = 0 ∨ endCount L₁ x = 2)
      (h2_other_o : ∀ x : S₂, x.1 ≠ c → Odd (G₂.degree x) → endCount L₂ x = 1)
      (h2_other_e : ∀ x : S₂, x.1 ≠ c → Even (G₂.degree x) → endCount L₂ x = 0 ∨ endCount L₂ x = 2)
      (M : List (PathPiece G)) (hdM : IsPathListDecomp G M)
      (hec_S1 : ∀ x : S₁, x.1 ≠ c → endCount M x.1 = endCount L₁ x)
      (hec_S2 : ∀ x : S₂, x.1 ≠ c → endCount M x.1 = endCount L₂ x)
      (hc_clean : (Odd (G.degree c) → endCount M c = 1) ∧ (Even (G.degree c) → endCount M c = 0 ∨ endCount M c = 2)),
      IsCleanDecomp G M := by
    intro L₁ L₂ _ _ h1o h1e h2o h2e M hdM hs1 hs2 hcc
    refine ⟨hdM, ?_, ?_⟩
    · intro v hv
      by_cases hvc : v = c
      · exact hvc ▸ hcc.1 (hvc ▸ hv)
      · by_cases hPv : P v
        · rw [hs1 ⟨v, hPv⟩ hvc]; exact h1o ⟨v, hPv⟩ hvc (by rw [hdeg_S1 ⟨v, hPv⟩ hvc]; exact hv)
        · rw [hs2 ⟨v, Or.inr hPv⟩ hvc]; exact h2o ⟨v, Or.inr hPv⟩ hvc (by rw [hdeg_S2 ⟨v, Or.inr hPv⟩ hvc]; exact hv)
    · intro v hv
      by_cases hvc : v = c
      · exact hvc ▸ hcc.2 (hvc ▸ hv)
      · by_cases hPv : P v
        · rw [hs1 ⟨v, hPv⟩ hvc]; exact h1e ⟨v, hPv⟩ hvc (by rw [hdeg_S1 ⟨v, hPv⟩ hvc]; exact hv)
        · rw [hs2 ⟨v, Or.inr hPv⟩ hvc]; exact h2e ⟨v, Or.inr hPv⟩ hvc (by rw [hdeg_S2 ⟨v, Or.inr hPv⟩ hvc]; exact hv)
  -- Now prove `HalfClean G` for arbitrary `B₀`!
  intro B₀ hB₀_ev
  let B₀₁ : Finset S₁ := Finset.univ.filter (fun x : S₁ => x.1 ≠ c ∧ x.1 ∈ B₀)
  let B₀₂ : Finset S₂ := Finset.univ.filter (fun x : S₂ => x.1 ≠ c ∧ x.1 ∈ B₀)
  have hB01_ev : ∀ x ∈ B₀₁, Even (G₁.degree x) := by
    intro x hx; rcases (Finset.mem_filter.mp hx).2 with ⟨hxc, hxB⟩
    rw [hdeg_S1 x hxc]; exact hB₀_ev x.1 hxB
  have hB02_ev : ∀ x ∈ B₀₂, Even (G₂.degree x) := by
    intro x hx; rcases (Finset.mem_filter.mp hx).2 with ⟨hxc, hxB⟩
    rw [hdeg_S2 x hxc]; exact hB₀_ev x.1 hxB
  have hB0_card : B₀.card = B₀₁.card + B₀₂.card + if c ∈ B₀ then 1 else 0 := by
    have h1 : B₀₁.card = (B₀.filter (fun w => w ≠ c ∧ P w)).card := by
      refine Finset.card_bij (fun x _ => x.1) ?_ (fun _ _ _ _ h => Subtype.ext h) ?_
      · intro x hx; rcases (Finset.mem_filter.mp hx).2 with ⟨hxc, hxB⟩
        exact Finset.mem_filter.mpr ⟨hxB, hxc, x.2⟩
      · intro w hw; rcases Finset.mem_filter.mp hw with ⟨hwB, hwc, hPw⟩
        exact ⟨⟨w, hPw⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwc, hwB⟩, rfl⟩
    have h2 : B₀₂.card = (B₀.filter (fun w => w ≠ c ∧ ¬ P w)).card := by
      refine Finset.card_bij (fun x _ => x.1) ?_ (fun _ _ _ _ h => Subtype.ext h) ?_
      · intro x hx; rcases (Finset.mem_filter.mp hx).2 with ⟨hxc, hxB⟩
        exact Finset.mem_filter.mpr ⟨hxB, hxc, x.2.resolve_left hxc⟩
      · intro w hw; rcases Finset.mem_filter.mp hw with ⟨hwB, hwc, hnPw⟩
        exact ⟨⟨w, Or.inr hnPw⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwc, hwB⟩, rfl⟩
    rw [h1, h2]
    have hdisj : Disjoint (B₀.filter (fun w => w ≠ c ∧ P w)) (B₀.filter (fun w => w ≠ c ∧ ¬ P w)) := by
      rw [Finset.disjoint_filter]; intro w _ h1 h2; exact h2.2 h1.2
    rw [← Finset.card_union_of_disjoint hdisj]
    have hunion : (B₀.filter (fun w => w ≠ c ∧ P w)) ∪ (B₀.filter (fun w => w ≠ c ∧ ¬ P w)) = B₀.erase c := by
      ext w; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_erase]
      by_cases hPw : P w <;> tauto
    rw [hunion]
    by_cases hcB : c ∈ B₀
    · rw [if_pos hcB, Finset.card_erase_add_one hcB]
    · rw [if_neg hcB, add_zero, Finset.erase_eq_of_notMem hcB]
  -- Hit-counting helper for any lifted `M`:
  have hhits : ∀ (M : List (PathPiece G)) (L₁ : List (PathPiece G₁)) (L₂ : List (PathPiece G₂))
      (hs1 : ∀ x : S₁, x.1 ≠ c → endCount M x.1 = endCount L₁ x)
      (hs2 : ∀ x : S₂, x.1 ≠ c → endCount M x.1 = endCount L₂ x),
      (B₀ ∩ evenSupport G M).card =
        (B₀₁ ∩ evenSupport G₁ L₁).card + (B₀₂ ∩ evenSupport G₂ L₂).card +
          if c ∈ B₀ ∩ evenSupport G M then 1 else 0 := by
    intro M L₁ L₂ hs1 hs2
    have h1 : (B₀₁ ∩ evenSupport G₁ L₁).card = ((B₀ ∩ evenSupport G M).filter (fun w => w ≠ c ∧ P w)).card := by
      refine Finset.card_bij (fun x _ => x.1) ?_ (fun _ _ _ _ h => Subtype.ext h) ?_
      · intro x hx
        rcases Finset.mem_inter.mp hx with ⟨hxB, hxS⟩
        rcases (Finset.mem_filter.mp hxB).2 with ⟨hxc, hxB0⟩
        rcases mem_evenSupport.mp hxS with ⟨hev1, hec2⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_inter.mpr ⟨hxB0, mem_evenSupport.mpr
          ⟨by rw [← hdeg_S1 x hxc]; exact hev1, by rw [hs1 x hxc]; exact hec2⟩⟩, hxc, x.2⟩
      · intro w hw
        rcases Finset.mem_filter.mp hw with ⟨hwI, hwc, hPw⟩
        rcases Finset.mem_inter.mp hwI with ⟨hwB, hwS⟩
        rcases mem_evenSupport.mp hwS with ⟨hevG, hec2⟩
        refine ⟨⟨w, hPw⟩, Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwc, hwB⟩,
          mem_evenSupport.mpr ⟨by rw [hdeg_S1 ⟨w, hPw⟩ hwc]; exact hevG, by rw [← hs1 ⟨w, hPw⟩ hwc]; exact hec2⟩⟩, rfl⟩
    have h2 : (B₀₂ ∩ evenSupport G₂ L₂).card = ((B₀ ∩ evenSupport G M).filter (fun w => w ≠ c ∧ ¬ P w)).card := by
      refine Finset.card_bij (fun x _ => x.1) ?_ (fun _ _ _ _ h => Subtype.ext h) ?_
      · intro x hx
        rcases Finset.mem_inter.mp hx with ⟨hxB, hxS⟩
        rcases (Finset.mem_filter.mp hxB).2 with ⟨hxc, hxB0⟩
        rcases mem_evenSupport.mp hxS with ⟨hev2, hec2⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_inter.mpr ⟨hxB0, mem_evenSupport.mpr
          ⟨by rw [← hdeg_S2 x hxc]; exact hev2, by rw [hs2 x hxc]; exact hec2⟩⟩, hxc, x.2.resolve_left hxc⟩
      · intro w hw
        rcases Finset.mem_filter.mp hw with ⟨hwI, hwc, hnPw⟩
        rcases Finset.mem_inter.mp hwI with ⟨hwB, hwS⟩
        rcases mem_evenSupport.mp hwS with ⟨hevG, hec2⟩
        refine ⟨⟨w, Or.inr hnPw⟩, Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwc, hwB⟩,
          mem_evenSupport.mpr ⟨by rw [hdeg_S2 ⟨w, Or.inr hnPw⟩ hwc]; exact hevG, by rw [← hs2 ⟨w, Or.inr hnPw⟩ hwc]; exact hec2⟩⟩, rfl⟩
    rw [h1, h2]
    have hdisj : Disjoint ((B₀ ∩ evenSupport G M).filter (fun w => w ≠ c ∧ P w))
        ((B₀ ∩ evenSupport G M).filter (fun w => w ≠ c ∧ ¬ P w)) := by
      rw [Finset.disjoint_filter]; intro w _ h1 h2; exact h2.2 h1.2
    rw [← Finset.card_union_of_disjoint hdisj]
    have hunion : ((B₀ ∩ evenSupport G M).filter (fun w => w ≠ c ∧ P w)) ∪
        ((B₀ ∩ evenSupport G M).filter (fun w => w ≠ c ∧ ¬ P w)) = (B₀ ∩ evenSupport G M).erase c := by
      ext w; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_erase]
      by_cases hPw : P w <;> tauto
    rw [hunion]
    by_cases hcI : c ∈ B₀ ∩ evenSupport G M
    · rw [if_pos hcI, Finset.card_erase_add_one hcI]
    · rw [if_neg hcI, add_zero, Finset.erase_eq_of_notMem hcI]
  -- Helper: glue ANY clean `L₁` and ANY clean `L₂` cleanly at `c`!
  have hglue_clean : ∀ (L₁ : List (PathPiece G₁)) (L₂ : List (PathPiece G₂)),
      IsCleanDecomp G₁ L₁ → IsCleanDecomp G₂ L₂ →
      ∃ M : List (PathPiece G), IsCleanDecomp G M ∧
        (∀ x : S₁, x.1 ≠ c → endCount M x.1 = endCount L₁ x) ∧
        (∀ x : S₂, x.1 ≠ c → endCount M x.1 = endCount L₂ x) ∧
        (Odd (G₁.degree c₁) ∧ Odd (G₂.degree c₂) → endCount M c = 0) ∧
        (Even (G₁.degree c₁) ∧ Even (G₂.degree c₂) →
          (endCount L₁ c₁ = endCount L₂ c₂ → endCount M c = 0) ∧
          (endCount L₁ c₁ ≠ endCount L₂ c₂ → endCount M c = 2)) := by
    intro L₁ L₂ hcl1 hcl2
    rcases Nat.even_or_odd (G₁.degree c₁) with h1e | h1o <;> rcases Nat.even_or_odd (G₂.degree c₂) with h2e | h2o
    · -- Both even: k = min(ec1, ec2)/2 ∈ {0, 2}!
      rcases hcl1.2.2 c₁ h1e with hc1 | hc1 <;> rcases hcl2.2.2 c₂ h2e with hc2 | hc2
      · obtain ⟨M, hdM, hMc, hs1, hs2⟩ := hlift L₁ L₂ hcl1.1 hcl2.1 0 (by omega) (by omega)
        have hMc0 : endCount M c = 0 := by omega
        exact ⟨M, hmk_clean L₁ L₂ hcl1.1 hcl2.1 (fun x _ => hcl1.2.1 x) (fun x _ => hcl1.2.2 x)
          (fun x _ => hcl2.2.1 x) (fun x _ => hcl2.2.2 x) M hdM hs1 hs2
          ⟨fun ho => absurd (hdeg_c ▸ h1e.add h2e) (Nat.not_even_iff_odd.mpr ho), fun _ => Or.inl hMc0⟩,
          hs1, hs2, fun ⟨ho1, _⟩ => absurd h1e (Nat.not_even_iff_odd.mpr ho1), fun _ => ⟨fun _ => hMc0, fun hne => absurd (hc1.trans hc2.symm) hne⟩⟩
      · obtain ⟨M, hdM, hMc, hs1, hs2⟩ := hlift L₁ L₂ hcl1.1 hcl2.1 0 (by omega) (by omega)
        have hMc2 : endCount M c = 2 := by omega
        exact ⟨M, hmk_clean L₁ L₂ hcl1.1 hcl2.1 (fun x _ => hcl1.2.1 x) (fun x _ => hcl1.2.2 x)
          (fun x _ => hcl2.2.1 x) (fun x _ => hcl2.2.2 x) M hdM hs1 hs2
          ⟨fun ho => absurd (hdeg_c ▸ h1e.add h2e) (Nat.not_even_iff_odd.mpr ho), fun _ => Or.inr hMc2⟩,
          hs1, hs2, fun ⟨ho1, _⟩ => absurd h1e (Nat.not_even_iff_odd.mpr ho1), fun _ => ⟨fun heq => by omega, fun _ => hMc2⟩⟩
      · obtain ⟨M, hdM, hMc, hs1, hs2⟩ := hlift L₁ L₂ hcl1.1 hcl2.1 0 (by omega) (by omega)
        have hMc2 : endCount M c = 2 := by omega
        exact ⟨M, hmk_clean L₁ L₂ hcl1.1 hcl2.1 (fun x _ => hcl1.2.1 x) (fun x _ => hcl1.2.2 x)
          (fun x _ => hcl2.2.1 x) (fun x _ => hcl2.2.2 x) M hdM hs1 hs2
          ⟨fun ho => absurd (hdeg_c ▸ h1e.add h2e) (Nat.not_even_iff_odd.mpr ho), fun _ => Or.inr hMc2⟩,
          hs1, hs2, fun ⟨ho1, _⟩ => absurd h1e (Nat.not_even_iff_odd.mpr ho1), fun _ => ⟨fun heq => by omega, fun _ => hMc2⟩⟩
      · obtain ⟨M, hdM, hMc, hs1, hs2⟩ := hlift L₁ L₂ hcl1.1 hcl2.1 2 (by omega) (by omega)
        have hMc0 : endCount M c = 0 := by omega
        exact ⟨M, hmk_clean L₁ L₂ hcl1.1 hcl2.1 (fun x _ => hcl1.2.1 x) (fun x _ => hcl1.2.2 x)
          (fun x _ => hcl2.2.1 x) (fun x _ => hcl2.2.2 x) M hdM hs1 hs2
          ⟨fun ho => absurd (hdeg_c ▸ h1e.add h2e) (Nat.not_even_iff_odd.mpr ho), fun _ => Or.inl hMc0⟩,
          hs1, hs2, fun ⟨ho1, _⟩ => absurd h1e (Nat.not_even_iff_odd.mpr ho1), fun _ => ⟨fun _ => hMc0, fun hne => absurd (hc1.trans hc2.symm) hne⟩⟩
    · -- G₁ even, G₂ odd: G odd at c!
      have hc2 := hcl2.2.1 c₂ h2o
      rcases hcl1.2.2 c₁ h1e with hc1 | hc1
      · obtain ⟨M, hdM, hMc, hs1, hs2⟩ := hlift L₁ L₂ hcl1.1 hcl2.1 0 (by omega) (by omega)
        have hMc1 : endCount M c = 1 := by omega
        exact ⟨M, hmk_clean L₁ L₂ hcl1.1 hcl2.1 (fun x _ => hcl1.2.1 x) (fun x _ => hcl1.2.2 x)
          (fun x _ => hcl2.2.1 x) (fun x _ => hcl2.2.2 x) M hdM hs1 hs2
          ⟨fun _ => hMc1, fun he => absurd (hdeg_c ▸ h1e.add_odd h2o) (Nat.not_odd_iff_even.mpr he)⟩,
          hs1, hs2, fun ⟨ho1, _⟩ => absurd h1e (Nat.not_even_iff_odd.mpr ho1), fun ⟨_, he2⟩ => absurd he2 (Nat.not_even_iff_odd.mpr h2o)⟩
      · obtain ⟨M, hdM, hMc, hs1, hs2⟩ := hlift L₁ L₂ hcl1.1 hcl2.1 1 (by omega) (by omega)
        have hMc1 : endCount M c = 1 := by omega
        exact ⟨M, hmk_clean L₁ L₂ hcl1.1 hcl2.1 (fun x _ => hcl1.2.1 x) (fun x _ => hcl1.2.2 x)
          (fun x _ => hcl2.2.1 x) (fun x _ => hcl2.2.2 x) M hdM hs1 hs2
          ⟨fun _ => hMc1, fun he => absurd (hdeg_c ▸ h1e.add_odd h2o) (Nat.not_odd_iff_even.mpr he)⟩,
          hs1, hs2, fun ⟨ho1, _⟩ => absurd h1e (Nat.not_even_iff_odd.mpr ho1), fun ⟨_, he2⟩ => absurd he2 (Nat.not_even_iff_odd.mpr h2o)⟩
    · -- G₁ odd, G₂ even: G odd at c!
      have hc1 := hcl1.2.1 c₁ h1o
      rcases hcl2.2.2 c₂ h2e with hc2 | hc2
      · obtain ⟨M, hdM, hMc, hs1, hs2⟩ := hlift L₁ L₂ hcl1.1 hcl2.1 0 (by omega) (by omega)
        have hMc1 : endCount M c = 1 := by omega
        exact ⟨M, hmk_clean L₁ L₂ hcl1.1 hcl2.1 (fun x _ => hcl1.2.1 x) (fun x _ => hcl1.2.2 x)
          (fun x _ => hcl2.2.1 x) (fun x _ => hcl2.2.2 x) M hdM hs1 hs2
          ⟨fun _ => hMc1, fun he => absurd (hdeg_c ▸ h1o.add_even h2e) (Nat.not_odd_iff_even.mpr he)⟩,
          hs1, hs2, fun ⟨_, ho2⟩ => absurd h2e (Nat.not_even_iff_odd.mpr ho2), fun ⟨he1, _⟩ => absurd he1 (Nat.not_even_iff_odd.mpr h1o)⟩
      · obtain ⟨M, hdM, hMc, hs1, hs2⟩ := hlift L₁ L₂ hcl1.1 hcl2.1 1 (by omega) (by omega)
        have hMc1 : endCount M c = 1 := by omega
        exact ⟨M, hmk_clean L₁ L₂ hcl1.1 hcl2.1 (fun x _ => hcl1.2.1 x) (fun x _ => hcl1.2.2 x)
          (fun x _ => hcl2.2.1 x) (fun x _ => hcl2.2.2 x) M hdM hs1 hs2
          ⟨fun _ => hMc1, fun he => absurd (hdeg_c ▸ h1o.add_even h2e) (Nat.not_odd_iff_even.mpr he)⟩,
          hs1, hs2, fun ⟨_, ho2⟩ => absurd h2e (Nat.not_even_iff_odd.mpr ho2), fun ⟨he1, _⟩ => absurd he1 (Nat.not_even_iff_odd.mpr h1o)⟩
    · -- Both odd: k = 1 gives ec_M(c) = 0!
      have hc1 := hcl1.2.1 c₁ h1o; have hc2 := hcl2.2.1 c₂ h2o
      obtain ⟨M, hdM, hMc, hs1, hs2⟩ := hlift L₁ L₂ hcl1.1 hcl2.1 1 (by omega) (by omega)
      have hMc0 : endCount M c = 0 := by omega
      exact ⟨M, hmk_clean L₁ L₂ hcl1.1 hcl2.1 (fun x _ => hcl1.2.1 x) (fun x _ => hcl1.2.2 x)
        (fun x _ => hcl2.2.1 x) (fun x _ => hcl2.2.2 x) M hdM hs1 hs2
        ⟨fun ho => absurd (hdeg_c ▸ h1o.add_odd h2o) (Nat.not_even_iff_odd.mpr ho), fun _ => Or.inl hMc0⟩,
        hs1, hs2, fun _ => hMc0, fun ⟨he1, _⟩ => absurd he1 (Nat.not_even_iff_odd.mpr h1o)⟩
  -- Helper: handle the case where `G₂` satisfies `HalfCleanAt` on `B₀₂` (and `insert c₂ B₀₂` if needed)!
  -- Split by whether `G₂` is an exceptional graph (`IsExcGraph G₂`) or satisfies full `HalfClean G₂`!
  by_cases hnot_exc : ¬ IsExcGraph G₂
  · have hhc2' : HalfClean G₂ := halfCleanExc_implies_halfClean_of_not_exc hnot_exc hhc2
    -- Case 1: `c ∉ B₀` OR `Odd (G₁.degree c₁) ∧ Odd (G₂.degree c₂)`!
    by_cases hsimple : c ∉ B₀ ∨ (Odd (G₁.degree c₁) ∧ Odd (G₂.degree c₂))
    · obtain ⟨L₁, hcl1, hh1⟩ := hhc1 B₀₁ hB01_ev
      obtain ⟨L₂, hcl2, hh2⟩ := hhc2' B₀₂ hB02_ev
      obtain ⟨M, hclM, hs1, hs2, hoo, _⟩ := hglue_clean L₁ L₂ hcl1 hcl2
      have hhit := hhits M L₁ L₂ hs1 hs2
      have hc_notI : c ∉ B₀ ∩ evenSupport G M := by
        rcases hsimple with hnc | hodd2
        · exact fun hm => hnc (Finset.mem_inter.mp hm).1
        · intro hm; have h2 := (mem_evenSupport.mp (Finset.mem_inter.mp hm).2).2
          rw [hoo hodd2] at h2; omega
      rw [if_neg hc_notI, add_zero] at hhit
      exact ⟨M, hclM, by omega⟩
    push Not at hsimple
    have hcB : c ∈ B₀ := hsimple.1
    have hc_evG : Even (G.degree c) := hB₀_ev c hcB
    have hboth_ev : Even (G₁.degree c₁) ∧ Even (G₂.degree c₂) := by
      rcases Nat.even_or_odd (G₁.degree c₁) with h1 | h1 <;> rcases Nat.even_or_odd (G₂.degree c₂) with h2 | h2
      · exact ⟨h1, h2⟩
      · exact absurd (hdeg_c ▸ h1.add_odd h2) (Nat.not_odd_iff_even.mpr hc_evG)
      · exact absurd (hdeg_c ▸ h1.add_even h2) (Nat.not_odd_iff_even.mpr hc_evG)
      · exact absurd h2 (hsimple.2 h1)
    have hc1_notB : c₁ ∉ B₀₁ := fun hm => (Finset.mem_filter.mp hm).2.1 rfl
    have hc2_notB : c₂ ∉ B₀₂ := fun hm => (Finset.mem_filter.mp hm).2.1 rfl
    have hB01c_ev : ∀ x ∈ insert c₁ B₀₁, Even (G₁.degree x) := fun x hx => by
      rcases Finset.mem_insert.mp hx with rfl | hx'; exact hboth_ev.1; exact hB01_ev x hx'
    have hB02c_ev : ∀ x ∈ insert c₂ B₀₂, Even (G₂.degree x) := fun x hx => by
      rcases Finset.mem_insert.mp hx with rfl | hx'; exact hboth_ev.2; exact hB02_ev x hx'
    -- 4 parity cases on `(|B₀₁|, |B₀₂|)`!
    rcases Nat.even_or_odd B₀₁.card with he1 | ho1 <;> rcases Nat.even_or_odd B₀₂.card with he2 | ho2
    · -- Both EVEN: run on `insert c₁ B₀₁` (odd!) and `insert c₂ B₀₂` (odd!)!
      obtain ⟨L₁, hcl1, hh1⟩ := hhc1 (insert c₁ B₀₁) hB01c_ev
      obtain ⟨L₂, hcl2, hh2⟩ := hhc2' (insert c₂ B₀₂) hB02c_ev
      obtain ⟨M, hclM, hs1, hs2, _, hee⟩ := hglue_clean L₁ L₂ hcl1 hcl2
      have hhit := hhits M L₁ L₂ hs1 hs2
      have hcard1 : (insert c₁ B₀₁).card = B₀₁.card + 1 := Finset.card_insert_of_notMem hc1_notB
      have hcard2 : (insert c₂ B₀₂).card = B₀₂.card + 1 := Finset.card_insert_of_notMem hc2_notB
      have hsplit1 : (insert c₁ B₀₁ ∩ evenSupport G₁ L₁).card =
          (B₀₁ ∩ evenSupport G₁ L₁).card + if c₁ ∈ evenSupport G₁ L₁ then 1 else 0 := by
        by_cases h : c₁ ∈ evenSupport G₁ L₁
        · rw [if_pos h, Finset.insert_inter_of_mem h, Finset.card_insert_of_notMem (fun hm => hc1_notB (Finset.mem_inter.mp hm).1)]
        · rw [if_neg h, add_zero, Finset.insert_inter_of_notMem h]
      have hsplit2 : (insert c₂ B₀₂ ∩ evenSupport G₂ L₂).card =
          (B₀₂ ∩ evenSupport G₂ L₂).card + if c₂ ∈ evenSupport G₂ L₂ then 1 else 0 := by
        by_cases h : c₂ ∈ evenSupport G₂ L₂
        · rw [if_pos h, Finset.insert_inter_of_mem h, Finset.card_insert_of_notMem (fun hm => hc2_notB (Finset.mem_inter.mp hm).1)]
        · rw [if_neg h, add_zero, Finset.insert_inter_of_notMem h]
      have hc_le : (if c ∈ B₀ ∩ evenSupport G M then 1 else 0) ≤
          (if c₁ ∈ evenSupport G₁ L₁ then 1 else 0) + (if c₂ ∈ evenSupport G₂ L₂ then 1 else 0) := by
        by_cases hM : c ∈ B₀ ∩ evenSupport G M
        · rw [if_pos hM]
          have h2M := (mem_evenSupport.mp (Finset.mem_inter.mp hM).2).2
          have hne : endCount L₁ c₁ ≠ endCount L₂ c₂ := fun heq => by have := (hee hboth_ev).1 heq; omega
          rcases hcl1.2.2 c₁ hboth_ev.1 with h1 | h1 <;> rcases hcl2.2.2 c₂ hboth_ev.2 with h2 | h2
          · exact absurd (h1.trans h2.symm) hne
          · rw [if_pos (mem_evenSupport.mpr ⟨hboth_ev.2, h2⟩)]; omega
          · rw [if_pos (mem_evenSupport.mpr ⟨hboth_ev.1, h1⟩)]; omega
          · exact absurd (h1.trans h2.symm) hne
        · rw [if_neg hM]; omega
      rw [if_pos hcB] at hB0_card
      rcases he1 with ⟨a, ha⟩; rcases he2 with ⟨b, hb⟩
      exact ⟨M, hclM, by omega⟩
    · -- `|B₀₁|` EVEN, `|B₀₂|` ODD: run on `insert c₁ B₀₁` (odd!) and `B₀₂` (odd!)!
      obtain ⟨L₁, hcl1, hh1⟩ := hhc1 (insert c₁ B₀₁) hB01c_ev
      obtain ⟨L₂, hcl2, hh2⟩ := hhc2' B₀₂ hB02_ev
      obtain ⟨M, hclM, hs1, hs2, _, _⟩ := hglue_clean L₁ L₂ hcl1 hcl2
      have hhit := hhits M L₁ L₂ hs1 hs2
      have hcard1 : (insert c₁ B₀₁).card = B₀₁.card + 1 := Finset.card_insert_of_notMem hc1_notB
      have hle1 : (B₀₁ ∩ evenSupport G₁ L₁).card ≤ (insert c₁ B₀₁ ∩ evenSupport G₁ L₁).card :=
        Finset.card_le_card (fun x hx => Finset.mem_inter.mpr
          ⟨Finset.mem_insert_of_mem (Finset.mem_inter.mp hx).1, (Finset.mem_inter.mp hx).2⟩)
      rw [if_pos hcB] at hB0_card
      rcases he1 with ⟨a, ha⟩; rcases ho2 with ⟨b, hb⟩
      have h1 : (if c ∈ B₀ ∩ evenSupport G M then 1 else 0) ≤ 1 := by split_ifs <;> omega
      exact ⟨M, hclM, by omega⟩
    · -- `|B₀₁|` ODD, `|B₀₂|` EVEN: run on `B₀₁` (odd!) and `insert c₂ B₀₂` (odd!)!
      obtain ⟨L₁, hcl1, hh1⟩ := hhc1 B₀₁ hB01_ev
      obtain ⟨L₂, hcl2, hh2⟩ := hhc2' (insert c₂ B₀₂) hB02c_ev
      obtain ⟨M, hclM, hs1, hs2, _, _⟩ := hglue_clean L₁ L₂ hcl1 hcl2
      have hhit := hhits M L₁ L₂ hs1 hs2
      have hcard2 : (insert c₂ B₀₂).card = B₀₂.card + 1 := Finset.card_insert_of_notMem hc2_notB
      have hle2 : (B₀₂ ∩ evenSupport G₂ L₂).card ≤ (insert c₂ B₀₂ ∩ evenSupport G₂ L₂).card :=
        Finset.card_le_card (fun x hx => Finset.mem_inter.mpr
          ⟨Finset.mem_insert_of_mem (Finset.mem_inter.mp hx).1, (Finset.mem_inter.mp hx).2⟩)
      rw [if_pos hcB] at hB0_card
      rcases ho1 with ⟨a, ha⟩; rcases he2 with ⟨b, hb⟩
      have h1 : (if c ∈ B₀ ∩ evenSupport G M then 1 else 0) ≤ 1 := by split_ifs <;> omega
      exact ⟨M, hclM, by omega⟩
    · -- Both ODD: run on `B₀₁` and `B₀₂`!
      obtain ⟨L₁, hcl1, hh1⟩ := hhc1 B₀₁ hB01_ev
      obtain ⟨L₂, hcl2, hh2⟩ := hhc2' B₀₂ hB02_ev
      obtain ⟨M, hclM, hs1, hs2, _, _⟩ := hglue_clean L₁ L₂ hcl1 hcl2
      have hhit := hhits M L₁ L₂ hs1 hs2
      rw [if_pos hcB] at hB0_card
      rcases ho1 with ⟨a, ha⟩; rcases ho2 with ⟨b, hb⟩
      have h1 : (if c ∈ B₀ ∩ evenSupport G M then 1 else 0) ≤ 1 := by split_ifs <;> omega
      exact ⟨M, hclM, by omega⟩
  -- Now `IsExcGraph G₂`: `IsK3 G₂ ∨ IsK5 G₂ ∨ IsK5MinusE G₂`!
  push Not at hnot_exc
  -- Helper for `Even (G₂.degree c₂)` (`K₃`, `K₅`, or even-`c₂` `K₅ - e`):
  -- If `c ∉ B₀` (or `Odd (G₁.degree c₁)`): `B₀₂ ⊊ evenVerts G₂` so `hhc2` gives `2 * |B₀₂ ∩ S₂| ≤ |B₀₂|` directly!
  -- If `c ∈ B₀` (so `Even (G₁.degree c₁)`): get `L₁` with `2 * |B₀₁ ∩ S₁| ≤ |B₀₁|`, split `L₁` at `c₁` if `ec₁ = 0`
  -- (since `Even (G₁.degree c₁)` and `0 < G₁.degree c₁` ⇒ `2 ≤ G₁.degree c₁`!), and get `L₂` with `ec₂(c₂) = 2`
  -- and `2 * |B₀₂ ∩ S₂| ≤ |B₀₂| + 1` (in fact `|B₀₂ ∩ S₂| ≤ |B₀₂| / 2` when `c₂` absorbs 1 hit!).
  have hdo_even_c2 : Even (G₂.degree c₂) →
      (∃ L₂ : List (PathPiece G₂), IsCleanDecomp G₂ L₂ ∧ endCount L₂ c₂ = 2 ∧
        2 * (B₀₂ ∩ evenSupport G₂ L₂).card ≤ B₀₂.card + 1) →
      ∃ L : List (PathPiece G), IsCleanDecomp G L ∧ 2 * (B₀ ∩ evenSupport G L).card ≤ B₀.card := by
    intro h2e hex_L2
    by_cases hcB : c ∈ B₀
    · have h1e : Even (G₁.degree c₁) := by
        have hcG := hB₀_ev c hcB; rw [hdeg_c] at hcG
        rcases hcG with ⟨m, hm⟩; rcases h2e with ⟨k, hk⟩; exact ⟨m - k, by omega⟩
      obtain ⟨L₁₀, hcl1₀, hh1₀⟩ := hhc1 B₀₁ hB01_ev
      -- Ensure `endCount L₁ c₁ = 2` (split at `c₁` if `endCount L₁₀ c₁ = 0`, using `2 ≤ G₁.degree c₁`)!
      have hL1_ex : ∃ L₁ : List (PathPiece G₁), IsCleanDecomp G₁ L₁ ∧ endCount L₁ c₁ = 2 ∧
          ∀ x : S₁, x ≠ c₁ → endCount L₁ x = endCount L₁₀ x := by
        rcases hcl1₀.2.2 c₁ h1e with h0 | h2
        · obtain ⟨L₁, hd1, hc1_eq, hne⟩ := split_at_internal_of_ec_lt_deg hcl1₀.1 (by omega : endCount L₁₀ c₁ < G₁.degree c₁)
          refine ⟨L₁, ⟨hd1, ?_, ?_⟩, by omega, hne⟩
          · intro x hx
            have hxc : x ≠ c₁ := fun h => by subst h; exact Nat.not_even_iff_odd.mpr hx h1e
            rw [hne x hxc]; exact hcl1₀.2.1 x hx
          · intro x hx
            by_cases hxc : x = c₁
            · subst hxc; exact Or.inr (by omega)
            · rw [hne x hxc]; exact hcl1₀.2.2 x hx
        · exact ⟨L₁₀, hcl1₀, h2, fun _ _ => rfl⟩
      obtain ⟨L₁, hcl1, hc1_2, h1_ne⟩ := hL1_ex
      obtain ⟨L₂, hcl2, hc2_2, hh2⟩ := hex_L2
      obtain ⟨M, hclM, hs1, hs2, _, hee⟩ := hglue_clean L₁ L₂ hcl1 hcl2
      have hMc0 : endCount M c = 0 := (hee ⟨h1e, h2e⟩).1 (hc1_2.trans hc2_2.symm)
      have hc_notI : c ∉ B₀ ∩ evenSupport G M := fun hm => by
        have h2 := (mem_evenSupport.mp (Finset.mem_inter.mp hm).2).2; omega
      have hhit := hhits M L₁ L₂ hs1 hs2
      rw [if_neg hc_notI, add_zero] at hhit
      have hS1_eq : B₀₁ ∩ evenSupport G₁ L₁ = B₀₁ ∩ evenSupport G₁ L₁₀ := by
        ext x; simp only [Finset.mem_inter, mem_evenSupport]
        have hxc : x ∈ B₀₁ → x ≠ c₁ := fun hx h => (Finset.mem_filter.mp hx).2.1 (congrArg Subtype.val h)
        constructor
        · rintro ⟨hxB, hev, hec⟩; exact ⟨hxB, hev, by rw [← h1_ne x (hxc hxB)]; exact hec⟩
        · rintro ⟨hxB, hev, hec⟩; exact ⟨hxB, hev, by rw [h1_ne x (hxc hxB)]; exact hec⟩
      rw [hS1_eq] at hhit; rw [if_pos hcB] at hB0_card
      exact ⟨M, hclM, by omega⟩
    · -- `c ∉ B₀`: `B₀₂ ≠ evenVerts G₂` (since `c₂ ∈ evenVerts G₂ \ B₀₂`) so `hhc2` gives exact `2 * |B₀₂ ∩ S₂| ≤ |B₀₂|`!
      obtain ⟨L₁, hcl1, hh1⟩ := hhc1 B₀₁ hB01_ev
      obtain ⟨L₂, hcl2, hh2⟩ := hhc2 B₀₂ hB02_ev
      have hne_ev : B₀₂ ≠ evenVerts G₂ := fun heq => by
        have hm : c₂ ∈ B₀₂ := heq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ c₂, h2e⟩
        exact (Finset.mem_filter.mp hm).2.1 rfl
      have hzero : (by classical exact if IsExcGraph G₂ ∧ B₀₂ = evenVerts G₂ then 1 else 0) = 0 := by
        classical exact if_neg (fun h => hne_ev h.2)
      rw [hzero, add_zero] at hh2
      obtain ⟨M, hclM, hs1, hs2, _, _⟩ := hglue_clean L₁ L₂ hcl1 hcl2
      have hc_notI : c ∉ B₀ ∩ evenSupport G M := fun hm => hcB (Finset.mem_inter.mp hm).1
      have hhit := hhits M L₁ L₂ hs1 hs2
      rw [if_neg hc_notI, add_zero] at hhit; rw [if_neg hcB, add_zero] at hB0_card
      exact ⟨M, hclM, by omega⟩
  rcases hnot_exc with hK3 | hK5 | hK5e
  · -- `IsK3 G₂`: `deg(c₂) = 2` (even), pick `w ≠ c₂` avoiding `w`!
    have h2e : Even (G₂.degree c₂) := by rw [isK3_degree hK3 c₂]; exact ⟨1, rfl⟩
    apply hdo_even_c2 h2e
    have hex_w : ∃ w : S₂, w ≠ c₂ ∧ (B₀₂.Nonempty → w ∈ B₀₂) := by
      by_cases hne : B₀₂.Nonempty
      · obtain ⟨w, hw⟩ := hne; exact ⟨w, fun h => (Finset.mem_filter.mp hw).2.1 (congrArg Subtype.val h), fun _ => hw⟩
      · have hpos : 0 < (Finset.univ.erase c₂).card := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ c₂), Finset.card_univ, hK3.1]; omega
        obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos
        exact ⟨w, (Finset.mem_erase.mp hw).1, fun h => absurd h hne⟩
    obtain ⟨w, hwc, hwB⟩ := hex_w
    obtain ⟨L₂, hcl2, hw_notS⟩ := k3_clean_avoiding hK3 w
    have hc2_ec2 : endCount L₂ c₂ = 2 := k3_ec2_of_avoid hK3 hwc hcl2 hw_notS
    refine ⟨L₂, hcl2, hc2_ec2, ?_⟩
    by_cases hne : B₀₂.Nonempty
    · have hsub : B₀₂ ∩ evenSupport G₂ L₂ ⊆ B₀₂.erase w := fun x hx =>
        Finset.mem_erase.mpr ⟨fun h => hw_notS (h ▸ (Finset.mem_inter.mp hx).2), (Finset.mem_inter.mp hx).1⟩
      have hle := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem (hwB hne)] at hle
      have hle2 : B₀₂.card ≤ 2 := by
        have hsub2 : B₀₂ ⊆ Finset.univ.erase c₂ := fun x hx =>
          Finset.mem_erase.mpr ⟨fun h => (Finset.mem_filter.mp hx).2.1 (congrArg Subtype.val h), Finset.mem_univ x⟩
        calc B₀₂.card ≤ (Finset.univ.erase c₂).card := Finset.card_le_card hsub2
          _ = 2 := by rw [Finset.card_erase_of_mem (Finset.mem_univ c₂), Finset.card_univ, hK3.1]
      omega
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp
  · -- `IsK5 G₂`: `deg(c₂) = 4` (even), pick two distinct `z₀, z₁ ≠ c₂` avoiding both!
    have h2e : Even (G₂.degree c₂) := by rw [isK5_degree hK5 c₂]; exact ⟨2, rfl⟩
    apply hdo_even_c2 h2e
    have hB02_sub : B₀₂ ⊆ Finset.univ.erase c₂ := fun x hx =>
      Finset.mem_erase.mpr ⟨fun h => (Finset.mem_filter.mp hx).2.1 (congrArg Subtype.val h), Finset.mem_univ x⟩
    have her4 : (Finset.univ.erase c₂).card = 4 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ c₂), Finset.card_univ, hK5.1]
    have hB02_le4 : B₀₂.card ≤ 4 := her4 ▸ Finset.card_le_card hB02_sub
    have hex_z : ∃ z₀ z₁ : S₂, z₀ ≠ z₁ ∧ z₀ ≠ c₂ ∧ z₁ ≠ c₂ ∧
        (2 ≤ B₀₂.card → z₀ ∈ B₀₂ ∧ z₁ ∈ B₀₂) ∧ (B₀₂.card = 1 → z₀ ∈ B₀₂) := by
      by_cases h2 : 2 ≤ B₀₂.card
      · obtain ⟨z₀, hz0⟩ := Finset.card_pos.mp (by omega : 0 < B₀₂.card)
        obtain ⟨z₁, hz1⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hz0]; omega : 0 < (B₀₂.erase z₀).card)
        exact ⟨z₀, z₁, (Finset.mem_erase.mp hz1).1.symm, (Finset.mem_erase.mp (hB02_sub hz0)).1,
          (Finset.mem_erase.mp (hB02_sub (Finset.mem_of_mem_erase hz1))).1,
          fun _ => ⟨hz0, Finset.mem_of_mem_erase hz1⟩, fun h => by omega⟩
      · by_cases h1 : B₀₂.card = 1
        · obtain ⟨z₀, hz0⟩ := Finset.card_pos.mp (by omega : 0 < B₀₂.card)
          have hz0_c : z₀ ≠ c₂ := (Finset.mem_erase.mp (hB02_sub hz0)).1
          have hpos : 0 < ((Finset.univ.erase c₂).erase z₀).card := by
            rw [Finset.card_erase_of_mem (hB02_sub hz0), her4]; omega
          obtain ⟨z₁, hz1⟩ := Finset.card_pos.mp hpos
          exact ⟨z₀, z₁, (Finset.mem_erase.mp hz1).1.symm, hz0_c,
            (Finset.mem_erase.mp (Finset.mem_of_mem_erase hz1)).1, fun h => by omega, fun _ => hz0⟩
        · obtain ⟨z₀, hz0⟩ := Finset.card_pos.mp (by omega : 0 < (Finset.univ.erase c₂).card)
          obtain ⟨z₁, hz1⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hz0, her4]; omega : 0 < ((Finset.univ.erase c₂).erase z₀).card)
          exact ⟨z₀, z₁, (Finset.mem_erase.mp hz1).1.symm, (Finset.mem_erase.mp hz0).1,
            (Finset.mem_erase.mp (Finset.mem_of_mem_erase hz1)).1, fun h => by omega, fun h => by omega⟩
    obtain ⟨z₀, z₁, hz01, hz0c, hz1c, hge2, heq1⟩ := hex_z
    obtain ⟨L₂, hcl2, hz0_not, hz1_not⟩ := k5_clean_avoiding_two hK5 hz01
    have hc2_ec2 : endCount L₂ c₂ = 2 := k5_ec2_of_avoid_two hK5 hz01 hz0c hz1c hcl2 hz0_not hz1_not
    refine ⟨L₂, hcl2, hc2_ec2, ?_⟩
    by_cases h2 : 2 ≤ B₀₂.card
    · have ⟨hz0B, hz1B⟩ := hge2 h2
      have hsub : B₀₂ ∩ evenSupport G₂ L₂ ⊆ (B₀₂.erase z₀).erase z₁ := fun x hx =>
        Finset.mem_erase.mpr ⟨fun h => hz1_not (h ▸ (Finset.mem_inter.mp hx).2),
          Finset.mem_erase.mpr ⟨fun h => hz0_not (h ▸ (Finset.mem_inter.mp hx).2), (Finset.mem_inter.mp hx).1⟩⟩
      have hle := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hz01.symm, hz1B⟩), Finset.card_erase_of_mem hz0B] at hle
      omega
    · by_cases h1 : B₀₂.card = 1
      · have hz0B := heq1 h1
        have hsub : B₀₂ ∩ evenSupport G₂ L₂ ⊆ B₀₂.erase z₀ := fun x hx =>
          Finset.mem_erase.mpr ⟨fun h => hz0_not (h ▸ (Finset.mem_inter.mp hx).2), (Finset.mem_inter.mp hx).1⟩
        have hle := Finset.card_le_card hsub; rw [Finset.card_erase_of_mem hz0B] at hle; omega
      · have h0 : B₀₂ = ∅ := Finset.card_eq_zero.mp (by omega)
        rw [h0]; simp
  · -- `IsK5MinusE G₂`! Split on `Even (G₂.degree c₂)` vs `Odd (G₂.degree c₂)`!
    obtain ⟨hcard5, o₁, o₂, ho12, hadj5⟩ := hK5e
    rcases Nat.even_or_odd (G₂.degree c₂) with h2e | h2o
    · -- `c₂` is EVEN in `K₅ - e` (`c₂ ∉ {o₁, o₂}`)!
      have hc2_ne : c₂ ≠ o₁ ∧ c₂ ≠ o₂ := by
        have hd := isK5MinusE_degree hcard5 ho12 hadj5 c₂
        by_contra h; push Not at h
        have hor : c₂ = o₁ ∨ c₂ = o₂ := by by_cases h1 : c₂ = o₁; exact Or.inl h1; exact Or.inr (h h1)
        rw [if_pos hor] at hd; rcases h2e with ⟨k, hk⟩; omega
      apply hdo_even_c2 h2e
      have hB02_sub : B₀₂ ⊆ ((Finset.univ.erase o₁).erase o₂).erase c₂ := fun x hx => by
        have hx_ev := hB02_ev x hx
        have hx_ne : x ≠ o₁ ∧ x ≠ o₂ := by
          have hd := isK5MinusE_degree hcard5 ho12 hadj5 x
          by_contra h; push Not at h
          have hor : x = o₁ ∨ x = o₂ := by by_cases h1 : x = o₁; exact Or.inl h1; exact Or.inr (h h1)
          rw [if_pos hor] at hd; rcases hx_ev with ⟨k, hk⟩; omega
        exact Finset.mem_erase.mpr ⟨fun h => (Finset.mem_filter.mp hx).2.1 (congrArg Subtype.val h),
          Finset.mem_erase.mpr ⟨hx_ne.2, Finset.mem_erase.mpr ⟨hx_ne.1, Finset.mem_univ x⟩⟩⟩
      have hE2_card : (((Finset.univ.erase o₁).erase o₂).erase c₂).card = 2 := by
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hc2_ne.2, Finset.mem_erase.mpr ⟨hc2_ne.1, Finset.mem_univ c₂⟩⟩),
          Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨ho12.symm, Finset.mem_univ o₂⟩),
          Finset.card_erase_of_mem (Finset.mem_univ o₁), Finset.card_univ, hcard5]
      have hB02_le2 : B₀₂.card ≤ 2 := hE2_card ▸ Finset.card_le_card hB02_sub
      have hex_z : ∃ z₀ : S₂, z₀ ≠ o₁ ∧ z₀ ≠ o₂ ∧ z₀ ≠ c₂ ∧ (B₀₂.Nonempty → z₀ ∈ B₀₂) := by
        by_cases hne : B₀₂.Nonempty
        · obtain ⟨z₀, hz0⟩ := hne
          have hm := hB02_sub hz0
          simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hm
          exact ⟨z₀, hm.2.2, hm.2.1, hm.1, fun _ => hz0⟩
        · obtain ⟨z₀, hz0⟩ := Finset.card_pos.mp (by omega : 0 < (((Finset.univ.erase o₁).erase o₂).erase c₂).card)
          simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hz0
          exact ⟨z₀, hz0.2.2, hz0.2.1, hz0.1, fun h => absurd h hne⟩
      obtain ⟨z₀, hz01, hz02, hz0c, hz0B⟩ := hex_z
      obtain ⟨L₂, hcl2, hz0_not⟩ := k5MinusE_clean_avoiding hcard5 ho12 hadj5 hz01 hz02
      have hc2_ec2 : endCount L₂ c₂ = 2 :=
        k5MinusE_ec2_of_avoid hcard5 ho12 hadj5 hc2_ne.1 hc2_ne.2 hz01 hz02 hz0c hcl2 hz0_not
      refine ⟨L₂, hcl2, hc2_ec2, ?_⟩
      by_cases hne : B₀₂.Nonempty
      · have hsub : B₀₂ ∩ evenSupport G₂ L₂ ⊆ B₀₂.erase z₀ := fun x hx =>
          Finset.mem_erase.mpr ⟨fun h => hz0_not (h ▸ (Finset.mem_inter.mp hx).2), (Finset.mem_inter.mp hx).1⟩
        have hle := Finset.card_le_card hsub; rw [Finset.card_erase_of_mem (hz0B hne)] at hle; omega
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp
    · -- `c₂` is ODD in `K₅ - e` (`c₂ ∈ {o₁, o₂}`): `2 ≤ G₁.degree c₁` by `hk5e_ok`!
      have hdeg1_ge2 : 2 ≤ G₁.degree c₁ := hk5e_ok ⟨hcard5, o₁, o₂, ho12, hadj5⟩ h2o
      -- Orient `(o₁, o₂)` so `c₂ = o₁`!
      obtain ⟨o', hco', hadj5'⟩ : ∃ o' : S₂, c₂ ≠ o' ∧ ∀ u v : S₂, u ≠ v → (G₂.Adj u v ↔ s(u, v) ≠ s(c₂, o')) := by
        have hd := isK5MinusE_degree hcard5 ho12 hadj5 c₂
        by_cases h1 : c₂ = o₁
        · subst h1; exact ⟨o₂, ho12, hadj5⟩
        · by_cases h2 : c₂ = o₂
          · subst h2; exact ⟨o₁, ho12.symm, fun u v huv => by rw [hadj5 u v huv, Sym2.eq_swap (a := o₁) (b := c₂)]⟩
          · rw [if_neg (not_or.mpr ⟨h1, h2⟩)] at hd; exfalso; exact Nat.not_even_iff_odd.mpr h2o ⟨2, hd⟩
      obtain ⟨P1, P2, P3, e₁, e₂, e₃, hd2, _, _, he1c, he1o, he2c, he2o, he3c, he3o,
        _, _, _, hec_c2, hec_o', hec_e1, hec_e2, hec_e3, hall5⟩ :=
        k5MinusE_decomp_ec3 hcard5 hco' hadj5'
      let L₂ : List (PathPiece G₂) := [P1, P2, P3]
      change endCount L₂ c₂ = 3 at hec_c2
      change endCount L₂ o' = 1 at hec_o'
      change endCount L₂ e₁ = 2 at hec_e1
      change endCount L₂ e₂ = 0 at hec_e2
      change endCount L₂ e₃ = 0 at hec_e3
      have h2_other_o : ∀ x : S₂, x.1 ≠ c → Odd (G₂.degree x) → endCount L₂ x = 1 := by
        intro x hxc hxo
        rcases hall5 x with hx | hx | hx | hx | hx
        · exact absurd (congrArg Subtype.val hx) hxc
        · rw [hx]; exact hec_o'
        · have hd := isK5MinusE_degree hcard5 hco' hadj5' e₁
          rw [if_neg (not_or.mpr ⟨he1c, he1o⟩)] at hd
          rw [hx] at hxo; exact absurd ⟨2, hd⟩ (Nat.not_even_iff_odd.mpr hxo)
        · have hd := isK5MinusE_degree hcard5 hco' hadj5' e₂
          rw [if_neg (not_or.mpr ⟨he2c, he2o⟩)] at hd
          rw [hx] at hxo; exact absurd ⟨2, hd⟩ (Nat.not_even_iff_odd.mpr hxo)
        · have hd := isK5MinusE_degree hcard5 hco' hadj5' e₃
          rw [if_neg (not_or.mpr ⟨he3c, he3o⟩)] at hd
          rw [hx] at hxo; exact absurd ⟨2, hd⟩ (Nat.not_even_iff_odd.mpr hxo)
      have h2_other_e : ∀ x : S₂, x.1 ≠ c → Even (G₂.degree x) → endCount L₂ x = 0 ∨ endCount L₂ x = 2 := by
        intro x hxc hxe
        rcases hall5 x with hx | hx | hx | hx | hx
        · exact absurd (congrArg Subtype.val hx) hxc
        · have hd := isK5MinusE_degree hcard5 hco' hadj5' o'
          rw [if_pos (Or.inr rfl)] at hd
          rw [hx] at hxe; exact absurd hxe (by rw [hd]; decide)
        · rw [hx]; exact Or.inr hec_e1
        · rw [hx]; exact Or.inl hec_e2
        · rw [hx]; exact Or.inl hec_e3
      have hS2_le1 : (B₀₂ ∩ evenSupport G₂ L₂).card ≤ 1 := by
        have hsub : B₀₂ ∩ evenSupport G₂ L₂ ⊆ {e₁} := by
          intro x hx
          have hxc : x ≠ c₂ := fun h => (Finset.mem_filter.mp (Finset.mem_inter.mp hx).1).2.1 (congrArg Subtype.val h)
          have h2x := (mem_evenSupport.mp (Finset.mem_inter.mp hx).2).2
          rcases hall5 x with hx' | hx' | hx' | hx' | hx'
          · exact absurd hx' hxc
          · rw [hx'] at h2x; omega
          · rw [hx']; exact Finset.mem_singleton_self e₁
          · rw [hx'] at h2x; omega
          · rw [hx'] at h2x; omega
        exact (Finset.card_le_card hsub).trans (by simp)
      -- If `|B₀₂| ≤ 2`: `hhc2` already gives `2 * |B₀₂ ∩ S₂| ≤ |B₀₂|` (since `B₀₂ ≠ evenVerts G₂`!) — wait,
      -- if `|B₀₂| = 3`, `L₂` has `|(B₀₂ ∩ S₂)| ≤ 1` (`2 * 1 = 2 ≤ 3`)!
      -- Split on `B₀₂.card = 3` vs `B₀₂.card ≤ 2`!
      by_cases hB2_3 : B₀₂.card = 3
      · obtain ⟨L₁₀, hcl1₀, hh1₀⟩ := hhc1 B₀₁ hB01_ev
        rcases Nat.even_or_odd (G₁.degree c₁) with h1e | h1o
        · -- `G₁` even at `c₁` (`≥ 2`), `G₂` odd at `c₂` ⇒ `G` ODD at `c` (`c ∉ B₀`!)!
          have hc_notB : c ∉ B₀ := fun hm =>
            Nat.not_even_iff_odd.mpr (hdeg_c ▸ h1e.add_odd h2o) (hB₀_ev c hm)
          -- Split `L₁₀` at `c₁` if `ec = 0` to get `ec = 2`, then glue `k = 2` with `ec(c₂) = 3` ⇒ `ec_M(c) = 1`!
          have hL1_ex : ∃ L₁ : List (PathPiece G₁), IsCleanDecomp G₁ L₁ ∧ endCount L₁ c₁ = 2 ∧
              ∀ x : S₁, x ≠ c₁ → endCount L₁ x = endCount L₁₀ x := by
            rcases hcl1₀.2.2 c₁ h1e with h0 | h2
            · obtain ⟨L₁, hd1, hc1_eq, hne⟩ := split_at_internal_of_ec_lt_deg hcl1₀.1 (by omega : endCount L₁₀ c₁ < G₁.degree c₁)
              refine ⟨L₁, ⟨hd1, ?_, ?_⟩, by omega, hne⟩
              · intro x hx
                have hxc : x ≠ c₁ := fun h => by subst h; exact Nat.not_even_iff_odd.mpr hx h1e
                rw [hne x hxc]; exact hcl1₀.2.1 x hx
              · intro x hx
                by_cases hxc : x = c₁
                · subst hxc; exact Or.inr (by omega)
                · rw [hne x hxc]; exact hcl1₀.2.2 x hx
            · exact ⟨L₁₀, hcl1₀, h2, fun _ _ => rfl⟩
          obtain ⟨L₁, hcl1, hc1_2, h1_ne⟩ := hL1_ex
          obtain ⟨M, hdM, hMc, hs1, hs2⟩ := hlift L₁ L₂ hcl1.1 hd2 2 (by omega) (by omega)
          have hMc1 : endCount M c = 1 := by omega
          have hclM : IsCleanDecomp G M :=
            hmk_clean L₁ L₂ hcl1.1 hd2 (fun x _ => hcl1.2.1 x) (fun x _ => hcl1.2.2 x)
              h2_other_o h2_other_e M hdM hs1 hs2
              ⟨fun _ => hMc1, fun he => absurd (hdeg_c ▸ h1e.add_odd h2o) (Nat.not_odd_iff_even.mpr he)⟩
          have hhit := hhits M L₁ L₂ hs1 hs2
          have hc_notI : c ∉ B₀ ∩ evenSupport G M := fun hm => hc_notB (Finset.mem_inter.mp hm).1
          rw [if_neg hc_notI, add_zero] at hhit; rw [if_neg hc_notB, add_zero] at hB0_card
          have hS1_eq : B₀₁ ∩ evenSupport G₁ L₁ = B₀₁ ∩ evenSupport G₁ L₁₀ := by
            ext x; simp only [Finset.mem_inter, mem_evenSupport]
            have hxc : x ∈ B₀₁ → x ≠ c₁ := fun hx h => (Finset.mem_filter.mp hx).2.1 (congrArg Subtype.val h)
            constructor
            · rintro ⟨hxB, hev, hec⟩; exact ⟨hxB, hev, by rw [← h1_ne x (hxc hxB)]; exact hec⟩
            · rintro ⟨hxB, hev, hec⟩; exact ⟨hxB, hev, by rw [h1_ne x (hxc hxB)]; exact hec⟩
          rw [hS1_eq] at hhit
          exact ⟨M, hclM, by omega⟩
        · -- `G₁` odd at `c₁` (`≥ 3` since `≥ 2` and odd!), `G₂` odd at `c₂` ⇒ `G` EVEN at `c`!
          -- Split `L₁₀` at `c₁` (`ec = 1 → 3`), then glue `k = 3` with `ec(c₂) = 3` ⇒ `ec_M(c) = 0`!
          have hc1_1 : endCount L₁₀ c₁ = 1 := hcl1₀.2.1 c₁ h1o
          have hdeg1_ge3 : 3 ≤ G₁.degree c₁ := by rcases h1o with ⟨k, hk⟩; omega
          obtain ⟨L₁, hd1, hc1_3, h1_ne⟩ := split_at_internal_of_ec_lt_deg hcl1₀.1 (by omega : endCount L₁₀ c₁ < G₁.degree c₁)
          obtain ⟨M, hdM, hMc, hs1, hs2⟩ := hlift L₁ L₂ hd1 hd2 3 (by omega) (by omega)
          have hMc0 : endCount M c = 0 := by omega
          have hclM : IsCleanDecomp G M :=
            hmk_clean L₁ L₂ hd1 hd2
              (fun x hxc hx => by rw [h1_ne x (fun h => hxc (congrArg Subtype.val h))]; exact hcl1₀.2.1 x hx)
              (fun x hxc hx => by rw [h1_ne x (fun h => hxc (congrArg Subtype.val h))]; exact hcl1₀.2.2 x hx)
              h2_other_o h2_other_e M hdM hs1 hs2
              ⟨fun ho => absurd (hdeg_c ▸ h1o.add_odd h2o) (Nat.not_even_iff_odd.mpr ho), fun _ => Or.inl hMc0⟩
          have hhit := hhits M L₁ L₂ hs1 hs2
          have hc_notI : c ∉ B₀ ∩ evenSupport G M := fun hm => by
            have h2 := (mem_evenSupport.mp (Finset.mem_inter.mp hm).2).2; omega
          rw [if_neg hc_notI, add_zero] at hhit
          have hS1_eq : B₀₁ ∩ evenSupport G₁ L₁ = B₀₁ ∩ evenSupport G₁ L₁₀ := by
            ext x; simp only [Finset.mem_inter, mem_evenSupport]
            have hxc : x ∈ B₀₁ → x ≠ c₁ := fun hx h => (Finset.mem_filter.mp hx).2.1 (congrArg Subtype.val h)
            constructor
            · rintro ⟨hxB, hev, hec⟩; exact ⟨hxB, hev, by rw [← h1_ne x (hxc hxB)]; exact hec⟩
            · rintro ⟨hxB, hev, hec⟩; exact ⟨hxB, hev, by rw [h1_ne x (hxc hxB)]; exact hec⟩
          rw [hS1_eq] at hhit
          exact ⟨M, hclM, by omega⟩
      · -- `B₀₂.card ≤ 2`, so `B₀₂ ≠ evenVerts G₂` (`|evenVerts G₂| = 3`)!
        have hev_card : (evenVerts G₂).card = 3 := by
          have hev_eq : evenVerts G₂ = (Finset.univ.erase o₁).erase o₂ := by
            ext x; simp only [evenVerts, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
            rw [isK5MinusE_degree hcard5 ho12 hadj5 x]
            by_cases h : x = o₁ ∨ x = o₂
            · rw [if_pos h]
              exact ⟨fun he => absurd he (by decide),
                fun ⟨h2, h1, _⟩ => False.elim (by rcases h with rfl | rfl; exact h1 rfl; exact h2 rfl)⟩
            · rw [if_neg h]; push Not at h; exact ⟨fun _ => ⟨h.2, h.1, trivial⟩, fun _ => ⟨2, rfl⟩⟩
          rw [hev_eq, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨ho12.symm, Finset.mem_univ o₂⟩),
            Finset.card_erase_of_mem (Finset.mem_univ o₁), Finset.card_univ, hcard5]
        have hne_ev : B₀₂ ≠ evenVerts G₂ := fun heq => hB2_3 (heq ▸ hev_card)
        obtain ⟨L₁, hcl1, hh1⟩ := hhc1 B₀₁ hB01_ev
        obtain ⟨L₂, hcl2, hh2⟩ := hhc2 B₀₂ hB02_ev
        have hzero : (by classical exact if IsExcGraph G₂ ∧ B₀₂ = evenVerts G₂ then 1 else 0) = 0 := by
          classical exact if_neg (fun h => hne_ev h.2)
        rw [hzero, add_zero] at hh2
        obtain ⟨M, hclM, hs1, hs2, hoo, _⟩ := hglue_clean L₁ L₂ hcl1 hcl2
        have hc_notI : c ∉ B₀ ∩ evenSupport G M := by
          intro hm
          rcases Nat.even_or_odd (G₁.degree c₁) with h1e | h1o
          · exact Nat.not_even_iff_odd.mpr (hdeg_c ▸ h1e.add_odd h2o) (hB₀_ev c (Finset.mem_inter.mp hm).1)
          · have h2 := (mem_evenSupport.mp (Finset.mem_inter.mp hm).2).2
            rw [hoo ⟨h1o, h2o⟩] at h2; omega
        have hhit := hhits M L₁ L₂ hs1 hs2
        rw [if_neg hc_notI, add_zero] at hhit
        exact ⟨M, hclM, by omega⟩

/- ## 4A. Non-Pendant Cut-Vertex 8-Vertex Graphs (`halfClean_of_cutVertex_minDeg2_card_eight`) -/

private lemma c1_to_c5_halfCleanExc {W : Type*} [Fintype W] [DecidableEq W]
    {G : SimpleGraph W} [DecidableRel G.Adj]
    (h : C1HCBase.HalfCleanExc G) : C5HalfCleanCore.HalfCleanExc G := by
  classical
  intro B₀ hB₀
  have hiff_exc : C1HCBase.IsExcGraph G ↔ C5HalfCleanCore.IsExcGraph G := by
    constructor
    · rintro (h3 | h5 | ⟨hc5, o₁, o₂, hne, hna, hall⟩)
      · exact Or.inl h3
      · exact Or.inr (Or.inl h5)
      · refine Or.inr (Or.inr ⟨hc5, o₁, o₂, hne, fun u v huv => ⟨fun hadj hs => ?_, hall u v huv⟩⟩)
        rw [Sym2.eq_iff] at hs
        rcases hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hna hadj
        · exact hna hadj.symm
    · rintro (h3 | h5 | ⟨hc5, o₁, o₂, hne, hall⟩)
      · exact Or.inl h3
      · exact Or.inr (Or.inl h5)
      · exact Or.inr (Or.inr ⟨hc5, o₁, o₂, hne, fun hadj => (hall o₁ o₂ hne).mp hadj rfl,
          fun u v huv hs => (hall u v huv).mpr hs⟩)
  obtain ⟨h1, h2⟩ := h B₀ hB₀
  by_cases hex : C5HalfCleanCore.IsExcGraph G ∧ B₀ = evenVerts G
  · rw [if_pos hex]; exact h2
  · rw [if_neg hex, add_zero]
    apply h1
    rintro ⟨he1, hall⟩
    apply hex; refine ⟨hiff_exc.mp he1, ?_⟩
    ext v; simp only [evenVerts, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨hB₀ v, hall v⟩

private lemma connected_induce_of_cut_side {W : Type*} [Fintype W] [DecidableEq W]
    {G : SimpleGraph W} (hconn : G.Connected) (c : W)
    (P : W → Prop) (hPc : P c)
    (hsep : ∀ x y : W, G.Adj x y → P x → ¬ P y → x = c) :
    (G.induce {x : W | P x}).Connected ∧ (G.induce {x : W | x = c ∨ ¬ P x}).Connected := by
  classical
  have hwalk_no_c : ∀ {a : W} (w : G.Walk a c), w.IsPath → ∀ z ∈ w.support.dropLast, z ≠ c := by
    intro a w hw z hz hzc
    rcases hzc with rfl
    have hnd := hw.support_nodup
    have hlast : w.support.getLast (Walk.support_ne_nil w) = z := Walk.getLast_support w
    have hsplit : w.support = w.support.dropLast ++ [z] := by
      have h1 := List.dropLast_append_getLast (Walk.support_ne_nil w)
      rw [hlast] at h1; exact h1.symm
    rw [hsplit, List.nodup_append] at hnd
    exact hnd.2.2 z hz z List.mem_cons_self rfl
  have hreach1 : ∀ x : {x : W | P x}, (G.induce {x : W | P x}).Reachable x ⟨c, hPc⟩ := by
    intro ⟨x, hPx⟩
    obtain ⟨p0⟩ := hconn x c
    let q := p0.toPath.1
    have hq_path : q.IsPath := p0.toPath.2
    have hq_P : ∀ z ∈ q.support, P z := by
      have haux : ∀ {a b : W} (w : G.Walk a b), b = c → P a →
          (∀ z ∈ w.support.dropLast, z ≠ c) → ∀ z ∈ w.support, P z := by
        intro a b w
        induction w with
        | nil => intro _ hPa _ z hz; simp at hz; exact hz ▸ hPa
        | @cons u v _ huv rest ih =>
          intro hb hPa hne z hz
          rw [Walk.support_cons, List.mem_cons] at hz
          rcases hz with rfl | hz'
          · exact hPa
          · have huc : u ≠ c := by
              have hu_dl : u ∈ (Walk.cons huv rest).support.dropLast := by
                rw [Walk.support_cons, List.dropLast_cons_of_ne_nil (Walk.support_ne_nil rest)]
                exact List.mem_cons_self
              exact hne u hu_dl
            have hPv : P v := by by_contra hnPv; exact huc (hsep u v huv hPa hnPv)
            have hne_rest : ∀ y ∈ rest.support.dropLast, y ≠ c := fun y hy => by
              apply hne y
              rw [Walk.support_cons, List.dropLast_cons_of_ne_nil (Walk.support_ne_nil rest)]
              exact List.mem_cons_of_mem u hy
            exact ih hb hPv hne_rest z hz'
      exact haux q rfl hPx (hwalk_no_c q hq_path)
    exact ⟨q.induce {x : W | P x} hq_P⟩
  have hreach2 : ∀ x : {x : W | x = c ∨ ¬ P x}, (G.induce {x : W | x = c ∨ ¬ P x}).Reachable x ⟨c, Or.inl rfl⟩ := by
    intro ⟨x, hSx⟩
    by_cases hxc : x = c
    · subst hxc; exact Reachable.refl _
    · have hnPx : ¬ P x := hSx.resolve_left hxc
      obtain ⟨p0⟩ := hconn x c
      let q := p0.toPath.1
      have hq_path : q.IsPath := p0.toPath.2
      have hq_S : ∀ z ∈ q.support, z = c ∨ ¬ P z := by
        have haux : ∀ {a b : W} (w : G.Walk a b), b = c → (a = c ∨ ¬ P a) →
            (∀ z ∈ w.support.dropLast, z ≠ c) → ∀ z ∈ w.support, z = c ∨ ¬ P z := by
          intro a b w
          induction w with
          | nil => intro _ hSa _ z hz; simp at hz; exact hz ▸ hSa
          | @cons u v _ huv rest ih =>
            intro hb hSa hne z hz
            rw [Walk.support_cons, List.mem_cons] at hz
            rcases hz with rfl | hz'
            · exact hSa
            · have huc : u ≠ c := by
                have hu_dl : u ∈ (Walk.cons huv rest).support.dropLast := by
                  rw [Walk.support_cons, List.dropLast_cons_of_ne_nil (Walk.support_ne_nil rest)]
                  exact List.mem_cons_self
                exact hne u hu_dl
              have hnPu : ¬ P u := hSa.resolve_left huc
              have hSv : v = c ∨ ¬ P v := by
                by_cases hPv : P v
                · exact Or.inl (hsep v u huv.symm hPv hnPu)
                · exact Or.inr hPv
              have hne_rest : ∀ y ∈ rest.support.dropLast, y ≠ c := fun y hy => by
                apply hne y
                rw [Walk.support_cons, List.dropLast_cons_of_ne_nil (Walk.support_ne_nil rest)]
                exact List.mem_cons_of_mem u hy
              exact ih hb hSv hne_rest z hz'
        exact haux q rfl (Or.inr hnPx) (hwalk_no_c q hq_path)
      exact ⟨q.induce {x : W | x = c ∨ ¬ P x} hq_S⟩
  refine ⟨@SimpleGraph.Connected.mk _ _ (fun a b => (hreach1 a).trans (hreach1 b).symm) ⟨⟨c, hPc⟩⟩,
    @SimpleGraph.Connected.mk _ _ (fun a b => (hreach2 a).trans (hreach2 b).symm) ⟨⟨c, Or.inl rfl⟩⟩⟩

private lemma halfClean_of_connected_card_four_or_six {W : Type*} [Fintype W] [DecidableEq W]
    (G : SimpleGraph W) [DecidableRel G.Adj]
    (hconn : G.Connected) (hcard : Fintype.card W = 4 ∨ Fintype.card W = 6) :
    HalfClean G := by
  rcases hcard with h4 | h6
  · have hhc := c1_to_c5_halfCleanExc (C1HCBase.halfCleanExc_of_card_le_five hconn (by omega))
    have hnot : ¬ IsExcGraph G := by
      rintro (h3 | h5 | h5e)
      · have := h3.1; omega
      · have := h5.1; omega
      · have := h5e.1; omega
    exact halfCleanExc_implies_halfClean_of_not_exc hnot hhc
  · have hΔ5 : ∀ v : W, G.degree v ≤ 5 := fun v => by have := G.degree_lt_card_verts v; omega
    exact halfClean_of_connected_card_ge_six_deg_le_five G hconn (by omega) hΔ5

/-- **Non-Pendant Cut-Vertex 8-Vertex `HalfClean` Theorem:**
Every connected 8-vertex graph `G` with a cut-vertex and `δ(G) ≥ 2` satisfies `HalfClean G`! -/
theorem halfClean_of_cutVertex_minDeg2_card_eight {W : Type*} [Fintype W] [DecidableEq W]
    (G : SimpleGraph W) [DecidableRel G.Adj]
    (hcard : Fintype.card W = 8) (hconn : G.Connected) (hnot2c : ¬ IsTwoConnected G)
    (hmin2 : ∀ v : W, 2 ≤ G.degree v) :
    HalfClean G := by
  classical
  -- Extract cut-vertex `c` (`¬ (G.induce {x | x ≠ c}).Connected`)!
  have hcut : ∃ c : W, ¬ (G.induce {x : W | x ≠ c}).Connected := by
    by_contra hall; push Not at hall
    exact hnot2c ⟨by omega, hconn, hall⟩
  obtain ⟨c, hc_disconn⟩ := hcut
  let H := G.induce {x : W | x ≠ c}
  have hH_card : Fintype.card {x : W // x ≠ c} = 7 := by
    have h1 : Fintype.card {x : W // x = c} = 1 := Fintype.card_unique
    rw [Fintype.card_subtype_compl, h1, hcard]
  have hH_ne : Nonempty {x : W // x ≠ c} := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨a₀⟩ := hH_ne
  -- Since `H` is not connected, there exists `b₀` not reachable from `a₀` in `H`!
  have hb0_ex : ∃ b₀ : {x : W // x ≠ c}, ¬ H.Reachable a₀ b₀ := by
    by_contra hall; push Not at hall
    exact hc_disconn (@SimpleGraph.Connected.mk _ _ (fun x y => (hall x).symm.trans (hall y)) ⟨a₀⟩)
  obtain ⟨b₀, hab0⟩ := hb0_ex
  let P₀ : W → Prop := fun x => x = c ∨ ∃ h : x ≠ c, H.Reachable a₀ ⟨x, h⟩
  have hP0_c : P₀ c := Or.inl rfl
  have hsep0 : ∀ x y : W, G.Adj x y → P₀ x → ¬ P₀ y → x = c := by
    intro x y hxy hPx hnPy
    by_contra hxc
    have hyc : y ≠ c := fun h => hnPy (h ▸ hP0_c)
    obtain ⟨_, hax⟩ := hPx.resolve_left hxc
    exact hnPy (Or.inr ⟨hyc, hax.trans (Adj.reachable (show H.Adj ⟨x, hxc⟩ ⟨y, hyc⟩ from hxy))⟩)
  have hcard_set : ∀ (Q : W → Prop) [instF : Fintype {x : W | Q x}],
      @Fintype.card {x : W | Q x} instF = (@Finset.filter W Q (Classical.decPred Q) Finset.univ).card := by
    intro Q instF
    have h1 : @Fintype.card {x : W // Q x} (@Subtype.fintype W Q (Classical.decPred Q) _) =
        (@Finset.filter W Q (Classical.decPred Q) Finset.univ).card :=
      @Fintype.card_subtype W _ Q (@Subtype.fintype W Q (Classical.decPred Q) _) (Classical.decPred Q)
    rw [← h1]
    exact @Fintype.card_congr _ _ instF _ ⟨fun ⟨x, hx⟩ => ⟨x, hx⟩, fun ⟨x, hx⟩ => ⟨x, hx⟩, fun _ => rfl, fun _ => rfl⟩
  -- Helper: given ANY valid cut-partition `(P, hPc, hsep)` with `P` containing `a`, `¬ P` containing `b`,
  -- compute sizes `|S₁| + |S₂| = 9`, `3 ≤ |S₁|`, `3 ≤ |S₂|`!
  have hside_bounds : ∀ (P : W → Prop) (hPc : P c)
      (hsep : ∀ x y : W, G.Adj x y → P x → ¬ P y → x = c)
      (a b : W), a ≠ c → P a → ¬ P b →
      (@Finset.filter W P (Classical.decPred _) Finset.univ).card +
        (@Finset.filter W (fun x : W => x = c ∨ ¬ P x) (Classical.decPred _) Finset.univ).card = 9 ∧
      3 ≤ (@Finset.filter W P (Classical.decPred _) Finset.univ).card ∧
      3 ≤ (@Finset.filter W (fun x : W => x = c ∨ ¬ P x) (Classical.decPred _) Finset.univ).card := by
    intro P hPc hsep a b hac hPa hnPb
    have hbc : b ≠ c := fun h => hnPb (h ▸ hPc)
    let SP : Finset W := @Finset.filter W P (Classical.decPred _) Finset.univ
    let S2 : Finset W := @Finset.filter W (fun x : W => x = c ∨ ¬ P x) (Classical.decPred _) Finset.univ
    have hsum : SP.card + S2.card = 9 := by
      have hS2 : S2 = insert c (Finset.univ \ SP) := by
        ext x; simp only [S2, SP, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_sdiff]
      have hc_not : c ∉ Finset.univ \ SP := by
        simp only [SP, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_filter, not_not]; exact hPc
      have hcard_sdiff : (Finset.univ \ SP).card + SP.card = 8 := by
        rw [Finset.card_sdiff_add_card_eq_card (Finset.subset_univ SP), Finset.card_univ, hcard]
      rw [hS2, Finset.card_insert_of_notMem hc_not]; omega
    have hge3_1 : 3 ≤ SP.card := by
      have ha2 : 2 ≤ (G.neighborFinset a).card := by rw [G.card_neighborFinset_eq_degree]; exact hmin2 a
      have hpos : 0 < ((G.neighborFinset a).erase c).card := by
        by_cases hmc : c ∈ G.neighborFinset a
        · rw [Finset.card_erase_of_mem hmc]; omega
        · rw [Finset.erase_eq_of_notMem hmc]; omega
      obtain ⟨a', ha'⟩ := Finset.card_pos.mp hpos
      have ha'c : a' ≠ c := (Finset.mem_erase.mp ha').1
      have haa' : G.Adj a a' := (mem_neighborFinset G a a').mp (Finset.mem_of_mem_erase ha')
      have hPa' : P a' := by by_contra hn; exact hac (hsep a a' haa' hPa hn)
      have hsub : ({c, a, a'} : Finset W) ⊆ SP := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        simp only [SP, Finset.mem_filter, Finset.mem_univ, true_and]
        rcases hx with rfl | rfl | rfl; exact hPc; exact hPa; exact hPa'
      have h3 : ({c, a, a'} : Finset W).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [hac.symm, ha'c.symm]), Finset.card_pair haa'.ne]
      exact h3 ▸ Finset.card_le_card hsub
    have hge3_2 : 3 ≤ S2.card := by
      have hb2 : 2 ≤ (G.neighborFinset b).card := by rw [G.card_neighborFinset_eq_degree]; exact hmin2 b
      have hpos : 0 < ((G.neighborFinset b).erase c).card := by
        by_cases hmc : c ∈ G.neighborFinset b
        · rw [Finset.card_erase_of_mem hmc]; omega
        · rw [Finset.erase_eq_of_notMem hmc]; omega
      obtain ⟨b', hb'⟩ := Finset.card_pos.mp hpos
      have hb'c : b' ≠ c := (Finset.mem_erase.mp hb').1
      have hbb' : G.Adj b b' := (mem_neighborFinset G b b').mp (Finset.mem_of_mem_erase hb')
      have hnPb' : ¬ P b' := fun hPb' => hb'c (hsep b' b hbb'.symm hPb' hnPb)
      have hsub : ({c, b, b'} : Finset W) ⊆ S2 := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        simp only [S2, Finset.mem_filter, Finset.mem_univ, true_and]
        rcases hx with rfl | rfl | rfl; exact Or.inl rfl; exact Or.inr hnPb; exact Or.inr hnPb'
      have h3 : ({c, b, b'} : Finset W).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [hbc.symm, hb'c.symm]), Finset.card_pair hbb'.ne]
      exact h3 ▸ Finset.card_le_card hsub
    exact ⟨hsum, hge3_1, hge3_2⟩
  -- Pick orientation `P` so that `|S₁| ∈ {4, 6}` and `|S₂| ∈ {3, 5}`!
  have ha0P : P₀ a₀.1 := Or.inr ⟨a₀.2, Reachable.refl a₀⟩
  have hb0nP : ¬ P₀ b₀.1 := by
    rintro (h | ⟨_, hr⟩); exact b₀.2 h; exact hab0 hr
  obtain ⟨hsum0, hge1_0, hge2_0⟩ := hside_bounds P₀ hP0_c hsep0 a₀.1 b₀.1 a₀.2 ha0P hb0nP
  have horient : ∃ (P : W → Prop), P c ∧ (∀ x y : W, G.Adj x y → P x → ¬ P y → x = c) ∧
      ((@Finset.filter W P (Classical.decPred _) Finset.univ).card = 4 ∨
       (@Finset.filter W P (Classical.decPred _) Finset.univ).card = 6) ∧
      (@Finset.filter W (fun x : W => x = c ∨ ¬ P x) (Classical.decPred _) Finset.univ).card ≤ 5 := by
    by_cases h46 : (@Finset.filter W P₀ (Classical.decPred _) Finset.univ).card = 4 ∨
        (@Finset.filter W P₀ (Classical.decPred _) Finset.univ).card = 6
    · exact ⟨P₀, hP0_c, hsep0, h46, by omega⟩
    · let P₁ : W → Prop := fun x => x = c ∨ ¬ P₀ x
      have hP1c : P₁ c := Or.inl rfl
      have hsep1 : ∀ x y : W, G.Adj x y → P₁ x → ¬ P₁ y → x = c := by
        intro x y hxy hPx hnPy
        by_contra hxc
        have hnP0x : ¬ P₀ x := hPx.resolve_left hxc
        have hP0y : P₀ y := by by_contra h; exact hnPy (Or.inr h)
        have hyc : y = c := hsep0 y x hxy.symm hP0y hnP0x
        exact hnPy (Or.inl hyc)
      have heq_swap : (@Finset.filter W (fun x : W => x = c ∨ ¬ P₁ x) (Classical.decPred _) Finset.univ).card =
          (@Finset.filter W P₀ (Classical.decPred _) Finset.univ).card := by
        congr 1; ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, P₁]
        constructor
        · rintro (rfl | hnx); exact hP0_c; by_contra h; exact hnx (Or.inr h)
        · intro hx; by_cases hxc : x = c; exact Or.inl hxc; exact Or.inr (fun h => h.resolve_left hxc hx)
      have heq_p1 : (@Finset.filter W P₁ (Classical.decPred _) Finset.univ).card =
          (@Finset.filter W (fun x : W => x = c ∨ ¬ P₀ x) (Classical.decPred _) Finset.univ).card := by
        congr 1
      exact ⟨P₁, hP1c, hsep1, by rw [heq_p1]; omega, by rw [heq_swap]; omega⟩
  obtain ⟨P, hPc, hsep, hcard1_46_f, hcard2_le5_f⟩ := horient
  have hcard1_46 : Fintype.card {x : W | P x} = 4 ∨ Fintype.card {x : W | P x} = 6 := by
    rw [hcard_set P]; exact hcard1_46_f
  have hcard2_le5 : Fintype.card {x : W | x = c ∨ ¬ P x} ≤ 5 := by
    rw [hcard_set (fun x : W => x = c ∨ ¬ P x)]; exact hcard2_le5_f
  obtain ⟨hconn1, hconn2⟩ := connected_induce_of_cut_side hconn c P hPc hsep
  have h1_pos : 0 < (G.induce {x : W | P x}).degree ⟨c, hPc⟩ :=
    pos_deg_of_connected hconn1 (by rcases hcard1_46 with h | h <;> omega) ⟨c, hPc⟩
  have hhc1 : HalfClean (G.induce {x : W | P x}) :=
    halfClean_of_connected_card_four_or_six (G.induce {x : W | P x}) hconn1 hcard1_46
  have hhc2 : C5HalfCleanCore.HalfCleanExc (G.induce {x : W | x = c ∨ ¬ P x}) :=
    c1_to_c5_halfCleanExc (C1HCBase.halfCleanExc_of_card_le_five hconn2 hcard2_le5)
  by_cases hdeg1_ge2 : 2 ≤ (G.induce {x : W | P x}).degree ⟨c, hPc⟩
  · exact halfClean_of_cutVertex_halfClean_halfCleanExc c P hPc hsep h1_pos hhc1 hhc2 (fun _ _ => hdeg1_ge2)
  · by_cases hk5e : IsK5MinusE (G.induce {x : W | x = c ∨ ¬ P x})
    · -- `|S₂| = 5`, so `|S₁| = 4`, and `c` has a UNIQUE neighbor `x` in `G₁` (`x ≠ c, P x`)!
      have hcard2_5 : Fintype.card {x : W | x = c ∨ ¬ P x} = 5 := hk5e.1
      have hdeg1_eq1 : (G.induce {x : W | P x}).degree ⟨c, hPc⟩ = 1 := by omega
      rw [← (G.induce {x : W | P x}).card_neighborFinset_eq_degree, Finset.card_eq_one] at hdeg1_eq1
      obtain ⟨⟨x, hPx⟩, hx_eq⟩ := hdeg1_eq1
      have hPx' : P x := hPx
      have hcx : G.Adj c x := (mem_neighborFinset (G.induce {z : W | P z}) ⟨c, hPc⟩ ⟨x, hPx⟩).mp
        (hx_eq ▸ Finset.mem_singleton_self _)
      have hxc : x ≠ c := hcx.ne.symm
      have huniq_cx : ∀ z : W, P z → G.Adj c z → z = x := fun z hPz hcz => by
        have hm : (⟨z, hPz⟩ : {w : W // P w}) ∈ (G.induce {w : W | P w}).neighborFinset ⟨c, hPc⟩ :=
          (mem_neighborFinset (G.induce {w : W | P w}) ⟨c, hPc⟩ ⟨z, hPz⟩).mpr hcz
        rw [hx_eq, Finset.mem_singleton] at hm
        exact congrArg Subtype.val hm
      let P' : W → Prop := fun w => w = x ∨ w = c ∨ ¬ P w
      have hP'x : P' x := Or.inl rfl
      have hsep' : ∀ u v : W, G.Adj u v → P' u → ¬ P' v → u = x := by
        intro u v huv hPu hnPv
        have hvnx : v ≠ x := fun h => hnPv (Or.inl h)
        have hvnc : v ≠ c := fun h => hnPv (Or.inr (Or.inl h))
        have hPv : P v := by by_contra h; exact hnPv (Or.inr (Or.inr h))
        rcases hPu with rfl | rfl | hnPu
        · rfl
        · exact absurd (huniq_cx v hPv huv) hvnx
        · exact absurd (hsep v u huv.symm hPv hnPu) hvnc
      have hcard1' : Fintype.card {w : W | P' w} = 6 := by
        rw [hcard_set P']
        have heq : @Finset.filter W P' (Classical.decPred _) Finset.univ =
            insert x (@Finset.filter W (fun w : W => w = c ∨ ¬ P w) (Classical.decPred _) Finset.univ) := by
          ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, P']
        rw [heq, Finset.card_insert_of_notMem (by simp [hxc, hPx']),
          ← hcard_set (fun w : W => w = c ∨ ¬ P w), hcard2_5]
      have hcard2' : Fintype.card {w : W | w = x ∨ ¬ P' w} = 3 := by
        rw [hcard_set (fun w : W => w = x ∨ ¬ P' w)]
        let SP' : Finset W := @Finset.filter W P' (Classical.decPred _) Finset.univ
        have hS2' : @Finset.filter W (fun w : W => w = x ∨ ¬ P' w) (Classical.decPred _) Finset.univ =
            insert x (Finset.univ \ SP') := by
          ext w; simp only [SP', Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_sdiff]
        have hx_not : x ∉ Finset.univ \ SP' := by
          simp only [SP', Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_filter, not_not]; exact hP'x
        have hSP'_card : SP'.card = 6 := by rw [← hcard_set P']; exact hcard1'
        have hcard_sdiff : (Finset.univ \ SP').card + SP'.card = 8 := by
          rw [Finset.card_sdiff_add_card_eq_card (Finset.subset_univ SP'), Finset.card_univ, hcard]
        rw [hS2', Finset.card_insert_of_notMem hx_not]; omega
      obtain ⟨hconn1', hconn2'⟩ := connected_induce_of_cut_side hconn x P' hP'x hsep'
      have h1'_pos : 0 < (G.induce {w : W | P' w}).degree ⟨x, hP'x⟩ :=
        pos_deg_of_connected hconn1' (by rw [hcard1']; omega) ⟨x, hP'x⟩
      have hhc1' : HalfClean (G.induce {w : W | P' w}) :=
        halfClean_of_connected_card_four_or_six (G.induce {w : W | P' w}) hconn1' (Or.inr hcard1')
      have hhc2' : C5HalfCleanCore.HalfCleanExc (G.induce {w : W | w = x ∨ ¬ P' w}) :=
        c1_to_c5_halfCleanExc (C1HCBase.halfCleanExc_of_card_le_five hconn2' (by rw [hcard2']; omega))
      exact halfClean_of_cutVertex_halfClean_halfCleanExc x P' hP'x hsep' h1'_pos hhc1' hhc2'
        (fun hk5e' _ => by have := hk5e'.1; rw [hcard2'] at this; omega)
    · exact halfClean_of_cutVertex_halfClean_halfCleanExc c P hPc hsep h1_pos hhc1 hhc2 (fun h _ => absurd h hk5e)

/- ## 4B. Pendant-Vertex 8-Vertex Graphs (`halfClean_of_pendant_card_eight`) -/

/-- Lift a clean decomposition of `G' = G - p` (where `p` has unique neighbor `c`) to a clean
decomposition of `G` such that `evenSupport G L ⊆ evenSupport G' L'` (mapped via `Subtype.val`)
AND whenever `Even (G.degree c)`, `c ∉ evenSupport G L`! -/
private lemma attach_pendant_clean {W : Type*} [Fintype W] [DecidableEq W]
    {G : SimpleGraph W} [DecidableRel G.Adj]
    {p c : W} (hpc : G.Adj p c) (huniq_p : ∀ z : W, G.Adj p z → z = c)
    [DecidableRel (G.induce {x : W | x ≠ p}).Adj]
    (L' : List (PathPiece (G.induce {x : W | x ≠ p})))
    (hclean' : IsCleanDecomp (G.induce {x : W | x ≠ p}) L') :
    ∃ L : List (PathPiece G), IsCleanDecomp G L ∧
      (∀ w : W, (hw : w ≠ p) → w ∈ evenSupport G L →
        ⟨w, hw⟩ ∈ evenSupport (G.induce {x : W | x ≠ p}) L') ∧
      (Even (G.degree c) → c ∉ evenSupport G L) := by
  classical
  let G' := G.induce {x : W | x ≠ p}
  have hcp : c ≠ p := hpc.ne.symm
  let c' : {x : W | x ≠ p} := ⟨c, hcp⟩
  let f : G' →g G := ⟨Subtype.val, fun h => h⟩
  have hf_inj : Function.Injective f := Subtype.val_injective
  let L₁ : List (PathPiece G) := L'.map (mapPieceHom f hf_inj)
  have hL₁_pd : PairwiseEdgeDisj L₁ := pairwiseEdgeDisj_mapPieceHom f hf_inj hclean'.1.1
  have hL₁_supp : ∀ Q ∈ L₁, ∀ v ∈ Q.walk.support, v ≠ p := by
    intro Q hQ v hv
    rcases List.mem_map.mp hQ with ⟨Q', _, rfl⟩
    simp only [mapPieceHom, Walk.support_map, List.mem_map] at hv
    rcases hv with ⟨⟨x, hx⟩, _, rfl⟩
    exact hx
  have hL₁_E : edgeUnion L₁ = G.edgeSet \ {s(p, c)} := by
    ext e; induction e using Sym2.ind with | _ u v =>
    simp only [L₁, edgeUnion, Set.mem_iUnion, exists_prop, List.mem_map, Set.mem_sdiff,
      mem_edgeSet, Set.mem_singleton_iff]
    constructor
    · rintro ⟨_, ⟨Q', hQ', rfl⟩, he⟩
      rw [mapPieceHom_edgeSet] at he
      rcases he with ⟨e', he', heq⟩
      have hG'e : e' ∈ G'.edgeSet := by
        rw [← hclean'.1.2]; exact Set.mem_iUnion₂.mpr ⟨Q', hQ', he'⟩
      induction e' using Sym2.ind with | _ a b =>
      simp only [Sym2.map_mk] at heq
      have hab : G.Adj a.1 b.1 := hG'e
      rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · refine ⟨hab, fun hs => ?_⟩
        rcases Sym2.eq_iff.mp hs with ⟨ha, _⟩ | ⟨_, hb⟩
        · exact a.2 ha
        · exact b.2 hb
      · refine ⟨hab.symm, fun hs => ?_⟩
        rcases Sym2.eq_iff.mp hs with ⟨hb, _⟩ | ⟨_, ha⟩
        · exact b.2 hb
        · exact a.2 ha
    · rintro ⟨huv, hne_pc⟩
      have hup : u ≠ p := fun h => by subst u; exact hne_pc (by rw [huniq_p v huv])
      have hvp : v ≠ p := fun h => by subst v; exact hne_pc (by rw [huniq_p u huv.symm, Sym2.eq_swap])
      have hmem' : s((⟨u, hup⟩ : {x : W | x ≠ p}), ⟨v, hvp⟩) ∈ G'.edgeSet := huv
      rw [← hclean'.1.2] at hmem'
      rcases Set.mem_iUnion₂.mp hmem' with ⟨Q', hQ', hQe⟩
      exact ⟨mapPieceHom f hf_inj Q', ⟨Q', hQ', rfl⟩,
        by rw [mapPieceHom_edgeSet]; exact ⟨s(⟨u, hup⟩, ⟨v, hvp⟩), hQe, rfl⟩⟩
  have hL₁_ec_aux : ∀ (M : List (PathPiece G')) (w : W),
      endCount (M.map (mapPieceHom f hf_inj)) w =
      if h : w ≠ p then endCount M ⟨w, h⟩ else 0 := by
    intro M w
    by_cases hwp : w ≠ p
    · rw [dif_pos hwp]
      induction M with
      | nil => simp [endCount]
      | cons Q' rest ih =>
        simp only [List.map_cons, endCount, List.countP_cons] at ih ⊢
        rw [ih]
        have hiff : (w = (mapPieceHom f hf_inj Q').fst ∨ w = (mapPieceHom f hf_inj Q').snd) ↔
            ((⟨w, hwp⟩ : {x : W | x ≠ p}) = Q'.fst ∨ ⟨w, hwp⟩ = Q'.snd) := by
          simp only [mapPieceHom, f, Subtype.ext_iff]; rfl
        rw [decide_eq_decide.mpr hiff]
    · rw [dif_neg hwp]
      have hwp' : w = p := by by_contra h; exact hwp h
      induction M with
      | nil => simp [endCount]
      | cons Q' rest ih =>
        simp only [List.map_cons, endCount, List.countP_cons] at ih ⊢
        rw [ih]
        have hn1 : w ≠ (mapPieceHom f hf_inj Q').fst := fun h => Q'.fst.2 (h.symm.trans hwp')
        have hn2 : w ≠ (mapPieceHom f hf_inj Q').snd := fun h => Q'.snd.2 (h.symm.trans hwp')
        simp [hn1, hn2]
  have hL₁_ec : ∀ w : W, endCount L₁ w = if h : w ≠ p then endCount L' ⟨w, h⟩ else 0 :=
    hL₁_ec_aux L'
  -- Degree relations between `G'` and `G`:
  have hdeg_p : G.degree p = 1 := by
    rw [← G.card_neighborFinset_eq_degree, Finset.card_eq_one]
    exact ⟨c, by ext z; simp only [mem_neighborFinset, Finset.mem_singleton]; exact ⟨huniq_p z, fun h => h ▸ hpc⟩⟩
  have hdeg_c : G'.degree c' + 1 = G.degree c := by
    rw [← G'.card_neighborFinset_eq_degree, ← G.card_neighborFinset_eq_degree]
    have hbij : (G'.neighborFinset c').card = ((G.neighborFinset c).erase p).card := by
      refine Finset.card_bij (fun x _ => x.1)
        (fun x hx => Finset.mem_erase.mpr ⟨x.2, (mem_neighborFinset G c x.1).mpr ((mem_neighborFinset G' c' x).mp hx)⟩)
        (fun _ _ _ _ h => Subtype.ext h)
        (fun z hz => ⟨⟨z, (Finset.mem_erase.mp hz).1⟩,
          (mem_neighborFinset G' c' _).mpr ((mem_neighborFinset G c z).mp (Finset.mem_of_mem_erase hz)), rfl⟩)
    rw [hbij, Finset.card_erase_of_mem ((mem_neighborFinset G c p).mpr hpc.symm)]
    have hpos : 0 < (G.neighborFinset c).card := Finset.card_pos.mpr ⟨p, (mem_neighborFinset G c p).mpr hpc.symm⟩
    omega
  have hdeg_other : ∀ (w : W) (hw : w ≠ p), w ≠ c → G'.degree ⟨w, hw⟩ = G.degree w := by
    intro w hw hwc
    rw [← G'.card_neighborFinset_eq_degree, ← G.card_neighborFinset_eq_degree]
    refine Finset.card_bij (fun x _ => x.1)
      (fun x hx => (mem_neighborFinset G w x.1).mpr ((mem_neighborFinset G' ⟨w, hw⟩ x).mp hx))
      (fun _ _ _ _ h => Subtype.ext h)
      (fun z hz => ?_)
    have hzp : z ≠ p := fun h => by
      subst z; exact hwc (huniq_p w ((mem_neighborFinset G w p).mp hz).symm)
    exact ⟨⟨z, hzp⟩, (mem_neighborFinset G' ⟨w, hw⟩ _).mpr ((mem_neighborFinset G w z).mp hz), rfl⟩
  let P_cp : PathPiece G := ⟨c, p, Walk.cons hpc.symm Walk.nil, by simp [Walk.cons_isPath_iff, hcp], hcp⟩
  have hPcp_E : P_cp.walk.toSubgraph.edgeSet = {s(p, c)} := by
    ext e; simp [P_cp, Sym2.eq_swap]
  have hPcp_supp : ∀ v ∈ P_cp.walk.support, v = c ∨ v = p := by
    intro v hv; simp [P_cp] at hv; exact hv
  have hdisj_12 : ∀ P ∈ L₁, ∀ Q ∈ ([P_cp] : List (PathPiece G)),
      Disjoint P.walk.toSubgraph.edgeSet Q.walk.toSubgraph.edgeSet := by
    intro P hP Q hQ
    rw [List.mem_singleton.mp hQ, hPcp_E, Set.disjoint_singleton_right]
    intro hm
    have h1 : s(p, c) ∈ edgeUnion L₁ := Set.mem_iUnion₂.mpr ⟨P, hP, hm⟩
    rw [hL₁_E] at h1; exact h1.2 rfl
  have hvdisj_12 : ∀ P ∈ L₁, ∀ Q ∈ ([P_cp] : List (PathPiece G)),
      ∀ v : W, v ∈ P.walk.support → v ∈ Q.walk.support → v = c := by
    intro P hP Q hQ v hvP hvQ
    rw [List.mem_singleton.mp hQ] at hvQ
    rcases hPcp_supp v hvQ with rfl | hvp
    · rfl
    · subst v; exact absurd rfl (hL₁_supp P hP p hvP)
  have hL₂_pd : PairwiseEdgeDisj ([P_cp] : List (PathPiece G)) := List.pairwise_singleton _ _
  have hL₂_ec : ∀ w : W, endCount [P_cp] w = if w = c ∨ w = p then 1 else 0 := by
    intro w; simp [endCount, P_cp]
  have hL₂_E : edgeUnion ([P_cp] : List (PathPiece G)) = {s(p, c)} := by
    ext e; simp only [edgeUnion, List.mem_singleton, Set.mem_iUnion, exists_prop, exists_eq_left, hPcp_E]
  have hpd_app : PairwiseEdgeDisj (L₁ ++ [P_cp]) :=
    List.pairwise_append.mpr ⟨hL₁_pd, hL₂_pd, hdisj_12⟩
  -- Case split on `endCount L' c' = 0` vs `1 ≤ endCount L' c'`!
  by_cases hec0 : endCount L' c' = 0
  · -- Just prepend `P_cp` (zero gluing via `glue_disjoint_at_c` with `k = 0`)!
    obtain ⟨L, hpd, hE, hec_c, hec_o⟩ :=
      glue_disjoint_at_c c 0 L₁ [P_cp] hpd_app hvdisj_12 (by omega) (by omega)
    have hL_E : edgeUnion L = G.edgeSet := by
      rw [hE, hL₁_E, hL₂_E]; ext e
      by_cases he : e = s(p, c)
      · subst he; simp [mem_edgeSet, hpc]
      · simp [he]
    have hL_ec_c : endCount L c = 1 := by
      rw [hL₁_ec c, dif_pos hcp, hec0, hL₂_ec c, if_pos (Or.inl rfl)] at hec_c; omega
    have hL_ec_p : endCount L p = 1 := by
      rw [hec_o p hcp.symm, hL₁_ec p, dif_neg (not_not.mpr rfl), hL₂_ec p, if_pos (Or.inr rfl)]
    have hL_ec_o : ∀ (w : W) (hw : w ≠ p), w ≠ c → endCount L w = endCount L' ⟨w, hw⟩ := by
      intro w hw hwc
      rw [hec_o w hwc, hL₁_ec w, dif_pos hw, hL₂_ec w, if_neg (by tauto), add_zero]
    -- Note `endCount L' c' = 0` implies `Even (G'.degree c')`, hence `Odd (G.degree c)`!
    have hodd_c : Odd (G.degree c) := by
      have hev' : Even (G'.degree c') := by
        by_contra hno
        have h1 := hclean'.2.1 c' (Nat.not_even_iff_odd.mp hno)
        omega
      rcases hev' with ⟨k, hk⟩; exact ⟨k, by omega⟩
    refine ⟨L, ⟨⟨hpd, hL_E⟩, ?_, ?_⟩, ?_, fun hevc => absurd hevc (Nat.not_even_iff_odd.mpr hodd_c)⟩
    · intro w hw
      by_cases hwp : w = p
      · subst w; exact hL_ec_p
      · by_cases hwc : w = c
        · subst w; exact hL_ec_c
        · rw [hL_ec_o w hwp hwc]; exact hclean'.2.1 ⟨w, hwp⟩ (by rw [hdeg_other w hwp hwc]; exact hw)
    · intro w hw
      have hwp : w ≠ p := fun h => by subst w; rcases hw with ⟨k, hk⟩; omega
      have hwc : w ≠ c := fun h => by subst w; exact Nat.not_even_iff_odd.mpr hodd_c hw
      rw [hL_ec_o w hwp hwc]; exact hclean'.2.2 ⟨w, hwp⟩ (by rw [hdeg_other w hwp hwc]; exact hw)
    · intro w hw hm
      rcases mem_evenSupport.mp hm with ⟨hev, h2⟩
      have hwc : w ≠ c := fun h => by subst w; exact Nat.not_even_iff_odd.mpr hodd_c hev
      exact mem_evenSupport.mpr ⟨by rw [hdeg_other w hw hwc]; exact hev, by rw [← hL_ec_o w hw hwc]; exact h2⟩
  · -- `1 ≤ endCount L' c'`: glue 1 piece at `c`!
    obtain ⟨L, hpd, hE, hec_c, hec_o⟩ :=
      glue_disjoint_at_c c 1 L₁ [P_cp] hpd_app hvdisj_12
        (by rw [hL₁_ec c, dif_pos hcp]; change 1 ≤ endCount L' c'; omega)
        (by rw [hL₂_ec c, if_pos (Or.inl rfl)])
    have hL_E : edgeUnion L = G.edgeSet := by
      rw [hE, hL₁_E, hL₂_E]; ext e
      by_cases he : e = s(p, c)
      · subst he; simp [mem_edgeSet, hpc]
      · simp [he]
    have hL_ec_c : endCount L c = endCount L' c' - 1 := by
      rw [hL₁_ec c, dif_pos hcp, hL₂_ec c, if_pos (Or.inl rfl)] at hec_c
      change endCount L c + 2 * 1 = endCount L' c' + 1 at hec_c; omega
    have hL_ec_p : endCount L p = 1 := by
      rw [hec_o p hcp.symm, hL₁_ec p, dif_neg (not_not.mpr rfl), hL₂_ec p, if_pos (Or.inr rfl)]
    have hL_ec_o : ∀ (w : W) (hw : w ≠ p), w ≠ c → endCount L w = endCount L' ⟨w, hw⟩ := by
      intro w hw hwc
      rw [hec_o w hwc, hL₁_ec w, dif_pos hw, hL₂_ec w, if_neg (by tauto), add_zero]
    have hc_ec0_of_ev : Even (G.degree c) → endCount L c = 0 := fun hevc => by
      have hodd' : Odd (G'.degree c') := by rcases hevc with ⟨k, hk⟩; exact ⟨k - 1, by omega⟩
      rw [hL_ec_c, hclean'.2.1 c' hodd']
    refine ⟨L, ⟨⟨hpd, hL_E⟩, ?_, ?_⟩, ?_, fun hevc hm => by have := (mem_evenSupport.mp hm).2; rw [hc_ec0_of_ev hevc] at this; omega⟩
    · intro w hw
      by_cases hwp : w = p
      · subst w; exact hL_ec_p
      · by_cases hwc : w = c
        · subst w
          have hev' : Even (G'.degree c') := by rcases hw with ⟨k, hk⟩; exact ⟨k, by omega⟩
          rcases hclean'.2.2 c' hev' with h0 | h2
          · exact absurd h0 hec0
          · rw [hL_ec_c, h2]
        · rw [hL_ec_o w hwp hwc]; exact hclean'.2.1 ⟨w, hwp⟩ (by rw [hdeg_other w hwp hwc]; exact hw)
    · intro w hw
      have hwp : w ≠ p := fun h => by subst w; rcases hw with ⟨k, hk⟩; omega
      by_cases hwc : w = c
      · subst w; exact Or.inl (hc_ec0_of_ev hw)
      · rw [hL_ec_o w hwp hwc]; exact hclean'.2.2 ⟨w, hwp⟩ (by rw [hdeg_other w hwp hwc]; exact hw)
    · intro w hw hm
      rcases mem_evenSupport.mp hm with ⟨hev, h2⟩
      have hwc : w ≠ c := fun h => by subst w; rw [hc_ec0_of_ev hev] at h2; omega
      exact mem_evenSupport.mpr ⟨by rw [hdeg_other w hw hwc]; exact hev, by rw [← hL_ec_o w hw hwc]; exact h2⟩

/-- Split a `PathPiece` at an internal vertex `c` into two edge-disjoint `PathPiece`s whose
supports intersect ONLY at `c`! -/
private lemma split_piece_at_internal {W : Type*} [DecidableEq W] {H : SimpleGraph W}
    (P : PathPiece H) (c : W) (hc_supp : c ∈ P.walk.support)
    (hc_fst : c ≠ P.fst) (hc_snd : c ≠ P.snd) :
    ∃ (Ra Rb : PathPiece H),
      Ra.fst = P.fst ∧ Ra.snd = c ∧ Rb.fst = c ∧ Rb.snd = P.snd ∧
      Disjoint Ra.walk.toSubgraph.edgeSet Rb.walk.toSubgraph.edgeSet ∧
      Ra.walk.toSubgraph.edgeSet ∪ Rb.walk.toSubgraph.edgeSet = P.walk.toSubgraph.edgeSet ∧
      Ra.walk.support ⊆ P.walk.support ∧ Rb.walk.support ⊆ P.walk.support ∧
      (∀ x : W, x ≠ c → x ∉ Ra.walk.support ∨ x ∉ Rb.walk.support) := by
  let w₁ : H.Walk P.fst c := P.walk.takeUntil c hc_supp
  let w₂ : H.Walk c P.snd := P.walk.dropUntil c hc_supp
  have hcat : w₁.append w₂ = P.walk := Walk.take_spec P.walk hc_supp
  have hw₁_path : w₁.IsPath := P.isPath.takeUntil hc_supp
  have hw₂_path : w₂.IsPath := P.isPath.dropUntil hc_supp
  let Ra : PathPiece H := ⟨P.fst, c, w₁, hw₁_path, hc_fst.symm⟩
  let Rb : PathPiece H := ⟨c, P.snd, w₂, hw₂_path, hc_snd⟩
  have hE_union : Ra.walk.toSubgraph.edgeSet ∪ Rb.walk.toSubgraph.edgeSet = P.walk.toSubgraph.edgeSet := by
    ext e; simp only [Set.mem_union, Walk.mem_edges_toSubgraph, Ra, Rb]
    rw [← List.mem_append, ← Walk.edges_append, hcat]
  have hE_disj : Disjoint Ra.walk.toSubgraph.edgeSet Rb.walk.toSubgraph.edgeSet := by
    rw [Set.disjoint_left]; intro e he1 he2
    have hnd : P.walk.edges.Nodup := P.isPath.edges_nodup
    rw [← hcat, Walk.edges_append, List.nodup_append] at hnd
    exact hnd.2.2 e ((Walk.mem_edges_toSubgraph w₁).mp he1) e ((Walk.mem_edges_toSubgraph w₂).mp he2) rfl
  have hsupp_cat : P.walk.support = w₁.support.dropLast ++ w₂.support := by
    rw [← hcat, Walk.support_append]
    have h1 := List.dropLast_append_getLast (Walk.support_ne_nil w₁)
    rw [Walk.getLast_support] at h1
    have h2 : c :: w₂.support.tail = w₂.support := Walk.cons_tail_support w₂
    calc w₁.support ++ w₂.support.tail
        = (w₁.support.dropLast ++ [c]) ++ w₂.support.tail := by rw [h1]
      _ = w₁.support.dropLast ++ (c :: w₂.support.tail) := by rw [List.append_assoc, List.singleton_append]
      _ = w₁.support.dropLast ++ w₂.support := by rw [h2]
  have hRa_sub : Ra.walk.support ⊆ P.walk.support := fun x hx => by
    have h1 : w₁.support = w₁.support.dropLast ++ [c] := by
      have h := List.dropLast_append_getLast (Walk.support_ne_nil w₁)
      rw [Walk.getLast_support] at h; exact h.symm
    rw [hsupp_cat]
    change x ∈ w₁.support at hx
    rw [h1, List.mem_append, List.mem_singleton] at hx
    rcases hx with hx' | rfl
    · exact List.mem_append_left _ hx'
    · exact List.mem_append_right _ (Walk.start_mem_support w₂)
  have hRb_sub : Rb.walk.support ⊆ P.walk.support := fun x hx => by
    rw [hsupp_cat]; exact List.mem_append_right _ hx
  have hdisj_supp : ∀ x : W, x ≠ c → x ∉ Ra.walk.support ∨ x ∉ Rb.walk.support := by
    intro x hxc
    by_contra hboth; push Not at hboth
    rcases hboth with ⟨hx1, hx2⟩
    have hnd : P.walk.support.Nodup := P.isPath.support_nodup
    rw [hsupp_cat, List.nodup_append] at hnd
    have h1 : w₁.support = w₁.support.dropLast ++ [c] := by
      have h := List.dropLast_append_getLast (Walk.support_ne_nil w₁)
      rw [Walk.getLast_support] at h; exact h.symm
    change x ∈ w₁.support at hx1
    rw [h1, List.mem_append, List.mem_singleton] at hx1
    exact hnd.2.2 x (hx1.resolve_right hxc) x hx2 rfl
  exact ⟨Ra, Rb, rfl, rfl, rfl, rfl, hE_disj, hE_union, hRa_sub, hRb_sub, hdisj_supp⟩

/-- **Shared Pendant Regluing Helper (`reglue_pendant_at_internal`):**
Given a path decomposition `L_H` of `H` where `p` has unique neighbor `c`, `endCount L_H p = 1`,
and `P_in ∈ L_H` has `c` as an internal vertex (`c ≠ P_in.fst, c ≠ P_in.snd`) and `p ∉ {P_in.fst, P_in.snd}`,
strips the edge `p - c` from the unique piece `P_p` ending at `p`, splits `P_in` at `c` into
`Ra = [P_in.fst .. c]` and `Rb = [c .. P_in.snd]`, and glues `c - p` onto `Ra` to get `Ra' = [P_in.fst .. c, p]`!
- If `P_p` was the 1-edge path `p - c`, returns `L_H'` of the SAME length with `endCount L_H' = endCount L_H`
  and pieces `Ra' (P_in.fst..p)` and `Rb (c..P_in.snd)` replacing `P_in, P_p` (keeping all other pieces!).
- If `P_p` had length ≥ 2 (`p - c - ... - y` with `y ≠ c`), returns `L_H'` with pieces
  `Ra' (P_in.fst..p)`, `Rb (c..P_in.snd)`, `Q (c..y)` replacing `P_in, P_p` (keeping all other pieces!),
  with `endCount L_H' c = endCount L_H c + 2` and `endCount L_H' w = endCount L_H w` for `w ≠ c`! -/
private lemma reglue_pendant_at_internal {W : Type*} [Fintype W] [DecidableEq W]
    {H : SimpleGraph W} [DecidableRel H.Adj]
    {p c : W} (hpc : H.Adj p c) (huniq_p : ∀ z : W, H.Adj p z → z = c)
    (L_H : List (PathPiece H)) (hdec : IsPathListDecomp H L_H)
    (hec_p : endCount L_H p = 1)
    (P_in : PathPiece H) (hPin_mem : P_in ∈ L_H)
    (hc_supp : c ∈ P_in.walk.support) (hc_fst : c ≠ P_in.fst) (hc_snd : c ≠ P_in.snd)
    (hp_fst : p ≠ P_in.fst) (hp_snd : p ≠ P_in.snd) :
    ∃ (Ra' Rb : PathPiece H) (rest : List (PathPiece H)),
      Ra'.fst = P_in.fst ∧ Ra'.snd = p ∧ Rb.fst = c ∧ Rb.snd = P_in.snd ∧
      (∀ x : W, x ≠ p → x ∈ Ra'.walk.support → x ∈ P_in.walk.support) ∧
      Rb.walk.support ⊆ P_in.walk.support ∧
      (∀ x : W, x ≠ c → x ≠ p → x ∉ Ra'.walk.support ∨ x ∉ Rb.walk.support) ∧
      (∀ R ∈ rest, R ∈ L_H ∧ R.fst ≠ p ∧ R.snd ≠ p ∧ R ≠ P_in) ∧
      (∀ R ∈ L_H, R.fst ≠ p → R.snd ≠ p → R ≠ P_in → R ∈ rest) ∧
      (
        -- Case 1: `P_p = [p, c]` (1-edge path) → 2 pieces `Ra', Rb` + `rest`
        (IsPathListDecomp H (Ra' :: Rb :: rest) ∧
          (∀ w : W, endCount (Ra' :: Rb :: rest) w = endCount L_H w))
        ∨
        -- Case 2: `P_p = [p, c] ++ Q` (`y ≠ c`) → 3 pieces `Ra', Rb, Q` + `rest`
        (∃ Q : PathPiece H, Q.fst = c ∧ Q.snd ≠ c ∧ Q.snd ≠ p ∧
          IsPathListDecomp H (Ra' :: Rb :: Q :: rest) ∧
          endCount (Ra' :: Rb :: Q :: rest) c = endCount L_H c + 2 ∧
          (∀ w : W, w ≠ c → endCount (Ra' :: Rb :: Q :: rest) w = endCount L_H w))
      ) := by
  classical
  -- Step 1: Extract the unique piece `P_p ∈ L_H` with endpoint `p`!
  have hPp_ex : ∃ P_p ∈ L_H, P_p.fst = p ∨ P_p.snd = p := by
    have hpos : 0 < endCount L_H p := by omega
    rw [endCount, List.countP_pos_iff] at hpos
    rcases hpos with ⟨P_p, hmem, hcond⟩
    simp only [decide_eq_true_eq] at hcond
    exact ⟨P_p, hmem, hcond.imp Eq.symm Eq.symm⟩
  obtain ⟨P_p, hPp_mem, hPp_end⟩ := hPp_ex
  have hPp_ne_Pin : P_p ≠ P_in := fun h => by
    subst h; rcases hPp_end with h1 | h2; exact hp_fst h1.symm; exact hp_snd h2.symm
  -- Step 2: `L_H` is `Nodup` (all pieces are nonempty edge sets, pairwise disjoint!), so extract `rest`!
  have hL_nd : L_H.Nodup := by
    refine hdec.1.imp_of_mem ?_
    intro A B hA _ hdisj heq
    subst heq
    have hne : A.walk.toSubgraph.edgeSet.Nonempty := by
      rcases A with ⟨af, as, aw, _, ane⟩
      cases aw with
      | nil => exact absurd rfl ane
      | @cons _ v _ huv _ => exact ⟨s(af, v), (Walk.mem_edges_toSubgraph _).mpr List.mem_cons_self⟩
    rcases hne with ⟨e, he⟩
    exact Set.disjoint_left.mp hdisj he he
  -- Orient `P_p` so it starts at `p`: `w_p : H.Walk p y`!
  have hwp_ex : ∃ (y : W) (w_p : H.Walk p y), w_p.IsPath ∧ p ≠ y ∧
      w_p.toSubgraph.edgeSet = P_p.walk.toSubgraph.edgeSet ∧
      (∀ z : W, (z = P_p.fst ∨ z = P_p.snd) ↔ (z = p ∨ z = y)) := by
    rcases hPp_end with hfst | hsnd
    · refine ⟨P_p.snd, hfst ▸ P_p.walk, by cases hfst; exact P_p.isPath,
        by rw [← hfst]; exact P_p.ne_ends, by cases hfst; rfl, fun z => by rw [hfst]⟩
    · refine ⟨P_p.fst, (hsnd ▸ P_p.walk).reverse, by cases hsnd; exact P_p.isPath.reverse,
        by rw [← hsnd]; exact P_p.ne_ends.symm, by
          cases hsnd; ext e; simp only [Walk.mem_edges_toSubgraph, Walk.edges_reverse, List.mem_reverse],
        fun z => by rw [hsnd]; tauto⟩
  obtain ⟨y, w_p, hwp_path, hpy, hwp_E, hwp_ends⟩ := hwp_ex
  -- `P_p` MUST contain edge `s(p, c)` (since `w_p` starts at `p` and is non-nil)!
  cases hw : w_p with
  | nil => exact absurd rfl hpy
  | @cons _ v _ hpv w_rest =>
    have hvc : v = c := huniq_p v hpv
    subst v
    -- `p ∉ P_in.walk.support` (because any edge of `P_in` incident to `p` would be `s(p, c) ∈ P_p.edgeSet`!)
    have hspc_Pp : s(p, c) ∈ P_p.walk.toSubgraph.edgeSet := by
      rw [← hwp_E, Walk.mem_edges_toSubgraph, hw]; exact List.mem_cons_self
    have hp_not_Pin : p ∉ P_in.walk.support := by
      intro hm
      have hdisj_p : Disjoint P_p.walk.toSubgraph.edgeSet P_in.walk.toSubgraph.edgeSet := by
        have h : List.Pairwise (fun A B : PathPiece H => Disjoint A.walk.toSubgraph.edgeSet B.walk.toSubgraph.edgeSet) L_H := hdec.1
        rw [List.pairwise_iff_getElem] at h
        obtain ⟨i, hi, heqi⟩ := List.mem_iff_getElem.mp hPp_mem
        obtain ⟨j, hj, heqj⟩ := List.mem_iff_getElem.mp hPin_mem
        rw [← heqi, ← heqj]
        by_cases hij : i < j
        · exact h i j hi hj hij
        · have hji : j < i := by
            have hne : i ≠ j := fun he => by subst he; rw [heqi] at heqj; exact hPp_ne_Pin heqj
            omega
          exact (h j i hj hi hji).symm
      -- Since `p ∈ P_in.walk.support` and `P_in` is non-nil, `P_in` has an edge incident to `p`!
      have hedge_p : ∃ z : W, H.Adj p z ∧ s(p, z) ∈ P_in.walk.toSubgraph.edgeSet := by
        have haux2 : ∀ {a b : W} (w : H.Walk a b), 1 ≤ w.length → p ∈ w.support →
            ∃ z : W, H.Adj p z ∧ s(p, z) ∈ w.edges := by
          intro a b w
          induction w with
          | nil => intro hlen; simp at hlen
          | @cons u v _ huv rest ih =>
            intro _ hm'
            rw [Walk.support_cons, List.mem_cons] at hm'
            rcases hm' with rfl | hm''
            · exact ⟨v, huv, List.mem_cons_self⟩
            · cases rest with
              | nil =>
                simp only [Walk.support_nil, List.mem_singleton] at hm''
                subst hm''; exact ⟨u, huv.symm, by rw [Walk.edges_cons, Sym2.eq_swap]; exact List.mem_cons_self⟩
              | cons hvw' rest' =>
                obtain ⟨z, hz, hze⟩ := ih (by simp) hm''
                exact ⟨z, hz, List.mem_cons_of_mem _ hze⟩
        have hlen1 : 1 ≤ P_in.walk.length := by
          by_contra h
          have h0 : P_in.walk.length = 0 := by omega
          exact P_in.ne_ends (Walk.eq_of_length_eq_zero h0)
        obtain ⟨z, hz, hze⟩ := haux2 P_in.walk hlen1 hm
        exact ⟨z, hz, (Walk.mem_edges_toSubgraph _).mpr hze⟩
      obtain ⟨z, hpz, hze⟩ := hedge_p
      rw [huniq_p z hpz] at hze
      exact Set.disjoint_left.mp hdisj_p hspc_Pp hze
    -- Step 3: Split `P_in` at `c` into `Ra = [P_in.fst .. c]` and `Rb = [c .. P_in.snd]`,
    -- and extend `Ra` by `c - p` to form `Ra'`!
    obtain ⟨Ra, Rb, hRa_f, hRa_s, hRb_f, hRb_s, hE_RaRb_disj, hE_RaRb_u, hRa_sub, hRb_sub, hRaRb_supp⟩ :=
      split_piece_at_internal P_in c hc_supp hc_fst hc_snd
    have hp_not_Ra : p ∉ Ra.walk.support := fun hm => hp_not_Pin (hRa_sub hm)
    rcases Ra with ⟨raf, ras, raw, rap, rane⟩
    dsimp only at hRa_f hRa_s hE_RaRb_disj hE_RaRb_u hRa_sub hRaRb_supp hp_not_Ra
    subst raf; subst ras
    let w_Ra' : H.Walk P_in.fst p := raw.append (Walk.cons hpc.symm Walk.nil)
    have hRa'_supp_eq : w_Ra'.support = raw.support ++ [p] := by
      rw [Walk.support_append]
      simp only [Walk.support_cons, Walk.support_nil, List.tail_cons]
    have hRa'_path : w_Ra'.IsPath := by
      rw [Walk.isPath_def, hRa'_supp_eq, List.nodup_append]
      exact ⟨rap.support_nodup, List.nodup_singleton p, fun x hx y hy hxy => by
        rw [List.mem_singleton.mp hy] at hxy; subst hxy; exact hp_not_Ra hx⟩
    let Ra' : PathPiece H := ⟨P_in.fst, p, w_Ra', hRa'_path, hp_fst.symm⟩
    have hRa'_E : Ra'.walk.toSubgraph.edgeSet = raw.toSubgraph.edgeSet ∪ {s(p, c)} := by
      ext e; simp only [Ra', w_Ra', Walk.mem_edges_toSubgraph, Walk.edges_append, List.mem_append,
        Walk.edges_cons, Walk.edges_nil, List.mem_singleton, Set.mem_union, Set.mem_singleton_iff]
      rw [Sym2.eq_swap (a := c) (b := p)]
    have hRa'_supp : ∀ x : W, x ≠ p → x ∈ Ra'.walk.support → x ∈ P_in.walk.support := by
      intro x hxp hx
      change x ∈ w_Ra'.support at hx
      rw [hRa'_supp_eq, List.mem_append, List.mem_singleton] at hx
      exact hRa_sub (hx.resolve_right hxp)
    have hRa'Rb_supp : ∀ x : W, x ≠ c → x ≠ p → x ∉ Ra'.walk.support ∨ x ∉ Rb.walk.support := by
      intro x hxc hxp
      rcases hRaRb_supp x hxc with h1 | h2
      · left; intro hm; change x ∈ w_Ra'.support at hm
        rw [hRa'_supp_eq, List.mem_append, List.mem_singleton] at hm
        exact h1 (hm.resolve_right hxp)
      · exact Or.inr h2
    -- Extract `rest := (L_H.erase P_in).erase P_p`!
    let rest : List (PathPiece H) := (L_H.erase P_in).erase P_p
    have hperm : L_H.Perm (P_in :: P_p :: rest) := by
      have h1 : L_H.Perm (P_in :: L_H.erase P_in) := List.perm_cons_erase hPin_mem
      have hPp_mem' : P_p ∈ L_H.erase P_in := (List.mem_erase_of_ne hPp_ne_Pin).mpr hPp_mem
      have h2 : (L_H.erase P_in).Perm (P_p :: rest) := List.perm_cons_erase hPp_mem'
      exact h1.trans (h2.cons P_in)
    have hrest_sub : ∀ R ∈ rest, R ∈ L_H := fun R hR => hperm.symm.subset (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hR))
    have hrest_ne_Pin : ∀ R ∈ rest, R ≠ P_in := fun R hR h => by
      subst h
      have hnd' := hperm.nodup_iff.mp hL_nd
      rw [List.nodup_cons] at hnd'
      exact hnd'.1 (List.mem_cons_of_mem _ hR)
    have hrest_ne_Pp : ∀ R ∈ rest, R ≠ P_p := fun R hR h => by
      subst h
      have hnd' := hperm.nodup_iff.mp hL_nd
      rw [List.nodup_cons, List.nodup_cons] at hnd'
      exact hnd'.2.1 hR
    have hrest_not_p : ∀ R ∈ rest, R.fst ≠ p ∧ R.snd ≠ p := by
      intro R hR
      have hct := hperm.countP_eq (fun Q : PathPiece H => decide (p = Q.fst ∨ p = Q.snd))
      change endCount L_H p = endCount (P_in :: P_p :: rest) p at hct
      rw [hec_p] at hct
      simp only [endCount, List.countP_cons] at hct
      have hPin_f : decide (p = P_in.fst ∨ p = P_in.snd) = false := by simp [hp_fst, hp_snd]
      have hPp_t : decide (p = P_p.fst ∨ p = P_p.snd) = true := by
        simp only [decide_eq_true_eq]; rcases hPp_end with h | h; exact Or.inl h.symm; exact Or.inr h.symm
      rw [hPin_f, hPp_t] at hct
      have hrest0 : List.countP (fun Q : PathPiece H => decide (p = Q.fst ∨ p = Q.snd)) rest = 0 := by
        simp only [Bool.false_eq_true, ↓reduceIte] at hct; omega
      have hR_f := List.countP_eq_zero.mp hrest0 R hR
      simp only [decide_eq_true_eq, not_or] at hR_f
      exact ⟨Ne.symm hR_f.1, Ne.symm hR_f.2⟩
    have hrest_props : ∀ R ∈ rest, R ∈ L_H ∧ R.fst ≠ p ∧ R.snd ≠ p ∧ R ≠ P_in := fun R hR =>
      ⟨hrest_sub R hR, (hrest_not_p R hR).1, (hrest_not_p R hR).2, hrest_ne_Pin R hR⟩
    have hrest_rev : ∀ R ∈ L_H, R.fst ≠ p → R.snd ≠ p → R ≠ P_in → R ∈ rest := fun R hR h1 h2 h3 => by
      have hne_Pp : R ≠ P_p := fun h => by subst h; rcases hPp_end with ha | hb; exact h1 ha; exact h2 hb
      have hm := hperm.subset hR
      simp only [List.mem_cons] at hm
      exact (hm.resolve_left h3).resolve_left hne_Pp
    have hpd' : PairwiseEdgeDisj (P_in :: P_p :: rest) := by
      have h1 : List.Pairwise (fun A B : PathPiece H => Disjoint A.walk.toSubgraph.edgeSet B.walk.toSubgraph.edgeSet) L_H := hdec.1
      exact (hperm.pairwise_iff (fun {_ _} h => h.symm)).mp h1
    have hrest_pd : PairwiseEdgeDisj rest :=
      (List.pairwise_cons.mp (List.pairwise_cons.mp hpd').2).2
    have hrest_disj_Pin : ∀ R ∈ rest, Disjoint P_in.walk.toSubgraph.edgeSet R.walk.toSubgraph.edgeSet :=
      fun R hR => (List.pairwise_cons.mp hpd').1 R (List.mem_cons_of_mem _ hR)
    have hrest_disj_Pp : ∀ R ∈ rest, Disjoint P_p.walk.toSubgraph.edgeSet R.walk.toSubgraph.edgeSet :=
      fun R hR => (List.pairwise_cons.mp (List.pairwise_cons.mp hpd').2).1 R hR
    have hPin_disj_Pp : Disjoint P_in.walk.toSubgraph.edgeSet P_p.walk.toSubgraph.edgeSet :=
      (List.pairwise_cons.mp hpd').1 P_p List.mem_cons_self
    have hL_E_split : P_in.walk.toSubgraph.edgeSet ∪ P_p.walk.toSubgraph.edgeSet ∪ edgeUnion rest = H.edgeSet := by
      rw [← hdec.2]
      ext e; simp only [edgeUnion, Set.mem_union, Set.mem_iUnion, exists_prop]
      constructor
      · rintro ((he | he) | ⟨R, hR, he⟩)
        · exact ⟨P_in, hPin_mem, he⟩
        · exact ⟨P_p, hPp_mem, he⟩
        · exact ⟨R, hrest_sub R hR, he⟩
      · rintro ⟨R, hR, he⟩
        have hm := hperm.subset hR
        simp only [List.mem_cons] at hm
        rcases hm with rfl | rfl | hR'
        · exact Or.inl (Or.inl he)
        · exact Or.inl (Or.inr he)
        · exact Or.inr ⟨R, hR', he⟩
    have hspc_not_Rb : s(p, c) ∉ Rb.walk.toSubgraph.edgeSet := fun hm =>
      Set.disjoint_left.mp hPin_disj_Pp (hE_RaRb_u ▸ Or.inr hm) hspc_Pp
    have hRa'_disj_Rb : Disjoint Ra'.walk.toSubgraph.edgeSet Rb.walk.toSubgraph.edgeSet := by
      rw [hRa'_E, Set.disjoint_union_left]
      exact ⟨hE_RaRb_disj, Set.disjoint_singleton_left.mpr hspc_not_Rb⟩
    have hRa'_disj_rest : ∀ R ∈ rest, Disjoint Ra'.walk.toSubgraph.edgeSet R.walk.toSubgraph.edgeSet := by
      intro R hR; rw [hRa'_E, Set.disjoint_union_left]
      refine ⟨Set.disjoint_of_subset_left (fun e he => hE_RaRb_u ▸ Or.inl he) (hrest_disj_Pin R hR),
        Set.disjoint_singleton_left.mpr (fun hm => Set.disjoint_left.mp (hrest_disj_Pp R hR) hspc_Pp hm)⟩
    have hRb_disj_rest : ∀ R ∈ rest, Disjoint Rb.walk.toSubgraph.edgeSet R.walk.toSubgraph.edgeSet := by
      intro R hR; exact Set.disjoint_of_subset_left (fun e he => hE_RaRb_u ▸ Or.inr he) (hrest_disj_Pin R hR)
    -- Now case split on `w_rest`!
    cases hw_rest : w_rest with
    | nil =>
      -- Case 1: `y = c`, `P_p = [p, c]`!
      have hPp_E_eq : P_p.walk.toSubgraph.edgeSet = {s(p, c)} := by
        rw [← hwp_E, hw, hw_rest]; ext e; simp
      refine ⟨Ra', Rb, rest, rfl, rfl, hRb_f, hRb_s, hRa'_supp, hRb_sub, hRa'Rb_supp,
        hrest_props, hrest_rev, Or.inl ⟨⟨?_, ?_⟩, ?_⟩⟩
      · exact List.Pairwise.cons (fun R hR => by
          rcases List.mem_cons.mp hR with rfl | hR'
          · exact hRa'_disj_Rb
          · exact hRa'_disj_rest R hR') (List.Pairwise.cons hRb_disj_rest hrest_pd)
      · rw [← hL_E_split, ← hE_RaRb_u, hPp_E_eq]
        ext e; simp only [edgeUnion, List.mem_cons, Set.mem_iUnion, exists_prop, Set.mem_union]
        constructor
        · rintro ⟨R, rfl | rfl | hR, he⟩
          · rw [hRa'_E] at he
            rcases he with he1 | he2
            · exact Or.inl (Or.inl (Or.inl he1))
            · exact Or.inl (Or.inr he2)
          · exact Or.inl (Or.inl (Or.inr he))
          · exact Or.inr ⟨R, hR, he⟩
        · rintro (((he1 | he2) | he3) | ⟨R, hR, he⟩)
          · exact ⟨Ra', Or.inl rfl, hRa'_E ▸ Or.inl he1⟩
          · exact ⟨Rb, Or.inr (Or.inl rfl), he2⟩
          · exact ⟨Ra', Or.inl rfl, hRa'_E ▸ Or.inr he3⟩
          · exact ⟨R, Or.inr (Or.inr hR), he⟩
      · intro w
        have hct := hperm.countP_eq (fun Q : PathPiece H => decide (w = Q.fst ∨ w = Q.snd))
        change endCount L_H w = endCount (P_in :: P_p :: rest) w at hct
        rw [hct]
        simp only [endCount, List.countP_cons, Ra', hRb_f, hRb_s]
        have hends_p : (w = P_p.fst ∨ w = P_p.snd) ↔ (w = p ∨ w = c) := hwp_ends w
        have hd_p : decide (w = P_p.fst ∨ w = P_p.snd) = decide (w = p ∨ w = c) :=
          decide_eq_decide.mpr hends_p
        rw [hd_p]
        -- Note `P_in.fst, P_in.snd, p, c` are pairwise distinct!
        have hne_12 : P_in.fst ≠ P_in.snd := P_in.ne_ends
        by_cases h1 : w = P_in.fst
        · subst w; simp [hne_12, hp_fst.symm, hc_fst.symm]
        · by_cases h2 : w = P_in.snd
          · subst w; simp [hne_12.symm, hp_snd.symm, hc_snd.symm]
          · by_cases h3 : w = p
            · subst w; simp [hp_fst, hp_snd, hpc.ne]
            · by_cases h4 : w = c
              · subst w; simp [h1, h2, h3]
              · simp [h1, h2, h3, h4]
    | @cons _ z _ hcz w_rest' =>
      -- Case 2: `w_rest` is non-nil (`y ≠ c`, `Q = Walk.cons hcz w_rest'`)!
      have hcy : c ≠ y := by
        intro h; subst y
        have hnd := hwp_path.support_nodup
        rw [hw, hw_rest] at hnd
        simp only [Walk.support_cons, List.nodup_cons] at hnd
        exact hnd.2.1 (Walk.end_mem_support w_rest')
      have hQ_path : (Walk.cons hcz w_rest').IsPath := by
        rw [hw, hw_rest] at hwp_path
        exact hwp_path.of_cons
      let Q : PathPiece H := ⟨c, y, Walk.cons hcz w_rest', hQ_path, hcy⟩
      have hPp_E_eq : P_p.walk.toSubgraph.edgeSet = {s(p, c)} ∪ Q.walk.toSubgraph.edgeSet := by
        rw [← hwp_E, hw, hw_rest]
        ext e; simp only [Q, Walk.mem_edges_toSubgraph, Walk.edges_cons, List.mem_cons,
          Set.mem_union, Set.mem_singleton_iff]
      have hspc_not_Q : s(p, c) ∉ Q.walk.toSubgraph.edgeSet := by
        intro hm
        have hnd := hwp_path.edges_nodup
        rw [hw, hw_rest, Walk.edges_cons, List.nodup_cons] at hnd
        exact hnd.1 ((Walk.mem_edges_toSubgraph _).mp hm)
      have hQ_disj_Ra' : Disjoint Ra'.walk.toSubgraph.edgeSet Q.walk.toSubgraph.edgeSet := by
        rw [hRa'_E, Set.disjoint_union_left]
        refine ⟨Set.disjoint_of_subset (fun e he => hE_RaRb_u ▸ Or.inl he)
          (fun e he => hPp_E_eq ▸ Or.inr he) hPin_disj_Pp,
          Set.disjoint_singleton_left.mpr hspc_not_Q⟩
      have hQ_disj_Rb : Disjoint Rb.walk.toSubgraph.edgeSet Q.walk.toSubgraph.edgeSet :=
        Set.disjoint_of_subset (fun e he => hE_RaRb_u ▸ Or.inr he)
          (fun e he => hPp_E_eq ▸ Or.inr he) hPin_disj_Pp
      have hQ_disj_rest : ∀ R ∈ rest, Disjoint Q.walk.toSubgraph.edgeSet R.walk.toSubgraph.edgeSet :=
        fun R hR => Set.disjoint_of_subset_left (fun e he => hPp_E_eq ▸ Or.inr he) (hrest_disj_Pp R hR)
      refine ⟨Ra', Rb, rest, rfl, rfl, hRb_f, hRb_s, hRa'_supp, hRb_sub, hRa'Rb_supp,
        hrest_props, hrest_rev, Or.inr ⟨Q, rfl, hcy.symm, hpy.symm, ⟨?_, ?_⟩, ?_, ?_⟩⟩
      · exact List.Pairwise.cons (fun R hR => by
          rcases List.mem_cons.mp hR with rfl | hR'
          · exact hRa'_disj_Rb
          · rcases List.mem_cons.mp hR' with rfl | hR''
            · exact hQ_disj_Ra'
            · exact hRa'_disj_rest R hR'')
          (List.Pairwise.cons (fun R hR => by
            rcases List.mem_cons.mp hR with rfl | hR'
            · exact hQ_disj_Rb
            · exact hRb_disj_rest R hR')
            (List.Pairwise.cons hQ_disj_rest hrest_pd))
      · rw [← hL_E_split, ← hE_RaRb_u, hPp_E_eq]
        ext e; simp only [edgeUnion, List.mem_cons, Set.mem_iUnion, exists_prop, Set.mem_union]
        constructor
        · rintro ⟨R, rfl | rfl | rfl | hR, he⟩
          · rw [hRa'_E] at he
            rcases he with he1 | he2
            · exact Or.inl (Or.inl (Or.inl he1))
            · exact Or.inl (Or.inr (Or.inl he2))
          · exact Or.inl (Or.inl (Or.inr he))
          · exact Or.inl (Or.inr (Or.inr he))
          · exact Or.inr ⟨R, hR, he⟩
        · rintro (((he1 | he2) | (he3 | he4)) | ⟨R, hR, he⟩)
          · exact ⟨Ra', Or.inl rfl, hRa'_E ▸ Or.inl he1⟩
          · exact ⟨Rb, Or.inr (Or.inl rfl), he2⟩
          · exact ⟨Ra', Or.inl rfl, hRa'_E ▸ Or.inr he3⟩
          · exact ⟨Q, Or.inr (Or.inr (Or.inl rfl)), he4⟩
          · exact ⟨R, Or.inr (Or.inr (Or.inr hR)), he⟩
      · have hct := hperm.countP_eq (fun R : PathPiece H => decide (c = R.fst ∨ c = R.snd))
        change endCount L_H c = endCount (P_in :: P_p :: rest) c at hct
        rw [hct]
        simp only [endCount, List.countP_cons, Ra', Q, hRb_f, hRb_s]
        have hends_c : ¬ (c = P_p.fst ∨ c = P_p.snd) := by
          rw [hwp_ends c]; push Not; exact ⟨hpc.ne.symm, hcy⟩
        have hcp : c ≠ p := hpc.ne.symm
        simp [hc_fst, hc_snd, hcp, hends_c]
      · intro w hwc
        have hct := hperm.countP_eq (fun R : PathPiece H => decide (w = R.fst ∨ w = R.snd))
        change endCount L_H w = endCount (P_in :: P_p :: rest) w at hct
        rw [hct]
        simp only [endCount, List.countP_cons, Ra', Q, hRb_f, hRb_s]
        have hd_p : decide (w = P_p.fst ∨ w = P_p.snd) = decide (w = p ∨ w = y) :=
          decide_eq_decide.mpr (hwp_ends w)
        rw [hd_p]
        have hne_12 : P_in.fst ≠ P_in.snd := P_in.ne_ends
        by_cases h1 : w = P_in.fst
        · subst w; simp [hne_12, hp_fst.symm, hwc]
        · by_cases h2 : w = P_in.snd
          · subst w; simp [hne_12.symm, hp_snd.symm, hwc]
          · by_cases h3 : w = p
            · subst w; simp [hp_fst, hp_snd, hwc, hpy]
            · by_cases h4 : w = y
              · subst w; simp [h1, h2, hwc, hpy.symm]
              · simp [h1, h2, h3, h4, hwc]

/-- Helper: whenever `G' = G - p` has a universal vertex `v'` (`G'.degree v' = 6`) AND
`(evenVerts G).card = 6` AND (`v ∉ B₀` OR `c ∈ B₀` OR `Even B₀.card`), `HalfCleanAt G B₀` holds! -/
private lemma pendant_card8_from_G' {W : Type*} [Fintype W] [DecidableEq W]
    {G : SimpleGraph W} [DecidableRel G.Adj]
    (hcard : Fintype.card W = 8)
    {p c : W} (hpc : G.Adj p c) (huniq_p : ∀ z : W, G.Adj p z → z = c)
    (hevc6 : (evenVerts G).card = 6)
    [DecidableRel (G.induce {x : W | x ≠ p}).Adj]
    {v : W} (hvp : v ≠ p) (hdv : (G.induce {x : W | x ≠ p}).degree ⟨v, hvp⟩ = 6)
    {B₀ : Finset W} (hB₀_ev : ∀ w ∈ B₀, Even (G.degree w))
    (hcond : v ∉ B₀ ∨ c ∈ B₀ ∨ Even B₀.card) :
    ∃ L : List (PathPiece G), IsCleanDecomp G L ∧ 2 * (B₀ ∩ evenSupport G L).card ≤ B₀.card := by
  classical
  let G' := G.induce {x : W | x ≠ p}
  have hcp : c ≠ p := hpc.ne.symm
  let c' : {x : W | x ≠ p} := ⟨c, hcp⟩
  let v' : {x : W | x ≠ p} := ⟨v, hvp⟩
  have hcard' : Fintype.card {x : W | x ≠ p} = 7 := by
    have h1 : Fintype.card {x : W // x ≠ p} = 7 := by
      have hu : Fintype.card {x : W // x = p} = 1 := Fintype.card_unique
      rw [Fintype.card_subtype_compl, hu, hcard]
    rw [← h1]
    exact Fintype.card_congr ⟨fun ⟨x, hx⟩ => ⟨x, hx⟩, fun ⟨x, hx⟩ => ⟨x, hx⟩, fun _ => rfl, fun _ => rfl⟩
  have hdeg_p : G.degree p = 1 := by
    rw [← G.card_neighborFinset_eq_degree, Finset.card_eq_one]
    exact ⟨c, by ext z; simp only [mem_neighborFinset, Finset.mem_singleton]; exact ⟨huniq_p z, fun h => h ▸ hpc⟩⟩
  have hdeg_c : G'.degree c' + 1 = G.degree c := by
    rw [← G'.card_neighborFinset_eq_degree, ← G.card_neighborFinset_eq_degree]
    have hbij : (G'.neighborFinset c').card = ((G.neighborFinset c).erase p).card := by
      refine Finset.card_bij (fun x _ => x.1)
        (fun x hx => Finset.mem_erase.mpr ⟨x.2, (mem_neighborFinset G c x.1).mpr ((mem_neighborFinset G' c' x).mp hx)⟩)
        (fun _ _ _ _ h => Subtype.ext h)
        (fun z hz => ⟨⟨z, (Finset.mem_erase.mp hz).1⟩,
          (mem_neighborFinset G' c' _).mpr ((mem_neighborFinset G c z).mp (Finset.mem_of_mem_erase hz)), rfl⟩)
    rw [hbij, Finset.card_erase_of_mem ((mem_neighborFinset G c p).mpr hpc.symm)]
    have hpos : 0 < (G.neighborFinset c).card := Finset.card_pos.mpr ⟨p, (mem_neighborFinset G c p).mpr hpc.symm⟩
    omega
  have hdeg_other : ∀ (w : W) (hw : w ≠ p), w ≠ c → G'.degree ⟨w, hw⟩ = G.degree w := by
    intro w hw hwc
    rw [← G'.card_neighborFinset_eq_degree, ← G.card_neighborFinset_eq_degree]
    refine Finset.card_bij (fun x _ => x.1)
      (fun x hx => (mem_neighborFinset G w x.1).mpr ((mem_neighborFinset G' ⟨w, hw⟩ x).mp hx))
      (fun _ _ _ _ h => Subtype.ext h)
      (fun z hz => ?_)
    have hzp : z ≠ p := fun h => by subst z; exact hwc (huniq_p w ((mem_neighborFinset G w p).mp hz).symm)
    exact ⟨⟨z, hzp⟩, (mem_neighborFinset G' ⟨w, hw⟩ _).mpr ((mem_neighborFinset G w z).mp hz), rfl⟩
  -- `G' - v'` has `|V_E| ≤ 2`, hence `HalfClean (G'.induce {z | z ≠ v'})`!
  have hH'_hc : HalfClean (G'.induce {z : {x : W | x ≠ p} | z ≠ v'}) := by
    let H' := G'.induce {z : {x : W | x ≠ p} | z ≠ v'}
    apply halfClean_of_evenVerts_card_le_two H'
    -- Every `z ≠ v'` is adjacent to `v'` in `G'` (since `G'.degree v' = 6` and `|V(G')| = 7`),
    -- so `H'.degree z + 1 = G'.degree z`! Hence `z` is even in `H'` iff `z` is ODD in `G'`!
    have hadj_v' : ∀ z : {x : W | x ≠ p}, z ≠ v' → G'.Adj v' z := fun z hzv => by
      have hnb : G'.neighborFinset v' = Finset.univ.erase v' :=
        Finset.eq_of_subset_of_card_le
          (fun w hw => Finset.mem_erase.mpr ⟨((mem_neighborFinset G' v' w).mp hw).ne.symm, Finset.mem_univ w⟩)
          (by rw [Finset.card_erase_of_mem (Finset.mem_univ v'), Finset.card_univ, hcard',
            G'.card_neighborFinset_eq_degree]; exact hdv.ge)
      exact (mem_neighborFinset G' v' z).mp (hnb ▸ Finset.mem_erase.mpr ⟨hzv, Finset.mem_univ z⟩)
    have hdeg_H' : ∀ z : {z : {x : W | x ≠ p} | z ≠ v'}, H'.degree z + 1 = G'.degree z.1 := by
      intro z
      rw [← H'.card_neighborFinset_eq_degree, ← G'.card_neighborFinset_eq_degree]
      have hbij : (H'.neighborFinset z).card = ((G'.neighborFinset z.1).erase v').card := by
        refine Finset.card_bij (fun x _ => x.1)
          (fun x hx => Finset.mem_erase.mpr ⟨x.2, (mem_neighborFinset G' z.1 x.1).mpr ((mem_neighborFinset H' z x).mp hx)⟩)
          (fun _ _ _ _ h => Subtype.ext h)
          (fun w hw => ⟨⟨w, (Finset.mem_erase.mp hw).1⟩,
            (mem_neighborFinset H' z _).mpr ((mem_neighborFinset G' z.1 w).mp (Finset.mem_of_mem_erase hw)), rfl⟩)
      rw [hbij, Finset.card_erase_of_mem ((mem_neighborFinset G' z.1 v').mpr (hadj_v' z.1 z.2).symm)]
      have hpos : 0 < (G'.neighborFinset z.1).card :=
        Finset.card_pos.mpr ⟨v', (mem_neighborFinset G' z.1 v').mpr (hadj_v' z.1 z.2).symm⟩
      omega
    -- Map `evenVerts H'` injectively into `insert c (Finset.univ \ evenVerts G)`? Even cleaner:
    -- `z.1.1 ∈ evenVerts G` iff `z.1.1 = c` (when `Even G.degree c`) or... wait:
    -- If `z ∈ evenVerts H'`, then `Odd (G'.degree z.1)`, so EITHER `z.1.1 = c` OR `z.1.1 ∉ evenVerts G` (and `z.1.1 ≠ p`)!
    -- Since `(Finset.univ \ evenVerts G).card = 8 - 6 = 2` and `p ∈ Finset.univ \ evenVerts G`,
    -- `((Finset.univ \ evenVerts G).erase p).card = 1`! So `insert c ((Finset.univ \ evenVerts G).erase p)` has card ≤ 2!
    let S_odd : Finset W := insert c ((Finset.univ \ evenVerts G).erase p)
    have hp_not_ev : p ∉ evenVerts G := fun hm => by
      have := (Finset.mem_filter.mp hm).2; rcases this with ⟨k, hk⟩; omega
    have hSodd_le2 : S_odd.card ≤ 2 := by
      have h1 : (Finset.univ \ evenVerts G).card = 2 := by
        have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (evenVerts G))
        rw [Finset.card_univ, hcard, hevc6] at this; omega
      have h2 : ((Finset.univ \ evenVerts G).erase p).card = 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_sdiff.mpr ⟨Finset.mem_univ p, hp_not_ev⟩), h1]
      exact (Finset.card_insert_le c _).trans (by omega)
    have hcard_le : (evenVerts H').card ≤ S_odd.card := by
      refine Finset.card_le_card_of_injOn (fun z => z.1.1) ?_ ?_
      · intro z hz
        have hze : Even (H'.degree z) := (Finset.mem_filter.mp hz).2
        have hzo : Odd (G'.degree z.1) := by rcases hze with ⟨k, hk⟩; have := hdeg_H' z; exact ⟨k, by omega⟩
        by_cases hzc : z.1.1 = c
        · exact Finset.mem_insert.mpr (Or.inl hzc)
        · apply Finset.mem_insert_of_mem
          refine Finset.mem_erase.mpr ⟨z.1.2, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hm => ?_⟩⟩
          have hge := (Finset.mem_filter.mp hm).2
          rw [← hdeg_other z.1.1 z.1.2 hzc] at hge
          exact Nat.not_even_iff_odd.mpr hzo hge
      · intro a _ b _ h; exact Subtype.ext (Subtype.ext h)
    exact hcard_le.trans hSodd_le2
  -- Helper: lift ANY subset `T ⊆ B₀.erase c` to `G'` (`T' : Finset {x | x ≠ p}`)!
  have hlift_sub : ∀ (T : Finset W), T ⊆ B₀.erase c →
      ∃ T' : Finset {x : W | x ≠ p},
        T'.card = T.card ∧
        (∀ x ∈ T', Even (G'.degree x)) ∧
        (∀ x : {x : W | x ≠ p}, x ∈ T' ↔ x.1 ∈ T) := by
    intro T hT
    refine ⟨Finset.univ.filter (fun x : {x : W | x ≠ p} => x.1 ∈ T), ?_, ?_, ?_⟩
    · refine Finset.card_bij (fun x _ => x.1) (fun x hx => (Finset.mem_filter.mp hx).2)
        (fun _ _ _ _ h => Subtype.ext h) (fun w hw => ?_)
      have hwp : w ≠ p := fun h => by
        subst w; rcases hB₀_ev p (Finset.erase_subset c B₀ (hT hw)) with ⟨k, hk⟩; omega
      exact ⟨⟨w, hwp⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩, rfl⟩
    · intro x hx
      have hxT : x.1 ∈ T := (Finset.mem_filter.mp hx).2
      have hxc : x.1 ≠ c := (Finset.mem_erase.mp (hT hxT)).1
      rw [hdeg_other x.1 x.2 hxc]
      exact hB₀_ev x.1 (Finset.erase_subset c B₀ (hT hxT))
    · intro x; simp
  -- Helper: from `HalfCleanAt G' T'` with `T ⊆ B₀.erase c` → clean `L` on `G` with `(T ∩ S(L)).card ≤ (T' ∩ S(L')).card`!
  have hfinish_T : ∀ (T : Finset W) (hT : T ⊆ B₀.erase c)
      (T' : Finset {x : W | x ≠ p}) (hT'_iff : ∀ x : {x : W | x ≠ p}, x ∈ T' ↔ x.1 ∈ T)
      (L' : List (PathPiece (G.induce {x : W | x ≠ p}))) (hcl' : IsCleanDecomp (G.induce {x : W | x ≠ p}) L'),
      ∃ L : List (PathPiece G), IsCleanDecomp G L ∧
        (T ∩ evenSupport G L).card ≤ (T' ∩ evenSupport (G.induce {x : W | x ≠ p}) L').card ∧
        (Even (G.degree c) → c ∉ evenSupport G L) := by
    intro T hT T' hT'_iff L' hcl'
    obtain ⟨L, hcl, hsub, hc_not⟩ := attach_pendant_clean hpc huniq_p L' hcl'
    refine ⟨L, hcl, ?_, hc_not⟩
    have hcard_img : ((T' ∩ evenSupport (G.induce {x : W | x ≠ p}) L').image Subtype.val).card =
        (T' ∩ evenSupport (G.induce {x : W | x ≠ p}) L').card :=
      Finset.card_image_of_injective _ Subtype.val_injective
    rw [← hcard_img]
    refine Finset.card_le_card (fun w hw => ?_)
    rcases Finset.mem_inter.mp hw with ⟨hwT, hwS⟩
    have hwp : w ≠ p := fun h => by
      subst w; rcases hB₀_ev p (Finset.erase_subset c B₀ (hT hwT)) with ⟨k, hk⟩; omega
    exact Finset.mem_image.mpr ⟨⟨w, hwp⟩, Finset.mem_inter.mpr ⟨(hT'_iff ⟨w, hwp⟩).mpr hwT, hsub w hwp hwS⟩, rfl⟩
  -- Now handle all 3 branches of `hcond : v ∉ B₀ ∨ c ∈ B₀ ∨ Even B₀.card`!
  rcases hcond with hv_not | hc_in | hB₀_even
  · -- Branch 1: `v ∉ B₀`! Run `halfCleanAt_deg6_notB0_card_seven` on `T = B₀.erase c`!
    obtain ⟨T', hT'_card, hT'_ev, hT'_iff⟩ := hlift_sub (B₀.erase c) (Finset.Subset.refl _)
    have hv'_not : v' ∉ T' := fun hm => hv_not (Finset.erase_subset c B₀ ((hT'_iff v').mp hm))
    obtain ⟨L', hcl', hhalf'⟩ :=
      halfCleanAt_deg6_notB0_card_seven hcard' hdv hT'_ev hv'_not hH'_hc
    obtain ⟨L, hcl, hle, hc_not⟩ := hfinish_T (B₀.erase c) (Finset.Subset.refl _) T' hT'_iff L' hcl'
    have hsub_B : B₀ ∩ evenSupport G L ⊆ B₀.erase c ∩ evenSupport G L := by
      intro w hw; rcases Finset.mem_inter.mp hw with ⟨hwB, hwS⟩
      have hwc : w ≠ c := fun h => by subst w; exact hc_not (hB₀_ev c hwB) hwS
      exact Finset.mem_inter.mpr ⟨Finset.mem_erase.mpr ⟨hwc, hwB⟩, hwS⟩
    have h1 := Finset.card_le_card hsub_B
    have h2 : (B₀.erase c).card ≤ B₀.card := Finset.card_erase_le
    exact ⟨L, hcl, by omega⟩
  · -- Branch 2: `c ∈ B₀`!
    by_cases hvc : v = c
    · -- `v = c` ⇒ `v ∉ B₀.erase c`! Same as Branch 1!
      obtain ⟨T', hT'_card, hT'_ev, hT'_iff⟩ := hlift_sub (B₀.erase c) (Finset.Subset.refl _)
      have hv'_not : v' ∉ T' := fun hm => (Finset.mem_erase.mp ((hT'_iff v').mp hm)).1 hvc
      obtain ⟨L', hcl', hhalf'⟩ :=
        halfCleanAt_deg6_notB0_card_seven hcard' hdv hT'_ev hv'_not hH'_hc
      obtain ⟨L, hcl, hle, hc_not⟩ := hfinish_T (B₀.erase c) (Finset.Subset.refl _) T' hT'_iff L' hcl'
      have hsub_B : B₀ ∩ evenSupport G L ⊆ B₀.erase c ∩ evenSupport G L := by
        intro w hw; rcases Finset.mem_inter.mp hw with ⟨hwB, hwS⟩
        have hwc : w ≠ c := fun h => by subst w; exact hc_not (hB₀_ev c hwB) hwS
        exact Finset.mem_inter.mpr ⟨Finset.mem_erase.mpr ⟨hwc, hwB⟩, hwS⟩
      have h1 := Finset.card_le_card hsub_B
      have h2 : (B₀.erase c).card ≤ B₀.card := Finset.card_erase_le
      exact ⟨L, hcl, by omega⟩
    · -- `v ≠ c` and `c ∈ B₀`!
      by_cases hvB : v ∈ B₀
      · -- Check parity of `B₀.card`:
        rcases Nat.even_or_odd B₀.card with hBe | hBo
        · -- `Even B₀.card`: erase BOTH `c` and `v` (`|T| = |B₀| - 2`)!
          let T := (B₀.erase c).erase v
          have hT_sub : T ⊆ B₀.erase c := Finset.erase_subset v _
          obtain ⟨T', hT'_card, hT'_ev, hT'_iff⟩ := hlift_sub T hT_sub
          have hv'_not : v' ∉ T' := fun hm => (Finset.mem_erase.mp ((hT'_iff v').mp hm)).1 rfl
          obtain ⟨L', hcl', hhalf'⟩ :=
            halfCleanAt_deg6_notB0_card_seven hcard' hdv hT'_ev hv'_not hH'_hc
          obtain ⟨L, hcl, hle, hc_not⟩ := hfinish_T T hT_sub T' hT'_iff L' hcl'
          have hsub_B : B₀ ∩ evenSupport G L ⊆ insert v (T ∩ evenSupport G L) := by
            intro w hw; rcases Finset.mem_inter.mp hw with ⟨hwB, hwS⟩
            by_cases hwv : w = v
            · exact Finset.mem_insert.mpr (Or.inl hwv)
            · have hwc : w ≠ c := fun h => by subst w; exact hc_not (hB₀_ev c hwB) hwS
              exact Finset.mem_insert_of_mem (Finset.mem_inter.mpr
                ⟨Finset.mem_erase.mpr ⟨hwv, Finset.mem_erase.mpr ⟨hwc, hwB⟩⟩, hwS⟩)
          have h1 : (B₀ ∩ evenSupport G L).card ≤ (T ∩ evenSupport G L).card + 1 :=
            (Finset.card_le_card hsub_B).trans (Finset.card_insert_le v _)
          have hT_c : T.card + 2 = B₀.card := by
            have hv_in : v ∈ B₀.erase c := Finset.mem_erase.mpr ⟨hvc, hvB⟩
            rw [Finset.card_erase_of_mem hv_in, Finset.card_erase_of_mem hc_in]
            have h2 : 2 ≤ B₀.card := by
              have hsub2 : ({v, c} : Finset W) ⊆ B₀ := by
                intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
                rcases hx with rfl | rfl; exact hvB; exact hc_in
              exact (Finset.card_pair hvc) ▸ Finset.card_le_card hsub2
            omega
          exact ⟨L, hcl, by omega⟩
        · -- `Odd B₀.card`: `T = B₀.erase c` has EVEN cardinality and `v' ∈ T'`!
          obtain ⟨T', hT'_card, hT'_ev, hT'_iff⟩ := hlift_sub (B₀.erase c) (Finset.Subset.refl _)
          have hv'_in : v' ∈ T' := (hT'_iff v').mpr (Finset.mem_erase.mpr ⟨hvc, hvB⟩)
          have hT'_even : Even T'.card := by
            rw [hT'_card, Finset.card_erase_of_mem hc_in]
            rcases hBo with ⟨k, hk⟩; exact ⟨k, by omega⟩
          obtain ⟨L', hcl', hhalf'⟩ :=
            halfCleanAt_deg6_even_card_seven hcard' hdv hT'_ev hv'_in hT'_even hH'_hc
          obtain ⟨L, hcl, hle, hc_not⟩ := hfinish_T (B₀.erase c) (Finset.Subset.refl _) T' hT'_iff L' hcl'
          have hsub_B : B₀ ∩ evenSupport G L ⊆ B₀.erase c ∩ evenSupport G L := by
            intro w hw; rcases Finset.mem_inter.mp hw with ⟨hwB, hwS⟩
            have hwc : w ≠ c := fun h => by subst w; exact hc_not (hB₀_ev c hwB) hwS
            exact Finset.mem_inter.mpr ⟨Finset.mem_erase.mpr ⟨hwc, hwB⟩, hwS⟩
          have h1 := Finset.card_le_card hsub_B
          have h2 : (B₀.erase c).card ≤ B₀.card := Finset.card_erase_le
          exact ⟨L, hcl, by omega⟩
      · -- `v ∉ B₀`: same as Branch 1!
        obtain ⟨T', hT'_card, hT'_ev, hT'_iff⟩ := hlift_sub (B₀.erase c) (Finset.Subset.refl _)
        have hv'_not : v' ∉ T' := fun hm => hvB (Finset.erase_subset c B₀ ((hT'_iff v').mp hm))
        obtain ⟨L', hcl', hhalf'⟩ :=
          halfCleanAt_deg6_notB0_card_seven hcard' hdv hT'_ev hv'_not hH'_hc
        obtain ⟨L, hcl, hle, hc_not⟩ := hfinish_T (B₀.erase c) (Finset.Subset.refl _) T' hT'_iff L' hcl'
        have hsub_B : B₀ ∩ evenSupport G L ⊆ B₀.erase c ∩ evenSupport G L := by
          intro w hw; rcases Finset.mem_inter.mp hw with ⟨hwB, hwS⟩
          have hwc : w ≠ c := fun h => by subst w; exact hc_not (hB₀_ev c hwB) hwS
          exact Finset.mem_inter.mpr ⟨Finset.mem_erase.mpr ⟨hwc, hwB⟩, hwS⟩
        have h1 := Finset.card_le_card hsub_B
        have h2 : (B₀.erase c).card ≤ B₀.card := Finset.card_erase_le
        exact ⟨L, hcl, by omega⟩
  · -- Branch 3: `Even B₀.card`! If `c ∈ B₀` or `v ∉ B₀` already covered; else `c ∉ B₀ ∧ v ∈ B₀`!
    by_cases hc_in : c ∈ B₀
    · by_cases hvc : v = c
      · obtain ⟨T', hT'_card, hT'_ev, hT'_iff⟩ := hlift_sub (B₀.erase c) (Finset.Subset.refl _)
        have hv'_not : v' ∉ T' := fun hm => (Finset.mem_erase.mp ((hT'_iff v').mp hm)).1 hvc
        obtain ⟨L', hcl', hhalf'⟩ :=
          halfCleanAt_deg6_notB0_card_seven hcard' hdv hT'_ev hv'_not hH'_hc
        obtain ⟨L, hcl, hle, hc_not⟩ := hfinish_T (B₀.erase c) (Finset.Subset.refl _) T' hT'_iff L' hcl'
        have hsub_B : B₀ ∩ evenSupport G L ⊆ B₀.erase c ∩ evenSupport G L := by
          intro w hw; rcases Finset.mem_inter.mp hw with ⟨hwB, hwS⟩
          have hwc : w ≠ c := fun h => by subst w; exact hc_not (hB₀_ev c hwB) hwS
          exact Finset.mem_inter.mpr ⟨Finset.mem_erase.mpr ⟨hwc, hwB⟩, hwS⟩
        have h1 := Finset.card_le_card hsub_B
        have h2 : (B₀.erase c).card ≤ B₀.card := Finset.card_erase_le
        exact ⟨L, hcl, by omega⟩
      · by_cases hvB : v ∈ B₀
        · let T := (B₀.erase c).erase v
          have hT_sub : T ⊆ B₀.erase c := Finset.erase_subset v _
          obtain ⟨T', hT'_card, hT'_ev, hT'_iff⟩ := hlift_sub T hT_sub
          have hv'_not : v' ∉ T' := fun hm => (Finset.mem_erase.mp ((hT'_iff v').mp hm)).1 rfl
          obtain ⟨L', hcl', hhalf'⟩ :=
            halfCleanAt_deg6_notB0_card_seven hcard' hdv hT'_ev hv'_not hH'_hc
          obtain ⟨L, hcl, hle, hc_not⟩ := hfinish_T T hT_sub T' hT'_iff L' hcl'
          have hsub_B : B₀ ∩ evenSupport G L ⊆ insert v (T ∩ evenSupport G L) := by
            intro w hw; rcases Finset.mem_inter.mp hw with ⟨hwB, hwS⟩
            by_cases hwv : w = v
            · exact Finset.mem_insert.mpr (Or.inl hwv)
            · have hwc : w ≠ c := fun h => by subst w; exact hc_not (hB₀_ev c hwB) hwS
              exact Finset.mem_insert_of_mem (Finset.mem_inter.mpr
                ⟨Finset.mem_erase.mpr ⟨hwv, Finset.mem_erase.mpr ⟨hwc, hwB⟩⟩, hwS⟩)
          have h1 : (B₀ ∩ evenSupport G L).card ≤ (T ∩ evenSupport G L).card + 1 :=
            (Finset.card_le_card hsub_B).trans (Finset.card_insert_le v _)
          have hT_c : T.card + 2 = B₀.card := by
            have hv_in : v ∈ B₀.erase c := Finset.mem_erase.mpr ⟨hvc, hvB⟩
            rw [Finset.card_erase_of_mem hv_in, Finset.card_erase_of_mem hc_in]
            have h2 : 2 ≤ B₀.card := by
              have hsub2 : ({v, c} : Finset W) ⊆ B₀ := by
                intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
                rcases hx with rfl | rfl; exact hvB; exact hc_in
              exact (Finset.card_pair hvc) ▸ Finset.card_le_card hsub2
            omega
          exact ⟨L, hcl, by omega⟩
        · obtain ⟨T', hT'_card, hT'_ev, hT'_iff⟩ := hlift_sub (B₀.erase c) (Finset.Subset.refl _)
          have hv'_not : v' ∉ T' := fun hm => hvB (Finset.erase_subset c B₀ ((hT'_iff v').mp hm))
          obtain ⟨L', hcl', hhalf'⟩ :=
            halfCleanAt_deg6_notB0_card_seven hcard' hdv hT'_ev hv'_not hH'_hc
          obtain ⟨L, hcl, hle, hc_not⟩ := hfinish_T (B₀.erase c) (Finset.Subset.refl _) T' hT'_iff L' hcl'
          have hsub_B : B₀ ∩ evenSupport G L ⊆ B₀.erase c ∩ evenSupport G L := by
            intro w hw; rcases Finset.mem_inter.mp hw with ⟨hwB, hwS⟩
            have hwc : w ≠ c := fun h => by subst w; exact hc_not (hB₀_ev c hwB) hwS
            exact Finset.mem_inter.mpr ⟨Finset.mem_erase.mpr ⟨hwc, hwB⟩, hwS⟩
          have h1 := Finset.card_le_card hsub_B
          have h2 : (B₀.erase c).card ≤ B₀.card := Finset.card_erase_le
          exact ⟨L, hcl, by omega⟩
    · -- `c ∉ B₀` and `Even B₀.card`!
      have hB_eq : B₀.erase c = B₀ := Finset.erase_eq_of_notMem hc_in
      obtain ⟨T', hT'_card, hT'_ev, hT'_iff⟩ := hlift_sub (B₀.erase c) (Finset.Subset.refl _)
      by_cases hvB : v ∈ B₀
      · have hv'_in : v' ∈ T' := (hT'_iff v').mpr (by rw [hB_eq]; exact hvB)
        have hT'_even : Even T'.card := by rw [hT'_card, hB_eq]; exact hB₀_even
        obtain ⟨L', hcl', hhalf'⟩ :=
          halfCleanAt_deg6_even_card_seven hcard' hdv hT'_ev hv'_in hT'_even hH'_hc
        obtain ⟨L, hcl, hle, _⟩ := hfinish_T (B₀.erase c) (Finset.Subset.refl _) T' hT'_iff L' hcl'
        rw [hB_eq] at hle hT'_card
        exact ⟨L, hcl, by omega⟩
      · have hv'_not : v' ∉ T' := fun hm => hvB (by rw [← hB_eq]; exact (hT'_iff v').mp hm)
        obtain ⟨L', hcl', hhalf'⟩ :=
          halfCleanAt_deg6_notB0_card_seven hcard' hdv hT'_ev hv'_not hH'_hc
        obtain ⟨L, hcl, hle, _⟩ := hfinish_T (B₀.erase c) (Finset.Subset.refl _) T' hT'_iff L' hcl'
        rw [hB_eq] at hle hT'_card
        exact ⟨L, hcl, by omega⟩

/-- Two distinct indices in `M` with endpoint `a` force `2 ≤ endCount M a`. -/
private lemma two_le_endCount_of_ne_idx {W : Type*} [DecidableEq W] {H : SimpleGraph W}
    (M : List (PathPiece H)) (a : W) (i j : Fin M.length) (hij : i ≠ j)
    (hi : (M[i]).fst = a ∨ (M[i]).snd = a) (hj : (M[j]).fst = a ∨ (M[j]).snd = a) :
    2 ≤ endCount M a := by
  induction M with
  | nil => exact Fin.elim0 i
  | cons P rest ih =>
    have hpos_of : ∀ (k : Fin rest.length), (rest[k]).fst = a ∨ (rest[k]).snd = a → 1 ≤ endCount rest a := by
      intro k hk
      have hpos : 0 < endCount rest a := by
        rw [endCount, List.countP_pos_iff]
        exact ⟨rest[k], List.getElem_mem k.isLt, decide_eq_true (hk.imp Eq.symm Eq.symm)⟩
      omega
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero => exact absurd rfl hij
      | succ j' =>
        have hP : a = P.fst ∨ a = P.snd := hi.imp Eq.symm Eq.symm
        have h1 : 1 ≤ endCount rest a := hpos_of j' hj
        simp only [endCount, List.countP_cons, decide_eq_true hP, ↓reduceIte]
        change 2 ≤ endCount rest a + 1; omega
    | succ i' =>
      cases j using Fin.cases with
      | zero =>
        have hP : a = P.fst ∨ a = P.snd := hj.imp Eq.symm Eq.symm
        have h1 : 1 ≤ endCount rest a := hpos_of i' hi
        simp only [endCount, List.countP_cons, decide_eq_true hP, ↓reduceIte]
        change 2 ≤ endCount rest a + 1; omega
      | succ j' =>
        have hne' : i' ≠ j' := fun h => hij (congrArg Fin.succ h)
        have h2 := ih i' j' hne' hi hj
        simp only [endCount, List.countP_cons]
        change 2 ≤ endCount rest a + (if decide (a = P.fst ∨ a = P.snd) then 1 else 0)
        omega

/-- Among any 3 distinct path pieces, a vertex satisfying `card_paths_containing_le_two`
must miss at least one of them (avoids `classical` vs `DecidableEq` mismatch on `Finset.filter`). -/
private lemma exists_miss_of_card_le_two {W : Type*} [Fintype W] [DecidableEq W]
    {H : SimpleGraph W} [DecidableRel H.Adj]
    {L : List (PathPiece H)} (hpd : PairwiseEdgeDisj L) {x : W}
    (hdeg : (H.degree x ≤ 3 ∧ endCount L x = 1) ∨ (H.degree x ≤ 4 ∧ endCount L x = 0))
    {i₀ i₁ i₂ : Fin L.length} (h01 : i₀ ≠ i₁) (h02 : i₀ ≠ i₂) (h12 : i₁ ≠ i₂) :
    x ∉ (L[i₀]).walk.support ∨ x ∉ (L[i₁]).walk.support ∨ x ∉ (L[i₂]).walk.support := by
  have hle := C3H2Deg6Lifts.card_paths_containing_le_two hpd hdeg
  by_contra hall; push Not at hall
  have hsub : ({i₀, i₁, i₂} : Finset (Fin L.length)) ⊆
      Finset.univ.filter (fun i : Fin L.length => x ∈ (L[i.val]).walk.support) := by
    intro i hi; simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rw [Finset.mem_filter]; refine ⟨Finset.mem_univ i, ?_⟩
    rcases hi with rfl | rfl | rfl; exact hall.1; exact hall.2.1; exact hall.2.2
  have h3 : ({i₀, i₁, i₂} : Finset (Fin L.length)).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [h01, h02]), Finset.card_pair h12]
  have := h3 ▸ Finset.card_le_card hsub; omega

/-- Case `|B₀| = 3` of `pendant_card8_odd_B0_u_in_B0`. -/
private lemma pendant_card8_odd_B0_card3 {W : Type*} [Fintype W] [DecidableEq W]
    {G : SimpleGraph W} [DecidableRel G.Adj]
    {p c u o : W} (hdeg_p : G.degree p = 1) (hup : u ≠ p) (huc : u ≠ c) (hcp : c ≠ p)
    (hdu : G.degree u = 6) (hop : o ≠ p) (hou : o ≠ u) (ho_odd : Odd (G.degree o))
    (hnb_u : G.neighborFinset u = (Finset.univ.erase u).erase p)
    (hadj_u : ∀ w : W, w ≠ u → w ≠ p → G.Adj u w)
    [DecidableRel (deleteVertexEdges G u).Adj]
    (hH_adj_p : (deleteVertexEdges G u).Adj p c)
    (hH_uniq_p : ∀ z : W, (deleteVertexEdges G u).Adj p z → z = c)
    (L_H : List (PathPiece (deleteVertexEdges G u)))
    (hcl_H : IsCleanDecomp (deleteVertexEdges G u) L_H)
    (hec_H_o : endCount L_H o = 0)
    (hec_H_other : ∀ w : W, w ≠ u → w ≠ o → endCount L_H w = 1)
    (hclean_G : ∀ (L : List (PathPiece G)), IsPathListDecomp G L →
      (endCount L u = 0 ∨ endCount L u = 2) →
      endCount L o = 1 → endCount L p = 1 →
      (∀ w : W, w ≠ u → w ≠ o → w ≠ p → endCount L w = 0 ∨ endCount L w = 2) →
      IsCleanDecomp G L)
    {B₀ : Finset W} (hB₀_ev : ∀ w ∈ B₀, Even (G.degree w))
    (hc_notB₀ : c ∉ B₀) (hu_inB₀ : u ∈ B₀) (hB3 : B₀.card = 3) :
    ∃ L : List (PathPiece G), IsCleanDecomp G L ∧ 2 * (B₀ ∩ evenSupport G L).card ≤ B₀.card := by
  classical
  let H := deleteVertexEdges G u
  have hidx_of : ∀ w : W, w ≠ u → w ≠ o →
      ∃ i : Fin L_H.length, (L_H[i]).fst = w ∨ (L_H[i]).snd = w := fun w hwu hwo => by
    have hpos : 0 < endCount L_H w := by rw [hec_H_other w hwu hwo]; omega
    rw [endCount, List.countP_pos_iff] at hpos
    rcases hpos with ⟨P, hP, hcond⟩
    simp only [decide_eq_true_eq] at hcond
    obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hP
    exact ⟨⟨idx, hidx⟩, hcond.imp Eq.symm Eq.symm⟩
  have hcard_er : (B₀.erase u).card = 2 := by rw [Finset.card_erase_of_mem hu_inB₀, hB3]
  obtain ⟨b₁, b₂, hb12, hBer_eq⟩ := Finset.card_eq_two.mp hcard_er
  have hB_eq : B₀ = {u, b₁, b₂} := by rw [← Finset.insert_erase hu_inB₀, hBer_eq]
  have hb1_in : b₁ ∈ B₀ := Finset.erase_subset u B₀ (hBer_eq ▸ Finset.mem_insert_self _ _)
  have hb2_in : b₂ ∈ B₀ := Finset.erase_subset u B₀ (hBer_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  have hb1_u : b₁ ≠ u := (Finset.mem_erase.mp (hBer_eq ▸ Finset.mem_insert_self _ _)).1
  have hb2_u : b₂ ≠ u := (Finset.mem_erase.mp (hBer_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))).1
  have hb1_p : b₁ ≠ p := fun h => by rcases hB₀_ev p (h ▸ hb1_in) with ⟨k, hk⟩; omega
  have hb2_p : b₂ ≠ p := fun h => by rcases hB₀_ev p (h ▸ hb2_in) with ⟨k, hk⟩; omega
  have hb1_o : b₁ ≠ o := fun h => Nat.not_even_iff_odd.mpr ho_odd (hB₀_ev o (h ▸ hb1_in))
  have hb2_o : b₂ ≠ o := fun h => Nat.not_even_iff_odd.mpr ho_odd (hB₀_ev o (h ▸ hb2_in))
  have hb1_c : b₁ ≠ c := fun h => hc_notB₀ (h ▸ hb1_in)
  have hb2_c : b₂ ≠ c := fun h => hc_notB₀ (h ▸ hb2_in)
  obtain ⟨i₁, hi₁⟩ := hidx_of b₁ hb1_u hb1_o
  obtain ⟨i₂, hi₂⟩ := hidx_of b₂ hb2_u hb2_o
  by_cases hi12 : i₁ ≠ i₂
  · obtain ⟨L, hdec, hecu, hec_nb, hec_out⟩ :=
      C4FullPTreeCard7.insert_vertex_zero_cont u L_H hcl_H.1 [(b₁, i₁), (b₂, i₂)]
        (by simp [hb12]) (by simp [hi12])
        (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
            rcases hq with rfl | rfl; exact hadj_u b₁ hb1_u hb1_p; exact hadj_u b₂ hb2_u hb2_p)
        (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
            rcases hq with rfl | rfl; exact hi₁; exact hi₂)
    rw [hdu] at hecu; simp only [List.length_cons, List.length_nil] at hecu
    have hcl : IsCleanDecomp G L := hclean_G L hdec (Or.inr hecu)
      (by rw [hec_nb o ((mem_neighborFinset G u o).mpr (hadj_u o hou hop)), hec_H_o]
          simp [hb1_o.symm, hb2_o.symm])
      (by rw [hec_out p hup.symm (fun hm => by rw [hnb_u] at hm; exact (Finset.mem_erase.mp hm).1 rfl),
        hec_H_other p hup.symm hop.symm])
      (fun w hwu hwo hwp => by
        rw [hec_nb w ((mem_neighborFinset G u w).mpr (hadj_u w hwu hwp)), hec_H_other w hwu hwo]
        by_cases hm : w = b₁ ∨ w = b₂
        · left; simp [hm]
        · right; push Not at hm; simp [hm.1, hm.2])
    have hsub : B₀ ∩ evenSupport G L ⊆ {u} := by
      intro w hw; rcases Finset.mem_inter.mp hw with ⟨hwB, hwS⟩
      rw [hB_eq] at hwB; simp only [Finset.mem_insert, Finset.mem_singleton] at hwB
      rcases hwB with hwu | hwb1 | hwb2
      · exact Finset.mem_singleton.mpr hwu
      · exfalso; subst w; have h2 := (mem_evenSupport.mp hwS).2
        rw [hec_nb b₁ ((mem_neighborFinset G u b₁).mpr (hadj_u b₁ hb1_u hb1_p)), hec_H_other b₁ hb1_u hb1_o] at h2
        simp at h2
      · exfalso; subst w; have h2 := (mem_evenSupport.mp hwS).2
        rw [hec_nb b₂ ((mem_neighborFinset G u b₂).mpr (hadj_u b₂ hb2_u hb2_p)), hec_H_other b₂ hb2_u hb2_o] at h2
        simp at h2
    have hle1 : (B₀ ∩ evenSupport G L).card ≤ 1 := (Finset.card_le_card hsub).trans (by simp)
    exact ⟨L, hcl, by omega⟩
  · push Not at hi12; subst i₂
    by_cases hex_miss : ∃ x : W, x ≠ u ∧ x ≠ p ∧ x ≠ b₁ ∧ x ≠ b₂ ∧ x ∉ (L_H[i₁]).walk.support
    · obtain ⟨x, hxu, hxp, hxb1, hxb2, hx_not⟩ := hex_miss
      obtain ⟨L, hdec, hecu, hec_nb, hec_out⟩ :=
        C4FullPTreeCard7.insert_vertex_one_cont u L_H hcl_H.1 b₁ i₁ [] x
          (by simp) (by simp) (hadj_u b₁ hb1_u hb1_p) (hadj_u x hxu hxp)
          (by simp) hi₁ (by simp) (by simp [hxb1]) hx_not
      rw [hdu] at hecu; simp only [List.length_nil] at hecu
      have hcl : IsCleanDecomp G L := hclean_G L hdec (Or.inl hecu)
        (by rw [hec_nb o ((mem_neighborFinset G u o).mpr (hadj_u o hou hop)), hec_H_o]
            simp [hb1_o.symm])
        (by rw [hec_out p hup.symm (fun hm => by rw [hnb_u] at hm; exact (Finset.mem_erase.mp hm).1 rfl),
          hec_H_other p hup.symm hop.symm])
        (fun w hwu hwo hwp => by
          rw [hec_nb w ((mem_neighborFinset G u w).mpr (hadj_u w hwu hwp)), hec_H_other w hwu hwo]
          by_cases hwb1 : w = b₁
          · left; simp [hwb1]
          · right; simp [hwb1])
      have hsub : B₀ ∩ evenSupport G L ⊆ {b₂} := by
        intro w hw; rcases Finset.mem_inter.mp hw with ⟨hwB, hwS⟩
        rw [hB_eq] at hwB; simp only [Finset.mem_insert, Finset.mem_singleton] at hwB
        rcases hwB with hwu | hwb1 | hwb2
        · exfalso; subst w; have := (mem_evenSupport.mp hwS).2; omega
        · exfalso; subst w; have h2 := (mem_evenSupport.mp hwS).2
          rw [hec_nb b₁ ((mem_neighborFinset G u b₁).mpr (hadj_u b₁ hb1_u hb1_p)), hec_H_other b₁ hb1_u hb1_o] at h2
          simp at h2
        · exact Finset.mem_singleton.mpr hwb2
      have hle1 : (B₀ ∩ evenSupport G L).card ≤ 1 := (Finset.card_le_card hsub).trans (by simp)
      exact ⟨L, hcl, by omega⟩
    · push Not at hex_miss
      have hc_in_Pin : c ∈ (L_H[i₁]).walk.support := hex_miss c huc.symm hcp hb1_c.symm hb2_c.symm
      let P_in := L_H[i₁]
      have hPin_ends : (P_in.fst = b₁ ∧ P_in.snd = b₂) ∨ (P_in.fst = b₂ ∧ P_in.snd = b₁) := by
        rcases hi₁ with h1 | h1 <;> rcases hi₂ with h2 | h2
        · exact absurd (h1.symm.trans h2) hb12
        · exact Or.inl ⟨h1, h2⟩
        · exact Or.inr ⟨h2, h1⟩
        · exact absurd (h1.symm.trans h2) hb12
      have hc_fst : c ≠ P_in.fst := by rcases hPin_ends with ⟨h1, _⟩ | ⟨h1, _⟩ <;> rw [h1] <;> [exact hb1_c.symm; exact hb2_c.symm]
      have hc_snd : c ≠ P_in.snd := by rcases hPin_ends with ⟨_, h2⟩ | ⟨_, h2⟩ <;> rw [h2] <;> [exact hb2_c.symm; exact hb1_c.symm]
      have hp_fst : p ≠ P_in.fst := by rcases hPin_ends with ⟨h1, _⟩ | ⟨h1, _⟩ <;> rw [h1] <;> [exact hb1_p.symm; exact hb2_p.symm]
      have hp_snd : p ≠ P_in.snd := by rcases hPin_ends with ⟨_, h2⟩ | ⟨_, h2⟩ <;> rw [h2] <;> [exact hb2_p.symm; exact hb1_p.symm]
      obtain ⟨Ra', Rb, rest, hRa_f, hRa_s, hRb_f, hRb_s, _, _, hRaRb_supp, _, _, hcases_reg⟩ :=
        reglue_pendant_at_internal hH_adj_p hH_uniq_p L_H hcl_H.1 (hec_H_other p hup.symm hop.symm)
          P_in (List.getElem_mem i₁.isLt) hc_in_Pin hc_fst hc_snd hp_fst hp_snd
      have ha_u : P_in.fst ≠ u ∧ P_in.snd ≠ u := by
        rcases hPin_ends with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] <;> [exact ⟨hb1_u, hb2_u⟩; exact ⟨hb2_u, hb1_u⟩]
      have ha_p : P_in.fst ≠ p ∧ P_in.snd ≠ p := ⟨hp_fst.symm, hp_snd.symm⟩
      have ha_o : P_in.fst ≠ o ∧ P_in.snd ≠ o := by
        rcases hPin_ends with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] <;> [exact ⟨hb1_o, hb2_o⟩; exact ⟨hb2_o, hb1_o⟩]
      rcases hcases_reg with ⟨hdec', hec'⟩ | ⟨Q, hQ_f, hQ_sc, hQ_sp, hdec', hec'_c, hec'_o⟩
      · let L_H' := Ra' :: Rb :: rest
        let idx0 : Fin L_H'.length := ⟨0, by simp [L_H']⟩
        let idx1 : Fin L_H'.length := ⟨1, by simp [L_H']⟩
        obtain ⟨L, hdec, hecu, hec_nb, hec_out⟩ :=
          C4FullPTreeCard7.insert_vertex_zero_cont u L_H' hdec' [(P_in.fst, idx0), (P_in.snd, idx1)]
            (by simp [P_in.ne_ends])
            (by simp only [List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons, List.not_mem_nil,
                  or_false, List.nodup_nil, and_true]
                exact ⟨fun h => by have := congrArg Fin.val h; simp [idx0, idx1] at this, not_false⟩)
            (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
                rcases hq with rfl | rfl; exact hadj_u _ ha_u.1 ha_p.1; exact hadj_u _ ha_u.2 ha_p.2)
            (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
                rcases hq with rfl | rfl; left; exact hRa_f; right; exact hRb_s)
        rw [hdu] at hecu; simp only [List.length_cons, List.length_nil] at hecu
        have hcl : IsCleanDecomp G L := hclean_G L hdec (Or.inr hecu)
          (by rw [hec_nb o ((mem_neighborFinset G u o).mpr (hadj_u o hou hop)), hec' o, hec_H_o]
              simp [ha_o.1.symm, ha_o.2.symm])
          (by rw [hec_out p hup.symm (fun hm => by rw [hnb_u] at hm; exact (Finset.mem_erase.mp hm).1 rfl),
            hec' p, hec_H_other p hup.symm hop.symm])
          (fun w hwu hwo hwp => by
            rw [hec_nb w ((mem_neighborFinset G u w).mpr (hadj_u w hwu hwp)), hec' w, hec_H_other w hwu hwo]
            by_cases hm : w = P_in.fst ∨ w = P_in.snd
            · left; simp [hm]
            · right; push Not at hm; simp [hm.1, hm.2])
        have hsub : B₀ ∩ evenSupport G L ⊆ {u} := by
          intro w hw; rcases Finset.mem_inter.mp hw with ⟨hwB, hwS⟩
          rw [hB_eq] at hwB; simp only [Finset.mem_insert, Finset.mem_singleton] at hwB
          rcases hwB with hwu | hwb1 | hwb2
          · exact Finset.mem_singleton.mpr hwu
          · exfalso; subst w; have h2 := (mem_evenSupport.mp hwS).2
            rw [hec_nb b₁ ((mem_neighborFinset G u b₁).mpr (hadj_u b₁ hb1_u hb1_p)), hec' b₁, hec_H_other b₁ hb1_u hb1_o] at h2
            have hm : b₁ = P_in.fst ∨ b₁ = P_in.snd := by rcases hPin_ends with ⟨h1, _⟩ | ⟨_, h2⟩ <;> [exact Or.inl h1.symm; exact Or.inr h2.symm]
            simp [hm] at h2
          · exfalso; subst w; have h2 := (mem_evenSupport.mp hwS).2
            rw [hec_nb b₂ ((mem_neighborFinset G u b₂).mpr (hadj_u b₂ hb2_u hb2_p)), hec' b₂, hec_H_other b₂ hb2_u hb2_o] at h2
            have hm : b₂ = P_in.fst ∨ b₂ = P_in.snd := by rcases hPin_ends with ⟨_, h2⟩ | ⟨h1, _⟩ <;> [exact Or.inr h2.symm; exact Or.inl h1.symm]
            simp [hm] at h2
        have hle1 : (B₀ ∩ evenSupport G L).card ≤ 1 := (Finset.card_le_card hsub).trans (by simp)
        exact ⟨L, hcl, by omega⟩
      · have hx_ex : ∃ x : W, x ∈ G.neighborFinset u ∧ x ≠ c ∧ x ≠ P_in.fst ∧ x ≠ P_in.snd := by
          have hcard_nb : (G.neighborFinset u).card = 6 := by rw [G.card_neighborFinset_eq_degree, hdu]
          have hpos : 0 < (G.neighborFinset u \ ({c, P_in.fst, P_in.snd} : Finset W)).card := by
            have hle3 : ({c, P_in.fst, P_in.snd} : Finset W).card ≤ 3 :=
              (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans (by simp)))
            have h2 := Finset.le_card_sdiff ({c, P_in.fst, P_in.snd} : Finset W) (G.neighborFinset u)
            omega
          obtain ⟨x, hx⟩ := Finset.card_pos.mp hpos
          rcases Finset.mem_sdiff.mp hx with ⟨hxn, hxnot⟩
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hxnot
          exact ⟨x, hxn, hxnot.1, hxnot.2.1, hxnot.2.2⟩
        obtain ⟨x, hxu_nb, hxc, hx1, hx2⟩ := hx_ex
        have hxu_adj : G.Adj u x := (mem_neighborFinset G u x).mp hxu_nb
        have hxp : x ≠ p := fun h => by rw [hnb_u] at hxu_nb; exact (Finset.mem_erase.mp hxu_nb).1 h
        let L_H' := Ra' :: Rb :: Q :: rest
        let idx0 : Fin L_H'.length := ⟨0, by simp [L_H']⟩
        let idx1 : Fin L_H'.length := ⟨1, by simp [L_H']⟩
        let idx2 : Fin L_H'.length := ⟨2, by simp [L_H']⟩
        have hrun : ∀ (w₀ w₁ : W) (i₀ i₁ : Fin L_H'.length),
            w₀ ≠ w₁ → w₀ ≠ c → w₁ ≠ c → w₀ ≠ u → w₁ ≠ u → w₀ ≠ p → w₁ ≠ p →
            w₀ ≠ o → w₁ ≠ o → x ≠ w₀ → x ≠ w₁ → i₀ ≠ i₁ → i₀ ≠ idx2 → i₁ ≠ idx2 →
            ((L_H'[i₀]).fst = w₀ ∨ (L_H'[i₀]).snd = w₀) → ((L_H'[i₁]).fst = w₁ ∨ (L_H'[i₁]).snd = w₁) →
            (∀ z : W, z = b₁ ∨ z = b₂ → z = w₀ ∨ z = w₁) →
            x ∉ (L_H'[i₀]).walk.support →
            ∃ L : List (PathPiece G), IsCleanDecomp G L ∧ 2 * (B₀ ∩ evenSupport G L).card ≤ B₀.card := by
          intro w₀ w₁ i₀ i₁ hw01 hw0c hw1c hw0u hw1u hw0p hw1p hw0o hw1o hxw0 hxw1 hi01 hi02 hi12 he0 he1 hw_mem hx_not
          obtain ⟨L, hdec, hecu, hec_nb, hec_out⟩ :=
            C4FullPTreeCard7.insert_vertex_one_cont u L_H' hdec' w₀ i₀ [(w₁, i₁), (c, idx2)] x
              (by simp [hw01, hw0c, hw1c]) (by simp [hi01, hi02, hi12])
              (hadj_u w₀ hw0u hw0p) hxu_adj
              (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
                  rcases hq with rfl | rfl; exact hadj_u w₁ hw1u hw1p; exact hadj_u c huc.symm hcp)
              he0
              (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
                  rcases hq with rfl | rfl; exact he1; left; exact hQ_f)
              (by simp [hxw0, hxw1, hxc]) hx_not
          rw [hdu] at hecu; simp only [List.length_cons, List.length_nil] at hecu
          have hcl : IsCleanDecomp G L := hclean_G L hdec (Or.inr hecu)
            (by rw [hec_nb o ((mem_neighborFinset G u o).mpr (hadj_u o hou hop))]
                by_cases hoc : o = c
                · subst o; rw [hec'_c, hec_H_o]; simp
                · rw [hec'_o o hoc, hec_H_o]; simp [hw0o.symm, hw1o.symm, hoc])
            (by rw [hec_out p hup.symm (fun hm => by rw [hnb_u] at hm; exact (Finset.mem_erase.mp hm).1 rfl),
              hec'_o p hcp.symm, hec_H_other p hup.symm hop.symm])
            (fun w hwu hwo hwp => by
              rw [hec_nb w ((mem_neighborFinset G u w).mpr (hadj_u w hwu hwp))]
              by_cases hwc : w = c
              · subst w; right; rw [hec'_c, hec_H_other c hwu hwo]; simp
              · rw [hec'_o w hwc, hec_H_other w hwu hwo]
                by_cases hm : w = w₀ ∨ w = w₁
                · left; rcases hm with rfl | rfl <;> simp
                · right; push Not at hm; simp [hm.1, hm.2, hwc])
          have hsub : B₀ ∩ evenSupport G L ⊆ {u} := by
            intro w hw; rcases Finset.mem_inter.mp hw with ⟨hwB, hwS⟩
            rw [hB_eq] at hwB; simp only [Finset.mem_insert, Finset.mem_singleton] at hwB
            rcases hwB with hwu | hwb1 | hwb2
            · exact Finset.mem_singleton.mpr hwu
            · exfalso; subst w; have h2 := (mem_evenSupport.mp hwS).2
              rw [hec_nb b₁ ((mem_neighborFinset G u b₁).mpr (hadj_u b₁ hb1_u hb1_p)), hec'_o b₁ hb1_c,
                hec_H_other b₁ hb1_u hb1_o] at h2
              rcases hw_mem b₁ (Or.inl rfl) with hm | hm <;> simp [hm] at h2
            · exfalso; subst w; have h2 := (mem_evenSupport.mp hwS).2
              rw [hec_nb b₂ ((mem_neighborFinset G u b₂).mpr (hadj_u b₂ hb2_u hb2_p)), hec'_o b₂ hb2_c,
                hec_H_other b₂ hb2_u hb2_o] at h2
              rcases hw_mem b₂ (Or.inr rfl) with hm | hm <;> simp [hm] at h2
          have hle1 : (B₀ ∩ evenSupport G L).card ≤ 1 := (Finset.card_le_card hsub).trans (by simp)
          exact ⟨L, hcl, by omega⟩
        rcases hRaRb_supp x hxc hxp with hx_Ra | hx_Rb
        · exact hrun P_in.fst P_in.snd idx0 idx1 P_in.ne_ends hc_fst.symm hc_snd.symm
            ha_u.1 ha_u.2 ha_p.1 ha_p.2 ha_o.1 ha_o.2 hx1 hx2
            (by intro h; have := congrArg Fin.val h; simp [idx0, idx1] at this)
            (by intro h; have := congrArg Fin.val h; simp [idx0, idx2] at this)
            (by intro h; have := congrArg Fin.val h; simp [idx1, idx2] at this)
            (Or.inl hRa_f) (Or.inr hRb_s)
            (fun z hz => by rcases hPin_ends with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hz with rfl | rfl <;> simp [h1, h2]) hx_Ra
        · exact hrun P_in.snd P_in.fst idx1 idx0 P_in.ne_ends.symm hc_snd.symm hc_fst.symm
            ha_u.2 ha_u.1 ha_p.2 ha_p.1 ha_o.2 ha_o.1 hx2 hx1
            (by intro h; have := congrArg Fin.val h; simp [idx0, idx1] at this)
            (by intro h; have := congrArg Fin.val h; simp [idx1, idx2] at this)
            (by intro h; have := congrArg Fin.val h; simp [idx0, idx2] at this)
            (Or.inr hRb_s) (Or.inl hRa_f)
            (fun z hz => by rcases hPin_ends with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hz with rfl | rfl <;> simp [h1, h2]) hx_Rb

/-- Subcase `P2` (`z = c`) of `pendant_card8_odd_B0_card5`. -/
private lemma pendant_card8_odd_B0_card5_P2 {W : Type*} [Fintype W] [DecidableEq W]
    {G : SimpleGraph W} [DecidableRel G.Adj]
    {p c u o : W} (hdeg_p : G.degree p = 1) (hup : u ≠ p) (huc : u ≠ c) (hcp : c ≠ p)
    (hop : o ≠ p) (hc_ev : Even (G.degree c)) (hc_o : c ≠ o)
    (hc_deg : Odd (G.degree c) ∨ 4 ≤ G.degree c)
    [DecidableRel (deleteVertexEdges G u).Adj]
    (hH_adj_p : (deleteVertexEdges G u).Adj p c)
    (hH_uniq_p : ∀ z : W, (deleteVertexEdges G u).Adj p z → z = c)
    (hH_deg_nb : ∀ w : W, w ≠ u → w ≠ p → (deleteVertexEdges G u).degree w + 1 = G.degree w)
    (L_H : List (PathPiece (deleteVertexEdges G u)))
    (hcl_H : IsCleanDecomp (deleteVertexEdges G u) L_H)
    (hec_H_o : endCount L_H o = 0)
    (hec_H_other : ∀ w : W, w ≠ u → w ≠ o → endCount L_H w = 1)
    (hlen_LH : L_H.length = 3)
    {B₀ : Finset W} (hB₀_ev : ∀ w ∈ B₀, Even (G.degree w)) (hc_notB₀ : c ∉ B₀)
    (hkill_all3_hit : ∀ (M : List (PathPiece (deleteVertexEdges G u))),
      IsPathListDecomp (deleteVertexEdges G u) M → M.length = 3 →
      endCount M o = 0 → (∀ w : W, w ≠ u → w ≠ o → endCount M w = 1) →
      (∀ i : Fin M.length, (M[i]).fst ∈ B₀.erase u ∨ (M[i]).snd ∈ B₀.erase u) →
      ∃ L : List (PathPiece G), IsCleanDecomp G L ∧ 2 * (B₀ ∩ evenSupport G L).card ≤ B₀.card)
    (i_pz i_a i_b : Fin L_H.length) (ha_pz : i_a ≠ i_pz) (hb_pz : i_b ≠ i_pz) (hab : i_a ≠ i_b)
    (hPz_ends : ((L_H[i_pz]).fst = p ∧ (L_H[i_pz]).snd = c) ∨ ((L_H[i_pz]).fst = c ∧ (L_H[i_pz]).snd = p))
    (hab_inB : ∀ i : Fin L_H.length, i ≠ i_pz → (L_H[i]).fst ∈ B₀.erase u ∧ (L_H[i]).snd ∈ B₀.erase u) :
    ∃ L : List (PathPiece G), IsCleanDecomp G L ∧ 2 * (B₀ ∩ evenSupport G L).card ≤ B₀.card := by
  classical
  let H := deleteVertexEdges G u
  have hH_dc_ge3 : 3 ≤ H.degree c := by
    have hd : H.degree c + 1 = G.degree c := hH_deg_nb c huc.symm hcp
    rcases hc_deg with hodd_c | hge4
    · exact absurd hc_ev (Nat.not_even_iff_odd.mpr hodd_c)
    · omega
  have hc_in_ab : c ∈ (L_H[i_a]).walk.support ∨ c ∈ (L_H[i_b]).walk.support := by
    have hpos : 0 < ((H.neighborFinset c).erase p).card := by
      rw [Finset.card_erase_of_mem ((mem_neighborFinset H c p).mpr hH_adj_p.symm),
        H.card_neighborFinset_eq_degree]; omega
    obtain ⟨y, hy⟩ := Finset.card_pos.mp hpos
    have hyp : y ≠ p := (Finset.mem_erase.mp hy).1
    have hcy : H.Adj c y := (mem_neighborFinset H c y).mp (Finset.mem_of_mem_erase hy)
    have hmemE : s(c, y) ∈ edgeUnion L_H := by rw [hcl_H.1.2]; exact hcy
    rcases Set.mem_iUnion₂.mp hmemE with ⟨R, hR_mem, hRe⟩
    obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hR_mem
    have hc_supp : c ∈ (L_H[idx]).walk.support :=
      Walk.fst_mem_support_of_mem_edges _ ((Walk.mem_edges_toSubgraph _).mp hRe)
    have hne_pz : (⟨idx, hidx⟩ : Fin L_H.length) ≠ i_pz := by
      intro heq
      have hlen1 : ∀ (w : H.Walk p c), w.IsPath → w.edges = [s(p, c)] := fun w hw => by
        cases w with
        | nil => exact absurd rfl hcp.symm
        | @cons _ v _ hpv rest =>
          have hvc : v = c := hH_uniq_p v hpv
          subst v
          cases rest with
          | nil => rfl
          | @cons _ v' _ hcv' rest' =>
            exfalso; have hnd := hw.support_nodup
            simp only [Walk.support_cons, List.nodup_cons] at hnd
            exact hnd.2.1 (Walk.end_mem_support rest')
      have hE_eq : (L_H[i_pz]).walk.toSubgraph.edgeSet = {s(p, c)} := by
        rcases hPz_ends with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rcases hpc_p : L_H[i_pz] with ⟨pf, ps, pw, pp, _⟩
          rw [hpc_p] at h1 h2; dsimp only at h1 h2; subst pf; subst ps
          ext e; rw [Walk.mem_edges_toSubgraph, hlen1 pw pp]; simp
        · rcases hpc_p : L_H[i_pz] with ⟨pf, ps, pw, pp, _⟩
          rw [hpc_p] at h1 h2; dsimp only at h1 h2; subst pf; subst ps
          have hrev_E := hlen1 pw.reverse pp.reverse
          rw [Walk.edges_reverse] at hrev_E
          have hpw_E : pw.edges = [s(p, c)] := by
            have := congrArg List.reverse hrev_E; simpa using this
          ext e; rw [Walk.mem_edges_toSubgraph, hpw_E]; simp
      have hRe' : s(c, y) ∈ (L_H[i_pz]).walk.toSubgraph.edgeSet := by
        have hv : idx = i_pz.val := congrArg Fin.val heq
        subst idx; exact hRe
      rw [hE_eq, Set.mem_singleton_iff] at hRe'
      rcases Sym2.eq_iff.mp hRe' with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact hcp h1
      · exact hyp h2
    have hmem_ab : (⟨idx, hidx⟩ : Fin L_H.length) = i_a ∨ (⟨idx, hidx⟩ : Fin L_H.length) = i_b := by
      have hcard3 : ({i_pz, i_a, i_b} : Finset (Fin L_H.length)) = Finset.univ :=
        Finset.eq_univ_of_card _ (by
          rw [Finset.card_insert_of_notMem (by simp [ha_pz.symm, hb_pz.symm]),
            Finset.card_pair hab, Fintype.card_fin, hlen_LH])
      have hm : (⟨idx, hidx⟩ : Fin L_H.length) ∈ ({i_pz, i_a, i_b} : Finset (Fin L_H.length)) :=
        hcard3 ▸ Finset.mem_univ _
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      exact hm.resolve_left hne_pz
    rcases hmem_ab with h1 | h2
    · exact Or.inl (by have hv : idx = i_a.val := congrArg Fin.val h1; subst idx; exact hc_supp)
    · exact Or.inr (by have hv : idx = i_b.val := congrArg Fin.val h2; subst idx; exact hc_supp)
  have hreg_kill : ∀ (i_in : Fin L_H.length), i_in ≠ i_pz → c ∈ (L_H[i_in]).walk.support →
      ∃ L : List (PathPiece G), IsCleanDecomp G L ∧ 2 * (B₀ ∩ evenSupport G L).card ≤ B₀.card := by
    intro i_in hin_pz hc_in
    let P_in := L_H[i_in]
    have hPin_B := hab_inB i_in hin_pz
    have hc_fst : c ≠ P_in.fst := fun h => hc_notB₀ (Finset.erase_subset u B₀ (h ▸ hPin_B.1))
    have hc_snd : c ≠ P_in.snd := fun h => hc_notB₀ (Finset.erase_subset u B₀ (h ▸ hPin_B.2))
    have hp_fst : p ≠ P_in.fst := fun h => by rcases hB₀_ev p (Finset.erase_subset u B₀ (h ▸ hPin_B.1)) with ⟨k, hk⟩; omega
    have hp_snd : p ≠ P_in.snd := fun h => by rcases hB₀_ev p (Finset.erase_subset u B₀ (h ▸ hPin_B.2)) with ⟨k, hk⟩; omega
    obtain ⟨Ra', Rb, rest, hRa_f, hRa_s, hRb_f, hRb_s, _, _, _, hrest_p, _, hcases_reg⟩ :=
      reglue_pendant_at_internal hH_adj_p hH_uniq_p L_H hcl_H.1 (hec_H_other p hup.symm hop.symm)
        P_in (List.getElem_mem i_in.isLt) hc_in hc_fst hc_snd hp_fst hp_snd
    rcases hcases_reg with ⟨hdec', hec'⟩ | ⟨Q, hQ_f, _, _, _, hec'_c, _⟩
    · let M := Ra' :: Rb :: rest
      have hlenM : M.length = 3 := by
        have hsum := C5BlockReduction.sum_endCount_eq_two_mul_length M
        have hsumH := C5BlockReduction.sum_endCount_eq_two_mul_length L_H
        have heq : ∑ v : W, endCount M v = ∑ v : W, endCount L_H v :=
          Finset.sum_congr rfl (fun v _ => hec' v)
        omega
      apply hkill_all3_hit M hdec' hlenM (by rw [hec' o]; exact hec_H_o)
        (fun w hwu hwo => by rw [hec' w]; exact hec_H_other w hwu hwo)
      intro i; rcases i with ⟨iv, hiv⟩
      match iv with
      | 0 => left; exact hRa_f ▸ hPin_B.1
      | 1 => right; exact hRb_s ▸ hPin_B.2
      | k + 2 =>
        have hk : k < rest.length := by simp [M] at hiv; omega
        have hR_props := hrest_p rest[k] (List.getElem_mem hk)
        obtain ⟨j, hj, heqj⟩ := List.mem_iff_getElem.mp hR_props.1
        have hj_pz : (⟨j, hj⟩ : Fin L_H.length) ≠ i_pz := fun h => by
          have hv : j = i_pz.val := congrArg Fin.val h
          subst j
          rcases hPz_ends with ⟨h1, _⟩ | ⟨_, h2⟩
          · exact hR_props.2.1 (by rw [← heqj]; exact h1)
          · exact hR_props.2.2.1 (by rw [← heqj]; exact h2)
        left; exact heqj ▸ (hab_inB ⟨j, hj⟩ hj_pz).1
    · exfalso
      have hrest_c0 : endCount rest c = 0 := by
        rw [endCount, List.countP_eq_zero]; intro R hR
        have hR_props := hrest_p R hR
        obtain ⟨j, hj, heqj⟩ := List.mem_iff_getElem.mp hR_props.1
        have hj_pz : (⟨j, hj⟩ : Fin L_H.length) ≠ i_pz := fun h => by
          have hv : j = i_pz.val := congrArg Fin.val h
          subst j
          rcases hPz_ends with ⟨h1, _⟩ | ⟨_, h2⟩
          · exact hR_props.2.1 (by rw [← heqj]; exact h1)
          · exact hR_props.2.2.1 (by rw [← heqj]; exact h2)
        have hRB := hab_inB ⟨j, hj⟩ hj_pz
        simp only [decide_eq_true_eq, not_or]
        exact ⟨fun h => hc_notB₀ (Finset.erase_subset u B₀ (h ▸ heqj ▸ hRB.1)),
               fun h => hc_notB₀ (Finset.erase_subset u B₀ (h ▸ heqj ▸ hRB.2))⟩
      have hec2 : endCount (Ra' :: Rb :: Q :: rest) c = 2 := by
        simp only [endCount, List.countP_cons, hRa_f, hRa_s, hRb_f, hRb_s, hQ_f]
        have hr0 : List.countP (fun P : PathPiece (deleteVertexEdges G u) => decide (c = P.fst ∨ c = P.snd)) rest = 0 := hrest_c0
        rw [hr0]; simp [hc_fst, hcp]
      have h1 : endCount L_H c = 1 := hec_H_other c huc.symm hc_o
      omega
  rcases hc_in_ab with hca | hcb
  · exact hreg_kill i_a ha_pz hca
  · exact hreg_kill i_b hb_pz hcb

/-- Helper 1 for `card5_P1`: `insert_vertex_two_cont` (`k = 0`) kills `{u, w₀, w₁} ⊆ B₀`. -/
private lemma pendant_card8_odd_B0_card5_P1_2cont {W : Type*} [Fintype W] [DecidableEq W]
    {G : SimpleGraph W} [DecidableRel G.Adj]
    {p c u : W} (hdeg_p : G.degree p = 1) (hup : u ≠ p) (huc : u ≠ c) (hcp : c ≠ p)
    (hdu : G.degree u = 6)
    (hnb_u : G.neighborFinset u = (Finset.univ.erase u).erase p)
    (hadj_u : ∀ w : W, w ≠ u → w ≠ p → G.Adj u w)
    (L_H : List (PathPiece (deleteVertexEdges G u)))
    (hdec_H : IsPathListDecomp (deleteVertexEdges G u) L_H)
    (hec_H_c : endCount L_H c = 0)
    (hec_H_other : ∀ w : W, w ≠ u → w ≠ c → endCount L_H w = 1)
    (hclean_G : ∀ (L : List (PathPiece G)), IsPathListDecomp G L →
      (endCount L u = 0 ∨ endCount L u = 2) →
      endCount L c = 1 → endCount L p = 1 →
      (∀ w : W, w ≠ u → w ≠ c → w ≠ p → endCount L w = 0 ∨ endCount L w = 2) →
      IsCleanDecomp G L)
    {B₀ : Finset W} (hB₀_ev : ∀ w ∈ B₀, Even (G.degree w))
    (hc_notB₀ : c ∉ B₀) (hu_inB₀ : u ∈ B₀) (hB5 : B₀.card = 5)
    {i_a i_b : Fin L_H.length} (hab : i_a ≠ i_b)
    (w₀ w₁ x₀ x₁ : W)
    (hw0B : w₀ ∈ B₀.erase u) (hw1B : w₁ ∈ B₀.erase u)
    (hw0e : (L_H[i_a]).fst = w₀ ∨ (L_H[i_a]).snd = w₀)
    (hw1e : (L_H[i_b]).fst = w₁ ∨ (L_H[i_b]).snd = w₁)
    (hx0u : x₀ ≠ u) (hx0p : x₀ ≠ p) (hx1u : x₁ ≠ u) (hx1p : x₁ ≠ p)
    (hx01 : x₀ ≠ x₁) (hx0w0 : x₀ ≠ w₀) (hx0w1 : x₀ ≠ w₁) (hx1w0 : x₁ ≠ w₀) (hx1w1 : x₁ ≠ w₁)
    (hx0_not : x₀ ∉ (L_H[i_a]).walk.support) (hx1_not : x₁ ∉ (L_H[i_b]).walk.support) :
    ∃ L : List (PathPiece G), IsCleanDecomp G L ∧ 2 * (B₀ ∩ evenSupport G L).card ≤ B₀.card := by
  have hw01 : w₀ ≠ w₁ := by
    intro heq; subst w₁
    have hw0u := (Finset.mem_erase.mp hw0B).1
    have hw0c : w₀ ≠ c := fun h => hc_notB₀ (Finset.erase_subset u B₀ (h ▸ hw0B))
    have h1 := hec_H_other w₀ hw0u hw0c
    have hge2 := two_le_endCount_of_ne_idx L_H w₀ i_a i_b hab hw0e hw1e
    omega
  have hw0u := (Finset.mem_erase.mp hw0B).1
  have hw1u := (Finset.mem_erase.mp hw1B).1
  have hw0c : w₀ ≠ c := fun h => hc_notB₀ (Finset.erase_subset u B₀ (h ▸ hw0B))
  have hw1c : w₁ ≠ c := fun h => hc_notB₀ (Finset.erase_subset u B₀ (h ▸ hw1B))
  have hw0p : w₀ ≠ p := fun h => by rcases hB₀_ev p (Finset.erase_subset u B₀ (h ▸ hw0B)) with ⟨k, hk⟩; omega
  have hw1p : w₁ ≠ p := fun h => by rcases hB₀_ev p (Finset.erase_subset u B₀ (h ▸ hw1B)) with ⟨k, hk⟩; omega
  obtain ⟨L, hdec, hecu, hec_nb, hec_out⟩ :=
    T2Card8AllEvenBase.insert_vertex_two_cont u L_H hdec_H w₀ w₁ i_a i_b [] x₀ x₁
      (by simp [hx01, hx0w0, hx0w1, hx1w0, hx1w1, hw01]) (by simp [hab])
      (hadj_u w₀ hw0u hw0p) (hadj_u w₁ hw1u hw1p) (hadj_u x₀ hx0u hx0p) (hadj_u x₁ hx1u hx1p)
      (by simp) hw0e hw1e (by simp) hx0_not hx1_not
  rw [hdu] at hecu; simp only [List.length_nil] at hecu
  have hcl : IsCleanDecomp G L := hclean_G L hdec (Or.inl hecu)
    (by rw [hec_nb c ((mem_neighborFinset G u c).mpr (hadj_u c huc.symm hcp)), hec_H_c]
        simp [hw0c.symm, hw1c.symm])
    (by rw [hec_out p hup.symm (fun hm => by rw [hnb_u] at hm; exact (Finset.mem_erase.mp hm).1 rfl),
      hec_H_other p hup.symm hcp.symm])
    (fun w hwu hwc hwp => by
      rw [hec_nb w ((mem_neighborFinset G u w).mpr (hadj_u w hwu hwp)), hec_H_other w hwu hwc]
      by_cases hm : w = w₀ ∨ w = w₁
      · left; rcases hm with rfl | rfl <;> simp
      · right; push Not at hm; simp [hm.1, hm.2])
  have hsub : B₀ ∩ evenSupport G L ⊆ B₀ \ ({u, w₀, w₁} : Finset W) := by
    intro w hw; rcases Finset.mem_inter.mp hw with ⟨hwB, hwS⟩
    refine Finset.mem_sdiff.mpr ⟨hwB, fun hm => ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    have h2 := (mem_evenSupport.mp hwS).2
    rcases hm with hwu | hw0 | hw1
    · subst w; omega
    · subst w; rw [hec_nb w₀ ((mem_neighborFinset G u w₀).mpr (hadj_u w₀ hw0u hw0p)), hec_H_other w₀ hw0u hw0c] at h2; simp at h2
    · subst w; rw [hec_nb w₁ ((mem_neighborFinset G u w₁).mpr (hadj_u w₁ hw1u hw1p)), hec_H_other w₁ hw1u hw1c] at h2; simp at h2
  have hsub3 : ({u, w₀, w₁} : Finset W) ⊆ B₀ := by
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact hu_inB₀
    · exact Finset.erase_subset u B₀ hw0B
    · exact Finset.erase_subset u B₀ hw1B
  have hcard3 : ({u, w₀, w₁} : Finset W).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hw0u.symm, hw1u.symm]), Finset.card_pair hw01]
  have hle2' : (B₀ \ ({u, w₀, w₁} : Finset W)).card = 2 := by
    have := Finset.card_sdiff_add_card_eq_card hsub3; omega
  have hle2'' := Finset.card_le_card hsub
  exact ⟨L, hcl, by omega⟩

/-- Helper 2 for `card5_P1`: Hamiltonian split + `insert_vertex_two_cont` (`k = 2`). -/
private lemma pendant_card8_odd_B0_card5_P1_hamsplit {W : Type*} [Fintype W] [DecidableEq W]
    {G : SimpleGraph W} [DecidableRel G.Adj]
    {p c u z : W} (hdeg_p : G.degree p = 1) (hup : u ≠ p) (huc : u ≠ c) (hcp : c ≠ p)
    (hdu : G.degree u = 6) (hzc : z ≠ c) (hz_u : z ≠ u) (hz_p : z ≠ p)
    (hnb_u : G.neighborFinset u = (Finset.univ.erase u).erase p)
    (hadj_u : ∀ w : W, w ≠ u → w ≠ p → G.Adj u w)
    (hH_adj_p : (deleteVertexEdges G u).Adj p c)
    (hH_uniq_p : ∀ w : W, (deleteVertexEdges G u).Adj p w → w = c)
    (L_H : List (PathPiece (deleteVertexEdges G u)))
    (hdec_H : IsPathListDecomp (deleteVertexEdges G u) L_H)
    (hec_H_c : endCount L_H c = 0)
    (hec_H_other : ∀ w : W, w ≠ u → w ≠ c → endCount L_H w = 1)
    (hclean_G : ∀ (L : List (PathPiece G)), IsPathListDecomp G L →
      (endCount L u = 0 ∨ endCount L u = 2) →
      endCount L c = 1 → endCount L p = 1 →
      (∀ w : W, w ≠ u → w ≠ c → w ≠ p → endCount L w = 0 ∨ endCount L w = 2) →
      IsCleanDecomp G L)
    {B₀ : Finset W} (hB₀_ev : ∀ w ∈ B₀, Even (G.degree w))
    (hz_notB₀ : z ∉ B₀) (hc_notB₀ : c ∉ B₀) (hB5 : B₀.card = 5)
    {i_pz : Fin L_H.length}
    (hab_inB : ∀ i : Fin L_H.length, i ≠ i_pz → (L_H[i]).fst ∈ B₀.erase u ∧ (L_H[i]).snd ∈ B₀.erase u)
    (i_in i_oth : Fin L_H.length) (hin_pz : i_in ≠ i_pz) (hoth_pz : i_oth ≠ i_pz) (hin_oth : i_in ≠ i_oth)
    (hc_in : c ∈ (L_H[i_in]).walk.support) (hz_not_oth : z ∉ (L_H[i_oth]).walk.support) :
    ∃ L : List (PathPiece G), IsCleanDecomp G L ∧ 2 * (B₀ ∩ evenSupport G L).card ≤ B₀.card := by
  let P_in := L_H[i_in]
  let P_oth := L_H[i_oth]
  have hPin_B := hab_inB i_in hin_pz
  have hPoth_B := hab_inB i_oth hoth_pz
  have hc_fst : c ≠ P_in.fst := fun h => hc_notB₀ (Finset.erase_subset u B₀ (h ▸ hPin_B.1))
  have hc_snd : c ≠ P_in.snd := fun h => hc_notB₀ (Finset.erase_subset u B₀ (h ▸ hPin_B.2))
  have hp_fst : p ≠ P_in.fst := fun h => by rcases hB₀_ev p (Finset.erase_subset u B₀ (h ▸ hPin_B.1)) with ⟨k, hk⟩; omega
  have hp_snd : p ≠ P_in.snd := fun h => by rcases hB₀_ev p (Finset.erase_subset u B₀ (h ▸ hPin_B.2)) with ⟨k, hk⟩; omega
  obtain ⟨Ra', Rb, rest, hRa_f, hRa_s, hRb_f, hRb_s, _, _, hRaRb_supp, _, hrest_r, hcases_reg⟩ :=
    reglue_pendant_at_internal hH_adj_p hH_uniq_p L_H hdec_H (hec_H_other p hup.symm hcp.symm)
      P_in (List.getElem_mem i_in.isLt) hc_in hc_fst hc_snd hp_fst hp_snd
  have hPoth_mem_rest : P_oth ∈ rest := by
    apply hrest_r P_oth (List.getElem_mem i_oth.isLt)
    · intro h; rcases hB₀_ev p (Finset.erase_subset u B₀ (h ▸ hPoth_B.1)) with ⟨k, hk⟩; omega
    · intro h; rcases hB₀_ev p (Finset.erase_subset u B₀ (h ▸ hPoth_B.2)) with ⟨k, hk⟩; omega
    · intro h
      have hne_end : P_oth.fst ≠ P_in.fst := by
        intro hf
        have h1 := hec_H_other P_oth.fst (Finset.mem_erase.mp hPoth_B.1).1
          (fun hc => hc_notB₀ (Finset.erase_subset u B₀ (hc ▸ hPoth_B.1)))
        have hge2 := two_le_endCount_of_ne_idx L_H P_oth.fst i_oth i_in hin_oth.symm (Or.inl rfl) (Or.inl hf.symm)
        omega
      exact hne_end (congrArg PathPiece.fst h)
  rcases hcases_reg with ⟨_, hec'⟩ | ⟨Q, hQ_f, _, _, hdec', hec'_c, hec'_o⟩
  · exfalso
    have hge1 : 1 ≤ endCount (Ra' :: Rb :: rest) c := by
      simp only [endCount, List.countP_cons, hRb_f, true_or, decide_true, ↓reduceIte]; omega
    rw [hec' c, hec_H_c] at hge1; omega
  · let L_H' := Ra' :: Rb :: Q :: rest
    obtain ⟨kr, hkr, heq_kr⟩ := List.mem_iff_getElem.mp hPoth_mem_rest
    let idx0 : Fin L_H'.length := ⟨0, by simp [L_H']⟩
    let idx1 : Fin L_H'.length := ⟨1, by simp [L_H']⟩
    let idx2 : Fin L_H'.length := ⟨2, by simp [L_H']⟩
    let idxO : Fin L_H'.length := ⟨kr + 3, by simp [L_H']; omega⟩
    have hidxO_eq : L_H'[idxO] = P_oth := by simp [L_H', idxO, heq_kr]
    have hne_cross : ∀ (a b : W), (P_in.fst = a ∨ P_in.snd = a) → (P_oth.fst = b ∨ P_oth.snd = b) → a ≠ b := by
      intro a b ha hb hab; subst b
      have haB : a ∈ B₀.erase u := by rcases ha with rfl | rfl; exact hPin_B.1; exact hPin_B.2
      have h1 := hec_H_other a (Finset.mem_erase.mp haB).1 (fun hc => hc_notB₀ (Finset.erase_subset u B₀ (hc ▸ haB)))
      have hge2 := two_le_endCount_of_ne_idx L_H a i_in i_oth hin_oth ha hb
      omega
    have hb4_c : P_oth.snd ≠ c := fun h => hc_notB₀ (Finset.erase_subset u B₀ (h ▸ hPoth_B.2))
    have hb4_p : P_oth.snd ≠ p := fun h => by rcases hB₀_ev p (Finset.erase_subset u B₀ (h ▸ hPoth_B.2)) with ⟨k, hk⟩; omega
    have hne_z : ∀ w ∈ B₀.erase u, w ≠ z ∧ w ≠ u ∧ w ≠ c ∧ w ≠ p := fun w hw =>
      ⟨fun h => hz_notB₀ (Finset.erase_subset u B₀ (h ▸ hw)),
       (Finset.mem_erase.mp hw).1,
       fun h => hc_notB₀ (Finset.erase_subset u B₀ (h ▸ hw)),
       fun h => by rcases hB₀_ev p (Finset.erase_subset u B₀ (h ▸ hw)) with ⟨k, hk⟩; omega⟩
    have hrun2 : ∀ (w₀ w₂ : W) (i₀ i₂ : Fin L_H'.length),
        w₀ ∈ B₀.erase u → w₂ ∈ B₀.erase u → w₀ ≠ w₂ →
        i₀ ≠ idxO → i₀ ≠ i₂ → i₀ ≠ idx2 → idxO ≠ i₂ → idxO ≠ idx2 → i₂ ≠ idx2 →
        ((L_H'[i₀]).fst = w₀ ∨ (L_H'[i₀]).snd = w₀) → ((L_H'[i₂]).fst = w₂ ∨ (L_H'[i₂]).snd = w₂) →
        w₀ ≠ P_oth.fst → w₀ ≠ P_oth.snd → w₂ ≠ P_oth.fst → w₂ ≠ P_oth.snd →
        P_oth.snd ∉ (L_H'[i₀]).walk.support →
        ∃ L : List (PathPiece G), IsCleanDecomp G L ∧ 2 * (B₀ ∩ evenSupport G L).card ≤ B₀.card := by
      intro w₀ w₂ i₀ i₂ hw0B hw2B hw02 hi0O hi02 hi0q hiO2 hiOq hi2q he0 he2 hw0f hw0s hw2f hw2s hb4_not
      obtain ⟨hw0z, hw0u, hw0c, hw0p⟩ := hne_z w₀ hw0B
      obtain ⟨hw2z, hw2u, hw2c, hw2p⟩ := hne_z w₂ hw2B
      obtain ⟨hOfz, hOfu, hOfc, hOfp⟩ := hne_z P_oth.fst hPoth_B.1
      obtain ⟨hOsz, hOsu, _, _⟩ := hne_z P_oth.snd hPoth_B.2
      obtain ⟨L, hdec, hecu, hec_nb, hec_out⟩ :=
        T2Card8AllEvenBase.insert_vertex_two_cont u L_H' hdec' w₀ P_oth.fst i₀ idxO [(w₂, i₂), (c, idx2)] P_oth.snd z
          (by simp [hOsz, hw0s.symm, P_oth.ne_ends.symm, hw2s.symm, hb4_c,
                hw0z.symm, hOfz.symm, hw2z.symm, hzc,
                hw0f, hw02, hw0c, hw2f.symm, hOfc, hw2c])
          (by simp [hi0O, hi02, hi0q, hiO2, hiOq, hi2q])
          (hadj_u w₀ hw0u hw0p) (hadj_u P_oth.fst hOfu hOfp)
          (hadj_u P_oth.snd hOsu hb4_p) (hadj_u z hz_u hz_p)
          (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
              rcases hq with rfl | rfl; exact hadj_u w₂ hw2u hw2p; exact hadj_u c huc.symm hcp)
          he0 (Or.inl (by rw [hidxO_eq]))
          (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
              rcases hq with rfl | rfl; exact he2; left; exact hQ_f)
          hb4_not (by rw [hidxO_eq]; exact hz_not_oth)
      rw [hdu] at hecu; simp only [List.length_cons, List.length_nil] at hecu
      have hcl : IsCleanDecomp G L := hclean_G L hdec (Or.inr hecu)
        (by rw [hec_nb c ((mem_neighborFinset G u c).mpr (hadj_u c huc.symm hcp)), hec'_c, hec_H_c]; simp)
        (by rw [hec_out p hup.symm (fun hm => by rw [hnb_u] at hm; exact (Finset.mem_erase.mp hm).1 rfl),
          hec'_o p hcp.symm, hec_H_other p hup.symm hcp.symm])
        (fun w hwu hwc hwp => by
          rw [hec_nb w ((mem_neighborFinset G u w).mpr (hadj_u w hwu hwp)), hec'_o w hwc, hec_H_other w hwu hwc]
          by_cases hm : w = w₀ ∨ w = P_oth.fst ∨ w = w₂
          · left; rcases hm with rfl | rfl | rfl <;> simp
          · right; push Not at hm; simp [hm.1, hm.2.1, hm.2.2, hwc])
      have hsub : B₀ ∩ evenSupport G L ⊆ B₀ \ ({w₀, P_oth.fst, w₂} : Finset W) := by
        intro w hw; rcases Finset.mem_inter.mp hw with ⟨hwB, hwS⟩
        refine Finset.mem_sdiff.mpr ⟨hwB, fun hm => ?_⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        have h2 := (mem_evenSupport.mp hwS).2
        rcases hm with h0 | h1 | h2'
        · subst w; rw [hec_nb w₀ ((mem_neighborFinset G u w₀).mpr (hadj_u w₀ hw0u hw0p)),
            hec'_o w₀ hw0c, hec_H_other w₀ hw0u hw0c] at h2; simp at h2
        · subst w; rw [hec_nb P_oth.fst ((mem_neighborFinset G u P_oth.fst).mpr (hadj_u P_oth.fst hOfu hOfp)),
            hec'_o P_oth.fst hOfc, hec_H_other P_oth.fst hOfu hOfc] at h2; simp at h2
        · subst w; rw [hec_nb w₂ ((mem_neighborFinset G u w₂).mpr (hadj_u w₂ hw2u hw2p)),
            hec'_o w₂ hw2c, hec_H_other w₂ hw2u hw2c] at h2; simp at h2
      have hsub3 : ({w₀, P_oth.fst, w₂} : Finset W) ⊆ B₀ := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl
        · exact Finset.erase_subset u B₀ hw0B
        · exact Finset.erase_subset u B₀ hPoth_B.1
        · exact Finset.erase_subset u B₀ hw2B
      have hcard3 : ({w₀, P_oth.fst, w₂} : Finset W).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [hw0f, hw02]), Finset.card_pair hw2f.symm]
      have hle2' : (B₀ \ ({w₀, P_oth.fst, w₂} : Finset W)).card = 2 := by
        have := Finset.card_sdiff_add_card_eq_card hsub3; omega
      have hle2'' := Finset.card_le_card hsub
      exact ⟨L, hcl, by omega⟩
    rcases hRaRb_supp P_oth.snd hb4_c hb4_p with hb4_Ra | hb4_Rb
    · exact hrun2 P_in.fst P_in.snd idx0 idx1 hPin_B.1 hPin_B.2 P_in.ne_ends
        (by intro h; have := congrArg Fin.val h; simp [idx0, idxO] at this)
        (by intro h; have := congrArg Fin.val h; simp [idx0, idx1] at this)
        (by intro h; have := congrArg Fin.val h; simp [idx0, idx2] at this)
        (by intro h; have := congrArg Fin.val h; simp [idx1, idxO] at this)
        (by intro h; have := congrArg Fin.val h; simp [idx2, idxO] at this)
        (by intro h; have := congrArg Fin.val h; simp [idx1, idx2] at this)
        (Or.inl hRa_f) (Or.inr hRb_s)
        (hne_cross _ _ (Or.inl rfl) (Or.inl rfl)) (hne_cross _ _ (Or.inl rfl) (Or.inr rfl))
        (hne_cross _ _ (Or.inr rfl) (Or.inl rfl)) (hne_cross _ _ (Or.inr rfl) (Or.inr rfl)) hb4_Ra
    · exact hrun2 P_in.snd P_in.fst idx1 idx0 hPin_B.2 hPin_B.1 P_in.ne_ends.symm
        (by intro h; have := congrArg Fin.val h; simp [idx1, idxO] at this)
        (by intro h; have := congrArg Fin.val h; simp [idx0, idx1] at this)
        (by intro h; have := congrArg Fin.val h; simp [idx1, idx2] at this)
        (by intro h; have := congrArg Fin.val h; simp [idx0, idxO] at this)
        (by intro h; have := congrArg Fin.val h; simp [idx2, idxO] at this)
        (by intro h; have := congrArg Fin.val h; simp [idx0, idx2] at this)
        (Or.inr hRb_s) (Or.inl hRa_f)
        (hne_cross _ _ (Or.inr rfl) (Or.inl rfl)) (hne_cross _ _ (Or.inr rfl) (Or.inr rfl))
        (hne_cross _ _ (Or.inl rfl) (Or.inl rfl)) (hne_cross _ _ (Or.inl rfl) (Or.inr rfl)) hb4_Rb

/-- Subcase `P1` (`z ≠ c`, `o = c`) of `pendant_card8_odd_B0_card5`. -/
private lemma pendant_card8_odd_B0_card5_P1 {W : Type*} [Fintype W] [DecidableEq W]
    {G : SimpleGraph W} [DecidableRel G.Adj]
    (hcard : Fintype.card W = 8)
    {p c u z : W} (hdeg_p : G.degree p = 1) (hup : u ≠ p) (huc : u ≠ c) (hcp : c ≠ p)
    (hdu : G.degree u = 6) (hzc : z ≠ c) (hz_u : z ≠ u) (hz_p : z ≠ p)
    (hz_ev : Even (G.degree z))
    (hnb_u : G.neighborFinset u = (Finset.univ.erase u).erase p)
    (hadj_u : ∀ w : W, w ≠ u → w ≠ p → G.Adj u w)
    [DecidableRel (deleteVertexEdges G u).Adj]
    (hH_adj_p : (deleteVertexEdges G u).Adj p c)
    (hH_uniq_p : ∀ w : W, (deleteVertexEdges G u).Adj p w → w = c)
    (hH_deg_nb : ∀ w : W, w ≠ u → w ≠ p → (deleteVertexEdges G u).degree w + 1 = G.degree w)
    (hH_dc_le4 : (deleteVertexEdges G u).degree c ≤ 4)
    (L_H : List (PathPiece (deleteVertexEdges G u)))
    (hcl_H : IsCleanDecomp (deleteVertexEdges G u) L_H)
    (hec_H_c : endCount L_H c = 0)
    (hec_H_other : ∀ w : W, w ≠ u → w ≠ c → endCount L_H w = 1)
    (hclean_G : ∀ (L : List (PathPiece G)), IsPathListDecomp G L →
      (endCount L u = 0 ∨ endCount L u = 2) →
      endCount L c = 1 → endCount L p = 1 →
      (∀ w : W, w ≠ u → w ≠ c → w ≠ p → endCount L w = 0 ∨ endCount L w = 2) →
      IsCleanDecomp G L)
    {B₀ : Finset W} (hB₀_ev : ∀ w ∈ B₀, Even (G.degree w))
    (hz_notB₀ : z ∉ B₀) (hc_notB₀ : c ∉ B₀) (hu_inB₀ : u ∈ B₀) (hB5 : B₀.card = 5)
    (hdeg6_G'_fallback : ∀ (v : W), v ≠ p → v ∉ B₀ →
      ((v ≠ c ∧ G.degree v = 6) ∨ (v = c ∧ G.degree v = 7)) →
      ∃ L : List (PathPiece G), IsCleanDecomp G L ∧ 2 * (B₀ ∩ evenSupport G L).card ≤ B₀.card)
    (i_pz i_a i_b : Fin L_H.length) (ha_pz : i_a ≠ i_pz) (hb_pz : i_b ≠ i_pz) (hab : i_a ≠ i_b)
    (hPz_ends : ((L_H[i_pz]).fst = p ∧ (L_H[i_pz]).snd = z) ∨ ((L_H[i_pz]).fst = z ∧ (L_H[i_pz]).snd = p))
    (hab_inB : ∀ i : Fin L_H.length, i ≠ i_pz → (L_H[i]).fst ∈ B₀.erase u ∧ (L_H[i]).snd ∈ B₀.erase u) :
    ∃ L : List (PathPiece G), IsCleanDecomp G L ∧ 2 * (B₀ ∩ evenSupport G L).card ≤ B₀.card := by
  by_cases hdz6 : G.degree z = 6
  · exact hdeg6_G'_fallback z hz_p hz_notB₀ (Or.inl ⟨hzc, hdz6⟩)
  · have hH_dz_le3 : (deleteVertexEdges G u).degree z ≤ 3 := by
      have hlt : G.degree z < 8 := hcard ▸ G.degree_lt_card_verts z
      have hd : (deleteVertexEdges G u).degree z + 1 = G.degree z := hH_deg_nb z hz_u hz_p
      rcases hz_ev with ⟨k, hk⟩; omega
    have hc_in_pz : c ∈ (L_H.get i_pz).walk.support := by
      rcases hPz_ends with ⟨h1, _⟩ | ⟨_, h2⟩
      · change (L_H.get i_pz).fst = p at h1
        rcases hpp : L_H.get i_pz with ⟨pf, ps, pw, _, pne⟩
        rw [hpp] at h1; dsimp only at h1; subst pf
        cases pw with
        | nil => exact absurd rfl pne
        | @cons _ v _ hpv rest =>
          have hvc := hH_uniq_p v hpv; subst v
          exact List.mem_cons_of_mem _ (Walk.start_mem_support rest)
      · change (L_H.get i_pz).snd = p at h2
        rcases hpp : L_H.get i_pz with ⟨pf, ps, pw, _, pne⟩
        rw [hpp] at h2; dsimp only at h2; subst ps
        cases hrev : pw.reverse with
        | nil => exact absurd (Walk.eq_of_length_eq_zero (by have := congrArg Walk.length hrev; simp only [Walk.length_nil, Walk.length_reverse] at this; exact this)) pne
        | @cons _ v _ hpv rest =>
          have hvc := hH_uniq_p v hpv; subst v
          have hm : c ∈ pw.reverse.support := hrev ▸ List.mem_cons_of_mem _ (Walk.start_mem_support rest)
          rw [Walk.support_reverse, List.mem_reverse] at hm; exact hm
    have hz_in_pz : z ∈ (L_H.get i_pz).walk.support := by
      rcases hPz_ends with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact h2 ▸ Walk.end_mem_support _
      · exact h1 ▸ Walk.start_mem_support _
    have hc_miss : c ∉ (L_H.get i_a).walk.support ∨ c ∉ (L_H.get i_b).walk.support := by
      rcases exists_miss_of_card_le_two hcl_H.1.1 (Or.inr ⟨hH_dc_le4, hec_H_c⟩) ha_pz.symm hb_pz.symm hab with h | h | h
      · exact absurd hc_in_pz h
      · exact Or.inl h
      · exact Or.inr h
    have hz_miss : z ∉ (L_H.get i_a).walk.support ∨ z ∉ (L_H.get i_b).walk.support := by
      rcases exists_miss_of_card_le_two hcl_H.1.1 (Or.inl ⟨hH_dz_le3, hec_H_other z hz_u hzc⟩) ha_pz.symm hb_pz.symm hab with h | h | h
      · exact absurd hz_in_pz h
      · exact Or.inl h
      · exact Or.inr h
    have hkill_2cont_k0 := pendant_card8_odd_B0_card5_P1_2cont hdeg_p hup huc hcp hdu hnb_u hadj_u
      L_H hcl_H.1 hec_H_c hec_H_other hclean_G hB₀_ev hc_notB₀ hu_inB₀ hB5 hab
    have hkill_ham_split := pendant_card8_odd_B0_card5_P1_hamsplit hdeg_p hup huc hcp hdu hzc hz_u hz_p
      hnb_u hadj_u hH_adj_p hH_uniq_p L_H hcl_H.1 hec_H_c hec_H_other hclean_G hB₀_ev hz_notB₀ hc_notB₀ hB5 hab_inB
    let Pa := L_H.get i_a
    let Pb := L_H.get i_b
    have haB : Pa.fst ∈ B₀.erase u ∧ Pa.snd ∈ B₀.erase u := hab_inB i_a ha_pz
    have hbB : Pb.fst ∈ B₀.erase u ∧ Pb.snd ∈ B₀.erase u := hab_inB i_b hb_pz
    have hne_cz : ∀ w ∈ B₀.erase u, w ≠ c ∧ w ≠ z := fun w hw =>
      ⟨fun h => hc_notB₀ (Finset.erase_subset u B₀ (h ▸ hw)),
       fun h => hz_notB₀ (Finset.erase_subset u B₀ (h ▸ hw))⟩
    rcases hc_miss with hc_na | hc_nb
    · rcases hz_miss with hz_na | hz_nb
      · by_cases hcb : c ∈ Pb.walk.support
        · exact hkill_ham_split i_b i_a hb_pz ha_pz hab.symm hcb hz_na
        · exact hkill_2cont_k0 Pa.fst Pb.fst z c haB.1 hbB.1 (Or.inl rfl) (Or.inl rfl)
            hz_u hz_p huc.symm hcp hzc (hne_cz _ haB.1).2.symm (hne_cz _ hbB.1).2.symm
            (hne_cz _ haB.1).1.symm (hne_cz _ hbB.1).1.symm hz_na hcb
      · exact hkill_2cont_k0 Pa.fst Pb.fst c z haB.1 hbB.1 (Or.inl rfl) (Or.inl rfl)
          huc.symm hcp hz_u hz_p (Ne.symm hzc) (hne_cz _ haB.1).1.symm (hne_cz _ hbB.1).1.symm
          (hne_cz _ haB.1).2.symm (hne_cz _ hbB.1).2.symm hc_na hz_nb
    · rcases hz_miss with hz_na | hz_nb
      · exact hkill_2cont_k0 Pa.fst Pb.fst z c haB.1 hbB.1 (Or.inl rfl) (Or.inl rfl)
          hz_u hz_p huc.symm hcp hzc (hne_cz _ haB.1).2.symm (hne_cz _ hbB.1).2.symm
          (hne_cz _ haB.1).1.symm (hne_cz _ hbB.1).1.symm hz_na hc_nb
      · by_cases hca : c ∈ Pa.walk.support
        · exact hkill_ham_split i_a i_b ha_pz hb_pz hab hca hz_nb
        · exact hkill_2cont_k0 Pa.fst Pb.fst c z haB.1 hbB.1 (Or.inl rfl) (Or.inl rfl)
            huc.symm hcp hz_u hz_p (Ne.symm hzc) (hne_cz _ haB.1).1.symm (hne_cz _ hbB.1).1.symm
            (hne_cz _ haB.1).2.symm (hne_cz _ hbB.1).2.symm hca hz_nb

/-- Helper for `card5`: all 3 paths hit `B₀ \ {u}` → `insert_vertex_one_cont` kills 3 of `B₀`. -/
private lemma pendant_card8_odd_B0_card5_all3 {W : Type*} [Fintype W] [DecidableEq W]
    {G : SimpleGraph W} [DecidableRel G.Adj]
    {p u o : W} (hdeg_p : G.degree p = 1) (hup : u ≠ p) (hdu : G.degree u = 6)
    (hop : o ≠ p) (hou : o ≠ u) (ho_odd : Odd (G.degree o))
    (hnb_u : G.neighborFinset u = (Finset.univ.erase u).erase p)
    (hadj_u : ∀ w : W, w ≠ u → w ≠ p → G.Adj u w)
    [DecidableRel (deleteVertexEdges G u).Adj]
    (hH_do_le4 : (deleteVertexEdges G u).degree o ≤ 4)
    (hclean_G : ∀ (L : List (PathPiece G)), IsPathListDecomp G L →
      (endCount L u = 0 ∨ endCount L u = 2) →
      endCount L o = 1 → endCount L p = 1 →
      (∀ w : W, w ≠ u → w ≠ o → w ≠ p → endCount L w = 0 ∨ endCount L w = 2) →
      IsCleanDecomp G L)
    {B₀ : Finset W} (hB₀_ev : ∀ w ∈ B₀, Even (G.degree w)) (hB5 : B₀.card = 5)
    (M : List (PathPiece (deleteVertexEdges G u)))
    (hdecM : IsPathListDecomp (deleteVertexEdges G u) M) (hlenM : M.length = 3)
    (hecMo : endCount M o = 0) (hecMoth : ∀ w : W, w ≠ u → w ≠ o → endCount M w = 1)
    (hallB : ∀ i : Fin M.length, (M[i]).fst ∈ B₀.erase u ∨ (M[i]).snd ∈ B₀.erase u) :
    ∃ L : List (PathPiece G), IsCleanDecomp G L ∧ 2 * (B₀ ∩ evenSupport G L).card ≤ B₀.card := by
  have hi0_ex : ∃ i₀ : Fin M.length, o ∉ (M[i₀]).walk.support := by
    let j0 : Fin M.length := ⟨0, by omega⟩
    let j1 : Fin M.length := ⟨1, by omega⟩
    let j2 : Fin M.length := ⟨2, by omega⟩
    have h01 : j0 ≠ j1 := fun h => by have := congrArg Fin.val h; simp [j0, j1] at this
    have h02 : j0 ≠ j2 := fun h => by have := congrArg Fin.val h; simp [j0, j2] at this
    have h12 : j1 ≠ j2 := fun h => by have := congrArg Fin.val h; simp [j1, j2] at this
    rcases exists_miss_of_card_le_two hdecM.1 (Or.inr ⟨hH_do_le4, hecMo⟩) h01 h02 h12 with h | h | h
    · exact ⟨j0, h⟩
    · exact ⟨j1, h⟩
    · exact ⟨j2, h⟩
  obtain ⟨i₀, hi0_not⟩ := hi0_ex
  have hrest_ex : ∃ i₁ i₂ : Fin M.length, i₀ ≠ i₁ ∧ i₀ ≠ i₂ ∧ i₁ ≠ i₂ := by
    have hc2 : ((Finset.univ : Finset (Fin M.length)).erase i₀).card = 2 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin, hlenM]
    obtain ⟨i₁, i₂, hne, heq⟩ := Finset.card_eq_two.mp hc2
    have hm1 : i₁ ∈ (Finset.univ : Finset (Fin M.length)).erase i₀ := by rw [heq]; exact Finset.mem_insert_self _ _
    have hm2 : i₂ ∈ (Finset.univ : Finset (Fin M.length)).erase i₀ := by rw [heq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    exact ⟨i₁, i₂, (Finset.mem_erase.mp hm1).1.symm, (Finset.mem_erase.mp hm2).1.symm, hne⟩
  obtain ⟨i₁, i₂, h01, h02, h12⟩ := hrest_ex
  have hpick : ∀ i : Fin M.length, ∃ w : W, w ∈ B₀.erase u ∧ ((M[i]).fst = w ∨ (M[i]).snd = w) := fun i => by
    rcases hallB i with h1 | h2
    · exact ⟨(M[i]).fst, h1, Or.inl rfl⟩
    · exact ⟨(M[i]).snd, h2, Or.inr rfl⟩
  obtain ⟨w₀, hw0B, hw0e⟩ := hpick i₀
  obtain ⟨w₁, hw1B, hw1e⟩ := hpick i₁
  obtain ⟨w₂, hw2B, hw2e⟩ := hpick i₂
  have hne_of_idx : ∀ (a b : W) (ia ib : Fin M.length), a ∈ B₀.erase u → ia ≠ ib →
      ((M[ia]).fst = a ∨ (M[ia]).snd = a) → ((M[ib]).fst = b ∨ (M[ib]).snd = b) → a ≠ b := by
    intro a b ia ib haB hiab hae hbe hab; subst b
    have hau : a ≠ u := (Finset.mem_erase.mp haB).1
    have hao : a ≠ o := fun h => Nat.not_even_iff_odd.mpr ho_odd (hB₀_ev o (Finset.erase_subset u B₀ (h ▸ haB)))
    have h1 := hecMoth a hau hao
    have hge2 := two_le_endCount_of_ne_idx M a ia ib hiab hae hbe
    omega
  have hw01 : w₀ ≠ w₁ := hne_of_idx w₀ w₁ i₀ i₁ hw0B h01 hw0e hw1e
  have hw02 : w₀ ≠ w₂ := hne_of_idx w₀ w₂ i₀ i₂ hw0B h02 hw0e hw2e
  have hw12 : w₁ ≠ w₂ := hne_of_idx w₁ w₂ i₁ i₂ hw1B h12 hw1e hw2e
  have hw_props : ∀ w ∈ B₀.erase u, w ≠ u ∧ w ≠ o ∧ w ≠ p := fun w hw =>
    ⟨(Finset.mem_erase.mp hw).1,
     fun h => Nat.not_even_iff_odd.mpr ho_odd (hB₀_ev o (Finset.erase_subset u B₀ (h ▸ hw))),
     fun h => by rcases hB₀_ev p (Finset.erase_subset u B₀ (h ▸ hw)) with ⟨k, hk⟩; omega⟩
  obtain ⟨hw0u, hw0o, hw0p⟩ := hw_props w₀ hw0B
  obtain ⟨hw1u, hw1o, hw1p⟩ := hw_props w₁ hw1B
  obtain ⟨hw2u, hw2o, hw2p⟩ := hw_props w₂ hw2B
  obtain ⟨L, hdec, hecu, hec_nb, hec_out⟩ :=
    C4FullPTreeCard7.insert_vertex_one_cont u M hdecM w₀ i₀ [(w₁, i₁), (w₂, i₂)] o
      (by simp [hw01, hw02, hw12]) (by simp [h01, h02, h12])
      (hadj_u w₀ hw0u hw0p) (hadj_u o hou hop)
      (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
          rcases hq with rfl | rfl; exact hadj_u w₁ hw1u hw1p; exact hadj_u w₂ hw2u hw2p)
      hw0e
      (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
          rcases hq with rfl | rfl; exact hw1e; exact hw2e)
      (by simp [hw0o.symm, hw1o.symm, hw2o.symm]) hi0_not
  rw [hdu] at hecu; simp only [List.length_cons, List.length_nil] at hecu
  have hcl : IsCleanDecomp G L := hclean_G L hdec (Or.inr hecu)
    (by rw [hec_nb o ((mem_neighborFinset G u o).mpr (hadj_u o hou hop)), hecMo]
        simp [hw0o.symm, hw1o.symm, hw2o.symm])
    (by rw [hec_out p hup.symm (fun hm => by rw [hnb_u] at hm; exact (Finset.mem_erase.mp hm).1 rfl),
      hecMoth p hup.symm hop.symm])
    (fun w hwu hwo hwp => by
      rw [hec_nb w ((mem_neighborFinset G u w).mpr (hadj_u w hwu hwp)), hecMoth w hwu hwo]
      by_cases hm : w = w₀ ∨ w = w₁ ∨ w = w₂
      · left; rcases hm with rfl | rfl | rfl <;> simp
      · right; push Not at hm; simp [hm.1, hm.2.1, hm.2.2])
  have hsub : B₀ ∩ evenSupport G L ⊆ B₀ \ ({w₀, w₁, w₂} : Finset W) := by
    intro w hw; rcases Finset.mem_inter.mp hw with ⟨hwB, hwS⟩
    refine Finset.mem_sdiff.mpr ⟨hwB, fun hm => ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    have h2 := (mem_evenSupport.mp hwS).2
    rcases hm with h0 | h1 | h2'
    · subst w; rw [hec_nb w₀ ((mem_neighborFinset G u w₀).mpr (hadj_u w₀ hw0u hw0p)), hecMoth w₀ hw0u hw0o] at h2; simp at h2
    · subst w; rw [hec_nb w₁ ((mem_neighborFinset G u w₁).mpr (hadj_u w₁ hw1u hw1p)), hecMoth w₁ hw1u hw1o] at h2; simp at h2
    · subst w; rw [hec_nb w₂ ((mem_neighborFinset G u w₂).mpr (hadj_u w₂ hw2u hw2p)), hecMoth w₂ hw2u hw2o] at h2; simp at h2
  have hsub3 : ({w₀, w₁, w₂} : Finset W) ⊆ B₀ := by
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> exact Finset.erase_subset u B₀ (by assumption)
  have hcard3 : ({w₀, w₁, w₂} : Finset W).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hw01, hw02]), Finset.card_pair hw12]
  have hle2' : (B₀ \ ({w₀, w₁, w₂} : Finset W)).card = 2 := by
    have := Finset.card_sdiff_add_card_eq_card hsub3; omega
  have hle2'' := Finset.card_le_card hsub
  exact ⟨L, hcl, by omega⟩

/-- Case `|B₀| = 5` of `pendant_card8_odd_B0_u_in_B0`. -/
private lemma pendant_card8_odd_B0_card5 {W : Type*} [Fintype W] [DecidableEq W]
    {G : SimpleGraph W} [DecidableRel G.Adj]
    (hcard : Fintype.card W = 8)
    {p c u o : W} (huniq_p : ∀ z : W, G.Adj p z → z = c)
    (hevc6 : (evenVerts G).card = 6) (hdeg_p : G.degree p = 1)
    (hup : u ≠ p) (huc : u ≠ c) (hcp : c ≠ p) (hdu : G.degree u = 6)
    (hop : o ≠ p) (hou : o ≠ u) (ho_odd : Odd (G.degree o))
    (hall_ev : ∀ w : W, w ≠ p → w ≠ o → Even (G.degree w))
    (hc_deg : Odd (G.degree c) ∨ 4 ≤ G.degree c)
    (hnb_u : G.neighborFinset u = (Finset.univ.erase u).erase p)
    (hadj_u : ∀ w : W, w ≠ u → w ≠ p → G.Adj u w)
    [DecidableRel (deleteVertexEdges G u).Adj]
    (hH_adj_p : (deleteVertexEdges G u).Adj p c)
    (hH_uniq_p : ∀ z : W, (deleteVertexEdges G u).Adj p z → z = c)
    (hH_deg_nb : ∀ w : W, w ≠ u → w ≠ p → (deleteVertexEdges G u).degree w + 1 = G.degree w)
    (L_H : List (PathPiece (deleteVertexEdges G u)))
    (hcl_H : IsCleanDecomp (deleteVertexEdges G u) L_H)
    (hec_H_o : endCount L_H o = 0) (hec_H_u : endCount L_H u = 0)
    (hec_H_other : ∀ w : W, w ≠ u → w ≠ o → endCount L_H w = 1)
    (hlen_LH : L_H.length = 3)
    (hclean_G : ∀ (L : List (PathPiece G)), IsPathListDecomp G L →
      (endCount L u = 0 ∨ endCount L u = 2) →
      endCount L o = 1 → endCount L p = 1 →
      (∀ w : W, w ≠ u → w ≠ o → w ≠ p → endCount L w = 0 ∨ endCount L w = 2) →
      IsCleanDecomp G L)
    {B₀ : Finset W} (hB₀_ev : ∀ w ∈ B₀, Even (G.degree w))
    (hc_notB₀ : c ∉ B₀) (hu_inB₀ : u ∈ B₀) (hB5 : B₀.card = 5)
    (hdeg6_G'_fallback : ∀ (v : W), v ≠ p → v ∉ B₀ →
      ((v ≠ c ∧ G.degree v = 6) ∨ (v = c ∧ G.degree v = 7)) →
      ∃ L : List (PathPiece G), IsCleanDecomp G L ∧ 2 * (B₀ ∩ evenSupport G L).card ≤ B₀.card) :
    ∃ L : List (PathPiece G), IsCleanDecomp G L ∧ 2 * (B₀ ∩ evenSupport G L).card ≤ B₀.card := by
  by_cases hdo7 : G.degree o = 7
  · have ho_notB₀ : o ∉ B₀ := fun hm => Nat.not_even_iff_odd.mpr ho_odd (hB₀_ev o hm)
    have hoc : o = c := by
      have hnb_o : G.neighborFinset o = Finset.univ.erase o :=
        Finset.eq_of_subset_of_card_le
          (fun w hw => Finset.mem_erase.mpr ⟨((mem_neighborFinset G o w).mp hw).ne.symm, Finset.mem_univ w⟩)
          (by rw [Finset.card_erase_of_mem (Finset.mem_univ o), Finset.card_univ, hcard,
            G.card_neighborFinset_eq_degree, hdo7])
      exact huniq_p o ((mem_neighborFinset G o p).mp (hnb_o ▸ Finset.mem_erase.mpr ⟨hop.symm, Finset.mem_univ p⟩)).symm
    exact hdeg6_G'_fallback o hop ho_notB₀ (Or.inr ⟨hoc, hdo7⟩)
  · have hH_do_le4 : (deleteVertexEdges G u).degree o ≤ 4 := by
      have hlt : G.degree o < 8 := hcard ▸ G.degree_lt_card_verts o
      have hd : (deleteVertexEdges G u).degree o + 1 = G.degree o := hH_deg_nb o hou hop
      rcases ho_odd with ⟨k, hk⟩; omega
    have hsdiff_card : (evenVerts G \ B₀).card = 1 := by
      have hsub : B₀ ⊆ evenVerts G := fun w hw => Finset.mem_filter.mpr ⟨Finset.mem_univ w, hB₀_ev w hw⟩
      have := Finset.card_sdiff_add_card_eq_card hsub; omega
    obtain ⟨z, hz_eq⟩ := Finset.card_eq_one.mp hsdiff_card
    have hz_in : z ∈ evenVerts G \ B₀ := hz_eq ▸ Finset.mem_singleton_self z
    have hz_ev : Even (G.degree z) := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hz_in).1).2
    have hz_notB₀ : z ∉ B₀ := (Finset.mem_sdiff.mp hz_in).2
    have hz_u : z ≠ u := fun h => hz_notB₀ (h ▸ hu_inB₀)
    have hz_p : z ≠ p := fun h => by rcases h ▸ hz_ev with ⟨k, hk⟩; omega
    have hz_o : z ≠ o := fun h => Nat.not_even_iff_odd.mpr ho_odd (h ▸ hz_ev)
    have hB_other : ∀ w : W, w ≠ p → w ≠ o → w ≠ z → w ∈ B₀ := fun w hwp hwo hwz => by
      by_contra hnot
      have hm : w ∈ evenVerts G \ B₀ :=
        Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ w, hall_ev w hwp hwo⟩, hnot⟩
      exact hwz (Finset.mem_singleton.mp (hz_eq ▸ hm))
    have hkill_all3_hit := pendant_card8_odd_B0_card5_all3 hdeg_p hup hdu hop hou ho_odd hnb_u hadj_u
      hH_do_le4 hclean_G hB₀_ev hB5
    by_cases hall3 : ∀ i : Fin L_H.length, (L_H.get i).fst ∈ B₀.erase u ∨ (L_H.get i).snd ∈ B₀.erase u
    · exact hkill_all3_hit L_H hcl_H.1 hlen_LH hec_H_o hec_H_other hall3
    · push Not at hall3
      obtain ⟨i_pz, hfst_not, hsnd_not⟩ := hall3
      let Ppz := L_H.get i_pz
      have hend_is_pz : ∀ w : W, Ppz.fst = w ∨ Ppz.snd = w → w = p ∨ w = z := by
        intro w hw
        have hwu : w ≠ u := fun h => by
          subst w; have hpos : 0 < endCount L_H u := by
            rw [endCount, List.countP_pos_iff]
            exact ⟨Ppz, List.get_mem L_H i_pz, decide_eq_true (hw.imp Eq.symm Eq.symm)⟩
          omega
        have hwo : w ≠ o := fun h => by
          subst w; have hpos : 0 < endCount L_H o := by
            rw [endCount, List.countP_pos_iff]
            exact ⟨Ppz, List.get_mem L_H i_pz, decide_eq_true (hw.imp Eq.symm Eq.symm)⟩
          omega
        by_contra hnot; push Not at hnot
        have hwB : w ∈ B₀.erase u := Finset.mem_erase.mpr ⟨hwu, hB_other w hnot.1 hwo hnot.2⟩
        rcases hw with h1 | h2
        · exact hfst_not (h1.symm ▸ hwB)
        · exact hsnd_not (h2.symm ▸ hwB)
      have hPz_ends : (Ppz.fst = p ∧ Ppz.snd = z) ∨ (Ppz.fst = z ∧ Ppz.snd = p) := by
        rcases hend_is_pz _ (Or.inl rfl) with h1 | h1 <;> rcases hend_is_pz _ (Or.inr rfl) with h2 | h2
        · exact absurd (h1.trans h2.symm) Ppz.ne_ends
        · exact Or.inl ⟨h1, h2⟩
        · exact Or.inr ⟨h1, h2⟩
        · exact absurd (h1.trans h2.symm) Ppz.ne_ends
      have hab_ex : ∃ i_a i_b : Fin L_H.length, i_a ≠ i_pz ∧ i_b ≠ i_pz ∧ i_a ≠ i_b := by
        have hc2 : ((Finset.univ : Finset (Fin L_H.length)).erase i_pz).card = 2 := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin, hlen_LH]
        obtain ⟨ia, ib, hne, heq⟩ := Finset.card_eq_two.mp hc2
        have hma : ia ∈ (Finset.univ : Finset (Fin L_H.length)).erase i_pz := by rw [heq]; exact Finset.mem_insert_self _ _
        have hmb : ib ∈ (Finset.univ : Finset (Fin L_H.length)).erase i_pz := by rw [heq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
        exact ⟨ia, ib, (Finset.mem_erase.mp hma).1, (Finset.mem_erase.mp hmb).1, hne⟩
      obtain ⟨i_a, i_b, ha_pz, hb_pz, hab⟩ := hab_ex
      have hab_inB : ∀ i : Fin L_H.length, i ≠ i_pz →
          (L_H.get i).fst ∈ B₀.erase u ∧ (L_H.get i).snd ∈ B₀.erase u := by
        intro i hi
        let Pi := L_H.get i
        have hnot_pz : ∀ w : W, Pi.fst = w ∨ Pi.snd = w → w ≠ p ∧ w ≠ z ∧ w ≠ u ∧ w ≠ o := by
          intro w hw
          have hne_end : ∀ v : W, endCount L_H v = 1 → (Ppz.fst = v ∨ Ppz.snd = v) → w ≠ v := by
            intro v hv1 hv_pz hwv; subst w
            have hge2 := two_le_endCount_of_ne_idx L_H v i i_pz hi hw hv_pz
            omega
          refine ⟨hne_end p (hec_H_other p hup.symm hop.symm) (by rcases hPz_ends with ⟨h1, _⟩ | ⟨_, h2⟩ <;> [exact Or.inl h1; exact Or.inr h2]),
            hne_end z (hec_H_other z hz_u hz_o) (by rcases hPz_ends with ⟨_, h2⟩ | ⟨h1, _⟩ <;> [exact Or.inr h2; exact Or.inl h1]),
            fun h => by
              subst w; have hpos : 0 < endCount L_H u := by
                rw [endCount, List.countP_pos_iff]; exact ⟨Pi, List.get_mem L_H i, decide_eq_true (hw.imp Eq.symm Eq.symm)⟩
              omega,
            fun h => by
              subst w; have hpos : 0 < endCount L_H o := by
                rw [endCount, List.countP_pos_iff]; exact ⟨Pi, List.get_mem L_H i, decide_eq_true (hw.imp Eq.symm Eq.symm)⟩
              omega⟩
        have hf := hnot_pz _ (Or.inl rfl)
        have hs := hnot_pz _ (Or.inr rfl)
        exact ⟨Finset.mem_erase.mpr ⟨hf.2.2.1, hB_other _ hf.1 hf.2.2.2 hf.2.1⟩,
               Finset.mem_erase.mpr ⟨hs.2.2.1, hB_other _ hs.1 hs.2.2.2 hs.2.1⟩⟩
      by_cases hzc : z = c
      · subst z
        exact pendant_card8_odd_B0_card5_P2 hdeg_p hup huc hcp hop hz_ev hz_o hc_deg
          hH_adj_p hH_uniq_p hH_deg_nb L_H hcl_H hec_H_o hec_H_other hlen_LH hB₀_ev hc_notB₀
          hkill_all3_hit i_pz i_a i_b ha_pz hb_pz hab hPz_ends hab_inB
      · have hoc : c = o := by
          by_contra hco; exact hc_notB₀ (hB_other c hcp hco (Ne.symm hzc))
        subst o
        exact pendant_card8_odd_B0_card5_P1 hcard hdeg_p hup huc hcp hdu hzc hz_u hz_p hz_ev
          hnb_u hadj_u hH_adj_p hH_uniq_p hH_deg_nb hH_do_le4 L_H hcl_H hec_H_o hec_H_other
          hclean_G hB₀_ev hz_notB₀ hc_notB₀ hu_inB₀ hB5 hdeg6_G'_fallback i_pz i_a i_b ha_pz hb_pz hab hPz_ends hab_inB

/-- Core remaining case for pendant 8-vertex graphs: `(evenVerts G).card = 6`, `u` universal on
`G - p`, `c ∉ B₀`, `u ≠ c`, `u ∈ B₀`, `Odd B₀.card`, AND (`Odd G.degree c ∨ 4 ≤ G.degree c`)! -/
private lemma pendant_card8_odd_B0_u_in_B0 {W : Type*} [Fintype W] [DecidableEq W]
    {G : SimpleGraph W} [DecidableRel G.Adj]
    (hcard : Fintype.card W = 8)
    {p c u o : W} (hpc : G.Adj p c) (huniq_p : ∀ z : W, G.Adj p z → z = c)
    (hevc6 : (evenVerts G).card = 6)
    (hup : u ≠ p) (huc : u ≠ c) (hdu : G.degree u = 6)
    (hop : o ≠ p) (ho_odd : Odd (G.degree o))
    (hall_ev : ∀ w : W, w ≠ p → w ≠ o → Even (G.degree w))
    (hc_deg : Odd (G.degree c) ∨ 4 ≤ G.degree c)
    {B₀ : Finset W} (hB₀_ev : ∀ w ∈ B₀, Even (G.degree w))
    (hc_notB₀ : c ∉ B₀) (hu_inB₀ : u ∈ B₀) (hB₀_odd : Odd B₀.card) :
    ∃ L : List (PathPiece G), IsCleanDecomp G L ∧ 2 * (B₀ ∩ evenSupport G L).card ≤ B₀.card := by
  classical
  have hcp : c ≠ p := hpc.ne.symm
  have hdeg_p : G.degree p = 1 := by
    rw [← G.card_neighborFinset_eq_degree, Finset.card_eq_one]
    exact ⟨c, by ext z; simp only [mem_neighborFinset, Finset.mem_singleton]; exact ⟨huniq_p z, fun h => h ▸ hpc⟩⟩
  have hou : o ≠ u := fun h => by
    subst o; exact Nat.not_even_iff_odd.mpr ho_odd (hB₀_ev u hu_inB₀)
  have hnb_u : G.neighborFinset u = (Finset.univ.erase u).erase p := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro w hw
      have huw : G.Adj u w := (mem_neighborFinset G u w).mp hw
      have hwp : w ≠ p := fun h => by subst w; exact huc (huniq_p u huw.symm)
      exact Finset.mem_erase.mpr ⟨hwp, Finset.mem_erase.mpr ⟨huw.ne.symm, Finset.mem_univ w⟩⟩
    · rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hup.symm, Finset.mem_univ p⟩),
        Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, hcard,
        G.card_neighborFinset_eq_degree, hdu]
  have hadj_u : ∀ w : W, w ≠ u → w ≠ p → G.Adj u w := fun w hwu hwp =>
    (mem_neighborFinset G u w).mp (hnb_u ▸ Finset.mem_erase.mpr ⟨hwp, Finset.mem_erase.mpr ⟨hwu, Finset.mem_univ w⟩⟩)
  let H := deleteVertexEdges G u
  have hH_adj : ∀ a b : W, H.Adj a b ↔ G.Adj a b ∧ a ≠ u ∧ b ≠ u := by
    intro a b
    change (G.Adj a b ∧ ¬ s(a, b) ∈ ({e : Sym2 W | u ∈ e} : Set (Sym2 W))) ↔ G.Adj a b ∧ a ≠ u ∧ b ≠ u
    simp only [Set.mem_ofPred_eq, Sym2.mem_iff, not_or]
    exact ⟨fun ⟨h1, h2, h3⟩ => ⟨h1, Ne.symm h2, Ne.symm h3⟩, fun ⟨h1, h2, h3⟩ => ⟨h1, Ne.symm h2, Ne.symm h3⟩⟩
  have hH_du : H.degree u = 0 := by
    rw [← H.card_neighborFinset_eq_degree, Finset.card_eq_zero]
    ext w; simp [mem_neighborFinset, hH_adj]
  have hH_dp : H.degree p = 1 := by
    rw [← H.card_neighborFinset_eq_degree, Finset.card_eq_one]
    refine ⟨c, ?_⟩
    ext w; simp only [mem_neighborFinset, Finset.mem_singleton, hH_adj]
    exact ⟨fun h => huniq_p w h.1, fun h => h ▸ ⟨hpc, hup.symm, huc.symm⟩⟩
  have hH_adj_p : H.Adj p c := (hH_adj p c).mpr ⟨hpc, hup.symm, huc.symm⟩
  have hH_uniq_p : ∀ z : W, H.Adj p z → z = c := fun z hz => huniq_p z ((hH_adj p z).mp hz).1
  have hH_deg_nb : ∀ w : W, w ≠ u → w ≠ p → H.degree w + 1 = G.degree w := by
    intro w hwu hwp
    rw [← H.card_neighborFinset_eq_degree, ← G.card_neighborFinset_eq_degree]
    have heq : H.neighborFinset w = (G.neighborFinset w).erase u := by
      ext z; simp only [mem_neighborFinset, Finset.mem_erase, hH_adj]
      exact ⟨fun ⟨h, _, hz⟩ => ⟨hz, h⟩, fun ⟨hz, h⟩ => ⟨h, hwu, hz⟩⟩
    rw [heq, Finset.card_erase_of_mem ((mem_neighborFinset G w u).mpr (hadj_u w hwu hwp).symm)]
    have hpos : 0 < (G.neighborFinset w).card :=
      Finset.card_pos.mpr ⟨u, (mem_neighborFinset G w u).mpr (hadj_u w hwu hwp).symm⟩
    omega
  have hH_ev_sub : evenVerts H ⊆ ({u, o} : Finset W) := by
    intro w hw
    have hwe : Even (H.degree w) := (Finset.mem_filter.mp hw).2
    by_cases hwu : w = u
    · exact Finset.mem_insert.mpr (Or.inl hwu)
    · by_cases hwo : w = o
      · exact Finset.mem_insert_of_mem (Finset.mem_singleton.mpr hwo)
      · have hwp : w ≠ p := fun h => by subst w; rw [hH_dp] at hwe; rcases hwe with ⟨k, hk⟩; omega
        have hGe : Even (G.degree w) := hall_ev w hwp hwo
        have hd := hH_deg_nb w hwu hwp
        rcases hwe with ⟨k1, hk1⟩; rcases hGe with ⟨k2, hk2⟩; omega
  have hH_for : IsEvenForest H :=
    isEvenForest_of_evenVerts_card_le_two H ((Finset.card_le_card hH_ev_sub).trans (Finset.card_pair hou.symm).le)
  have hH_o_ev : Even (H.degree o) := by
    have hd := hH_deg_nb o hou hop; rcases ho_odd with ⟨k, hk⟩; exact ⟨k, by omega⟩
  obtain ⟨L_H, hcl_H, hhalf_H⟩ := halfClean_of_evenForest H hH_for ({o} : Finset W)
    (fun w hw => by rw [Finset.mem_singleton.mp hw]; exact hH_o_ev)
  have hec_H_o : endCount L_H o = 0 := by
    rcases hcl_H.2.2 o hH_o_ev with h0 | h2
    · exact h0
    · exfalso
      have hm : o ∈ ({o} : Finset W) ∩ evenSupport H L_H :=
        Finset.mem_inter.mpr ⟨Finset.mem_singleton_self o, mem_evenSupport.mpr ⟨hH_o_ev, h2⟩⟩
      have h1 : 1 ≤ (({o} : Finset W) ∩ evenSupport H L_H).card := Finset.card_pos.mpr ⟨o, hm⟩
      rw [Finset.card_singleton] at hhalf_H; omega
  have hec_H_u : endCount L_H u = 0 := by
    by_contra hne
    have hpos : 0 < endCount L_H u := by omega
    rw [endCount, List.countP_pos_iff] at hpos
    rcases hpos with ⟨P, _, hcond⟩
    simp only [decide_eq_true_eq] at hcond
    have : ∃ z : W, H.Adj u z := by
      rcases P with ⟨pf, ps, pw, _, pne⟩
      cases pw with
      | nil => exact absurd rfl pne
      | @cons _ v _ huv rest =>
        rcases hcond with h1 | h2
        · subst h1; exact ⟨v, huv⟩
        · have hrev := (Walk.cons huv rest).reverse
          cases hrev with
          | nil => exact absurd rfl pne
          | @cons _ v' _ huv' _ => exact ⟨v', h2 ▸ huv'⟩
    rcases this with ⟨z, huz⟩
    exact absurd ((mem_neighborFinset H u z).mpr huz) (by
      have h0 : (H.neighborFinset u).card = 0 := by rw [H.card_neighborFinset_eq_degree]; exact hH_du
      rw [Finset.card_eq_zero.mp h0]; exact Finset.notMem_empty z)
  have hec_H_other : ∀ w : W, w ≠ u → w ≠ o → endCount L_H w = 1 := fun w hwu hwo => by
    apply hcl_H.2.1 w
    by_cases hwp : w = p
    · subst w; rw [hH_dp]; exact ⟨0, rfl⟩
    · have hd := hH_deg_nb w hwu hwp
      rcases hall_ev w hwp hwo with ⟨k, hk⟩
      have hpos : 0 < G.degree w := by
        rw [← G.card_neighborFinset_eq_degree]
        exact Finset.card_pos.mpr ⟨u, (mem_neighborFinset G w u).mpr (hadj_u w hwu hwp).symm⟩
      exact ⟨k - 1, by omega⟩
  have hlen_LH : L_H.length = 3 := by
    have hsum := C5BlockReduction.sum_endCount_eq_two_mul_length L_H
    have h6 : ∑ v : W, endCount L_H v = 6 := by
      have hsplit : ∑ v : W, endCount L_H v =
          endCount L_H u + endCount L_H o + ∑ v ∈ (Finset.univ.erase u).erase o, endCount L_H v := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u),
            ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hou, Finset.mem_univ o⟩)]; ring
      rw [hsplit, hec_H_u, hec_H_o, zero_add, zero_add]
      have hall1 : ∀ v ∈ (Finset.univ.erase u).erase o, endCount L_H v = 1 := fun v hv =>
        hec_H_other v (Finset.mem_erase.mp (Finset.mem_of_mem_erase hv)).1 (Finset.mem_erase.mp hv).1
      rw [Finset.sum_congr rfl hall1, Finset.sum_const, smul_eq_mul, mul_one,
          Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hou, Finset.mem_univ o⟩),
          Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, hcard]
    omega
  have hclean_G : ∀ (L : List (PathPiece G)), IsPathListDecomp G L →
      (endCount L u = 0 ∨ endCount L u = 2) →
      endCount L o = 1 → endCount L p = 1 →
      (∀ w : W, w ≠ u → w ≠ o → w ≠ p → endCount L w = 0 ∨ endCount L w = 2) →
      IsCleanDecomp G L := by
    intro L hdec hu02 ho1 hp1 hoth
    refine ⟨hdec, ?_, ?_⟩
    · intro w hw
      by_cases hwp : w = p
      · subst w; exact hp1
      · by_cases hwo : w = o
        · subst w; exact ho1
        · exact absurd (hall_ev w hwp hwo) (Nat.not_even_iff_odd.mpr hw)
    · intro w hw
      have hwp : w ≠ p := fun h => by subst w; rw [hdeg_p] at hw; rcases hw with ⟨k, hk⟩; omega
      have hwo : w ≠ o := fun h => by subst w; exact Nat.not_even_iff_odd.mpr ho_odd hw
      by_cases hwu : w = u
      · subst w; exact hu02
      · exact hoth w hwu hwo hwp
  have hdeg6_G'_fallback : ∀ (v : W) (hvp : v ≠ p), v ∉ B₀ →
      ((v ≠ c ∧ G.degree v = 6) ∨ (v = c ∧ G.degree v = 7)) →
      ∃ L : List (PathPiece G), IsCleanDecomp G L ∧ 2 * (B₀ ∩ evenSupport G L).card ≤ B₀.card := by
    intro v hvp hv_not hdv_cases
    have hdv' : (G.induce {x : W | x ≠ p}).degree ⟨v, hvp⟩ = 6 := by
      let G' := G.induce {x : W | x ≠ p}
      rw [← G'.card_neighborFinset_eq_degree]
      rcases hdv_cases with ⟨hvc, h6⟩ | ⟨hvc, h7⟩
      · have hbij : (G'.neighborFinset ⟨v, hvp⟩).card = (G.neighborFinset v).card := by
          refine Finset.card_bij (fun x _ => x.1)
            (fun x hx => (mem_neighborFinset G v x.1).mpr ((mem_neighborFinset G' ⟨v, hvp⟩ x).mp hx))
            (fun _ _ _ _ h => Subtype.ext h) (fun z hz => ?_)
          have hzp : z ≠ p := fun h => by subst z; exact hvc (huniq_p v ((mem_neighborFinset G v p).mp hz).symm)
          exact ⟨⟨z, hzp⟩, (mem_neighborFinset G' ⟨v, hvp⟩ _).mpr ((mem_neighborFinset G v z).mp hz), rfl⟩
        rw [hbij, G.card_neighborFinset_eq_degree]; exact h6
      · subst v
        have hbij : (G'.neighborFinset ⟨c, hvp⟩).card = ((G.neighborFinset c).erase p).card := by
          refine Finset.card_bij (fun x _ => x.1)
            (fun x hx => Finset.mem_erase.mpr ⟨x.2, (mem_neighborFinset G c x.1).mpr ((mem_neighborFinset G' ⟨c, hvp⟩ x).mp hx)⟩)
            (fun _ _ _ _ h => Subtype.ext h)
            (fun z hz => ⟨⟨z, (Finset.mem_erase.mp hz).1⟩,
              (mem_neighborFinset G' ⟨c, hvp⟩ _).mpr ((mem_neighborFinset G c z).mp (Finset.mem_of_mem_erase hz)), rfl⟩)
        rw [hbij, Finset.card_erase_of_mem ((mem_neighborFinset G c p).mpr hpc.symm),
          G.card_neighborFinset_eq_degree, h7]
    exact pendant_card8_from_G' hcard hpc huniq_p hevc6 hvp hdv' hB₀_ev (Or.inl hv_not)
  have hB₀_le6 : B₀.card ≤ 6 := by
    rw [← hevc6]; exact Finset.card_le_card (fun w hw => Finset.mem_filter.mpr ⟨Finset.mem_univ w, hB₀_ev w hw⟩)
  have hB₀_135 : B₀.card = 1 ∨ B₀.card = 3 ∨ B₀.card = 5 := by
    rcases hB₀_odd with ⟨k, hk⟩; omega
  rcases hB₀_135 with hB1 | hB3 | hB5
  · obtain ⟨L, hdec, hecu, hec_nb, hec_out⟩ :=
      C4FullPTreeCard7.insert_vertex_zero_cont u L_H hcl_H.1 [] (by simp) (by simp) (by simp) (by simp)
    rw [hdu] at hecu; simp only [List.length_nil, Nat.sub_zero] at hecu
    have hcl : IsCleanDecomp G L := hclean_G L hdec (Or.inl hecu)
      (by rw [hec_nb o ((mem_neighborFinset G u o).mpr (hadj_u o hou hop)), hec_H_o]; simp)
      (by rw [hec_out p hup.symm (fun hm => by rw [hnb_u] at hm; exact (Finset.mem_erase.mp hm).1 rfl),
        hec_H_other p hup.symm hop.symm])
      (fun w hwu hwo hwp => by
        rw [hec_nb w ((mem_neighborFinset G u w).mpr (hadj_u w hwu hwp)), hec_H_other w hwu hwo]; simp)
    have hu_notS : u ∉ evenSupport G L := fun hm => by have := (mem_evenSupport.mp hm).2; omega
    have hB_eq : B₀ = {u} := (Finset.card_eq_one.mp hB1).elim (fun x hx => by
      have : u = x := Finset.mem_singleton.mp (hx ▸ hu_inB₀); exact this ▸ hx)
    have h0 : (B₀ ∩ evenSupport G L).card = 0 := by
      rw [hB_eq, Finset.card_eq_zero]; ext x; simp only [Finset.mem_inter, Finset.mem_singleton,
        Finset.notMem_empty, iff_false, not_and]; intro hx; rw [hx]; exact hu_notS
    exact ⟨L, hcl, by omega⟩
  · exact pendant_card8_odd_B0_card3 hdeg_p hup huc hcp hdu hop hou ho_odd hnb_u hadj_u
      hH_adj_p hH_uniq_p L_H hcl_H hec_H_o hec_H_other hclean_G hB₀_ev hc_notB₀ hu_inB₀ hB3
  · exact pendant_card8_odd_B0_card5 hcard huniq_p hevc6 hdeg_p hup huc hcp hdu hop hou ho_odd
      hall_ev hc_deg hnb_u hadj_u hH_adj_p hH_uniq_p hH_deg_nb L_H hcl_H hec_H_o hec_H_u hec_H_other
      hlen_LH hclean_G hB₀_ev hc_notB₀ hu_inB₀ hB5 hdeg6_G'_fallback

/-- **Pendant-Vertex 8-Vertex `HalfClean` Theorem:**
Every connected 8-vertex graph `G` with a degree-1 vertex satisfies `HalfClean G`! -/
theorem halfClean_of_pendant_card_eight {W : Type*} [Fintype W] [DecidableEq W]
    (G : SimpleGraph W) [DecidableRel G.Adj]
    (hcard : Fintype.card W = 8) (hconn : G.Connected)
    (p : W) (hdeg_p : G.degree p = 1) :
    HalfClean G := by
  classical
  -- Step 1: If `|V_E(G)| ≤ 4`, done by `halfClean_of_connected_even_g_le_four`!
  by_cases hle4 : (evenVerts G).card ≤ 4
  · exact halfClean_of_connected_even_g_le_four G hconn (by rw [hcard]; exact ⟨4, rfl⟩) hle4
  -- Otherwise, since `G.degree p = 1` is odd and `|V_E(G)|` is even (handshaking on `|W| = 8`), `|V_E(G)| = 6`!
  have hevc6 : (evenVerts G).card = 6 := by
    have hlt8 : (evenVerts G).card < 8 := by
      have hsub : evenVerts G ⊆ Finset.univ.erase p := fun w hw => by
        refine Finset.mem_erase.mpr ⟨fun h => ?_, Finset.mem_univ w⟩
        subst h; rcases (Finset.mem_filter.mp hw).2 with ⟨k, hk⟩; omega
      have hle7 := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem (Finset.mem_univ p), Finset.card_univ, hcard] at hle7; omega
    have hev_card : Even (evenVerts G).card := by
      have hodd_ev : Even (Finset.univ.filter (fun v : W => Odd (G.degree v))).card :=
        even_card_odd_degree_vertices G
      have hdisj : Disjoint (evenVerts G) (Finset.univ.filter (fun v : W => Odd (G.degree v))) := by
        rw [evenVerts, Finset.disjoint_filter]; intro v _ h1 h2; exact Nat.not_even_iff_odd.mpr h2 h1
      have hu : evenVerts G ∪ Finset.univ.filter (fun v : W => Odd (G.degree v)) = Finset.univ := by
        ext v; simp only [evenVerts, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        exact Nat.even_or_odd (G.degree v)
      have hc8 := Finset.card_union_of_disjoint hdisj
      rw [hu, Finset.card_univ, hcard] at hc8
      rcases hodd_ev with ⟨k, hk⟩; exact ⟨4 - k, by omega⟩
    rcases hev_card with ⟨k, hk⟩; omega
  -- Extract unique neighbor `c` of `p`!
  have hnb_p_1 : (G.neighborFinset p).card = 1 := by rw [G.card_neighborFinset_eq_degree]; exact hdeg_p
  obtain ⟨c, hc_eq⟩ := Finset.card_eq_one.mp hnb_p_1
  have hpc : G.Adj p c := (mem_neighborFinset G p c).mp (hc_eq ▸ Finset.mem_singleton_self c)
  have hcp : c ≠ p := hpc.ne.symm
  have huniq_p : ∀ z : W, G.Adj p z → z = c := fun z hz =>
    Finset.mem_singleton.mp (hc_eq ▸ (mem_neighborFinset G p z).mpr hz)
  -- `G' = G.induce {x | x ≠ p}` is connected on 7 vertices!
  have hsep_p : ∀ x y : W, G.Adj x y → x ≠ p → ¬ (y ≠ p) → x = c := fun x y hxy _ hy => by
    have hyp : y = p := by by_contra h; exact hy h
    subst hyp; exact huniq_p x hxy.symm
  obtain ⟨hconn_G', hconn_K2⟩ := connected_induce_of_cut_side hconn c (fun x => x ≠ p) hcp hsep_p
  let G' := G.induce {x : W | x ≠ p}
  have hcard' : Fintype.card {x : W | x ≠ p} = 7 := by
    have h1 : Fintype.card {x : W // x ≠ p} = 7 := by
      have hu : Fintype.card {x : W // x = p} = 1 := Fintype.card_unique
      rw [Fintype.card_subtype_compl, hu, hcard]
    rw [← h1]
    exact Fintype.card_congr ⟨fun ⟨x, hx⟩ => ⟨x, hx⟩, fun ⟨x, hx⟩ => ⟨x, hx⟩, fun _ => rfl, fun _ => rfl⟩
  -- Step 2: If `Δ(G') ≤ 5`, `G'` satisfies `HalfClean` (`Erdos583R2H1Final`) + `K₂` satisfies `HalfCleanExc` → DONE!
  by_cases hΔ5 : ∀ x : {x : W | x ≠ p}, G'.degree x ≤ 5
  · have hhc1 : HalfClean G' := halfClean_of_connected_card_ge_six_deg_le_five G' hconn_G' (by omega) hΔ5
    have hcard_K2 : Fintype.card {x : W | x = c ∨ ¬ (x ≠ p)} = 2 := by
      have h1 : Fintype.card {x : W | x = c ∨ ¬ (x ≠ p)} =
          (@Finset.filter W (fun x : W => x = c ∨ ¬ (x ≠ p)) (Classical.decPred _) Finset.univ).card := by
        have hsub : @Fintype.card {x : W // x = c ∨ ¬ (x ≠ p)} (@Subtype.fintype W _ (Classical.decPred _) _) =
            (@Finset.filter W (fun x : W => x = c ∨ ¬ (x ≠ p)) (Classical.decPred _) Finset.univ).card :=
          @Fintype.card_subtype W _ _ (@Subtype.fintype W _ (Classical.decPred _) _) (Classical.decPred _)
        rw [← hsub]
        exact @Fintype.card_congr _ _ _ (@Subtype.fintype W _ (Classical.decPred _) _)
          ⟨fun ⟨x, hx⟩ => ⟨x, hx⟩, fun ⟨x, hx⟩ => ⟨x, hx⟩, fun _ => rfl, fun _ => rfl⟩
      rw [h1]
      have heq : @Finset.filter W (fun x : W => x = c ∨ ¬ (x ≠ p)) (Classical.decPred _) Finset.univ = ({c, p} : Finset W) := by
        ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton, not_not]
      rw [heq, Finset.card_pair hcp]
    have hhc2 : C5HalfCleanCore.HalfCleanExc (G.induce {x : W | x = c ∨ ¬ (x ≠ p)}) :=
      c1_to_c5_halfCleanExc (C1HCBase.halfCleanExc_of_card_le_five hconn_K2 (by omega))
    have h1_pos : 0 < G'.degree ⟨c, hcp⟩ := pos_deg_of_connected hconn_G' (by omega) ⟨c, hcp⟩
    exact halfClean_of_cutVertex_halfClean_halfCleanExc c (fun x => x ≠ p) hcp hsep_p h1_pos hhc1 hhc2
      (fun hk5e _ => by have := hk5e.1; omega)
  -- Step 3: `∃ u' : G', G'.degree u' = 6`!
  push Not at hΔ5
  obtain ⟨⟨u, hup⟩, hdu_gt5⟩ := hΔ5
  have hup' : u ≠ p := hup
  have hdu' : G'.degree ⟨u, hup⟩ = 6 := by have := G'.degree_lt_card_verts ⟨u, hup⟩; omega
  -- Extract the unique odd vertex `o ≠ p` of `G`!
  have hodd_card : ((Finset.univ \ evenVerts G).erase p).card = 1 := by
    have h1 : (Finset.univ \ evenVerts G).card = 2 := by
      have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (evenVerts G))
      rw [Finset.card_univ, hcard, hevc6] at this; omega
    have hp_not : p ∉ evenVerts G := fun hm => by rcases (Finset.mem_filter.mp hm).2 with ⟨k, hk⟩; omega
    rw [Finset.card_erase_of_mem (Finset.mem_sdiff.mpr ⟨Finset.mem_univ p, hp_not⟩), h1]
  obtain ⟨o, ho_eq⟩ := Finset.card_eq_one.mp hodd_card
  have ho_mem : o ∈ (Finset.univ \ evenVerts G).erase p := ho_eq ▸ Finset.mem_singleton_self o
  have hop : o ≠ p := (Finset.mem_erase.mp ho_mem).1
  have ho_odd : Odd (G.degree o) := Nat.not_even_iff_odd.mp fun he =>
    (Finset.mem_sdiff.mp (Finset.mem_of_mem_erase ho_mem)).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ o, he⟩)
  have hall_ev : ∀ w : W, w ≠ p → w ≠ o → Even (G.degree w) := fun w hwp hwo => by
    by_contra hnot
    have hm : w ∈ (Finset.univ \ evenVerts G).erase p :=
      Finset.mem_erase.mpr ⟨hwp, Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, fun h => hnot (Finset.mem_filter.mp h).2⟩⟩
    exact hwo (Finset.mem_singleton.mp (ho_eq ▸ hm))
  -- Step 4: If `Even (G.degree c) ∧ G.degree c = 2`, `u` is a cut-vertex splitting `G` into `G - {c, p}` (6 verts) and `{u, c, p}` (3 verts)!
  by_cases hdc2 : G.degree c = 2
  · have huc : u ≠ c := by
      intro h; subst u
      have hle1 : G'.degree ⟨c, hup⟩ ≤ 1 := by
        rw [← G'.card_neighborFinset_eq_degree]
        have hbij : (G'.neighborFinset ⟨c, hup⟩).card = ((G.neighborFinset c).erase p).card := by
          refine Finset.card_bij (fun x _ => x.1)
            (fun x hx => Finset.mem_erase.mpr ⟨x.2, (mem_neighborFinset G c x.1).mpr ((mem_neighborFinset G' ⟨c, hup⟩ x).mp hx)⟩)
            (fun _ _ _ _ h => Subtype.ext h)
            (fun z hz => ⟨⟨z, (Finset.mem_erase.mp hz).1⟩,
              (mem_neighborFinset G' ⟨c, hup⟩ _).mpr ((mem_neighborFinset G c z).mp (Finset.mem_of_mem_erase hz)), rfl⟩)
        rw [hbij, Finset.card_erase_of_mem ((mem_neighborFinset G c p).mpr hpc.symm),
          G.card_neighborFinset_eq_degree, hdc2]
      omega
    have hnb_u' : G'.neighborFinset ⟨u, hup⟩ = Finset.univ.erase ⟨u, hup⟩ :=
      Finset.eq_of_subset_of_card_le
        (fun w hw => Finset.mem_erase.mpr ⟨((mem_neighborFinset G' ⟨u, hup⟩ w).mp hw).ne.symm, Finset.mem_univ w⟩)
        (by rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hcard',
          G'.card_neighborFinset_eq_degree, hdu'])
    have huc_adj : G.Adj u c := (mem_neighborFinset G' ⟨u, hup⟩ ⟨c, hcp⟩).mp
      (hnb_u' ▸ Finset.mem_erase.mpr ⟨fun h => huc (congrArg Subtype.val h).symm, Finset.mem_univ _⟩)
    have hnb_c : G.neighborFinset c = {u, p} :=
      Finset.eq_of_subset_of_card_le
        (fun w hw => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hw
          rcases hw with hwu | hwp
          · rw [hwu]; exact (mem_neighborFinset G c u).mpr huc_adj.symm
          · rw [hwp]; exact (mem_neighborFinset G c p).mpr hpc.symm)
        (by rw [G.card_neighborFinset_eq_degree, hdc2, Finset.card_pair hup']) |>.symm
    let Pu : W → Prop := fun w => w ≠ c ∧ w ≠ p
    have hPuu : Pu u := ⟨huc, hup'⟩
    have hsepu : ∀ x y : W, G.Adj x y → Pu x → ¬ Pu y → x = u := by
      intro x y hxy hPx hnPy
      have hy_cp : y = c ∨ y = p := by by_contra h; push Not at h; exact hnPy h
      rcases hy_cp with hyc | hyp
      · rw [hyc] at hxy
        have hx_up : x = u ∨ x = p := by
          have := (mem_neighborFinset G c x).mpr hxy.symm
          rw [hnb_c, Finset.mem_insert, Finset.mem_singleton] at this; exact this
        exact hx_up.resolve_right hPx.2
      · rw [hyp] at hxy; exact absurd (huniq_p x hxy.symm) hPx.1
    obtain ⟨hconn1, hconn2⟩ := connected_induce_of_cut_side hconn u Pu hPuu hsepu
    have hcard_Pu : Fintype.card {w : W | Pu w} = 6 := by
      have h1 : Fintype.card {w : W | Pu w} = (@Finset.filter W Pu (Classical.decPred _) Finset.univ).card := by
        have hs : @Fintype.card {w : W // Pu w} (@Subtype.fintype W _ (Classical.decPred _) _) =
            (@Finset.filter W Pu (Classical.decPred _) Finset.univ).card :=
          @Fintype.card_subtype W _ _ (@Subtype.fintype W _ (Classical.decPred _) _) (Classical.decPred _)
        rw [← hs]
        exact @Fintype.card_congr _ _ _ (@Subtype.fintype W _ (Classical.decPred _) _)
          ⟨fun ⟨x, hx⟩ => ⟨x, hx⟩, fun ⟨x, hx⟩ => ⟨x, hx⟩, fun _ => rfl, fun _ => rfl⟩
      rw [h1]
      have heq : @Finset.filter W Pu (Classical.decPred _) Finset.univ = (Finset.univ.erase c).erase p := by
        ext w; simp only [Pu, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]; tauto
      rw [heq, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hcp.symm, Finset.mem_univ p⟩),
        Finset.card_erase_of_mem (Finset.mem_univ c), Finset.card_univ, hcard]
    have hcard_P2 : Fintype.card {w : W | w = u ∨ ¬ Pu w} = 3 := by
      have h1 : Fintype.card {w : W | w = u ∨ ¬ Pu w} =
          (@Finset.filter W (fun w : W => w = u ∨ ¬ Pu w) (Classical.decPred _) Finset.univ).card := by
        have hs : @Fintype.card {w : W // w = u ∨ ¬ Pu w} (@Subtype.fintype W _ (Classical.decPred _) _) =
            (@Finset.filter W (fun w : W => w = u ∨ ¬ Pu w) (Classical.decPred _) Finset.univ).card :=
          @Fintype.card_subtype W _ _ (@Subtype.fintype W _ (Classical.decPred _) _) (Classical.decPred _)
        rw [← hs]
        exact @Fintype.card_congr _ _ _ (@Subtype.fintype W _ (Classical.decPred _) _)
          ⟨fun ⟨x, hx⟩ => ⟨x, hx⟩, fun ⟨x, hx⟩ => ⟨x, hx⟩, fun _ => rfl, fun _ => rfl⟩
      rw [h1]
      have heq : @Finset.filter W (fun w : W => w = u ∨ ¬ Pu w) (Classical.decPred _) Finset.univ = ({u, c, p} : Finset W) := by
        ext w; simp only [Pu, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
        tauto
      rw [heq, Finset.card_insert_of_notMem (by simp [huc, hup']), Finset.card_pair hcp]
    have h1_pos : 0 < (G.induce {w : W | Pu w}).degree ⟨u, hPuu⟩ :=
      pos_deg_of_connected hconn1 (by omega) ⟨u, hPuu⟩
    have hhc1 : HalfClean (G.induce {w : W | Pu w}) :=
      halfClean_of_connected_card_four_or_six _ hconn1 (Or.inr hcard_Pu)
    have hhc2 : C5HalfCleanCore.HalfCleanExc (G.induce {w : W | w = u ∨ ¬ Pu w}) :=
      c1_to_c5_halfCleanExc (C1HCBase.halfCleanExc_of_card_le_five hconn2 (by omega))
    exact halfClean_of_cutVertex_halfClean_halfCleanExc u Pu hPuu hsepu h1_pos hhc1 hhc2
      (fun hk5e _ => by have := hk5e.1; omega)
  -- Step 5: Main `B₀` dispatch (`pendant_card8_from_G'` + `pendant_card8_odd_B0_u_in_B0`)!
  intro B₀ hB₀_ev
  by_cases hcond : u ∉ B₀ ∨ c ∈ B₀ ∨ Even B₀.card
  · exact pendant_card8_from_G' hcard hpc huniq_p hevc6 hup hdu' hB₀_ev hcond
  · push Not at hcond
    rcases hcond with ⟨hu_inB₀, hc_notB₀, hB₀_not_even⟩
    have hB₀_odd : Odd B₀.card := Nat.not_even_iff_odd.mp hB₀_not_even
    have huc : u ≠ c := fun h => hc_notB₀ (h ▸ hu_inB₀)
    have hdu : G.degree u = 6 := by
      rw [← G.card_neighborFinset_eq_degree]
      have hbij : (G'.neighborFinset ⟨u, hup⟩).card = (G.neighborFinset u).card := by
        refine Finset.card_bij (fun x _ => x.1)
          (fun x hx => (mem_neighborFinset G u x.1).mpr ((mem_neighborFinset G' ⟨u, hup⟩ x).mp hx))
          (fun _ _ _ _ h => Subtype.ext h) (fun z hz => ?_)
        have hzp : z ≠ p := fun h => by subst z; exact huc (huniq_p u ((mem_neighborFinset G u p).mp hz).symm)
        exact ⟨⟨z, hzp⟩, (mem_neighborFinset G' ⟨u, hup⟩ _).mpr ((mem_neighborFinset G u z).mp hz), rfl⟩
      rw [← hbij, G'.card_neighborFinset_eq_degree]; exact hdu'
    have hc_deg : Odd (G.degree c) ∨ 4 ≤ G.degree c := by
      rcases Nat.even_or_odd (G.degree c) with ⟨k, hk⟩ | ho
      · right
        have hpos : 0 < G.degree c := by
          rw [← G.card_neighborFinset_eq_degree]
          exact Finset.card_pos.mpr ⟨p, (mem_neighborFinset G c p).mpr hpc.symm⟩
        omega
      · exact Or.inl ho
    exact pendant_card8_odd_B0_u_in_B0 hcard hpc huniq_p hevc6 hup huc hdu hop ho_odd hall_ev hc_deg
      hB₀_ev hc_notB₀ hu_inB₀ hB₀_odd

/- ## 5. Master Theorem: EVERY Connected 8-Vertex Graph Satisfies `HalfClean`! -/

/-- **UNIVERSAL 8-VERTEX `HalfClean` THEOREM (`halfClean_of_connected_card_eight`):**
EVERY connected 8-vertex graph `G` (2-connected OR cut-vertex, ALL `Δ`, ALL `|V_E|`)
satisfies `HalfClean G` (zero hypotheses, zero `sorry`, strictly standard axioms)! -/
theorem halfClean_of_connected_card_eight {W : Type*} [Fintype W] [DecidableEq W]
    (G : SimpleGraph W) [DecidableRel G.Adj]
    (hcard : Fintype.card W = 8) (hconn : G.Connected) :
    HalfClean G := by
  by_cases h2c : IsTwoConnected G
  · exact halfClean_of_twoConnected_card_eight G hcard h2c
  · by_cases hmin2 : ∀ v : W, 2 ≤ G.degree v
    · exact halfClean_of_cutVertex_minDeg2_card_eight G hcard hconn h2c hmin2
    · push Not at hmin2
      obtain ⟨p, hp_lt2⟩ := hmin2
      have hp_pos : 0 < G.degree p := pos_deg_of_connected hconn (by omega) p
      exact halfClean_of_pendant_card_eight G hcard hconn p (by omega)

end Erdos583.T2Card8HalfClean
