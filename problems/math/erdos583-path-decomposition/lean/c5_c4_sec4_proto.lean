import C5R2H1BridgeBase

/-!
# Section 4 Prototype for `C5R2H1Bridge` (`C4` Gluing, Merge, Budget, Override & Classification)
-/

namespace Erdos583.C5R2H1Bridge

open SimpleGraph
open Erdos583.C6Api
open Erdos583.C5BlockReduction
open Erdos583.C5BlockExt
open Erdos583.C5CleanPair
open Erdos583.C1LocalPivot
open Erdos583.C5TriFreeCactusPTree
open Erdos583.C3BPReductions
open Erdos583.C3BPComponentAssembly
open Erdos583.C3HalfCleanMasterSkeleton
open Erdos583.C5HalfCleanCore

/- ### 4.1 Permutation, Extraction & Subgraph Lifting Micro-Helpers -/

private lemma perm_pairwiseEdgeDisj {V : Type*} {G : SimpleGraph V}
    {L₁ L₂ : List (PathPiece G)} (hp : L₁.Perm L₂) (h : PairwiseEdgeDisj L₁) :
    PairwiseEdgeDisj L₂ :=
  (hp.pairwise_iff (fun hd => Disjoint.symm hd)).mp h

private lemma perm_edgeUnion {V : Type*} {G : SimpleGraph V}
    {L₁ L₂ : List (PathPiece G)} (hp : L₁.Perm L₂) :
    edgeUnion L₁ = edgeUnion L₂ := by
  ext e
  simp only [edgeUnion, Set.mem_iUnion, exists_prop]
  exact ⟨fun ⟨P, hP, he⟩ => ⟨P, hp.subset hP, he⟩, fun ⟨P, hP, he⟩ => ⟨P, hp.symm.subset hP, he⟩⟩

private lemma perm_endCount {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {L₁ L₂ : List (PathPiece G)} (hp : L₁.Perm L₂) (z : V) :
    endCount L₁ z = endCount L₂ z :=
  hp.countP_eq _

private lemma extract_piece_ending_at {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {L : List (PathPiece G)} {w : V} (hpos : 0 < endCount L w) :
    ∃ (P : PathPiece G) (rest : List (PathPiece G)),
      (P.fst = w ∨ P.snd = w) ∧ L.Perm (P :: rest) := by
  have hex : ∃ P ∈ L, decide (w = P.fst ∨ w = P.snd) = true := List.countP_pos_iff.mp hpos
  obtain ⟨P, hP_mem, hP_end⟩ := hex
  obtain ⟨A, B, rfl⟩ := List.append_of_mem hP_mem
  exact ⟨P, A ++ B, (of_decide_eq_true hP_end).imp Eq.symm Eq.symm, List.perm_middle⟩

/-- Lift a `PathPiece (G.induce S)` directly into `PathPiece G`. -/
private def liftSubPiece {V : Type*} {G : SimpleGraph V} {S : Set V}
    (P : PathPiece (G.induce S)) : PathPiece G :=
  PathPiece.map (⟨Subtype.val, fun h => h⟩ : (G.induce S) →g G) Subtype.val_injective P

private lemma liftSubPiece_mem_support {V : Type*} {G : SimpleGraph V} {S : Set V}
    (P : PathPiece (G.induce S)) (z : V) :
    z ∈ (liftSubPiece P).walk.support ↔ ∃ x ∈ P.walk.support, x.1 = z := by
  simp only [liftSubPiece, PathPiece.map, Walk.support_map, List.mem_map]; rfl

private lemma liftSubPiece_edgeSet {V : Type*} {G : SimpleGraph V} {S : Set V}
    (P : PathPiece (G.induce S)) :
    (liftSubPiece P).walk.toSubgraph.edgeSet = Sym2.map Subtype.val '' P.walk.toSubgraph.edgeSet := by
  ext e
  simp only [liftSubPiece, PathPiece.map, Walk.mem_edges_toSubgraph, Walk.edges_map, List.mem_map,
    Set.mem_image]
  rfl

private lemma liftSubPiece_endCount {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {S : Set V} [DecidablePred (· ∈ S)]
    (L : List (PathPiece (G.induce S))) (z : V) :
    endCount (L.map liftSubPiece) z =
      if hz : z ∈ S then endCount L ⟨z, hz⟩ else 0 := by
  induction L with
  | nil => simp [endCount]
  | cons P rest ih =>
    rw [List.map_cons, endCount_cons, ih]
    by_cases hz : z ∈ S
    · rw [dif_pos hz, dif_pos hz, endCount_cons]
      have hiff : (z = (liftSubPiece P).fst ∨ z = (liftSubPiece P).snd) ↔
          (⟨z, hz⟩ = P.fst ∨ ⟨z, hz⟩ = P.snd) := by
        simp [liftSubPiece, PathPiece.map, Subtype.ext_iff]; rfl
      simp [hiff]
    · rw [dif_neg hz, dif_neg hz, add_zero]
      have hne1 : z ≠ (liftSubPiece P).fst := fun h => hz (h ▸ P.fst.2)
      have hne2 : z ≠ (liftSubPiece P).snd := fun h => hz (h ▸ P.snd.2)
      simp [hne1, hne2]

private lemma liftSubPiece_pairwiseEdgeDisj {V : Type*} {G : SimpleGraph V} {S : Set V}
    {L : List (PathPiece (G.induce S))} (h : PairwiseEdgeDisj L) :
    PairwiseEdgeDisj (L.map liftSubPiece) := by
  rw [PairwiseEdgeDisj, List.pairwise_map]
  refine h.imp_of_mem (fun {A B} _ _ hAB => ?_)
  rw [liftSubPiece_edgeSet A, liftSubPiece_edgeSet B]
  exact Set.disjoint_image_of_injective (Sym2.map.injective Subtype.val_injective) hAB

private lemma liftSubPiece_edgeUnion {V : Type*} {G : SimpleGraph V} {S : Set V}
    {L : List (PathPiece (G.induce S))} (hcov : edgeUnion L = (G.induce S).edgeSet) :
    edgeUnion (L.map liftSubPiece) = {e ∈ G.edgeSet | ∀ z ∈ e, z ∈ S} := by
  ext e
  induction e using Sym2.ind with | _ a b =>
  simp only [edgeUnion, Set.mem_iUnion, List.mem_map, Set.mem_ofPred_eq, SimpleGraph.mem_edgeSet]
  constructor
  · rintro ⟨_, ⟨P, _, rfl⟩, he⟩
    rw [liftSubPiece_edgeSet] at he
    rcases he with ⟨e', he', heq⟩
    induction e' using Sym2.ind with | _ x y =>
    have hxy : G.Adj x.1 y.1 := P.walk.toSubgraph.edgeSet_subset he'
    have hpair : s(x.1, y.1) = s(a, b) := heq
    rcases Sym2.eq_iff.mp hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · refine ⟨hxy, fun z hz => ?_⟩
      rcases Sym2.mem_iff.mp hz with rfl | rfl; exact x.2; exact y.2
    · refine ⟨hxy.symm, fun z hz => ?_⟩
      rcases Sym2.mem_iff.mp hz with rfl | rfl; exact y.2; exact x.2
  · rintro ⟨hab, hall⟩
    have ha : a ∈ S := hall a (Sym2.mem_mk_left a b)
    have hb : b ∈ S := hall b (Sym2.mem_mk_right a b)
    have hmem : s(⟨a, ha⟩, ⟨b, hb⟩) ∈ edgeUnion L := by rw [hcov]; exact hab
    rcases Set.mem_iUnion₂.mp hmem with ⟨P, hP, hPe⟩
    refine ⟨liftSubPiece P, ⟨P, hP, rfl⟩, ?_⟩
    rw [liftSubPiece_edgeSet]
    exact ⟨s(⟨a, ha⟩, ⟨b, hb⟩), hPe, rfl⟩

/- ### 4.2 Cut-Edge Gluing Lemmas (`glue_one_cut_edge`, `glue_two_cut_edges`) -/

/-- Glue a clean decomp `L_H` of `G[S]` and a clean decomp `L_R` of `G[Sᶜ]` across a SINGLE
crossing edge `s(x, y)` (`x ∈ S, y ∉ S`) where `G[S].degree x` is odd (so `G.degree x` is even)!
Produces a clean decomp `L` of `G` with `endCount L x = 0`! -/
private lemma glue_one_cut_edge {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {S : Set V} [DecidablePred (· ∈ S)]
    {x y : V} (hxS : x ∈ S) (hyS : y ∉ S) (hxy : G.Adj x y)
    (hcross : ∀ a b : V, G.Adj a b → a ∈ S → b ∉ S → a = x ∧ b = y)
    {L_H : List (PathPiece (G.induce S))} (hcl_H : IsCleanDecomp (G.induce S) L_H)
    (hx_oddH : Odd ((G.induce S).degree ⟨x, hxS⟩))
    {L_R : List (PathPiece (G.induce Sᶜ))} (hcl_R : IsCleanDecomp (G.induce Sᶜ) L_R) :
    ∃ L : List (PathPiece G),
      IsCleanDecomp G L ∧
      endCount L x = 0 ∧
      endCount L y = (if Odd (G.degree y) then 1 else 2) ∧
      (∀ z : V, z ≠ x → z ≠ y →
        endCount L z = if hz : z ∈ S then endCount L_H ⟨z, hz⟩ else endCount L_R ⟨z, hz⟩) := by
  classical
  have hdeg_S : ∀ z : {z : V // z ∈ S},
      (G.induce S).degree z + (if z.1 = x then 1 else 0) = G.degree z.1 := by
    intro z
    rw [← (G.induce S).card_neighborFinset_eq_degree, ← G.card_neighborFinset_eq_degree]
    by_cases hzx : z.1 = x
    · rw [if_pos hzx]
      have himg : ((G.induce S).neighborFinset z).image Subtype.val = (G.neighborFinset z.1).erase y := by
        ext w; simp only [Finset.mem_image, mem_neighborFinset, Finset.mem_erase]
        constructor
        · rintro ⟨a, ha, rfl⟩; exact ⟨fun h => hyS (h ▸ a.2), ha⟩
        · rintro ⟨hwy, hzw⟩
          by_cases hwS : w ∈ S
          · exact ⟨⟨w, hwS⟩, hzw, rfl⟩
          · exact absurd (hcross z.1 w hzw z.2 hwS).2 hwy
      rw [← Finset.card_image_of_injective _ Subtype.val_injective, himg,
        Finset.card_erase_of_mem ((mem_neighborFinset G z.1 y).mpr (hzx ▸ hxy))]
      have hpos : 0 < (G.neighborFinset z.1).card :=
        Finset.card_pos.mpr ⟨y, (mem_neighborFinset G z.1 y).mpr (hzx ▸ hxy)⟩
      omega
    · rw [if_neg hzx, Nat.add_zero]
      have himg : ((G.induce S).neighborFinset z).image Subtype.val = G.neighborFinset z.1 := by
        ext w; simp only [Finset.mem_image, mem_neighborFinset]
        constructor
        · rintro ⟨a, ha, rfl⟩; exact ha
        · intro hzw
          by_cases hwS : w ∈ S
          · exact ⟨⟨w, hwS⟩, hzw, rfl⟩
          · exact absurd (hcross z.1 w hzw z.2 hwS).1 hzx
      rw [← Finset.card_image_of_injective _ Subtype.val_injective, himg]
  have hdeg_Sc : ∀ z : {z : V // z ∈ Sᶜ},
      (G.induce Sᶜ).degree z + (if z.1 = y then 1 else 0) = G.degree z.1 := by
    intro z
    rw [← (G.induce Sᶜ).card_neighborFinset_eq_degree, ← G.card_neighborFinset_eq_degree]
    by_cases hzy : z.1 = y
    · rw [if_pos hzy]
      have himg : ((G.induce Sᶜ).neighborFinset z).image Subtype.val = (G.neighborFinset z.1).erase x := by
        ext w; simp only [Finset.mem_image, mem_neighborFinset, Finset.mem_erase]
        constructor
        · rintro ⟨a, ha, rfl⟩; exact ⟨fun h => a.2 (h ▸ hxS), ha⟩
        · rintro ⟨hwx, hzw⟩
          by_cases hwS : w ∈ S
          · exact absurd (hcross w z.1 hzw.symm hwS z.2).1 hwx
          · exact ⟨⟨w, hwS⟩, hzw, rfl⟩
      rw [← Finset.card_image_of_injective _ Subtype.val_injective, himg,
        Finset.card_erase_of_mem ((mem_neighborFinset G z.1 x).mpr (hzy ▸ hxy.symm))]
      have hpos : 0 < (G.neighborFinset z.1).card :=
        Finset.card_pos.mpr ⟨x, (mem_neighborFinset G z.1 x).mpr (hzy ▸ hxy.symm)⟩
      omega
    · rw [if_neg hzy, Nat.add_zero]
      have himg : ((G.induce Sᶜ).neighborFinset z).image Subtype.val = G.neighborFinset z.1 := by
        ext w; simp only [Finset.mem_image, mem_neighborFinset]
        constructor
        · rintro ⟨a, ha, rfl⟩; exact ha
        · intro hzw
          by_cases hwS : w ∈ S
          · exact absurd (hcross w z.1 hzw.symm hwS z.2).2 hzy
          · exact ⟨⟨w, hwS⟩, hzw, rfl⟩
      rw [← Finset.card_image_of_injective _ Subtype.val_injective, himg]
  let LH := L_H.map liftSubPiece
  let LR := L_R.map liftSubPiece
  have hLH_disj : PairwiseEdgeDisj LH := liftSubPiece_pairwiseEdgeDisj hcl_H.1.1
  have hLR_disj : PairwiseEdgeDisj LR := liftSubPiece_pairwiseEdgeDisj hcl_R.1.1
  have hLH_un : edgeUnion LH = {e ∈ G.edgeSet | ∀ z ∈ e, z ∈ S} := liftSubPiece_edgeUnion hcl_H.1.2
  have hLR_un : edgeUnion LR = {e ∈ G.edgeSet | ∀ z ∈ e, z ∉ S} := liftSubPiece_edgeUnion hcl_R.1.2
  have hLH_supp : ∀ P ∈ LH, ∀ z ∈ P.walk.support, z ∈ S := by
    intro P hP z hz
    rcases List.mem_map.mp hP with ⟨Q, _, rfl⟩
    rcases (liftSubPiece_mem_support Q z).mp hz with ⟨a, _, rfl⟩
    exact a.2
  have hLR_supp : ∀ P ∈ LR, ∀ z ∈ P.walk.support, z ∉ S := by
    intro P hP z hz
    rcases List.mem_map.mp hP with ⟨Q, _, rfl⟩
    rcases (liftSubPiece_mem_support Q z).mp hz with ⟨a, _, rfl⟩
    exact a.2
  have hLH_LR_disj : ∀ P ∈ LH, ∀ Q ∈ LR, Disjoint P.walk.toSubgraph.edgeSet Q.walk.toSubgraph.edgeSet := by
    intro P hP Q hQ
    rw [Set.disjoint_left]; intro e heP heQ
    have h1 : e ∈ edgeUnion LH := Set.mem_iUnion₂.mpr ⟨P, hP, heP⟩
    have h2 : e ∈ edgeUnion LR := Set.mem_iUnion₂.mpr ⟨Q, hQ, heQ⟩
    rw [hLH_un] at h1; rw [hLR_un] at h2
    induction e using Sym2.ind with | _ a b =>
    exact h2.2 a (Sym2.mem_mk_left a b) (h1.2 a (Sym2.mem_mk_left a b))
  have hnot_xy_H : ∀ P ∈ LH, s(x, y) ∉ P.walk.toSubgraph.edgeSet := fun P hP he => by
    have h1 : s(x, y) ∈ edgeUnion LH := Set.mem_iUnion₂.mpr ⟨P, hP, he⟩
    rw [hLH_un] at h1; exact hyS (h1.2 y (Sym2.mem_mk_right x y))
  have hnot_xy_R : ∀ P ∈ LR, s(x, y) ∉ P.walk.toSubgraph.edgeSet := fun P hP he => by
    have h1 : s(x, y) ∈ edgeUnion LR := Set.mem_iUnion₂.mpr ⟨P, hP, he⟩
    rw [hLR_un] at h1; exact h1.2 x (Sym2.mem_mk_left x y) hxS
  have hcov_all : insert s(x, y) (edgeUnion LH ∪ edgeUnion LR) = G.edgeSet := by
    rw [hLH_un, hLR_un]; ext e
    induction e using Sym2.ind with | _ a b =>
    simp only [Set.mem_insert_iff, Set.mem_union, Set.mem_ofPred_eq, SimpleGraph.mem_edgeSet]
    constructor
    · rintro (h | ⟨h, _⟩ | ⟨h, _⟩)
      · rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hxy; exact hxy.symm
      · exact h
      · exact h
    · intro hab
      by_cases ha : a ∈ S <;> by_cases hb : b ∈ S
      · right; left; refine ⟨hab, fun z hz => ?_⟩
        rcases Sym2.mem_iff.mp hz with rfl | rfl; exact ha; exact hb
      · left; obtain ⟨rfl, rfl⟩ := hcross a b hab ha hb; rfl
      · left; obtain ⟨rfl, rfl⟩ := hcross b a hab.symm hb ha; exact Sym2.eq_swap
      · right; right; refine ⟨hab, fun z hz => ?_⟩
        rcases Sym2.mem_iff.mp hz with rfl | rfl; exact ha; exact hb
  have hLH_end : ∀ z, endCount LH z = if hz : z ∈ S then endCount L_H ⟨z, hz⟩ else 0 := liftSubPiece_endCount L_H
  have hLR_end : ∀ z, endCount LR z = if hz : z ∉ S then endCount L_R ⟨z, hz⟩ else 0 := liftSubPiece_endCount L_R
  have hPx_ec : endCount LH x = 1 := by
    rw [hLH_end x, dif_pos hxS]; exact hcl_H.2.1 ⟨x, hxS⟩ hx_oddH
  obtain ⟨Px, LH', hPx_end, hperm_H⟩ := extract_piece_ending_at (by omega : 0 < endCount LH x)
  have hPx_in : Px ∈ LH := hperm_H.symm.subset List.mem_cons_self
  have hPx_noty : y ∉ Px.walk.support := fun h => hyS (hLH_supp Px hPx_in y h)
  let Px' := extendPieceAt Px hPx_end hPx_noty hxy
  have hPx'_edge : Px'.walk.toSubgraph.edgeSet = insert s(x, y) Px.walk.toSubgraph.edgeSet :=
    extendPieceAt_edgeSet Px hPx_end hPx_noty hxy
  have hdisj_H' := List.pairwise_cons.mp (perm_pairwiseEdgeDisj hperm_H hLH_disj)
  have hLR_ec_y : endCount LR y = endCount L_R ⟨y, hyS⟩ := by rw [hLR_end y, dif_pos hyS]
  -- Helper to verify `IsCleanDecomp G L` from endpoint formulas!
  have mk_clean : ∀ (L : List (PathPiece G)), IsPathListDecomp G L →
      endCount L x = 0 →
      endCount L y = (if Odd (G.degree y) then 1 else 2) →
      (∀ z : V, z ≠ x → z ≠ y →
        endCount L z = if hz : z ∈ S then endCount L_H ⟨z, hz⟩ else endCount L_R ⟨z, hz⟩) →
      IsCleanDecomp G L := by
    intro L hdec hx0 hyf hoth
    refine ⟨hdec, ?_, ?_⟩
    · intro z hzodd
      by_cases hzx : z = x
      · rw [hzx] at hzodd
        have hdx := hdeg_S ⟨x, hxS⟩; simp only [eq_self, ↓reduceIte] at hdx
        obtain ⟨k, hk⟩ := hx_oddH
        have hev : Even (G.degree x) := ⟨k + 1, by omega⟩
        exact absurd hev (Nat.not_even_iff_odd.mpr hzodd)
      · by_cases hzy : z = y
        · rw [hzy, hyf, if_pos (hzy ▸ hzodd)]
        · rw [hoth z hzx hzy]
          by_cases hzS : z ∈ S
          · rw [dif_pos hzS]
            have hd := hdeg_S ⟨z, hzS⟩; simp only [hzx, ↓reduceIte, Nat.add_zero] at hd
            exact hcl_H.2.1 ⟨z, hzS⟩ (hd.symm ▸ hzodd)
          · rw [dif_neg hzS]
            have hd := hdeg_Sc ⟨z, hzS⟩; simp only [hzy, ↓reduceIte, Nat.add_zero] at hd
            exact hcl_R.2.1 ⟨z, hzS⟩ (hd.symm ▸ hzodd)
    · intro z hzev
      by_cases hzx : z = x
      · rw [hzx, hx0]; exact Or.inl rfl
      · by_cases hzy : z = y
        · rw [hzy, hyf, if_neg (Nat.not_odd_iff_even.mpr (hzy ▸ hzev))]; exact Or.inr rfl
        · rw [hoth z hzx hzy]
          by_cases hzS : z ∈ S
          · rw [dif_pos hzS]
            have hd := hdeg_S ⟨z, hzS⟩; simp only [hzx, ↓reduceIte, Nat.add_zero] at hd
            exact hcl_H.2.2 ⟨z, hzS⟩ (hd.symm ▸ hzev)
          · rw [dif_neg hzS]
            have hd := hdeg_Sc ⟨z, hzS⟩; simp only [hzy, ↓reduceIte, Nat.add_zero] at hd
            exact hcl_R.2.2 ⟨z, hzS⟩ (hd.symm ▸ hzev)
  -- Case split on whether `y` is odd in `G` and has `endCount L_R ⟨y, hyS⟩ = 2`!
  by_cases hmerge : Odd (G.degree y) ∧ endCount L_R ⟨y, hyS⟩ = 2
  · obtain ⟨Py, LR', hPy_end, hperm_R⟩ := extract_piece_ending_at (by omega : 0 < endCount LR y)
    have hPy_in : Py ∈ LR := hperm_R.symm.subset List.mem_cons_self
    have hinter : ∀ z, z ∈ Px'.walk.support → z ∈ Py.walk.support → z = y := by
      intro z h1 h2
      rw [extendPieceAt_mem_support] at h1
      rcases h1 with rfl | h1'
      · rfl
      · exact absurd (hLH_supp Px hPx_in z h1') (hLR_supp Py hPy_in z h2)
    let Pm := concatPiecesAt Px' Py (w := y) (Or.inl (extendPieceAt_fst _ _ _ _)) hPy_end hinter
    have hPm_edge : Pm.walk.toSubgraph.edgeSet =
        insert s(x, y) Px.walk.toSubgraph.edgeSet ∪ Py.walk.toSubgraph.edgeSet := by
      dsimp only [Pm, Px']
      rw [concatPiecesAt_edgeSet, extendPieceAt_edgeSet]
    have hdisj_R' := List.pairwise_cons.mp (perm_pairwiseEdgeDisj hperm_R hLR_disj)
    let L := Pm :: (LH' ++ LR')
    have hdisj_L : PairwiseEdgeDisj L := by
      rw [PairwiseEdgeDisj, List.pairwise_cons, List.pairwise_append]
      refine ⟨fun Q hQ => ?_, hdisj_H'.2, hdisj_R'.2, fun A hA B hB =>
        hLH_LR_disj A (hperm_H.symm.subset (List.mem_cons_of_mem _ hA))
          B (hperm_R.symm.subset (List.mem_cons_of_mem _ hB))⟩
      rw [hPm_edge, Set.disjoint_union_left, Set.disjoint_insert_left]
      rcases List.mem_append.mp hQ with hQH | hQR
      · have hQH_in : Q ∈ LH := hperm_H.symm.subset (List.mem_cons_of_mem _ hQH)
        exact ⟨⟨hnot_xy_H Q hQH_in, hdisj_H'.1 Q hQH⟩, (hLH_LR_disj Q hQH_in Py hPy_in).symm⟩
      · have hQR_in : Q ∈ LR := hperm_R.symm.subset (List.mem_cons_of_mem _ hQR)
        exact ⟨⟨hnot_xy_R Q hQR_in, hLH_LR_disj Px hPx_in Q hQR_in⟩, hdisj_R'.1 Q hQR⟩
    have hunion_L : edgeUnion L = G.edgeSet := by
      rw [← hcov_all, perm_edgeUnion hperm_H, perm_edgeUnion hperm_R]
      ext e
      simp only [L, edgeUnion, Set.mem_iUnion, exists_prop, List.mem_cons, List.mem_append,
        Set.mem_insert_iff, Set.mem_union]
      constructor
      · rintro ⟨Q, rfl | (hQH | hQR), he⟩
        · rw [hPm_edge] at he
          rcases he with (rfl | h1) | h2
          · exact Or.inl rfl
          · exact Or.inr (Or.inl ⟨Px, Or.inl rfl, h1⟩)
          · exact Or.inr (Or.inr ⟨Py, Or.inl rfl, h2⟩)
        · exact Or.inr (Or.inl ⟨Q, Or.inr hQH, he⟩)
        · exact Or.inr (Or.inr ⟨Q, Or.inr hQR, he⟩)
      · rintro (rfl | ⟨Q, rfl | hQH, he⟩ | ⟨Q, rfl | hQR, he⟩)
        · exact ⟨Pm, Or.inl rfl, by rw [hPm_edge]; exact Or.inl (Or.inl rfl)⟩
        · exact ⟨Pm, Or.inl rfl, by rw [hPm_edge]; exact Or.inl (Or.inr he)⟩
        · exact ⟨Q, Or.inr (Or.inl hQH), he⟩
        · exact ⟨Pm, Or.inl rfl, by rw [hPm_edge]; exact Or.inr he⟩
        · exact ⟨Q, Or.inr (Or.inr hQR), he⟩
    have hend_L : ∀ z : V, endCount L z + (if z = x then 1 else 0) + (if z = y then 1 else 0) =
        endCount LH z + endCount LR z := by
      intro z
      have h1 : endCount L z = ((if Pm.fst = z then 1 else 0) + (if Pm.snd = z then 1 else 0)) +
          endCount LH' z + endCount LR' z := by
        simp only [L, endCount_cons_add, endCount_append]; omega
      have h2 : endCount LH z = ((if Px.fst = z then 1 else 0) + (if Px.snd = z then 1 else 0)) +
          endCount LH' z := by
        rw [perm_endCount hperm_H, endCount_cons_add]
      have h3 : endCount LR z = ((if Py.fst = z then 1 else 0) + (if Py.snd = z then 1 else 0)) +
          endCount LR' z := by
        rw [perm_endCount hperm_R, endCount_cons_add]
      have hcat := concatPiecesAt_endContrib Px' Py (w := y) (Or.inl (extendPieceAt_fst _ _ _ _)) hPy_end hinter z
      have hext := extendPieceAt_endContrib Px hPx_end hPx_noty hxy z
      have h2y : (if z = y then 2 else 0) = (if z = y then 1 else 0) + (if z = y then 1 else 0) := by
        split_ifs <;> omega
      dsimp only [Pm, Px'] at h1 hcat
      rw [h2y] at hcat
      omega
    have hx0 : endCount L x = 0 := by
      have h := hend_L x
      have hLRx : endCount LR x = 0 := by rw [hLR_end x, dif_neg (not_not.mpr hxS)]
      have hne : x ≠ y := hxy.ne
      simp only [eq_self, hne, ↓reduceIte, hPx_ec, hLRx] at h; omega
    have hyf : endCount L y = if Odd (G.degree y) then 1 else 2 := by
      have h := hend_L y
      have hLHy : endCount LH y = 0 := by rw [hLH_end y, dif_neg hyS]
      have hne : y ≠ x := hxy.ne.symm
      rw [if_pos hmerge.1]
      simp only [eq_self, hne, ↓reduceIte, hLHy, hLR_ec_y, hmerge.2] at h; omega
    have hoth : ∀ z : V, z ≠ x → z ≠ y →
        endCount L z = if hz : z ∈ S then endCount L_H ⟨z, hz⟩ else endCount L_R ⟨z, hz⟩ := by
      intro z hzx hzy
      have h := hend_L z
      simp only [hzx, hzy, ↓reduceIte, hLH_end z, hLR_end z] at h
      by_cases hzS : z ∈ S
      · simp only [hzS, not_true_eq_false, ↓reduceDIte] at h ⊢; omega
      · simp only [hzS, not_false_eq_true, ↓reduceDIte] at h ⊢; omega
    exact ⟨L, mk_clean L ⟨hdisj_L, hunion_L⟩ hx0 hyf hoth, hx0, hyf, hoth⟩
  · -- Non-merge case: just extend `Px` by `(x - y)`!
    let L := Px' :: (LH' ++ LR)
    have hdisj_L : PairwiseEdgeDisj L := by
      rw [PairwiseEdgeDisj, List.pairwise_cons, List.pairwise_append]
      refine ⟨fun Q hQ => ?_, hdisj_H'.2, hLR_disj, fun A hA B hB =>
        hLH_LR_disj A (hperm_H.symm.subset (List.mem_cons_of_mem _ hA)) B hB⟩
      rw [hPx'_edge, Set.disjoint_insert_left]
      rcases List.mem_append.mp hQ with hQH | hQR
      · exact ⟨hnot_xy_H Q (hperm_H.symm.subset (List.mem_cons_of_mem _ hQH)), hdisj_H'.1 Q hQH⟩
      · exact ⟨hnot_xy_R Q hQR, hLH_LR_disj Px hPx_in Q hQR⟩
    have hunion_L : edgeUnion L = G.edgeSet := by
      rw [← hcov_all, perm_edgeUnion hperm_H]
      ext e
      simp only [L, edgeUnion, Set.mem_iUnion, exists_prop, List.mem_cons, List.mem_append,
        Set.mem_insert_iff, Set.mem_union]
      constructor
      · rintro ⟨Q, rfl | (hQH | hQR), he⟩
        · rw [hPx'_edge] at he
          rcases he with rfl | h1
          · exact Or.inl rfl
          · exact Or.inr (Or.inl ⟨Px, Or.inl rfl, h1⟩)
        · exact Or.inr (Or.inl ⟨Q, Or.inr hQH, he⟩)
        · exact Or.inr (Or.inr ⟨Q, hQR, he⟩)
      · rintro (rfl | ⟨Q, rfl | hQH, he⟩ | ⟨Q, hQR, he⟩)
        · exact ⟨Px', Or.inl rfl, by rw [hPx'_edge]; exact Or.inl rfl⟩
        · exact ⟨Px', Or.inl rfl, by rw [hPx'_edge]; exact Or.inr he⟩
        · exact ⟨Q, Or.inr (Or.inl hQH), he⟩
        · exact ⟨Q, Or.inr (Or.inr hQR), he⟩
    have hend_L : ∀ z : V, endCount L z + (if z = x then 1 else 0) =
        endCount LH z + endCount LR z + (if z = y then 1 else 0) := by
      intro z
      have h1 : endCount L z = ((if Px'.fst = z then 1 else 0) + (if Px'.snd = z then 1 else 0)) +
          endCount LH' z + endCount LR z := by
        simp only [L, endCount_cons_add, endCount_append]; omega
      have h2 : endCount LH z = ((if Px.fst = z then 1 else 0) + (if Px.snd = z then 1 else 0)) +
          endCount LH' z := by
        rw [perm_endCount hperm_H, endCount_cons_add]
      have hext := extendPieceAt_endContrib Px hPx_end hPx_noty hxy z
      dsimp only [Px'] at h1
      omega
    have hx0 : endCount L x = 0 := by
      have h := hend_L x
      have hLRx : endCount LR x = 0 := by rw [hLR_end x, dif_neg (not_not.mpr hxS)]
      have hne : x ≠ y := hxy.ne
      simp only [eq_self, hne, ↓reduceIte, hPx_ec, hLRx] at h; omega
    have hyf : endCount L y = if Odd (G.degree y) then 1 else 2 := by
      have h := hend_L y
      have hLHy : endCount LH y = 0 := by rw [hLH_end y, dif_neg hyS]
      have hne : y ≠ x := hxy.ne.symm
      simp only [eq_self, hne, ↓reduceIte, hLHy, hLR_ec_y] at h
      have hdy := hdeg_Sc ⟨y, hyS⟩; simp only [↓reduceIte] at hdy
      by_cases hyodd : Odd (G.degree y)
      · rw [if_pos hyodd]
        have hevR : Even ((G.induce Sᶜ).degree ⟨y, hyS⟩) := by
          obtain ⟨k, hk⟩ := hyodd; exact ⟨k, by omega⟩
        rcases hcl_R.2.2 ⟨y, hyS⟩ hevR with h0 | h2
        · omega
        · exact absurd ⟨hyodd, h2⟩ hmerge
      · rw [if_neg hyodd]
        have hevG : Even (G.degree y) := Nat.not_odd_iff_even.mp hyodd
        have hpos : 0 < G.degree y := by
          rw [← G.card_neighborFinset_eq_degree]
          exact Finset.card_pos.mpr ⟨x, (mem_neighborFinset G y x).mpr hxy.symm⟩
        have hoddR : Odd ((G.induce Sᶜ).degree ⟨y, hyS⟩) := by
          obtain ⟨k, hk⟩ := hevG; exact ⟨k - 1, by omega⟩
        have h1 := hcl_R.2.1 ⟨y, hyS⟩ hoddR
        omega
    have hoth : ∀ z : V, z ≠ x → z ≠ y →
        endCount L z = if hz : z ∈ S then endCount L_H ⟨z, hz⟩ else endCount L_R ⟨z, hz⟩ := by
      intro z hzx hzy
      have h := hend_L z
      simp only [hzx, hzy, ↓reduceIte, hLH_end z, hLR_end z] at h
      by_cases hzS : z ∈ S
      · simp only [hzS, not_true_eq_false, ↓reduceDIte] at h ⊢; omega
      · simp only [hzS, not_false_eq_true, ↓reduceDIte] at h ⊢; omega
    exact ⟨L, mk_clean L ⟨hdisj_L, hunion_L⟩ hx0 hyf hoth, hx0, hyf, hoth⟩

/-- Glue `L_H` on `G[S]` and `L_R` on `G[Sᶜ]` across TWO disjoint crossing edges
`s(u, t₃)` and `s(v, w₃)` (`u, v ∈ S`, `t₃, w₃ ∉ S`), where `u` and `v` have odd degree in `G[S]`
and lie on DIFFERENT pieces of `L_H`! Produces a clean decomp `L` of `G` with
`endCount L u = 0` AND `endCount L v = 0`! -/
private lemma glue_two_cut_edges {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {S : Set V} [DecidablePred (· ∈ S)]
    {u v t₃ w₃ : V}
    (huS : u ∈ S) (hvS : v ∈ S) (huv : u ≠ v)
    (htS : t₃ ∉ S) (hwS : w₃ ∉ S) (htw : t₃ ≠ w₃)
    (hut : G.Adj u t₃) (hvw : G.Adj v w₃)
    (hcross : ∀ a b : V, G.Adj a b → a ∈ S → b ∉ S → (a = u ∧ b = t₃) ∨ (a = v ∧ b = w₃))
    {L_H : List (PathPiece (G.induce S))} (hcl_H : IsCleanDecomp (G.induce S) L_H)
    (hu_oddH : Odd ((G.induce S).degree ⟨u, huS⟩))
    (hv_oddH : Odd ((G.induce S).degree ⟨v, hvS⟩))
    (hdiff_uv : ∀ P ∈ L_H, ¬ ((P.fst.1 = u ∧ P.snd.1 = v) ∨ (P.fst.1 = v ∧ P.snd.1 = u)))
    {L_R : List (PathPiece (G.induce Sᶜ))} (hcl_R : IsCleanDecomp (G.induce Sᶜ) L_R) :
    ∃ L : List (PathPiece G),
      IsCleanDecomp G L ∧
      endCount L u = 0 ∧
      endCount L v = 0 ∧
      endCount L t₃ = (if Odd (G.degree t₃) then 1 else 2) ∧
      endCount L w₃ = (if Odd (G.degree w₃) then 1 else 2) ∧
      (∀ z : V, z ≠ u → z ≠ v → z ≠ t₃ → z ≠ w₃ →
        endCount L z = if hz : z ∈ S then endCount L_H ⟨z, hz⟩ else endCount L_R ⟨z, hz⟩) := by
  classical
  -- Step 1: Apply `glue_one_cut_edge` on `G₀ := G.deleteEdges {s(v, w₃)}` across the SINGLE crossing edge `s(u, t₃)`!
  -- Wait: even simpler, lift `L_H` and `L_R`, extract `Pu, Pv` from `LH`, handle `t₃` and `w₃` directly!
  let LH := L_H.map liftSubPiece
  let LR := L_R.map liftSubPiece
  have hLH_disj : PairwiseEdgeDisj LH := liftSubPiece_pairwiseEdgeDisj hcl_H.1.1
  have hLR_disj : PairwiseEdgeDisj LR := liftSubPiece_pairwiseEdgeDisj hcl_R.1.1
  have hLH_un : edgeUnion LH = {e ∈ G.edgeSet | ∀ z ∈ e, z ∈ S} := liftSubPiece_edgeUnion hcl_H.1.2
  have hLR_un : edgeUnion LR = {e ∈ G.edgeSet | ∀ z ∈ e, z ∉ S} := liftSubPiece_edgeUnion hcl_R.1.2
  have hLH_supp : ∀ P ∈ LH, ∀ z ∈ P.walk.support, z ∈ S := by
    intro P hP z hz; rcases List.mem_map.mp hP with ⟨Q, _, rfl⟩
    rcases (liftSubPiece_mem_support Q z).mp hz with ⟨a, _, rfl⟩; exact a.2
  have hLR_supp : ∀ P ∈ LR, ∀ z ∈ P.walk.support, z ∉ S := by
    intro P hP z hz; rcases List.mem_map.mp hP with ⟨Q, _, rfl⟩
    rcases (liftSubPiece_mem_support Q z).mp hz with ⟨a, _, rfl⟩; exact a.2
  have hLH_LR_disj : ∀ P ∈ LH, ∀ Q ∈ LR, Disjoint P.walk.toSubgraph.edgeSet Q.walk.toSubgraph.edgeSet := by
    intro P hP Q hQ; rw [Set.disjoint_left]; intro e heP heQ
    have h1 : e ∈ edgeUnion LH := Set.mem_iUnion₂.mpr ⟨P, hP, heP⟩
    have h2 : e ∈ edgeUnion LR := Set.mem_iUnion₂.mpr ⟨Q, hQ, heQ⟩
    rw [hLH_un] at h1; rw [hLR_un] at h2
    induction e using Sym2.ind with | _ a b =>
    exact h2.2 a (Sym2.mem_mk_left a b) (h1.2 a (Sym2.mem_mk_left a b))
  have hLH_end : ∀ z, endCount LH z = if hz : z ∈ S then endCount L_H ⟨z, hz⟩ else 0 := liftSubPiece_endCount L_H
  have hLR_end : ∀ z, endCount LR z = if hz : z ∉ S then endCount L_R ⟨z, hz⟩ else 0 := liftSubPiece_endCount L_R
  have hdeg_S : ∀ z : {z : V // z ∈ S},
      (G.induce S).degree z + (if z.1 = u ∨ z.1 = v then 1 else 0) = G.degree z.1 := by
    intro z
    rw [← (G.induce S).card_neighborFinset_eq_degree, ← G.card_neighborFinset_eq_degree]
    by_cases hzu : z.1 = u
    · rw [if_pos (Or.inl hzu)]
      have himg : ((G.induce S).neighborFinset z).image Subtype.val = (G.neighborFinset z.1).erase t₃ := by
        ext w; simp only [Finset.mem_image, mem_neighborFinset, Finset.mem_erase]
        constructor
        · rintro ⟨a, ha, rfl⟩; exact ⟨fun h => htS (h ▸ a.2), ha⟩
        · rintro ⟨hwt, hzw⟩
          by_cases hwS : w ∈ S
          · exact ⟨⟨w, hwS⟩, hzw, rfl⟩
          · rcases hcross z.1 w hzw z.2 hwS with ⟨_, h2⟩ | ⟨h1, _⟩
            · exact absurd h2 hwt
            · exact absurd (hzu.symm.trans h1) huv
      rw [← Finset.card_image_of_injective _ Subtype.val_injective, himg,
        Finset.card_erase_of_mem ((mem_neighborFinset G z.1 t₃).mpr (hzu ▸ hut))]
      have hpos : 0 < (G.neighborFinset z.1).card :=
        Finset.card_pos.mpr ⟨t₃, (mem_neighborFinset G z.1 t₃).mpr (hzu ▸ hut)⟩
      omega
    · by_cases hzv : z.1 = v
      · rw [if_pos (Or.inr hzv)]
        have himg : ((G.induce S).neighborFinset z).image Subtype.val = (G.neighborFinset z.1).erase w₃ := by
          ext w; simp only [Finset.mem_image, mem_neighborFinset, Finset.mem_erase]
          constructor
          · rintro ⟨a, ha, rfl⟩; exact ⟨fun h => hwS (h ▸ a.2), ha⟩
          · rintro ⟨hww, hzw⟩
            by_cases hwS : w ∈ S
            · exact ⟨⟨w, hwS⟩, hzw, rfl⟩
            · rcases hcross z.1 w hzw z.2 hwS with ⟨h1, _⟩ | ⟨_, h2⟩
              · exact absurd h1 hzu
              · exact absurd h2 hww
        rw [← Finset.card_image_of_injective _ Subtype.val_injective, himg,
          Finset.card_erase_of_mem ((mem_neighborFinset G z.1 w₃).mpr (hzv ▸ hvw))]
        have hpos : 0 < (G.neighborFinset z.1).card :=
          Finset.card_pos.mpr ⟨w₃, (mem_neighborFinset G z.1 w₃).mpr (hzv ▸ hvw)⟩
        omega
      · rw [if_neg (by tauto), Nat.add_zero]
        have himg : ((G.induce S).neighborFinset z).image Subtype.val = G.neighborFinset z.1 := by
          ext w; simp only [Finset.mem_image, mem_neighborFinset]
          constructor
          · rintro ⟨a, ha, rfl⟩; exact ha
          · intro hzw
            by_cases hwS : w ∈ S
            · exact ⟨⟨w, hwS⟩, hzw, rfl⟩
            · rcases hcross z.1 w hzw z.2 hwS with ⟨h1, _⟩ | ⟨h1, _⟩
              · exact absurd h1 hzu
              · exact absurd h1 hzv
        rw [← Finset.card_image_of_injective _ Subtype.val_injective, himg]
  have hdeg_Sc : ∀ z : {z : V // z ∈ Sᶜ},
      (G.induce Sᶜ).degree z + (if z.1 = t₃ ∨ z.1 = w₃ then 1 else 0) = G.degree z.1 := by
    intro z
    rw [← (G.induce Sᶜ).card_neighborFinset_eq_degree, ← G.card_neighborFinset_eq_degree]
    by_cases hzt : z.1 = t₃
    · rw [if_pos (Or.inl hzt)]
      have himg : ((G.induce Sᶜ).neighborFinset z).image Subtype.val = (G.neighborFinset z.1).erase u := by
        ext w; simp only [Finset.mem_image, mem_neighborFinset, Finset.mem_erase]
        constructor
        · rintro ⟨a, ha, rfl⟩; exact ⟨fun h => a.2 (h ▸ huS), ha⟩
        · rintro ⟨hwu, hzw⟩
          by_cases hwS : w ∈ S
          · rcases hcross w z.1 hzw.symm hwS z.2 with ⟨h1, _⟩ | ⟨_, h2⟩
            · exact absurd h1 hwu
            · exact absurd (hzt.symm.trans h2) htw
          · exact ⟨⟨w, hwS⟩, hzw, rfl⟩
      rw [← Finset.card_image_of_injective _ Subtype.val_injective, himg,
        Finset.card_erase_of_mem ((mem_neighborFinset G z.1 u).mpr (hzt ▸ hut.symm))]
      have hpos : 0 < (G.neighborFinset z.1).card :=
        Finset.card_pos.mpr ⟨u, (mem_neighborFinset G z.1 u).mpr (hzt ▸ hut.symm)⟩
      omega
    · by_cases hzw3 : z.1 = w₃
      · rw [if_pos (Or.inr hzw3)]
        have himg : ((G.induce Sᶜ).neighborFinset z).image Subtype.val = (G.neighborFinset z.1).erase v := by
          ext w; simp only [Finset.mem_image, mem_neighborFinset, Finset.mem_erase]
          constructor
          · rintro ⟨a, ha, rfl⟩; exact ⟨fun h => a.2 (h ▸ hvS), ha⟩
          · rintro ⟨hwv, hzw⟩
            by_cases hwS : w ∈ S
            · rcases hcross w z.1 hzw.symm hwS z.2 with ⟨_, h2⟩ | ⟨h1, _⟩
              · exact absurd h2 hzt
              · exact absurd h1 hwv
            · exact ⟨⟨w, hwS⟩, hzw, rfl⟩
        rw [← Finset.card_image_of_injective _ Subtype.val_injective, himg,
          Finset.card_erase_of_mem ((mem_neighborFinset G z.1 v).mpr (hzw3 ▸ hvw.symm))]
        have hpos : 0 < (G.neighborFinset z.1).card :=
          Finset.card_pos.mpr ⟨v, (mem_neighborFinset G z.1 v).mpr (hzw3 ▸ hvw.symm)⟩
        omega
      · rw [if_neg (by tauto), Nat.add_zero]
        have himg : ((G.induce Sᶜ).neighborFinset z).image Subtype.val = G.neighborFinset z.1 := by
          ext w; simp only [Finset.mem_image, mem_neighborFinset]
          constructor
          · rintro ⟨a, ha, rfl⟩; exact ha
          · intro hzw
            by_cases hwS : w ∈ S
            · rcases hcross w z.1 hzw.symm hwS z.2 with ⟨_, h2⟩ | ⟨_, h2⟩
              · exact absurd h2 hzt
              · exact absurd h2 hzw3
            · exact ⟨⟨w, hwS⟩, hzw, rfl⟩
        rw [← Finset.card_image_of_injective _ Subtype.val_injective, himg]
  -- Extract `Pu` ending at `u` and `Pv` ending at `v` from `LH` (`Pu ≠ Pv` by `hdiff_uv`!)
  have hPu_ec : endCount LH u = 1 := by rw [hLH_end u, dif_pos huS]; exact hcl_H.2.1 ⟨u, huS⟩ hu_oddH
  have hPv_ec : endCount LH v = 1 := by rw [hLH_end v, dif_pos hvS]; exact hcl_H.2.1 ⟨v, hvS⟩ hv_oddH
  obtain ⟨Pu, LH1, hPu_end, hperm_H1⟩ := extract_piece_ending_at (by omega : 0 < endCount LH u)
  have hPu_in : Pu ∈ LH := hperm_H1.symm.subset List.mem_cons_self
  have hPu_notv : Pu.fst ≠ v ∧ Pu.snd ≠ v := by
    rcases List.mem_map.mp hPu_in with ⟨Q, hQ, rfl⟩
    have hd := hdiff_uv Q hQ
    rcases hPu_end with h1 | h2
    · refine ⟨by rw [h1]; exact huv, fun h => hd (Or.inl ⟨h1, h⟩)⟩
    · refine ⟨fun h => hd (Or.inr ⟨h, h2⟩), by rw [h2]; exact huv⟩
  have hPv_ec1 : endCount LH1 v = 1 := by
    have h := perm_endCount hperm_H1 v
    rw [endCount_cons_add, if_neg hPu_notv.1, if_neg hPu_notv.2] at h
    omega
  obtain ⟨Pv, LH', hPv_end, hperm_H2⟩ := extract_piece_ending_at (by omega : 0 < endCount LH1 v)
  have hperm_H : LH.Perm (Pu :: Pv :: LH') := hperm_H1.trans (List.Perm.cons Pu hperm_H2)
  have hPv_in : Pv ∈ LH := hperm_H.symm.subset (List.mem_cons_of_mem _ List.mem_cons_self)
  have hPu_nott : t₃ ∉ Pu.walk.support := fun h => htS (hLH_supp Pu hPu_in t₃ h)
  have hPv_notw : w₃ ∉ Pv.walk.support := fun h => hwS (hLH_supp Pv hPv_in w₃ h)
  let Pu' := extendPieceAt Pu hPu_end hPu_nott hut
  let Pv' := extendPieceAt Pv hPv_end hPv_notw hvw
  have hPu'_edge : Pu'.walk.toSubgraph.edgeSet = insert s(u, t₃) Pu.walk.toSubgraph.edgeSet :=
    extendPieceAt_edgeSet Pu hPu_end hPu_nott hut
  have hPv'_edge : Pv'.walk.toSubgraph.edgeSet = insert s(v, w₃) Pv.walk.toSubgraph.edgeSet :=
    extendPieceAt_edgeSet Pv hPv_end hPv_notw hvw
  have hdisj_H' := List.pairwise_cons.mp (perm_pairwiseEdgeDisj hperm_H hLH_disj)
  have hdisj_H'' := List.pairwise_cons.mp hdisj_H'.2
  -- Helper: given an option to merge `Pu'` with a piece of `LR` at `t₃`, and an option to merge `Pv'` with a DIFFERENT piece of `LR` at `w₃`!
  -- Actually, construct the merged/extended `(Qu, Qv, LR')` uniformly via a 2-step extraction from `LR`!
  have hstep_R : ∃ (Qu Qv : PathPiece G) (LR' : List (PathPiece G)),
      PairwiseEdgeDisj (Qu :: Qv :: (LH' ++ LR')) ∧
      edgeUnion (Qu :: Qv :: (LH' ++ LR')) = insert s(u, t₃) (insert s(v, w₃) (edgeUnion LH ∪ edgeUnion LR)) ∧
      (∀ z : V,
        endCount (Qu :: Qv :: (LH' ++ LR')) z + (if z = u then 1 else 0) + (if z = v then 1 else 0) +
          (if Odd (G.degree t₃) ∧ endCount L_R ⟨t₃, htS⟩ = 2 then (if z = t₃ then 1 else 0) else 0) +
          (if Odd (G.degree w₃) ∧ endCount L_R ⟨w₃, hwS⟩ = 2 then (if z = w₃ then 1 else 0) else 0) =
        endCount LH z + endCount LR z +
          (if Odd (G.degree t₃) ∧ endCount L_R ⟨t₃, htS⟩ = 2 then 0 else (if z = t₃ then 1 else 0)) +
          (if Odd (G.degree w₃) ∧ endCount L_R ⟨w₃, hwS⟩ = 2 then 0 else (if z = w₃ then 1 else 0))) := by
    have hLR_ect : endCount LR t₃ = endCount L_R ⟨t₃, htS⟩ := by rw [hLR_end t₃, dif_pos htS]
    have hLR_ecw : endCount LR w₃ = endCount L_R ⟨w₃, hwS⟩ := by rw [hLR_end w₃, dif_pos hwS]
    have hnot_cross_H : ∀ a b, a ∈ S → b ∉ S → ∀ P ∈ LH, s(a, b) ∉ P.walk.toSubgraph.edgeSet := by
      intro a b _ hb P hP he
      have h1 : s(a, b) ∈ edgeUnion LH := Set.mem_iUnion₂.mpr ⟨P, hP, he⟩
      rw [hLH_un] at h1; exact hb (h1.2 b (Sym2.mem_mk_right a b))
    have hnot_cross_R : ∀ a b, a ∈ S → b ∉ S → ∀ P ∈ LR, s(a, b) ∉ P.walk.toSubgraph.edgeSet := by
      intro a b ha _ P hP he
      have h1 : s(a, b) ∈ edgeUnion LR := Set.mem_iUnion₂.mpr ⟨P, hP, he⟩
      rw [hLR_un] at h1; exact h1.2 a (Sym2.mem_mk_left a b) ha
    have he_ne_ut_vw : s(u, t₃) ≠ s(v, w₃) := by
      intro h; rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact huv h1
      · exact hwS (h1 ▸ huS)
    -- Extract optional `Pt` at `t₃` from `LR`:
    have hex_t : ∃ (ot : Option (PathPiece G)) (LR1 : List (PathPiece G)),
        (ot.isSome ↔ Odd (G.degree t₃) ∧ endCount L_R ⟨t₃, htS⟩ = 2) ∧
        (∀ Pt, ot = some Pt → Pt.fst = t₃ ∨ Pt.snd = t₃) ∧
        LR.Perm (ot.toList ++ LR1) := by
      by_cases ht : Odd (G.degree t₃) ∧ endCount L_R ⟨t₃, htS⟩ = 2
      · obtain ⟨Pt, LR1, hPt_end, hperm_t⟩ := extract_piece_ending_at (by omega : 0 < endCount LR t₃)
        exact ⟨some Pt, LR1, by simp [ht], fun P hP => Option.some.inj hP ▸ hPt_end, by simpa using hperm_t⟩
      · exact ⟨none, LR, by simp [ht], fun _ h => by simp at h, List.Perm.refl _⟩
    obtain ⟨ot, LR1, hot_iff, hot_end, hperm_R1⟩ := hex_t
    -- Extract optional `Pw` at `w₃` from `LR1` (note: even if `ot = some Pt`, `Pt` has at most 1 endpoint = `w₃`, so `endCount LR1 w₃ ≥ 1`!):
    have hex_w : ∃ (ow : Option (PathPiece G)) (LR' : List (PathPiece G)),
        (ow.isSome ↔ Odd (G.degree w₃) ∧ endCount L_R ⟨w₃, hwS⟩ = 2) ∧
        (∀ Pw, ow = some Pw → Pw.fst = w₃ ∨ Pw.snd = w₃) ∧
        LR1.Perm (ow.toList ++ LR') := by
      by_cases hw : Odd (G.degree w₃) ∧ endCount L_R ⟨w₃, hwS⟩ = 2
      · have hpos1 : 0 < endCount LR1 w₃ := by
          have hp := perm_endCount hperm_R1 w₃
          cases ot with
          | none => simp only [Option.toList_none, List.nil_append] at hp; omega
          | some Pt =>
            simp only [Option.toList_some, List.singleton_append, endCount_cons_add] at hp
            have hne := Pt.ne_ends
            have hle1 : (if Pt.fst = w₃ then 1 else 0) + (if Pt.snd = w₃ then 1 else 0) ≤ 1 := by
              split_ifs with h1 h2; exact absurd (h1.trans h2.symm) hne; all_goals omega
            omega
        obtain ⟨Pw, LR', hPw_end, hperm_w⟩ := extract_piece_ending_at hpos1
        exact ⟨some Pw, LR', by simp [hw], fun P hP => Option.some.inj hP ▸ hPw_end, by simpa using hperm_w⟩
      · exact ⟨none, LR1, by simp [hw], fun _ h => by simp at h, List.Perm.refl _⟩
    obtain ⟨ow, LR', how_iff, how_end, hperm_R2⟩ := hex_w
    have hperm_R : LR.Perm (ot.toList ++ ow.toList ++ LR') := by
      rw [List.append_assoc]; exact hperm_R1.trans (List.Perm.append_left _ hperm_R2)
    -- Build `Qu` from `Pu'` + `ot`, and `Qv` from `Pv'` + `ow`!
    have mkQ : ∀ (P' : PathPiece G) (o : Option (PathPiece G)) (x y : V),
        P'.fst = y → (∀ z ∈ P'.walk.support, z = y ∨ z ∈ S) →
        (∀ R, o = some R → R ∈ LR ∧ (R.fst = y ∨ R.snd = y)) →
        ∃ Q : PathPiece G,
          Q.walk.toSubgraph.edgeSet = P'.walk.toSubgraph.edgeSet ∪ (match o with | none => ∅ | some R => R.walk.toSubgraph.edgeSet) ∧
          (∀ z : V,
            (if Q.fst = z then 1 else 0) + (if Q.snd = z then 1 else 0) +
              (if o.isSome then (if z = y then 2 else 0) else 0) =
            (if P'.fst = z then 1 else 0) + (if P'.snd = z then 1 else 0) +
              endCount o.toList z) := by
      intro P' o _ y hPf hPsup hoR
      cases o with
      | none => exact ⟨P', by simp, fun z => by simp [endCount]⟩
      | some R =>
        obtain ⟨hRin, hRend⟩ := hoR R rfl
        have hinter : ∀ z, z ∈ P'.walk.support → z ∈ R.walk.support → z = y := by
          intro z h1 h2
          rcases hPsup z h1 with rfl | hS
          · rfl
          · exact absurd hS (hLR_supp R hRin z h2)
        let Q := concatPiecesAt P' R (w := y) (Or.inl hPf) hRend hinter
        refine ⟨Q, concatPiecesAt_edgeSet P' R (Or.inl hPf) hRend hinter, fun z => ?_⟩
        have hc := concatPiecesAt_endContrib P' R (w := y) (Or.inl hPf) hRend hinter z
        have hec : endCount (some R).toList z = (if R.fst = z then 1 else 0) + (if R.snd = z then 1 else 0) := by
          change endCount (R :: []) z = _
          rw [endCount_cons_add, show endCount ([] : List (PathPiece G)) z = 0 from rfl, Nat.add_zero]
        rw [hec]; simpa [Q] using hc
    have hPu'_supp : ∀ z ∈ Pu'.walk.support, z = t₃ ∨ z ∈ S := fun z hz => by
      rw [extendPieceAt_mem_support] at hz
      rcases hz with rfl | h'; exact Or.inl rfl; exact Or.inr (hLH_supp Pu hPu_in z h')
    have hPv'_supp : ∀ z ∈ Pv'.walk.support, z = w₃ ∨ z ∈ S := fun z hz => by
      rw [extendPieceAt_mem_support] at hz
      rcases hz with rfl | h'; exact Or.inl rfl; exact Or.inr (hLH_supp Pv hPv_in z h')
    obtain ⟨Qu, hQu_edge, hQu_end⟩ := mkQ Pu' ot u t₃ (extendPieceAt_fst _ _ _ _) hPu'_supp (fun R hR =>
      ⟨hperm_R.symm.subset (by rw [hR]; simp), hot_end R hR⟩)
    obtain ⟨Qv, hQv_edge, hQv_end⟩ := mkQ Pv' ow v w₃ (extendPieceAt_fst _ _ _ _) hPv'_supp (fun R hR =>
      ⟨hperm_R.symm.subset (by rw [hR]; simp), how_end R hR⟩)
    have hdisj_R_all := perm_pairwiseEdgeDisj hperm_R hLR_disj
    -- Prove `PairwiseEdgeDisj (Qu :: Qv :: (LH' ++ LR'))`:
    have hot_disj_ow : ∀ Rt ∈ ot.toList, ∀ Rw ∈ ow.toList, Disjoint Rt.walk.toSubgraph.edgeSet Rw.walk.toSubgraph.edgeSet := by
      intro Rt hRt Rw hRw
      have h1 := List.pairwise_append.mp hdisj_R_all
      have h2 := List.pairwise_append.mp h1.1
      exact h2.2.2 Rt hRt Rw hRw
    have hot_disj_LR' : ∀ Rt ∈ ot.toList, ∀ R ∈ LR', Disjoint Rt.walk.toSubgraph.edgeSet R.walk.toSubgraph.edgeSet := by
      intro Rt hRt R hR
      have h1 := List.pairwise_append.mp hdisj_R_all
      exact h1.2.2 Rt (List.mem_append_left _ hRt) R hR
    have how_disj_LR' : ∀ Rw ∈ ow.toList, ∀ R ∈ LR', Disjoint Rw.walk.toSubgraph.edgeSet R.walk.toSubgraph.edgeSet := by
      intro Rw hRw R hR
      have h1 := List.pairwise_append.mp hdisj_R_all
      exact h1.2.2 Rw (List.mem_append_right _ hRw) R hR
    have hLR'_disj : PairwiseEdgeDisj LR' := (List.pairwise_append.mp hdisj_R_all).2.1
    have hQu_Qv_disj : Disjoint Qu.walk.toSubgraph.edgeSet Qv.walk.toSubgraph.edgeSet := by
      rw [hQu_edge, hQv_edge, hPu'_edge, hPv'_edge, Set.disjoint_union_left, Set.disjoint_union_right,
        Set.disjoint_union_right, Set.disjoint_insert_left, Set.disjoint_insert_left]
      refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
      · rw [Set.mem_insert_iff, not_or]; exact ⟨he_ne_ut_vw, hnot_cross_H u t₃ huS htS Pv hPv_in⟩
      · rw [Set.disjoint_insert_right]
        exact ⟨fun h => hnot_cross_H v w₃ hvS hwS Pu hPu_in h, hdisj_H'.1 Pv List.mem_cons_self⟩
      · cases ow with
        | none => simp
        | some Rw =>
          have hRw_in : Rw ∈ LR := hperm_R.symm.subset (by simp)
          exact ⟨hnot_cross_R u t₃ huS htS Rw hRw_in, hLH_LR_disj Pu hPu_in Rw hRw_in⟩
      · cases ot with
        | none => simp
        | some Rt =>
          have hRt_in : Rt ∈ LR := hperm_R.symm.subset (by simp)
          refine ⟨?_, ?_⟩
          · rw [Set.disjoint_insert_right]
            exact ⟨fun h => hnot_cross_R v w₃ hvS hwS Rt hRt_in h, (hLH_LR_disj Pv hPv_in Rt hRt_in).symm⟩
          · cases ow with
            | none => simp
            | some Rw => exact hot_disj_ow Rt (by simp) Rw (by simp)
    have hdisj_all : PairwiseEdgeDisj (Qu :: Qv :: (LH' ++ LR')) := by
      rw [PairwiseEdgeDisj, List.pairwise_cons, List.pairwise_cons, List.pairwise_append]
      refine ⟨fun Q hQ => ?_, fun Q hQ => ?_, hdisj_H''.2, hLR'_disj, fun A hA B hB =>
        hLH_LR_disj A (hperm_H.symm.subset (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hA)))
          B (hperm_R.symm.subset (List.mem_append_right _ hB))⟩
      · rcases List.mem_cons.mp hQ with rfl | hQ'
        · exact hQu_Qv_disj
        · rw [hQu_edge, hPu'_edge, Set.disjoint_union_left, Set.disjoint_insert_left]
          rcases List.mem_append.mp hQ' with hQH | hQR
          · have hQH_in : Q ∈ LH := hperm_H.symm.subset (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hQH))
            refine ⟨⟨hnot_cross_H u t₃ huS htS Q hQH_in, hdisj_H'.1 Q (List.mem_cons_of_mem _ hQH)⟩, ?_⟩
            cases ot with
            | none => simp
            | some Rt => exact (hLH_LR_disj Q hQH_in Rt (hperm_R.symm.subset (by simp))).symm
          · have hQR_in : Q ∈ LR := hperm_R.symm.subset (List.mem_append_right _ hQR)
            refine ⟨⟨hnot_cross_R u t₃ huS htS Q hQR_in, hLH_LR_disj Pu hPu_in Q hQR_in⟩, ?_⟩
            cases ot with
            | none => simp
            | some Rt => exact hot_disj_LR' Rt (by simp) Q hQR
      · rw [hQv_edge, hPv'_edge, Set.disjoint_union_left, Set.disjoint_insert_left]
        rcases List.mem_append.mp hQ with hQH | hQR
        · have hQH_in : Q ∈ LH := hperm_H.symm.subset (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hQH))
          refine ⟨⟨hnot_cross_H v w₃ hvS hwS Q hQH_in, hdisj_H''.1 Q hQH⟩, ?_⟩
          cases ow with
          | none => simp
          | some Rw => exact (hLH_LR_disj Q hQH_in Rw (hperm_R.symm.subset (by simp))).symm
        · have hQR_in : Q ∈ LR := hperm_R.symm.subset (List.mem_append_right _ hQR)
          refine ⟨⟨hnot_cross_R v w₃ hvS hwS Q hQR_in, hLH_LR_disj Pv hPv_in Q hQR_in⟩, ?_⟩
          cases ow with
          | none => simp
          | some Rw => exact how_disj_LR' Rw (by simp) Q hQR
    have hunion_all : edgeUnion (Qu :: Qv :: (LH' ++ LR')) =
        insert s(u, t₃) (insert s(v, w₃) (edgeUnion LH ∪ edgeUnion LR)) := by
      rw [perm_edgeUnion hperm_H, perm_edgeUnion hperm_R]
      ext e
      simp only [edgeUnion, Set.mem_iUnion, exists_prop, List.mem_cons, List.mem_append,
        Set.mem_insert_iff, Set.mem_union]
      constructor
      · rintro ⟨Q, rfl | rfl | (hQH | hQR), he⟩
        · rw [hQu_edge, hPu'_edge] at he
          rcases he with (rfl | h1) | h2
          · exact Or.inl rfl
          · exact Or.inr (Or.inr (Or.inl ⟨Pu, Or.inl rfl, h1⟩))
          · cases ot with
            | none => exact False.elim h2
            | some Rt => exact Or.inr (Or.inr (Or.inr ⟨Rt, Or.inl (Or.inl (by simp)), h2⟩))
        · rw [hQv_edge, hPv'_edge] at he
          rcases he with (rfl | h1) | h2
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr (Or.inl ⟨Pv, Or.inr (Or.inl rfl), h1⟩))
          · cases ow with
            | none => exact False.elim h2
            | some Rw => exact Or.inr (Or.inr (Or.inr ⟨Rw, Or.inl (Or.inr (by simp)), h2⟩))
        · exact Or.inr (Or.inr (Or.inl ⟨Q, Or.inr (Or.inr hQH), he⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨Q, Or.inr hQR, he⟩))
      · rintro (rfl | rfl | ⟨Q, rfl | rfl | hQH, he⟩ | ⟨Q, (hQt | hQw) | hQR, he⟩)
        · exact ⟨Qu, Or.inl rfl, by rw [hQu_edge, hPu'_edge]; exact Or.inl (Or.inl rfl)⟩
        · exact ⟨Qv, Or.inr (Or.inl rfl), by rw [hQv_edge, hPv'_edge]; exact Or.inl (Or.inl rfl)⟩
        · exact ⟨Qu, Or.inl rfl, by rw [hQu_edge, hPu'_edge]; exact Or.inl (Or.inr he)⟩
        · exact ⟨Qv, Or.inr (Or.inl rfl), by rw [hQv_edge, hPv'_edge]; exact Or.inl (Or.inr he)⟩
        · exact ⟨Q, Or.inr (Or.inr (Or.inl hQH)), he⟩
        · cases ot with
          | none => simp at hQt
          | some Rt =>
            simp only [Option.toList_some, List.mem_singleton] at hQt; subst hQt
            exact ⟨Qu, Or.inl rfl, by rw [hQu_edge]; exact Or.inr he⟩
        · cases ow with
          | none => simp at hQw
          | some Rw =>
            simp only [Option.toList_some, List.mem_singleton] at hQw; subst hQw
            exact ⟨Qv, Or.inr (Or.inl rfl), by rw [hQv_edge]; exact Or.inr he⟩
        · exact ⟨Q, Or.inr (Or.inr (Or.inr hQR)), he⟩
    refine ⟨Qu, Qv, LR', hdisj_all, hunion_all, fun z => ?_⟩
    have hL_e : endCount (Qu :: Qv :: (LH' ++ LR')) z =
        ((if Qu.fst = z then 1 else 0) + (if Qu.snd = z then 1 else 0)) +
        ((if Qv.fst = z then 1 else 0) + (if Qv.snd = z then 1 else 0)) +
        endCount LH' z + endCount LR' z := by
      simp only [endCount_cons_add, endCount_append]; omega
    have hH_e : endCount LH z =
        ((if Pu.fst = z then 1 else 0) + (if Pu.snd = z then 1 else 0)) +
        ((if Pv.fst = z then 1 else 0) + (if Pv.snd = z then 1 else 0)) + endCount LH' z := by
      rw [perm_endCount hperm_H]; simp only [endCount_cons_add]; omega
    have hR_e : endCount LR z = endCount ot.toList z + endCount ow.toList z + endCount LR' z := by
      rw [perm_endCount hperm_R, endCount_append, endCount_append]
    have hqu := hQu_end z
    have hqv := hQv_end z
    have hext_u := extendPieceAt_endContrib Pu hPu_end hPu_nott hut z
    have hext_v := extendPieceAt_endContrib Pv hPv_end hPv_notw hvw z
    dsimp only [Pu', Pv'] at hqu hqv
    have h2t : (if z = t₃ then 2 else 0) = (if z = t₃ then 1 else 0) + (if z = t₃ then 1 else 0) := by split_ifs <;> omega
    have h2w : (if z = w₃ then 2 else 0) = (if z = w₃ then 1 else 0) + (if z = w₃ then 1 else 0) := by split_ifs <;> omega
    by_cases htm : Odd (G.degree t₃) ∧ endCount L_R ⟨t₃, htS⟩ = 2 <;>
      by_cases hwm : Odd (G.degree w₃) ∧ endCount L_R ⟨w₃, hwS⟩ = 2
    · have hot_t : ot.isSome = true := hot_iff.mpr htm
      have how_t : ow.isSome = true := how_iff.mpr hwm
      rw [if_pos hot_t, h2t] at hqu; rw [if_pos how_t, h2w] at hqv
      rw [if_pos htm, if_pos htm, if_pos hwm, if_pos hwm]; omega
    · have hot_t : ot.isSome = true := hot_iff.mpr htm
      have how_f : ow.isSome = false := Bool.eq_false_iff.mpr (fun h => hwm (how_iff.mp h))
      rw [if_pos hot_t, h2t] at hqu; rw [how_f] at hqv; simp only [Bool.false_eq_true, ↓reduceIte] at hqv
      rw [if_pos htm, if_pos htm, if_neg hwm, if_neg hwm]; omega
    · have hot_f : ot.isSome = false := Bool.eq_false_iff.mpr (fun h => htm (hot_iff.mp h))
      have how_t : ow.isSome = true := how_iff.mpr hwm
      rw [hot_f] at hqu; simp only [Bool.false_eq_true, ↓reduceIte] at hqu; rw [if_pos how_t, h2w] at hqv
      rw [if_neg htm, if_neg htm, if_pos hwm, if_pos hwm]; omega
    · have hot_f : ot.isSome = false := Bool.eq_false_iff.mpr (fun h => htm (hot_iff.mp h))
      have how_f : ow.isSome = false := Bool.eq_false_iff.mpr (fun h => hwm (how_iff.mp h))
      rw [hot_f] at hqu; rw [how_f] at hqv; simp only [Bool.false_eq_true, ↓reduceIte] at hqu hqv
      rw [if_neg htm, if_neg htm, if_neg hwm, if_neg hwm]; omega
  obtain ⟨Qu, Qv, LR', hdisj_L, hunion_L', hend_rel⟩ := hstep_R
  let L := Qu :: Qv :: (LH' ++ LR')
  have hcov_all : insert s(u, t₃) (insert s(v, w₃) (edgeUnion LH ∪ edgeUnion LR)) = G.edgeSet := by
    rw [hLH_un, hLR_un]; ext e
    induction e using Sym2.ind with | _ a b =>
    simp only [Set.mem_insert_iff, Set.mem_union, Set.mem_ofPred_eq, SimpleGraph.mem_edgeSet]
    constructor
    · rintro (h | h | ⟨h, _⟩ | ⟨h, _⟩)
      · rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hut; exact hut.symm
      · rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hvw; exact hvw.symm
      · exact h
      · exact h
    · intro hab
      by_cases ha : a ∈ S <;> by_cases hb : b ∈ S
      · right; right; left; refine ⟨hab, fun z hz => ?_⟩
        rcases Sym2.mem_iff.mp hz with rfl | rfl; exact ha; exact hb
      · rcases hcross a b hab ha hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
      · rcases hcross b a hab.symm hb ha with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inl Sym2.eq_swap
        · exact Or.inr (Or.inl Sym2.eq_swap)
      · right; right; right; refine ⟨hab, fun z hz => ?_⟩
        rcases Sym2.mem_iff.mp hz with rfl | rfl; exact ha; exact hb
  have hunion_L : edgeUnion L = G.edgeSet := hunion_L'.trans hcov_all
  have hu0 : endCount L u = 0 := by
    have h := hend_rel u
    have hLRu : endCount LR u = 0 := by rw [hLR_end u, dif_neg (not_not.mpr huS)]
    have hut_ne : u ≠ t₃ := hut.ne
    have huw_ne : u ≠ w₃ := fun h1 => hwS (h1 ▸ huS)
    dsimp only [L]
    simp only [eq_self, huv, hut_ne, huw_ne, ↓reduceIte, hPu_ec, hLRu] at h; split_ifs at h <;> omega
  have hv0 : endCount L v = 0 := by
    have h := hend_rel v
    have hLRv : endCount LR v = 0 := by rw [hLR_end v, dif_neg (not_not.mpr hvS)]
    have hvt_ne : v ≠ t₃ := fun h1 => htS (h1 ▸ hvS)
    have hvw_ne : v ≠ w₃ := hvw.ne
    dsimp only [L]
    simp only [eq_self, huv.symm, hvt_ne, hvw_ne, ↓reduceIte, hPv_ec, hLRv] at h; split_ifs at h <;> omega
  have ht3_f : endCount L t₃ = if Odd (G.degree t₃) then 1 else 2 := by
    have h := hend_rel t₃
    have hLHt : endCount LH t₃ = 0 := by rw [hLH_end t₃, dif_neg htS]
    have hLRt : endCount LR t₃ = endCount L_R ⟨t₃, htS⟩ := by rw [hLR_end t₃, dif_pos htS]
    have htu : t₃ ≠ u := hut.ne.symm
    have htv : t₃ ≠ v := fun h1 => htS (h1 ▸ hvS)
    dsimp only [L]
    simp only [eq_self, htu, htv, htw, ↓reduceIte, hLHt, hLRt] at h
    have hdt := hdeg_Sc ⟨t₃, htS⟩; simp only [eq_self, true_or, ↓reduceIte] at hdt
    by_cases htodd : Odd (G.degree t₃)
    · rw [if_pos htodd]
      have hevR : Even ((G.induce Sᶜ).degree ⟨t₃, htS⟩) := by obtain ⟨k, hk⟩ := htodd; exact ⟨k, by omega⟩
      rcases hcl_R.2.2 ⟨t₃, htS⟩ hevR with h0 | h2
      · simp only [htodd, h0, OfNat.zero_ne_ofNat, and_false, ↓reduceIte] at h; split_ifs at h <;> omega
      · simp only [htodd, h2, and_self, ↓reduceIte] at h; split_ifs at h <;> omega
    · rw [if_neg htodd]
      have hevG : Even (G.degree t₃) := Nat.not_odd_iff_even.mp htodd
      have hpos : 0 < G.degree t₃ := by
        rw [← G.card_neighborFinset_eq_degree]
        exact Finset.card_pos.mpr ⟨u, (mem_neighborFinset G t₃ u).mpr hut.symm⟩
      have hoddR : Odd ((G.induce Sᶜ).degree ⟨t₃, htS⟩) := by obtain ⟨k, hk⟩ := hevG; exact ⟨k - 1, by omega⟩
      have h1 := hcl_R.2.1 ⟨t₃, htS⟩ hoddR
      simp only [htodd, false_and, ↓reduceIte] at h; split_ifs at h <;> omega
  have hw3_f : endCount L w₃ = if Odd (G.degree w₃) then 1 else 2 := by
    have h := hend_rel w₃
    have hLHw : endCount LH w₃ = 0 := by rw [hLH_end w₃, dif_neg hwS]
    have hLRw : endCount LR w₃ = endCount L_R ⟨w₃, hwS⟩ := by rw [hLR_end w₃, dif_pos hwS]
    have hwu : w₃ ≠ u := fun h1 => hwS (h1 ▸ huS)
    have hwv : w₃ ≠ v := hvw.ne.symm
    dsimp only [L]
    simp only [eq_self, hwu, hwv, htw.symm, ↓reduceIte, hLHw, hLRw] at h
    have hdw := hdeg_Sc ⟨w₃, hwS⟩; simp only [eq_self, or_true, ↓reduceIte] at hdw
    by_cases hwodd : Odd (G.degree w₃)
    · rw [if_pos hwodd]
      have hevR : Even ((G.induce Sᶜ).degree ⟨w₃, hwS⟩) := by obtain ⟨k, hk⟩ := hwodd; exact ⟨k, by omega⟩
      rcases hcl_R.2.2 ⟨w₃, hwS⟩ hevR with h0 | h2
      · simp only [hwodd, h0, OfNat.zero_ne_ofNat, and_false, ↓reduceIte] at h; split_ifs at h <;> omega
      · simp only [hwodd, h2, and_self, ↓reduceIte] at h; split_ifs at h <;> omega
    · rw [if_neg hwodd]
      have hevG : Even (G.degree w₃) := Nat.not_odd_iff_even.mp hwodd
      have hpos : 0 < G.degree w₃ := by
        rw [← G.card_neighborFinset_eq_degree]
        exact Finset.card_pos.mpr ⟨v, (mem_neighborFinset G w₃ v).mpr hvw.symm⟩
      have hoddR : Odd ((G.induce Sᶜ).degree ⟨w₃, hwS⟩) := by obtain ⟨k, hk⟩ := hevG; exact ⟨k - 1, by omega⟩
      have h1 := hcl_R.2.1 ⟨w₃, hwS⟩ hoddR
      simp only [hwodd, false_and, ↓reduceIte] at h; split_ifs at h <;> omega
  have hoth : ∀ z : V, z ≠ u → z ≠ v → z ≠ t₃ → z ≠ w₃ →
      endCount L z = if hz : z ∈ S then endCount L_H ⟨z, hz⟩ else endCount L_R ⟨z, hz⟩ := by
    intro z hzu hzv hzt hzw
    have h := hend_rel z
    dsimp only [L]
    simp only [hzu, hzv, hzt, hzw, ↓reduceIte, hLH_end z, hLR_end z] at h
    by_cases hzS : z ∈ S
    · simp only [hzS, not_true_eq_false, ↓reduceDIte] at h ⊢; split_ifs at h <;> omega
    · simp only [hzS, not_false_eq_true, ↓reduceDIte] at h ⊢; split_ifs at h <;> omega
  have hcl_L : IsCleanDecomp G L := by
    refine ⟨⟨hdisj_L, hunion_L⟩, ?_, ?_⟩
    · intro z hzodd
      by_cases hzu : z = u
      · rw [hzu] at hzodd; have hd := hdeg_S ⟨u, huS⟩; simp only [eq_self, true_or, ↓reduceIte] at hd
        obtain ⟨k, hk⟩ := hu_oddH; exact absurd (⟨k + 1, by omega⟩ : Even (G.degree u)) (Nat.not_even_iff_odd.mpr hzodd)
      · by_cases hzv : z = v
        · rw [hzv] at hzodd; have hd := hdeg_S ⟨v, hvS⟩; simp only [eq_self, or_true, ↓reduceIte] at hd
          obtain ⟨k, hk⟩ := hv_oddH; exact absurd (⟨k + 1, by omega⟩ : Even (G.degree v)) (Nat.not_even_iff_odd.mpr hzodd)
        · by_cases hzt : z = t₃
          · rw [hzt, ht3_f, if_pos (hzt ▸ hzodd)]
          · by_cases hzw : z = w₃
            · rw [hzw, hw3_f, if_pos (hzw ▸ hzodd)]
            · rw [hoth z hzu hzv hzt hzw]
              by_cases hzS : z ∈ S
              · rw [dif_pos hzS]; have hd := hdeg_S ⟨z, hzS⟩; simp only [hzu, hzv, or_self, ↓reduceIte, Nat.add_zero] at hd
                exact hcl_H.2.1 ⟨z, hzS⟩ (hd.symm ▸ hzodd)
              · rw [dif_neg hzS]; have hd := hdeg_Sc ⟨z, hzS⟩; simp only [hzt, hzw, or_self, ↓reduceIte, Nat.add_zero] at hd
                exact hcl_R.2.1 ⟨z, hzS⟩ (hd.symm ▸ hzodd)
    · intro z hzev
      by_cases hzu : z = u
      · rw [hzu, hu0]; exact Or.inl rfl
      · by_cases hzv : z = v
        · rw [hzv, hv0]; exact Or.inl rfl
        · by_cases hzt : z = t₃
          · rw [hzt, ht3_f, if_neg (Nat.not_odd_iff_even.mpr (hzt ▸ hzev))]; exact Or.inr rfl
          · by_cases hzw : z = w₃
            · rw [hzw, hw3_f, if_neg (Nat.not_odd_iff_even.mpr (hzw ▸ hzev))]; exact Or.inr rfl
            · rw [hoth z hzu hzv hzt hzw]
              by_cases hzS : z ∈ S
              · rw [dif_pos hzS]; have hd := hdeg_S ⟨z, hzS⟩; simp only [hzu, hzv, or_self, ↓reduceIte, Nat.add_zero] at hd
                exact hcl_H.2.2 ⟨z, hzS⟩ (hd.symm ▸ hzev)
              · rw [dif_neg hzS]; have hd := hdeg_Sc ⟨z, hzS⟩; simp only [hzt, hzw, or_self, ↓reduceIte, Nat.add_zero] at hd
                exact hcl_R.2.2 ⟨z, hzS⟩ (hd.symm ▸ hzev)
  exact ⟨L, hcl_L, hu0, hv0, ht3_f, hw3_f, hoth⟩

end Erdos583.C5R2H1Bridge
