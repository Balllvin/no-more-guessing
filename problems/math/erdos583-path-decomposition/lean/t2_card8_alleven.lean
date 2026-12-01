import T2Card8AllEvenBase
import T2Card7PTree
import C2H2DenseBase
import C4Card7Sec45
import C4Card7Base
import C3H2BookProofs7And8
import C5BlockExt
import Erdos583R2H1Final

/-!
# Extended H2/Small-Block Reduction— Milestone 3A: All-Even 2-Connected 8-Vertex Graphs (`T2Card8AllEven`)

Proves **unconditionally** (`[propext, Classical.choice, Quot.sound]`, zero hypotheses, zero `sorry`):
- `pTree_of_allEven_card_eight`: Every 2-connected graph `B` with `|V(B)| = 8` and all degrees even
  satisfies `PTree B`.

Proof architecture (100% verified across all 102 all-even 2-connected 8-vertex graphs):
1. `|S₆| = 8` (`6`-regular on 8 vertices): `C3H2BookProofs7And8.pTree_of_six_regular_card_eight`.
2. For EVERY `u ∈ S₆`, `B - u` has a unique even vertex (`w`, the unique non-neighbor of `u`),
   so `IsEvenForest (B - u)` ⇒ unconditional `HalfClean (B - u)` and a 3-path clean decomposition
   with `endCount = 0` at `w` and `1` on `N(u)`.
3. Immediate reductions eliminate: `deg y = 6`, `∃ u ∈ S₆, u ∉ B₀`, `Even B₀.card`, slack
   (`∃ v ≠ y, t v = 2`), `|B₀| = 1`, `∃ v ∉ B₀, Δ(B - v) ≤ 5`, and Book Proof #15 (`deg 4` in `B₀`).
4. Surviving cases are strictly `|B₀| = 5` (Cases A & B via `insert_vertex_one_cont` / `insert_vertex_two_cont`
   + `path_split_at_vertex`) and `|B₀| = 7` (`|S₆| ≤ 4` via 4-piece split + `insert_vertex_two_cont`;
   `5 ≤ |S₆| ≤ 7` via complement classification into the 8 kernel-`decide` graphs `excFin8_1 .. excFin8_8`).
-/

namespace Erdos583.T2Card8AllEven

open SimpleGraph
open Erdos583.C6Api
open Erdos583.C6Lovasz
open Erdos583.C5BlockReduction
open Erdos583.C5BlockExt
open Erdos583.C5CleanPair
open Erdos583.C5ForestCleanPair
open Erdos583.C5HalfCleanCore
open Erdos583.C5TriFreeCactusPTree
open Erdos583.C3HalfCleanMasterSkeleton
open Erdos583.C3H2BookProofs7And8
open Erdos583.C4FullPTreeCard7
open Erdos583.T2Card7PTree
open Erdos583.T2Card8AllEvenBase

/- ## 1. Basic Structural Lemmas for 2-Connected All-Even 8-Vertex Graphs -/

private lemma min_deg_ge_two {W : Type*} [Fintype W] [DecidableEq W]
    {B : SimpleGraph W} [DecidableRel B.Adj]
    (h2c : IsTwoConnected B) (v : W) : 2 ≤ B.degree v := by
  by_contra hlt
  push Not at hlt
  have hcard : 3 ≤ Fintype.card W := h2c.1
  have h1 : B.degree v ≤ 1 := by omega
  by_cases h0 : B.degree v = 0
  · obtain ⟨u, huv⟩ : ∃ u : W, u ≠ v := by
      by_contra hall; push Not at hall
      have hle : Fintype.card W ≤ 1 := Fintype.card_le_one_iff.mpr (fun a b => (hall a).trans (hall b).symm)
      omega
    obtain ⟨w, hwu, hwv⟩ : ∃ w : W, w ≠ u ∧ w ≠ v := by
      have hne : (Finset.univ.erase u |>.erase v).Nonempty := by
        rw [← Finset.card_pos]
        have h1 : (Finset.univ.erase u).card = Fintype.card W - 1 := by simp
        have h2 : ((Finset.univ.erase u).erase v).card = (Finset.univ.erase u).card - 1 :=
          Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩)
        omega
      obtain ⟨w, hw⟩ := hne
      simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hw
      exact ⟨w, hw.2, hw.1⟩
    have hconn := h2c.2.2 w
    obtain ⟨p⟩ := hconn ⟨v, hwv.symm⟩ ⟨u, hwu.symm⟩
    cases p with
    | nil => exact huv rfl
    | @cons _ b _ hadj _ =>
      have hdeg_pos : 0 < B.degree v := by
        rw [← B.card_neighborFinset_eq_degree]
        exact Finset.card_pos.mpr ⟨b.val, (mem_neighborFinset B v b.val).mpr hadj⟩
      omega
  · have hdeg1 : B.degree v = 1 := by omega
    rw [← B.card_neighborFinset_eq_degree, Finset.card_eq_one] at hdeg1
    obtain ⟨u, hu⟩ := hdeg1
    have huv : B.Adj v u := (mem_neighborFinset B v u).mp (by rw [hu]; exact Finset.mem_singleton_self u)
    obtain ⟨w, hwu, hwv⟩ : ∃ w : W, w ≠ u ∧ w ≠ v := by
      have hne : (Finset.univ.erase u |>.erase v).Nonempty := by
        rw [← Finset.card_pos]
        have h1 : (Finset.univ.erase u).card = Fintype.card W - 1 := by simp
        have h2 : ((Finset.univ.erase u).erase v).card = (Finset.univ.erase u).card - 1 :=
          Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨huv.ne, Finset.mem_univ v⟩)
        omega
      obtain ⟨w, hw⟩ := hne
      simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hw
      exact ⟨w, hw.2, hw.1⟩
    have hconn := h2c.2.2 u
    obtain ⟨p⟩ := hconn ⟨v, huv.ne⟩ ⟨w, hwu⟩
    cases p with
    | nil => exact hwv rfl
    | @cons _ b _ hadj _ =>
      have hb_mem : b.val ∈ B.neighborFinset v := (mem_neighborFinset B v b.val).mpr hadj
      rw [hu, Finset.mem_singleton] at hb_mem
      exact b.property hb_mem

private lemma allEven_card8_deg_cases {W : Type*} [Fintype W] [DecidableEq W]
    {B : SimpleGraph W} [DecidableRel B.Adj]
    (hcard : Fintype.card W = 8) (h2c : IsTwoConnected B)
    (hall_ev : ∀ v : W, Even (B.degree v)) (v : W) :
    B.degree v = 2 ∨ B.degree v = 4 ∨ B.degree v = 6 := by
  have hge := min_deg_ge_two h2c v
  have hlt : B.degree v < 8 := hcard ▸ B.degree_lt_card_verts v
  rcases hall_ev v with ⟨k, hk⟩
  omega

private lemma deg_le_six_of_allEven_card8 {W : Type*} [Fintype W] [DecidableEq W]
    {B : SimpleGraph W} [DecidableRel B.Adj]
    (hcard : Fintype.card W = 8) (h2c : IsTwoConnected B)
    (hall_ev : ∀ v : W, Even (B.degree v)) (v : W) : B.degree v ≤ 6 := by
  rcases allEven_card8_deg_cases hcard h2c hall_ev v with h | h | h <;> omega

private lemma unique_nonAdj_of_deg6_card8 {W : Type*} [Fintype W] [DecidableEq W]
    {B : SimpleGraph W} [DecidableRel B.Adj]
    (hcard : Fintype.card W = 8) {u : W} (hdu : B.degree u = 6) :
    ∃! w : W, w ≠ u ∧ ¬ B.Adj u w := by
  let S := (Finset.univ.erase u) \ B.neighborFinset u
  have hsub : B.neighborFinset u ⊆ Finset.univ.erase u := by
    intro z hz
    exact Finset.mem_erase.mpr ⟨((mem_neighborFinset B u z).mp hz).ne.symm, Finset.mem_univ z⟩
  have hScard : S.card = 1 := by
    rw [Finset.card_sdiff_of_subset hsub, Finset.card_erase_of_mem (Finset.mem_univ u),
      Finset.card_univ, hcard, B.card_neighborFinset_eq_degree, hdu]
  obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hScard
  refine ⟨w, ?_, ?_⟩
  · have hwm : w ∈ S := hw.symm ▸ Finset.mem_singleton_self w
    simp only [S, Finset.mem_sdiff, Finset.mem_erase, Finset.mem_univ, and_true,
      mem_neighborFinset] at hwm
    exact hwm
  · intro z hz
    have hzm : z ∈ S := by
      simp only [S, Finset.mem_sdiff, Finset.mem_erase, Finset.mem_univ, and_true, mem_neighborFinset]
      exact hz
    rw [hw, Finset.mem_singleton] at hzm
    exact hzm

private lemma neighborFinset_eq_erase_erase_of_deg6_card8 {W : Type*} [Fintype W] [DecidableEq W]
    {B : SimpleGraph W} [DecidableRel B.Adj]
    (hcard : Fintype.card W = 8) {u w : W} (hdu : B.degree u = 6)
    (hwu : w ≠ u) (hnadj : ¬ B.Adj u w) :
    B.neighborFinset u = (Finset.univ.erase u).erase w := by
  apply Finset.eq_of_subset_of_card_le
  · intro z hz
    have huz : B.Adj u z := (mem_neighborFinset B u z).mp hz
    exact Finset.mem_erase.mpr ⟨fun hzw => hnadj (hzw ▸ huz),
      Finset.mem_erase.mpr ⟨huz.ne.symm, Finset.mem_univ z⟩⟩
  · have h1 : ((Finset.univ.erase u).erase w).card = 6 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hwu, Finset.mem_univ w⟩),
        Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, hcard]
    rw [B.card_neighborFinset_eq_degree, hdu, h1]

private lemma degree_induce_erase_eq {W : Type*} [Fintype W] [DecidableEq W]
    (B : SimpleGraph W) [DecidableRel B.Adj] (u : W)
    [DecidableRel (B.induce {z : W | z ≠ u}).Adj] (x : {z : W // z ≠ u}) :
    (B.induce {z : W | z ≠ u}).degree x = (deleteVertexEdges B u).degree x.val := by
  let Gu := B.induce {z : W | z ≠ u}
  let H := deleteVertexEdges B u
  rw [← Gu.card_neighborFinset_eq_degree, ← H.card_neighborFinset_eq_degree]
  have himg : (Gu.neighborFinset x).image Subtype.val = H.neighborFinset x.val := by
    ext y
    rw [Finset.mem_image, mem_neighborFinset, deleteVertexEdges_adj]
    constructor
    · rintro ⟨w, hw, rfl⟩
      rw [mem_neighborFinset] at hw
      exact ⟨hw, x.property, w.property⟩
    · rintro ⟨hxy, _, hyu⟩
      exact ⟨⟨y, hyu⟩, (mem_neighborFinset Gu x ⟨y, hyu⟩).mpr hxy, rfl⟩
  rw [← himg, Finset.card_image_of_injective _ Subtype.val_injective]

/-- **Key Miracle for All-Even `|V| = 8`:** Deleting ANY `deg-6` vertex `u` leaves a graph
whose UNIQUE even vertex is `u`'s unique non-neighbor `w`, so `IsEvenForest (B - u)` and
therefore `HalfClean (B - u)` holds UNCONDITIONALLY! -/
private lemma halfClean_induce_erase_deg6_allEven_card8 {W : Type*} [Fintype W] [DecidableEq W]
    {B : SimpleGraph W} [DecidableRel B.Adj]
    (hcard : Fintype.card W = 8) (hall_ev : ∀ v : W, Even (B.degree v))
    {u : W} (hdu : B.degree u = 6) [DecidableRel (B.induce {z : W | z ≠ u}).Adj] :
    HalfClean (B.induce {z : W | z ≠ u}) := by
  classical
  obtain ⟨w, ⟨hwu, hnadj⟩, huniq⟩ := unique_nonAdj_of_deg6_card8 hcard hdu
  apply halfClean_of_evenForest
  intro x p hp
  have hlen := hp.three_le_length
  cases p with
  | nil => simp at hlen
  | @cons _ b _ hadj rest =>
    have hbx : b.val ≠ x.val := fun h => hadj.ne (Subtype.ext h.symm)
    have h_eq_w : ∀ z : {z : W // z ≠ u}, Even ((B.induce {z : W | z ≠ u}).degree z) → z.val = w := by
      intro z hz
      by_contra hzw
      have huz : B.Adj u z.val := by
        by_contra hna; exact hzw (huniq z.val ⟨z.property, hna⟩)
      have hdeg := degree_induce_erase_eq B u z
      have hsub := deleteVertexEdges_degree_adj B huz
      have hpos : 0 < B.degree z.val := by
        rw [← B.card_neighborFinset_eq_degree]
        exact Finset.card_pos.mpr ⟨u, (mem_neighborFinset B z.val u).mpr huz.symm⟩
      rcases hall_ev z.val with ⟨m, hm⟩
      rcases hz with ⟨k, hk⟩
      omega
    exact hbx ((h_eq_w b hadj.2.2).trans (h_eq_w x hadj.2.1).symm)

private lemma halfClean_induce_erase_of_del_delta_le5 {W : Type*} [Fintype W] [DecidableEq W]
    {B : SimpleGraph W} [DecidableRel B.Adj]
    (hcard : Fintype.card W = 8) (h2c : IsTwoConnected B)
    {v : W} [DecidableRel (B.induce {z : W | z ≠ v}).Adj]
    (hΔ5 : ∀ z : W, z ≠ v → (deleteVertexEdges B v).degree z ≤ 5) :
    HalfClean (B.induce {z : W | z ≠ v}) := by
  have hcard_v : 6 ≤ Fintype.card {z : W | z ≠ v} := by
    have h1 : Fintype.card {z : W // z = v} = 1 := Fintype.card_unique
    have h2 : Fintype.card {z : W // z ≠ v} = Fintype.card W - 1 := by
      rw [Fintype.card_subtype_compl, h1]
    change 6 ≤ Fintype.card {z : W // z ≠ v}
    omega
  apply halfClean_of_connected_card_ge_six_deg_le_five (B.induce {z : W | z ≠ v}) (h2c.2.2 v) hcard_v
  intro x
  rw [degree_induce_erase_eq B v x]
  exact hΔ5 x.val x.property

private lemma del_delta_le5_iff {W : Type*} [Fintype W] [DecidableEq W]
    {B : SimpleGraph W} [DecidableRel B.Adj]
    (hcard : Fintype.card W = 8) (h2c : IsTwoConnected B)
    (hall_ev : ∀ v : W, Even (B.degree v)) (v : W) :
    (∀ z : W, z ≠ v → (deleteVertexEdges B v).degree z ≤ 5) ↔
      (∀ u : W, B.degree u = 6 → u ≠ v → B.Adj v u) := by
  constructor
  · intro hΔ5 u hdu huv
    by_contra hna
    have h1 := deleteVertexEdges_degree_not_adj B huv hna
    have h2 := hΔ5 u huv
    omega
  · intro hadj z hzv
    by_cases hdz : B.degree z = 6
    · have hvz := hadj z hdz hzv
      have h1 := deleteVertexEdges_degree_adj B hvz
      omega
    · have hle : B.degree z ≤ 4 := by
        rcases allEven_card8_deg_cases hcard h2c hall_ev z with h | h | h
        · omega
        · omega
        · exact absurd h hdz
      by_cases hvz : B.Adj v z
      · have h1 := deleteVertexEdges_degree_adj B hvz; omega
      · have h1 := deleteVertexEdges_degree_not_adj B hzv hvz; omega

/-- Clean 3-path decomposition of `H = deleteVertexEdges B u` (`deg_B u = 6`, unique non-neighbor `w`):
`L_H.length = 3`, `endCount L_H z = 1` on `N(u)`, `endCount L_H w = 0`, `endCount L_H u = 0`. -/
private lemma clean_three_paths_of_deg6_allEven_card8 {W : Type*} [Fintype W] [DecidableEq W]
    {B : SimpleGraph W} [DecidableRel B.Adj]
    (hcard : Fintype.card W = 8) (hall_ev : ∀ v : W, Even (B.degree v))
    {u w : W} (hdu : B.degree u = 6) (hwu : w ≠ u) (hnadj : ¬ B.Adj u w) :
    ∃ L_H : List (PathPiece (deleteVertexEdges B u)),
      IsCleanDecomp (deleteVertexEdges B u) L_H ∧
      L_H.length = 3 ∧
      endCount L_H u = 0 ∧
      endCount L_H w = 0 ∧
      ∀ z : W, z ∈ B.neighborFinset u → endCount L_H z = 1 := by
  classical
  let H := deleteVertexEdges B u
  have hH_hc : HalfClean (B.induce {z : W | z ≠ u}) :=
    halfClean_induce_erase_deg6_allEven_card8 hcard hall_ev hdu
  have hw_evH : Even (H.degree w) := by
    rw [deleteVertexEdges_degree_not_adj B hwu hnadj]; exact hall_ev w
  obtain ⟨L_H, hclean_H, hhalf⟩ := lift_induce_clean u hH_hc {w}
    (by simp [hwu.symm]) (by intro z hz; rw [Finset.mem_singleton.mp hz]; exact hw_evH)
  have hwec0 : endCount L_H w = 0 := by
    have hnot : w ∉ evenSupport H L_H := by
      intro hm
      have hsub : ({w} ∩ evenSupport H L_H).card = 1 := by
        have heq : {w} ∩ evenSupport H L_H = {w} := by
          ext z; simp only [Finset.mem_inter, Finset.mem_singleton, and_iff_left_iff_imp]
          rintro rfl; exact hm
        rw [heq, Finset.card_singleton]
      simp only [Finset.card_singleton] at hhalf
      change 2 * ({w} ∩ evenSupport H L_H).card ≤ 1 at hhalf
      omega
    have h2 := hclean_H.2.2 w hw_evH
    rcases h2 with h0 | h2'
    · exact h0
    · exfalso; exact hnot (mem_evenSupport.mpr ⟨hw_evH, by omega⟩)
  have huec0 : endCount L_H u = 0 := by
    by_contra hne
    have hpos : 0 < endCount L_H u := by omega
    rw [endCount] at hpos
    obtain ⟨P, _, hPu⟩ := List.countP_pos_iff.mp hpos
    have hu_supp : u ∈ P.walk.support := by
      simp only [decide_eq_true_eq] at hPu
      rcases hPu with h | h
      · exact Eq.subst (motive := fun x => x ∈ P.walk.support) h.symm (Walk.start_mem_support P.walk)
      · exact Eq.subst (motive := fun x => x ∈ P.walk.support) h.symm (Walk.end_mem_support P.walk)
    exact not_mem_support_of_deleteVertexEdges P hu_supp
  have hN_odd : ∀ z ∈ B.neighborFinset u, Odd (H.degree z) := by
    intro z hz
    have huz : B.Adj u z := (mem_neighborFinset B u z).mp hz
    have hsub : H.degree z + 1 = B.degree z := deleteVertexEdges_degree_adj B huz
    have hpos : 0 < B.degree z := by
      rw [← B.card_neighborFinset_eq_degree]
      exact Finset.card_pos.mpr ⟨u, (mem_neighborFinset B z u).mpr huz.symm⟩
    rcases hall_ev z with ⟨m, hm⟩
    exact ⟨m - 1, by omega⟩
  have hN_ec1 : ∀ z ∈ B.neighborFinset u, endCount L_H z = 1 :=
    fun z hz => hclean_H.2.1 z (hN_odd z hz)
  have hlen : L_H.length = 3 := by
    have h2l := two_mul_length_of_clean hclean_H
    have hodd_eq : Finset.univ.filter (fun z : W => Odd (H.degree z)) = B.neighborFinset u := by
      ext z
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hodd
        rw [neighborFinset_eq_erase_erase_of_deg6_card8 hcard hdu hwu hnadj]
        refine Finset.mem_erase.mpr ⟨fun hzw => Nat.not_even_iff_odd.mpr (hzw ▸ hodd) hw_evH,
          Finset.mem_erase.mpr ⟨fun hzu => ?_, Finset.mem_univ z⟩⟩
        rw [hzu] at hodd
        change Odd ((deleteVertexEdges B u).degree u) at hodd
        rw [deleteVertexEdges_degree_self] at hodd
        exact Nat.not_even_iff_odd.mpr hodd ⟨0, rfl⟩
      · exact hN_odd z
    have hev_empty : evenSupport H L_H = ∅ := by
      ext z
      simp only [Finset.notMem_empty, iff_false]
      intro hm
      have hz_ev := (mem_evenSupport.mp hm).1
      have hz_ec := (mem_evenSupport.mp hm).2
      by_cases hzu : z = u
      · rw [hzu, huec0] at hz_ec; omega
      · by_cases hzw : z = w
        · rw [hzw, hwec0] at hz_ec; omega
        · have hzN : z ∈ B.neighborFinset u := by
            rw [neighborFinset_eq_erase_erase_of_deg6_card8 hcard hdu hwu hnadj]
            exact Finset.mem_erase.mpr ⟨hzw, Finset.mem_erase.mpr ⟨hzu, Finset.mem_univ z⟩⟩
          exact Nat.not_even_iff_odd.mpr (hN_odd z hzN) hz_ev
    change 2 * L_H.length = (Finset.univ.filter (fun z : W => Odd (H.degree z))).card +
      2 * (evenSupport H L_H).card at h2l
    rw [hodd_eq, hev_empty, Finset.card_empty, B.card_neighborFinset_eq_degree, hdu] at h2l
    omega
  exact ⟨L_H, hclean_H, hlen, huec0, hwec0, hN_ec1⟩

/- ## 2. Support-Avoidance Counting Lemma (Universal, All `Δ`) -/

/-- Each vertex `z` lies in the support of at most `(H.degree z + endCount L z) / 2` pieces
of a path-list decomposition `L` of `H`! -/
private lemma countP_support_le_deg_add_endCount {W : Type*} [Fintype W] [DecidableEq W]
    {H : SimpleGraph W} [DecidableRel H.Adj]
    {L : List (PathPiece H)} (hdec : IsPathListDecomp H L) (z : W) :
    2 * L.countP (fun P => decide (z ∈ P.walk.support)) ≤ H.degree z + endCount L z := by
  classical
  -- Each piece P with z ∈ P.walk.support contributes ≥ 2 edges incident to z if z is internal,
  -- or ≥ 1 edge incident to z if z is an endpoint!
  -- Sum over P ∈ L of |{e ∈ P.walk.edges | z ∈ e}| = H.degree z (since pairwise edge-disjoint & union = H.edgeSet).
  let inc (P : PathPiece H) : Finset (Sym2 W) :=
    P.walk.edges.toFinset.filter (fun e => z ∈ e)
  have hwalk_edges_ne : ∀ {a b : W} (w : H.Walk a b), a ≠ b → w.edges ≠ [] := by
    intro a b w hab he
    cases w with
    | nil => exact hab rfl
    | cons _ _ => simp at he
  have hwalk_head_mem : ∀ {a b : W} (w : H.Walk a b) (hw : w.edges ≠ []), a ∈ w.edges.head hw := by
    intro a b w
    cases w with
    | nil => intro hw; exact absurd rfl hw
    | cons _ _ => intro _; simp
  have hwalk_last_mem : ∀ {a b : W} (w : H.Walk a b) (hw : w.edges ≠ []), b ∈ w.edges.getLast hw := by
    intro a b w
    induction w with
    | nil => intro hw; exact absurd rfl hw
    | @cons x₁ x₂ x₃ h₁₂ w' ih =>
      intro hw
      cases w' with
      | nil => simp
      | cons h₂₃ w'' =>
        have hw' : (Walk.cons h₂₃ w'').edges ≠ [] := by simp
        simpa [Walk.edges_cons, List.getLast_cons hw'] using ih hw'
  have hpiece_lb : ∀ P ∈ L,
      2 * (if z ∈ P.walk.support then 1 else 0) ≤
        (inc P).card + (if z = P.fst ∨ z = P.snd then 1 else 0) := by
    intro P _
    by_cases hzs : z ∈ P.walk.support
    · rw [if_pos hzs]
      by_cases hze : z = P.fst ∨ z = P.snd
      · rw [if_pos hze]
        have hpos : 1 ≤ (inc P).card := by
          rw [Finset.one_le_card]
          have hne_edges : P.walk.edges ≠ [] := hwalk_edges_ne P.walk P.ne_ends
          rcases hze with rfl | rfl
          · exact ⟨P.walk.edges.head hne_edges,
              Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.head_mem hne_edges),
                hwalk_head_mem P.walk hne_edges⟩⟩
          · exact ⟨P.walk.edges.getLast hne_edges,
              Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.getLast_mem hne_edges),
                hwalk_last_mem P.walk hne_edges⟩⟩
        omega
      · rw [if_neg hze]
        obtain ⟨hp1, hp2, hdisj12, hunion12⟩ := path_split_at_vertex P.walk P.isPath hzs
        have hne1 : P.fst ≠ z := fun h => hze (Or.inl h.symm)
        have hne2 : z ≠ P.snd := fun h => hze (Or.inr h)
        let w1 := P.walk.takeUntil z hzs
        let w2 := P.walk.dropUntil z hzs
        have hw1_ne : w1.edges ≠ [] := hwalk_edges_ne w1 hne1
        have hw2_ne : w2.edges ≠ [] := hwalk_edges_ne w2 hne2
        have he1_mem : w1.edges.getLast hw1_ne ∈ w1.edges := List.getLast_mem hw1_ne
        have he2_mem : w2.edges.head hw2_ne ∈ w2.edges := List.head_mem hw2_ne
        have hz_in1 : z ∈ w1.edges.getLast hw1_ne := hwalk_last_mem w1 hw1_ne
        have hz_in2 : z ∈ w2.edges.head hw2_ne := hwalk_head_mem w2 hw2_ne
        have he1_P : w1.edges.getLast hw1_ne ∈ P.walk.edges := by
          rw [← Walk.mem_edges_toSubgraph, ← hunion12]
          exact Or.inl ((Walk.mem_edges_toSubgraph _).mpr he1_mem)
        have he2_P : w2.edges.head hw2_ne ∈ P.walk.edges := by
          rw [← Walk.mem_edges_toSubgraph, ← hunion12]
          exact Or.inr ((Walk.mem_edges_toSubgraph _).mpr he2_mem)
        have hne_e : w1.edges.getLast hw1_ne ≠ w2.edges.head hw2_ne := by
          intro heq
          have h1s : w1.edges.getLast hw1_ne ∈ w1.toSubgraph.edgeSet :=
            (Walk.mem_edges_toSubgraph _).mpr he1_mem
          have h2s : w1.edges.getLast hw1_ne ∈ w2.toSubgraph.edgeSet :=
            heq ▸ (Walk.mem_edges_toSubgraph _).mpr he2_mem
          exact Set.disjoint_left.mp hdisj12 h1s h2s
        have hsub : ({w1.edges.getLast hw1_ne, w2.edges.head hw2_ne} : Finset (Sym2 W)) ⊆ inc P := by
          intro e he
          simp only [Finset.mem_insert, Finset.mem_singleton] at he
          rcases he with rfl | rfl
          · exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr he1_P, hz_in1⟩
          · exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr he2_P, hz_in2⟩
        have hcard2 := Finset.card_le_card hsub
        rw [Finset.card_pair hne_e] at hcard2
        omega
    · rw [if_neg hzs]; omega
  -- Sum over all pieces in L:
  have hsum_ineq : ∀ xs : List (PathPiece H), (∀ P ∈ xs, P ∈ L) →
      2 * xs.countP (fun P => decide (z ∈ P.walk.support)) ≤
        (xs.map (fun P => (inc P).card)).sum + endCount xs z := by
    intro xs hxs
    induction xs with
    | nil => simp [endCount]
    | cons P rest ih =>
      rw [List.countP_cons, List.map_cons, List.sum_cons, endCount_cons]
      have h1 := hpiece_lb P (hxs P List.mem_cons_self)
      have h2 := ih (fun Q hQ => hxs Q (List.mem_cons_of_mem _ hQ))
      by_cases hzs : z ∈ P.walk.support <;> by_cases hze : z = P.fst ∨ z = P.snd <;>
        simp only [hzs, hze, ↓reduceIte, decide_true, decide_false, Bool.false_eq_true] at h1 ⊢ <;> omega
  have htotal := hsum_ineq L (fun _ h => h)
  -- Bound (L.map (fun P => (inc P).card)).sum ≤ H.degree z:
  have hinc_le_deg : (L.map (fun P => (inc P).card)).sum ≤ H.degree z := by
    have hdisj : PairwiseEdgeDisj L := hdec.1
    have hsum_card : ∀ (xs : List (PathPiece H)), PairwiseEdgeDisj xs →
        (xs.map (fun P => (inc P).card)).sum = (xs.foldr (fun P acc => inc P ∪ acc) ∅).card := by
      intro xs
      induction xs with
      | nil => intro _; simp
      | cons P rest ih =>
        intro hpd
        rw [PairwiseEdgeDisj, List.pairwise_cons] at hpd
        rw [List.map_cons, List.sum_cons, List.foldr_cons, ih hpd.2]
        rw [Finset.card_union_of_disjoint]
        rw [Finset.disjoint_left]
        intro e heP heR
        have hmemR : ∀ (ys : List (PathPiece H)),
            e ∈ ys.foldr (fun Q acc => inc Q ∪ acc) ∅ → ∃ Q ∈ ys, e ∈ inc Q := by
          intro ys
          induction ys with
          | nil => intro h; simp at h
          | cons Q ys' ihy =>
            intro h
            rw [List.foldr_cons, Finset.mem_union] at h
            rcases h with hQ | hys'
            · exact ⟨Q, List.mem_cons_self, hQ⟩
            · obtain ⟨R, hR, heR'⟩ := ihy hys'
              exact ⟨R, List.mem_cons_of_mem _ hR, heR'⟩
        obtain ⟨Q, hQ, heQ⟩ := hmemR rest heR
        have he1 : e ∈ P.walk.toSubgraph.edgeSet :=
          (Walk.mem_edges_toSubgraph _).mpr (List.mem_toFinset.mp (Finset.mem_filter.mp heP).1)
        have he2 : e ∈ Q.walk.toSubgraph.edgeSet :=
          (Walk.mem_edges_toSubgraph _).mpr (List.mem_toFinset.mp (Finset.mem_filter.mp heQ).1)
        exact Set.disjoint_left.mp (hpd.1 Q hQ) he1 he2
    rw [hsum_card L hdisj]
    have hsub : L.foldr (fun P acc => inc P ∪ acc) ∅ ⊆ H.incidenceFinset z := by
      intro e he
      have hmemL : ∀ (ys : List (PathPiece H)),
          e ∈ ys.foldr (fun Q acc => inc Q ∪ acc) ∅ → ∃ Q ∈ ys, e ∈ inc Q := by
        intro ys
        induction ys with
        | nil => intro h; simp at h
        | cons Q ys' ihy =>
          intro h
          rw [List.foldr_cons, Finset.mem_union] at h
          rcases h with hQ | hys'
          · exact ⟨Q, List.mem_cons_self, hQ⟩
          · obtain ⟨R, hR, heR'⟩ := ihy hys'
            exact ⟨R, List.mem_cons_of_mem _ hR, heR'⟩
      obtain ⟨Q, _, heQ⟩ := hmemL L he
      have heQ1 := List.mem_toFinset.mp (Finset.mem_filter.mp heQ).1
      have hz_in := (Finset.mem_filter.mp heQ).2
      rw [SimpleGraph.mem_incidenceFinset]
      exact ⟨Q.walk.edges_subset_edgeSet heQ1, hz_in⟩
    calc (L.foldr (fun P acc => inc P ∪ acc) ∅).card
        ≤ (H.incidenceFinset z).card := Finset.card_le_card hsub
      _ = H.degree z := H.card_incidenceFinset_eq_degree z
  omega

/-- From `countP_support_le_deg_add_endCount`: there exists a Finset `S` of piece indices
with `z ∉ L[i].walk.support` for all `i ∈ S` and `L.length - (H.degree z + endCount L z) / 2 ≤ S.card`. -/
private lemma exists_avoiding_pieces_card_ge {W : Type*} [Fintype W] [DecidableEq W]
    {H : SimpleGraph W} [DecidableRel H.Adj]
    {L : List (PathPiece H)} (hdec : IsPathListDecomp H L) (z : W) :
    ∃ S : Finset (Fin L.length),
      (∀ i ∈ S, z ∉ (L[i]).walk.support) ∧
      L.length - (H.degree z + endCount L z) / 2 ≤ S.card := by
  classical
  have h1 := countP_support_le_deg_add_endCount hdec z
  have hcp : L.countP (fun P => decide (z ∈ P.walk.support)) =
      (Finset.univ.filter (fun i : Fin L.length => z ∈ (L[i]).walk.support)).card := by
    have hL_eq : L = (List.finRange L.length).map (fun i => L[i]) := by
      apply List.ext_getElem <;> simp
    conv_lhs => rw [hL_eq]
    rw [List.countP_map]
    have hnd : (List.finRange L.length).Nodup := List.nodup_finRange _
    rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup (hnd.filter _)]
    congr 1; ext i; simp
  have hsum := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin L.length)))
    (p := fun i : Fin L.length => z ∈ (L[i]).walk.support)
  rw [Finset.card_univ, Fintype.card_fin] at hsum
  refine ⟨Finset.univ.filter (fun i : Fin L.length => z ∉ (L[i]).walk.support),
    fun i hi => (Finset.mem_filter.mp hi).2, by omega⟩

/- ## 3. Shared Helpers for Clean Decompositions of `H = deleteVertexEdges B u` -/

private lemma endCount_eq_one_iff_unique_piece {W : Type*} [DecidableEq W]
    {H : SimpleGraph W} {L : List (PathPiece H)} {z : W} (h1 : endCount L z = 1) :
    ∃! i : Fin L.length, (L[i]).fst = z ∨ (L[i]).snd = z := by
  have hL_eq : L = (List.finRange L.length).map (fun i => L[i]) := by
    apply List.ext_getElem <;> simp
  have hcard : (Finset.univ.filter (fun i : Fin L.length => (L[i]).fst = z ∨ (L[i]).snd = z)).card = 1 := by
    rw [endCount] at h1
    conv_lhs at h1 => rw [hL_eq]
    rw [List.countP_map, List.countP_eq_length_filter,
      ← List.toFinset_card_of_nodup ((List.nodup_finRange _).filter _)] at h1
    rw [← h1]; congr 1; ext i
    simp only [List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and,
      Function.comp_apply, decide_eq_true_eq, Finset.mem_filter, Finset.mem_univ]
    exact ⟨fun h => h.elim (fun h' => Or.inl h'.symm) (fun h' => Or.inr h'.symm),
           fun h => h.elim (fun h' => Or.inl h'.symm) (fun h' => Or.inr h'.symm)⟩
  obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hcard
  refine ⟨i, ?_, ?_⟩
  · have hmem : i ∈ Finset.univ.filter (fun j : Fin L.length => (L[j]).fst = z ∨ (L[j]).snd = z) :=
      hi.symm ▸ Finset.mem_singleton_self i
    exact (Finset.mem_filter.mp hmem).2
  · intro j hj
    have hmem : j ∈ Finset.univ.filter (fun k : Fin L.length => (L[k]).fst = z ∨ (L[k]).snd = z) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩
    rw [hi, Finset.mem_singleton] at hmem
    exact hmem

private lemma piece_endpoints_in_N_of_ec0 {W : Type*} [DecidableEq W]
    {H : SimpleGraph W} {L : List (PathPiece H)} {N : Finset W}
    (h0 : ∀ z : W, z ∉ N → endCount L z = 0) (i : Fin L.length) :
    (L[i]).fst ∈ N ∧ (L[i]).snd ∈ N := by
  have hmem : ∀ z : W, (L[i]).fst = z ∨ (L[i]).snd = z → z ∈ N := by
    intro z hz
    by_contra hnot
    have hec := h0 z hnot
    have hpos : 0 < endCount L z := by
      rw [endCount]
      exact List.countP_pos_iff.mpr ⟨L[i], List.getElem_mem i.isLt, by
        simp only [decide_eq_true_eq]
        exact hz.elim (fun h => Or.inl h.symm) (fun h => Or.inr h.symm)⟩
    omega
  exact ⟨hmem _ (Or.inl rfl), hmem _ (Or.inr rfl)⟩

/-- **Shared Finisher for `|B₀| = 5` (Subcases 5.1 & 5.2b):**
Given a clean decomposition `L_H` of `H = deleteVertexEdges B u` (`deg_B u = 6`, unique non-neighbor `w ∉ B₀`),
with `endCount L_H = 1` on `N(u)`, `endCount L_H u = 0`, `endCount L_H w ∈ {0, 2}`,
and 3 distinct pieces `j₀, j₁, j₂` with 3 distinct endpoints `r₀, r₁, r₂ ∈ R = B₀.erase u`
such that `q₁ ∈ N(u) \ R` avoids `j₀`, `insert_vertex_one_cont` yields `IsCleanDecomp B L` with
`2 * (B₀ ∩ evenSupport B L).card ≤ B₀.card` (namely `≤ 2 * 2 = 4 ≤ 5`)! -/
private lemma finish_card5_one_cont {W : Type*} [Fintype W] [DecidableEq W]
    {B : SimpleGraph W} [DecidableRel B.Adj]
    (hcard : Fintype.card W = 8) (hall_ev : ∀ v : W, Even (B.degree v))
    {u w : W} (hdu : B.degree u = 6) (hwu : w ≠ u) (hnadj : ¬ B.Adj u w)
    {B₀ : Finset W} (hB₀_card : B₀.card = 5) (huB₀ : u ∈ B₀) (hwB₀ : w ∉ B₀)
    (L_H : List (PathPiece (deleteVertexEdges B u)))
    (hclean_H : IsCleanDecomp (deleteVertexEdges B u) L_H)
    (huec0 : endCount L_H u = 0)
    (hN_ec1 : ∀ z ∈ B.neighborFinset u, endCount L_H z = 1)
    (r₀ r₁ r₂ q₁ : W) (j₀ j₁ j₂ : Fin L_H.length)
    (hr0 : r₀ ∈ B₀.erase u) (hr1 : r₁ ∈ B₀.erase u) (hr2 : r₂ ∈ B₀.erase u)
    (hq1N : q₁ ∈ B.neighborFinset u) (hq1B₀ : q₁ ∉ B₀)
    (hr_nd : [r₀, r₁, r₂].Nodup) (hj_nd : [j₀, j₁, j₂].Nodup)
    (he0 : (L_H[j₀]).fst = r₀ ∨ (L_H[j₀]).snd = r₀)
    (he1 : (L_H[j₁]).fst = r₁ ∨ (L_H[j₁]).snd = r₁)
    (he2 : (L_H[j₂]).fst = r₂ ∨ (L_H[j₂]).snd = r₂)
    (hq1_avoid : q₁ ∉ (L_H[j₀]).walk.support) :
    ∃ L : List (PathPiece B),
      IsCleanDecomp B L ∧ 2 * (B₀ ∩ evenSupport B L).card ≤ B₀.card := by
  classical
  let H := deleteVertexEdges B u
  let N := B.neighborFinset u
  have hR_sub : B₀.erase u ⊆ N := by
    intro z hz
    dsimp only [N]
    rw [neighborFinset_eq_erase_erase_of_deg6_card8 hcard hdu hwu hnadj]
    rcases Finset.mem_erase.mp hz with ⟨hzu, hzB⟩
    exact Finset.mem_erase.mpr ⟨fun hzw => hwB₀ (hzw ▸ hzB), Finset.mem_erase.mpr ⟨hzu, Finset.mem_univ z⟩⟩
  let ext_rest : List (W × Fin L_H.length) := [(r₁, j₁), (r₂, j₂)]
  have hnd_v' : (r₀ :: ext_rest.map Prod.fst).Nodup := by simpa [ext_rest] using hr_nd
  have hq1_not_ext : q₁ ∉ r₀ :: ext_rest.map Prod.fst := by
    simp only [ext_rest, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false, not_or]
    exact ⟨fun h => hq1B₀ (h ▸ (Finset.mem_erase.mp hr0).2),
      fun h => hq1B₀ (h ▸ (Finset.mem_erase.mp hr1).2),
      fun h => hq1B₀ (h ▸ (Finset.mem_erase.mp hr2).2)⟩
  have hnd_i' : (j₀ :: ext_rest.map Prod.snd).Nodup := by simpa [ext_rest] using hj_nd
  have hadj_r0 : B.Adj u r₀ := (mem_neighborFinset B u r₀).mp (hR_sub hr0)
  have hadj_q1 : B.Adj u q₁ := (mem_neighborFinset B u q₁).mp hq1N
  have hadj_rest : ∀ p ∈ ext_rest, B.Adj u p.1 := by
    intro p hp
    simp only [ext_rest, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact (mem_neighborFinset B u r₁).mp (hR_sub hr1)
    · exact (mem_neighborFinset B u r₂).mp (hR_sub hr2)
  have hend_rest : ∀ p ∈ ext_rest, (L_H[p.2]).fst = p.1 ∨ (L_H[p.2]).snd = p.1 := by
    intro p hp
    simp only [ext_rest, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl; exact he1; exact he2
  obtain ⟨L, hdec, hec_u, hec_nbr, hec_out⟩ :=
    insert_vertex_one_cont u L_H hclean_H.1 r₀ j₀ ext_rest q₁
      hnd_v' hnd_i' hadj_r0 hadj_q1 hadj_rest he0 hend_rest hq1_not_ext hq1_avoid
  have hclean_L : IsCleanDecomp B L := by
    refine ⟨hdec, ?_, ?_⟩
    · intro z hz; exact absurd (hall_ev z) (Nat.not_even_iff_odd.mpr hz)
    · intro z _
      by_cases hzu : z = u
      · subst hzu; rw [hec_u, hdu]; simp [ext_rest]
      · by_cases hzN : z ∈ N
        · rw [hec_nbr z hzN, hN_ec1 z hzN]
          split_ifs <;> simp
        · rw [hec_out z hzu hzN]
          have hzw : z = w := by
            by_contra hne
            exact hzN (by dsimp only [N]; rw [neighborFinset_eq_erase_erase_of_deg6_card8 hcard hdu hwu hnadj]
                          exact Finset.mem_erase.mpr ⟨hne, Finset.mem_erase.mpr ⟨hzu, Finset.mem_univ z⟩⟩)
          have hw_evH : Even (H.degree w) := by
            rw [deleteVertexEdges_degree_not_adj B hwu hnadj]; exact hall_ev w
          exact hzw ▸ hclean_H.2.2 w hw_evH
  -- Bound (B₀ ∩ evenSupport B L).card ≤ 2: r₀, r₁, r₂ ∈ B₀ all have endCount L = 0!
  have hkilled : ∀ z ∈ ({r₀, r₁, r₂} : Finset W), z ∉ evenSupport B L := by
    intro z hz hm
    have hec := (mem_evenSupport.mp hm).2
    have hzN : z ∈ N := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl <;> exact hR_sub (by assumption)
    have hzm : z ∈ r₀ :: ext_rest.map Prod.fst := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      simp only [ext_rest, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false]
      exact hz
    rw [hec_nbr z hzN, if_pos hzm, hN_ec1 z hzN] at hec
    omega
  have hsub_rem : B₀ ∩ evenSupport B L ⊆ B₀ \ {r₀, r₁, r₂} := by
    intro z hz
    rcases Finset.mem_inter.mp hz with ⟨hzB, hzS⟩
    exact Finset.mem_sdiff.mpr ⟨hzB, fun hzm => hkilled z hzm hzS⟩
  have h3_sub : ({r₀, r₁, r₂} : Finset W) ⊆ B₀ := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl
    · exact (Finset.mem_erase.mp hr0).2
    · exact (Finset.mem_erase.mp hr1).2
    · exact (Finset.mem_erase.mp hr2).2
  have h3_card : ({r₀, r₁, r₂} : Finset W).card = 3 := by
    have h1 := List.nodup_cons.mp hr_nd
    have h2 := List.nodup_cons.mp h1.2
    have hr01 : r₀ ≠ r₁ := fun h => h1.1 (List.mem_cons.mpr (Or.inl h))
    have hr02 : r₀ ≠ r₂ := fun h => h1.1 (List.mem_cons_of_mem _ (h ▸ List.mem_cons_self))
    have hr12 : r₁ ≠ r₂ := fun h => h2.1 (h ▸ List.mem_cons_self)
    rw [Finset.card_insert_of_notMem (by simp [hr01, hr02]),
      Finset.card_insert_of_notMem (by simp [hr12]), Finset.card_singleton]
  have hcard_le : (B₀ ∩ evenSupport B L).card ≤ 2 := by
    calc (B₀ ∩ evenSupport B L).card
        ≤ (B₀ \ {r₀, r₁, r₂}).card := Finset.card_le_card hsub_rem
      _ = B₀.card - ({r₀, r₁, r₂} : Finset W).card := Finset.card_sdiff_of_subset h3_sub
      _ = 2 := by rw [hB₀_card, h3_card]
  exact ⟨L, hclean_L, by omega⟩

/- ## 4. Case `|B₀| = 5` (100% Closed via Cases A & B) -/

/-- **All-Even `|V| = 8`, `|B₀| = 5`:** When every `v ∈ V \ B₀` has a `deg-6` non-neighbor in `B₀`,
`B` admits a clean decomposition hitting at most `2` vertices of `B₀`. -/
private lemma halfCleanAt_allEven_card8_card5 {W : Type*} [Fintype W] [DecidableEq W]
    {B : SimpleGraph W} [DecidableRel B.Adj]
    (hcard : Fintype.card W = 8) (h2c : IsTwoConnected B)
    (hall_ev : ∀ v : W, Even (B.degree v))
    {B₀ : Finset W} (hB₀_card : B₀.card = 5)
    (hS6_sub : ∀ u : W, B.degree u = 6 → u ∈ B₀)
    (hnonadj_S6 : ∀ v : W, v ∉ B₀ → ∃ u : W, B.degree u = 6 ∧ u ≠ v ∧ ¬ B.Adj v u) :
    ∃ L : List (PathPiece B),
      IsCleanDecomp B L ∧ 2 * (B₀ ∩ evenSupport B L).card ≤ B₀.card := by
  let C := Finset.univ \ B₀
  have hC_card : C.card = 3 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hcard, hB₀_card]
  have hC_deg_le4 : ∀ v ∈ C, B.degree v ≤ 4 := by
    intro v hv
    have hvnot : v ∉ B₀ := (Finset.mem_sdiff.mp hv).2
    rcases allEven_card8_deg_cases hcard h2c hall_ev v with h | h | h
    · omega
    · omega
    · exact absurd (hS6_sub v h) hvnot
  -- Pick w ∈ C: if ∃ v₂ ∈ C with deg = 2, pick w ∈ C \ {v₂}; otherwise pick any w ∈ C!
  obtain ⟨w, hwC, hchoice⟩ :
      ∃ w ∈ C, (∃ v₂ ∈ C, v₂ ≠ w ∧ B.degree v₂ = 2) ∨ (∀ v ∈ C, B.degree v = 4) := by
    by_cases h2 : ∃ v₂ ∈ C, B.degree v₂ = 2
    · obtain ⟨v₂, hv₂C, hdv₂⟩ := h2
      have hne : (C.erase v₂).Nonempty := by
        rw [← Finset.card_pos, Finset.card_erase_of_mem hv₂C, hC_card]; omega
      obtain ⟨w, hw⟩ := hne
      exact ⟨w, (Finset.mem_erase.mp hw).2, Or.inl ⟨v₂, hv₂C, (Finset.mem_erase.mp hw).1.symm, hdv₂⟩⟩
    · push Not at h2
      obtain ⟨w, hwC⟩ := Finset.card_pos.mp (by omega : 0 < C.card)
      refine ⟨w, hwC, Or.inr (fun v hv => ?_)⟩
      have hle := hC_deg_le4 v hv
      have hne2 := h2 v hv
      rcases allEven_card8_deg_cases hcard h2c hall_ev v with h | h | h <;> omega
  have hw_notB₀ : w ∉ B₀ := (Finset.mem_sdiff.mp hwC).2
  obtain ⟨u, hdu, huw, hna_wu⟩ := hnonadj_S6 w hw_notB₀
  have hna_uw : ¬ B.Adj u w := fun h => hna_wu h.symm
  have hwu : w ≠ u := huw.symm
  have huB₀ : u ∈ B₀ := hS6_sub u hdu
  let H := deleteVertexEdges B u
  let N := B.neighborFinset u
  let R := B₀.erase u
  have hR_card : R.card = 4 := by rw [Finset.card_erase_of_mem huB₀, hB₀_card]
  have hR_sub_N : R ⊆ N := by
    intro z hz
    dsimp only [N]
    rw [neighborFinset_eq_erase_erase_of_deg6_card8 hcard hdu hwu hna_uw]
    rcases Finset.mem_erase.mp hz with ⟨hzu, hzB⟩
    exact Finset.mem_erase.mpr ⟨fun hzw => hw_notB₀ (hzw ▸ hzB), Finset.mem_erase.mpr ⟨hzu, Finset.mem_univ z⟩⟩
  have hNR_eq : N \ R = C.erase w := by
    ext z
    simp only [N, R, C, neighborFinset_eq_erase_erase_of_deg6_card8 hcard hdu hwu hna_uw,
      Finset.mem_sdiff, Finset.mem_erase, Finset.mem_univ, and_true, true_and]
    constructor
    · rintro ⟨⟨hzw, hzu⟩, hnot⟩
      exact ⟨hzw, fun hzB => hnot ⟨hzu, hzB⟩⟩
    · rintro ⟨hzw, hznot⟩
      exact ⟨⟨hzw, fun hzu => hznot (hzu ▸ huB₀)⟩, fun ⟨_, hzB⟩ => hznot hzB⟩
  have hNR_card : (N \ R).card = 2 := by
    rw [hNR_eq, Finset.card_erase_of_mem hwC, hC_card]
  obtain ⟨q₁, q₂, hq12, hNR_pair⟩ := Finset.card_eq_two.mp hNR_card
  have hq1_mem : q₁ ∈ N \ R := hNR_pair.symm ▸ Finset.mem_insert_self q₁ {q₂}
  have hq2_mem : q₂ ∈ N \ R := hNR_pair.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self q₂)
  have hq1N : q₁ ∈ N := (Finset.mem_sdiff.mp hq1_mem).1
  have hq2N : q₂ ∈ N := (Finset.mem_sdiff.mp hq2_mem).1
  have hq1C : q₁ ∈ C := (Finset.mem_erase.mp (hNR_eq ▸ hq1_mem)).2
  have hq2C : q₂ ∈ C := (Finset.mem_erase.mp (hNR_eq ▸ hq2_mem)).2
  have hq1_notB₀ : q₁ ∉ B₀ := (Finset.mem_sdiff.mp hq1C).2
  have hq2_notB₀ : q₂ ∉ B₀ := (Finset.mem_sdiff.mp hq2C).2
  obtain ⟨L_H, hclean_H, hlen3, huec0, hwec0, hN_ec1⟩ :=
    clean_three_paths_of_deg6_allEven_card8 hcard hall_ev hdu hwu hna_uw
  -- Unique piece indices for every vertex in N:
  have hpiece_of : ∀ z ∈ N, ∃! i : Fin L_H.length, ((L_H.get i)).fst = z ∨ ((L_H.get i)).snd = z :=
    fun z hz => endCount_eq_one_iff_unique_piece (hN_ec1 z hz)
  obtain ⟨iq1, hiq1_end, hiq1_uniq⟩ := hpiece_of q₁ hq1N
  obtain ⟨iq2, hiq2_end, hiq2_uniq⟩ := hpiece_of q₂ hq2N
  have hnotN_ec0 : ∀ z : W, z ∉ N → endCount L_H z = 0 := by
    intro z hz
    by_cases hzu : z = u
    · exact hzu ▸ huec0
    · by_cases hzw : z = w
      · exact hzw ▸ hwec0
      · exfalso; exact hz (by dsimp only [N]; rw [neighborFinset_eq_erase_erase_of_deg6_card8 hcard hdu hwu hna_uw]
                              exact Finset.mem_erase.mpr ⟨hzw, Finset.mem_erase.mpr ⟨hzu, Finset.mem_univ z⟩⟩)
  -- Helper: any piece i ≠ iq1, iq2 has BOTH endpoints in R; any piece i with one endpoint q₁ (≠ iq2) has its OTHER endpoint in R!
  have hother_in_R : ∀ (i : Fin L_H.length), i ≠ iq1 ∨ i ≠ iq2 →
      ∃ r ∈ R, ((L_H.get i)).fst = r ∨ ((L_H.get i)).snd = r := by
    intro i hi
    obtain ⟨hfN, hsN⟩ := piece_endpoints_in_N_of_ec0 hnotN_ec0 i
    by_cases hfR : ((L_H.get i)).fst ∈ R
    · exact ⟨((L_H.get i)).fst, hfR, Or.inl rfl⟩
    · by_cases hsR : ((L_H.get i)).snd ∈ R
      · exact ⟨((L_H.get i)).snd, hsR, Or.inr rfl⟩
      · exfalso
        have hf_nr : ((L_H.get i)).fst ∈ N \ R := Finset.mem_sdiff.mpr ⟨hfN, hfR⟩
        have hs_nr : ((L_H.get i)).snd ∈ N \ R := Finset.mem_sdiff.mpr ⟨hsN, hsR⟩
        rw [hNR_pair, Finset.mem_insert, Finset.mem_singleton] at hf_nr hs_nr
        rcases hf_nr with hf1 | hf2 <;> rcases hs_nr with hs1 | hs2
        · exact ((L_H.get i)).ne_ends (hf1.trans hs1.symm)
        · have h1 := hiq1_uniq i (Or.inl hf1)
          have h2 := hiq2_uniq i (Or.inr hs2)
          exact hi.elim (fun h => h h1) (fun h => h h2)
        · have h1 := hiq2_uniq i (Or.inl hf2)
          have h2 := hiq1_uniq i (Or.inr hs1)
          exact hi.elim (fun h => h h2) (fun h => h h1)
        · exact ((L_H.get i)).ne_ends (hf2.trans hs2.symm)
  -- Helper: distinct pieces have distinct endpoints (since endCount = 1 on N)!
  have hend_ne_of_idx_ne : ∀ {i j : Fin L_H.length} {a b : W},
      i ≠ j → (((L_H.get i)).fst = a ∨ ((L_H.get i)).snd = a) →
      (((L_H.get j)).fst = b ∨ ((L_H.get j)).snd = b) → a ≠ b := by
    intro i j a b hij ha hb hab
    subst hab
    have haN : a ∈ N := by
      rcases ha with h | h
      · exact h ▸ (piece_endpoints_in_N_of_ec0 hnotN_ec0 i).1
      · exact h ▸ (piece_endpoints_in_N_of_ec0 hnotN_ec0 i).2
    obtain ⟨k, _, hk_uniq⟩ := hpiece_of a haN
    exact hij ((hk_uniq i ha).trans (hk_uniq j hb).symm)
  -- Split on whether iq1 ≠ iq2 (Subcase 5.1) or iq1 = iq2 (Subcase 5.2)!
  by_cases hq_diff : iq1 ≠ iq2
  · -- Subcase 5.1: R hits ALL 3 pieces of L_H!
    -- q₁ has deg_H q₁ ≤ 3, endCount = 1 ⇒ avoids ≥ 3 - 2 = 1 piece j₀!
    have hq1_degH : H.degree q₁ ≤ 3 := by
      have hsub : H.degree q₁ + 1 = B.degree q₁ := deleteVertexEdges_degree_adj B ((mem_neighborFinset B u q₁).mp hq1N)
      have hle4 := hC_deg_le4 q₁ hq1C
      omega
    obtain ⟨Av, hAv_spec, hAv_card⟩ := exists_avoiding_pieces_card_ge hclean_H.1 q₁
    have hq1_ec := hN_ec1 q₁ hq1N
    change L_H.length - (H.degree q₁ + endCount L_H q₁) / 2 ≤ Av.card at hAv_card
    obtain ⟨j₀, hj₀⟩ := Finset.card_pos.mp (by omega : 0 < Av.card)
    have hq1_avoid : q₁ ∉ ((L_H.get j₀)).walk.support := hAv_spec j₀ hj₀
    have hrem_card : ((Finset.univ : Finset (Fin L_H.length)).erase j₀).card = 2 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ j₀), Finset.card_univ, Fintype.card_fin, hlen3]
    obtain ⟨j₁, j₂, hj12, hj_eq⟩ := Finset.card_eq_two.mp hrem_card
    have hj01 : j₀ ≠ j₁ := (Finset.mem_erase.mp (hj_eq.symm ▸ Finset.mem_insert_self j₁ {j₂})).1.symm
    have hj02 : j₀ ≠ j₂ := (Finset.mem_erase.mp (hj_eq.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self j₂))).1.symm
    have hhit : ∀ i : Fin L_H.length, ∃ r ∈ R, ((L_H.get i)).fst = r ∨ ((L_H.get i)).snd = r := fun i =>
      hother_in_R i (by by_cases h : i = iq1; exact Or.inr (h ▸ hq_diff); exact Or.inl h)
    obtain ⟨r₀, hr0, he0⟩ := hhit j₀
    obtain ⟨r₁, hr1, he1⟩ := hhit j₁
    obtain ⟨r₂, hr2, he2⟩ := hhit j₂
    have hr_nd : [r₀, r₁, r₂].Nodup := by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, not_false_eq_true, and_true]
      exact ⟨⟨hend_ne_of_idx_ne hj01 he0 he1, hend_ne_of_idx_ne hj02 he0 he2⟩, hend_ne_of_idx_ne hj12 he1 he2⟩
    have hj_nd : [j₀, j₁, j₂].Nodup := by
      simp [hj01, hj02, hj12]
    exact finish_card5_one_cont hcard hall_ev hdu hwu hna_uw hB₀_card huB₀ hw_notB₀
      L_H hclean_H huec0 hN_ec1 r₀ r₁ r₂ q₁ j₀ j₁ j₂ hr0 hr1 hr2 hq1N hq1_notB₀ hr_nd hj_nd
      he0 he1 he2 hq1_avoid
  · -- Subcase 5.2: iq1 = iq2 = iq! The other 2 pieces i_a, i_b have ALL 4 endpoints in R!
    push Not at hq_diff
    let iq := iq1
    have hrem_card : ((Finset.univ : Finset (Fin L_H.length)).erase iq).card = 2 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ iq), Finset.card_univ, Fintype.card_fin, hlen3]
    obtain ⟨i_a, i_b, hiab, hi_eq⟩ := Finset.card_eq_two.mp hrem_card
    have hia_ne : i_a ≠ iq := (Finset.mem_erase.mp (hi_eq.symm ▸ Finset.mem_insert_self i_a {i_b})).1
    have hib_ne : i_b ≠ iq := (Finset.mem_erase.mp (hi_eq.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self i_b))).1
    have hall_idx : ∀ i : Fin L_H.length, i = iq ∨ i = i_a ∨ i = i_b := by
      intro i
      by_cases h : i = iq
      · exact Or.inl h
      · have hm : i ∈ (Finset.univ : Finset (Fin L_H.length)).erase iq :=
          Finset.mem_erase.mpr ⟨h, Finset.mem_univ i⟩
        rw [hi_eq, Finset.mem_insert, Finset.mem_singleton] at hm
        exact Or.inr hm
    have hR_ends : ∀ i : Fin L_H.length, i ≠ iq → ((L_H.get i)).fst ∈ R ∧ ((L_H.get i)).snd ∈ R := by
      intro i hi
      obtain ⟨hfN, hsN⟩ := piece_endpoints_in_N_of_ec0 hnotN_ec0 i
      have hnot_nr : ∀ z ∈ N, (((L_H.get i)).fst = z ∨ ((L_H.get i)).snd = z) → z ∈ R := by
        intro z hz hze
        by_contra hzR
        have hznr : z ∈ N \ R := Finset.mem_sdiff.mpr ⟨hz, hzR⟩
        rw [hNR_pair, Finset.mem_insert, Finset.mem_singleton] at hznr
        rcases hznr with rfl | rfl
        · exact hi (hiq1_uniq i hze)
        · exact hi ((hiq2_uniq i hze).trans hq_diff.symm)
      exact ⟨hnot_nr _ hfN (Or.inl rfl), hnot_nr _ hsN (Or.inr rfl)⟩
    rcases hchoice with ⟨v₂, hv₂C, hv₂w, hdv₂⟩ | hall4
    · -- Subcase 5.2a: ∃ v₂ ∈ {q₁, q₂} with deg_B v₂ = 2!
      -- Rename so x₁ = v₂ (deg_B = 2, avoids BOTH i_a and i_b!) and x₀ = the other of {q₁, q₂} (avoids i_a or i_b)!
      have hv₂_in : v₂ ∈ N \ R := hNR_eq.symm ▸ Finset.mem_erase.mpr ⟨hv₂w, hv₂C⟩
      rw [hNR_pair, Finset.mem_insert, Finset.mem_singleton] at hv₂_in
      obtain ⟨x₀, x₁, hx01, hx0N, hx1N, hx0C, hx1C, hdx1, hx0_iq, hx1_iq⟩ :
          ∃ x₀ x₁ : W, x₀ ≠ x₁ ∧ x₀ ∈ N ∧ x₁ ∈ N ∧ x₀ ∈ C ∧ x₁ ∈ C ∧ B.degree x₁ = 2 ∧
            (((L_H.get iq)).fst = x₀ ∨ ((L_H.get iq)).snd = x₀) ∧ (((L_H.get iq)).fst = x₁ ∨ ((L_H.get iq)).snd = x₁) := by
        rcases hv₂_in with h | h
        · exact ⟨q₂, q₁, hq12.symm, hq2N, hq1N, hq2C, hq1C, h ▸ hdv₂,
            by dsimp only [iq]; rw [hq_diff]; exact hiq2_end, hiq1_end⟩
        · exact ⟨q₁, q₂, hq12, hq1N, hq2N, hq1C, hq2C, h ▸ hdv₂, hiq1_end,
            by dsimp only [iq]; rw [hq_diff]; exact hiq2_end⟩
      -- x₁ has deg_H x₁ = 1, endCount = 1 ⇒ lies ONLY on iq (avoids both i_a and i_b)!
      have hx1_degH : H.degree x₁ = 1 := by
        have h1 : H.degree x₁ + 1 = B.degree x₁ := deleteVertexEdges_degree_adj B ((mem_neighborFinset B u x₁).mp hx1N); omega
      have hx1_avoid_all : ∀ i : Fin L_H.length, i ≠ iq → x₁ ∉ ((L_H.get i)).walk.support := by
        intro i hi hsupp
        obtain ⟨Av1, hAv1_spec, hAv1_card⟩ := exists_avoiding_pieces_card_ge hclean_H.1 x₁
        have hec1 := hN_ec1 x₁ hx1N
        change L_H.length - (H.degree x₁ + endCount L_H x₁) / 2 ≤ Av1.card at hAv1_card
        have hiq_supp : x₁ ∈ ((L_H.get iq)).walk.support :=
          hx1_iq.elim (fun h => h ▸ Walk.start_mem_support _) (fun h => h ▸ Walk.end_mem_support _)
        have hsub : Av1 ⊆ ((Finset.univ : Finset (Fin L_H.length)).erase iq).erase i := by
          intro j hj
          have hnot := hAv1_spec j hj
          exact Finset.mem_erase.mpr ⟨fun hji => hnot (hji ▸ hsupp),
            Finset.mem_erase.mpr ⟨fun hjiq => hnot (hjiq ▸ hiq_supp), Finset.mem_univ j⟩⟩
        have hcard_le := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩),
          Finset.card_erase_of_mem (Finset.mem_univ iq), Finset.card_univ, Fintype.card_fin] at hcard_le
        omega
      -- x₀ has deg_H x₀ ≤ 3, endCount = 1 ⇒ avoids ≥ 1 piece (which ≠ iq since x₀ ∈ iq)!
      have hx0_degH : H.degree x₀ ≤ 3 := by
        have h1 : H.degree x₀ + 1 = B.degree x₀ := deleteVertexEdges_degree_adj B ((mem_neighborFinset B u x₀).mp hx0N)
        have h2 := hC_deg_le4 x₀ hx0C; omega
      obtain ⟨Av0, hAv0_spec, hAv0_card⟩ := exists_avoiding_pieces_card_ge hclean_H.1 x₀
      have hec0 := hN_ec1 x₀ hx0N
      change L_H.length - (H.degree x₀ + endCount L_H x₀) / 2 ≤ Av0.card at hAv0_card
      obtain ⟨j₀, hj₀⟩ := Finset.card_pos.mp (by omega : 0 < Av0.card)
      have hx0_avoid : x₀ ∉ ((L_H.get j₀)).walk.support := hAv0_spec j₀ hj₀
      have hj0_ne_iq : j₀ ≠ iq := by
        intro h; apply hx0_avoid; rw [h]
        exact hx0_iq.elim (fun he => he ▸ Walk.start_mem_support _) (fun he => he ▸ Walk.end_mem_support _)
      -- Let j₁ be the OTHER piece in {i_a, i_b} \ {j₀}!
      obtain ⟨j₁, hj1_ne_iq, hj01⟩ : ∃ j₁ : Fin L_H.length, j₁ ≠ iq ∧ j₀ ≠ j₁ := by
        rcases hall_idx j₀ with h | h | h
        · exact absurd h hj0_ne_iq
        · exact ⟨i_b, hib_ne, h ▸ hiab⟩
        · exact ⟨i_a, hia_ne, h ▸ hiab.symm⟩
      have hx1_avoid : x₁ ∉ ((L_H.get j₁)).walk.support := hx1_avoid_all j₁ hj1_ne_iq
      let w₀ := ((L_H.get j₀)).fst
      let w₁ := ((L_H.get j₁)).fst
      have hw0R : w₀ ∈ R := (hR_ends j₀ hj0_ne_iq).1
      have hw1R : w₁ ∈ R := (hR_ends j₁ hj1_ne_iq).1
      have hw0_notC : w₀ ∉ C := fun hc => (Finset.mem_sdiff.mp hc).2 (Finset.mem_erase.mp hw0R).2
      have hw1_notC : w₁ ∉ C := fun hc => (Finset.mem_sdiff.mp hc).2 (Finset.mem_erase.mp hw1R).2
      have hw01 : w₀ ≠ w₁ := hend_ne_of_idx_ne hj01 (Or.inl rfl) (Or.inl rfl)
      have hnd_v : (x₀ :: x₁ :: w₀ :: w₁ :: ([] : List (W × Fin L_H.length)).map Prod.fst).Nodup := by
        simp only [List.map_nil, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
          List.nodup_nil, not_false_eq_true, and_true]
        exact ⟨⟨hx01, fun h => hw0_notC (h ▸ hx0C), fun h => hw1_notC (h ▸ hx0C)⟩,
          ⟨fun h => hw0_notC (h ▸ hx1C), fun h => hw1_notC (h ▸ hx1C)⟩, hw01⟩
      have hnd_i : (j₀ :: j₁ :: ([] : List (W × Fin L_H.length)).map Prod.snd).Nodup := by
        simp [hj01]
      obtain ⟨L, hdec, hec_u, hec_nbr, hec_out⟩ :=
        insert_vertex_two_cont u L_H hclean_H.1 w₀ w₁ j₀ j₁ [] x₀ x₁ hnd_v hnd_i
          ((mem_neighborFinset B u w₀).mp (hR_sub_N hw0R))
          ((mem_neighborFinset B u w₁).mp (hR_sub_N hw1R))
          ((mem_neighborFinset B u x₀).mp hx0N)
          ((mem_neighborFinset B u x₁).mp hx1N)
          (by simp) (Or.inl rfl) (Or.inl rfl) (by simp) hx0_avoid hx1_avoid
      have hclean_L : IsCleanDecomp B L := by
        refine ⟨hdec, ?_, ?_⟩
        · intro z hz; exact absurd (hall_ev z) (Nat.not_even_iff_odd.mpr hz)
        · intro z _
          by_cases hzu : z = u
          · subst hzu; rw [hec_u, hdu]; simp
          · by_cases hzN : z ∈ N
            · rw [hec_nbr z hzN, hN_ec1 z hzN]; split_ifs <;> simp
            · rw [hec_out z hzu hzN]
              have hzw : z = w := by
                by_contra hne
                exact hzN (by dsimp only [N]; rw [neighborFinset_eq_erase_erase_of_deg6_card8 hcard hdu hwu hna_uw]
                              exact Finset.mem_erase.mpr ⟨hne, Finset.mem_erase.mpr ⟨hzu, Finset.mem_univ z⟩⟩)
              rw [hzw, hwec0]; exact Or.inl rfl
      -- u, w₀, w₁ ∈ B₀ ALL have endCount L = 0 ⇒ (B₀ ∩ evenSupport B L).card ≤ 5 - 3 = 2!
      have hu_notS : u ∉ evenSupport B L := fun hm => by
        have h := (mem_evenSupport.mp hm).2
        rw [hec_u, hdu] at h; simp at h
      have hw0_notS : w₀ ∉ evenSupport B L := fun hm => by
        have h := (mem_evenSupport.mp hm).2
        rw [hec_nbr w₀ (hR_sub_N hw0R), if_pos (by simp), hN_ec1 w₀ (hR_sub_N hw0R)] at h; omega
      have hw1_notS : w₁ ∉ evenSupport B L := fun hm => by
        have h := (mem_evenSupport.mp hm).2
        rw [hec_nbr w₁ (hR_sub_N hw1R), if_pos (by simp), hN_ec1 w₁ (hR_sub_N hw1R)] at h; omega
      have hsub_rem : B₀ ∩ evenSupport B L ⊆ B₀ \ {u, w₀, w₁} := by
        intro z hz
        rcases Finset.mem_inter.mp hz with ⟨hzB, hzS⟩
        refine Finset.mem_sdiff.mpr ⟨hzB, fun hzm => ?_⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hzm
        rcases hzm with rfl | rfl | rfl
        · exact hu_notS hzS
        · exact hw0_notS hzS
        · exact hw1_notS hzS
      have h3_sub : ({u, w₀, w₁} : Finset W) ⊆ B₀ := by
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl
        · exact huB₀
        · exact (Finset.mem_erase.mp hw0R).2
        · exact (Finset.mem_erase.mp hw1R).2
      have h3_card : ({u, w₀, w₁} : Finset W).card = 3 := by
        have huw0 : u ≠ w₀ := (Finset.mem_erase.mp hw0R).1.symm
        have huw1 : u ≠ w₁ := (Finset.mem_erase.mp hw1R).1.symm
        rw [Finset.card_insert_of_notMem (by simp [huw0, huw1]),
          Finset.card_insert_of_notMem (by simp [hw01]), Finset.card_singleton]
      have hcard_le : (B₀ ∩ evenSupport B L).card ≤ 2 := by
        calc (B₀ ∩ evenSupport B L).card
            ≤ (B₀ \ {u, w₀, w₁}).card := Finset.card_le_card hsub_rem
          _ = B₀.card - ({u, w₀, w₁} : Finset W).card := Finset.card_sdiff_of_subset h3_sub
          _ = 2 := by rw [hB₀_card, h3_card]
      exact ⟨L, hclean_L, by omega⟩
    · -- Subcase 5.2b: ALL v ∈ C have deg_B v = 4!
      -- w has deg_H w = 4, endCount L_H w = 0 ⇒ w lies internally on ≥ 2 pieces of L_H ⇒ w ∈ P_a or w ∈ P_b!
      have hw_degH : H.degree w = 4 := by
        rw [deleteVertexEdges_degree_not_adj B hwu hna_uw]; exact hall4 w hwC
      have hw_on_ge2 : 2 ≤ (Finset.univ.filter (fun i : Fin L_H.length => w ∈ ((L_H.get i)).walk.support)).card := by
        -- Every piece containing w uses AT MOST 2 incident edges of w (since P is a path!).
        -- So 4 = H.degree w ≤ 2 * |{i | w ∈ (L_H.get i).walk.support}|!
        by_contra hlt
        push Not at hlt
        have hle1 : (Finset.univ.filter (fun i : Fin L_H.length => w ∈ ((L_H.get i)).walk.support)).card ≤ 1 := by omega
        -- At most 1 piece of L_H contains w, and a path contains at most 2 edges incident to w!
        have hinc_le2 : ∀ P : PathPiece H,
            (P.walk.edges.toFinset.filter (fun e => w ∈ e)).card ≤ 2 := by
          intro P
          -- Every edge in P.walk.edges containing w is s(w, y) where y is adjacent to w in P.walk;
          -- by P.isPath (support.Nodup), w appears at most once in P.walk.support, so at most 2 edges!
          have hgen : ∀ {a b : W} (p : H.Walk a b), p.IsPath →
              (p.edges.toFinset.filter (fun e => w ∈ e)).card ≤
                if w = a ∨ w = b then 1 else 2 := by
            intro a b p
            induction p with
            | nil => intro _; simp
            | @cons a₁ a₂ a₃ h₁₂ rest ih =>
              intro hp
              have hrest_p : rest.IsPath := hp.of_cons
              have ha1_not : a₁ ∉ rest.support := by
                have hnd := (Walk.isPath_def _).mp hp
                rw [Walk.support_cons, List.nodup_cons] at hnd
                exact hnd.1
              have h1 := ih hrest_p
              have hfilt : ((Walk.cons h₁₂ rest).edges.toFinset.filter (fun e => w ∈ e)) =
                  (if w ∈ s(a₁, a₂) then {s(a₁, a₂)} else ∅) ∪
                  (rest.edges.toFinset.filter (fun e => w ∈ e)) := by
                ext e
                simp only [Walk.edges_cons, List.toFinset_cons, Finset.filter_insert,
                  Finset.mem_union, Finset.mem_filter, List.mem_toFinset]
                by_cases hw : w ∈ s(a₁, a₂)
                · simp [hw]
                · simp [hw]
              rw [hfilt]
              by_cases hw1 : w = a₁
              · subst hw1
                have hrest0 : rest.edges.toFinset.filter (fun e => w ∈ e) = ∅ := by
                  ext e; simp only [Finset.mem_filter, List.mem_toFinset, Finset.notMem_empty, iff_false, not_and]
                  intro he hwe
                  induction e using Sym2.ind with
                  | _ x y =>
                    rcases Sym2.mem_iff.mp hwe with rfl | rfl
                    · exact ha1_not (Walk.fst_mem_support_of_mem_edges rest he)
                    · exact ha1_not (Walk.snd_mem_support_of_mem_edges rest he)
                rw [hrest0, if_pos (Sym2.mem_mk_left _ _), if_pos (Or.inl rfl)]
                simp
              · by_cases hw2 : w = a₂
                · subst hw2
                  rw [if_pos (Sym2.mem_mk_right _ _)]
                  rw [if_pos (Or.inl rfl)] at h1
                  have hle : ({s(a₁, w)} ∪ rest.edges.toFinset.filter (fun e => w ∈ e)).card ≤ 2 :=
                    (Finset.card_union_le _ _).trans (by simp; omega)
                  by_cases hw3 : w = a₃
                  · subst hw3
                    cases rest with
                    | nil =>
                      rw [if_pos (Or.inr rfl)]
                      simp
                    | cons _ _ =>
                      exfalso
                      have hnd := (Walk.isPath_def _).mp hrest_p
                      rw [Walk.support_cons, List.nodup_cons] at hnd
                      exact hnd.1 (Walk.end_mem_support _)
                  · rw [if_neg (by push Not; exact ⟨hw1, hw3⟩)]; exact hle
                · have hnot_e : w ∉ s(a₁, a₂) := by
                    simp only [Sym2.mem_iff, not_or]; exact ⟨hw1, hw2⟩
                  rw [if_neg hnot_e, Finset.empty_union]
                  by_cases hw3 : w = a₃
                  · rw [if_pos (Or.inr hw3)] at h1 ⊢; exact h1
                  · rw [if_neg (by push Not; exact ⟨hw2, hw3⟩)] at h1
                    rw [if_neg (by push Not; exact ⟨hw1, hw3⟩)]; exact h1
          have h2 := hgen P.walk P.isPath
          split_ifs at h2 <;> omega
        -- Every edge incident to w in H belongs to some piece in L_H whose support contains w!
        have hcov : H.incidenceFinset w ⊆
            (Finset.univ.filter (fun i : Fin L_H.length => w ∈ ((L_H.get i)).walk.support)).biUnion
              (fun i => ((L_H.get i)).walk.edges.toFinset.filter (fun e => w ∈ e)) := by
          intro e he
          rw [SimpleGraph.mem_incidenceFinset] at he
          have heU : e ∈ edgeUnion L_H := hclean_H.1.2.symm ▸ he.1
          rcases Set.mem_iUnion₂.mp heU with ⟨P, hPL, heP⟩
          obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hPL
          have he_ed : e ∈ (L_H[k]).walk.edges := (Walk.mem_edges_toSubgraph _).mp heP
          have hw_supp_k : w ∈ (L_H[k]).walk.support := by
            induction e using Sym2.ind with
            | _ x y =>
              rcases Sym2.mem_iff.mp he.2 with rfl | rfl
              · exact Walk.fst_mem_support_of_mem_edges _ he_ed
              · exact Walk.snd_mem_support_of_mem_edges _ he_ed
          exact Finset.mem_biUnion.mpr ⟨⟨k, hk⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw_supp_k⟩,
            Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr he_ed, he.2⟩⟩
        have hdeg_le : H.degree w ≤ 2 := by
          calc H.degree w
              = (H.incidenceFinset w).card := (H.card_incidenceFinset_eq_degree w).symm
            _ ≤ _ := Finset.card_le_card hcov
            _ ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin L_H.length => w ∈ ((L_H.get i)).walk.support),
                  (((L_H.get i)).walk.edges.toFinset.filter (fun e => w ∈ e)).card := Finset.card_biUnion_le
            _ ≤ ∑ _i ∈ Finset.univ.filter (fun i : Fin L_H.length => w ∈ ((L_H.get i)).walk.support), 2 :=
                  Finset.sum_le_sum (fun i _ => hinc_le2 (L_H.get i))
            _ = (Finset.univ.filter (fun i : Fin L_H.length => w ∈ ((L_H.get i)).walk.support)).card * 2 := by
                  simp
            _ ≤ 2 := by omega
        omega
      -- So ∃ i_split ∈ {i_a, i_b} with w ∈ ((L_H.get i_split)).walk.support!
      obtain ⟨i_split, hi_sp_ne, hw_supp, i_keep, hi_kp_ne, hi_sp_kp⟩ :
          ∃ i_split : Fin L_H.length, i_split ≠ iq ∧ w ∈ ((L_H.get i_split)).walk.support ∧
          ∃ i_keep : Fin L_H.length, i_keep ≠ iq ∧ i_split ≠ i_keep := by
        by_cases ha : w ∈ ((L_H.get i_a)).walk.support
        · exact ⟨i_a, hia_ne, ha, i_b, hib_ne, hiab⟩
        · by_cases hb : w ∈ ((L_H.get i_b)).walk.support
          · exact ⟨i_b, hib_ne, hb, i_a, hia_ne, hiab.symm⟩
          · exfalso
            have hsub : Finset.univ.filter (fun i : Fin L_H.length => w ∈ ((L_H.get i)).walk.support) ⊆ {iq} := by
              intro i hi
              have hw_i := (Finset.mem_filter.mp hi).2
              rcases hall_idx i with rfl | rfl | rfl
              · exact Finset.mem_singleton_self _
              · exact absurd hw_i ha
              · exact absurd hw_i hb
            have hle1 := (Finset.card_le_card hsub).trans (by rw [Finset.card_singleton])
            omega
      -- Split (L_H.get i_split) at w!
      let P_sp := (L_H.get i_split)
      have hw_not_ends : ¬ (w = P_sp.fst ∨ w = P_sp.snd) := by
        rintro (h | h)
        · exact hw_notB₀ (Finset.mem_erase.mp (h ▸ (hR_ends i_split hi_sp_ne).1)).2
        · exact hw_notB₀ (Finset.mem_erase.mp (h ▸ (hR_ends i_split hi_sp_ne).2)).2
      obtain ⟨hp1, hp2, hdisj12, hunion12⟩ := path_split_at_vertex P_sp.walk P_sp.isPath hw_supp
      let P₁ : PathPiece H := ⟨P_sp.fst, w, P_sp.walk.takeUntil w hw_supp, hp1, fun h => hw_not_ends (Or.inl h.symm)⟩
      let P₂ : PathPiece H := ⟨w, P_sp.snd, P_sp.walk.dropUntil w hw_supp, hp2, fun h => hw_not_ends (Or.inr h)⟩
      let L' : List (PathPiece H) := [P₁, P₂, (L_H.get i_keep), (L_H.get iq)]
      have hL_perm : ∀ P : PathPiece H, P ∈ L_H ↔ P = P_sp ∨ P = (L_H.get i_keep) ∨ P = (L_H.get iq) := by
        intro P
        constructor
        · intro hP
          obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hP
          have hk_cases : (⟨k, hk⟩ : Fin L_H.length) = i_split ∨ ⟨k, hk⟩ = i_keep ∨ ⟨k, hk⟩ = iq := by
            rcases hall_idx ⟨k, hk⟩ with h | h | h
            · exact Or.inr (Or.inr h)
            · by_cases h1 : i_split = i_a
              · exact Or.inl (h.trans h1.symm)
              · have h2 : i_keep = i_a := by
                  rcases hall_idx i_split with hs | hs | hs
                  · exact absurd hs hi_sp_ne
                  · exact absurd hs h1
                  · rcases hall_idx i_keep with hk' | hk' | hk'
                    · exact absurd hk' hi_kp_ne
                    · exact hk'
                    · exact absurd (hs.trans hk'.symm) hi_sp_kp
                exact Or.inr (Or.inl (h.trans h2.symm))
            · by_cases h1 : i_split = i_b
              · exact Or.inl (h.trans h1.symm)
              · have h2 : i_keep = i_b := by
                  rcases hall_idx i_split with hs | hs | hs
                  · exact absurd hs hi_sp_ne
                  · rcases hall_idx i_keep with hk' | hk' | hk'
                    · exact absurd hk' hi_kp_ne
                    · exact absurd (hs.trans hk'.symm) hi_sp_kp
                    · exact hk'
                  · exact absurd hs h1
                exact Or.inr (Or.inl (h.trans h2.symm))
          rcases hk_cases with h | h | h
          · left; exact congrArg (fun j : Fin L_H.length => (L_H.get j)) h
          · right; left; exact congrArg (fun j : Fin L_H.length => (L_H.get j)) h
          · right; right; exact congrArg (fun j : Fin L_H.length => (L_H.get j)) h
        · rintro (rfl | rfl | rfl) <;> exact List.getElem_mem _
      have hdisj_idx : ∀ {a b : Fin L_H.length}, a ≠ b →
          Disjoint ((L_H.get a)).walk.toSubgraph.edgeSet ((L_H.get b)).walk.toSubgraph.edgeSet := by
        intro a b hab
        have hpd := hclean_H.1.1
        rw [PairwiseEdgeDisj, List.pairwise_iff_getElem] at hpd
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hab) with hlt | hgt
        · exact hpd a.val b.val a.isLt b.isLt hlt
        · exact (hpd b.val a.val b.isLt a.isLt hgt).symm
      have hpd' : PairwiseEdgeDisj L' := by
        rw [PairwiseEdgeDisj]
        simp only [L', List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
          forall_eq_or_imp, forall_eq]
        refine ⟨⟨hdisj12,
          (hdisj_idx hi_sp_kp).mono (by rw [← hunion12]; exact Set.subset_union_left) le_rfl,
          (hdisj_idx hi_sp_ne).mono (by rw [← hunion12]; exact Set.subset_union_left) le_rfl⟩,
          ⟨(hdisj_idx hi_sp_kp).mono (by rw [← hunion12]; exact Set.subset_union_right) le_rfl,
          (hdisj_idx hi_sp_ne).mono (by rw [← hunion12]; exact Set.subset_union_right) le_rfl⟩,
          hdisj_idx hi_kp_ne, fun _ h => False.elim h, List.Pairwise.nil⟩
      have hu' : edgeUnion L' = H.edgeSet := by
        rw [← hclean_H.1.2]
        ext e
        simp only [L', P₁, P₂, edgeUnion_cons, edgeUnion_nil, Set.union_empty, ← Set.union_assoc,
          hunion12, Set.mem_union]
        rw [edgeUnion, Set.mem_iUnion₂]
        constructor
        · rintro ((he | he) | he)
          · exact ⟨P_sp, List.getElem_mem _, he⟩
          · exact ⟨L_H.get i_keep, List.getElem_mem _, he⟩
          · exact ⟨L_H.get iq, List.getElem_mem _, he⟩
        · rintro ⟨P, hP, he⟩
          rcases (hL_perm P).mp hP with rfl | rfl | rfl
          · exact Or.inl (Or.inl he)
          · exact Or.inl (Or.inr he)
          · exact Or.inr he
      have hec' : ∀ z : W, endCount L' z = if z = w then 2 else endCount L_H z := by
        intro z
        have hLH_sum : endCount L_H z =
            (if z = P_sp.fst ∨ z = P_sp.snd then 1 else 0) +
            (if z = ((L_H.get i_keep)).fst ∨ z = ((L_H.get i_keep)).snd then 1 else 0) +
            (if z = ((L_H.get iq)).fst ∨ z = ((L_H.get iq)).snd then 1 else 0) := by
          have h3_perm : L_H.Perm [P_sp, (L_H.get i_keep), (L_H.get iq)] := by
            have hidx_perm : (List.finRange L_H.length).Perm [i_split, i_keep, iq] := by
              rw [List.perm_iff_count]
              intro j
              have hnd3 : ([i_split, i_keep, iq] : List (Fin L_H.length)).Nodup := by
                simp [hi_sp_kp, hi_sp_ne, hi_kp_ne]
              have hmem3 : j ∈ [i_split, i_keep, iq] := by
                have hcases : j = i_split ∨ j = i_keep ∨ j = iq := by
                  rcases hall_idx j with h | h | h
                  · exact Or.inr (Or.inr h)
                  · by_cases h1 : i_split = i_a
                    · exact Or.inl (h.trans h1.symm)
                    · rcases hall_idx i_split with hs | hs | hs
                      · exact absurd hs hi_sp_ne
                      · exact absurd hs h1
                      · rcases hall_idx i_keep with hk' | hk' | hk'
                        · exact absurd hk' hi_kp_ne
                        · exact Or.inr (Or.inl (h.trans hk'.symm))
                        · exact absurd (hs.trans hk'.symm) hi_sp_kp
                  · by_cases h1 : i_split = i_b
                    · exact Or.inl (h.trans h1.symm)
                    · rcases hall_idx i_split with hs | hs | hs
                      · exact absurd hs hi_sp_ne
                      · rcases hall_idx i_keep with hk' | hk' | hk'
                        · exact absurd hk' hi_kp_ne
                        · exact absurd (hs.trans hk'.symm) hi_sp_kp
                        · exact Or.inr (Or.inl (h.trans hk'.symm))
                      · exact absurd hs h1
                simpa using hcases
              rw [List.count_eq_one_of_mem (List.nodup_finRange _) (List.mem_finRange j),
                List.count_eq_one_of_mem hnd3 hmem3]
            have hL_eq : L_H = (List.finRange L_H.length).map (fun j => (L_H.get j)) := by
              apply List.ext_getElem <;> simp
            conv_lhs => rw [hL_eq]
            simpa [P_sp] using hidx_perm.map (fun j => (L_H.get j))
          rw [endCount, h3_perm.countP_eq]
          simp only [List.countP_cons, List.countP_nil, decide_eq_true_eq]
          split_ifs <;> omega
        have hL'_sum : endCount L' z =
            (if z = P_sp.fst ∨ z = w then 1 else 0) +
            (if z = w ∨ z = P_sp.snd then 1 else 0) +
            (if z = ((L_H.get i_keep)).fst ∨ z = ((L_H.get i_keep)).snd then 1 else 0) +
            (if z = ((L_H.get iq)).fst ∨ z = ((L_H.get iq)).snd then 1 else 0) := by
          simp only [L', P₁, P₂, endCount_cons, endCount_nil]; omega
        rw [hL'_sum, hLH_sum]
        by_cases hzw : z = w
        · subst hzw
          rw [if_pos rfl]
          have h0 := hwec0
          rw [hLH_sum] at h0
          simp only [hw_not_ends, or_true, true_or, ↓reduceIte] at h0 ⊢
          omega
        · rw [if_neg hzw]
          have hne_sp : ¬ (z = P_sp.fst ∧ z = P_sp.snd) := fun ⟨h1, h2⟩ => P_sp.ne_ends (h1.symm.trans h2)
          by_cases h1 : z = P_sp.fst <;> by_cases h2 : z = P_sp.snd
          · exact absurd ⟨h1, h2⟩ hne_sp
          · rw [if_pos (Or.inl h1), if_neg (not_or.mpr ⟨hzw, h2⟩), if_pos (Or.inl h1)]
          · rw [if_neg (not_or.mpr ⟨h1, hzw⟩), if_pos (Or.inr h2), if_pos (Or.inr h2)]
          · rw [if_neg (not_or.mpr ⟨h1, hzw⟩), if_neg (not_or.mpr ⟨hzw, h2⟩), if_neg (not_or.mpr ⟨h1, h2⟩)]
      have hclean' : IsCleanDecomp H L' := by
        refine ⟨⟨hpd', hu'⟩, ?_, ?_⟩
        · intro z hz
          have hzw : z ≠ w := fun h => Nat.not_even_iff_odd.mpr (h ▸ hz) (hw_degH ▸ ⟨2, rfl⟩)
          rw [hec' z, if_neg hzw]; exact hclean_H.2.1 z hz
        · intro z hz
          rw [hec' z]
          by_cases hzw : z = w
          · rw [if_pos hzw]; exact Or.inr rfl
          · rw [if_neg hzw]; exact hclean_H.2.2 z hz
      -- Now q₁ has deg_H q₁ = 3, endCount L' q₁ = 1, L'.length = 4 ⇒ q₁ avoids ≥ 4 - 2 = 2 pieces!
      -- Since q₁ ∈ L'[3] = (L_H.get iq), q₁ avoids some j₀ ∈ {0, 1, 2}!
      have hq1_degH : H.degree q₁ = 3 := by
        have h1 : H.degree q₁ + 1 = B.degree q₁ := deleteVertexEdges_degree_adj B ((mem_neighborFinset B u q₁).mp hq1N)
        have h2 := hall4 q₁ hq1C; omega
      have hq1_ec' : endCount L' q₁ = 1 := by
        rw [hec' q₁, if_neg (Finset.mem_erase.mp (hNR_eq ▸ hq1_mem)).1, hN_ec1 q₁ hq1N]
      obtain ⟨Av', hAv'_spec, hAv'_card⟩ := exists_avoiding_pieces_card_ge hclean'.1 q₁
      have hL'_len : L'.length = 4 := rfl
      change L'.length - (H.degree q₁ + endCount L' q₁) / 2 ≤ Av'.card at hAv'_card
      obtain ⟨j₀, hj₀_av, hj₀_lt3⟩ : ∃ j₀ : Fin L'.length, q₁ ∉ ((L'.get j₀)).walk.support ∧ j₀.val < 3 := by
        obtain ⟨j₀, hj₀⟩ := Finset.card_pos.mp (by omega : 0 < Av'.card)
        have hnot := hAv'_spec j₀ hj₀
        have hlt3 : j₀.val < 3 := by
          by_contra hge
          have hj3 : j₀ = ⟨3, by simp [L']⟩ :=
            Fin.ext (by have := j₀.isLt; simp only [L', List.length_cons, List.length_nil] at this; dsimp only; omega)
          apply hnot; rw [hj3]
          exact hiq1_end.elim (fun h => h ▸ Walk.start_mem_support _) (fun h => h ▸ Walk.end_mem_support _)
        exact ⟨j₀, hnot, hlt3⟩
      -- The 3 pieces {0, 1, 2} of L' have endpoints P_sp.fst, P_sp.snd, ((L_H.get i_keep)).fst — all distinct in R!
      let e0 : Fin L'.length := ⟨0, by simp [L']⟩
      let e1 : Fin L'.length := ⟨1, by simp [L']⟩
      let e2 : Fin L'.length := ⟨2, by simp [L']⟩
      let v0 := P_sp.fst
      let v1 := P_sp.snd
      let v2 := ((L_H.get i_keep)).fst
      have hv0R : v0 ∈ R := (hR_ends i_split hi_sp_ne).1
      have hv1R : v1 ∈ R := (hR_ends i_split hi_sp_ne).2
      have hv2R : v2 ∈ R := (hR_ends i_keep hi_kp_ne).1
      have hv01 : v0 ≠ v1 := P_sp.ne_ends
      have hv02 : v0 ≠ v2 := hend_ne_of_idx_ne hi_sp_kp (Or.inl rfl) (Or.inl rfl)
      have hv12 : v1 ≠ v2 := hend_ne_of_idx_ne hi_sp_kp (Or.inr rfl) (Or.inl rfl)
      have huec0' : endCount L' u = 0 := by rw [hec' u, if_neg huw, huec0]
      have hN_ec1' : ∀ z ∈ B.neighborFinset u, endCount L' z = 1 := fun z hz => by
        have hzw : z ≠ w := fun h => hna_uw (h ▸ (mem_neighborFinset B u z).mp hz)
        rw [hec' z, if_neg hzw, hN_ec1 z hz]
      have hj_cases : j₀ = e0 ∨ j₀ = e1 ∨ j₀ = e2 := by
        have : j₀.val = 0 ∨ j₀.val = 1 ∨ j₀.val = 2 := by omega
        rcases this with h | h | h
        · exact Or.inl (Fin.ext h)
        · exact Or.inr (Or.inl (Fin.ext h))
        · exact Or.inr (Or.inr (Fin.ext h))
      rcases hj_cases with rfl | rfl | rfl
      · exact finish_card5_one_cont hcard hall_ev hdu hwu hna_uw hB₀_card huB₀ hw_notB₀
          L' hclean' huec0' hN_ec1' v0 v1 v2 q₁ e0 e1 e2 hv0R hv1R hv2R hq1N hq1_notB₀
          (by simp [hv01, hv02, hv12]) (by simp [e0, e1, e2, Fin.ext_iff, L'])
          (Or.inl rfl) (Or.inr rfl) (Or.inl rfl) hj₀_av
      · exact finish_card5_one_cont hcard hall_ev hdu hwu hna_uw hB₀_card huB₀ hw_notB₀
          L' hclean' huec0' hN_ec1' v1 v0 v2 q₁ e1 e0 e2 hv1R hv0R hv2R hq1N hq1_notB₀
          (by simp [hv01.symm, hv02, hv12]) (by simp [e0, e1, e2, Fin.ext_iff, L'])
          (Or.inr rfl) (Or.inl rfl) (Or.inl rfl) hj₀_av
      · exact finish_card5_one_cont hcard hall_ev hdu hwu hna_uw hB₀_card huB₀ hw_notB₀
          L' hclean' huec0' hN_ec1' v2 v0 v1 q₁ e2 e0 e1 hv2R hv0R hv1R hq1N hq1_notB₀
          (by simp [hv01, hv02.symm, hv12.symm]) (by simp [e0, e1, e2, Fin.ext_iff, L'])
          (Or.inl rfl) (Or.inl rfl) (Or.inr rfl) hj₀_av

/- ## 5. Case `|B₀| = 7`, `|S₆| ≤ 4` (4-Piece Split + 2-Continuation) -/

private lemma halfCleanAt_allEven_card8_card7_le4 {W : Type*} [Fintype W] [DecidableEq W]
    {B : SimpleGraph W} [DecidableRel B.Adj]
    (hcard : Fintype.card W = 8) (h2c : IsTwoConnected B)
    (hall_ev : ∀ v : W, Even (B.degree v))
    {y : W} (hS6_le4 : (Finset.univ.filter (fun v : W => B.degree v = 6)).card ≤ 4)
    (hnonadj_y : ∃ u : W, B.degree u = 6 ∧ u ≠ y ∧ ¬ B.Adj y u) :
    ∃ L : List (PathPiece B),
      IsCleanDecomp B L ∧ 2 * ((Finset.univ.erase y) ∩ evenSupport B L).card ≤ 7 := by
  obtain ⟨u, hdu, huy, hna_yu⟩ := hnonadj_y
  have hna_uy : ¬ B.Adj u y := fun h => hna_yu h.symm
  have hyu : y ≠ u := huy.symm
  let H := deleteVertexEdges B u
  let N := B.neighborFinset u
  obtain ⟨L_H, hclean_H, hlen3, huec0, hyec0, hN_ec1⟩ :=
    clean_three_paths_of_deg6_allEven_card8 hcard hall_ev hdu hyu hna_uy
  -- y has deg_H y = deg_B y ≥ 2, so split L_H at y to get 4 pieces L'!
  have hy_degH : 2 ≤ H.degree y := by
    rw [deleteVertexEdges_degree_not_adj B hyu hna_uy]; exact min_deg_ge_two h2c y
  obtain ⟨v_y, hvy⟩ : ∃ v_y : W, H.Adj y v_y := by
    have hpos : 0 < (H.neighborFinset y).card := by rw [H.card_neighborFinset_eq_degree]; omega
    obtain ⟨v_y, hv⟩ := Finset.card_pos.mp hpos
    exact ⟨v_y, (mem_neighborFinset H y v_y).mp hv⟩
  obtain ⟨L', hdec', hyec2', hec_ne⟩ := exists_split_at_internal hclean_H.1 hvy hyec0
  have huec0' : endCount L' u = 0 := by rw [hec_ne u huy, huec0]
  have hN_ec1' : ∀ z ∈ N, endCount L' z = 1 := fun z hz => by
    have hzy : z ≠ y := fun h => hna_uy (h ▸ (mem_neighborFinset B u z).mp hz)
    rw [hec_ne z hzy, hN_ec1 z hz]
  have hclean' : IsCleanDecomp H L' := by
    refine ⟨hdec', ?_, ?_⟩
    · intro z hz
      have hzy : z ≠ y := fun h => Nat.not_even_iff_odd.mpr (h ▸ hz)
        (by rw [deleteVertexEdges_degree_not_adj B hyu hna_uy]; exact hall_ev y)
      rw [hec_ne z hzy]; exact hclean_H.2.1 z hz
    · intro z hz
      by_cases hzy : z = y
      · rw [hzy, hyec2']; exact Or.inr rfl
      · rw [hec_ne z hzy]; exact hclean_H.2.2 z hz
  have hlen4 : L'.length = 4 := by
    have h2l := two_mul_length_of_clean hclean'
    have hodd_eq : Finset.univ.filter (fun z : W => Odd (H.degree z)) = N := by
      ext z; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hodd
        dsimp only [N]
        rw [neighborFinset_eq_erase_erase_of_deg6_card8 hcard hdu hyu hna_uy]
        refine Finset.mem_erase.mpr ⟨fun hzy => Nat.not_even_iff_odd.mpr (hzy ▸ hodd)
          (by rw [deleteVertexEdges_degree_not_adj B hyu hna_uy]; exact hall_ev y),
          Finset.mem_erase.mpr ⟨fun hzu => ?_, Finset.mem_univ z⟩⟩
        rw [hzu] at hodd
        change Odd ((deleteVertexEdges B u).degree u) at hodd
        rw [deleteVertexEdges_degree_self] at hodd
        exact Nat.not_even_iff_odd.mpr hodd ⟨0, rfl⟩
      · intro hz
        have huz := (mem_neighborFinset B u z).mp hz
        have hsub : H.degree z + 1 = B.degree z := deleteVertexEdges_degree_adj B huz
        have hpos : 0 < B.degree z := by
          rw [← B.card_neighborFinset_eq_degree]
          exact Finset.card_pos.mpr ⟨u, (mem_neighborFinset B z u).mpr huz.symm⟩
        rcases hall_ev z with ⟨m, hm⟩
        exact ⟨m - 1, by omega⟩
    have hev_eq : evenSupport H L' = {y} := by
      ext z; simp only [Finset.mem_singleton]
      constructor
      · intro hm
        have hz_ev := (mem_evenSupport.mp hm).1
        have hz_ec := (mem_evenSupport.mp hm).2
        by_contra hzy
        by_cases hzu : z = u
        · rw [hzu, huec0'] at hz_ec; omega
        · have hzN : z ∈ N := by
            dsimp only [N]
            rw [neighborFinset_eq_erase_erase_of_deg6_card8 hcard hdu hyu hna_uy]
            exact Finset.mem_erase.mpr ⟨hzy, Finset.mem_erase.mpr ⟨hzu, Finset.mem_univ z⟩⟩
          have hz_odd : Odd (H.degree z) := by
            have hm' : z ∈ Finset.univ.filter (fun z : W => Odd (H.degree z)) := by rw [hodd_eq]; exact hzN
            exact (Finset.mem_filter.mp hm').2
          exact Nat.not_even_iff_odd.mpr hz_odd hz_ev
      · intro hzy; rw [hzy]
        exact mem_evenSupport.mpr ⟨by rw [deleteVertexEdges_degree_not_adj B hyu hna_uy]; exact hall_ev y, by omega⟩
    change 2 * L'.length = (Finset.univ.filter (fun z : W => Odd (H.degree z))).card +
      2 * (evenSupport H L').card at h2l
    rw [hodd_eq, hev_eq, Finset.card_singleton] at h2l
    have hN6 : N.card = 6 := by rw [B.card_neighborFinset_eq_degree, hdu]
    omega
  -- Partition Fin 4 into the 2 pieces incident to y and the 2 pieces NOT incident to y!
  let Y_idx := Finset.univ.filter (fun i : Fin L'.length => ((L'.get i)).fst = y ∨ ((L'.get i)).snd = y)
  let NonY_idx := Finset.univ \ Y_idx
  have hY_card : Y_idx.card = 2 := by
    have hL_eq : L' = (List.finRange L'.length).map (fun i => (L'.get i)) := by
      apply List.ext_getElem <;> simp
    have hy2 := hyec2'
    rw [endCount] at hy2
    conv_lhs at hy2 => rw [hL_eq]
    rw [List.countP_map, List.countP_eq_length_filter,
      ← List.toFinset_card_of_nodup ((List.nodup_finRange _).filter _)] at hy2
    rw [← hy2]; congr 1; ext i
    simp only [Y_idx, List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and,
      Function.comp_apply, decide_eq_true_eq, Finset.mem_filter, Finset.mem_univ]
    exact ⟨fun h => h.elim (fun h' => Or.inl h'.symm) (fun h' => Or.inr h'.symm),
           fun h => h.elim (fun h' => Or.inl h'.symm) (fun h' => Or.inr h'.symm)⟩
  have hNonY_card : NonY_idx.card = 2 := by
    dsimp only [NonY_idx]
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, hY_card, hlen4]
  obtain ⟨ib, ic, hibc, hNonY_eq⟩ := Finset.card_eq_two.mp hNonY_card
  have hib_nony : ¬ (((L'.get ib)).fst = y ∨ ((L'.get ib)).snd = y) := by
    have hm : ib ∈ NonY_idx := by rw [hNonY_eq]; exact Finset.mem_insert_self ib {ic}
    intro hy; exact (Finset.mem_sdiff.mp hm).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ ib, hy⟩)
  have hic_nony : ¬ (((L'.get ic)).fst = y ∨ ((L'.get ic)).snd = y) := by
    have hm : ic ∈ NonY_idx := by rw [hNonY_eq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self ic)
    intro hy; exact (Finset.mem_sdiff.mp hm).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ ic, hy⟩)
  -- Every endpoint of (L'.get i) is in insert y N!
  have hend_in_yN : ∀ i : Fin L'.length,
      (((L'.get i)).fst = y ∨ ((L'.get i)).fst ∈ N) ∧ (((L'.get i)).snd = y ∨ ((L'.get i)).snd ∈ N) := by
    intro i
    have hm : ∀ z : W, ((L'.get i)).fst = z ∨ ((L'.get i)).snd = z → z = y ∨ z ∈ N := by
      intro z hz
      by_cases hzy : z = y
      · exact Or.inl hzy
      · right
        dsimp only [N]
        rw [neighborFinset_eq_erase_erase_of_deg6_card8 hcard hdu hyu hna_uy]
        refine Finset.mem_erase.mpr ⟨hzy, Finset.mem_erase.mpr ⟨fun hzu => ?_, Finset.mem_univ z⟩⟩
        have hpos : 0 < endCount L' u := by
          rw [endCount]
          exact List.countP_pos_iff.mpr ⟨(L'.get i), List.getElem_mem i.isLt, by
            simp only [decide_eq_true_eq]
            exact (hzu ▸ hz).elim (fun h => Or.inl h.symm) (fun h => Or.inr h.symm)⟩
        omega
    exact ⟨hm _ (Or.inl rfl), hm _ (Or.inr rfl)⟩
  -- Distinct pieces have distinct N-endpoints!
  have hpiece_of' : ∀ z ∈ N, ∃! i : Fin L'.length, ((L'.get i)).fst = z ∨ ((L'.get i)).snd = z :=
    fun z hz => endCount_eq_one_iff_unique_piece (hN_ec1' z hz)
  have hN_end_ne : ∀ {i j : Fin L'.length} {a b : W},
      i ≠ j → a ∈ N → (((L'.get i)).fst = a ∨ ((L'.get i)).snd = a) →
      (((L'.get j)).fst = b ∨ ((L'.get j)).snd = b) → a ≠ b := by
    intro i j a b hij haN ha hb hab
    subst hab
    obtain ⟨k, _, hk⟩ := hpiece_of' a haN
    exact hij ((hk i ha).trans (hk j hb).symm)
  -- The 4 endpoints of ib, ic are 4 distinct vertices in N!
  let b₁ := ((L'.get ib)).fst; let b₂ := ((L'.get ib)).snd
  let c₁ := ((L'.get ic)).fst; let c₂ := ((L'.get ic)).snd
  have hb1N : b₁ ∈ N := (hend_in_yN ib).1.resolve_left (fun h => hib_nony (Or.inl h))
  have hb2N : b₂ ∈ N := (hend_in_yN ib).2.resolve_left (fun h => hib_nony (Or.inr h))
  have hc1N : c₁ ∈ N := (hend_in_yN ic).1.resolve_left (fun h => hic_nony (Or.inl h))
  have hc2N : c₂ ∈ N := (hend_in_yN ic).2.resolve_left (fun h => hic_nony (Or.inr h))
  have h4_nd : [b₁, b₂, c₁, c₂].Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, not_false_eq_true, and_true]
    exact ⟨⟨((L'.get ib)).ne_ends, hN_end_ne hibc hb1N (Or.inl rfl) (Or.inl rfl),
        hN_end_ne hibc hb1N (Or.inl rfl) (Or.inr rfl)⟩,
      ⟨hN_end_ne hibc hb2N (Or.inr rfl) (Or.inl rfl),
        hN_end_ne hibc hb2N (Or.inr rfl) (Or.inr rfl)⟩,
      ((L'.get ic)).ne_ends⟩
  -- Since |S₆| ≤ 4 and u ∈ S₆ (u ∉ N), at least ONE of {b₁, b₂, c₁, c₂} has deg_B ≤ 4!
  have hex_low : ∃ z ∈ ({b₁, b₂, c₁, c₂} : Finset W), B.degree z ≤ 4 := by
    by_contra hall
    push Not at hall
    have hsub : ({u, b₁, b₂, c₁, c₂} : Finset W) ⊆ Finset.univ.filter (fun v : W => B.degree v = 6) := by
      intro z hz
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ z, ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | h4
      · exact hdu
      · have hgt := hall z (by simpa using h4)
        rcases allEven_card8_deg_cases hcard h2c hall_ev z with h | h | h <;> omega
    have hu_not4 : u ∉ ({b₁, b₂, c₁, c₂} : Finset W) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨((mem_neighborFinset B u b₁).mp hb1N).ne, ((mem_neighborFinset B u b₂).mp hb2N).ne,
        ((mem_neighborFinset B u c₁).mp hc1N).ne, ((mem_neighborFinset B u c₂).mp hc2N).ne⟩
    have hcard4 : ({b₁, b₂, c₁, c₂} : Finset W).card = 4 := by
      have hset : ({b₁, b₂, c₁, c₂} : Finset W) = [b₁, b₂, c₁, c₂].toFinset := by ext z; simp
      rw [hset, List.toFinset_card_of_nodup h4_nd]; rfl
    have hcard5 : ({u, b₁, b₂, c₁, c₂} : Finset W).card = 5 := by
      rw [Finset.card_insert_of_notMem hu_not4, hcard4]
    have hle := Finset.card_le_card hsub
    omega
  -- Pick x₀ (deg_B x₀ ≤ 4) from one of {ib, ic}, and x₁ from the OTHER of {ib, ic},
  -- so EVERY piece i : Fin 4 has a unique endpoint f(i) ∈ N \ {x₀, x₁}!
  obtain ⟨x₀, x₁, hx0N, hx1N, hdx0, hx0_ne_x1, f, hf_end, hf_inN, hf_not_x0, hf_not_x1⟩ :
      ∃ (x₀ x₁ : W), x₀ ∈ N ∧ x₁ ∈ N ∧ B.degree x₀ ≤ 4 ∧ x₀ ≠ x₁ ∧
      ∃ f : Fin L'.length → W,
        (∀ i, ((L'.get i)).fst = f i ∨ ((L'.get i)).snd = f i) ∧
        (∀ i, f i ∈ N) ∧ (∀ i, f i ≠ x₀) ∧ (∀ i, f i ≠ x₁) := by
    obtain ⟨z_low, hz_mem, hdz_low⟩ := hex_low
    -- Helper: for any i ∈ Y_idx, pick the endpoint ≠ y (which is in N and ≠ any endpoint of ib, ic!)
    let pickY : ∀ i : Fin L'.length, (((L'.get i)).fst = y ∨ ((L'.get i)).snd = y) → W :=
      fun i _ => if ((L'.get i)).fst = y then ((L'.get i)).snd else ((L'.get i)).fst
    have hpickY_spec : ∀ i (hi : ((L'.get i)).fst = y ∨ ((L'.get i)).snd = y),
        (((L'.get i)).fst = pickY i hi ∨ ((L'.get i)).snd = pickY i hi) ∧ pickY i hi ∈ N ∧
        pickY i hi ≠ b₁ ∧ pickY i hi ≠ b₂ ∧ pickY i hi ≠ c₁ ∧ pickY i hi ≠ c₂ := by
      intro i hi
      have hi_ib : i ≠ ib := fun h => hib_nony (h ▸ hi)
      have hi_ic : i ≠ ic := fun h => hic_nony (h ▸ hi)
      dsimp only [pickY]
      split_ifs with hf
      · have hsN : ((L'.get i)).snd ∈ N := (hend_in_yN i).2.resolve_left (fun hs => ((L'.get i)).ne_ends (hf.trans hs.symm))
        exact ⟨Or.inr rfl, hsN,
          hN_end_ne hi_ib hsN (Or.inr rfl) (Or.inl rfl), hN_end_ne hi_ib hsN (Or.inr rfl) (Or.inr rfl),
          hN_end_ne hi_ic hsN (Or.inr rfl) (Or.inl rfl), hN_end_ne hi_ic hsN (Or.inr rfl) (Or.inr rfl)⟩
      · have hfN : ((L'.get i)).fst ∈ N := (hend_in_yN i).1.resolve_left hf
        exact ⟨Or.inl rfl, hfN,
          hN_end_ne hi_ib hfN (Or.inl rfl) (Or.inl rfl), hN_end_ne hi_ib hfN (Or.inl rfl) (Or.inr rfl),
          hN_end_ne hi_ic hfN (Or.inl rfl) (Or.inl rfl), hN_end_ne hi_ic hfN (Or.inl rfl) (Or.inr rfl)⟩
    have hnd_e := h4_nd
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, not_false_eq_true, and_true] at hnd_e
    rcases hnd_e with ⟨⟨hb12, hb1c1, hb1c2⟩, ⟨hb2c1, hb2c2⟩, hc12⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz_mem
    rcases hz_mem with rfl | rfl | rfl | rfl
    · refine ⟨b₁, c₁, hb1N, hc1N, hdz_low, hb1c1,
        fun i => if i = ib then b₂ else if i = ic then c₂
          else if hi : ((L'.get i)).fst = y ∨ ((L'.get i)).snd = y then pickY i hi else b₂, ?_, ?_, ?_, ?_⟩
      · intro i; dsimp only; split_ifs with h1 h2 h3
        · exact h1 ▸ Or.inr rfl
        · exact h2 ▸ Or.inr rfl
        · exact (hpickY_spec i h3).1
        · exfalso
          have hm : i ∈ NonY_idx := Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, fun h => h3 (Finset.mem_filter.mp h).2⟩
          rw [hNonY_eq, Finset.mem_insert, Finset.mem_singleton] at hm
          exact hm.elim h1 h2
      · intro i; dsimp only; split_ifs with h1 h2 h3
        · exact hb2N
        · exact hc2N
        · exact (hpickY_spec i h3).2.1
        · exact hb2N
      · intro i; dsimp only; split_ifs with h1 h2 h3
        · exact Ne.symm hb12
        · exact Ne.symm hb1c2
        · exact (hpickY_spec i h3).2.2.1
        · exact Ne.symm hb12
      · intro i; dsimp only; split_ifs with h1 h2 h3
        · exact hb2c1
        · exact Ne.symm hc12
        · exact (hpickY_spec i h3).2.2.2.2.1
        · exact hb2c1
    · refine ⟨b₂, c₁, hb2N, hc1N, hdz_low, hb2c1,
        fun i => if i = ib then b₁ else if i = ic then c₂
          else if hi : ((L'.get i)).fst = y ∨ ((L'.get i)).snd = y then pickY i hi else b₁, ?_, ?_, ?_, ?_⟩
      · intro i; dsimp only; split_ifs with h1 h2 h3
        · exact h1 ▸ Or.inl rfl
        · exact h2 ▸ Or.inr rfl
        · exact (hpickY_spec i h3).1
        · exfalso
          have hm : i ∈ NonY_idx := Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, fun h => h3 (Finset.mem_filter.mp h).2⟩
          rw [hNonY_eq, Finset.mem_insert, Finset.mem_singleton] at hm
          exact hm.elim h1 h2
      · intro i; dsimp only; split_ifs with h1 h2 h3
        · exact hb1N
        · exact hc2N
        · exact (hpickY_spec i h3).2.1
        · exact hb1N
      · intro i; dsimp only; split_ifs with h1 h2 h3
        · exact hb12
        · exact Ne.symm hb2c2
        · exact (hpickY_spec i h3).2.2.2.1
        · exact hb12
      · intro i; dsimp only; split_ifs with h1 h2 h3
        · exact hb1c1
        · exact Ne.symm hc12
        · exact (hpickY_spec i h3).2.2.2.2.1
        · exact hb1c1
    · refine ⟨c₁, b₁, hc1N, hb1N, hdz_low, Ne.symm hb1c1,
        fun i => if i = ib then b₂ else if i = ic then c₂
          else if hi : ((L'.get i)).fst = y ∨ ((L'.get i)).snd = y then pickY i hi else b₂, ?_, ?_, ?_, ?_⟩
      · intro i; dsimp only; split_ifs with h1 h2 h3
        · exact h1 ▸ Or.inr rfl
        · exact h2 ▸ Or.inr rfl
        · exact (hpickY_spec i h3).1
        · exfalso
          have hm : i ∈ NonY_idx := Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, fun h => h3 (Finset.mem_filter.mp h).2⟩
          rw [hNonY_eq, Finset.mem_insert, Finset.mem_singleton] at hm
          exact hm.elim h1 h2
      · intro i; dsimp only; split_ifs with h1 h2 h3
        · exact hb2N
        · exact hc2N
        · exact (hpickY_spec i h3).2.1
        · exact hb2N
      · intro i; dsimp only; split_ifs with h1 h2 h3
        · exact hb2c1
        · exact Ne.symm hc12
        · exact (hpickY_spec i h3).2.2.2.2.1
        · exact hb2c1
      · intro i; dsimp only; split_ifs with h1 h2 h3
        · exact Ne.symm hb12
        · exact Ne.symm hb1c2
        · exact (hpickY_spec i h3).2.2.1
        · exact Ne.symm hb12
    · refine ⟨c₂, b₁, hc2N, hb1N, hdz_low, Ne.symm hb1c2,
        fun i => if i = ib then b₂ else if i = ic then c₁
          else if hi : ((L'.get i)).fst = y ∨ ((L'.get i)).snd = y then pickY i hi else b₂, ?_, ?_, ?_, ?_⟩
      · intro i; dsimp only; split_ifs with h1 h2 h3
        · exact h1 ▸ Or.inr rfl
        · exact h2 ▸ Or.inl rfl
        · exact (hpickY_spec i h3).1
        · exfalso
          have hm : i ∈ NonY_idx := Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, fun h => h3 (Finset.mem_filter.mp h).2⟩
          rw [hNonY_eq, Finset.mem_insert, Finset.mem_singleton] at hm
          exact hm.elim h1 h2
      · intro i; dsimp only; split_ifs with h1 h2 h3
        · exact hb2N
        · exact hc1N
        · exact (hpickY_spec i h3).2.1
        · exact hb2N
      · intro i; dsimp only; split_ifs with h1 h2 h3
        · exact hb2c2
        · exact hc12
        · exact (hpickY_spec i h3).2.2.2.2.2
        · exact hb2c2
      · intro i; dsimp only; split_ifs with h1 h2 h3
        · exact Ne.symm hb12
        · exact Ne.symm hb1c1
        · exact (hpickY_spec i h3).2.2.1
        · exact Ne.symm hb12
  -- 3-line pigeonhole: |Av(x₁)| ≥ 1 and |Av(x₀)| ≥ 2 ⇒ ∃ j₀ ≠ j₁ with x₀ ∉ (L'.get j₀) and x₁ ∉ (L'.get j₁)!
  have hx1_degH : H.degree x₁ ≤ 5 := by
    have h1 : H.degree x₁ + 1 = B.degree x₁ := deleteVertexEdges_degree_adj B ((mem_neighborFinset B u x₁).mp hx1N)
    have h2 := deg_le_six_of_allEven_card8 hcard h2c hall_ev x₁; omega
  have hx0_degH : H.degree x₀ ≤ 3 := by
    have h1 : H.degree x₀ + 1 = B.degree x₀ := deleteVertexEdges_degree_adj B ((mem_neighborFinset B u x₀).mp hx0N); omega
  obtain ⟨Av1, hAv1_spec, hAv1_card⟩ := exists_avoiding_pieces_card_ge hclean'.1 x₁
  have hec1 := hN_ec1' x₁ hx1N
  change L'.length - (H.degree x₁ + endCount L' x₁) / 2 ≤ Av1.card at hAv1_card
  obtain ⟨Av0, hAv0_spec, hAv0_card⟩ := exists_avoiding_pieces_card_ge hclean'.1 x₀
  have hec0 := hN_ec1' x₀ hx0N
  change L'.length - (H.degree x₀ + endCount L' x₀) / 2 ≤ Av0.card at hAv0_card
  obtain ⟨j₁, hj₁⟩ := Finset.card_pos.mp (by omega : 0 < Av1.card)
  have hx1_av : x₁ ∉ ((L'.get j₁)).walk.support := hAv1_spec j₁ hj₁
  have hav0_ne : (Av0.erase j₁).Nonempty := by
    rw [← Finset.card_pos]
    by_cases hm : j₁ ∈ Av0
    · rw [Finset.card_erase_of_mem hm]; omega
    · rw [Finset.erase_eq_of_notMem hm]; omega
  obtain ⟨j₀, hj₀⟩ := hav0_ne
  have hj01 : j₀ ≠ j₁ := (Finset.mem_erase.mp hj₀).1
  have hx0_av : x₀ ∉ ((L'.get j₀)).walk.support := hAv0_spec j₀ (Finset.mem_erase.mp hj₀).2
  -- Remaining 2 indices j₂, j₃:
  have hrem2 : (((Finset.univ : Finset (Fin L'.length)).erase j₀).erase j₁).card = 2 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hj01.symm, Finset.mem_univ j₁⟩),
      Finset.card_erase_of_mem (Finset.mem_univ j₀), Finset.card_univ, Fintype.card_fin, hlen4]
  obtain ⟨j₂, j₃, hj23, hj_eq⟩ := Finset.card_eq_two.mp hrem2
  have hj2_mem := Finset.mem_erase.mp (hj_eq.symm ▸ Finset.mem_insert_self j₂ {j₃})
  have hj3_mem := Finset.mem_erase.mp (hj_eq.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self j₃))
  have hj02 : j₀ ≠ j₂ := (Finset.mem_erase.mp hj2_mem.2).1.symm
  have hj12 : j₁ ≠ j₂ := hj2_mem.1.symm
  have hj03 : j₀ ≠ j₃ := (Finset.mem_erase.mp hj3_mem.2).1.symm
  have hj13 : j₁ ≠ j₃ := hj3_mem.1.symm
  have hf_inj : Function.Injective f := fun i j hij => by
    by_contra hne
    exact hN_end_ne hne (hf_inN i) (hf_end i) (hf_end j) hij
  let ext_rest : List (W × Fin L'.length) := [(f j₂, j₂), (f j₃, j₃)]
  have hnd_i : (j₀ :: j₁ :: ext_rest.map Prod.snd).Nodup := by
    simp [ext_rest, hj01, hj02, hj03, hj12, hj13, hj23]
  have hnd_v : (x₀ :: x₁ :: f j₀ :: f j₁ :: ext_rest.map Prod.fst).Nodup := by
    simp only [ext_rest, List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons,
      List.not_mem_nil, or_false, not_or, List.nodup_nil, not_false_eq_true, and_true]
    exact ⟨⟨hx0_ne_x1, (hf_not_x0 j₀).symm, (hf_not_x0 j₁).symm, (hf_not_x0 j₂).symm, (hf_not_x0 j₃).symm⟩,
      ⟨(hf_not_x1 j₀).symm, (hf_not_x1 j₁).symm, (hf_not_x1 j₂).symm, (hf_not_x1 j₃).symm⟩,
      ⟨fun h => hj01 (hf_inj h), fun h => hj02 (hf_inj h), fun h => hj03 (hf_inj h)⟩,
      ⟨fun h => hj12 (hf_inj h), fun h => hj13 (hf_inj h)⟩,
      fun h => hj23 (hf_inj h)⟩
  obtain ⟨L, hdec, hec_u, hec_nbr, hec_out⟩ :=
    insert_vertex_two_cont u L' hclean'.1 (f j₀) (f j₁) j₀ j₁ ext_rest x₀ x₁ hnd_v hnd_i
      ((mem_neighborFinset B u (f j₀)).mp (hf_inN j₀))
      ((mem_neighborFinset B u (f j₁)).mp (hf_inN j₁))
      ((mem_neighborFinset B u x₀).mp hx0N)
      ((mem_neighborFinset B u x₁).mp hx1N)
      (by intro p hp; simp only [ext_rest, List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl
          · exact (mem_neighborFinset B u (f j₂)).mp (hf_inN j₂)
          · exact (mem_neighborFinset B u (f j₃)).mp (hf_inN j₃))
      (hf_end j₀) (hf_end j₁)
      (by intro p hp; simp only [ext_rest, List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl; exact hf_end j₂; exact hf_end j₃)
      hx0_av hx1_av
  have hclean_L : IsCleanDecomp B L := by
    refine ⟨hdec, ?_, ?_⟩
    · intro z hz; exact absurd (hall_ev z) (Nat.not_even_iff_odd.mpr hz)
    · intro z _
      by_cases hzu : z = u
      · subst hzu; rw [hec_u, hdu]; simp [ext_rest]
      · by_cases hzN : z ∈ N
        · rw [hec_nbr z hzN, hN_ec1' z hzN]; split_ifs <;> simp
        · rw [hec_out z hzu hzN]
          have hzy : z = y := by
            by_contra hne
            exact hzN (by dsimp only [N]; rw [neighborFinset_eq_erase_erase_of_deg6_card8 hcard hdu hyu hna_uy]
                          exact Finset.mem_erase.mpr ⟨hne, Finset.mem_erase.mpr ⟨hzu, Finset.mem_univ z⟩⟩)
          rw [hzy, hyec2']; exact Or.inr rfl
  -- f j₀, f j₁, f j₂, f j₃ are 4 distinct vertices in Finset.univ.erase y with endCount L = 0!
  have hsub_rem : (Finset.univ.erase y) ∩ evenSupport B L ⊆
      (Finset.univ.erase y) \ {f j₀, f j₁, f j₂, f j₃} := by
    intro z hz
    rcases Finset.mem_inter.mp hz with ⟨hzU, hzS⟩
    refine Finset.mem_sdiff.mpr ⟨hzU, fun hzm => ?_⟩
    have hec := (mem_evenSupport.mp hzS).2
    have hzm' : z ∈ f j₀ :: f j₁ :: ext_rest.map Prod.fst := by
      simpa [ext_rest] using hzm
    have hzN : z ∈ N := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hzm
      rcases hzm with rfl | rfl | rfl | rfl <;> exact hf_inN _
    rw [hec_nbr z hzN, if_pos hzm', hN_ec1' z hzN] at hec
    omega
  have h4_sub : ({f j₀, f j₁, f j₂, f j₃} : Finset W) ⊆ Finset.univ.erase y := by
    intro z hz
    have hzN : z ∈ N := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl | rfl <;> exact hf_inN _
    exact Finset.mem_erase.mpr ⟨fun hzy => hna_uy (hzy ▸ (mem_neighborFinset B u z).mp hzN), Finset.mem_univ z⟩
  have h4_card : ({f j₀, f j₁, f j₂, f j₃} : Finset W).card = 4 := by
    have hnd4 : [f j₀, f j₁, f j₂, f j₃].Nodup := by
      simp [hf_inj.ne hj01, hf_inj.ne hj02, hf_inj.ne hj03, hf_inj.ne hj12, hf_inj.ne hj13, hf_inj.ne hj23]
    have hset : ({f j₀, f j₁, f j₂, f j₃} : Finset W) = [f j₀, f j₁, f j₂, f j₃].toFinset := by ext z; simp
    rw [hset, List.toFinset_card_of_nodup hnd4]; rfl
  have hcard_le : ((Finset.univ.erase y) ∩ evenSupport B L).card ≤ 3 := by
    calc ((Finset.univ.erase y) ∩ evenSupport B L).card
        ≤ ((Finset.univ.erase y) \ {f j₀, f j₁, f j₂, f j₃}).card := Finset.card_le_card hsub_rem
      _ = (Finset.univ.erase y).card - ({f j₀, f j₁, f j₂, f j₃} : Finset W).card :=
            Finset.card_sdiff_of_subset h4_sub
      _ = 3 := by rw [Finset.card_erase_of_mem (Finset.mem_univ y), Finset.card_univ, hcard, h4_card]
  exact ⟨L, hclean_L, by omega⟩

/- ## 6. Case `|B₀| = 7`, `5 ≤ |S₆| ≤ 7`: Complement Classification into the 8 `excFin8` Graphs -/

private lemma transfer_fin8_clean4 {W : Type*} [Fintype W] [DecidableEq W]
    {B : SimpleGraph W} [DecidableRel B.Adj]
    {ce : List (Fin 8 × Fin 8)}
    (hfin : ∃ L : List (PathPiece (fin8ComplGraph ce)),
      IsCleanDecomp (fin8ComplGraph ce) L ∧ ∀ z : Fin 8, endCount L z = if z.val < 4 then 2 else 0)
    (e : Fin 8 ≃ W)
    (hiso : ∀ a b : Fin 8, B.Adj (e a) (e b) ↔ (fin8ComplGraph ce).Adj a b)
    {y : W} (hy : (e.symm y).val < 4) :
    ∃ L : List (PathPiece B),
      IsCleanDecomp B L ∧ 2 * ((Finset.univ.erase y) ∩ evenSupport B L).card ≤ 7 := by
  classical
  obtain ⟨L0, hclean0, hec0⟩ := hfin
  let G0 := fin8ComplGraph ce
  let iso : G0 ≃g B :=
    { toEquiv := e
      map_rel_iff' := fun {a b} => hiso a b }
  let L : List (PathPiece B) := L0.map (PathPiece.map iso.toHom iso.injective)
  have hpd : PairwiseEdgeDisj L := hclean0.1.1.map iso.toHom iso.injective
  have hu : edgeUnion L = B.edgeSet := by
    ext ed
    induction ed using Sym2.ind with
    | _ u v =>
      simp only [edgeUnion, L, Set.mem_iUnion, List.mem_map, SimpleGraph.mem_edgeSet, exists_prop]
      constructor
      · rintro ⟨_, ⟨P, _, rfl⟩, he⟩
        exact (PathPiece.map iso.toHom iso.injective P).walk.edges_subset_edgeSet
          ((Walk.mem_edges_toSubgraph _).mp he)
      · intro huv
        have h0 : G0.Adj (e.symm u) (e.symm v) := (hiso (e.symm u) (e.symm v)).mp (by simpa using huv)
        have hm0 : s(e.symm u, e.symm v) ∈ edgeUnion L0 := hclean0.1.2.symm ▸ h0
        rcases Set.mem_iUnion₂.mp hm0 with ⟨P, hP, heP⟩
        refine ⟨PathPiece.map iso.toHom iso.injective P, ⟨P, hP, rfl⟩, ?_⟩
        rw [Walk.mem_edges_toSubgraph] at heP ⊢
        have hmap : Sym2.map iso.toHom s(e.symm u, e.symm v) ∈
            (P.walk.map iso.toHom).edges := by
          rw [Walk.edges_map]; exact List.mem_map.mpr ⟨_, heP, rfl⟩
        have hsym : Sym2.map iso.toHom s(e.symm u, e.symm v) = s(u, v) := by
          rw [Sym2.map_mk]; change s(e (e.symm u), e (e.symm v)) = s(u, v); simp
        rw [hsym] at hmap
        exact hmap
  have hec : ∀ z : W, endCount L z = if (e.symm z).val < 4 then 2 else 0 := by
    intro z
    have h1 : endCount L z = endCount L0 (e.symm z) := by
      have hgen : ∀ xs : List (PathPiece G0),
          endCount (xs.map (PathPiece.map iso.toHom iso.injective)) z = endCount xs (e.symm z) := by
        intro xs
        induction xs with
        | nil => simp [endCount]
        | cons P rest ih =>
          rw [List.map_cons, endCount_cons, endCount_cons, ih]
          have hf : (z = (PathPiece.map iso.toHom iso.injective P).fst) ↔ (e.symm z = P.fst) :=
            e.symm_apply_eq.symm
          have hs : (z = (PathPiece.map iso.toHom iso.injective P).snd) ↔ (e.symm z = P.snd) :=
            e.symm_apply_eq.symm
          simp only [hf, hs]
      exact hgen L0
    rw [h1, hec0 (e.symm z)]
  have hdeg_eq : ∀ z : W, B.degree z = G0.degree (e.symm z) := fun z => by
    have h := iso.degree_eq (e.symm z)
    have h1 : iso (e.symm z) = z := e.apply_symm_apply z
    rw [h1] at h
    exact h
  have hclean_L : IsCleanDecomp B L := by
    refine ⟨⟨hpd, hu⟩, ?_, ?_⟩
    · intro z hz
      rw [hdeg_eq z] at hz
      have h := hclean0.2.1 (e.symm z) hz
      rw [hec0 (e.symm z)] at h; split_ifs at h; omega
    · intro z _
      rw [hec z]; split_ifs; simp; simp
  have hsub : (Finset.univ.erase y) ∩ evenSupport B L ⊆
      ((Finset.univ.filter (fun a : Fin 8 => a.val < 4)).image e).erase y := by
    intro z hz
    rcases Finset.mem_inter.mp hz with ⟨hzy, hzS⟩
    have hze := (mem_evenSupport.mp hzS).2
    rw [hec z] at hze
    have hlt : (e.symm z).val < 4 := by by_contra hge; rw [if_neg hge] at hze; omega
    exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hzy).1,
      Finset.mem_image.mpr ⟨e.symm z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, e.apply_symm_apply z⟩⟩
  have hy_in_img : y ∈ (Finset.univ.filter (fun a : Fin 8 => a.val < 4)).image e :=
    Finset.mem_image.mpr ⟨e.symm y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩, e.apply_symm_apply y⟩
  have hcard4 : (Finset.univ.filter (fun a : Fin 8 => a.val < 4)).card = 4 := by decide
  have hcard_le : ((Finset.univ.erase y) ∩ evenSupport B L).card ≤ 3 := by
    calc ((Finset.univ.erase y) ∩ evenSupport B L).card
        ≤ (((Finset.univ.filter (fun a : Fin 8 => a.val < 4)).image e).erase y).card :=
            Finset.card_le_card hsub
      _ = ((Finset.univ.filter (fun a : Fin 8 => a.val < 4)).image e).card - 1 :=
            Finset.card_erase_of_mem hy_in_img
      _ = 3 := by rw [Finset.card_image_of_injective _ e.injective, hcard4]
  exact ⟨L, hclean_L, by omega⟩

/-- Build a `Fin 8 ≃ W` bijection from 8 pairwise distinct vertices of a `card = 8` type `W`. -/
private noncomputable def mkFin8Equiv {W : Type*} [Fintype W] [DecidableEq W]
    (hcard : Fintype.card W = 8) (v0 v1 v2 v3 v4 v5 v6 v7 : W)
    (hnd : [v0, v1, v2, v3, v4, v5, v6, v7].Nodup) : Fin 8 ≃ W :=
  let f : Fin 8 → W := ![v0, v1, v2, v3, v4, v5, v6, v7]
  have hf_inj : Function.Injective f := by
    intro a b hab
    have hlen : [v0, v1, v2, v3, v4, v5, v6, v7].length = 8 := rfl
    have hget : ∀ k : Fin 8, f k = [v0, v1, v2, v3, v4, v5, v6, v7][k.val]'(by omega) := by
      intro k; fin_cases k <;> rfl
    rw [hget a, hget b] at hab
    rw [List.nodup_iff_injective_getElem] at hnd
    have := Fin.mk.inj (@hnd ⟨a.val, by omega⟩ ⟨b.val, by omega⟩ hab)
    exact Fin.ext this
  Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, by rw [Fintype.card_fin, hcard]⟩)

/-- Complement-matching helper: if `T ⊆ S₆` is a set of `deg-6` vertices whose complement-neighbors
all stay inside `T` and `|T| = 2`, then `T = {a, b}` with `¬ B.Adj a b`. -/
private lemma compl_matching_pair {W : Type*} [Fintype W] [DecidableEq W]
    {B : SimpleGraph W} [DecidableRel B.Adj]
    (hcard : Fintype.card W = 8)
    {T : Finset W} (hT2 : T.card = 2)
    (hT6 : ∀ x ∈ T, B.degree x = 6)
    (hclosed : ∀ x ∈ T, ∀ z : W, z ≠ x → ¬ B.Adj x z → z ∈ T) :
    ∃ a b : W, a ≠ b ∧ T = {a, b} ∧ ¬ B.Adj a b := by
  obtain ⟨a, b, hab, hTab⟩ := Finset.card_eq_two.mp hT2
  have haT : a ∈ T := hTab.symm ▸ Finset.mem_insert_self a {b}
  obtain ⟨z, ⟨hza, hna⟩, _⟩ := unique_nonAdj_of_deg6_card8 hcard (hT6 a haT)
  have hzT : z ∈ T := hclosed a haT z hza hna
  rw [hTab, Finset.mem_insert, Finset.mem_singleton] at hzT
  have hzb : z = b := hzT.resolve_left hza
  exact ⟨a, b, hab, hTab, hzb ▸ hna⟩

/-- Complement-matching helper for `|T| = 4`: splits into two disjoint non-adjacent pairs! -/
private lemma compl_matching_four {W : Type*} [Fintype W] [DecidableEq W]
    {B : SimpleGraph W} [DecidableRel B.Adj]
    (hcard : Fintype.card W = 8)
    {T : Finset W} (hT4 : T.card = 4)
    (hT6 : ∀ x ∈ T, B.degree x = 6)
    (hclosed : ∀ x ∈ T, ∀ z : W, z ≠ x → ¬ B.Adj x z → z ∈ T) :
    ∃ a b c d : W, [a, b, c, d].Nodup ∧ T = {a, b, c, d} ∧ ¬ B.Adj a b ∧ ¬ B.Adj c d := by
  obtain ⟨a, haT⟩ := Finset.card_pos.mp (by omega : 0 < T.card)
  obtain ⟨b, ⟨hba, hna_ab⟩, huniq_a⟩ := unique_nonAdj_of_deg6_card8 hcard (hT6 a haT)
  have hbT : b ∈ T := hclosed a haT b hba hna_ab
  let T' := (T.erase a).erase b
  have hT'2 : T'.card = 2 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hba, hbT⟩),
      Finset.card_erase_of_mem haT, hT4]
  have hT'closed : ∀ x ∈ T', ∀ z : W, z ≠ x → ¬ B.Adj x z → z ∈ T' := by
    intro x hx z hzx hna
    have hxT : x ∈ T := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).2
    have hxb : x ≠ b := (Finset.mem_erase.mp hx).1
    have hxa : x ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
    have hzT : z ∈ T := hclosed x hxT z hzx hna
    have hza : z ≠ a := fun h => hxb (huniq_a x ⟨hxa, fun hadj => hna (h ▸ hadj.symm)⟩)
    obtain ⟨w, ⟨hwb, hna_bw⟩, huniq_b⟩ := unique_nonAdj_of_deg6_card8 hcard (hT6 b hbT)
    have hwa : w = a := (huniq_b a ⟨hba.symm, fun hadj => hna_ab hadj.symm⟩).symm
    have hzb : z ≠ b := fun h => hxa ((huniq_b x ⟨hxb, fun hadj => hna (h ▸ hadj.symm)⟩).trans hwa)
    exact Finset.mem_erase.mpr ⟨hzb, Finset.mem_erase.mpr ⟨hza, hzT⟩⟩
  obtain ⟨c, d, hcd, hT'cd, hna_cd⟩ :=
    compl_matching_pair hcard hT'2 (fun x hx => hT6 x (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).2) hT'closed
  have hc_mem : c ∈ T' := hT'cd.symm ▸ Finset.mem_insert_self c {d}
  have hd_mem : d ∈ T' := hT'cd.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self d)
  have hcb : c ≠ b := (Finset.mem_erase.mp hc_mem).1
  have hca : c ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hc_mem).2).1
  have hdb : d ≠ b := (Finset.mem_erase.mp hd_mem).1
  have hda : d ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hd_mem).2).1
  have hT_eq : T = {a, b, c, d} := by
    ext x
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hx
      by_cases hxa : x = a
      · exact Or.inl hxa
      · by_cases hxb : x = b
        · exact Or.inr (Or.inl hxb)
        · have hx' : x ∈ T' := Finset.mem_erase.mpr ⟨hxb, Finset.mem_erase.mpr ⟨hxa, hx⟩⟩
          rw [hT'cd, Finset.mem_insert, Finset.mem_singleton] at hx'
          exact Or.inr (Or.inr hx')
    · rintro (rfl | rfl | rfl | rfl)
      · exact haT
      · exact hbT
      · exact (Finset.mem_erase.mp (Finset.mem_erase.mp hc_mem).2).2
      · exact (Finset.mem_erase.mp (Finset.mem_erase.mp hd_mem).2).2
  exact ⟨a, b, c, d, by simp [hba.symm, hca.symm, hda.symm, hcb.symm, hdb.symm, hcd], hT_eq, hna_ab, hna_cd⟩

/-- Helper to prove `B.Adj (e a) (e b) ↔ (fin8ComplGraph ce).Adj a b` from:
1. Every edge `(p, q) ∈ ce` is a non-edge of `B` at `(e p, e q)`, AND
2. Every vertex `a : Fin 8` has `B.degree (e a) = (fin8ComplGraph ce).degree a`!
(Since `B` has `≤` edges of `fin8ComplGraph ce` and equal degree sum, they are EQUAL!) -/
private lemma iso_fin8ComplGraph_of_nonAdj_and_deg {W : Type*} [Fintype W] [DecidableEq W]
    {B : SimpleGraph W} [DecidableRel B.Adj]
    (ce : List (Fin 8 × Fin 8)) (e : Fin 8 ≃ W)
    (hna : ∀ p ∈ ce, ¬ B.Adj (e p.1) (e p.2))
    (hdeg : ∀ a : Fin 8, B.degree (e a) = (fin8ComplGraph ce).degree a) :
    ∀ a b : Fin 8, B.Adj (e a) (e b) ↔ (fin8ComplGraph ce).Adj a b := by
  let G0 := fin8ComplGraph ce
  have hle : ∀ a b : Fin 8, B.Adj (e a) (e b) → G0.Adj a b := by
    intro a b hab
    refine ⟨fun h => hab.ne (congrArg e h), fun p hp heq => ?_⟩
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hna p hp hab
    · exact hna p hp hab.symm
  have hsub_nbr : ∀ a : Fin 8, (B.neighborFinset (e a)).map e.symm.toEmbedding ⊆ G0.neighborFinset a := by
    intro a b hb
    rw [Finset.mem_map] at hb
    rcases hb with ⟨w, hw, rfl⟩
    rw [mem_neighborFinset] at hw ⊢
    exact hle a (e.symm w) (by simpa using hw)
  have heq_nbr : ∀ a : Fin 8, (B.neighborFinset (e a)).map e.symm.toEmbedding = G0.neighborFinset a := by
    intro a
    apply Finset.eq_of_subset_of_card_le (hsub_nbr a)
    rw [Finset.card_map, B.card_neighborFinset_eq_degree, G0.card_neighborFinset_eq_degree, hdeg a]
  intro a b
  constructor
  · exact hle a b
  · intro hab
    have hb : b ∈ (B.neighborFinset (e a)).map e.symm.toEmbedding := by
      rw [heq_nbr a]; exact (mem_neighborFinset G0 a b).mpr hab
    rw [Finset.mem_map] at hb
    rcases hb with ⟨w, hw, heqw⟩
    have hwe : w = e b := by simpa using congrArg e heqw
    exact hwe ▸ (mem_neighborFinset B (e a) w).mp hw

private lemma card7_ge5_low1 {W : Type*} [Fintype W] [DecidableEq W]
    {B : SimpleGraph W} [DecidableRel B.Adj]
    (hcard : Fintype.card W = 8) (h2c : IsTwoConnected B)
    (hall_ev : ∀ v : W, Even (B.degree v))
    {y : W} (hdy : B.degree y < 6)
    (hL1 : (Finset.univ.filter (fun v : W => B.degree v < 6)).card = 1) :
    ∃ L : List (PathPiece B),
      IsCleanDecomp B L ∧ 2 * ((Finset.univ.erase y) ∩ evenSupport B L).card ≤ 7 := by
  classical
  let S6 := Finset.univ.filter (fun v : W => B.degree v = 6)
  let Low := Finset.univ.filter (fun v : W => B.degree v < 6)
  have hy_Low : y ∈ Low := Finset.mem_filter.mpr ⟨Finset.mem_univ y, hdy⟩
  let cN (v : W) : Finset W := (Finset.univ.erase v) \ B.neighborFinset v
  have hcN_mem : ∀ v z : W, z ∈ cN v ↔ z ≠ v ∧ ¬ B.Adj v z := fun v z => by simp [cN, mem_neighborFinset]
  have hcN_card : ∀ v : W, (cN v).card = 7 - B.degree v := fun v => by
    have hsub : B.neighborFinset v ⊆ Finset.univ.erase v := fun z hz =>
      Finset.mem_erase.mpr ⟨((mem_neighborFinset B v z).mp hz).ne.symm, Finset.mem_univ z⟩
    rw [Finset.card_sdiff_of_subset hsub, Finset.card_erase_of_mem (Finset.mem_univ v),
      Finset.card_univ, hcard, B.card_neighborFinset_eq_degree]
  let Used := Low ∪ Low.biUnion (fun u => cN u ∩ S6)
  have hRest_S6 : ∀ x ∈ Finset.univ \ Used, B.degree x = 6 := by
    intro x hx
    have hnotLow : x ∉ Low := fun h => (Finset.mem_sdiff.mp hx).2 (Finset.mem_union_left _ h)
    have hle := deg_le_six_of_allEven_card8 hcard h2c hall_ev x
    have hge : ¬ B.degree x < 6 := fun h => hnotLow (Finset.mem_filter.mpr ⟨Finset.mem_univ x, h⟩)
    omega
  have hRest_closed : ∀ x ∈ Finset.univ \ Used, ∀ z : W, z ≠ x → ¬ B.Adj x z → z ∈ Finset.univ \ Used := by
    intro x hx z hzx hna
    have hx6 := hRest_S6 x hx
    have hxS6 : x ∈ S6 := Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx6⟩
    have hx_notU := (Finset.mem_sdiff.mp hx).2
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, fun hzU => ?_⟩
    rcases Finset.mem_union.mp hzU with hzLow | hzBi
    · exact hx_notU (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨z, hzLow,
        Finset.mem_inter.mpr ⟨(hcN_mem z x).mpr ⟨hzx.symm, fun h => hna h.symm⟩, hxS6⟩⟩))
    · rcases Finset.mem_biUnion.mp hzBi with ⟨u, huLow, hzu⟩
      have hz6 : B.degree z = 6 := (Finset.mem_filter.mp (Finset.mem_inter.mp hzu).2).2
      have h1 := (hcN_mem u z).mp (Finset.mem_inter.mp hzu).1
      obtain ⟨w, _, huniq⟩ := unique_nonAdj_of_deg6_card8 hcard hz6
      have hxu : x = u := (huniq x ⟨hzx.symm, fun h => hna h.symm⟩).trans
        (huniq u ⟨h1.1.symm, fun h => h1.2 h.symm⟩).symm
      exact hx_notU (Finset.mem_union_left _ (hxu ▸ huLow))
  -- ============== |Low| = 1: Low = {v0} (v0 = y) ==============
  · have hLow_eq : Low = {y} := by
      obtain ⟨v0, hv0⟩ := Finset.card_eq_one.mp hL1
      have : y = v0 := Finset.mem_singleton.mp (hv0 ▸ hy_Low)
      exact this ▸ hv0
    have hcN_sub_S6 : cN y ⊆ S6 := by
      intro z hz
      have hzy := ((hcN_mem y z).mp hz).1
      have hz_notLow : z ∉ Low := by rw [hLow_eq, Finset.mem_singleton]; exact hzy
      have hle := deg_le_six_of_allEven_card8 hcard h2c hall_ev z
      have hge : ¬ B.degree z < 6 := fun h => hz_notLow (Finset.mem_filter.mpr ⟨Finset.mem_univ z, h⟩)
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ z, by omega⟩
    have hUsed_eq : Used = insert y (cN y) := by
      simp [Used, hLow_eq, Finset.inter_eq_left.mpr hcN_sub_S6]
    have hy_not_cN : y ∉ cN y := fun h => ((hcN_mem y y).mp h).1 rfl
    rcases allEven_card8_deg_cases hcard h2c hall_ev y with hdy2 | hdy4 | hdy6
    · -- deg y = 2 ⇒ |cN y| = 5 ⇒ Graph 2!
      have hc5 : (cN y).card = 5 := by rw [hcN_card y, hdy2]
      have hU6 : Used.card = 6 := by rw [hUsed_eq, Finset.card_insert_of_notMem hy_not_cN, hc5]
      have hRest2 : (Finset.univ \ Used).card = 2 := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hcard, hU6]
      obtain ⟨v6, v7, hv67, hR67, hna67⟩ := compl_matching_pair hcard hRest2 hRest_S6 hRest_closed
      obtain ⟨l, hl_nd, hl_eq⟩ : ∃ l : List W, l.Nodup ∧ l.toFinset = cN y :=
        ⟨(cN y).toList, Finset.nodup_toList _, Finset.toList_toFinset _⟩
      have hl_len : l.length = 5 := by rw [← List.toFinset_card_of_nodup hl_nd, hl_eq, hc5]
      rcases l with _ | ⟨v1, _ | ⟨v2, _ | ⟨v3, _ | ⟨v4, _ | ⟨v5, _ | _⟩⟩⟩⟩⟩ <;> simp at hl_len
      have hnd8 : [y, v1, v2, v3, v4, v5, v6, v7].Nodup := by
        have hmem_cN : ∀ z ∈ [v1, v2, v3, v4, v5], z ∈ cN y := fun z hz => hl_eq ▸ List.mem_toFinset.mpr hz
        have hmem_R : ∀ z ∈ [v6, v7], z ∈ Finset.univ \ Used := fun z hz => by
          rw [hR67]; simpa using hz
        have hdisj_y : ∀ z ∈ [v1, v2, v3, v4, v5, v6, v7], y ≠ z := by
          intro z hz heq; subst heq
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
          rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact hy_not_cN (hmem_cN _ (by simp))
          · exact hy_not_cN (hmem_cN _ (by simp))
          · exact hy_not_cN (hmem_cN _ (by simp))
          · exact hy_not_cN (hmem_cN _ (by simp))
          · exact hy_not_cN (hmem_cN _ (by simp))
          · exact (Finset.mem_sdiff.mp (hmem_R _ (by simp))).2 (hUsed_eq.symm ▸ Finset.mem_insert_self _ _)
          · exact (Finset.mem_sdiff.mp (hmem_R _ (by simp))).2 (hUsed_eq.symm ▸ Finset.mem_insert_self _ _)
        have hdisj_cNR : ∀ a ∈ [v1, v2, v3, v4, v5], ∀ b ∈ [v6, v7], a ≠ b := by
          intro a ha b hb heq; subst heq
          exact (Finset.mem_sdiff.mp (hmem_R a hb)).2 (hUsed_eq.symm ▸ Finset.mem_insert_of_mem (hmem_cN a ha))
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, not_false_eq_true, and_true] at hl_nd ⊢
        refine ⟨⟨hdisj_y _ (by simp), hdisj_y _ (by simp), hdisj_y _ (by simp), hdisj_y _ (by simp),
          hdisj_y _ (by simp), hdisj_y _ (by simp), hdisj_y _ (by simp)⟩,
          ⟨hl_nd.1.1, hl_nd.1.2.1, hl_nd.1.2.2.1, hl_nd.1.2.2.2, hdisj_cNR _ (by simp) _ (by simp), hdisj_cNR _ (by simp) _ (by simp)⟩,
          ⟨hl_nd.2.1.1, hl_nd.2.1.2.1, hl_nd.2.1.2.2, hdisj_cNR _ (by simp) _ (by simp), hdisj_cNR _ (by simp) _ (by simp)⟩,
          ⟨hl_nd.2.2.1.1, hl_nd.2.2.1.2, hdisj_cNR _ (by simp) _ (by simp), hdisj_cNR _ (by simp) _ (by simp)⟩,
          ⟨hl_nd.2.2.2, hdisj_cNR _ (by simp) _ (by simp), hdisj_cNR _ (by simp) _ (by simp)⟩,
          ⟨hdisj_cNR _ (by simp) _ (by simp), hdisj_cNR _ (by simp) _ (by simp)⟩, hv67⟩
      let e := mkFin8Equiv hcard y v1 v2 v3 v4 v5 v6 v7 hnd8
      have he0 : e 0 = y := rfl
      have hna : ∀ p ∈ ([(0,1),(0,2),(0,3),(0,4),(0,5),(6,7)] : List (Fin 8 × Fin 8)), ¬ B.Adj (e p.1) (e p.2) := by
        intro p hp
        have hcN_na : ∀ z ∈ [v1, v2, v3, v4, v5], ¬ B.Adj y z := fun z hz =>
          ((hcN_mem y z).mp (hl_eq ▸ List.mem_toFinset.mpr hz)).2
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
        · exact hcN_na v1 (by simp)
        · exact hcN_na v2 (by simp)
        · exact hcN_na v3 (by simp)
        · exact hcN_na v4 (by simp)
        · exact hcN_na v5 (by simp)
        · exact hna67
      have hdeg : ∀ a : Fin 8, B.degree (e a) = (fin8ComplGraph [(0,1),(0,2),(0,3),(0,4),(0,5),(6,7)]).degree a := by
        have hS6_v : ∀ z ∈ [v1, v2, v3, v4, v5], B.degree z = 6 := fun z hz =>
          (Finset.mem_filter.mp (hcN_sub_S6 (hl_eq ▸ List.mem_toFinset.mpr hz))).2
        have hR_v : ∀ z ∈ [v6, v7], B.degree z = 6 := fun z hz =>
          hRest_S6 z (hR67.symm ▸ by simpa using hz)
        intro a; fin_cases a
        · exact hdy2.trans (by decide)
        · exact (hS6_v v1 (by simp)).trans (by decide)
        · exact (hS6_v v2 (by simp)).trans (by decide)
        · exact (hS6_v v3 (by simp)).trans (by decide)
        · exact (hS6_v v4 (by simp)).trans (by decide)
        · exact (hS6_v v5 (by simp)).trans (by decide)
        · exact (hR_v v6 (by simp)).trans (by decide)
        · exact (hR_v v7 (by simp)).trans (by decide)
      exact transfer_fin8_clean4 excFin8_2 e (iso_fin8ComplGraph_of_nonAdj_and_deg _ e hna hdeg)
        (by rw [← he0, Equiv.symm_apply_apply]; decide)
    · -- deg y = 4 ⇒ |cN y| = 3, |Rest| = 4 ⇒ Graph 1!
      have hc3 : (cN y).card = 3 := by rw [hcN_card y, hdy4]
      have hU4 : Used.card = 4 := by rw [hUsed_eq, Finset.card_insert_of_notMem hy_not_cN, hc3]
      have hRest4 : (Finset.univ \ Used).card = 4 := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hcard, hU4]
      obtain ⟨v4, v5, v6, v7, hnd4, hR4, hna45, hna67⟩ :=
        compl_matching_four hcard hRest4 hRest_S6 hRest_closed
      obtain ⟨l, hl_nd, hl_eq⟩ : ∃ l : List W, l.Nodup ∧ l.toFinset = cN y :=
        ⟨(cN y).toList, Finset.nodup_toList _, Finset.toList_toFinset _⟩
      have hl_len : l.length = 3 := by rw [← List.toFinset_card_of_nodup hl_nd, hl_eq, hc3]
      rcases l with _ | ⟨v1, _ | ⟨v2, _ | ⟨v3, _ | _⟩⟩⟩ <;> simp at hl_len
      have hnd8 : [y, v1, v2, v3, v4, v5, v6, v7].Nodup := by
        have hmem_cN : ∀ z ∈ [v1, v2, v3], z ∈ cN y := fun z hz => hl_eq ▸ List.mem_toFinset.mpr hz
        have hmem_R : ∀ z ∈ [v4, v5, v6, v7], z ∈ Finset.univ \ Used := fun z hz => by
          rw [hR4]; simpa using hz
        have hdisj_y : ∀ z ∈ [v1, v2, v3, v4, v5, v6, v7], y ≠ z := by
          intro z hz heq; subst heq
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
          rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact hy_not_cN (hmem_cN _ (by simp))
          · exact hy_not_cN (hmem_cN _ (by simp))
          · exact hy_not_cN (hmem_cN _ (by simp))
          · exact (Finset.mem_sdiff.mp (hmem_R _ (by simp))).2 (hUsed_eq.symm ▸ Finset.mem_insert_self _ _)
          · exact (Finset.mem_sdiff.mp (hmem_R _ (by simp))).2 (hUsed_eq.symm ▸ Finset.mem_insert_self _ _)
          · exact (Finset.mem_sdiff.mp (hmem_R _ (by simp))).2 (hUsed_eq.symm ▸ Finset.mem_insert_self _ _)
          · exact (Finset.mem_sdiff.mp (hmem_R _ (by simp))).2 (hUsed_eq.symm ▸ Finset.mem_insert_self _ _)
        have hdisj_cNR : ∀ a ∈ [v1, v2, v3], ∀ b ∈ [v4, v5, v6, v7], a ≠ b := by
          intro a ha b hb heq; subst heq
          exact (Finset.mem_sdiff.mp (hmem_R a hb)).2 (hUsed_eq.symm ▸ Finset.mem_insert_of_mem (hmem_cN a ha))
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, not_false_eq_true, and_true] at hl_nd hnd4 ⊢
        refine ⟨⟨hdisj_y _ (by simp), hdisj_y _ (by simp), hdisj_y _ (by simp), hdisj_y _ (by simp),
          hdisj_y _ (by simp), hdisj_y _ (by simp), hdisj_y _ (by simp)⟩,
          ⟨hl_nd.1.1, hl_nd.1.2, hdisj_cNR _ (by simp) _ (by simp), hdisj_cNR _ (by simp) _ (by simp),
            hdisj_cNR _ (by simp) _ (by simp), hdisj_cNR _ (by simp) _ (by simp)⟩,
          ⟨hl_nd.2, hdisj_cNR _ (by simp) _ (by simp), hdisj_cNR _ (by simp) _ (by simp),
            hdisj_cNR _ (by simp) _ (by simp), hdisj_cNR _ (by simp) _ (by simp)⟩,
          ⟨hdisj_cNR _ (by simp) _ (by simp), hdisj_cNR _ (by simp) _ (by simp),
            hdisj_cNR _ (by simp) _ (by simp), hdisj_cNR _ (by simp) _ (by simp)⟩, hnd4⟩
      let e := mkFin8Equiv hcard y v1 v2 v3 v4 v5 v6 v7 hnd8
      have he0 : e 0 = y := rfl
      have hna : ∀ p ∈ ([(0,1),(0,2),(0,3),(4,5),(6,7)] : List (Fin 8 × Fin 8)), ¬ B.Adj (e p.1) (e p.2) := by
        intro p hp
        have hcN_na : ∀ z ∈ [v1, v2, v3], ¬ B.Adj y z := fun z hz =>
          ((hcN_mem y z).mp (hl_eq ▸ List.mem_toFinset.mpr hz)).2
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl
        · exact hcN_na v1 (by simp)
        · exact hcN_na v2 (by simp)
        · exact hcN_na v3 (by simp)
        · exact hna45
        · exact hna67
      have hdeg : ∀ a : Fin 8, B.degree (e a) = (fin8ComplGraph [(0,1),(0,2),(0,3),(4,5),(6,7)]).degree a := by
        have hS6_v : ∀ z ∈ [v1, v2, v3], B.degree z = 6 := fun z hz =>
          (Finset.mem_filter.mp (hcN_sub_S6 (hl_eq ▸ List.mem_toFinset.mpr hz))).2
        have hR_v : ∀ z ∈ [v4, v5, v6, v7], B.degree z = 6 := fun z hz =>
          hRest_S6 z (hR4.symm ▸ by simpa using hz)
        intro a; fin_cases a
        · exact hdy4.trans (by decide)
        · exact (hS6_v v1 (by simp)).trans (by decide)
        · exact (hS6_v v2 (by simp)).trans (by decide)
        · exact (hS6_v v3 (by simp)).trans (by decide)
        · exact (hR_v v4 (by simp)).trans (by decide)
        · exact (hR_v v5 (by simp)).trans (by decide)
        · exact (hR_v v6 (by simp)).trans (by decide)
        · exact (hR_v v7 (by simp)).trans (by decide)
      exact transfer_fin8_clean4 excFin8_1 e (iso_fin8ComplGraph_of_nonAdj_and_deg _ e hna hdeg)
        (by rw [← he0, Equiv.symm_apply_apply]; decide)
    · omega
private lemma card7_ge5_low2 {W : Type*} [Fintype W] [DecidableEq W]
    {B : SimpleGraph W} [DecidableRel B.Adj]
    (hcard : Fintype.card W = 8) (h2c : IsTwoConnected B)
    (hall_ev : ∀ v : W, Even (B.degree v))
    {y : W} (hdy : B.degree y < 6)
    (hL2 : (Finset.univ.filter (fun v : W => B.degree v < 6)).card = 2) :
    ∃ L : List (PathPiece B),
      IsCleanDecomp B L ∧ 2 * ((Finset.univ.erase y) ∩ evenSupport B L).card ≤ 7 := by
  classical
  let S6 := Finset.univ.filter (fun v : W => B.degree v = 6)
  let Low := Finset.univ.filter (fun v : W => B.degree v < 6)
  have hS6_Low : S6.card + Low.card = 8 := by
    have h1 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset W)) (p := fun v => B.degree v = 6)
    have h2 : Finset.univ.filter (fun v : W => ¬ B.degree v = 6) = Low := by
      ext v; simp only [Low, Finset.mem_filter, Finset.mem_univ, true_and]
      have hle := deg_le_six_of_allEven_card8 hcard h2c hall_ev v; omega
    rw [h2, Finset.card_univ, hcard] at h1; exact h1
  have hy_Low : y ∈ Low := Finset.mem_filter.mpr ⟨Finset.mem_univ y, hdy⟩
  let cN (v : W) : Finset W := (Finset.univ.erase v) \ B.neighborFinset v
  have hcN_mem : ∀ v z : W, z ∈ cN v ↔ z ≠ v ∧ ¬ B.Adj v z := fun v z => by simp [cN, mem_neighborFinset]
  have hcN_card : ∀ v : W, (cN v).card = 7 - B.degree v := fun v => by
    have hsub : B.neighborFinset v ⊆ Finset.univ.erase v := fun z hz =>
      Finset.mem_erase.mpr ⟨((mem_neighborFinset B v z).mp hz).ne.symm, Finset.mem_univ z⟩
    rw [Finset.card_sdiff_of_subset hsub, Finset.card_erase_of_mem (Finset.mem_univ v),
      Finset.card_univ, hcard, B.card_neighborFinset_eq_degree]
  have hcN_disj : ∀ u₁ u₂ : W, u₁ ≠ u₂ → Disjoint (cN u₁ ∩ S6) (cN u₂ ∩ S6) := by
    intro u₁ u₂ hne; rw [Finset.disjoint_left]; intro x hx1 hx2
    have hx6 : B.degree x = 6 := (Finset.mem_filter.mp (Finset.mem_inter.mp hx1).2).2
    have h1 := (hcN_mem u₁ x).mp (Finset.mem_inter.mp hx1).1
    have h2 := (hcN_mem u₂ x).mp (Finset.mem_inter.mp hx2).1
    obtain ⟨w, _, huniq⟩ := unique_nonAdj_of_deg6_card8 hcard hx6
    exact hne ((huniq u₁ ⟨h1.1.symm, fun h => h1.2 h.symm⟩).trans (huniq u₂ ⟨h2.1.symm, fun h => h2.2 h.symm⟩).symm)
  let Used := Low ∪ Low.biUnion (fun u => cN u ∩ S6)
  have hRest_S6 : ∀ x ∈ Finset.univ \ Used, B.degree x = 6 := by
    intro x hx
    have hnotLow : x ∉ Low := fun h => (Finset.mem_sdiff.mp hx).2 (Finset.mem_union_left _ h)
    have hle := deg_le_six_of_allEven_card8 hcard h2c hall_ev x
    have hge : ¬ B.degree x < 6 := fun h => hnotLow (Finset.mem_filter.mpr ⟨Finset.mem_univ x, h⟩)
    omega
  have hRest_closed : ∀ x ∈ Finset.univ \ Used, ∀ z : W, z ≠ x → ¬ B.Adj x z → z ∈ Finset.univ \ Used := by
    intro x hx z hzx hna
    have hx6 := hRest_S6 x hx
    have hxS6 : x ∈ S6 := Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx6⟩
    have hx_notU := (Finset.mem_sdiff.mp hx).2
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, fun hzU => ?_⟩
    rcases Finset.mem_union.mp hzU with hzLow | hzBi
    · exact hx_notU (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨z, hzLow,
        Finset.mem_inter.mpr ⟨(hcN_mem z x).mpr ⟨hzx.symm, fun h => hna h.symm⟩, hxS6⟩⟩))
    · rcases Finset.mem_biUnion.mp hzBi with ⟨u, huLow, hzu⟩
      have hz6 : B.degree z = 6 := (Finset.mem_filter.mp (Finset.mem_inter.mp hzu).2).2
      have h1 := (hcN_mem u z).mp (Finset.mem_inter.mp hzu).1
      obtain ⟨w, _, huniq⟩ := unique_nonAdj_of_deg6_card8 hcard hz6
      have hxu : x = u := (huniq x ⟨hzx.symm, fun h => hna h.symm⟩).trans
        (huniq u ⟨h1.1.symm, fun h => h1.2 h.symm⟩).symm
      exact hx_notU (Finset.mem_union_left _ (hxu ▸ huLow))
  have hcN_S6_eq : ∀ u : W, cN u \ Low = cN u ∩ S6 := by
    intro u; ext z
    simp only [Finset.mem_sdiff, Finset.mem_inter, Low, S6, Finset.mem_filter, Finset.mem_univ, true_and]
    have hle := deg_le_six_of_allEven_card8 hcard h2c hall_ev z
    constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by omega⟩
  -- ============== |Low| = 2: Low = {v0, v1} (WLOG deg v0 ≤ deg v1) ==============
  · have hL2' : Low.card = 2 := hL2
    obtain ⟨u0, u1, hu01, hLow_u⟩ := Finset.card_eq_two.mp hL2'
    obtain ⟨v0, v1, hv01, hLow_eq, hdv_le⟩ :
        ∃ v0 v1 : W, v0 ≠ v1 ∧ Low = {v0, v1} ∧ B.degree v0 ≤ B.degree v1 := by
      by_cases hle : B.degree u0 ≤ B.degree u1
      · exact ⟨u0, u1, hu01, hLow_u, hle⟩
      · exact ⟨u1, u0, hu01.symm, by rw [hLow_u, Finset.pair_comm], by omega⟩
    have hv0_Low : v0 ∈ Low := hLow_eq.symm ▸ Finset.mem_insert_self v0 {v1}
    have hv1_Low : v1 ∈ Low := hLow_eq.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self v1)
    have hdv0_cases : B.degree v0 = 2 ∨ B.degree v0 = 4 := by
      have hlt := (Finset.mem_filter.mp hv0_Low).2
      rcases allEven_card8_deg_cases hcard h2c hall_ev v0 with h | h | h <;> omega
    have hdv1_cases : B.degree v1 = 2 ∨ B.degree v1 = 4 := by
      have hlt := (Finset.mem_filter.mp hv1_Low).2
      rcases allEven_card8_deg_cases hcard h2c hall_ev v1 with h | h | h <;> omega
    let A0 := cN v0 ∩ S6
    let A1 := cN v1 ∩ S6
    have hA_disj : Disjoint A0 A1 := hcN_disj v0 v1 hv01
    have hA_sub_S6 : A0 ∪ A1 ⊆ S6 := Finset.union_subset Finset.inter_subset_right Finset.inter_subset_right
    have hS6_card : S6.card = 6 := by omega
    have hA_sum_le : A0.card + A1.card ≤ 6 := by
      rw [← Finset.card_union_of_disjoint hA_disj]
      exact (Finset.card_le_card hA_sub_S6).trans (by rw [hS6_card])
    have hA0_card : A0.card = (7 - B.degree v0) - (if ¬ B.Adj v0 v1 then 1 else 0) := by
      dsimp only [A0]; rw [← hcN_S6_eq v0]
      have h1 : cN v0 ∩ Low = if ¬ B.Adj v0 v1 then {v1} else ∅ := by
        ext z; rw [Finset.mem_inter, hcN_mem, hLow_eq, Finset.mem_insert, Finset.mem_singleton]
        by_cases hna : ¬ B.Adj v0 v1
        · rw [if_pos hna, Finset.mem_singleton]
          exact ⟨fun ⟨⟨hz0, _⟩, h⟩ => h.resolve_left hz0, fun h => by rw [h]; exact ⟨⟨hv01.symm, hna⟩, Or.inr rfl⟩⟩
        · rw [if_neg hna]; simp only [Finset.notMem_empty, iff_false]; rintro ⟨⟨hz0, hnaz⟩, rfl | rfl⟩
          · exact hz0 rfl
          · exact hna hnaz
      have h2 := Finset.card_sdiff_add_card_inter (cN v0) Low
      rw [hcN_card v0, h1] at h2
      split_ifs at h2 ⊢ <;> simp at h2 <;> omega
    have hA1_card : A1.card = (7 - B.degree v1) - (if ¬ B.Adj v0 v1 then 1 else 0) := by
      dsimp only [A1]; rw [← hcN_S6_eq v1]
      have h1 : cN v1 ∩ Low = if ¬ B.Adj v0 v1 then {v0} else ∅ := by
        ext z; rw [Finset.mem_inter, hcN_mem, hLow_eq, Finset.mem_insert, Finset.mem_singleton]
        by_cases hna : ¬ B.Adj v0 v1
        · rw [if_pos hna, Finset.mem_singleton]
          exact ⟨fun ⟨⟨hz1, _⟩, h⟩ => h.resolve_right hz1,
            fun h => by rw [h]; exact ⟨⟨hv01, fun hadj => hna hadj.symm⟩, Or.inl rfl⟩⟩
        · rw [if_neg hna]; simp only [Finset.notMem_empty, iff_false]; rintro ⟨⟨hz1, hnaz⟩, rfl | rfl⟩
          · exact hna (fun hadj => hnaz hadj.symm)
          · exact hz1 rfl
      have h2 := Finset.card_sdiff_add_card_inter (cN v1) Low
      rw [hcN_card v1, h1] at h2
      split_ifs at h2 ⊢ <;> simp at h2 <;> omega
    have hy_in_01 : y = v0 ∨ y = v1 := by
      have := hy_Low; rw [hLow_eq, Finset.mem_insert, Finset.mem_singleton] at this; exact this
    have hUsed_eq : Used = {v0, v1} ∪ (A0 ∪ A1) := by
      simp [Used, hLow_eq, A0, A1]
    have hLow_disj_A : Disjoint ({v0, v1} : Finset W) (A0 ∪ A1) := by
      rw [Finset.disjoint_left]
      intro z hz1 hz2
      have hz6 : B.degree z = 6 := (Finset.mem_filter.mp (hA_sub_S6 hz2)).2
      have hzL : z ∈ Low := hLow_eq.symm ▸ hz1
      have hzlt : B.degree z < 6 := (Finset.mem_filter.mp hzL).2
      omega
    rcases hdv0_cases with hdv0 | hdv0 <;> rcases hdv1_cases with hdv1 | hdv1
    · -- deg = 2, 2: impossible since A0 + A1 ≥ 8 > 6!
      rw [hdv0] at hA0_card; rw [hdv1] at hA1_card
      split_ifs at hA0_card hA1_card <;> omega
    · -- deg = 2, 4: must have ¬ B.Adj v0 v1, |A0| = 4, |A1| = 2 ⇒ Graph 5!
      have hna01 : ¬ B.Adj v0 v1 := by
        by_contra hadj; rw [hdv0, if_neg (not_not.mpr hadj)] at hA0_card
        rw [hdv1, if_neg (not_not.mpr hadj)] at hA1_card; omega
      have hcA0 : A0.card = 4 := by rw [hA0_card, hdv0, if_pos hna01]
      have hcA1 : A1.card = 2 := by rw [hA1_card, hdv1, if_pos hna01]
      obtain ⟨l0, hl0_nd, hl0_eq⟩ : ∃ l : List W, l.Nodup ∧ l.toFinset = A0 :=
        ⟨A0.toList, Finset.nodup_toList _, Finset.toList_toFinset _⟩
      obtain ⟨l1, hl1_nd, hl1_eq⟩ : ∃ l : List W, l.Nodup ∧ l.toFinset = A1 :=
        ⟨A1.toList, Finset.nodup_toList _, Finset.toList_toFinset _⟩
      have hl0_len : l0.length = 4 := by rw [← List.toFinset_card_of_nodup hl0_nd, hl0_eq, hcA0]
      have hl1_len : l1.length = 2 := by rw [← List.toFinset_card_of_nodup hl1_nd, hl1_eq, hcA1]
      rcases l0 with _ | ⟨v2, _ | ⟨v3, _ | ⟨v4, _ | ⟨v5, _ | _⟩⟩⟩⟩ <;> simp at hl0_len
      rcases l1 with _ | ⟨v6, _ | ⟨v7, _ | _⟩⟩ <;> simp at hl1_len
      have hnd8 : [v0, v1, v2, v3, v4, v5, v6, v7].Nodup := by
        have hdisj_01_A0 : ∀ a ∈ [v0, v1], ∀ b ∈ [v2, v3, v4, v5], a ≠ b := fun a ha b hb heq =>
          Finset.disjoint_left.mp hLow_disj_A (by simpa using ha)
            (Finset.mem_union_left _ (heq ▸ hl0_eq ▸ List.mem_toFinset.mpr hb))
        have hdisj_01_A1 : ∀ a ∈ [v0, v1], ∀ b ∈ [v6, v7], a ≠ b := fun a ha b hb heq =>
          Finset.disjoint_left.mp hLow_disj_A (by simpa using ha)
            (Finset.mem_union_right _ (heq ▸ hl1_eq ▸ List.mem_toFinset.mpr hb))
        have hdisj_A0_A1 : ∀ a ∈ [v2, v3, v4, v5], ∀ b ∈ [v6, v7], a ≠ b := fun a ha b hb heq =>
          Finset.disjoint_left.mp hA_disj (hl0_eq ▸ List.mem_toFinset.mpr ha)
            (heq ▸ hl1_eq ▸ List.mem_toFinset.mpr hb)
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, not_false_eq_true, and_true] at hl0_nd hl1_nd ⊢
        refine ⟨⟨hv01, hdisj_01_A0 _ (by simp) _ (by simp), hdisj_01_A0 _ (by simp) _ (by simp),
          hdisj_01_A0 _ (by simp) _ (by simp), hdisj_01_A0 _ (by simp) _ (by simp),
          hdisj_01_A1 _ (by simp) _ (by simp), hdisj_01_A1 _ (by simp) _ (by simp)⟩,
          ⟨hdisj_01_A0 _ (by simp) _ (by simp), hdisj_01_A0 _ (by simp) _ (by simp),
          hdisj_01_A0 _ (by simp) _ (by simp), hdisj_01_A0 _ (by simp) _ (by simp),
          hdisj_01_A1 _ (by simp) _ (by simp), hdisj_01_A1 _ (by simp) _ (by simp)⟩,
          ⟨hl0_nd.1.1, hl0_nd.1.2.1, hl0_nd.1.2.2, hdisj_A0_A1 _ (by simp) _ (by simp), hdisj_A0_A1 _ (by simp) _ (by simp)⟩,
          ⟨hl0_nd.2.1.1, hl0_nd.2.1.2, hdisj_A0_A1 _ (by simp) _ (by simp), hdisj_A0_A1 _ (by simp) _ (by simp)⟩,
          ⟨hl0_nd.2.2, hdisj_A0_A1 _ (by simp) _ (by simp), hdisj_A0_A1 _ (by simp) _ (by simp)⟩,
          ⟨hdisj_A0_A1 _ (by simp) _ (by simp), hdisj_A0_A1 _ (by simp) _ (by simp)⟩, hl1_nd⟩
      let e := mkFin8Equiv hcard v0 v1 v2 v3 v4 v5 v6 v7 hnd8
      have hna : ∀ p ∈ ([(0,1),(0,2),(0,3),(0,4),(0,5),(1,6),(1,7)] : List (Fin 8 × Fin 8)), ¬ B.Adj (e p.1) (e p.2) := by
        intro p hp
        have hA0_na : ∀ z ∈ [v2, v3, v4, v5], ¬ B.Adj v0 z := fun z hz =>
          ((hcN_mem v0 z).mp (Finset.mem_inter.mp (hl0_eq ▸ List.mem_toFinset.mpr hz)).1).2
        have hA1_na : ∀ z ∈ [v6, v7], ¬ B.Adj v1 z := fun z hz =>
          ((hcN_mem v1 z).mp (Finset.mem_inter.mp (hl1_eq ▸ List.mem_toFinset.mpr hz)).1).2
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact hna01
        · exact hA0_na v2 (by simp)
        · exact hA0_na v3 (by simp)
        · exact hA0_na v4 (by simp)
        · exact hA0_na v5 (by simp)
        · exact hA1_na v6 (by simp)
        · exact hA1_na v7 (by simp)
      have hdeg : ∀ a : Fin 8, B.degree (e a) = (fin8ComplGraph [(0,1),(0,2),(0,3),(0,4),(0,5),(1,6),(1,7)]).degree a := by
        have hA0_6 : ∀ z ∈ [v2, v3, v4, v5], B.degree z = 6 := fun z hz => by
          have hm : z ∈ A0 := hl0_eq ▸ List.mem_toFinset.mpr hz
          exact (Finset.mem_filter.mp (Finset.mem_inter.mp hm).2).2
        have hA1_6 : ∀ z ∈ [v6, v7], B.degree z = 6 := fun z hz => by
          have hm : z ∈ A1 := hl1_eq ▸ List.mem_toFinset.mpr hz
          exact (Finset.mem_filter.mp (Finset.mem_inter.mp hm).2).2
        intro a; fin_cases a
        · exact hdv0.trans (by decide)
        · exact hdv1.trans (by decide)
        · exact (hA0_6 v2 (by simp)).trans (by decide)
        · exact (hA0_6 v3 (by simp)).trans (by decide)
        · exact (hA0_6 v4 (by simp)).trans (by decide)
        · exact (hA0_6 v5 (by simp)).trans (by decide)
        · exact (hA1_6 v6 (by simp)).trans (by decide)
        · exact (hA1_6 v7 (by simp)).trans (by decide)
      have hy_lt : (e.symm y).val < 4 := by
        rcases hy_in_01 with rfl | rfl
        · change (e.symm (e 0)).val < 4; rw [Equiv.symm_apply_apply]; decide
        · change (e.symm (e 1)).val < 4; rw [Equiv.symm_apply_apply]; decide
      exact transfer_fin8_clean4 excFin8_5 e (iso_fin8ComplGraph_of_nonAdj_and_deg _ e hna hdeg) hy_lt
    · omega
    · -- deg = 4, 4: either ¬ B.Adj v0 v1 (Graph 3) or B.Adj v0 v1 (Graph 4)!
      by_cases hna01 : ¬ B.Adj v0 v1
      · -- Graph 3: |A0| = 2, |A1| = 2, |Rest| = 2!
        have hcA0 : A0.card = 2 := by rw [hA0_card, hdv0, if_pos hna01]
        have hcA1 : A1.card = 2 := by rw [hA1_card, hdv1, if_pos hna01]
        have hU6 : Used.card = 6 := by
          rw [hUsed_eq, Finset.card_union_of_disjoint hLow_disj_A,
            Finset.card_pair hv01, Finset.card_union_of_disjoint hA_disj, hcA0, hcA1]
        have hRest2 : (Finset.univ \ Used).card = 2 := by
          rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hcard, hU6]
        obtain ⟨v6, v7, hv67, hR67, hna67⟩ := compl_matching_pair hcard hRest2 hRest_S6 hRest_closed
        obtain ⟨l0, hl0_nd, hl0_eq⟩ : ∃ l : List W, l.Nodup ∧ l.toFinset = A0 :=
        ⟨A0.toList, Finset.nodup_toList _, Finset.toList_toFinset _⟩
        obtain ⟨l1, hl1_nd, hl1_eq⟩ : ∃ l : List W, l.Nodup ∧ l.toFinset = A1 :=
          ⟨A1.toList, Finset.nodup_toList _, Finset.toList_toFinset _⟩
        have hl0_len : l0.length = 2 := by rw [← List.toFinset_card_of_nodup hl0_nd, hl0_eq, hcA0]
        have hl1_len : l1.length = 2 := by rw [← List.toFinset_card_of_nodup hl1_nd, hl1_eq, hcA1]
        rcases l0 with _ | ⟨v2, _ | ⟨v3, _ | _⟩⟩ <;> simp at hl0_len
        rcases l1 with _ | ⟨v4, _ | ⟨v5, _ | _⟩⟩ <;> simp at hl1_len
        have hnd8 : [v0, v1, v2, v3, v4, v5, v6, v7].Nodup := by
          have hdisj_U_R : ∀ a ∈ [v0, v1, v2, v3, v4, v5], ∀ b ∈ [v6, v7], a ≠ b := by
            intro a ha b hb heq; subst heq
            have haU : a ∈ Used := by
              rw [hUsed_eq]; simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
              rcases ha with rfl | rfl | rfl | rfl | rfl | rfl
              · exact Finset.mem_union_left _ (Finset.mem_insert_self _ _)
              · exact Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
              · exact Finset.mem_union_right _ (Finset.mem_union_left _ (hl0_eq ▸ List.mem_toFinset.mpr (by simp)))
              · exact Finset.mem_union_right _ (Finset.mem_union_left _ (hl0_eq ▸ List.mem_toFinset.mpr (by simp)))
              · exact Finset.mem_union_right _ (Finset.mem_union_right _ (hl1_eq ▸ List.mem_toFinset.mpr (by simp)))
              · exact Finset.mem_union_right _ (Finset.mem_union_right _ (hl1_eq ▸ List.mem_toFinset.mpr (by simp)))
            have hbR : a ∈ Finset.univ \ Used := by rw [hR67]; simpa using hb
            exact (Finset.mem_sdiff.mp hbR).2 haU
          have hdisj_01_A0 : ∀ a ∈ [v0, v1], ∀ b ∈ [v2, v3], a ≠ b := fun a ha b hb heq =>
            Finset.disjoint_left.mp hLow_disj_A (by simpa using ha)
              (Finset.mem_union_left _ (heq ▸ hl0_eq ▸ List.mem_toFinset.mpr hb))
          have hdisj_01_A1 : ∀ a ∈ [v0, v1], ∀ b ∈ [v4, v5], a ≠ b := fun a ha b hb heq =>
            Finset.disjoint_left.mp hLow_disj_A (by simpa using ha)
              (Finset.mem_union_right _ (heq ▸ hl1_eq ▸ List.mem_toFinset.mpr hb))
          have hdisj_A0_A1 : ∀ a ∈ [v2, v3], ∀ b ∈ [v4, v5], a ≠ b := fun a ha b hb heq =>
            Finset.disjoint_left.mp hA_disj (hl0_eq ▸ List.mem_toFinset.mpr ha)
              (heq ▸ hl1_eq ▸ List.mem_toFinset.mpr hb)
          simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, not_false_eq_true, and_true] at hl0_nd hl1_nd ⊢
          refine ⟨⟨hv01, hdisj_01_A0 _ (by simp) _ (by simp), hdisj_01_A0 _ (by simp) _ (by simp),
            hdisj_01_A1 _ (by simp) _ (by simp), hdisj_01_A1 _ (by simp) _ (by simp),
            hdisj_U_R _ (by simp) _ (by simp), hdisj_U_R _ (by simp) _ (by simp)⟩,
            ⟨hdisj_01_A0 _ (by simp) _ (by simp), hdisj_01_A0 _ (by simp) _ (by simp),
            hdisj_01_A1 _ (by simp) _ (by simp), hdisj_01_A1 _ (by simp) _ (by simp),
            hdisj_U_R _ (by simp) _ (by simp), hdisj_U_R _ (by simp) _ (by simp)⟩,
            ⟨hl0_nd, hdisj_A0_A1 _ (by simp) _ (by simp), hdisj_A0_A1 _ (by simp) _ (by simp),
            hdisj_U_R _ (by simp) _ (by simp), hdisj_U_R _ (by simp) _ (by simp)⟩,
            ⟨hdisj_A0_A1 _ (by simp) _ (by simp), hdisj_A0_A1 _ (by simp) _ (by simp),
            hdisj_U_R _ (by simp) _ (by simp), hdisj_U_R _ (by simp) _ (by simp)⟩,
            ⟨hl1_nd, hdisj_U_R _ (by simp) _ (by simp), hdisj_U_R _ (by simp) _ (by simp)⟩,
            ⟨hdisj_U_R _ (by simp) _ (by simp), hdisj_U_R _ (by simp) _ (by simp)⟩, hv67⟩
        let e := mkFin8Equiv hcard v0 v1 v2 v3 v4 v5 v6 v7 hnd8
        have hna : ∀ p ∈ ([(0,1),(0,2),(0,3),(1,4),(1,5),(6,7)] : List (Fin 8 × Fin 8)), ¬ B.Adj (e p.1) (e p.2) := by
          intro p hp
          have hA0_na : ∀ z ∈ [v2, v3], ¬ B.Adj v0 z := fun z hz =>
            ((hcN_mem v0 z).mp (Finset.mem_inter.mp (hl0_eq ▸ List.mem_toFinset.mpr hz)).1).2
          have hA1_na : ∀ z ∈ [v4, v5], ¬ B.Adj v1 z := fun z hz =>
            ((hcN_mem v1 z).mp (Finset.mem_inter.mp (hl1_eq ▸ List.mem_toFinset.mpr hz)).1).2
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
          · exact hna01
          · exact hA0_na v2 (by simp)
          · exact hA0_na v3 (by simp)
          · exact hA1_na v4 (by simp)
          · exact hA1_na v5 (by simp)
          · exact hna67
        have hdeg : ∀ a : Fin 8, B.degree (e a) = (fin8ComplGraph [(0,1),(0,2),(0,3),(1,4),(1,5),(6,7)]).degree a := by
          have hA0_6 : ∀ z ∈ [v2, v3], B.degree z = 6 := fun z hz => by
            have hm : z ∈ A0 := hl0_eq ▸ List.mem_toFinset.mpr hz
            exact (Finset.mem_filter.mp (Finset.mem_inter.mp hm).2).2
          have hA1_6 : ∀ z ∈ [v4, v5], B.degree z = 6 := fun z hz => by
            have hm : z ∈ A1 := hl1_eq ▸ List.mem_toFinset.mpr hz
            exact (Finset.mem_filter.mp (Finset.mem_inter.mp hm).2).2
          have hR_6 : ∀ z ∈ [v6, v7], B.degree z = 6 := fun z hz =>
            hRest_S6 z (by rw [hR67]; simpa using hz)
          intro a; fin_cases a
          · exact hdv0.trans (by decide)
          · exact hdv1.trans (by decide)
          · exact (hA0_6 v2 (by simp)).trans (by decide)
          · exact (hA0_6 v3 (by simp)).trans (by decide)
          · exact (hA1_6 v4 (by simp)).trans (by decide)
          · exact (hA1_6 v5 (by simp)).trans (by decide)
          · exact (hR_6 v6 (by simp)).trans (by decide)
          · exact (hR_6 v7 (by simp)).trans (by decide)
        have hy_lt : (e.symm y).val < 4 := by
          rcases hy_in_01 with rfl | rfl
          · change (e.symm (e 0)).val < 4; rw [Equiv.symm_apply_apply]; decide
          · change (e.symm (e 1)).val < 4; rw [Equiv.symm_apply_apply]; decide
        exact transfer_fin8_clean4 excFin8_3 e (iso_fin8ComplGraph_of_nonAdj_and_deg _ e hna hdeg) hy_lt
      · -- Graph 4: B.Adj v0 v1, |A0| = 3, |A1| = 3!
        have hcA0 : A0.card = 3 := by rw [hA0_card, hdv0, if_neg hna01]
        have hcA1 : A1.card = 3 := by rw [hA1_card, hdv1, if_neg hna01]
        obtain ⟨l0, hl0_nd, hl0_eq⟩ : ∃ l : List W, l.Nodup ∧ l.toFinset = A0 :=
        ⟨A0.toList, Finset.nodup_toList _, Finset.toList_toFinset _⟩
        obtain ⟨l1, hl1_nd, hl1_eq⟩ : ∃ l : List W, l.Nodup ∧ l.toFinset = A1 :=
          ⟨A1.toList, Finset.nodup_toList _, Finset.toList_toFinset _⟩
        have hl0_len : l0.length = 3 := by rw [← List.toFinset_card_of_nodup hl0_nd, hl0_eq, hcA0]
        have hl1_len : l1.length = 3 := by rw [← List.toFinset_card_of_nodup hl1_nd, hl1_eq, hcA1]
        rcases l0 with _ | ⟨v2, _ | ⟨v3, _ | ⟨v4, _ | _⟩⟩⟩ <;> simp at hl0_len
        rcases l1 with _ | ⟨v5, _ | ⟨v6, _ | ⟨v7, _ | _⟩⟩⟩ <;> simp at hl1_len
        have hnd8 : [v0, v1, v2, v3, v4, v5, v6, v7].Nodup := by
          have hdisj_01_A0 : ∀ a ∈ [v0, v1], ∀ b ∈ [v2, v3, v4], a ≠ b := fun a ha b hb heq =>
            Finset.disjoint_left.mp hLow_disj_A (by simpa using ha)
              (Finset.mem_union_left _ (heq ▸ hl0_eq ▸ List.mem_toFinset.mpr hb))
          have hdisj_01_A1 : ∀ a ∈ [v0, v1], ∀ b ∈ [v5, v6, v7], a ≠ b := fun a ha b hb heq =>
            Finset.disjoint_left.mp hLow_disj_A (by simpa using ha)
              (Finset.mem_union_right _ (heq ▸ hl1_eq ▸ List.mem_toFinset.mpr hb))
          have hdisj_A0_A1 : ∀ a ∈ [v2, v3, v4], ∀ b ∈ [v5, v6, v7], a ≠ b := fun a ha b hb heq =>
            Finset.disjoint_left.mp hA_disj (hl0_eq ▸ List.mem_toFinset.mpr ha)
              (heq ▸ hl1_eq ▸ List.mem_toFinset.mpr hb)
          simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, not_false_eq_true, and_true] at hl0_nd hl1_nd ⊢
          refine ⟨⟨hv01, hdisj_01_A0 _ (by simp) _ (by simp), hdisj_01_A0 _ (by simp) _ (by simp),
            hdisj_01_A0 _ (by simp) _ (by simp), hdisj_01_A1 _ (by simp) _ (by simp),
            hdisj_01_A1 _ (by simp) _ (by simp), hdisj_01_A1 _ (by simp) _ (by simp)⟩,
            ⟨hdisj_01_A0 _ (by simp) _ (by simp), hdisj_01_A0 _ (by simp) _ (by simp),
            hdisj_01_A0 _ (by simp) _ (by simp), hdisj_01_A1 _ (by simp) _ (by simp),
            hdisj_01_A1 _ (by simp) _ (by simp), hdisj_01_A1 _ (by simp) _ (by simp)⟩,
            ⟨hl0_nd.1.1, hl0_nd.1.2, hdisj_A0_A1 _ (by simp) _ (by simp), hdisj_A0_A1 _ (by simp) _ (by simp),
              hdisj_A0_A1 _ (by simp) _ (by simp)⟩,
            ⟨hl0_nd.2, hdisj_A0_A1 _ (by simp) _ (by simp), hdisj_A0_A1 _ (by simp) _ (by simp),
              hdisj_A0_A1 _ (by simp) _ (by simp)⟩,
            ⟨hdisj_A0_A1 _ (by simp) _ (by simp), hdisj_A0_A1 _ (by simp) _ (by simp),
              hdisj_A0_A1 _ (by simp) _ (by simp)⟩, hl1_nd⟩
        let e := mkFin8Equiv hcard v0 v1 v2 v3 v4 v5 v6 v7 hnd8
        have hna : ∀ p ∈ ([(0,2),(0,3),(0,4),(1,5),(1,6),(1,7)] : List (Fin 8 × Fin 8)), ¬ B.Adj (e p.1) (e p.2) := by
          intro p hp
          have hA0_na : ∀ z ∈ [v2, v3, v4], ¬ B.Adj v0 z := fun z hz =>
            ((hcN_mem v0 z).mp (Finset.mem_inter.mp (hl0_eq ▸ List.mem_toFinset.mpr hz)).1).2
          have hA1_na : ∀ z ∈ [v5, v6, v7], ¬ B.Adj v1 z := fun z hz =>
            ((hcN_mem v1 z).mp (Finset.mem_inter.mp (hl1_eq ▸ List.mem_toFinset.mpr hz)).1).2
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
          · exact hA0_na v2 (by simp)
          · exact hA0_na v3 (by simp)
          · exact hA0_na v4 (by simp)
          · exact hA1_na v5 (by simp)
          · exact hA1_na v6 (by simp)
          · exact hA1_na v7 (by simp)
        have hdeg : ∀ a : Fin 8, B.degree (e a) = (fin8ComplGraph [(0,2),(0,3),(0,4),(1,5),(1,6),(1,7)]).degree a := by
          have hA0_6 : ∀ z ∈ [v2, v3, v4], B.degree z = 6 := fun z hz => by
            have hm : z ∈ A0 := hl0_eq ▸ List.mem_toFinset.mpr hz
            exact (Finset.mem_filter.mp (Finset.mem_inter.mp hm).2).2
          have hA1_6 : ∀ z ∈ [v5, v6, v7], B.degree z = 6 := fun z hz => by
            have hm : z ∈ A1 := hl1_eq ▸ List.mem_toFinset.mpr hz
            exact (Finset.mem_filter.mp (Finset.mem_inter.mp hm).2).2
          intro a; fin_cases a
          · exact hdv0.trans (by decide)
          · exact hdv1.trans (by decide)
          · exact (hA0_6 v2 (by simp)).trans (by decide)
          · exact (hA0_6 v3 (by simp)).trans (by decide)
          · exact (hA0_6 v4 (by simp)).trans (by decide)
          · exact (hA1_6 v5 (by simp)).trans (by decide)
          · exact (hA1_6 v6 (by simp)).trans (by decide)
          · exact (hA1_6 v7 (by simp)).trans (by decide)
        have hy_lt : (e.symm y).val < 4 := by
          rcases hy_in_01 with rfl | rfl
          · change (e.symm (e 0)).val < 4; rw [Equiv.symm_apply_apply]; decide
          · change (e.symm (e 1)).val < 4; rw [Equiv.symm_apply_apply]; decide
        exact transfer_fin8_clean4 excFin8_4 e (iso_fin8ComplGraph_of_nonAdj_and_deg _ e hna hdeg) hy_lt
private lemma card7_ge5_low3 {W : Type*} [Fintype W] [DecidableEq W]
    {B : SimpleGraph W} [DecidableRel B.Adj]
    (hcard : Fintype.card W = 8) (h2c : IsTwoConnected B)
    (hall_ev : ∀ v : W, Even (B.degree v))
    {y : W} (hdy : B.degree y < 6)
    (hL3 : (Finset.univ.filter (fun v : W => B.degree v < 6)).card = 3) :
    ∃ L : List (PathPiece B),
      IsCleanDecomp B L ∧ 2 * ((Finset.univ.erase y) ∩ evenSupport B L).card ≤ 7 := by
  classical
  let S6 := Finset.univ.filter (fun v : W => B.degree v = 6)
  let Low := Finset.univ.filter (fun v : W => B.degree v < 6)
  have hS6_Low : S6.card + Low.card = 8 := by
    have h1 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset W)) (p := fun v => B.degree v = 6)
    have h2 : Finset.univ.filter (fun v : W => ¬ B.degree v = 6) = Low := by
      ext v; simp only [Low, Finset.mem_filter, Finset.mem_univ, true_and]
      have hle := deg_le_six_of_allEven_card8 hcard h2c hall_ev v; omega
    rw [h2, Finset.card_univ, hcard] at h1; exact h1
  have hy_Low : y ∈ Low := Finset.mem_filter.mpr ⟨Finset.mem_univ y, hdy⟩
  let cN (v : W) : Finset W := (Finset.univ.erase v) \ B.neighborFinset v
  have hcN_mem : ∀ v z : W, z ∈ cN v ↔ z ≠ v ∧ ¬ B.Adj v z := fun v z => by simp [cN, mem_neighborFinset]
  have hcN_card : ∀ v : W, (cN v).card = 7 - B.degree v := fun v => by
    have hsub : B.neighborFinset v ⊆ Finset.univ.erase v := fun z hz =>
      Finset.mem_erase.mpr ⟨((mem_neighborFinset B v z).mp hz).ne.symm, Finset.mem_univ z⟩
    rw [Finset.card_sdiff_of_subset hsub, Finset.card_erase_of_mem (Finset.mem_univ v),
      Finset.card_univ, hcard, B.card_neighborFinset_eq_degree]
  have hcN_disj : ∀ u₁ u₂ : W, u₁ ≠ u₂ → Disjoint (cN u₁ ∩ S6) (cN u₂ ∩ S6) := by
    intro u₁ u₂ hne; rw [Finset.disjoint_left]; intro x hx1 hx2
    have hx6 : B.degree x = 6 := (Finset.mem_filter.mp (Finset.mem_inter.mp hx1).2).2
    have h1 := (hcN_mem u₁ x).mp (Finset.mem_inter.mp hx1).1
    have h2 := (hcN_mem u₂ x).mp (Finset.mem_inter.mp hx2).1
    obtain ⟨w, _, huniq⟩ := unique_nonAdj_of_deg6_card8 hcard hx6
    exact hne ((huniq u₁ ⟨h1.1.symm, fun h => h1.2 h.symm⟩).trans (huniq u₂ ⟨h2.1.symm, fun h => h2.2 h.symm⟩).symm)
  let Used := Low ∪ Low.biUnion (fun u => cN u ∩ S6)
  have hRest_S6 : ∀ x ∈ Finset.univ \ Used, B.degree x = 6 := by
    intro x hx
    have hnotLow : x ∉ Low := fun h => (Finset.mem_sdiff.mp hx).2 (Finset.mem_union_left _ h)
    have hle := deg_le_six_of_allEven_card8 hcard h2c hall_ev x
    have hge : ¬ B.degree x < 6 := fun h => hnotLow (Finset.mem_filter.mpr ⟨Finset.mem_univ x, h⟩)
    omega
  have hRest_closed : ∀ x ∈ Finset.univ \ Used, ∀ z : W, z ≠ x → ¬ B.Adj x z → z ∈ Finset.univ \ Used := by
    intro x hx z hzx hna
    have hx6 := hRest_S6 x hx
    have hxS6 : x ∈ S6 := Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx6⟩
    have hx_notU := (Finset.mem_sdiff.mp hx).2
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, fun hzU => ?_⟩
    rcases Finset.mem_union.mp hzU with hzLow | hzBi
    · exact hx_notU (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨z, hzLow,
        Finset.mem_inter.mpr ⟨(hcN_mem z x).mpr ⟨hzx.symm, fun h => hna h.symm⟩, hxS6⟩⟩))
    · rcases Finset.mem_biUnion.mp hzBi with ⟨u, huLow, hzu⟩
      have hz6 : B.degree z = 6 := (Finset.mem_filter.mp (Finset.mem_inter.mp hzu).2).2
      have h1 := (hcN_mem u z).mp (Finset.mem_inter.mp hzu).1
      obtain ⟨w, _, huniq⟩ := unique_nonAdj_of_deg6_card8 hcard hz6
      have hxu : x = u := (huniq x ⟨hzx.symm, fun h => hna h.symm⟩).trans
        (huniq u ⟨h1.1.symm, fun h => h1.2 h.symm⟩).symm
      exact hx_notU (Finset.mem_union_left _ (hxu ▸ huLow))
  have hcN_S6_eq : ∀ u : W, cN u \ Low = cN u ∩ S6 := by
    intro u; ext z
    simp only [Finset.mem_sdiff, Finset.mem_inter, Low, S6, Finset.mem_filter, Finset.mem_univ, true_and]
    have hle := deg_le_six_of_allEven_card8 hcard h2c hall_ev z
    constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by omega⟩
  -- ============== |Low| = 3: Low = {v0, v1, v2}, |S6| = 5 ==============
  · have hL3' : Low.card = 3 := hL3
    obtain ⟨u0, u1, u2, hu01, hu02, hu12, hLow_u⟩ := Finset.card_eq_three.mp hL3'
    have hsw12 : ∀ a b c : W, ({a, b, c} : Finset W) = {b, a, c} := fun a b c => by
      ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; exact ⟨fun h => by rcases h with h | h | h <;> simp [h], fun h => by rcases h with h | h | h <;> simp [h]⟩
    have hsw23 : ∀ a b c : W, ({a, b, c} : Finset W) = {a, c, b} := fun a b c => by
      ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; exact ⟨fun h => by rcases h with h | h | h <;> simp [h], fun h => by rcases h with h | h | h <;> simp [h]⟩
    have hrot : ∀ a b c : W, ({a, b, c} : Finset W) = {b, c, a} := fun a b c =>
      (hsw12 a b c).trans (hsw23 b a c)
    -- Sort {u0, u1, u2} so deg v0 ≤ deg v1 ≤ deg v2!
    obtain ⟨v0, v1, v2, hv01, hv02, hv12, hLow_eq, hd01, hd12⟩ :
        ∃ v0 v1 v2 : W, v0 ≠ v1 ∧ v0 ≠ v2 ∧ v1 ≠ v2 ∧ Low = {v0, v1, v2} ∧
          B.degree v0 ≤ B.degree v1 ∧ B.degree v1 ≤ B.degree v2 := by
      by_cases h01 : B.degree u0 ≤ B.degree u1
      · by_cases h12 : B.degree u1 ≤ B.degree u2
        · exact ⟨u0, u1, u2, hu01, hu02, hu12, hLow_u, h01, h12⟩
        · by_cases h02 : B.degree u0 ≤ B.degree u2
          · exact ⟨u0, u2, u1, hu02, hu01, hu12.symm, hLow_u.trans (hsw23 u0 u1 u2), h02, by omega⟩
          · exact ⟨u2, u0, u1, hu02.symm, hu12.symm, hu01, hLow_u.trans ((hrot u0 u1 u2).trans (hrot u1 u2 u0)), by omega, h01⟩
      · by_cases h02 : B.degree u0 ≤ B.degree u2
        · exact ⟨u1, u0, u2, hu01.symm, hu12, hu02, hLow_u.trans (hsw12 u0 u1 u2), by omega, h02⟩
        · by_cases h12 : B.degree u1 ≤ B.degree u2
          · exact ⟨u1, u2, u0, hu12, hu01.symm, hu02.symm, hLow_u.trans (hrot u0 u1 u2), h12, by omega⟩
          · exact ⟨u2, u1, u0, hu12.symm, hu02.symm, hu01.symm, hLow_u.trans ((hrot u0 u1 u2).trans (hsw12 u1 u2 u0)), by omega, by omega⟩
    have hv0_Low : v0 ∈ Low := hLow_eq.symm ▸ Finset.mem_insert_self v0 _
    have hv1_Low : v1 ∈ Low := hLow_eq.symm ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self v1 _)
    have hv2_Low : v2 ∈ Low := hLow_eq.symm ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self v2))
    have hdeg_in24 : ∀ z ∈ Low, B.degree z = 2 ∨ B.degree z = 4 := fun z hz => by
      have hlt := (Finset.mem_filter.mp hz).2
      rcases allEven_card8_deg_cases hcard h2c hall_ev z with h | h | h <;> omega
    have hdv0_24 := hdeg_in24 v0 hv0_Low
    have hdv1_24 := hdeg_in24 v1 hv1_Low
    have hdv2_24 := hdeg_in24 v2 hv2_Low
    let A0 := cN v0 ∩ S6; let A1 := cN v1 ∩ S6; let A2 := cN v2 ∩ S6
    have hA01 : Disjoint A0 A1 := hcN_disj v0 v1 hv01
    have hA02 : Disjoint A0 A2 := hcN_disj v0 v2 hv02
    have hA12 : Disjoint A1 A2 := hcN_disj v1 v2 hv12
    have hA_sub_S6 : A0 ∪ (A1 ∪ A2) ⊆ S6 :=
      Finset.union_subset Finset.inter_subset_right (Finset.union_subset Finset.inter_subset_right Finset.inter_subset_right)
    have hS6_card : S6.card = 5 := by omega
    have hA_sum_le : A0.card + A1.card + A2.card ≤ 5 := by
      have h1 : (A0 ∪ (A1 ∪ A2)).card = A0.card + (A1.card + A2.card) := by
        rw [Finset.card_union_of_disjoint (Finset.disjoint_union_right.mpr ⟨hA01, hA02⟩),
          Finset.card_union_of_disjoint hA12]
      have h2 := (Finset.card_le_card hA_sub_S6).trans (by rw [hS6_card])
      omega
    -- Exact sizes of A0, A1, A2 in terms of non-adjacencies inside {v0, v1, v2}:
    have hcA_gen : ∀ a b c : W, a ≠ b → a ≠ c → b ≠ c → Low = {a, b, c} →
        (cN a ∩ S6).card = (7 - B.degree a) - (if ¬ B.Adj a b then 1 else 0) - (if ¬ B.Adj a c then 1 else 0) := by
      intro a b c hab hac hbc hL
      rw [← hcN_S6_eq a]
      have hcard_inter : (cN a ∩ Low).card = (if ¬ B.Adj a b then 1 else 0) + (if ¬ B.Adj a c then 1 else 0) := by
        have hfilt : cN a ∩ Low = ({b, c} : Finset W).filter (fun z => ¬ B.Adj a z) := by
          ext z; simp only [Finset.mem_inter, hcN_mem, hL, Finset.mem_insert, Finset.mem_singleton, Finset.mem_filter]
          constructor
          · rintro ⟨⟨hza, hna⟩, rfl | rfl | rfl⟩
            · exact absurd rfl hza
            · exact ⟨Or.inl rfl, hna⟩
            · exact ⟨Or.inr rfl, hna⟩
          · rintro ⟨rfl | rfl, hna⟩
            · exact ⟨⟨hab.symm, hna⟩, Or.inr (Or.inl rfl)⟩
            · exact ⟨⟨hac.symm, hna⟩, Or.inr (Or.inr rfl)⟩
        rw [hfilt, Finset.filter_insert, Finset.filter_singleton]
        by_cases h1 : ¬ B.Adj a b <;> by_cases h2 : ¬ B.Adj a c <;> simp [h1, h2, hbc]
      have h2 := Finset.card_sdiff_add_card_inter (cN a) Low
      rw [hcN_card a, hcard_inter] at h2
      omega
    have hA0_c : A0.card = (7 - B.degree v0) - (if ¬ B.Adj v0 v1 then 1 else 0) - (if ¬ B.Adj v0 v2 then 1 else 0) :=
      hcA_gen v0 v1 v2 hv01 hv02 hv12 hLow_eq
    have hA1_c : A1.card = (7 - B.degree v1) - (if ¬ B.Adj v1 v0 then 1 else 0) - (if ¬ B.Adj v1 v2 then 1 else 0) :=
      hcA_gen v1 v0 v2 hv01.symm hv12 hv02 (hLow_eq.trans (hsw12 v0 v1 v2))
    have hA2_c : A2.card = (7 - B.degree v2) - (if ¬ B.Adj v2 v0 then 1 else 0) - (if ¬ B.Adj v2 v1 then 1 else 0) :=
      hcA_gen v2 v0 v1 hv02.symm hv12.symm hv01 (hLow_eq.trans ((hrot v0 v1 v2).trans (hrot v1 v2 v0)))
    have hsym01 : (¬ B.Adj v1 v0) ↔ (¬ B.Adj v0 v1) := ⟨fun h h' => h h'.symm, fun h h' => h h'.symm⟩
    have hsym02 : (¬ B.Adj v2 v0) ↔ (¬ B.Adj v0 v2) := ⟨fun h h' => h h'.symm, fun h h' => h h'.symm⟩
    have hsym12 : (¬ B.Adj v2 v1) ↔ (¬ B.Adj v1 v2) := ⟨fun h h' => h h'.symm, fun h h' => h h'.symm⟩
    simp only [hsym01, hsym02, hsym12] at hA1_c hA2_c
    have hy_in_012 : y = v0 ∨ y = v1 ∨ y = v2 := by
      have := hy_Low; rw [hLow_eq, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at this; exact this
    have hUsed_eq : Used = {v0, v1, v2} ∪ (A0 ∪ (A1 ∪ A2)) := by
      simp [Used, hLow_eq, A0, A1, A2]
    have hLow_disj_A : Disjoint ({v0, v1, v2} : Finset W) (A0 ∪ (A1 ∪ A2)) := by
      rw [Finset.disjoint_left]
      intro z hz1 hz2
      have hz6 : B.degree z = 6 := (Finset.mem_filter.mp (hA_sub_S6 hz2)).2
      have hzL : z ∈ Low := hLow_eq.symm ▸ hz1
      have hzlt : B.degree z < 6 := (Finset.mem_filter.mp hzL).2
      omega
    -- Split on degree triple (deg v0, deg v1, deg v2) ∈ {(2,2,2), (2,2,4), (2,4,4), (4,4,4)}:
    rcases hdv0_24 with hdv0 | hdv0 <;> rcases hdv1_24 with hdv1 | hdv1 <;> rcases hdv2_24 with hdv2 | hdv2
    · -- (2,2,2): A0+A1+A2 ≥ 15 - 6 = 9 > 5!
      rw [hdv0] at hA0_c; rw [hdv1] at hA1_c; rw [hdv2] at hA2_c
      split_ifs at hA0_c hA1_c hA2_c <;> omega
    · -- (2,2,4): A0+A1+A2 ≥ 13 - 6 = 7 > 5!
      rw [hdv0] at hA0_c; rw [hdv1] at hA1_c; rw [hdv2] at hA2_c
      split_ifs at hA0_c hA1_c hA2_c <;> omega
    · omega
    · -- (2,4,4): A0+A1+A2 = 11 - 2*e_L ≤ 5 ⇒ e_L = 3 (ALL 3 non-adjacent!), |A0|=3, |A1|=1, |A2|=1 ⇒ Graph 8!
      have hna01 : ¬ B.Adj v0 v1 := by
        by_contra h; rw [hdv0, if_neg (not_not.mpr h)] at hA0_c
        rw [hdv1, if_neg (not_not.mpr h)] at hA1_c; rw [hdv2] at hA2_c
        split_ifs at hA0_c hA1_c hA2_c <;> omega
      have hna02 : ¬ B.Adj v0 v2 := by
        by_contra h; rw [hdv0, if_neg (not_not.mpr h)] at hA0_c
        rw [hdv1] at hA1_c; rw [hdv2, if_neg (not_not.mpr h)] at hA2_c
        split_ifs at hA0_c hA1_c hA2_c <;> omega
      have hna12 : ¬ B.Adj v1 v2 := by
        by_contra h; rw [hdv0] at hA0_c
        rw [hdv1, if_neg (not_not.mpr h)] at hA1_c; rw [hdv2, if_neg (not_not.mpr h)] at hA2_c
        split_ifs at hA0_c hA1_c hA2_c; omega
      have hcA0 : A0.card = 3 := by rw [hA0_c, hdv0, if_pos hna01, if_pos hna02]
      have hcA1 : A1.card = 1 := by rw [hA1_c, hdv1, if_pos hna01, if_pos hna12]
      have hcA2 : A2.card = 1 := by rw [hA2_c, hdv2, if_pos hna02, if_pos hna12]
      obtain ⟨l0, hl0_nd, hl0_eq⟩ : ∃ l : List W, l.Nodup ∧ l.toFinset = A0 :=
        ⟨A0.toList, Finset.nodup_toList _, Finset.toList_toFinset _⟩
      have hl0_len : l0.length = 3 := by rw [← List.toFinset_card_of_nodup hl0_nd, hl0_eq, hcA0]
      rcases l0 with _ | ⟨v3, _ | ⟨v4, _ | ⟨v5, _ | _⟩⟩⟩ <;> simp at hl0_len
      obtain ⟨v6, hv6_eq⟩ := Finset.card_eq_one.mp hcA1
      obtain ⟨v7, hv7_eq⟩ := Finset.card_eq_one.mp hcA2
      have hnd8 : [v0, v1, v2, v3, v4, v5, v6, v7].Nodup := by
        have h012_A : ∀ a ∈ [v0, v1, v2], ∀ b ∈ [v3, v4, v5, v6, v7], a ≠ b := by
          intro a ha b hb heq; subst heq
          have hbA : a ∈ A0 ∪ (A1 ∪ A2) := by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
            rcases hb with rfl | rfl | rfl | rfl | rfl
            · exact Finset.mem_union_left _ (hl0_eq ▸ List.mem_toFinset.mpr (by simp))
            · exact Finset.mem_union_left _ (hl0_eq ▸ List.mem_toFinset.mpr (by simp))
            · exact Finset.mem_union_left _ (hl0_eq ▸ List.mem_toFinset.mpr (by simp))
            · exact Finset.mem_union_right _ (Finset.mem_union_left _ (hv6_eq.symm ▸ Finset.mem_singleton_self _))
            · exact Finset.mem_union_right _ (Finset.mem_union_right _ (hv7_eq.symm ▸ Finset.mem_singleton_self _))
          exact Finset.disjoint_left.mp hLow_disj_A (by simpa using ha) hbA
        have hA0_v6 : ∀ a ∈ [v3, v4, v5], a ≠ v6 := fun a ha heq =>
          Finset.disjoint_left.mp hA01 (hl0_eq ▸ List.mem_toFinset.mpr ha) (heq ▸ hv6_eq.symm ▸ Finset.mem_singleton_self _)
        have hA0_v7 : ∀ a ∈ [v3, v4, v5], a ≠ v7 := fun a ha heq =>
          Finset.disjoint_left.mp hA02 (hl0_eq ▸ List.mem_toFinset.mpr ha) (heq ▸ hv7_eq.symm ▸ Finset.mem_singleton_self _)
        have hv67 : v6 ≠ v7 := fun heq =>
          Finset.disjoint_left.mp hA12 (hv6_eq.symm ▸ Finset.mem_singleton_self _) (heq ▸ hv7_eq.symm ▸ Finset.mem_singleton_self _)
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, not_false_eq_true, and_true] at hl0_nd ⊢
        refine ⟨⟨hv01, hv02, h012_A _ (by simp) _ (by simp), h012_A _ (by simp) _ (by simp),
          h012_A _ (by simp) _ (by simp), h012_A _ (by simp) _ (by simp), h012_A _ (by simp) _ (by simp)⟩,
          ⟨hv12, h012_A _ (by simp) _ (by simp), h012_A _ (by simp) _ (by simp),
          h012_A _ (by simp) _ (by simp), h012_A _ (by simp) _ (by simp), h012_A _ (by simp) _ (by simp)⟩,
          ⟨h012_A _ (by simp) _ (by simp), h012_A _ (by simp) _ (by simp), h012_A _ (by simp) _ (by simp),
          h012_A _ (by simp) _ (by simp), h012_A _ (by simp) _ (by simp)⟩,
          ⟨hl0_nd.1.1, hl0_nd.1.2, hA0_v6 _ (by simp), hA0_v7 _ (by simp)⟩,
          ⟨hl0_nd.2, hA0_v6 _ (by simp), hA0_v7 _ (by simp)⟩,
          ⟨hA0_v6 _ (by simp), hA0_v7 _ (by simp)⟩, hv67⟩
      let e := mkFin8Equiv hcard v0 v1 v2 v3 v4 v5 v6 v7 hnd8
      have hna : ∀ p ∈ ([(0,1),(0,2),(0,3),(0,4),(0,5),(1,2),(1,6),(2,7)] : List (Fin 8 × Fin 8)), ¬ B.Adj (e p.1) (e p.2) := by
        intro p hp
        have hA0_na : ∀ z ∈ [v3, v4, v5], ¬ B.Adj v0 z := fun z hz =>
          ((hcN_mem v0 z).mp (Finset.mem_inter.mp (hl0_eq ▸ List.mem_toFinset.mpr hz)).1).2
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact hna01
        · exact hna02
        · exact hA0_na v3 (by simp)
        · exact hA0_na v4 (by simp)
        · exact hA0_na v5 (by simp)
        · exact hna12
        · exact ((hcN_mem v1 v6).mp (Finset.mem_inter.mp (hv6_eq.symm ▸ Finset.mem_singleton_self _)).1).2
        · exact ((hcN_mem v2 v7).mp (Finset.mem_inter.mp (hv7_eq.symm ▸ Finset.mem_singleton_self _)).1).2
      have hdeg : ∀ a : Fin 8, B.degree (e a) = (fin8ComplGraph [(0,1),(0,2),(0,3),(0,4),(0,5),(1,2),(1,6),(2,7)]).degree a := by
        have hA0_6 : ∀ z ∈ [v3, v4, v5], B.degree z = 6 := fun z hz => by
          have hm : z ∈ A0 := hl0_eq ▸ List.mem_toFinset.mpr hz
          exact (Finset.mem_filter.mp (Finset.mem_inter.mp hm).2).2
        have hv6_6 : B.degree v6 = 6 := by
          have hm : v6 ∈ A1 := hv6_eq.symm ▸ Finset.mem_singleton_self _
          exact (Finset.mem_filter.mp (Finset.mem_inter.mp hm).2).2
        have hv7_6 : B.degree v7 = 6 := by
          have hm : v7 ∈ A2 := hv7_eq.symm ▸ Finset.mem_singleton_self _
          exact (Finset.mem_filter.mp (Finset.mem_inter.mp hm).2).2
        intro a; fin_cases a
        · exact hdv0.trans (by decide)
        · exact hdv1.trans (by decide)
        · exact hdv2.trans (by decide)
        · exact (hA0_6 v3 (by simp)).trans (by decide)
        · exact (hA0_6 v4 (by simp)).trans (by decide)
        · exact (hA0_6 v5 (by simp)).trans (by decide)
        · exact hv6_6.trans (by decide)
        · exact hv7_6.trans (by decide)
      have hy_lt : (e.symm y).val < 4 := by
        rcases hy_in_012 with rfl | rfl | rfl
        · change (e.symm (e 0)).val < 4; rw [Equiv.symm_apply_apply]; decide
        · change (e.symm (e 1)).val < 4; rw [Equiv.symm_apply_apply]; decide
        · change (e.symm (e 2)).val < 4; rw [Equiv.symm_apply_apply]; decide
      exact transfer_fin8_clean4 excFin8_8 e (iso_fin8ComplGraph_of_nonAdj_and_deg _ e hna hdeg) hy_lt
    · omega
    · omega
    · omega
    · -- (4,4,4): A0+A1+A2 = 9 - 2*e_L ≤ 5 ⇒ e_L = 3 (Graph 6) or e_L = 2 (Graph 7)!
      have heL_ge2 : (if ¬ B.Adj v0 v1 then 1 else 0) + (if ¬ B.Adj v0 v2 then 1 else 0) +
          (if ¬ B.Adj v1 v2 then 1 else 0) ≥ 2 := by
        rw [hdv0] at hA0_c; rw [hdv1] at hA1_c; rw [hdv2] at hA2_c
        split_ifs at hA0_c hA1_c hA2_c ⊢ <;> omega
      by_cases hall_na : (¬ B.Adj v0 v1) ∧ (¬ B.Adj v0 v2) ∧ (¬ B.Adj v1 v2)
      · -- Graph 6: e_L = 3, |A0| = |A1| = |A2| = 1, |Rest| = 2!
        rcases hall_na with ⟨hna01, hna02, hna12⟩
        have hcA0 : A0.card = 1 := by rw [hA0_c, hdv0, if_pos hna01, if_pos hna02]
        have hcA1 : A1.card = 1 := by rw [hA1_c, hdv1, if_pos hna01, if_pos hna12]
        have hcA2 : A2.card = 1 := by rw [hA2_c, hdv2, if_pos hna02, if_pos hna12]
        have hU6 : Used.card = 6 := by
          rw [hUsed_eq, Finset.card_union_of_disjoint hLow_disj_A,
            Finset.card_insert_of_notMem (by simp [hv01, hv02]), Finset.card_pair hv12,
            Finset.card_union_of_disjoint (Finset.disjoint_union_right.mpr ⟨hA01, hA02⟩),
            Finset.card_union_of_disjoint hA12, hcA0, hcA1, hcA2]
        have hRest2 : (Finset.univ \ Used).card = 2 := by
          rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hcard, hU6]
        obtain ⟨v6, v7, hv67, hR67, hna67⟩ := compl_matching_pair hcard hRest2 hRest_S6 hRest_closed
        obtain ⟨v3, hv3_eq⟩ := Finset.card_eq_one.mp hcA0
        obtain ⟨v4, hv4_eq⟩ := Finset.card_eq_one.mp hcA1
        obtain ⟨v5, hv5_eq⟩ := Finset.card_eq_one.mp hcA2
        have hnd8 : [v0, v1, v2, v3, v4, v5, v6, v7].Nodup := by
          have hU_R : ∀ a ∈ [v0, v1, v2, v3, v4, v5], ∀ b ∈ [v6, v7], a ≠ b := by
            intro a ha b hb heq; subst heq
            have haU : a ∈ Used := by
              rw [hUsed_eq]; simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
              rcases ha with rfl | rfl | rfl | rfl | rfl | rfl
              · exact Finset.mem_union_left _ (Finset.mem_insert_self _ _)
              · exact Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
              · exact Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
              · exact Finset.mem_union_right _ (Finset.mem_union_left _ (hv3_eq.symm ▸ Finset.mem_singleton_self _))
              · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_left _ (hv4_eq.symm ▸ Finset.mem_singleton_self _)))
              · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _ (hv5_eq.symm ▸ Finset.mem_singleton_self _)))
            have hbR : a ∈ Finset.univ \ Used := by rw [hR67]; simpa using hb
            exact (Finset.mem_sdiff.mp hbR).2 haU
          have h012_A : ∀ a ∈ [v0, v1, v2], ∀ b ∈ [v3, v4, v5], a ≠ b := by
            intro a ha b hb heq; subst heq
            have hbA : a ∈ A0 ∪ (A1 ∪ A2) := by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
              rcases hb with rfl | rfl | rfl
              · exact Finset.mem_union_left _ (hv3_eq.symm ▸ Finset.mem_singleton_self _)
              · exact Finset.mem_union_right _ (Finset.mem_union_left _ (hv4_eq.symm ▸ Finset.mem_singleton_self _))
              · exact Finset.mem_union_right _ (Finset.mem_union_right _ (hv5_eq.symm ▸ Finset.mem_singleton_self _))
            exact Finset.disjoint_left.mp hLow_disj_A (by simpa using ha) hbA
          have hv34 : v3 ≠ v4 := fun h => Finset.disjoint_left.mp hA01 (hv3_eq.symm ▸ Finset.mem_singleton_self _) (h ▸ hv4_eq.symm ▸ Finset.mem_singleton_self _)
          have hv35 : v3 ≠ v5 := fun h => Finset.disjoint_left.mp hA02 (hv3_eq.symm ▸ Finset.mem_singleton_self _) (h ▸ hv5_eq.symm ▸ Finset.mem_singleton_self _)
          have hv45 : v4 ≠ v5 := fun h => Finset.disjoint_left.mp hA12 (hv4_eq.symm ▸ Finset.mem_singleton_self _) (h ▸ hv5_eq.symm ▸ Finset.mem_singleton_self _)
          simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, not_false_eq_true, and_true]
          refine ⟨⟨hv01, hv02, h012_A _ (by simp) _ (by simp), h012_A _ (by simp) _ (by simp),
            h012_A _ (by simp) _ (by simp), hU_R _ (by simp) _ (by simp), hU_R _ (by simp) _ (by simp)⟩,
            ⟨hv12, h012_A _ (by simp) _ (by simp), h012_A _ (by simp) _ (by simp),
            h012_A _ (by simp) _ (by simp), hU_R _ (by simp) _ (by simp), hU_R _ (by simp) _ (by simp)⟩,
            ⟨h012_A _ (by simp) _ (by simp), h012_A _ (by simp) _ (by simp), h012_A _ (by simp) _ (by simp),
            hU_R _ (by simp) _ (by simp), hU_R _ (by simp) _ (by simp)⟩,
            ⟨hv34, hv35, hU_R _ (by simp) _ (by simp), hU_R _ (by simp) _ (by simp)⟩,
            ⟨hv45, hU_R _ (by simp) _ (by simp), hU_R _ (by simp) _ (by simp)⟩,
            ⟨hU_R _ (by simp) _ (by simp), hU_R _ (by simp) _ (by simp)⟩, hv67⟩
        let e := mkFin8Equiv hcard v0 v1 v2 v3 v4 v5 v6 v7 hnd8
        have hna : ∀ p ∈ ([(0,1),(0,2),(0,3),(1,2),(1,4),(2,5),(6,7)] : List (Fin 8 × Fin 8)), ¬ B.Adj (e p.1) (e p.2) := by
          intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact hna01
          · exact hna02
          · exact ((hcN_mem v0 v3).mp (Finset.mem_inter.mp (hv3_eq.symm ▸ Finset.mem_singleton_self _)).1).2
          · exact hna12
          · exact ((hcN_mem v1 v4).mp (Finset.mem_inter.mp (hv4_eq.symm ▸ Finset.mem_singleton_self _)).1).2
          · exact ((hcN_mem v2 v5).mp (Finset.mem_inter.mp (hv5_eq.symm ▸ Finset.mem_singleton_self _)).1).2
          · exact hna67
        have hdeg : ∀ a : Fin 8, B.degree (e a) = (fin8ComplGraph [(0,1),(0,2),(0,3),(1,2),(1,4),(2,5),(6,7)]).degree a := by
          have hv3_6 : B.degree v3 = 6 := by
            have hm : v3 ∈ A0 := hv3_eq.symm ▸ Finset.mem_singleton_self _
            exact (Finset.mem_filter.mp (Finset.mem_inter.mp hm).2).2
          have hv4_6 : B.degree v4 = 6 := by
            have hm : v4 ∈ A1 := hv4_eq.symm ▸ Finset.mem_singleton_self _
            exact (Finset.mem_filter.mp (Finset.mem_inter.mp hm).2).2
          have hv5_6 : B.degree v5 = 6 := by
            have hm : v5 ∈ A2 := hv5_eq.symm ▸ Finset.mem_singleton_self _
            exact (Finset.mem_filter.mp (Finset.mem_inter.mp hm).2).2
          have hR_6 : ∀ z ∈ [v6, v7], B.degree z = 6 := fun z hz => hRest_S6 z (by rw [hR67]; simpa using hz)
          intro a; fin_cases a
          · exact hdv0.trans (by decide)
          · exact hdv1.trans (by decide)
          · exact hdv2.trans (by decide)
          · exact hv3_6.trans (by decide)
          · exact hv4_6.trans (by decide)
          · exact hv5_6.trans (by decide)
          · exact (hR_6 v6 (by simp)).trans (by decide)
          · exact (hR_6 v7 (by simp)).trans (by decide)
        have hy_lt : (e.symm y).val < 4 := by
          rcases hy_in_012 with rfl | rfl | rfl
          · change (e.symm (e 0)).val < 4; rw [Equiv.symm_apply_apply]; decide
          · change (e.symm (e 1)).val < 4; rw [Equiv.symm_apply_apply]; decide
          · change (e.symm (e 2)).val < 4; rw [Equiv.symm_apply_apply]; decide
        exact transfer_fin8_clean4 excFin8_6 e (iso_fin8ComplGraph_of_nonAdj_and_deg _ e hna hdeg) hy_lt
      · -- Graph 7: e_L = 2 (P_3 in G^c[Low]!), pick center c0 non-adj to c1, c2 with B.Adj c1 c2!
        obtain ⟨c0, c1, c2, hc01, hc02, hc12, hLow_c, hna01, hna02, hadj12⟩ :
            ∃ c0 c1 c2 : W, c0 ≠ c1 ∧ c0 ≠ c2 ∧ c1 ≠ c2 ∧ Low = {c0, c1, c2} ∧
              ¬ B.Adj c0 c1 ∧ ¬ B.Adj c0 c2 ∧ B.Adj c1 c2 := by
          by_cases h12 : B.Adj v1 v2
          · rw [if_neg (not_not.mpr h12)] at heL_ge2
            have h01 : ¬ B.Adj v0 v1 := by by_contra h; rw [if_neg (not_not.mpr h)] at heL_ge2; split_ifs at heL_ge2 <;> omega
            have h02 : ¬ B.Adj v0 v2 := by by_contra h; rw [if_neg (not_not.mpr h)] at heL_ge2; split_ifs at heL_ge2; omega
            exact ⟨v0, v1, v2, hv01, hv02, hv12, hLow_eq, h01, h02, h12⟩
          · by_cases h02 : B.Adj v0 v2
            · rw [if_neg (not_not.mpr h02)] at heL_ge2
              have h01 : ¬ B.Adj v0 v1 := by by_contra h; rw [if_neg (not_not.mpr h)] at heL_ge2; split_ifs at heL_ge2; omega
              exact ⟨v1, v0, v2, hv01.symm, hv12, hv02, hLow_eq.trans (hsw12 v0 v1 v2),
                fun h => h01 h.symm, h12, h02⟩
            · have h01 : B.Adj v0 v1 := by by_contra h; exact hall_na ⟨h, h02, h12⟩
              exact ⟨v2, v0, v1, hv02.symm, hv12.symm, hv01, hLow_eq.trans ((hrot v0 v1 v2).trans (hrot v1 v2 v0)),
                fun h => h02 h.symm, fun h => h12 h.symm, h01⟩
        have hdc0 : B.degree c0 = 4 := by
          have : c0 ∈ ({v0, v1, v2} : Finset W) := hLow_eq ▸ hLow_c.symm ▸ Finset.mem_insert_self _ _
          simp only [Finset.mem_insert, Finset.mem_singleton] at this
          rcases this with rfl | rfl | rfl <;> assumption
        have hdc1 : B.degree c1 = 4 := by
          have : c1 ∈ ({v0, v1, v2} : Finset W) := hLow_eq ▸ hLow_c.symm ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
          simp only [Finset.mem_insert, Finset.mem_singleton] at this
          rcases this with rfl | rfl | rfl <;> assumption
        have hdc2 : B.degree c2 = 4 := by
          have : c2 ∈ ({v0, v1, v2} : Finset W) := hLow_eq ▸ hLow_c.symm ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
          simp only [Finset.mem_insert, Finset.mem_singleton] at this
          rcases this with rfl | rfl | rfl <;> assumption
        let B0 := cN c0 ∩ S6; let B1 := cN c1 ∩ S6; let B2 := cN c2 ∩ S6
        have hB0_c : B0.card = 1 := by
          rw [hcA_gen c0 c1 c2 hc01 hc02 hc12 hLow_c, hdc0, if_pos hna01, if_pos hna02]
        have hB1_c : B1.card = 2 := by
          rw [hcA_gen c1 c0 c2 hc01.symm hc12 hc02 (hLow_c.trans (hsw12 c0 c1 c2)), hdc1,
            if_pos (fun h => hna01 h.symm), if_neg (not_not.mpr hadj12)]
        have hB2_c : B2.card = 2 := by
          rw [hcA_gen c2 c0 c1 hc02.symm hc12.symm hc01 (hLow_c.trans ((hrot c0 c1 c2).trans (hrot c1 c2 c0))), hdc2,
            if_pos (fun h => hna02 h.symm), if_neg (not_not.mpr hadj12.symm)]
        obtain ⟨w3, hw3_eq⟩ := Finset.card_eq_one.mp hB0_c
        obtain ⟨l1, hl1_nd, hl1_eq⟩ : ∃ l : List W, l.Nodup ∧ l.toFinset = B1 :=
          ⟨B1.toList, Finset.nodup_toList _, Finset.toList_toFinset _⟩
        obtain ⟨l2, hl2_nd, hl2_eq⟩ : ∃ l : List W, l.Nodup ∧ l.toFinset = B2 :=
          ⟨B2.toList, Finset.nodup_toList _, Finset.toList_toFinset _⟩
        have hl1_len : l1.length = 2 := by rw [← List.toFinset_card_of_nodup hl1_nd, hl1_eq, hB1_c]
        have hl2_len : l2.length = 2 := by rw [← List.toFinset_card_of_nodup hl2_nd, hl2_eq, hB2_c]
        rcases l1 with _ | ⟨w4, _ | ⟨w5, _ | _⟩⟩ <;> simp at hl1_len
        rcases l2 with _ | ⟨w6, _ | ⟨w7, _ | _⟩⟩ <;> simp at hl2_len
        have hB01 : Disjoint B0 B1 := hcN_disj c0 c1 hc01
        have hB02 : Disjoint B0 B2 := hcN_disj c0 c2 hc02
        have hB12 : Disjoint B1 B2 := hcN_disj c1 c2 hc12
        have hLow_disj_B : Disjoint ({c0, c1, c2} : Finset W) (B0 ∪ (B1 ∪ B2)) := by
          rw [Finset.disjoint_left]
          intro z hz1 hz2
          have hz6 : B.degree z = 6 := (Finset.mem_filter.mp ((Finset.union_subset Finset.inter_subset_right
            (Finset.union_subset Finset.inter_subset_right Finset.inter_subset_right)) hz2)).2
          have hzL : z ∈ Low := hLow_c.symm ▸ hz1
          have hzlt : B.degree z < 6 := (Finset.mem_filter.mp hzL).2
          omega
        have hnd8 : [c0, c1, c2, w3, w4, w5, w6, w7].Nodup := by
          have hc_B : ∀ a ∈ [c0, c1, c2], ∀ b ∈ [w3, w4, w5, w6, w7], a ≠ b := by
            intro a ha b hb heq; subst heq
            have hbB : a ∈ B0 ∪ (B1 ∪ B2) := by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
              rcases hb with rfl | rfl | rfl | rfl | rfl
              · exact Finset.mem_union_left _ (hw3_eq.symm ▸ Finset.mem_singleton_self _)
              · exact Finset.mem_union_right _ (Finset.mem_union_left _ (hl1_eq ▸ List.mem_toFinset.mpr (by simp)))
              · exact Finset.mem_union_right _ (Finset.mem_union_left _ (hl1_eq ▸ List.mem_toFinset.mpr (by simp)))
              · exact Finset.mem_union_right _ (Finset.mem_union_right _ (hl2_eq ▸ List.mem_toFinset.mpr (by simp)))
              · exact Finset.mem_union_right _ (Finset.mem_union_right _ (hl2_eq ▸ List.mem_toFinset.mpr (by simp)))
            exact Finset.disjoint_left.mp hLow_disj_B (by simpa using ha) hbB
          have hw3_B1 : ∀ b ∈ [w4, w5], w3 ≠ b := fun b hb heq =>
            Finset.disjoint_left.mp hB01 (hw3_eq.symm ▸ Finset.mem_singleton_self _) (heq ▸ hl1_eq ▸ List.mem_toFinset.mpr hb)
          have hw3_B2 : ∀ b ∈ [w6, w7], w3 ≠ b := fun b hb heq =>
            Finset.disjoint_left.mp hB02 (hw3_eq.symm ▸ Finset.mem_singleton_self _) (heq ▸ hl2_eq ▸ List.mem_toFinset.mpr hb)
          have hB1_B2 : ∀ a ∈ [w4, w5], ∀ b ∈ [w6, w7], a ≠ b := fun a ha b hb heq =>
            Finset.disjoint_left.mp hB12 (hl1_eq ▸ List.mem_toFinset.mpr ha) (heq ▸ hl2_eq ▸ List.mem_toFinset.mpr hb)
          simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, not_false_eq_true, and_true] at hl1_nd hl2_nd ⊢
          refine ⟨⟨hc01, hc02, hc_B _ (by simp) _ (by simp), hc_B _ (by simp) _ (by simp),
            hc_B _ (by simp) _ (by simp), hc_B _ (by simp) _ (by simp), hc_B _ (by simp) _ (by simp)⟩,
            ⟨hc12, hc_B _ (by simp) _ (by simp), hc_B _ (by simp) _ (by simp),
            hc_B _ (by simp) _ (by simp), hc_B _ (by simp) _ (by simp), hc_B _ (by simp) _ (by simp)⟩,
            ⟨hc_B _ (by simp) _ (by simp), hc_B _ (by simp) _ (by simp), hc_B _ (by simp) _ (by simp),
            hc_B _ (by simp) _ (by simp), hc_B _ (by simp) _ (by simp)⟩,
            ⟨hw3_B1 _ (by simp), hw3_B1 _ (by simp), hw3_B2 _ (by simp), hw3_B2 _ (by simp)⟩,
            ⟨hl1_nd, hB1_B2 _ (by simp) _ (by simp), hB1_B2 _ (by simp) _ (by simp)⟩,
            ⟨hB1_B2 _ (by simp) _ (by simp), hB1_B2 _ (by simp) _ (by simp)⟩, hl2_nd⟩
        let e := mkFin8Equiv hcard c0 c1 c2 w3 w4 w5 w6 w7 hnd8
        have hna : ∀ p ∈ ([(0,1),(0,2),(0,3),(1,4),(1,5),(2,6),(2,7)] : List (Fin 8 × Fin 8)), ¬ B.Adj (e p.1) (e p.2) := by
          intro p hp
          have hB1_na : ∀ z ∈ [w4, w5], ¬ B.Adj c1 z := fun z hz =>
            ((hcN_mem c1 z).mp (Finset.mem_inter.mp (hl1_eq ▸ List.mem_toFinset.mpr hz)).1).2
          have hB2_na : ∀ z ∈ [w6, w7], ¬ B.Adj c2 z := fun z hz =>
            ((hcN_mem c2 z).mp (Finset.mem_inter.mp (hl2_eq ▸ List.mem_toFinset.mpr hz)).1).2
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact hna01
          · exact hna02
          · exact ((hcN_mem c0 w3).mp (Finset.mem_inter.mp (hw3_eq.symm ▸ Finset.mem_singleton_self _)).1).2
          · exact hB1_na w4 (by simp)
          · exact hB1_na w5 (by simp)
          · exact hB2_na w6 (by simp)
          · exact hB2_na w7 (by simp)
        have hdeg : ∀ a : Fin 8, B.degree (e a) = (fin8ComplGraph [(0,1),(0,2),(0,3),(1,4),(1,5),(2,6),(2,7)]).degree a := by
          have hw3_6 : B.degree w3 = 6 := by
            have hm : w3 ∈ B0 := hw3_eq.symm ▸ Finset.mem_singleton_self _
            exact (Finset.mem_filter.mp (Finset.mem_inter.mp hm).2).2
          have hB1_6 : ∀ z ∈ [w4, w5], B.degree z = 6 := fun z hz => by
            have hm : z ∈ B1 := hl1_eq ▸ List.mem_toFinset.mpr hz
            exact (Finset.mem_filter.mp (Finset.mem_inter.mp hm).2).2
          have hB2_6 : ∀ z ∈ [w6, w7], B.degree z = 6 := fun z hz => by
            have hm : z ∈ B2 := hl2_eq ▸ List.mem_toFinset.mpr hz
            exact (Finset.mem_filter.mp (Finset.mem_inter.mp hm).2).2
          intro a; fin_cases a
          · exact hdc0.trans (by decide)
          · exact hdc1.trans (by decide)
          · exact hdc2.trans (by decide)
          · exact hw3_6.trans (by decide)
          · exact (hB1_6 w4 (by simp)).trans (by decide)
          · exact (hB1_6 w5 (by simp)).trans (by decide)
          · exact (hB2_6 w6 (by simp)).trans (by decide)
          · exact (hB2_6 w7 (by simp)).trans (by decide)
        have hy_lt : (e.symm y).val < 4 := by
          have : y ∈ ({c0, c1, c2} : Finset W) := hLow_c ▸ hy_Low
          simp only [Finset.mem_insert, Finset.mem_singleton] at this
          rcases this with rfl | rfl | rfl
          · change (e.symm (e 0)).val < 4; rw [Equiv.symm_apply_apply]; decide
          · change (e.symm (e 1)).val < 4; rw [Equiv.symm_apply_apply]; decide
          · change (e.symm (e 2)).val < 4; rw [Equiv.symm_apply_apply]; decide
        exact transfer_fin8_clean4 excFin8_7 e (iso_fin8ComplGraph_of_nonAdj_and_deg _ e hna hdeg) hy_lt

/-- **Complement Classification for `5 ≤ |S₆| ≤ 7`:**
Every all-even 2-connected 8-vertex graph `B` with `5 ≤ |S₆| ≤ 7` and `deg_B y < 6` is isomorphic
to one of the 8 explicit `excFin8` graphs (with `y` mapped into `{0, 1, 2, 3}`), hence admits a
clean 4-path decomposition hitting at most `3 ≤ 7/2` vertices of `V \ {y}`! -/
private lemma halfCleanAt_allEven_card8_card7_ge5 {W : Type*} [Fintype W] [DecidableEq W]
    {B : SimpleGraph W} [DecidableRel B.Adj]
    (hcard : Fintype.card W = 8) (h2c : IsTwoConnected B)
    (hall_ev : ∀ v : W, Even (B.degree v))
    {y : W} (hdy : B.degree y < 6)
    (hS6_ge5 : 5 ≤ (Finset.univ.filter (fun v : W => B.degree v = 6)).card)
    (hS6_le7 : (Finset.univ.filter (fun v : W => B.degree v = 6)).card ≤ 7) :
    ∃ L : List (PathPiece B),
      IsCleanDecomp B L ∧ 2 * ((Finset.univ.erase y) ∩ evenSupport B L).card ≤ 7 := by
  have hS6_Low : (Finset.univ.filter (fun v : W => B.degree v = 6)).card +
      (Finset.univ.filter (fun v : W => B.degree v < 6)).card = 8 := by
    have h1 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset W)) (p := fun v => B.degree v = 6)
    have h2 : Finset.univ.filter (fun v : W => ¬ B.degree v = 6) =
        Finset.univ.filter (fun v : W => B.degree v < 6) := by
      ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hle := deg_le_six_of_allEven_card8 hcard h2c hall_ev v; omega
    rw [h2, Finset.card_univ, hcard] at h1; exact h1
  have hLow_card : (Finset.univ.filter (fun v : W => B.degree v < 6)).card = 1 ∨
      (Finset.univ.filter (fun v : W => B.degree v < 6)).card = 2 ∨
      (Finset.univ.filter (fun v : W => B.degree v < 6)).card = 3 := by omega
  rcases hLow_card with h1 | h2 | h3
  · exact card7_ge5_low1 hcard h2c hall_ev hdy h1
  · exact card7_ge5_low2 hcard h2c hall_ev hdy h2
  · exact card7_ge5_low3 hcard h2c hall_ev hdy h3

/- ## 7. Main Assembly: Unconditional `pTree_of_allEven_card_eight` -/

/-- **UNCONDITIONAL `HalfClean` for non-6-regular all-even 2-connected `|V(B)| = 8` (`T2Card8AllEven`):**
Every 2-connected all-even 8-vertex graph `B` that is NOT 6-regular satisfies `HalfClean B`! -/
theorem halfClean_of_allEven_card_eight_not_six_reg {W : Type*} [Fintype W] [DecidableEq W]
    (B : SimpleGraph W) [DecidableRel B.Adj]
    (hcard : Fintype.card W = 8) (h2c : IsTwoConnected B)
    (hall_ev : ∀ v : W, Even (B.degree v))
    (hnot6reg : ¬ ∀ v : W, B.degree v = 6) :
    HalfClean B := by
  classical
  by_cases hΔ5 : ∀ v : W, B.degree v ≤ 5
  · exact halfClean_of_connected_card_ge_six_deg_le_five B h2c.2.1 (by omega) hΔ5
  have hΔ6 : ∀ v : W, B.degree v ≤ 6 := deg_le_six_of_allEven_card8 hcard h2c hall_ev
  have hex_deg6 : ∃ u : W, B.degree u = 6 := by
    push Not at hΔ5
    rcases hΔ5 with ⟨u, hu⟩
    exact ⟨u, le_antisymm (hΔ6 u) (by omega)⟩
  have hS6_le7 : (Finset.univ.filter (fun v : W => B.degree v = 6)).card ≤ 7 := by
    obtain ⟨v0, hv0⟩ : ∃ v0 : W, B.degree v0 ≠ 6 := by push Not at hnot6reg; exact hnot6reg
    have hsub : Finset.univ.filter (fun v : W => B.degree v = 6) ⊆ Finset.univ.erase v0 := fun z hz =>
      Finset.mem_erase.mpr ⟨fun h => hv0 (h ▸ (Finset.mem_filter.mp hz).2), Finset.mem_univ z⟩
    calc (Finset.univ.filter (fun v : W => B.degree v = 6)).card
        ≤ (Finset.univ.erase v0).card := Finset.card_le_card hsub
      _ = 7 := by rw [Finset.card_erase_of_mem (Finset.mem_univ v0), Finset.card_univ, hcard]
  intro B₀ hB₀_ev
  have hB₀_le8 : B₀.card ≤ 8 := by
    calc B₀.card ≤ Finset.univ.card := Finset.card_le_card (Finset.subset_univ _)
      _ = 8 := by rw [Finset.card_univ, hcard]
  by_cases hdeg6_out : ∃ u : W, B.degree u = 6 ∧ u ∉ B₀
  · rcases hdeg6_out with ⟨u, hdu, hu_notB0⟩
    exact halfClean_deg6_allEven_notB0_of_induce hΔ6 hdu (fun z _ => hall_ev z) hB₀_ev hu_notB0
      (halfClean_induce_erase_deg6_allEven_card8 hcard hall_ev hdu)
  push Not at hdeg6_out
  by_cases hB₀_even : Even B₀.card
  · obtain ⟨u, hdu⟩ := hex_deg6
    have huB₀ : u ∈ B₀ := hdeg6_out u hdu
    obtain ⟨L₀, hclean, hhalf'⟩ :=
      halfClean_deg6_allEven_notB0_of_induce hΔ6 hdu (fun z _ => hall_ev z)
        (fun w _ => hall_ev w) (Finset.notMem_erase u B₀)
        (halfClean_induce_erase_deg6_allEven_card8 hcard hall_ev hdu)
    have hcard_er_u : (B₀.erase u).card = B₀.card - 1 := Finset.card_erase_of_mem huB₀
    have hB₀_pos : 1 ≤ B₀.card := Finset.card_pos.mpr ⟨u, huB₀⟩
    have hsub : B₀ ∩ evenSupport B L₀ ⊆ insert u ((B₀.erase u) ∩ evenSupport B L₀) := by
      intro w hw
      rcases Finset.mem_inter.mp hw with ⟨hwB, hwS⟩
      by_cases hwu : w = u
      · rw [hwu]; exact Finset.mem_insert_self u _
      · exact Finset.mem_insert_of_mem (Finset.mem_inter.mpr ⟨Finset.mem_erase.mpr ⟨hwu, hwB⟩, hwS⟩)
    have hle1 : (B₀ ∩ evenSupport B L₀).card ≤ ((B₀.erase u) ∩ evenSupport B L₀).card + 1 :=
      (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
    rcases hB₀_even with ⟨k, hk⟩
    exact ⟨L₀, hclean, by omega⟩
  have hB₀_odd : Odd B₀.card := Nat.not_even_iff_odd.mp hB₀_even
  by_cases hv_del5 : ∃ v : W, v ∉ B₀ ∧ ∀ u : W, B.degree u = 6 → u ≠ v → B.Adj v u
  · rcases hv_del5 with ⟨v, hv_notB0, hv_adj6⟩
    have hH_hc : HalfClean (B.induce {z : W | z ≠ v}) :=
      halfClean_induce_erase_of_del_delta_le5 hcard h2c
        ((del_delta_le5_iff hcard h2c hall_ev v).mpr hv_adj6)
    rcases allEven_card8_deg_cases hcard h2c hall_ev v with hdv2 | hdv4 | hdv6
    · exact halfCleanAt_deg2_allEven_notB0 hdv2 (fun z _ => hall_ev z) hB₀_ev hv_notB0 hH_hc
    · have hk4 : ((B.neighborFinset v).filter (fun w => Even (B.degree w))).card = 4 := by
        have hfilt : (B.neighborFinset v).filter (fun w => Even (B.degree w)) = B.neighborFinset v :=
          Finset.filter_true_of_mem (fun w _ => hall_ev w)
        rw [hfilt, B.card_neighborFinset_eq_degree, hdv4]
      exact halfCleanAt_deg4_zero_cont hdv4 hB₀_ev (Or.inr hk4) (Or.inl hv_notB0) hH_hc
    · exact absurd (hdeg6_out v hdv6) hv_notB0
  push Not at hv_del5
  have hB₀_ge4 : 4 ≤ B₀.card := by
    let S6 := Finset.univ.filter (fun u : W => B.degree u = 6)
    have hS6_sub_B0 : S6 ⊆ B₀ := fun u hu => hdeg6_out u (Finset.mem_filter.mp hu).2
    let f : W → W := fun v =>
      if h : v ∉ B₀ then Classical.choose (hv_del5 v h) else v
    have hf_maps : Set.MapsTo f (↑(Finset.univ \ B₀) : Set W) (↑S6 : Set W) := by
      intro v hv
      have hvnot : v ∉ B₀ := (Finset.mem_sdiff.mp hv).2
      have hspec := Classical.choose_spec (hv_del5 v hvnot)
      simp only [f, dif_pos hvnot, Finset.mem_coe, S6, Finset.mem_filter, Finset.mem_univ, true_and]
      exact hspec.1
    have hf_inj : Set.InjOn f (↑(Finset.univ \ B₀) : Set W) := by
      intro v1 hv1 v2 hv2 heq
      have h1not : v1 ∉ B₀ := (Finset.mem_sdiff.mp hv1).2
      have h2not : v2 ∉ B₀ := (Finset.mem_sdiff.mp hv2).2
      simp only [f, dif_pos h1not, dif_pos h2not] at heq
      have hs1 := Classical.choose_spec (hv_del5 v1 h1not)
      have hs2 := Classical.choose_spec (hv_del5 v2 h2not)
      set u := Classical.choose (hv_del5 v1 h1not)
      have hdu : B.degree u = 6 := hs1.1
      have hna1 : ¬ B.Adj u v1 := fun h => hs1.2.2 h.symm
      have hna2 : ¬ B.Adj u v2 := fun h => (heq ▸ hs2.2.2) h.symm
      have hv1u : v1 ≠ u := hs1.2.1.symm
      have hv2u : v2 ≠ u := (heq ▸ hs2.2.1).symm
      obtain ⟨w, _, huniq⟩ := unique_nonAdj_of_deg6_card8 hcard hdu
      exact (huniq v1 ⟨hv1u, hna1⟩).trans (huniq v2 ⟨hv2u, hna2⟩).symm
    have hle : (Finset.univ \ B₀).card ≤ S6.card := Finset.card_le_card_of_injOn f hf_maps hf_inj
    have hcomp : (Finset.univ \ B₀).card = 8 - B₀.card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hcard]
    have hS6_le : S6.card ≤ B₀.card := Finset.card_le_card hS6_sub_B0
    omega
  have hB₀_57 : B₀.card = 5 ∨ B₀.card = 7 := by
    rcases hB₀_odd with ⟨k, hk⟩; omega
  rcases hB₀_57 with h5 | h7
  · exact halfCleanAt_allEven_card8_card5 hcard h2c hall_ev h5 hdeg6_out hv_del5
  · have hcomp1 : (Finset.univ \ B₀).card = 1 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hcard, h7]
    obtain ⟨y, hy_eq⟩ := Finset.card_eq_one.mp hcomp1
    have hy_notB0 : y ∉ B₀ := (Finset.mem_sdiff.mp (hy_eq.symm ▸ Finset.mem_singleton_self y)).2
    have hB₀_eq : B₀ = Finset.univ.erase y := by
      ext w
      simp only [Finset.mem_erase, Finset.mem_univ, and_true]
      constructor
      · intro hw hwy; exact hy_notB0 (hwy ▸ hw)
      · intro hwy
        by_contra hwnot
        have : w ∈ Finset.univ \ B₀ := Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, hwnot⟩
        rw [hy_eq, Finset.mem_singleton] at this
        exact hwy this
    have hdy_lt6 : B.degree y < 6 := by
      have hle := hΔ6 y
      have hne : B.degree y ≠ 6 := fun h => hy_notB0 (hdeg6_out y h)
      omega
    by_cases hS6_le4 : (Finset.univ.filter (fun v : W => B.degree v = 6)).card ≤ 4
    · obtain ⟨L₀, hclean, hhalf⟩ :=
        halfCleanAt_allEven_card8_card7_le4 hcard h2c hall_ev hS6_le4 (hv_del5 y hy_notB0)
      exact ⟨L₀, hclean, by rw [hB₀_eq, Finset.card_erase_of_mem (Finset.mem_univ y), Finset.card_univ, hcard]; exact hhalf⟩
    · obtain ⟨L₀, hclean, hhalf⟩ :=
        halfCleanAt_allEven_card8_card7_ge5 hcard h2c hall_ev hdy_lt6 (by omega) hS6_le7
      exact ⟨L₀, hclean, by rw [hB₀_eq, Finset.card_erase_of_mem (Finset.mem_univ y), Finset.card_univ, hcard]; exact hhalf⟩

/-- **UNCONDITIONAL ALL-EVEN `|V(B)| = 8` THEOREM (`T2Card8AllEven`):**
Every 2-connected graph `B` with `|V(B)| = 8` and all vertex degrees even satisfies `PTree B`!
Zero hypotheses, zero `sorry`, strictly `[propext, Classical.choice, Quot.sound]`. -/
theorem pTree_of_allEven_card_eight {W : Type*} [Fintype W] [DecidableEq W]
    (B : SimpleGraph W) [DecidableRel B.Adj]
    (hcard : Fintype.card W = 8) (h2c : IsTwoConnected B)
    (hall_ev : ∀ v : W, Even (B.degree v)) :
    PTree B := by
  classical
  by_cases h6reg : ∀ v : W, B.degree v = 6
  · exact pTree_of_six_regular_card_eight B hcard h6reg
  · have hhc := halfClean_of_allEven_card_eight_not_six_reg B hcard h2c hall_ev h6reg
    have hpos_ev : ∀ v : W, Even (B.degree v) → ∃ u : W, B.Adj v u := by
      intro v _
      have hge2 := min_deg_ge_two h2c v
      rw [← B.card_neighborFinset_eq_degree] at hge2
      obtain ⟨u, hu⟩ := Finset.card_pos.mp (by omega : 0 < (B.neighborFinset v).card)
      exact ⟨u, (mem_neighborFinset B v u).mp hu⟩
    intro y t ht
    let B₀ := (Finset.univ.erase y).filter (fun v => Even (B.degree v) ∧ t v = 0)
    obtain ⟨L₀, hclean, hhalf⟩ := hhc B₀ (fun v _ => hall_ev v)
    obtain ⟨L, hdec, hec_y, hbound⟩ := clean_split_bound_pub hpos_ev hclean y t ht
    change (∑ v ∈ Finset.univ.erase y, Nat.dist (endCount L v) (t v)) + B₀.card ≤
      (Finset.univ.erase y).card + 2 * (B₀ ∩ evenSupport B L₀).card at hbound
    have hcard_er : (Finset.univ.erase y).card = 7 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ y), Finset.card_univ, hcard]
    have hec_y_le2 : endCount L₀ y ≤ 2 := by
      rcases hclean.2.2 y (hall_ev y) with h0 | h2 <;> omega
    rw [hcard]
    exact ⟨L, hdec, by omega, by omega⟩

end Erdos583.T2Card8AllEven
