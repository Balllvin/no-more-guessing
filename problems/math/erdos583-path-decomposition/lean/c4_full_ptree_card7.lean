import C4ApexForest
import C3H2BookProofs7And8
import C5HalfCleanCore
import C6H2Complete

/-!
# Book Proof #15 (`halfCleanAt_deg4_zero_cont`, ALL `Δ`) & Full `PTree` for ALL 2-Connected `|V| = 7` Blocks

This module proves:
1. **Universal Vertex-Insertion Combinators** (`insert_vertex_zero_cont`, `insert_vertex_one_cont`)
   and the **Bipartite Endpoint-Matching Lemma** (`exists_endpoint_matching`,
   `exists_endpoint_matching_forced`) for arbitrary finite simple graphs (all `Δ`).
2. **Book Proof #15 (`halfCleanAt_deg4_zero_cont` — ALL `Δ`):** Zero-continuation `deg(u) = 4`
   `HalfCleanAt` lift for `k(u) ∈ {3, 4}` under arbitrary maximum degree `Δ`.
3. **Full `PTree B` for EVERY 2-connected block `B` of order `|V(B)| = 7`**
   (`pTree_of_card_seven_of_H1`), parametrized cleanly on `HalfClean` for 6-vertex induced
   subgraphs and `PTree` for `Δ ≤ 5`, pushing the `R2.H2` frontier strictly to `|V(B)| ≥ 8`.
-/

namespace Erdos583.C4FullPTreeCard7

open SimpleGraph
open Erdos583.C5BlockReduction
open Erdos583.C5CleanPair
open Erdos583.C5ForestCleanPair
open Erdos583.C5HalfCleanCore
open Erdos583.C5TriFreeCactusPTree
open Erdos583.C3H2BookProofs7And8
open Erdos583.C6H2Complete

/- ## Section 1: Universal Piece & Vertex-Insertion Combinators (ALL `Δ`) -/

private lemma mem_edgeUnion_of_mem {V : Type*} {G : SimpleGraph V}
    {L : List (PathPiece G)} {P : PathPiece G} {e : Sym2 V}
    (hP : P ∈ L) (he : e ∈ P.walk.toSubgraph.edgeSet) : e ∈ edgeUnion L :=
  Set.mem_iUnion₂.mpr ⟨P, hP, he⟩

private lemma exists_mem_of_mem_edgeUnion {V : Type*} {G : SimpleGraph V}
    {L : List (PathPiece G)} {e : Sym2 V} (he : e ∈ edgeUnion L) :
    ∃ P ∈ L, e ∈ P.walk.toSubgraph.edgeSet := by
  rcases Set.mem_iUnion₂.mp he with ⟨P, hP, heP⟩
  exact ⟨P, hP, heP⟩

private lemma extendPieceAt_congr {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {P : PathPiece G} {w₁ w₂ v : V} (hw_eq : w₁ = w₂)
    (h1 : P.fst = w₁ ∨ P.snd = w₁) (hv : v ∉ P.walk.support) (ha1 : G.Adj w₁ v)
    (h2 : P.fst = w₂ ∨ P.snd = w₂) (ha2 : G.Adj w₂ v) :
    extendPieceAt P h1 hv ha1 = extendPieceAt P h2 hv ha2 := by
  subst hw_eq; rfl

private lemma mem_support_of_eq {V : Type*} {G : SimpleGraph V} {P : PathPiece G}
    {a b : V} (h : a = b) (hb : b ∈ P.walk.support) : a ∈ P.walk.support :=
  h ▸ hb

private lemma edgeUnion_eq_of_delete_union {V : Type*} {G : SimpleGraph V} {v : V}
    {L_ext L_rem : List (PathPiece G)} {usedVerts rest : List V}
    (hu_ext : edgeUnion L_ext = (deleteVertexEdges G v).edgeSet ∪ {e | ∃ w ∈ usedVerts, e = s(v, w)})
    (hu_rem : edgeUnion L_rem = {e | ∃ w ∈ rest, e = s(v, w)})
    (hused_adj : ∀ w ∈ usedVerts, G.Adj v w)
    (hrest_adj : ∀ w ∈ rest, G.Adj v w)
    (hcover : ∀ w : V, G.Adj v w → w ∈ usedVerts ∨ w ∈ rest) :
    edgeUnion (L_ext ++ L_rem) = G.edgeSet := by
  rw [edgeUnion_append, hu_ext, hu_rem]
  ext e
  induction e using Sym2.ind with
  | _ a b =>
    simp only [Set.mem_union, Set.mem_ofPred_eq, SimpleGraph.mem_edgeSet]
    constructor
    · rintro ((hab | ⟨w, hw, hsym⟩) | ⟨w, hw, hsym⟩)
      · exact (deleteVertexEdges_adj.mp hab).1
      · have hvw := hused_adj w hw
        rw [Sym2.eq_iff] at hsym
        rcases hsym with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hvw
        · exact hvw.symm
      · have hvw := hrest_adj w hw
        rw [Sym2.eq_iff] at hsym
        rcases hsym with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hvw
        · exact hvw.symm
    · intro hab
      by_cases hav : a = v
      · subst hav
        rcases hcover b hab with hb | hb
        · exact Or.inl (Or.inr ⟨b, hb, rfl⟩)
        · exact Or.inr ⟨b, hb, rfl⟩
      · by_cases hbv : b = v
        · subst hbv
          rcases hcover a hab.symm with ha | ha
          · exact Or.inl (Or.inr ⟨a, ha, Sym2.eq_swap⟩)
          · exact Or.inr ⟨a, ha, Sym2.eq_swap⟩
        · exact Or.inl (Or.inl (deleteVertexEdges_adj.mpr ⟨hab, hav, hbv⟩))

/-- Lift a clean path decomposition of `G.induce {z | z ≠ v}` to a clean path decomposition
of `H = deleteVertexEdges G v` on the original vertex type `V`, with exact `evenSupport` transfer. -/
lemma lift_induce_clean {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (v : V) [DecidableRel (G.induce {z : V | z ≠ v}).Adj]
    (hH : HalfClean (G.induce {z : V | z ≠ v}))
    (X : Finset V) (hXv : v ∉ X) (hX_ev : ∀ w ∈ X, Even ((deleteVertexEdges G v).degree w)) :
    ∃ L_H : List (PathPiece (deleteVertexEdges G v)),
      IsCleanDecomp (deleteVertexEdges G v) L_H ∧
      2 * (X ∩ evenSupport (deleteVertexEdges G v) L_H).card ≤ X.card := by
  classical
  let H := deleteVertexEdges G v
  let Gv := G.induce {z : V | z ≠ v}
  let emb : Gv →g H :=
    { toFun := Subtype.val
      map_rel' := fun {x y} hxy => deleteVertexEdges_adj.mpr ⟨hxy, x.property, y.property⟩ }
  have hemb_inj : Function.Injective emb := Subtype.val_injective
  have hdeg_eq : ∀ x : {z : V // z ≠ v}, Gv.degree x = H.degree x.val := by
    intro x
    rw [← Gv.card_neighborFinset_eq_degree, ← H.card_neighborFinset_eq_degree]
    have himg : (Gv.neighborFinset x).image Subtype.val = H.neighborFinset x.val := by
      ext y
      rw [Finset.mem_image, mem_neighborFinset, deleteVertexEdges_adj]
      constructor
      · rintro ⟨w, hw, rfl⟩
        rw [mem_neighborFinset] at hw
        exact ⟨hw, x.property, w.property⟩
      · rintro ⟨hxy, _, hyv⟩
        exact ⟨⟨y, hyv⟩, (mem_neighborFinset Gv x ⟨y, hyv⟩).mpr hxy, rfl⟩
    rw [← himg, Finset.card_image_of_injective _ Subtype.val_injective]
  let Xv : Finset {z : V // z ≠ v} := Finset.univ.filter (fun x => x.val ∈ X)
  have hXv_ev : ∀ x ∈ Xv, Even (Gv.degree x) := by
    intro x hx
    rw [hdeg_eq x]
    exact hX_ev x.val (Finset.mem_filter.mp hx).2
  obtain ⟨Lv, hclean_v, hhalf_v⟩ := hH Xv hXv_ev
  let LH : List (PathPiece H) := Lv.map (PathPiece.map emb hemb_inj)
  have hpd_H : PairwiseEdgeDisj LH := hclean_v.1.1.map emb hemb_inj
  have hu_H : edgeUnion LH = H.edgeSet := by
    ext e
    rw [edgeUnion_map]
    constructor
    · rintro ⟨e', he', rfl⟩
      rw [hclean_v.1.2] at he'
      induction e' using Sym2.ind with
      | _ x y => exact deleteVertexEdges_adj.mpr ⟨he', x.property, y.property⟩
    · intro he
      induction e using Sym2.ind with
      | _ x y =>
        have hxy := deleteVertexEdges_adj.mp he
        refine ⟨s(⟨x, hxy.2.1⟩, ⟨y, hxy.2.2⟩), ?_, rfl⟩
        rw [hclean_v.1.2]
        exact hxy.1
  have hend_H : ∀ x : {z : V // z ≠ v}, endCount LH x.val = endCount Lv x := by
    intro x
    have hcnt : ∀ (L : List (PathPiece Gv)),
        endCount (L.map (PathPiece.map emb hemb_inj)) x.val = endCount L x := by
      intro L
      induction L with
      | nil => simp [endCount]
      | cons P rest ih =>
        rw [List.map_cons, endCount_cons_add, endCount_cons_add, ih]
        simp [PathPiece.map, emb, Subtype.ext_iff]
        rfl
    exact hcnt Lv
  have hend_v : endCount LH v = 0 := by
    rw [endCount, List.countP_eq_zero]
    intro P hP
    rcases List.mem_map.mp hP with ⟨Q, _, rfl⟩
    simp [PathPiece.map, emb, Ne.symm Q.fst.property, Ne.symm Q.snd.property]
  have hclean_H : IsCleanDecomp H LH := by
    refine ⟨⟨hpd_H, hu_H⟩, ?_, ?_⟩
    · intro w hw
      by_cases hwv : w = v
      · subst hwv
        exfalso
        have : H.degree w = 0 := deleteVertexEdges_degree_self G w
        rw [this] at hw
        exact Nat.not_even_iff_odd.mpr hw ⟨0, rfl⟩
      · let x : {z : V // z ≠ v} := ⟨w, hwv⟩
        rw [hend_H x]
        exact hclean_v.2.1 x (by rw [hdeg_eq x]; exact hw)
    · intro w hw
      by_cases hwv : w = v
      · subst hwv; exact Or.inl hend_v
      · let x : {z : V // z ≠ v} := ⟨w, hwv⟩
        rw [hend_H x]
        exact hclean_v.2.2 x (by rw [hdeg_eq x]; exact hw)
  have hcard_X : Xv.card = X.card := by
    have himg : Xv.image Subtype.val = X := by
      ext w
      simp only [Finset.mem_image, Xv, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨x, hx, hxw⟩ => hxw ▸ hx, fun hw => ⟨⟨w, fun h => hXv (h ▸ hw)⟩, hw, rfl⟩⟩
    rw [← himg, Finset.card_image_of_injective _ Subtype.val_injective]
  have hcard_inter : (X ∩ evenSupport H LH).card = (Xv ∩ evenSupport Gv Lv).card := by
    have himg : (Xv ∩ evenSupport Gv Lv).image Subtype.val = X ∩ evenSupport H LH := by
      ext w
      simp only [Finset.mem_image, Finset.mem_inter, Xv, Finset.mem_filter, Finset.mem_univ,
        true_and, mem_evenSupport]
      constructor
      · rintro ⟨x, ⟨hxX, hxev, hxec⟩, rfl⟩
        exact ⟨hxX, hdeg_eq x ▸ hxev, (hend_H x).symm ▸ hxec⟩
      · rintro ⟨hwX, hwev, hwec⟩
        let x : {z : V // z ≠ v} := ⟨w, fun h => hXv (h ▸ hwX)⟩
        exact ⟨x, ⟨hwX, (hdeg_eq x).symm ▸ hwev, (hend_H x) ▸ hwec⟩, rfl⟩
    rw [← himg, Finset.card_image_of_injective _ Subtype.val_injective]
  dsimp only [H, Gv] at hcard_inter
  exact ⟨LH, hclean_H, by omega⟩

/-- Lift a piece of `deleteVertexEdges G v` to a piece of `G`, preserving endpoints, edge set,
and non-membership of `v` in vertex support. -/
def liftPieceToG {V : Type*} {G : SimpleGraph V} {v : V}
    (P : PathPiece (deleteVertexEdges G v)) : PathPiece G :=
  P.map (Hom.ofLE (deleteVertexEdges_le G v)) Function.injective_id

lemma liftPieceToG_fst {V : Type*} {G : SimpleGraph V} {v : V}
    (P : PathPiece (deleteVertexEdges G v)) : (liftPieceToG P).fst = P.fst := rfl

lemma liftPieceToG_snd {V : Type*} {G : SimpleGraph V} {v : V}
    (P : PathPiece (deleteVertexEdges G v)) : (liftPieceToG P).snd = P.snd := rfl

lemma liftPieceToG_edgeSet {V : Type*} {G : SimpleGraph V} {v : V}
    (P : PathPiece (deleteVertexEdges G v)) :
    (liftPieceToG P).walk.toSubgraph.edgeSet = P.walk.toSubgraph.edgeSet := by
  ext e
  simp only [liftPieceToG, PathPiece.map, Walk.mem_edges_toSubgraph, Walk.edges_map, List.mem_map]
  constructor
  · rintro ⟨e', he', heq⟩
    have : Sym2.map (Hom.ofLE (deleteVertexEdges_le G v)) e' = e' := by
      induction e' using Sym2.ind with | _ a b => rfl
    rw [← heq, this]; exact he'
  · intro he
    refine ⟨e, he, ?_⟩
    induction e using Sym2.ind with | _ a b => rfl

lemma liftPieceToG_mem_support {V : Type*} {G : SimpleGraph V} {v : V}
    (P : PathPiece (deleteVertexEdges G v)) (z : V) :
    z ∈ (liftPieceToG P).walk.support ↔ z ∈ P.walk.support := by
  simp [liftPieceToG, PathPiece.map, Walk.support_map]

lemma liftPieceToG_v_not_mem {V : Type*} {G : SimpleGraph V} {v : V}
    (P : PathPiece (deleteVertexEdges G v)) : v ∉ (liftPieceToG P).walk.support := by
  rw [liftPieceToG_mem_support]
  exact not_mem_support_of_deleteVertexEdges P

lemma liftPieceToG_endCount {V : Type*} [DecidableEq V] {G : SimpleGraph V} {v : V}
    (L : List (PathPiece (deleteVertexEdges G v))) (z : V) :
    endCount (L.map liftPieceToG) z = endCount L z := by
  induction L with
  | nil => simp [endCount]
  | cons P rest ih =>
    rw [List.map_cons, endCount_cons_add, endCount_cons_add, ih]
    rfl

lemma liftPieceToG_edgeUnion {V : Type*} {G : SimpleGraph V} {v : V}
    (L : List (PathPiece (deleteVertexEdges G v))) :
    edgeUnion (L.map liftPieceToG) = edgeUnion L := by
  ext e
  simp only [edgeUnion, Set.mem_iUnion, List.mem_map, exists_prop]
  constructor
  · rintro ⟨_, ⟨P, hP, rfl⟩, he⟩
    exact ⟨P, hP, (liftPieceToG_edgeSet P) ▸ he⟩
  · rintro ⟨P, hP, he⟩
    exact ⟨liftPieceToG P, ⟨P, hP, rfl⟩, (liftPieceToG_edgeSet P).symm ▸ he⟩

lemma liftPieceToG_pairwise {V : Type*} {G : SimpleGraph V} {v : V}
    {L : List (PathPiece (deleteVertexEdges G v))} (h : PairwiseEdgeDisj L) :
    PairwiseEdgeDisj (L.map liftPieceToG) :=
  h.map (Hom.ofLE (deleteVertexEdges_le G v)) Function.injective_id

/-- Single-edge `PathPiece` from `a` to `b`. -/
def mkSingleEdge {V : Type*} {G : SimpleGraph V} {a b : V} (hab : G.Adj a b) : PathPiece G :=
  ⟨a, b, Walk.cons hab Walk.nil,
    by rw [Walk.isPath_def]; simp [hab.ne], hab.ne⟩

lemma mkSingleEdge_edgeSet {V : Type*} {G : SimpleGraph V} {a b : V} (hab : G.Adj a b) :
    (mkSingleEdge hab).walk.toSubgraph.edgeSet = {s(a, b)} := by
  ext e; simp [mkSingleEdge]

/-- Two-edge `PathPiece` `a — v — b`. -/
def mkTwoEdge {V : Type*} {G : SimpleGraph V} {a v b : V}
    (hav : G.Adj a v) (hvb : G.Adj v b) (hab : a ≠ b) : PathPiece G :=
  ⟨a, b, Walk.cons hav (Walk.cons hvb Walk.nil),
    by
      rw [Walk.isPath_def]
      simp [hav.ne, hvb.ne, hab],
    hab⟩

lemma mkTwoEdge_edgeSet {V : Type*} {G : SimpleGraph V} {a v b : V}
    (hav : G.Adj a v) (hvb : G.Adj v b) (hab : a ≠ b) :
    (mkTwoEdge hav hvb hab).walk.toSubgraph.edgeSet = {s(a, v), s(v, b)} := by
  ext e; simp [mkTwoEdge, or_comm]

/-- Double extension of a piece `P` ending at `w` through `v` to a second neighbor `x`:
built in 2 lines by applying `C5HalfCleanCore.extendPieceAt` twice! -/
def extendPieceTwo {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (P : PathPiece G) {w v x : V}
    (hw : P.fst = w ∨ P.snd = w)
    (hv_not : v ∉ P.walk.support) (hx_not : x ∉ P.walk.support)
    (hwv : G.Adj w v) (hvx : G.Adj v x) : PathPiece G :=
  let P₁ := extendPieceAt P hw hv_not hwv
  have hx_not₁ : x ∉ P₁.walk.support := by
    rw [extendPieceAt_mem_support]
    push Not
    exact ⟨hvx.ne.symm, hx_not⟩
  extendPieceAt P₁ (Or.inl (extendPieceAt_fst P hw hv_not hwv)) hx_not₁ hvx

lemma extendPieceTwo_edgeSet {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (P : PathPiece G) {w v x : V}
    (hw : P.fst = w ∨ P.snd = w)
    (hv_not : v ∉ P.walk.support) (hx_not : x ∉ P.walk.support)
    (hwv : G.Adj w v) (hvx : G.Adj v x) :
    (extendPieceTwo P hw hv_not hx_not hwv hvx).walk.toSubgraph.edgeSet =
      insert s(v, x) (insert s(w, v) P.walk.toSubgraph.edgeSet) := by
  dsimp only [extendPieceTwo]
  rw [extendPieceAt_edgeSet, extendPieceAt_edgeSet]

lemma extendPieceTwo_endContrib {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (P : PathPiece G) {w v x : V}
    (hw : P.fst = w ∨ P.snd = w)
    (hv_not : v ∉ P.walk.support) (hx_not : x ∉ P.walk.support)
    (hwv : G.Adj w v) (hvx : G.Adj v x) (z : V) :
    (if (extendPieceTwo P hw hv_not hx_not hwv hvx).fst = z then 1 else 0) +
      (if (extendPieceTwo P hw hv_not hx_not hwv hvx).snd = z then 1 else 0) +
      (if z = w then 1 else 0) =
    (if P.fst = z then 1 else 0) + (if P.snd = z then 1 else 0) +
      (if z = x then 1 else 0) := by
  have h1 := extendPieceAt_endContrib P hw hv_not hwv z
  have hx_not₁ : x ∉ (extendPieceAt P hw hv_not hwv).walk.support := by
    rw [extendPieceAt_mem_support]; push Not; exact ⟨hvx.ne.symm, hx_not⟩
  have h2 := extendPieceAt_endContrib (extendPieceAt P hw hv_not hwv)
    (Or.inl (extendPieceAt_fst P hw hv_not hwv)) hx_not₁ hvx z
  have hfst : (extendPieceTwo P hw hv_not hx_not hwv hvx).fst =
      (extendPieceAt (extendPieceAt P hw hv_not hwv)
        (Or.inl (extendPieceAt_fst P hw hv_not hwv)) hx_not₁ hvx).fst := rfl
  have hsnd : (extendPieceTwo P hw hv_not hx_not hwv hvx).snd =
      (extendPieceAt (extendPieceAt P hw hv_not hwv)
        (Or.inl (extendPieceAt_fst P hw hv_not hwv)) hx_not₁ hvx).snd := rfl
  rw [hfst, hsnd]
  omega

/-- Edge-disjointness of `s(w, v)` from any piece not containing `v` in its support. -/
lemma incident_edge_not_mem_piece {V : Type*} {G : SimpleGraph V} {P : PathPiece G}
    {v w : V} (hv_not : v ∉ P.walk.support) :
    s(w, v) ∉ P.walk.toSubgraph.edgeSet := by
  intro hmem
  rw [Walk.mem_edges_toSubgraph] at hmem
  exact hv_not (P.walk.fst_mem_support_of_mem_edges (by simpa [Sym2.eq_swap] using hmem))

/-- Pair a nodup list `rest` of neighbors of `v` into `twoEdge` pieces (plus one `singleEdge`
if `rest.length` is odd). -/
lemma pair_remaining_edges {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (v : V) (rest : List V) (hnd : rest.Nodup) (hadj : ∀ w ∈ rest, G.Adj v w) :
    ∃ L_rem : List (PathPiece G),
      PairwiseEdgeDisj L_rem ∧
      edgeUnion L_rem = {e | ∃ w ∈ rest, e = s(v, w)} ∧
      (∀ z : V, endCount L_rem z =
        (if z = v then rest.length % 2 else 0) + (if z ∈ rest then 1 else 0)) := by
  induction hlen : rest.length using Nat.strong_induction_on generalizing rest with
  | h k ih =>
    match rest with
    | [] =>
      subst hlen
      refine ⟨[], List.Pairwise.nil, ?_, ?_⟩
      · ext e; simp [edgeUnion]
      · intro z; simp [endCount]
    | [a] =>
      subst hlen
      have hva : G.Adj v a := hadj a (List.mem_cons_self)
      refine ⟨[mkSingleEdge hva], List.pairwise_singleton _ _, ?_, ?_⟩
      · ext e
        simp only [edgeUnion, Set.mem_iUnion, List.mem_singleton, exists_prop, exists_eq_left,
          mkSingleEdge_edgeSet, Set.mem_singleton_iff, Set.mem_ofPred_eq]
      · intro z
        rw [endCount_cons_add]
        simp only [endCount, List.countP_nil, mkSingleEdge,
          List.length_singleton, List.mem_singleton, Nat.add_zero]
        have hne : v ≠ a := hva.ne
        by_cases hzv : z = v
        · subst hzv; simp [hne, Ne.symm hne]
        · by_cases hza : z = a
          · subst hza; simp [hne, Ne.symm hne]
          · simp [hzv, hza, Ne.symm hzv, Ne.symm hza]
    | a :: b :: tail =>
      subst hlen
      have hnd_a : a ∉ b :: tail := (List.nodup_cons.mp hnd).1
      have hnd_b : b ∉ tail := (List.nodup_cons.mp (List.nodup_cons.mp hnd).2).1
      have hnd_t : tail.Nodup := (List.nodup_cons.mp (List.nodup_cons.mp hnd).2).2
      have hab : a ≠ b := fun h => hnd_a (h ▸ List.mem_cons_self)
      have hva : G.Adj v a := hadj a (by simp)
      have hvb : G.Adj v b := hadj b (by simp)
      have hadj_t : ∀ w ∈ tail, G.Adj v w := fun w hw => hadj w (by simp [hw])
      obtain ⟨L_t, hpd_t, hu_t, hec_t⟩ := ih tail.length (by simp) tail hnd_t hadj_t rfl
      let Q := mkTwoEdge hva.symm hvb hab
      have hdisj_Q : ∀ P ∈ L_t, Disjoint Q.walk.toSubgraph.edgeSet P.walk.toSubgraph.edgeSet := by
        intro P hP
        rw [Set.disjoint_left]
        intro e heQ heP
        have he_in : e ∈ edgeUnion L_t := mem_edgeUnion_of_mem hP heP
        rw [hu_t] at he_in
        rcases he_in with ⟨w, hw, rfl⟩
        rw [mkTwoEdge_edgeSet] at heQ
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at heQ
        rcases heQ with h1 | h2
        · rw [Sym2.eq_swap (a := a) (b := v), Sym2.eq_iff] at h1
          rcases h1 with ⟨_, rfl⟩ | ⟨hvw, _⟩
          · exact hnd_a (List.mem_cons_of_mem b hw)
          · exact hva.ne hvw
        · rw [Sym2.eq_iff] at h2
          rcases h2 with ⟨_, rfl⟩ | ⟨hvw, _⟩
          · exact hnd_b hw
          · exact hvb.ne hvw
      refine ⟨Q :: L_t, ?_, ?_, ?_⟩
      · rw [PairwiseEdgeDisj, List.pairwise_cons]
        exact ⟨hdisj_Q, hpd_t⟩
      · ext e
        simp only [edgeUnion, Set.mem_iUnion, List.mem_cons, exists_prop]
        have heq_t : (∃ i ∈ L_t, e ∈ i.walk.toSubgraph.edgeSet) ↔ e ∈ edgeUnion L_t := by
          simp [edgeUnion]
        have : (∃ i, (i = Q ∨ i ∈ L_t) ∧ e ∈ i.walk.toSubgraph.edgeSet) ↔
            e ∈ Q.walk.toSubgraph.edgeSet ∨ e ∈ edgeUnion L_t := by
          rw [← heq_t]; constructor
          · rintro ⟨i, rfl | hi, he⟩; exact Or.inl he; exact Or.inr ⟨i, hi, he⟩
          · rintro (he | ⟨i, hi, he⟩); exact ⟨Q, Or.inl rfl, he⟩; exact ⟨i, Or.inr hi, he⟩
        rw [this, hu_t, mkTwoEdge_edgeSet]
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_ofPred_eq]
        rw [Sym2.eq_swap (a := a) (b := v)]
        constructor
        · rintro ((rfl | rfl) | ⟨w, hw, rfl⟩)
          · exact ⟨a, Or.inl rfl, rfl⟩
          · exact ⟨b, Or.inr (Or.inl rfl), rfl⟩
          · exact ⟨w, Or.inr (Or.inr hw), rfl⟩
        · rintro ⟨w, (rfl | rfl | hw), rfl⟩
          · exact Or.inl (Or.inl rfl)
          · exact Or.inl (Or.inr rfl)
          · exact Or.inr ⟨w, hw, rfl⟩
      · intro z
        rw [endCount_cons_add, hec_t z]
        simp only [Q, mkTwoEdge, List.mem_cons]
        have hmod : (a :: b :: tail).length % 2 = tail.length % 2 := by simp; omega
        rw [hmod]
        have hne_a : z ≠ a → a ≠ z := Ne.symm
        have hne_b : z ≠ b → b ≠ z := Ne.symm
        by_cases hza : z = a
        · subst hza
          have hzt : z ∉ tail := fun h => hnd_a (List.mem_cons_of_mem b h)
          simp [hab, Ne.symm hab, hzt]
          omega
        · by_cases hzb : z = b
          · subst hzb
            simp [hab, Ne.symm hab, hnd_b]
            omega
          · by_cases hzt : z ∈ tail
            · simp [hza, hzb, hne_a hza, hne_b hzb, hzt]
            · simp [hza, hzb, hne_a hza, hne_b hzb, hzt]

/-- Replace a list of pieces `L` by extending the pieces at indices `ext : List (V × Fin L.length)`
by incident edges `(w, v)` (0-continuation) — returning the modified list of pieces covering
`edgeUnion L ∪ {s(v, w) | (w, _) ∈ ext}` with exact `endCount`! -/
lemma extend_distinct_pieces_zero {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (v : V) (L : List (PathPiece G))
    (hpd : PairwiseEdgeDisj L)
    (hv_not : ∀ P ∈ L, v ∉ P.walk.support)
    (ext : List (V × Fin L.length))
    (hnd_v : (ext.map Prod.fst).Nodup)
    (hnd_i : (ext.map Prod.snd).Nodup)
    (hadj : ∀ p ∈ ext, G.Adj v p.1)
    (hend : ∀ p ∈ ext, (L[p.2]).fst = p.1 ∨ (L[p.2]).snd = p.1) :
    ∃ L_ext : List (PathPiece G),
      PairwiseEdgeDisj L_ext ∧
      edgeUnion L_ext = edgeUnion L ∪ {e | ∃ w ∈ ext.map Prod.fst, e = s(v, w)} ∧
      (∀ z : V, endCount L_ext z + (if z ∈ ext.map Prod.fst then 1 else 0) =
        endCount L z + (if z = v then ext.length else 0)) := by
  classical
  -- Build `L_ext` by mapping each index `i : Fin L.length`!
  let L_idx : List (Fin L.length) := List.finRange L.length
  have hmem_idx : ∀ p ∈ ext, p.2 ∈ L_idx := fun p _ => List.mem_finRange p.2
  -- Define a function modifying piece at index `i`:
  let modPiece : Fin L.length → PathPiece G := fun i =>
    if h : ∃ p ∈ ext, p.2 = i then
      let p := Classical.choose h
      have hp : p ∈ ext ∧ p.2 = i := Classical.choose_spec h
      have hpi : L[p.2] = L[i] := congrArg (L[·]) hp.2
      extendPieceAt (L[i]) (hpi ▸ hend p hp.1)
        (hv_not (L[i]) (List.getElem_mem _))
        (hadj p hp.1).symm
    else
      L[i]
  have hmod_some : ∀ p ∈ ext,
      ∃ (hw : (L[p.2]).fst = p.1 ∨ (L[p.2]).snd = p.1)
        (hv' : v ∉ (L[p.2]).walk.support)
        (hwv : G.Adj p.1 v),
      modPiece p.2 = extendPieceAt (L[p.2]) hw hv' hwv := by
    intro p hp
    have hex : ∃ q ∈ ext, q.2 = p.2 := ⟨p, hp, rfl⟩
    have hspec := Classical.choose_spec hex
    have hq_eq : Classical.choose hex = p := by
      rw [List.nodup_iff_injective_getElem] at hnd_i
      obtain ⟨ia, hia, hget_a⟩ := List.getElem_of_mem hspec.1
      obtain ⟨ib, hib, hget_b⟩ := List.getElem_of_mem hp
      have heq : ia = ib := Fin.mk.inj (@hnd_i ⟨ia, by simpa using hia⟩ ⟨ib, by simpa using hib⟩
        (by simpa [hget_a, hget_b] using hspec.2))
      rw [← hget_a, ← hget_b]
      congr 1
    refine ⟨hend p hp, hv_not _ (List.getElem_mem _), (hadj p hp).symm, ?_⟩
    simp only [modPiece, dif_pos hex]
    exact extendPieceAt_congr (congrArg Prod.fst hq_eq) _ _ _ _ _
  have hmod_none : ∀ i : Fin L.length, (∀ p ∈ ext, p.2 ≠ i) → modPiece i = L[i] := by
    intro i hi
    have hnot : ¬ ∃ p ∈ ext, p.2 = i := fun ⟨p, hp, heq⟩ => hi p hp heq
    dsimp only [modPiece]
    exact dif_neg hnot
  have hmod_edge : ∀ i : Fin L.length,
      (modPiece i).walk.toSubgraph.edgeSet =
        (L[i]).walk.toSubgraph.edgeSet ∪
          {e | ∃ p ∈ ext, p.2 = i ∧ e = s(v, p.1)} := by
    intro i
    by_cases hex : ∃ p ∈ ext, p.2 = i
    · rcases hex with ⟨p, hp, rfl⟩
      obtain ⟨hw, hv', hwv, hmeq⟩ := hmod_some p hp
      rw [hmeq, extendPieceAt_edgeSet]
      ext e
      simp only [Set.mem_insert_iff, Set.mem_union, Set.mem_ofPred_eq]
      rw [Sym2.eq_swap (a := p.1) (b := v)]
      constructor
      · rintro (rfl | heL)
        · exact Or.inr ⟨p, hp, rfl, rfl⟩
        · exact Or.inl heL
      · rintro (heL | ⟨q, hq, hqi, rfl⟩)
        · exact Or.inr heL
        · have hqp : q.1 = p.1 := by
            rw [List.nodup_iff_injective_getElem] at hnd_i
            obtain ⟨ia, hia, rfl⟩ := List.getElem_of_mem hq
            obtain ⟨ib, hib, rfl⟩ := List.getElem_of_mem hp
            have heq : ia = ib := Fin.mk.inj (@hnd_i ⟨ia, by simpa using hia⟩
              ⟨ib, by simpa using hib⟩ (by simpa using hqi))
            subst heq; rfl
          rw [hqp]; exact Or.inl rfl
    · push Not at hex
      rw [hmod_none i hex]
      ext e
      simp only [Set.mem_union, Set.mem_ofPred_eq]
      exact ⟨Or.inl, fun h => h.elim id (fun ⟨p, hp, hpi, _⟩ => absurd hpi (hex p hp))⟩
  let L_ext : List (PathPiece G) := L_idx.map modPiece
  -- 1. PairwiseEdgeDisj L_ext
  have hpd_ext : PairwiseEdgeDisj L_ext := by
    rw [PairwiseEdgeDisj, List.pairwise_iff_getElem]
    intro a b ha hb hab
    have ha' : a < L.length := by simpa [L_ext, L_idx] using ha
    have hb' : b < L.length := by simpa [L_ext, L_idx] using hb
    have hget : ∀ (k : ℕ) (hk : k < L_ext.length) (hk' : k < L.length),
        L_ext[k] = modPiece ⟨k, hk'⟩ := fun k hk hk' => by
      dsimp only [L_ext, L_idx]
      rw [List.getElem_map, List.getElem_finRange]
      rfl
    rw [hget a ha ha', hget b hb hb', hmod_edge ⟨a, ha'⟩, hmod_edge ⟨b, hb'⟩]
    rw [Set.disjoint_left]
    intro e hea heb
    rcases hea with heaL | ⟨pa, hpa, hpa_i, rfl⟩
    · rcases heb with hebL | ⟨pb, hpb, hpb_i, rfl⟩
      · rw [PairwiseEdgeDisj, List.pairwise_iff_getElem] at hpd
        exact Set.disjoint_left.mp (hpd a b ha' hb' hab) heaL hebL
      · exact incident_edge_not_mem_piece (hv_not (L[a]) (List.getElem_mem _))
          (by simpa [Sym2.eq_swap] using heaL)
    · rcases heb with hebL | ⟨pb, hpb, hpb_i, hsym⟩
      · exact incident_edge_not_mem_piece (hv_not (L[b]) (List.getElem_mem _))
          (by simpa [Sym2.eq_swap] using hebL)
      · have hw_eq : pa.1 = pb.1 := by
          rw [Sym2.eq_iff] at hsym
          rcases hsym with ⟨_, h1⟩ | ⟨h1, _⟩
          · exact h1
          · exact absurd h1 (hadj pb hpb).ne
        rw [List.nodup_iff_injective_getElem] at hnd_v
        obtain ⟨ia, hia, rfl⟩ := List.getElem_of_mem hpa
        obtain ⟨ib, hib, rfl⟩ := List.getElem_of_mem hpb
        have heq_idx : ia = ib := Fin.mk.inj (@hnd_v ⟨ia, by simpa using hia⟩
          ⟨ib, by simpa using hib⟩ (by simpa using hw_eq))
        subst heq_idx
        have hfin : (⟨a, ha'⟩ : Fin L.length) = ⟨b, hb'⟩ := hpa_i.symm.trans hpb_i
        have hval : a = b := congrArg Fin.val hfin
        omega
  -- 2. edgeUnion L_ext
  have hu_ext : edgeUnion L_ext = edgeUnion L ∪ {e | ∃ w ∈ ext.map Prod.fst, e = s(v, w)} := by
    ext e
    constructor
    · intro he
      obtain ⟨P, hP, heP⟩ := exists_mem_of_mem_edgeUnion he
      rcases List.mem_map.mp hP with ⟨i, _, rfl⟩
      rw [hmod_edge i] at heP
      rcases heP with heL | ⟨p, hp, _, rfl⟩
      · exact Or.inl (mem_edgeUnion_of_mem (List.getElem_mem _) heL)
      · exact Or.inr ⟨p.1, List.mem_map.mpr ⟨p, hp, rfl⟩, rfl⟩
    · rintro (heL | ⟨w, hw, rfl⟩)
      · obtain ⟨P, hP, heP⟩ := exists_mem_of_mem_edgeUnion heL
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hP
        refine mem_edgeUnion_of_mem (List.mem_map.mpr ⟨⟨i, hi⟩, List.mem_finRange _, rfl⟩) ?_
        rw [hmod_edge ⟨i, hi⟩]; exact Or.inl heP
      · rcases List.mem_map.mp hw with ⟨p, hp, rfl⟩
        refine mem_edgeUnion_of_mem (List.mem_map.mpr ⟨p.2, List.mem_finRange _, rfl⟩) ?_
        rw [hmod_edge p.2]; exact Or.inr ⟨p, hp, rfl, rfl⟩
  -- 3. endCount L_ext
  have hec_ext : ∀ z : V, endCount L_ext z + (if z ∈ ext.map Prod.fst then 1 else 0) =
      endCount L z + (if z = v then ext.length else 0) := by
    intro z
    -- Express endCount as Finset sum over `Fin L.length`!
    have hsum_L : ∀ (f : Fin L.length → PathPiece G),
        endCount (L_idx.map f) z =
          ∑ i : Fin L.length, ((if (f i).fst = z then 1 else 0) + (if (f i).snd = z then 1 else 0)) := by
      intro f
      have hsub : ∀ (is : List (Fin L.length)),
          endCount (is.map f) z =
            (is.map (fun i => (if (f i).fst = z then 1 else 0) + (if (f i).snd = z then 1 else 0))).sum := by
        intro is
        induction is with
        | nil => simp [endCount]
        | cons i rest ih =>
          rw [List.map_cons, endCount_cons_add, ih, List.map_cons, List.sum_cons]
      rw [hsub L_idx]
      simp [L_idx, Fin.sum_univ_def]
    have hL_eq : L = L_idx.map (fun i : Fin L.length => L[i]) := by
      apply List.ext_getElem
      · simp [L_idx]
      · intro n h1 h2; simp [L_idx]
    have hL_ec : endCount L z =
        ∑ i : Fin L.length, ((if (L[i]).fst = z then 1 else 0) + (if (L[i]).snd = z then 1 else 0)) := by
      conv_lhs => rw [hL_eq]
      exact hsum_L (fun i : Fin L.length => L[i])
    rw [show L_ext = L_idx.map modPiece from rfl, hsum_L modPiece, hL_ec]
    -- For each `i : Fin L.length`, compare contribution of `modPiece i` vs `L[i]`!
    have hpt : ∀ i : Fin L.length,
        (if (modPiece i).fst = z then 1 else 0) + (if (modPiece i).snd = z then 1 else 0) +
          (if ∃ p ∈ ext, p.2 = i ∧ z = p.1 then 1 else 0) =
        (if (L[i]).fst = z then 1 else 0) + (if (L[i]).snd = z then 1 else 0) +
          (if ∃ p ∈ ext, p.2 = i ∧ z = v then 1 else 0) := by
      intro i
      by_cases hex : ∃ p ∈ ext, p.2 = i
      · rcases hex with ⟨p, hp, rfl⟩
        obtain ⟨hw, hv', hwv, hmeq⟩ := hmod_some p hp
        rw [hmeq]
        have hc := extendPieceAt_endContrib (L[p.2]) hw hv' hwv z
        have huniq : ∀ q ∈ ext, q.2 = p.2 → q = p := by
          intro q hq hqi
          rw [List.nodup_iff_injective_getElem] at hnd_i
          obtain ⟨ia, hia, rfl⟩ := List.getElem_of_mem hq
          obtain ⟨ib, hib, rfl⟩ := List.getElem_of_mem hp
          have heq : ia = ib := Fin.mk.inj (@hnd_i ⟨ia, by simpa using hia⟩
            ⟨ib, by simpa using hib⟩ (by simpa using hqi))
          subst heq; rfl
        have hiff1 : (∃ q ∈ ext, q.2 = p.2 ∧ z = q.1) ↔ z = p.1 :=
          ⟨fun ⟨q, hq, hqi, hzq⟩ => (huniq q hq hqi) ▸ hzq, fun h => ⟨p, hp, rfl, h⟩⟩
        have hiff2 : (∃ q ∈ ext, q.2 = p.2 ∧ z = v) ↔ z = v :=
          ⟨fun ⟨_, _, _, h⟩ => h, fun h => ⟨p, hp, rfl, h⟩⟩
        simp only [hiff1, hiff2]
        exact hc
      · push Not at hex
        rw [hmod_none i hex]
        have h1 : ¬ ∃ p ∈ ext, p.2 = i ∧ z = p.1 := fun ⟨p, hp, hi, _⟩ => hex p hp hi
        have h2 : ¬ ∃ p ∈ ext, p.2 = i ∧ z = v := fun ⟨p, hp, hi, _⟩ => hex p hp hi
        simp [h1, h2]
    have hsum_eq := Finset.sum_congr (s₁ := (Finset.univ : Finset (Fin L.length))) rfl
      (fun i _ => hpt i)
    simp only [Finset.sum_add_distrib] at hsum_eq
    -- Evaluate the two indicator sums!
    have hsum1 : ∑ i : Fin L.length, (if ∃ p ∈ ext, p.2 = i ∧ z = p.1 then 1 else 0) =
        if z ∈ ext.map Prod.fst then 1 else 0 := by
      by_cases hz : z ∈ ext.map Prod.fst
      · rw [if_pos hz]
        rcases List.mem_map.mp hz with ⟨p, hp, rfl⟩
        rw [Finset.sum_eq_single p.2]
        · exact if_pos ⟨p, hp, rfl, rfl⟩
        · intro i _ hip
          refine if_neg ?_
          rintro ⟨q, hq, rfl, hqp⟩
          rw [List.nodup_iff_injective_getElem] at hnd_v
          obtain ⟨ia, hia, rfl⟩ := List.getElem_of_mem hq
          obtain ⟨ib, hib, rfl⟩ := List.getElem_of_mem hp
          have heq : ia = ib := Fin.mk.inj (@hnd_v ⟨ia, by simpa using hia⟩
            ⟨ib, by simpa using hib⟩ (by simpa using hqp.symm))
          subst heq; exact hip rfl
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [if_neg hz]
        refine Finset.sum_eq_zero fun i _ => if_neg ?_
        rintro ⟨p, hp, _, rfl⟩
        exact hz (List.mem_map.mpr ⟨p, hp, rfl⟩)
    have hsum2 : ∑ i : Fin L.length, (if ∃ p ∈ ext, p.2 = i ∧ z = v then 1 else 0) =
        if z = v then ext.length else 0 := by
      by_cases hzv : z = v
      · rw [if_pos hzv]
        have hfilt : (Finset.univ.filter (fun i : Fin L.length => ∃ p ∈ ext, p.2 = i ∧ z = v)) =
            (ext.map Prod.snd).toFinset := by
          ext i
          simp [hzv]
        simp only [Finset.sum_boole, Nat.cast_id]
        rw [hfilt, List.toFinset_card_of_nodup hnd_i, List.length_map]
      · rw [if_neg hzv]
        refine Finset.sum_eq_zero fun i _ => if_neg ?_
        rintro ⟨_, _, _, h⟩; exact hzv h
    rw [hsum1, hsum2] at hsum_eq
    simp only [Finset.sum_add_distrib]
    exact hsum_eq
  exact ⟨L_ext, hpd_ext, hu_ext, hec_ext⟩

/-- **Universal Zero-Continuation Vertex Insertion (`insert_vertex_zero_cont` — ALL `Δ`):**
Given a path decomposition `L_H` of `deleteVertexEdges G v` and a nodup list of distinct
`(neighbor, piece-index)` pairs `ext` where each piece ends at its paired neighbor, extends
those `ext.length` pieces to `v` and pairs the remaining `G.degree v - ext.length` incident edges
into 2-edge pieces (plus 1 single edge if odd). -/
theorem insert_vertex_zero_cont {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (v : V) (L_H : List (PathPiece (deleteVertexEdges G v)))
    (hdec_H : IsPathListDecomp (deleteVertexEdges G v) L_H)
    (ext : List (V × Fin L_H.length))
    (hnd_v : (ext.map Prod.fst).Nodup)
    (hnd_i : (ext.map Prod.snd).Nodup)
    (hadj : ∀ p ∈ ext, G.Adj v p.1)
    (hend : ∀ p ∈ ext, (L_H[p.2]).fst = p.1 ∨ (L_H[p.2]).snd = p.1) :
    ∃ L : List (PathPiece G),
      IsPathListDecomp G L ∧
      endCount L v = ext.length + (G.degree v - ext.length) % 2 ∧
      (∀ w ∈ G.neighborFinset v,
        endCount L w = if w ∈ ext.map Prod.fst then endCount L_H w - 1 else endCount L_H w + 1) ∧
      (∀ w : V, w ≠ v → w ∉ G.neighborFinset v → endCount L w = endCount L_H w) := by
  classical
  let LG : List (PathPiece G) := L_H.map liftPieceToG
  have hlen_G : LG.length = L_H.length := List.length_map _
  let extG : List (V × Fin LG.length) := ext.map (fun p => (p.1, p.2.cast hlen_G.symm))
  have hfst_eq : extG.map Prod.fst = ext.map Prod.fst := by
    simp [extG, Function.comp_def]
  have hsnd_nd : (extG.map Prod.snd).Nodup := by
    have hmap : extG.map Prod.snd = (ext.map Prod.snd).map (Fin.cast hlen_G.symm) := by
      simp [extG, Function.comp_def]
    rw [hmap]
    exact hnd_i.map (fun a b h => Fin.ext (by simpa using congrArg Fin.val h))
  obtain ⟨L_ext, hpd_ext, hu_ext, hec_ext⟩ :=
    extend_distinct_pieces_zero v LG (liftPieceToG_pairwise hdec_H.1)
      (fun P hP => by
        rcases List.mem_map.mp hP with ⟨Q, _, rfl⟩
        exact liftPieceToG_v_not_mem Q)
      extG (hfst_eq ▸ hnd_v) hsnd_nd
      (fun p hp => by
        rcases List.mem_map.mp hp with ⟨q, hq, rfl⟩; exact hadj q hq)
      (fun p hp => by
        rcases List.mem_map.mp hp with ⟨q, hq, rfl⟩
        simpa [LG, liftPieceToG_fst, liftPieceToG_snd] using hend q hq)
  let extFinset : Finset V := (ext.map Prod.fst).toFinset
  have hext_sub : extFinset ⊆ G.neighborFinset v := by
    intro w hw
    rcases List.mem_map.mp (List.mem_toFinset.mp hw) with ⟨p, hp, rfl⟩
    exact (mem_neighborFinset G v p.1).mpr (hadj p hp)
  let restFinset : Finset V := G.neighborFinset v \ extFinset
  let rest : List V := restFinset.toList
  have hrest_nd : rest.Nodup := Finset.nodup_toList restFinset
  have hrest_adj : ∀ w ∈ rest, G.Adj v w := fun w hw =>
    (mem_neighborFinset G v w).mp (Finset.mem_sdiff.mp (Finset.mem_toList.mp hw)).1
  obtain ⟨L_rem, hpd_rem, hu_rem, hec_rem⟩ := pair_remaining_edges v rest hrest_nd hrest_adj
  have hlen_rest : rest.length = G.degree v - ext.length := by
    rw [Finset.length_toList, Finset.card_sdiff_of_subset hext_sub, G.card_neighborFinset_eq_degree,
      List.toFinset_card_of_nodup hnd_v, List.length_map]
  have hdisj_union : ∀ P ∈ L_ext, ∀ Q ∈ L_rem,
      Disjoint P.walk.toSubgraph.edgeSet Q.walk.toSubgraph.edgeSet := by
    intro P hP Q hQ
    rw [Set.disjoint_left]
    intro e heP heQ
    have he1 : e ∈ edgeUnion L_ext := mem_edgeUnion_of_mem hP heP
    have he2 : e ∈ edgeUnion L_rem := mem_edgeUnion_of_mem hQ heQ
    rw [hu_ext, liftPieceToG_edgeUnion, hdec_H.2, hfst_eq] at he1
    rw [hu_rem] at he2
    rcases he2 with ⟨w, hw, rfl⟩
    have hw_not_ext : w ∉ ext.map Prod.fst := by
      have := (Finset.mem_sdiff.mp (Finset.mem_toList.mp hw)).2
      simpa [extFinset] using this
    rcases he1 with heH | ⟨w', hw', hsym⟩
    · have := deleteVertexEdges_adj.mp heH
      exact this.2.1 rfl
    · rw [Sym2.eq_iff] at hsym
      rcases hsym with ⟨_, rfl⟩ | ⟨hvw, hvw'⟩
      · exact hw_not_ext hw'
      · exact (hrest_adj w hw).ne hvw'.symm
  have hpd_full : PairwiseEdgeDisj (L_ext ++ L_rem) := by
    rw [PairwiseEdgeDisj, List.pairwise_append]
    exact ⟨hpd_ext, hpd_rem, hdisj_union⟩
  have hu_full : edgeUnion (L_ext ++ L_rem) = G.edgeSet := by
    rw [edgeUnion_append, hu_ext, hu_rem, liftPieceToG_edgeUnion, hdec_H.2, hfst_eq]
    ext e
    induction e using Sym2.ind with
    | _ a b =>
      simp only [Set.mem_union, Set.mem_ofPred_eq, SimpleGraph.mem_edgeSet]
      constructor
      · rintro ((hab | ⟨w, hw, hsym⟩) | ⟨w, hw, hsym⟩)
        · exact (deleteVertexEdges_adj.mp hab).1
        · rcases List.mem_map.mp hw with ⟨p, hp, rfl⟩
          have : s(a, b) = s(v, p.1) := hsym
          rw [Sym2.eq_iff] at this
          rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hadj p hp
          · exact (hadj p hp).symm
        · have : s(a, b) = s(v, w) := hsym
          rw [Sym2.eq_iff] at this
          rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hrest_adj _ hw
          · exact (hrest_adj _ hw).symm
      · intro hab
        by_cases hav : a = v
        · subst hav
          by_cases hb : b ∈ ext.map Prod.fst
          · exact Or.inl (Or.inr ⟨b, hb, rfl⟩)
          · refine Or.inr ⟨b, Finset.mem_toList.mpr (Finset.mem_sdiff.mpr
              ⟨(mem_neighborFinset G a b).mpr hab, ?_⟩), rfl⟩
            simpa [extFinset] using hb
        · by_cases hbv : b = v
          · subst hbv
            by_cases ha : a ∈ ext.map Prod.fst
            · exact Or.inl (Or.inr ⟨a, ha, Sym2.eq_swap⟩)
            · refine Or.inr ⟨a, Finset.mem_toList.mpr (Finset.mem_sdiff.mpr
                ⟨(mem_neighborFinset G b a).mpr hab.symm, ?_⟩), Sym2.eq_swap⟩
              simpa [extFinset] using ha
          · exact Or.inl (Or.inl (deleteVertexEdges_adj.mpr ⟨hab, hav, hbv⟩))
  have hv_not_ext : v ∉ ext.map Prod.fst := by
    intro hv
    rcases List.mem_map.mp hv with ⟨p, hp, hvp⟩
    exact (hadj p hp).ne hvp.symm
  have hv_not_rest : v ∉ rest := fun hv => (hrest_adj v hv).ne rfl
  have hec_LH_v : endCount L_H v = 0 := by
    rw [endCount, List.countP_eq_zero]
    intro P _
    have hnot := not_mem_support_of_deleteVertexEdges P
    have h1 : v ≠ P.fst := fun h => hnot (mem_support_of_eq h P.walk.start_mem_support)
    have h2 : v ≠ P.snd := fun h => hnot (mem_support_of_eq h P.walk.end_mem_support)
    simp [h1, h2]
  refine ⟨L_ext ++ L_rem, ⟨hpd_full, hu_full⟩, ?_, ?_, ?_⟩
  · rw [endCount_append, hec_rem v, if_pos rfl, if_neg hv_not_rest, hlen_rest]
    have h1 := hec_ext v
    rw [hfst_eq, if_neg hv_not_ext, if_pos rfl, liftPieceToG_endCount, hec_LH_v] at h1
    have hlen_extG : extG.length = ext.length := List.length_map _
    omega
  · intro w hw
    have hwv : w ≠ v := ((mem_neighborFinset G v w).mp hw).ne.symm
    rw [endCount_append, hec_rem w, if_neg hwv]
    have h1 := hec_ext w
    rw [hfst_eq, if_neg hwv, liftPieceToG_endCount] at h1
    by_cases hwe : w ∈ ext.map Prod.fst
    · have hw_not_r : w ∉ rest := by
        intro hr
        have := (Finset.mem_sdiff.mp (Finset.mem_toList.mp hr)).2
        exact this (List.mem_toFinset.mpr hwe)
      rw [if_pos hwe] at h1 ⊢
      rw [if_neg hw_not_r]
      omega
    · have hw_r : w ∈ rest :=
        Finset.mem_toList.mpr (Finset.mem_sdiff.mpr ⟨hw, by simpa [extFinset] using hwe⟩)
      rw [if_neg hwe] at h1 ⊢
      rw [if_pos hw_r]
      omega
  · intro w hwv hwn
    have hwe : w ∉ ext.map Prod.fst := fun h =>
      hwn (hext_sub (List.mem_toFinset.mpr h))
    have hwr : w ∉ rest := fun h => hwn (Finset.mem_sdiff.mp (Finset.mem_toList.mp h)).1
    rw [endCount_append, hec_rem w, if_neg hwv, if_neg hwr]
    have h1 := hec_ext w
    rw [hfst_eq, if_neg hwe, if_neg hwv, liftPieceToG_endCount] at h1
    omega

/-- Helper for `insert_vertex_one_cont`: extends `L_H[i₀]` through `v` to `x` and each
`(w, i) ∈ ext_rest` to `v`. Factored out so `L_ext` is opaque in `insert_vertex_one_cont`. -/
private lemma extend_distinct_pieces_one {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (v : V) (L_H : List (PathPiece (deleteVertexEdges G v)))
    (hdec_H : IsPathListDecomp (deleteVertexEdges G v) L_H)
    (w₀ : V) (i₀ : Fin L_H.length)
    (ext_rest : List (V × Fin L_H.length))
    (x : V)
    (hnd_v : (w₀ :: ext_rest.map Prod.fst).Nodup)
    (hnd_i : (i₀ :: ext_rest.map Prod.snd).Nodup)
    (hadj_w0 : G.Adj v w₀) (hadj_x : G.Adj v x)
    (hadj_rest : ∀ p ∈ ext_rest, G.Adj v p.1)
    (hend_w0 : (L_H[i₀]).fst = w₀ ∨ (L_H[i₀]).snd = w₀)
    (hend_rest : ∀ p ∈ ext_rest, (L_H[p.2]).fst = p.1 ∨ (L_H[p.2]).snd = p.1)
    (hx_not_ext : x ∉ w₀ :: ext_rest.map Prod.fst)
    (hx_not_supp : x ∉ (L_H[i₀]).walk.support) :
    ∃ L_ext : List (PathPiece G),
      PairwiseEdgeDisj L_ext ∧
      edgeUnion L_ext = (deleteVertexEdges G v).edgeSet ∪
        {e | ∃ w ∈ x :: w₀ :: ext_rest.map Prod.fst, e = s(v, w)} ∧
      (∀ z : V, endCount L_ext z + (if z ∈ w₀ :: ext_rest.map Prod.fst then 1 else 0) =
        endCount L_H z + (if z = x then 1 else 0) + (if z = v then ext_rest.length else 0)) := by
  classical
  let LG : List (PathPiece G) := L_H.map liftPieceToG
  have hpd_G : PairwiseEdgeDisj LG := liftPieceToG_pairwise hdec_H.1
  have hv_not_G : ∀ P ∈ LG, v ∉ P.walk.support := by
    intro P hP; rcases List.mem_map.mp hP with ⟨Q, _, rfl⟩; exact liftPieceToG_v_not_mem Q
  let P₀ : PathPiece G := liftPieceToG (L_H[i₀])
  let P₀_ext : PathPiece G :=
    extendPieceTwo P₀ (by simpa [P₀, liftPieceToG_fst, liftPieceToG_snd] using hend_w0)
      (liftPieceToG_v_not_mem (L_H[i₀]))
      (by rwa [liftPieceToG_mem_support])
      hadj_w0.symm hadj_x
  -- Build modified list over ALL indices `Fin L_H.length` directly!
  let modPiece : Fin L_H.length → PathPiece G := fun i =>
    if hi : i = i₀ then P₀_ext
    else if h : ∃ p ∈ ext_rest, p.2 = i then
      let p := Classical.choose h
      have hp : p ∈ ext_rest ∧ p.2 = i := Classical.choose_spec h
      have hpi : L_H[p.2] = L_H[i] := congrArg (L_H[·]) hp.2
      extendPieceAt (liftPieceToG (L_H[i]))
        (by
          have h1 : (L_H[i]).fst = p.1 ∨ (L_H[i]).snd = p.1 := hpi ▸ hend_rest p hp.1
          simpa [liftPieceToG_fst, liftPieceToG_snd] using h1)
        (liftPieceToG_v_not_mem (L_H[i]))
        (hadj_rest p hp.1).symm
    else
      liftPieceToG (L_H[i])
  have hnd_i_rest : (ext_rest.map Prod.snd).Nodup := (List.nodup_cons.mp hnd_i).2
  have hi0_not_rest : i₀ ∉ ext_rest.map Prod.snd := (List.nodup_cons.mp hnd_i).1
  have hnd_v_rest : (ext_rest.map Prod.fst).Nodup := (List.nodup_cons.mp hnd_v).2
  have hw0_not_rest : w₀ ∉ ext_rest.map Prod.fst := (List.nodup_cons.mp hnd_v).1
  have huniq_i : ∀ a ∈ ext_rest, ∀ b ∈ ext_rest, a.2 = b.2 → a = b := by
    intro a ha b hb hab
    rw [List.nodup_iff_injective_getElem] at hnd_i_rest
    obtain ⟨ia, hia, rfl⟩ := List.getElem_of_mem ha
    obtain ⟨ib, hib, rfl⟩ := List.getElem_of_mem hb
    have heq : ia = ib := Fin.mk.inj (@hnd_i_rest ⟨ia, by simpa using hia⟩
      ⟨ib, by simpa using hib⟩ (by simpa using hab))
    subst heq; rfl
  have hmod_i0 : modPiece i₀ = P₀_ext := by simp [modPiece]
  have hmod_some : ∀ p ∈ ext_rest,
      ∃ (hw : (liftPieceToG (L_H[p.2])).fst = p.1 ∨ (liftPieceToG (L_H[p.2])).snd = p.1)
        (hv' : v ∉ (liftPieceToG (L_H[p.2])).walk.support)
        (hwv : G.Adj p.1 v),
      modPiece p.2 = extendPieceAt (liftPieceToG (L_H[p.2])) hw hv' hwv := by
    intro p hp
    have hne : p.2 ≠ i₀ := fun h => hi0_not_rest (List.mem_map.mpr ⟨p, hp, h⟩)
    have hex : ∃ q ∈ ext_rest, q.2 = p.2 := ⟨p, hp, rfl⟩
    have hspec := Classical.choose_spec hex
    have hq_eq : Classical.choose hex = p := huniq_i _ hspec.1 p hp hspec.2
    refine ⟨by simpa [liftPieceToG_fst, liftPieceToG_snd] using hend_rest p hp,
      liftPieceToG_v_not_mem (L_H[p.2]), (hadj_rest p hp).symm, ?_⟩
    simp only [modPiece, dif_neg hne, dif_pos hex]
    exact extendPieceAt_congr (congrArg Prod.fst hq_eq) _ _ _ _ _
  have hmod_none : ∀ i : Fin L_H.length, i ≠ i₀ → (∀ p ∈ ext_rest, p.2 ≠ i) →
      modPiece i = liftPieceToG (L_H[i]) := by
    intro i hne hnot
    have hex : ¬ ∃ p ∈ ext_rest, p.2 = i := fun ⟨p, hp, heq⟩ => hnot p hp heq
    dsimp only [modPiece]
    rw [dif_neg hne, dif_neg hex]
  have hmod_edge : ∀ i : Fin L_H.length,
      (modPiece i).walk.toSubgraph.edgeSet =
        (L_H[i]).walk.toSubgraph.edgeSet ∪
          (if i = i₀ then {s(v, w₀), s(v, x)}
           else {e | ∃ p ∈ ext_rest, p.2 = i ∧ e = s(v, p.1)}) := by
    intro i
    by_cases hi : i = i₀
    · subst hi
      rw [hmod_i0, if_pos rfl]
      dsimp only [P₀_ext]
      rw [extendPieceTwo_edgeSet, liftPieceToG_edgeSet, Sym2.eq_swap (a := w₀) (b := v)]
      ext e; simp only [Set.mem_insert_iff, Set.mem_union, Set.mem_singleton_iff]; tauto
    · rw [if_neg hi]
      by_cases hex : ∃ p ∈ ext_rest, p.2 = i
      · rcases hex with ⟨p, hp, rfl⟩
        obtain ⟨hw, hv', hwv, hmeq⟩ := hmod_some p hp
        rw [hmeq, extendPieceAt_edgeSet, liftPieceToG_edgeSet, Sym2.eq_swap (a := p.1) (b := v)]
        ext e
        simp only [Set.mem_insert_iff, Set.mem_union, Set.mem_ofPred_eq]
        constructor
        · rintro (rfl | heL)
          · exact Or.inr ⟨p, hp, rfl, rfl⟩
          · exact Or.inl heL
        · rintro (heL | ⟨q, hq, hqi, rfl⟩)
          · exact Or.inr heL
          · rw [congrArg Prod.fst (huniq_i q hq p hp hqi)]; exact Or.inl rfl
      · push Not at hex
        rw [hmod_none i hi hex, liftPieceToG_edgeSet]
        ext e
        simp only [Set.mem_union, Set.mem_ofPred_eq]
        exact ⟨Or.inl, fun h => h.elim id (fun ⟨p, hp, hpi, _⟩ => absurd hpi (hex p hp))⟩
  let L_ext : List (PathPiece G) := (List.finRange L_H.length).map modPiece
  have hpd_ext : PairwiseEdgeDisj L_ext := by
    rw [PairwiseEdgeDisj, List.pairwise_iff_getElem]
    intro a b ha hb hab
    have ha' : a < L_H.length := by simpa [L_ext] using ha
    have hb' : b < L_H.length := by simpa [L_ext] using hb
    have hget : ∀ (k : ℕ) (hk : k < L_ext.length) (hk' : k < L_H.length),
        L_ext[k] = modPiece ⟨k, hk'⟩ := fun k hk hk' => by
      dsimp only [L_ext]
      rw [List.getElem_map, List.getElem_finRange]
      rfl
    rw [hget a ha ha', hget b hb hb', hmod_edge ⟨a, ha'⟩, hmod_edge ⟨b, hb'⟩, Set.disjoint_left]
    intro e hea heb
    have hnot_inc : ∀ (k : ℕ) (hk : k < L_H.length) (w : V),
        s(v, w) ∉ (L_H[k]).walk.toSubgraph.edgeSet := by
      intro k hk w hmem
      rw [← liftPieceToG_edgeSet] at hmem
      exact incident_edge_not_mem_piece (liftPieceToG_v_not_mem (L_H[k]))
        (by simpa [Sym2.eq_swap] using hmem)
    rcases hea with heaL | heaNew
    · rcases heb with hebL | hebNew
      · have hpd_H := hdec_H.1
        rw [PairwiseEdgeDisj, List.pairwise_iff_getElem] at hpd_H
        exact Set.disjoint_left.mp (hpd_H a b ha' hb' hab) heaL hebL
      · split_ifs at hebNew with hbi
        · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hebNew
          rcases hebNew with rfl | rfl
          · exact hnot_inc a ha' w₀ heaL
          · exact hnot_inc a ha' x heaL
        · rcases hebNew with ⟨pb, _, _, rfl⟩
          exact hnot_inc a ha' pb.1 heaL
    · rcases heb with hebL | hebNew
      · split_ifs at heaNew with hai
        · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at heaNew
          rcases heaNew with rfl | rfl
          · exact hnot_inc b hb' w₀ hebL
          · exact hnot_inc b hb' x hebL
        · rcases heaNew with ⟨pa, _, _, rfl⟩
          exact hnot_inc b hb' pa.1 hebL
      · have hsym_eq : ∀ w₁ w₂ : V, G.Adj v w₁ → G.Adj v w₂ → s(v, w₁) = s(v, w₂) → w₁ = w₂ := by
          intro w₁ w₂ h1 h2 hsym
          rw [Sym2.eq_iff] at hsym
          rcases hsym with ⟨_, h⟩ | ⟨h, _⟩
          · exact h
          · exact absurd h h2.ne
        split_ifs at heaNew hebNew with hai hbi hbi
        · have hfin : (⟨a, ha'⟩ : Fin L_H.length) = ⟨b, hb'⟩ := hai.trans hbi.symm
          have hval : a = b := congrArg Fin.val hfin
          omega
        · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at heaNew
          rcases hebNew with ⟨pb, hpb, _, rfl⟩
          rcases heaNew with h1 | h2
          · have := hsym_eq pb.1 w₀ (hadj_rest pb hpb) hadj_w0 h1
            exact hw0_not_rest (List.mem_map.mpr ⟨pb, hpb, this⟩)
          · have := hsym_eq pb.1 x (hadj_rest pb hpb) hadj_x h2
            exact hx_not_ext (List.mem_cons_of_mem w₀ (List.mem_map.mpr ⟨pb, hpb, this⟩))
        · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hebNew
          rcases heaNew with ⟨pa, hpa, _, rfl⟩
          rcases hebNew with h1 | h2
          · have := hsym_eq pa.1 w₀ (hadj_rest pa hpa) hadj_w0 h1
            exact hw0_not_rest (List.mem_map.mpr ⟨pa, hpa, this⟩)
          · have := hsym_eq pa.1 x (hadj_rest pa hpa) hadj_x h2
            exact hx_not_ext (List.mem_cons_of_mem w₀ (List.mem_map.mpr ⟨pa, hpa, this⟩))
        · rcases heaNew with ⟨pa, hpa, hpai, rfl⟩
          rcases hebNew with ⟨pb, hpb, hpbi, hsym⟩
          have hw_eq := hsym_eq pa.1 pb.1 (hadj_rest pa hpa) (hadj_rest pb hpb) hsym
          rw [List.nodup_iff_injective_getElem] at hnd_v_rest
          obtain ⟨ia, hia, rfl⟩ := List.getElem_of_mem hpa
          obtain ⟨ib, hib, rfl⟩ := List.getElem_of_mem hpb
          have heq : ia = ib := Fin.mk.inj (@hnd_v_rest ⟨ia, by simpa using hia⟩
            ⟨ib, by simpa using hib⟩ (by simpa using hw_eq))
          subst heq
          have hfin : (⟨a, ha'⟩ : Fin L_H.length) = ⟨b, hb'⟩ := hpai.symm.trans hpbi
          have hval : a = b := congrArg Fin.val hfin
          omega
  let usedVerts : List V := x :: w₀ :: ext_rest.map Prod.fst
  have hused_nd : usedVerts.Nodup := List.nodup_cons.mpr ⟨hx_not_ext, hnd_v⟩
  have hu_ext : edgeUnion L_ext = (deleteVertexEdges G v).edgeSet ∪
      {e | ∃ w ∈ usedVerts, e = s(v, w)} := by
    rw [← hdec_H.2]
    ext e
    constructor
    · intro he
      obtain ⟨P, hP, heP⟩ := exists_mem_of_mem_edgeUnion he
      rcases List.mem_map.mp hP with ⟨i, _, rfl⟩
      rw [hmod_edge i] at heP
      rcases heP with heL | heNew
      · exact Or.inl (mem_edgeUnion_of_mem (List.getElem_mem _) heL)
      · split_ifs at heNew with hi
        · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at heNew
          rcases heNew with rfl | rfl
          · exact Or.inr ⟨w₀, by simp [usedVerts], rfl⟩
          · exact Or.inr ⟨x, by simp [usedVerts], rfl⟩
        · rcases heNew with ⟨p, hp, _, rfl⟩
          exact Or.inr ⟨p.1, by simp [usedVerts, List.mem_map.mpr ⟨p, hp, rfl⟩], rfl⟩
    · rintro (heL | ⟨w, hw, rfl⟩)
      · obtain ⟨P, hP, heP⟩ := exists_mem_of_mem_edgeUnion heL
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hP
        refine mem_edgeUnion_of_mem (List.mem_map.mpr ⟨⟨i, hi⟩, List.mem_finRange _, rfl⟩) ?_
        rw [hmod_edge ⟨i, hi⟩]; exact Or.inl heP
      · simp only [usedVerts, List.mem_cons] at hw
        rcases hw with rfl | rfl | hw'
        · refine mem_edgeUnion_of_mem (List.mem_map.mpr ⟨i₀, List.mem_finRange _, rfl⟩) ?_
          rw [hmod_edge i₀, if_pos rfl]; exact Or.inr (Or.inr rfl)
        · refine mem_edgeUnion_of_mem (List.mem_map.mpr ⟨i₀, List.mem_finRange _, rfl⟩) ?_
          rw [hmod_edge i₀, if_pos rfl]; exact Or.inr (Or.inl rfl)
        · rcases List.mem_map.mp hw' with ⟨p, hp, rfl⟩
          have hne : p.2 ≠ i₀ := fun h => hi0_not_rest (List.mem_map.mpr ⟨p, hp, h⟩)
          refine mem_edgeUnion_of_mem (List.mem_map.mpr ⟨p.2, List.mem_finRange _, rfl⟩) ?_
          rw [hmod_edge p.2, if_neg hne]; exact Or.inr ⟨p, hp, rfl, rfl⟩
  -- Compute `endCount L_ext z`!
  have hec_ext : ∀ z : V, endCount L_ext z + (if z ∈ w₀ :: ext_rest.map Prod.fst then 1 else 0) =
      endCount L_H z + (if z = x then 1 else 0) + (if z = v then ext_rest.length else 0) := by
    intro z
    have hsum_map : ∀ (f : Fin L_H.length → PathPiece G),
        endCount ((List.finRange L_H.length).map f) z =
          ∑ i : Fin L_H.length, ((if (f i).fst = z then 1 else 0) + (if (f i).snd = z then 1 else 0)) := by
      intro f
      have hsub : ∀ (is : List (Fin L_H.length)),
          endCount (is.map f) z =
            (is.map (fun i => (if (f i).fst = z then 1 else 0) + (if (f i).snd = z then 1 else 0))).sum := by
        intro is
        induction is with
        | nil => simp [endCount]
        | cons i rest ih =>
          rw [List.map_cons, endCount_cons_add, ih, List.map_cons, List.sum_cons]
      rw [hsub, Fin.sum_univ_def]
    have hLH_eq : endCount L_H z =
        ∑ i : Fin L_H.length,
          ((if (liftPieceToG (L_H[i])).fst = z then 1 else 0) +
            (if (liftPieceToG (L_H[i])).snd = z then 1 else 0)) := by
      rw [← hsum_map (fun i => liftPieceToG (L_H[i]))]
      rw [← liftPieceToG_endCount]
      congr 1
      apply List.ext_getElem
      · simp
      · intro n h1 h2; simp
    rw [show L_ext = (List.finRange L_H.length).map modPiece from rfl, hsum_map modPiece, hLH_eq]
    have hpt : ∀ i : Fin L_H.length,
        (if (modPiece i).fst = z then 1 else 0) + (if (modPiece i).snd = z then 1 else 0) +
          (if i = i₀ ∧ z = w₀ then 1 else 0) +
          (if ∃ p ∈ ext_rest, p.2 = i ∧ z = p.1 then 1 else 0) =
        (if (liftPieceToG (L_H[i])).fst = z then 1 else 0) +
          (if (liftPieceToG (L_H[i])).snd = z then 1 else 0) +
          (if i = i₀ ∧ z = x then 1 else 0) +
          (if ∃ p ∈ ext_rest, p.2 = i ∧ z = v then 1 else 0) := by
      intro i
      by_cases hi : i = i₀
      · rw [hi, hmod_i0]
        have h1 : ¬ ∃ p ∈ ext_rest, p.2 = i₀ ∧ z = p.1 :=
          fun ⟨p, hp, hpi, _⟩ => hi0_not_rest (List.mem_map.mpr ⟨p, hp, hpi⟩)
        have h2 : ¬ ∃ p ∈ ext_rest, p.2 = i₀ ∧ z = v :=
          fun ⟨p, hp, hpi, _⟩ => hi0_not_rest (List.mem_map.mpr ⟨p, hp, hpi⟩)
        simp only [true_and, if_neg h1, if_neg h2, Nat.add_zero]
        exact extendPieceTwo_endContrib P₀ _ _ _ _ _ z
      · by_cases hex : ∃ p ∈ ext_rest, p.2 = i
        · rcases hex with ⟨p, hp, rfl⟩
          obtain ⟨hw, hv', hwv, hmeq⟩ := hmod_some p hp
          rw [hmeq]
          have hiff1 : (∃ q ∈ ext_rest, q.2 = p.2 ∧ z = q.1) ↔ z = p.1 :=
            ⟨fun ⟨q, hq, hqi, hzq⟩ => huniq_i q hq p hp hqi ▸ hzq, fun h => ⟨p, hp, rfl, h⟩⟩
          have hiff2 : (∃ q ∈ ext_rest, q.2 = p.2 ∧ z = v) ↔ z = v :=
            ⟨fun ⟨_, _, _, h⟩ => h, fun h => ⟨p, hp, rfl, h⟩⟩
          simp only [hi, false_and, ↓reduceIte, Nat.add_zero, hiff1, hiff2]
          exact extendPieceAt_endContrib (liftPieceToG (L_H[p.2])) hw hv' hwv z
        · push Not at hex
          rw [hmod_none i hi hex]
          have h1 : ¬ ∃ p ∈ ext_rest, p.2 = i ∧ z = p.1 := fun ⟨p, hp, hpi, _⟩ => hex p hp hpi
          have h2 : ¬ ∃ p ∈ ext_rest, p.2 = i ∧ z = v := fun ⟨p, hp, hpi, _⟩ => hex p hp hpi
          simp [hi, h1, h2]
    have hsum_eq := Finset.sum_congr (s₁ := (Finset.univ : Finset (Fin L_H.length))) rfl
      (fun i _ => hpt i)
    simp only [Finset.sum_add_distrib] at hsum_eq
    have hs1 : ∑ i : Fin L_H.length, (if i = i₀ ∧ z = w₀ then 1 else 0) = if z = w₀ then 1 else 0 := by
      rw [Finset.sum_eq_single i₀]
      · simp
      · intro i _ hne; simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hs2 : ∑ i : Fin L_H.length, (if i = i₀ ∧ z = x then 1 else 0) = if z = x then 1 else 0 := by
      rw [Finset.sum_eq_single i₀]
      · simp
      · intro i _ hne; simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hs3 : ∑ i : Fin L_H.length, (if ∃ p ∈ ext_rest, p.2 = i ∧ z = p.1 then 1 else 0) =
        if z ∈ ext_rest.map Prod.fst then 1 else 0 := by
      by_cases hz : z ∈ ext_rest.map Prod.fst
      · rw [if_pos hz]
        rcases List.mem_map.mp hz with ⟨p, hp, rfl⟩
        rw [Finset.sum_eq_single p.2]
        · exact if_pos ⟨p, hp, rfl, rfl⟩
        · intro i _ hip
          refine if_neg ?_
          rintro ⟨q, hq, rfl, hqp⟩
          rw [List.nodup_iff_injective_getElem] at hnd_v_rest
          obtain ⟨ia, hia, rfl⟩ := List.getElem_of_mem hq
          obtain ⟨ib, hib, rfl⟩ := List.getElem_of_mem hp
          have heq : ia = ib := Fin.mk.inj (@hnd_v_rest ⟨ia, by simpa using hia⟩
            ⟨ib, by simpa using hib⟩ (by simpa using hqp.symm))
          subst heq; exact hip rfl
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [if_neg hz]
        refine Finset.sum_eq_zero fun i _ => if_neg ?_
        rintro ⟨p, hp, _, rfl⟩; exact hz (List.mem_map.mpr ⟨p, hp, rfl⟩)
    have hs4 : ∑ i : Fin L_H.length, (if ∃ p ∈ ext_rest, p.2 = i ∧ z = v then 1 else 0) =
        if z = v then ext_rest.length else 0 := by
      by_cases hzv : z = v
      · rw [if_pos hzv]
        have hfilt : (Finset.univ.filter (fun i : Fin L_H.length => ∃ p ∈ ext_rest, p.2 = i ∧ z = v)) =
            (ext_rest.map Prod.snd).toFinset := by ext i; simp [hzv]
        simp only [Finset.sum_boole, Nat.cast_id]
        rw [hfilt, List.toFinset_card_of_nodup hnd_i_rest, List.length_map]
      · rw [if_neg hzv]
        refine Finset.sum_eq_zero fun i _ => if_neg ?_
        rintro ⟨_, _, _, h⟩; exact hzv h
    rw [hs1, hs2, hs3, hs4] at hsum_eq
    have hsplit_if : (if z = w₀ then 1 else 0) + (if z ∈ ext_rest.map Prod.fst then 1 else 0) =
        if z ∈ w₀ :: ext_rest.map Prod.fst then 1 else 0 := by
      by_cases hzw : z = w₀
      · subst hzw; simp [hw0_not_rest]
      · by_cases hzr : z ∈ ext_rest.map Prod.fst <;> simp [hzw, hzr]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← hsplit_if]
    omega
  exact ⟨L_ext, hpd_ext, hu_ext, hec_ext⟩

/-- **Universal One-Continuation Vertex Insertion (`insert_vertex_one_cont` — ALL `Δ`):**
Same as `insert_vertex_zero_cont`, except ONE designated entry `(w₀, idx₀)` of `ext` is
continued through `v` to a non-extended neighbor `x ∈ N_G(v) \ extVerts` that avoids
`(L_H[idx₀]).walk.support`. Drops `endCount L v` by `2` while keeping `endCount L w` IDENTICAL
at EVERY `w ≠ v`! -/
theorem insert_vertex_one_cont {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (v : V) (L_H : List (PathPiece (deleteVertexEdges G v)))
    (hdec_H : IsPathListDecomp (deleteVertexEdges G v) L_H)
    (w₀ : V) (i₀ : Fin L_H.length)
    (ext_rest : List (V × Fin L_H.length))
    (x : V)
    (hnd_v : (w₀ :: ext_rest.map Prod.fst).Nodup)
    (hnd_i : (i₀ :: ext_rest.map Prod.snd).Nodup)
    (hadj_w0 : G.Adj v w₀) (hadj_x : G.Adj v x)
    (hadj_rest : ∀ p ∈ ext_rest, G.Adj v p.1)
    (hend_w0 : (L_H[i₀]).fst = w₀ ∨ (L_H[i₀]).snd = w₀)
    (hend_rest : ∀ p ∈ ext_rest, (L_H[p.2]).fst = p.1 ∨ (L_H[p.2]).snd = p.1)
    (hx_not_ext : x ∉ w₀ :: ext_rest.map Prod.fst)
    (hx_not_supp : x ∉ (L_H[i₀]).walk.support) :
    ∃ L : List (PathPiece G),
      IsPathListDecomp G L ∧
      endCount L v = ext_rest.length + (G.degree v - (ext_rest.length + 2)) % 2 ∧
      (∀ w ∈ G.neighborFinset v,
        endCount L w =
          if w ∈ w₀ :: ext_rest.map Prod.fst then endCount L_H w - 1 else endCount L_H w + 1) ∧
      (∀ w : V, w ≠ v → w ∉ G.neighborFinset v → endCount L w = endCount L_H w) := by
  classical
  obtain ⟨L_ext, hpd_ext, hu_ext, hec_ext⟩ :=
    extend_distinct_pieces_one v L_H hdec_H w₀ i₀ ext_rest x
      hnd_v hnd_i hadj_w0 hadj_x hadj_rest hend_w0 hend_rest hx_not_ext hx_not_supp
  let usedVerts : List V := x :: w₀ :: ext_rest.map Prod.fst
  have hused_nd : usedVerts.Nodup := List.nodup_cons.mpr ⟨hx_not_ext, hnd_v⟩
  -- Now pair the remaining edges `G.neighborFinset v \ usedVerts.toFinset`!
  let usedFinset : Finset V := usedVerts.toFinset
  have hmem_used : ∀ w : V, w ∈ usedFinset ↔ w ∈ usedVerts := fun w => List.mem_toFinset
  have hused_sub : usedFinset ⊆ G.neighborFinset v := by
    intro w hw
    have hw' := (hmem_used w).mp hw
    simp only [usedVerts, List.mem_cons] at hw'
    rcases hw' with rfl | rfl | hr
    · exact (mem_neighborFinset G v w).mpr hadj_x
    · exact (mem_neighborFinset G v w).mpr hadj_w0
    · rcases List.mem_map.mp hr with ⟨p, hp, rfl⟩
      exact (mem_neighborFinset G v p.1).mpr (hadj_rest p hp)
  let restFinset : Finset V := G.neighborFinset v \ usedFinset
  let rest : List V := restFinset.toList
  have hrest_nd : rest.Nodup := Finset.nodup_toList restFinset
  have hrest_adj : ∀ w ∈ rest, G.Adj v w := fun w hw =>
    (mem_neighborFinset G v w).mp (Finset.mem_sdiff.mp (Finset.mem_toList.mp hw)).1
  obtain ⟨L_rem, hpd_rem, hu_rem, hec_rem⟩ := pair_remaining_edges v rest hrest_nd hrest_adj
  have hlen_rest : rest.length = G.degree v - (ext_rest.length + 2) := by
    rw [Finset.length_toList, Finset.card_sdiff_of_subset hused_sub, G.card_neighborFinset_eq_degree,
      List.toFinset_card_of_nodup hused_nd]
    simp [usedVerts]
  have hdisj_union : ∀ P ∈ L_ext, ∀ Q ∈ L_rem,
      Disjoint P.walk.toSubgraph.edgeSet Q.walk.toSubgraph.edgeSet := by
    intro P hP Q hQ
    rw [Set.disjoint_left]
    intro e heP heQ
    have he1 : e ∈ edgeUnion L_ext := mem_edgeUnion_of_mem hP heP
    have he2 : e ∈ edgeUnion L_rem := mem_edgeUnion_of_mem hQ heQ
    rw [hu_ext] at he1; rw [hu_rem] at he2
    rcases he2 with ⟨w, hw, rfl⟩
    have hw_not_used : w ∉ usedVerts := fun h =>
      (Finset.mem_sdiff.mp (Finset.mem_toList.mp hw)).2 ((hmem_used w).mpr h)
    rcases he1 with heH | ⟨w', hw', hsym⟩
    · exact (deleteVertexEdges_adj.mp heH).2.1 rfl
    · rw [Sym2.eq_iff] at hsym
      rcases hsym with ⟨_, rfl⟩ | ⟨hvw, hvw'⟩
      · exact hw_not_used hw'
      · exact (hrest_adj w hw).ne hvw'.symm
  have hpd_full : PairwiseEdgeDisj (L_ext ++ L_rem) := by
    rw [PairwiseEdgeDisj, List.pairwise_append]
    exact ⟨hpd_ext, hpd_rem, hdisj_union⟩
  have hu_full : edgeUnion (L_ext ++ L_rem) = G.edgeSet :=
    edgeUnion_eq_of_delete_union hu_ext hu_rem
      (fun w hw => (mem_neighborFinset G v w).mp (hused_sub ((hmem_used w).mpr hw)))
      hrest_adj
      (fun w hvw => by
        by_cases hw : w ∈ usedVerts
        · exact Or.inl hw
        · exact Or.inr (Finset.mem_toList.mpr (Finset.mem_sdiff.mpr
            ⟨(mem_neighborFinset G v w).mpr hvw, fun h => hw ((hmem_used w).mp h)⟩)))
  have hv_not_used : v ∉ usedVerts := fun hv =>
    ((mem_neighborFinset G v v).mp (hused_sub (List.mem_toFinset.mpr hv))).ne rfl
  have hv_not_rest : v ∉ rest := fun hv => (hrest_adj v hv).ne rfl
  have hec_LH_v : endCount L_H v = 0 := by
    rw [endCount, List.countP_eq_zero]
    intro P _
    have hnot := not_mem_support_of_deleteVertexEdges P
    have h1 : v ≠ P.fst := fun h => hnot (mem_support_of_eq h P.walk.start_mem_support)
    have h2 : v ≠ P.snd := fun h => hnot (mem_support_of_eq h P.walk.end_mem_support)
    simp [h1, h2]
  refine ⟨L_ext ++ L_rem, ⟨hpd_full, hu_full⟩, ?_, ?_, ?_⟩
  · rw [endCount_append, hec_rem v, if_pos rfl, if_neg hv_not_rest, hlen_rest]
    have h1 := hec_ext v
    have hv_not_w : v ∉ w₀ :: ext_rest.map Prod.fst := fun h => hv_not_used (List.mem_cons_of_mem x h)
    rw [if_neg hv_not_w, if_neg hadj_x.ne, if_pos rfl, hec_LH_v] at h1
    omega
  · intro w hw
    have hwv : w ≠ v := ((mem_neighborFinset G v w).mp hw).ne.symm
    rw [endCount_append, hec_rem w, if_neg hwv]
    have h1 := hec_ext w
    rw [if_neg hwv] at h1
    by_cases hwx : w = x
    · subst hwx
      have hwr : w ∉ rest := fun h =>
        (Finset.mem_sdiff.mp (Finset.mem_toList.mp h)).2 (List.mem_toFinset.mpr (by simp [usedVerts]))
      rw [if_neg hx_not_ext, if_pos rfl] at h1
      rw [if_neg hx_not_ext, if_neg hwr]
      omega
    · by_cases hwe : w ∈ w₀ :: ext_rest.map Prod.fst
      · have hwr : w ∉ rest := fun h =>
          (Finset.mem_sdiff.mp (Finset.mem_toList.mp h)).2
            (List.mem_toFinset.mpr (List.mem_cons_of_mem x hwe))
        rw [if_pos hwe, if_neg hwx] at h1
        rw [if_pos hwe, if_neg hwr]
        omega
      · have hwr : w ∈ rest :=
          Finset.mem_toList.mpr (Finset.mem_sdiff.mpr ⟨hw, by
            simp only [usedFinset, usedVerts, List.mem_toFinset, List.mem_cons, not_or]
            exact ⟨hwx, by simpa using hwe⟩⟩)
        rw [if_neg hwe, if_neg hwx] at h1
        rw [if_neg hwe, if_pos hwr]
        omega
  · intro w hwv hwn
    have hw_not_u : w ∉ usedVerts := fun h => hwn (hused_sub (List.mem_toFinset.mpr h))
    have hwx : w ≠ x := fun h => hw_not_u (h ▸ List.mem_cons_self)
    have hwe : w ∉ w₀ :: ext_rest.map Prod.fst := fun h => hw_not_u (List.mem_cons_of_mem x h)
    have hwr : w ∉ rest := fun h => hwn (Finset.mem_sdiff.mp (Finset.mem_toList.mp h)).1
    rw [endCount_append, hec_rem w, if_neg hwv, if_neg hwr]
    have h1 := hec_ext w
    rw [if_neg hwe, if_neg hwx, if_neg hwv] at h1
    omega

/- ## Section 2: Exact 2-State Bipartite Endpoint-Matching Lemma -/

private lemma endCount_eraseIdx {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (L : List (PathPiece G)) (i : Fin L.length) (z : V) :
    endCount (L.eraseIdx i) z +
      (if (L[i]).fst = z then 1 else 0) + (if (L[i]).snd = z then 1 else 0) =
    endCount L z := by
  induction L with
  | nil => exact Fin.elim0 i
  | cons P rest ih =>
    cases i using Fin.cases with
    | zero =>
      simp only [Fin.val_zero, Fin.getElem_fin, List.eraseIdx_zero, List.tail_cons, List.getElem_cons_zero]
      rw [endCount_cons_add]
      by_cases h1 : P.fst = z <;> by_cases h2 : P.snd = z <;> simp [h1, h2] <;> omega
    | succ j =>
      simp only [Fin.val_succ, Fin.getElem_fin, List.eraseIdx_cons_succ, List.getElem_cons_succ]
      rw [endCount_cons_add, endCount_cons_add]
      have h := ih j
      simp only [Fin.getElem_fin] at h
      omega

private lemma exists_idx_of_endCount_pos {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {L : List (PathPiece G)} {u : V} (hpos : 0 < endCount L u) :
    ∃ i : Fin L.length, (L[i]).fst = u ∨ (L[i]).snd = u := by
  have hne : endCount L u ≠ 0 := by omega
  rw [endCount] at hne
  have hex : ∃ P ∈ L, decide (u = P.fst ∨ u = P.snd) = true := by
    by_contra h
    push Not at h
    exact hne (List.countP_eq_zero.mpr (fun P hP => by
      have := h P hP; cases hdec : decide (u = P.fst ∨ u = P.snd) <;> simp_all))
  rcases hex with ⟨P, hP, hdec⟩
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hP
  rcases decide_eq_true_eq.mp hdec with h1 | h2
  · exact ⟨⟨i, hi⟩, Or.inl h1.symm⟩
  · exact ⟨⟨i, hi⟩, Or.inr h2.symm⟩

/-- Lift a matching list `ext'` in `L.eraseIdx i` into `L` with an extra matched pair `(w, i)`. -/
private lemma lift_matching_eraseIdx {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (L : List (PathPiece G)) (i : Fin L.length) (w : V)
    (hw : (L[i]).fst = w ∨ (L[i]).snd = w)
    (ext' : List (V × Fin (L.eraseIdx i).length))
    (hnd_v' : (ext'.map Prod.fst).Nodup)
    (hnd_i' : (ext'.map Prod.snd).Nodup)
    (hw_not : w ∉ ext'.map Prod.fst)
    (hend' : ∀ p ∈ ext', ((L.eraseIdx i)[p.2]).fst = p.1 ∨ ((L.eraseIdx i)[p.2]).snd = p.1) :
    ∃ ext : List (V × Fin L.length),
      ext.map Prod.fst = w :: ext'.map Prod.fst ∧
      (ext.map Prod.fst).Nodup ∧
      (ext.map Prod.snd).Nodup ∧
      (∀ p ∈ ext, (L[p.2]).fst = p.1 ∨ (L[p.2]).snd = p.1) := by
  have hlen : (L.eraseIdx i).length = L.length - 1 := List.length_eraseIdx_of_lt i.isLt
  have hj_lt : ∀ j : Fin (L.eraseIdx i).length, j.val < L.length - 1 := fun j => hlen ▸ j.isLt
  let liftIdx : Fin (L.eraseIdx i).length → Fin L.length := fun j =>
    if h : j.val < i.val then ⟨j.val, by have := hj_lt j; omega⟩
    else ⟨j.val + 1, by have := hj_lt j; omega⟩
  have hlift_ne : ∀ j, liftIdx j ≠ i := by
    intro j
    dsimp only [liftIdx]
    split_ifs with h <;> intro heq
    · have := congrArg Fin.val heq; simp only at this; omega
    · have := congrArg Fin.val heq; simp only at this; omega
  have hlift_inj : Function.Injective liftIdx := by
    intro a b hab
    dsimp only [liftIdx] at hab
    split_ifs at hab with h1 h2 h2
    · have := congrArg Fin.val hab; simp only at this; exact Fin.ext (by omega)
    · have := congrArg Fin.val hab; simp only at this; exact Fin.ext (by omega)
    · have := congrArg Fin.val hab; simp only at this; exact Fin.ext (by omega)
    · have := congrArg Fin.val hab; simp only at this; exact Fin.ext (by omega)
  have hlift_get : ∀ j, (L.eraseIdx i)[j] = L[liftIdx j] := by
    intro j
    dsimp only [liftIdx]
    split_ifs with h
    · simp only [Fin.getElem_fin]
      exact List.getElem_eraseIdx_of_lt j.isLt h
    · simp only [Fin.getElem_fin]
      exact List.getElem_eraseIdx_of_ge j.isLt (by omega)
  let ext : List (V × Fin L.length) := (w, i) :: ext'.map (fun p => (p.1, liftIdx p.2))
  have hfst : ext.map Prod.fst = w :: ext'.map Prod.fst := by
    simp [ext, Function.comp_def]
  have hsnd : ext.map Prod.snd = i :: (ext'.map Prod.snd).map liftIdx := by
    simp [ext, Function.comp_def]
  refine ⟨ext, hfst, ?_, ?_, ?_⟩
  · rw [hfst]; exact List.nodup_cons.mpr ⟨hw_not, hnd_v'⟩
  · rw [hsnd, List.nodup_cons]
    refine ⟨?_, hnd_i'.map hlift_inj⟩
    intro hi
    rcases List.mem_map.mp hi with ⟨j, _, hj⟩
    exact hlift_ne j hj
  · intro p hp
    simp only [ext, List.mem_cons, List.mem_map] at hp
    rcases hp with rfl | ⟨q, hq, rfl⟩
    · exact hw
    · rw [← hlift_get q.2]; exact hend' q hq

/-- **2-State Bipartite Endpoint-Matching Theorem:**
For any list `L` of path pieces and disjoint finsets `R, Q` with `endCount = 1` on `R` and
`endCount = 2` on `Q`:
1. **Unforced (`none`):** there is `R' ⊆ R` with `R.card ≤ 2 * R'.card` and a nodup matching
   covering `R' ∪ Q`.
2. **Forced (`some f₀`, `f₀ ∉ R ∪ Q`, `endCount L f₀ = 1`):** there is `R' ⊆ R` with
   `R.card ≤ 2 * R'.card + 1` and a nodup matching covering `insert f₀ (R' ∪ Q)`. -/
theorem exists_endpoint_matching_both {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (L : List (PathPiece G)) :
    (∀ (R Q : Finset V), Disjoint R Q →
      (∀ u ∈ R, endCount L u = 1) → (∀ o ∈ Q, endCount L o = 2) →
      ∃ (R' : Finset V) (ext : List (V × Fin L.length)),
        R' ⊆ R ∧ R.card ≤ 2 * R'.card ∧
        (ext.map Prod.fst).Nodup ∧ (ext.map Prod.snd).Nodup ∧
        (ext.map Prod.fst).toFinset = R' ∪ Q ∧
        (∀ p ∈ ext, (L[p.2]).fst = p.1 ∨ (L[p.2]).snd = p.1)) ∧
    (∀ (f₀ : V) (R Q : Finset V), f₀ ∉ R → f₀ ∉ Q → Disjoint R Q →
      endCount L f₀ = 1 →
      (∀ u ∈ R, endCount L u = 1) → (∀ o ∈ Q, endCount L o = 2) →
      ∃ (R' : Finset V) (ext : List (V × Fin L.length)),
        R' ⊆ R ∧ R.card ≤ 2 * R'.card + 1 ∧
        (ext.map Prod.fst).Nodup ∧ (ext.map Prod.snd).Nodup ∧
        (ext.map Prod.fst).toFinset = insert f₀ (R' ∪ Q) ∧
        (∀ p ∈ ext, (L[p.2]).fst = p.1 ∨ (L[p.2]).snd = p.1)) := by
  classical
  suffices hmain : ∀ (n : ℕ) (L : List (PathPiece G)), L.length = n →
      (∀ (R Q : Finset V), Disjoint R Q →
        (∀ u ∈ R, endCount L u = 1) → (∀ o ∈ Q, endCount L o = 2) →
        ∃ (R' : Finset V) (ext : List (V × Fin L.length)),
          R' ⊆ R ∧ R.card ≤ 2 * R'.card ∧
          (ext.map Prod.fst).Nodup ∧ (ext.map Prod.snd).Nodup ∧
          (ext.map Prod.fst).toFinset = R' ∪ Q ∧
          (∀ p ∈ ext, (L[p.2]).fst = p.1 ∨ (L[p.2]).snd = p.1)) ∧
      (∀ (f₀ : V) (R Q : Finset V), f₀ ∉ R → f₀ ∉ Q → Disjoint R Q →
        endCount L f₀ = 1 →
        (∀ u ∈ R, endCount L u = 1) → (∀ o ∈ Q, endCount L o = 2) →
        ∃ (R' : Finset V) (ext : List (V × Fin L.length)),
          R' ⊆ R ∧ R.card ≤ 2 * R'.card + 1 ∧
          (ext.map Prod.fst).Nodup ∧ (ext.map Prod.snd).Nodup ∧
          (ext.map Prod.fst).toFinset = insert f₀ (R' ∪ Q) ∧
          (∀ p ∈ ext, (L[p.2]).fst = p.1 ∨ (L[p.2]).snd = p.1)) from
    hmain L.length L rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro L hlen
    have hstep_drop : ∀ (i : Fin L.length) (a b : V),
        ((L[i]).fst = a ∧ (L[i]).snd = b) ∨ ((L[i]).fst = b ∧ (L[i]).snd = a) →
        a ≠ b →
        (∀ z : V, z ≠ a → z ≠ b → endCount (L.eraseIdx i) z = endCount L z) ∧
        endCount (L.eraseIdx i) b + 1 = endCount L b := by
      intro i a b hab hne
      constructor
      · intro z hza hzb
        have h := endCount_eraseIdx L i z
        rcases hab with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [h1, h2, if_neg hza.symm, if_neg hzb.symm] at h; omega
        · rw [h1, h2, if_neg hzb.symm, if_neg hza.symm] at h; omega
      · have h := endCount_eraseIdx L i b
        rcases hab with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [h1, h2, if_neg hne, if_pos rfl] at h; omega
        · rw [h1, h2, if_pos rfl, if_neg hne] at h; omega
    -- First prove State `some f₀`!
    have hforced : ∀ (f₀ : V) (R Q : Finset V), f₀ ∉ R → f₀ ∉ Q → Disjoint R Q →
        endCount L f₀ = 1 →
        (∀ u ∈ R, endCount L u = 1) → (∀ o ∈ Q, endCount L o = 2) →
        ∃ (R' : Finset V) (ext : List (V × Fin L.length)),
          R' ⊆ R ∧ R.card ≤ 2 * R'.card + 1 ∧
          (ext.map Prod.fst).Nodup ∧ (ext.map Prod.snd).Nodup ∧
          (ext.map Prod.fst).toFinset = insert f₀ (R' ∪ Q) ∧
          (∀ p ∈ ext, (L[p.2]).fst = p.1 ∨ (L[p.2]).snd = p.1) := by
      intro f₀ R Q hfR hfQ hdisj hf1 hR1 hQ2
      obtain ⟨i, hi⟩ := exists_idx_of_endCount_pos (L := L) (u := f₀) (by omega)
      let b : V := if (L[i]).fst = f₀ then (L[i]).snd else (L[i]).fst
      have hne_fb : f₀ ≠ b := by
        dsimp only [b]; split_ifs with h1
        · exact h1 ▸ (L[i]).ne_ends
        · exact fun h => (L[i]).ne_ends (by rcases hi with h' | h'; exact absurd h' h1; exact h.symm.trans h'.symm)
      have hab : ((L[i]).fst = f₀ ∧ (L[i]).snd = b) ∨ ((L[i]).fst = b ∧ (L[i]).snd = f₀) := by
        dsimp only [b]; rcases hi with h1 | h2
        · rw [if_pos h1]; exact Or.inl ⟨h1, rfl⟩
        · by_cases h1 : (L[i]).fst = f₀
          · exact absurd (h1.trans h2.symm) (L[i]).ne_ends
          · rw [if_neg h1]; exact Or.inr ⟨rfl, h2⟩
      have hdrop := hstep_drop i f₀ b hab hne_fb
      let L' := L.eraseIdx i
      have hlen' : L'.length < n := by
        have h1 : L'.length = L.length - 1 := List.length_eraseIdx_of_lt i.isLt
        have h2 : 0 < L.length := Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt
        omega
      have hih := ih L'.length hlen' L' rfl
      by_cases hbR : b ∈ R
      · have hbQ : b ∉ Q := Finset.disjoint_left.mp hdisj hbR
        obtain ⟨R', ext', hR'sub, hR'card, hnd_v', hnd_i', hset', hend'⟩ :=
          hih.1 (R.erase b) Q (Disjoint.mono_left (Finset.erase_subset b R) hdisj)
            (fun u hu => by
              have hu' := Finset.mem_erase.mp hu
              rw [hdrop.1 u (fun h => hfR (h ▸ hu'.2)) hu'.1]; exact hR1 u hu'.2)
            (fun o ho => by
              rw [hdrop.1 o (fun h => hfQ (h ▸ ho)) (fun h => hbQ (h ▸ ho))]; exact hQ2 o ho)
        have hf_not' : f₀ ∉ ext'.map Prod.fst := by
          intro h
          have hm : f₀ ∈ R' ∪ Q := hset' ▸ List.mem_toFinset.mpr h
          rcases Finset.mem_union.mp hm with h1 | h2
          · exact hfR (Finset.erase_subset b R (hR'sub h1))
          · exact hfQ h2
        obtain ⟨ext, hfst, hnd_v, hnd_i, hend⟩ :=
          lift_matching_eraseIdx L i f₀ hi ext' hnd_v' hnd_i' hf_not' hend'
        have hRcard_eq : (R.erase b).card + 1 = R.card := Finset.card_erase_add_one hbR
        refine ⟨R', ext, hR'sub.trans (Finset.erase_subset b R), by omega, hnd_v, hnd_i, ?_, hend⟩
        rw [hfst, List.toFinset_cons, hset']
      · by_cases hbQ : b ∈ Q
        · obtain ⟨R', ext', hR'sub, hR'card, hnd_v', hnd_i', hset', hend'⟩ :=
            hih.2 b R (Q.erase b) hbR (Finset.notMem_erase b Q)
              (Disjoint.mono_right (Finset.erase_subset b Q) hdisj)
              (by have := hQ2 b hbQ; have := hdrop.2; dsimp only [L']; omega)
              (fun u hu => by
                rw [hdrop.1 u (fun h => hfR (h ▸ hu)) (fun h => hbR (h ▸ hu))]; exact hR1 u hu)
              (fun o ho => by
                have ho' := Finset.mem_erase.mp ho
                rw [hdrop.1 o (fun h => hfQ (h ▸ ho'.2)) ho'.1]; exact hQ2 o ho'.2)
          have hf_not' : f₀ ∉ ext'.map Prod.fst := by
            intro h
            have hm : f₀ ∈ insert b (R' ∪ Q.erase b) := hset' ▸ List.mem_toFinset.mpr h
            rcases Finset.mem_insert.mp hm with h1 | h2
            · exact hne_fb h1
            · rcases Finset.mem_union.mp h2 with h3 | h4
              · exact hfR (hR'sub h3)
              · exact hfQ (Finset.erase_subset b Q h4)
          obtain ⟨ext, hfst, hnd_v, hnd_i, hend⟩ :=
            lift_matching_eraseIdx L i f₀ hi ext' hnd_v' hnd_i' hf_not' hend'
          refine ⟨R', ext, hR'sub, hR'card, hnd_v, hnd_i, ?_, hend⟩
          rw [hfst, List.toFinset_cons, hset']
          ext z; simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_erase]
          by_cases hzb : z = b <;> simp [hzb, hbQ]
        · obtain ⟨R', ext', hR'sub, hR'card, hnd_v', hnd_i', hset', hend'⟩ :=
            hih.1 R Q hdisj
              (fun u hu => by
                rw [hdrop.1 u (fun h => hfR (h ▸ hu)) (fun h => hbR (h ▸ hu))]; exact hR1 u hu)
              (fun o ho => by
                rw [hdrop.1 o (fun h => hfQ (h ▸ ho)) (fun h => hbQ (h ▸ ho))]; exact hQ2 o ho)
          have hf_not' : f₀ ∉ ext'.map Prod.fst := by
            intro h
            have hm : f₀ ∈ R' ∪ Q := hset' ▸ List.mem_toFinset.mpr h
            rcases Finset.mem_union.mp hm with h1 | h2
            · exact hfR (hR'sub h1)
            · exact hfQ h2
          obtain ⟨ext, hfst, hnd_v, hnd_i, hend⟩ :=
            lift_matching_eraseIdx L i f₀ hi ext' hnd_v' hnd_i' hf_not' hend'
          refine ⟨R', ext, hR'sub, by omega, hnd_v, hnd_i, ?_, hend⟩
          rw [hfst, List.toFinset_cons, hset']
    -- Now prove State `none`!
    have hunforced : ∀ (R Q : Finset V), Disjoint R Q →
        (∀ u ∈ R, endCount L u = 1) → (∀ o ∈ Q, endCount L o = 2) →
        ∃ (R' : Finset V) (ext : List (V × Fin L.length)),
          R' ⊆ R ∧ R.card ≤ 2 * R'.card ∧
          (ext.map Prod.fst).Nodup ∧ (ext.map Prod.snd).Nodup ∧
          (ext.map Prod.fst).toFinset = R' ∪ Q ∧
          (∀ p ∈ ext, (L[p.2]).fst = p.1 ∨ (L[p.2]).snd = p.1) := by
      intro R Q hdisj hR1 hQ2
      by_cases hRne : R.Nonempty
      · rcases hRne with ⟨u, huR⟩
        have huQ : u ∉ Q := Finset.disjoint_left.mp hdisj huR
        obtain ⟨R'', ext, hR''sub, hR''card, hnd_v, hnd_i, hset, hend⟩ :=
          hforced u (R.erase u) Q (Finset.notMem_erase u R) huQ
            (Disjoint.mono_left (Finset.erase_subset u R) hdisj) (hR1 u huR)
            (fun w hw => hR1 w (Finset.erase_subset u R hw)) hQ2
        have hu_not_R'' : u ∉ R'' := fun h => (Finset.notMem_erase u R) (hR''sub h)
        have hRcard : (R.erase u).card + 1 = R.card := Finset.card_erase_add_one huR
        refine ⟨insert u R'', ext, Finset.insert_subset huR (hR''sub.trans (Finset.erase_subset u R)),
          ?_, hnd_v, hnd_i, ?_, hend⟩
        · rw [Finset.card_insert_of_notMem hu_not_R'']; omega
        · rw [hset, Finset.insert_union]
      · rw [Finset.not_nonempty_iff_eq_empty] at hRne
        subst hRne
        by_cases hQne : Q.Nonempty
        · rcases hQne with ⟨o, hoQ⟩
          obtain ⟨i, hi⟩ := exists_idx_of_endCount_pos (L := L) (u := o) (by have := hQ2 o hoQ; omega)
          let b : V := if (L[i]).fst = o then (L[i]).snd else (L[i]).fst
          have hne_ob : o ≠ b := by
            dsimp only [b]; split_ifs with h1
            · exact h1 ▸ (L[i]).ne_ends
            · exact fun h => (L[i]).ne_ends (by rcases hi with h' | h'; exact absurd h' h1; exact h.symm.trans h'.symm)
          have hab : ((L[i]).fst = o ∧ (L[i]).snd = b) ∨ ((L[i]).fst = b ∧ (L[i]).snd = o) := by
            dsimp only [b]; rcases hi with h1 | h2
            · rw [if_pos h1]; exact Or.inl ⟨h1, rfl⟩
            · by_cases h1 : (L[i]).fst = o
              · exact absurd (h1.trans h2.symm) (L[i]).ne_ends
              · rw [if_neg h1]; exact Or.inr ⟨rfl, h2⟩
          have hdrop := hstep_drop i o b hab hne_ob
          let L' := L.eraseIdx i
          have hlen' : L'.length < n := by
            have h1 : L'.length = L.length - 1 := List.length_eraseIdx_of_lt i.isLt
            have h2 : 0 < L.length := Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt
            omega
          have hih := ih L'.length hlen' L' rfl
          by_cases hbQ : b ∈ Q
          · obtain ⟨R', ext', hR'sub, _, hnd_v', hnd_i', hset', hend'⟩ :=
              hih.2 b ∅ ((Q.erase o).erase b) (by simp) (Finset.notMem_erase b _)
                (Finset.disjoint_empty_left _)
                (by have := hQ2 b hbQ; have := hdrop.2; dsimp only [L']; omega)
                (by simp)
                (fun q hq => by
                  have hq1 := Finset.mem_erase.mp hq
                  have hq2 := Finset.mem_erase.mp hq1.2
                  rw [hdrop.1 q hq2.1 hq1.1]; exact hQ2 q hq2.2)
            have hR'e : R' = ∅ := Finset.subset_empty.mp hR'sub
            subst hR'e
            have ho_not' : o ∉ ext'.map Prod.fst := by
              intro h
              have hm : o ∈ insert b (∅ ∪ (Q.erase o).erase b) := hset' ▸ List.mem_toFinset.mpr h
              simp only [Finset.empty_union, Finset.mem_insert, Finset.mem_erase] at hm
              rcases hm with h1 | ⟨_, h2, _⟩
              · exact hne_ob h1
              · exact h2 rfl
            obtain ⟨ext, hfst, hnd_v, hnd_i, hend⟩ :=
              lift_matching_eraseIdx L i o hi ext' hnd_v' hnd_i' ho_not' hend'
            refine ⟨∅, ext, Finset.Subset.refl _, by simp, hnd_v, hnd_i, ?_, hend⟩
            rw [hfst, List.toFinset_cons, hset']
            ext z; simp only [Finset.empty_union, Finset.mem_insert, Finset.mem_erase]
            by_cases hzo : z = o
            · subst hzo; simp [hoQ]
            · by_cases hzb : z = b <;> simp [hzo, hzb, hbQ]
          · obtain ⟨R', ext', hR'sub, _, hnd_v', hnd_i', hset', hend'⟩ :=
              hih.1 ∅ (Q.erase o) (Finset.disjoint_empty_left _) (by simp)
                (fun q hq => by
                  have hq' := Finset.mem_erase.mp hq
                  rw [hdrop.1 q hq'.1 (fun h => hbQ (h ▸ hq'.2))]; exact hQ2 q hq'.2)
            have hR'e : R' = ∅ := Finset.subset_empty.mp hR'sub
            subst hR'e
            have ho_not' : o ∉ ext'.map Prod.fst := by
              intro h
              have hm : o ∈ ∅ ∪ Q.erase o := hset' ▸ List.mem_toFinset.mpr h
              simp at hm
            obtain ⟨ext, hfst, hnd_v, hnd_i, hend⟩ :=
              lift_matching_eraseIdx L i o hi ext' hnd_v' hnd_i' ho_not' hend'
            refine ⟨∅, ext, Finset.Subset.refl _, by simp, hnd_v, hnd_i, ?_, hend⟩
            rw [hfst, List.toFinset_cons, hset']
            ext z; simp only [Finset.empty_union, Finset.mem_insert, Finset.mem_erase]
            by_cases hzo : z = o <;> simp [hzo, hoQ]
        · rw [Finset.not_nonempty_iff_eq_empty] at hQne
          subst hQne
          exact ⟨∅, [], Finset.Subset.refl _, by simp, List.nodup_nil, List.nodup_nil,
            by simp, by simp⟩
    exact ⟨hunforced, hforced⟩

/-- Unforced endpoint matching: matches `R' ⊆ R` (`R.card ≤ 2 * R'.card`) + ALL of `Q`. -/
theorem exists_endpoint_matching {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (L : List (PathPiece G)) (R Q : Finset V) (hdisj : Disjoint R Q)
    (hR : ∀ u ∈ R, endCount L u = 1) (hQ : ∀ o ∈ Q, endCount L o = 2) :
    ∃ (R' : Finset V) (ext : List (V × Fin L.length)),
      R' ⊆ R ∧ R.card ≤ 2 * R'.card ∧
      (ext.map Prod.fst).Nodup ∧ (ext.map Prod.snd).Nodup ∧
      (ext.map Prod.fst).toFinset = R' ∪ Q ∧
      (∀ p ∈ ext, (L[p.2]).fst = p.1 ∨ (L[p.2]).snd = p.1) :=
  (exists_endpoint_matching_both L).1 R Q hdisj hR hQ

/-- Forced single-vertex endpoint matching: for ANY single `u₀` (`endCount = 1`) and ANY `Q`
(`endCount = 2`, `u₀ ∉ Q`), `{u₀} ∪ Q` ALWAYS admits a full distinct-piece matching! -/
theorem exists_endpoint_matching_singleton_forced {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (L : List (PathPiece G)) (u₀ : V) (Q : Finset V) (huQ : u₀ ∉ Q)
    (hu : endCount L u₀ = 1) (hQ : ∀ o ∈ Q, endCount L o = 2) :
    ∃ ext : List (V × Fin L.length),
      (ext.map Prod.fst).Nodup ∧ (ext.map Prod.snd).Nodup ∧
      (ext.map Prod.fst).toFinset = insert u₀ Q ∧
      (∀ p ∈ ext, (L[p.2]).fst = p.1 ∨ (L[p.2]).snd = p.1) := by
  obtain ⟨R', ext, hR'sub, _, hnd_v, hnd_i, hset, hend⟩ :=
    (exists_endpoint_matching_both L).2 u₀ ∅ Q (by simp) huQ (Finset.disjoint_empty_left _)
      hu (by simp) hQ
  have hR'e : R' = ∅ := Finset.subset_empty.mp hR'sub
  subst hR'e
  exact ⟨ext, hnd_v, hnd_i, by simpa using hset, hend⟩

/-- Trim a matching `ext` to ANY subset `S ⊆ (ext.map Prod.fst).toFinset` by filtering `ext`! -/
lemma filter_matching_subset {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {L : List (PathPiece G)} (ext : List (V × Fin L.length))
    (hnd_v : (ext.map Prod.fst).Nodup) (hnd_i : (ext.map Prod.snd).Nodup)
    (hend : ∀ p ∈ ext, (L[p.2]).fst = p.1 ∨ (L[p.2]).snd = p.1)
    (S : Finset V) (hS : S ⊆ (ext.map Prod.fst).toFinset) :
    ∃ ext' : List (V × Fin L.length),
      (ext'.map Prod.fst).Nodup ∧ (ext'.map Prod.snd).Nodup ∧
      (ext'.map Prod.fst).toFinset = S ∧
      (∀ p ∈ ext', (L[p.2]).fst = p.1 ∨ (L[p.2]).snd = p.1) := by
  let ext' := ext.filter (fun p => decide (p.1 ∈ S))
  have hsub : ext'.Sublist ext := List.filter_sublist
  refine ⟨ext', (hsub.map Prod.fst).nodup hnd_v, (hsub.map Prod.snd).nodup hnd_i, ?_,
    fun p hp => hend p (List.mem_of_mem_filter hp)⟩
  ext w
  simp only [ext', List.mem_toFinset, List.mem_map, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨p, ⟨_, hpS⟩, rfl⟩; exact hpS
  · intro hwS
    rcases List.mem_map.mp (List.mem_toFinset.mp (hS hwS)) with ⟨p, hp, rfl⟩
    exact ⟨p, ⟨hp, hwS⟩, rfl⟩

/- ## Section 3: Book Proof #15 (`halfCleanAt_deg4_zero_cont` — ALL `Δ`!) -/

/-- **Book Proof #15 (`halfCleanAt_deg4_zero_cont` — ALL `Δ`):**
For ANY finite simple graph `G` (NO maximum-degree bound!), ANY `u` with `G.degree u = 4`,
and ANY `B₀ ⊆ V_E(G)`, let `E_nbrs = {w ∈ N(u) : Even (deg w)}`, `R = B₀ ∩ N(u)`,
`B₀' = B₀ \ (insert u N(u))`. If `E_nbrs.card ∈ {3, 4}` AND any of the 4 zero-continuation
conditions holds:
  1. `u ∉ B₀`, OR
  2. `E_nbrs.card = 4 ∧ Odd B₀'.card`, OR
  3. `E_nbrs.card = 3 ∧ Even B₀'.card`, OR
  4. `E_nbrs.card = 4 ∧ Even B₀'.card ∧ Odd R.card`,
and `HalfClean (G.induce {z | z ≠ u})`, then `G` admits a clean path decomposition `L` with
`2 * (B₀ ∩ evenSupport G L).card ≤ B₀.card` (using ZERO continuations!). -/
theorem halfCleanAt_deg4_zero_cont {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {u : V} (hdu : G.degree u = 4)
    {B₀ : Finset V} (hB₀_ev : ∀ w ∈ B₀, Even (G.degree w))
    (hk : ((G.neighborFinset u).filter (fun w => Even (G.degree w))).card = 3 ∨
          ((G.neighborFinset u).filter (fun w => Even (G.degree w))).card = 4)
    (hcond :
      u ∉ B₀ ∨
      (((G.neighborFinset u).filter (fun w => Even (G.degree w))).card = 4 ∧
        Odd (B₀ \ insert u (G.neighborFinset u)).card) ∨
      (((G.neighborFinset u).filter (fun w => Even (G.degree w))).card = 3 ∧
        Even (B₀ \ insert u (G.neighborFinset u)).card ∧
        ((B₀ ∩ G.neighborFinset u).card = 0 ∨ Odd (B₀ ∩ G.neighborFinset u).card)) ∨
      (((G.neighborFinset u).filter (fun w => Even (G.degree w))).card = 4 ∧
        Even (B₀ \ insert u (G.neighborFinset u)).card ∧
        Odd (B₀ ∩ G.neighborFinset u).card))
    [DecidableRel (G.induce {z : V | z ≠ u}).Adj]
    (hH : HalfClean (G.induce {z : V | z ≠ u})) :
    ∃ L : List (PathPiece G),
      IsCleanDecomp G L ∧
      2 * (B₀ ∩ evenSupport G L).card ≤ B₀.card := by
  classical
  let H := deleteVertexEdges G u
  let E_nbrs := (G.neighborFinset u).filter (fun w => Even (G.degree w))
  let O_nbrs := (G.neighborFinset u).filter (fun w => Odd (G.degree w))
  let R := B₀ ∩ G.neighborFinset u
  let B₀' := B₀ \ insert u (G.neighborFinset u)
  have hk' : E_nbrs.card = 3 ∨ E_nbrs.card = 4 := hk
  have hEO_card : E_nbrs.card + O_nbrs.card = 4 := by
    have h1 := Finset.card_filter_add_card_filter_not (s := G.neighborFinset u)
      (p := fun w => Even (G.degree w))
    have h2 : (G.neighborFinset u).filter (fun w => ¬ Even (G.degree w)) = O_nbrs := by
      ext w; simp [O_nbrs, Nat.not_even_iff_odd]
    rw [h2, G.card_neighborFinset_eq_degree, hdu] at h1
    exact h1
  have hR_sub_E : R ⊆ E_nbrs := by
    intro w hw
    rcases Finset.mem_inter.mp hw with ⟨hwB, hwN⟩
    exact Finset.mem_filter.mpr ⟨hwN, hB₀_ev w hwB⟩
  have hB0_split : B₀.card = B₀'.card + R.card + (if u ∈ B₀ then 1 else 0) := by
    have hpart : B₀ = B₀' ∪ (R ∪ (if u ∈ B₀ then {u} else ∅)) := by
      ext w
      simp only [B₀', R, Finset.mem_union, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_inter]
      by_cases hwu : w = u
      · subst hwu; split_ifs with huB <;> simp [huB]
      · by_cases hwN : w ∈ G.neighborFinset u <;> split_ifs <;> simp [hwu, hwN]
    have hd1 : Disjoint B₀' (R ∪ (if u ∈ B₀ then {u} else ∅)) := by
      rw [Finset.disjoint_left]
      intro w hw1 hw2
      have h1 := Finset.mem_sdiff.mp hw1
      rcases Finset.mem_union.mp hw2 with h2 | h3
      · exact h1.2 (Finset.mem_insert_of_mem (Finset.mem_inter.mp h2).2)
      · split_ifs at h3 with huB
        · exact h1.2 (Finset.mem_insert.mpr (Or.inl (Finset.mem_singleton.mp h3)))
        · exact absurd h3 (Finset.notMem_empty w)
    have hd2 : Disjoint R (if u ∈ B₀ then {u} else ∅) := by
      rw [Finset.disjoint_left]
      intro w hw1 hw2
      split_ifs at hw2 with huB
      · have hwu := Finset.mem_singleton.mp hw2
        subst hwu
        exact G.loopless.irrefl w ((mem_neighborFinset G w w).mp (Finset.mem_inter.mp hw1).2)
      · exact absurd hw2 (Finset.notMem_empty w)
    rw [hpart, Finset.card_union_of_disjoint hd1, Finset.card_union_of_disjoint hd2]
    by_cases huB : u ∈ B₀ <;> simp [huB, B₀', R, Nat.add_assoc]
  -- Choose `X_H`: `B₀' ∪ O_nbrs` when `k = 3 ∧ Even B₀'.card`, else `B₀'`!
  let useO : Bool := decide (E_nbrs.card = 3 ∧ Even B₀'.card)
  let X_H : Finset V := if useO then B₀' ∪ O_nbrs else B₀'
  have hXH_u : u ∉ X_H := by
    dsimp only [X_H]; split_ifs
    · intro h
      rcases Finset.mem_union.mp h with h1 | h2
      · exact (Finset.mem_sdiff.mp h1).2 (Finset.mem_insert_self u _)
      · exact G.loopless.irrefl u ((mem_neighborFinset G u u).mp (Finset.mem_filter.mp h2).1)
    · intro h; exact (Finset.mem_sdiff.mp h).2 (Finset.mem_insert_self u _)
  have hXH_ev : ∀ w ∈ X_H, Even (H.degree w) := by
    intro w hw
    have hB0p_ev : ∀ z ∈ B₀', Even (H.degree z) := by
      intro z hz
      have h1 := Finset.mem_sdiff.mp hz
      have hzu : z ≠ u := fun h => h1.2 (Finset.mem_insert.mpr (Or.inl h))
      have hnot : ¬ G.Adj u z := fun h => h1.2 (Finset.mem_insert_of_mem ((mem_neighborFinset G u z).mpr h))
      rw [deleteVertexEdges_degree_not_adj G hzu hnot]
      exact hB₀_ev z h1.1
    have hO_ev : ∀ z ∈ O_nbrs, Even (H.degree z) := by
      intro z hz
      have h1 := Finset.mem_filter.mp hz
      have hdeg : H.degree z + 1 = G.degree z := deleteVertexEdges_degree_adj G ((mem_neighborFinset G u z).mp h1.1)
      rcases h1.2 with ⟨m, hm⟩
      exact ⟨m, by omega⟩
    dsimp only [X_H] at hw
    split_ifs at hw
    · rcases Finset.mem_union.mp hw with h1 | h2
      · exact hB0p_ev w h1
      · exact hO_ev w h2
    · exact hB0p_ev w hw
  obtain ⟨L_H, hclean_H, hhalf_H⟩ := lift_induce_clean u hH X_H hXH_u hXH_ev
  change 2 * (X_H ∩ evenSupport H L_H).card ≤ X_H.card at hhalf_H
  let Q_hit : Finset V := O_nbrs ∩ evenSupport H L_H
  have hQ_card_le1 : Q_hit.card ≤ 1 := by
    have h1 : Q_hit.card ≤ O_nbrs.card := Finset.card_le_card Finset.inter_subset_left
    omega
  have hdisj_RQ : Disjoint R Q_hit := by
    rw [Finset.disjoint_left]
    intro w hwR hwQ
    exact Nat.not_even_iff_odd.mpr (Finset.mem_filter.mp (Finset.mem_inter.mp hwQ).1).2
      (hB₀_ev w (Finset.mem_inter.mp hwR).1)
  have hR_ec1 : ∀ w ∈ R, endCount L_H w = 1 := by
    intro w hw
    have h1 := Finset.mem_inter.mp hw
    have hdeg : H.degree w + 1 = G.degree w := deleteVertexEdges_degree_adj G ((mem_neighborFinset G u w).mp h1.2)
    rcases hB₀_ev w h1.1 with ⟨m, hm⟩
    have hodd : Odd (H.degree w) := by
      have hpos : 0 < G.degree w := by
        rw [← G.card_neighborFinset_eq_degree]
        exact Finset.card_pos.mpr ⟨u, (mem_neighborFinset G w u).mpr ((mem_neighborFinset G u w).mp h1.2).symm⟩
      exact ⟨m - 1, by omega⟩
    exact hclean_H.2.1 w hodd
  have hQ_ec2 : ∀ o ∈ Q_hit, endCount L_H o = 2 := fun o ho =>
    (mem_evenSupport.mp (Finset.mem_inter.mp ho).2).2
  -- Helper: given ANY valid matching `ext` covering `R_ext ∪ Q_hit` with `ext.length ≤ 2`,
  -- `insert_vertex_zero_cont` produces a CLEAN decomposition of `G` with exact `B₀ ∩ evenSupport`!
  have hfinish : ∀ (R_ext : Finset V) (ext : List (V × Fin L_H.length)),
      R_ext ⊆ R →
      ext.length ≤ 2 →
      (ext.map Prod.fst).Nodup →
      (ext.map Prod.snd).Nodup →
      (ext.map Prod.fst).toFinset = R_ext ∪ Q_hit →
      (∀ p ∈ ext, (L_H[p.2]).fst = p.1 ∨ (L_H[p.2]).snd = p.1) →
      2 * ((B₀' ∩ evenSupport H L_H).card + (R.card - R_ext.card) +
        (if u ∈ B₀ ∧ 0 < ext.length then 1 else 0)) ≤ B₀.card →
      ∃ L : List (PathPiece G), IsCleanDecomp G L ∧ 2 * (B₀ ∩ evenSupport G L).card ≤ B₀.card := by
    intro R_ext ext hR_ext_sub hlen_le2 hnd_v hnd_i hset hend hbudget
    have hadj_ext : ∀ p ∈ ext, G.Adj u p.1 := by
      intro p hp
      have hm : p.1 ∈ R_ext ∪ Q_hit := hset ▸ List.mem_toFinset.mpr (List.mem_map.mpr ⟨p, hp, rfl⟩)
      rcases Finset.mem_union.mp hm with h1 | h2
      · exact (mem_neighborFinset G u p.1).mp (Finset.mem_inter.mp (hR_ext_sub h1)).2
      · exact (mem_neighborFinset G u p.1).mp (Finset.mem_filter.mp (Finset.mem_inter.mp h2).1).1
    obtain ⟨L, hdec, hec_u, hec_nbr, hec_far⟩ :=
      insert_vertex_zero_cont u L_H hclean_H.1 ext hnd_v hnd_i hadj_ext hend
    have hclean_L : IsCleanDecomp G L := by
      refine ⟨hdec, ?_, ?_⟩
      · intro w hw
        have hwu : w ≠ u := fun h => Nat.not_even_iff_odd.mpr (h ▸ hw) (hdu ▸ ⟨2, rfl⟩)
        by_cases hwn : w ∈ G.neighborFinset u
        · rw [hec_nbr w hwn]
          have hwO : w ∈ O_nbrs := Finset.mem_filter.mpr ⟨hwn, hw⟩
          have hdeg : H.degree w + 1 = G.degree w := deleteVertexEdges_degree_adj G ((mem_neighborFinset G u w).mp hwn)
          have hwevH : Even (H.degree w) := by rcases hw with ⟨m, hm⟩; exact ⟨m, by omega⟩
          by_cases hwe : w ∈ ext.map Prod.fst
          · rw [if_pos hwe]
            have hm : w ∈ R_ext ∪ Q_hit := hset ▸ List.mem_toFinset.mpr hwe
            rcases Finset.mem_union.mp hm with h1 | h2
            · exact absurd hw (Nat.not_odd_iff_even.mpr (hB₀_ev w (Finset.mem_inter.mp (hR_ext_sub h1)).1))
            · rw [hQ_ec2 w h2]
          · rw [if_neg hwe]
            have hw_notQ : w ∉ Q_hit := fun h =>
              hwe (List.mem_toFinset.mp (hset ▸ Finset.mem_union_right R_ext h))
            rcases hclean_H.2.2 w hwevH with h0 | h2
            · omega
            · exact absurd (Finset.mem_inter.mpr ⟨hwO, mem_evenSupport.mpr ⟨hwevH, h2⟩⟩) hw_notQ
        · rw [hec_far w hwu hwn]
          have hdeg := deleteVertexEdges_degree_not_adj G hwu (fun h => hwn ((mem_neighborFinset G u w).mpr h))
          exact hclean_H.2.1 w (hdeg.symm ▸ hw)
      · intro w hw
        by_cases hwu : w = u
        · subst hwu; rw [hec_u, hdu]; omega
        · by_cases hwn : w ∈ G.neighborFinset u
          · rw [hec_nbr w hwn]
            have hdeg : H.degree w + 1 = G.degree w := deleteVertexEdges_degree_adj G ((mem_neighborFinset G u w).mp hwn)
            have hpos : 0 < G.degree w := by
              rw [← G.card_neighborFinset_eq_degree]
              exact Finset.card_pos.mpr ⟨u, (mem_neighborFinset G w u).mpr ((mem_neighborFinset G u w).mp hwn).symm⟩
            have hwoddH : Odd (H.degree w) := by rcases hw with ⟨m, hm⟩; exact ⟨m - 1, by omega⟩
            rw [hclean_H.2.1 w hwoddH]
            split_ifs <;> simp
          · rw [hec_far w hwu hwn]
            have hdeg := deleteVertexEdges_degree_not_adj G hwu (fun h => hwn ((mem_neighborFinset G u w).mpr h))
            exact hclean_H.2.2 w (hdeg.symm ▸ hw)
    -- Bound `(B₀ ∩ evenSupport G L).card`!
    have hsub_inter : B₀ ∩ evenSupport G L ⊆
        (B₀' ∩ evenSupport H L_H) ∪ (R \ R_ext) ∪ (if u ∈ B₀ ∧ 0 < ext.length then {u} else ∅) := by
      intro w hw
      rcases Finset.mem_inter.mp hw with ⟨hwB, hwS⟩
      have hwec := (mem_evenSupport.mp hwS).2
      by_cases hwu : w = u
      · subst hwu
        refine Finset.mem_union_right _ ?_
        have hpos : 0 < ext.length := by
          rw [hec_u, hdu] at hwec; omega
        simp [hwB, hpos]
      · by_cases hwn : w ∈ G.neighborFinset u
        · refine Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_sdiff.mpr
            ⟨Finset.mem_inter.mpr ⟨hwB, hwn⟩, ?_⟩))
          intro hwRe
          have hwe : w ∈ ext.map Prod.fst :=
            List.mem_toFinset.mp (hset ▸ Finset.mem_union_left Q_hit hwRe)
          rw [hec_nbr w hwn, if_pos hwe, hR_ec1 w (Finset.mem_inter.mpr ⟨hwB, hwn⟩)] at hwec
          omega
        · refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_inter.mpr
            ⟨Finset.mem_sdiff.mpr ⟨hwB, by simp [hwu, hwn]⟩, ?_⟩))
          have hdeg := deleteVertexEdges_degree_not_adj G hwu (fun h => hwn ((mem_neighborFinset G u w).mpr h))
          rw [hec_far w hwu hwn] at hwec
          exact mem_evenSupport.mpr ⟨hdeg.symm ▸ hB₀_ev w hwB, hwec⟩
    have hcard_le : (B₀ ∩ evenSupport G L).card ≤
        (B₀' ∩ evenSupport H L_H).card + (R.card - R_ext.card) +
          (if u ∈ B₀ ∧ 0 < ext.length then 1 else 0) := by
      calc (B₀ ∩ evenSupport G L).card
          ≤ ((B₀' ∩ evenSupport H L_H) ∪ (R \ R_ext) ∪
              (if u ∈ B₀ ∧ 0 < ext.length then {u} else ∅)).card := Finset.card_le_card hsub_inter
        _ ≤ ((B₀' ∩ evenSupport H L_H) ∪ (R \ R_ext)).card +
              (if u ∈ B₀ ∧ 0 < ext.length then ({u} : Finset V) else ∅).card := Finset.card_union_le _ _
        _ ≤ (B₀' ∩ evenSupport H L_H).card + (R \ R_ext).card +
              (if u ∈ B₀ ∧ 0 < ext.length then ({u} : Finset V) else ∅).card := by
            have := Finset.card_union_le (B₀' ∩ evenSupport H L_H) (R \ R_ext); omega
        _ = (B₀' ∩ evenSupport H L_H).card + (R.card - R_ext.card) +
              (if u ∈ B₀ ∧ 0 < ext.length then 1 else 0) := by
            rw [Finset.card_sdiff_of_subset hR_ext_sub]
            split_ifs <;> simp
    exact ⟨L, hclean_L, by omega⟩
  -- Now dispatch on `Q_hit.card = 0` vs `Q_hit.card = 1`!
  have hB0p_disj_O : Disjoint B₀' O_nbrs := by
    rw [Finset.disjoint_left]
    intro w hw1 hw2
    exact (Finset.mem_sdiff.mp hw1).2 (Finset.mem_insert_of_mem (Finset.mem_filter.mp hw2).1)
  have hbhit_bound :
      (useO = true → 2 * ((B₀' ∩ evenSupport H L_H).card + Q_hit.card) ≤ B₀'.card) ∧
      (useO = false → 2 * (B₀' ∩ evenSupport H L_H).card ≤ B₀'.card) := by
    constructor
    · intro htrue
      have hXeq : X_H = B₀' ∪ O_nbrs := by simp [X_H, htrue]
      have hE3 : E_nbrs.card = 3 ∧ Even B₀'.card := by simpa [useO] using htrue
      have hO1 : O_nbrs.card = 1 := by omega
      rw [hXeq, Finset.union_inter_distrib_right,
        Finset.card_union_of_disjoint (Disjoint.mono Finset.inter_subset_left Finset.inter_subset_left hB0p_disj_O),
        Finset.card_union_of_disjoint hB0p_disj_O, hO1] at hhalf_H
      rcases hE3.2 with ⟨m, hm⟩
      dsimp only [Q_hit]
      omega
    · intro hfalse
      have hXeq : X_H = B₀' := by simp [X_H, hfalse]
      rw [hXeq] at hhalf_H
      exact hhalf_H
  by_cases hQ0 : Q_hit = ∅
  · -- `Q_hit = ∅`: take `exists_endpoint_matching L_H R ∅`!
    obtain ⟨R', ext, hR'sub, hR'card, hnd_v, hnd_i, hset, hend⟩ :=
      exists_endpoint_matching L_H R ∅ (Finset.disjoint_empty_right R) hR_ec1 (by simp)
    -- If `R'.card > 2`, trim `R'` to a 2-element subset (since `R.card ≤ 4`, `2 * 2 ≥ R.card`)!
    have hR_le4 : R.card ≤ 4 := by
      have := Finset.card_le_card hR_sub_E; omega
    obtain ⟨R_ext, hRe_sub_R', hRe_le2, hRe_half⟩ :
        ∃ R_ext ⊆ R', R_ext.card ≤ 2 ∧ R.card ≤ 2 * R_ext.card := by
      by_cases hle2 : R'.card ≤ 2
      · exact ⟨R', Finset.Subset.refl _, hle2, hR'card⟩
      · obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq (s := R') (n := 2) (by omega)
        exact ⟨S, hSsub, by omega, by omega⟩
    obtain ⟨ext', hnd_v', hnd_i', hset', hend'⟩ :=
      filter_matching_subset ext hnd_v hnd_i hend R_ext
        (by rw [hset, Finset.union_empty]; exact hRe_sub_R')
    have hlen_ext' : ext'.length = R_ext.card := by
      rw [← List.length_map Prod.fst, ← List.toFinset_card_of_nodup hnd_v', hset']
    have hbhit : 2 * (B₀' ∩ evenSupport H L_H).card ≤ B₀'.card := by
      cases huse : useO
      · exact hbhit_bound.2 huse
      · have := hbhit_bound.1 huse; omega
    apply hfinish R_ext ext' (hRe_sub_R'.trans hR'sub) (by omega) hnd_v' hnd_i'
      (by rw [hset', hQ0, Finset.union_empty]) hend'
    have hRe_le_R : R_ext.card ≤ R.card := Finset.card_le_card (hRe_sub_R'.trans hR'sub)
    by_cases hR0 : R_ext.card = 0
    · have hR_zero : R.card = 0 := by omega
      have hlen0 : ¬ 0 < ext'.length := by omega
      rw [if_neg (fun h => hlen0 h.2)]
      omega
    · rcases hcond with hu_not | ⟨hE4, hB0p_odd⟩ | ⟨hE3, hB0p_ev, hR_cond⟩ | ⟨hE4, hB0p_ev, hR_odd⟩
      · rw [if_neg (fun h => hu_not h.1)]
        rw [if_neg hu_not] at hB0_split
        omega
      · change Odd B₀'.card at hB0p_odd
        rcases hB0p_odd with ⟨m, hm⟩
        by_cases huB : u ∈ B₀
        · rw [if_pos huB] at hB0_split; rw [if_pos ⟨huB, by omega⟩]; omega
        · rw [if_neg huB] at hB0_split; rw [if_neg (fun h => huB h.1)]; omega
      · change R.card = 0 ∨ Odd R.card at hR_cond
        rcases hR_cond with hR0' | ⟨m, hm⟩
        · omega
        · by_cases huB : u ∈ B₀
          · rw [if_pos huB] at hB0_split; rw [if_pos ⟨huB, by omega⟩]; omega
          · rw [if_neg huB] at hB0_split; rw [if_neg (fun h => huB h.1)]; omega
      · change Odd R.card at hR_odd
        rcases hR_odd with ⟨m, hm⟩
        by_cases huB : u ∈ B₀
        · rw [if_pos huB] at hB0_split; rw [if_pos ⟨huB, by omega⟩]; omega
        · rw [if_neg huB] at hB0_split; rw [if_neg (fun h => huB h.1)]; omega
  · -- `Q_hit ≠ ∅`: so `Q_hit.card = 1`, `O_nbrs.card = 1`, `E_nbrs.card = 3`!
    have hQ1 : Q_hit.card = 1 := by
      have hpos : 0 < Q_hit.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hQ0)
      omega
    have hE3 : E_nbrs.card = 3 := by
      have : Q_hit.card ≤ O_nbrs.card := Finset.card_le_card Finset.inter_subset_left
      omega
    have hR_le3 : R.card ≤ 3 := by
      have := Finset.card_le_card hR_sub_E; omega
    by_cases hRne : R.Nonempty
    · rcases hRne with ⟨u₀, hu₀R⟩
      obtain ⟨ext, hnd_v, hnd_i, hset, hend⟩ :=
        exists_endpoint_matching_singleton_forced L_H u₀ Q_hit
          (Finset.disjoint_left.mp hdisj_RQ hu₀R) (hR_ec1 u₀ hu₀R) hQ_ec2
      have hlen_ext : ext.length = 2 := by
        rw [← List.length_map Prod.fst, ← List.toFinset_card_of_nodup hnd_v, hset,
          Finset.card_insert_of_notMem (Finset.disjoint_left.mp hdisj_RQ hu₀R), hQ1]
      apply hfinish {u₀} ext (Finset.singleton_subset_iff.mpr hu₀R) (by omega) hnd_v hnd_i
        (by rw [hset, Finset.singleton_union]) hend
      simp only [Finset.card_singleton]
      have hR_pos : 1 ≤ R.card := Finset.card_pos.mpr ⟨u₀, hu₀R⟩
      rcases hcond with hu_not | ⟨hE4, _⟩ | ⟨_, hB0p_ev, _⟩ | ⟨hE4, _, _⟩
      · rw [if_neg (fun h => hu_not h.1)]
        rw [if_neg hu_not] at hB0_split
        by_cases hB0p_ev : Even B₀'.card
        · have huse : useO = true := by simp [useO, hE3, hB0p_ev]
          have := hbhit_bound.1 huse; omega
        · have huse : useO = false := by simp [useO, hB0p_ev]
          have := hbhit_bound.2 huse
          rcases Nat.not_even_iff_odd.mp hB0p_ev with ⟨m, hm⟩
          omega
      · change E_nbrs.card = 4 at hE4; omega
      · change Even B₀'.card at hB0p_ev
        have huse : useO = true := by simp [useO, hE3, hB0p_ev]
        have := hbhit_bound.1 huse
        by_cases huB : u ∈ B₀
        · rw [if_pos huB] at hB0_split; rw [if_pos ⟨huB, by omega⟩]; omega
        · rw [if_neg huB] at hB0_split; rw [if_neg (fun h => huB h.1)]; omega
      · change E_nbrs.card = 4 at hE4; omega
    · rw [Finset.not_nonempty_iff_eq_empty] at hRne
      obtain ⟨R', ext, hR'sub, _, hnd_v, hnd_i, hset, hend⟩ :=
        exists_endpoint_matching L_H ∅ Q_hit (Finset.disjoint_empty_left _) (by simp) hQ_ec2
      have hR'e : R' = ∅ := Finset.subset_empty.mp hR'sub
      subst hR'e
      have hlen_ext : ext.length = 1 := by
        rw [← List.length_map Prod.fst, ← List.toFinset_card_of_nodup hnd_v, hset,
          Finset.empty_union, hQ1]
      apply hfinish ∅ ext (Finset.empty_subset R) (by omega) hnd_v hnd_i hset hend
      simp only [hRne, Finset.card_empty, Nat.sub_zero]
      rcases hcond with hu_not | ⟨hE4, _⟩ | ⟨_, hB0p_ev, _⟩ | ⟨hE4, _, _⟩
      · rw [if_neg (fun h => hu_not h.1)]
        rw [if_neg hu_not] at hB0_split
        cases huse : useO
        · have := hbhit_bound.2 huse; omega
        · have := hbhit_bound.1 huse; omega
      · change E_nbrs.card = 4 at hE4; omega
      · change Even B₀'.card at hB0p_ev
        have huse : useO = true := by simp [useO, hE3, hB0p_ev]
        have := hbhit_bound.1 huse
        by_cases huB : u ∈ B₀
        · rw [if_pos huB] at hB0_split; rw [if_pos ⟨huB, by omega⟩]; omega
        · rw [if_neg huB] at hB0_split; rw [if_neg (fun h => huB h.1)]; omega
      · change E_nbrs.card = 4 at hE4; omega

end Erdos583.C4FullPTreeCard7
