import T2Card9G5

/-!
# Extended H2/Small-Block Reduction Module 3 (`T2Card9AllEven`): Unconditional `PTree B` for `|V(B)| = 9, |V_E(B)| = 9` (ALL `Δ`)

Proves **unconditionally** (`[propext, Classical.choice, Quot.sound]`, zero hypotheses, zero `sorry`):
- `pTree_of_allEven_card_nine`: Every 2-connected `9`-vertex all-even graph `B` (ALL `Δ`) satisfies `PTree B`.

Proof architecture (100% structural, ZERO graph enumeration tables!):
1. Complete `K_9`: `C6H2Complete.pTree_of_complete`.
2. Any `v ∉ B₀` with `B.degree v ∈ {2, 4}`: `T2Card8AllEvenBase.halfCleanAt_deg2_allEven_notB0` /
   `C4FullPTreeCard7.halfCleanAt_deg4_zero_cont` + `T2Card8HalfClean`.
3. `∀ v ∉ B₀, B.degree v = 6`:
   - If `∀ w ∈ N(y), B.degree w = 8`, then `B ≅ K_9 - K_3` → explicit Walecki 5-path clean decomposition
     with `S(L) = {0, 1, 2, 3, 4}`.
   - Otherwise `∃ w₀ ∈ N(y), B.degree w₀ ≤ 6` → generalized `deg(v) = 6, v ∉ B₀` `HalfCleanAt` lift
     (works for ALL `Δ`, reusing `T2Card8HalfClean`).
4. `∃ u ∉ B₀, B.degree u = 8` (universal vertex outside `B₀`):
   - `≥ 3` universal vertices: universal 5-path `3-Univ Template` on `G6 = B - {u₁, u₂, u₃}` (all-odd,
     3 Lovász paths) gives `HalfCleanAt B B₀` for all `|B₀| ≥ 2` (and `|B₀| ≤ 1` via `del-y` / slack).
   - `≤ 2` universal vertices: 4-path Lovász decomposition `[P₁, P₂, P₃, P₄]` of `B - u` lifts via
     `clean5_of_univ_matching2` or `clean5_of_univ_p2_split` (`P₁ = (u₂, b₁)`, splitting `P₂` at `u₂`)
     to a 5-path clean decomposition with `2 * |B₀ ∩ S(L)| ≤ |B₀|`.
-/

namespace Erdos583.T2Card9AllEven

open SimpleGraph
open Erdos583.C6Api
open Erdos583.C6Lovasz
open Erdos583.C5BlockReduction
open Erdos583.C5CleanPair
open Erdos583.C5ForestCleanPair
open Erdos583.C5HalfCleanCore
open Erdos583.C5TriFreeCactusPTree
open Erdos583.C4FullPTreeCard7
open Erdos583.C3H2BookProofs7And8
open Erdos583.T2Card7PTree
open Erdos583.T2Card8AllEvenBase
open Erdos583.T2Card8HalfClean
open Erdos583.T2Card9G5

/- ## 1. Reusable `PathPiece` Helpers, `K_9 - K_3` Clean Decomposition, & `3-Univ` Clean Template -/

/-- Consecutive edges of a vertex list. -/
private def listEdges {α : Type*} : List α → List (Sym2 α)
  | [] => []
  | [_] => []
  | a :: b :: rest => s(a, b) :: listEdges (b :: rest)

/-- Build a walk from `a` along `a :: vs` given adjacency of all consecutive pairs. -/
private def walkOfCons {α : Type*} {G : SimpleGraph α} :
    (a : α) → (vs : List α) →
    (∀ e ∈ listEdges (a :: vs), e ∈ G.edgeSet) →
    G.Walk a ((a :: vs).getLast (List.cons_ne_nil a vs))
  | a, [], _ => Walk.nil
  | a, b :: rest, hadj =>
    Walk.copy
      (Walk.cons (G.mem_edgeSet.mp (hadj s(a, b) (by simp [listEdges])))
        (walkOfCons b rest (fun e he => hadj e (by simp [listEdges, he]))))
      rfl (List.getLast_cons (List.cons_ne_nil b rest)).symm

private lemma walkOfCons_support {α : Type*} {G : SimpleGraph α} :
    ∀ (a : α) (vs : List α) (hadj : ∀ e ∈ listEdges (a :: vs), e ∈ G.edgeSet),
      (walkOfCons a vs hadj).support = a :: vs
  | a, [], _ => rfl
  | a, b :: rest, hadj => by
    unfold walkOfCons
    rw [Walk.support_copy, Walk.support_cons, walkOfCons_support b rest]

private lemma walkOfCons_edges {α : Type*} {G : SimpleGraph α} :
    ∀ (a : α) (vs : List α) (hadj : ∀ e ∈ listEdges (a :: vs), e ∈ G.edgeSet),
      (walkOfCons a vs hadj).edges = listEdges (a :: vs)
  | a, [], _ => rfl
  | a, b :: rest, hadj => by
    unfold walkOfCons
    rw [Walk.edges_copy, Walk.edges_cons, walkOfCons_edges b rest]; rfl

/-- Construct a `PathPiece G` directly from a nodup list `a :: b :: rest` of vertices. -/
private def pieceOfList {α : Type*} {G : SimpleGraph α}
    (a b : α) (rest : List α)
    (hnd : (a :: b :: rest).Nodup)
    (hadj : ∀ e ∈ listEdges (a :: b :: rest), e ∈ G.edgeSet) : PathPiece G where
  fst := a
  snd := (b :: rest).getLast (List.cons_ne_nil b rest)
  walk := Walk.copy (walkOfCons a (b :: rest) hadj) rfl (List.getLast_cons (List.cons_ne_nil b rest))
  isPath := Walk.IsPath.mk' (by rw [Walk.support_copy, walkOfCons_support]; exact hnd)
  ne_ends := by
    intro heq
    have hnot : a ∉ b :: rest := (List.nodup_cons.mp hnd).1
    exact hnot (heq ▸ List.getLast_mem (List.cons_ne_nil b rest))

private lemma pieceOfList_edges {α : Type*} {G : SimpleGraph α}
    (a b : α) (rest : List α) (hnd : (a :: b :: rest).Nodup)
    (hadj : ∀ e ∈ listEdges (a :: b :: rest), e ∈ G.edgeSet) :
    (pieceOfList a b rest hnd hadj).walk.edges = listEdges (a :: b :: rest) := by
  simp only [pieceOfList, Walk.edges_copy, walkOfCons_edges]

/-- Reverse a `PathPiece G`. -/
private def reversePiece {α : Type*} {G : SimpleGraph α} (P : PathPiece G) : PathPiece G where
  fst := P.snd
  snd := P.fst
  walk := P.walk.reverse
  isPath := P.isPath.reverse
  ne_ends := P.ne_ends.symm

private lemma reversePiece_edgeSet {α : Type*} {G : SimpleGraph α} (P : PathPiece G) :
    (reversePiece P).walk.toSubgraph.edgeSet = P.walk.toSubgraph.edgeSet := by
  ext e
  simp only [reversePiece, Walk.mem_edges_toSubgraph, Walk.edges_reverse, List.mem_reverse]

private lemma reversePiece_support {α : Type*} {G : SimpleGraph α} (P : PathPiece G) (v : α) :
    v ∈ (reversePiece P).walk.support ↔ v ∈ P.walk.support := by
  simp only [reversePiece, Walk.support_reverse, List.mem_reverse]

/-- Append a non-empty suffix `ys` onto the end of a `PathPiece G` (`P.snd` followed by `ys`). -/
private def appendSuffixPiece {α : Type*} {G : SimpleGraph α}
    (P : PathPiece G) (ys : List α) (hys : ys ≠ [])
    (hnd_ys : ys.Nodup) (hdisj : ∀ y ∈ ys, y ∉ P.walk.support)
    (hadj : ∀ e ∈ listEdges (P.snd :: ys), e ∈ G.edgeSet) : PathPiece G :=
  let w_suf := walkOfCons P.snd ys hadj
  let w : G.Walk P.fst (ys.getLast hys) := Walk.copy (P.walk.append w_suf) rfl (List.getLast_cons hys)
  have hsupp_eq : w.support = P.walk.support ++ ys := by
    simp only [w, Walk.support_copy, Walk.support_append, w_suf, walkOfCons_support, List.tail_cons]
  { fst := P.fst
    snd := ys.getLast hys
    walk := w
    isPath := Walk.IsPath.mk' (by
      rw [hsupp_eq, List.nodup_append]
      exact ⟨P.isPath.support_nodup, hnd_ys, fun x hx y hy hxy => hdisj y hy (hxy ▸ hx)⟩)
    ne_ends := fun h => hdisj (ys.getLast hys) (List.getLast_mem hys) (h ▸ Walk.start_mem_support P.walk) }

private lemma appendSuffixPiece_edgeSet {α : Type*} {G : SimpleGraph α}
    (P : PathPiece G) (ys : List α) (hys : ys ≠ [])
    (hnd_ys : ys.Nodup) (hdisj : ∀ y ∈ ys, y ∉ P.walk.support)
    (hadj : ∀ e ∈ listEdges (P.snd :: ys), e ∈ G.edgeSet) (e : Sym2 α) :
    e ∈ (appendSuffixPiece P ys hys hnd_ys hdisj hadj).walk.toSubgraph.edgeSet ↔
      e ∈ P.walk.toSubgraph.edgeSet ∨ e ∈ listEdges (P.snd :: ys) := by
  have hedges : (appendSuffixPiece P ys hys hnd_ys hdisj hadj).walk.edges =
      P.walk.edges ++ listEdges (P.snd :: ys) := by
    simp only [appendSuffixPiece, Walk.edges_copy, Walk.edges_append, walkOfCons_edges]
  rw [Walk.mem_edges_toSubgraph, hedges, List.mem_append, ← Walk.mem_edges_toSubgraph]

private lemma appendSuffixPiece_support {α : Type*} {G : SimpleGraph α}
    (P : PathPiece G) (ys : List α) (hys : ys ≠ [])
    (hnd_ys : ys.Nodup) (hdisj : ∀ y ∈ ys, y ∉ P.walk.support)
    (hadj : ∀ e ∈ listEdges (P.snd :: ys), e ∈ G.edgeSet) :
    (appendSuffixPiece P ys hys hnd_ys hdisj hadj).walk.support = P.walk.support ++ ys := by
  simp only [appendSuffixPiece, Walk.support_copy, Walk.support_append, walkOfCons_support, List.tail_cons]

/-- Prepend a single vertex `x` at the start of `P` and append a suffix `ys` at the end of `P`. -/
private def extendPre1Suf {α : Type*} {G : SimpleGraph α}
    (x : α) (P : PathPiece G) (ys : List α) (hys : ys ≠ [])
    (hnd_ys : ys.Nodup) (hx_not_P : x ∉ P.walk.support) (hx_not_ys : x ∉ ys)
    (hys_not_P : ∀ y ∈ ys, y ∉ P.walk.support)
    (hx_adj : G.Adj x P.fst)
    (hadj_ys : ∀ e ∈ listEdges (P.snd :: ys), e ∈ G.edgeSet) : PathPiece G :=
  let P' := appendSuffixPiece P ys hys hnd_ys hys_not_P hadj_ys
  have hx_not_P' : x ∉ P'.walk.support := by
    rw [appendSuffixPiece_support]; simp [hx_not_P, hx_not_ys]
  { fst := x
    snd := P'.snd
    walk := Walk.cons hx_adj P'.walk
    isPath := Walk.IsPath.cons P'.isPath hx_not_P'
    ne_ends := fun h => hx_not_P' (h ▸ Walk.end_mem_support P'.walk) }

private lemma extendPre1Suf_edgeSet {α : Type*} {G : SimpleGraph α}
    (x : α) (P : PathPiece G) (ys : List α) (hys : ys ≠ [])
    (hnd_ys : ys.Nodup) (hx_not_P : x ∉ P.walk.support) (hx_not_ys : x ∉ ys)
    (hys_not_P : ∀ y ∈ ys, y ∉ P.walk.support)
    (hx_adj : G.Adj x P.fst)
    (hadj_ys : ∀ e ∈ listEdges (P.snd :: ys), e ∈ G.edgeSet) (e : Sym2 α) :
    e ∈ (extendPre1Suf x P ys hys hnd_ys hx_not_P hx_not_ys hys_not_P hx_adj hadj_ys).walk.toSubgraph.edgeSet ↔
      e = s(x, P.fst) ∨ e ∈ P.walk.toSubgraph.edgeSet ∨ e ∈ listEdges (P.snd :: ys) := by
  have hedges : (extendPre1Suf x P ys hys hnd_ys hx_not_P hx_not_ys hys_not_P hx_adj hadj_ys).walk.edges =
      s(x, P.fst) :: (appendSuffixPiece P ys hys hnd_ys hys_not_P hadj_ys).walk.edges := rfl
  rw [Walk.mem_edges_toSubgraph, hedges, List.mem_cons, ← Walk.mem_edges_toSubgraph,
    appendSuffixPiece_edgeSet]

/-- Build `Fin 9 ≃ W` from a nodup list of 9 elements. -/
private noncomputable def fin9EquivOfList {W : Type*} [Fintype W] [DecidableEq W]
    (hcard : Fintype.card W = 9) (l : List W) (hlen : l.length = 9) (hnd : l.Nodup) :
    Fin 9 ≃ W :=
  let f : Fin 9 → W := fun i => l.get (i.cast hlen.symm)
  have hinj : Function.Injective f := fun i j hij => by
    have := (List.nodup_iff_injective_get.mp hnd) hij
    exact Fin.ext (by simpa using congrArg Fin.val this)
  Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, by simp [hcard]⟩)

/-- Lift a clean decomposition of `B.comap eqv` back to `B`. -/
private lemma lift_clean_comap {W : Type*} [Fintype W] [DecidableEq W]
    {B : SimpleGraph W} [DecidableRel B.Adj]
    (eqv : Fin 9 ≃ W)
    (L0 : List (PathPiece (B.comap eqv))) (hcl0 : IsCleanDecomp (B.comap eqv) L0) :
    ∃ L : List (PathPiece B),
      IsCleanDecomp B L ∧
      ∀ i : Fin 9, endCount L (eqv i) = endCount L0 i := by
  let emb : (B.comap eqv) →g B := { toFun := eqv, map_rel' := id }
  let L := L0.map (PathPiece.map emb eqv.injective)
  have hpd : PairwiseEdgeDisj L := hcl0.1.1.map emb eqv.injective
  have hu : edgeUnion L = B.edgeSet := by
    rw [edgeUnion_map emb eqv.injective, hcl0.1.2]
    ext e; simp only [Set.mem_image]
    constructor
    · rintro ⟨e', he', rfl⟩; induction e' using Sym2.ind with | _ a b => exact he'
    · intro he; induction e using Sym2.ind with | _ u v =>
      refine ⟨s(eqv.symm u, eqv.symm v), ?_, by change Sym2.map eqv s(eqv.symm u, eqv.symm v) = s(u, v); simp⟩
      change B.Adj (eqv (eqv.symm u)) (eqv (eqv.symm v)); simpa using he
  have hec : ∀ i : Fin 9, endCount L (eqv i) = endCount L0 i := fun i =>
    endCount_map_apply emb eqv.injective L0 i
  have hdeg : ∀ i : Fin 9, (B.comap eqv).degree i = B.degree (eqv i) := fun i => by
    rw [← (B.comap eqv).card_neighborFinset_eq_degree, ← B.card_neighborFinset_eq_degree]
    refine Finset.card_bij (fun j _ => eqv j)
      (fun j hj => (mem_neighborFinset B (eqv i) (eqv j)).mpr ((mem_neighborFinset (B.comap eqv) i j).mp hj))
      (fun _ _ _ _ h => eqv.injective h)
      (fun w hw => ⟨eqv.symm w, (mem_neighborFinset (B.comap eqv) i (eqv.symm w)).mpr
        (by change B.Adj (eqv i) (eqv (eqv.symm w)); rw [eqv.apply_symm_apply]; exact (mem_neighborFinset B (eqv i) w).mp hw),
        eqv.apply_symm_apply w⟩)
  refine ⟨L, ⟨⟨hpd, hu⟩, ?_, ?_⟩, hec⟩
  · intro w hodd
    have h1 := hcl0.2.1 (eqv.symm w) (by rw [hdeg, eqv.apply_symm_apply]; exact hodd)
    rw [← hec (eqv.symm w), eqv.apply_symm_apply] at h1; exact h1
  · intro w hev
    have h1 := hcl0.2.2 (eqv.symm w) (by rw [hdeg, eqv.apply_symm_apply]; exact hev)
    rw [← hec (eqv.symm w), eqv.apply_symm_apply] at h1; exact h1

/-- **Explicit Walecki 5-Path Clean Decomposition of `K_9 - K_3` (missing triangle `{0, 1, 2}`):**
Produces a clean decomposition `L` with `endCount L v = 2` on `{0, 1, 2, 3, 4}` and `0` on `{5, 6, 7, 8}`! -/
private lemma k9_minus_k3_clean5 (G : SimpleGraph (Fin 9)) [DecidableRel G.Adj]
    (hG : ∀ i j : Fin 9, i ≠ j → ¬ (i.val ≤ 2 ∧ j.val ≤ 2) → G.Adj i j)
    (hno01 : ¬ G.Adj 0 1) (hno02 : ¬ G.Adj 0 2) (hno12 : ¬ G.Adj 1 2) :
    ∃ L : List (PathPiece G),
      IsCleanDecomp G L ∧
      (∀ v : Fin 9, endCount L v = if v.val ≤ 4 then 2 else 0) := by
  let p1 : List (Fin 9) := [1, 7, 3, 6, 2, 5, 4, 8, 0]
  let p2 : List (Fin 9) := [2, 7, 4, 6, 5, 8, 1, 3, 0]
  let p3 : List (Fin 9) := [1, 4, 0, 5, 7, 6, 8, 3, 2]
  let p4 : List (Fin 9) := [3, 5, 1, 6, 0, 7, 8, 2, 4]
  let p5 : List (Fin 9) := [4, 3]
  have hvalid : ∀ e ∈ listEdges p1 ++ listEdges p2 ++ listEdges p3 ++ listEdges p4 ++ listEdges p5,
      e ∈ G.edgeSet := by
    have hchk : (listEdges p1 ++ listEdges p2 ++ listEdges p3 ++ listEdges p4 ++ listEdges p5).all
        (fun e => !e.IsDiag && !(decide ((0 : Fin 9) ∈ e ∧ (1 : Fin 9) ∈ e) ||
          decide ((0 : Fin 9) ∈ e ∧ (2 : Fin 9) ∈ e) || decide ((1 : Fin 9) ∈ e ∧ (2 : Fin 9) ∈ e))) = true := by
      decide
    intro e he
    have h1 := List.all_eq_true.mp hchk e he
    induction e using Sym2.ind with | _ a b =>
    simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_false_iff, decide_eq_false_iff_not,
      Sym2.mk_isDiag_iff] at h1
    rcases h1 with ⟨hne, ⟨h01, h02⟩, h12⟩
    refine hG a b hne (fun ⟨ha, hb⟩ => ?_)
    have ha' : a = 0 ∨ a = 1 ∨ a = 2 := by omega
    have hb' : b = 0 ∨ b = 1 ∨ b = 2 := by omega
    rcases ha' with rfl | rfl | rfl <;> rcases hb' with rfl | rfl | rfl
    · exact hne rfl
    · exact h01 ⟨by simp, by simp⟩
    · exact h02 ⟨by simp, by simp⟩
    · exact h01 ⟨by simp, by simp⟩
    · exact hne rfl
    · exact h12 ⟨by simp, by simp⟩
    · exact h02 ⟨by simp, by simp⟩
    · exact h12 ⟨by simp, by simp⟩
    · exact hne rfl
  let P1 := pieceOfList 1 7 [3, 6, 2, 5, 4, 8, 0] (by decide) (fun e he => hvalid e (by simp [p1, he]))
  let P2 := pieceOfList 2 7 [4, 6, 5, 8, 1, 3, 0] (by decide) (fun e he => hvalid e (by simp [p2, he]))
  let P3 := pieceOfList 1 4 [0, 5, 7, 6, 8, 3, 2] (by decide) (fun e he => hvalid e (by simp [p3, he]))
  let P4 := pieceOfList 3 5 [1, 6, 0, 7, 8, 2, 4] (by decide) (fun e he => hvalid e (by simp [p4, he]))
  let P5 := pieceOfList 4 3 [] (by decide) (fun e he => hvalid e (by simp [p5, he]))
  let L : List (PathPiece G) := [P1, P2, P3, P4, P5]
  have hnd_all : (listEdges p1 ++ listEdges p2 ++ listEdges p3 ++ listEdges p4 ++ listEdges p5).Nodup := by decide
  have hdisj_of : ∀ {xs ys : List (Sym2 (Fin 9))}, (xs ++ ys).Nodup →
      ∀ {A B : PathPiece G}, A.walk.edges = xs → B.walk.edges = ys →
      Disjoint A.walk.toSubgraph.edgeSet B.walk.toSubgraph.edgeSet := by
    intro xs ys hnd A B hA hB
    rw [Set.disjoint_left]; intro e heA heB
    rw [Walk.mem_edges_toSubgraph, hA] at heA
    rw [Walk.mem_edges_toSubgraph, hB] at heB
    exact (List.nodup_append.mp hnd).2.2 e heA e heB rfl
  have hpd : PairwiseEdgeDisj L := by
    simp only [L, PairwiseEdgeDisj, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false]
    have hdisj_sub : ∀ (A B : PathPiece G) (xs ys : List (Sym2 (Fin 9))),
        A.walk.edges = xs → B.walk.edges = ys → xs.all (fun e => !decide (e ∈ ys)) = true →
        Disjoint A.walk.toSubgraph.edgeSet B.walk.toSubgraph.edgeSet := by
      intro A B xs ys hA hB hd
      rw [Set.disjoint_left]; intro e heA heB
      rw [Walk.mem_edges_toSubgraph, hA] at heA
      rw [Walk.mem_edges_toSubgraph, hB] at heB
      have h1 := List.all_eq_true.mp hd e heA
      simp only [Bool.not_eq_true', decide_eq_false_iff_not] at h1
      exact h1 heB
    refine ⟨?_, ?_, ?_, ?_, ?_, List.Pairwise.nil⟩
    · rintro Q (rfl | rfl | rfl | rfl)
      · exact hdisj_sub P1 P2 (listEdges p1) (listEdges p2) (pieceOfList_edges _ _ _ _ _) (pieceOfList_edges _ _ _ _ _) (by decide)
      · exact hdisj_sub P1 P3 (listEdges p1) (listEdges p3) (pieceOfList_edges _ _ _ _ _) (pieceOfList_edges _ _ _ _ _) (by decide)
      · exact hdisj_sub P1 P4 (listEdges p1) (listEdges p4) (pieceOfList_edges _ _ _ _ _) (pieceOfList_edges _ _ _ _ _) (by decide)
      · exact hdisj_sub P1 P5 (listEdges p1) (listEdges p5) (pieceOfList_edges _ _ _ _ _) (pieceOfList_edges _ _ _ _ _) (by decide)
    · rintro Q (rfl | rfl | rfl)
      · exact hdisj_sub P2 P3 (listEdges p2) (listEdges p3) (pieceOfList_edges _ _ _ _ _) (pieceOfList_edges _ _ _ _ _) (by decide)
      · exact hdisj_sub P2 P4 (listEdges p2) (listEdges p4) (pieceOfList_edges _ _ _ _ _) (pieceOfList_edges _ _ _ _ _) (by decide)
      · exact hdisj_sub P2 P5 (listEdges p2) (listEdges p5) (pieceOfList_edges _ _ _ _ _) (pieceOfList_edges _ _ _ _ _) (by decide)
    · rintro Q (rfl | rfl)
      · exact hdisj_sub P3 P4 (listEdges p3) (listEdges p4) (pieceOfList_edges _ _ _ _ _) (pieceOfList_edges _ _ _ _ _) (by decide)
      · exact hdisj_sub P3 P5 (listEdges p3) (listEdges p5) (pieceOfList_edges _ _ _ _ _) (pieceOfList_edges _ _ _ _ _) (by decide)
    · rintro Q rfl
      exact hdisj_sub P4 P5 (listEdges p4) (listEdges p5) (pieceOfList_edges _ _ _ _ _) (pieceOfList_edges _ _ _ _ _) (by decide)
    · intro _ h; exact h.elim
  have hu : edgeUnion L = G.edgeSet := by
    ext e; constructor
    · intro he
      rcases Set.mem_iUnion₂.mp he with ⟨P, _, hP⟩
      exact P.walk.edges_subset_edgeSet ((Walk.mem_edges_toSubgraph _).mp hP)
    · intro he; induction e using Sym2.ind with | _ a b =>
      have hab : G.Adj a b := he
      have hne : a ≠ b := hab.ne
      have hnot_tri : ¬ (a.val ≤ 2 ∧ b.val ≤ 2) := fun ⟨ha, hb⟩ => by
        have ha' : a = 0 ∨ a = 1 ∨ a = 2 := by omega
        have hb' : b = 0 ∨ b = 1 ∨ b = 2 := by omega
        rcases ha' with rfl | rfl | rfl <;> rcases hb' with rfl | rfl | rfl
        · exact hne rfl
        · exact hno01 hab
        · exact hno02 hab
        · exact hno01 hab.symm
        · exact hne rfl
        · exact hno12 hab
        · exact hno02 hab.symm
        · exact hno12 hab.symm
        · exact hne rfl
      have hcov_all : ∀ a b : Fin 9, a ≠ b → ¬ (a.val ≤ 2 ∧ b.val ≤ 2) →
          s(a, b) ∈ listEdges p1 ∨ s(a, b) ∈ listEdges p2 ∨ s(a, b) ∈ listEdges p3 ∨
          s(a, b) ∈ listEdges p4 ∨ s(a, b) ∈ listEdges p5 := by decide
      rcases hcov_all a b hne hnot_tri with h1 | h2 | h3 | h4 | h5
      · exact Set.mem_iUnion₂.mpr ⟨P1, List.mem_cons_self, (Walk.mem_edges_toSubgraph _).mpr ((pieceOfList_edges _ _ _ _ _).symm ▸ h1)⟩
      · exact Set.mem_iUnion₂.mpr ⟨P2, by simp [L], (Walk.mem_edges_toSubgraph _).mpr ((pieceOfList_edges _ _ _ _ _).symm ▸ h2)⟩
      · exact Set.mem_iUnion₂.mpr ⟨P3, by simp [L], (Walk.mem_edges_toSubgraph _).mpr ((pieceOfList_edges _ _ _ _ _).symm ▸ h3)⟩
      · exact Set.mem_iUnion₂.mpr ⟨P4, by simp [L], (Walk.mem_edges_toSubgraph _).mpr ((pieceOfList_edges _ _ _ _ _).symm ▸ h4)⟩
      · exact Set.mem_iUnion₂.mpr ⟨P5, by simp [L], (Walk.mem_edges_toSubgraph _).mpr ((pieceOfList_edges _ _ _ _ _).symm ▸ h5)⟩
  have hec : ∀ v : Fin 9, endCount L v = if v.val ≤ 4 then 2 else 0 := fun v => by
    have hP1 : P1.fst = 1 ∧ P1.snd = 0 := ⟨rfl, rfl⟩
    have hP2 : P2.fst = 2 ∧ P2.snd = 0 := ⟨rfl, rfl⟩
    have hP3 : P3.fst = 1 ∧ P3.snd = 2 := ⟨rfl, rfl⟩
    have hP4 : P4.fst = 3 ∧ P4.snd = 4 := ⟨rfl, rfl⟩
    have hP5 : P5.fst = 4 ∧ P5.snd = 3 := ⟨rfl, rfl⟩
    simp only [endCount, L, List.countP_cons, List.countP_nil, hP1.1, hP1.2, hP2.1, hP2.2,
      hP3.1, hP3.2, hP4.1, hP4.2, hP5.1, hP5.2]
    fin_cases v <;> decide
  have hall_ev : ∀ v : Fin 9, Even (G.degree v) := fun v => by
    have hdeg_v : G.degree v = if v.val ≤ 2 then 6 else 8 := by
      rw [← G.card_neighborFinset_eq_degree]
      have hnb : G.neighborFinset v =
          Finset.univ.filter (fun w : Fin 9 => w ≠ v ∧ ¬ (v.val ≤ 2 ∧ w.val ≤ 2)) := by
        ext w; simp only [mem_neighborFinset, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro hadj; refine ⟨hadj.ne.symm, fun ⟨hv, hw⟩ => ?_⟩
          have hv' : v = 0 ∨ v = 1 ∨ v = 2 := by omega
          have hw' : w = 0 ∨ w = 1 ∨ w = 2 := by omega
          rcases hv' with rfl | rfl | rfl <;> rcases hw' with rfl | rfl | rfl
          · exact hadj.ne rfl
          · exact hno01 hadj
          · exact hno02 hadj
          · exact hno01 hadj.symm
          · exact hadj.ne rfl
          · exact hno12 hadj
          · exact hno02 hadj.symm
          · exact hno12 hadj.symm
          · exact hadj.ne rfl
        · rintro ⟨hne, hnt⟩; exact hG v w hne.symm hnt
      rw [hnb]; fin_cases v <;> decide
    rw [hdeg_v]; split_ifs <;> [exact ⟨3, rfl⟩; exact ⟨4, rfl⟩]
  refine ⟨L, ⟨⟨hpd, hu⟩, ?_, ?_⟩, hec⟩
  · intro v hodd; exact absurd (hall_ev v) (Nat.not_even_iff_odd.mpr hodd)
  · intro v _; rw [hec v]; split_ifs <;> simp

/-- **Case `B ≅ K_9 - K_3` with all 6 universal vertices in `B₀`:**
If `B` is all-even on `|W| = 9`, `y` has `B.degree y = 6`, all 6 neighbors of `y` have `B.degree = 8`,
and `∀ v ∉ B₀, B.degree v = 6`, then `HalfCleanAt B B₀` holds! -/
private lemma halfCleanAt_of_k9_minus_k3_allUniv_in_B0 {W : Type*} [Fintype W] [DecidableEq W]
    (B : SimpleGraph W) [DecidableRel B.Adj]
    (hcard : Fintype.card W = 9) (hall_ev : ∀ v : W, Even (B.degree v))
    (y : W) (hdy6 : B.degree y = 6)
    (hN_univ : ∀ w ∈ B.neighborFinset y, B.degree w = 8)
    (B₀ : Finset W) (hy_notB0 : y ∉ B₀) (hnotB0_deg6 : ∀ v : W, v ∉ B₀ → B.degree v = 6) :
    ∃ L : List (PathPiece B),
      IsCleanDecomp B L ∧ 2 * (B₀ ∩ evenSupport B L).card ≤ B₀.card := by
  classical
  have hadj_univ : ∀ (u : W), B.degree u = 8 → ∀ v : W, v ≠ u → B.Adj u v := by
    intro u hdu v hvu
    have hNu : B.neighborFinset u = Finset.univ.erase u :=
      Finset.eq_of_subset_of_card_le
        (fun x hx => Finset.mem_erase.mpr ⟨((mem_neighborFinset B u x).mp hx).ne.symm, Finset.mem_univ x⟩)
        (by rw [Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, hcard,
          B.card_neighborFinset_eq_degree, hdu])
    exact (mem_neighborFinset B u v).mp (hNu ▸ Finset.mem_erase.mpr ⟨hvu, Finset.mem_univ v⟩)
  let N := B.neighborFinset y
  let M := (Finset.univ.erase y) \ N
  have hN_sub : N ⊆ Finset.univ.erase y := fun w hw =>
    Finset.mem_erase.mpr ⟨((mem_neighborFinset B y w).mp hw).ne.symm, Finset.mem_univ w⟩
  have hM_card : M.card = 2 := by
    rw [Finset.card_sdiff_of_subset hN_sub, Finset.card_erase_of_mem (Finset.mem_univ y),
      Finset.card_univ, hcard, B.card_neighborFinset_eq_degree, hdy6]
  obtain ⟨m₁, m₂, hm12, hM_eq⟩ := Finset.card_eq_two.mp hM_card
  have hm1M : m₁ ∈ M := hM_eq.symm ▸ Finset.mem_insert_self _ _
  have hm2M : m₂ ∈ M := hM_eq.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  have hm1y : m₁ ≠ y := (Finset.mem_erase.mp (Finset.mem_sdiff.mp hm1M).1).1
  have hm2y : m₂ ≠ y := (Finset.mem_erase.mp (Finset.mem_sdiff.mp hm2M).1).1
  have hno_ym1 : ¬ B.Adj y m₁ := fun h => (Finset.mem_sdiff.mp hm1M).2 ((mem_neighborFinset B y m₁).mpr h)
  have hno_ym2 : ¬ B.Adj y m₂ := fun h => (Finset.mem_sdiff.mp hm2M).2 ((mem_neighborFinset B y m₂).mpr h)
  -- Since all 6 vertices of `N` are universal, `m₁` has ≥ 6 neighbors (`N`), and `¬ B.Adj y m₁`, so `B.degree m₁ ≤ 7` and even → `6`, hence `¬ B.Adj m₁ m₂`!
  have hno_m1m2 : ¬ B.Adj m₁ m₂ := by
    intro hadj
    have hsub : insert m₂ N ⊆ B.neighborFinset m₁ := by
      intro w hw; rcases Finset.mem_insert.mp hw with rfl | hwN
      · exact (mem_neighborFinset B m₁ w).mpr hadj
      · exact (mem_neighborFinset B m₁ w).mpr (hadj_univ w (hN_univ w hwN) m₁ (fun h =>
          (Finset.mem_sdiff.mp hm1M).2 (h ▸ hwN))).symm
    have hm2_notN : m₂ ∉ N := (Finset.mem_sdiff.mp hm2M).2
    have hge7 : 7 ≤ B.degree m₁ := by
      rw [← B.card_neighborFinset_eq_degree]
      have h1 := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem hm2_notN, B.card_neighborFinset_eq_degree, hdy6] at h1; exact h1
    have hle7 : B.degree m₁ ≤ 7 := by
      rw [← B.card_neighborFinset_eq_degree]
      have hsub2 : B.neighborFinset m₁ ⊆ (Finset.univ.erase m₁).erase y := fun w hw => by
        have h1 := (mem_neighborFinset B m₁ w).mp hw
        exact Finset.mem_erase.mpr ⟨fun h => hno_ym1 (h ▸ h1.symm), Finset.mem_erase.mpr ⟨h1.ne.symm, Finset.mem_univ _⟩⟩
      have hle := Finset.card_le_card hsub2
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hm1y.symm, Finset.mem_univ y⟩),
        Finset.card_erase_of_mem (Finset.mem_univ m₁), Finset.card_univ, hcard] at hle; exact hle
    rcases hall_ev m₁ with ⟨k, hk⟩; omega
  have hN_card : N.card = 6 := (B.card_neighborFinset_eq_degree y).trans hdy6
  obtain ⟨u1, u2, u3, u4, u5, u6, hN_eq, hnd_N⟩ :
      ∃ a1 a2 a3 a4 a5 a6 : W, N = {a1, a2, a3, a4, a5, a6} ∧ [a1, a2, a3, a4, a5, a6].Nodup := by
    obtain ⟨l, hl_nd, hl_eq⟩ := Finset.exists_list_nodup_eq N
    have hl6 : l.length = 6 := by rw [← List.toFinset_card_of_nodup hl_nd, hl_eq, hN_card]
    rcases l with _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | ⟨a5, _ | ⟨a6, _ | _⟩⟩⟩⟩⟩⟩ <;> simp at hl6
    exact ⟨a1, a2, a3, a4, a5, a6, by rw [← hl_eq]; simp, hl_nd⟩
  have hnd9 : [y, m₁, m₂, u1, u2, u3, u4, u5, u6].Nodup := by
    have hnotN : ∀ z ∈ ({y, m₁, m₂} : Finset W), z ∉ N := fun z hz => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl
      · exact B.notMem_neighborFinset_self z
      · exact (Finset.mem_sdiff.mp hm1M).2
      · exact (Finset.mem_sdiff.mp hm2M).2
    have hnot_l : ∀ z ∈ ({y, m₁, m₂} : Finset W), z ∉ [u1, u2, u3, u4, u5, u6] := fun z hz hm =>
      hnotN z hz (by rw [hN_eq]; simpa using hm)
    exact List.nodup_cons.mpr ⟨by simp [hm1y.symm, hm2y.symm, hnot_l y (by simp)],
      List.nodup_cons.mpr ⟨by simp [hm12, hnot_l m₁ (by simp)],
        List.nodup_cons.mpr ⟨hnot_l m₂ (by simp), hnd_N⟩⟩⟩
  let eqv : Fin 9 ≃ W := fin9EquivOfList hcard [y, m₁, m₂, u1, u2, u3, u4, u5, u6] rfl hnd9
  have heqv_ge3 : ∀ k : Fin 9, 3 ≤ k.val → eqv k ∈ N := fun k hk => by
    rw [hN_eq]; fin_cases k
    · dsimp at hk; omega
    · dsimp at hk; omega
    · dsimp at hk; omega
    · change u1 ∈ _; simp
    · change u2 ∈ _; simp
    · change u3 ∈ _; simp
    · change u4 ∈ _; simp
    · change u5 ∈ _; simp
    · change u6 ∈ _; simp
  have hG_adj : ∀ i j : Fin 9, i ≠ j → ¬ (i.val ≤ 2 ∧ j.val ≤ 2) → (B.comap eqv).Adj i j := by
    intro i j hij hnt
    by_cases hi3 : 3 ≤ i.val
    · exact hadj_univ (eqv i) (hN_univ _ (heqv_ge3 i hi3)) (eqv j) (fun h => hij (eqv.injective h.symm))
    · have hj3 : 3 ≤ j.val := by omega
      exact (hadj_univ (eqv j) (hN_univ _ (heqv_ge3 j hj3)) (eqv i) (fun h => hij (eqv.injective h))).symm
  obtain ⟨L0, hcl0, hec0⟩ := k9_minus_k3_clean5 (B.comap eqv) hG_adj hno_ym1 hno_ym2 hno_m1m2
  obtain ⟨L, hcl, hec⟩ := lift_clean_comap eqv L0 hcl0
  refine ⟨L, hcl, ?_⟩
  -- Every vertex `v ∈ N` has `B.degree v = 8`, hence `v ∈ B₀`! So `N ⊆ B₀` (`|B₀| ≥ 6`), and `S(L) = {y, m₁, m₂, u1, u2}`!
  have hN_sub_B0 : N ⊆ B₀ := fun w hw => by
    by_contra hnot; have := hnotB0_deg6 w hnot; have := hN_univ w hw; omega
  have hS_sub : evenSupport B L ⊆ {y, m₁, m₂, u1, u2} := fun w hw => by
    have h2 := (mem_evenSupport.mp hw).2
    have hi := hec (eqv.symm w)
    rw [eqv.apply_symm_apply, hec0] at hi
    have hle4 : (eqv.symm w).val ≤ 4 := by by_contra hgt; rw [if_neg hgt] at hi; omega
    have hw_eq : w = eqv (eqv.symm w) := (eqv.apply_symm_apply w).symm
    rw [hw_eq]
    generalize eqv.symm w = k at hle4
    fin_cases k
    · change y ∈ _; simp
    · change m₁ ∈ _; simp
    · change m₂ ∈ _; simp
    · change u1 ∈ _; simp
    · change u2 ∈ _; simp
    all_goals (dsimp at hle4; omega)
  have hu36_sub : ({u3, u4, u5, u6} : Finset W) ⊆ B₀ \ evenSupport B L := by
    have hnd_app : ([y, m₁, m₂, u1, u2] ++ [u3, u4, u5, u6]).Nodup := hnd9
    have hdisj_l := (List.nodup_append.mp hnd_app).2.2
    intro w hw
    have hwN : w ∈ N := by rw [hN_eq]; simp only [Finset.mem_insert, Finset.mem_singleton] at hw ⊢; tauto
    refine Finset.mem_sdiff.mpr ⟨hN_sub_B0 hwN, fun hwS => ?_⟩
    have hm := hS_sub hwS
    exact hdisj_l w (by simpa using hm) w (by simpa using hw) rfl
  have hcard4 : ({u3, u4, u5, u6} : Finset W).card = 4 := by
    have hnd4 : [u3, u4, u5, u6].Nodup := (List.nodup_cons.mp (List.nodup_cons.mp hnd_N).2).2
    have := List.toFinset_card_of_nodup hnd4; simpa using this
  have hge4 : 4 ≤ (B₀ \ evenSupport B L).card := hcard4 ▸ Finset.card_le_card hu36_sub
  have hpart := Finset.card_sdiff_add_card_inter B₀ (evenSupport B L)
  have hB0_le8 : B₀.card ≤ 8 := by
    have hsub : B₀ ⊆ Finset.univ.erase y := fun w hw =>
      Finset.mem_erase.mpr ⟨fun h => hy_notB0 (h ▸ hw), Finset.mem_univ _⟩
    have hle := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem (Finset.mem_univ y), Finset.card_univ, hcard] at hle; exact hle
  omega

/-- **Universal `3-Universal-Vertex` Clean Template on `Fin 9`:**
Given 3 universal vertices `{6, 7, 8}` and 3 pairwise edge-disjoint base paths `R1(0..1), R2(2..3), R3(4..5)`
avoiding `{6, 7, 8}` that cover all edges not touching `{6, 7, 8}`, builds a 5-path clean decomposition
`L` with `endCount L v = 2` on `{0, 2, 6, 7, 8}` and `0` on `{1, 3, 4, 5}`! -/
private lemma template_3univ_allEven_fin9 {G : SimpleGraph (Fin 9)} [DecidableRel G.Adj]
    (hall_ev : ∀ v : Fin 9, Even (G.degree v))
    (h6 : ∀ v : Fin 9, v ≠ 6 → G.Adj 6 v)
    (h7 : ∀ v : Fin 9, v ≠ 7 → G.Adj 7 v)
    (h8 : ∀ v : Fin 9, v ≠ 8 → G.Adj 8 v)
    (R1 R2 R3 : PathPiece G)
    (hR1 : R1.fst = 0 ∧ R1.snd = 1) (hR2 : R2.fst = 2 ∧ R2.snd = 3) (hR3 : R3.fst = 4 ∧ R3.snd = 5)
    (hd12 : Disjoint R1.walk.toSubgraph.edgeSet R2.walk.toSubgraph.edgeSet)
    (hd13 : Disjoint R1.walk.toSubgraph.edgeSet R3.walk.toSubgraph.edgeSet)
    (hd23 : Disjoint R2.walk.toSubgraph.edgeSet R3.walk.toSubgraph.edgeSet)
    (hav1 : ∀ x : Fin 9, x ∈ ([6, 7, 8] : List (Fin 9)) → x ∉ R1.walk.support)
    (hav2 : ∀ x : Fin 9, x ∈ ([6, 7, 8] : List (Fin 9)) → x ∉ R2.walk.support)
    (hav3 : ∀ x : Fin 9, x ∈ ([6, 7, 8] : List (Fin 9)) → x ∉ R3.walk.support)
    (hcov : ∀ e ∈ G.edgeSet, (6 : Fin 9) ∉ e → (7 : Fin 9) ∉ e → (8 : Fin 9) ∉ e →
      e ∈ R1.walk.toSubgraph.edgeSet ∨ e ∈ R2.walk.toSubgraph.edgeSet ∨ e ∈ R3.walk.toSubgraph.edgeSet) :
    ∃ L : List (PathPiece G),
      IsCleanDecomp G L ∧
      ∀ v : Fin 9, endCount L v = if v = 0 ∨ v = 2 ∨ v = 6 ∨ v = 7 ∨ v = 8 then 2 else 0 := by
  have hadj_678 : ∀ a b : Fin 9, a ≠ b → (a = 6 ∨ a = 7 ∨ a = 8 ∨ b = 6 ∨ b = 7 ∨ b = 8) → G.Adj a b := by
    intro a b hab h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact h6 b hab.symm
    · exact h7 b hab.symm
    · exact h8 b hab.symm
    · exact (h6 a hab).symm
    · exact (h7 a hab).symm
    · exact (h8 a hab).symm
  have hQ_adj : ∀ (es : List (Sym2 (Fin 9))),
      es.all (fun e => !e.IsDiag && (decide ((6 : Fin 9) ∈ e) || decide ((7 : Fin 9) ∈ e) || decide ((8 : Fin 9) ∈ e))) = true →
      ∀ e ∈ es, e ∈ G.edgeSet := by
    intro es hchk e he
    have h1 := List.all_eq_true.mp hchk e he
    induction e using Sym2.ind with | _ a b =>
    simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_true, decide_eq_true_eq,
      decide_eq_false_iff_not, Sym2.mk_isDiag_iff, Sym2.mem_iff] at h1
    rcases h1 with ⟨hne, (h6' | h7') | h8'⟩
    · rcases h6' with rfl | rfl <;> [exact h6 _ (Ne.symm hne); exact (h6 _ hne).symm]
    · rcases h7' with rfl | rfl <;> [exact h7 _ (Ne.symm hne); exact (h7 _ hne).symm]
    · rcases h8' with rfl | rfl <;> [exact h8 _ (Ne.symm hne); exact (h8 _ hne).symm]
  let Q1 := extendPre1Suf (6 : Fin 9) R1 [7, 8] (List.cons_ne_nil _ _) (by decide) (hav1 6 (by decide)) (by decide)
    (fun y hy => hav1 y (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hy ⊢; tauto))
    (by rw [hR1.1]; exact h6 0 (by decide))
    (by rw [hR1.2]; exact hQ_adj (listEdges [1, 7, 8]) (by decide))
  let Q2 := extendPre1Suf (7 : Fin 9) R2 [8, 6] (List.cons_ne_nil _ _) (by decide) (hav2 7 (by decide)) (by decide)
    (fun y hy => hav2 y (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hy ⊢; tauto))
    (by rw [hR2.1]; exact h7 2 (by decide))
    (by rw [hR2.2]; exact hQ_adj (listEdges [3, 8, 6]) (by decide))
  let Q3 := extendPre1Suf (8 : Fin 9) R3 [6, 7] (List.cons_ne_nil _ _) (by decide) (hav3 8 (by decide)) (by decide)
    (fun y hy => hav3 y (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hy ⊢; tauto))
    (by rw [hR3.1]; exact h8 4 (by decide))
    (by rw [hR3.2]; exact hQ_adj (listEdges [5, 6, 7]) (by decide))
  let Q4 := pieceOfList (0 : Fin 9) 8 [5, 7, 3, 6, 2] (by decide) (hQ_adj _ (by decide))
  let Q5 := pieceOfList (0 : Fin 9) 7 [4, 6, 1, 8, 2] (by decide) (hQ_adj _ (by decide))
  let e1 : List (Sym2 (Fin 9)) := [s(6, 0), s(1, 7), s(7, 8)]
  let e2 : List (Sym2 (Fin 9)) := [s(7, 2), s(3, 8), s(8, 6)]
  let e3 : List (Sym2 (Fin 9)) := [s(8, 4), s(5, 6), s(6, 7)]
  let e4 : List (Sym2 (Fin 9)) := listEdges [0, 8, 5, 7, 3, 6, 2]
  let e5 : List (Sym2 (Fin 9)) := listEdges [0, 7, 4, 6, 1, 8, 2]
  have hQ1e : ∀ e, e ∈ Q1.walk.toSubgraph.edgeSet ↔ e ∈ R1.walk.toSubgraph.edgeSet ∨ e ∈ e1 := fun e => by
    have hs : s(6, R1.fst) = s(6, 0) := congrArg (s(6, ·)) hR1.1
    have hl : listEdges [R1.snd, 7, 8] = listEdges [1, 7, 8] := congrArg (fun z => listEdges [z, 7, 8]) hR1.2
    dsimp only [Q1]; rw [extendPre1Suf_edgeSet, hs, hl]; simp only [e1, listEdges, List.mem_cons, List.not_mem_nil, or_false]; tauto
  have hQ2e : ∀ e, e ∈ Q2.walk.toSubgraph.edgeSet ↔ e ∈ R2.walk.toSubgraph.edgeSet ∨ e ∈ e2 := fun e => by
    have hs : s(7, R2.fst) = s(7, 2) := congrArg (s(7, ·)) hR2.1
    have hl : listEdges [R2.snd, 8, 6] = listEdges [3, 8, 6] := congrArg (fun z => listEdges [z, 8, 6]) hR2.2
    dsimp only [Q2]; rw [extendPre1Suf_edgeSet, hs, hl]; simp only [e2, listEdges, List.mem_cons, List.not_mem_nil, or_false]; tauto
  have hQ3e : ∀ e, e ∈ Q3.walk.toSubgraph.edgeSet ↔ e ∈ R3.walk.toSubgraph.edgeSet ∨ e ∈ e3 := fun e => by
    have hs : s(8, R3.fst) = s(8, 4) := congrArg (s(8, ·)) hR3.1
    have hl : listEdges [R3.snd, 6, 7] = listEdges [5, 6, 7] := congrArg (fun z => listEdges [z, 6, 7]) hR3.2
    dsimp only [Q3]; rw [extendPre1Suf_edgeSet, hs, hl]; simp only [e3, listEdges, List.mem_cons, List.not_mem_nil, or_false]; tauto
  have hQ4e : ∀ e, e ∈ Q4.walk.toSubgraph.edgeSet ↔ e ∈ e4 := fun e => by
    rw [Walk.mem_edges_toSubgraph, pieceOfList_edges]
  have hQ5e : ∀ e, e ∈ Q5.walk.toSubgraph.edgeSet ↔ e ∈ e5 := fun e => by
    rw [Walk.mem_edges_toSubgraph, pieceOfList_edges]
  -- Helper: any vertex in an edge of a walk lies in the walk's support!
  have hmem_supp_of_edge : ∀ (R : PathPiece G) (e : Sym2 (Fin 9)), e ∈ R.walk.toSubgraph.edgeSet →
      ∀ x : Fin 9, x ∈ e → x ∈ R.walk.support := by
    intro R e he x hx
    induction e using Sym2.ind with | _ a b =>
    have he' := (Walk.mem_edges_toSubgraph _).mp he
    rcases Sym2.mem_iff.mp hx with rfl | rfl
    · exact Walk.fst_mem_support_of_mem_edges R.walk he'
    · exact Walk.snd_mem_support_of_mem_edges R.walk he'
  have hR_disj_list : ∀ (R : PathPiece G), (∀ x ∈ ([6, 7, 8] : List (Fin 9)), x ∉ R.walk.support) →
      ∀ (es : List (Sym2 (Fin 9))),
        es.all (fun e => decide ((6 : Fin 9) ∈ e) || decide ((7 : Fin 9) ∈ e) || decide ((8 : Fin 9) ∈ e)) = true →
        ∀ e, e ∈ R.walk.toSubgraph.edgeSet → e ∉ es := by
    intro R hav es hchk e heR hees
    have h1 := List.all_eq_true.mp hchk e hees
    simp only [Bool.or_eq_true, decide_eq_true_eq] at h1
    rcases h1 with (h6' | h7') | h8'
    · exact hav 6 (by decide) (hmem_supp_of_edge R e heR 6 h6')
    · exact hav 7 (by decide) (hmem_supp_of_edge R e heR 7 h7')
    · exact hav 8 (by decide) (hmem_supp_of_edge R e heR 8 h8')
  have hdisj_RR : ∀ (A B : PathPiece G) (RA RB : PathPiece G) (esA esB : List (Sym2 (Fin 9))),
      (∀ e, e ∈ A.walk.toSubgraph.edgeSet ↔ e ∈ RA.walk.toSubgraph.edgeSet ∨ e ∈ esA) →
      (∀ e, e ∈ B.walk.toSubgraph.edgeSet ↔ e ∈ RB.walk.toSubgraph.edgeSet ∨ e ∈ esB) →
      Disjoint RA.walk.toSubgraph.edgeSet RB.walk.toSubgraph.edgeSet →
      (∀ x ∈ ([6, 7, 8] : List (Fin 9)), x ∉ RA.walk.support) →
      (∀ x ∈ ([6, 7, 8] : List (Fin 9)), x ∉ RB.walk.support) →
      esA.all (fun e => decide ((6 : Fin 9) ∈ e) || decide ((7 : Fin 9) ∈ e) || decide ((8 : Fin 9) ∈ e)) = true →
      esB.all (fun e => decide ((6 : Fin 9) ∈ e) || decide ((7 : Fin 9) ∈ e) || decide ((8 : Fin 9) ∈ e)) = true →
      esA.all (fun e => !decide (e ∈ esB)) = true →
      Disjoint A.walk.toSubgraph.edgeSet B.walk.toSubgraph.edgeSet := by
    intro A B RA RB esA esB hA hB hd havA havB hchkA hchkB hdes
    rw [Set.disjoint_left]; intro e heA heB
    rw [hA] at heA; rw [hB] at heB
    rcases heA with h1 | h1 <;> rcases heB with h2 | h2
    · exact Set.disjoint_left.mp hd h1 h2
    · exact hR_disj_list RA havA esB hchkB e h1 h2
    · exact hR_disj_list RB havB esA hchkA e h2 h1
    · have hc := List.all_eq_true.mp hdes e h1
      simp only [Bool.not_eq_true', decide_eq_false_iff_not] at hc; exact hc h2
  have hdisj_RL : ∀ (A B : PathPiece G) (RA : PathPiece G) (esA esB : List (Sym2 (Fin 9))),
      (∀ e, e ∈ A.walk.toSubgraph.edgeSet ↔ e ∈ RA.walk.toSubgraph.edgeSet ∨ e ∈ esA) →
      (∀ e, e ∈ B.walk.toSubgraph.edgeSet ↔ e ∈ esB) →
      (∀ x ∈ ([6, 7, 8] : List (Fin 9)), x ∉ RA.walk.support) →
      esB.all (fun e => decide ((6 : Fin 9) ∈ e) || decide ((7 : Fin 9) ∈ e) || decide ((8 : Fin 9) ∈ e)) = true →
      esA.all (fun e => !decide (e ∈ esB)) = true →
      Disjoint A.walk.toSubgraph.edgeSet B.walk.toSubgraph.edgeSet := by
    intro A B RA esA esB hA hB havA hchkB hdes
    rw [Set.disjoint_left]; intro e heA heB
    rw [hA] at heA; rw [hB] at heB
    rcases heA with h1 | h1
    · exact hR_disj_list RA havA esB hchkB e h1 heB
    · have hc := List.all_eq_true.mp hdes e h1
      simp only [Bool.not_eq_true', decide_eq_false_iff_not] at hc; exact hc heB
  let L : List (PathPiece G) := [Q1, Q2, Q3, Q4, Q5]
  have hpd : PairwiseEdgeDisj L := by
    simp only [L, PairwiseEdgeDisj, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false]
    refine ⟨?_, ?_, ?_, ?_, ?_, List.Pairwise.nil⟩
    · rintro Q (rfl | rfl | rfl | rfl)
      · exact hdisj_RR Q1 Q2 R1 R2 e1 e2 hQ1e hQ2e hd12 hav1 hav2 (by decide) (by decide) (by decide)
      · exact hdisj_RR Q1 Q3 R1 R3 e1 e3 hQ1e hQ3e hd13 hav1 hav3 (by decide) (by decide) (by decide)
      · exact hdisj_RL Q1 Q4 R1 e1 e4 hQ1e hQ4e hav1 (by decide) (by decide)
      · exact hdisj_RL Q1 Q5 R1 e1 e5 hQ1e hQ5e hav1 (by decide) (by decide)
    · rintro Q (rfl | rfl | rfl)
      · exact hdisj_RR Q2 Q3 R2 R3 e2 e3 hQ2e hQ3e hd23 hav2 hav3 (by decide) (by decide) (by decide)
      · exact hdisj_RL Q2 Q4 R2 e2 e4 hQ2e hQ4e hav2 (by decide) (by decide)
      · exact hdisj_RL Q2 Q5 R2 e2 e5 hQ2e hQ5e hav2 (by decide) (by decide)
    · rintro Q (rfl | rfl)
      · exact hdisj_RL Q3 Q4 R3 e3 e4 hQ3e hQ4e hav3 (by decide) (by decide)
      · exact hdisj_RL Q3 Q5 R3 e3 e5 hQ3e hQ5e hav3 (by decide) (by decide)
    · rintro Q rfl
      rw [Set.disjoint_left]; intro e h4 h5
      rw [hQ4e] at h4; rw [hQ5e] at h5
      have hc := List.all_eq_true.mp (by decide : e4.all (fun e => !decide (e ∈ e5)) = true) e h4
      simp only [Bool.not_eq_true', decide_eq_false_iff_not] at hc; exact hc h5
    · intro _ h; exact h.elim
  have hu : edgeUnion L = G.edgeSet := by
    ext e; constructor
    · intro he
      rcases Set.mem_iUnion₂.mp he with ⟨P, _, hP⟩
      exact P.walk.edges_subset_edgeSet ((Walk.mem_edges_toSubgraph _).mp hP)
    · intro he
      by_cases h678 : (6 : Fin 9) ∈ e ∨ (7 : Fin 9) ∈ e ∨ (8 : Fin 9) ∈ e
      · induction e using Sym2.ind with | _ a b =>
        have hne : a ≠ b := he.ne
        have hcov21 : ∀ a b : Fin 9, a ≠ b →
            ((6 : Fin 9) ∈ s(a, b) ∨ (7 : Fin 9) ∈ s(a, b) ∨ (8 : Fin 9) ∈ s(a, b)) →
            s(a, b) ∈ e1 ∨ s(a, b) ∈ e2 ∨ s(a, b) ∈ e3 ∨ s(a, b) ∈ e4 ∨ s(a, b) ∈ e5 := by decide
        rcases hcov21 a b hne h678 with h | h | h | h | h
        · exact Set.mem_iUnion₂.mpr ⟨Q1, by simp [L], (hQ1e _).mpr (Or.inr h)⟩
        · exact Set.mem_iUnion₂.mpr ⟨Q2, by simp [L], (hQ2e _).mpr (Or.inr h)⟩
        · exact Set.mem_iUnion₂.mpr ⟨Q3, by simp [L], (hQ3e _).mpr (Or.inr h)⟩
        · exact Set.mem_iUnion₂.mpr ⟨Q4, by simp [L], (hQ4e _).mpr h⟩
        · exact Set.mem_iUnion₂.mpr ⟨Q5, by simp [L], (hQ5e _).mpr h⟩
      · push Not at h678
        rcases hcov e he h678.1 h678.2.1 h678.2.2 with h | h | h
        · exact Set.mem_iUnion₂.mpr ⟨Q1, by simp [L], (hQ1e _).mpr (Or.inl h)⟩
        · exact Set.mem_iUnion₂.mpr ⟨Q2, by simp [L], (hQ2e _).mpr (Or.inl h)⟩
        · exact Set.mem_iUnion₂.mpr ⟨Q3, by simp [L], (hQ3e _).mpr (Or.inl h)⟩
  have hec : ∀ v : Fin 9, endCount L v = if v = 0 ∨ v = 2 ∨ v = 6 ∨ v = 7 ∨ v = 8 then 2 else 0 := fun v => by
    have h1 : Q1.fst = 6 ∧ Q1.snd = 8 := ⟨rfl, rfl⟩
    have h2 : Q2.fst = 7 ∧ Q2.snd = 6 := ⟨rfl, rfl⟩
    have h3 : Q3.fst = 8 ∧ Q3.snd = 7 := ⟨rfl, rfl⟩
    have h4 : Q4.fst = 0 ∧ Q4.snd = 2 := ⟨rfl, rfl⟩
    have h5 : Q5.fst = 0 ∧ Q5.snd = 2 := ⟨rfl, rfl⟩
    simp only [endCount, L, List.countP_cons, List.countP_nil, h1.1, h1.2, h2.1, h2.2,
      h3.1, h3.2, h4.1, h4.2, h5.1, h5.2]
    fin_cases v <;> decide
  refine ⟨L, ⟨⟨hpd, hu⟩, ?_, ?_⟩, hec⟩
  · intro v hodd; exact absurd (hall_ev v) (Nat.not_even_iff_odd.mpr hodd)
  · intro v _; rw [hec v]; split_ifs <;> simp

/-- **Universal `3-Universal-Vertex` 6-Path Clean Template Avoiding `{5, 7, 8}`:**
Given 3 universal vertices `{6, 7, 8}` and 3 pairwise edge-disjoint base paths `R1(0..1), R2(2..3), R3(4..5)`
avoiding `{6, 7, 8}` that cover all edges not touching `{6, 7, 8}`, builds a 6-path clean decomposition
`L` with `endCount L v = 2` on `{0, 1, 2, 3, 4, 6}` and `0` on `{5, 7, 8}`! -/
private lemma template_3univ_avoid578_fin9 {G : SimpleGraph (Fin 9)} [DecidableRel G.Adj]
    (hall_ev : ∀ v : Fin 9, Even (G.degree v))
    (h6 : ∀ v : Fin 9, v ≠ 6 → G.Adj 6 v)
    (h7 : ∀ v : Fin 9, v ≠ 7 → G.Adj 7 v)
    (h8 : ∀ v : Fin 9, v ≠ 8 → G.Adj 8 v)
    (R1 R2 R3 : PathPiece G)
    (hR1 : R1.fst = 0 ∧ R1.snd = 1) (hR2 : R2.fst = 2 ∧ R2.snd = 3) (hR3 : R3.fst = 4 ∧ R3.snd = 5)
    (hd12 : Disjoint R1.walk.toSubgraph.edgeSet R2.walk.toSubgraph.edgeSet)
    (hd13 : Disjoint R1.walk.toSubgraph.edgeSet R3.walk.toSubgraph.edgeSet)
    (hd23 : Disjoint R2.walk.toSubgraph.edgeSet R3.walk.toSubgraph.edgeSet)
    (hav1 : ∀ x : Fin 9, x ∈ ([6, 7, 8] : List (Fin 9)) → x ∉ R1.walk.support)
    (hav2 : ∀ x : Fin 9, x ∈ ([6, 7, 8] : List (Fin 9)) → x ∉ R2.walk.support)
    (hav3 : ∀ x : Fin 9, x ∈ ([6, 7, 8] : List (Fin 9)) → x ∉ R3.walk.support)
    (hcov : ∀ e ∈ G.edgeSet, (6 : Fin 9) ∉ e → (7 : Fin 9) ∉ e → (8 : Fin 9) ∉ e →
      e ∈ R1.walk.toSubgraph.edgeSet ∨ e ∈ R2.walk.toSubgraph.edgeSet ∨ e ∈ R3.walk.toSubgraph.edgeSet) :
    ∃ L : List (PathPiece G),
      IsCleanDecomp G L ∧
      (∀ v : Fin 9, endCount L v = if v = 5 ∨ v = 7 ∨ v = 8 then 0 else 2) := by
  have hQ_adj : ∀ (es : List (Sym2 (Fin 9))),
      es.all (fun e => !e.IsDiag && (decide ((6 : Fin 9) ∈ e) || decide ((7 : Fin 9) ∈ e) || decide ((8 : Fin 9) ∈ e))) = true →
      ∀ e ∈ es, e ∈ G.edgeSet := by
    intro es hchk e he
    have h1 := List.all_eq_true.mp hchk e he
    induction e using Sym2.ind with | _ a b =>
    simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_true, decide_eq_true_eq,
      decide_eq_false_iff_not, Sym2.mk_isDiag_iff, Sym2.mem_iff] at h1
    rcases h1 with ⟨hne, (h6' | h7') | h8'⟩
    · rcases h6' with rfl | rfl <;> [exact h6 _ (Ne.symm hne); exact (h6 _ hne).symm]
    · rcases h7' with rfl | rfl <;> [exact h7 _ (Ne.symm hne); exact (h7 _ hne).symm]
    · rcases h8' with rfl | rfl <;> [exact h8 _ (Ne.symm hne); exact (h8 _ hne).symm]
  -- Q1 = [6, 8] + R1(0..1) = reverse(appendSuffix(reverse R1, [8, 6]))
  let Q1a := appendSuffixPiece (reversePiece R1) [8, 6] (List.cons_ne_nil _ _) (by decide)
    (fun y hy => by
      rw [reversePiece_support]
      exact hav1 y (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hy ⊢; tauto))
    (by change ∀ e ∈ listEdges (R1.fst :: [8, 6]), e ∈ G.edgeSet; rw [hR1.1]; exact hQ_adj (listEdges [0, 8, 6]) (by decide))
  let Q1 := reversePiece Q1a
  let Q2 := R2
  let Q3 := appendSuffixPiece R3 [7, 6] (List.cons_ne_nil _ _) (by decide)
    (fun y hy => hav3 y (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hy ⊢; tauto))
    (by rw [hR3.2]; exact hQ_adj (listEdges [5, 7, 6]) (by decide))
  let e1 : List (Sym2 (Fin 9)) := [s(0, 8), s(8, 6)]
  let e3 : List (Sym2 (Fin 9)) := [s(5, 7), s(7, 6)]
  let e4 : List (Sym2 (Fin 9)) := listEdges [0, 6, 3, 8, 7, 1]
  let e5 : List (Sym2 (Fin 9)) := listEdges [0, 7, 4, 8, 1, 6, 2]
  let e6 : List (Sym2 (Fin 9)) := listEdges [3, 7, 2, 8, 5, 6, 4]
  let Q4 := pieceOfList (0 : Fin 9) 6 [3, 8, 7, 1] (by decide) (hQ_adj e4 (by decide))
  let Q5 := pieceOfList (0 : Fin 9) 7 [4, 8, 1, 6, 2] (by decide) (hQ_adj e5 (by decide))
  let Q6 := pieceOfList (3 : Fin 9) 7 [2, 8, 5, 6, 4] (by decide) (hQ_adj e6 (by decide))
  have hQ1e : ∀ e, e ∈ Q1.walk.toSubgraph.edgeSet ↔ e ∈ R1.walk.toSubgraph.edgeSet ∨ e ∈ e1 := fun e => by
    dsimp only [Q1, Q1a]
    rw [reversePiece_edgeSet, appendSuffixPiece_edgeSet, reversePiece_edgeSet]
    have hfst : (reversePiece R1).snd = 0 := hR1.1
    rw [hfst]; simp only [e1, listEdges, List.mem_cons, List.not_mem_nil, or_false]
  have hQ3e : ∀ e, e ∈ Q3.walk.toSubgraph.edgeSet ↔ e ∈ R3.walk.toSubgraph.edgeSet ∨ e ∈ e3 := fun e => by
    dsimp only [Q3]; rw [appendSuffixPiece_edgeSet]
    have hl : listEdges [R3.snd, 7, 6] = listEdges [5, 7, 6] := congrArg (fun x => listEdges [x, 7, 6]) hR3.2
    rw [hl]; simp only [e3, listEdges, List.mem_cons, List.not_mem_nil, or_false]
  have hQ4e : ∀ e, e ∈ Q4.walk.toSubgraph.edgeSet ↔ e ∈ e4 := fun e => by
    rw [Walk.mem_edges_toSubgraph, pieceOfList_edges]
  have hQ5e : ∀ e, e ∈ Q5.walk.toSubgraph.edgeSet ↔ e ∈ e5 := fun e => by
    rw [Walk.mem_edges_toSubgraph, pieceOfList_edges]
  have hQ6e : ∀ e, e ∈ Q6.walk.toSubgraph.edgeSet ↔ e ∈ e6 := fun e => by
    rw [Walk.mem_edges_toSubgraph, pieceOfList_edges]
  have hmem_supp_of_edge : ∀ (R : PathPiece G) (e : Sym2 (Fin 9)), e ∈ R.walk.toSubgraph.edgeSet →
      ∀ x : Fin 9, x ∈ e → x ∈ R.walk.support := by
    intro R e he x hx
    induction e using Sym2.ind with | _ a b =>
    have he' := (Walk.mem_edges_toSubgraph _).mp he
    rcases Sym2.mem_iff.mp hx with rfl | rfl
    · exact Walk.fst_mem_support_of_mem_edges R.walk he'
    · exact Walk.snd_mem_support_of_mem_edges R.walk he'
  have hR_disj_list : ∀ (R : PathPiece G), (∀ x ∈ ([6, 7, 8] : List (Fin 9)), x ∉ R.walk.support) →
      ∀ (es : List (Sym2 (Fin 9))),
        es.all (fun e => decide ((6 : Fin 9) ∈ e) || decide ((7 : Fin 9) ∈ e) || decide ((8 : Fin 9) ∈ e)) = true →
        ∀ e, e ∈ R.walk.toSubgraph.edgeSet → e ∉ es := by
    intro R hav es hchk e heR hees
    have h1 := List.all_eq_true.mp hchk e hees
    simp only [Bool.or_eq_true, decide_eq_true_eq] at h1
    rcases h1 with (h6' | h7') | h8'
    · exact hav 6 (by decide) (hmem_supp_of_edge R e heR 6 h6')
    · exact hav 7 (by decide) (hmem_supp_of_edge R e heR 7 h7')
    · exact hav 8 (by decide) (hmem_supp_of_edge R e heR 8 h8')
  have hdisj_RR : ∀ (A B : PathPiece G) (RA RB : PathPiece G) (esA esB : List (Sym2 (Fin 9))),
      (∀ e, e ∈ A.walk.toSubgraph.edgeSet ↔ e ∈ RA.walk.toSubgraph.edgeSet ∨ e ∈ esA) →
      (∀ e, e ∈ B.walk.toSubgraph.edgeSet ↔ e ∈ RB.walk.toSubgraph.edgeSet ∨ e ∈ esB) →
      Disjoint RA.walk.toSubgraph.edgeSet RB.walk.toSubgraph.edgeSet →
      (∀ x ∈ ([6, 7, 8] : List (Fin 9)), x ∉ RA.walk.support) →
      (∀ x ∈ ([6, 7, 8] : List (Fin 9)), x ∉ RB.walk.support) →
      esA.all (fun e => decide ((6 : Fin 9) ∈ e) || decide ((7 : Fin 9) ∈ e) || decide ((8 : Fin 9) ∈ e)) = true →
      esB.all (fun e => decide ((6 : Fin 9) ∈ e) || decide ((7 : Fin 9) ∈ e) || decide ((8 : Fin 9) ∈ e)) = true →
      esA.all (fun e => !decide (e ∈ esB)) = true →
      Disjoint A.walk.toSubgraph.edgeSet B.walk.toSubgraph.edgeSet := by
    intro A B RA RB esA esB hA hB hd havA havB hchkA hchkB hdes
    rw [Set.disjoint_left]; intro e heA heB
    rw [hA] at heA; rw [hB] at heB
    rcases heA with h1 | h1 <;> rcases heB with h2 | h2
    · exact Set.disjoint_left.mp hd h1 h2
    · exact hR_disj_list RA havA esB hchkB e h1 h2
    · exact hR_disj_list RB havB esA hchkA e h2 h1
    · have hc := List.all_eq_true.mp hdes e h1
      simp only [Bool.not_eq_true', decide_eq_false_iff_not] at hc; exact hc h2
  have hdisj_RL : ∀ (A B : PathPiece G) (RA : PathPiece G) (esA esB : List (Sym2 (Fin 9))),
      (∀ e, e ∈ A.walk.toSubgraph.edgeSet ↔ e ∈ RA.walk.toSubgraph.edgeSet ∨ e ∈ esA) →
      (∀ e, e ∈ B.walk.toSubgraph.edgeSet ↔ e ∈ esB) →
      (∀ x ∈ ([6, 7, 8] : List (Fin 9)), x ∉ RA.walk.support) →
      esB.all (fun e => decide ((6 : Fin 9) ∈ e) || decide ((7 : Fin 9) ∈ e) || decide ((8 : Fin 9) ∈ e)) = true →
      esA.all (fun e => !decide (e ∈ esB)) = true →
      Disjoint A.walk.toSubgraph.edgeSet B.walk.toSubgraph.edgeSet := by
    intro A B RA esA esB hA hB havA hchkB hdes
    rw [Set.disjoint_left]; intro e heA heB
    rw [hA] at heA; rw [hB] at heB
    rcases heA with h1 | h1
    · exact hR_disj_list RA havA esB hchkB e h1 heB
    · have hc := List.all_eq_true.mp hdes e h1
      simp only [Bool.not_eq_true', decide_eq_false_iff_not] at hc; exact hc heB
  have hdisj_LL : ∀ (A B : PathPiece G) (esA esB : List (Sym2 (Fin 9))),
      (∀ e, e ∈ A.walk.toSubgraph.edgeSet ↔ e ∈ esA) →
      (∀ e, e ∈ B.walk.toSubgraph.edgeSet ↔ e ∈ esB) →
      esA.all (fun e => !decide (e ∈ esB)) = true →
      Disjoint A.walk.toSubgraph.edgeSet B.walk.toSubgraph.edgeSet := by
    intro A B esA esB hA hB hdes
    rw [Set.disjoint_left]; intro e heA heB
    rw [hA] at heA; rw [hB] at heB
    have hc := List.all_eq_true.mp hdes e heA
    simp only [Bool.not_eq_true', decide_eq_false_iff_not] at hc; exact hc heB
  have hQ2e : ∀ e, e ∈ Q2.walk.toSubgraph.edgeSet ↔ e ∈ R2.walk.toSubgraph.edgeSet ∨ e ∈ ([] : List (Sym2 (Fin 9))) :=
    fun e => by simp [Q2]
  let L : List (PathPiece G) := [Q1, Q2, Q3, Q4, Q5, Q6]
  have hpd : PairwiseEdgeDisj L := by
    simp only [L, PairwiseEdgeDisj, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, List.Pairwise.nil⟩
    · rintro Q (h | rfl | rfl | rfl | rfl)
      · rw [h]; exact hdisj_RR Q1 Q2 R1 R2 e1 [] hQ1e hQ2e hd12 hav1 hav2 (by decide) (by decide) (by decide)
      · exact hdisj_RR Q1 Q3 R1 R3 e1 e3 hQ1e hQ3e hd13 hav1 hav3 (by decide) (by decide) (by decide)
      · exact hdisj_RL Q1 Q4 R1 e1 e4 hQ1e hQ4e hav1 (by decide) (by decide)
      · exact hdisj_RL Q1 Q5 R1 e1 e5 hQ1e hQ5e hav1 (by decide) (by decide)
      · exact hdisj_RL Q1 Q6 R1 e1 e6 hQ1e hQ6e hav1 (by decide) (by decide)
    · rintro Q (rfl | rfl | rfl | rfl)
      · exact hdisj_RR Q2 Q3 R2 R3 [] e3 hQ2e hQ3e hd23 hav2 hav3 (by decide) (by decide) (by decide)
      · exact hdisj_RL Q2 Q4 R2 [] e4 hQ2e hQ4e hav2 (by decide) (by decide)
      · exact hdisj_RL Q2 Q5 R2 [] e5 hQ2e hQ5e hav2 (by decide) (by decide)
      · exact hdisj_RL Q2 Q6 R2 [] e6 hQ2e hQ6e hav2 (by decide) (by decide)
    · rintro Q (rfl | rfl | rfl)
      · exact hdisj_RL Q3 Q4 R3 e3 e4 hQ3e hQ4e hav3 (by decide) (by decide)
      · exact hdisj_RL Q3 Q5 R3 e3 e5 hQ3e hQ5e hav3 (by decide) (by decide)
      · exact hdisj_RL Q3 Q6 R3 e3 e6 hQ3e hQ6e hav3 (by decide) (by decide)
    · rintro Q (rfl | rfl)
      · exact hdisj_LL Q4 Q5 e4 e5 hQ4e hQ5e (by decide)
      · exact hdisj_LL Q4 Q6 e4 e6 hQ4e hQ6e (by decide)
    · rintro Q rfl
      exact hdisj_LL Q5 Q6 e5 e6 hQ5e hQ6e (by decide)
    · intro _ h; exact h.elim
  have hu : edgeUnion L = G.edgeSet := by
    ext e; constructor
    · intro he
      rcases Set.mem_iUnion₂.mp he with ⟨P, _, hP⟩
      exact P.walk.edges_subset_edgeSet ((Walk.mem_edges_toSubgraph _).mp hP)
    · intro he
      by_cases h678 : (6 : Fin 9) ∈ e ∨ (7 : Fin 9) ∈ e ∨ (8 : Fin 9) ∈ e
      · induction e using Sym2.ind with | _ a b =>
        have hne : a ≠ b := he.ne
        have hcov21 : ∀ a b : Fin 9, a ≠ b →
            ((6 : Fin 9) ∈ s(a, b) ∨ (7 : Fin 9) ∈ s(a, b) ∨ (8 : Fin 9) ∈ s(a, b)) →
            s(a, b) ∈ e1 ∨ s(a, b) ∈ e3 ∨ s(a, b) ∈ e4 ∨ s(a, b) ∈ e5 ∨ s(a, b) ∈ e6 := by decide
        rcases hcov21 a b hne h678 with h | h | h | h | h
        · exact Set.mem_iUnion₂.mpr ⟨Q1, by simp [L], (hQ1e _).mpr (Or.inr h)⟩
        · exact Set.mem_iUnion₂.mpr ⟨Q3, by simp [L], (hQ3e _).mpr (Or.inr h)⟩
        · exact Set.mem_iUnion₂.mpr ⟨Q4, by simp [L], (hQ4e _).mpr h⟩
        · exact Set.mem_iUnion₂.mpr ⟨Q5, by simp [L], (hQ5e _).mpr h⟩
        · exact Set.mem_iUnion₂.mpr ⟨Q6, by simp [L], (hQ6e _).mpr h⟩
      · push Not at h678
        rcases hcov e he h678.1 h678.2.1 h678.2.2 with h | h | h
        · exact Set.mem_iUnion₂.mpr ⟨Q1, by simp [L], (hQ1e _).mpr (Or.inl h)⟩
        · exact Set.mem_iUnion₂.mpr ⟨Q2, by simp [L], h⟩
        · exact Set.mem_iUnion₂.mpr ⟨Q3, by simp [L], (hQ3e _).mpr (Or.inl h)⟩
  have hec : ∀ v : Fin 9, endCount L v = if v = 5 ∨ v = 7 ∨ v = 8 then 0 else 2 := fun v => by
    have h1 : Q1.fst = 6 ∧ Q1.snd = 1 := ⟨rfl, hR1.2⟩
    have h2 : Q2.fst = 2 ∧ Q2.snd = 3 := hR2
    have h3 : Q3.fst = 4 ∧ Q3.snd = 6 := ⟨hR3.1, rfl⟩
    have h4 : Q4.fst = 0 ∧ Q4.snd = 1 := ⟨rfl, rfl⟩
    have h5 : Q5.fst = 0 ∧ Q5.snd = 2 := ⟨rfl, rfl⟩
    have h6' : Q6.fst = 3 ∧ Q6.snd = 4 := ⟨rfl, rfl⟩
    simp only [endCount, L, List.countP_cons, List.countP_nil, h1.1, h1.2, h2.1, h2.2,
      h3.1, h3.2, h4.1, h4.2, h5.1, h5.2, h6'.1, h6'.2]
    fin_cases v <;> decide
  refine ⟨L, ⟨⟨hpd, hu⟩, ?_, ?_⟩, hec⟩
  · intro v hodd; exact absurd (hall_ev v) (Nat.not_even_iff_odd.mpr hodd)
  · intro v _; rw [hec v]; split_ifs <;> simp

/-- **Unconditional `HalfCleanAt B B₀` with 3 Universal Vertices (`u₁ ∉ B₀`):**
Works for EVERY `B₀ : Finset W` (including `|B₀| = 0, 1, 2, 3, ..., 8`!) by combining
`template_3univ_allEven_fin9` (`S = {0, 2, 6, 7, 8}`) and `template_3univ_avoid578_fin9` (`S = {0, 1, 2, 3, 4, 6}`)! -/
private lemma halfCleanAt_of_three_univ_one_notB0 {W : Type*} [Fintype W] [DecidableEq W]
    {B : SimpleGraph W} [DecidableRel B.Adj]
    (hcard : Fintype.card W = 9)
    (hall_ev : ∀ v : W, Even (B.degree v))
    {u₁ u₂ u₃ : W} (h12 : u₁ ≠ u₂) (h13 : u₁ ≠ u₃) (h23 : u₂ ≠ u₃)
    (hu₁ : B.degree u₁ = 8) (hu₂ : B.degree u₂ = 8) (hu₃ : B.degree u₃ = 8)
    (B₀ : Finset W) (hu1_notB0 : u₁ ∉ B₀) :
    ∃ L : List (PathPiece B),
      IsCleanDecomp B L ∧ 2 * (B₀ ∩ evenSupport B L).card ≤ B₀.card := by
  have hadj_univ : ∀ u : W, B.degree u = 8 → ∀ w : W, w ≠ u → B.Adj u w := by
    intro u hdu w hwu
    have hsub : B.neighborFinset u ⊆ Finset.univ.erase u := fun z hz =>
      Finset.mem_erase.mpr ⟨((mem_neighborFinset B u z).mp hz).ne.symm, Finset.mem_univ _⟩
    have heq := Finset.eq_of_subset_of_card_le hsub (by
      rw [Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, hcard,
        B.card_neighborFinset_eq_degree, hdu])
    exact (mem_neighborFinset B u w).mp (heq ▸ Finset.mem_erase.mpr ⟨hwu, Finset.mem_univ _⟩)
  let S6 : Set W := {x : W | x ≠ u₁ ∧ x ≠ u₂ ∧ x ≠ u₃}
  let G6 : SimpleGraph S6 := B.induce S6
  have hS6_card : Fintype.card S6 = 6 := by
    have heq : (Finset.univ.filter (fun x : W => x ≠ u₁ ∧ x ≠ u₂ ∧ x ≠ u₃)) =
        ((Finset.univ.erase u₁).erase u₂).erase u₃ := by
      ext x; simp [Finset.mem_erase, and_assoc, and_comm]
    rw [Fintype.card_of_subtype (Finset.univ.filter (fun x : W => x ≠ u₁ ∧ x ≠ u₂ ∧ x ≠ u₃)) (by intro x; simp [S6])]
    rw [heq, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨h23.symm, Finset.mem_erase.mpr ⟨h13.symm, Finset.mem_univ _⟩⟩),
      Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨h12.symm, Finset.mem_univ _⟩),
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hcard]
  have hG6_odd : ∀ x : S6, Odd (G6.degree x) := fun x => by
    have hdeg_add : G6.degree x + 3 = B.degree x.1 := by
      have h1 : B.neighborFinset x.1 =
          (G6.neighborFinset x).map ⟨Subtype.val, Subtype.val_injective⟩ ∪ {u₁, u₂, u₃} := by
        ext w; simp only [Finset.mem_union, Finset.mem_map, Function.Embedding.coeFn_mk,
          Finset.mem_insert, Finset.mem_singleton, mem_neighborFinset]
        constructor
        · intro hadj
          by_cases h1 : w = u₁
          · exact Or.inr (Or.inl h1)
          · by_cases h2 : w = u₂
            · exact Or.inr (Or.inr (Or.inl h2))
            · by_cases h3 : w = u₃
              · exact Or.inr (Or.inr (Or.inr h3))
              · exact Or.inl ⟨⟨w, ⟨h1, h2, h3⟩⟩, hadj, rfl⟩
        · rintro (⟨⟨z, hz⟩, hadj, rfl⟩ | h1 | h2 | h3)
          · exact hadj
          · rw [h1]; exact (hadj_univ u₁ hu₁ x.1 x.2.1).symm
          · rw [h2]; exact (hadj_univ u₂ hu₂ x.1 x.2.2.1).symm
          · rw [h3]; exact (hadj_univ u₃ hu₃ x.1 x.2.2.2).symm
      have hdisj : Disjoint ((G6.neighborFinset x).map ⟨Subtype.val, Subtype.val_injective⟩) ({u₁, u₂, u₃} : Finset W) := by
        rw [Finset.disjoint_left]; intro w hw1 hw2
        rcases Finset.mem_map.mp hw1 with ⟨⟨z, hz⟩, _, rfl⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw2
        rcases hw2 with h1 | h2 | h3
        · exact hz.1 h1
        · exact hz.2.1 h2
        · exact hz.2.2 h3
      have hcard3 : ({u₁, u₂, u₃} : Finset W).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [h12, h13]), Finset.card_insert_of_notMem (by simp [h23]), Finset.card_singleton]
      rw [← B.card_neighborFinset_eq_degree, h1, Finset.card_union_of_disjoint hdisj,
        Finset.card_map, G6.card_neighborFinset_eq_degree, hcard3]
    rcases hall_ev x.1 with ⟨k, hk⟩
    exact ⟨k - 2, by omega⟩
  obtain ⟨L6, ⟨hL6_pd, hL6_u⟩, hL6_len, hL6_ec⟩ := Erdos583.C6AllOdd.lovasz_all_odd_list G6 hG6_odd
  rw [hS6_card] at hL6_len
  rcases L6 with _ | ⟨P1, _ | ⟨P2, _ | ⟨P3, _ | _⟩⟩⟩ <;> simp at hL6_len
  -- Helper: any 3 pieces (A1, A2, A3) with pairwise edge-disjoint union = G6 and 6 distinct endpoints lift via BOTH templates!
  have hbuild : ∀ (A1 A2 A3 : PathPiece G6),
      PairwiseEdgeDisj [A1, A2, A3] →
      edgeUnion [A1, A2, A3] = G6.edgeSet →
      [A1.fst.1, A1.snd.1, A2.fst.1, A2.snd.1, A3.fst.1, A3.snd.1].Nodup →
      (∃ L : List (PathPiece B), IsCleanDecomp B L ∧
        evenSupport B L ⊆ {A1.fst.1, A2.fst.1, u₁, u₂, u₃}) ∧
      (∃ L : List (PathPiece B), IsCleanDecomp B L ∧
        ∀ v : W, v ∈ evenSupport B L → v ≠ A3.snd.1 ∧ v ≠ u₂ ∧ v ≠ u₃) := by
    intro A1 A2 A3 hpdA huA hnd6
    have hnd9 : [A1.fst.1, A1.snd.1, A2.fst.1, A2.snd.1, A3.fst.1, A3.snd.1, u₁, u₂, u₃].Nodup := by
      change ([A1.fst.1, A1.snd.1, A2.fst.1, A2.snd.1, A3.fst.1, A3.snd.1] ++ [u₁, u₂, u₃]).Nodup
      rw [List.nodup_append]
      refine ⟨hnd6, by simp [h12, h13, h23], ?_⟩
      intro x hx y hy hxy; subst hxy
      have hxS : x ∈ S6 := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
        · exact A1.fst.2
        · exact A1.snd.2
        · exact A2.fst.2
        · exact A2.snd.2
        · exact A3.fst.2
        · exact A3.snd.2
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl | rfl
      · exact hxS.1 rfl
      · exact hxS.2.1 rfl
      · exact hxS.2.2 rfl
    let eqv : Fin 9 ≃ W :=
      fin9EquivOfList hcard [A1.fst.1, A1.snd.1, A2.fst.1, A2.snd.1, A3.fst.1, A3.snd.1, u₁, u₂, u₃] rfl hnd9
    let Gf : SimpleGraph (Fin 9) := B.comap eqv
    have hdeg_f : ∀ i : Fin 9, Gf.degree i = B.degree (eqv i) := fun i => by
      rw [← Gf.card_neighborFinset_eq_degree, ← B.card_neighborFinset_eq_degree]
      refine Finset.card_bij (fun j _ => eqv j)
        (fun j hj => (mem_neighborFinset B (eqv i) (eqv j)).mpr ((mem_neighborFinset Gf i j).mp hj))
        (fun _ _ _ _ h => eqv.injective h)
        (fun w hw => ⟨eqv.symm w, (mem_neighborFinset Gf i (eqv.symm w)).mpr
          (by change B.Adj (eqv i) (eqv (eqv.symm w)); rw [eqv.apply_symm_apply]; exact (mem_neighborFinset B (eqv i) w).mp hw),
          eqv.apply_symm_apply w⟩)
    have hall_ev_f : ∀ i : Fin 9, Even (Gf.degree i) := fun i => by rw [hdeg_f]; exact hall_ev (eqv i)
    have heqv6 : eqv 6 = u₁ := rfl
    have heqv7 : eqv 7 = u₂ := rfl
    have heqv8 : eqv 8 = u₃ := rfl
    have h6f : ∀ v : Fin 9, v ≠ 6 → Gf.Adj 6 v := fun v hv => by
      change B.Adj (eqv 6) (eqv v); rw [heqv6]
      exact hadj_univ u₁ hu₁ (eqv v) (fun h => hv (eqv.injective (h.trans heqv6.symm)))
    have h7f : ∀ v : Fin 9, v ≠ 7 → Gf.Adj 7 v := fun v hv => by
      change B.Adj (eqv 7) (eqv v); rw [heqv7]
      exact hadj_univ u₂ hu₂ (eqv v) (fun h => hv (eqv.injective (h.trans heqv7.symm)))
    have h8f : ∀ v : Fin 9, v ≠ 8 → Gf.Adj 8 v := fun v hv => by
      change B.Adj (eqv 8) (eqv v); rw [heqv8]
      exact hadj_univ u₃ hu₃ (eqv v) (fun h => hv (eqv.injective (h.trans heqv8.symm)))
    let emb6 : G6 →g Gf :=
      { toFun := fun x => eqv.symm x.1
        map_rel' := fun {a b} hab => by
          change B.Adj (eqv (eqv.symm a.1)) (eqv (eqv.symm b.1))
          rw [eqv.apply_symm_apply, eqv.apply_symm_apply]; exact hab }
    have hemb6_inj : Function.Injective emb6 := fun a b h => Subtype.ext (eqv.symm.injective h)
    let R1 : PathPiece Gf := A1.map emb6 hemb6_inj
    let R2 : PathPiece Gf := A2.map emb6 hemb6_inj
    let R3 : PathPiece Gf := A3.map emb6 hemb6_inj
    have hR1 : R1.fst = 0 ∧ R1.snd = 1 :=
      ⟨eqv.injective (by change eqv (eqv.symm A1.fst.1) = eqv 0; rw [eqv.apply_symm_apply]; rfl),
       eqv.injective (by change eqv (eqv.symm A1.snd.1) = eqv 1; rw [eqv.apply_symm_apply]; rfl)⟩
    have hR2 : R2.fst = 2 ∧ R2.snd = 3 :=
      ⟨eqv.injective (by change eqv (eqv.symm A2.fst.1) = eqv 2; rw [eqv.apply_symm_apply]; rfl),
       eqv.injective (by change eqv (eqv.symm A2.snd.1) = eqv 3; rw [eqv.apply_symm_apply]; rfl)⟩
    have hR3 : R3.fst = 4 ∧ R3.snd = 5 :=
      ⟨eqv.injective (by change eqv (eqv.symm A3.fst.1) = eqv 4; rw [eqv.apply_symm_apply]; rfl),
       eqv.injective (by change eqv (eqv.symm A3.snd.1) = eqv 5; rw [eqv.apply_symm_apply]; rfl)⟩
    have hpdR : PairwiseEdgeDisj [R1, R2, R3] := hpdA.map emb6 hemb6_inj
    simp only [PairwiseEdgeDisj, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false] at hpdR
    have hd12 : Disjoint R1.walk.toSubgraph.edgeSet R2.walk.toSubgraph.edgeSet := hpdR.1 R2 (Or.inl rfl)
    have hd13 : Disjoint R1.walk.toSubgraph.edgeSet R3.walk.toSubgraph.edgeSet := hpdR.1 R3 (Or.inr rfl)
    have hd23 : Disjoint R2.walk.toSubgraph.edgeSet R3.walk.toSubgraph.edgeSet := hpdR.2.1 R3 rfl
    have hav_any : ∀ (A : PathPiece G6) (x : Fin 9), x ∈ ([6, 7, 8] : List (Fin 9)) →
        x ∉ (A.map emb6 hemb6_inj).walk.support := by
      intro A x hx hmem
      have h1 : x ∈ A.walk.support.map emb6 := by simpa [PathPiece.map] using hmem
      rcases List.mem_map.mp h1 with ⟨y, _, hyx⟩
      have hye : y.1 = eqv x := by rw [← hyx]; exact (eqv.apply_symm_apply y.1).symm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact y.2.1 (hye.trans heqv6)
      · exact y.2.2.1 (hye.trans heqv7)
      · exact y.2.2.2 (hye.trans heqv8)
    have hcovR : ∀ e ∈ Gf.edgeSet, (6 : Fin 9) ∉ e → (7 : Fin 9) ∉ e → (8 : Fin 9) ∉ e →
        e ∈ R1.walk.toSubgraph.edgeSet ∨ e ∈ R2.walk.toSubgraph.edgeSet ∨ e ∈ R3.walk.toSubgraph.edgeSet := by
      intro e he h6n h7n h8n
      induction e using Sym2.ind with | _ a b =>
      have haS : eqv a ∈ S6 := ⟨fun h => h6n (by simp [eqv.injective (h.trans heqv6.symm)]),
        fun h => h7n (by simp [eqv.injective (h.trans heqv7.symm)]),
        fun h => h8n (by simp [eqv.injective (h.trans heqv8.symm)])⟩
      have hbS : eqv b ∈ S6 := ⟨fun h => h6n (by simp [eqv.injective (h.trans heqv6.symm)]),
        fun h => h7n (by simp [eqv.injective (h.trans heqv7.symm)]),
        fun h => h8n (by simp [eqv.injective (h.trans heqv8.symm)])⟩
      have he6 : s(⟨eqv a, haS⟩, ⟨eqv b, hbS⟩) ∈ G6.edgeSet := he
      rw [← huA] at he6
      have hmap_u : edgeUnion [R1, R2, R3] = (Sym2.map emb6) '' edgeUnion [A1, A2, A3] :=
        edgeUnion_map emb6 hemb6_inj [A1, A2, A3]
      have hmem_u : s(a, b) ∈ edgeUnion [R1, R2, R3] := by
        rw [hmap_u]
        exact ⟨s(⟨eqv a, haS⟩, ⟨eqv b, hbS⟩), he6, by simp [emb6]⟩
      rcases Set.mem_iUnion₂.mp hmem_u with ⟨Q, hQ, heQ⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hQ
      rcases hQ with rfl | rfl | rfl
      · exact Or.inl heQ
      · exact Or.inr (Or.inl heQ)
      · exact Or.inr (Or.inr heQ)
    constructor
    · obtain ⟨Lf, hclf, hecf⟩ := template_3univ_allEven_fin9 hall_ev_f h6f h7f h8f R1 R2 R3
        hR1 hR2 hR3 hd12 hd13 hd23 (hav_any A1) (hav_any A2) (hav_any A3) hcovR
      obtain ⟨L, hcl, hec⟩ := lift_clean_comap eqv Lf hclf
      refine ⟨L, hcl, fun w hw => ?_⟩
      have h2 := (mem_evenSupport.mp hw).2
      have h2f : endCount Lf (eqv.symm w) = 2 := by
        rw [← hec (eqv.symm w), eqv.apply_symm_apply]; exact h2
      rw [hecf] at h2f
      have hcases : eqv.symm w = 0 ∨ eqv.symm w = 2 ∨ eqv.symm w = 6 ∨ eqv.symm w = 7 ∨ eqv.symm w = 8 := by
        by_contra hc; simp [hc] at h2f
      rcases hcases with h | h | h | h | h <;>
        [have := congrArg eqv h; have := congrArg eqv h; have := congrArg eqv h;
         have := congrArg eqv h; have := congrArg eqv h] <;>
        rw [eqv.apply_symm_apply] at this <;> simp [this, eqv, fin9EquivOfList]
    · obtain ⟨Lf, hclf, hecf⟩ := template_3univ_avoid578_fin9 hall_ev_f h6f h7f h8f R1 R2 R3
        hR1 hR2 hR3 hd12 hd13 hd23 (hav_any A1) (hav_any A2) (hav_any A3) hcovR
      obtain ⟨L, hcl, hec⟩ := lift_clean_comap eqv Lf hclf
      refine ⟨L, hcl, fun w hw => ?_⟩
      have h2 := (mem_evenSupport.mp hw).2
      have h2f : endCount Lf (eqv.symm w) = 2 := by
        rw [← hec (eqv.symm w), eqv.apply_symm_apply]; exact h2
      rw [hecf] at h2f
      have hne578 : ¬ (eqv.symm w = 5 ∨ eqv.symm w = 7 ∨ eqv.symm w = 8) := by
        intro hc; simp [hc] at h2f
      refine ⟨fun h => hne578 (Or.inl (eqv.injective (by rw [eqv.apply_symm_apply, h]; rfl))),
        fun h => hne578 (Or.inr (Or.inl (eqv.injective (by rw [eqv.apply_symm_apply, h]; rfl)))),
        fun h => hne578 (Or.inr (Or.inr (eqv.injective (by rw [eqv.apply_symm_apply, h]; rfl))))⟩
  -- Prove the 6 endpoints of [P1, P2, P3] are pairwise distinct!
  have hnd6_P : [P1.fst.1, P1.snd.1, P2.fst.1, P2.snd.1, P3.fst.1, P3.snd.1].Nodup := by
    have hdisj2 : ∀ (x : S6),
        ((x = P1.fst ∨ x = P1.snd) → ¬ (x = P2.fst ∨ x = P2.snd) ∧ ¬ (x = P3.fst ∨ x = P3.snd)) ∧
        ((x = P2.fst ∨ x = P2.snd) → ¬ (x = P3.fst ∨ x = P3.snd)) := by
      intro x
      have h1 := hL6_ec x
      simp only [endCount, List.countP_cons, List.countP_nil, decide_eq_true_eq] at h1
      split_ifs at h1 with c3 c2 c1 <;> (try omega) <;>
        exact ⟨fun h1' => ⟨fun h2' => by tauto, fun h3' => by tauto⟩, fun h2' h3' => by tauto⟩
    have hval : ∀ {a b : S6}, a ≠ b → a.1 ≠ b.1 := fun h heq => h (Subtype.ext heq)
    have h12a : P1.fst ≠ P2.fst := fun h => ((hdisj2 P1.fst).1 (Or.inl rfl)).1 (Or.inl h)
    have h12b : P1.fst ≠ P2.snd := fun h => ((hdisj2 P1.fst).1 (Or.inl rfl)).1 (Or.inr h)
    have h13a : P1.fst ≠ P3.fst := fun h => ((hdisj2 P1.fst).1 (Or.inl rfl)).2 (Or.inl h)
    have h13b : P1.fst ≠ P3.snd := fun h => ((hdisj2 P1.fst).1 (Or.inl rfl)).2 (Or.inr h)
    have h22a : P1.snd ≠ P2.fst := fun h => ((hdisj2 P1.snd).1 (Or.inr rfl)).1 (Or.inl h)
    have h22b : P1.snd ≠ P2.snd := fun h => ((hdisj2 P1.snd).1 (Or.inr rfl)).1 (Or.inr h)
    have h23a : P1.snd ≠ P3.fst := fun h => ((hdisj2 P1.snd).1 (Or.inr rfl)).2 (Or.inl h)
    have h23b : P1.snd ≠ P3.snd := fun h => ((hdisj2 P1.snd).1 (Or.inr rfl)).2 (Or.inr h)
    have h33a : P2.fst ≠ P3.fst := fun h => (hdisj2 P2.fst).2 (Or.inl rfl) (Or.inl h)
    have h33b : P2.fst ≠ P3.snd := fun h => (hdisj2 P2.fst).2 (Or.inl rfl) (Or.inr h)
    have h43a : P2.snd ≠ P3.fst := fun h => (hdisj2 P2.snd).2 (Or.inr rfl) (Or.inl h)
    have h43b : P2.snd ≠ P3.snd := fun h => (hdisj2 P2.snd).2 (Or.inr rfl) (Or.inr h)
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true]
    exact ⟨⟨hval P1.ne_ends, hval h12a, hval h12b, hval h13a, hval h13b⟩,
      ⟨hval h22a, hval h22b, hval h23a, hval h23b⟩,
      ⟨hval P2.ne_ends, hval h33a, hval h33b⟩,
      ⟨hval h43a, hval h43b⟩,
      ⟨hval P3.ne_ends, not_false⟩⟩
  -- Helper: swapping/reversing [P1, P2, P3] preserves PairwiseEdgeDisj, edgeUnion, and Nodup!
  have hrev_ok : ∀ (Q : PathPiece G6),
      (reversePiece Q).walk.toSubgraph.edgeSet = Q.walk.toSubgraph.edgeSet := fun Q =>
    reversePiece_edgeSet Q
  -- Orient each Pᵢ so that `Qᵢ.fst.1 ∈ B₀ → Qᵢ.snd.1 ∈ B₀` (put `∉ B₀` first whenever mixed!).
  let orient := fun (P : PathPiece G6) => if P.fst.1 ∈ B₀ ∧ P.snd.1 ∉ B₀ then reversePiece P else P
  have hor_edge : ∀ P : PathPiece G6, (orient P).walk.toSubgraph.edgeSet = P.walk.toSubgraph.edgeSet := fun P => by
    by_cases hm : P.fst.1 ∈ B₀ ∧ P.snd.1 ∉ B₀
    · have hq : orient P = reversePiece P := if_pos hm
      rw [hq]; exact hrev_ok P
    · have hq : orient P = P := if_neg hm
      rw [hq]
  have hor_ends : ∀ P : PathPiece G6,
      ((orient P).fst.1 = P.fst.1 ∧ (orient P).snd.1 = P.snd.1) ∨
      ((orient P).fst.1 = P.snd.1 ∧ (orient P).snd.1 = P.fst.1) := fun P => by
    by_cases hm : P.fst.1 ∈ B₀ ∧ P.snd.1 ∉ B₀
    · have hq : orient P = reversePiece P := if_pos hm
      rw [hq]; exact Or.inr ⟨rfl, rfl⟩
    · have hq : orient P = P := if_neg hm
      rw [hq]; exact Or.inl ⟨rfl, rfl⟩
  have hor_imp : ∀ P : PathPiece G6, (orient P).fst.1 ∈ B₀ → (orient P).snd.1 ∈ B₀ := fun P h => by
    by_cases hm : P.fst.1 ∈ B₀ ∧ P.snd.1 ∉ B₀
    · have hq : orient P = reversePiece P := if_pos hm
      rw [hq]; exact hm.1
    · have hq : orient P = P := if_neg hm
      rw [hq] at h ⊢; by_contra h2; exact hm ⟨h, h2⟩
  let Q1 := orient P1; let Q2 := orient P2; let Q3 := orient P3
  have hpdQ : PairwiseEdgeDisj [Q1, Q2, Q3] := by
    simp only [PairwiseEdgeDisj, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false] at hL6_pd ⊢
    refine ⟨?_, ?_, ?_, List.Pairwise.nil⟩
    · rintro Q (h | h)
      · rw [h, hor_edge P1, hor_edge P2]; exact hL6_pd.1 P2 (Or.inl rfl)
      · rw [h, hor_edge P1, hor_edge P3]; exact hL6_pd.1 P3 (Or.inr rfl)
    · rintro Q h; rw [h, hor_edge P2, hor_edge P3]; exact hL6_pd.2.1 P3 rfl
    · intro _ h; exact h.elim
  have huQ : edgeUnion [Q1, Q2, Q3] = G6.edgeSet := by
    rw [← hL6_u]; ext e
    simp only [edgeUnion, Set.mem_iUnion, List.mem_cons, List.not_mem_nil, or_false, exists_prop]
    constructor
    · rintro ⟨Q, (h | h | h), hQ⟩
      · exact ⟨P1, Or.inl rfl, by rw [h, hor_edge P1] at hQ; exact hQ⟩
      · exact ⟨P2, Or.inr (Or.inl rfl), by rw [h, hor_edge P2] at hQ; exact hQ⟩
      · exact ⟨P3, Or.inr (Or.inr rfl), by rw [h, hor_edge P3] at hQ; exact hQ⟩
    · rintro ⟨P, (h | h | h), hP⟩
      · exact ⟨Q1, Or.inl rfl, by rw [hor_edge P1, ← h]; exact hP⟩
      · exact ⟨Q2, Or.inr (Or.inl rfl), by rw [hor_edge P2, ← h]; exact hP⟩
      · exact ⟨Q3, Or.inr (Or.inr rfl), by rw [hor_edge P3, ← h]; exact hP⟩
  have hnd6_Q : [Q1.fst.1, Q1.snd.1, Q2.fst.1, Q2.snd.1, Q3.fst.1, Q3.snd.1].Nodup := by
    have hperm : [Q1.fst.1, Q1.snd.1, Q2.fst.1, Q2.snd.1, Q3.fst.1, Q3.snd.1].Perm
        [P1.fst.1, P1.snd.1, P2.fst.1, P2.snd.1, P3.fst.1, P3.snd.1] := by
      have hp1 : [Q1.fst.1, Q1.snd.1].Perm [P1.fst.1, P1.snd.1] := by
        rcases hor_ends P1 with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [h1, h2]
        · rw [h1, h2]; exact List.Perm.swap _ _ []
      have hp2 : [Q2.fst.1, Q2.snd.1].Perm [P2.fst.1, P2.snd.1] := by
        rcases hor_ends P2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [h1, h2]
        · rw [h1, h2]; exact List.Perm.swap _ _ []
      have hp3 : [Q3.fst.1, Q3.snd.1].Perm [P3.fst.1, P3.snd.1] := by
        rcases hor_ends P3 with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [h1, h2]
        · rw [h1, h2]; exact List.Perm.swap _ _ []
      simpa using hp1.append (hp2.append hp3)
    exact hperm.nodup_iff.mpr hnd6_P
  -- The 6 endpoints of Q1, Q2, Q3 partition all 6 vertices of S6!
  have hall6 : ∀ w : W, w ≠ u₁ → w ≠ u₂ → w ≠ u₃ →
      w ∈ [Q1.fst.1, Q1.snd.1, Q2.fst.1, Q2.snd.1, Q3.fst.1, Q3.snd.1] := by
    intro w h1 h2 h3
    have hfin : ({Q1.fst.1, Q1.snd.1, Q2.fst.1, Q2.snd.1, Q3.fst.1, Q3.snd.1} : Finset W) =
        ((Finset.univ.erase u₁).erase u₂).erase u₃ := by
      refine Finset.eq_of_subset_of_card_le (fun x hx => ?_) ?_
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        have hxS : x ∈ S6 := by
          rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
          · exact Q1.fst.2
          · exact Q1.snd.2
          · exact Q2.fst.2
          · exact Q2.snd.2
          · exact Q3.fst.2
          · exact Q3.snd.2
        exact Finset.mem_erase.mpr ⟨hxS.2.2, Finset.mem_erase.mpr ⟨hxS.2.1, Finset.mem_erase.mpr ⟨hxS.1, Finset.mem_univ _⟩⟩⟩
      · have hc6 : ({Q1.fst.1, Q1.snd.1, Q2.fst.1, Q2.snd.1, Q3.fst.1, Q3.snd.1} : Finset W).card = 6 := by
          have := List.toFinset_card_of_nodup hnd6_Q; simpa using this
        rw [hc6, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨h23.symm, Finset.mem_erase.mpr ⟨h13.symm, Finset.mem_univ _⟩⟩),
          Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨h12.symm, Finset.mem_univ _⟩),
          Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hcard]
    have hw : w ∈ ({Q1.fst.1, Q1.snd.1, Q2.fst.1, Q2.snd.1, Q3.fst.1, Q3.snd.1} : Finset W) := by
      rw [hfin]; exact Finset.mem_erase.mpr ⟨h3, Finset.mem_erase.mpr ⟨h2, Finset.mem_erase.mpr ⟨h1, Finset.mem_univ _⟩⟩⟩
    simpa using hw
  -- Helper to permute `(A1, A2, A3)` arbitrarily among `{Q1, Q2, Q3}`!
  have hperm_run : ∀ (A1 A2 A3 : PathPiece G6),
      ([A1, A2, A3].Perm [Q1, Q2, Q3]) →
      PairwiseEdgeDisj [A1, A2, A3] ∧ edgeUnion [A1, A2, A3] = G6.edgeSet ∧
        [A1.fst.1, A1.snd.1, A2.fst.1, A2.snd.1, A3.fst.1, A3.snd.1].Nodup := by
    intro A1 A2 A3 hp
    refine ⟨?_, ?_, ?_⟩
    · exact hp.pairwise_iff (fun {_ _} h => h.symm) |>.mpr hpdQ
    · rw [← huQ]; ext e
      simp only [edgeUnion, Set.mem_iUnion, exists_prop]
      exact ⟨fun ⟨P, hP, he⟩ => ⟨P, hp.subset hP, he⟩, fun ⟨P, hP, he⟩ => ⟨P, hp.symm.subset hP, he⟩⟩
    · have hp6 : [A1.fst.1, A1.snd.1, A2.fst.1, A2.snd.1, A3.fst.1, A3.snd.1].Perm
          [Q1.fst.1, Q1.snd.1, Q2.fst.1, Q2.snd.1, Q3.fst.1, Q3.snd.1] := by
        have hfl := hp.flatMap (fun P _ => List.Perm.refl [P.fst.1, P.snd.1])
        simpa using hfl
      exact hp6.nodup_iff.mpr hnd6_Q
  -- Case split on `|(B₀ \ {u₂, u₃})| ≤ 1` vs `≥ 2`!
  let R₀ : Finset W := B₀ \ {u₂, u₃}
  by_cases hR0 : R₀.card ≤ 1
  · -- Subcase A: `|B₀ \ {u₂, u₃}| ≤ 1` → put the `≤ 1` vertex of `R₀` at `A3.snd` → `B₀ ∩ S(L) = ∅`!!
    -- Since `Q1, Q2, Q3` are already oriented so `Qᵢ.fst ∈ B₀ → Qᵢ.snd ∈ B₀`, if `R₀` is non-empty with unique `z`,
    -- `z` lies in `{Q1.snd, Q2.snd, Q3.snd}` (since if `z = Qᵢ.fst`, then `Qᵢ.snd ∈ B₀` too, giving `2 ≤ R₀.card`, contradiction!)!
    have hpick : ∃ A1 A2 A3 : PathPiece G6,
        [A1, A2, A3].Perm [Q1, Q2, Q3] ∧ ∀ z ∈ R₀, z = A3.snd.1 := by
      by_cases hemp : R₀ = ∅
      · exact ⟨Q1, Q2, Q3, List.Perm.refl _, fun z hz => by simp [hemp] at hz⟩
      · obtain ⟨z, hzR⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
        have hz_uniq : ∀ w ∈ R₀, w = z := fun w hw => by
          by_contra hwz
          have h2 : ({w, z} : Finset W).card ≤ R₀.card := Finset.card_le_card (by
            intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl <;> assumption)
          rw [Finset.card_pair hwz] at h2; omega
        have hzB0 : z ∈ B₀ := (Finset.mem_sdiff.mp hzR).1
        have hz_ne1 : z ≠ u₁ := fun h => hu1_notB0 (h ▸ hzB0)
        have hz_ne23 : z ≠ u₂ ∧ z ≠ u₃ := by
          have h := (Finset.mem_sdiff.mp hzR).2; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h; exact h
        have hnot_fst : ∀ Q : PathPiece G6, (Q.fst.1 ∈ B₀ → Q.snd.1 ∈ B₀) → z ≠ Q.fst.1 := by
          intro Q himp hzf
          have hsndB0 : Q.snd.1 ∈ B₀ := himp (hzf ▸ hzB0)
          have hsndR : Q.snd.1 ∈ R₀ := Finset.mem_sdiff.mpr ⟨hsndB0, by
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨Q.snd.2.2.1, Q.snd.2.2.2⟩⟩
          exact Q.ne_ends (Subtype.ext (hzf.symm.trans (hz_uniq Q.snd.1 hsndR).symm))
        have hmem6 := hall6 z hz_ne1 hz_ne23.1 hz_ne23.2
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem6
        rcases hmem6 with h | h | h | h | h | h
        · exact absurd h (hnot_fst Q1 (hor_imp P1))
        · exact ⟨Q3, Q2, Q1, (List.Perm.swap Q2 Q3 [Q1]).trans ((List.Perm.cons Q2 (List.Perm.swap Q1 Q3 [])).trans (List.Perm.swap Q1 Q2 [Q3])), fun w hw => (hz_uniq w hw).trans h⟩
        · exact absurd h (hnot_fst Q2 (hor_imp P2))
        · exact ⟨Q1, Q3, Q2, List.Perm.cons Q1 (List.Perm.swap Q2 Q3 []), fun w hw => (hz_uniq w hw).trans h⟩
        · exact absurd h (hnot_fst Q3 (hor_imp P3))
        · exact ⟨Q1, Q2, Q3, List.Perm.refl _, fun w hw => (hz_uniq w hw).trans h⟩
    obtain ⟨A1, A2, A3, hperm, hzA3⟩ := hpick
    obtain ⟨hpdA, huA, hndA⟩ := hperm_run A1 A2 A3 hperm
    obtain ⟨L, hcl, hS_av⟩ := (hbuild A1 A2 A3 hpdA huA hndA).2
    refine ⟨L, hcl, ?_⟩
    have hemp_inter : B₀ ∩ evenSupport B L = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]; intro w hw
      rcases Finset.mem_inter.mp hw with ⟨hwB0, hwS⟩
      have hav := hS_av w hwS
      have hwR : w ∈ R₀ := Finset.mem_sdiff.mpr ⟨hwB0, by simp [hav.2.1, hav.2.2]⟩
      exact hav.1 (hzA3 w hwR)
    rw [hemp_inter, Finset.card_empty]; omega
  · -- Subcase B: `2 ≤ |B₀ \ {u₂, u₃}|` → permute `(Q1, Q2, Q3)` so as many `∉ B₀` fst's go to `A1, A2` as possible!
    push Not at hR0
    have hpick : ∃ A1 A2 A3 : PathPiece G6,
        [A1, A2, A3].Perm [Q1, Q2, Q3] ∧
        (A1.fst.1 ∈ B₀ → A1.snd.1 ∈ B₀) ∧ (A2.fst.1 ∈ B₀ → A2.snd.1 ∈ B₀) ∧ (A3.fst.1 ∈ B₀ → A3.snd.1 ∈ B₀) ∧
        (A1.fst.1 ∈ B₀ → A3.fst.1 ∈ B₀) ∧ (A2.fst.1 ∈ B₀ → A3.fst.1 ∈ B₀) := by
      have hi1 := hor_imp P1; have hi2 := hor_imp P2; have hi3 := hor_imp P3
      by_cases h3 : Q3.fst.1 ∈ B₀
      · exact ⟨Q1, Q2, Q3, List.Perm.refl _, hi1, hi2, hi3, fun _ => h3, fun _ => h3⟩
      · by_cases h1 : Q1.fst.1 ∈ B₀
        · exact ⟨Q3, Q2, Q1, (List.Perm.swap Q2 Q3 [Q1]).trans ((List.Perm.cons Q2 (List.Perm.swap Q1 Q3 [])).trans (List.Perm.swap Q1 Q2 [Q3])), hi3, hi2, hi1, fun _ => h1, fun _ => h1⟩
        · by_cases h2 : Q2.fst.1 ∈ B₀
          · exact ⟨Q1, Q3, Q2, List.Perm.cons Q1 (List.Perm.swap Q2 Q3 []), hi1, hi3, hi2, fun _ => h2, fun _ => h2⟩
          · exact ⟨Q1, Q2, Q3, List.Perm.refl _, hi1, hi2, hi3, fun h => absurd h h1, fun h => absurd h h2⟩
    obtain ⟨A1, A2, A3, hperm, hi1, hi2, hi3, h13_imp, h23_imp⟩ := hpick
    obtain ⟨hpdA, huA, hndA⟩ := hperm_run A1 A2 A3 hperm
    obtain ⟨L, hcl, hS_sub⟩ := (hbuild A1 A2 A3 hpdA huA hndA).1
    refine ⟨L, hcl, ?_⟩
    -- Count `|B₀ ∩ S| ≤ |B₀ ∩ {A1.fst, A2.fst, u₂, u₃}|` and compare with `|B₀| = |R₀| + |B₀ ∩ {u₂, u₃}|`!
    have hB0_split : B₀.card = R₀.card + (B₀ ∩ ({u₂, u₃} : Finset W)).card := by
      have := Finset.card_sdiff_add_card_inter B₀ ({u₂, u₃} : Finset W); exact this.symm
    have hinter_sub : B₀ ∩ evenSupport B L ⊆
        (B₀ ∩ ({A1.fst.1, A2.fst.1} : Finset W)) ∪ (B₀ ∩ ({u₂, u₃} : Finset W)) := by
      intro w hw
      rcases Finset.mem_inter.mp hw with ⟨hwB0, hwS⟩
      have h1 := hS_sub hwS
      simp only [Finset.mem_insert, Finset.mem_singleton] at h1
      rcases h1 with rfl | rfl | rfl | rfl | rfl
      · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hwB0, by simp⟩)
      · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hwB0, by simp⟩)
      · exact absurd hwB0 hu1_notB0
      · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hwB0, by simp⟩)
      · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hwB0, by simp⟩)
    have hle_sum : (B₀ ∩ evenSupport B L).card ≤
        (B₀ ∩ ({A1.fst.1, A2.fst.1} : Finset W)).card + (B₀ ∩ ({u₂, u₃} : Finset W)).card :=
      (Finset.card_le_card hinter_sub).trans (Finset.card_union_le _ _)
    have hu23_le2 : (B₀ ∩ ({u₂, u₃} : Finset W)).card ≤ 2 :=
      (Finset.card_le_card Finset.inter_subset_right).trans (by rw [Finset.card_pair h23])
    -- Now check the 3 values of `(B₀ ∩ {A1.fst, A2.fst}).card ∈ {0, 1, 2}`:
    by_cases ha1 : A1.fst.1 ∈ B₀
    · by_cases ha2 : A2.fst.1 ∈ B₀
      · -- Both `A1.fst, A2.fst ∈ B₀` → `A3.fst ∈ B₀` → ALL 6 vertices of `S6` are in `R₀` → `R₀.card = 6`!
        have ha3 : A3.fst.1 ∈ B₀ := h13_imp ha1
        have h6_sub : ({A1.fst.1, A1.snd.1, A2.fst.1, A2.snd.1, A3.fst.1, A3.snd.1} : Finset W) ⊆ R₀ := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
          · exact Finset.mem_sdiff.mpr ⟨ha1, by simp [A1.fst.2.2.1, A1.fst.2.2.2]⟩
          · exact Finset.mem_sdiff.mpr ⟨hi1 ha1, by simp [A1.snd.2.2.1, A1.snd.2.2.2]⟩
          · exact Finset.mem_sdiff.mpr ⟨ha2, by simp [A2.fst.2.2.1, A2.fst.2.2.2]⟩
          · exact Finset.mem_sdiff.mpr ⟨hi2 ha2, by simp [A2.snd.2.2.1, A2.snd.2.2.2]⟩
          · exact Finset.mem_sdiff.mpr ⟨ha3, by simp [A3.fst.2.2.1, A3.fst.2.2.2]⟩
          · exact Finset.mem_sdiff.mpr ⟨hi3 ha3, by simp [A3.snd.2.2.1, A3.snd.2.2.2]⟩
        have hR0_ge6 : 6 ≤ R₀.card := by
          have hc6 : ({A1.fst.1, A1.snd.1, A2.fst.1, A2.snd.1, A3.fst.1, A3.snd.1} : Finset W).card = 6 := by
            have := List.toFinset_card_of_nodup hndA; simpa using this
          exact hc6 ▸ Finset.card_le_card h6_sub
        have ha12_le2 : (B₀ ∩ ({A1.fst.1, A2.fst.1} : Finset W)).card ≤ 2 :=
          (Finset.card_le_card Finset.inter_subset_right).trans (Finset.card_le_two)
        omega
      · -- `A1.fst ∈ B₀, A2.fst ∉ B₀` → `A3.fst ∈ B₀` → `{A1.fst, A1.snd, A3.fst, A3.snd} ⊆ R₀` → `R₀.card ≥ 4`!
        have ha3 : A3.fst.1 ∈ B₀ := h13_imp ha1
        have h4_sub : ({A1.fst.1, A1.snd.1, A3.fst.1, A3.snd.1} : Finset W) ⊆ R₀ := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl | rfl
          · exact Finset.mem_sdiff.mpr ⟨ha1, by simp [A1.fst.2.2.1, A1.fst.2.2.2]⟩
          · exact Finset.mem_sdiff.mpr ⟨hi1 ha1, by simp [A1.snd.2.2.1, A1.snd.2.2.2]⟩
          · exact Finset.mem_sdiff.mpr ⟨ha3, by simp [A3.fst.2.2.1, A3.fst.2.2.2]⟩
          · exact Finset.mem_sdiff.mpr ⟨hi3 ha3, by simp [A3.snd.2.2.1, A3.snd.2.2.2]⟩
        have hnd4 : [A1.fst.1, A1.snd.1, A3.fst.1, A3.snd.1].Nodup :=
          hndA.sublist (List.Sublist.cons_cons _ (List.Sublist.cons_cons _ (List.Sublist.cons _ (List.Sublist.cons _ (List.Sublist.refl _)))))
        have hR0_ge4 : 4 ≤ R₀.card := by
          have hc4 : ({A1.fst.1, A1.snd.1, A3.fst.1, A3.snd.1} : Finset W).card = 4 := by
            have := List.toFinset_card_of_nodup hnd4; simpa using this
          exact hc4 ▸ Finset.card_le_card h4_sub
        have ha12_le1 : (B₀ ∩ ({A1.fst.1, A2.fst.1} : Finset W)).card ≤ 1 := by
          have hsub : B₀ ∩ ({A1.fst.1, A2.fst.1} : Finset W) ⊆ {A1.fst.1} := fun x hx => by
            rcases Finset.mem_inter.mp hx with ⟨hxB, hx12⟩
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx12 ⊢
            rcases hx12 with rfl | rfl; exact rfl; exact absurd hxB ha2
          exact (Finset.card_le_card hsub).trans (by simp)
        omega
    · by_cases ha2 : A2.fst.1 ∈ B₀
      · -- `A1.fst ∉ B₀, A2.fst ∈ B₀` → `A3.fst ∈ B₀` → `{A2.fst, A2.snd, A3.fst, A3.snd} ⊆ R₀` → `R₀.card ≥ 4`!
        have ha3 : A3.fst.1 ∈ B₀ := h23_imp ha2
        have h4_sub : ({A2.fst.1, A2.snd.1, A3.fst.1, A3.snd.1} : Finset W) ⊆ R₀ := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl | rfl
          · exact Finset.mem_sdiff.mpr ⟨ha2, by simp [A2.fst.2.2.1, A2.fst.2.2.2]⟩
          · exact Finset.mem_sdiff.mpr ⟨hi2 ha2, by simp [A2.snd.2.2.1, A2.snd.2.2.2]⟩
          · exact Finset.mem_sdiff.mpr ⟨ha3, by simp [A3.fst.2.2.1, A3.fst.2.2.2]⟩
          · exact Finset.mem_sdiff.mpr ⟨hi3 ha3, by simp [A3.snd.2.2.1, A3.snd.2.2.2]⟩
        have hnd4 : [A2.fst.1, A2.snd.1, A3.fst.1, A3.snd.1].Nodup :=
          hndA.sublist (List.Sublist.cons _ (List.Sublist.cons _ (List.Sublist.refl _)))
        have hR0_ge4 : 4 ≤ R₀.card := by
          have hc4 : ({A2.fst.1, A2.snd.1, A3.fst.1, A3.snd.1} : Finset W).card = 4 := by
            have := List.toFinset_card_of_nodup hnd4; simpa using this
          exact hc4 ▸ Finset.card_le_card h4_sub
        have ha12_le1 : (B₀ ∩ ({A1.fst.1, A2.fst.1} : Finset W)).card ≤ 1 := by
          have hsub : B₀ ∩ ({A1.fst.1, A2.fst.1} : Finset W) ⊆ {A2.fst.1} := fun x hx => by
            rcases Finset.mem_inter.mp hx with ⟨hxB, hx12⟩
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx12 ⊢
            rcases hx12 with rfl | rfl; exact absurd hxB ha1; exact rfl
          exact (Finset.card_le_card hsub).trans (by simp)
        omega
      · -- Neither `A1.fst` nor `A2.fst` is in `B₀` → `(B₀ ∩ {A1.fst, A2.fst}) = ∅`, and `R₀.card ≥ 2 ≥ |B₀ ∩ {u₂, u₃}|`!
        have ha12_0 : (B₀ ∩ ({A1.fst.1, A2.fst.1} : Finset W)).card = 0 := by
          rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]; intro x hx
          rcases Finset.mem_inter.mp hx with ⟨hxB, hx12⟩
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx12
          rcases hx12 with rfl | rfl; exact ha1 hxB; exact ha2 hxB
        omega

/- ### Section 2: Universal Vertex Outside `B₀` with `≤ 2` Universal Vertices Total -/

/-- Split a `PathPiece G` at a strictly internal vertex `w ∈ P.walk.support \ {P.fst, P.snd}`
into two edge-disjoint `PathPiece G`s `P_left (P.fst .. w)` and `P_right (w .. P.snd)`
whose supports intersect ONLY at `w` and whose edges partition `P.walk.edges`! -/
private lemma splitPathAtInternal {α : Type*} [DecidableEq α] {G : SimpleGraph α}
    (P : PathPiece G) {w : α} (hw : w ∈ P.walk.support) (hw_fst : w ≠ P.fst) (hw_snd : w ≠ P.snd) :
    ∃ (PL PR : PathPiece G),
      PL.fst = P.fst ∧ PL.snd = w ∧ PR.fst = w ∧ PR.snd = P.snd ∧
      Disjoint PL.walk.toSubgraph.edgeSet PR.walk.toSubgraph.edgeSet ∧
      (∀ e, e ∈ P.walk.toSubgraph.edgeSet ↔ e ∈ PL.walk.toSubgraph.edgeSet ∨ e ∈ PR.walk.toSubgraph.edgeSet) ∧
      (∀ x, x ∈ PL.walk.support → x ∈ P.walk.support) ∧
      (∀ x, x ∈ PR.walk.support → x ∈ P.walk.support) ∧
      (∀ x, x ∈ PL.walk.support → x ∈ PR.walk.support → x = w) := by
  let wL := P.walk.takeUntil w hw
  let wR := P.walk.dropUntil w hw
  have hspec : wL.append wR = P.walk := Walk.take_spec P.walk hw
  have hPL : wL.IsPath := Walk.IsPath.takeUntil P.isPath hw
  have hPR : wR.IsPath := Walk.IsPath.dropUntil P.isPath hw
  let PL : PathPiece G := ⟨P.fst, w, wL, hPL, hw_fst.symm⟩
  let PR : PathPiece G := ⟨w, P.snd, wR, hPR, hw_snd⟩
  have hedges : wL.edges ++ wR.edges = P.walk.edges := by
    rw [← Walk.edges_append, hspec]
  have hdisj : Disjoint PL.walk.toSubgraph.edgeSet PR.walk.toSubgraph.edgeSet := by
    rw [Set.disjoint_left]; intro e heL heR
    have heL' : e ∈ wL.edges := (Walk.mem_edges_toSubgraph _).mp heL
    have heR' : e ∈ wR.edges := (Walk.mem_edges_toSubgraph _).mp heR
    have hnd : (wL.edges ++ wR.edges).Nodup := hedges ▸ P.isPath.edges_nodup
    exact (List.nodup_append.mp hnd).2.2 e heL' e heR' rfl
  have hsupp_eq : P.walk.support = wL.support ++ wR.support.tail := by
    rw [← hspec, Walk.support_append]
  have hsuppR : wR.support = w :: wR.support.tail := (Walk.cons_tail_support wR).symm
  refine ⟨PL, PR, rfl, rfl, rfl, rfl, hdisj, ?_, ?_, ?_, ?_⟩
  · intro e; simp only [Walk.mem_edges_toSubgraph, ← hedges, List.mem_append]; rfl
  · intro x hx; rw [hsupp_eq]; exact List.mem_append_left _ hx
  · intro x hx
    rw [hsuppR, List.mem_cons] at hx
    rcases hx with rfl | hx'
    · exact hw
    · rw [hsupp_eq]; exact List.mem_append_right _ hx'
  · intro x hxL hxR
    rw [hsuppR, List.mem_cons] at hxR
    rcases hxR with rfl | hxR'
    · rfl
    · have hnd : (wL.support ++ wR.support.tail).Nodup := hsupp_eq ▸ P.isPath.support_nodup
      exact absurd rfl ((List.nodup_append.mp hnd).2.2 x hxL x hxR')

/-- Exact edge-incidence count of a vertex `x` inside any `Walk.IsPath`:
`0` if `x ∉ support` or `p` is nil, `1` if `x` is an endpoint of a non-nil path, `2` if strictly internal! -/
private lemma walk_edge_count_isPath {α : Type*} [DecidableEq α] {G : SimpleGraph α} :
    ∀ {a b : α} (p : G.Walk a b), p.IsPath → ∀ x : α,
      (p.edges.filter (fun e => decide (x ∈ e))).length =
        if x ∉ p.support then 0 else if a = b then 0 else if x = a ∨ x = b then 1 else 2 := by
  intro a b p hp x
  induction p with
  | nil =>
    simp only [Walk.edges_nil, List.filter_nil, List.length_nil]
    split_ifs <;> rfl
  | @cons a c b hadj rest ih =>
    have hrest_path : rest.IsPath := Walk.IsPath.of_cons hp
    have ha_not : a ∉ rest.support := by
      have hnd := hp.support_nodup
      rw [Walk.support_cons, List.nodup_cons] at hnd; exact hnd.1
    have hab : a ≠ b := fun h => ha_not (h ▸ Walk.end_mem_support rest)
    have hih := ih hrest_path
    rw [Walk.edges_cons, List.filter_cons, Walk.support_cons]
    by_cases hxa : x = a
    · subst hxa
      have h1 : decide (x ∈ s(x, c)) = true := by simp
      rw [h1, if_pos rfl, List.length_cons, hih, if_pos ha_not]
      simp [hab]
    · by_cases hxc : x = c
      · subst hxc
        have h1 : decide (x ∈ s(a, x)) = true := by simp
        rw [h1, if_pos rfl, List.length_cons, hih]
        have hx_rest : x ∈ rest.support := Walk.start_mem_support rest
        rw [if_neg (not_not.mpr hx_rest)]
        by_cases hxb : x = b
        · subst hxb; simp [hab, hx_rest]
        · simp [hab, hxa, hxb, hx_rest]
      · have h1 : decide (x ∈ s(a, c)) = false := by simp [Sym2.mem_iff, hxa, hxc]
        rw [h1, if_neg Bool.false_ne_true, hih]
        by_cases hxr : x ∈ rest.support
        · have hcb : c ≠ b := fun h => hxc (by
            have hsr : rest.support = [c] := by
              cases rest with
              | nil => rfl
              | cons hadj' rest' =>
                exfalso
                have hnd := hrest_path.support_nodup
                rw [Walk.support_cons, List.nodup_cons] at hnd
                exact hnd.1 (h ▸ Walk.end_mem_support rest')
            rw [hsr, List.mem_singleton] at hxr; exact hxr)
          simp [hab, hxa, hxc, hcb, hxr]
        · simp [hxa, hxr]

/-- For a `PathPiece G`, the number of edges of `P` incident to `x` is
`0` if `x ∉ support`, `1` if `x ∈ {P.fst, P.snd}`, and `2` if `x` is strictly internal! -/
private lemma piece_edge_count {α : Type*} [DecidableEq α] {G : SimpleGraph α}
    (P : PathPiece G) (x : α) :
    (P.walk.edges.filter (fun e => decide (x ∈ e))).length =
      if x ∉ P.walk.support then 0 else if x = P.fst ∨ x = P.snd then 1 else 2 := by
  rw [walk_edge_count_isPath P.walk P.isPath x]
  by_cases h1 : x ∉ P.walk.support
  · simp [h1]
  · simp [h1, P.ne_ends]

/-- Incidence count of `x` in `B` equals `1` (edge to universal `u`) plus the sum of edge-incidence
counts across any 4 pairwise edge-disjoint `PathPiece B`s avoiding `u` covering `{e ∈ B.edgeSet | u ∉ e}`! -/
private lemma deg_eq_sum_inc_four {W : Type*} [Fintype W] [DecidableEq W]
    {B : SimpleGraph W} [DecidableRel B.Adj]
    {u : W} (hu_adj : ∀ w : W, w ≠ u → B.Adj u w)
    (A1 A2 A3 A4 : PathPiece B)
    (hpd : PairwiseEdgeDisj [A1, A2, A3, A4])
    (hu_av : ∀ P ∈ ([A1, A2, A3, A4] : List (PathPiece B)), u ∉ P.walk.support)
    (hcov : ∀ e ∈ B.edgeSet, u ∉ e → e ∈ edgeUnion [A1, A2, A3, A4])
    {x : W} (hxu : x ≠ u) :
    B.degree x =
      1 + (A1.walk.edges.filter (fun e => decide (x ∈ e))).length
        + (A2.walk.edges.filter (fun e => decide (x ∈ e))).length
        + (A3.walk.edges.filter (fun e => decide (x ∈ e))).length
        + (A4.walk.edges.filter (fun e => decide (x ∈ e))).length := by
  let f := fun (P : PathPiece B) => (P.walk.edges.filter (fun e => decide (x ∈ e))).toFinset
  have hf_card : ∀ P : PathPiece B, (f P).card = (P.walk.edges.filter (fun e => decide (x ∈ e))).length := fun P =>
    List.toFinset_card_of_nodup (P.isPath.edges_nodup.filter _)
  have hmem_f : ∀ (P : PathPiece B) (e : Sym2 W), e ∈ f P ↔ e ∈ P.walk.toSubgraph.edgeSet ∧ x ∈ e := fun P e => by
    simp only [f, List.mem_toFinset, List.mem_filter, decide_eq_true_eq, Walk.mem_edges_toSubgraph]
  have hf_disj : ∀ (P Q : PathPiece B), Disjoint P.walk.toSubgraph.edgeSet Q.walk.toSubgraph.edgeSet →
      Disjoint (f P) (f Q) := fun P Q hd => by
    rw [Finset.disjoint_left]; intro e heP heQ
    exact Set.disjoint_left.mp hd ((hmem_f P e).mp heP).1 ((hmem_f Q e).mp heQ).1
  have hnot_ux : ∀ P ∈ ([A1, A2, A3, A4] : List (PathPiece B)), s(u, x) ∉ f P := by
    intro P hP hmem
    have he := (Walk.mem_edges_toSubgraph _).mp ((hmem_f P _).mp hmem).1
    exact hu_av P hP (Walk.fst_mem_support_of_mem_edges P.walk he)
  -- `B.incidenceFinset x` is the disjoint union of `{s(u, x)}`, `f A1`, `f A2`, `f A3`, `f A4`!
  have hunion : B.incidenceFinset x = insert s(u, x) (f A1 ∪ f A2 ∪ f A3 ∪ f A4) := by
    ext e
    simp only [SimpleGraph.mem_incidenceFinset, Finset.mem_insert,
      Finset.mem_union, hmem_f]
    constructor
    · rintro ⟨he, hxe⟩
      by_cases hue : u ∈ e
      · left
        induction e using Sym2.ind with | _ a b =>
        simp only [Sym2.mem_iff] at hue hxe
        rcases hue with rfl | rfl <;> rcases hxe with rfl | rfl
        · exact absurd rfl hxu
        · rfl
        · exact Sym2.eq_swap
        · exact absurd rfl hxu
      · right
        have hm := hcov e he hue
        rcases Set.mem_iUnion₂.mp hm with ⟨P, hP, heP⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hP
        rcases hP with rfl | rfl | rfl | rfl
        · exact Or.inl (Or.inl (Or.inl ⟨heP, hxe⟩))
        · exact Or.inl (Or.inl (Or.inr ⟨heP, hxe⟩))
        · exact Or.inl (Or.inr ⟨heP, hxe⟩)
        · exact Or.inr ⟨heP, hxe⟩
    · rintro (rfl | (((⟨h, hx⟩ | ⟨h, hx⟩) | ⟨h, hx⟩) | ⟨h, hx⟩))
      · exact ⟨(hu_adj x hxu), by simp⟩
      · exact ⟨A1.walk.edges_subset_edgeSet ((Walk.mem_edges_toSubgraph _).mp h), hx⟩
      · exact ⟨A2.walk.edges_subset_edgeSet ((Walk.mem_edges_toSubgraph _).mp h), hx⟩
      · exact ⟨A3.walk.edges_subset_edgeSet ((Walk.mem_edges_toSubgraph _).mp h), hx⟩
      · exact ⟨A4.walk.edges_subset_edgeSet ((Walk.mem_edges_toSubgraph _).mp h), hx⟩
  simp only [PairwiseEdgeDisj, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false] at hpd
  have hd12 : Disjoint (f A1) (f A2) := hf_disj A1 A2 (hpd.1 A2 (Or.inl rfl))
  have hd13 : Disjoint (f A1) (f A3) := hf_disj A1 A3 (hpd.1 A3 (Or.inr (Or.inl rfl)))
  have hd14 : Disjoint (f A1) (f A4) := hf_disj A1 A4 (hpd.1 A4 (Or.inr (Or.inr rfl)))
  have hd23 : Disjoint (f A2) (f A3) := hf_disj A2 A3 (hpd.2.1 A3 (Or.inl rfl))
  have hd24 : Disjoint (f A2) (f A4) := hf_disj A2 A4 (hpd.2.1 A4 (Or.inr rfl))
  have hd34 : Disjoint (f A3) (f A4) := hf_disj A3 A4 (hpd.2.2.1 A4 rfl)
  have hnot_u : s(u, x) ∉ f A1 ∪ f A2 ∪ f A3 ∪ f A4 := by
    simp only [Finset.mem_union, not_or]
    exact ⟨⟨⟨hnot_ux A1 (by simp), hnot_ux A2 (by simp)⟩, hnot_ux A3 (by simp)⟩, hnot_ux A4 (by simp)⟩
  rw [← B.card_incidenceFinset_eq_degree, hunion, Finset.card_insert_of_notMem hnot_u,
    Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨hd14, hd24⟩, hd34⟩),
    Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hd13, hd23⟩),
    Finset.card_union_of_disjoint hd12, hf_card, hf_card, hf_card, hf_card]
  omega

/-- **Universal 5-Path Clean Lift (`clean5_of_univ_matching2`):**
Given universal `u` and 4 pairwise edge-disjoint paths `[A1, A2, A3, A4]` avoiding `u` covering `{e | u ∉ e}`
whose 8 endpoints are pairwise distinct (partitioning `univ.erase u`), plus two distinct `x₁, x₂ ∈ {A1.fst..A4.fst}`
with `x₁ ∉ A1.support` and `x₂ ∉ A2.support`, builds a clean 5-path decomposition `L` with
`evenSupport B L ⊆ {u, A1.fst, A2.fst, A3.fst, A4.fst}`! -/
private lemma clean5_of_univ_matching2 {W : Type*} [Fintype W] [DecidableEq W]
    {B : SimpleGraph W} [DecidableRel B.Adj]
    (hcard : Fintype.card W = 9)
    (hall_ev : ∀ v : W, Even (B.degree v))
    {u : W} (hu_adj : ∀ w : W, w ≠ u → B.Adj u w)
    (A1 A2 A3 A4 : PathPiece B)
    (hpd : PairwiseEdgeDisj [A1, A2, A3, A4])
    (hu_av : ∀ P ∈ ([A1, A2, A3, A4] : List (PathPiece B)), u ∉ P.walk.support)
    (hcov : ∀ e ∈ B.edgeSet, u ∉ e → e ∈ edgeUnion [A1, A2, A3, A4])
    (hnd8 : [A1.fst, A1.snd, A2.fst, A2.snd, A3.fst, A3.snd, A4.fst, A4.snd].Nodup)
    (x₁ x₂ z₁ z₂ : W)
    (hperm : [x₁, x₂, z₁, z₂].Perm [A1.fst, A2.fst, A3.fst, A4.fst])
    (hx1_not : x₁ ∉ A1.walk.support)
    (hx2_not : x₂ ∉ A2.walk.support) :
    ∃ L : List (PathPiece B),
      IsCleanDecomp B L ∧
      evenSupport B L ⊆ {u, A1.fst, A2.fst, A3.fst, A4.fst} := by
  have hne_u : ∀ w ∈ [A1.fst, A1.snd, A2.fst, A2.snd, A3.fst, A3.snd, A4.fst, A4.snd], w ≠ u := by
    intro w hw hwu; subst hwu
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with h | h | h | h | h | h | h | h
    · exact hu_av A1 (by simp) (h ▸ Walk.start_mem_support A1.walk)
    · exact hu_av A1 (by simp) (h ▸ Walk.end_mem_support A1.walk)
    · exact hu_av A2 (by simp) (h ▸ Walk.start_mem_support A2.walk)
    · exact hu_av A2 (by simp) (h ▸ Walk.end_mem_support A2.walk)
    · exact hu_av A3 (by simp) (h ▸ Walk.start_mem_support A3.walk)
    · exact hu_av A3 (by simp) (h ▸ Walk.end_mem_support A3.walk)
    · exact hu_av A4 (by simp) (h ▸ Walk.start_mem_support A4.walk)
    · exact hu_av A4 (by simp) (h ▸ Walk.end_mem_support A4.walk)
  have hnd4 : [A1.fst, A2.fst, A3.fst, A4.fst].Nodup :=
    hnd8.sublist (List.Sublist.cons_cons _ (List.Sublist.cons _ (List.Sublist.cons_cons _ (List.Sublist.cons _
      (List.Sublist.cons_cons _ (List.Sublist.cons _ (List.Sublist.cons_cons _ (List.Sublist.cons _ List.Sublist.slnil))))))))
  have hnd_xz : [x₁, x₂, z₁, z₂].Nodup := hperm.nodup_iff.mpr hnd4
  have hmem8_of_xz : ∀ w ∈ [x₁, x₂, z₁, z₂], w ∈ [A1.fst, A1.snd, A2.fst, A2.snd, A3.fst, A3.snd, A4.fst, A4.snd] := by
    intro w hw
    have h4 := hperm.subset hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h4 ⊢; tauto
  have hne_u_xz : ∀ w ∈ [x₁, x₂, z₁, z₂], w ≠ u := fun w hw => hne_u w (hmem8_of_xz w hw)
  have hx1_ne_u : x₁ ≠ u := hne_u_xz x₁ (by simp)
  have hx2_ne_u : x₂ ≠ u := hne_u_xz x₂ (by simp)
  have hz1_ne_u : z₁ ≠ u := hne_u_xz z₁ (by simp)
  have hz2_ne_u : z₂ ≠ u := hne_u_xz z₂ (by simp)
  have hz12 : z₁ ≠ z₂ := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd_xz; exact hnd_xz.2.2.1
  let Q1 := appendSuffixPiece A1 [u, x₁] (List.cons_ne_nil _ _)
    (by simp [hx1_ne_u.symm])
    (fun y hy => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hy; rcases hy with rfl | rfl; exact hu_av A1 (by simp); exact hx1_not)
    (fun e he => by
      simp only [listEdges, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl
      · exact (hu_adj A1.snd (hne_u A1.snd (by simp))).symm
      · exact hu_adj x₁ hx1_ne_u)
  let Q2 := appendSuffixPiece A2 [u, x₂] (List.cons_ne_nil _ _)
    (by simp [hx2_ne_u.symm])
    (fun y hy => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hy; rcases hy with rfl | rfl; exact hu_av A2 (by simp); exact hx2_not)
    (fun e he => by
      simp only [listEdges, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl
      · exact (hu_adj A2.snd (hne_u A2.snd (by simp))).symm
      · exact hu_adj x₂ hx2_ne_u)
  let Q3 := appendSuffixPiece A3 [u] (List.cons_ne_nil _ _)
    (by simp)
    (fun y hy => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hy; rw [hy]; exact hu_av A3 (by simp))
    (fun e he => by
      simp only [listEdges, List.mem_cons, List.not_mem_nil, or_false] at he
      rw [he]; exact (hu_adj A3.snd (hne_u A3.snd (by simp))).symm)
  let Q4 := appendSuffixPiece A4 [u] (List.cons_ne_nil _ _)
    (by simp)
    (fun y hy => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hy; rw [hy]; exact hu_av A4 (by simp))
    (fun e he => by
      simp only [listEdges, List.mem_cons, List.not_mem_nil, or_false] at he
      rw [he]; exact (hu_adj A4.snd (hne_u A4.snd (by simp))).symm)
  let Q5 := pieceOfList z₁ u [z₂]
    (by simp [hz1_ne_u, hz12, hz2_ne_u.symm])
    (fun e he => by
      simp only [listEdges, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl
      · exact (hu_adj z₁ hz1_ne_u).symm
      · exact hu_adj z₂ hz2_ne_u)
  -- The 8 endpoints of the edges at `u` are `[A1.snd, x₁, A2.snd, x₂, A3.snd, A4.snd, z₁, z₂]`, which is a permutation of `hnd8`!
  have hperm8 : [A1.snd, x₁, A2.snd, x₂, A3.snd, A4.snd, z₁, z₂].Perm
      [A1.fst, A1.snd, A2.fst, A2.snd, A3.fst, A3.snd, A4.fst, A4.snd] := by
    have h1 : [A1.snd, x₁, A2.snd, x₂, A3.snd, A4.snd, z₁, z₂].Perm
        ([x₁, x₂, z₁, z₂] ++ [A1.snd, A2.snd, A3.snd, A4.snd]) := by
      -- Move `x₁, x₂, z₁, z₂` to the front by explicit transpositions!
      have ha : [A1.snd, x₁, A2.snd, x₂, A3.snd, A4.snd, z₁, z₂].Perm [x₁, A1.snd, A2.snd, x₂, A3.snd, A4.snd, z₁, z₂] :=
        List.Perm.swap _ _ _
      have hb : [x₁, A1.snd, A2.snd, x₂, A3.snd, A4.snd, z₁, z₂].Perm [x₁, x₂, A1.snd, A2.snd, A3.snd, A4.snd, z₁, z₂] :=
        List.Perm.cons x₁ ((List.Perm.cons A1.snd (List.Perm.swap _ _ _)).trans (List.Perm.swap _ _ _))
      have hc : [A1.snd, A2.snd, A3.snd, A4.snd, z₁, z₂].Perm [z₁, z₂, A1.snd, A2.snd, A3.snd, A4.snd] := by
        simpa using (List.perm_append_comm (l₁ := [A1.snd, A2.snd, A3.snd, A4.snd]) (l₂ := [z₁, z₂]))
      exact ha.trans (hb.trans (List.Perm.cons x₁ (List.Perm.cons x₂ hc)))
    have h2 : ([A1.fst, A2.fst, A3.fst, A4.fst] ++ [A1.snd, A2.snd, A3.snd, A4.snd]).Perm
        [A1.fst, A1.snd, A2.fst, A2.snd, A3.fst, A3.snd, A4.fst, A4.snd] := by
      have s1 : [A2.fst, A3.fst, A4.fst, A1.snd, A2.snd, A3.snd, A4.snd].Perm
          [A1.snd, A2.fst, A3.fst, A4.fst, A2.snd, A3.snd, A4.snd] := by
        have := List.perm_append_comm (l₁ := [A2.fst, A3.fst, A4.fst]) (l₂ := [A1.snd])
        simpa using this.append_right [A2.snd, A3.snd, A4.snd]
      have s2 : [A3.fst, A4.fst, A2.snd, A3.snd, A4.snd].Perm [A2.snd, A3.fst, A4.fst, A3.snd, A4.snd] := by
        have := List.perm_append_comm (l₁ := [A3.fst, A4.fst]) (l₂ := [A2.snd])
        simpa using this.append_right [A3.snd, A4.snd]
      have s3 : [A4.fst, A3.snd, A4.snd].Perm [A3.snd, A4.fst, A4.snd] := List.Perm.swap _ _ _
      exact List.Perm.cons A1.fst (s1.trans (List.Perm.cons A1.snd (List.Perm.cons A2.fst
        (s2.trans (List.Perm.cons A2.snd (List.Perm.cons A3.fst s3))))))
    exact h1.trans ((hperm.append_right _).trans h2)
  have hnd_u8 : [A1.snd, x₁, A2.snd, x₂, A3.snd, A4.snd, z₁, z₂].Nodup := hperm8.nodup_iff.mpr hnd8
  -- Helper: any edge touching `u` is disjoint from every `Aᵢ`!
  have hA_not_u : ∀ (A : PathPiece B), u ∉ A.walk.support → ∀ e, e ∈ A.walk.toSubgraph.edgeSet → u ∉ e := by
    intro A hav e he hue
    induction e using Sym2.ind with | _ a b =>
    have he' := (Walk.mem_edges_toSubgraph _).mp he
    rcases Sym2.mem_iff.mp hue with rfl | rfl
    · exact hav (Walk.fst_mem_support_of_mem_edges A.walk he')
    · exact hav (Walk.snd_mem_support_of_mem_edges A.walk he')
  have hstar_eq : ∀ a b : W, s(u, a) = s(u, b) → a = b := fun a b h => by
    have hm : a ∈ s(u, b) := by rw [← h]; simp
    rcases Sym2.mem_iff.mp hm with rfl | rfl
    · have hm2 : b ∈ s(a, a) := by rw [h]; simp
      exact (Sym2.mem_iff.mp hm2).elim Eq.symm Eq.symm
    · rfl
  -- Edge set descriptions of Q1..Q5:
  have hQ1e : ∀ e, e ∈ Q1.walk.toSubgraph.edgeSet ↔ e ∈ A1.walk.toSubgraph.edgeSet ∨ e = s(u, A1.snd) ∨ e = s(u, x₁) := fun e => by
    dsimp only [Q1]; rw [appendSuffixPiece_edgeSet]
    simp only [listEdges, List.mem_cons, List.not_mem_nil, or_false, Sym2.eq_swap]
  have hQ2e : ∀ e, e ∈ Q2.walk.toSubgraph.edgeSet ↔ e ∈ A2.walk.toSubgraph.edgeSet ∨ e = s(u, A2.snd) ∨ e = s(u, x₂) := fun e => by
    dsimp only [Q2]; rw [appendSuffixPiece_edgeSet]
    simp only [listEdges, List.mem_cons, List.not_mem_nil, or_false, Sym2.eq_swap]
  have hQ3e : ∀ e, e ∈ Q3.walk.toSubgraph.edgeSet ↔ e ∈ A3.walk.toSubgraph.edgeSet ∨ e = s(u, A3.snd) := fun e => by
    dsimp only [Q3]; rw [appendSuffixPiece_edgeSet]
    simp only [listEdges, List.mem_cons, List.not_mem_nil, or_false, Sym2.eq_swap]
  have hQ4e : ∀ e, e ∈ Q4.walk.toSubgraph.edgeSet ↔ e ∈ A4.walk.toSubgraph.edgeSet ∨ e = s(u, A4.snd) := fun e => by
    dsimp only [Q4]; rw [appendSuffixPiece_edgeSet]
    simp only [listEdges, List.mem_cons, List.not_mem_nil, or_false, Sym2.eq_swap]
  have hQ5e : ∀ e, e ∈ Q5.walk.toSubgraph.edgeSet ↔ e = s(u, z₁) ∨ e = s(u, z₂) := fun e => by
    rw [Walk.mem_edges_toSubgraph, pieceOfList_edges]
    simp only [listEdges, List.mem_cons, List.not_mem_nil, or_false, Sym2.eq_swap]
  -- Disjointness helper using `hnd_u8`!
  have hdisj_star : ∀ (xs ys : List W), (∀ a ∈ xs, ∀ b ∈ ys, a ≠ b) →
      ∀ (P Q : PathPiece B) (RA RB : Option (PathPiece B)),
      (∀ e, e ∈ P.walk.toSubgraph.edgeSet ↔ (match RA with | some A => e ∈ A.walk.toSubgraph.edgeSet | none => False) ∨ ∃ a ∈ xs, e = s(u, a)) →
      (∀ e, e ∈ Q.walk.toSubgraph.edgeSet ↔ (match RB with | some A => e ∈ A.walk.toSubgraph.edgeSet | none => False) ∨ ∃ b ∈ ys, e = s(u, b)) →
      (match RA, RB with | some A, some B' => Disjoint A.walk.toSubgraph.edgeSet B'.walk.toSubgraph.edgeSet | _, _ => True) →
      (match RA with | some A => u ∉ A.walk.support | none => True) →
      (match RB with | some B' => u ∉ B'.walk.support | none => True) →
      Disjoint P.walk.toSubgraph.edgeSet Q.walk.toSubgraph.edgeSet := by
    intro xs ys hxy P Q RA RB hP hQ hdRA havA havB
    rw [Set.disjoint_left]; intro e heP heQ
    rw [hP] at heP; rw [hQ] at heQ
    rcases heP with hA | ⟨a, ha, rfl⟩ <;> rcases heQ with hB | ⟨b, hb, hEq⟩
    · cases RA <;> cases RB <;> first | exact hA | exact hB | exact Set.disjoint_left.mp hdRA hA hB
    · cases RA with
      | none => exact hA
      | some A => exact hA_not_u A havA _ hA (by rw [hEq]; simp)
    · cases RB with
      | none => exact hB
      | some B' => exact hA_not_u B' havB _ hB (by simp)
    · exact hxy a ha b hb (hstar_eq a b hEq)
  have hdisj_lists : ∀ {l₁ l₂ : List W}, (l₁ ++ l₂).Nodup → ∀ a ∈ l₁, ∀ b ∈ l₂, a ≠ b := fun hnd a ha b hb =>
    (List.nodup_append.mp hnd).2.2 a ha b hb
  -- Extract pairwise disjointness among the 5 star-neighbor buckets from `hnd_u8`!
  have hdisj_of_u8 : ∀ (xs ys : List W),
      (b1 : List W) → (b2 : List W) → (b3 : List W) → (b4 : List W) → (b5 : List W) →
      True := fun _ _ _ _ _ _ _ => trivial
  clear hdisj_of_u8
  have h1_2345 := (List.nodup_append.mp (show ([A1.snd, x₁] ++ ([A2.snd, x₂] ++ ([A3.snd] ++ ([A4.snd] ++ [z₁, z₂])))).Nodup from hnd_u8))
  have h2_345 := List.nodup_append.mp h1_2345.2.1
  have h3_45 := List.nodup_append.mp h2_345.2.1
  have h4_5 := List.nodup_append.mp h3_45.2.1
  have hb12 : ∀ a ∈ [A1.snd, x₁], ∀ b ∈ [A2.snd, x₂], a ≠ b := fun a ha b hb =>
    h1_2345.2.2 a ha b (List.mem_append_left _ hb)
  have hb13 : ∀ a ∈ [A1.snd, x₁], ∀ b ∈ [A3.snd], a ≠ b := fun a ha b hb =>
    h1_2345.2.2 a ha b (List.mem_append_right _ (List.mem_append_left _ hb))
  have hb14 : ∀ a ∈ [A1.snd, x₁], ∀ b ∈ [A4.snd], a ≠ b := fun a ha b hb =>
    h1_2345.2.2 a ha b (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ hb)))
  have hb15 : ∀ a ∈ [A1.snd, x₁], ∀ b ∈ [z₁, z₂], a ≠ b := fun a ha b hb =>
    h1_2345.2.2 a ha b (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ hb)))
  have hb23 : ∀ a ∈ [A2.snd, x₂], ∀ b ∈ [A3.snd], a ≠ b := fun a ha b hb =>
    h2_345.2.2 a ha b (List.mem_append_left _ hb)
  have hb24 : ∀ a ∈ [A2.snd, x₂], ∀ b ∈ [A4.snd], a ≠ b := fun a ha b hb =>
    h2_345.2.2 a ha b (List.mem_append_right _ (List.mem_append_left _ hb))
  have hb25 : ∀ a ∈ [A2.snd, x₂], ∀ b ∈ [z₁, z₂], a ≠ b := fun a ha b hb =>
    h2_345.2.2 a ha b (List.mem_append_right _ (List.mem_append_right _ hb))
  have hb34 : ∀ a ∈ [A3.snd], ∀ b ∈ [A4.snd], a ≠ b := fun a ha b hb =>
    h3_45.2.2 a ha b (List.mem_append_left _ hb)
  have hb35 : ∀ a ∈ [A3.snd], ∀ b ∈ [z₁, z₂], a ≠ b := fun a ha b hb =>
    h3_45.2.2 a ha b (List.mem_append_right _ hb)
  have hb45 : ∀ a ∈ [A4.snd], ∀ b ∈ [z₁, z₂], a ≠ b := h4_5.2.2
  have hQ1e' : ∀ e, e ∈ Q1.walk.toSubgraph.edgeSet ↔ e ∈ A1.walk.toSubgraph.edgeSet ∨ ∃ a ∈ [A1.snd, x₁], e = s(u, a) := fun e => by
    rw [hQ1e]; simp
  have hQ2e' : ∀ e, e ∈ Q2.walk.toSubgraph.edgeSet ↔ e ∈ A2.walk.toSubgraph.edgeSet ∨ ∃ a ∈ [A2.snd, x₂], e = s(u, a) := fun e => by
    rw [hQ2e]; simp
  have hQ3e' : ∀ e, e ∈ Q3.walk.toSubgraph.edgeSet ↔ e ∈ A3.walk.toSubgraph.edgeSet ∨ ∃ a ∈ [A3.snd], e = s(u, a) := fun e => by
    rw [hQ3e]; simp
  have hQ4e' : ∀ e, e ∈ Q4.walk.toSubgraph.edgeSet ↔ e ∈ A4.walk.toSubgraph.edgeSet ∨ ∃ a ∈ [A4.snd], e = s(u, a) := fun e => by
    rw [hQ4e]; simp
  have hQ5e' : ∀ e, e ∈ Q5.walk.toSubgraph.edgeSet ↔ False ∨ ∃ a ∈ [z₁, z₂], e = s(u, a) := fun e => by
    rw [hQ5e]; simp
  simp only [PairwiseEdgeDisj, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false] at hpd
  let L : List (PathPiece B) := [Q1, Q2, Q3, Q4, Q5]
  have hpdL : PairwiseEdgeDisj L := by
    simp only [L, PairwiseEdgeDisj, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false]
    refine ⟨?_, ?_, ?_, ?_, ?_, List.Pairwise.nil⟩
    · rintro Q (rfl | rfl | rfl | rfl)
      · exact hdisj_star [A1.snd, x₁] [A2.snd, x₂] hb12 Q1 Q2 (some A1) (some A2) hQ1e' hQ2e' (hpd.1 A2 (Or.inl rfl)) (hu_av A1 (by simp)) (hu_av A2 (by simp))
      · exact hdisj_star [A1.snd, x₁] [A3.snd] hb13 Q1 Q3 (some A1) (some A3) hQ1e' hQ3e' (hpd.1 A3 (Or.inr (Or.inl rfl))) (hu_av A1 (by simp)) (hu_av A3 (by simp))
      · exact hdisj_star [A1.snd, x₁] [A4.snd] hb14 Q1 Q4 (some A1) (some A4) hQ1e' hQ4e' (hpd.1 A4 (Or.inr (Or.inr rfl))) (hu_av A1 (by simp)) (hu_av A4 (by simp))
      · exact hdisj_star [A1.snd, x₁] [z₁, z₂] hb15 Q1 Q5 (some A1) none hQ1e' hQ5e' trivial (hu_av A1 (by simp)) trivial
    · rintro Q (rfl | rfl | rfl)
      · exact hdisj_star [A2.snd, x₂] [A3.snd] hb23 Q2 Q3 (some A2) (some A3) hQ2e' hQ3e' (hpd.2.1 A3 (Or.inl rfl)) (hu_av A2 (by simp)) (hu_av A3 (by simp))
      · exact hdisj_star [A2.snd, x₂] [A4.snd] hb24 Q2 Q4 (some A2) (some A4) hQ2e' hQ4e' (hpd.2.1 A4 (Or.inr rfl)) (hu_av A2 (by simp)) (hu_av A4 (by simp))
      · exact hdisj_star [A2.snd, x₂] [z₁, z₂] hb25 Q2 Q5 (some A2) none hQ2e' hQ5e' trivial (hu_av A2 (by simp)) trivial
    · rintro Q (rfl | rfl)
      · exact hdisj_star [A3.snd] [A4.snd] hb34 Q3 Q4 (some A3) (some A4) hQ3e' hQ4e' (hpd.2.2.1 A4 rfl) (hu_av A3 (by simp)) (hu_av A4 (by simp))
      · exact hdisj_star [A3.snd] [z₁, z₂] hb35 Q3 Q5 (some A3) none hQ3e' hQ5e' trivial (hu_av A3 (by simp)) trivial
    · rintro Q rfl
      exact hdisj_star [A4.snd] [z₁, z₂] hb45 Q4 Q5 (some A4) none hQ4e' hQ5e' trivial (hu_av A4 (by simp)) trivial
    · intro _ h; exact h.elim
  -- Every vertex `w ≠ u` lies in `[A1.snd, x₁, A2.snd, x₂, A3.snd, A4.snd, z₁, z₂]`!
  have hall_u8 : ∀ w : W, w ≠ u → w ∈ [A1.snd, x₁, A2.snd, x₂, A3.snd, A4.snd, z₁, z₂] := by
    intro w hwu
    have hfin : [A1.snd, x₁, A2.snd, x₂, A3.snd, A4.snd, z₁, z₂].toFinset = Finset.univ.erase u := by
      refine Finset.eq_of_subset_of_card_le (fun z hz => ?_) ?_
      · have hz8 := hperm8.subset (List.mem_toFinset.mp hz)
        exact Finset.mem_erase.mpr ⟨hne_u z hz8, Finset.mem_univ _⟩
      · rw [List.toFinset_card_of_nodup hnd_u8, Finset.card_erase_of_mem (Finset.mem_univ u),
          Finset.card_univ, hcard]; rfl
    exact List.mem_toFinset.mp (hfin ▸ Finset.mem_erase.mpr ⟨hwu, Finset.mem_univ _⟩)
  have huL : edgeUnion L = B.edgeSet := by
    ext e; constructor
    · intro he
      rcases Set.mem_iUnion₂.mp he with ⟨P, _, hP⟩
      exact P.walk.edges_subset_edgeSet ((Walk.mem_edges_toSubgraph _).mp hP)
    · intro he
      by_cases hue : u ∈ e
      · induction e using Sym2.ind with | _ a b =>
        have hne : a ≠ b := he.ne
        have heq_star : ∃ w : W, w ≠ u ∧ s(a, b) = s(u, w) := by
          rcases Sym2.mem_iff.mp hue with rfl | rfl
          · exact ⟨b, hne.symm, rfl⟩
          · exact ⟨a, hne, Sym2.eq_swap⟩
        rcases heq_star with ⟨w, hwu, hsw⟩
        rw [hsw]
        have hw := hall_u8 w hwu
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact Set.mem_iUnion₂.mpr ⟨Q1, by simp [L], (hQ1e _).mpr (Or.inr (Or.inl rfl))⟩
        · exact Set.mem_iUnion₂.mpr ⟨Q1, by simp [L], (hQ1e _).mpr (Or.inr (Or.inr rfl))⟩
        · exact Set.mem_iUnion₂.mpr ⟨Q2, by simp [L], (hQ2e _).mpr (Or.inr (Or.inl rfl))⟩
        · exact Set.mem_iUnion₂.mpr ⟨Q2, by simp [L], (hQ2e _).mpr (Or.inr (Or.inr rfl))⟩
        · exact Set.mem_iUnion₂.mpr ⟨Q3, by simp [L], (hQ3e _).mpr (Or.inr rfl)⟩
        · exact Set.mem_iUnion₂.mpr ⟨Q4, by simp [L], (hQ4e _).mpr (Or.inr rfl)⟩
        · exact Set.mem_iUnion₂.mpr ⟨Q5, by simp [L], (hQ5e _).mpr (Or.inl rfl)⟩
        · exact Set.mem_iUnion₂.mpr ⟨Q5, by simp [L], (hQ5e _).mpr (Or.inr rfl)⟩
      · rcases Set.mem_iUnion₂.mp (hcov e he hue) with ⟨P, hP, heP⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hP
        rcases hP with rfl | rfl | rfl | rfl
        · exact Set.mem_iUnion₂.mpr ⟨Q1, by simp [L], (hQ1e _).mpr (Or.inl heP)⟩
        · exact Set.mem_iUnion₂.mpr ⟨Q2, by simp [L], (hQ2e _).mpr (Or.inl heP)⟩
        · exact Set.mem_iUnion₂.mpr ⟨Q3, by simp [L], (hQ3e _).mpr (Or.inl heP)⟩
        · exact Set.mem_iUnion₂.mpr ⟨Q4, by simp [L], (hQ4e _).mpr (Or.inl heP)⟩
  -- Compute `endCount L v` cleanly: endpoints are `(A1.fst, x₁), (A2.fst, x₂), (A3.fst, u), (A4.fst, u), (z₁, z₂)`!
  have hec : ∀ v : W, endCount L v = if v ∈ ({u, A1.fst, A2.fst, A3.fst, A4.fst} : Finset W) then 2 else 0 := by
    intro v
    have h1 : Q1.fst = A1.fst ∧ Q1.snd = x₁ := ⟨rfl, rfl⟩
    have h2 : Q2.fst = A2.fst ∧ Q2.snd = x₂ := ⟨rfl, rfl⟩
    have h3 : Q3.fst = A3.fst ∧ Q3.snd = u := ⟨rfl, rfl⟩
    have h4 : Q4.fst = A4.fst ∧ Q4.snd = u := ⟨rfl, rfl⟩
    have h5 : Q5.fst = z₁ ∧ Q5.snd = z₂ := ⟨rfl, rfl⟩
    -- Notice the multiset of 10 endpoints = `[A1.fst, A2.fst, A3.fst, A4.fst, u] ++ [x₁, x₂, z₁, z₂, u]`!
    have hcount_eq : endCount L v =
        ([A1.fst, A2.fst, A3.fst, A4.fst, u].count v) + ([x₁, x₂, z₁, z₂, u].count v) := by
      have hL1 : endCount L v =
          (if v = A1.fst ∨ v = x₁ then 1 else 0) + (if v = A2.fst ∨ v = x₂ then 1 else 0) +
          (if v = A3.fst ∨ v = u then 1 else 0) + (if v = A4.fst ∨ v = u then 1 else 0) +
          (if v = z₁ ∨ v = z₂ then 1 else 0) := by
        simp only [endCount, L, List.countP_cons, List.countP_nil, h1.1, h1.2, h2.1, h2.2,
          h3.1, h3.2, h4.1, h4.2, h5.1, h5.2, decide_eq_true_eq]
        omega
      have hne_q1 : A1.fst ≠ x₁ := fun h => hx1_not (h ▸ Walk.start_mem_support A1.walk)
      have hne_q2 : A2.fst ≠ x₂ := fun h => hx2_not (h ▸ Walk.start_mem_support A2.walk)
      have hne_q3 : A3.fst ≠ u := hne_u A3.fst (by simp)
      have hne_q4 : A4.fst ≠ u := hne_u A4.fst (by simp)
      have hsplit : ∀ a b : W, a ≠ b →
          (if v = a ∨ v = b then 1 else 0) = (if v = a then 1 else 0) + (if v = b then 1 else 0) := by
        intro a b hab; by_cases ha : v = a
        · subst ha; simp [hab]
        · by_cases hb : v = b
          · subst hb; simp [hab.symm]
          · simp [ha, hb]
      rw [hL1, hsplit _ _ hne_q1, hsplit _ _ hne_q2, hsplit _ _ hne_q3, hsplit _ _ hne_q4, hsplit _ _ hz12]
      simp only [List.count_cons, List.count_nil, beq_iff_eq]
      have heq_sym : ∀ a : W, (if a = v then 1 else 0) = (if v = a then 1 else 0) := fun a => by
        by_cases h : v = a <;> simp [h, eq_comm]
      simp only [heq_sym]; omega
    have hcnt_perm : List.count v [x₁, x₂, z₁, z₂, u] = List.count v [A1.fst, A2.fst, A3.fst, A4.fst, u] :=
      (hperm.append_right [u]).count_eq v
    rw [hcount_eq, hcnt_perm]
    have hnd5 : [A1.fst, A2.fst, A3.fst, A4.fst, u].Nodup := by
      have hp : [A1.fst, A2.fst, A3.fst, A4.fst, u].Perm (u :: [A1.fst, A2.fst, A3.fst, A4.fst]) :=
        List.perm_append_comm (l₁ := [A1.fst, A2.fst, A3.fst, A4.fst]) (l₂ := [u])
      refine hp.nodup_iff.mpr (List.nodup_cons.mpr ⟨?_, hnd4⟩)
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
      exact ⟨(hne_u A1.fst (by simp)).symm, (hne_u A2.fst (by simp)).symm,
        (hne_u A3.fst (by simp)).symm, (hne_u A4.fst (by simp)).symm⟩
    have hc : [A1.fst, A2.fst, A3.fst, A4.fst, u].count v =
        if v ∈ ({u, A1.fst, A2.fst, A3.fst, A4.fst} : Finset W) then 1 else 0 := by
      by_cases hv : v ∈ [A1.fst, A2.fst, A3.fst, A4.fst, u]
      · rw [List.Nodup.count hnd5, if_pos hv, if_pos (by simpa [or_comm, or_left_comm, or_assoc] using hv)]
      · rw [List.count_eq_zero.mpr hv, if_neg (by simpa [or_comm, or_left_comm, or_assoc] using hv)]
    rw [hc]; split_ifs <;> omega
  refine ⟨L, ⟨⟨hpdL, huL⟩, ?_, ?_⟩, ?_⟩
  · intro v hodd; exact absurd (hall_ev v) (Nat.not_even_iff_odd.mpr hodd)
  · intro v _; rw [hec v]; split_ifs <;> simp
  · intro v hv; have h2 := (mem_evenSupport.mp hv).2; rw [hec v] at h2
    by_contra hnot; simp [hnot] at h2

/-- **Universal `P₂`-Split 5-Path Clean Lift (`clean5_of_univ_p2_split`):**
When `A1` is the single edge `s(A1.fst, A1.snd)`, `A1.fst` is strictly internal in `A2`,
`A1.snd ∉ A2.walk.support`, and `A2` splits at `A1.fst` into `(P2A, P2B)` with `A3.fst ∉ P2A.walk.support`,
builds a clean 5-path decomposition `L` with `evenSupport B L ⊆ {u, A1.fst, A2.fst, A3.fst, A4.fst}`! -/
private lemma clean5_of_univ_p2_split {W : Type*} [Fintype W] [DecidableEq W]
    {B : SimpleGraph W} [DecidableRel B.Adj]
    (hcard : Fintype.card W = 9)
    (hall_ev : ∀ v : W, Even (B.degree v))
    {u : W} (hu_adj : ∀ w : W, w ≠ u → B.Adj u w)
    (A1 A2 A3 A4 : PathPiece B)
    (hpd : PairwiseEdgeDisj [A1, A2, A3, A4])
    (hu_av : ∀ P ∈ ([A1, A2, A3, A4] : List (PathPiece B)), u ∉ P.walk.support)
    (hcov : ∀ e ∈ B.edgeSet, u ∉ e → e ∈ edgeUnion [A1, A2, A3, A4])
    (hnd8 : [A1.fst, A1.snd, A2.fst, A2.snd, A3.fst, A3.snd, A4.fst, A4.snd].Nodup)
    (hA1_edge : ∀ e, e ∈ A1.walk.toSubgraph.edgeSet ↔ e = s(A1.fst, A1.snd))
    (hA1_adj : B.Adj A1.fst A1.snd)
    (hw_in : A1.fst ∈ A2.walk.support)
    (hb1_not : A1.snd ∉ A2.walk.support)
    (P2A P2B : PathPiece B)
    (hP2A_ends : P2A.fst = A2.fst ∧ P2A.snd = A1.fst)
    (hP2B_ends : P2B.fst = A1.fst ∧ P2B.snd = A2.snd)
    (hP2_disj : Disjoint P2A.walk.toSubgraph.edgeSet P2B.walk.toSubgraph.edgeSet)
    (hP2_union : ∀ e, e ∈ A2.walk.toSubgraph.edgeSet ↔ e ∈ P2A.walk.toSubgraph.edgeSet ∨ e ∈ P2B.walk.toSubgraph.edgeSet)
    (hP2A_sub : ∀ x, x ∈ P2A.walk.support → x ∈ A2.walk.support)
    (hP2B_sub : ∀ x, x ∈ P2B.walk.support → x ∈ A2.walk.support)
    (hP2_inter : ∀ x, x ∈ P2A.walk.support → x ∈ P2B.walk.support → x = A1.fst)
    (ha3_not_P2A : A3.fst ∉ P2A.walk.support) :
    ∃ L : List (PathPiece B),
      IsCleanDecomp B L ∧
      evenSupport B L ⊆ {u, A1.fst, A2.fst, A3.fst, A4.fst} := by
  have hne_u : ∀ w ∈ [A1.fst, A1.snd, A2.fst, A2.snd, A3.fst, A3.snd, A4.fst, A4.snd], w ≠ u := by
    intro w hw hwu; subst hwu
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with h | h | h | h | h | h | h | h
    · exact hu_av A1 (by simp) (h ▸ Walk.start_mem_support A1.walk)
    · exact hu_av A1 (by simp) (h ▸ Walk.end_mem_support A1.walk)
    · exact hu_av A2 (by simp) (h ▸ Walk.start_mem_support A2.walk)
    · exact hu_av A2 (by simp) (h ▸ Walk.end_mem_support A2.walk)
    · exact hu_av A3 (by simp) (h ▸ Walk.start_mem_support A3.walk)
    · exact hu_av A3 (by simp) (h ▸ Walk.end_mem_support A3.walk)
    · exact hu_av A4 (by simp) (h ▸ Walk.start_mem_support A4.walk)
    · exact hu_av A4 (by simp) (h ▸ Walk.end_mem_support A4.walk)
  have hnd4 : [A1.fst, A2.fst, A3.fst, A4.fst].Nodup :=
    hnd8.sublist (List.Sublist.cons_cons _ (List.Sublist.cons _ (List.Sublist.cons_cons _ (List.Sublist.cons _
      (List.Sublist.cons_cons _ (List.Sublist.cons _ (List.Sublist.cons_cons _ (List.Sublist.cons _ List.Sublist.slnil))))))))
  have ha2_ne_a1 : A2.fst ≠ A1.fst := by
    have := hnd4.sublist (List.Sublist.cons_cons _ (List.Sublist.cons_cons _ (List.Sublist.cons _ (List.Sublist.cons _ List.Sublist.slnil))))
    simp at this; exact Ne.symm this
  have ha2_not_P2B : A2.fst ∉ P2B.walk.support := fun h =>
    ha2_ne_a1 (hP2_inter A2.fst (hP2A_ends.1 ▸ Walk.start_mem_support P2A.walk) h)
  have hb1_ne_a3 : A1.snd ≠ A3.fst := by
    have := hnd8.sublist (List.Sublist.cons _ (List.Sublist.cons_cons _ (List.Sublist.cons _ (List.Sublist.cons _
      (List.Sublist.cons_cons _ (List.Sublist.cons _ (List.Sublist.cons _ (List.Sublist.cons _ List.Sublist.slnil))))))))
    simp at this; exact this
  have ha4_ne_a1 : A4.fst ≠ A1.fst := by
    have := hnd4.sublist (List.Sublist.cons_cons _ (List.Sublist.cons _ (List.Sublist.cons _ (List.Sublist.cons_cons _ List.Sublist.slnil))))
    simp at this; exact Ne.symm this
  let Q1 := appendSuffixPiece P2A [A1.snd, u, A3.fst] (List.cons_ne_nil _ _)
    (by simp [hne_u A1.snd (by simp), hb1_ne_a3, (hne_u A3.fst (by simp)).symm])
    (fun y hy => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl | rfl
      · exact fun h => hb1_not (hP2A_sub _ h)
      · exact fun h => hu_av A2 (by simp) (hP2A_sub _ h)
      · exact ha3_not_P2A)
    (fun e he => by
      have hl : listEdges (P2A.snd :: [A1.snd, u, A3.fst]) = [s(A1.fst, A1.snd), s(A1.snd, u), s(u, A3.fst)] := by
        rw [hP2A_ends.2]; rfl
      rw [hl] at he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl
      · exact hA1_adj
      · exact (hu_adj A1.snd (hne_u A1.snd (by simp))).symm
      · exact hu_adj A3.fst (hne_u A3.fst (by simp)))
  let Q2 := appendSuffixPiece P2B [u, A2.fst] (List.cons_ne_nil _ _)
    (by simp [(hne_u A2.fst (by simp)).symm])
    (fun y hy => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl
      · exact fun h => hu_av A2 (by simp) (hP2B_sub _ h)
      · exact ha2_not_P2B)
    (fun e he => by
      have hl : listEdges (P2B.snd :: [u, A2.fst]) = [s(A2.snd, u), s(u, A2.fst)] := by
        rw [hP2B_ends.2]; rfl
      rw [hl] at he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl
      · exact (hu_adj A2.snd (hne_u A2.snd (by simp))).symm
      · exact hu_adj A2.fst (hne_u A2.fst (by simp)))
  let Q3 := appendSuffixPiece A3 [u] (List.cons_ne_nil _ _)
    (by simp)
    (fun y hy => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hy; rw [hy]; exact hu_av A3 (by simp))
    (fun e he => by
      simp only [listEdges, List.mem_cons, List.not_mem_nil, or_false] at he
      rw [he]; exact (hu_adj A3.snd (hne_u A3.snd (by simp))).symm)
  let Q4 := appendSuffixPiece A4 [u] (List.cons_ne_nil _ _)
    (by simp)
    (fun y hy => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hy; rw [hy]; exact hu_av A4 (by simp))
    (fun e he => by
      simp only [listEdges, List.mem_cons, List.not_mem_nil, or_false] at he
      rw [he]; exact (hu_adj A4.snd (hne_u A4.snd (by simp))).symm)
  let Q5 := pieceOfList A4.fst u [A1.fst]
    (by simp [hne_u A4.fst (by simp), ha4_ne_a1, (hne_u A1.fst (by simp)).symm])
    (fun e he => by
      simp only [listEdges, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl
      · exact (hu_adj A4.fst (hne_u A4.fst (by simp))).symm
      · exact hu_adj A1.fst (hne_u A1.fst (by simp)))
  -- Edge set descriptions of Q1..Q5:
  have hQ1e : ∀ e, e ∈ Q1.walk.toSubgraph.edgeSet ↔
      (e ∈ P2A.walk.toSubgraph.edgeSet ∨ e ∈ A1.walk.toSubgraph.edgeSet) ∨ e = s(u, A1.snd) ∨ e = s(u, A3.fst) := fun e => by
    dsimp only [Q1]; rw [appendSuffixPiece_edgeSet]
    have hl : listEdges (P2A.snd :: [A1.snd, u, A3.fst]) = [s(A1.fst, A1.snd), s(u, A1.snd), s(u, A3.fst)] := by
      rw [hP2A_ends.2]; simp [listEdges, Sym2.eq_swap]
    rw [hl, hA1_edge]; simp only [List.mem_cons, List.not_mem_nil, or_false]; tauto
  have hQ2e : ∀ e, e ∈ Q2.walk.toSubgraph.edgeSet ↔
      e ∈ P2B.walk.toSubgraph.edgeSet ∨ e = s(u, A2.snd) ∨ e = s(u, A2.fst) := fun e => by
    dsimp only [Q2]; rw [appendSuffixPiece_edgeSet]
    have hl : listEdges (P2B.snd :: [u, A2.fst]) = [s(u, A2.snd), s(u, A2.fst)] := by
      rw [hP2B_ends.2]; simp [listEdges, Sym2.eq_swap]
    rw [hl]; simp only [List.mem_cons, List.not_mem_nil, or_false]
  have hQ3e : ∀ e, e ∈ Q3.walk.toSubgraph.edgeSet ↔ e ∈ A3.walk.toSubgraph.edgeSet ∨ e = s(u, A3.snd) := fun e => by
    dsimp only [Q3]; rw [appendSuffixPiece_edgeSet]; simp [listEdges, Sym2.eq_swap]
  have hQ4e : ∀ e, e ∈ Q4.walk.toSubgraph.edgeSet ↔ e ∈ A4.walk.toSubgraph.edgeSet ∨ e = s(u, A4.snd) := fun e => by
    dsimp only [Q4]; rw [appendSuffixPiece_edgeSet]; simp [listEdges, Sym2.eq_swap]
  have hQ5e : ∀ e, e ∈ Q5.walk.toSubgraph.edgeSet ↔ e = s(u, A4.fst) ∨ e = s(u, A1.fst) := fun e => by
    rw [Walk.mem_edges_toSubgraph, pieceOfList_edges]; simp [listEdges, Sym2.eq_swap]
  -- Star-edge buckets `[A1.snd, A3.fst]`, `[A2.snd, A2.fst]`, `[A3.snd]`, `[A4.snd]`, `[A4.fst, A1.fst]` are pairwise disjoint (perm of `hnd8`!)!
  have hperm8 : [A1.snd, A3.fst, A2.snd, A2.fst, A3.snd, A4.snd, A4.fst, A1.fst].Perm
      [A1.fst, A1.snd, A2.fst, A2.snd, A3.fst, A3.snd, A4.fst, A4.snd] := by
    have p1 : [A1.snd, A3.fst, A2.snd, A2.fst, A3.snd, A4.snd, A4.fst, A1.fst].Perm
        [A1.fst, A1.snd, A3.fst, A2.snd, A2.fst, A3.snd, A4.snd, A4.fst] := by
      simpa using (List.perm_append_comm (l₁ := [A1.snd, A3.fst, A2.snd, A2.fst, A3.snd, A4.snd, A4.fst]) (l₂ := [A1.fst]))
    have p2 : [A3.fst, A2.snd, A2.fst, A3.snd, A4.snd, A4.fst].Perm [A2.fst, A2.snd, A3.fst, A3.snd, A4.fst, A4.snd] := by
      have q1 : [A3.fst, A2.snd, A2.fst].Perm [A2.fst, A2.snd, A3.fst] :=
        (List.Perm.swap _ _ _).trans ((List.Perm.cons A2.snd (List.Perm.swap _ _ _)).trans (List.Perm.swap _ _ _))
      have q2 : [A3.snd, A4.snd, A4.fst].Perm [A3.snd, A4.fst, A4.snd] := List.Perm.cons _ (List.Perm.swap _ _ _)
      simpa using q1.append q2
    exact p1.trans (List.Perm.cons A1.fst (List.Perm.cons A1.snd p2))
  have hnd_u8 : [A1.snd, A3.fst, A2.snd, A2.fst, A3.snd, A4.snd, A4.fst, A1.fst].Nodup := hperm8.nodup_iff.mpr hnd8
  have hA_not_u : ∀ (A : PathPiece B), u ∉ A.walk.support → ∀ e, e ∈ A.walk.toSubgraph.edgeSet → u ∉ e := by
    intro A hav e he hue
    induction e using Sym2.ind with | _ a b =>
    have he' := (Walk.mem_edges_toSubgraph _).mp he
    rcases Sym2.mem_iff.mp hue with rfl | rfl
    · exact hav (Walk.fst_mem_support_of_mem_edges A.walk he')
    · exact hav (Walk.snd_mem_support_of_mem_edges A.walk he')
  have hstar_eq : ∀ a b : W, s(u, a) = s(u, b) → a = b := fun a b h => by
    have hm : a ∈ s(u, b) := by rw [← h]; simp
    rcases Sym2.mem_iff.mp hm with rfl | rfl
    · have hm2 : b ∈ s(a, a) := by rw [h]; simp
      exact (Sym2.mem_iff.mp hm2).elim Eq.symm Eq.symm
    · rfl
  have h1_2345 := List.nodup_append.mp (show ([A1.snd, A3.fst] ++ ([A2.snd, A2.fst] ++ ([A3.snd] ++ ([A4.snd] ++ [A4.fst, A1.fst])))).Nodup from hnd_u8)
  have h2_345 := List.nodup_append.mp h1_2345.2.1
  have h3_45 := List.nodup_append.mp h2_345.2.1
  have h4_5 := List.nodup_append.mp h3_45.2.1
  have hb12 : ∀ a ∈ [A1.snd, A3.fst], ∀ b ∈ [A2.snd, A2.fst], a ≠ b := fun a ha b hb =>
    h1_2345.2.2 a ha b (List.mem_append_left _ hb)
  have hb13 : ∀ a ∈ [A1.snd, A3.fst], ∀ b ∈ [A3.snd], a ≠ b := fun a ha b hb =>
    h1_2345.2.2 a ha b (List.mem_append_right _ (List.mem_append_left _ hb))
  have hb14 : ∀ a ∈ [A1.snd, A3.fst], ∀ b ∈ [A4.snd], a ≠ b := fun a ha b hb =>
    h1_2345.2.2 a ha b (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ hb)))
  have hb15 : ∀ a ∈ [A1.snd, A3.fst], ∀ b ∈ [A4.fst, A1.fst], a ≠ b := fun a ha b hb =>
    h1_2345.2.2 a ha b (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ hb)))
  have hb23 : ∀ a ∈ [A2.snd, A2.fst], ∀ b ∈ [A3.snd], a ≠ b := fun a ha b hb =>
    h2_345.2.2 a ha b (List.mem_append_left _ hb)
  have hb24 : ∀ a ∈ [A2.snd, A2.fst], ∀ b ∈ [A4.snd], a ≠ b := fun a ha b hb =>
    h2_345.2.2 a ha b (List.mem_append_right _ (List.mem_append_left _ hb))
  have hb25 : ∀ a ∈ [A2.snd, A2.fst], ∀ b ∈ [A4.fst, A1.fst], a ≠ b := fun a ha b hb =>
    h2_345.2.2 a ha b (List.mem_append_right _ (List.mem_append_right _ hb))
  have hb34 : ∀ a ∈ [A3.snd], ∀ b ∈ [A4.snd], a ≠ b := fun a ha b hb =>
    h3_45.2.2 a ha b (List.mem_append_left _ hb)
  have hb35 : ∀ a ∈ [A3.snd], ∀ b ∈ [A4.fst, A1.fst], a ≠ b := fun a ha b hb =>
    h3_45.2.2 a ha b (List.mem_append_right _ hb)
  have hb45 : ∀ a ∈ [A4.snd], ∀ b ∈ [A4.fst, A1.fst], a ≠ b := h4_5.2.2
  -- Prove PairwiseEdgeDisj `[Q1, Q2, Q3, Q4, Q5]`!
  simp only [PairwiseEdgeDisj, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false] at hpd
  have hP2A_sub_A2 : P2A.walk.toSubgraph.edgeSet ⊆ A2.walk.toSubgraph.edgeSet := fun e he => (hP2_union e).mpr (Or.inl he)
  have hP2B_sub_A2 : P2B.walk.toSubgraph.edgeSet ⊆ A2.walk.toSubgraph.edgeSet := fun e he => (hP2_union e).mpr (Or.inr he)
  have hdisj_gen : ∀ (E1 E2 : Set (Sym2 W)) (xs ys : List W),
      (∀ e ∈ E1, u ∉ e) → (∀ e ∈ E2, u ∉ e) → Disjoint E1 E2 → (∀ a ∈ xs, ∀ b ∈ ys, a ≠ b) →
      ∀ (P Q : PathPiece B),
      (∀ e, e ∈ P.walk.toSubgraph.edgeSet ↔ e ∈ E1 ∨ ∃ a ∈ xs, e = s(u, a)) →
      (∀ e, e ∈ Q.walk.toSubgraph.edgeSet ↔ e ∈ E2 ∨ ∃ b ∈ ys, e = s(u, b)) →
      Disjoint P.walk.toSubgraph.edgeSet Q.walk.toSubgraph.edgeSet := by
    intro E1 E2 xs ys hu1 hu2 hdE hxy P Q hP hQ
    rw [Set.disjoint_left]; intro e heP heQ
    rw [hP] at heP; rw [hQ] at heQ
    rcases heP with h1 | ⟨a, ha, rfl⟩ <;> rcases heQ with h2 | ⟨b, hb, hEq⟩
    · exact Set.disjoint_left.mp hdE h1 h2
    · exact hu1 _ h1 (by rw [hEq]; simp)
    · exact hu2 _ h2 (by simp)
    · exact hxy a ha b hb (hstar_eq a b hEq)
  have huE_A1 : ∀ e ∈ A1.walk.toSubgraph.edgeSet, u ∉ e := hA_not_u A1 (hu_av A1 (by simp))
  have huE_A2 : ∀ e ∈ A2.walk.toSubgraph.edgeSet, u ∉ e := hA_not_u A2 (hu_av A2 (by simp))
  have huE_A3 : ∀ e ∈ A3.walk.toSubgraph.edgeSet, u ∉ e := hA_not_u A3 (hu_av A3 (by simp))
  have huE_A4 : ∀ e ∈ A4.walk.toSubgraph.edgeSet, u ∉ e := hA_not_u A4 (hu_av A4 (by simp))
  have huE_1 : ∀ e ∈ P2A.walk.toSubgraph.edgeSet ∪ A1.walk.toSubgraph.edgeSet, u ∉ e := fun e he =>
    he.elim (fun h => huE_A2 e (hP2A_sub_A2 h)) (huE_A1 e)
  have huE_2 : ∀ e ∈ P2B.walk.toSubgraph.edgeSet, u ∉ e := fun e h => huE_A2 e (hP2B_sub_A2 h)
  have hQ1e' : ∀ e, e ∈ Q1.walk.toSubgraph.edgeSet ↔ e ∈ (P2A.walk.toSubgraph.edgeSet ∪ A1.walk.toSubgraph.edgeSet) ∨ ∃ a ∈ [A1.snd, A3.fst], e = s(u, a) := fun e => by
    rw [hQ1e]; simp
  have hQ2e' : ∀ e, e ∈ Q2.walk.toSubgraph.edgeSet ↔ e ∈ P2B.walk.toSubgraph.edgeSet ∨ ∃ a ∈ [A2.snd, A2.fst], e = s(u, a) := fun e => by
    rw [hQ2e]; simp
  have hQ3e' : ∀ e, e ∈ Q3.walk.toSubgraph.edgeSet ↔ e ∈ A3.walk.toSubgraph.edgeSet ∨ ∃ a ∈ [A3.snd], e = s(u, a) := fun e => by
    rw [hQ3e]; simp
  have hQ4e' : ∀ e, e ∈ Q4.walk.toSubgraph.edgeSet ↔ e ∈ A4.walk.toSubgraph.edgeSet ∨ ∃ a ∈ [A4.snd], e = s(u, a) := fun e => by
    rw [hQ4e]; simp
  have hQ5e' : ∀ e, e ∈ Q5.walk.toSubgraph.edgeSet ↔ e ∈ (∅ : Set (Sym2 W)) ∨ ∃ a ∈ [A4.fst, A1.fst], e = s(u, a) := fun e => by
    rw [hQ5e]; simp
  let L : List (PathPiece B) := [Q1, Q2, Q3, Q4, Q5]
  have hpdL : PairwiseEdgeDisj L := by
    simp only [L, PairwiseEdgeDisj, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false]
    refine ⟨?_, ?_, ?_, ?_, ?_, List.Pairwise.nil⟩
    · rintro Q (rfl | rfl | rfl | rfl)
      · exact hdisj_gen _ _ [A1.snd, A3.fst] [A2.snd, A2.fst] huE_1 huE_2
          (Set.disjoint_union_left.mpr ⟨hP2_disj, (hpd.1 A2 (Or.inl rfl)).mono_right hP2B_sub_A2⟩) hb12 Q1 Q2 hQ1e' hQ2e'
      · exact hdisj_gen _ _ [A1.snd, A3.fst] [A3.snd] huE_1 huE_A3
          (Set.disjoint_union_left.mpr ⟨(hpd.2.1 A3 (Or.inl rfl)).mono_left hP2A_sub_A2, hpd.1 A3 (Or.inr (Or.inl rfl))⟩) hb13 Q1 Q3 hQ1e' hQ3e'
      · exact hdisj_gen _ _ [A1.snd, A3.fst] [A4.snd] huE_1 huE_A4
          (Set.disjoint_union_left.mpr ⟨(hpd.2.1 A4 (Or.inr rfl)).mono_left hP2A_sub_A2, hpd.1 A4 (Or.inr (Or.inr rfl))⟩) hb14 Q1 Q4 hQ1e' hQ4e'
      · exact hdisj_gen _ _ [A1.snd, A3.fst] [A4.fst, A1.fst] huE_1 (fun _ h => h.elim) (Set.disjoint_empty _) hb15 Q1 Q5 hQ1e' hQ5e'
    · rintro Q (rfl | rfl | rfl)
      · exact hdisj_gen _ _ [A2.snd, A2.fst] [A3.snd] huE_2 huE_A3 ((hpd.2.1 A3 (Or.inl rfl)).mono_left hP2B_sub_A2) hb23 Q2 Q3 hQ2e' hQ3e'
      · exact hdisj_gen _ _ [A2.snd, A2.fst] [A4.snd] huE_2 huE_A4 ((hpd.2.1 A4 (Or.inr rfl)).mono_left hP2B_sub_A2) hb24 Q2 Q4 hQ2e' hQ4e'
      · exact hdisj_gen _ _ [A2.snd, A2.fst] [A4.fst, A1.fst] huE_2 (fun _ h => h.elim) (Set.disjoint_empty _) hb25 Q2 Q5 hQ2e' hQ5e'
    · rintro Q (rfl | rfl)
      · exact hdisj_gen _ _ [A3.snd] [A4.snd] huE_A3 huE_A4 (hpd.2.2.1 A4 rfl) hb34 Q3 Q4 hQ3e' hQ4e'
      · exact hdisj_gen _ _ [A3.snd] [A4.fst, A1.fst] huE_A3 (fun _ h => h.elim) (Set.disjoint_empty _) hb35 Q3 Q5 hQ3e' hQ5e'
    · rintro Q rfl
      exact hdisj_gen _ _ [A4.snd] [A4.fst, A1.fst] huE_A4 (fun _ h => h.elim) (Set.disjoint_empty _) hb45 Q4 Q5 hQ4e' hQ5e'
    · intro _ h; exact h.elim
  have hall_u8 : ∀ w : W, w ≠ u → w ∈ [A1.snd, A3.fst, A2.snd, A2.fst, A3.snd, A4.snd, A4.fst, A1.fst] := by
    intro w hwu
    have hfin : [A1.snd, A3.fst, A2.snd, A2.fst, A3.snd, A4.snd, A4.fst, A1.fst].toFinset = Finset.univ.erase u := by
      refine Finset.eq_of_subset_of_card_le (fun z hz => ?_) ?_
      · have hz8 := hperm8.subset (List.mem_toFinset.mp hz)
        exact Finset.mem_erase.mpr ⟨hne_u z hz8, Finset.mem_univ _⟩
      · rw [List.toFinset_card_of_nodup hnd_u8, Finset.card_erase_of_mem (Finset.mem_univ u),
          Finset.card_univ, hcard]; rfl
    exact List.mem_toFinset.mp (hfin ▸ Finset.mem_erase.mpr ⟨hwu, Finset.mem_univ _⟩)
  have huL : edgeUnion L = B.edgeSet := by
    ext e; constructor
    · intro he
      rcases Set.mem_iUnion₂.mp he with ⟨P, _, hP⟩
      exact P.walk.edges_subset_edgeSet ((Walk.mem_edges_toSubgraph _).mp hP)
    · intro he
      by_cases hue : u ∈ e
      · induction e using Sym2.ind with | _ a b =>
        have hne : a ≠ b := he.ne
        have heq_star : ∃ w : W, w ≠ u ∧ s(a, b) = s(u, w) := by
          rcases Sym2.mem_iff.mp hue with rfl | rfl
          · exact ⟨b, hne.symm, rfl⟩
          · exact ⟨a, hne, Sym2.eq_swap⟩
        rcases heq_star with ⟨w, hwu, hsw⟩
        rw [hsw]
        have hw := hall_u8 w hwu
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact Set.mem_iUnion₂.mpr ⟨Q1, by simp [L], (hQ1e _).mpr (Or.inr (Or.inl rfl))⟩
        · exact Set.mem_iUnion₂.mpr ⟨Q1, by simp [L], (hQ1e _).mpr (Or.inr (Or.inr rfl))⟩
        · exact Set.mem_iUnion₂.mpr ⟨Q2, by simp [L], (hQ2e _).mpr (Or.inr (Or.inl rfl))⟩
        · exact Set.mem_iUnion₂.mpr ⟨Q2, by simp [L], (hQ2e _).mpr (Or.inr (Or.inr rfl))⟩
        · exact Set.mem_iUnion₂.mpr ⟨Q3, by simp [L], (hQ3e _).mpr (Or.inr rfl)⟩
        · exact Set.mem_iUnion₂.mpr ⟨Q4, by simp [L], (hQ4e _).mpr (Or.inr rfl)⟩
        · exact Set.mem_iUnion₂.mpr ⟨Q5, by simp [L], (hQ5e _).mpr (Or.inl rfl)⟩
        · exact Set.mem_iUnion₂.mpr ⟨Q5, by simp [L], (hQ5e _).mpr (Or.inr rfl)⟩
      · rcases Set.mem_iUnion₂.mp (hcov e he hue) with ⟨P, hP, heP⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hP
        rcases hP with rfl | rfl | rfl | rfl
        · exact Set.mem_iUnion₂.mpr ⟨Q1, by simp [L], (hQ1e _).mpr (Or.inl (Or.inr heP))⟩
        · rcases (hP2_union e).mp heP with hA | hB
          · exact Set.mem_iUnion₂.mpr ⟨Q1, by simp [L], (hQ1e _).mpr (Or.inl (Or.inl hA))⟩
          · exact Set.mem_iUnion₂.mpr ⟨Q2, by simp [L], (hQ2e _).mpr (Or.inl hB)⟩
        · exact Set.mem_iUnion₂.mpr ⟨Q3, by simp [L], (hQ3e _).mpr (Or.inl heP)⟩
        · exact Set.mem_iUnion₂.mpr ⟨Q4, by simp [L], (hQ4e _).mpr (Or.inl heP)⟩
  -- Endpoints of Q1..Q5 are `(A2.fst, A3.fst), (A1.fst, A2.fst), (A3.fst, u), (A4.fst, u), (A4.fst, A1.fst)`!
  have hec : ∀ v : W, endCount L v = if v ∈ ({u, A1.fst, A2.fst, A3.fst, A4.fst} : Finset W) then 2 else 0 := by
    intro v
    have h1 : Q1.fst = A2.fst ∧ Q1.snd = A3.fst := ⟨hP2A_ends.1, rfl⟩
    have h2 : Q2.fst = A1.fst ∧ Q2.snd = A2.fst := ⟨hP2B_ends.1, rfl⟩
    have h3 : Q3.fst = A3.fst ∧ Q3.snd = u := ⟨rfl, rfl⟩
    have h4 : Q4.fst = A4.fst ∧ Q4.snd = u := ⟨rfl, rfl⟩
    have h5 : Q5.fst = A4.fst ∧ Q5.snd = A1.fst := ⟨rfl, rfl⟩
    have ha23 : A2.fst ≠ A3.fst := by
      have := hnd4.sublist (List.Sublist.cons _ (List.Sublist.cons_cons _ (List.Sublist.cons_cons _ (List.Sublist.cons _ List.Sublist.slnil))))
      simp at this; exact this
    have hL1 : endCount L v =
        (if v = A2.fst ∨ v = A3.fst then 1 else 0) + (if v = A1.fst ∨ v = A2.fst then 1 else 0) +
        (if v = A3.fst ∨ v = u then 1 else 0) + (if v = A4.fst ∨ v = u then 1 else 0) +
        (if v = A4.fst ∨ v = A1.fst then 1 else 0) := by
      simp only [endCount, L, List.countP_cons, List.countP_nil, h1.1, h1.2, h2.1, h2.2,
        h3.1, h3.2, h4.1, h4.2, h5.1, h5.2, decide_eq_true_eq]
      omega
    have hsplit : ∀ a b : W, a ≠ b →
        (if v = a ∨ v = b then 1 else 0) = (if v = a then 1 else 0) + (if v = b then 1 else 0) := by
      intro a b hab; by_cases ha : v = a
      · subst ha; simp [hab]
      · by_cases hb : v = b
        · subst hb; simp [hab.symm]
        · simp [ha, hb]
    rw [hL1, hsplit _ _ ha23, hsplit _ _ ha2_ne_a1.symm, hsplit _ _ (hne_u A3.fst (by simp)),
      hsplit _ _ (hne_u A4.fst (by simp)), hsplit _ _ ha4_ne_a1]
    have hnd5 : [u, A1.fst, A2.fst, A3.fst, A4.fst].Nodup := by
      refine List.nodup_cons.mpr ⟨?_, hnd4⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
      exact ⟨(hne_u A1.fst (by simp)).symm, (hne_u A2.fst (by simp)).symm,
        (hne_u A3.fst (by simp)).symm, (hne_u A4.fst (by simp)).symm⟩
    have hcount_eq : (if v = u then 1 else 0) + (if v = A1.fst then 1 else 0) +
        (if v = A2.fst then 1 else 0) + (if v = A3.fst then 1 else 0) + (if v = A4.fst then 1 else 0) =
        if v ∈ ({u, A1.fst, A2.fst, A3.fst, A4.fst} : Finset W) then 1 else 0 := by
      have hc : [u, A1.fst, A2.fst, A3.fst, A4.fst].count v =
          if v ∈ ({u, A1.fst, A2.fst, A3.fst, A4.fst} : Finset W) then 1 else 0 := by
        by_cases hv : v ∈ [u, A1.fst, A2.fst, A3.fst, A4.fst]
        · rw [List.Nodup.count hnd5, if_pos hv, if_pos (by simpa using hv)]
        · rw [List.count_eq_zero.mpr hv, if_neg (by simpa using hv)]
      rw [← hc]
      simp only [List.count_cons, List.count_nil, beq_iff_eq]
      have heq_sym : ∀ a : W, (if a = v then 1 else 0) = (if v = a then 1 else 0) := fun a => by
        by_cases h : v = a <;> simp [h, eq_comm]
      simp only [heq_sym]; omega
    by_cases hv : v ∈ ({u, A1.fst, A2.fst, A3.fst, A4.fst} : Finset W)
    · rw [if_pos hv] at hcount_eq ⊢; omega
    · rw [if_neg hv] at hcount_eq ⊢; omega
  refine ⟨L, ⟨⟨hpdL, huL⟩, ?_, ?_⟩, ?_⟩
  · intro v hodd; exact absurd (hall_ev v) (Nat.not_even_iff_odd.mpr hodd)
  · intro v _; rw [hec v]; split_ifs <;> simp
  · intro v hv; have h2 := (mem_evenSupport.mp hv).2; rw [hec v] at h2
    by_contra hnot; simp [hnot] at h2

/-- Helper: given any 4-tuple `[A1, A2, A3, A4]` with 4 distinct starts and two distinct `x₁, x₂` among
them with `x₁ ∉ A1.support`, `x₂ ∉ A2.support`, builds the remaining pair `(z₁, z₂)` and invokes
`clean5_of_univ_matching2`! -/
private lemma clean5_of_matching2_pair {W : Type*} [Fintype W] [DecidableEq W]
    {B : SimpleGraph W} [DecidableRel B.Adj]
    (hcard : Fintype.card W = 9)
    (hall_ev : ∀ v : W, Even (B.degree v))
    {u : W} (hu_adj : ∀ w : W, w ≠ u → B.Adj u w)
    (A1 A2 A3 A4 : PathPiece B)
    (hpd : PairwiseEdgeDisj [A1, A2, A3, A4])
    (hu_av : ∀ P ∈ ([A1, A2, A3, A4] : List (PathPiece B)), u ∉ P.walk.support)
    (hcov : ∀ e ∈ B.edgeSet, u ∉ e → e ∈ edgeUnion [A1, A2, A3, A4])
    (hnd8 : [A1.fst, A1.snd, A2.fst, A2.snd, A3.fst, A3.snd, A4.fst, A4.snd].Nodup)
    {x₁ x₂ : W} (hx1_mem : x₁ ∈ [A1.fst, A2.fst, A3.fst, A4.fst])
    (hx2_mem : x₂ ∈ [A1.fst, A2.fst, A3.fst, A4.fst])
    (hx12 : x₁ ≠ x₂)
    (hx1_not : x₁ ∉ A1.walk.support)
    (hx2_not : x₂ ∉ A2.walk.support) :
    ∃ L : List (PathPiece B),
      IsCleanDecomp B L ∧
      evenSupport B L ⊆ {u, A1.fst, A2.fst, A3.fst, A4.fst} := by
  have hex : ∃ z₁ z₂ : W, [x₁, x₂, z₁, z₂].Perm [A1.fst, A2.fst, A3.fst, A4.fst] := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx1_mem hx2_mem
    rcases hx1_mem with rfl | rfl | rfl | rfl <;> rcases hx2_mem with h | h | h | h
    · exact absurd h.symm hx12
    · rw [h]; exact ⟨A3.fst, A4.fst, List.Perm.refl _⟩
    · rw [h]; exact ⟨A2.fst, A4.fst, List.Perm.cons _ (List.Perm.swap _ _ _)⟩
    · rw [h]; exact ⟨A2.fst, A3.fst, List.Perm.cons _ ((List.Perm.swap _ _ _).trans (List.Perm.cons _ (List.Perm.swap _ _ _)))⟩
    · rw [h]; exact ⟨A3.fst, A4.fst, List.Perm.swap _ _ _⟩
    · exact absurd h.symm hx12
    · rw [h]; exact ⟨A1.fst, A4.fst, (List.Perm.cons _ (List.Perm.swap _ _ _)).trans (List.Perm.swap _ _ _)⟩
    · rw [h]; exact ⟨A1.fst, A3.fst,
        (List.Perm.cons _ ((List.Perm.swap _ _ _).trans (List.Perm.cons _ (List.Perm.swap _ _ _)))).trans (List.Perm.swap _ _ _)⟩
    · rw [h]; exact ⟨A2.fst, A4.fst, (List.Perm.swap _ _ _).trans (List.Perm.cons _ (List.Perm.swap _ _ _))⟩
    · rw [h]; exact ⟨A1.fst, A4.fst, (List.Perm.swap _ _ _).trans ((List.Perm.cons _ (List.Perm.swap _ _ _)).trans (List.Perm.swap _ _ _))⟩
    · exact absurd h.symm hx12
    · rw [h]; exact ⟨A1.fst, A2.fst, by
        simpa using (List.perm_append_comm (l₁ := [A3.fst, A4.fst]) (l₂ := [A1.fst, A2.fst]))⟩
    · rw [h]; exact ⟨A2.fst, A3.fst, (List.Perm.swap _ _ _).trans
        (List.Perm.cons _ ((List.Perm.swap _ _ _).trans (List.Perm.cons _ (List.Perm.swap _ _ _))))⟩
    · rw [h]; exact ⟨A1.fst, A3.fst, (List.Perm.swap _ _ _).trans
        ((List.Perm.cons _ ((List.Perm.swap _ _ _).trans (List.Perm.cons _ (List.Perm.swap _ _ _)))).trans (List.Perm.swap _ _ _))⟩
    · rw [h]; exact ⟨A1.fst, A2.fst, (List.Perm.swap _ _ _).trans (by
        simpa using (List.perm_append_comm (l₁ := [A3.fst, A4.fst]) (l₂ := [A1.fst, A2.fst])))⟩
    · exact absurd h.symm hx12
  rcases hex with ⟨z₁, z₂, hperm⟩
  exact clean5_of_univ_matching2 hcard hall_ev hu_adj A1 A2 A3 A4 hpd hu_av hcov hnd8 x₁ x₂ z₁ z₂ hperm hx1_not hx2_not

/-- Invariant for 4 pairwise edge-disjoint pieces avoiding `u`, covering `{e | u ∉ e}`, with 8 distinct endpoints. -/
private def Valid4 {W : Type*} [DecidableEq W] (B : SimpleGraph W) (u : W)
    (X1 X2 X3 X4 : PathPiece B) : Prop :=
  PairwiseEdgeDisj [X1, X2, X3, X4] ∧
  (∀ P ∈ ([X1, X2, X3, X4] : List (PathPiece B)), u ∉ P.walk.support) ∧
  (∀ e ∈ B.edgeSet, u ∉ e → e ∈ edgeUnion [X1, X2, X3, X4]) ∧
  [X1.fst, X1.snd, X2.fst, X2.snd, X3.fst, X3.snd, X4.fst, X4.snd].Nodup

private lemma valid4_perm {W : Type*} [DecidableEq W] {B : SimpleGraph W} {u : W}
    {X1 X2 X3 X4 Y1 Y2 Y3 Y4 : PathPiece B}
    (hV : Valid4 B u X1 X2 X3 X4) (hp : [Y1, Y2, Y3, Y4].Perm [X1, X2, X3, X4]) :
    Valid4 B u Y1 Y2 Y3 Y4 := by
  rcases hV with ⟨hpd, hav, hcov, hnd⟩
  refine ⟨hp.pairwise_iff (fun {_ _} h => h.symm) |>.mpr hpd,
    fun P hP => hav P (hp.subset hP),
    fun e he hue => by
      rcases Set.mem_iUnion₂.mp (hcov e he hue) with ⟨P, hP, heP⟩
      exact Set.mem_iUnion₂.mpr ⟨P, hp.symm.subset hP, heP⟩,
    ?_⟩
  have hp8 : [Y1.fst, Y1.snd, Y2.fst, Y2.snd, Y3.fst, Y3.snd, Y4.fst, Y4.snd].Perm
      [X1.fst, X1.snd, X2.fst, X2.snd, X3.fst, X3.snd, X4.fst, X4.snd] := by
    simpa using hp.flatMap (fun P _ => List.Perm.refl [P.fst, P.snd])
  exact hp8.nodup_iff.mpr hnd

private lemma valid4_rev1 {W : Type*} [DecidableEq W] {B : SimpleGraph W} {u : W}
    {X1 X2 X3 X4 : PathPiece B} (hV : Valid4 B u X1 X2 X3 X4) :
    Valid4 B u (reversePiece X1) X2 X3 X4 := by
  rcases hV with ⟨hpd, hav, hcov, hnd⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [PairwiseEdgeDisj, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false] at hpd ⊢
    refine ⟨fun Q hQ => by rw [reversePiece_edgeSet]; exact hpd.1 Q hQ, hpd.2⟩
  · intro P hP
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hP
    rcases hP with rfl | hrest
    · rw [reversePiece_support]; exact hav X1 (by simp)
    · exact hav P (by simp [hrest])
  · intro e he hue
    rcases Set.mem_iUnion₂.mp (hcov e he hue) with ⟨P, hP, heP⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hP
    rcases hP with h | h | h | h
    · rw [h] at heP; exact Set.mem_iUnion₂.mpr ⟨reversePiece X1, by simp, by rw [reversePiece_edgeSet]; exact heP⟩
    · rw [h] at heP; exact Set.mem_iUnion₂.mpr ⟨X2, by simp, heP⟩
    · rw [h] at heP; exact Set.mem_iUnion₂.mpr ⟨X3, by simp, heP⟩
    · rw [h] at heP; exact Set.mem_iUnion₂.mpr ⟨X4, by simp, heP⟩
  · exact (List.Perm.swap X1.fst X1.snd _).nodup_iff.mpr hnd

private lemma valid4_ne_u {W : Type*} [DecidableEq W] {B : SimpleGraph W} {u : W}
    {X1 X2 X3 X4 : PathPiece B} (hV : Valid4 B u X1 X2 X3 X4)
    {w : W} (hw : w ∈ [X1.fst, X1.snd, X2.fst, X2.snd, X3.fst, X3.snd, X4.fst, X4.snd]) : w ≠ u := by
  intro hwu
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with h | h | h | h | h | h | h | h
  · exact hV.2.1 X1 (by simp) ((h.symm.trans hwu) ▸ Walk.start_mem_support X1.walk)
  · exact hV.2.1 X1 (by simp) ((h.symm.trans hwu) ▸ Walk.end_mem_support X1.walk)
  · exact hV.2.1 X2 (by simp) ((h.symm.trans hwu) ▸ Walk.start_mem_support X2.walk)
  · exact hV.2.1 X2 (by simp) ((h.symm.trans hwu) ▸ Walk.end_mem_support X2.walk)
  · exact hV.2.1 X3 (by simp) ((h.symm.trans hwu) ▸ Walk.start_mem_support X3.walk)
  · exact hV.2.1 X3 (by simp) ((h.symm.trans hwu) ▸ Walk.end_mem_support X3.walk)
  · exact hV.2.1 X4 (by simp) ((h.symm.trans hwu) ▸ Walk.start_mem_support X4.walk)
  · exact hV.2.1 X4 (by simp) ((h.symm.trans hwu) ▸ Walk.end_mem_support X4.walk)

private lemma valid4_avoid_of_deg6 {W : Type*} [Fintype W] [DecidableEq W]
    {B : SimpleGraph W} [DecidableRel B.Adj]
    {u : W} (hu_adj : ∀ w : W, w ≠ u → B.Adj u w)
    {X1 X2 X3 X4 : PathPiece B} (hV : Valid4 B u X1 X2 X3 X4)
    {x : W} (hx1 : x = X1.fst ∨ x = X1.snd) (hdx : B.degree x ≤ 6) :
    x ∉ X2.walk.support ∨ x ∉ X3.walk.support ∨ x ∉ X4.walk.support := by
  have hxu : x ≠ u := valid4_ne_u hV (by rcases hx1 with rfl | rfl <;> simp)
  have hsum := deg_eq_sum_inc_four hu_adj X1 X2 X3 X4 hV.1 hV.2.1 hV.2.2.1 hxu
  rw [piece_edge_count X1, piece_edge_count X2, piece_edge_count X3, piece_edge_count X4] at hsum
  have hx1_in : x ∈ X1.walk.support := hx1.elim (fun h => h ▸ Walk.start_mem_support X1.walk) (fun h => h ▸ Walk.end_mem_support X1.walk)
  have hnd := hV.2.2.2
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
  have hne2 : ¬ (x = X2.fst ∨ x = X2.snd) := by rcases hx1 with rfl | rfl <;> tauto
  have hne3 : ¬ (x = X3.fst ∨ x = X3.snd) := by rcases hx1 with rfl | rfl <;> tauto
  have hne4 : ¬ (x = X4.fst ∨ x = X4.snd) := by rcases hx1 with rfl | rfl <;> tauto
  by_contra hall; push Not at hall
  simp [hx1_in, hx1, hne2, hne3, hne4, hall.1, hall.2.1, hall.2.2] at hsum; omega

private lemma valid4_internal_of_deg8 {W : Type*} [Fintype W] [DecidableEq W]
    {B : SimpleGraph W} [DecidableRel B.Adj]
    {u : W} (hu_adj : ∀ w : W, w ≠ u → B.Adj u w)
    {X1 X2 X3 X4 : PathPiece B} (hV : Valid4 B u X1 X2 X3 X4)
    {x : W} (hx1 : x = X1.fst ∨ x = X1.snd) (hdx : B.degree x = 8) :
    x ∈ X2.walk.support ∧ x ∈ X3.walk.support ∧ x ∈ X4.walk.support := by
  have hxu : x ≠ u := valid4_ne_u hV (by rcases hx1 with rfl | rfl <;> simp)
  have hsum := deg_eq_sum_inc_four hu_adj X1 X2 X3 X4 hV.1 hV.2.1 hV.2.2.1 hxu
  rw [piece_edge_count X1, piece_edge_count X2, piece_edge_count X3, piece_edge_count X4] at hsum
  have hx1_in : x ∈ X1.walk.support := hx1.elim (fun h => h ▸ Walk.start_mem_support X1.walk) (fun h => h ▸ Walk.end_mem_support X1.walk)
  have hnd := hV.2.2.2
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
  have hne2 : ¬ (x = X2.fst ∨ x = X2.snd) := by rcases hx1 with rfl | rfl <;> tauto
  have hne3 : ¬ (x = X3.fst ∨ x = X3.snd) := by rcases hx1 with rfl | rfl <;> tauto
  have hne4 : ¬ (x = X4.fst ∨ x = X4.snd) := by rcases hx1 with rfl | rfl <;> tauto
  simp only [not_not.mpr hx1_in, ↓reduceIte, hx1, hne2, hne3, hne4] at hsum
  by_cases c2 : x ∈ X2.walk.support <;> by_cases c3 : x ∈ X3.walk.support <;> by_cases c4 : x ∈ X4.walk.support <;>
    simp [c2, c3, c4] at hsum <;> first | exact ⟨c2, c3, c4⟩ | omega

/-- Pair-counting lower bound: sum of `|B₀ ∩ {Xᵢ.fst, Xᵢ.snd}|` is `≤ |B₀|`. -/
private lemma four_pairs_card_le {W : Type*} [DecidableEq W] {B : SimpleGraph W}
    (B₀ : Finset W) {X1 X2 X3 X4 : PathPiece B}
    (hnd : [X1.fst, X1.snd, X2.fst, X2.snd, X3.fst, X3.snd, X4.fst, X4.snd].Nodup) :
    (B₀ ∩ {X1.fst, X1.snd}).card + (B₀ ∩ {X2.fst, X2.snd}).card +
    (B₀ ∩ {X3.fst, X3.snd}).card + (B₀ ∩ {X4.fst, X4.snd}).card ≤ B₀.card := by
  let b1 : Finset W := B₀ ∩ {X1.fst, X1.snd}
  let b2 : Finset W := B₀ ∩ {X2.fst, X2.snd}
  let b3 : Finset W := B₀ ∩ {X3.fst, X3.snd}
  let b4 : Finset W := B₀ ∩ {X4.fst, X4.snd}
  have h1234 := List.nodup_append.mp (show ([X1.fst, X1.snd] ++ ([X2.fst, X2.snd] ++ ([X3.fst, X3.snd] ++ [X4.fst, X4.snd]))).Nodup from hnd)
  have h234 := List.nodup_append.mp h1234.2.1
  have h34 := List.nodup_append.mp h234.2.1
  have hpair_disj : ∀ (l₁ l₂ : List W), (∀ a ∈ l₁, ∀ b ∈ l₂, a ≠ b) →
      Disjoint (B₀ ∩ l₁.toFinset) (B₀ ∩ l₂.toFinset) := fun l₁ l₂ h => by
    rw [Finset.disjoint_left]; intro w hw1 hw2
    exact h w (List.mem_toFinset.mp (Finset.mem_inter.mp hw1).2) w (List.mem_toFinset.mp (Finset.mem_inter.mp hw2).2) rfl
  have hd12 : Disjoint b1 b2 := by
    simpa [b1, b2] using hpair_disj [X1.fst, X1.snd] [X2.fst, X2.snd] (fun a ha b hb => h1234.2.2 a ha b (List.mem_append_left _ hb))
  have hd13 : Disjoint b1 b3 := by
    simpa [b1, b3] using hpair_disj [X1.fst, X1.snd] [X3.fst, X3.snd] (fun a ha b hb => h1234.2.2 a ha b (List.mem_append_right _ (List.mem_append_left _ hb)))
  have hd14 : Disjoint b1 b4 := by
    simpa [b1, b4] using hpair_disj [X1.fst, X1.snd] [X4.fst, X4.snd] (fun a ha b hb => h1234.2.2 a ha b (List.mem_append_right _ (List.mem_append_right _ hb)))
  have hd23 : Disjoint b2 b3 := by
    simpa [b2, b3] using hpair_disj [X2.fst, X2.snd] [X3.fst, X3.snd] (fun a ha b hb => h234.2.2 a ha b (List.mem_append_left _ hb))
  have hd24 : Disjoint b2 b4 := by
    simpa [b2, b4] using hpair_disj [X2.fst, X2.snd] [X4.fst, X4.snd] (fun a ha b hb => h234.2.2 a ha b (List.mem_append_right _ hb))
  have hd34 : Disjoint b3 b4 := by
    simpa [b3, b4] using hpair_disj [X3.fst, X3.snd] [X4.fst, X4.snd] h34.2.2
  have hsub_B0 : b1 ∪ b2 ∪ b3 ∪ b4 ⊆ B₀ := by
    intro w hw; simp only [Finset.mem_union] at hw
    rcases hw with ((h | h) | h) | h
    · exact (Finset.mem_inter.mp h).1
    · exact (Finset.mem_inter.mp h).1
    · exact (Finset.mem_inter.mp h).1
    · exact (Finset.mem_inter.mp h).1
  have h1 := Finset.card_le_card hsub_B0
  rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨hd14, hd24⟩, hd34⟩),
    Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hd13, hd23⟩),
    Finset.card_union_of_disjoint hd12] at h1
  exact h1

private lemma four_sing_card_le {W : Type*} [DecidableEq W] (B₀ : Finset W) (a b c d : W) :
    (B₀ ∩ ({a, b, c, d} : Finset W)).card ≤
      (if a ∈ B₀ then 1 else 0) + (if b ∈ B₀ then 1 else 0) +
      (if c ∈ B₀ then 1 else 0) + (if d ∈ B₀ then 1 else 0) := by
  have hsub : B₀ ∩ ({a, b, c, d} : Finset W) ⊆ (B₀ ∩ {a}) ∪ (B₀ ∩ {b}) ∪ (B₀ ∩ {c}) ∪ (B₀ ∩ {d}) := by
    intro w hw; rcases Finset.mem_inter.mp hw with ⟨hwB, hwF⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hwF
    rcases hwF with rfl | rfl | rfl | rfl
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hwB, by simp⟩)))
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hwB, by simp⟩)))
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hwB, by simp⟩))
    · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hwB, by simp⟩)
  have hsing : ∀ x : W, (B₀ ∩ ({x} : Finset W)).card = if x ∈ B₀ then 1 else 0 := fun x => by
    by_cases hx : x ∈ B₀
    · rw [if_pos hx, Finset.inter_eq_right.mpr (Finset.singleton_subset_iff.mpr hx), Finset.card_singleton]
    · rw [if_neg hx, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro w hw; rcases Finset.mem_inter.mp hw with ⟨hwB, hwx⟩
      rw [Finset.mem_singleton.mp hwx] at hwB; exact hx hwB
  have h1 := (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add_right ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)) _))
  rw [hsing, hsing, hsing, hsing] at h1; exact h1

private lemma pair_bound_of_valid4 {W : Type*} [DecidableEq W] {B : SimpleGraph W}
    (B₀ : Finset W) {X1 X2 X3 X4 : PathPiece B}
    (hnd : [X1.fst, X1.snd, X2.fst, X2.snd, X3.fst, X3.snd, X4.fst, X4.snd].Nodup)
    (j1 : X1.fst ∈ B₀ → X1.snd ∈ B₀) (j2 : X2.fst ∈ B₀ → X2.snd ∈ B₀)
    (j3 : X3.fst ∈ B₀ → X3.snd ∈ B₀) (j4 : X4.fst ∈ B₀ → X4.snd ∈ B₀) :
    2 * (B₀ ∩ ({X1.fst, X2.fst, X3.fst, X4.fst} : Finset W)).card ≤ B₀.card := by
  have hcard_ge := four_pairs_card_le B₀ hnd
  have hF_le := four_sing_card_le B₀ X1.fst X2.fst X3.fst X4.fst
  have hpair_ge : ∀ (X : PathPiece B), (X.fst ∈ B₀ → X.snd ∈ B₀) →
      2 * (if X.fst ∈ B₀ then 1 else 0) ≤ (B₀ ∩ ({X.fst, X.snd} : Finset W)).card := fun X hj => by
    by_cases h : X.fst ∈ B₀
    · rw [if_pos h]
      have heq : B₀ ∩ ({X.fst, X.snd} : Finset W) = {X.fst, X.snd} := Finset.inter_eq_right.mpr (by
        intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl; exact h; exact hj h)
      rw [heq, Finset.card_pair X.ne_ends]
    · rw [if_neg h]; omega
  have g1 := hpair_ge X1 j1; have g2 := hpair_ge X2 j2; have g3 := hpair_ge X3 j3; have g4 := hpair_ge X4 j4
  omega

private lemma pair_bound_two_mixed {W : Type*} [DecidableEq W] {B : SimpleGraph W}
    (B₀ : Finset W) {A1 A2 A3 A4 : PathPiece B}
    (hnd : [A1.fst, A1.snd, A2.fst, A2.snd, A3.fst, A3.snd, A4.fst, A4.snd].Nodup)
    (hb1_B0 : A1.snd ∈ B₀)
    (hi2 : A2.fst ∈ B₀ → A2.snd ∈ B₀) (hi3 : A3.fst ∈ B₀ → A3.snd ∈ B₀) (hi4 : A4.fst ∈ B₀ → A4.snd ∈ B₀)
    (hmix : (A2.fst ∉ B₀ ∧ A2.snd ∈ B₀) ∨ (A3.fst ∉ B₀ ∧ A3.snd ∈ B₀) ∨ (A4.fst ∉ B₀ ∧ A4.snd ∈ B₀)) :
    2 * (B₀ ∩ ({A1.snd, A2.fst, A3.fst, A4.fst} : Finset W)).card ≤ B₀.card := by
  have hcard_ge := four_pairs_card_le B₀ hnd
  have hF_le := four_sing_card_le B₀ A1.snd A2.fst A3.fst A4.fst
  rw [if_pos hb1_B0] at hF_le
  have hb1_ge1 : 1 ≤ (B₀ ∩ ({A1.fst, A1.snd} : Finset W)).card :=
    Finset.card_pos.mpr ⟨A1.snd, Finset.mem_inter.mpr ⟨hb1_B0, by simp⟩⟩
  have hpair_ge : ∀ (X : PathPiece B), (X.fst ∈ B₀ → X.snd ∈ B₀) →
      2 * (if X.fst ∈ B₀ then 1 else 0) + (if X.fst ∉ B₀ ∧ X.snd ∈ B₀ then 1 else 0) ≤
        (B₀ ∩ ({X.fst, X.snd} : Finset W)).card := fun X hj => by
    by_cases h1 : X.fst ∈ B₀
    · rw [if_pos h1, if_neg (fun h => h.1 h1)]
      have heq : B₀ ∩ ({X.fst, X.snd} : Finset W) = {X.fst, X.snd} := Finset.inter_eq_right.mpr (by
        intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl; exact h1; exact hj h1)
      rw [heq, Finset.card_pair X.ne_ends]
    · rw [if_neg h1]
      by_cases h2 : X.snd ∈ B₀
      · rw [if_pos ⟨h1, h2⟩]; exact Finset.card_pos.mpr ⟨X.snd, Finset.mem_inter.mpr ⟨h2, by simp⟩⟩
      · rw [if_neg (fun h => h2 h.2)]; omega
  have g2 := hpair_ge A2 hi2; have g3 := hpair_ge A3 hi3; have g4 := hpair_ge A4 hi4
  rcases hmix with m2 | m3 | m4
  · rw [if_pos m2] at g2; omega
  · rw [if_pos m3] at g3; omega
  · rw [if_pos m4] at g4; omega

private lemma halfCleanAt_done_m2 {W : Type*} [Fintype W] [DecidableEq W]
    {B : SimpleGraph W} [DecidableRel B.Adj]
    (hcard : Fintype.card W = 9) (hall_ev : ∀ v : W, Even (B.degree v))
    {u : W} (hu_adj : ∀ w : W, w ≠ u → B.Adj u w)
    (B₀ : Finset W) (hu_notB0 : u ∉ B₀)
    {X1 X2 X3 X4 Y1 Y2 Y3 Y4 : PathPiece B} (hV : Valid4 B u X1 X2 X3 X4)
    (hp : [Y1, Y2, Y3, Y4].Perm [X1, X2, X3, X4])
    (hhalf : 2 * (B₀ ∩ ({X1.fst, X2.fst, X3.fst, X4.fst} : Finset W)).card ≤ B₀.card)
    {x₁ x₂ : W} (hx1 : x₁ ∈ [Y1.fst, Y2.fst, Y3.fst, Y4.fst])
    (hx2 : x₂ ∈ [Y1.fst, Y2.fst, Y3.fst, Y4.fst])
    (h12 : x₁ ≠ x₂) (hn1 : x₁ ∉ Y1.walk.support) (hn2 : x₂ ∉ Y2.walk.support) :
    ∃ L : List (PathPiece B), IsCleanDecomp B L ∧ 2 * (B₀ ∩ evenSupport B L).card ≤ B₀.card := by
  have hVY := valid4_perm hV hp
  obtain ⟨L, hcl, hS⟩ := clean5_of_matching2_pair hcard hall_ev hu_adj Y1 Y2 Y3 Y4 hVY.1 hVY.2.1 hVY.2.2.1 hVY.2.2.2 hx1 hx2 h12 hn1 hn2
  refine ⟨L, hcl, ?_⟩
  have hfin_eq : ({Y1.fst, Y2.fst, Y3.fst, Y4.fst} : Finset W) = {X1.fst, X2.fst, X3.fst, X4.fst} := by
    have hpf : [Y1.fst, Y2.fst, Y3.fst, Y4.fst].Perm [X1.fst, X2.fst, X3.fst, X4.fst] :=
      hp.map PathPiece.fst
    ext w
    have hm := hpf.mem_iff (a := w)
    simpa only [List.mem_cons, List.not_mem_nil, or_false, Finset.mem_insert, Finset.mem_singleton] using hm
  have hsub : B₀ ∩ evenSupport B L ⊆ B₀ ∩ ({X1.fst, X2.fst, X3.fst, X4.fst} : Finset W) := fun w hw => by
    rcases Finset.mem_inter.mp hw with ⟨hwB, hwS⟩
    have h1 := hS hwS
    simp only [Finset.mem_insert, Finset.mem_singleton] at h1
    rcases h1 with rfl | hrest
    · exact absurd hwB hu_notB0
    · rw [← hfin_eq]; exact Finset.mem_inter.mpr ⟨hwB, by simpa using hrest⟩
  have hle := Finset.card_le_card hsub; omega

/-- A simple path from `a` to `b` (`a ≠ b`) whose support lies in `{a, b}` is the single edge `s(a, b)`! -/
private lemma walk_single_edge_of_support_subset {α : Type*} {G : SimpleGraph α}
    {a b : α} (p : G.Walk a b) (hp : p.IsPath) (hab : a ≠ b)
    (hsub : ∀ x ∈ p.support, x = a ∨ x = b) :
    G.Adj a b ∧ ∀ e, e ∈ p.toSubgraph.edgeSet ↔ e = s(a, b) := by
  cases p with
  | nil => exact absurd rfl hab
  | @cons _ c _ hadj rest =>
    have hc_mem : c ∈ (Walk.cons hadj rest).support := by simp
    have hc_eq : c = b := (hsub c hc_mem).resolve_left hadj.ne.symm
    subst hc_eq
    cases rest with
    | nil =>
      refine ⟨hadj, fun e => ?_⟩
      simp
    | cons hadj' rest' =>
      exfalso
      have hnd := hp.support_nodup
      rw [Walk.support_cons, List.nodup_cons, Walk.support_cons, List.nodup_cons] at hnd
      exact hnd.2.1 (Walk.end_mem_support rest')

/-- Subcase of `halfCleanAt_of_all_avoid_A1` where `A1` is a single edge `s(A1.fst, A1.snd)` (`B.degree A1.fst = 8`),
`A1.snd ∉ Y2.walk.support`, and `Y2` is unmixed: splits `Y2` at `A1.fst` and calls `clean5_of_univ_p2_split`! -/
private lemma halfCleanAt_p2_split_run {W : Type*} [Fintype W] [DecidableEq W]
    {B : SimpleGraph W} [DecidableRel B.Adj]
    (hcard : Fintype.card W = 9) (hall_ev : ∀ v : W, Even (B.degree v))
    {u : W} (hu_adj : ∀ w : W, w ≠ u → B.Adj u w)
    (B₀ : Finset W) (hu_notB0 : u ∉ B₀)
    {A1 Y2 Y3 Y4 : PathPiece B} (hVY : Valid4 B u A1 Y2 Y3 Y4)
    (hd1_eq8 : B.degree A1.fst = 8)
    (hA1_single : B.Adj A1.fst A1.snd ∧ ∀ e, e ∈ A1.walk.toSubgraph.edgeSet ↔ e = s(A1.fst, A1.snd))
    (hi1 : A1.fst ∈ B₀ → A1.snd ∈ B₀) (huY2 : Y2.fst ∈ B₀ ↔ Y2.snd ∈ B₀)
    (hiY3 : Y3.fst ∈ B₀ → Y3.snd ∈ B₀) (hiY4 : Y4.fst ∈ B₀ → Y4.snd ∈ B₀)
    (hb1_notY2 : A1.snd ∉ Y2.walk.support) :
    ∃ L : List (PathPiece B), IsCleanDecomp B L ∧ 2 * (B₀ ∩ evenSupport B L).card ≤ B₀.card := by
  have hw_in : A1.fst ∈ Y2.walk.support := (valid4_internal_of_deg8 hu_adj hVY (Or.inl rfl) hd1_eq8).1
  have hndY := hVY.2.2.2
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hndY
  obtain ⟨P2A, P2B, hAL, hAR, hBL, hBR, hAB_d, hAB_u, hAs, hBs, hAB_i⟩ :=
    splitPathAtInternal Y2 hw_in hndY.1.2.1 hndY.1.2.2.1
  have hfinish_Y : ∀ (Z2 ZA ZB : PathPiece B),
      Valid4 B u A1 Z2 Y3 Y4 → (Z2.fst ∈ B₀ → Z2.snd ∈ B₀) →
      A1.fst ∈ Z2.walk.support → A1.snd ∉ Z2.walk.support →
      (ZA.fst = Z2.fst ∧ ZA.snd = A1.fst) → (ZB.fst = A1.fst ∧ ZB.snd = Z2.snd) →
      Disjoint ZA.walk.toSubgraph.edgeSet ZB.walk.toSubgraph.edgeSet →
      (∀ e, e ∈ Z2.walk.toSubgraph.edgeSet ↔ e ∈ ZA.walk.toSubgraph.edgeSet ∨ e ∈ ZB.walk.toSubgraph.edgeSet) →
      (∀ x, x ∈ ZA.walk.support → x ∈ Z2.walk.support) →
      (∀ x, x ∈ ZB.walk.support → x ∈ Z2.walk.support) →
      (∀ x, x ∈ ZA.walk.support → x ∈ ZB.walk.support → x = A1.fst) →
      Y3.fst ∉ ZA.walk.support →
      ∃ L : List (PathPiece B), IsCleanDecomp B L ∧ 2 * (B₀ ∩ evenSupport B L).card ≤ B₀.card := by
    intro Z2 ZA ZB hVZ hiZ2 hwZ hb1Z hZAe hZBe hZd hZu hZAs hZBs hZi hY3n
    obtain ⟨L, hcl, hS⟩ := clean5_of_univ_p2_split hcard hall_ev hu_adj A1 Z2 Y3 Y4
      hVZ.1 hVZ.2.1 hVZ.2.2.1 hVZ.2.2.2 hA1_single.2 hA1_single.1 hwZ hb1Z
      ZA ZB hZAe hZBe hZd hZu hZAs hZBs hZi hY3n
    refine ⟨L, hcl, ?_⟩
    have hhalfZ := pair_bound_of_valid4 B₀ hVZ.2.2.2 hi1 hiZ2 hiY3 hiY4
    have hsub : B₀ ∩ evenSupport B L ⊆ B₀ ∩ ({A1.fst, Z2.fst, Y3.fst, Y4.fst} : Finset W) := fun w hw => by
      rcases Finset.mem_inter.mp hw with ⟨hwB, hwS⟩
      have h1 := hS hwS
      simp only [Finset.mem_insert, Finset.mem_singleton] at h1
      rcases h1 with rfl | hrest
      · exact absurd hwB hu_notB0
      · exact Finset.mem_inter.mpr ⟨hwB, by simpa using hrest⟩
    have hle := Finset.card_le_card hsub; omega
  by_cases hy3_A : Y3.fst ∉ P2A.walk.support
  · exact hfinish_Y Y2 P2A P2B hVY huY2.mp hw_in hb1_notY2 ⟨hAL, hAR⟩ ⟨hBL, hBR⟩
      hAB_d hAB_u hAs hBs hAB_i hy3_A
  · push Not at hy3_A
    have hy3_notB : Y3.fst ∉ P2B.walk.support := fun h => hndY.1.2.2.2.1 (hAB_i Y3.fst hy3_A h).symm
    have hVY_rev := valid4_perm (valid4_rev1 (valid4_perm hVY (List.Perm.swap _ _ _))) (List.Perm.swap _ _ _)
    exact hfinish_Y (reversePiece Y2) (reversePiece P2B) (reversePiece P2A) hVY_rev huY2.mpr
      (by rw [reversePiece_support]; exact hw_in) (by rw [reversePiece_support]; exact hb1_notY2)
      ⟨hBR, hBL⟩ ⟨hAR, hAL⟩
      (by rw [reversePiece_edgeSet, reversePiece_edgeSet]; exact hAB_d.symm)
      (fun e => by rw [reversePiece_edgeSet, reversePiece_edgeSet, reversePiece_edgeSet, hAB_u]; exact or_comm)
      (fun x hx => by rw [reversePiece_support] at hx ⊢; exact hBs x hx)
      (fun x hx => by rw [reversePiece_support] at hx ⊢; exact hAs x hx)
      (fun x hx1 hx2 => by rw [reversePiece_support] at hx1 hx2; exact hAB_i x hx2 hx1)
      (by rw [reversePiece_support]; exact hy3_notB)

/-- Subcase of Case 4b where `A2.fst, A3.fst, A4.fst` ALL avoid `A1.walk.support`! -/
private lemma halfCleanAt_of_all_avoid_A1 {W : Type*} [Fintype W] [DecidableEq W]
    {B : SimpleGraph W} [DecidableRel B.Adj]
    (hcard : Fintype.card W = 9) (hall_ev : ∀ v : W, Even (B.degree v))
    {u : W} (hu_adj : ∀ w : W, w ≠ u → B.Adj u w)
    (hle2 : ∀ x y : W, x ≠ u → y ≠ u → x ≠ y → B.degree x ≤ 6 ∨ B.degree y ≤ 6)
    (B₀ : Finset W) (hu_notB0 : u ∉ B₀)
    {A1 A2 A3 A4 : PathPiece B} (hVA : Valid4 B u A1 A2 A3 A4)
    (hi1 : A1.fst ∈ B₀ → A1.snd ∈ B₀) (hi2 : A2.fst ∈ B₀ → A2.snd ∈ B₀)
    (hi3 : A3.fst ∈ B₀ → A3.snd ∈ B₀) (hi4 : A4.fst ∈ B₀ → A4.snd ∈ B₀)
    (h21 : A2.fst ∉ A1.walk.support) (h31 : A3.fst ∉ A1.walk.support) (h41 : A4.fst ∉ A1.walk.support) :
    ∃ L : List (PathPiece B), IsCleanDecomp B L ∧ 2 * (B₀ ∩ evenSupport B L).card ≤ B₀.card := by
  have hhalfA := pair_bound_of_valid4 B₀ hVA.2.2.2 hi1 hi2 hi3 hi4
  have hndA := hVA.2.2.2
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hndA
  have ha12 : A1.fst ≠ A2.fst := hndA.1.2.1
  by_cases hd1 : B.degree A1.fst ≤ 6
  · rcases valid4_avoid_of_deg6 hu_adj hVA (Or.inl rfl) hd1 with h1_2 | h1_3 | h1_4
    · exact halfCleanAt_done_m2 hcard hall_ev hu_adj B₀ hu_notB0 hVA (List.Perm.refl _) hhalfA (by simp) (by simp) ha12.symm h21 h1_2
    · exact halfCleanAt_done_m2 hcard hall_ev hu_adj B₀ hu_notB0 hVA
        (List.Perm.cons A1 (List.Perm.swap A2 A3 [A4])) hhalfA (by simp) (by simp) ha12.symm h21 h1_3
    · exact halfCleanAt_done_m2 hcard hall_ev hu_adj B₀ hu_notB0 hVA
        (List.Perm.cons A1 ((List.Perm.swap A2 A4 [A3]).trans (List.Perm.cons A2 (List.Perm.swap A3 A4 [])))) hhalfA (by simp) (by simp) ha12.symm h21 h1_4
  · have hd1_eq8 : B.degree A1.fst = 8 := by
      have hle8 : B.degree A1.fst ≤ 8 := by have h := B.degree_lt_card_verts A1.fst; omega
      rcases hall_ev A1.fst with ⟨k, hk⟩; omega
    have hdeg_le6_other : ∀ w : W, w ≠ u → w ≠ A1.fst → B.degree w ≤ 6 := fun w hwu hwa1 =>
      (hle2 w A1.fst hwu (valid4_ne_u hVA (by simp)) hwa1).resolve_right (by omega)
    have hdb1 : B.degree A1.snd ≤ 6 := hdeg_le6_other A1.snd (valid4_ne_u hVA (by simp)) A1.ne_ends.symm
    have hflip_A1_run : 2 * (B₀ ∩ ({(reversePiece A1).fst, A2.fst, A3.fst, A4.fst} : Finset W)).card ≤ B₀.card →
        ∃ L : List (PathPiece B), IsCleanDecomp B L ∧ 2 * (B₀ ∩ evenSupport B L).card ≤ B₀.card := by
      intro hhalf_rev1
      have hVA_rev1 := valid4_rev1 hVA
      have h21_rev : A2.fst ∉ (reversePiece A1).walk.support := by rw [reversePiece_support]; exact h21
      have hb1_ne_a2 : A1.snd ≠ A2.fst := hndA.2.1.1
      rcases valid4_avoid_of_deg6 hu_adj hVA (Or.inr rfl) hdb1 with hb1_2 | hb1_3 | hb1_4
      · exact halfCleanAt_done_m2 hcard hall_ev hu_adj B₀ hu_notB0 hVA_rev1 (List.Perm.refl _) hhalf_rev1
          (by simp) (by simp [reversePiece]) hb1_ne_a2.symm h21_rev hb1_2
      · exact halfCleanAt_done_m2 hcard hall_ev hu_adj B₀ hu_notB0 hVA_rev1
          (List.Perm.cons (reversePiece A1) (List.Perm.swap A2 A3 [A4])) hhalf_rev1
          (by simp) (by simp [reversePiece]) hb1_ne_a2.symm h21_rev hb1_3
      · exact halfCleanAt_done_m2 hcard hall_ev hu_adj B₀ hu_notB0 hVA_rev1
          (List.Perm.cons (reversePiece A1) ((List.Perm.swap A2 A4 [A3]).trans (List.Perm.cons A2 (List.Perm.swap A3 A4 [])))) hhalf_rev1
          (by simp) (by simp [reversePiece]) hb1_ne_a2.symm h21_rev hb1_4
    by_cases hA1_unmix : A1.fst ∈ B₀ ↔ A1.snd ∈ B₀
    · exact hflip_A1_run (pair_bound_of_valid4 B₀ (valid4_rev1 hVA).2.2.2 (fun h => hA1_unmix.mpr h) hi2 hi3 hi4)
    · have ha1_notB0 : A1.fst ∉ B₀ := fun h => hA1_unmix ⟨fun _ => hi1 h, fun _ => h⟩
      have hb1_B0 : A1.snd ∈ B₀ := by by_contra h; exact hA1_unmix ⟨fun h1 => absurd h1 ha1_notB0, fun h2 => absurd h2 h⟩
      by_cases hmix : (A2.fst ∉ B₀ ∧ A2.snd ∈ B₀) ∨ (A3.fst ∉ B₀ ∧ A3.snd ∈ B₀) ∨ (A4.fst ∉ B₀ ∧ A4.snd ∈ B₀)
      · exact hflip_A1_run (pair_bound_two_mixed B₀ hVA.2.2.2 hb1_B0 hi2 hi3 hi4 hmix)
      · have hu2 : A2.fst ∈ B₀ ↔ A2.snd ∈ B₀ := ⟨hi2, fun h => by by_contra h1; exact hmix (Or.inl ⟨h1, h⟩)⟩
        have hu3 : A3.fst ∈ B₀ ↔ A3.snd ∈ B₀ := ⟨hi3, fun h => by by_contra h1; exact hmix (Or.inr (Or.inl ⟨h1, h⟩))⟩
        have hu4 : A4.fst ∈ B₀ ↔ A4.snd ∈ B₀ := ⟨hi4, fun h => by by_contra h1; exact hmix (Or.inr (Or.inr ⟨h1, h⟩))⟩
        have hdb2 : B.degree A2.snd ≤ 6 := hdeg_le6_other A2.snd (valid4_ne_u hVA (by simp)) (Ne.symm hndA.1.2.2.1)
        have hdb3 : B.degree A3.snd ≤ 6 := hdeg_le6_other A3.snd (valid4_ne_u hVA (by simp)) (Ne.symm hndA.1.2.2.2.2.1)
        have hdb4 : B.degree A4.snd ≤ 6 := hdeg_le6_other A4.snd (valid4_ne_u hVA (by simp)) (Ne.symm hndA.1.2.2.2.2.2.2)
        have hav_b2 := valid4_avoid_of_deg6 hu_adj (valid4_perm hVA (List.Perm.swap _ _ _)) (Or.inr rfl) hdb2
        have hav_b3 := valid4_avoid_of_deg6 hu_adj (valid4_perm hVA ((List.Perm.swap A1 A3 [A2, A4]).trans (List.Perm.cons A1 (List.Perm.swap A2 A3 [A4])))) (Or.inr rfl) hdb3
        have hav_b4 := valid4_avoid_of_deg6 hu_adj (valid4_perm hVA (by simpa using (List.perm_append_comm (l₁ := [A4]) (l₂ := [A1, A2, A3])))) (Or.inr rfl) hdb4
        by_cases hb2_1 : A2.snd ∉ A1.walk.support
        · by_cases hb3_1 : A3.snd ∉ A1.walk.support
          · by_cases hb4_1 : A4.snd ∉ A1.walk.support
            · have hall_u8 : ∀ w : W, w ≠ u → w ∈ [A1.fst, A1.snd, A2.fst, A2.snd, A3.fst, A3.snd, A4.fst, A4.snd] := by
                intro w hwu
                have hfin : [A1.fst, A1.snd, A2.fst, A2.snd, A3.fst, A3.snd, A4.fst, A4.snd].toFinset = Finset.univ.erase u := by
                  refine Finset.eq_of_subset_of_card_le (fun z hz =>
                    Finset.mem_erase.mpr ⟨valid4_ne_u hVA (List.mem_toFinset.mp hz), Finset.mem_univ _⟩) ?_
                  rw [List.toFinset_card_of_nodup hVA.2.2.2, Finset.card_erase_of_mem (Finset.mem_univ u),
                    Finset.card_univ, hcard]; rfl
                exact List.mem_toFinset.mp (hfin ▸ Finset.mem_erase.mpr ⟨hwu, Finset.mem_univ _⟩)
              have hA1_supp_sub : ∀ x ∈ A1.walk.support, x = A1.fst ∨ x = A1.snd := by
                intro x hx
                have hxu : x ≠ u := fun h => hVA.2.1 A1 (by simp) (h ▸ hx)
                have hm := hall_u8 x hxu
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
                rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                · exact Or.inl rfl
                · exact Or.inr rfl
                · exact absurd hx h21
                · exact absurd hx hb2_1
                · exact absurd hx h31
                · exact absurd hx hb3_1
                · exact absurd hx h41
                · exact absurd hx hb4_1
              have hA1_single : B.Adj A1.fst A1.snd ∧ ∀ e, e ∈ A1.walk.toSubgraph.edgeSet ↔ e = s(A1.fst, A1.snd) :=
                walk_single_edge_of_support_subset A1.walk A1.isPath A1.ne_ends hA1_supp_sub
              rcases valid4_avoid_of_deg6 hu_adj hVA (Or.inr rfl) hdb1 with hb1_2 | hb1_3 | hb1_4
              · exact halfCleanAt_p2_split_run hcard hall_ev hu_adj B₀ hu_notB0 hVA hd1_eq8 hA1_single hi1 hu2 hi3 hi4 hb1_2
              · exact halfCleanAt_p2_split_run hcard hall_ev hu_adj B₀ hu_notB0
                  (valid4_perm hVA (List.Perm.cons A1 (List.Perm.swap _ _ _))) hd1_eq8 hA1_single hi1 hu3 hi2 hi4 hb1_3
              · exact halfCleanAt_p2_split_run hcard hall_ev hu_adj B₀ hu_notB0
                  (valid4_perm hVA (List.Perm.cons A1 (by simpa using (List.perm_append_comm (l₁ := [A4]) (l₂ := [A2, A3])))))
                  hd1_eq8 hA1_single hi1 hu4 hi2 hi3 hb1_4
            · have hVA_rev4 := valid4_perm (valid4_rev1 (valid4_perm hVA (by simpa using (List.perm_append_comm (l₁ := [A4]) (l₂ := [A1, A2, A3])))))
                (by simpa using (List.perm_append_comm (l₁ := [A1, A2, A3]) (l₂ := [reversePiece A4])))
              have hhalf4 := pair_bound_of_valid4 B₀ hVA_rev4.2.2.2 hi1 hi2 hi3 hu4.mpr
              have hb4_ne_a2 : A4.snd ≠ A2.fst := Ne.symm hndA.2.2.1.2.2.2.2
              rcases hav_b4.resolve_left hb4_1 with hb4_2 | hb4_3
              · exact halfCleanAt_done_m2 hcard hall_ev hu_adj B₀ hu_notB0 hVA_rev4 (List.Perm.refl _) hhalf4
                  (by simp) (by simp [reversePiece]) hb4_ne_a2.symm h21 hb4_2
              · exact halfCleanAt_done_m2 hcard hall_ev hu_adj B₀ hu_notB0 hVA_rev4
                  (List.Perm.cons A1 (List.Perm.swap A2 A3 [reversePiece A4])) hhalf4
                  (by simp) (by simp [reversePiece]) hb4_ne_a2.symm h21 hb4_3
          · have hVA_rev3 := valid4_perm (valid4_rev1 (valid4_perm hVA ((List.Perm.swap A1 A3 [A2, A4]).trans (List.Perm.cons A1 (List.Perm.swap A2 A3 [A4])))))
              ((List.Perm.swap A1 (reversePiece A3) [A2, A4]).trans (List.Perm.cons A1 (List.Perm.swap A2 (reversePiece A3) [A4]))).symm
            have hhalf3 := pair_bound_of_valid4 B₀ hVA_rev3.2.2.2 hi1 hi2 hu3.mpr hi4
            have hb3_ne_a2 : A3.snd ≠ A2.fst := Ne.symm hndA.2.2.1.2.2.1
            rcases hav_b3.resolve_left hb3_1 with hb3_2 | hb3_4
            · exact halfCleanAt_done_m2 hcard hall_ev hu_adj B₀ hu_notB0 hVA_rev3 (List.Perm.refl _) hhalf3
                (by simp) (by simp [reversePiece]) hb3_ne_a2.symm h21 hb3_2
            · exact halfCleanAt_done_m2 hcard hall_ev hu_adj B₀ hu_notB0 hVA_rev3
                (List.Perm.cons A1 ((List.Perm.swap A2 A4 [reversePiece A3]).trans (List.Perm.cons A2 (List.Perm.swap (reversePiece A3) A4 [])))) hhalf3
                (by simp) (by simp [reversePiece]) hb3_ne_a2.symm h21 hb3_4
        · have hVA_rev2 := valid4_perm (valid4_rev1 (valid4_perm hVA (List.Perm.swap _ _ _))) (List.Perm.swap _ _ _)
          have hhalf2 := pair_bound_of_valid4 B₀ hVA_rev2.2.2.2 hi1 hu2.mpr hi3 hi4
          have hb2_ne_a3 : A2.snd ≠ A3.fst := hndA.2.2.2.1.1
          rcases hav_b2.resolve_left hb2_1 with hb2_3 | hb2_4
          · exact halfCleanAt_done_m2 hcard hall_ev hu_adj B₀ hu_notB0 hVA_rev2
              (List.Perm.cons A1 (List.Perm.swap (reversePiece A2) A3 [A4])) hhalf2
              (by simp) (by simp [reversePiece]) hb2_ne_a3.symm h31 hb2_3
          · exact halfCleanAt_done_m2 hcard hall_ev hu_adj B₀ hu_notB0 hVA_rev2
              (List.Perm.cons A1 ((List.Perm.swap (reversePiece A2) A4 [A3]).trans (List.Perm.cons (reversePiece A2) (List.Perm.swap A3 A4 [])))) hhalf2
              (by simp) (by simp [reversePiece]) hb2_ne_a3.symm h31 hb2_4

/-- Core combinatorial engine for Case 4b (`u ∉ B₀` universal, `≤ 2` universal vertices total):
given the 4 Lovász pieces `[R1, R2, R3, R4]` of `B - u`, produces `HalfCleanAt B B₀`! -/
private lemma halfCleanAt_of_four_pieces_le2_univ {W : Type*} [Fintype W] [DecidableEq W]
    {B : SimpleGraph W} [DecidableRel B.Adj]
    (hcard : Fintype.card W = 9)
    (hall_ev : ∀ v : W, Even (B.degree v))
    {u : W} (hu_adj : ∀ w : W, w ≠ u → B.Adj u w)
    (hle2 : ∀ x y : W, x ≠ u → y ≠ u → x ≠ y → B.degree x ≤ 6 ∨ B.degree y ≤ 6)
    (R1 R2 R3 R4 : PathPiece B)
    (hpdR : PairwiseEdgeDisj [R1, R2, R3, R4])
    (hu_avR : ∀ P ∈ ([R1, R2, R3, R4] : List (PathPiece B)), u ∉ P.walk.support)
    (hcovR : ∀ e ∈ B.edgeSet, u ∉ e → e ∈ edgeUnion [R1, R2, R3, R4])
    (hnd8R : [R1.fst, R1.snd, R2.fst, R2.snd, R3.fst, R3.snd, R4.fst, R4.snd].Nodup)
    (B₀ : Finset W) (hu_notB0 : u ∉ B₀) :
    ∃ L : List (PathPiece B),
      IsCleanDecomp B L ∧ 2 * (B₀ ∩ evenSupport B L).card ≤ B₀.card := by
  let orient := fun (P : PathPiece B) => if P.fst ∈ B₀ ∧ P.snd ∉ B₀ then reversePiece P else P
  have hor_imp : ∀ P : PathPiece B, (orient P).fst ∈ B₀ → (orient P).snd ∈ B₀ := fun P h => by
    by_cases hm : P.fst ∈ B₀ ∧ P.snd ∉ B₀
    · have hq : orient P = reversePiece P := if_pos hm
      rw [hq]; exact hm.1
    · have hq : orient P = P := if_neg hm
      rw [hq] at h ⊢; by_contra h2; exact hm ⟨h, h2⟩
  have hV_orient : ∀ {X1 X2 X3 X4 : PathPiece B}, Valid4 B u X1 X2 X3 X4 → Valid4 B u (orient X1) X2 X3 X4 := by
    intro X1 X2 X3 X4 hV
    by_cases hm : X1.fst ∈ B₀ ∧ X1.snd ∉ B₀
    · have hq : orient X1 = reversePiece X1 := if_pos hm
      rw [hq]; exact valid4_rev1 hV
    · have hq : orient X1 = X1 := if_neg hm
      rw [hq]; exact hV
  have hVR : Valid4 B u R1 R2 R3 R4 := ⟨hpdR, hu_avR, hcovR, hnd8R⟩
  have hVQ : Valid4 B u (orient R1) (orient R2) (orient R3) (orient R4) := by
    have h1 := hV_orient hVR
    have h2 := hV_orient (valid4_perm h1 (List.Perm.swap _ _ _))
    have h3 := hV_orient (valid4_perm h2 ((List.Perm.swap (orient R2) R3 [orient R1, R4]).trans (List.Perm.cons (orient R2) (List.Perm.swap (orient R1) R3 [R4]))))
    have h4 := hV_orient (valid4_perm h3 (by simpa using (List.perm_append_comm (l₁ := [R4]) (l₂ := [orient R3, orient R2, orient R1]))))
    exact valid4_perm h4 (by
      have a1 : [orient R4, orient R3, orient R2, orient R1].Perm [orient R1, orient R4, orient R3, orient R2] := by
        simpa using (List.perm_append_comm (l₁ := [orient R4, orient R3, orient R2]) (l₂ := [orient R1]))
      have a2 : [orient R4, orient R3, orient R2].Perm [orient R2, orient R3, orient R4] :=
        (List.Perm.swap _ _ _).trans ((List.Perm.cons _ (List.Perm.swap _ _ _)).trans (List.Perm.swap _ _ _))
      exact (a1.trans (List.Perm.cons _ a2)).symm)
  let Q1 := orient R1; let Q2 := orient R2; let Q3 := orient R3; let Q4 := orient R4
  have hpickA : ∃ A1 A2 A3 A4 : PathPiece B,
      [A1, A2, A3, A4].Perm [Q1, Q2, Q3, Q4] ∧
      (A1.fst ∈ B₀ → A1.snd ∈ B₀) ∧ (A2.fst ∈ B₀ → A2.snd ∈ B₀) ∧
      (A3.fst ∈ B₀ → A3.snd ∈ B₀) ∧ (A4.fst ∈ B₀ → A4.snd ∈ B₀) ∧
      B.degree A2.fst ≤ 6 ∧ B.degree A3.fst ≤ 6 ∧ B.degree A4.fst ≤ 6 := by
    have hi1 := hor_imp R1; have hi2 := hor_imp R2; have hi3 := hor_imp R3; have hi4 := hor_imp R4
    have hnd4Q : [Q1.fst, Q2.fst, Q3.fst, Q4.fst].Nodup :=
      hVQ.2.2.2.sublist (List.Sublist.cons_cons _ (List.Sublist.cons _ (List.Sublist.cons_cons _ (List.Sublist.cons _
        (List.Sublist.cons_cons _ (List.Sublist.cons _ (List.Sublist.cons_cons _ (List.Sublist.cons _ List.Sublist.slnil))))))))
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd4Q
    have h1u : Q1.fst ≠ u := valid4_ne_u hVQ (by simp [Q1])
    have h2u : Q2.fst ≠ u := valid4_ne_u hVQ (by simp [Q2])
    have h3u : Q3.fst ≠ u := valid4_ne_u hVQ (by simp [Q3])
    have h4u : Q4.fst ≠ u := valid4_ne_u hVQ (by simp [Q4])
    by_cases d2 : B.degree Q2.fst ≤ 6
    · by_cases d3 : B.degree Q3.fst ≤ 6
      · by_cases d4 : B.degree Q4.fst ≤ 6
        · exact ⟨Q1, Q2, Q3, Q4, List.Perm.refl _, hi1, hi2, hi3, hi4, d2, d3, d4⟩
        · have d1 : B.degree Q1.fst ≤ 6 := (hle2 Q1.fst Q4.fst h1u h4u hnd4Q.1.2.2).resolve_right d4
          exact ⟨Q4, Q2, Q3, Q1, by
            have p1 : [Q4, Q2, Q3, Q1].Perm [Q1, Q4, Q2, Q3] := by
              simpa using (List.perm_append_comm (l₁ := [Q4, Q2, Q3]) (l₂ := [Q1]))
            have p2 : [Q4, Q2, Q3].Perm [Q2, Q3, Q4] := by
              simpa using (List.perm_append_comm (l₁ := [Q4]) (l₂ := [Q2, Q3]))
            exact p1.trans (List.Perm.cons Q1 p2), hi4, hi2, hi3, hi1, d2, d3, d1⟩
      · have d1 : B.degree Q1.fst ≤ 6 := (hle2 Q1.fst Q3.fst h1u h3u hnd4Q.1.2.1).resolve_right d3
        have d4 : B.degree Q4.fst ≤ 6 := (hle2 Q4.fst Q3.fst h4u h3u (Ne.symm hnd4Q.2.2.1)).resolve_right d3
        exact ⟨Q3, Q2, Q1, Q4,
          (List.Perm.swap Q2 Q3 [Q1, Q4]).trans ((List.Perm.cons Q2 (List.Perm.swap Q1 Q3 [Q4])).trans (List.Perm.swap Q1 Q2 [Q3, Q4])),
          hi3, hi2, hi1, hi4, d2, d1, d4⟩
    · have d1 : B.degree Q1.fst ≤ 6 := (hle2 Q1.fst Q2.fst h1u h2u hnd4Q.1.1).resolve_right d2
      have d3 : B.degree Q3.fst ≤ 6 := (hle2 Q3.fst Q2.fst h3u h2u (Ne.symm hnd4Q.2.1.1)).resolve_right d2
      have d4 : B.degree Q4.fst ≤ 6 := (hle2 Q4.fst Q2.fst h4u h2u (Ne.symm hnd4Q.2.1.2)).resolve_right d2
      exact ⟨Q2, Q1, Q3, Q4, List.Perm.swap _ _ _, hi2, hi1, hi3, hi4, d1, d3, d4⟩
  obtain ⟨A1, A2, A3, A4, hpermA, hi1, hi2, hi3, hi4, hd2, hd3, hd4⟩ := hpickA
  have hVA : Valid4 B u A1 A2 A3 A4 := valid4_perm hVQ hpermA
  have hhalfA := pair_bound_of_valid4 B₀ hVA.2.2.2 hi1 hi2 hi3 hi4
  have hnd4A : [A1.fst, A2.fst, A3.fst, A4.fst].Nodup :=
    hVA.2.2.2.sublist (List.Sublist.cons_cons _ (List.Sublist.cons _ (List.Sublist.cons_cons _ (List.Sublist.cons _
      (List.Sublist.cons_cons _ (List.Sublist.cons _ (List.Sublist.cons_cons _ (List.Sublist.cons _ List.Sublist.slnil))))))))
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd4A
  have ha23 : A2.fst ≠ A3.fst := hnd4A.2.1.1
  have ha24 : A2.fst ≠ A4.fst := hnd4A.2.1.2
  have hav2 := valid4_avoid_of_deg6 hu_adj (valid4_perm hVA (List.Perm.swap _ _ _)) (Or.inl rfl) hd2
  have hav3 := valid4_avoid_of_deg6 hu_adj (valid4_perm hVA ((List.Perm.swap A1 A3 [A2, A4]).trans (List.Perm.cons A1 (List.Perm.swap A2 A3 [A4])))) (Or.inl rfl) hd3
  have hav4 := valid4_avoid_of_deg6 hu_adj (valid4_perm hVA (by simpa using (List.perm_append_comm (l₁ := [A4]) (l₂ := [A1, A2, A3])))) (Or.inl rfl) hd4
  by_cases h21 : A2.fst ∉ A1.walk.support
  · by_cases h31 : A3.fst ∉ A1.walk.support
    · by_cases h41 : A4.fst ∉ A1.walk.support
      · exact halfCleanAt_of_all_avoid_A1 hcard hall_ev hu_adj hle2 B₀ hu_notB0 hVA hi1 hi2 hi3 hi4 h21 h31 h41
      · rcases hav4.resolve_left h41 with h4_2 | h4_3
        · exact halfCleanAt_done_m2 hcard hall_ev hu_adj B₀ hu_notB0 hVA (List.Perm.refl _) hhalfA (by simp) (by simp) ha24 h21 h4_2
        · exact halfCleanAt_done_m2 hcard hall_ev hu_adj B₀ hu_notB0 hVA
            (List.Perm.cons A1 (List.Perm.swap A2 A3 [A4])) hhalfA (by simp) (by simp) ha24 h21 h4_3
    · rcases hav3.resolve_left h31 with h3_2 | h3_4
      · exact halfCleanAt_done_m2 hcard hall_ev hu_adj B₀ hu_notB0 hVA (List.Perm.refl _) hhalfA (by simp) (by simp) ha23 h21 h3_2
      · exact halfCleanAt_done_m2 hcard hall_ev hu_adj B₀ hu_notB0 hVA
          (List.Perm.cons A1 ((List.Perm.swap A2 A4 [A3]).trans (List.Perm.cons A2 (List.Perm.swap A3 A4 [])))) hhalfA (by simp) (by simp) ha23 h21 h3_4
  · rcases hav2.resolve_left h21 with h2_3 | h2_4
    · rcases hav3 with h3_1 | h3_2 | h3_4
      · exact halfCleanAt_done_m2 hcard hall_ev hu_adj B₀ hu_notB0 hVA
          (List.Perm.cons A1 (List.Perm.swap A2 A3 [A4])) hhalfA (by simp) (by simp) ha23.symm h3_1 h2_3
      · exact halfCleanAt_done_m2 hcard hall_ev hu_adj B₀ hu_notB0 hVA
          ((List.Perm.swap A2 A3 [A1, A4]).trans ((List.Perm.cons A2 (List.Perm.swap A1 A3 [A4])).trans (List.Perm.swap A1 A2 [A3, A4])))
          hhalfA (by simp) (by simp) ha23 h2_3 h3_2
      · exact halfCleanAt_done_m2 hcard hall_ev hu_adj B₀ hu_notB0 hVA
          (by simpa using (List.perm_append_comm (l₁ := [A3, A4]) (l₂ := [A1, A2]))) hhalfA (by simp) (by simp) ha23 h2_3 h3_4
    · rcases hav4 with h4_1 | h4_2 | h4_3
      · exact halfCleanAt_done_m2 hcard hall_ev hu_adj B₀ hu_notB0 hVA
          (List.Perm.cons A1 ((List.Perm.swap A2 A4 [A3]).trans (List.Perm.cons A2 (List.Perm.swap A3 A4 [])))) hhalfA (by simp) (by simp) ha24.symm h4_1 h2_4
      · exact halfCleanAt_done_m2 hcard hall_ev hu_adj B₀ hu_notB0 hVA
          ((List.Perm.cons A4 (List.Perm.swap A1 A2 [A3])).trans
            ((List.Perm.swap A1 A4 [A2, A3]).trans (List.Perm.cons A1 ((List.Perm.swap A2 A4 [A3]).trans (List.Perm.cons A2 (List.Perm.swap A3 A4 []))))))
          hhalfA (by simp) (by simp) ha24 h2_4 h4_2
      · exact halfCleanAt_done_m2 hcard hall_ev hu_adj B₀ hu_notB0 hVA
          ((List.Perm.swap A3 A4 [A1, A2]).trans (by simpa using (List.perm_append_comm (l₁ := [A3, A4]) (l₂ := [A1, A2]))))
          hhalfA (by simp) (by simp) ha24 h2_4 h4_3

/-- **Unconditional `HalfCleanAt B B₀` with a Universal Vertex `u ∉ B₀` and `≤ 2` Universal Vertices Total!** -/
private lemma halfCleanAt_of_univ_notB0_le2_univ {W : Type*} [Fintype W] [DecidableEq W]
    {B : SimpleGraph W} [DecidableRel B.Adj]
    (hcard : Fintype.card W = 9)
    (hall_ev : ∀ v : W, Even (B.degree v))
    {u : W} (hu : B.degree u = 8)
    (hle2 : ∀ x y : W, x ≠ u → y ≠ u → x ≠ y → B.degree x ≤ 6 ∨ B.degree y ≤ 6)
    (B₀ : Finset W) (hu_notB0 : u ∉ B₀) :
    ∃ L : List (PathPiece B),
      IsCleanDecomp B L ∧ 2 * (B₀ ∩ evenSupport B L).card ≤ B₀.card := by
  have hu_adj : ∀ w : W, w ≠ u → B.Adj u w := by
    intro w hwu
    have hsub : B.neighborFinset u ⊆ Finset.univ.erase u := fun z hz =>
      Finset.mem_erase.mpr ⟨((mem_neighborFinset B u z).mp hz).ne.symm, Finset.mem_univ _⟩
    have heq := Finset.eq_of_subset_of_card_le hsub (by
      rw [Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, hcard,
        B.card_neighborFinset_eq_degree, hu])
    exact (mem_neighborFinset B u w).mp (heq ▸ Finset.mem_erase.mpr ⟨hwu, Finset.mem_univ _⟩)
  let S8 : Set W := {x : W | x ≠ u}
  let H : SimpleGraph S8 := B.induce S8
  have hS8_card : Fintype.card S8 = 8 := by
    rw [Fintype.card_of_subtype (Finset.univ.erase u) (by intro x; simp [S8]),
      Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, hcard]
  have hH_odd : ∀ x : S8, Odd (H.degree x) := fun x => by
    have hdeg_add : H.degree x + 1 = B.degree x.1 := by
      have h1 : B.neighborFinset x.1 =
          insert u ((H.neighborFinset x).map ⟨Subtype.val, Subtype.val_injective⟩) := by
        ext w; simp only [Finset.mem_insert, Finset.mem_map, Function.Embedding.coeFn_mk, mem_neighborFinset]
        constructor
        · intro hadj
          by_cases hwu : w = u
          · exact Or.inl hwu
          · exact Or.inr ⟨⟨w, hwu⟩, hadj, rfl⟩
        · rintro (rfl | ⟨⟨z, hz⟩, hadj, rfl⟩)
          · exact (hu_adj x.1 x.2).symm
          · exact hadj
      have hnot : u ∉ (H.neighborFinset x).map ⟨Subtype.val, Subtype.val_injective⟩ := by
        intro hm; rcases Finset.mem_map.mp hm with ⟨⟨z, hz⟩, _, hzu⟩; exact hz hzu
      rw [← B.card_neighborFinset_eq_degree, h1, Finset.card_insert_of_notMem hnot,
        Finset.card_map, H.card_neighborFinset_eq_degree]
    rcases hall_ev x.1 with ⟨k, hk⟩
    exact ⟨k - 1, by omega⟩
  obtain ⟨L8, ⟨hL8_pd, hL8_u⟩, hL8_len, hL8_ec⟩ := Erdos583.C6AllOdd.lovasz_all_odd_list H hH_odd
  rw [hS8_card] at hL8_len
  rcases L8 with _ | ⟨P1, _ | ⟨P2, _ | ⟨P3, _ | ⟨P4, _ | _⟩⟩⟩⟩ <;> simp at hL8_len
  let emb8 : H →g B := ⟨Subtype.val, fun h => h⟩
  let R1 := P1.map emb8 Subtype.val_injective
  let R2 := P2.map emb8 Subtype.val_injective
  let R3 := P3.map emb8 Subtype.val_injective
  let R4 := P4.map emb8 Subtype.val_injective
  have hpdR : PairwiseEdgeDisj [R1, R2, R3, R4] := hL8_pd.map emb8 Subtype.val_injective
  have hu_avR : ∀ P ∈ ([R1, R2, R3, R4] : List (PathPiece B)), u ∉ P.walk.support := by
    have hav1 : ∀ (Q : PathPiece H), u ∉ (Q.map emb8 Subtype.val_injective).walk.support := fun Q hm => by
      have h1 : u ∈ Q.walk.support.map emb8 := by simpa [PathPiece.map] using hm
      rcases List.mem_map.mp h1 with ⟨y, _, hyu⟩
      exact y.2 hyu
    intro P hP; simp only [List.mem_cons, List.not_mem_nil, or_false] at hP
    rcases hP with rfl | rfl | rfl | rfl <;> exact hav1 _
  have hcovR : ∀ e ∈ B.edgeSet, u ∉ e → e ∈ edgeUnion [R1, R2, R3, R4] := by
    intro e he hue
    induction e using Sym2.ind with | _ a b =>
    have ha : a ≠ u := fun h => hue (by simp [h])
    have hb : b ≠ u := fun h => hue (by simp [h])
    have heH : s(⟨a, ha⟩, ⟨b, hb⟩) ∈ H.edgeSet := he
    rw [← hL8_u] at heH
    have hmu : edgeUnion [R1, R2, R3, R4] = (Sym2.map emb8) '' edgeUnion [P1, P2, P3, P4] :=
      edgeUnion_map emb8 Subtype.val_injective [P1, P2, P3, P4]
    rw [hmu]
    exact ⟨s(⟨a, ha⟩, ⟨b, hb⟩), heH, rfl⟩
  have hnd8R : [R1.fst, R1.snd, R2.fst, R2.snd, R3.fst, R3.snd, R4.fst, R4.snd].Nodup := by
    have hdisj4 : ∀ (x : S8),
        ((x = P1.fst ∨ x = P1.snd) → ¬ (x = P2.fst ∨ x = P2.snd) ∧ ¬ (x = P3.fst ∨ x = P3.snd) ∧ ¬ (x = P4.fst ∨ x = P4.snd)) ∧
        ((x = P2.fst ∨ x = P2.snd) → ¬ (x = P3.fst ∨ x = P3.snd) ∧ ¬ (x = P4.fst ∨ x = P4.snd)) ∧
        ((x = P3.fst ∨ x = P3.snd) → ¬ (x = P4.fst ∨ x = P4.snd)) := by
      intro x
      have h1 := hL8_ec x
      simp only [endCount, List.countP_cons, List.countP_nil, decide_eq_true_eq] at h1
      split_ifs at h1 with c4 c3 c2 c1 <;> (try omega) <;>
        exact ⟨fun h1' => ⟨fun h2' => by tauto, fun h3' => by tauto, fun h4' => by tauto⟩,
          fun h2' => ⟨fun h3' => by tauto, fun h4' => by tauto⟩,
          fun h3' h4' => by tauto⟩
    have hval : ∀ {a b : S8}, a ≠ b → a.1 ≠ b.1 := fun h heq => h (Subtype.ext heq)
    have hne : ∀ (A B : PathPiece H),
        (∀ x, (x = A.fst ∨ x = A.snd) → ¬ (x = B.fst ∨ x = B.snd)) →
        A.fst.1 ≠ B.fst.1 ∧ A.fst.1 ≠ B.snd.1 ∧ A.snd.1 ≠ B.fst.1 ∧ A.snd.1 ≠ B.snd.1 := fun A B h =>
      ⟨hval (fun e => h A.fst (Or.inl rfl) (Or.inl e)),
       hval (fun e => h A.fst (Or.inl rfl) (Or.inr e)),
       hval (fun e => h A.snd (Or.inr rfl) (Or.inl e)),
       hval (fun e => h A.snd (Or.inr rfl) (Or.inr e))⟩
    have d12 := hne P1 P2 (fun x hx => ((hdisj4 x).1 hx).1)
    have d13 := hne P1 P3 (fun x hx => ((hdisj4 x).1 hx).2.1)
    have d14 := hne P1 P4 (fun x hx => ((hdisj4 x).1 hx).2.2)
    have d23 := hne P2 P3 (fun x hx => ((hdisj4 x).2.1 hx).1)
    have d24 := hne P2 P4 (fun x hx => ((hdisj4 x).2.1 hx).2)
    have d34 := hne P3 P4 (fun x hx => (hdisj4 x).2.2 hx)
    simp only [R1, R2, R3, R4, PathPiece.map, emb8, List.nodup_cons, List.mem_cons,
      List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true]
    exact ⟨⟨hval P1.ne_ends, d12.1, d12.2.1, d13.1, d13.2.1, d14.1, d14.2.1⟩,
      ⟨d12.2.2.1, d12.2.2.2, d13.2.2.1, d13.2.2.2, d14.2.2.1, d14.2.2.2⟩,
      ⟨hval P2.ne_ends, d23.1, d23.2.1, d24.1, d24.2.1⟩,
      ⟨d23.2.2.1, d23.2.2.2, d24.2.2.1, d24.2.2.2⟩,
      ⟨hval P3.ne_ends, d34.1, d34.2.1⟩,
      ⟨d34.2.2.1, d34.2.2.2⟩,
      ⟨hval P4.ne_ends, not_false⟩⟩
  exact halfCleanAt_of_four_pieces_le2_univ hcard hall_ev hu_adj hle2 R1 R2 R3 R4 hpdR hu_avR hcovR hnd8R B₀ hu_notB0

/- ### Section 3: All Universal Vertices Inside `B₀` (`3-Univ` All-In-`B₀` + `deg(y) = 6` Odd-`B₀` Closure) -/

/-- **Universal `3-Universal-Vertex` 5-Path Clean Template with `S(L) = {0, 1, 6, 7, 8}`:**
Used when `|B₀| = 7` with `{u₁, u₂, u₃} ⊆ B₀` and the two vertices `∉ B₀` are the endpoints `{0, 1}` of `R1`! -/
private lemma template_3univ_01678_fin9 {G : SimpleGraph (Fin 9)} [DecidableRel G.Adj]
    (hall_ev : ∀ v : Fin 9, Even (G.degree v))
    (h6 : ∀ v : Fin 9, v ≠ 6 → G.Adj 6 v)
    (h7 : ∀ v : Fin 9, v ≠ 7 → G.Adj 7 v)
    (h8 : ∀ v : Fin 9, v ≠ 8 → G.Adj 8 v)
    (R1 R2 R3 : PathPiece G)
    (hR1 : R1.fst = 0 ∧ R1.snd = 1) (hR2 : R2.fst = 2 ∧ R2.snd = 3) (hR3 : R3.fst = 4 ∧ R3.snd = 5)
    (hd12 : Disjoint R1.walk.toSubgraph.edgeSet R2.walk.toSubgraph.edgeSet)
    (hd13 : Disjoint R1.walk.toSubgraph.edgeSet R3.walk.toSubgraph.edgeSet)
    (hd23 : Disjoint R2.walk.toSubgraph.edgeSet R3.walk.toSubgraph.edgeSet)
    (hav1 : ∀ x : Fin 9, x ∈ ([6, 7, 8] : List (Fin 9)) → x ∉ R1.walk.support)
    (hav2 : ∀ x : Fin 9, x ∈ ([6, 7, 8] : List (Fin 9)) → x ∉ R2.walk.support)
    (hav3 : ∀ x : Fin 9, x ∈ ([6, 7, 8] : List (Fin 9)) → x ∉ R3.walk.support)
    (hcov : ∀ e ∈ G.edgeSet, (6 : Fin 9) ∉ e → (7 : Fin 9) ∉ e → (8 : Fin 9) ∉ e →
      e ∈ R1.walk.toSubgraph.edgeSet ∨ e ∈ R2.walk.toSubgraph.edgeSet ∨ e ∈ R3.walk.toSubgraph.edgeSet) :
    ∃ L : List (PathPiece G),
      IsCleanDecomp G L ∧
      (∀ v : Fin 9, endCount L v = if v = 0 ∨ v = 1 ∨ v = 6 ∨ v = 7 ∨ v = 8 then 2 else 0) := by
  have hQ_adj : ∀ (es : List (Sym2 (Fin 9))),
      es.all (fun e => !e.IsDiag && (decide ((6 : Fin 9) ∈ e) || decide ((7 : Fin 9) ∈ e) || decide ((8 : Fin 9) ∈ e))) = true →
      ∀ e ∈ es, e ∈ G.edgeSet := by
    intro es hchk e he
    have h1 := List.all_eq_true.mp hchk e he
    induction e using Sym2.ind with | _ a b =>
    simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_true, decide_eq_true_eq,
      decide_eq_false_iff_not, Sym2.mk_isDiag_iff, Sym2.mem_iff] at h1
    rcases h1 with ⟨hne, (h6' | h7') | h8'⟩
    · rcases h6' with rfl | rfl <;> [exact h6 _ (Ne.symm hne); exact (h6 _ hne).symm]
    · rcases h7' with rfl | rfl <;> [exact h7 _ (Ne.symm hne); exact (h7 _ hne).symm]
    · rcases h8' with rfl | rfl <;> [exact h8 _ (Ne.symm hne); exact (h8 _ hne).symm]
  let Q1 := extendPre1Suf (6 : Fin 9) R1 [7, 8] (List.cons_ne_nil _ _) (by decide) (hav1 6 (by decide)) (by decide)
    (fun y hy => hav1 y (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hy ⊢; tauto))
    (by rw [hR1.1]; exact h6 0 (by decide))
    (by rw [hR1.2]; exact hQ_adj (listEdges [1, 7, 8]) (by decide))
  let Q2 := extendPre1Suf (7 : Fin 9) R2 [8, 6] (List.cons_ne_nil _ _) (by decide) (hav2 7 (by decide)) (by decide)
    (fun y hy => hav2 y (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hy ⊢; tauto))
    (by rw [hR2.1]; exact h7 2 (by decide))
    (by rw [hR2.2]; exact hQ_adj (listEdges [3, 8, 6]) (by decide))
  let Q3 := extendPre1Suf (8 : Fin 9) R3 [6, 7] (List.cons_ne_nil _ _) (by decide) (hav3 8 (by decide)) (by decide)
    (fun y hy => hav3 y (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hy ⊢; tauto))
    (by rw [hR3.1]; exact h8 4 (by decide))
    (by rw [hR3.2]; exact hQ_adj (listEdges [5, 6, 7]) (by decide))
  let e1 : List (Sym2 (Fin 9)) := [s(6, 0), s(1, 7), s(7, 8)]
  let e2 : List (Sym2 (Fin 9)) := [s(7, 2), s(3, 8), s(8, 6)]
  let e3 : List (Sym2 (Fin 9)) := [s(8, 4), s(5, 6), s(6, 7)]
  let e4 : List (Sym2 (Fin 9)) := listEdges [0, 8, 5, 7, 4, 6, 1]
  let e5 : List (Sym2 (Fin 9)) := listEdges [0, 7, 3, 6, 2, 8, 1]
  let Q4 := pieceOfList (0 : Fin 9) 8 [5, 7, 4, 6, 1] (by decide) (hQ_adj e4 (by decide))
  let Q5 := pieceOfList (0 : Fin 9) 7 [3, 6, 2, 8, 1] (by decide) (hQ_adj e5 (by decide))
  have hQ1e : ∀ e, e ∈ Q1.walk.toSubgraph.edgeSet ↔ e ∈ R1.walk.toSubgraph.edgeSet ∨ e ∈ e1 := fun e => by
    have hs : s(6, R1.fst) = s((6 : Fin 9), 0) := congrArg (fun x => s((6 : Fin 9), x)) hR1.1
    have hl : listEdges [R1.snd, 7, 8] = listEdges [1, 7, 8] := congrArg (fun x => listEdges [x, 7, 8]) hR1.2
    dsimp only [Q1]; rw [extendPre1Suf_edgeSet, hs, hl]; simp only [e1, listEdges, List.mem_cons, List.not_mem_nil, or_false]; tauto
  have hQ2e : ∀ e, e ∈ Q2.walk.toSubgraph.edgeSet ↔ e ∈ R2.walk.toSubgraph.edgeSet ∨ e ∈ e2 := fun e => by
    have hs : s(7, R2.fst) = s((7 : Fin 9), 2) := congrArg (fun x => s((7 : Fin 9), x)) hR2.1
    have hl : listEdges [R2.snd, 8, 6] = listEdges [3, 8, 6] := congrArg (fun x => listEdges [x, 8, 6]) hR2.2
    dsimp only [Q2]; rw [extendPre1Suf_edgeSet, hs, hl]; simp only [e2, listEdges, List.mem_cons, List.not_mem_nil, or_false]; tauto
  have hQ3e : ∀ e, e ∈ Q3.walk.toSubgraph.edgeSet ↔ e ∈ R3.walk.toSubgraph.edgeSet ∨ e ∈ e3 := fun e => by
    have hs : s(8, R3.fst) = s((8 : Fin 9), 4) := congrArg (fun x => s((8 : Fin 9), x)) hR3.1
    have hl : listEdges [R3.snd, 6, 7] = listEdges [5, 6, 7] := congrArg (fun x => listEdges [x, 6, 7]) hR3.2
    dsimp only [Q3]; rw [extendPre1Suf_edgeSet, hs, hl]; simp only [e3, listEdges, List.mem_cons, List.not_mem_nil, or_false]; tauto
  have hQ4e : ∀ e, e ∈ Q4.walk.toSubgraph.edgeSet ↔ e ∈ e4 := fun e => by
    rw [Walk.mem_edges_toSubgraph, pieceOfList_edges]
  have hQ5e : ∀ e, e ∈ Q5.walk.toSubgraph.edgeSet ↔ e ∈ e5 := fun e => by
    rw [Walk.mem_edges_toSubgraph, pieceOfList_edges]
  have hmem_supp_of_edge : ∀ (R : PathPiece G) (e : Sym2 (Fin 9)), e ∈ R.walk.toSubgraph.edgeSet →
      ∀ x : Fin 9, x ∈ e → x ∈ R.walk.support := by
    intro R e he x hx
    induction e using Sym2.ind with | _ a b =>
    have he' := (Walk.mem_edges_toSubgraph _).mp he
    rcases Sym2.mem_iff.mp hx with rfl | rfl
    · exact Walk.fst_mem_support_of_mem_edges R.walk he'
    · exact Walk.snd_mem_support_of_mem_edges R.walk he'
  have hR_disj_list : ∀ (R : PathPiece G), (∀ x ∈ ([6, 7, 8] : List (Fin 9)), x ∉ R.walk.support) →
      ∀ (es : List (Sym2 (Fin 9))),
        es.all (fun e => decide ((6 : Fin 9) ∈ e) || decide ((7 : Fin 9) ∈ e) || decide ((8 : Fin 9) ∈ e)) = true →
        ∀ e, e ∈ R.walk.toSubgraph.edgeSet → e ∉ es := by
    intro R hav es hchk e heR hees
    have h1 := List.all_eq_true.mp hchk e hees
    simp only [Bool.or_eq_true, decide_eq_true_eq] at h1
    rcases h1 with (h6' | h7') | h8'
    · exact hav 6 (by decide) (hmem_supp_of_edge R e heR 6 h6')
    · exact hav 7 (by decide) (hmem_supp_of_edge R e heR 7 h7')
    · exact hav 8 (by decide) (hmem_supp_of_edge R e heR 8 h8')
  have hdisj_RR : ∀ (A B : PathPiece G) (RA RB : PathPiece G) (esA esB : List (Sym2 (Fin 9))),
      (∀ e, e ∈ A.walk.toSubgraph.edgeSet ↔ e ∈ RA.walk.toSubgraph.edgeSet ∨ e ∈ esA) →
      (∀ e, e ∈ B.walk.toSubgraph.edgeSet ↔ e ∈ RB.walk.toSubgraph.edgeSet ∨ e ∈ esB) →
      Disjoint RA.walk.toSubgraph.edgeSet RB.walk.toSubgraph.edgeSet →
      (∀ x ∈ ([6, 7, 8] : List (Fin 9)), x ∉ RA.walk.support) →
      (∀ x ∈ ([6, 7, 8] : List (Fin 9)), x ∉ RB.walk.support) →
      esA.all (fun e => decide ((6 : Fin 9) ∈ e) || decide ((7 : Fin 9) ∈ e) || decide ((8 : Fin 9) ∈ e)) = true →
      esB.all (fun e => decide ((6 : Fin 9) ∈ e) || decide ((7 : Fin 9) ∈ e) || decide ((8 : Fin 9) ∈ e)) = true →
      esA.all (fun e => !decide (e ∈ esB)) = true →
      Disjoint A.walk.toSubgraph.edgeSet B.walk.toSubgraph.edgeSet := by
    intro A B RA RB esA esB hA hB hd havA havB hchkA hchkB hdes
    rw [Set.disjoint_left]; intro e heA heB
    rw [hA] at heA; rw [hB] at heB
    rcases heA with h1 | h1 <;> rcases heB with h2 | h2
    · exact Set.disjoint_left.mp hd h1 h2
    · exact hR_disj_list RA havA esB hchkB e h1 h2
    · exact hR_disj_list RB havB esA hchkA e h2 h1
    · have hc := List.all_eq_true.mp hdes e h1
      simp only [Bool.not_eq_true', decide_eq_false_iff_not] at hc; exact hc h2
  have hdisj_RL : ∀ (A B : PathPiece G) (RA : PathPiece G) (esA esB : List (Sym2 (Fin 9))),
      (∀ e, e ∈ A.walk.toSubgraph.edgeSet ↔ e ∈ RA.walk.toSubgraph.edgeSet ∨ e ∈ esA) →
      (∀ e, e ∈ B.walk.toSubgraph.edgeSet ↔ e ∈ esB) →
      (∀ x ∈ ([6, 7, 8] : List (Fin 9)), x ∉ RA.walk.support) →
      esB.all (fun e => decide ((6 : Fin 9) ∈ e) || decide ((7 : Fin 9) ∈ e) || decide ((8 : Fin 9) ∈ e)) = true →
      esA.all (fun e => !decide (e ∈ esB)) = true →
      Disjoint A.walk.toSubgraph.edgeSet B.walk.toSubgraph.edgeSet := by
    intro A B RA esA esB hA hB havA hchkB hdes
    rw [Set.disjoint_left]; intro e heA heB
    rw [hA] at heA; rw [hB] at heB
    rcases heA with h1 | h1
    · exact hR_disj_list RA havA esB hchkB e h1 heB
    · have hc := List.all_eq_true.mp hdes e h1
      simp only [Bool.not_eq_true', decide_eq_false_iff_not] at hc; exact hc heB
  let L : List (PathPiece G) := [Q1, Q2, Q3, Q4, Q5]
  have hpd : PairwiseEdgeDisj L := by
    simp only [L, PairwiseEdgeDisj, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false]
    refine ⟨?_, ?_, ?_, ?_, ?_, List.Pairwise.nil⟩
    · rintro Q (rfl | rfl | rfl | rfl)
      · exact hdisj_RR Q1 Q2 R1 R2 e1 e2 hQ1e hQ2e hd12 hav1 hav2 (by decide) (by decide) (by decide)
      · exact hdisj_RR Q1 Q3 R1 R3 e1 e3 hQ1e hQ3e hd13 hav1 hav3 (by decide) (by decide) (by decide)
      · exact hdisj_RL Q1 Q4 R1 e1 e4 hQ1e hQ4e hav1 (by decide) (by decide)
      · exact hdisj_RL Q1 Q5 R1 e1 e5 hQ1e hQ5e hav1 (by decide) (by decide)
    · rintro Q (rfl | rfl | rfl)
      · exact hdisj_RR Q2 Q3 R2 R3 e2 e3 hQ2e hQ3e hd23 hav2 hav3 (by decide) (by decide) (by decide)
      · exact hdisj_RL Q2 Q4 R2 e2 e4 hQ2e hQ4e hav2 (by decide) (by decide)
      · exact hdisj_RL Q2 Q5 R2 e2 e5 hQ2e hQ5e hav2 (by decide) (by decide)
    · rintro Q (rfl | rfl)
      · exact hdisj_RL Q3 Q4 R3 e3 e4 hQ3e hQ4e hav3 (by decide) (by decide)
      · exact hdisj_RL Q3 Q5 R3 e3 e5 hQ3e hQ5e hav3 (by decide) (by decide)
    · rintro Q rfl
      rw [Set.disjoint_left]; intro e h4 h5
      rw [hQ4e] at h4; rw [hQ5e] at h5
      have hc := List.all_eq_true.mp (by decide : e4.all (fun e => !decide (e ∈ e5)) = true) e h4
      simp only [Bool.not_eq_true', decide_eq_false_iff_not] at hc; exact hc h5
    · intro _ h; exact h.elim
  have hu : edgeUnion L = G.edgeSet := by
    ext e; constructor
    · intro he
      rcases Set.mem_iUnion₂.mp he with ⟨P, _, hP⟩
      exact P.walk.edges_subset_edgeSet ((Walk.mem_edges_toSubgraph _).mp hP)
    · intro he
      by_cases h678 : (6 : Fin 9) ∈ e ∨ (7 : Fin 9) ∈ e ∨ (8 : Fin 9) ∈ e
      · induction e using Sym2.ind with | _ a b =>
        have hne : a ≠ b := he.ne
        have hcov21 : ∀ a b : Fin 9, a ≠ b →
            ((6 : Fin 9) ∈ s(a, b) ∨ (7 : Fin 9) ∈ s(a, b) ∨ (8 : Fin 9) ∈ s(a, b)) →
            s(a, b) ∈ e1 ∨ s(a, b) ∈ e2 ∨ s(a, b) ∈ e3 ∨ s(a, b) ∈ e4 ∨ s(a, b) ∈ e5 := by decide
        rcases hcov21 a b hne h678 with h | h | h | h | h
        · exact Set.mem_iUnion₂.mpr ⟨Q1, by simp [L], (hQ1e _).mpr (Or.inr h)⟩
        · exact Set.mem_iUnion₂.mpr ⟨Q2, by simp [L], (hQ2e _).mpr (Or.inr h)⟩
        · exact Set.mem_iUnion₂.mpr ⟨Q3, by simp [L], (hQ3e _).mpr (Or.inr h)⟩
        · exact Set.mem_iUnion₂.mpr ⟨Q4, by simp [L], (hQ4e _).mpr h⟩
        · exact Set.mem_iUnion₂.mpr ⟨Q5, by simp [L], (hQ5e _).mpr h⟩
      · push Not at h678
        rcases hcov e he h678.1 h678.2.1 h678.2.2 with h | h | h
        · exact Set.mem_iUnion₂.mpr ⟨Q1, by simp [L], (hQ1e _).mpr (Or.inl h)⟩
        · exact Set.mem_iUnion₂.mpr ⟨Q2, by simp [L], (hQ2e _).mpr (Or.inl h)⟩
        · exact Set.mem_iUnion₂.mpr ⟨Q3, by simp [L], (hQ3e _).mpr (Or.inl h)⟩
  have hec : ∀ v : Fin 9, endCount L v = if v = 0 ∨ v = 1 ∨ v = 6 ∨ v = 7 ∨ v = 8 then 2 else 0 := fun v => by
    have h1 : Q1.fst = 6 ∧ Q1.snd = 8 := ⟨rfl, rfl⟩
    have h2 : Q2.fst = 7 ∧ Q2.snd = 6 := ⟨rfl, rfl⟩
    have h3 : Q3.fst = 8 ∧ Q3.snd = 7 := ⟨rfl, rfl⟩
    have h4 : Q4.fst = 0 ∧ Q4.snd = 1 := ⟨rfl, rfl⟩
    have h5 : Q5.fst = 0 ∧ Q5.snd = 1 := ⟨rfl, rfl⟩
    simp only [endCount, L, List.countP_cons, List.countP_nil, h1.1, h1.2, h2.1, h2.2,
      h3.1, h3.2, h4.1, h4.2, h5.1, h5.2]
    fin_cases v <;> decide
  refine ⟨L, ⟨⟨hpd, hu⟩, ?_, ?_⟩, hec⟩
  · intro v hodd; exact absurd (hall_ev v) (Nat.not_even_iff_odd.mpr hodd)
  · intro v _; rw [hec v]; split_ifs <;> simp

/-- **Unconditional `HalfCleanAt B B₀` with 3 Universal Vertices ALL Inside `B₀` (`B₀ ⊊ univ`):**
Uses `template_3univ_avoid578_fin9` (`|B₀| ≤ 6`), `template_3univ_allEven_fin9` (`|B₀| = 8` or `|B₀| = 7`
with two `∉ B₀` vertices in different pairs), and `template_3univ_01678_fin9` (`|B₀| = 7` same pair)! -/
private lemma halfCleanAt_of_three_univ_all_in_B0 {W : Type*} [Fintype W] [DecidableEq W]
    {B : SimpleGraph W} [DecidableRel B.Adj]
    (hcard : Fintype.card W = 9)
    (hall_ev : ∀ v : W, Even (B.degree v))
    {u₁ u₂ u₃ : W} (h12 : u₁ ≠ u₂) (h13 : u₁ ≠ u₃) (h23 : u₂ ≠ u₃)
    (hu₁ : B.degree u₁ = 8) (hu₂ : B.degree u₂ = 8) (hu₃ : B.degree u₃ = 8)
    {B₀ : Finset W} (hu1_B0 : u₁ ∈ B₀) (hu2_B0 : u₂ ∈ B₀) (hu3_B0 : u₃ ∈ B₀)
    {y : W} (hy_notB0 : y ∉ B₀) :
    ∃ L : List (PathPiece B),
      IsCleanDecomp B L ∧ 2 * (B₀ ∩ evenSupport B L).card ≤ B₀.card := by
  have hadj_univ : ∀ u : W, B.degree u = 8 → ∀ w : W, w ≠ u → B.Adj u w := by
    intro u hdu w hwu
    have hsub : B.neighborFinset u ⊆ Finset.univ.erase u := fun z hz =>
      Finset.mem_erase.mpr ⟨((mem_neighborFinset B u z).mp hz).ne.symm, Finset.mem_univ _⟩
    have heq := Finset.eq_of_subset_of_card_le hsub (by
      rw [Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, hcard,
        B.card_neighborFinset_eq_degree, hdu])
    exact (mem_neighborFinset B u w).mp (heq ▸ Finset.mem_erase.mpr ⟨hwu, Finset.mem_univ _⟩)
  let S6 : Set W := {x : W | x ≠ u₁ ∧ x ≠ u₂ ∧ x ≠ u₃}
  let G6 : SimpleGraph S6 := B.induce S6
  have hS6_card : Fintype.card S6 = 6 := by
    have heq : (Finset.univ.filter (fun x : W => x ≠ u₁ ∧ x ≠ u₂ ∧ x ≠ u₃)) =
        ((Finset.univ.erase u₁).erase u₂).erase u₃ := by
      ext x; simp [Finset.mem_erase, and_assoc, and_comm]
    rw [Fintype.card_of_subtype (Finset.univ.filter (fun x : W => x ≠ u₁ ∧ x ≠ u₂ ∧ x ≠ u₃)) (by intro x; simp [S6])]
    rw [heq, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨h23.symm, Finset.mem_erase.mpr ⟨h13.symm, Finset.mem_univ _⟩⟩),
      Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨h12.symm, Finset.mem_univ _⟩),
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hcard]
  have hG6_odd : ∀ x : S6, Odd (G6.degree x) := fun x => by
    have hdeg_add : G6.degree x + 3 = B.degree x.1 := by
      have h1 : B.neighborFinset x.1 =
          (G6.neighborFinset x).map ⟨Subtype.val, Subtype.val_injective⟩ ∪ {u₁, u₂, u₃} := by
        ext w; simp only [Finset.mem_union, Finset.mem_map, Function.Embedding.coeFn_mk,
          Finset.mem_insert, Finset.mem_singleton, mem_neighborFinset]
        constructor
        · intro hadj
          by_cases h1 : w = u₁
          · exact Or.inr (Or.inl h1)
          · by_cases h2 : w = u₂
            · exact Or.inr (Or.inr (Or.inl h2))
            · by_cases h3 : w = u₃
              · exact Or.inr (Or.inr (Or.inr h3))
              · exact Or.inl ⟨⟨w, ⟨h1, h2, h3⟩⟩, hadj, rfl⟩
        · rintro (⟨⟨z, hz⟩, hadj, rfl⟩ | h1 | h2 | h3)
          · exact hadj
          · rw [h1]; exact (hadj_univ u₁ hu₁ x.1 x.2.1).symm
          · rw [h2]; exact (hadj_univ u₂ hu₂ x.1 x.2.2.1).symm
          · rw [h3]; exact (hadj_univ u₃ hu₃ x.1 x.2.2.2).symm
      have hdisj : Disjoint ((G6.neighborFinset x).map ⟨Subtype.val, Subtype.val_injective⟩) ({u₁, u₂, u₃} : Finset W) := by
        rw [Finset.disjoint_left]; intro w hw1 hw2
        rcases Finset.mem_map.mp hw1 with ⟨⟨z, hz⟩, _, rfl⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw2
        rcases hw2 with h1 | h2 | h3
        · exact hz.1 h1
        · exact hz.2.1 h2
        · exact hz.2.2 h3
      have hcard3 : ({u₁, u₂, u₃} : Finset W).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [h12, h13]), Finset.card_insert_of_notMem (by simp [h23]), Finset.card_singleton]
      rw [← B.card_neighborFinset_eq_degree, h1, Finset.card_union_of_disjoint hdisj,
        Finset.card_map, G6.card_neighborFinset_eq_degree, hcard3]
    rcases hall_ev x.1 with ⟨k, hk⟩
    exact ⟨k - 2, by omega⟩
  obtain ⟨L6, ⟨hL6_pd, hL6_u⟩, hL6_len, hL6_ec⟩ := Erdos583.C6AllOdd.lovasz_all_odd_list G6 hG6_odd
  rw [hS6_card] at hL6_len
  rcases L6 with _ | ⟨P1, _ | ⟨P2, _ | ⟨P3, _ | _⟩⟩⟩ <;> simp at hL6_len
  -- Lift helper returning ALL THREE templates for any valid ordered triple `(A1, A2, A3)`!
  have hbuild3 : ∀ (A1 A2 A3 : PathPiece G6),
      PairwiseEdgeDisj [A1, A2, A3] → edgeUnion [A1, A2, A3] = G6.edgeSet →
      [A1.fst.1, A1.snd.1, A2.fst.1, A2.snd.1, A3.fst.1, A3.snd.1].Nodup →
      (∃ L : List (PathPiece B), IsCleanDecomp B L ∧ evenSupport B L ⊆ {A1.fst.1, A2.fst.1, u₁, u₂, u₃}) ∧
      (∃ L : List (PathPiece B), IsCleanDecomp B L ∧ evenSupport B L ⊆ {A1.fst.1, A1.snd.1, u₁, u₂, u₃}) ∧
      (∃ L : List (PathPiece B), IsCleanDecomp B L ∧ ∀ v ∈ evenSupport B L, v ≠ A3.snd.1 ∧ v ≠ u₂ ∧ v ≠ u₃) := by
    intro A1 A2 A3 hpdA huA hnd6
    have hnd9 : [A1.fst.1, A1.snd.1, A2.fst.1, A2.snd.1, A3.fst.1, A3.snd.1, u₁, u₂, u₃].Nodup := by
      change ([A1.fst.1, A1.snd.1, A2.fst.1, A2.snd.1, A3.fst.1, A3.snd.1] ++ [u₁, u₂, u₃]).Nodup
      rw [List.nodup_append]
      refine ⟨hnd6, by simp [h12, h13, h23], ?_⟩
      intro x hx y hy hxy; subst hxy
      have hxS : x ∈ S6 := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
        · exact A1.fst.2
        · exact A1.snd.2
        · exact A2.fst.2
        · exact A2.snd.2
        · exact A3.fst.2
        · exact A3.snd.2
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl | rfl
      · exact hxS.1 rfl
      · exact hxS.2.1 rfl
      · exact hxS.2.2 rfl
    let eqv : Fin 9 ≃ W :=
      fin9EquivOfList hcard [A1.fst.1, A1.snd.1, A2.fst.1, A2.snd.1, A3.fst.1, A3.snd.1, u₁, u₂, u₃] rfl hnd9
    let Gf : SimpleGraph (Fin 9) := B.comap eqv
    have hdeg_f : ∀ i : Fin 9, Gf.degree i = B.degree (eqv i) := fun i => by
      rw [← Gf.card_neighborFinset_eq_degree, ← B.card_neighborFinset_eq_degree]
      refine Finset.card_bij (fun j _ => eqv j)
        (fun j hj => (mem_neighborFinset B (eqv i) (eqv j)).mpr ((mem_neighborFinset Gf i j).mp hj))
        (fun _ _ _ _ h => eqv.injective h)
        (fun w hw => ⟨eqv.symm w, (mem_neighborFinset Gf i (eqv.symm w)).mpr
          (by change B.Adj (eqv i) (eqv (eqv.symm w)); rw [eqv.apply_symm_apply]; exact (mem_neighborFinset B (eqv i) w).mp hw),
          eqv.apply_symm_apply w⟩)
    have hall_ev_f : ∀ i : Fin 9, Even (Gf.degree i) := fun i => by rw [hdeg_f]; exact hall_ev (eqv i)
    have h6f : ∀ v : Fin 9, v ≠ 6 → Gf.Adj 6 v := fun v hv => by
      change B.Adj (eqv 6) (eqv v); exact hadj_univ u₁ hu₁ (eqv v) (fun h => hv (eqv.injective h))
    have h7f : ∀ v : Fin 9, v ≠ 7 → Gf.Adj 7 v := fun v hv => by
      change B.Adj (eqv 7) (eqv v); exact hadj_univ u₂ hu₂ (eqv v) (fun h => hv (eqv.injective h))
    have h8f : ∀ v : Fin 9, v ≠ 8 → Gf.Adj 8 v := fun v hv => by
      change B.Adj (eqv 8) (eqv v); exact hadj_univ u₃ hu₃ (eqv v) (fun h => hv (eqv.injective h))
    let emb6 : G6 →g Gf :=
      { toFun := fun x => eqv.symm x.1
        map_rel' := fun {a b} hab => by
          change B.Adj (eqv (eqv.symm a.1)) (eqv (eqv.symm b.1))
          rw [eqv.apply_symm_apply, eqv.apply_symm_apply]; exact hab }
    have hemb6_inj : Function.Injective emb6 := fun a b h => Subtype.ext (eqv.symm.injective h)
    let R1 : PathPiece Gf := A1.map emb6 hemb6_inj
    let R2 : PathPiece Gf := A2.map emb6 hemb6_inj
    let R3 : PathPiece Gf := A3.map emb6 hemb6_inj
    have hR1 : R1.fst = 0 ∧ R1.snd = 1 :=
      ⟨eqv.injective (by change eqv (eqv.symm A1.fst.1) = eqv 0; rw [eqv.apply_symm_apply]; rfl),
       eqv.injective (by change eqv (eqv.symm A1.snd.1) = eqv 1; rw [eqv.apply_symm_apply]; rfl)⟩
    have hR2 : R2.fst = 2 ∧ R2.snd = 3 :=
      ⟨eqv.injective (by change eqv (eqv.symm A2.fst.1) = eqv 2; rw [eqv.apply_symm_apply]; rfl),
       eqv.injective (by change eqv (eqv.symm A2.snd.1) = eqv 3; rw [eqv.apply_symm_apply]; rfl)⟩
    have hR3 : R3.fst = 4 ∧ R3.snd = 5 :=
      ⟨eqv.injective (by change eqv (eqv.symm A3.fst.1) = eqv 4; rw [eqv.apply_symm_apply]; rfl),
       eqv.injective (by change eqv (eqv.symm A3.snd.1) = eqv 5; rw [eqv.apply_symm_apply]; rfl)⟩
    have hpdR : PairwiseEdgeDisj [R1, R2, R3] := hpdA.map emb6 hemb6_inj
    simp only [PairwiseEdgeDisj, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false] at hpdR
    have hav_any : ∀ (A : PathPiece G6) (x : Fin 9), x ∈ ([6, 7, 8] : List (Fin 9)) →
        x ∉ (A.map emb6 hemb6_inj).walk.support := by
      intro A x hx hmem
      have h1 : x ∈ A.walk.support.map emb6 := by simpa [PathPiece.map] using hmem
      rcases List.mem_map.mp h1 with ⟨z, _, hzx⟩
      have hze : z.1 = eqv x := by rw [← hzx]; exact (eqv.apply_symm_apply z.1).symm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact z.2.1 hze
      · exact z.2.2.1 hze
      · exact z.2.2.2 hze
    have heqv6 : eqv 6 = u₁ := rfl
    have heqv7 : eqv 7 = u₂ := rfl
    have heqv8 : eqv 8 = u₃ := rfl
    have hcovR : ∀ e ∈ Gf.edgeSet, (6 : Fin 9) ∉ e → (7 : Fin 9) ∉ e → (8 : Fin 9) ∉ e →
        e ∈ R1.walk.toSubgraph.edgeSet ∨ e ∈ R2.walk.toSubgraph.edgeSet ∨ e ∈ R3.walk.toSubgraph.edgeSet := by
      intro e he h6n h7n h8n
      induction e using Sym2.ind with | _ a b =>
      have haS : eqv a ∈ S6 := ⟨fun h => h6n (by simp [eqv.injective (h.trans heqv6.symm)]),
        fun h => h7n (by simp [eqv.injective (h.trans heqv7.symm)]),
        fun h => h8n (by simp [eqv.injective (h.trans heqv8.symm)])⟩
      have hbS : eqv b ∈ S6 := ⟨fun h => h6n (by simp [eqv.injective (h.trans heqv6.symm)]),
        fun h => h7n (by simp [eqv.injective (h.trans heqv7.symm)]),
        fun h => h8n (by simp [eqv.injective (h.trans heqv8.symm)])⟩
      have he6 : s(⟨eqv a, haS⟩, ⟨eqv b, hbS⟩) ∈ G6.edgeSet := he
      rw [← huA] at he6
      have hmap_u : edgeUnion [R1, R2, R3] = (Sym2.map emb6) '' edgeUnion [A1, A2, A3] :=
        edgeUnion_map emb6 hemb6_inj [A1, A2, A3]
      have hmem_u : s(a, b) ∈ edgeUnion [R1, R2, R3] := by
        rw [hmap_u]; exact ⟨s(⟨eqv a, haS⟩, ⟨eqv b, hbS⟩), he6, by simp [emb6]⟩
      rcases Set.mem_iUnion₂.mp hmem_u with ⟨Q, hQ, heQ⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hQ
      rcases hQ with rfl | rfl | rfl
      · exact Or.inl heQ
      · exact Or.inr (Or.inl heQ)
      · exact Or.inr (Or.inr heQ)
    refine ⟨?_, ?_, ?_⟩
    · obtain ⟨Lf, hclf, hecf⟩ := template_3univ_allEven_fin9 hall_ev_f h6f h7f h8f R1 R2 R3
        hR1 hR2 hR3 (hpdR.1 R2 (Or.inl rfl)) (hpdR.1 R3 (Or.inr rfl)) (hpdR.2.1 R3 rfl)
        (hav_any A1) (hav_any A2) (hav_any A3) hcovR
      obtain ⟨L, hcl, hec⟩ := lift_clean_comap eqv Lf hclf
      refine ⟨L, hcl, fun w hw => ?_⟩
      have h2f : endCount Lf (eqv.symm w) = 2 := by rw [← hec (eqv.symm w), eqv.apply_symm_apply]; exact (mem_evenSupport.mp hw).2
      rw [hecf] at h2f
      have hc : eqv.symm w = 0 ∨ eqv.symm w = 2 ∨ eqv.symm w = 6 ∨ eqv.symm w = 7 ∨ eqv.symm w = 8 := by
        by_contra h; simp [h] at h2f
      rcases hc with h | h | h | h | h <;>
        [have := congrArg eqv h; have := congrArg eqv h; have := congrArg eqv h; have := congrArg eqv h; have := congrArg eqv h] <;>
        rw [eqv.apply_symm_apply] at this <;> simp [this, eqv, fin9EquivOfList]
    · obtain ⟨Lf, hclf, hecf⟩ := template_3univ_01678_fin9 hall_ev_f h6f h7f h8f R1 R2 R3
        hR1 hR2 hR3 (hpdR.1 R2 (Or.inl rfl)) (hpdR.1 R3 (Or.inr rfl)) (hpdR.2.1 R3 rfl)
        (hav_any A1) (hav_any A2) (hav_any A3) hcovR
      obtain ⟨L, hcl, hec⟩ := lift_clean_comap eqv Lf hclf
      refine ⟨L, hcl, fun w hw => ?_⟩
      have h2f : endCount Lf (eqv.symm w) = 2 := by rw [← hec (eqv.symm w), eqv.apply_symm_apply]; exact (mem_evenSupport.mp hw).2
      rw [hecf] at h2f
      have hc : eqv.symm w = 0 ∨ eqv.symm w = 1 ∨ eqv.symm w = 6 ∨ eqv.symm w = 7 ∨ eqv.symm w = 8 := by
        by_contra h; simp [h] at h2f
      rcases hc with h | h | h | h | h <;>
        [have := congrArg eqv h; have := congrArg eqv h; have := congrArg eqv h; have := congrArg eqv h; have := congrArg eqv h] <;>
        rw [eqv.apply_symm_apply] at this <;> simp [this, eqv, fin9EquivOfList]
    · obtain ⟨Lf, hclf, hecf⟩ := template_3univ_avoid578_fin9 hall_ev_f h6f h7f h8f R1 R2 R3
        hR1 hR2 hR3 (hpdR.1 R2 (Or.inl rfl)) (hpdR.1 R3 (Or.inr rfl)) (hpdR.2.1 R3 rfl)
        (hav_any A1) (hav_any A2) (hav_any A3) hcovR
      obtain ⟨L, hcl, hec⟩ := lift_clean_comap eqv Lf hclf
      refine ⟨L, hcl, fun w hw => ?_⟩
      have h2f : endCount Lf (eqv.symm w) = 2 := by rw [← hec (eqv.symm w), eqv.apply_symm_apply]; exact (mem_evenSupport.mp hw).2
      rw [hecf] at h2f
      have hne578 : ¬ (eqv.symm w = 5 ∨ eqv.symm w = 7 ∨ eqv.symm w = 8) := by intro h; simp [h] at h2f
      refine ⟨fun h => hne578 (Or.inl (eqv.injective (by rw [eqv.apply_symm_apply, h]; rfl))),
        fun h => hne578 (Or.inr (Or.inl (eqv.injective (by rw [eqv.apply_symm_apply, h]; rfl)))),
        fun h => hne578 (Or.inr (Or.inr (eqv.injective (by rw [eqv.apply_symm_apply, h]; rfl))))⟩
  -- 6 endpoints of `[P1, P2, P3]` are pairwise distinct!
  have hnd6_P : [P1.fst.1, P1.snd.1, P2.fst.1, P2.snd.1, P3.fst.1, P3.snd.1].Nodup := by
    have hdisj2 : ∀ (x : S6),
        ((x = P1.fst ∨ x = P1.snd) → ¬ (x = P2.fst ∨ x = P2.snd) ∧ ¬ (x = P3.fst ∨ x = P3.snd)) ∧
        ((x = P2.fst ∨ x = P2.snd) → ¬ (x = P3.fst ∨ x = P3.snd)) := by
      intro x
      have h1 := hL6_ec x
      simp only [endCount, List.countP_cons, List.countP_nil, decide_eq_true_eq] at h1
      split_ifs at h1 with c3 c2 c1 <;> (try omega) <;>
        exact ⟨fun h1' => ⟨fun h2' => by tauto, fun h3' => by tauto⟩, fun h2' h3' => by tauto⟩
    have hval : ∀ {a b : S6}, a ≠ b → a.1 ≠ b.1 := fun h heq => h (Subtype.ext heq)
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true]
    exact ⟨⟨hval P1.ne_ends, hval (fun e => ((hdisj2 P1.fst).1 (Or.inl rfl)).1 (Or.inl e)),
        hval (fun e => ((hdisj2 P1.fst).1 (Or.inl rfl)).1 (Or.inr e)),
        hval (fun e => ((hdisj2 P1.fst).1 (Or.inl rfl)).2 (Or.inl e)),
        hval (fun e => ((hdisj2 P1.fst).1 (Or.inl rfl)).2 (Or.inr e))⟩,
      ⟨hval (fun e => ((hdisj2 P1.snd).1 (Or.inr rfl)).1 (Or.inl e)),
        hval (fun e => ((hdisj2 P1.snd).1 (Or.inr rfl)).1 (Or.inr e)),
        hval (fun e => ((hdisj2 P1.snd).1 (Or.inr rfl)).2 (Or.inl e)),
        hval (fun e => ((hdisj2 P1.snd).1 (Or.inr rfl)).2 (Or.inr e))⟩,
      ⟨hval P2.ne_ends, hval (fun e => (hdisj2 P2.fst).2 (Or.inl rfl) (Or.inl e)),
        hval (fun e => (hdisj2 P2.fst).2 (Or.inl rfl) (Or.inr e))⟩,
      ⟨hval (fun e => (hdisj2 P2.snd).2 (Or.inr rfl) (Or.inl e)),
        hval (fun e => (hdisj2 P2.snd).2 (Or.inr rfl) (Or.inr e))⟩,
      ⟨hval P3.ne_ends, not_false⟩⟩
  -- Orient each `Pᵢ` so `Qᵢ.fst.1 ∈ B₀ → Qᵢ.snd.1 ∈ B₀`!
  let orient := fun (P : PathPiece G6) => if P.fst.1 ∈ B₀ ∧ P.snd.1 ∉ B₀ then reversePiece P else P
  have hor_edge : ∀ P : PathPiece G6, (orient P).walk.toSubgraph.edgeSet = P.walk.toSubgraph.edgeSet := fun P => by
    by_cases hm : P.fst.1 ∈ B₀ ∧ P.snd.1 ∉ B₀
    · have hq : orient P = reversePiece P := if_pos hm
      rw [hq]; exact reversePiece_edgeSet P
    · have hq : orient P = P := if_neg hm
      rw [hq]
  have hor_ends : ∀ P : PathPiece G6,
      ((orient P).fst.1 = P.fst.1 ∧ (orient P).snd.1 = P.snd.1) ∨
      ((orient P).fst.1 = P.snd.1 ∧ (orient P).snd.1 = P.fst.1) := fun P => by
    by_cases hm : P.fst.1 ∈ B₀ ∧ P.snd.1 ∉ B₀
    · have hq : orient P = reversePiece P := if_pos hm
      rw [hq]; exact Or.inr ⟨rfl, rfl⟩
    · have hq : orient P = P := if_neg hm
      rw [hq]; exact Or.inl ⟨rfl, rfl⟩
  have hor_imp : ∀ P : PathPiece G6, (orient P).fst.1 ∈ B₀ → (orient P).snd.1 ∈ B₀ := fun P h => by
    by_cases hm : P.fst.1 ∈ B₀ ∧ P.snd.1 ∉ B₀
    · have hq : orient P = reversePiece P := if_pos hm
      rw [hq]; exact hm.1
    · have hq : orient P = P := if_neg hm
      rw [hq] at h ⊢; by_contra h2; exact hm ⟨h, h2⟩
  let Q1 := orient P1; let Q2 := orient P2; let Q3 := orient P3
  have hpdQ : PairwiseEdgeDisj [Q1, Q2, Q3] := by
    simp only [PairwiseEdgeDisj, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false] at hL6_pd ⊢
    refine ⟨?_, ?_, ?_, List.Pairwise.nil⟩
    · rintro Q (h | h)
      · rw [h, hor_edge P1, hor_edge P2]; exact hL6_pd.1 P2 (Or.inl rfl)
      · rw [h, hor_edge P1, hor_edge P3]; exact hL6_pd.1 P3 (Or.inr rfl)
    · rintro Q h; rw [h, hor_edge P2, hor_edge P3]; exact hL6_pd.2.1 P3 rfl
    · intro _ h; exact h.elim
  have huQ : edgeUnion [Q1, Q2, Q3] = G6.edgeSet := by
    rw [← hL6_u]; ext e
    simp only [edgeUnion, Set.mem_iUnion, List.mem_cons, List.not_mem_nil, or_false, exists_prop]
    constructor
    · rintro ⟨Q, (h | h | h), hQ⟩
      · exact ⟨P1, Or.inl rfl, by rw [h, hor_edge P1] at hQ; exact hQ⟩
      · exact ⟨P2, Or.inr (Or.inl rfl), by rw [h, hor_edge P2] at hQ; exact hQ⟩
      · exact ⟨P3, Or.inr (Or.inr rfl), by rw [h, hor_edge P3] at hQ; exact hQ⟩
    · rintro ⟨P, (h | h | h), hP⟩
      · exact ⟨Q1, Or.inl rfl, by rw [hor_edge P1, ← h]; exact hP⟩
      · exact ⟨Q2, Or.inr (Or.inl rfl), by rw [hor_edge P2, ← h]; exact hP⟩
      · exact ⟨Q3, Or.inr (Or.inr rfl), by rw [hor_edge P3, ← h]; exact hP⟩
  have hnd6_Q : [Q1.fst.1, Q1.snd.1, Q2.fst.1, Q2.snd.1, Q3.fst.1, Q3.snd.1].Nodup := by
    have hp1 : [Q1.fst.1, Q1.snd.1].Perm [P1.fst.1, P1.snd.1] := by
      rcases hor_ends P1 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2]; exact List.Perm.swap _ _ []
    have hp2 : [Q2.fst.1, Q2.snd.1].Perm [P2.fst.1, P2.snd.1] := by
      rcases hor_ends P2 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2]; exact List.Perm.swap _ _ []
    have hp3 : [Q3.fst.1, Q3.snd.1].Perm [P3.fst.1, P3.snd.1] := by
      rcases hor_ends P3 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2]; exact List.Perm.swap _ _ []
    exact (by simpa using hp1.append (hp2.append hp3) : [Q1.fst.1, Q1.snd.1, Q2.fst.1, Q2.snd.1, Q3.fst.1, Q3.snd.1].Perm _).nodup_iff.mpr hnd6_P
  have hperm_run : ∀ (A1 A2 A3 : PathPiece G6), [A1, A2, A3].Perm [Q1, Q2, Q3] →
      PairwiseEdgeDisj [A1, A2, A3] ∧ edgeUnion [A1, A2, A3] = G6.edgeSet ∧
        [A1.fst.1, A1.snd.1, A2.fst.1, A2.snd.1, A3.fst.1, A3.snd.1].Nodup := by
    intro A1 A2 A3 hp
    refine ⟨hp.pairwise_iff (fun {_ _} h => h.symm) |>.mpr hpdQ, ?_, ?_⟩
    · rw [← huQ]; ext e; simp only [edgeUnion, Set.mem_iUnion, exists_prop]
      exact ⟨fun ⟨P, hP, he⟩ => ⟨P, hp.subset hP, he⟩, fun ⟨P, hP, he⟩ => ⟨P, hp.symm.subset hP, he⟩⟩
    · exact (by simpa using hp.flatMap (fun P _ => List.Perm.refl [P.fst.1, P.snd.1]) :
        [A1.fst.1, A1.snd.1, A2.fst.1, A2.snd.1, A3.fst.1, A3.snd.1].Perm _).nodup_iff.mpr hnd6_Q
  have hall6 : ∀ w : W, w ≠ u₁ → w ≠ u₂ → w ≠ u₃ →
      w ∈ [Q1.fst.1, Q1.snd.1, Q2.fst.1, Q2.snd.1, Q3.fst.1, Q3.snd.1] := by
    intro w h1 h2 h3
    have hfin : ({Q1.fst.1, Q1.snd.1, Q2.fst.1, Q2.snd.1, Q3.fst.1, Q3.snd.1} : Finset W) =
        ((Finset.univ.erase u₁).erase u₂).erase u₃ := by
      refine Finset.eq_of_subset_of_card_le (fun x hx => ?_) ?_
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        have hxS : x ∈ S6 := by
          rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
          · exact Q1.fst.2
          · exact Q1.snd.2
          · exact Q2.fst.2
          · exact Q2.snd.2
          · exact Q3.fst.2
          · exact Q3.snd.2
        exact Finset.mem_erase.mpr ⟨hxS.2.2, Finset.mem_erase.mpr ⟨hxS.2.1, Finset.mem_erase.mpr ⟨hxS.1, Finset.mem_univ _⟩⟩⟩
      · have hc6 : ({Q1.fst.1, Q1.snd.1, Q2.fst.1, Q2.snd.1, Q3.fst.1, Q3.snd.1} : Finset W).card = 6 := by
          have := List.toFinset_card_of_nodup hnd6_Q; simpa using this
        rw [hc6, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨h23.symm, Finset.mem_erase.mpr ⟨h13.symm, Finset.mem_univ _⟩⟩),
          Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨h12.symm, Finset.mem_univ _⟩),
          Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hcard]
    have hw : w ∈ ({Q1.fst.1, Q1.snd.1, Q2.fst.1, Q2.snd.1, Q3.fst.1, Q3.snd.1} : Finset W) := by
      rw [hfin]; exact Finset.mem_erase.mpr ⟨h3, Finset.mem_erase.mpr ⟨h2, Finset.mem_erase.mpr ⟨h1, Finset.mem_univ _⟩⟩⟩
    simpa using hw
  have hB0_ge3 : 3 ≤ B₀.card := by
    have hsub : ({u₁, u₂, u₃} : Finset W) ⊆ B₀ := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
    have hc3 : ({u₁, u₂, u₃} : Finset W).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [h12, h13]), Finset.card_insert_of_notMem (by simp [h23]), Finset.card_singleton]
    exact hc3 ▸ Finset.card_le_card hsub
  have hB0_le8 : B₀.card ≤ 8 := by
    have hsub : B₀ ⊆ Finset.univ.erase y := fun w hw => Finset.mem_erase.mpr ⟨fun h => hy_notB0 (h ▸ hw), Finset.mem_univ _⟩
    have := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem (Finset.mem_univ y), Finset.card_univ, hcard] at this; exact this
  -- Case split on `B₀.card ≤ 6` vs `B₀.card = 7` vs `B₀.card = 8`!
  by_cases hle6 : B₀.card ≤ 6
  · -- `3 ≤ |B₀| ≤ 6`: use `template_3univ_avoid578_fin9` (avoids `{A3.snd, u₂, u₃}`)!
    -- If `|B₀| = 3`, `B₀ = {u₁, u₂, u₃}` → `B₀ ∩ S ⊆ {u₁}` (size `1 ≤ 3/2`)!
    -- If `4 ≤ |B₀| ≤ 6`, pick `z ∈ B₀ \ {u₁, u₂, u₃}`; since `Qᵢ.fst ∈ B₀ → Qᵢ.snd ∈ B₀`, `z` lies in some pair whose `snd ∈ B₀`; put that pair at `A3` → `{A3.snd, u₂, u₃} ⊆ B₀ \ S` (size 3!) → `|B₀ ∩ S| ≤ |B₀| - 3 ≤ |B₀| / 2`!
    by_cases h3 : B₀.card = 3
    · obtain ⟨L, hcl, hav⟩ := (hbuild3 Q1 Q2 Q3 hpdQ huQ hnd6_Q).2.2
      refine ⟨L, hcl, ?_⟩
      have hsub : ({u₂, u₃} : Finset W) ⊆ B₀ \ evenSupport B L := by
        intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl
        · exact Finset.mem_sdiff.mpr ⟨hu2_B0, fun hs => (hav w hs).2.1 rfl⟩
        · exact Finset.mem_sdiff.mpr ⟨hu3_B0, fun hs => (hav w hs).2.2 rfl⟩
      have h2 := (Finset.card_pair h23) ▸ Finset.card_le_card hsub
      have hpart := Finset.card_sdiff_add_card_inter B₀ (evenSupport B L); omega
    · have hR_ne : (B₀ \ ({u₁, u₂, u₃} : Finset W)).Nonempty := by
        have hsub : ({u₁, u₂, u₃} : Finset W) ⊆ B₀ := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx; rcases hx with rfl | rfl | rfl <;> assumption
        have hc3 : ({u₁, u₂, u₃} : Finset W).card = 3 := by
          rw [Finset.card_insert_of_notMem (by simp [h12, h13]), Finset.card_insert_of_notMem (by simp [h23]), Finset.card_singleton]
        rw [Finset.nonempty_iff_ne_empty]; intro hemp
        have := Finset.card_sdiff_of_subset hsub; rw [hemp, Finset.card_empty, hc3] at this; omega
      obtain ⟨z, hz⟩ := hR_ne
      rcases Finset.mem_sdiff.mp hz with ⟨hzB0, hzn⟩
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hzn
      have hz6 := hall6 z hzn.1 hzn.2.1 hzn.2.2
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz6
      have hpick : ∃ A1 A2 A3 : PathPiece G6, [A1, A2, A3].Perm [Q1, Q2, Q3] ∧ A3.snd.1 ∈ B₀ := by
        rcases hz6 with h | h | h | h | h | h
        · exact ⟨Q3, Q2, Q1, (List.Perm.swap Q2 Q3 [Q1]).trans ((List.Perm.cons Q2 (List.Perm.swap Q1 Q3 [])).trans (List.Perm.swap Q1 Q2 [Q3])), hor_imp P1 (h ▸ hzB0)⟩
        · exact ⟨Q3, Q2, Q1, (List.Perm.swap Q2 Q3 [Q1]).trans ((List.Perm.cons Q2 (List.Perm.swap Q1 Q3 [])).trans (List.Perm.swap Q1 Q2 [Q3])), h ▸ hzB0⟩
        · exact ⟨Q1, Q3, Q2, List.Perm.cons Q1 (List.Perm.swap Q2 Q3 []), hor_imp P2 (h ▸ hzB0)⟩
        · exact ⟨Q1, Q3, Q2, List.Perm.cons Q1 (List.Perm.swap Q2 Q3 []), h ▸ hzB0⟩
        · exact ⟨Q1, Q2, Q3, List.Perm.refl _, hor_imp P3 (h ▸ hzB0)⟩
        · exact ⟨Q1, Q2, Q3, List.Perm.refl _, h ▸ hzB0⟩
      obtain ⟨A1, A2, A3, hp, hA3s⟩ := hpick
      obtain ⟨hpdA, huA, hndA⟩ := hperm_run A1 A2 A3 hp
      obtain ⟨L, hcl, hav⟩ := (hbuild3 A1 A2 A3 hpdA huA hndA).2.2
      refine ⟨L, hcl, ?_⟩
      have hsub : ({A3.snd.1, u₂, u₃} : Finset W) ⊆ B₀ \ evenSupport B L := by
        intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl | rfl
        · exact Finset.mem_sdiff.mpr ⟨hA3s, fun hs => (hav A3.snd.1 hs).1 rfl⟩
        · exact Finset.mem_sdiff.mpr ⟨hu2_B0, fun hs => (hav w hs).2.1 rfl⟩
        · exact Finset.mem_sdiff.mpr ⟨hu3_B0, fun hs => (hav w hs).2.2 rfl⟩
      have hc3 : ({A3.snd.1, u₂, u₃} : Finset W).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [A3.snd.2.2.1, A3.snd.2.2.2]), Finset.card_insert_of_notMem (by simp [h23]), Finset.card_singleton]
      have h3le := hc3 ▸ Finset.card_le_card hsub
      have hpart := Finset.card_sdiff_add_card_inter B₀ (evenSupport B L); omega
  · -- `B₀.card ∈ {7, 8}`! Put `y ∉ B₀` (or BOTH `∉ B₀` vertices when `|B₀| = 7`) at `A1.fst` (+ `A2.fst` or `A1.snd`)!
    push Not at hle6
    have hy_ne123 : y ≠ u₁ ∧ y ≠ u₂ ∧ y ≠ u₃ :=
      ⟨fun h => hy_notB0 (h ▸ hu1_B0), fun h => hy_notB0 (h ▸ hu2_B0), fun h => hy_notB0 (h ▸ hu3_B0)⟩
    have hy6 := hall6 y hy_ne123.1 hy_ne123.2.1 hy_ne123.2.2
    -- Since `Qᵢ.fst ∈ B₀ → Qᵢ.snd ∈ B₀`, ANY vertex `w ∉ B₀` in `S6` implies its pair has `Qᵢ.fst ∉ B₀`!
    by_cases h8 : B₀.card = 8
    · -- `|B₀| = 8`: put the pair containing `y` at `A1` → `A1.fst ∉ B₀` → `B₀ ∩ {A1.fst, A2.fst, u₁, u₂, u₃} ⊆ {A2.fst, u₁, u₂, u₃}` (size `≤ 4 = 8/2`)!
      have hpick : ∃ A1 A2 A3 : PathPiece G6, [A1, A2, A3].Perm [Q1, Q2, Q3] ∧ A1.fst.1 ∉ B₀ := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hy6
        rcases hy6 with h | h | h | h | h | h
        · exact ⟨Q1, Q2, Q3, List.Perm.refl _, h ▸ hy_notB0⟩
        · exact ⟨Q1, Q2, Q3, List.Perm.refl _, fun h1 => hy_notB0 (h ▸ hor_imp P1 h1)⟩
        · exact ⟨Q2, Q1, Q3, List.Perm.swap _ _ _, h ▸ hy_notB0⟩
        · exact ⟨Q2, Q1, Q3, List.Perm.swap _ _ _, fun h1 => hy_notB0 (h ▸ hor_imp P2 h1)⟩
        · exact ⟨Q3, Q2, Q1, (List.Perm.swap Q2 Q3 [Q1]).trans ((List.Perm.cons Q2 (List.Perm.swap Q1 Q3 [])).trans (List.Perm.swap Q1 Q2 [Q3])), h ▸ hy_notB0⟩
        · exact ⟨Q3, Q2, Q1, (List.Perm.swap Q2 Q3 [Q1]).trans ((List.Perm.cons Q2 (List.Perm.swap Q1 Q3 [])).trans (List.Perm.swap Q1 Q2 [Q3])), fun h1 => hy_notB0 (h ▸ hor_imp P3 h1)⟩
      obtain ⟨A1, A2, A3, hp, hA1n⟩ := hpick
      obtain ⟨hpdA, huA, hndA⟩ := hperm_run A1 A2 A3 hp
      obtain ⟨L, hcl, hS⟩ := (hbuild3 A1 A2 A3 hpdA huA hndA).1
      refine ⟨L, hcl, ?_⟩
      have hsub : B₀ ∩ evenSupport B L ⊆ {A2.fst.1, u₁, u₂, u₃} := fun w hw => by
        rcases Finset.mem_inter.mp hw with ⟨hwB, hwS⟩
        have h1 := hS hwS; simp only [Finset.mem_insert, Finset.mem_singleton] at h1 ⊢
        rcases h1 with rfl | hrest; exact absurd hwB hA1n; exact hrest
      have hle4 : ({A2.fst.1, u₁, u₂, u₃} : Finset W).card ≤ 4 :=
        Finset.card_insert_le _ _ |>.trans (Nat.add_le_add_right (Finset.card_insert_le _ _ |>.trans (Nat.add_le_add_right Finset.card_le_two _)) _)
      have := (Finset.card_le_card hsub).trans hle4; omega
    · -- `|B₀| = 7`: there is a SECOND vertex `z ≠ y` with `z ∉ B₀`!
      have h7 : B₀.card = 7 := by omega
      have hne_rem : ((Finset.univ.erase y) \ B₀).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]; intro hemp
        have hsub : Finset.univ.erase y ⊆ B₀ := Finset.sdiff_eq_empty_iff_subset.mp hemp
        have hle := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem (Finset.mem_univ y), Finset.card_univ, hcard] at hle; omega
      obtain ⟨z, hz⟩ := hne_rem
      rcases Finset.mem_sdiff.mp hz with ⟨hzy_mem, hz_notB0⟩
      have hzy : z ≠ y := (Finset.mem_erase.mp hzy_mem).1
      have hz_ne123 : z ≠ u₁ ∧ z ≠ u₂ ∧ z ≠ u₃ :=
        ⟨fun h => hz_notB0 (h ▸ hu1_B0), fun h => hz_notB0 (h ▸ hu2_B0), fun h => hz_notB0 (h ▸ hu3_B0)⟩
      -- Check if AT LEAST TWO of `{Q1.fst, Q2.fst, Q3.fst}` are `∉ B₀` (different pairs!) OR one pair has BOTH `fst, snd ∉ B₀`!
      by_cases h1f : Q1.fst.1 ∉ B₀
      · by_cases h2f : Q2.fst.1 ∉ B₀
        · -- `Q1.fst, Q2.fst ∉ B₀` → `template_3univ_allEven_fin9` (`B₀ ∩ S ⊆ {u₁, u₂, u₃}`, size `≤ 3`)!
          obtain ⟨L, hcl, hS⟩ := (hbuild3 Q1 Q2 Q3 hpdQ huQ hnd6_Q).1
          refine ⟨L, hcl, ?_⟩
          have hsub : B₀ ∩ evenSupport B L ⊆ {u₁, u₂, u₃} := fun w hw => by
            rcases Finset.mem_inter.mp hw with ⟨hwB, hwS⟩
            have h1 := hS hwS; simp only [Finset.mem_insert, Finset.mem_singleton] at h1 ⊢
            rcases h1 with rfl | rfl | hrest
            · exact absurd hwB h1f
            · exact absurd hwB h2f
            · exact hrest
          have hle3 : ({u₁, u₂, u₃} : Finset W).card ≤ 3 :=
            Finset.card_insert_le _ _ |>.trans (Nat.add_le_add_right Finset.card_le_two _)
          have := (Finset.card_le_card hsub).trans hle3; omega
        · by_cases h3f : Q3.fst.1 ∉ B₀
          · obtain ⟨hpdA, huA, hndA⟩ := hperm_run Q1 Q3 Q2 (List.Perm.cons Q1 (List.Perm.swap Q2 Q3 []))
            obtain ⟨L, hcl, hS⟩ := (hbuild3 Q1 Q3 Q2 hpdA huA hndA).1
            refine ⟨L, hcl, ?_⟩
            have hsub : B₀ ∩ evenSupport B L ⊆ {u₁, u₂, u₃} := fun w hw => by
              rcases Finset.mem_inter.mp hw with ⟨hwB, hwS⟩
              have h1 := hS hwS; simp only [Finset.mem_insert, Finset.mem_singleton] at h1 ⊢
              rcases h1 with rfl | rfl | hrest
              · exact absurd hwB h1f
              · exact absurd hwB h3f
              · exact hrest
            have hle3 : ({u₁, u₂, u₃} : Finset W).card ≤ 3 :=
              Finset.card_insert_le _ _ |>.trans (Nat.add_le_add_right Finset.card_le_two _)
            have := (Finset.card_le_card hsub).trans hle3; omega
          · -- `Q2.fst, Q2.snd, Q3.fst, Q3.snd ∈ B₀`, so BOTH `y, z` are `{Q1.fst, Q1.snd}` → `Q1.fst, Q1.snd ∉ B₀` → `template_3univ_01678_fin9`!
            push Not at h2f h3f
            have h1s : Q1.snd.1 ∉ B₀ := by
              have hz6 := hall6 z hz_ne123.1 hz_ne123.2.1 hz_ne123.2.2
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hy6 hz6
              rcases hy6 with hy1 | hy2 | h | h | h | h
              · rcases hz6 with hz1 | hz2 | h' | h' | h' | h'
                · exact absurd (hz1.trans hy1.symm) hzy
                · exact hz2 ▸ hz_notB0
                · exact absurd (h' ▸ h2f) hz_notB0
                · exact absurd (h' ▸ hor_imp P2 h2f) hz_notB0
                · exact absurd (h' ▸ h3f) hz_notB0
                · exact absurd (h' ▸ hor_imp P3 h3f) hz_notB0
              · exact hy2 ▸ hy_notB0
              · exact absurd (h ▸ h2f) hy_notB0
              · exact absurd (h ▸ hor_imp P2 h2f) hy_notB0
              · exact absurd (h ▸ h3f) hy_notB0
              · exact absurd (h ▸ hor_imp P3 h3f) hy_notB0
            obtain ⟨L, hcl, hS⟩ := (hbuild3 Q1 Q2 Q3 hpdQ huQ hnd6_Q).2.1
            refine ⟨L, hcl, ?_⟩
            have hsub : B₀ ∩ evenSupport B L ⊆ {u₁, u₂, u₃} := fun w hw => by
              rcases Finset.mem_inter.mp hw with ⟨hwB, hwS⟩
              have h1 := hS hwS; simp only [Finset.mem_insert, Finset.mem_singleton] at h1 ⊢
              rcases h1 with rfl | rfl | hrest
              · exact absurd hwB h1f
              · exact absurd hwB h1s
              · exact hrest
            have hle3 : ({u₁, u₂, u₃} : Finset W).card ≤ 3 :=
              Finset.card_insert_le _ _ |>.trans (Nat.add_le_add_right Finset.card_le_two _)
            have := (Finset.card_le_card hsub).trans hle3; omega
      · push Not at h1f
        by_cases h2f : Q2.fst.1 ∉ B₀
        · by_cases h3f : Q3.fst.1 ∉ B₀
          · obtain ⟨hpdA, huA, hndA⟩ := hperm_run Q2 Q3 Q1 (by simpa using (List.perm_append_comm (l₁ := [Q2, Q3]) (l₂ := [Q1])))
            obtain ⟨L, hcl, hS⟩ := (hbuild3 Q2 Q3 Q1 hpdA huA hndA).1
            refine ⟨L, hcl, ?_⟩
            have hsub : B₀ ∩ evenSupport B L ⊆ {u₁, u₂, u₃} := fun w hw => by
              rcases Finset.mem_inter.mp hw with ⟨hwB, hwS⟩
              have h1 := hS hwS; simp only [Finset.mem_insert, Finset.mem_singleton] at h1 ⊢
              rcases h1 with rfl | rfl | hrest
              · exact absurd hwB h2f
              · exact absurd hwB h3f
              · exact hrest
            have hle3 : ({u₁, u₂, u₃} : Finset W).card ≤ 3 :=
              Finset.card_insert_le _ _ |>.trans (Nat.add_le_add_right Finset.card_le_two _)
            have := (Finset.card_le_card hsub).trans hle3; omega
          · push Not at h3f
            have h2s : Q2.snd.1 ∉ B₀ := by
              have hz6 := hall6 z hz_ne123.1 hz_ne123.2.1 hz_ne123.2.2
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hy6 hz6
              rcases hy6 with h | h | hy1 | hy2 | h | h
              · exact absurd (h ▸ h1f) hy_notB0
              · exact absurd (h ▸ hor_imp P1 h1f) hy_notB0
              · rcases hz6 with h' | h' | hz1 | hz2 | h' | h'
                · exact absurd (h' ▸ h1f) hz_notB0
                · exact absurd (h' ▸ hor_imp P1 h1f) hz_notB0
                · exact absurd (hz1.trans hy1.symm) hzy
                · exact hz2 ▸ hz_notB0
                · exact absurd (h' ▸ h3f) hz_notB0
                · exact absurd (h' ▸ hor_imp P3 h3f) hz_notB0
              · exact hy2 ▸ hy_notB0
              · exact absurd (h ▸ h3f) hy_notB0
              · exact absurd (h ▸ hor_imp P3 h3f) hy_notB0
            obtain ⟨hpdA, huA, hndA⟩ := hperm_run Q2 Q1 Q3 (List.Perm.swap _ _ _)
            obtain ⟨L, hcl, hS⟩ := (hbuild3 Q2 Q1 Q3 hpdA huA hndA).2.1
            refine ⟨L, hcl, ?_⟩
            have hsub : B₀ ∩ evenSupport B L ⊆ {u₁, u₂, u₃} := fun w hw => by
              rcases Finset.mem_inter.mp hw with ⟨hwB, hwS⟩
              have h1 := hS hwS; simp only [Finset.mem_insert, Finset.mem_singleton] at h1 ⊢
              rcases h1 with rfl | rfl | hrest
              · exact absurd hwB h2f
              · exact absurd hwB h2s
              · exact hrest
            have hle3 : ({u₁, u₂, u₃} : Finset W).card ≤ 3 :=
              Finset.card_insert_le _ _ |>.trans (Nat.add_le_add_right Finset.card_le_two _)
            have := (Finset.card_le_card hsub).trans hle3; omega
        · push Not at h2f
          have h3fs : Q3.fst.1 ∉ B₀ ∧ Q3.snd.1 ∉ B₀ := by
            have hz6 := hall6 z hz_ne123.1 hz_ne123.2.1 hz_ne123.2.2
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hy6 hz6
            rcases hy6 with h | h | h | h | hy1 | hy2
            · exact absurd (h ▸ h1f) hy_notB0
            · exact absurd (h ▸ hor_imp P1 h1f) hy_notB0
            · exact absurd (h ▸ h2f) hy_notB0
            · exact absurd (h ▸ hor_imp P2 h2f) hy_notB0
            · rcases hz6 with h' | h' | h' | h' | hz1 | hz2
              · exact absurd (h' ▸ h1f) hz_notB0
              · exact absurd (h' ▸ hor_imp P1 h1f) hz_notB0
              · exact absurd (h' ▸ h2f) hz_notB0
              · exact absurd (h' ▸ hor_imp P2 h2f) hz_notB0
              · exact absurd (hz1.trans hy1.symm) hzy
              · exact ⟨hy1 ▸ hy_notB0, hz2 ▸ hz_notB0⟩
            · rcases hz6 with h' | h' | h' | h' | hz1 | hz2
              · exact absurd (h' ▸ h1f) hz_notB0
              · exact absurd (h' ▸ hor_imp P1 h1f) hz_notB0
              · exact absurd (h' ▸ h2f) hz_notB0
              · exact absurd (h' ▸ hor_imp P2 h2f) hz_notB0
              · exact ⟨hz1 ▸ hz_notB0, hy2 ▸ hy_notB0⟩
              · exact absurd (hz2.trans hy2.symm) hzy
          obtain ⟨hpdA, huA, hndA⟩ := hperm_run Q3 Q1 Q2 (by simpa using (List.perm_append_comm (l₁ := [Q3]) (l₂ := [Q1, Q2])))
          obtain ⟨L, hcl, hS⟩ := (hbuild3 Q3 Q1 Q2 hpdA huA hndA).2.1
          refine ⟨L, hcl, ?_⟩
          have hsub : B₀ ∩ evenSupport B L ⊆ {u₁, u₂, u₃} := fun w hw => by
            rcases Finset.mem_inter.mp hw with ⟨hwB, hwS⟩
            have h1 := hS hwS; simp only [Finset.mem_insert, Finset.mem_singleton] at h1 ⊢
            rcases h1 with rfl | rfl | hrest
            · exact absurd hwB h3fs.1
            · exact absurd hwB h3fs.2
            · exact hrest
          have hle3 : ({u₁, u₂, u₃} : Finset W).card ≤ 3 :=
            Finset.card_insert_le _ _ |>.trans (Nat.add_le_add_right Finset.card_le_two _)
          have := (Finset.card_le_card hsub).trans hle3; omega

/-- Common clean-finish wrapper for `halfCleanAt_deg6_r5_K3_split`: combines a 4-path replacement
`[Q1, Q2, Q3, Q4]` of `[P1, P2, P3]` (plus `y`'s 6 edges) with `L_rest`! -/
private lemma halfCleanAt_deg6_r5_K3_finish {W : Type*} [Fintype W] [DecidableEq W]
    {B : SimpleGraph W} [DecidableRel B.Adj]
    (hall_ev : ∀ v : W, Even (B.degree v))
    {y : W} {B₀ : Finset W} (hy_notB0 : y ∉ B₀)
    {L_H : List (PathPiece (deleteVertexEdges B y))}
    (hclean_H : IsCleanDecomp (deleteVertexEdges B y) L_H)
    (hhc_out : 2 * ((B₀ \ B.neighborFinset y) ∩ evenSupport (deleteVertexEdges B y) L_H).card ≤
      (B₀ \ B.neighborFinset y).card)
    (P1 P2 P3 : PathPiece B) (L_rest : List (PathPiece B))
    (hpd0 : PairwiseEdgeDisj (P1 :: P2 :: P3 :: L_rest))
    (hu0 : edgeUnion (P1 :: P2 :: P3 :: L_rest) = B.edgeSet \ {e | y ∈ e})
    (hy_av : ∀ P ∈ (P1 :: P2 :: P3 :: L_rest), y ∉ P.walk.support)
    (hec0 : ∀ v : W, endCount (P1 :: P2 :: P3 :: L_rest) v = endCount L_H v)
    (hnd6 : [P1.fst, P1.snd, P2.fst, P2.snd, P3.fst, P3.snd].Nodup)
    (hN_eq : B.neighborFinset y = {P1.fst, P1.snd, P2.fst, P2.snd, P3.fst, P3.snd})
    (hR_eq : B₀ ∩ B.neighborFinset y = {P1.fst, P1.snd, P2.fst, P2.snd, P3.fst})
    (hz_notB0 : P3.snd ∉ B₀)
    (Q1 Q2 Q3 Q4 : PathPiece B) (r₁ r₂ : W)
    (hr1N : r₁ ∈ B.neighborFinset y) (hr2N : r₂ ∈ B.neighborFinset y)
    (hpdQ : PairwiseEdgeDisj [Q1, Q2, Q3, Q4])
    (hdisjQR : ∀ Q ∈ ([Q1, Q2, Q3, Q4] : List (PathPiece B)), ∀ P ∈ L_rest,
      Disjoint Q.walk.toSubgraph.edgeSet P.walk.toSubgraph.edgeSet)
    (huQ : ∀ e, e ∈ edgeUnion [Q1, Q2, Q3, Q4] ↔ e ∈ edgeUnion [P1, P2, P3] ∨ (e ∈ B.edgeSet ∧ y ∈ e))
    (hecQ : ∀ v : W, endCount [Q1, Q2, Q3, Q4] v = if v ∈ ({y, P3.snd, r₁, r₂} : Finset W) then 2 else 0) :
    ∃ L : List (PathPiece B),
      IsCleanDecomp B L ∧ 2 * (B₀ ∩ evenSupport B L).card ≤ B₀.card := by
  have hdeg_nonadj : ∀ v : W, v ≠ y → v ∉ B.neighborFinset y → (deleteVertexEdges B y).degree v = B.degree v := by
    intro v hvy hvN
    rw [← (deleteVertexEdges B y).card_neighborFinset_eq_degree, ← B.card_neighborFinset_eq_degree]
    refine congrArg Finset.card (by
      ext w; simp only [mem_neighborFinset, deleteVertexEdges_adj]
      exact ⟨fun h => h.1, fun hadj => ⟨hadj, hvy, fun hwy => hvN ((mem_neighborFinset B y v).mpr (hwy ▸ hadj.symm))⟩⟩)
  have hN_ec1 : ∀ w ∈ B.neighborFinset y, endCount (P1 :: P2 :: P3 :: L_rest) w = 1 := by
    intro w hw; rw [hec0 w]
    have hd := deleteVertexEdges_degree_adj B ((mem_neighborFinset B y w).mp hw)
    have hodd : Odd ((deleteVertexEdges B y).degree w) := by
      rcases hall_ev w with ⟨k, hk⟩; exact ⟨k - 1, by omega⟩
    exact hclean_H.2.1 w hodd
  have hrest_ec0 : ∀ w ∈ B.neighborFinset y, endCount L_rest w = 0 := by
    intro w hw
    have h1 := hN_ec1 w hw
    have hmem : w ∈ [P1.fst, P1.snd, P2.fst, P2.snd, P3.fst, P3.snd] := by rw [hN_eq] at hw; simpa using hw
    have h3 : 1 ≤ endCount [P1, P2, P3] w := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      simp only [endCount, List.countP_cons, List.countP_nil, decide_eq_true_eq]
      rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl <;> simp <;> split_ifs <;> omega
    have hsplit : endCount (P1 :: P2 :: P3 :: L_rest) w = endCount [P1, P2, P3] w + endCount L_rest w := by
      simp only [endCount, List.countP_cons, List.countP_nil]; omega
    omega
  have hrest_ecy : endCount L_rest y = 0 := by
    rw [endCount, List.countP_eq_zero]; intro P hP
    simp only [decide_eq_true_eq, not_or]
    have hyP := hy_av P (by simp [hP])
    exact ⟨fun h => hyP (h ▸ Walk.start_mem_support P.walk), fun h => hyP (h ▸ Walk.end_mem_support P.walk)⟩
  have h3_out_ec0 : ∀ w : W, w ≠ y → w ∉ B.neighborFinset y → endCount [P1, P2, P3] w = 0 := by
    intro w _ hwN
    have hnot : w ≠ P1.fst ∧ w ≠ P1.snd ∧ w ≠ P2.fst ∧ w ≠ P2.snd ∧ w ≠ P3.fst ∧ w ≠ P3.snd := by
      rw [hN_eq] at hwN; simpa only [Finset.mem_insert, Finset.mem_singleton, not_or] using hwN
    simp only [endCount, List.countP_cons, List.countP_nil, decide_eq_true_eq,
      hnot.1, hnot.2.1, hnot.2.2.1, hnot.2.2.2.1, hnot.2.2.2.2.1, hnot.2.2.2.2.2, or_self, ↓reduceIte]
  have hrest_out_ec : ∀ w : W, w ≠ y → w ∉ B.neighborFinset y → endCount L_rest w = endCount L_H w := by
    intro w hwy hwN
    have h1 := hec0 w
    have hsplit : endCount (P1 :: P2 :: P3 :: L_rest) w = endCount [P1, P2, P3] w + endCount L_rest w := by
      simp only [endCount, List.countP_cons, List.countP_nil]; omega
    rw [h3_out_ec0 w hwy hwN] at hsplit; omega
  let L : List (PathPiece B) := [Q1, Q2, Q3, Q4] ++ L_rest
  have hpdL : PairwiseEdgeDisj L := by
    have hpd_rest : PairwiseEdgeDisj L_rest := by
      simp only [PairwiseEdgeDisj, List.pairwise_cons] at hpd0; exact hpd0.2.2.2
    exact List.pairwise_append.mpr ⟨hpdQ, hpd_rest, hdisjQR⟩
  have huL : edgeUnion L = B.edgeSet := by
    ext e
    have hsplit : e ∈ edgeUnion L ↔ e ∈ edgeUnion [Q1, Q2, Q3, Q4] ∨ e ∈ edgeUnion L_rest := by
      simp only [L, edgeUnion, Set.mem_iUnion, List.mem_append, exists_prop]
      exact ⟨fun ⟨P, hP, he⟩ => hP.elim (fun h => Or.inl ⟨P, h, he⟩) (fun h => Or.inr ⟨P, h, he⟩),
        fun h => h.elim (fun ⟨P, hP, he⟩ => ⟨P, Or.inl hP, he⟩) (fun ⟨P, hP, he⟩ => ⟨P, Or.inr hP, he⟩)⟩
    have hsplit0 : e ∈ edgeUnion (P1 :: P2 :: P3 :: L_rest) ↔ e ∈ edgeUnion [P1, P2, P3] ∨ e ∈ edgeUnion L_rest := by
      simp only [edgeUnion, Set.mem_iUnion, List.mem_cons, List.not_mem_nil, or_false, exists_prop]
      constructor
      · rintro ⟨P, (rfl | rfl | rfl | hR), he⟩
        · exact Or.inl ⟨P, Or.inl rfl, he⟩
        · exact Or.inl ⟨P, Or.inr (Or.inl rfl), he⟩
        · exact Or.inl ⟨P, Or.inr (Or.inr rfl), he⟩
        · exact Or.inr ⟨P, hR, he⟩
      · rintro (⟨P, (rfl | rfl | rfl), he⟩ | ⟨P, hR, he⟩)
        · exact ⟨P, Or.inl rfl, he⟩
        · exact ⟨P, Or.inr (Or.inl rfl), he⟩
        · exact ⟨P, Or.inr (Or.inr (Or.inl rfl)), he⟩
        · exact ⟨P, Or.inr (Or.inr (Or.inr hR)), he⟩
    rw [hsplit, huQ]
    constructor
    · rintro ((he3 | ⟨heB, _⟩) | heR)
      · have : e ∈ edgeUnion (P1 :: P2 :: P3 :: L_rest) := hsplit0.mpr (Or.inl he3)
        rw [hu0] at this; exact this.1
      · exact heB
      · have : e ∈ edgeUnion (P1 :: P2 :: P3 :: L_rest) := hsplit0.mpr (Or.inr heR)
        rw [hu0] at this; exact this.1
    · intro heB
      by_cases hye : y ∈ e
      · exact Or.inl (Or.inr ⟨heB, hye⟩)
      · have : e ∈ edgeUnion (P1 :: P2 :: P3 :: L_rest) := by rw [hu0]; exact ⟨heB, hye⟩
        rcases hsplit0.mp this with h3 | hR
        · exact Or.inl (Or.inl h3)
        · exact Or.inr hR
  have hecL_all : ∀ v : W, endCount L v =
      if v ∈ insert y (B.neighborFinset y) then (if v ∈ ({y, P3.snd, r₁, r₂} : Finset W) then 2 else 0) else endCount L_H v := by
    intro v
    have hadd : endCount L v = endCount [Q1, Q2, Q3, Q4] v + endCount L_rest v := by
      simp only [L, endCount, List.countP_append]
    rw [hadd, hecQ v]
    by_cases hv : v ∈ insert y (B.neighborFinset y)
    · rw [if_pos hv]
      rcases Finset.mem_insert.mp hv with rfl | hvN
      · rw [hrest_ecy, add_zero]
      · rw [hrest_ec0 v hvN, add_zero]
    · rw [if_neg hv]
      have hvy : v ≠ y := fun h => hv (Finset.mem_insert.mpr (Or.inl h))
      have hvN : v ∉ B.neighborFinset y := fun h => hv (Finset.mem_insert.mpr (Or.inr h))
      have hv4 : v ∉ ({y, P3.snd, r₁, r₂} : Finset W) := by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        refine ⟨hvy, fun h => hvN (h ▸ (by rw [hN_eq]; simp)), fun h => hvN (h ▸ hr1N), fun h => hvN (h ▸ hr2N)⟩
      rw [if_neg hv4, zero_add, hrest_out_ec v hvy hvN]
  have hclL : IsCleanDecomp B L := by
    refine ⟨⟨hpdL, huL⟩, fun v hodd => absurd (hall_ev v) (Nat.not_even_iff_odd.mpr hodd), fun v _ => ?_⟩
    rw [hecL_all v]
    split_ifs with h1 h2
    · exact Or.inr rfl
    · exact Or.inl rfl
    · have hvy : v ≠ y := fun h => h1 (Finset.mem_insert.mpr (Or.inl h))
      have hvN : v ∉ B.neighborFinset y := fun h => h1 (Finset.mem_insert.mpr (Or.inr h))
      have hevH : Even ((deleteVertexEdges B y).degree v) := by rw [hdeg_nonadj v hvy hvN]; exact hall_ev v
      exact hclean_H.2.2 v hevH
  refine ⟨L, hclL, ?_⟩
  have hpartB : B₀.card = (B₀ \ B.neighborFinset y).card + (B₀ ∩ B.neighborFinset y).card :=
    (Finset.card_sdiff_add_card_inter B₀ (B.neighborFinset y)).symm
  have hR5 : (B₀ ∩ B.neighborFinset y).card = 5 := by
    rw [hR_eq]
    have hnd5 : [P1.fst, P1.snd, P2.fst, P2.snd, P3.fst].Nodup :=
      hnd6.sublist (List.Sublist.cons_cons _ (List.Sublist.cons_cons _ (List.Sublist.cons_cons _
        (List.Sublist.cons_cons _ (List.Sublist.cons_cons _ (List.Sublist.cons _ List.Sublist.slnil))))))
    have := List.toFinset_card_of_nodup hnd5; simpa using this
  have hsub_inter : B₀ ∩ evenSupport B L ⊆ ({r₁, r₂} : Finset W) ∪ ((B₀ \ B.neighborFinset y) ∩ evenSupport (deleteVertexEdges B y) L_H) := by
    intro w hw
    rcases Finset.mem_inter.mp hw with ⟨hwB, hwS⟩
    have h2 := (mem_evenSupport.mp hwS).2
    rw [hecL_all w] at h2
    have hwy : w ≠ y := fun h => hy_notB0 (h ▸ hwB)
    by_cases hwN : w ∈ B.neighborFinset y
    · rw [if_pos (Finset.mem_insert.mpr (Or.inr hwN))] at h2
      have hw4 : w ∈ ({y, P3.snd, r₁, r₂} : Finset W) := by by_contra h; simp [h] at h2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw4
      rcases hw4 with rfl | rfl | rfl | rfl
      · exact absurd rfl hwy
      · exact absurd hwB hz_notB0
      · exact Finset.mem_union_left _ (by simp)
      · exact Finset.mem_union_left _ (by simp)
    · rw [if_neg (by simp [hwy, hwN])] at h2
      have hevH : Even ((deleteVertexEdges B y).degree w) := by rw [hdeg_nonadj w hwy hwN]; exact hall_ev w
      exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨Finset.mem_sdiff.mpr ⟨hwB, hwN⟩, mem_evenSupport.mpr ⟨hevH, h2⟩⟩)
  have hle := (Finset.card_le_card hsub_inter).trans (Finset.card_union_le _ _)
  have h2le : ({r₁, r₂} : Finset W).card ≤ 2 := Finset.card_le_two
  omega

/-- Subcase A of `halfCleanAt_deg6_r5_K3_split`: `P3.snd ∉ P1.walk.support` (1-cont through `y`). -/
private lemma halfCleanAt_deg6_r5_K3_avoid {W : Type*} [Fintype W] [DecidableEq W]
    {B : SimpleGraph W} [DecidableRel B.Adj]
    (hall_ev : ∀ v : W, Even (B.degree v))
    {y : W} {B₀ : Finset W} (hy_notB0 : y ∉ B₀)
    {L_H : List (PathPiece (deleteVertexEdges B y))}
    (hclean_H : IsCleanDecomp (deleteVertexEdges B y) L_H)
    (hhc_out : 2 * ((B₀ \ B.neighborFinset y) ∩ evenSupport (deleteVertexEdges B y) L_H).card ≤
      (B₀ \ B.neighborFinset y).card)
    (P1 P2 P3 : PathPiece B) (L_rest : List (PathPiece B))
    (hpd0 : PairwiseEdgeDisj (P1 :: P2 :: P3 :: L_rest))
    (hu0 : edgeUnion (P1 :: P2 :: P3 :: L_rest) = B.edgeSet \ {e | y ∈ e})
    (hy_av : ∀ P ∈ (P1 :: P2 :: P3 :: L_rest), y ∉ P.walk.support)
    (hec0 : ∀ v : W, endCount (P1 :: P2 :: P3 :: L_rest) v = endCount L_H v)
    (hnd6 : [P1.fst, P1.snd, P2.fst, P2.snd, P3.fst, P3.snd].Nodup)
    (hN_eq : B.neighborFinset y = {P1.fst, P1.snd, P2.fst, P2.snd, P3.fst, P3.snd})
    (hR_eq : B₀ ∩ B.neighborFinset y = {P1.fst, P1.snd, P2.fst, P2.snd, P3.fst})
    (hz_notB0 : P3.snd ∉ B₀) (hz_not1 : P3.snd ∉ P1.walk.support) :
    ∃ L : List (PathPiece B),
      IsCleanDecomp B L ∧ 2 * (B₀ ∩ evenSupport B L).card ≤ B₀.card := by
  let z := P3.snd
  have hadj_y : ∀ w ∈ [P1.fst, P1.snd, P2.fst, P2.snd, P3.fst, P3.snd], B.Adj y w := by
    intro w hw; apply (mem_neighborFinset B y w).mp; rw [hN_eq]; simpa using hw
  have hne_y : ∀ w ∈ [P1.fst, P1.snd, P2.fst, P2.snd, P3.fst, P3.snd], w ≠ y := fun w hw => (hadj_y w hw).ne.symm
  have hnot_y_edge : ∀ (P : PathPiece B), y ∉ P.walk.support → ∀ e ∈ P.walk.toSubgraph.edgeSet, y ∉ e := by
    intro P hav e he hye
    induction e using Sym2.ind with | _ a b =>
    have he' := (Walk.mem_edges_toSubgraph _).mp he
    rcases Sym2.mem_iff.mp hye with rfl | rfl
    · exact hav (Walk.fst_mem_support_of_mem_edges P.walk he')
    · exact hav (Walk.snd_mem_support_of_mem_edges P.walk he')
  have hstar_eq : ∀ a b : W, s(y, a) = s(y, b) → a = b := fun a b h => by
    have hm : a ∈ s(y, b) := by rw [← h]; simp
    rcases Sym2.mem_iff.mp hm with rfl | rfl
    · have hm2 : b ∈ s(a, a) := by rw [h]; simp
      exact (Sym2.mem_iff.mp hm2).elim Eq.symm Eq.symm
    · rfl
  have hpd0' := hpd0
  simp only [PairwiseEdgeDisj, List.pairwise_cons, List.mem_cons] at hpd0'
  have hdisj_3rest : ∀ (A : PathPiece B) (xs : List W) (E_sub : Set (Sym2 W)),
      E_sub ⊆ edgeUnion [P1, P2, P3] →
      (∀ e, e ∈ A.walk.toSubgraph.edgeSet ↔ e ∈ E_sub ∨ ∃ a ∈ xs, e = s(y, a)) →
      ∀ P ∈ L_rest, Disjoint A.walk.toSubgraph.edgeSet P.walk.toSubgraph.edgeSet := by
    intro A xs E_sub hE_sub hAe P hPR
    rw [Set.disjoint_left]; intro e heA heP
    rcases (hAe e).mp heA with hE | ⟨a, _, rfl⟩
    · rcases Set.mem_iUnion₂.mp (hE_sub hE) with ⟨X, hX, heX⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hX
      rcases hX with rfl | rfl | rfl
      · exact Set.disjoint_left.mp (hpd0'.1 P (Or.inr (Or.inr hPR))) heX heP
      · exact Set.disjoint_left.mp (hpd0'.2.1 P (Or.inr hPR)) heX heP
      · exact Set.disjoint_left.mp (hpd0'.2.2.1 P hPR) heX heP
    · exact hnot_y_edge P (hy_av P (by simp [hPR])) _ heP (by simp)
  have hdisj_pair : ∀ (E1 E2 : Set (Sym2 W)) (xs ys : List W),
      (∀ e ∈ E1, y ∉ e) → (∀ e ∈ E2, y ∉ e) → Disjoint E1 E2 → (∀ a ∈ xs, ∀ b ∈ ys, a ≠ b) →
      ∀ (A B' : PathPiece B),
      (∀ e, e ∈ A.walk.toSubgraph.edgeSet ↔ e ∈ E1 ∨ ∃ a ∈ xs, e = s(y, a)) →
      (∀ e, e ∈ B'.walk.toSubgraph.edgeSet ↔ e ∈ E2 ∨ ∃ b ∈ ys, e = s(y, b)) →
      Disjoint A.walk.toSubgraph.edgeSet B'.walk.toSubgraph.edgeSet := by
    intro E1 E2 xs ys hu1 hu2 hdE hxy A B' hA hB'
    rw [Set.disjoint_left]; intro e heA heB
    rcases (hA e).mp heA with h1 | ⟨a, ha, rfl⟩ <;> rcases (hB' _).mp heB with h2 | ⟨b, hb, hEq⟩
    · exact Set.disjoint_left.mp hdE h1 h2
    · exact hu1 _ h1 (by rw [hEq]; simp)
    · exact hu2 _ h2 (by simp)
    · exact hxy a ha b hb (hstar_eq a b hEq)
  have huE1 : ∀ e ∈ P1.walk.toSubgraph.edgeSet, y ∉ e := hnot_y_edge P1 (hy_av P1 (by simp))
  have huE2 : ∀ e ∈ P2.walk.toSubgraph.edgeSet, y ∉ e := hnot_y_edge P2 (hy_av P2 (by simp))
  have huE3 : ∀ e ∈ P3.walk.toSubgraph.edgeSet, y ∉ e := hnot_y_edge P3 (hy_av P3 (by simp))
  have hnd6' := hnd6
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd6'
  let Q1 := appendSuffixPiece (reversePiece P1) [y, z] (List.cons_ne_nil _ _)
    (by simp [(hne_y z (by simp [z])).symm])
    (fun w hw => by
      rw [reversePiece_support]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl; exact hy_av P1 (by simp); exact hz_not1)
    (fun e he => by
      change e ∈ listEdges [P1.fst, y, z] at he
      simp only [listEdges, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl
      · exact (hadj_y P1.fst (by simp)).symm
      · exact hadj_y z (by simp [z]))
  let Q2 := appendSuffixPiece (reversePiece P2) [y] (List.cons_ne_nil _ _) (by simp)
    (fun w hw => by rw [reversePiece_support]; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw; rw [hw]; exact hy_av P2 (by simp))
    (fun e he => by
      change e ∈ listEdges [P2.fst, y] at he
      simp only [listEdges, List.mem_cons, List.not_mem_nil, or_false] at he
      rw [he]; exact (hadj_y P2.fst (by simp)).symm)
  let Q3 := appendSuffixPiece (reversePiece P3) [y] (List.cons_ne_nil _ _) (by simp)
    (fun w hw => by rw [reversePiece_support]; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw; rw [hw]; exact hy_av P3 (by simp))
    (fun e he => by
      change e ∈ listEdges [P3.fst, y] at he
      simp only [listEdges, List.mem_cons, List.not_mem_nil, or_false] at he
      rw [he]; exact (hadj_y P3.fst (by simp)).symm)
  let Q4 := pieceOfList P1.snd y [P2.snd]
    (by simp [hne_y P1.snd (by simp), hnd6'.2.1.2.1, (hne_y P2.snd (by simp)).symm])
    (fun e he => by
      simp only [listEdges, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl
      · exact (hadj_y P1.snd (by simp)).symm
      · exact hadj_y P2.snd (by simp))
  have hQ1e : ∀ e, e ∈ Q1.walk.toSubgraph.edgeSet ↔ e ∈ P1.walk.toSubgraph.edgeSet ∨ ∃ a ∈ [P1.fst, z], e = s(y, a) := fun e => by
    dsimp only [Q1]; rw [appendSuffixPiece_edgeSet, reversePiece_edgeSet]
    change (e ∈ P1.walk.toSubgraph.edgeSet ∨ e ∈ listEdges [P1.fst, y, z]) ↔ _
    simp [listEdges, Sym2.eq_swap]
  have hQ2e : ∀ e, e ∈ Q2.walk.toSubgraph.edgeSet ↔ e ∈ P2.walk.toSubgraph.edgeSet ∨ ∃ a ∈ [P2.fst], e = s(y, a) := fun e => by
    dsimp only [Q2]; rw [appendSuffixPiece_edgeSet, reversePiece_edgeSet]
    change (e ∈ P2.walk.toSubgraph.edgeSet ∨ e ∈ listEdges [P2.fst, y]) ↔ _
    simp [listEdges, Sym2.eq_swap]
  have hQ3e : ∀ e, e ∈ Q3.walk.toSubgraph.edgeSet ↔ e ∈ P3.walk.toSubgraph.edgeSet ∨ ∃ a ∈ [P3.fst], e = s(y, a) := fun e => by
    dsimp only [Q3]; rw [appendSuffixPiece_edgeSet, reversePiece_edgeSet]
    change (e ∈ P3.walk.toSubgraph.edgeSet ∨ e ∈ listEdges [P3.fst, y]) ↔ _
    simp [listEdges, Sym2.eq_swap]
  have hQ4e : ∀ e, e ∈ Q4.walk.toSubgraph.edgeSet ↔ e ∈ (∅ : Set (Sym2 W)) ∨ ∃ a ∈ [P1.snd, P2.snd], e = s(y, a) := fun e => by
    rw [Walk.mem_edges_toSubgraph, pieceOfList_edges]; simp [listEdges, Sym2.eq_swap]
  have hperm6 : [P1.fst, z, P2.fst, P3.fst, P1.snd, P2.snd].Perm [P1.fst, P1.snd, P2.fst, P2.snd, P3.fst, P3.snd] := by
    have q1 : [z, P2.fst, P3.fst, P1.snd, P2.snd].Perm [P2.fst, P3.fst, P1.snd, P2.snd, z] := by
      simpa using (List.perm_append_comm (l₁ := [z]) (l₂ := [P2.fst, P3.fst, P1.snd, P2.snd]))
    have q2 : [P2.fst, P3.fst, P1.snd, P2.snd].Perm [P1.snd, P2.fst, P2.snd, P3.fst] :=
      (List.Perm.cons P2.fst (List.Perm.swap P1.snd P3.fst [P2.snd])).trans
        ((List.Perm.swap P1.snd P2.fst [P3.fst, P2.snd]).trans
          (List.Perm.cons P1.snd (List.Perm.cons P2.fst (List.Perm.swap P2.snd P3.fst []))))
    exact List.Perm.cons P1.fst (q1.trans (q2.append_right [z]))
  have hnd_y6 : [P1.fst, z, P2.fst, P3.fst, P1.snd, P2.snd].Nodup := hperm6.nodup_iff.mpr hnd6
  have h1_234 := List.nodup_append.mp (show ([P1.fst, z] ++ ([P2.fst] ++ ([P3.fst] ++ [P1.snd, P2.snd]))).Nodup from hnd_y6)
  have h2_34 := List.nodup_append.mp h1_234.2.1
  have h3_4 := List.nodup_append.mp h2_34.2.1
  refine halfCleanAt_deg6_r5_K3_finish hall_ev hy_notB0 hclean_H hhc_out P1 P2 P3 L_rest
    hpd0 hu0 hy_av hec0 hnd6 hN_eq hR_eq hz_notB0 Q1 Q2 Q3 Q4 P1.snd P2.snd
    (by rw [hN_eq]; simp) (by rw [hN_eq]; simp) ?_ ?_ ?_ ?_
  · simp only [PairwiseEdgeDisj, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false]
    refine ⟨?_, ?_, ?_, ?_, List.Pairwise.nil⟩
    · rintro Q (rfl | rfl | rfl)
      · exact hdisj_pair _ _ [P1.fst, z] [P2.fst] huE1 huE2 (hpd0'.1 P2 (Or.inl rfl))
          (fun a ha b hb => h1_234.2.2 a ha b (List.mem_append_left _ hb)) Q1 Q2 hQ1e hQ2e
      · exact hdisj_pair _ _ [P1.fst, z] [P3.fst] huE1 huE3 (hpd0'.1 P3 (Or.inr (Or.inl rfl)))
          (fun a ha b hb => h1_234.2.2 a ha b (List.mem_append_right _ (List.mem_append_left _ hb))) Q1 Q3 hQ1e hQ3e
      · exact hdisj_pair _ _ [P1.fst, z] [P1.snd, P2.snd] huE1 (fun _ h => h.elim) (Set.disjoint_empty _)
          (fun a ha b hb => h1_234.2.2 a ha b (List.mem_append_right _ (List.mem_append_right _ hb))) Q1 Q4 hQ1e hQ4e
    · rintro Q (rfl | rfl)
      · exact hdisj_pair _ _ [P2.fst] [P3.fst] huE2 huE3 (hpd0'.2.1 P3 (Or.inl rfl))
          (fun a ha b hb => h2_34.2.2 a ha b (List.mem_append_left _ hb)) Q2 Q3 hQ2e hQ3e
      · exact hdisj_pair _ _ [P2.fst] [P1.snd, P2.snd] huE2 (fun _ h => h.elim) (Set.disjoint_empty _)
          (fun a ha b hb => h2_34.2.2 a ha b (List.mem_append_right _ hb)) Q2 Q4 hQ2e hQ4e
    · rintro Q rfl
      exact hdisj_pair _ _ [P3.fst] [P1.snd, P2.snd] huE3 (fun _ h => h.elim) (Set.disjoint_empty _) h3_4.2.2 Q3 Q4 hQ3e hQ4e
    · intro _ h; exact h.elim
  · intro Q hQ P hPR
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hQ
    rcases hQ with rfl | rfl | rfl | rfl
    · exact hdisj_3rest Q1 [P1.fst, z] P1.walk.toSubgraph.edgeSet (fun e he => Set.mem_iUnion₂.mpr ⟨P1, by simp, he⟩) hQ1e P hPR
    · exact hdisj_3rest Q2 [P2.fst] P2.walk.toSubgraph.edgeSet (fun e he => Set.mem_iUnion₂.mpr ⟨P2, by simp, he⟩) hQ2e P hPR
    · exact hdisj_3rest Q3 [P3.fst] P3.walk.toSubgraph.edgeSet (fun e he => Set.mem_iUnion₂.mpr ⟨P3, by simp, he⟩) hQ3e P hPR
    · exact hdisj_3rest Q4 [P1.snd, P2.snd] ∅ (fun _ h => h.elim) hQ4e P hPR
  · intro e; constructor
    · intro he; rcases Set.mem_iUnion₂.mp he with ⟨Q, hQ, heQ⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hQ
      rcases hQ with rfl | rfl | rfl | rfl
      · rcases (hQ1e e).mp heQ with h1 | ⟨a, ha, rfl⟩
        · exact Or.inl (Set.mem_iUnion₂.mpr ⟨P1, by simp, h1⟩)
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
          rcases ha with rfl | rfl <;> exact Or.inr ⟨hadj_y _ (by simp [z]), by simp⟩
      · rcases (hQ2e e).mp heQ with h2 | ⟨a, ha, rfl⟩
        · exact Or.inl (Set.mem_iUnion₂.mpr ⟨P2, by simp, h2⟩)
        · rw [List.mem_singleton.mp ha]; exact Or.inr ⟨hadj_y _ (by simp), by simp⟩
      · rcases (hQ3e e).mp heQ with h3 | ⟨a, ha, rfl⟩
        · exact Or.inl (Set.mem_iUnion₂.mpr ⟨P3, by simp, h3⟩)
        · rw [List.mem_singleton.mp ha]; exact Or.inr ⟨hadj_y _ (by simp), by simp⟩
      · rcases (hQ4e e).mp heQ with h4 | ⟨a, ha, rfl⟩
        · exact h4.elim
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
          rcases ha with rfl | rfl <;> exact Or.inr ⟨hadj_y _ (by simp), by simp⟩
    · rintro (he3 | ⟨heB, hye⟩)
      · rcases Set.mem_iUnion₂.mp he3 with ⟨P, hP, heP⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hP
        rcases hP with rfl | rfl | rfl
        · exact Set.mem_iUnion₂.mpr ⟨Q1, by simp, (hQ1e e).mpr (Or.inl heP)⟩
        · exact Set.mem_iUnion₂.mpr ⟨Q2, by simp, (hQ2e e).mpr (Or.inl heP)⟩
        · exact Set.mem_iUnion₂.mpr ⟨Q3, by simp, (hQ3e e).mpr (Or.inl heP)⟩
      · induction e using Sym2.ind with | _ a b =>
        have hsw : ∃ w ∈ B.neighborFinset y, s(a, b) = s(y, w) := by
          rcases Sym2.mem_iff.mp hye with rfl | rfl
          · exact ⟨b, (mem_neighborFinset B y b).mpr heB, rfl⟩
          · exact ⟨a, (mem_neighborFinset B y a).mpr heB.symm, Sym2.eq_swap⟩
        rcases hsw with ⟨w, hwN, hEq⟩; rw [hEq]
        rw [hN_eq] at hwN; simp only [Finset.mem_insert, Finset.mem_singleton] at hwN
        rcases hwN with rfl | rfl | rfl | rfl | rfl | rfl
        · exact Set.mem_iUnion₂.mpr ⟨Q1, by simp, (hQ1e _).mpr (Or.inr ⟨P1.fst, by simp, rfl⟩)⟩
        · exact Set.mem_iUnion₂.mpr ⟨Q4, by simp, (hQ4e _).mpr (Or.inr ⟨P1.snd, by simp, rfl⟩)⟩
        · exact Set.mem_iUnion₂.mpr ⟨Q2, by simp, (hQ2e _).mpr (Or.inr ⟨P2.fst, by simp, rfl⟩)⟩
        · exact Set.mem_iUnion₂.mpr ⟨Q4, by simp, (hQ4e _).mpr (Or.inr ⟨P2.snd, by simp, rfl⟩)⟩
        · exact Set.mem_iUnion₂.mpr ⟨Q3, by simp, (hQ3e _).mpr (Or.inr ⟨P3.fst, by simp, rfl⟩)⟩
        · exact Set.mem_iUnion₂.mpr ⟨Q1, by simp, (hQ1e _).mpr (Or.inr ⟨z, by simp, rfl⟩)⟩
  · intro v
    have h1 : Q1.fst = P1.snd ∧ Q1.snd = z := ⟨rfl, rfl⟩
    have h2 : Q2.fst = P2.snd ∧ Q2.snd = y := ⟨rfl, rfl⟩
    have h3 : Q3.fst = z ∧ Q3.snd = y := ⟨rfl, rfl⟩
    have h4 : Q4.fst = P1.snd ∧ Q4.snd = P2.snd := ⟨rfl, rfl⟩
    have hL1 : endCount [Q1, Q2, Q3, Q4] v =
        (if v = P1.snd ∨ v = z then 1 else 0) + (if v = P2.snd ∨ v = y then 1 else 0) +
        (if v = z ∨ v = y then 1 else 0) + (if v = P1.snd ∨ v = P2.snd then 1 else 0) := by
      simp only [endCount, List.countP_cons, List.countP_nil, h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, h4.1, h4.2, decide_eq_true_eq]
      omega
    have hsp : ∀ a b : W, a ≠ b → (if v = a ∨ v = b then 1 else 0) = (if v = a then 1 else 0) + (if v = b then 1 else 0) := by
      intro a b hab; by_cases ha : v = a
      · subst ha; simp [hab]
      · by_cases hb : v = b
        · subst hb; simp [hab.symm]
        · simp [ha, hb]
    rw [hL1, hsp _ _ hnd6'.2.1.2.2.2, hsp _ _ (hne_y P2.snd (by simp)), hsp _ _ (hne_y z (by simp [z])), hsp _ _ hnd6'.2.1.2.1]
    have hnd4 : [y, z, P1.snd, P2.snd].Nodup := by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true]
      exact ⟨⟨(hne_y z (by simp [z])).symm, (hne_y P1.snd (by simp)).symm, (hne_y P2.snd (by simp)).symm⟩,
        ⟨Ne.symm hnd6'.2.1.2.2.2, Ne.symm hnd6'.2.2.2.1.2⟩, ⟨hnd6'.2.1.2.1, not_false⟩⟩
    have hc : (if v = y then 1 else 0) + (if v = z then 1 else 0) + (if v = P1.snd then 1 else 0) + (if v = P2.snd then 1 else 0) =
        if v ∈ ({y, z, P1.snd, P2.snd} : Finset W) then 1 else 0 := by
      have hcnt : [y, z, P1.snd, P2.snd].count v = if v ∈ ({y, z, P1.snd, P2.snd} : Finset W) then 1 else 0 := by
        by_cases hv : v ∈ [y, z, P1.snd, P2.snd]
        · rw [List.Nodup.count hnd4, if_pos hv, if_pos (by simpa using hv)]
        · rw [List.count_eq_zero.mpr hv, if_neg (by simpa using hv)]
      rw [← hcnt]; simp only [List.count_cons, List.count_nil, beq_iff_eq]
      have heq_sym : ∀ a : W, (if a = v then 1 else 0) = (if v = a then 1 else 0) := fun a => by
        by_cases h : v = a <;> simp [h, eq_comm]
      simp only [heq_sym]; omega
    dsimp only [z] at hc ⊢
    by_cases hv : v ∈ ({y, P3.snd, P1.snd, P2.snd} : Finset W)
    · rw [if_pos hv] at hc ⊢; omega
    · rw [if_neg hv] at hc ⊢; omega

/-- Subcase B of `halfCleanAt_deg6_r5_K3_split`: `P1` split at `z = P3.snd` into `(P1A, P1B)` with `P2.fst ∉ P1B`. -/
private lemma halfCleanAt_deg6_r5_K3_split_run {W : Type*} [Fintype W] [DecidableEq W]
    {B : SimpleGraph W} [DecidableRel B.Adj]
    (hall_ev : ∀ v : W, Even (B.degree v))
    {y : W} {B₀ : Finset W} (hy_notB0 : y ∉ B₀)
    {L_H : List (PathPiece (deleteVertexEdges B y))}
    (hclean_H : IsCleanDecomp (deleteVertexEdges B y) L_H)
    (hhc_out : 2 * ((B₀ \ B.neighborFinset y) ∩ evenSupport (deleteVertexEdges B y) L_H).card ≤
      (B₀ \ B.neighborFinset y).card)
    (P1 P2 P3 : PathPiece B) (L_rest : List (PathPiece B))
    (hpd0 : PairwiseEdgeDisj (P1 :: P2 :: P3 :: L_rest))
    (hu0 : edgeUnion (P1 :: P2 :: P3 :: L_rest) = B.edgeSet \ {e | y ∈ e})
    (hy_av : ∀ P ∈ (P1 :: P2 :: P3 :: L_rest), y ∉ P.walk.support)
    (hec0 : ∀ v : W, endCount (P1 :: P2 :: P3 :: L_rest) v = endCount L_H v)
    (hnd6 : [P1.fst, P1.snd, P2.fst, P2.snd, P3.fst, P3.snd].Nodup)
    (hN_eq : B.neighborFinset y = {P1.fst, P1.snd, P2.fst, P2.snd, P3.fst, P3.snd})
    (hR_eq : B₀ ∩ B.neighborFinset y = {P1.fst, P1.snd, P2.fst, P2.snd, P3.fst})
    (hz_notB0 : P3.snd ∉ B₀)
    (a1 b1 : W) (P1A P1B : PathPiece B)
    (hab1 : a1 = P1.fst ∧ b1 = P1.snd ∨ a1 = P1.snd ∧ b1 = P1.fst)
    (hAf : P1A.fst = a1) (hAs' : P1A.snd = P3.snd) (hBf : P1B.fst = P3.snd) (hBs' : P1B.snd = b1)
    (hABd : Disjoint P1A.walk.toSubgraph.edgeSet P1B.walk.toSubgraph.edgeSet)
    (hABu : ∀ e, e ∈ P1.walk.toSubgraph.edgeSet ↔ e ∈ P1A.walk.toSubgraph.edgeSet ∨ e ∈ P1B.walk.toSubgraph.edgeSet)
    (hAsub : ∀ x, x ∈ P1A.walk.support → x ∈ P1.walk.support)
    (hBsub : ∀ x, x ∈ P1B.walk.support → x ∈ P1.walk.support)
    (hABi : ∀ x, x ∈ P1A.walk.support → x ∈ P1B.walk.support → x = P3.snd)
    (hp2_notB : P2.fst ∉ P1B.walk.support) :
    ∃ L : List (PathPiece B),
      IsCleanDecomp B L ∧ 2 * (B₀ ∩ evenSupport B L).card ≤ B₀.card := by
  let z := P3.snd
  have hadj_y : ∀ w ∈ [P1.fst, P1.snd, P2.fst, P2.snd, P3.fst, P3.snd], B.Adj y w := by
    intro w hw; apply (mem_neighborFinset B y w).mp; rw [hN_eq]; simpa using hw
  have hne_y : ∀ w ∈ [P1.fst, P1.snd, P2.fst, P2.snd, P3.fst, P3.snd], w ≠ y := fun w hw => (hadj_y w hw).ne.symm
  have hnot_y_edge : ∀ (P : PathPiece B), y ∉ P.walk.support → ∀ e ∈ P.walk.toSubgraph.edgeSet, y ∉ e := by
    intro P hav e he hye
    induction e using Sym2.ind with | _ a b =>
    have he' := (Walk.mem_edges_toSubgraph _).mp he
    rcases Sym2.mem_iff.mp hye with rfl | rfl
    · exact hav (Walk.fst_mem_support_of_mem_edges P.walk he')
    · exact hav (Walk.snd_mem_support_of_mem_edges P.walk he')
  have hstar_eq : ∀ a b : W, s(y, a) = s(y, b) → a = b := fun a b h => by
    have hm : a ∈ s(y, b) := by rw [← h]; simp
    rcases Sym2.mem_iff.mp hm with rfl | rfl
    · have hm2 : b ∈ s(a, a) := by rw [h]; simp
      exact (Sym2.mem_iff.mp hm2).elim Eq.symm Eq.symm
    · rfl
  have hpd0' := hpd0
  simp only [PairwiseEdgeDisj, List.pairwise_cons, List.mem_cons] at hpd0'
  have hdisj_3rest : ∀ (A : PathPiece B) (xs : List W) (E_sub : Set (Sym2 W)),
      E_sub ⊆ edgeUnion [P1, P2, P3] →
      (∀ e, e ∈ A.walk.toSubgraph.edgeSet ↔ e ∈ E_sub ∨ ∃ a ∈ xs, e = s(y, a)) →
      ∀ P ∈ L_rest, Disjoint A.walk.toSubgraph.edgeSet P.walk.toSubgraph.edgeSet := by
    intro A xs E_sub hE_sub hAe P hPR
    rw [Set.disjoint_left]; intro e heA heP
    rcases (hAe e).mp heA with hE | ⟨a, _, rfl⟩
    · rcases Set.mem_iUnion₂.mp (hE_sub hE) with ⟨X, hX, heX⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hX
      rcases hX with rfl | rfl | rfl
      · exact Set.disjoint_left.mp (hpd0'.1 P (Or.inr (Or.inr hPR))) heX heP
      · exact Set.disjoint_left.mp (hpd0'.2.1 P (Or.inr hPR)) heX heP
      · exact Set.disjoint_left.mp (hpd0'.2.2.1 P hPR) heX heP
    · exact hnot_y_edge P (hy_av P (by simp [hPR])) _ heP (by simp)
  have hdisj_pair : ∀ (E1 E2 : Set (Sym2 W)) (xs ys : List W),
      (∀ e ∈ E1, y ∉ e) → (∀ e ∈ E2, y ∉ e) → Disjoint E1 E2 → (∀ a ∈ xs, ∀ b ∈ ys, a ≠ b) →
      ∀ (A B' : PathPiece B),
      (∀ e, e ∈ A.walk.toSubgraph.edgeSet ↔ e ∈ E1 ∨ ∃ a ∈ xs, e = s(y, a)) →
      (∀ e, e ∈ B'.walk.toSubgraph.edgeSet ↔ e ∈ E2 ∨ ∃ b ∈ ys, e = s(y, b)) →
      Disjoint A.walk.toSubgraph.edgeSet B'.walk.toSubgraph.edgeSet := by
    intro E1 E2 xs ys hu1 hu2 hdE hxy A B' hA hB'
    rw [Set.disjoint_left]; intro e heA heB
    rcases (hA e).mp heA with h1 | ⟨a, ha, rfl⟩ <;> rcases (hB' _).mp heB with h2 | ⟨b, hb, hEq⟩
    · exact Set.disjoint_left.mp hdE h1 h2
    · exact hu1 _ h1 (by rw [hEq]; simp)
    · exact hu2 _ h2 (by simp)
    · exact hxy a ha b hb (hstar_eq a b hEq)
  have huE1 : ∀ e ∈ P1.walk.toSubgraph.edgeSet, y ∉ e := hnot_y_edge P1 (hy_av P1 (by simp))
  have huE2 : ∀ e ∈ P2.walk.toSubgraph.edgeSet, y ∉ e := hnot_y_edge P2 (hy_av P2 (by simp))
  have huE3 : ∀ e ∈ P3.walk.toSubgraph.edgeSet, y ∉ e := hnot_y_edge P3 (hy_av P3 (by simp))
  have hab_mem : a1 ∈ [P1.fst, P1.snd, P2.fst, P2.snd, P3.fst, P3.snd] ∧
      b1 ∈ [P1.fst, P1.snd, P2.fst, P2.snd, P3.fst, P3.snd] := by
    rcases hab1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  have hab_perm : [a1, b1].Perm [P1.fst, P1.snd] := by
    rcases hab1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact List.Perm.refl _
    · exact List.Perm.swap _ _ []
  have hnd6_ab : [a1, b1, P2.fst, P2.snd, P3.fst, z].Nodup :=
    (hab_perm.append_right [P2.fst, P2.snd, P3.fst, z]).nodup_iff.mpr hnd6
  have hnd6_ab' := hnd6_ab
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd6_ab'
  have hb1_notA : b1 ∉ P1A.walk.support := fun h =>
    hnd6_ab'.2.1.2.2.2 (hABi b1 h (hBs' ▸ Walk.end_mem_support P1B.walk))
  let Q1A := appendSuffixPiece (reversePiece P1A) [y, b1] (List.cons_ne_nil _ _)
    (by simp [(hne_y b1 hab_mem.2).symm])
    (fun w hw => by
      rw [reversePiece_support]; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl; exact fun h => hy_av P1 (by simp) (hAsub _ h); exact hb1_notA)
    (fun e he => by
      have hl : listEdges ((reversePiece P1A).snd :: [y, b1]) = [s(a1, y), s(y, b1)] := by
        change listEdges [P1A.fst, y, b1] = _; rw [hAf]; rfl
      rw [hl] at he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl
      · exact (hadj_y a1 hab_mem.1).symm
      · exact hadj_y b1 hab_mem.2)
  let Q1B := appendSuffixPiece (reversePiece P1B) [y, P2.fst] (List.cons_ne_nil _ _)
    (by simp [(hne_y P2.fst (by simp)).symm])
    (fun w hw => by
      rw [reversePiece_support]; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl; exact fun h => hy_av P1 (by simp) (hBsub _ h); exact hp2_notB)
    (fun e he => by
      have hl : listEdges ((reversePiece P1B).snd :: [y, P2.fst]) = [s(z, y), s(y, P2.fst)] := by
        change listEdges [P1B.fst, y, P2.fst] = _; rw [hBf]; rfl
      rw [hl] at he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl
      · exact (hadj_y z (by simp [z])).symm
      · exact hadj_y P2.fst (by simp))
  let Q2 := appendSuffixPiece P2 [y] (List.cons_ne_nil _ _) (by simp)
    (fun w hw => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hw; rw [hw]; exact hy_av P2 (by simp))
    (fun e he => by
      simp only [listEdges, List.mem_cons, List.not_mem_nil, or_false] at he
      rw [he]; exact (hadj_y P2.snd (by simp)).symm)
  let Q3 := appendSuffixPiece (reversePiece P3) [y] (List.cons_ne_nil _ _) (by simp)
    (fun w hw => by rw [reversePiece_support]; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw; rw [hw]; exact hy_av P3 (by simp))
    (fun e he => by
      change e ∈ listEdges [P3.fst, y] at he
      simp only [listEdges, List.mem_cons, List.not_mem_nil, or_false] at he
      rw [he]; exact (hadj_y P3.fst (by simp)).symm)
  have hQ1Ae : ∀ e, e ∈ Q1A.walk.toSubgraph.edgeSet ↔ e ∈ P1A.walk.toSubgraph.edgeSet ∨ ∃ a ∈ [a1, b1], e = s(y, a) := fun e => by
    dsimp only [Q1A]; rw [appendSuffixPiece_edgeSet, reversePiece_edgeSet]
    have hl : listEdges ((reversePiece P1A).snd :: [y, b1]) = [s(y, a1), s(y, b1)] := by
      change listEdges [P1A.fst, y, b1] = _; rw [hAf]; simp [listEdges, Sym2.eq_swap]
    rw [hl]; simp
  have hQ1Be : ∀ e, e ∈ Q1B.walk.toSubgraph.edgeSet ↔ e ∈ P1B.walk.toSubgraph.edgeSet ∨ ∃ a ∈ [z, P2.fst], e = s(y, a) := fun e => by
    dsimp only [Q1B]; rw [appendSuffixPiece_edgeSet, reversePiece_edgeSet]
    have hl : listEdges ((reversePiece P1B).snd :: [y, P2.fst]) = [s(y, z), s(y, P2.fst)] := by
      change listEdges [P1B.fst, y, P2.fst] = _; rw [hBf]; simp [z, listEdges, Sym2.eq_swap]
    rw [hl]; simp
  have hQ2e : ∀ e, e ∈ Q2.walk.toSubgraph.edgeSet ↔ e ∈ P2.walk.toSubgraph.edgeSet ∨ ∃ a ∈ [P2.snd], e = s(y, a) := fun e => by
    dsimp only [Q2]; rw [appendSuffixPiece_edgeSet]; simp [listEdges, Sym2.eq_swap]
  have hQ3e : ∀ e, e ∈ Q3.walk.toSubgraph.edgeSet ↔ e ∈ P3.walk.toSubgraph.edgeSet ∨ ∃ a ∈ [P3.fst], e = s(y, a) := fun e => by
    dsimp only [Q3]; rw [appendSuffixPiece_edgeSet, reversePiece_edgeSet]
    change (e ∈ P3.walk.toSubgraph.edgeSet ∨ e ∈ listEdges [P3.fst, y]) ↔ _
    simp [listEdges, Sym2.eq_swap]
  have hperm_y6 : [a1, b1, z, P2.fst, P2.snd, P3.fst].Perm [a1, b1, P2.fst, P2.snd, P3.fst, z] :=
    List.Perm.cons a1 (List.Perm.cons b1 (by simpa using (List.perm_append_comm (l₁ := [z]) (l₂ := [P2.fst, P2.snd, P3.fst]))))
  have hnd_y6 : [a1, b1, z, P2.fst, P2.snd, P3.fst].Nodup := hperm_y6.nodup_iff.mpr hnd6_ab
  have h1_234 := List.nodup_append.mp (show ([a1, b1] ++ ([z, P2.fst] ++ ([P2.snd] ++ [P3.fst]))).Nodup from hnd_y6)
  have h2_34 := List.nodup_append.mp h1_234.2.1
  have h3_4 := List.nodup_append.mp h2_34.2.1
  have hA_sub1 : P1A.walk.toSubgraph.edgeSet ⊆ P1.walk.toSubgraph.edgeSet := fun e he => (hABu e).mpr (Or.inl he)
  have hB_sub1 : P1B.walk.toSubgraph.edgeSet ⊆ P1.walk.toSubgraph.edgeSet := fun e he => (hABu e).mpr (Or.inr he)
  have huEA : ∀ e ∈ P1A.walk.toSubgraph.edgeSet, y ∉ e := fun e h => huE1 e (hA_sub1 h)
  have huEB : ∀ e ∈ P1B.walk.toSubgraph.edgeSet, y ∉ e := fun e h => huE1 e (hB_sub1 h)
  refine halfCleanAt_deg6_r5_K3_finish hall_ev hy_notB0 hclean_H hhc_out P1 P2 P3 L_rest
    hpd0 hu0 hy_av hec0 hnd6 hN_eq hR_eq hz_notB0 Q1A Q1B Q2 Q3 b1 P2.fst
    (by rw [hN_eq]; simpa using hab_mem.2) (by rw [hN_eq]; simp) ?_ ?_ ?_ ?_
  · simp only [PairwiseEdgeDisj, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false]
    refine ⟨?_, ?_, ?_, ?_, List.Pairwise.nil⟩
    · rintro Q (rfl | rfl | rfl)
      · exact hdisj_pair _ _ [a1, b1] [z, P2.fst] huEA huEB hABd
          (fun a ha b hb => h1_234.2.2 a ha b (List.mem_append_left _ hb)) Q1A Q1B hQ1Ae hQ1Be
      · exact hdisj_pair _ _ [a1, b1] [P2.snd] huEA huE2 ((hpd0'.1 P2 (Or.inl rfl)).mono_left hA_sub1)
          (fun a ha b hb => h1_234.2.2 a ha b (List.mem_append_right _ (List.mem_append_left _ hb))) Q1A Q2 hQ1Ae hQ2e
      · exact hdisj_pair _ _ [a1, b1] [P3.fst] huEA huE3 ((hpd0'.1 P3 (Or.inr (Or.inl rfl))).mono_left hA_sub1)
          (fun a ha b hb => h1_234.2.2 a ha b (List.mem_append_right _ (List.mem_append_right _ hb))) Q1A Q3 hQ1Ae hQ3e
    · rintro Q (rfl | rfl)
      · exact hdisj_pair _ _ [z, P2.fst] [P2.snd] huEB huE2 ((hpd0'.1 P2 (Or.inl rfl)).mono_left hB_sub1)
          (fun a ha b hb => h2_34.2.2 a ha b (List.mem_append_left _ hb)) Q1B Q2 hQ1Be hQ2e
      · exact hdisj_pair _ _ [z, P2.fst] [P3.fst] huEB huE3 ((hpd0'.1 P3 (Or.inr (Or.inl rfl))).mono_left hB_sub1)
          (fun a ha b hb => h2_34.2.2 a ha b (List.mem_append_right _ hb)) Q1B Q3 hQ1Be hQ3e
    · rintro Q rfl
      exact hdisj_pair _ _ [P2.snd] [P3.fst] huE2 huE3 (hpd0'.2.1 P3 (Or.inl rfl)) h3_4.2.2 Q2 Q3 hQ2e hQ3e
    · intro _ h; exact h.elim
  · intro Q hQ P hPR
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hQ
    rcases hQ with rfl | rfl | rfl | rfl
    · exact hdisj_3rest Q1A [a1, b1] P1A.walk.toSubgraph.edgeSet (fun e he => Set.mem_iUnion₂.mpr ⟨P1, by simp, hA_sub1 he⟩) hQ1Ae P hPR
    · exact hdisj_3rest Q1B [z, P2.fst] P1B.walk.toSubgraph.edgeSet (fun e he => Set.mem_iUnion₂.mpr ⟨P1, by simp, hB_sub1 he⟩) hQ1Be P hPR
    · exact hdisj_3rest Q2 [P2.snd] P2.walk.toSubgraph.edgeSet (fun e he => Set.mem_iUnion₂.mpr ⟨P2, by simp, he⟩) hQ2e P hPR
    · exact hdisj_3rest Q3 [P3.fst] P3.walk.toSubgraph.edgeSet (fun e he => Set.mem_iUnion₂.mpr ⟨P3, by simp, he⟩) hQ3e P hPR
  · intro e; constructor
    · intro he; rcases Set.mem_iUnion₂.mp he with ⟨Q, hQ, heQ⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hQ
      rcases hQ with rfl | rfl | rfl | rfl
      · rcases (hQ1Ae e).mp heQ with h1 | ⟨a, ha, rfl⟩
        · exact Or.inl (Set.mem_iUnion₂.mpr ⟨P1, by simp, hA_sub1 h1⟩)
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
          rcases ha with rfl | rfl
          · exact Or.inr ⟨hadj_y _ hab_mem.1, by simp⟩
          · exact Or.inr ⟨hadj_y _ hab_mem.2, by simp⟩
      · rcases (hQ1Be e).mp heQ with h1 | ⟨a, ha, rfl⟩
        · exact Or.inl (Set.mem_iUnion₂.mpr ⟨P1, by simp, hB_sub1 h1⟩)
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
          rcases ha with rfl | rfl <;> exact Or.inr ⟨hadj_y _ (by simp [z]), by simp⟩
      · rcases (hQ2e e).mp heQ with h2 | ⟨a, ha, rfl⟩
        · exact Or.inl (Set.mem_iUnion₂.mpr ⟨P2, by simp, h2⟩)
        · rw [List.mem_singleton.mp ha]; exact Or.inr ⟨hadj_y _ (by simp), by simp⟩
      · rcases (hQ3e e).mp heQ with h3 | ⟨a, ha, rfl⟩
        · exact Or.inl (Set.mem_iUnion₂.mpr ⟨P3, by simp, h3⟩)
        · rw [List.mem_singleton.mp ha]; exact Or.inr ⟨hadj_y _ (by simp), by simp⟩
    · rintro (he3 | ⟨heB, hye⟩)
      · rcases Set.mem_iUnion₂.mp he3 with ⟨P, hP, heP⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hP
        rcases hP with rfl | rfl | rfl
        · rcases (hABu e).mp heP with hA | hB
          · exact Set.mem_iUnion₂.mpr ⟨Q1A, by simp, (hQ1Ae e).mpr (Or.inl hA)⟩
          · exact Set.mem_iUnion₂.mpr ⟨Q1B, by simp, (hQ1Be e).mpr (Or.inl hB)⟩
        · exact Set.mem_iUnion₂.mpr ⟨Q2, by simp, (hQ2e e).mpr (Or.inl heP)⟩
        · exact Set.mem_iUnion₂.mpr ⟨Q3, by simp, (hQ3e e).mpr (Or.inl heP)⟩
      · induction e using Sym2.ind with | _ a b =>
        have hsw : ∃ w ∈ B.neighborFinset y, s(a, b) = s(y, w) := by
          rcases Sym2.mem_iff.mp hye with rfl | rfl
          · exact ⟨b, (mem_neighborFinset B y b).mpr heB, rfl⟩
          · exact ⟨a, (mem_neighborFinset B y a).mpr heB.symm, Sym2.eq_swap⟩
        rcases hsw with ⟨w, hwN, hEq⟩; rw [hEq]
        have hw6 : w ∈ [a1, b1, P2.fst, P2.snd, P3.fst, z] := by
          have h1 : w ∈ [P1.fst, P1.snd, P2.fst, P2.snd, P3.fst, z] := by rw [hN_eq] at hwN; simpa using hwN
          exact (hab_perm.append_right [P2.fst, P2.snd, P3.fst, z]).symm.subset h1
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hw6
        rcases hw6 with rfl | rfl | rfl | rfl | rfl | rfl
        · exact Set.mem_iUnion₂.mpr ⟨Q1A, by simp, (hQ1Ae _).mpr (Or.inr ⟨_, List.mem_cons_self, rfl⟩)⟩
        · exact Set.mem_iUnion₂.mpr ⟨Q1A, by simp, (hQ1Ae _).mpr (Or.inr ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, rfl⟩)⟩
        · exact Set.mem_iUnion₂.mpr ⟨Q1B, by simp, (hQ1Be _).mpr (Or.inr ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, rfl⟩)⟩
        · exact Set.mem_iUnion₂.mpr ⟨Q2, by simp, (hQ2e _).mpr (Or.inr ⟨_, List.mem_cons_self, rfl⟩)⟩
        · exact Set.mem_iUnion₂.mpr ⟨Q3, by simp, (hQ3e _).mpr (Or.inr ⟨_, List.mem_cons_self, rfl⟩)⟩
        · exact Set.mem_iUnion₂.mpr ⟨Q1B, by simp, (hQ1Be _).mpr (Or.inr ⟨_, List.mem_cons_self, rfl⟩)⟩
  · intro v
    have h1 : Q1A.fst = z ∧ Q1A.snd = b1 := ⟨hAs', rfl⟩
    have h2 : Q1B.fst = b1 ∧ Q1B.snd = P2.fst := ⟨hBs', rfl⟩
    have h3 : Q2.fst = P2.fst ∧ Q2.snd = y := ⟨rfl, rfl⟩
    have h4 : Q3.fst = z ∧ Q3.snd = y := ⟨rfl, rfl⟩
    have hL1 : endCount [Q1A, Q1B, Q2, Q3] v =
        (if v = z ∨ v = b1 then 1 else 0) + (if v = b1 ∨ v = P2.fst then 1 else 0) +
        (if v = P2.fst ∨ v = y then 1 else 0) + (if v = z ∨ v = y then 1 else 0) := by
      simp only [endCount, List.countP_cons, List.countP_nil, h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, h4.1, h4.2, decide_eq_true_eq]
      omega
    have hsp : ∀ a b : W, a ≠ b → (if v = a ∨ v = b then 1 else 0) = (if v = a then 1 else 0) + (if v = b then 1 else 0) := by
      intro a b hab; by_cases ha : v = a
      · subst ha; simp [hab]
      · by_cases hb : v = b
        · subst hb; simp [hab.symm]
        · simp [ha, hb]
    rw [hL1, hsp _ _ (Ne.symm hnd6_ab'.2.1.2.2.2), hsp _ _ hnd6_ab'.2.1.1,
      hsp _ _ (hne_y P2.fst (by simp)), hsp _ _ (hne_y z (by simp [z]))]
    have hnd4 : [y, z, b1, P2.fst].Nodup := by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true]
      exact ⟨⟨(hne_y z (by simp [z])).symm, (hne_y b1 hab_mem.2).symm, (hne_y P2.fst (by simp)).symm⟩,
        ⟨Ne.symm hnd6_ab'.2.1.2.2.2, Ne.symm hnd6_ab'.2.2.1.2.2⟩, ⟨hnd6_ab'.2.1.1, not_false⟩⟩
    have hc : (if v = y then 1 else 0) + (if v = z then 1 else 0) + (if v = b1 then 1 else 0) + (if v = P2.fst then 1 else 0) =
        if v ∈ ({y, z, b1, P2.fst} : Finset W) then 1 else 0 := by
      have hcnt : [y, z, b1, P2.fst].count v = if v ∈ ({y, z, b1, P2.fst} : Finset W) then 1 else 0 := by
        by_cases hv : v ∈ [y, z, b1, P2.fst]
        · rw [List.Nodup.count hnd4, if_pos hv, if_pos (by simpa using hv)]
        · rw [List.count_eq_zero.mpr hv, if_neg (by simpa using hv)]
      rw [← hcnt]; simp only [List.count_cons, List.count_nil, beq_iff_eq]
      have heq_sym : ∀ a : W, (if a = v then 1 else 0) = (if v = a then 1 else 0) := fun a => by
        by_cases h : v = a <;> simp [h, eq_comm]
      simp only [heq_sym]; omega
    by_cases hv : v ∈ ({y, z, b1, P2.fst} : Finset W)
    · rw [if_pos hv] at hc ⊢; omega
    · rw [if_neg hv] at hc ⊢; omega

/-- **Zero-Hypothesis `deg(y) = 6, r = 5, K = 3` Split Lift (`halfCleanAt_deg6_r5_K3_split`)!** -/
private lemma halfCleanAt_deg6_r5_K3_split {W : Type*} [Fintype W] [DecidableEq W]
    {B : SimpleGraph W} [DecidableRel B.Adj]
    (hall_ev : ∀ v : W, Even (B.degree v))
    {y : W} {B₀ : Finset W} (hy_notB0 : y ∉ B₀)
    {L_H : List (PathPiece (deleteVertexEdges B y))}
    (hclean_H : IsCleanDecomp (deleteVertexEdges B y) L_H)
    (hhc_out : 2 * ((B₀ \ B.neighborFinset y) ∩ evenSupport (deleteVertexEdges B y) L_H).card ≤
      (B₀ \ B.neighborFinset y).card)
    (P1 P2 P3 : PathPiece B) (L_rest : List (PathPiece B))
    (hpd0 : PairwiseEdgeDisj (P1 :: P2 :: P3 :: L_rest))
    (hu0 : edgeUnion (P1 :: P2 :: P3 :: L_rest) = B.edgeSet \ {e | y ∈ e})
    (hy_av : ∀ P ∈ (P1 :: P2 :: P3 :: L_rest), y ∉ P.walk.support)
    (hec0 : ∀ v : W, endCount (P1 :: P2 :: P3 :: L_rest) v = endCount L_H v)
    (hnd6 : [P1.fst, P1.snd, P2.fst, P2.snd, P3.fst, P3.snd].Nodup)
    (hN_eq : B.neighborFinset y = {P1.fst, P1.snd, P2.fst, P2.snd, P3.fst, P3.snd})
    (hR_eq : B₀ ∩ B.neighborFinset y = {P1.fst, P1.snd, P2.fst, P2.snd, P3.fst})
    (hz_notB0 : P3.snd ∉ B₀) :
    ∃ L : List (PathPiece B),
      IsCleanDecomp B L ∧ 2 * (B₀ ∩ evenSupport B L).card ≤ B₀.card := by
  by_cases hz_not1 : P3.snd ∉ P1.walk.support
  · exact halfCleanAt_deg6_r5_K3_avoid hall_ev hy_notB0 hclean_H hhc_out P1 P2 P3 L_rest
      hpd0 hu0 hy_av hec0 hnd6 hN_eq hR_eq hz_notB0 hz_not1
  · push Not at hz_not1
    have hnd6' := hnd6
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd6'
    obtain ⟨PA0, PB0, hAL0, hAR0, hBL0, hBR0, hABd0, hABu0, hAs0, hBs0, hABi0⟩ :=
      splitPathAtInternal P1 hz_not1 (Ne.symm hnd6'.1.2.2.2.2) (Ne.symm hnd6'.2.1.2.2.2)
    by_cases hp2B : P2.fst ∉ PB0.walk.support
    · exact halfCleanAt_deg6_r5_K3_split_run hall_ev hy_notB0 hclean_H hhc_out P1 P2 P3 L_rest
        hpd0 hu0 hy_av hec0 hnd6 hN_eq hR_eq hz_notB0 P1.fst P1.snd PA0 PB0 (Or.inl ⟨rfl, rfl⟩)
        hAL0 hAR0 hBL0 hBR0 hABd0 hABu0 hAs0 hBs0 hABi0 hp2B
    · push Not at hp2B
      have hp2A : P2.fst ∉ PA0.walk.support := fun h => hnd6'.2.2.1.2.2 (hABi0 P2.fst h hp2B)
      exact halfCleanAt_deg6_r5_K3_split_run hall_ev hy_notB0 hclean_H hhc_out P1 P2 P3 L_rest
        hpd0 hu0 hy_av hec0 hnd6 hN_eq hR_eq hz_notB0 P1.snd P1.fst (reversePiece PB0) (reversePiece PA0)
        (Or.inr ⟨rfl, rfl⟩) hBR0 hBL0 hAR0 hAL0
        (by rw [reversePiece_edgeSet, reversePiece_edgeSet]; exact hABd0.symm)
        (fun e => by rw [reversePiece_edgeSet, reversePiece_edgeSet, hABu0]; exact or_comm)
        (fun x hx => by rw [reversePiece_support] at hx; exact hBs0 x hx)
        (fun x hx => by rw [reversePiece_support] at hx; exact hAs0 x hx)
        (fun x hx1 hx2 => by rw [reversePiece_support] at hx1 hx2; exact hABi0 x hx2 hx1)
        (by rw [reversePiece_support]; exact hp2A)

/- ## 3c. Degree-Incidence Sum Helpers & Odd-`B₀` `deg(y) = 6, ≤ 2` Universal Closure -/

private lemma sum_inc_le_deg {W : Type*} [Fintype W] [DecidableEq W]
    {G : SimpleGraph W} [DecidableRel G.Adj]
    (L : List (PathPiece G)) (hpd : PairwiseEdgeDisj L) (x : W) :
    (L.map (fun P => (P.walk.edges.filter (fun e => decide (x ∈ e))).length)).sum ≤ G.degree x := by
  let f : PathPiece G → Finset (Sym2 W) := fun P => (P.walk.edges.filter (fun e => decide (x ∈ e))).toFinset
  have hsub : ∀ l : List (PathPiece G), PairwiseEdgeDisj l →
      (l.map (fun P => (P.walk.edges.filter (fun e => decide (x ∈ e))).length)).sum =
        (l.foldr (fun P acc => f P ∪ acc) ∅).card ∧
      l.foldr (fun P acc => f P ∪ acc) ∅ ⊆ G.incidenceFinset x := by
    intro l; induction l with
    | nil => intro _; exact ⟨by simp, Finset.empty_subset _⟩
    | cons P tl ih =>
      intro hpd'
      rw [PairwiseEdgeDisj, List.pairwise_cons] at hpd'
      obtain ⟨hsum_tl, hsub_tl⟩ := ih hpd'.2
      have hcardP : (f P).card = (P.walk.edges.filter (fun e => decide (x ∈ e))).length :=
        List.toFinset_card_of_nodup (P.isPath.edges_nodup.filter _)
      have hPsub : f P ⊆ G.incidenceFinset x := by
        intro e he
        simp only [f, List.mem_toFinset, List.mem_filter, decide_eq_true_eq] at he
        exact (SimpleGraph.mem_incidenceFinset G x e).mpr ⟨P.walk.edges_subset_edgeSet he.1, he.2⟩
      have hmem_fold : ∀ (l' : List (PathPiece G)) (e : Sym2 W),
          e ∈ l'.foldr (fun Q acc => f Q ∪ acc) ∅ ↔ ∃ Q ∈ l', e ∈ f Q := by
        intro l' e; induction l' with
        | nil => simp
        | cons Q tl' ih' => simp [Finset.mem_union, ih']
      have hdisj : Disjoint (f P) (tl.foldr (fun Q acc => f Q ∪ acc) ∅) := by
        rw [Finset.disjoint_left]; intro e heP hetl
        rcases (hmem_fold tl e).mp hetl with ⟨Q, hQ, heQ⟩
        simp only [f, List.mem_toFinset, List.mem_filter, decide_eq_true_eq] at heP heQ
        exact Set.disjoint_left.mp (hpd'.1 Q hQ) ((Walk.mem_edges_toSubgraph _).mpr heP.1)
          ((Walk.mem_edges_toSubgraph _).mpr heQ.1)
      refine ⟨?_, Finset.union_subset hPsub hsub_tl⟩
      simp only [List.map_cons, List.sum_cons, List.foldr_cons]
      rw [Finset.card_union_of_disjoint hdisj, hcardP, hsum_tl]
  obtain ⟨hsum, hsub'⟩ := hsub L hpd
  rw [hsum, ← SimpleGraph.card_incidenceFinset_eq_degree]
  exact Finset.card_le_card hsub'

private lemma sum_inc_eq_deg {W : Type*} [Fintype W] [DecidableEq W]
    {G : SimpleGraph W} [DecidableRel G.Adj]
    (L : List (PathPiece G)) (hdec : IsPathListDecomp G L) (x : W) :
    (L.map (fun P => (P.walk.edges.filter (fun e => decide (x ∈ e))).length)).sum = G.degree x := by
  let f : PathPiece G → Finset (Sym2 W) := fun P => (P.walk.edges.filter (fun e => decide (x ∈ e))).toFinset
  have hmem_fold : ∀ (l' : List (PathPiece G)) (e : Sym2 W),
      e ∈ l'.foldr (fun Q acc => f Q ∪ acc) ∅ ↔ ∃ Q ∈ l', e ∈ f Q := by
    intro l' e; induction l' with
    | nil => simp
    | cons Q tl' ih' => simp [Finset.mem_union, ih']
  have haux : ∀ l : List (PathPiece G), PairwiseEdgeDisj l →
      (l.map (fun P => (P.walk.edges.filter (fun e => decide (x ∈ e))).length)).sum =
        (l.foldr (fun P acc => f P ∪ acc) ∅).card := by
    intro l; induction l with
    | nil => intro _; simp
    | cons P tl ih =>
      intro hpd'
      rw [PairwiseEdgeDisj, List.pairwise_cons] at hpd'
      have hcardP : (f P).card = (P.walk.edges.filter (fun e => decide (x ∈ e))).length :=
        List.toFinset_card_of_nodup (P.isPath.edges_nodup.filter _)
      have hdisj : Disjoint (f P) (tl.foldr (fun Q acc => f Q ∪ acc) ∅) := by
        rw [Finset.disjoint_left]; intro e heP hetl
        rcases (hmem_fold tl e).mp hetl with ⟨Q, hQ, heQ⟩
        simp only [f, List.mem_toFinset, List.mem_filter, decide_eq_true_eq] at heP heQ
        exact Set.disjoint_left.mp (hpd'.1 Q hQ) ((Walk.mem_edges_toSubgraph _).mpr heP.1)
          ((Walk.mem_edges_toSubgraph _).mpr heQ.1)
      simp only [List.map_cons, List.sum_cons, List.foldr_cons]
      rw [Finset.card_union_of_disjoint hdisj, hcardP, ih hpd'.2]
  rw [haux L hdec.1, ← SimpleGraph.card_incidenceFinset_eq_degree]
  congr 1; ext e
  rw [hmem_fold, SimpleGraph.mem_incidenceFinset]
  constructor
  · rintro ⟨P, hP, he⟩
    simp only [f, List.mem_toFinset, List.mem_filter, decide_eq_true_eq] at he
    exact ⟨P.walk.edges_subset_edgeSet he.1, he.2⟩
  · rintro ⟨heG, hxe⟩
    have heu : e ∈ edgeUnion L := hdec.2.symm ▸ heG
    rcases Set.mem_iUnion₂.mp heu with ⟨P, hP, heP⟩
    exact ⟨P, hP, by simp [f, (Walk.mem_edges_toSubgraph _).mp heP, hxe]⟩

/-- Subcase B1 of `pTree_deg6_allEven_oddB0_le2_univ`: `r = 5, K = 3, idx z ∉ I` (1-continuation). -/
private lemma pTree_deg6_r5_K3_notI {W : Type*} [Fintype W] [DecidableEq W]
    (B : SimpleGraph W) [DecidableRel B.Adj]
    (hcard : Fintype.card W = 9)
    (hall_ev : ∀ v : W, Even (B.degree v))
    (y : W) (hdy : B.degree y = 6)
    (t : W → ℕ) (ht_noslack : ∀ v : W, v ≠ y → t v = 0 ∨ t v = 1)
    {L_H : List (PathPiece (deleteVertexEdges B y))}
    (hclean_H : IsCleanDecomp (deleteVertexEdges B y) L_H)
    (hhc_out : 2 * ((((Finset.univ.erase y).filter (fun v => Even (B.degree v) ∧ t v = 0)) \ B.neighborFinset y) ∩
        evenSupport (deleteVertexEdges B y) L_H).card ≤
      (((Finset.univ.erase y).filter (fun v => Even (B.degree v) ∧ t v = 0)) \ B.neighborFinset y).card)
    (idx : W → Fin L_H.length)
    (hidx_eq : ∀ w ∈ B.neighborFinset y, ∀ j : Fin L_H.length,
      ((L_H[j]).fst = w ∨ (L_H[j]).snd = w) → j = idx w)
    (z : W) (hz_N : z ∈ B.neighborFinset y)
    (hz_notR : z ∉ ((Finset.univ.erase y).filter (fun v => Even (B.degree v) ∧ t v = 0)) ∩ B.neighborFinset y)
    (hdz_H : (deleteVertexEdges B y).degree z = 5)
    (hR5 : (((Finset.univ.erase y).filter (fun v => Even (B.degree v) ∧ t v = 0)) ∩ B.neighborFinset y).card = 5)
    (I : Finset (Fin L_H.length)) (hzI : idx z ∉ I)
    (R_ext : Finset W) (ext : List (W × Fin L_H.length))
    (hR_sub : R_ext ⊆ ((Finset.univ.erase y).filter (fun v => Even (B.degree v) ∧ t v = 0)) ∩ B.neighborFinset y)
    (hRext_card : R_ext.card = 3) (hext_len : ext.length = 3)
    (hnd_v : (ext.map Prod.fst).Nodup) (hnd_i : (ext.map Prod.snd).Nodup)
    (hset_v : (ext.map Prod.fst).toFinset = R_ext)
    (hset_i : (ext.map Prod.snd).toFinset = I)
    (hend : ∀ p ∈ ext, (L_H[p.2]).fst = p.1 ∨ (L_H[p.2]).snd = p.1) :
    ∃ L : List (PathPiece B),
      IsPathListDecomp B L ∧
      (∑ v ∈ Finset.univ.erase y, Nat.dist (endCount L v) (t v)) + 1 ≤ Fintype.card W ∧
      endCount L y + ∑ v ∈ Finset.univ.erase y, Nat.dist (endCount L v) (t v) ≤ Fintype.card W + 1 := by
  classical
  let H := deleteVertexEdges B y
  let N := B.neighborFinset y
  let M := (Finset.univ.erase y) \ N
  let B₀ := (Finset.univ.erase y).filter (fun v => Even (B.degree v) ∧ t v = 0)
  let R := B₀ ∩ N
  let B₀' := B₀ \ N
  have hN_sub : N ⊆ Finset.univ.erase y := fun w hw =>
    Finset.mem_erase.mpr ⟨(B.ne_of_adj ((mem_neighborFinset B y w).mp hw)).symm, Finset.mem_univ _⟩
  have hR_eq_flt : R = N.filter (fun v => Even (B.degree v) ∧ t v = 0) := by
    ext v; simp only [R, B₀, Finset.mem_inter, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true]
    exact ⟨fun ⟨⟨_, h⟩, hN⟩ => ⟨hN, h⟩, fun ⟨hN, h⟩ => ⟨⟨(Finset.mem_erase.mp (hN_sub hN)).1, h⟩, hN⟩⟩
  have hB0'_eq_flt : B₀' = M.filter (fun v => Even (B.degree v) ∧ t v = 0) := by
    ext v; simp only [B₀', B₀, M, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true]
    tauto
  have hQ0_empty : N.filter (fun v => Odd (B.degree v) ∧ t v = 0) = ∅ := by
    ext v; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
    intro _ hodd; exact absurd (hall_ev v) (Nat.not_even_iff_odd.mpr hodd)
  have ht_ev : ∀ v : W, v ≠ y → Even (B.degree v) → t v = 0 ∨ t v = 1 := fun v hvy _ => ht_noslack v hvy
  have ht_odd : ∀ v : W, v ≠ y → Odd (B.degree v) → t v = 0 ∨ t v = 2 := fun v _ hodd =>
    absurd (hall_ev v) (Nat.not_even_iff_odd.mpr hodd)
  have hex_av : ∃ p0 ∈ ext, z ∉ (L_H[p0.2]).walk.support := by
    by_contra hall_in; push Not at hall_in
    let L_I : List (PathPiece H) := ext.map (fun p => L_H[p.2])
    have hpd_I : PairwiseEdgeDisj L_I := by
      have hdisj_ne : ∀ a b : Fin L_H.length, a ≠ b →
          Disjoint (L_H[a]).walk.toSubgraph.edgeSet (L_H[b]).walk.toSubgraph.edgeSet := fun a b hab => by
        have hp2 := List.pairwise_iff_getElem.mp hclean_H.1.1
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hab) with hlt | hgt
        · exact hp2 a.1 b.1 a.2 b.2 hlt
        · exact (hp2 b.1 a.1 b.2 a.2 hgt).symm
      rw [PairwiseEdgeDisj, List.pairwise_map]
      have hpw_snd : ext.Pairwise (fun p q => p.2 ≠ q.2) := by
        have h1 : (ext.map Prod.snd).Pairwise (· ≠ ·) := hnd_i
        rwa [List.pairwise_map] at h1
      exact hpw_snd.imp (fun {p q} hpq => hdisj_ne p.2 q.2 hpq)
    have hle_deg := sum_inc_le_deg L_I hpd_I z
    have hsum_eq6 : (L_I.map (fun P => (P.walk.edges.filter (fun e => decide (z ∈ e))).length)).sum = 6 := by
      have hall2 : ∀ P ∈ L_I, (P.walk.edges.filter (fun e => decide (z ∈ e))).length = 2 := by
        intro P hP
        rcases List.mem_map.mp hP with ⟨p, hp, rfl⟩
        rw [piece_edge_count, if_neg (not_not.mpr (hall_in p hp))]
        have hne_end : ¬(z = (L_H[p.2]).fst ∨ z = (L_H[p.2]).snd) := by
          rintro (h1 | h2)
          · have heq := hidx_eq z hz_N p.2 (Or.inl h1.symm)
            have hpI : p.2 ∈ I := hset_i ▸ List.mem_toFinset.mpr (List.mem_map_of_mem hp)
            exact hzI (heq ▸ hpI)
          · have heq := hidx_eq z hz_N p.2 (Or.inr h2.symm)
            have hpI : p.2 ∈ I := hset_i ▸ List.mem_toFinset.mpr (List.mem_map_of_mem hp)
            exact hzI (heq ▸ hpI)
        rw [if_neg hne_end]
      have hmap2 : L_I.map (fun P => (P.walk.edges.filter (fun e => decide (z ∈ e))).length) =
          List.replicate L_I.length 2 := by
        apply List.ext_getElem (by simp)
        intro k hk _; simp [hall2 _ (List.getElem_mem _)]
      rw [hmap2, List.sum_replicate, smul_eq_mul]; simp [L_I, hext_len]
    rw [hsum_eq6] at hle_deg
    change 6 ≤ (deleteVertexEdges B y).degree z at hle_deg
    omega
  obtain ⟨⟨w0, i0⟩, hp0, hz_nsupp⟩ := hex_av
  obtain ⟨l1, l2, hext_eq⟩ := List.append_of_mem hp0
  let ext_rest := l1 ++ l2
  have hperm_ext : ext.Perm ((w0, i0) :: ext_rest) := by
    rw [hext_eq]; exact List.perm_middle
  have hnd_v' : (w0 :: ext_rest.map Prod.fst).Nodup := by
    have := (hperm_ext.map Prod.fst).nodup_iff.mp hnd_v; simpa using this
  have hnd_i' : (i0 :: ext_rest.map Prod.snd).Nodup := by
    have := (hperm_ext.map Prod.snd).nodup_iff.mp hnd_i; simpa using this
  have hset_v' : (w0 :: ext_rest.map Prod.fst).toFinset = R_ext := by
    rw [← hset_v]; ext x; simp only [List.mem_toFinset]
    exact ((hperm_ext.map Prod.fst).mem_iff).symm
  have hz_not_ext : z ∉ w0 :: ext_rest.map Prod.fst := fun hm =>
    hz_notR (hR_sub (hset_v' ▸ List.mem_toFinset.mpr hm))
  have hadj_ext : ∀ p ∈ ext, B.Adj y p.1 := fun p hp =>
    (mem_neighborFinset B y p.1).mp (Finset.mem_inter.mp (hR_sub (hset_v ▸ List.mem_toFinset.mpr (List.mem_map_of_mem hp)))).2
  have hrest_sub : ∀ p ∈ ext_rest, p ∈ ext := fun p hp =>
    hperm_ext.symm.subset (List.mem_cons_of_mem _ hp)
  obtain ⟨L, hdec, hec_y, hec_nbr, hec_out⟩ :=
    insert_vertex_one_cont y L_H hclean_H.1 w0 i0 ext_rest z hnd_v' hnd_i'
      (hadj_ext _ hp0) ((mem_neighborFinset B y z).mp hz_N) (fun p hp => hadj_ext p (hrest_sub p hp))
      (hend _ hp0) (fun p hp => hend p (hrest_sub p hp)) hz_not_ext hz_nsupp
  have hec_nbr' : ∀ w ∈ N, endCount L w =
      if w ∈ R_ext ∪ (N.filter (fun v => Odd (B.degree v) ∧ t v = 0) ∩ evenSupport H L_H)
      then endCount L_H w - 1 else endCount L_H w + 1 := fun w hw => by
    rw [hec_nbr w hw, hQ0_empty, Finset.empty_inter, Finset.union_empty, ← hset_v']
    simp [List.mem_toFinset]
  have hphi := del_y_phi_eq_gen y t ht_ev ht_odd hclean_H (hR_eq_flt ▸ hR_sub) hec_nbr' hec_out
  dsimp only at hphi
  have hlen_rest : ext_rest.length = 2 := by
    have := hperm_ext.length_eq; simp [hext_len] at this; omega
  have hhc_out' : 2 * (B₀' ∩ evenSupport (deleteVertexEdges B y) L_H).card ≤ B₀'.card := hhc_out
  have hR5' : R.card = 5 := hR5
  rw [hcard, ← hR_eq_flt, ← hB0'_eq_flt, hRext_card, hR5'] at hphi
  rw [hlen_rest, hdy] at hec_y
  rw [hcard]
  exact ⟨L, hdec, by omega, by omega⟩

/-- Subcase B2 of `pTree_deg6_allEven_oddB0_le2_univ`: `r = 5, K = 3, idx z ∈ I` (`halfCleanAt_deg6_r5_K3_split`). -/
private lemma pTree_deg6_r5_K3_inI {W : Type*} [Fintype W] [DecidableEq W]
    (B : SimpleGraph W) [DecidableRel B.Adj]
    (h2c : IsTwoConnected B) (hall_ev : ∀ v : W, Even (B.degree v))
    (y : W) (hdy : B.degree y = 6)
    (t : W → ℕ) (ht_noslack : ∀ v : W, v ≠ y → t v = 0 ∨ t v = 1)
    {L_H : List (PathPiece (deleteVertexEdges B y))}
    (hclean_H : IsCleanDecomp (deleteVertexEdges B y) L_H)
    (hhc_out : 2 * ((((Finset.univ.erase y).filter (fun v => Even (B.degree v) ∧ t v = 0)) \ B.neighborFinset y) ∩
        evenSupport (deleteVertexEdges B y) L_H).card ≤
      (((Finset.univ.erase y).filter (fun v => Even (B.degree v) ∧ t v = 0)) \ B.neighborFinset y).card)
    (idx : W → Fin L_H.length)
    (hidx_end : ∀ w ∈ B.neighborFinset y, (L_H[idx w]).fst = w ∨ (L_H[idx w]).snd = w)
    (z : W) (hz_eq : B.neighborFinset y \ (((Finset.univ.erase y).filter (fun v => Even (B.degree v) ∧ t v = 0)) ∩ B.neighborFinset y) = {z})
    (hz_N : z ∈ B.neighborFinset y)
    (hz_notB0 : z ∉ (Finset.univ.erase y).filter (fun v => Even (B.degree v) ∧ t v = 0))
    (hI_eq3 : ((((Finset.univ.erase y).filter (fun v => Even (B.degree v) ∧ t v = 0)) ∩ B.neighborFinset y).image idx).card = 3)
    (hzI : idx z ∈ (((Finset.univ.erase y).filter (fun v => Even (B.degree v) ∧ t v = 0)) ∩ B.neighborFinset y).image idx) :
    ∃ L : List (PathPiece B),
      IsPathListDecomp B L ∧
      (∑ v ∈ Finset.univ.erase y, Nat.dist (endCount L v) (t v)) + 1 ≤ Fintype.card W ∧
      endCount L y + ∑ v ∈ Finset.univ.erase y, Nat.dist (endCount L v) (t v) ≤ Fintype.card W + 1 := by
  classical
  let H := deleteVertexEdges B y
  let N := B.neighborFinset y
  let B₀ := (Finset.univ.erase y).filter (fun v => Even (B.degree v) ∧ t v = 0)
  let R := B₀ ∩ N
  let I : Finset (Fin L_H.length) := R.image idx
  have hy_notB0 : y ∉ B₀ := fun h => (Finset.mem_erase.mp (Finset.mem_filter.mp h).1).1 rfl
  have hN_card : N.card = 6 := by simp [N, SimpleGraph.card_neighborFinset_eq_degree, hdy]
  have hz_notR : z ∉ R := fun h => hz_notB0 (Finset.mem_inter.mp h).1
  have hI_er_card : (I.erase (idx z)).card = 2 := by
    rw [Finset.card_erase_of_mem hzI, hI_eq3]
  obtain ⟨j1, j2, hj12, hI_er_eq⟩ := Finset.card_eq_two.mp hI_er_card
  let j3 : Fin L_H.length := idx z
  have hj13 : j1 ≠ j3 := fun h => (Finset.mem_erase.mp (hI_er_eq ▸ Finset.mem_insert_self j1 {j2})).1 h
  have hj23 : j2 ≠ j3 := fun h => (Finset.mem_erase.mp (hI_er_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self j2))).1 h
  have hI_eq : I = {j1, j2, j3} := by
    ext j; constructor
    · intro hj
      by_cases h3 : j = j3
      · simp [h3]
      · have h12 : j ∈ I.erase j3 := Finset.mem_erase.mpr ⟨h3, hj⟩
        rw [hI_er_eq] at h12
        simp only [Finset.mem_insert, Finset.mem_singleton] at h12 ⊢
        rcases h12 with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
    · intro hj
      simp only [Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with h | h | h
      · rw [h]; exact (Finset.mem_erase.mp (hI_er_eq ▸ Finset.mem_insert_self j1 {j2})).2
      · rw [h]; exact (Finset.mem_erase.mp (hI_er_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self j2))).2
      · rw [h]; exact hzI
  have hall_N_in_I : ∀ w ∈ N, idx w ∈ I := fun w hw => by
    by_cases hR : w ∈ R
    · exact Finset.mem_image_of_mem idx hR
    · have : w ∈ N \ R := Finset.mem_sdiff.mpr ⟨hw, hR⟩
      rw [hz_eq, Finset.mem_singleton] at this; subst this; exact hzI
  let Q1 := liftPieceToG (L_H[j1])
  let Q2 := liftPieceToG (L_H[j2])
  let Q3raw := liftPieceToG (L_H[j3])
  let Q3 : PathPiece B := if Q3raw.snd = z then Q3raw else reversePiece Q3raw
  have hQ3_snd : Q3.snd = z := by
    by_cases h : Q3raw.snd = z
    · simp only [Q3, if_pos h]; exact h
    · simp only [Q3, if_neg h]
      have hz_end := hidx_end z hz_N
      change Q3raw.fst = z ∨ Q3raw.snd = z at hz_end
      rcases hz_end with h1 | h2
      · exact h1
      · exact absurd h2 h
  have hQ3_edge : Q3.walk.toSubgraph.edgeSet = Q3raw.walk.toSubgraph.edgeSet := by
    by_cases h : Q3raw.snd = z
    · have hq : Q3 = Q3raw := if_pos h; rw [hq]
    · have hq : Q3 = reversePiece Q3raw := if_neg h; rw [hq]; exact reversePiece_edgeSet Q3raw
  have hQ3_supp : ∀ x, x ∈ Q3.walk.support ↔ x ∈ Q3raw.walk.support := fun x => by
    by_cases h : Q3raw.snd = z
    · have hq : Q3 = Q3raw := if_pos h; rw [hq]
    · have hq : Q3 = reversePiece Q3raw := if_neg h; rw [hq]; exact reversePiece_support Q3raw x
  have hQ3_ec : ∀ v, (if v = Q3.fst ∨ v = Q3.snd then 1 else 0) =
      (if v = (L_H[j3]).fst ∨ v = (L_H[j3]).snd then 1 else 0) := fun v => by
    by_cases h : Q3raw.snd = z
    · have hq : Q3 = Q3raw := if_pos h; rw [hq]; rfl
    · have hq : Q3 = reversePiece Q3raw := if_neg h
      rw [hq]; simp only [reversePiece, Q3raw, liftPieceToG_fst, liftPieceToG_snd, or_comm]
  let rest_idx : List (Fin L_H.length) := (List.finRange L_H.length).filter (fun j => j ∉ I)
  let L_rest : List (PathPiece B) := rest_idx.map (fun j => liftPieceToG (L_H[j]))
  have hperm_idx : (j1 :: j2 :: j3 :: rest_idx).Perm (List.finRange L_H.length) := by
    have hnd_lhs : (j1 :: j2 :: j3 :: rest_idx).Nodup := by
      have hnot_rest : ∀ j ∈ I, j ∉ rest_idx := fun j hj hm => (of_decide_eq_true (List.mem_filter.mp hm).2) hj
      simp only [List.nodup_cons, List.mem_cons, not_or]
      refine ⟨⟨hj12, hj13, hnot_rest j1 (by simp [hI_eq])⟩,
        ⟨hj23, hnot_rest j2 (by simp [hI_eq])⟩,
        ⟨hnot_rest j3 (by simp [hI_eq]), (List.nodup_finRange _).filter _⟩⟩
    exact (List.perm_ext_iff_of_nodup hnd_lhs (List.nodup_finRange _)).mpr (fun j => by
      simp only [List.mem_cons, rest_idx, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
      by_cases hj : j ∈ I
      · rw [hI_eq] at hj; simp only [Finset.mem_insert, Finset.mem_singleton] at hj
        rcases hj with h | h | h <;> simp [h]
      · simp [hj])
  have hdisj_ne : ∀ a b : Fin L_H.length, a ≠ b →
      Disjoint (L_H[a]).walk.toSubgraph.edgeSet (L_H[b]).walk.toSubgraph.edgeSet := fun a b hab => by
    have hp2 := List.pairwise_iff_getElem.mp hclean_H.1.1
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hab) with hlt | hgt
    · exact hp2 a.1 b.1 a.2 b.2 hlt
    · exact (hp2 b.1 a.1 b.2 a.2 hgt).symm
  have hpd0 : PairwiseEdgeDisj (Q1 :: Q2 :: Q3 :: L_rest) := by
    have hnd_all : (j1 :: j2 :: j3 :: rest_idx).Nodup := hperm_idx.nodup_iff.mpr (List.nodup_finRange _)
    simp only [List.nodup_cons, List.mem_cons, not_or] at hnd_all
    rw [PairwiseEdgeDisj, List.pairwise_cons, List.pairwise_cons, List.pairwise_cons]
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro P hP
      simp only [List.mem_cons] at hP
      rcases hP with rfl | rfl | hP
      · rw [liftPieceToG_edgeSet, liftPieceToG_edgeSet]; exact hdisj_ne j1 j2 hj12
      · rw [liftPieceToG_edgeSet, hQ3_edge, liftPieceToG_edgeSet]; exact hdisj_ne j1 j3 hj13
      · rcases List.mem_map.mp hP with ⟨k, hk, rfl⟩
        rw [liftPieceToG_edgeSet, liftPieceToG_edgeSet]
        exact hdisj_ne j1 k (fun h => hnd_all.1.2.2 (h ▸ hk))
    · intro P hP
      simp only [List.mem_cons] at hP
      rcases hP with rfl | hP
      · rw [liftPieceToG_edgeSet, hQ3_edge, liftPieceToG_edgeSet]; exact hdisj_ne j2 j3 hj23
      · rcases List.mem_map.mp hP with ⟨k, hk, rfl⟩
        rw [liftPieceToG_edgeSet, liftPieceToG_edgeSet]
        exact hdisj_ne j2 k (fun h => hnd_all.2.1.2 (h ▸ hk))
    · intro P hP
      rcases List.mem_map.mp hP with ⟨k, hk, rfl⟩
      rw [hQ3_edge, liftPieceToG_edgeSet, liftPieceToG_edgeSet]
      exact hdisj_ne j3 k (fun h => hnd_all.2.2.1 (h ▸ hk))
    · rw [List.pairwise_map]
      have hpw : rest_idx.Pairwise (· ≠ ·) := hnd_all.2.2.2
      exact hpw.imp (fun {a b} hab => by
        rw [liftPieceToG_edgeSet, liftPieceToG_edgeSet]; exact hdisj_ne a b hab)
  have hu0 : edgeUnion (Q1 :: Q2 :: Q3 :: L_rest) = B.edgeSet \ {e | y ∈ e} := by
    have hH_es : H.edgeSet = B.edgeSet \ {e | y ∈ e} := by
      ext e; induction e using Sym2.ind with | _ a b => rfl
    rw [← hH_es, ← hclean_H.1.2]
    ext e; simp only [edgeUnion, Set.mem_iUnion, List.mem_cons]
    constructor
    · rintro ⟨P, rfl | rfl | rfl | hP, he⟩
      · exact ⟨L_H[j1], List.getElem_mem _, (liftPieceToG_edgeSet _).symm ▸ he⟩
      · exact ⟨L_H[j2], List.getElem_mem _, (liftPieceToG_edgeSet _).symm ▸ he⟩
      · exact ⟨L_H[j3], List.getElem_mem _, (liftPieceToG_edgeSet _).symm ▸ (hQ3_edge ▸ he)⟩
      · rcases List.mem_map.mp hP with ⟨k, _, rfl⟩
        exact ⟨L_H[k], List.getElem_mem _, (liftPieceToG_edgeSet _).symm ▸ he⟩
    · rintro ⟨P, hP, he⟩
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hP
      have hk_mem : (⟨k, hk⟩ : Fin L_H.length) ∈ j1 :: j2 :: j3 :: rest_idx :=
        hperm_idx.mem_iff.mpr (List.mem_finRange _)
      have hmem_e : ∀ j : Fin L_H.length, (⟨k, hk⟩ : Fin L_H.length) = j → e ∈ (L_H.get j).walk.toSubgraph.edgeSet := by
        intro j hj; subst hj; exact he
      simp only [List.mem_cons] at hk_mem
      rcases hk_mem with h1 | h2 | h3 | h4
      · exact ⟨Q1, Or.inl rfl, by rw [liftPieceToG_edgeSet]; exact hmem_e j1 h1⟩
      · exact ⟨Q2, Or.inr (Or.inl rfl), by rw [liftPieceToG_edgeSet]; exact hmem_e j2 h2⟩
      · exact ⟨Q3, Or.inr (Or.inr (Or.inl rfl)), by rw [hQ3_edge, liftPieceToG_edgeSet]; exact hmem_e j3 h3⟩
      · exact ⟨liftPieceToG (L_H[⟨k, hk⟩]), Or.inr (Or.inr (Or.inr (List.mem_map_of_mem h4))),
          by rw [liftPieceToG_edgeSet]; exact he⟩
  have hy_av : ∀ P ∈ (Q1 :: Q2 :: Q3 :: L_rest), y ∉ P.walk.support := by
    intro P hP; simp only [List.mem_cons] at hP
    rcases hP with rfl | rfl | rfl | hP
    · exact liftPieceToG_v_not_mem _
    · exact liftPieceToG_v_not_mem _
    · rw [hQ3_supp]; exact liftPieceToG_v_not_mem _
    · rcases List.mem_map.mp hP with ⟨k, _, rfl⟩; exact liftPieceToG_v_not_mem _
  have hec0 : ∀ v : W, endCount (Q1 :: Q2 :: Q3 :: L_rest) v = endCount L_H v := fun v => by
    have h1 : endCount L_H v = endCount ((j1 :: j2 :: j3 :: rest_idx).map L_H.get) v := by
      have hp : ((j1 :: j2 :: j3 :: rest_idx).map L_H.get).Perm L_H := by
        simpa [List.map_get_finRange] using hperm_idx.map L_H.get
      exact (hp.countP_eq _).symm
    rw [h1]
    simp only [List.map_cons, endCount_cons]
    have hrest_ec : ∀ l : List (Fin L_H.length),
        endCount (l.map (fun j => liftPieceToG (L_H.get j))) v =
        endCount (l.map L_H.get) v := fun l => by
      induction l with
      | nil => simp [endCount]
      | cons a tl ih =>
        simp only [List.map_cons, endCount_cons, liftPieceToG_fst, liftPieceToG_snd]
        rw [ih]
        rfl
    have hLrest_eq : L_rest = rest_idx.map (fun j => liftPieceToG (L_H.get j)) := rfl
    rw [hLrest_eq, hrest_ec rest_idx,
      liftPieceToG_fst, liftPieceToG_snd, liftPieceToG_fst, liftPieceToG_snd, hQ3_ec v]
    rfl
  let ends6 : List W := [Q1.fst, Q1.snd, Q2.fst, Q2.snd, Q3.fst, Q3.snd]
  have hN_sub_ends6 : N ⊆ ends6.toFinset := by
    intro w hw
    have hwi := hall_N_in_I w hw
    rw [hI_eq] at hwi
    have hend := hidx_end w hw
    have hend_of_eq : ∀ k : Fin L_H.length, idx w = k → (L_H.get k).fst = w ∨ (L_H.get k).snd = w := by
      intro k hk; subst hk; exact hend
    simp only [Finset.mem_insert, Finset.mem_singleton] at hwi
    rw [List.mem_toFinset]
    simp only [ends6, List.mem_cons, List.not_mem_nil, or_false]
    rcases hwi with h1 | h2 | h3
    · rcases hend_of_eq j1 h1 with h | h
      · exact Or.inl h.symm
      · exact Or.inr (Or.inl h.symm)
    · rcases hend_of_eq j2 h2 with h | h
      · exact Or.inr (Or.inr (Or.inl h.symm))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h.symm)))
    · have he3 := hend_of_eq j3 h3
      have hq3 : w = Q3.fst ∨ w = Q3.snd := by
        have h1 := hQ3_ec w
        have h2 : w = (L_H.get j3).fst ∨ w = (L_H.get j3).snd := by
          rcases he3 with h | h
          · exact Or.inl h.symm
          · exact Or.inr h.symm
        change (if w = Q3.fst ∨ w = Q3.snd then 1 else 0) =
          (if w = (L_H.get j3).fst ∨ w = (L_H.get j3).snd then 1 else 0) at h1
        rw [if_pos h2] at h1; by_contra hn; rw [if_neg hn] at h1; omega
      rcases hq3 with h | h
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))
  have hends6_card : ends6.toFinset.card = 6 := by
    have hge := hN_card ▸ Finset.card_le_card hN_sub_ends6
    have hle : ends6.toFinset.card ≤ 6 := le_trans (List.toFinset_card_le ends6) (by simp [ends6])
    omega
  have hnd6 : ends6.Nodup := by
    have hlen6 : ends6.length = 6 := rfl
    have hded : ends6.dedup.length = ends6.length := by
      rw [← List.card_toFinset, hends6_card, hlen6]
    exact List.dedup_eq_self.mp (List.Sublist.eq_of_length (List.dedup_sublist ends6) hded)
  have hN_eq : N = {Q1.fst, Q1.snd, Q2.fst, Q2.snd, Q3.fst, Q3.snd} := by
    have heq := Finset.eq_of_subset_of_card_le hN_sub_ends6 (by rw [hends6_card, hN_card])
    rw [heq]; ext w; simp [ends6]
  have hR_eq : B₀ ∩ N = {Q1.fst, Q1.snd, Q2.fst, Q2.snd, Q3.fst} := by
    have hR_eq_sdiff : R = N.erase z := by
      ext w; constructor
      · intro hw
        exact Finset.mem_erase.mpr ⟨fun h => hz_notR (h ▸ hw), (Finset.mem_inter.mp hw).2⟩
      · intro hw
        have hwN := (Finset.mem_erase.mp hw).2
        have hwz := (Finset.mem_erase.mp hw).1
        by_contra hnot
        have : w ∈ N \ R := Finset.mem_sdiff.mpr ⟨hwN, hnot⟩
        rw [hz_eq, Finset.mem_singleton] at this; exact hwz this
    change R = _
    rw [hR_eq_sdiff, hN_eq, hQ3_snd]
    have hnd6' := hnd6; simp only [ends6, hQ3_snd, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd6'
    ext w; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hwz, rfl | rfl | rfl | rfl | rfl | rfl⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
      · exact absurd rfl hwz
    · rintro (rfl | rfl | rfl | rfl | rfl)
      · exact ⟨hnd6'.1.2.2.2.2, Or.inl rfl⟩
      · exact ⟨hnd6'.2.1.2.2.2, Or.inr (Or.inl rfl)⟩
      · exact ⟨hnd6'.2.2.1.2.2, Or.inr (Or.inr (Or.inl rfl))⟩
      · exact ⟨hnd6'.2.2.2.1.2, Or.inr (Or.inr (Or.inr (Or.inl rfl)))⟩
      · exact ⟨hnd6'.2.2.2.2.1, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))⟩
  obtain ⟨L₀, hclean₀, hhc₀⟩ := halfCleanAt_deg6_r5_K3_split hall_ev hy_notB0 hclean_H hhc_out
    Q1 Q2 Q3 L_rest hpd0 hu0 hy_av hec0 hnd6 hN_eq hR_eq (hQ3_snd.symm ▸ hz_notB0)
  have hpos_ev : ∀ v : W, Even (B.degree v) → ∃ w : W, B.Adj v w := fun v _ => by
    have hd2 := T2Card9G5.min_deg_ge_two_of_twoConnected h2c v
    rw [← SimpleGraph.card_neighborFinset_eq_degree] at hd2
    obtain ⟨w, hw⟩ := Finset.card_pos.mp (by omega : 0 < (B.neighborFinset v).card)
    exact ⟨w, (mem_neighborFinset B v w).mp hw⟩
  have ht_le2 : ∀ v : W, v ≠ y → t v ≤ 2 := fun v hvy => by rcases ht_noslack v hvy with h | h <;> omega
  obtain ⟨L, hdec, hec_y, hbound⟩ := clean_split_bound_pub hpos_ev hclean₀ y t ht_le2
  have hec_y_le2 : endCount L y ≤ 2 := by
    rw [hec_y]; rcases hclean₀.2.2 y (hall_ev y) with h | h <;> omega
  have her_card : (Finset.univ.erase y).card = Fintype.card W - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
  have hposW : 1 ≤ Fintype.card W := Fintype.card_pos_iff.mpr ⟨y⟩
  dsimp only [B₀] at hhc₀
  exact ⟨L, hdec, by omega, by omega⟩

/-- Branch C of `pTree_deg6_allEven_oddB0_le2_univ`: `r = 6, K = 3, b' = 1` is impossible! -/
private lemma pTree_deg6_r6_K3_contra {W : Type*} [Fintype W] [DecidableEq W]
    (B : SimpleGraph W) [DecidableRel B.Adj]
    (y : W) (u : W) (hdu_H : (deleteVertexEdges B y).degree u = 7)
    {L_H : List (PathPiece (deleteVertexEdges B y))}
    (hclean_H : IsCleanDecomp (deleteVertexEdges B y) L_H)
    (idx : W → Fin L_H.length)
    (hidx_eq : ∀ w ∈ B.neighborFinset y, ∀ j : Fin L_H.length,
      ((L_H.get j).fst = w ∨ (L_H.get j).snd = w) → j = idx w)
    (I : Finset (Fin L_H.length)) (hI_eq3 : I.card = 3)
    (hN_in_I : ∀ w ∈ B.neighborFinset y, idx w ∈ I)
    (B₀' : Finset W) (hB0'_sub_M : B₀' ⊆ (Finset.univ.erase y) \ B.neighborFinset y)
    (hM_card : ((Finset.univ.erase y) \ B.neighborFinset y).card = 2)
    (hB0'_eq1 : B₀'.card = 1)
    (hH_ev_B0' : ∀ w ∈ B₀', Even ((deleteVertexEdges B y).degree w))
    (hhc_out : 2 * (B₀' ∩ evenSupport (deleteVertexEdges B y) L_H).card ≤ B₀'.card) :
    False := by
  classical
  let H := deleteVertexEdges B y
  let N := B.neighborFinset y
  let M := (Finset.univ.erase y) \ N
  have hLH_ge4 : 4 ≤ L_H.length := by
    have hsum := sum_inc_eq_deg L_H hclean_H.1 u
    have hle2 : (L_H.map (fun P => (P.walk.edges.filter (fun e => decide (u ∈ e))).length)).sum ≤ 2 * L_H.length := by
      have haux : ∀ l : List (PathPiece H),
          (l.map (fun P => (P.walk.edges.filter (fun e => decide (u ∈ e))).length)).sum ≤ 2 * l.length := by
        intro l; induction l with
        | nil => simp
        | cons P tl ih =>
          simp only [List.map_cons, List.sum_cons, List.length_cons]
          have hP2 : (P.walk.edges.filter (fun e => decide (u ∈ e))).length ≤ 2 := by
            rw [piece_edge_count]; split_ifs <;> omega
          omega
      exact haux L_H
    omega
  obtain ⟨i4, _, hi4_not⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (s := I) (t := (Finset.univ : Finset (Fin L_H.length)))
    (by rw [Finset.card_univ, Fintype.card_fin, hI_eq3]; omega)
  let P4 := L_H.get i4
  let a := P4.fst
  let b := P4.snd
  have hab : a ≠ b := P4.ne_ends
  have hmem_M : ∀ x : W, (x = a ∨ x = b) → x ∈ M := by
    intro x hx
    have hxy : x ≠ y := by
      intro hxy
      have hy_av := not_mem_support_of_deleteVertexEdges P4
      rcases hx with h | h
      · exact hy_av (Eq.mp (congrArg (· ∈ P4.walk.support) (h.symm.trans hxy)) P4.walk.start_mem_support)
      · exact hy_av (Eq.mp (congrArg (· ∈ P4.walk.support) (h.symm.trans hxy)) P4.walk.end_mem_support)
    have hxN : x ∉ N := fun hN => by
      have heq := hidx_eq x hN i4 (by rcases hx with h | h; exact Or.inl h.symm; exact Or.inr h.symm)
      exact hi4_not (heq ▸ hN_in_I x hN)
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hxy, Finset.mem_univ _⟩, hxN⟩
  have hM_eq : M = {a, b} := by
    have hsub : ({a, b} : Finset W) ⊆ M := fun x hx => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx; exact hmem_M x hx
    exact (Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hab, hM_card])).symm
  obtain ⟨m, hm_B0'⟩ := Finset.card_pos.mp (by omega : 0 < B₀'.card)
  have hm_ab : m = a ∨ m = b := by
    have hmM : m ∈ M := hB0'_sub_M hm_B0'; rw [hM_eq] at hmM; simpa using hmM
  have hm_ec_pos : 0 < endCount L_H m := by
    rw [endCount, List.countP_pos_iff]
    exact ⟨P4, List.get_mem L_H i4, by rcases hm_ab with rfl | rfl <;> simp [a, b]⟩
  have hm_ev : Even (H.degree m) := hH_ev_B0' m hm_B0'
  have hm_ec2 : endCount L_H m = 2 := by
    rcases hclean_H.2.2 m hm_ev with h0 | h2 <;> omega
  have hm_es : m ∈ evenSupport H L_H := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm_ev, hm_ec2⟩
  have hpos : 0 < (B₀' ∩ evenSupport H L_H).card := Finset.card_pos.mpr ⟨m, Finset.mem_inter.mpr ⟨hm_B0', hm_es⟩⟩
  dsimp only [H] at hpos; omega

private lemma pTree_deg6_allEven_oddB0_le2_univ {W : Type*} [Fintype W] [DecidableEq W]
    (B : SimpleGraph W) [DecidableRel B.Adj]
    (h2c : IsTwoConnected B) (hcard : Fintype.card W = 9)
    (hall_ev : ∀ v : W, Even (B.degree v))
    (y : W) (hdy : B.degree y = 6)
    (t : W → ℕ) (ht_noslack : ∀ v : W, v ≠ y → t v = 0 ∨ t v = 1)
    (hB0_odd : Odd ((Finset.univ.erase y).filter (fun v => Even (B.degree v) ∧ t v = 0)).card)
    (hdeg_notB0 : ∀ v : W, v ∉ (Finset.univ.erase y).filter (fun v => Even (B.degree v) ∧ t v = 0) →
      B.degree v = 6)
    (u : W) (hdu : B.degree u = 8) :
    ∃ L : List (PathPiece B),
      IsPathListDecomp B L ∧
      (∑ v ∈ Finset.univ.erase y, Nat.dist (endCount L v) (t v)) + 1 ≤ Fintype.card W ∧
      endCount L y + ∑ v ∈ Finset.univ.erase y, Nat.dist (endCount L v) (t v) ≤ Fintype.card W + 1 := by
  classical
  let H := deleteVertexEdges B y
  let N := B.neighborFinset y
  let M := (Finset.univ.erase y) \ N
  let B₀ := (Finset.univ.erase y).filter (fun v => Even (B.degree v) ∧ t v = 0)
  let R := B₀ ∩ N
  let B₀' := B₀ \ N
  have hy_notB0 : y ∉ B₀ := fun h => (Finset.mem_erase.mp (Finset.mem_filter.mp h).1).1 rfl
  have hN_card : N.card = 6 := by simp [N, SimpleGraph.card_neighborFinset_eq_degree, hdy]
  have hN_sub : N ⊆ Finset.univ.erase y := fun w hw =>
    Finset.mem_erase.mpr ⟨(B.ne_of_adj ((mem_neighborFinset B y w).mp hw)).symm, Finset.mem_univ _⟩
  have hM_card : M.card = 2 := by
    have he8 : (Finset.univ.erase y).card = 8 := by rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hcard]
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hN_sub, he8, hN_card]
  have hR_eq_flt : R = N.filter (fun v => Even (B.degree v) ∧ t v = 0) := by
    ext v; simp only [R, B₀, Finset.mem_inter, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true]
    exact ⟨fun ⟨⟨_, h⟩, hN⟩ => ⟨hN, h⟩, fun ⟨hN, h⟩ => ⟨⟨(Finset.mem_erase.mp (hN_sub hN)).1, h⟩, hN⟩⟩
  have hB0'_eq_flt : B₀' = M.filter (fun v => Even (B.degree v) ∧ t v = 0) := by
    ext v; simp only [B₀', B₀, M, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true]
    tauto
  have hB0'_sub_M : B₀' ⊆ M := by rw [hB0'_eq_flt]; exact Finset.filter_subset _ _
  have hB0'_card_le : B₀'.card ≤ 2 := hM_card ▸ Finset.card_le_card hB0'_sub_M
  have hR_add_B0' : R.card + B₀'.card = B₀.card := Finset.card_inter_add_card_sdiff B₀ N
  have hu_adj : ∀ w : W, w ≠ u → B.Adj u w := by
    intro w hwu
    have hnb : B.neighborFinset u = Finset.univ.erase u := Finset.eq_of_subset_of_card_le
      (fun x hx => Finset.mem_erase.mpr ⟨(B.ne_of_adj ((mem_neighborFinset B u x).mp hx)).symm, Finset.mem_univ _⟩)
      (by rw [SimpleGraph.card_neighborFinset_eq_degree, hdu, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hcard])
    exact (mem_neighborFinset B u w).mp (hnb.symm ▸ Finset.mem_erase.mpr ⟨hwu, Finset.mem_univ _⟩)
  have hu_B0 : u ∈ B₀ := by
    by_contra hu_not
    have := hdeg_notB0 u hu_not; omega
  have hu_N : u ∈ N := (mem_neighborFinset B y u).mpr (hu_adj y (fun h => hy_notB0 (h ▸ hu_B0))).symm
  have hu_R : u ∈ R := Finset.mem_inter.mpr ⟨hu_B0, hu_N⟩
  have hR_pos : 1 ≤ R.card := Finset.card_pos.mpr ⟨u, hu_R⟩
  have hR_le6 : R.card ≤ 6 := hN_card ▸ Finset.card_le_card Finset.inter_subset_right
  have hH_deg_N : ∀ w ∈ N, H.degree w = B.degree w - 1 := fun w hw => by
    have h1 := deleteVertexEdges_degree_adj B ((mem_neighborFinset B y w).mp hw)
    dsimp only [H]; omega
  have hH_deg_out : ∀ w : W, w ≠ y → w ∉ N → H.degree w = B.degree w := fun w hwy hwN =>
    deleteVertexEdges_degree_not_adj B hwy (fun h => hwN ((mem_neighborFinset B y w).mpr h))
  have hH_odd_N : ∀ w ∈ N, Odd (H.degree w) := fun w hw => by
    rw [hH_deg_N w hw]
    have hpos : 1 ≤ B.degree w := by
      have : y ∈ B.neighborFinset w := (mem_neighborFinset B w y).mpr ((mem_neighborFinset B y w).mp hw).symm
      rw [← SimpleGraph.card_neighborFinset_eq_degree]; exact Finset.card_pos.mpr ⟨y, this⟩
    rcases hall_ev w with ⟨k, hk⟩; exact ⟨k - 1, by omega⟩
  have hH_ev_B0' : ∀ w ∈ B₀', Even (H.degree w) := fun w hw => by
    have hwM : w ∈ M := hB0'_sub_M hw
    rw [hH_deg_out w (Finset.mem_erase.mp (Finset.mem_sdiff.mp hwM).1).1 (Finset.mem_sdiff.mp hwM).2]
    exact hall_ev w
  obtain ⟨L_H, hclean_H, hhc_out⟩ := halfClean_del_y_card9 h2c hcard y B₀'
    (fun w hw hwy => hy_notB0 (hwy ▸ (Finset.mem_sdiff.mp hw).1)) hH_ev_B0'
  -- Unique endpoint index `idx w : Fin L_H.length` for every `w ∈ N`
  have hex_idx : ∀ w ∈ N, ∃ i : Fin L_H.length, (L_H[i]).fst = w ∨ (L_H[i]).snd = w := fun w hw => by
    have hec1 : endCount L_H w = 1 := hclean_H.2.1 w (hH_odd_N w hw)
    have hpos : 0 < L_H.countP (fun P => decide (w = P.fst ∨ w = P.snd)) := by
      change 0 < endCount L_H w; omega
    obtain ⟨P, hP, hPw⟩ := List.countP_pos_iff.mp hpos
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hP
    have hPw' : w = L_H[k].fst ∨ w = L_H[k].snd := by simpa using hPw
    exact ⟨⟨k, hk⟩, by rcases hPw' with h | h <;> simp [h]⟩
  have hidx_uniq : ∀ w ∈ N, ∀ i j : Fin L_H.length,
      ((L_H[i]).fst = w ∨ (L_H[i]).snd = w) → ((L_H[j]).fst = w ∨ (L_H[j]).snd = w) → i = j := by
    intro w hw i j hi hj
    by_contra hij
    have h2 : 2 ≤ endCount L_H w := by
      have hcp : endCount L_H w = ((List.finRange L_H.length).map (fun k : Fin L_H.length => L_H[k.1])).countP
          (fun P => decide (w = P.fst ∨ w = P.snd)) := by
        rw [endCount, List.map_getElem_finRange]
      rw [hcp, List.countP_map]
      have hnd2 : [i, j].Nodup := by simp [hij]
      have hcard_le : ([i, j].toFinset).card ≤ ((List.finRange L_H.length).filter
          ((fun P => decide (w = P.fst ∨ w = P.snd)) ∘ fun k : Fin L_H.length => L_H[k.1])).toFinset.card := by
        apply Finset.card_le_card; intro k hk
        rw [List.mem_toFinset] at hk ⊢
        rw [List.mem_filter]; refine ⟨List.mem_finRange k, ?_⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
        rcases hk with rfl | rfl
        · simp only [Function.comp, decide_eq_true_eq]
          rcases hi with h | h
          · exact Or.inl h.symm
          · exact Or.inr h.symm
        · simp only [Function.comp, decide_eq_true_eq]
          rcases hj with h | h
          · exact Or.inl h.symm
          · exact Or.inr h.symm
      rw [List.toFinset_card_of_nodup hnd2, List.toFinset_card_of_nodup ((List.nodup_finRange _).filter _)] at hcard_le
      rw [List.countP_eq_length_filter]; exact le_trans (by simp) hcard_le
    have hec1 : endCount L_H w = 1 := hclean_H.2.1 w (hH_odd_N w hw)
    omega
  have hLH_pos : 0 < L_H.length := by
    obtain ⟨i, _⟩ := hex_idx u hu_N; exact Fin.pos i
  let idx : W → Fin L_H.length := fun w =>
    if hw : w ∈ N then Classical.choose (hex_idx w hw) else ⟨0, hLH_pos⟩
  have hidx_end : ∀ w ∈ N, (L_H[idx w]).fst = w ∨ (L_H[idx w]).snd = w := fun w hw => by
    simp only [idx, dif_pos hw]; exact Classical.choose_spec (hex_idx w hw)
  have hidx_eq : ∀ w ∈ N, ∀ j : Fin L_H.length,
      ((L_H[j]).fst = w ∨ (L_H[j]).snd = w) → j = idx w := fun w hw j hj =>
    hidx_uniq w hw j (idx w) hj (hidx_end w hw)
  let I : Finset (Fin L_H.length) := R.image idx
  have hfib_le2 : ∀ j : Fin L_H.length, (R.filter (fun w => idx w = j)).card ≤ 2 := fun j => by
    have hsub : R.filter (fun w => idx w = j) ⊆ {(L_H[j]).fst, (L_H[j]).snd} := by
      intro w hw
      have hwR := (Finset.mem_filter.mp hw).1
      have hweq := (Finset.mem_filter.mp hw).2
      have hend : (L_H[j]).fst = w ∨ (L_H[j]).snd = w := hweq ▸ hidx_end w (Finset.mem_inter.mp hwR).2
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rcases hend with h1 | h2
      · exact Or.inl h1.symm
      · exact Or.inr h2.symm
    exact le_trans (Finset.card_le_card hsub) (Finset.card_le_two)
  have hR_le_2I : R.card ≤ 2 * I.card := by
    have hsum := Finset.card_eq_sum_card_fiberwise (f := idx) (s := R) (t := I)
      (fun w hw => Finset.mem_image_of_mem idx hw)
    calc R.card = ∑ j ∈ I, (R.filter (fun w => idx w = j)).card := hsum
      _ ≤ ∑ _j ∈ I, 2 := Finset.sum_le_sum (fun j _ => hfib_le2 j)
      _ = 2 * I.card := by simp [mul_comm]
  -- Helper: from any subset `J ⊆ I`, build an endpoint matching `ext` of length `J.card` in `R`
  have hmk_ext : ∀ J : Finset (Fin L_H.length), J ⊆ I →
      ∃ (R_ext : Finset W) (ext : List (W × Fin L_H.length)),
        R_ext ⊆ R ∧ R_ext.card = J.card ∧ ext.length = J.card ∧
        (ext.map Prod.fst).Nodup ∧ (ext.map Prod.snd).Nodup ∧
        (ext.map Prod.fst).toFinset = R_ext ∧ (ext.map Prod.snd).toFinset = J ∧
        (∀ p ∈ ext, (L_H[p.2]).fst = p.1 ∨ (L_H[p.2]).snd = p.1) := by
    intro J hJI
    have hex_rep : ∀ j ∈ J, ∃ w ∈ R, idx w = j := fun j hj => Finset.mem_image.mp (hJI hj)
    let rep : Fin L_H.length → W := fun j =>
      if hj : j ∈ J then Classical.choose (hex_rep j hj) else u
    have hrep_spec : ∀ j ∈ J, rep j ∈ R ∧ idx (rep j) = j := fun j hj => by
      simp only [rep, dif_pos hj]; exact Classical.choose_spec (hex_rep j hj)
    let ext : List (W × Fin L_H.length) := J.toList.map (fun j => (rep j, j))
    let R_ext : Finset W := (ext.map Prod.fst).toFinset
    have hnd_J : J.toList.Nodup := Finset.nodup_toList J
    have hmap_snd : ext.map Prod.snd = J.toList := by simp [ext, Function.comp_def]
    have hmap_fst : ext.map Prod.fst = J.toList.map rep := by simp [ext]
    have hnd_fst : (ext.map Prod.fst).Nodup := by
      rw [hmap_fst]
      exact hnd_J.map_on (fun a ha b hb hab => by
        rw [Finset.mem_toList] at ha hb
        rw [← (hrep_spec a ha).2, ← (hrep_spec b hb).2, hab])
    have hR_sub : R_ext ⊆ R := by
      intro w hw
      rw [List.mem_toFinset, hmap_fst, List.mem_map] at hw
      rcases hw with ⟨j, hj, rfl⟩
      exact (hrep_spec j (Finset.mem_toList.mp hj)).1
    refine ⟨R_ext, ext, hR_sub, ?_, ?_, hnd_fst, ?_, rfl, ?_, ?_⟩
    · rw [List.toFinset_card_of_nodup hnd_fst, List.length_map, List.length_map, Finset.length_toList]
    · simp [ext]
    · rw [hmap_snd]; exact hnd_J
    · rw [hmap_snd]; ext j; simp
    · intro p hp
      rcases List.mem_map.mp hp with ⟨j, hj, rfl⟩
      have hj' := Finset.mem_toList.mp hj
      have hs := hrep_spec j hj'
      have h1 : ∀ k : Fin L_H.length, k = idx (rep j) → (L_H.get k).fst = rep j ∨ (L_H.get k).snd = rep j := by
        intro k hk; subst hk; exact hidx_end (rep j) (Finset.mem_inter.mp hs.1).2
      exact h1 j hs.2.symm
  have hQ0_empty : N.filter (fun v => Odd (B.degree v) ∧ t v = 0) = ∅ := by
    ext v; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
    intro _ hodd; exact absurd (hall_ev v) (Nat.not_even_iff_odd.mpr hodd)
  have ht_ev : ∀ v : W, v ≠ y → Even (B.degree v) → t v = 0 ∨ t v = 1 := fun v hvy _ => ht_noslack v hvy
  have ht_odd : ∀ v : W, v ≠ y → Odd (B.degree v) → t v = 0 ∨ t v = 2 := fun v _ hodd =>
    absurd (hall_ev v) (Nat.not_even_iff_odd.mpr hodd)
  have hhc_out' : 2 * (B₀' ∩ evenSupport H L_H).card ≤ B₀'.card := hhc_out
  -- Branch A: `R.card ≤ 4` or `4 ≤ I.card` → immediate `del_y_zero_cont_ptree`!
  by_cases hA : R.card ≤ 4 ∨ 4 ≤ I.card
  · let e : ℕ := if R.card ≤ 4 then (R.card + 1) / 2 else 4
    have he_le : e ≤ I.card := by
      dsimp only [e]; split_ifs with h1 <;> omega
    obtain ⟨J, hJI, hJcard⟩ := Finset.exists_subset_card_eq he_le
    obtain ⟨R_ext, ext, hR_sub, hRext_card, hext_len, hnd_v, hnd_i, hset_v, _, hend⟩ := hmk_ext J hJI
    have hset_eq : (ext.map Prod.fst).toFinset = R_ext ∪
        (N.filter (fun v => Odd (B.degree v) ∧ t v = 0) ∩ evenSupport H L_H) := by
      rw [hQ0_empty]; simpa using hset_v
    have hR_sub' : R_ext ⊆ N.filter (fun v => Even (B.degree v) ∧ t v = 0) := hR_eq_flt ▸ hR_sub
    have hphi_le : (N.filter (fun v => Even (B.degree v) ∧ t v = 0)).card +
        2 * (M.filter (fun v => Even (B.degree v) ∧ t v = 0) ∩ evenSupport H L_H).card ≤
        2 * R_ext.card + (M.filter (fun v => Even (B.degree v) ∧ t v = 0)).card := by
      rw [← hR_eq_flt, ← hB0'_eq_flt, hRext_card, hJcard]; dsimp only [e]; split_ifs at * <;> omega
    have hsum_le : (N.filter (fun v => Even (B.degree v) ∧ t v = 0)).card +
        2 * (M.filter (fun v => Even (B.degree v) ∧ t v = 0) ∩ evenSupport H L_H).card +
        ext.length + (B.degree y - ext.length) % 2 ≤
        2 + 2 * R_ext.card + (M.filter (fun v => Even (B.degree v) ∧ t v = 0)).card := by
      rw [← hR_eq_flt, ← hB0'_eq_flt, hRext_card, hext_len, hJcard, hdy]
      dsimp only [e]; split_ifs at * <;> omega
    exact del_y_zero_cont_ptree hcard y t ht_ev ht_odd hclean_H hR_sub' ext hnd_v hnd_i
      hset_eq hend hphi_le hsum_le
  · push Not at hA
    have hI_eq3 : I.card = 3 := by omega
    have hR_56 : R.card = 5 ∨ R.card = 6 := by omega
    rcases hR_56 with hR5 | hR6
    · -- Branch B: `R.card = 5, I.card = 3`
      have hNR_card : (N \ R).card = 1 := by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr Finset.inter_subset_right, hN_card, hR5]
      obtain ⟨z, hz_eq⟩ := Finset.card_eq_one.mp hNR_card
      have hz_mem : z ∈ N \ R := hz_eq ▸ Finset.mem_singleton_self z
      have hz_N : z ∈ N := (Finset.mem_sdiff.mp hz_mem).1
      have hz_notR : z ∉ R := (Finset.mem_sdiff.mp hz_mem).2
      have hz_notB0 : z ∉ B₀ := fun h => hz_notR (Finset.mem_inter.mpr ⟨h, hz_N⟩)
      have hdz_B : B.degree z = 6 := hdeg_notB0 z hz_notB0
      have hdz_H : H.degree z = 5 := by rw [hH_deg_N z hz_N, hdz_B]
      by_cases hzI : idx z ∉ I
      · obtain ⟨R_ext, ext, hR_sub, hRext_card, hext_len, hnd_v, hnd_i, hset_v, hset_i, hend⟩ :=
          hmk_ext I (Finset.Subset.refl I)
        exact pTree_deg6_r5_K3_notI B hcard hall_ev y hdy t ht_noslack hclean_H hhc_out idx hidx_eq
          z hz_N hz_notR hdz_H hR5 I hzI R_ext ext hR_sub (hI_eq3 ▸ hRext_card) (hI_eq3 ▸ hext_len)
          hnd_v hnd_i hset_v hset_i hend
      · push Not at hzI
        exact pTree_deg6_r5_K3_inI B h2c hall_ev y hdy t ht_noslack hclean_H hhc_out idx hidx_end
          z hz_eq hz_N hz_notB0 hI_eq3 hzI
    · -- Branch C: `R.card = 6, I.card = 3` → IMPOSSIBLE (`b' = 1`, `L_H.length ≥ 4`, 4th path hits `M` → `s_H ≥ 1`!)
      exfalso
      have hB0'_eq1 : B₀'.card = 1 := by
        rcases hB0_odd with ⟨k, hk⟩
        have hB0_eq : B₀.card = 2 * k + 1 := hk
        omega
      have hR_eq_N : R = N := Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by rw [hR6, hN_card])
      exact pTree_deg6_r6_K3_contra B y u (by change H.degree u = 7; rw [hH_deg_N u hu_N, hdu]) hclean_H idx
        (fun w hw j hj => hidx_eq w hw j hj) I hI_eq3
        (fun w hw => Finset.mem_image_of_mem idx (hR_eq_N ▸ hw))
        B₀' hB0'_sub_M hM_card hB0'_eq1 hH_ev_B0' hhc_out

/- ## 4. Main Theorem: Unconditional `PTree B` for ALL 2-Connected All-Even `|V(B)| = 9` Blocks -/

/-- **MAIN THEOREM (`pTree_of_allEven_card_nine`):**
Every 2-connected all-even `9`-vertex graph `B` (ALL `Δ ∈ {2, 4, 6, 8}`) satisfies `PTree B`! -/
theorem pTree_of_allEven_card_nine {W : Type*} [Fintype W] [DecidableEq W]
    (B : SimpleGraph W) [DecidableRel B.Adj]
    (h2c : IsTwoConnected B) (hcard : Fintype.card W = 9)
    (hall_ev : ∀ v : W, Even (B.degree v)) :
    PTree B := by
  classical
  intro y t ht
  let B₀ : Finset W := (Finset.univ.erase y).filter (fun v => Even (B.degree v) ∧ t v = 0)
  have hB0_ev : ∀ w ∈ B₀, Even (B.degree w) := fun w _ => hall_ev w
  have hy_notB0 : y ∉ B₀ := fun h => (Finset.mem_erase.mp (Finset.mem_filter.mp h).1).1 rfl
  have hpos_ev : ∀ v : W, Even (B.degree v) → ∃ u : W, B.Adj v u := fun v _ => by
    have hd2 := T2Card9G5.min_deg_ge_two_of_twoConnected h2c v
    rw [← SimpleGraph.card_neighborFinset_eq_degree] at hd2
    obtain ⟨u, hu⟩ := Finset.card_pos.mp (by omega : 0 < (B.neighborFinset v).card)
    exact ⟨u, (mem_neighborFinset B v u).mp hu⟩
  have hptree_of_hc : (∃ L₀ : List (PathPiece B), IsCleanDecomp B L₀ ∧
      2 * (B₀ ∩ evenSupport B L₀).card ≤ B₀.card) →
      ∃ L : List (PathPiece B),
        IsPathListDecomp B L ∧
        (∑ v ∈ Finset.univ.erase y, Nat.dist (endCount L v) (t v)) + 1 ≤ Fintype.card W ∧
        endCount L y + ∑ v ∈ Finset.univ.erase y, Nat.dist (endCount L v) (t v) ≤ Fintype.card W + 1 := by
    rintro ⟨L₀, hclean₀, hhc₀⟩
    obtain ⟨L, hdec, hec_y, hbound⟩ := clean_split_bound_pub hpos_ev hclean₀ y t ht
    have hec_y_le2 : endCount L y ≤ 2 := by
      rw [hec_y]; rcases hclean₀.2.2 y (hall_ev y) with h | h <;> omega
    have her_card : (Finset.univ.erase y).card = Fintype.card W - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
    dsimp only [B₀] at hhc₀
    exact ⟨L, hdec, by omega, by omega⟩
  have hdeg_vals : ∀ v : W, B.degree v = 2 ∨ B.degree v = 4 ∨ B.degree v = 6 ∨ B.degree v = 8 := fun v => by
    have hge2 := T2Card9G5.min_deg_ge_two_of_twoConnected h2c v
    have hlt9 : B.degree v < 9 := hcard ▸ B.degree_lt_card_verts v
    rcases hall_ev v with ⟨k, hk⟩; omega
  -- Branch 1: `∃ v ∉ B₀, B.degree v = 2`
  by_cases h2 : ∃ v : W, v ∉ B₀ ∧ B.degree v = 2
  · obtain ⟨v, hv_not, hdv⟩ := h2
    exact hptree_of_hc (T2Card8AllEvenBase.halfCleanAt_deg2_allEven_notB0 hdv
      (fun w _ => hall_ev w) hB0_ev hv_not (halfClean_induce_erase_of_twoConnected_card9 h2c hcard v))
  -- Branch 2: `∃ v ∉ B₀, B.degree v = 4`
  · by_cases h4 : ∃ v : W, v ∉ B₀ ∧ B.degree v = 4
    · obtain ⟨v, hv_not, hdv⟩ := h4
      have hk4 : ((B.neighborFinset v).filter (fun w => Even (B.degree w))).card = 4 := by
        rw [Finset.filter_true_of_mem (fun w _ => hall_ev w), SimpleGraph.card_neighborFinset_eq_degree, hdv]
      exact hptree_of_hc (C4FullPTreeCard7.halfCleanAt_deg4_zero_cont hdv hB0_ev
        (Or.inr hk4) (Or.inl hv_not) (halfClean_induce_erase_of_twoConnected_card9 h2c hcard v))
    -- Branch 3: `∃ u ∉ B₀, B.degree u = 8`
    · let U : Finset W := Finset.univ.filter (fun v => B.degree v = 8)
      by_cases h8 : ∃ u : W, u ∉ B₀ ∧ B.degree u = 8
      · obtain ⟨u₁, hu1_not, hdu1⟩ := h8
        by_cases hU3 : 3 ≤ U.card
        · have hU_er : 2 ≤ (U.erase u₁).card := by
            have hu1U : u₁ ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdu1⟩
            rw [Finset.card_erase_of_mem hu1U]; omega
          obtain ⟨S2, hS2sub, hS2card⟩ := Finset.exists_subset_card_eq hU_er
          obtain ⟨u₂, u₃, h23, hS2eq⟩ := Finset.card_eq_two.mp hS2card
          have hu2m := Finset.mem_erase.mp (hS2sub (hS2eq ▸ Finset.mem_insert_self u₂ {u₃}))
          have hu3m := Finset.mem_erase.mp (hS2sub (hS2eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self u₃)))
          exact hptree_of_hc (halfCleanAt_of_three_univ_one_notB0 hcard hall_ev
            hu2m.1.symm hu3m.1.symm h23 hdu1 (Finset.mem_filter.mp hu2m.2).2 (Finset.mem_filter.mp hu3m.2).2
            B₀ hu1_not)
        · have hle2 : ∀ a b : W, a ≠ u₁ → b ≠ u₁ → a ≠ b → B.degree a ≤ 6 ∨ B.degree b ≤ 6 := by
            intro a b hau hbu hab
            by_contra hgt; push Not at hgt
            have ha8 : B.degree a = 8 := by rcases hdeg_vals a with h | h | h | h <;> omega
            have hb8 : B.degree b = 8 := by rcases hdeg_vals b with h | h | h | h <;> omega
            have hsub : ({u₁, a, b} : Finset W) ⊆ U := by
              intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with rfl | rfl | rfl <;> exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ‹_›⟩
            have h3 : ({u₁, a, b} : Finset W).card = 3 := by
              rw [Finset.card_insert_of_notMem (by simp [hau.symm, hbu.symm]), Finset.card_pair hab]
            have := Finset.card_le_card hsub; omega
          exact hptree_of_hc (halfCleanAt_of_univ_notB0_le2_univ hcard hall_ev hdu1 hle2 B₀ hu1_not)
      -- Branch 4: `∀ v ∉ B₀, B.degree v = 6`
      · have hdeg_notB0 : ∀ v : W, v ∉ B₀ → B.degree v = 6 := by
          intro v hv
          rcases hdeg_vals v with hd | hd | hd | hd
          · exact absurd ⟨v, hv, hd⟩ h2
          · exact absurd ⟨v, hv, hd⟩ h4
          · exact hd
          · exact absurd ⟨v, hv, hd⟩ h8
        have hdy : B.degree y = 6 := hdeg_notB0 y hy_notB0
        by_cases hΔ6 : ∀ w : W, B.degree w ≤ 6
        · exact hptree_of_hc (C3H2BookProofs7And8.halfClean_deg6_allEven_notB0_of_induce hΔ6 hdy
            (fun u _ => hall_ev u) hB0_ev hy_notB0 (halfClean_induce_erase_of_twoConnected_card9 h2c hcard y))
        · push Not at hΔ6
          obtain ⟨u, hdu_gt6⟩ := hΔ6
          have hdu : B.degree u = 8 := by rcases hdeg_vals u with h | h | h | h <;> omega
          have hU_sub_B0 : U ⊆ B₀ := fun v hv => by
            by_contra hv_not; have h6 := hdeg_notB0 v hv_not
            have h8' := (Finset.mem_filter.mp hv).2; omega
          by_cases hU3 : 3 ≤ U.card
          · obtain ⟨S3, hS3sub, hS3card⟩ := Finset.exists_subset_card_eq hU3
            obtain ⟨u₁, u₂, u₃, h12, h13, h23, hS3eq⟩ := Finset.card_eq_three.mp hS3card
            have hu1U : u₁ ∈ U := hS3sub (hS3eq ▸ by simp)
            have hu2U : u₂ ∈ U := hS3sub (hS3eq ▸ by simp)
            have hu3U : u₃ ∈ U := hS3sub (hS3eq ▸ by simp)
            exact hptree_of_hc (halfCleanAt_of_three_univ_all_in_B0 hcard hall_ev h12 h13 h23
              (Finset.mem_filter.mp hu1U).2 (Finset.mem_filter.mp hu2U).2 (Finset.mem_filter.mp hu3U).2
              (hU_sub_B0 hu1U) (hU_sub_B0 hu2U) (hU_sub_B0 hu3U) hy_notB0)
          · have hle2 : ∀ a b : W, a ≠ u → b ≠ u → a ≠ b → B.degree a ≤ 6 ∨ B.degree b ≤ 6 := by
              intro a b hau hbu hab
              by_contra hgt; push Not at hgt
              have ha8 : B.degree a = 8 := by rcases hdeg_vals a with h | h | h | h <;> omega
              have hb8 : B.degree b = 8 := by rcases hdeg_vals b with h | h | h | h <;> omega
              have hsub : ({u, a, b} : Finset W) ⊆ U := by
                intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
                rcases hx with rfl | rfl | rfl <;> exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ‹_›⟩
              have h3 : ({u, a, b} : Finset W).card = 3 := by
                rw [Finset.card_insert_of_notMem (by simp [hau.symm, hbu.symm]), Finset.card_pair hab]
              have := Finset.card_le_card hsub; omega
            have hu_B0 : u ∈ B₀ := hU_sub_B0 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdu⟩)
            by_cases hev_or_slack : Even B₀.card ∨ ∃ v₀ ∈ Finset.univ.erase y, t v₀ = 2
            · obtain ⟨L₀, hclean₀, hhc_er⟩ := halfCleanAt_of_univ_notB0_le2_univ hcard hall_ev hdu hle2
                (B₀.erase u) (Finset.notMem_erase u B₀)
              have hcard_er : (B₀.erase u).card = B₀.card - 1 := Finset.card_erase_of_mem hu_B0
              have hcard_inter : (B₀ ∩ evenSupport B L₀).card ≤ ((B₀.erase u) ∩ evenSupport B L₀).card + 1 := by
                have hsub : B₀ ∩ evenSupport B L₀ ⊆ insert u ((B₀.erase u) ∩ evenSupport B L₀) := by
                  intro x hx
                  by_cases hxu : x = u
                  · exact hxu ▸ Finset.mem_insert_self _ _
                  · exact Finset.mem_insert_of_mem (Finset.mem_inter.mpr
                      ⟨Finset.mem_erase.mpr ⟨hxu, (Finset.mem_inter.mp hx).1⟩, (Finset.mem_inter.mp hx).2⟩)
                exact le_trans (Finset.card_le_card hsub) (Finset.card_insert_le _ _)
              have hB0_pos : 1 ≤ B₀.card := Finset.card_pos.mpr ⟨u, hu_B0⟩
              rcases hev_or_slack with ⟨k, hk⟩ | ⟨v₀, hv₀, htv0⟩
              · exact hptree_of_hc ⟨L₀, hclean₀, by omega⟩
              · obtain ⟨L, hdec, hec_y, hbound⟩ := clean_split_bound_with_slack hpos_ev hclean₀ y t ht
                  v₀ hv₀ (Or.inl ⟨hall_ev v₀, htv0⟩)
                have hec_y_le2 : endCount L y ≤ 2 := by
                  rw [hec_y]; rcases hclean₀.2.2 y (hall_ev y) with h | h <;> omega
                have her_card : (Finset.univ.erase y).card = Fintype.card W - 1 := by
                  rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
                have hhc_s : 2 * (B₀ ∩ evenSupport B L₀).card ≤ B₀.card + 1 := by omega
                dsimp only [B₀] at hhc_s
                exact ⟨L, hdec, by omega, by omega⟩
            · push Not at hev_or_slack
              have hB0_odd : Odd B₀.card := Nat.not_even_iff_odd.mp hev_or_slack.1
              have ht_noslack : ∀ v : W, v ≠ y → t v = 0 ∨ t v = 1 := fun v hvy => by
                have hle2 := ht v hvy
                have hne2 := hev_or_slack.2 v (Finset.mem_erase.mpr ⟨hvy, Finset.mem_univ _⟩)
                omega
              exact pTree_deg6_allEven_oddB0_le2_univ B h2c hcard hall_ev y hdy t ht_noslack
                hB0_odd hdeg_notB0 u hdu

end Erdos583.T2Card9AllEven
