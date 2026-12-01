import T2Card7PTree
import C2H2DenseBase

/-!
# Extended H2/Small-Block Reduction Base (`T2Card8AllEvenBase`):
Universal `insert_vertex_two_cont`, `halfCleanAt_deg2_allEven_notB0`, and the 8 Explicit
4-Path Decompositions for All-Even `|V| = 8` Graphs with `5 ≤ |S₆| ≤ 7`.

All proofs have zero `sorry`, zero `native_decide`, and depend strictly on
`[propext, Classical.choice, Quot.sound]`.
-/

namespace Erdos583.T2Card8AllEvenBase

open SimpleGraph
open Erdos583.C5BlockReduction
open Erdos583.C5CleanPair
open Erdos583.C5ForestCleanPair
open Erdos583.C5HalfCleanCore
open Erdos583.C5TriFreeCactusPTree
open Erdos583.C3H2BookProofs7And8
open Erdos583.C4FullPTreeCard7
open Erdos583.T2Card7PTree

/- ## 1. Universal 2-Continuation Vertex Insertion (`insert_vertex_two_cont` — ALL `Δ`!) -/

private lemma mem_edgeUnion_of_mem' {V : Type*} {G : SimpleGraph V}
    {L : List (PathPiece G)} {P : PathPiece G} (hP : P ∈ L)
    {e : Sym2 V} (he : e ∈ P.walk.toSubgraph.edgeSet) : e ∈ edgeUnion L :=
  Set.mem_iUnion₂.mpr ⟨P, hP, he⟩

private lemma extendPieceAt_congr' {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {P : PathPiece G} {w₁ w₂ v : V} (heq : w₁ = w₂)
    (hw₁ : P.fst = w₁ ∨ P.snd = w₁) (hw₂ : P.fst = w₂ ∨ P.snd = w₂)
    (hv : v ∉ P.walk.support) (h1 : G.Adj w₁ v) (h2 : G.Adj w₂ v) :
    extendPieceAt P hw₁ hv h1 = extendPieceAt P hw₂ hv h2 := by
  subst heq; rfl

private lemma edgeUnion_eq_of_delete_union' {V : Type*} {G : SimpleGraph V} {v : V}
    {L_ext L_rem : List (PathPiece G)} {usedVerts rest : List V}
    (hu_ext : edgeUnion L_ext = (deleteVertexEdges G v).edgeSet ∪ {e | ∃ w ∈ usedVerts, e = s(v, w)})
    (hu_rem : edgeUnion L_rem = {e | ∃ w ∈ rest, e = s(v, w)})
    (hused_adj : ∀ w ∈ usedVerts, G.Adj v w)
    (hrest_adj : ∀ w ∈ rest, G.Adj v w)
    (hcover : ∀ w : V, G.Adj v w → w ∈ usedVerts ∨ w ∈ rest) :
    edgeUnion (L_ext ++ L_rem) = G.edgeSet := by
  ext e
  rw [edgeUnion_append, Set.mem_union, hu_ext, hu_rem]
  induction e using Sym2.ind with
  | _ a b =>
    simp only [Set.mem_union, SimpleGraph.mem_edgeSet, Set.mem_ofPred_eq]
    constructor
    · rintro ((heH | ⟨w, hw, hsym⟩) | ⟨w, hw, hsym⟩)
      · exact (deleteVertexEdges_adj.mp heH).1
      · rw [Sym2.eq_iff] at hsym
        rcases hsym with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · rw [ha, hb]; exact hused_adj w hw
        · rw [ha, hb]; exact (hused_adj w hw).symm
      · rw [Sym2.eq_iff] at hsym
        rcases hsym with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · rw [ha, hb]; exact hrest_adj w hw
        · rw [ha, hb]; exact (hrest_adj w hw).symm
    · intro hab
      by_cases ha : a = v
      · subst ha
        rcases hcover b hab with h1 | h2
        · exact Or.inl (Or.inr ⟨b, h1, rfl⟩)
        · exact Or.inr ⟨b, h2, rfl⟩
      · by_cases hb : b = v
        · subst hb
          rcases hcover a hab.symm with h1 | h2
          · exact Or.inl (Or.inr ⟨a, h1, Sym2.eq_swap⟩)
          · exact Or.inr ⟨a, h2, Sym2.eq_swap⟩
        · exact Or.inl (Or.inl (deleteVertexEdges_adj.mpr ⟨hab, ha, hb⟩))

private lemma eq_of_nodup_map_fst {α β : Type*} {l : List (α × β)}
    (hnd : (l.map Prod.fst).Nodup) {a b : α × β} (ha : a ∈ l) (hb : b ∈ l)
    (heq : a.1 = b.1) : a = b := by
  rw [List.nodup_iff_injective_getElem] at hnd
  obtain ⟨ia, hia, ha'⟩ := List.getElem_of_mem ha
  obtain ⟨ib, hib, hb'⟩ := List.getElem_of_mem hb
  have h1 : (l.map Prod.fst)[ia]'(by simpa using hia) = (l.map Prod.fst)[ib]'(by simpa using hib) := by
    rw [List.getElem_map, List.getElem_map, ha', hb']; exact heq
  have hi : ia = ib := Fin.mk.inj (@hnd ⟨ia, by simpa using hia⟩ ⟨ib, by simpa using hib⟩ h1)
  rw [← ha', ← hb']; congr 1

private lemma eq_of_nodup_map_snd {α β : Type*} {l : List (α × β)}
    (hnd : (l.map Prod.snd).Nodup) {a b : α × β} (ha : a ∈ l) (hb : b ∈ l)
    (heq : a.2 = b.2) : a = b := by
  rw [List.nodup_iff_injective_getElem] at hnd
  obtain ⟨ia, hia, ha'⟩ := List.getElem_of_mem ha
  obtain ⟨ib, hib, hb'⟩ := List.getElem_of_mem hb
  have h1 : (l.map Prod.snd)[ia]'(by simpa using hia) = (l.map Prod.snd)[ib]'(by simpa using hib) := by
    rw [List.getElem_map, List.getElem_map, ha', hb']; exact heq
  have hi : ia = ib := Fin.mk.inj (@hnd ⟨ia, by simpa using hia⟩ ⟨ib, by simpa using hib⟩ h1)
  rw [← ha', ← hb']; congr 1

private noncomputable def modPiece2 {V : Type*} [DecidableEq V]
    {G : SimpleGraph V}
    (v : V) (L_H : List (PathPiece (deleteVertexEdges G v)))
    (w₀ w₁ : V) (i₀ i₁ : Fin L_H.length)
    (ext_rest : List (V × Fin L_H.length))
    (x₀ x₁ : V)
    (hadj_w0 : G.Adj v w₀) (hadj_w1 : G.Adj v w₁)
    (hadj_x0 : G.Adj v x₀) (hadj_x1 : G.Adj v x₁)
    (hadj_rest : ∀ p ∈ ext_rest, G.Adj v p.1)
    (hend_w0 : (L_H[i₀]).fst = w₀ ∨ (L_H[i₀]).snd = w₀)
    (hend_w1 : (L_H[i₁]).fst = w₁ ∨ (L_H[i₁]).snd = w₁)
    (hend_rest : ∀ p ∈ ext_rest, (L_H[p.2]).fst = p.1 ∨ (L_H[p.2]).snd = p.1)
    (hx0_not_supp : x₀ ∉ (L_H[i₀]).walk.support)
    (hx1_not_supp : x₁ ∉ (L_H[i₁]).walk.support)
    (i : Fin L_H.length) : PathPiece G :=
  if i = i₀ then
    extendPieceTwo (liftPieceToG (L_H[i₀]))
      (by simpa [liftPieceToG_fst, liftPieceToG_snd] using hend_w0)
      (liftPieceToG_v_not_mem (L_H[i₀]))
      (by simpa [liftPieceToG_mem_support] using hx0_not_supp)
      hadj_w0.symm hadj_x0
  else if i = i₁ then
    extendPieceTwo (liftPieceToG (L_H[i₁]))
      (by simpa [liftPieceToG_fst, liftPieceToG_snd] using hend_w1)
      (liftPieceToG_v_not_mem (L_H[i₁]))
      (by simpa [liftPieceToG_mem_support] using hx1_not_supp)
      hadj_w1.symm hadj_x1
  else if h : ∃ p ∈ ext_rest, p.2 = i then
    let p := Classical.choose h
    have hp := Classical.choose_spec h
    extendPieceAt (liftPieceToG (L_H[i]))
      (by
        have h1 := hend_rest p hp.1
        have h2 : L_H[i] = L_H[p.2] := by congr 1; exact hp.2.symm
        rw [liftPieceToG_fst, liftPieceToG_snd, h2]; exact h1)
      (liftPieceToG_v_not_mem (L_H[i])) (hadj_rest p hp.1).symm
  else liftPieceToG (L_H[i])

private lemma modPiece2_i0 {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (v : V) (L_H : List (PathPiece (deleteVertexEdges G v)))
    (w₀ w₁ : V) (i₀ i₁ : Fin L_H.length) (ext_rest : List (V × Fin L_H.length)) (x₀ x₁ : V)
    (hadj_w0 : G.Adj v w₀) (hadj_w1 : G.Adj v w₁) (hadj_x0 : G.Adj v x₀) (hadj_x1 : G.Adj v x₁)
    (hadj_rest : ∀ p ∈ ext_rest, G.Adj v p.1)
    (hend_w0 : (L_H[i₀]).fst = w₀ ∨ (L_H[i₀]).snd = w₀)
    (hend_w1 : (L_H[i₁]).fst = w₁ ∨ (L_H[i₁]).snd = w₁)
    (hend_rest : ∀ p ∈ ext_rest, (L_H[p.2]).fst = p.1 ∨ (L_H[p.2]).snd = p.1)
    (hx0_not_supp : x₀ ∉ (L_H[i₀]).walk.support) (hx1_not_supp : x₁ ∉ (L_H[i₁]).walk.support) :
    modPiece2 v L_H w₀ w₁ i₀ i₁ ext_rest x₀ x₁ hadj_w0 hadj_w1 hadj_x0 hadj_x1 hadj_rest
      hend_w0 hend_w1 hend_rest hx0_not_supp hx1_not_supp i₀ =
    extendPieceTwo (liftPieceToG (L_H[i₀]))
      (by simpa [liftPieceToG_fst, liftPieceToG_snd] using hend_w0)
      (liftPieceToG_v_not_mem (L_H[i₀]))
      (by simpa [liftPieceToG_mem_support] using hx0_not_supp)
      hadj_w0.symm hadj_x0 := by
  simp [modPiece2]

private lemma modPiece2_i1 {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (v : V) (L_H : List (PathPiece (deleteVertexEdges G v)))
    (w₀ w₁ : V) (i₀ i₁ : Fin L_H.length) (ext_rest : List (V × Fin L_H.length)) (x₀ x₁ : V)
    (hi01 : i₀ ≠ i₁)
    (hadj_w0 : G.Adj v w₀) (hadj_w1 : G.Adj v w₁) (hadj_x0 : G.Adj v x₀) (hadj_x1 : G.Adj v x₁)
    (hadj_rest : ∀ p ∈ ext_rest, G.Adj v p.1)
    (hend_w0 : (L_H[i₀]).fst = w₀ ∨ (L_H[i₀]).snd = w₀)
    (hend_w1 : (L_H[i₁]).fst = w₁ ∨ (L_H[i₁]).snd = w₁)
    (hend_rest : ∀ p ∈ ext_rest, (L_H[p.2]).fst = p.1 ∨ (L_H[p.2]).snd = p.1)
    (hx0_not_supp : x₀ ∉ (L_H[i₀]).walk.support) (hx1_not_supp : x₁ ∉ (L_H[i₁]).walk.support) :
    modPiece2 v L_H w₀ w₁ i₀ i₁ ext_rest x₀ x₁ hadj_w0 hadj_w1 hadj_x0 hadj_x1 hadj_rest
      hend_w0 hend_w1 hend_rest hx0_not_supp hx1_not_supp i₁ =
    extendPieceTwo (liftPieceToG (L_H[i₁]))
      (by simpa [liftPieceToG_fst, liftPieceToG_snd] using hend_w1)
      (liftPieceToG_v_not_mem (L_H[i₁]))
      (by simpa [liftPieceToG_mem_support] using hx1_not_supp)
      hadj_w1.symm hadj_x1 := by
  simp [modPiece2, hi01.symm]

private lemma modPiece2_some {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (v : V) (L_H : List (PathPiece (deleteVertexEdges G v)))
    (w₀ w₁ : V) (i₀ i₁ : Fin L_H.length) (ext_rest : List (V × Fin L_H.length)) (x₀ x₁ : V)
    (hnd_i : (i₀ :: i₁ :: ext_rest.map Prod.snd).Nodup)
    (hadj_w0 : G.Adj v w₀) (hadj_w1 : G.Adj v w₁) (hadj_x0 : G.Adj v x₀) (hadj_x1 : G.Adj v x₁)
    (hadj_rest : ∀ p ∈ ext_rest, G.Adj v p.1)
    (hend_w0 : (L_H[i₀]).fst = w₀ ∨ (L_H[i₀]).snd = w₀)
    (hend_w1 : (L_H[i₁]).fst = w₁ ∨ (L_H[i₁]).snd = w₁)
    (hend_rest : ∀ p ∈ ext_rest, (L_H[p.2]).fst = p.1 ∨ (L_H[p.2]).snd = p.1)
    (hx0_not_supp : x₀ ∉ (L_H[i₀]).walk.support) (hx1_not_supp : x₁ ∉ (L_H[i₁]).walk.support)
    (p : V × Fin L_H.length) (hp : p ∈ ext_rest) :
    ∃ (hw : (liftPieceToG (L_H[p.2])).fst = p.1 ∨ (liftPieceToG (L_H[p.2])).snd = p.1)
      (hv' : v ∉ (liftPieceToG (L_H[p.2])).walk.support)
      (hwv : G.Adj p.1 v),
    modPiece2 v L_H w₀ w₁ i₀ i₁ ext_rest x₀ x₁ hadj_w0 hadj_w1 hadj_x0 hadj_x1 hadj_rest
      hend_w0 hend_w1 hend_rest hx0_not_supp hx1_not_supp p.2 =
    extendPieceAt (liftPieceToG (L_H[p.2])) hw hv' hwv := by
  have hnd_i0 := List.nodup_cons.mp hnd_i
  have hnd_i1 := List.nodup_cons.mp hnd_i0.2
  have hi0_not_rest : i₀ ∉ ext_rest.map Prod.snd := fun h => hnd_i0.1 (List.mem_cons_of_mem _ h)
  have hne0 : p.2 ≠ i₀ := fun h => hi0_not_rest (List.mem_map.mpr ⟨p, hp, h⟩)
  have hne1 : p.2 ≠ i₁ := fun h => hnd_i1.1 (List.mem_map.mpr ⟨p, hp, h⟩)
  have hex : ∃ q ∈ ext_rest, q.2 = p.2 := ⟨p, hp, rfl⟩
  have hspec := Classical.choose_spec hex
  have hq_eq : Classical.choose hex = p := eq_of_nodup_map_snd hnd_i1.2 hspec.1 hp hspec.2
  refine ⟨by simpa [liftPieceToG_fst, liftPieceToG_snd] using hend_rest p hp,
    liftPieceToG_v_not_mem (L_H[p.2]), (hadj_rest p hp).symm, ?_⟩
  simp only [modPiece2, if_neg hne0, if_neg hne1, dif_pos hex]
  exact extendPieceAt_congr' (congrArg Prod.fst hq_eq) _ _ _ _ _

private lemma modPiece2_none {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (v : V) (L_H : List (PathPiece (deleteVertexEdges G v)))
    (w₀ w₁ : V) (i₀ i₁ : Fin L_H.length) (ext_rest : List (V × Fin L_H.length)) (x₀ x₁ : V)
    (hadj_w0 : G.Adj v w₀) (hadj_w1 : G.Adj v w₁) (hadj_x0 : G.Adj v x₀) (hadj_x1 : G.Adj v x₁)
    (hadj_rest : ∀ p ∈ ext_rest, G.Adj v p.1)
    (hend_w0 : (L_H[i₀]).fst = w₀ ∨ (L_H[i₀]).snd = w₀)
    (hend_w1 : (L_H[i₁]).fst = w₁ ∨ (L_H[i₁]).snd = w₁)
    (hend_rest : ∀ p ∈ ext_rest, (L_H[p.2]).fst = p.1 ∨ (L_H[p.2]).snd = p.1)
    (hx0_not_supp : x₀ ∉ (L_H[i₀]).walk.support) (hx1_not_supp : x₁ ∉ (L_H[i₁]).walk.support)
    (i : Fin L_H.length) (hne0 : i ≠ i₀) (hne1 : i ≠ i₁) (hnot : ∀ p ∈ ext_rest, p.2 ≠ i) :
    modPiece2 v L_H w₀ w₁ i₀ i₁ ext_rest x₀ x₁ hadj_w0 hadj_w1 hadj_x0 hadj_x1 hadj_rest
      hend_w0 hend_w1 hend_rest hx0_not_supp hx1_not_supp i =
    liftPieceToG (L_H[i]) := by
  have hex : ¬ ∃ p ∈ ext_rest, p.2 = i := fun ⟨p, hp, heq⟩ => hnot p hp heq
  dsimp only [modPiece2]
  rw [if_neg hne0, if_neg hne1, dif_neg hex]

private lemma modPiece2_edgeSet {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (v : V) (L_H : List (PathPiece (deleteVertexEdges G v)))
    (w₀ w₁ : V) (i₀ i₁ : Fin L_H.length) (ext_rest : List (V × Fin L_H.length)) (x₀ x₁ : V)
    (hnd_i : (i₀ :: i₁ :: ext_rest.map Prod.snd).Nodup)
    (hadj_w0 : G.Adj v w₀) (hadj_w1 : G.Adj v w₁) (hadj_x0 : G.Adj v x₀) (hadj_x1 : G.Adj v x₁)
    (hadj_rest : ∀ p ∈ ext_rest, G.Adj v p.1)
    (hend_w0 : (L_H[i₀]).fst = w₀ ∨ (L_H[i₀]).snd = w₀)
    (hend_w1 : (L_H[i₁]).fst = w₁ ∨ (L_H[i₁]).snd = w₁)
    (hend_rest : ∀ p ∈ ext_rest, (L_H[p.2]).fst = p.1 ∨ (L_H[p.2]).snd = p.1)
    (hx0_not_supp : x₀ ∉ (L_H[i₀]).walk.support) (hx1_not_supp : x₁ ∉ (L_H[i₁]).walk.support)
    (i : Fin L_H.length) :
    (modPiece2 v L_H w₀ w₁ i₀ i₁ ext_rest x₀ x₁ hadj_w0 hadj_w1 hadj_x0 hadj_x1 hadj_rest
      hend_w0 hend_w1 hend_rest hx0_not_supp hx1_not_supp i).walk.toSubgraph.edgeSet =
      (L_H[i]).walk.toSubgraph.edgeSet ∪
        (if i = i₀ then {s(v, w₀), s(v, x₀)}
         else if i = i₁ then {s(v, w₁), s(v, x₁)}
         else {e | ∃ p ∈ ext_rest, p.2 = i ∧ e = s(v, p.1)}) := by
  have hnd_i0 := List.nodup_cons.mp hnd_i
  have hi01 : i₀ ≠ i₁ := fun h => hnd_i0.1 (List.mem_cons.mpr (Or.inl h))
  have hnd_i_rest : (ext_rest.map Prod.snd).Nodup := (List.nodup_cons.mp hnd_i0.2).2
  by_cases hi0 : i = i₀
  · subst hi0
    rw [modPiece2_i0, if_pos rfl, extendPieceTwo_edgeSet, liftPieceToG_edgeSet,
      Sym2.eq_swap (a := w₀) (b := v)]
    ext e; simp only [Set.mem_insert_iff, Set.mem_union, Set.mem_singleton_iff]
    exact ⟨fun h => by rcases h with rfl | rfl | h; exact Or.inr (Or.inr rfl); exact Or.inr (Or.inl rfl); exact Or.inl h,
           fun h => by rcases h with h | rfl | rfl; exact Or.inr (Or.inr h); exact Or.inr (Or.inl rfl); exact Or.inl rfl⟩
  · rw [if_neg hi0]
    by_cases hi1 : i = i₁
    · rw [hi1, modPiece2_i1 v L_H w₀ w₁ i₀ i₁ ext_rest x₀ x₁ hi01, if_pos rfl,
        extendPieceTwo_edgeSet, liftPieceToG_edgeSet, Sym2.eq_swap (a := w₁) (b := v)]
      ext e; simp only [Set.mem_insert_iff, Set.mem_union, Set.mem_singleton_iff]
      exact ⟨fun h => by rcases h with rfl | rfl | h; exact Or.inr (Or.inr rfl); exact Or.inr (Or.inl rfl); exact Or.inl h,
             fun h => by rcases h with h | rfl | rfl; exact Or.inr (Or.inr h); exact Or.inr (Or.inl rfl); exact Or.inl rfl⟩
    · rw [if_neg hi1]
      by_cases hex : ∃ p ∈ ext_rest, p.2 = i
      · rcases hex with ⟨p, hp, rfl⟩
        obtain ⟨hw, hv', hwv, hmeq⟩ := modPiece2_some v L_H w₀ w₁ i₀ i₁ ext_rest x₀ x₁ hnd_i
          hadj_w0 hadj_w1 hadj_x0 hadj_x1 hadj_rest hend_w0 hend_w1 hend_rest hx0_not_supp hx1_not_supp p hp
        rw [hmeq, extendPieceAt_edgeSet, liftPieceToG_edgeSet, Sym2.eq_swap (a := p.1) (b := v)]
        ext e; simp only [Set.mem_insert_iff, Set.mem_union, Set.mem_ofPred_eq]
        constructor
        · rintro (rfl | heL)
          · exact Or.inr ⟨p, hp, rfl, rfl⟩
          · exact Or.inl heL
        · rintro (heL | ⟨q, hq, hqi, rfl⟩)
          · exact Or.inr heL
          · rw [congrArg Prod.fst (eq_of_nodup_map_snd hnd_i_rest hq hp hqi)]; exact Or.inl rfl
      · push Not at hex
        rw [modPiece2_none v L_H w₀ w₁ i₀ i₁ ext_rest x₀ x₁ hadj_w0 hadj_w1 hadj_x0 hadj_x1
          hadj_rest hend_w0 hend_w1 hend_rest hx0_not_supp hx1_not_supp i hi0 hi1 hex, liftPieceToG_edgeSet]
        ext e; simp only [Set.mem_union, Set.mem_ofPred_eq]
        exact ⟨Or.inl, fun h => h.elim id (fun ⟨p, hp, hpi, _⟩ => absurd hpi (hex p hp))⟩

private lemma modPiece2_pd {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (v : V) (L_H : List (PathPiece (deleteVertexEdges G v)))
    (hdec_H : IsPathListDecomp (deleteVertexEdges G v) L_H)
    (w₀ w₁ : V) (i₀ i₁ : Fin L_H.length) (ext_rest : List (V × Fin L_H.length)) (x₀ x₁ : V)
    (hnd_v : (x₀ :: x₁ :: w₀ :: w₁ :: ext_rest.map Prod.fst).Nodup)
    (hnd_i : (i₀ :: i₁ :: ext_rest.map Prod.snd).Nodup)
    (hadj_w0 : G.Adj v w₀) (hadj_w1 : G.Adj v w₁) (hadj_x0 : G.Adj v x₀) (hadj_x1 : G.Adj v x₁)
    (hadj_rest : ∀ p ∈ ext_rest, G.Adj v p.1)
    (hend_w0 : (L_H[i₀]).fst = w₀ ∨ (L_H[i₀]).snd = w₀)
    (hend_w1 : (L_H[i₁]).fst = w₁ ∨ (L_H[i₁]).snd = w₁)
    (hend_rest : ∀ p ∈ ext_rest, (L_H[p.2]).fst = p.1 ∨ (L_H[p.2]).snd = p.1)
    (hx0_not_supp : x₀ ∉ (L_H[i₀]).walk.support) (hx1_not_supp : x₁ ∉ (L_H[i₁]).walk.support) :
    PairwiseEdgeDisj ((List.finRange L_H.length).map
      (modPiece2 v L_H w₀ w₁ i₀ i₁ ext_rest x₀ x₁ hadj_w0 hadj_w1 hadj_x0 hadj_x1 hadj_rest
        hend_w0 hend_w1 hend_rest hx0_not_supp hx1_not_supp)) := by
  have hnd_x0 := List.nodup_cons.mp hnd_v
  have hnd_x1 := List.nodup_cons.mp hnd_x0.2
  have hnd_w0 := List.nodup_cons.mp hnd_x1.2
  have hnd_w1 := List.nodup_cons.mp hnd_w0.2
  have hx0_ne_x1 : x₀ ≠ x₁ := fun h => hnd_x0.1 (List.mem_cons.mpr (Or.inl h))
  have hx0_not_w : x₀ ∉ w₀ :: w₁ :: ext_rest.map Prod.fst := fun h => hnd_x0.1 (List.mem_cons_of_mem _ h)
  have hx1_not_w : x₁ ∉ w₀ :: w₁ :: ext_rest.map Prod.fst := hnd_x1.1
  have hw0_ne_w1 : w₀ ≠ w₁ := fun h => hnd_w0.1 (List.mem_cons.mpr (Or.inl h))
  have hw0_not_rest : w₀ ∉ ext_rest.map Prod.fst := fun h => hnd_w0.1 (List.mem_cons_of_mem _ h)
  have hw1_not_rest : w₁ ∉ ext_rest.map Prod.fst := hnd_w1.1
  have hnd_v_rest : (ext_rest.map Prod.fst).Nodup := hnd_w1.2
  rw [PairwiseEdgeDisj, List.pairwise_iff_getElem]
  intro a b ha hb hab
  have ha' : a < L_H.length := by simpa using ha
  have hb' : b < L_H.length := by simpa using hb
  rw [List.getElem_map, List.getElem_finRange, List.getElem_map, List.getElem_finRange]
  rw [modPiece2_edgeSet v L_H w₀ w₁ i₀ i₁ ext_rest x₀ x₁ hnd_i,
      modPiece2_edgeSet v L_H w₀ w₁ i₀ i₁ ext_rest x₀ x₁ hnd_i, Set.disjoint_left]
  intro e hea heb
  have hnot_inc : ∀ (k : ℕ) (hk : k < L_H.length) (w : V),
      s(v, w) ∉ (L_H[k]).walk.toSubgraph.edgeSet := by
    intro k hk w hmem
    rw [← liftPieceToG_edgeSet] at hmem
    exact incident_edge_not_mem_piece (liftPieceToG_v_not_mem (L_H[k]))
      (by simpa [Sym2.eq_swap] using hmem)
  have hne_ab : (⟨a, ha'⟩ : Fin L_H.length) ≠ ⟨b, hb'⟩ := fun h => by
    have := congrArg Fin.val h; dsimp at this; omega
  have hnew_edge : ∀ (k : Fin L_H.length),
      e ∈ (if k = i₀ then {s(v, w₀), s(v, x₀)}
           else if k = i₁ then {s(v, w₁), s(v, x₁)}
           else {e' | ∃ p ∈ ext_rest, p.2 = k ∧ e' = s(v, p.1)}) →
      ∃ w : V, e = s(v, w) ∧
        (k = i₀ ∧ (w = w₀ ∨ w = x₀) ∨ k = i₁ ∧ (w = w₁ ∨ w = x₁) ∨
         ∃ p ∈ ext_rest, p.2 = k ∧ w = p.1) := by
    intro k hk
    by_cases h0 : k = i₀
    · rw [if_pos h0] at hk
      rcases hk with rfl | rfl
      · exact ⟨w₀, rfl, Or.inl ⟨h0, Or.inl rfl⟩⟩
      · exact ⟨x₀, rfl, Or.inl ⟨h0, Or.inr rfl⟩⟩
    · rw [if_neg h0] at hk
      by_cases h1 : k = i₁
      · rw [if_pos h1] at hk
        rcases hk with rfl | rfl
        · exact ⟨w₁, rfl, Or.inr (Or.inl ⟨h1, Or.inl rfl⟩)⟩
        · exact ⟨x₁, rfl, Or.inr (Or.inl ⟨h1, Or.inr rfl⟩)⟩
      · rw [if_neg h1] at hk
        rcases hk with ⟨p, hp, hpk, rfl⟩
        exact ⟨p.1, rfl, Or.inr (Or.inr ⟨p, hp, hpk, rfl⟩)⟩
  rcases hea with heaL | heaNew
  · rcases heb with hebL | hebNew
    · have hpd_H := hdec_H.1
      rw [PairwiseEdgeDisj, List.pairwise_iff_getElem] at hpd_H
      exact Set.disjoint_left.mp (hpd_H a b ha' hb' hab) heaL hebL
    · obtain ⟨w, rfl, _⟩ := hnew_edge ⟨b, hb'⟩ hebNew
      exact hnot_inc a ha' w heaL
  · obtain ⟨wa, rfl, hwa⟩ := hnew_edge ⟨a, ha'⟩ heaNew
    rcases heb with hebL | hebNew
    · exact hnot_inc b hb' wa hebL
    · obtain ⟨wb, heq_e, hwb⟩ := hnew_edge ⟨b, hb'⟩ hebNew
      have hwab : wa = wb := by
        rw [Sym2.eq_iff] at heq_e
        rcases heq_e with ⟨_, h⟩ | ⟨_, h2⟩
        · exact h
        · exfalso
          have hv_adj : G.Adj v wa := by
            rcases hwa with ⟨_, rfl | rfl⟩ | ⟨_, rfl | rfl⟩ | ⟨p, hp, _, rfl⟩
            · exact hadj_w0
            · exact hadj_x0
            · exact hadj_w1
            · exact hadj_x1
            · exact hadj_rest p hp
          exact hv_adj.ne h2.symm
      subst hwab
      have hpa_ne : ∀ p ∈ ext_rest, p.1 ≠ w₀ ∧ p.1 ≠ w₁ ∧ p.1 ≠ x₀ ∧ p.1 ≠ x₁ := by
        intro p hp
        have hm : p.1 ∈ ext_rest.map Prod.fst := List.mem_map.mpr ⟨p, hp, rfl⟩
        exact ⟨fun h => hw0_not_rest (h ▸ hm), fun h => hw1_not_rest (h ▸ hm),
          fun h => hx0_not_w (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (h ▸ hm))),
          fun h => hx1_not_w (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (h ▸ hm)))⟩
      have huniq_k : ∀ {k₁ k₂ : Fin L_H.length} {w : V},
          (k₁ = i₀ ∧ (w = w₀ ∨ w = x₀) ∨ k₁ = i₁ ∧ (w = w₁ ∨ w = x₁) ∨ ∃ p ∈ ext_rest, p.2 = k₁ ∧ w = p.1) →
          (k₂ = i₀ ∧ (w = w₀ ∨ w = x₀) ∨ k₂ = i₁ ∧ (w = w₁ ∨ w = x₁) ∨ ∃ p ∈ ext_rest, p.2 = k₂ ∧ w = p.1) →
          k₁ = k₂ := by
        intro k₁ k₂ w h1 h2
        rcases h1 with ⟨hk1, hw | hw⟩ | ⟨hk1, hw | hw⟩ | ⟨pa, hpa, hk1, hw⟩
        · rcases h2 with ⟨hk2, _⟩ | ⟨_, h | h⟩ | ⟨pb, hpb, _, h⟩
          · exact hk1.trans hk2.symm
          · exact absurd (hw.symm.trans h) hw0_ne_w1
          · exact absurd (h.symm.trans hw) (fun heq => hx1_not_w (heq ▸ List.mem_cons_self))
          · exact absurd (h.symm.trans hw) (hpa_ne pb hpb).1
        · rcases h2 with ⟨hk2, _⟩ | ⟨_, h | h⟩ | ⟨pb, hpb, _, h⟩
          · exact hk1.trans hk2.symm
          · exact absurd (hw.symm.trans h) (fun heq => hx0_not_w (heq ▸ List.mem_cons_of_mem _ List.mem_cons_self))
          · exact absurd (hw.symm.trans h) hx0_ne_x1
          · exact absurd (h.symm.trans hw) (hpa_ne pb hpb).2.2.1
        · rcases h2 with ⟨_, h | h⟩ | ⟨hk2, _⟩ | ⟨pb, hpb, _, h⟩
          · exact absurd (h.symm.trans hw) hw0_ne_w1
          · exact absurd (h.symm.trans hw) (fun heq => hx0_not_w (heq ▸ List.mem_cons_of_mem _ List.mem_cons_self))
          · exact hk1.trans hk2.symm
          · exact absurd (h.symm.trans hw) (hpa_ne pb hpb).2.1
        · rcases h2 with ⟨_, h | h⟩ | ⟨hk2, _⟩ | ⟨pb, hpb, _, h⟩
          · exact absurd (hw.symm.trans h) (fun heq => hx1_not_w (heq ▸ List.mem_cons_self))
          · exact absurd (h.symm.trans hw) hx0_ne_x1
          · exact hk1.trans hk2.symm
          · exact absurd (h.symm.trans hw) (hpa_ne pb hpb).2.2.2
        · rcases h2 with ⟨_, h | h⟩ | ⟨_, h | h⟩ | ⟨pb, hpb, hk2, h⟩
          · exact absurd (hw.symm.trans h) (hpa_ne pa hpa).1
          · exact absurd (hw.symm.trans h) (hpa_ne pa hpa).2.2.1
          · exact absurd (hw.symm.trans h) (hpa_ne pa hpa).2.1
          · exact absurd (hw.symm.trans h) (hpa_ne pa hpa).2.2.2
          · have hpa_pb : pa = pb := eq_of_nodup_map_fst hnd_v_rest hpa hpb (hw.symm.trans h)
            exact hk1.symm.trans (hpa_pb ▸ hk2)
      exact hne_ab (huniq_k hwa hwb)

private lemma modPiece2_union {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (v : V) (L_H : List (PathPiece (deleteVertexEdges G v)))
    (hdec_H : IsPathListDecomp (deleteVertexEdges G v) L_H)
    (w₀ w₁ : V) (i₀ i₁ : Fin L_H.length) (ext_rest : List (V × Fin L_H.length)) (x₀ x₁ : V)
    (hnd_i : (i₀ :: i₁ :: ext_rest.map Prod.snd).Nodup)
    (hadj_w0 : G.Adj v w₀) (hadj_w1 : G.Adj v w₁) (hadj_x0 : G.Adj v x₀) (hadj_x1 : G.Adj v x₁)
    (hadj_rest : ∀ p ∈ ext_rest, G.Adj v p.1)
    (hend_w0 : (L_H[i₀]).fst = w₀ ∨ (L_H[i₀]).snd = w₀)
    (hend_w1 : (L_H[i₁]).fst = w₁ ∨ (L_H[i₁]).snd = w₁)
    (hend_rest : ∀ p ∈ ext_rest, (L_H[p.2]).fst = p.1 ∨ (L_H[p.2]).snd = p.1)
    (hx0_not_supp : x₀ ∉ (L_H[i₀]).walk.support) (hx1_not_supp : x₁ ∉ (L_H[i₁]).walk.support) :
    edgeUnion ((List.finRange L_H.length).map
      (modPiece2 v L_H w₀ w₁ i₀ i₁ ext_rest x₀ x₁ hadj_w0 hadj_w1 hadj_x0 hadj_x1 hadj_rest
        hend_w0 hend_w1 hend_rest hx0_not_supp hx1_not_supp)) =
      (deleteVertexEdges G v).edgeSet ∪
        {e | ∃ w ∈ x₀ :: x₁ :: w₀ :: w₁ :: ext_rest.map Prod.fst, e = s(v, w)} := by
  have hnd_i0 := List.nodup_cons.mp hnd_i
  have hi01 : i₀ ≠ i₁ := fun h => hnd_i0.1 (List.mem_cons.mpr (Or.inl h))
  have hi0_not_rest : i₀ ∉ ext_rest.map Prod.snd := fun h => hnd_i0.1 (List.mem_cons_of_mem _ h)
  have hi1_not_rest : i₁ ∉ ext_rest.map Prod.snd := (List.nodup_cons.mp hnd_i0.2).1
  ext e
  simp only [edgeUnion, Set.mem_iUnion, List.mem_map, List.mem_finRange, true_and,
    Set.mem_union, Set.mem_ofPred_eq, exists_prop]
  constructor
  · rintro ⟨_, ⟨i, rfl⟩, he⟩
    rw [modPiece2_edgeSet v L_H w₀ w₁ i₀ i₁ ext_rest x₀ x₁ hnd_i] at he
    rcases he with heL | heNew
    · left; rw [← hdec_H.2]; exact mem_edgeUnion_of_mem' (List.getElem_mem i.isLt) heL
    · right
      by_cases h0 : i = i₀
      · rw [if_pos h0] at heNew
        rcases heNew with rfl | rfl
        · exact ⟨w₀, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self), rfl⟩
        · exact ⟨x₀, List.mem_cons_self, rfl⟩
      · rw [if_neg h0] at heNew
        by_cases h1 : i = i₁
        · rw [if_pos h1] at heNew
          rcases heNew with rfl | rfl
          · exact ⟨w₁, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)), rfl⟩
          · exact ⟨x₁, List.mem_cons_of_mem _ List.mem_cons_self, rfl⟩
        · rw [if_neg h1] at heNew
          rcases heNew with ⟨p, hp, _, rfl⟩
          exact ⟨p.1, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
            (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨p, hp, rfl⟩)))), rfl⟩
  · rintro (heH | ⟨w, hw, rfl⟩)
    · rw [← hdec_H.2] at heH
      rcases Set.mem_iUnion₂.mp heH with ⟨P, hP, heP⟩
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hP
      refine ⟨_, ⟨⟨k, hk⟩, rfl⟩, ?_⟩
      rw [modPiece2_edgeSet v L_H w₀ w₁ i₀ i₁ ext_rest x₀ x₁ hnd_i]; exact Or.inl heP
    · simp only [List.mem_cons, List.mem_map] at hw
      rcases hw with hw | hw | hw | hw | ⟨p, hp, hw⟩
      · refine ⟨_, ⟨i₀, rfl⟩, ?_⟩
        rw [modPiece2_edgeSet v L_H w₀ w₁ i₀ i₁ ext_rest x₀ x₁ hnd_i, if_pos rfl, hw]
        exact Or.inr (Or.inr rfl)
      · refine ⟨_, ⟨i₁, rfl⟩, ?_⟩
        rw [modPiece2_edgeSet v L_H w₀ w₁ i₀ i₁ ext_rest x₀ x₁ hnd_i, if_neg hi01.symm, if_pos rfl, hw]
        exact Or.inr (Or.inr rfl)
      · refine ⟨_, ⟨i₀, rfl⟩, ?_⟩
        rw [modPiece2_edgeSet v L_H w₀ w₁ i₀ i₁ ext_rest x₀ x₁ hnd_i, if_pos rfl, hw]
        exact Or.inr (Or.inl rfl)
      · refine ⟨_, ⟨i₁, rfl⟩, ?_⟩
        rw [modPiece2_edgeSet v L_H w₀ w₁ i₀ i₁ ext_rest x₀ x₁ hnd_i, if_neg hi01.symm, if_pos rfl, hw]
        exact Or.inr (Or.inl rfl)
      · refine ⟨_, ⟨p.2, rfl⟩, ?_⟩
        have hne0 : p.2 ≠ i₀ := fun h => hi0_not_rest (List.mem_map.mpr ⟨p, hp, h⟩)
        have hne1 : p.2 ≠ i₁ := fun h => hi1_not_rest (List.mem_map.mpr ⟨p, hp, h⟩)
        rw [modPiece2_edgeSet v L_H w₀ w₁ i₀ i₁ ext_rest x₀ x₁ hnd_i, if_neg hne0, if_neg hne1, ← hw]
        exact Or.inr ⟨p, hp, rfl, rfl⟩

private lemma endCount_map_eq_sum {W : Type*} [DecidableEq W] {H : SimpleGraph W}
    {n : ℕ} (xs : List (Fin n)) (f : Fin n → PathPiece H) (y : W) :
    endCount (xs.map f) y =
      (xs.map (fun i => (if (f i).fst = y then 1 else 0) + (if (f i).snd = y then 1 else 0))).sum := by
  induction xs with
  | nil => simp [endCount]
  | cons a rest ih =>
    rw [List.map_cons, endCount_cons_add, ih, List.map_cons, List.sum_cons]

private lemma modPiece2_ec {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (v : V) (L_H : List (PathPiece (deleteVertexEdges G v)))
    (w₀ w₁ : V) (i₀ i₁ : Fin L_H.length) (ext_rest : List (V × Fin L_H.length)) (x₀ x₁ : V)
    (hnd_v : (x₀ :: x₁ :: w₀ :: w₁ :: ext_rest.map Prod.fst).Nodup)
    (hnd_i : (i₀ :: i₁ :: ext_rest.map Prod.snd).Nodup)
    (hadj_w0 : G.Adj v w₀) (hadj_w1 : G.Adj v w₁) (hadj_x0 : G.Adj v x₀) (hadj_x1 : G.Adj v x₁)
    (hadj_rest : ∀ p ∈ ext_rest, G.Adj v p.1)
    (hend_w0 : (L_H[i₀]).fst = w₀ ∨ (L_H[i₀]).snd = w₀)
    (hend_w1 : (L_H[i₁]).fst = w₁ ∨ (L_H[i₁]).snd = w₁)
    (hend_rest : ∀ p ∈ ext_rest, (L_H[p.2]).fst = p.1 ∨ (L_H[p.2]).snd = p.1)
    (hx0_not_supp : x₀ ∉ (L_H[i₀]).walk.support) (hx1_not_supp : x₁ ∉ (L_H[i₁]).walk.support)
    (z : V) :
    endCount ((List.finRange L_H.length).map
      (modPiece2 v L_H w₀ w₁ i₀ i₁ ext_rest x₀ x₁ hadj_w0 hadj_w1 hadj_x0 hadj_x1 hadj_rest
        hend_w0 hend_w1 hend_rest hx0_not_supp hx1_not_supp)) z =
      if z ∈ w₀ :: w₁ :: ext_rest.map Prod.fst then endCount L_H z - 1
      else if z = x₀ ∨ z = x₁ then endCount L_H z + 1
      else if z = v then endCount L_H z + ext_rest.length
      else endCount L_H z := by
  classical
  have hnd_i0 := List.nodup_cons.mp hnd_i
  have hi01 : i₀ ≠ i₁ := fun h => hnd_i0.1 (List.mem_cons.mpr (Or.inl h))
  have hi0_not_rest : i₀ ∉ ext_rest.map Prod.snd := fun h => hnd_i0.1 (List.mem_cons_of_mem _ h)
  have hnd_i1 := List.nodup_cons.mp hnd_i0.2
  have hi1_not_rest : i₁ ∉ ext_rest.map Prod.snd := hnd_i1.1
  have hnd_i_rest : (ext_rest.map Prod.snd).Nodup := hnd_i1.2
  have hnd_x0 := List.nodup_cons.mp hnd_v
  have hnd_x1 := List.nodup_cons.mp hnd_x0.2
  have hnd_w0 := List.nodup_cons.mp hnd_x1.2
  have hnd_w1 := List.nodup_cons.mp hnd_w0.2
  have hx0_ne_x1 : x₀ ≠ x₁ := fun h => hnd_x0.1 (List.mem_cons.mpr (Or.inl h))
  have hx0_not_w : x₀ ∉ w₀ :: w₁ :: ext_rest.map Prod.fst := fun h => hnd_x0.1 (List.mem_cons_of_mem _ h)
  have hx1_not_w : x₁ ∉ w₀ :: w₁ :: ext_rest.map Prod.fst := hnd_x1.1
  have hw0_ne_w1 : w₀ ≠ w₁ := fun h => hnd_w0.1 (List.mem_cons.mpr (Or.inl h))
  have hw0_not_rest : w₀ ∉ ext_rest.map Prod.fst := fun h => hnd_w0.1 (List.mem_cons_of_mem _ h)
  have hw1_not_rest : w₁ ∉ ext_rest.map Prod.fst := hnd_w1.1
  have hnd_v_rest : (ext_rest.map Prod.fst).Nodup := hnd_w1.2
  let mp := modPiece2 v L_H w₀ w₁ i₀ i₁ ext_rest x₀ x₁ hadj_w0 hadj_w1 hadj_x0 hadj_x1 hadj_rest
    hend_w0 hend_w1 hend_rest hx0_not_supp hx1_not_supp
  let cMod : Fin L_H.length → ℕ := fun i =>
    (if (mp i).fst = z then 1 else 0) + (if (mp i).snd = z then 1 else 0)
  let cOld : Fin L_H.length → ℕ := fun i =>
    (if (L_H[i]).fst = z then 1 else 0) + (if (L_H[i]).snd = z then 1 else 0)
  have hL_H_eq : L_H = (List.finRange L_H.length).map (fun i => L_H[i]) := by
    apply List.ext_getElem <;> simp
  have hL_ext_sum : endCount ((List.finRange L_H.length).map mp) z =
      ((List.finRange L_H.length).map cMod).sum := endCount_map_eq_sum _ mp z
  have hL_H_sum : endCount L_H z = ((List.finRange L_H.length).map cOld).sum := by
    conv_lhs => rw [hL_H_eq]
    exact endCount_map_eq_sum _ (fun i => L_H[i]) z
  have hdelta : ∀ i : Fin L_H.length,
      cMod i + (if i = i₀ ∧ z = w₀ then 1 else 0) + (if i = i₁ ∧ z = w₁ then 1 else 0) +
        (if ∃ p ∈ ext_rest, p.2 = i ∧ p.1 = z then 1 else 0) =
      cOld i + (if i = i₀ ∧ z = x₀ then 1 else 0) + (if i = i₁ ∧ z = x₁ then 1 else 0) +
        (if (∃ p ∈ ext_rest, p.2 = i) ∧ z = v then 1 else 0) := by
    intro i
    by_cases hi0 : i = i₀
    · rw [hi0]
      have hnot_r : ¬ ∃ p ∈ ext_rest, p.2 = i₀ := fun ⟨p, hp, hpi⟩ =>
        hi0_not_rest (List.mem_map.mpr ⟨p, hp, hpi⟩)
      have hnot_rz : ¬ ∃ p ∈ ext_rest, p.2 = i₀ ∧ p.1 = z := fun ⟨p, hp, hpi, _⟩ => hnot_r ⟨p, hp, hpi⟩
      have h1 : cMod i₀ + (if z = w₀ then 1 else 0) = cOld i₀ + (if z = x₀ then 1 else 0) := by
        dsimp only [cMod, cOld, mp]; simp only [modPiece2_i0]
        have hc := extendPieceTwo_endContrib (liftPieceToG (L_H[i₀]))
          (by simpa [liftPieceToG_fst, liftPieceToG_snd] using hend_w0)
          (liftPieceToG_v_not_mem (L_H[i₀]))
          (by simpa [liftPieceToG_mem_support] using hx0_not_supp)
          hadj_w0.symm hadj_x0 z
        simp only [liftPieceToG_fst, liftPieceToG_snd] at hc
        convert hc <;> exact ite_congr rfl (fun _ => rfl) (fun _ => rfl)
      simp only [true_and, hi01, false_and, hnot_r, if_neg hnot_rz, ↓reduceIte, add_zero]
      exact h1
    · by_cases hi1 : i = i₁
      · rw [hi1]
        have hnot_r : ¬ ∃ p ∈ ext_rest, p.2 = i₁ := fun ⟨p, hp, hpi⟩ =>
          hi1_not_rest (List.mem_map.mpr ⟨p, hp, hpi⟩)
        have hnot_rz : ¬ ∃ p ∈ ext_rest, p.2 = i₁ ∧ p.1 = z := fun ⟨p, hp, hpi, _⟩ => hnot_r ⟨p, hp, hpi⟩
        have h1 : cMod i₁ + (if z = w₁ then 1 else 0) = cOld i₁ + (if z = x₁ then 1 else 0) := by
          dsimp only [cMod, cOld, mp]
          simp only [modPiece2_i1 v L_H w₀ w₁ i₀ i₁ ext_rest x₀ x₁ hi01]
          have hc := extendPieceTwo_endContrib (liftPieceToG (L_H[i₁]))
            (by simpa [liftPieceToG_fst, liftPieceToG_snd] using hend_w1)
            (liftPieceToG_v_not_mem (L_H[i₁]))
            (by simpa [liftPieceToG_mem_support] using hx1_not_supp)
            hadj_w1.symm hadj_x1 z
          simp only [liftPieceToG_fst, liftPieceToG_snd] at hc
          convert hc <;> exact ite_congr rfl (fun _ => rfl) (fun _ => rfl)
        simp only [hi01.symm, false_and, true_and, hnot_r, if_neg hnot_rz, ↓reduceIte, add_zero]
        exact h1
      · by_cases hex : ∃ p ∈ ext_rest, p.2 = i
        · rcases hex with ⟨p, hp, rfl⟩
          obtain ⟨hw, hv', hwv, hmeq⟩ := modPiece2_some v L_H w₀ w₁ i₀ i₁ ext_rest x₀ x₁ hnd_i
            hadj_w0 hadj_w1 hadj_x0 hadj_x1 hadj_rest hend_w0 hend_w1 hend_rest hx0_not_supp hx1_not_supp p hp
          have h1 : cMod p.2 + (if p.1 = z then 1 else 0) = cOld p.2 + (if z = v then 1 else 0) := by
            dsimp only [cMod, cOld, mp]; simp only [hmeq]
            have hc := extendPieceAt_endContrib (liftPieceToG (L_H[p.2])) hw hv' hwv z
            have hsw : (z = p.1) ↔ (p.1 = z) := eq_comm
            simp only [liftPieceToG_fst, liftPieceToG_snd, hsw] at hc
            convert hc <;> exact ite_congr rfl (fun _ => rfl) (fun _ => rfl)
          have hiff : (∃ q ∈ ext_rest, q.2 = p.2 ∧ q.1 = z) ↔ p.1 = z :=
            ⟨fun ⟨q, hq, hqi, hqz⟩ => (congrArg Prod.fst (eq_of_nodup_map_snd hnd_i_rest hq hp hqi)).symm.trans hqz,
             fun h => ⟨p, hp, rfl, h⟩⟩
          have hex' : ∃ q ∈ ext_rest, q.2 = p.2 := ⟨p, hp, rfl⟩
          simp only [hi0, hi1, false_and, ↓reduceIte, add_zero, hiff, hex', true_and]
          exact h1
        · have hnot_rz : ¬ ∃ p ∈ ext_rest, p.2 = i ∧ p.1 = z := fun ⟨p, hp, hpi, _⟩ => hex ⟨p, hp, hpi⟩
          have hmeq := modPiece2_none v L_H w₀ w₁ i₀ i₁ ext_rest x₀ x₁ hadj_w0 hadj_w1 hadj_x0 hadj_x1
            hadj_rest hend_w0 hend_w1 hend_rest hx0_not_supp hx1_not_supp i hi0 hi1 (fun p hp hpi => hex ⟨p, hp, hpi⟩)
          simp only [hi0, hi1, false_and, ↓reduceIte, add_zero, hex, hnot_rz]
          dsimp only [cMod, cOld, mp]; simp only [hmeq, liftPieceToG_fst, liftPieceToG_snd]
  have hsum_eq : (∑ i : Fin L_H.length, cMod i) +
      (∑ i : Fin L_H.length, if i = i₀ ∧ z = w₀ then 1 else 0) +
      (∑ i : Fin L_H.length, if i = i₁ ∧ z = w₁ then 1 else 0) +
      (∑ i : Fin L_H.length, if ∃ p ∈ ext_rest, p.2 = i ∧ p.1 = z then 1 else 0) =
    (∑ i : Fin L_H.length, cOld i) +
      (∑ i : Fin L_H.length, if i = i₀ ∧ z = x₀ then 1 else 0) +
      (∑ i : Fin L_H.length, if i = i₁ ∧ z = x₁ then 1 else 0) +
      (∑ i : Fin L_H.length, if (∃ p ∈ ext_rest, p.2 = i) ∧ z = v then 1 else 0) := by
    simp only [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun i _ => hdelta i)
  have hlist_sum : ∀ f : Fin L_H.length → ℕ,
      ((List.finRange L_H.length).map f).sum = ∑ i : Fin L_H.length, f i := fun f => by
    rw [← Multiset.sum_coe, ← Multiset.map_coe]; rfl
  change endCount ((List.finRange L_H.length).map mp) z = _
  rw [hL_ext_sum, hlist_sum cMod, hL_H_sum, hlist_sum cOld]
  have hs_single : ∀ (i_t : Fin L_H.length) (P : Prop) [Decidable P],
      (∑ i : Fin L_H.length, if i = i_t ∧ P then (1 : ℕ) else 0) = if P then 1 else 0 := by
    intro i_t P _; by_cases hP : P <;> simp [hP]
  have hs_rz : (∑ i : Fin L_H.length, if ∃ p ∈ ext_rest, p.2 = i ∧ p.1 = z then (1 : ℕ) else 0) =
      if z ∈ ext_rest.map Prod.fst then 1 else 0 := by
    by_cases hz : z ∈ ext_rest.map Prod.fst
    · rw [if_pos hz]
      rcases List.mem_map.mp hz with ⟨p, hp, rfl⟩
      rw [Finset.sum_eq_single p.2]
      · exact if_pos ⟨p, hp, rfl, rfl⟩
      · intro i _ hne
        rw [if_neg]; rintro ⟨q, hq, rfl, hqz⟩
        exact hne (congrArg Prod.snd (eq_of_nodup_map_fst hnd_v_rest hq hp hqz))
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [if_neg hz]
      exact Finset.sum_eq_zero (fun i _ => if_neg (fun ⟨p, hp, _, hqz⟩ =>
        hz (List.mem_map.mpr ⟨p, hp, hqz⟩)))
  have hs_v : (∑ i : Fin L_H.length, if (∃ p ∈ ext_rest, p.2 = i) ∧ z = v then (1 : ℕ) else 0) =
      if z = v then ext_rest.length else 0 := by
    by_cases hzv : z = v
    · rw [if_pos hzv]
      have hfilt : Finset.univ.filter (fun i : Fin L_H.length => ∃ p ∈ ext_rest, p.2 = i) =
          (ext_rest.map Prod.snd).toFinset := by
        ext i; simp [List.mem_toFinset, List.mem_map]
      have hcard : (ext_rest.map Prod.snd).toFinset.card = ext_rest.length := by
        rw [List.toFinset_card_of_nodup hnd_i_rest, List.length_map]
      simp only [hzv, and_true, Finset.sum_boole, Nat.cast_id, hfilt, hcard]
    · rw [if_neg hzv]; simp [hzv]
  rw [hs_single i₀ (z = w₀), hs_single i₁ (z = w₁), hs_single i₀ (z = x₀),
    hs_single i₁ (z = x₁), hs_rz, hs_v] at hsum_eq
  have hv_not_w : v ∉ w₀ :: w₁ :: ext_rest.map Prod.fst := by
    simp only [List.mem_cons, List.mem_map, not_or]
    exact ⟨hadj_w0.ne, hadj_w1.ne, fun ⟨p, hp, hpeq⟩ => (hadj_rest p hp).ne hpeq.symm⟩
  by_cases hzw : z ∈ w₀ :: w₁ :: ext_rest.map Prod.fst
  · rw [if_pos hzw]
    have hzx0 : z ≠ x₀ := fun h => hx0_not_w (h ▸ hzw)
    have hzx1 : z ≠ x₁ := fun h => hx1_not_w (h ▸ hzw)
    have hzv : z ≠ v := fun h => hv_not_w (h ▸ hzw)
    simp only [List.mem_cons] at hzw
    rcases hzw with hz | hz | hr
    · rw [if_pos hz, if_neg (hz ▸ hw0_ne_w1), if_neg (hz ▸ hw0_not_rest), if_neg hzx0, if_neg hzx1, if_neg hzv] at hsum_eq; omega
    · rw [if_neg (hz ▸ hw0_ne_w1.symm), if_pos hz, if_neg (hz ▸ hw1_not_rest), if_neg hzx0, if_neg hzx1, if_neg hzv] at hsum_eq; omega
    · have hne0 : z ≠ w₀ := fun h => hw0_not_rest (h ▸ hr)
      have hne1 : z ≠ w₁ := fun h => hw1_not_rest (h ▸ hr)
      rw [if_neg hne0, if_neg hne1, if_pos hr, if_neg hzx0, if_neg hzx1, if_neg hzv] at hsum_eq; omega
  · rw [if_neg hzw]
    have hne0 : z ≠ w₀ := fun h => hzw (h ▸ List.mem_cons_self)
    have hne1 : z ≠ w₁ := fun h => hzw (h ▸ List.mem_cons_of_mem _ List.mem_cons_self)
    have hnot_r : z ∉ ext_rest.map Prod.fst := fun h => hzw (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h))
    rw [if_neg hne0, if_neg hne1, if_neg hnot_r] at hsum_eq
    by_cases hzx : z = x₀ ∨ z = x₁
    · rw [if_pos hzx]
      rcases hzx with hz | hz
      · rw [if_pos hz, if_neg (hz ▸ hx0_ne_x1), if_neg (hz ▸ hadj_x0.ne.symm)] at hsum_eq; omega
      · rw [if_neg (hz ▸ hx0_ne_x1.symm), if_pos hz, if_neg (hz ▸ hadj_x1.ne.symm)] at hsum_eq; omega
    · rw [if_neg hzx]
      push Not at hzx
      rw [if_neg hzx.1, if_neg hzx.2] at hsum_eq
      by_cases hzv : z = v
      · rw [if_pos hzv] at hsum_eq ⊢; omega
      · rw [if_neg hzv] at hsum_eq ⊢; omega

/-- **Universal 2-Continuation Extension:**
Given `L_H` decomposing `deleteVertexEdges G v`, extend TWO distinct pieces `i₀ ≠ i₁` THROUGH `v`
to continuation neighbors `x₀ ≠ x₁` (avoiding `L_H[i₀]` and `L_H[i₁]` respectively) AND extend
distinct remaining pieces `ext_rest` to stop at `v`. -/
private lemma extend_distinct_pieces_two {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (v : V) (L_H : List (PathPiece (deleteVertexEdges G v)))
    (hdec_H : IsPathListDecomp (deleteVertexEdges G v) L_H)
    (w₀ w₁ : V) (i₀ i₁ : Fin L_H.length)
    (ext_rest : List (V × Fin L_H.length))
    (x₀ x₁ : V)
    (hnd_v : (x₀ :: x₁ :: w₀ :: w₁ :: ext_rest.map Prod.fst).Nodup)
    (hnd_i : (i₀ :: i₁ :: ext_rest.map Prod.snd).Nodup)
    (hadj_w0 : G.Adj v w₀) (hadj_w1 : G.Adj v w₁)
    (hadj_x0 : G.Adj v x₀) (hadj_x1 : G.Adj v x₁)
    (hadj_rest : ∀ p ∈ ext_rest, G.Adj v p.1)
    (hend_w0 : (L_H[i₀]).fst = w₀ ∨ (L_H[i₀]).snd = w₀)
    (hend_w1 : (L_H[i₁]).fst = w₁ ∨ (L_H[i₁]).snd = w₁)
    (hend_rest : ∀ p ∈ ext_rest, (L_H[p.2]).fst = p.1 ∨ (L_H[p.2]).snd = p.1)
    (hx0_not_supp : x₀ ∉ (L_H[i₀]).walk.support)
    (hx1_not_supp : x₁ ∉ (L_H[i₁]).walk.support) :
    ∃ L_ext : List (PathPiece G),
      PairwiseEdgeDisj L_ext ∧
      edgeUnion L_ext = (deleteVertexEdges G v).edgeSet ∪
        {e | ∃ w ∈ x₀ :: x₁ :: w₀ :: w₁ :: ext_rest.map Prod.fst, e = s(v, w)} ∧
      (∀ z : V, endCount L_ext z =
        if z ∈ w₀ :: w₁ :: ext_rest.map Prod.fst then endCount L_H z - 1
        else if z = x₀ ∨ z = x₁ then endCount L_H z + 1
        else if z = v then endCount L_H z + ext_rest.length
        else endCount L_H z) :=
  ⟨(List.finRange L_H.length).map
      (modPiece2 v L_H w₀ w₁ i₀ i₁ ext_rest x₀ x₁ hadj_w0 hadj_w1 hadj_x0 hadj_x1 hadj_rest
        hend_w0 hend_w1 hend_rest hx0_not_supp hx1_not_supp),
   modPiece2_pd v L_H hdec_H w₀ w₁ i₀ i₁ ext_rest x₀ x₁ hnd_v hnd_i
      hadj_w0 hadj_w1 hadj_x0 hadj_x1 hadj_rest hend_w0 hend_w1 hend_rest hx0_not_supp hx1_not_supp,
   modPiece2_union v L_H hdec_H w₀ w₁ i₀ i₁ ext_rest x₀ x₁ hnd_i
      hadj_w0 hadj_w1 hadj_x0 hadj_x1 hadj_rest hend_w0 hend_w1 hend_rest hx0_not_supp hx1_not_supp,
   modPiece2_ec v L_H w₀ w₁ i₀ i₁ ext_rest x₀ x₁ hnd_v hnd_i
      hadj_w0 hadj_w1 hadj_x0 hadj_x1 hadj_rest hend_w0 hend_w1 hend_rest hx0_not_supp hx1_not_supp⟩

/-- **Universal 2-Continuation Vertex Insertion (`insert_vertex_two_cont` — ALL `Δ`!):**
Extends two distinct pieces `i₀ ≠ i₁` THROUGH `v` to distinct continuation neighbors `x₀ ≠ x₁`,
extends `ext_rest` to stop at `v`, and pairs all remaining incident edges of `v`!
Drops `endCount L v` by `4` compared to 0-cont while keeping `endCount L w` IDENTICAL at EVERY `w ≠ v`! -/
theorem insert_vertex_two_cont {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (v : V) (L_H : List (PathPiece (deleteVertexEdges G v)))
    (hdec_H : IsPathListDecomp (deleteVertexEdges G v) L_H)
    (w₀ w₁ : V) (i₀ i₁ : Fin L_H.length)
    (ext_rest : List (V × Fin L_H.length))
    (x₀ x₁ : V)
    (hnd_v : (x₀ :: x₁ :: w₀ :: w₁ :: ext_rest.map Prod.fst).Nodup)
    (hnd_i : (i₀ :: i₁ :: ext_rest.map Prod.snd).Nodup)
    (hadj_w0 : G.Adj v w₀) (hadj_w1 : G.Adj v w₁)
    (hadj_x0 : G.Adj v x₀) (hadj_x1 : G.Adj v x₁)
    (hadj_rest : ∀ p ∈ ext_rest, G.Adj v p.1)
    (hend_w0 : (L_H[i₀]).fst = w₀ ∨ (L_H[i₀]).snd = w₀)
    (hend_w1 : (L_H[i₁]).fst = w₁ ∨ (L_H[i₁]).snd = w₁)
    (hend_rest : ∀ p ∈ ext_rest, (L_H[p.2]).fst = p.1 ∨ (L_H[p.2]).snd = p.1)
    (hx0_not_supp : x₀ ∉ (L_H[i₀]).walk.support)
    (hx1_not_supp : x₁ ∉ (L_H[i₁]).walk.support) :
    ∃ L : List (PathPiece G),
      IsPathListDecomp G L ∧
      endCount L v = ext_rest.length + (G.degree v - (ext_rest.length + 4)) % 2 ∧
      (∀ w ∈ G.neighborFinset v,
        endCount L w =
          if w ∈ w₀ :: w₁ :: ext_rest.map Prod.fst then endCount L_H w - 1 else endCount L_H w + 1) ∧
      (∀ w : V, w ≠ v → w ∉ G.neighborFinset v → endCount L w = endCount L_H w) := by
  classical
  obtain ⟨L_ext, hpd_ext, hu_ext, hec_ext⟩ :=
    extend_distinct_pieces_two v L_H hdec_H w₀ w₁ i₀ i₁ ext_rest x₀ x₁
      hnd_v hnd_i hadj_w0 hadj_w1 hadj_x0 hadj_x1 hadj_rest
      hend_w0 hend_w1 hend_rest hx0_not_supp hx1_not_supp
  let usedVerts : List V := x₀ :: x₁ :: w₀ :: w₁ :: ext_rest.map Prod.fst
  let usedFinset : Finset V := usedVerts.toFinset
  have hmem_used : ∀ w : V, w ∈ usedFinset ↔ w ∈ usedVerts := fun _ => List.mem_toFinset
  have hused_sub : usedFinset ⊆ G.neighborFinset v := by
    intro w hw
    have hw' := (hmem_used w).mp hw
    simp only [usedVerts, List.mem_cons] at hw'
    rcases hw' with rfl | rfl | rfl | rfl | hr
    · exact (mem_neighborFinset G v w).mpr hadj_x0
    · exact (mem_neighborFinset G v w).mpr hadj_x1
    · exact (mem_neighborFinset G v w).mpr hadj_w0
    · exact (mem_neighborFinset G v w).mpr hadj_w1
    · rcases List.mem_map.mp hr with ⟨p, hp, rfl⟩
      exact (mem_neighborFinset G v p.1).mpr (hadj_rest p hp)
  let restFinset : Finset V := G.neighborFinset v \ usedFinset
  let rest : List V := restFinset.toList
  have hrest_nd : rest.Nodup := Finset.nodup_toList restFinset
  have hrest_adj : ∀ w ∈ rest, G.Adj v w := fun w hw =>
    (mem_neighborFinset G v w).mp (Finset.mem_sdiff.mp (Finset.mem_toList.mp hw)).1
  obtain ⟨L_rem, hpd_rem, hu_rem, hec_rem⟩ := pair_remaining_edges v rest hrest_nd hrest_adj
  have hlen_rest : rest.length = G.degree v - (ext_rest.length + 4) := by
    rw [Finset.length_toList, Finset.card_sdiff_of_subset hused_sub, G.card_neighborFinset_eq_degree,
      List.toFinset_card_of_nodup hnd_v]
    simp
  have hdisj_union : ∀ P ∈ L_ext, ∀ Q ∈ L_rem,
      Disjoint P.walk.toSubgraph.edgeSet Q.walk.toSubgraph.edgeSet := by
    intro P hP Q hQ
    rw [Set.disjoint_left]; intro e heP heQ
    have he1 : e ∈ edgeUnion L_ext := mem_edgeUnion_of_mem' hP heP
    have he2 : e ∈ edgeUnion L_rem := mem_edgeUnion_of_mem' hQ heQ
    rw [hu_ext] at he1; rw [hu_rem] at he2
    rcases he2 with ⟨w, hw, rfl⟩
    have hw_not_used : w ∉ usedVerts := fun h =>
      (Finset.mem_sdiff.mp (Finset.mem_toList.mp hw)).2 ((hmem_used w).mpr h)
    rcases he1 with heH | ⟨w', hw', hsym⟩
    · exact (deleteVertexEdges_adj.mp heH).2.1 rfl
    · rw [Sym2.eq_iff] at hsym
      rcases hsym with ⟨_, rfl⟩ | ⟨_, hvw'⟩
      · exact hw_not_used hw'
      · exact (hrest_adj w hw).ne hvw'.symm
  have hpd_full : PairwiseEdgeDisj (L_ext ++ L_rem) := by
    rw [PairwiseEdgeDisj, List.pairwise_append]; exact ⟨hpd_ext, hpd_rem, hdisj_union⟩
  have hu_full : edgeUnion (L_ext ++ L_rem) = G.edgeSet :=
    edgeUnion_eq_of_delete_union' hu_ext hu_rem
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
    have hnot : v ∉ P.walk.support := by
      simpa [liftPieceToG_mem_support] using liftPieceToG_v_not_mem P
    have hmem_of_eq : ∀ {a b : V} {l : List V}, a = b → b ∈ l → a ∈ l := fun h hm => h ▸ hm
    have h1 : v ≠ P.fst := fun h => hnot (hmem_of_eq h P.walk.start_mem_support)
    have h2 : v ≠ P.snd := fun h => hnot (hmem_of_eq h P.walk.end_mem_support)
    simp [h1, h2]
  refine ⟨L_ext ++ L_rem, ⟨hpd_full, hu_full⟩, ?_, ?_, ?_⟩
  · rw [endCount_append, hec_rem v, if_pos rfl, if_neg hv_not_rest, hlen_rest]
    have h1 := hec_ext v
    have hv_not_w : v ∉ w₀ :: w₁ :: ext_rest.map Prod.fst := fun h =>
      hv_not_used (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h))
    rw [if_neg hv_not_w, if_neg (by rintro (h | h); exact hadj_x0.ne h; exact hadj_x1.ne h),
      if_pos rfl, hec_LH_v, zero_add] at h1
    rw [h1, add_zero]
  · intro w hw
    have hwv : w ≠ v := ((mem_neighborFinset G v w).mp hw).ne.symm
    rw [endCount_append, hec_ext w, hec_rem w]
    by_cases hww : w ∈ w₀ :: w₁ :: ext_rest.map Prod.fst
    · have hw_used : w ∈ usedVerts := List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hww)
      have hw_not_rest : w ∉ rest := fun h =>
        (Finset.mem_sdiff.mp (Finset.mem_toList.mp h)).2 ((hmem_used w).mpr hw_used)
      simp only [if_pos hww, if_neg hwv, if_neg hw_not_rest, add_zero]
    · simp only [if_neg hww]
      by_cases hwx : w = x₀ ∨ w = x₁
      · have hw_used : w ∈ usedVerts := by
          rcases hwx with rfl | rfl
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ List.mem_cons_self
        have hw_not_rest : w ∉ rest := fun h =>
          (Finset.mem_sdiff.mp (Finset.mem_toList.mp h)).2 ((hmem_used w).mpr hw_used)
        simp only [if_pos hwx, if_neg hwv, if_neg hw_not_rest, add_zero]
      · have hw_not_used : w ∉ usedVerts := by
          intro h
          rcases List.mem_cons.mp h with rfl | h1
          · exact hwx (Or.inl rfl)
          · rcases List.mem_cons.mp h1 with rfl | h2
            · exact hwx (Or.inr rfl)
            · exact hww h2
        have hw_rest : w ∈ rest := Finset.mem_toList.mpr (Finset.mem_sdiff.mpr
          ⟨hw, fun h => hw_not_used ((hmem_used w).mp h)⟩)
        simp only [if_neg hwx, if_neg hwv, if_pos hw_rest, zero_add]
  · intro w hwv hw_notN
    have hw_not_used : w ∉ usedVerts := fun h => hw_notN (hused_sub ((hmem_used w).mpr h))
    have hw_not_rest : w ∉ rest := fun h => hw_notN (Finset.mem_sdiff.mp (Finset.mem_toList.mp h)).1
    have hw_not_w : w ∉ w₀ :: w₁ :: ext_rest.map Prod.fst := fun h =>
      hw_not_used (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h))
    have hw_not_x : ¬ (w = x₀ ∨ w = x₁) := by
      rintro (rfl | rfl)
      · exact hw_not_used List.mem_cons_self
      · exact hw_not_used (List.mem_cons_of_mem _ List.mem_cons_self)
    rw [endCount_append, hec_ext w, hec_rem w, if_neg hw_not_w, if_neg hw_not_x,
      if_neg hwv, if_neg hwv, if_neg hw_not_rest]; simp

/- ## 2. Universal `deg(v) = 2` All-Even-Neighbors `HalfCleanAt` Lift (ALL `Δ`!) -/

/-- **Universal `deg(v) = 2` All-Even-Neighbors `HalfCleanAt` Lift (ALL `Δ`!):**
If `G.degree v = 2`, both neighbors of `v` have even degree in `G`, `v ∉ B₀`, and
`HalfClean (G.induce {z | z ≠ v})`, then `HalfCleanAt G B₀` holds! -/
theorem halfCleanAt_deg2_allEven_notB0 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {v : V} (hdv : G.degree v = 2)
    (hnbr_ev : ∀ w : V, G.Adj v w → Even (G.degree w))
    {B₀ : Finset V} (hB₀_ev : ∀ w ∈ B₀, Even (G.degree w)) (hv_notB₀ : v ∉ B₀)
    [DecidableRel (G.induce {z : V | z ≠ v}).Adj]
    (hH : HalfClean (G.induce {z : V | z ≠ v})) :
    ∃ L : List (PathPiece G),
      IsCleanDecomp G L ∧
      2 * (B₀ ∩ evenSupport G L).card ≤ B₀.card := by
  classical
  let H := deleteVertexEdges G v
  let N := G.neighborFinset v
  let R := B₀ ∩ N
  let B₀' := B₀ \ N
  have hB₀'_notv : v ∉ B₀' := fun h => hv_notB₀ (Finset.mem_sdiff.mp h).1
  have hB₀'_evH : ∀ w ∈ B₀', Even (H.degree w) := by
    intro w hw
    have hwB := (Finset.mem_sdiff.mp hw).1
    have hwN := (Finset.mem_sdiff.mp hw).2
    have hwv : w ≠ v := fun h => hv_notB₀ (h ▸ hwB)
    have hdeg := deleteVertexEdges_degree_not_adj G hwv (fun h => hwN ((mem_neighborFinset G v w).mpr h))
    exact hdeg.symm ▸ hB₀_ev w hwB
  obtain ⟨L_H, hclean_H, hhalf_H⟩ := lift_induce_clean v hH B₀' hB₀'_notv hB₀'_evH
  have hB₀'_half : 2 * (B₀' ∩ evenSupport H L_H).card ≤ B₀'.card := hhalf_H
  have hR_ec1 : ∀ w ∈ R, endCount L_H w = 1 := by
    intro w hw
    have hwN : w ∈ N := (Finset.mem_inter.mp hw).2
    have hvw : G.Adj v w := (mem_neighborFinset G v w).mp hwN
    have hdeg : (deleteVertexEdges G v).degree w + 1 = G.degree w := deleteVertexEdges_degree_adj G hvw
    have hpos : 0 < G.degree w := by
      rw [← G.card_neighborFinset_eq_degree]
      exact Finset.card_pos.mpr ⟨v, (mem_neighborFinset G w v).mpr hvw.symm⟩
    rcases hnbr_ev w hvw with ⟨m, hm⟩
    exact hclean_H.2.1 w ⟨m - 1, by omega⟩
  obtain ⟨R', ext, hR'sub, hR'card, hnd_v, hnd_i, hset, hend⟩ :=
    exists_endpoint_matching L_H R ∅ (Finset.disjoint_empty_right R) hR_ec1 (by simp)
  rw [Finset.union_empty] at hset
  have hadj_ext : ∀ p ∈ ext, G.Adj v p.1 := fun p hp =>
    (mem_neighborFinset G v p.1).mp (Finset.mem_inter.mp (hR'sub (hset ▸ List.mem_toFinset.mpr
      (List.mem_map.mpr ⟨p, hp, rfl⟩)))).2
  have hlen_le2 : ext.length ≤ 2 := by
    rw [← List.length_map Prod.fst, ← List.toFinset_card_of_nodup hnd_v, hset]
    calc R'.card ≤ R.card := Finset.card_le_card hR'sub
      _ ≤ N.card := Finset.card_le_card Finset.inter_subset_right
      _ = 2 := by rw [G.card_neighborFinset_eq_degree, hdv]
  obtain ⟨L, hdec, hec_v, hec_nbr, hec_out⟩ :=
    insert_vertex_zero_cont v L_H hclean_H.1 ext hnd_v hnd_i hadj_ext hend
  have hclean_L : IsCleanDecomp G L := by
    refine ⟨hdec, ?_, ?_⟩
    · intro w hw
      have hwv : w ≠ v := fun h => Nat.not_even_iff_odd.mpr (h ▸ hw) (hdv ▸ ⟨1, rfl⟩)
      have hw_notN : w ∉ N := fun h =>
        Nat.not_even_iff_odd.mpr hw (hnbr_ev w ((mem_neighborFinset G v w).mp h))
      rw [hec_out w hwv hw_notN]
      have hdeg := deleteVertexEdges_degree_not_adj G hwv (fun h => hw_notN ((mem_neighborFinset G v w).mpr h))
      exact hclean_H.2.1 w (hdeg.symm ▸ hw)
    · intro w hw
      by_cases hwv : w = v
      · subst hwv; rw [hec_v, hdv]; omega
      · by_cases hwN : w ∈ N
        · rw [hec_nbr w hwN]
          have hvw : G.Adj v w := (mem_neighborFinset G v w).mp hwN
          have hdeg : (deleteVertexEdges G v).degree w + 1 = G.degree w := deleteVertexEdges_degree_adj G hvw
          have hpos : 0 < G.degree w := by
            rw [← G.card_neighborFinset_eq_degree]
            exact Finset.card_pos.mpr ⟨v, (mem_neighborFinset G w v).mpr hvw.symm⟩
          rcases hw with ⟨m, hm⟩
          rw [hclean_H.2.1 w ⟨m - 1, by omega⟩]
          split_ifs <;> simp
        · rw [hec_out w hwv hwN]
          have hdeg := deleteVertexEdges_degree_not_adj G hwv (fun h => hwN ((mem_neighborFinset G v w).mpr h))
          exact hclean_H.2.2 w (hdeg.symm ▸ hw)
  have hsub : B₀ ∩ evenSupport G L ⊆ (B₀' ∩ evenSupport H L_H) ∪ (R \ R') := by
    intro w hw
    rcases Finset.mem_inter.mp hw with ⟨hwB, hwS⟩
    have hwec := (mem_evenSupport.mp hwS).2
    by_cases hwN : w ∈ N
    · refine Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨Finset.mem_inter.mpr ⟨hwB, hwN⟩, fun hwR' => ?_⟩)
      have hwm : w ∈ ext.map Prod.fst := List.mem_toFinset.mp (hset.symm ▸ hwR')
      rw [hec_nbr w hwN, if_pos hwm, hR_ec1 w (Finset.mem_inter.mpr ⟨hwB, hwN⟩)] at hwec
      omega
    · refine Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨Finset.mem_sdiff.mpr ⟨hwB, hwN⟩, ?_⟩)
      have hwv : w ≠ v := fun h => hv_notB₀ (h ▸ hwB)
      rw [hec_out w hwv hwN] at hwec
      exact mem_evenSupport.mpr ⟨hB₀'_evH w (Finset.mem_sdiff.mpr ⟨hwB, hwN⟩), hwec⟩
  have hcard_split : B₀.card = B₀'.card + R.card := by
    have h1 := Finset.card_sdiff_add_card_inter B₀ N
    exact h1.symm
  have hcard_le : (B₀ ∩ evenSupport G L).card ≤ (B₀' ∩ evenSupport H L_H).card + (R.card - R'.card) := by
    calc (B₀ ∩ evenSupport G L).card
        ≤ ((B₀' ∩ evenSupport H L_H) ∪ (R \ R')).card := Finset.card_le_card hsub
      _ ≤ (B₀' ∩ evenSupport H L_H).card + (R \ R').card := Finset.card_union_le _ _
      _ = (B₀' ∩ evenSupport H L_H).card + (R.card - R'.card) := by rw [Finset.card_sdiff_of_subset hR'sub]
  have hR'_le : R'.card ≤ R.card := Finset.card_le_card hR'sub
  exact ⟨L, hclean_L, by omega⟩

/- ## 3. The 8 Explicit Clean 4-Path Decompositions for All-Even `|V| = 8` with `5 ≤ |S₆| ≤ 7` -/

private def mkFin8Walk (G : SimpleGraph (Fin 8)) :
    (l : List (Fin 8)) → (hl : 2 ≤ l.length) →
    (hadj : ∀ (k : ℕ) (hk : k + 1 < l.length), G.Adj l[k] l[k + 1]) →
    G.Walk l[0] (l[l.length - 1])
  | [a, b], _, hadj => Walk.cons (hadj 0 (by omega)) Walk.nil
  | a :: b :: c :: rest, _, hadj =>
    Walk.cons (hadj 0 (by simp))
      (mkFin8Walk G (b :: c :: rest) (by simp) (fun k hk => hadj (k + 1) (by simpa using hk)))

private lemma mkFin8Walk_support (G : SimpleGraph (Fin 8)) :
    ∀ (l : List (Fin 8)) (hl : 2 ≤ l.length)
      (hadj : ∀ (k : ℕ) (hk : k + 1 < l.length), G.Adj l[k] l[k + 1]),
      (mkFin8Walk G l hl hadj).support = l
  | [a, b], _, _ => rfl
  | a :: b :: c :: rest, _, hadj => by
    simp only [mkFin8Walk, Walk.support_cons, mkFin8Walk_support G (b :: c :: rest),
      List.getElem_cons_zero]

private def listAdjEdges8 : List (Fin 8) → List (Sym2 (Fin 8))
  | [] => []
  | [_] => []
  | a :: b :: rest => s(a, b) :: listAdjEdges8 (b :: rest)

private lemma mkFin8Walk_edges (G : SimpleGraph (Fin 8)) :
    ∀ (l : List (Fin 8)) (hl : 2 ≤ l.length)
      (hadj : ∀ (k : ℕ) (hk : k + 1 < l.length), G.Adj l[k] l[k + 1]),
      (mkFin8Walk G l hl hadj).edges = listAdjEdges8 l
  | [a, b], _, _ => rfl
  | a :: b :: c :: rest, _, hadj => by
    simp only [mkFin8Walk, Walk.edges_cons, listAdjEdges8, mkFin8Walk_edges G (b :: c :: rest),
      List.getElem_cons_zero, List.getElem_cons_succ]

private def mkFin8Piece (G : SimpleGraph (Fin 8)) (l : List (Fin 8))
    (hl : 2 ≤ l.length) (hnd : l.Nodup)
    (hadj : ∀ (k : ℕ) (hk : k + 1 < l.length), G.Adj l[k] l[k + 1]) : PathPiece G :=
  let w := mkFin8Walk G l hl hadj
  have hpath : w.IsPath := by rw [Walk.isPath_def, mkFin8Walk_support]; exact hnd
  have hne : l[0] ≠ l[l.length - 1] := by
    intro h
    rw [List.nodup_iff_injective_getElem] at hnd
    have := Fin.mk.inj (@hnd ⟨0, by omega⟩ ⟨l.length - 1, by omega⟩ h)
    omega
  ⟨l[0], l[l.length - 1], w, hpath, hne⟩

/-- Graph on `Fin 8` defined as the complement of a list of missing edges `ce`. -/
def fin8ComplGraph (ce : List (Fin 8 × Fin 8)) : SimpleGraph (Fin 8) where
  Adj a b := a ≠ b ∧ ∀ p ∈ ce, s(a, b) ≠ s(p.1, p.2)
  symm := ⟨fun _ _ ⟨hne, h⟩ => ⟨hne.symm, fun p hp heq => h p hp (Sym2.eq_swap.trans heq)⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ => hne rfl⟩

instance instDecFin8Compl (ce : List (Fin 8 × Fin 8)) : DecidableRel (fin8ComplGraph ce).Adj := by
  intro a b; unfold fin8ComplGraph; infer_instance

/-- Kernel-decidable checker turning a concrete 4-path list on `fin8ComplGraph ce` into a
verified clean decomposition with `endCount L z = if z.val < 4 then 2 else 0`! -/
lemma check_clean4_fin8 (ce : List (Fin 8 × Fin 8)) (ls : List (List (Fin 8)))
    (hlen : ∀ l ∈ ls, 2 ≤ l.length)
    (hnd : ∀ l ∈ ls, l.Nodup)
    (hadj : ∀ l ∈ ls, ∀ k : Fin (l.length - 1),
      (fin8ComplGraph ce).Adj (l[k.val]'(by omega)) (l[k.val + 1]'(by omega)))
    (hedges_nd : (ls.flatMap listAdjEdges8).Nodup)
    (hcover : ∀ a b : Fin 8, (fin8ComplGraph ce).Adj a b → s(a, b) ∈ ls.flatMap listAdjEdges8)
    (hec_ok : ∀ z : Fin 8,
      (ls.map (fun l => (if l.head! = z then 1 else 0) + (if l.getLast! = z then 1 else 0))).sum =
        if z.val < 4 then 2 else 0)
    (hall_ev : ∀ z : Fin 8, Even ((fin8ComplGraph ce).degree z)) :
    ∃ L : List (PathPiece (fin8ComplGraph ce)),
      IsCleanDecomp (fin8ComplGraph ce) L ∧
      (∀ z : Fin 8, endCount L z = if z.val < 4 then 2 else 0) := by
  let G := fin8ComplGraph ce
  have hadj' : ∀ l ∈ ls, ∀ (k : ℕ) (hk : k + 1 < l.length), G.Adj l[k] l[k + 1] :=
    fun l hl k hk => hadj l hl ⟨k, by omega⟩
  let L : List (PathPiece G) :=
    ls.attach.map (fun ⟨l, hl⟩ => mkFin8Piece G l (hlen l hl) (hnd l hl) (hadj' l hl))
  have hpiece_edges : ∀ (l : List (Fin 8)) (hl : l ∈ ls),
      (mkFin8Piece G l (hlen l hl) (hnd l hl) (hadj' l hl)).walk.edges = listAdjEdges8 l :=
    fun l hl => mkFin8Walk_edges G l (hlen l hl) (hadj' l hl)
  have hpd : PairwiseEdgeDisj L := by
    rw [PairwiseEdgeDisj, List.pairwise_iff_getElem]
    intro i j hi hj hij
    have hi' : i < ls.length := by simpa [L] using hi
    have hj' : j < ls.length := by simpa [L] using hj
    have hgi : L[i] = mkFin8Piece G ls[i] (hlen _ (List.getElem_mem hi'))
        (hnd _ (List.getElem_mem hi')) (hadj' _ (List.getElem_mem hi')) := by simp [L]
    have hgj : L[j] = mkFin8Piece G ls[j] (hlen _ (List.getElem_mem hj'))
        (hnd _ (List.getElem_mem hj')) (hadj' _ (List.getElem_mem hj')) := by simp [L]
    rw [hgi, hgj, Set.disjoint_left]
    intro e hei hej
    rw [Walk.mem_edges_toSubgraph, hpiece_edges _ (List.getElem_mem hi')] at hei
    rw [Walk.mem_edges_toSubgraph, hpiece_edges _ (List.getElem_mem hj')] at hej
    have hdisj_all := (List.nodup_flatMap.mp hedges_nd).2
    rw [List.pairwise_iff_getElem] at hdisj_all
    exact hdisj_all i j hi' hj' hij hei hej
  have hu : edgeUnion L = G.edgeSet := by
    ext e
    induction e using Sym2.ind with
    | _ a b =>
      simp only [edgeUnion, Set.mem_iUnion, SimpleGraph.mem_edgeSet, exists_prop]
      constructor
      · rintro ⟨P, _, heP⟩
        exact P.walk.edges_subset_edgeSet ((Walk.mem_edges_toSubgraph _).mp heP)
      · intro hab
        rcases List.mem_flatMap.mp (hcover a b hab) with ⟨l, hl, hel⟩
        refine ⟨mkFin8Piece G l (hlen l hl) (hnd l hl) (hadj' l hl),
          List.mem_map.mpr ⟨⟨l, hl⟩, List.mem_attach _ _, rfl⟩, ?_⟩
        rw [Walk.mem_edges_toSubgraph, hpiece_edges l hl]; exact hel
  have hec : ∀ z : Fin 8, endCount L z = if z.val < 4 then 2 else 0 := by
    intro z
    have hgetLast : ∀ (l : List (Fin 8)) (hl : 1 ≤ l.length), l[l.length - 1] = l.getLast! := by
      intro l
      induction l with
      | nil => intro hl; simp at hl
      | cons x xs ih =>
        cases xs with
        | nil => intro _; rfl
        | cons y ys => intro _; simpa using ih (by simp)
    have hsub : ∀ (xs : List {l // l ∈ ls}),
        endCount (xs.map (fun ⟨l, hl⟩ => mkFin8Piece G l (hlen l hl) (hnd l hl) (hadj' l hl))) z =
          (xs.map (fun ⟨l, _⟩ => (if l.head! = z then 1 else 0) + (if l.getLast! = z then 1 else 0))).sum := by
      intro xs
      induction xs with
      | nil => simp [endCount]
      | cons x rest ih =>
        rcases x with ⟨l, hl⟩
        rw [List.map_cons, endCount_cons_add, ih, List.map_cons, List.sum_cons]
        have hlen_l := hlen l hl
        have hhead : l[0] = l.head! := by cases l with | nil => simp at hlen_l | cons _ _ => rfl
        have hlast : l[l.length - 1] = l.getLast! := hgetLast l (by omega)
        simp only [mkFin8Piece, hhead, hlast]
    have hmap_eq := List.attach_map_val (l := ls)
      (f := fun l => (if l.head! = z then 1 else 0) + (if l.getLast! = z then 1 else 0))
    rw [show endCount L z = _ from hsub ls.attach, hmap_eq, hec_ok z]
  refine ⟨L, ⟨⟨hpd, hu⟩, ?_, ?_⟩, hec⟩
  · intro z hz; exact absurd (hall_ev z) (Nat.not_even_iff_odd.mpr hz)
  · intro z _; rw [hec z]; split_ifs <;> simp

/-- **The 8 Explicit Clean 4-Path Decompositions for ALL `n = 8` All-Even Graphs with `5 ≤ |S₆| ≤ 7`:**
Every one has `endCount L z = 2` for `z ∈ {0, 1, 2, 3}` (covering ALL `deg ≤ 4` vertices!) and `0` on `{4, 5, 6, 7}`! -/
theorem excFin8_1 : ∃ L : List (PathPiece (fin8ComplGraph [(0,1),(0,2),(0,3),(4,5),(6,7)])),
    IsCleanDecomp _ L ∧ ∀ z : Fin 8, endCount L z = if z.val < 4 then 2 else 0 := by
  apply check_clean4_fin8 _ [[0,4,1,2,3],[0,5,1,3,6,4,7,2],[1,6,0,7,3,5,2],[1,7,5,6,2,4,3]] <;> decide

theorem excFin8_2 : ∃ L : List (PathPiece (fin8ComplGraph [(0,1),(0,2),(0,3),(0,4),(0,5),(6,7)])),
    IsCleanDecomp _ L ∧ ∀ z : Fin 8, endCount L z = if z.val < 4 then 2 else 0 := by
  apply check_clean4_fin8 _ [[0,6,1,2,3],[0,7,1,3,4,5,2],[1,4,2,6,5,7,3],[1,5,3,6,4,7,2]] <;> decide

theorem excFin8_3 : ∃ L : List (PathPiece (fin8ComplGraph [(0,1),(0,2),(0,3),(1,4),(1,5),(6,7)])),
    IsCleanDecomp _ L ∧ ∀ z : Fin 8, endCount L z = if z.val < 4 then 2 else 0 := by
  apply check_clean4_fin8 _ [[0,4,2,1,3],[0,5,2,3,6,4,7,1],[1,6,5,3,7,2],[2,6,0,7,5,4,3]] <;> decide

theorem excFin8_4 : ∃ L : List (PathPiece (fin8ComplGraph [(0,2),(0,3),(0,4),(1,5),(1,6),(1,7)])),
    IsCleanDecomp _ L ∧ ∀ z : Fin 8, endCount L z = if z.val < 4 then 2 else 0 := by
  apply check_clean4_fin8 _ [[0,1,2,3],[0,5,2,4,6,7,3],[1,3,4,5,6,0,7,2],[1,4,7,5,3,6,2]] <;> decide

theorem excFin8_5 : ∃ L : List (PathPiece (fin8ComplGraph [(0,1),(0,2),(0,3),(0,4),(0,5),(1,6),(1,7)])),
    IsCleanDecomp _ L ∧ ∀ z : Fin 8, endCount L z = if z.val < 4 then 2 else 0 := by
  apply check_clean4_fin8 _ [[0,6,2,1,3],[0,7,2,3,4,5,1],[1,4,6,3,7,5,2],[2,4,7,6,5,3]] <;> decide

theorem excFin8_6 : ∃ L : List (PathPiece (fin8ComplGraph [(0,1),(0,2),(0,3),(1,2),(1,4),(2,5),(6,7)])),
    IsCleanDecomp _ L ∧ ∀ z : Fin 8, endCount L z = if z.val < 4 then 2 else 0 := by
  apply check_clean4_fin8 _ [[0,4,2,3],[0,5,1,3,6,4,7,2],[1,6,0,7,5,3],[1,7,3,4,5,6,2]] <;> decide

theorem excFin8_7 : ∃ L : List (PathPiece (fin8ComplGraph [(0,1),(0,2),(0,3),(1,4),(1,5),(2,6),(2,7)])),
    IsCleanDecomp _ L ∧ ∀ z : Fin 8, endCount L z = if z.val < 4 then 2 else 0 := by
  apply check_clean4_fin8 _ [[0,4,2,1,3],[0,5,3,4,6,7,1],[1,6,5,4,7,3,2],[2,5,7,0,6,3]] <;> decide

theorem excFin8_8 : ∃ L : List (PathPiece (fin8ComplGraph [(0,1),(0,2),(0,3),(0,4),(0,5),(1,2),(1,6),(2,7)])),
    IsCleanDecomp _ L ∧ ∀ z : Fin 8, endCount L z = if z.val < 4 then 2 else 0 := by
  apply check_clean4_fin8 _ [[0,6,2,3],[0,7,1,3,4,5,2],[1,4,6,5,7,3],[1,5,3,6,7,4,2]] <;> decide

end Erdos583.T2Card8AllEvenBase
