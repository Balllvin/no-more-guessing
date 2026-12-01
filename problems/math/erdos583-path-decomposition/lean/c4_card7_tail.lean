import C4Card7Base

/-!
# Sections 4–7 of `C4FullPTreeCard7`: Universal `n = 7` `HalfCleanAt`, Exceptional 8-Graph
Decompositions, `del-y` `PTree` Lift, and Full `pTree_of_card_seven_of_H1`!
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

/- ## Section 4: Avoidance-in-Matching, Universal-Vertex `HalfCleanAt`, & Slack Split Bound -/

/-- **Avoidance-in-Matching Lemma:**
If `L` is pairwise edge-disjoint, `ext` pairs distinct vertices with distinct indices into `L`,
and `G.degree x + endCount L x < 2 * ext.length`, then some entry `(w₀, i₀) ∈ ext` has
`x ∉ (L[i₀]).walk.support`, and removing `(w₀, i₀)` from `ext` yields the remaining nodup list
`ext_rest` ready for `insert_vertex_one_cont`! -/
lemma exists_avoiding_in_matching {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {L : List (PathPiece G)} (hpd : PairwiseEdgeDisj L)
    (ext : List (V × Fin L.length))
    (hnd_v : (ext.map Prod.fst).Nodup) (hnd_i : (ext.map Prod.snd).Nodup)
    (x : V) (hdeg_lt : G.degree x + endCount L x < 2 * ext.length) :
    ∃ (w₀ : V) (i₀ : Fin L.length) (ext_rest : List (V × Fin L.length)),
      (w₀, i₀) ∈ ext ∧
      x ∉ (L[i₀]).walk.support ∧
      (∀ p ∈ ext_rest, p ∈ ext) ∧
      (w₀ :: ext_rest.map Prod.fst).Nodup ∧
      (i₀ :: ext_rest.map Prod.snd).Nodup ∧
      (w₀ :: ext_rest.map Prod.fst).toFinset = (ext.map Prod.fst).toFinset ∧
      ext_rest.length + 1 = ext.length := by
  classical
  have hcnt_le := two_mul_countP_mem_support_le_degree hpd x
  have hcnt_lt : L.countP (fun P => decide (x ∈ P.walk.support)) < ext.length := by omega
  -- Prove there exists `p ∈ ext` with `x ∉ (L[p.2]).walk.support`!
  have hex : ∃ p ∈ ext, x ∉ (L[p.2]).walk.support := by
    by_contra hall
    push Not at hall
    -- Every index `i ∈ (ext.map Prod.snd).toFinset` lies in `S := {i : Fin L.length | x ∈ (L[i]).walk.support}`!
    let S : Finset (Fin L.length) := Finset.univ.filter (fun i => x ∈ (L[i]).walk.support)
    have hsub : (ext.map Prod.snd).toFinset ⊆ S := by
      intro i hi
      rcases List.mem_map.mp (List.mem_toFinset.mp hi) with ⟨p, hp, rfl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hall p hp⟩
    have hcard_S : S.card = L.countP (fun P => decide (x ∈ P.walk.support)) := by
      have hcount_map : ∀ (is : List (Fin L.length)),
          (is.map (fun i => L[i])).countP (fun P => decide (x ∈ P.walk.support)) =
            is.countP (fun i => decide (x ∈ (L[i]).walk.support)) := by
        intro is
        induction is with
        | nil => simp
        | cons i rest ih => rw [List.map_cons, List.countP_cons, List.countP_cons, ih]
      have hL_eq : L = (List.finRange L.length).map (fun i : Fin L.length => L[i]) := by
        apply List.ext_getElem <;> simp
      conv_rhs => rw [hL_eq, hcount_map]
      have hfin : S = (List.finRange L.length).toFinset.filter (fun i => x ∈ (L[i]).walk.support) := by
        ext i; simp [S]
      have hnd_fr : (List.finRange L.length).Nodup := List.nodup_finRange L.length
      have hcnt_eq : ∀ (is : List (Fin L.length)), is.Nodup →
          (is.toFinset.filter (fun i => x ∈ (L[i]).walk.support)).card =
            is.countP (fun i => decide (x ∈ (L[i]).walk.support)) := by
        intro is hnd
        induction is with
        | nil => simp
        | cons i rest ih =>
          have h1 := List.nodup_cons.mp hnd
          rw [List.toFinset_cons, Finset.filter_insert, List.countP_cons]
          by_cases hx : x ∈ (L[i]).walk.support
          · rw [if_pos hx, Finset.card_insert_of_notMem (by simp [h1.1]), ih h1.2,
              decide_eq_true hx]
            simp
          · rw [if_neg hx, ih h1.2, decide_eq_false hx]
            simp
      rw [hfin, hcnt_eq _ hnd_fr]
    have hle : ext.length ≤ S.card := by
      calc ext.length = (ext.map Prod.snd).length := (List.length_map _).symm
        _ = (ext.map Prod.snd).toFinset.card := (List.toFinset_card_of_nodup hnd_i).symm
        _ ≤ S.card := Finset.card_le_card hsub
    omega
  rcases hex with ⟨⟨w₀, i₀⟩, hmem, hnot⟩
  have hnd_ext : ext.Nodup := hnd_i.of_map Prod.snd
  let ext_rest := ext.erase (w₀, i₀)
  have hsub : ext_rest.Sublist ext := List.erase_sublist
  have hlen : ext_rest.length + 1 = ext.length := by
    rw [List.length_erase_of_mem hmem]
    have hpos : 0 < ext.length := List.length_pos_of_mem hmem
    omega
  have hnot_mem_rest : (w₀, i₀) ∉ ext_rest := by
    have hgen : ∀ (l : List (V × Fin L.length)) (a : V × Fin L.length), l.Nodup → a ∉ l.erase a := by
      intro l a hl
      induction l with
      | nil => simp
      | cons x xs ih =>
        rw [List.nodup_cons] at hl
        by_cases hxa : x = a
        · subst hxa; simpa using hl.1
        · rw [List.erase_cons, if_neg (by simp [hxa])]
          simp only [List.mem_cons, not_or]
          exact ⟨Ne.symm hxa, ih hl.2⟩
    exact hgen ext (w₀, i₀) hnd_ext
  have hw0_not : w₀ ∉ ext_rest.map Prod.fst := by
    intro h
    rcases List.mem_map.mp h with ⟨q, hq, hqw⟩
    have hq_ext : q ∈ ext := List.mem_of_mem_erase hq
    have hqp : q = (w₀, i₀) := by
      rw [List.nodup_iff_injective_getElem] at hnd_v
      obtain ⟨ia, hia, hga⟩ := List.getElem_of_mem hq_ext
      obtain ⟨ib, hib, hgb⟩ := List.getElem_of_mem hmem
      have heq : ia = ib := Fin.mk.inj (@hnd_v ⟨ia, by simpa using hia⟩ ⟨ib, by simpa using hib⟩
        (by simpa [hga, hgb] using hqw))
      rw [← hga, ← hgb]; congr 1
    exact hnot_mem_rest (hqp ▸ hq)
  have hi0_not : i₀ ∉ ext_rest.map Prod.snd := by
    intro h
    rcases List.mem_map.mp h with ⟨q, hq, hqi⟩
    have hq_ext : q ∈ ext := List.mem_of_mem_erase hq
    have hqp : q = (w₀, i₀) := by
      rw [List.nodup_iff_injective_getElem] at hnd_i
      obtain ⟨ia, hia, hga⟩ := List.getElem_of_mem hq_ext
      obtain ⟨ib, hib, hgb⟩ := List.getElem_of_mem hmem
      have heq : ia = ib := Fin.mk.inj (@hnd_i ⟨ia, by simpa using hia⟩ ⟨ib, by simpa using hib⟩
        (by simpa [hga, hgb] using hqi))
      rw [← hga, ← hgb]; congr 1
    exact hnot_mem_rest (hqp ▸ hq)
  refine ⟨w₀, i₀, ext_rest, hmem, hnot, fun p hp => List.mem_of_mem_erase hp,
    List.nodup_cons.mpr ⟨hw0_not, (hsub.map Prod.fst).nodup hnd_v⟩,
    List.nodup_cons.mpr ⟨hi0_not, (hsub.map Prod.snd).nodup hnd_i⟩, ?_, hlen⟩
  ext z
  simp only [List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, List.mem_map]
  constructor
  · rintro (hz | ⟨p, hp, rfl⟩)
    · rw [hz]; exact ⟨(w₀, i₀), hmem, rfl⟩
    · exact ⟨p, List.mem_of_mem_erase hp, rfl⟩
  · rintro ⟨p, hp, rfl⟩
    by_cases hpeq : p = (w₀, i₀)
    · subst hpeq; exact Or.inl rfl
    · exact Or.inr ⟨p, (List.mem_erase_of_ne hpeq).mpr hp, rfl⟩

/-- On any `7`-vertex graph, a degree-`6` vertex is adjacent to EVERY other vertex! -/
lemma neighborFinset_eq_erase_of_deg6_card7 {W : Type*} [Fintype W] [DecidableEq W]
    {B : SimpleGraph W} [DecidableRel B.Adj]
    (hcard : Fintype.card W = 7) {u : W} (hdu : B.degree u = 6) :
    B.neighborFinset u = Finset.univ.erase u := by
  apply Finset.eq_of_subset_of_card_le
  · intro w hw
    exact Finset.mem_erase.mpr ⟨((mem_neighborFinset B u w).mp hw).ne.symm, Finset.mem_univ w⟩
  · rw [B.card_neighborFinset_eq_degree, hdu, Finset.card_erase_of_mem (Finset.mem_univ u),
      Finset.card_univ, hcard]

lemma deg_le_six_of_card7 {W : Type*} [Fintype W] [DecidableEq W]
    (B : SimpleGraph W) [DecidableRel B.Adj] (hcard : Fintype.card W = 7) (v : W) :
    B.degree v ≤ 6 := by
  have hsub : B.neighborFinset v ⊆ Finset.univ.erase v := fun w hw =>
    Finset.mem_erase.mpr ⟨((mem_neighborFinset B v w).mp hw).ne.symm, Finset.mem_univ w⟩
  have hle := Finset.card_le_card hsub
  rw [B.card_neighborFinset_eq_degree, Finset.card_erase_of_mem (Finset.mem_univ v),
    Finset.card_univ, hcard] at hle
  exact hle

/-- **Unified `k ∈ {0, 2, 4}` Universal-Vertex `HalfCleanAt` Lift on `|W| = 7`:**
If `|W| = 7`, `B.degree u = 6`, `u ∉ B₀`, and `B` has at least one odd-degree vertex (i.e. `k(u) ≤ 4`),
then `HalfClean (B.induce {z | z ≠ u})` implies `HalfCleanAt B B₀`! -/
theorem halfCleanAt_deg6_notB0_of_exists_odd_card7 {W : Type*} [Fintype W] [DecidableEq W]
    {B : SimpleGraph W} [DecidableRel B.Adj]
    (hcard : Fintype.card W = 7)
    {u : W} (hdu : B.degree u = 6)
    {B₀ : Finset W} (hB₀_ev : ∀ w ∈ B₀, Even (B.degree w)) (hu_notB₀ : u ∉ B₀)
    (hodd_ex : ∃ o : W, Odd (B.degree o))
    [DecidableRel (B.induce {z : W | z ≠ u}).Adj]
    (hH : HalfClean (B.induce {z : W | z ≠ u})) :
    ∃ L : List (PathPiece B),
      IsCleanDecomp B L ∧
      2 * (B₀ ∩ evenSupport B L).card ≤ B₀.card := by
  classical
  let H := deleteVertexEdges B u
  have hNu : B.neighborFinset u = Finset.univ.erase u :=
    neighborFinset_eq_erase_of_deg6_card7 hcard hdu
  let E_nbrs := (B.neighborFinset u).filter (fun w => Even (B.degree w))
  let O_nbrs := (B.neighborFinset u).filter (fun w => Odd (B.degree w))
  have hEO_card : E_nbrs.card + O_nbrs.card = 6 := by
    have h1 := Finset.card_filter_add_card_filter_not (s := B.neighborFinset u)
      (p := fun w => Even (B.degree w))
    have h2 : (B.neighborFinset u).filter (fun w => ¬ Even (B.degree w)) = O_nbrs := by
      ext w; simp [O_nbrs, Nat.not_even_iff_odd]
    rw [h2, B.card_neighborFinset_eq_degree, hdu] at h1
    exact h1
  have hO_eq_all : O_nbrs = Finset.univ.filter (fun w : W => Odd (B.degree w)) := by
    ext w
    simp only [O_nbrs, hNu, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, true_and]
    constructor
    · exact fun h => h.2
    · intro hw
      refine ⟨?_, hw⟩
      intro hwu; subst hwu
      exact Nat.not_even_iff_odd.mpr hw (hdu ▸ ⟨3, rfl⟩)
  have hO_even : Even O_nbrs.card := by
    rw [hO_eq_all]
    exact even_card_oddVerts B
  have hO_pos : 0 < O_nbrs.card := by
    rcases hodd_ex with ⟨o, ho⟩
    exact Finset.card_pos.mpr ⟨o, hO_eq_all ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ o, ho⟩⟩
  have hO_ge2 : 2 ≤ O_nbrs.card := by rcases hO_even with ⟨m, hm⟩; omega
  have hE_even : Even E_nbrs.card := by rcases hO_even with ⟨m, hm⟩; exact ⟨3 - m, by omega⟩
  have hB0_sub_E : B₀ ⊆ E_nbrs := by
    intro w hw
    have hwu : w ≠ u := fun h => hu_notB₀ (h ▸ hw)
    exact Finset.mem_filter.mpr ⟨hNu ▸ Finset.mem_erase.mpr ⟨hwu, Finset.mem_univ w⟩, hB₀_ev w hw⟩
  have hOu : u ∉ O_nbrs := fun h =>
    B.loopless.irrefl u ((mem_neighborFinset B u u).mp (Finset.mem_filter.mp h).1)
  have hO_evH : ∀ w ∈ O_nbrs, Even (H.degree w) := by
    intro w hw
    have h1 := Finset.mem_filter.mp hw
    have hdeg : H.degree w + 1 = B.degree w :=
      deleteVertexEdges_degree_adj B ((mem_neighborFinset B u w).mp h1.1)
    rcases h1.2 with ⟨m, hm⟩
    exact ⟨m, by omega⟩
  obtain ⟨L_H, hclean_H, hhalf_H⟩ := lift_induce_clean u hH O_nbrs hOu hO_evH
  let Q_hit : Finset W := O_nbrs ∩ evenSupport H L_H
  have hQ_half : 2 * Q_hit.card ≤ O_nbrs.card := hhalf_H
  have hdisj_BQ : Disjoint B₀ Q_hit := by
    rw [Finset.disjoint_left]
    intro w hwB hwQ
    exact Nat.not_even_iff_odd.mpr (Finset.mem_filter.mp (Finset.mem_inter.mp hwQ).1).2 (hB₀_ev w hwB)
  have hB0_ec1 : ∀ w ∈ B₀, endCount L_H w = 1 := by
    intro w hw
    have hwn : w ∈ B.neighborFinset u := (Finset.mem_filter.mp (hB0_sub_E hw)).1
    have hdeg : (deleteVertexEdges B u).degree w + 1 = B.degree w :=
      deleteVertexEdges_degree_adj B ((mem_neighborFinset B u w).mp hwn)
    have hpos : 0 < B.degree w := by
      rw [← B.card_neighborFinset_eq_degree]
      exact Finset.card_pos.mpr ⟨u, (mem_neighborFinset B w u).mpr ((mem_neighborFinset B u w).mp hwn).symm⟩
    rcases hB₀_ev w hw with ⟨m, hm⟩
    exact hclean_H.2.1 w ⟨m - 1, by omega⟩
  have hQ_ec2 : ∀ o ∈ Q_hit, endCount L_H o = 2 := fun o ho =>
    (mem_evenSupport.mp (Finset.mem_inter.mp ho).2).2
  obtain ⟨R', ext, hR'sub, hR'card, hnd_v, hnd_i, hset, hend⟩ :=
    exists_endpoint_matching L_H B₀ Q_hit hdisj_BQ hB0_ec1 hQ_ec2
  -- Trim `R'` to `R_ext` with `R_ext.card ≤ E_nbrs.card / 2` and `B₀.card ≤ 2 * R_ext.card`!
  have hB0_le_E : B₀.card ≤ E_nbrs.card := Finset.card_le_card hB0_sub_E
  obtain ⟨R_ext, hRe_sub_R', hRe_le, hRe_half⟩ :
      ∃ R_ext ⊆ R', R_ext.card ≤ E_nbrs.card / 2 ∧ B₀.card ≤ 2 * R_ext.card := by
    by_cases hle : R'.card ≤ E_nbrs.card / 2
    · exact ⟨R', Finset.Subset.refl _, hle, hR'card⟩
    · obtain ⟨S, hSsub, hScard⟩ :=
        Finset.exists_subset_card_eq (s := R') (n := E_nbrs.card / 2) (by omega)
      rcases hE_even with ⟨m, hm⟩
      exact ⟨S, hSsub, by omega, by omega⟩
  have hRe_sub_B0 : R_ext ⊆ B₀ := hRe_sub_R'.trans hR'sub
  obtain ⟨ext', hnd_v', hnd_i', hset', hend'⟩ :=
    filter_matching_subset ext hnd_v hnd_i hend (R_ext ∪ Q_hit)
      (by rw [hset]; exact Finset.union_subset_union_left hRe_sub_R')
  have hlen_ext' : ext'.length = R_ext.card + Q_hit.card := by
    rw [← List.length_map Prod.fst, ← List.toFinset_card_of_nodup hnd_v', hset',
      Finset.card_union_of_disjoint (Disjoint.mono_left hRe_sub_B0 hdisj_BQ)]
  have hlen_le3 : ext'.length ≤ 3 := by
    rcases hE_even with ⟨me, hme⟩
    rcases hO_even with ⟨mo, hmo⟩
    omega
  have hadj_ext' : ∀ p ∈ ext', B.Adj u p.1 := by
    intro p hp
    have hm : p.1 ∈ R_ext ∪ Q_hit := hset' ▸ List.mem_toFinset.mpr (List.mem_map.mpr ⟨p, hp, rfl⟩)
    rcases Finset.mem_union.mp hm with h1 | h2
    · exact (mem_neighborFinset B u p.1).mp (Finset.mem_filter.mp (hB0_sub_E (hRe_sub_B0 h1))).1
    · exact (mem_neighborFinset B u p.1).mp (Finset.mem_filter.mp (Finset.mem_inter.mp h2).1).1
  -- Shared clean + budget checker from any `L` with `endCount L u ∈ {0, 2}` and exact `hec_nbr`!
  have hverify : ∀ (L : List (PathPiece B)),
      IsPathListDecomp B L →
      (endCount L u = 0 ∨ endCount L u = 2) →
      (∀ w ∈ B.neighborFinset u,
        endCount L w = if w ∈ R_ext ∪ Q_hit then endCount L_H w - 1 else endCount L_H w + 1) →
      IsCleanDecomp B L ∧ 2 * (B₀ ∩ evenSupport B L).card ≤ B₀.card := by
    intro L hdec hec_u hec_nbr
    have hclean_L : IsCleanDecomp B L := by
      refine ⟨hdec, ?_, ?_⟩
      · intro w hw
        have hwu : w ≠ u := fun h => Nat.not_even_iff_odd.mpr (h ▸ hw) (hdu ▸ ⟨3, rfl⟩)
        have hwn : w ∈ B.neighborFinset u := hNu ▸ Finset.mem_erase.mpr ⟨hwu, Finset.mem_univ w⟩
        rw [hec_nbr w hwn]
        have hwO : w ∈ O_nbrs := Finset.mem_filter.mpr ⟨hwn, hw⟩
        have hdeg : H.degree w + 1 = B.degree w :=
          deleteVertexEdges_degree_adj B ((mem_neighborFinset B u w).mp hwn)
        have hwevH : Even (H.degree w) := by rcases hw with ⟨m, hm⟩; exact ⟨m, by omega⟩
        by_cases hm : w ∈ R_ext ∪ Q_hit
        · rw [if_pos hm]
          rcases Finset.mem_union.mp hm with h1 | h2
          · exact absurd hw (Nat.not_odd_iff_even.mpr (hB₀_ev w (hRe_sub_B0 h1)))
          · rw [hQ_ec2 w h2]
        · rw [if_neg hm]
          have hw_notQ : w ∉ Q_hit := fun h => hm (Finset.mem_union_right _ h)
          rcases hclean_H.2.2 w hwevH with h0 | h2
          · omega
          · exact absurd (Finset.mem_inter.mpr ⟨hwO, mem_evenSupport.mpr ⟨hwevH, h2⟩⟩) hw_notQ
      · intro w hw
        by_cases hwu : w = u
        · subst hwu; exact hec_u
        · have hwn : w ∈ B.neighborFinset u := hNu ▸ Finset.mem_erase.mpr ⟨hwu, Finset.mem_univ w⟩
          rw [hec_nbr w hwn]
          have hdeg : H.degree w + 1 = B.degree w :=
            deleteVertexEdges_degree_adj B ((mem_neighborFinset B u w).mp hwn)
          have hpos : 0 < B.degree w := by
            rw [← B.card_neighborFinset_eq_degree]
            exact Finset.card_pos.mpr ⟨u, (mem_neighborFinset B w u).mpr ((mem_neighborFinset B u w).mp hwn).symm⟩
          have hwoddH : Odd (H.degree w) := by rcases hw with ⟨m, hm⟩; exact ⟨m - 1, by omega⟩
          rw [hclean_H.2.1 w hwoddH]
          split_ifs <;> simp
    have hsub_inter : B₀ ∩ evenSupport B L ⊆ B₀ \ R_ext := by
      intro w hw
      rcases Finset.mem_inter.mp hw with ⟨hwB, hwS⟩
      have hwec := (mem_evenSupport.mp hwS).2
      have hwn : w ∈ B.neighborFinset u := (Finset.mem_filter.mp (hB0_sub_E hwB)).1
      refine Finset.mem_sdiff.mpr ⟨hwB, fun hwRe => ?_⟩
      rw [hec_nbr w hwn, if_pos (Finset.mem_union_left _ hwRe), hB0_ec1 w hwB] at hwec
      omega
    have hcard_le : (B₀ ∩ evenSupport B L).card ≤ B₀.card - R_ext.card := by
      calc (B₀ ∩ evenSupport B L).card ≤ (B₀ \ R_ext).card := Finset.card_le_card hsub_inter
        _ = B₀.card - R_ext.card := Finset.card_sdiff_of_subset hRe_sub_B0
    have hRe_le_B0 : R_ext.card ≤ B₀.card := Finset.card_le_card hRe_sub_B0
    exact ⟨hclean_L, by omega⟩
  -- Dispatch: `ext'.length ≤ 2` (`0-cont`) vs `ext'.length = 3` (`1-cont` via `x ∈ O_nbrs \ Q_hit`)!
  by_cases hle2 : ext'.length ≤ 2
  · obtain ⟨L, hdec, hec_u, hec_nbr, _⟩ :=
      insert_vertex_zero_cont u L_H hclean_H.1 ext' hnd_v' hnd_i' hadj_ext' hend'
    refine ⟨L, hverify L hdec (by rw [hec_u, hdu]; omega) (fun w hw => ?_)⟩
    rw [hec_nbr w hw]
    by_cases hm : w ∈ ext'.map Prod.fst
    · rw [if_pos hm, if_pos (hset' ▸ List.mem_toFinset.mpr hm)]
    · rw [if_neg hm, if_neg (fun h => hm (List.mem_toFinset.mp (hset'.symm ▸ h)))]
  · have hlen3 : ext'.length = 3 := by omega
    have hO_sdiff : (O_nbrs \ Q_hit).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hemp
      have hsub : O_nbrs ⊆ Q_hit := Finset.sdiff_eq_empty_iff_subset.mp hemp
      have := Finset.card_le_card hsub
      omega
    rcases hO_sdiff with ⟨x, hx⟩
    have hxO : x ∈ O_nbrs := (Finset.mem_sdiff.mp hx).1
    have hx_notQ : x ∉ Q_hit := (Finset.mem_sdiff.mp hx).2
    have hux : B.Adj u x := (mem_neighborFinset B u x).mp (Finset.mem_filter.mp hxO).1
    have hx_oddB : Odd (B.degree x) := (Finset.mem_filter.mp hxO).2
    have hx_degB_le5 : B.degree x ≤ 5 := by
      have hle6 := deg_le_six_of_card7 B hcard x
      rcases hx_oddB with ⟨m, hm⟩
      omega
    have hx_degH_le4 : (deleteVertexEdges B u).degree x ≤ 4 := by
      have := deleteVertexEdges_degree_adj B hux; omega
    have hx_ecH0 : endCount L_H x = 0 := by
      rcases hclean_H.2.2 x (hO_evH x hxO) with h0 | h2
      · exact h0
      · exact absurd (Finset.mem_inter.mpr ⟨hxO, mem_evenSupport.mpr ⟨hO_evH x hxO, h2⟩⟩) hx_notQ
    obtain ⟨w₀, i₀, ext_rest, hp0_mem, hx_not_supp, hrest_mem, hnd_v1, hnd_i1, hset1, hlen1⟩ :=
      exists_avoiding_in_matching hclean_H.1.1 ext' hnd_v' hnd_i' x (by omega)
    have hx_not_ext : x ∉ w₀ :: ext_rest.map Prod.fst := by
      intro h
      have hm : x ∈ R_ext ∪ Q_hit := hset' ▸ hset1 ▸ List.mem_toFinset.mpr h
      rcases Finset.mem_union.mp hm with h1 | h2
      · exact Nat.not_even_iff_odd.mpr hx_oddB (hB₀_ev x (hRe_sub_B0 h1))
      · exact hx_notQ h2
    obtain ⟨L, hdec, hec_u, hec_nbr, _⟩ :=
      insert_vertex_one_cont u L_H hclean_H.1 w₀ i₀ ext_rest x hnd_v1 hnd_i1
        (hadj_ext' (w₀, i₀) hp0_mem) hux (fun p hp => hadj_ext' p (hrest_mem p hp))
        (hend' (w₀, i₀) hp0_mem) (fun p hp => hend' p (hrest_mem p hp))
        hx_not_ext hx_not_supp
    refine ⟨L, hverify L hdec (by rw [hec_u, hdu]; omega) (fun w hw => ?_)⟩
    rw [hec_nbr w hw]
    by_cases hm : w ∈ w₀ :: ext_rest.map Prod.fst
    · rw [if_pos hm, if_pos (hset' ▸ hset1 ▸ List.mem_toFinset.mpr hm)]
    · rw [if_neg hm, if_neg (fun h => hm (List.mem_toFinset.mp (hset1.symm ▸ hset'.symm ▸ h)))]

/-- **Universal `HalfCleanAt` for EVERY universal vertex `u ∉ B₀` on `|W| = 7`:**
Combines `halfCleanAt_deg6_notB0_of_exists_odd_card7` (`k ≤ 4`) with
`C3H2BookProofs7And8.halfClean_deg6_allEven_notB0_of_induce` (`k = 6`). -/
theorem halfCleanAt_deg6_notB0_card_seven {W : Type*} [Fintype W] [DecidableEq W]
    {B : SimpleGraph W} [DecidableRel B.Adj]
    (hcard : Fintype.card W = 7)
    {u : W} (hdu : B.degree u = 6)
    {B₀ : Finset W} (hB₀_ev : ∀ w ∈ B₀, Even (B.degree w)) (hu_notB₀ : u ∉ B₀)
    [DecidableRel (B.induce {z : W | z ≠ u}).Adj]
    (hH : HalfClean (B.induce {z : W | z ≠ u})) :
    ∃ L : List (PathPiece B),
      IsCleanDecomp B L ∧
      2 * (B₀ ∩ evenSupport B L).card ≤ B₀.card := by
  by_cases hodd : ∃ o : W, Odd (B.degree o)
  · exact halfCleanAt_deg6_notB0_of_exists_odd_card7 hcard hdu hB₀_ev hu_notB₀ hodd hH
  · push Not at hodd
    have hall_ev : ∀ w : W, B.Adj u w → Even (B.degree w) := fun w _ =>
      Nat.not_odd_iff_even.mp (hodd w)
    exact halfClean_deg6_allEven_notB0_of_induce (deg_le_six_of_card7 B hcard) hdu
      hall_ev hB₀_ev hu_notB₀ hH

/-- **1-Line Parity Lemma:** If `|B₀|` is EVEN and `u ∈ B₀` has `B.degree u = 6`,
`halfCleanAt_deg6_notB0_card_seven` applied to `B₀.erase u` ALREADY yields `HalfCleanAt B B₀`! -/
theorem halfCleanAt_deg6_even_card_seven {W : Type*} [Fintype W] [DecidableEq W]
    {B : SimpleGraph W} [DecidableRel B.Adj]
    (hcard : Fintype.card W = 7)
    {u : W} (hdu : B.degree u = 6)
    {B₀ : Finset W} (hB₀_ev : ∀ w ∈ B₀, Even (B.degree w))
    (huB₀ : u ∈ B₀) (hB₀_even : Even B₀.card)
    [DecidableRel (B.induce {z : W | z ≠ u}).Adj]
    (hH : HalfClean (B.induce {z : W | z ≠ u})) :
    ∃ L : List (PathPiece B),
      IsCleanDecomp B L ∧
      2 * (B₀ ∩ evenSupport B L).card ≤ B₀.card := by
  obtain ⟨L, hclean, hhalf⟩ :=
    halfCleanAt_deg6_notB0_card_seven hcard hdu
      (fun w hw => hB₀_ev w (Finset.erase_subset u B₀ hw))
      (Finset.notMem_erase u B₀) hH
  have hsub : B₀ ∩ evenSupport B L ⊆ insert u (B₀.erase u ∩ evenSupport B L) := by
    intro w hw
    rcases Finset.mem_inter.mp hw with ⟨hwB, hwS⟩
    by_cases hwu : w = u
    · exact Finset.mem_insert.mpr (Or.inl hwu)
    · exact Finset.mem_insert_of_mem (Finset.mem_inter.mpr ⟨Finset.mem_erase.mpr ⟨hwu, hwB⟩, hwS⟩)
  have hle : (B₀ ∩ evenSupport B L).card ≤ (B₀.erase u ∩ evenSupport B L).card + 1 :=
    (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
  have her : (B₀.erase u).card + 1 = B₀.card := Finset.card_erase_add_one huB₀
  rcases hB₀_even with ⟨m, hm⟩
  exact ⟨L, hclean, by omega⟩

/-- **Slack Split Bound:** Strengthening `clean_split_bound_pub` by `-1` whenever there exists
a slack vertex `v₀ ∈ univ.erase y` with either `(Even (deg v₀) ∧ t v₀ = 2)` or
`(Odd (deg v₀) ∧ t v₀ = 1)`. -/
theorem clean_split_bound_with_slack {W : Type*} [Fintype W] [DecidableEq W]
    {B : SimpleGraph W} [DecidableRel B.Adj]
    (hpos_ev : ∀ v : W, Even (B.degree v) → ∃ u : W, B.Adj v u)
    {L₀ : List (PathPiece B)} (hclean : IsCleanDecomp B L₀)
    (y : W) (t : W → ℕ) (ht : ∀ v : W, v ≠ y → t v ≤ 2)
    (v₀ : W) (hv₀ : v₀ ∈ Finset.univ.erase y)
    (hslack : (Even (B.degree v₀) ∧ t v₀ = 2) ∨ (Odd (B.degree v₀) ∧ t v₀ = 1)) :
    ∃ L : List (PathPiece B),
      IsPathListDecomp B L ∧
      endCount L y = endCount L₀ y ∧
      (∑ v ∈ Finset.univ.erase y, Nat.dist (endCount L v) (t v)) +
        ((Finset.univ.erase y).filter (fun v : W => Even (B.degree v) ∧ t v = 0)).card + 1 ≤
        (Finset.univ.erase y).card +
          2 * (((Finset.univ.erase y).filter (fun v : W => Even (B.degree v) ∧ t v = 0)) ∩
            evenSupport B L₀).card := by
  classical
  let B₀ := (Finset.univ.erase y).filter (fun v : W => Even (B.degree v) ∧ t v = 0)
  let S := evenSupport B L₀
  let A := (Finset.univ.erase y).filter (fun v : W => Even (B.degree v) ∧ t v = 2 ∧ v ∉ S)
  have hA_adj : ∀ w ∈ A, ∃ u : W, B.Adj w u := fun w hw => hpos_ev w (Finset.mem_filter.mp hw).2.1
  have hA_zero : ∀ w ∈ A, endCount L₀ w = 0 := by
    intro w hw
    have hw' := (Finset.mem_filter.mp hw).2
    rcases hclean.2.2 w hw'.1 with h0 | h2
    · exact h0
    · exact absurd (mem_evenSupport.mpr ⟨hw'.1, h2⟩) hw'.2.2
  obtain ⟨L, hL, hLA, hLnotA⟩ := split_at_finset A hclean.1 hA_adj hA_zero
  have hy_notA : y ∉ A := fun h => (Finset.mem_erase.mp (Finset.mem_filter.mp h).1).1 rfl
  refine ⟨L, hL, hLnotA y hy_notA, ?_⟩
  have hpt : ∀ v ∈ Finset.univ.erase y,
      Nat.dist (endCount L v) (t v) + (if v ∈ B₀ then 1 else 0) + (if v = v₀ then 1 else 0) ≤
        1 + (if v ∈ B₀ ∩ S then 2 else 0) := by
    intro v hv
    have hvy : v ≠ y := (Finset.mem_erase.mp hv).1
    have htv : t v ≤ 2 := ht v hvy
    by_cases hvv0 : v = v₀
    · subst hvv0
      have hv_notB0 : v ∉ B₀ := by
        intro h
        have h' := (Finset.mem_filter.mp h).2
        rcases hslack with ⟨_, h2⟩ | ⟨hodd, _⟩
        · omega
        · exact Nat.not_even_iff_odd.mpr hodd h'.1
      have hdist0 : Nat.dist (endCount L v) (t v) = 0 := by
        rcases hslack with ⟨hev, ht2⟩ | ⟨hodd, ht1⟩
        · by_cases hvS : v ∈ S
          · have hv_notA : v ∉ A := by simp [A, hvS]
            rw [hLnotA v hv_notA, (mem_evenSupport.mp hvS).2, ht2]; rfl
          · have hvA : v ∈ A := Finset.mem_filter.mpr ⟨hv, hev, ht2, hvS⟩
            rw [hLA v hvA, ht2]; rfl
        · have hv_notA : v ∉ A := fun h => Nat.not_even_iff_odd.mpr hodd (Finset.mem_filter.mp h).2.1
          rw [hLnotA v hv_notA, hclean.2.1 v hodd, ht1]; rfl
      rw [hdist0, if_neg hv_notB0, if_pos rfl]
      omega
    · rw [if_neg hvv0, Nat.add_zero]
      by_cases hev : Even (B.degree v)
      · have ht_cases : t v = 0 ∨ t v = 1 ∨ t v = 2 := by omega
        rcases ht_cases with ht0 | ht1 | ht2
        · have hvB0 : v ∈ B₀ := Finset.mem_filter.mpr ⟨hv, hev, ht0⟩
          have hv_notA : v ∉ A := by simp [A, ht0]
          rw [hLnotA v hv_notA, ht0, if_pos hvB0]
          by_cases hvS : v ∈ S
          · rw [if_pos (Finset.mem_inter.mpr ⟨hvB0, hvS⟩), (mem_evenSupport.mp hvS).2]
            simp [Nat.dist]
          · rw [if_neg (fun h => hvS (Finset.mem_inter.mp h).2)]
            rcases hclean.2.2 v hev with h0 | h2
            · rw [h0]; simp [Nat.dist]
            · exact absurd (mem_evenSupport.mpr ⟨hev, h2⟩) hvS
        · have hv_notB0 : v ∉ B₀ := by simp [B₀, ht1]
          have hv_notA : v ∉ A := by simp [A, ht1]
          rw [hLnotA v hv_notA, ht1, if_neg hv_notB0]
          rcases hclean.2.2 v hev with h0 | h2
          · rw [h0]; simp [Nat.dist]
          · rw [h2]; simp [Nat.dist]
        · have hv_notB0 : v ∉ B₀ := by simp [B₀, ht2]
          rw [ht2, if_neg hv_notB0]
          by_cases hvS : v ∈ S
          · have hv_notA : v ∉ A := by simp [A, hvS]
            rw [hLnotA v hv_notA, (mem_evenSupport.mp hvS).2]; simp [Nat.dist]
          · have hvA : v ∈ A := Finset.mem_filter.mpr ⟨hv, hev, ht2, hvS⟩
            rw [hLA v hvA]; simp [Nat.dist]
      · have hodd : Odd (B.degree v) := Nat.not_even_iff_odd.mp hev
        have hv_notB0 : v ∉ B₀ := fun h => hev (Finset.mem_filter.mp h).2.1
        have hv_notA : v ∉ A := fun h => hev (Finset.mem_filter.mp h).2.1
        rw [hLnotA v hv_notA, hclean.2.1 v hodd, if_neg hv_notB0]
        have : Nat.dist 1 (t v) ≤ 1 := by
          rcases (show t v = 0 ∨ t v = 1 ∨ t v = 2 by omega) with h | h | h <;> simp [h, Nat.dist]
        omega
  have hsum := Finset.sum_le_sum hpt
  simp only [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one] at hsum
  have hs1 : ∑ v ∈ Finset.univ.erase y, (if v ∈ B₀ then 1 else 0) = B₀.card := by
    rw [← Finset.card_filter]
    congr 1; ext v; simp [B₀]
  have hs2 : ∑ v ∈ Finset.univ.erase y, (if v = v₀ then 1 else 0) = 1 := by
    rw [Finset.sum_eq_single v₀]
    · simp
    · intro v _ hne; simp [hne]
    · intro h; exact absurd hv₀ h
  have hs3 : ∑ v ∈ Finset.univ.erase y, (if v ∈ B₀ ∩ S then 2 else 0) = 2 * (B₀ ∩ S).card := by
    have hfilt : (Finset.univ.erase y).filter (fun v => v ∈ B₀ ∩ S) = B₀ ∩ S := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_inter, B₀]
      tauto
    rw [← Finset.sum_filter, hfilt, Finset.sum_const, smul_eq_mul, mul_comm]
  rw [hs1, hs2, hs3] at hsum
  exact hsum

/- ## Section 5: The 8 Explicit Decompositions for the Sole Exceptional `n = 7` Family -/

/-- Build a `PathPiece` from a concrete vertex list on `Fin 7` whose consecutive pairs are
adjacent and whose vertices are nodup (length ≥ 2). -/
private def mkFin7Walk (G : SimpleGraph (Fin 7)) :
    (l : List (Fin 7)) → (hl : 2 ≤ l.length) →
    (hadj : ∀ (k : ℕ) (hk : k + 1 < l.length), G.Adj l[k] l[k + 1]) →
    G.Walk l[0] (l[l.length - 1])
  | [a, b], _, hadj => Walk.cons (hadj 0 (by omega)) Walk.nil
  | a :: b :: c :: rest, _, hadj =>
    Walk.cons (hadj 0 (by simp))
      (mkFin7Walk G (b :: c :: rest) (by simp) (fun k hk => hadj (k + 1) (by simpa using hk)))

private lemma mkFin7Walk_support (G : SimpleGraph (Fin 7)) :
    ∀ (l : List (Fin 7)) (hl : 2 ≤ l.length)
      (hadj : ∀ (k : ℕ) (hk : k + 1 < l.length), G.Adj l[k] l[k + 1]),
      (mkFin7Walk G l hl hadj).support = l
  | [a, b], _, _ => rfl
  | a :: b :: c :: rest, _, hadj => by
    simp only [mkFin7Walk, Walk.support_cons, mkFin7Walk_support G (b :: c :: rest),
      List.getElem_cons_zero]

private def listAdjEdges : List (Fin 7) → List (Sym2 (Fin 7))
  | [] => []
  | [_] => []
  | a :: b :: rest => s(a, b) :: listAdjEdges (b :: rest)

private lemma mkFin7Walk_edges (G : SimpleGraph (Fin 7)) :
    ∀ (l : List (Fin 7)) (hl : 2 ≤ l.length)
      (hadj : ∀ (k : ℕ) (hk : k + 1 < l.length), G.Adj l[k] l[k + 1]),
      (mkFin7Walk G l hl hadj).edges = listAdjEdges l
  | [a, b], _, _ => rfl
  | a :: b :: c :: rest, _, hadj => by
    simp only [mkFin7Walk, Walk.edges_cons, listAdjEdges, mkFin7Walk_edges G (b :: c :: rest),
      List.getElem_cons_zero, List.getElem_cons_succ]

private def mkFin7Piece (G : SimpleGraph (Fin 7)) (l : List (Fin 7))
    (hl : 2 ≤ l.length) (hnd : l.Nodup)
    (hadj : ∀ (k : ℕ) (hk : k + 1 < l.length), G.Adj l[k] l[k + 1]) : PathPiece G :=
  let w := mkFin7Walk G l hl hadj
  have hpath : w.IsPath := by
    rw [Walk.isPath_def, mkFin7Walk_support]; exact hnd
  have hne : l[0] ≠ l[l.length - 1] := by
    intro h
    rw [List.nodup_iff_injective_getElem] at hnd
    have := Fin.mk.inj (@hnd ⟨0, by omega⟩ ⟨l.length - 1, by omega⟩ h)
    omega
  ⟨l[0], l[l.length - 1], w, hpath, hne⟩

/-- Kernel-decidable checker turning a list of vertex lists on `Fin 7` into a verified
`IsPathListDecomp`! -/
private lemma isPathListDecomp_of_fin7_lists (G : SimpleGraph (Fin 7)) [DecidableRel G.Adj]
    (ls : List (List (Fin 7)))
    (hlen : ∀ l ∈ ls, 2 ≤ l.length)
    (hnd : ∀ l ∈ ls, l.Nodup)
    (hadj : ∀ l ∈ ls, ∀ (k : ℕ) (hk : k + 1 < l.length), G.Adj l[k] l[k + 1])
    (hedges_nd : (ls.flatMap listAdjEdges).Nodup)
    (hcover : ∀ a b : Fin 7, G.Adj a b → s(a, b) ∈ ls.flatMap listAdjEdges) :
    ∃ L : List (PathPiece G),
      IsPathListDecomp G L ∧
      (∀ z : Fin 7, endCount L z =
        (ls.map (fun l => (if l.head! = z then 1 else 0) + (if l.getLast! = z then 1 else 0))).sum) := by
  let L : List (PathPiece G) :=
    ls.attach.map (fun ⟨l, hl⟩ => mkFin7Piece G l (hlen l hl) (hnd l hl) (hadj l hl))
  have hpiece_edges : ∀ (l : List (Fin 7)) (hl : l ∈ ls),
      (mkFin7Piece G l (hlen l hl) (hnd l hl) (hadj l hl)).walk.edges = listAdjEdges l :=
    fun l hl => mkFin7Walk_edges G l (hlen l hl) (hadj l hl)
  have hpd : PairwiseEdgeDisj L := by
    rw [PairwiseEdgeDisj, List.pairwise_iff_getElem]
    intro i j hi hj hij
    have hi' : i < ls.length := by simpa [L] using hi
    have hj' : j < ls.length := by simpa [L] using hj
    have hgi : L[i] = mkFin7Piece G ls[i] (hlen _ (List.getElem_mem hi'))
        (hnd _ (List.getElem_mem hi')) (hadj _ (List.getElem_mem hi')) := by
      simp [L]
    have hgj : L[j] = mkFin7Piece G ls[j] (hlen _ (List.getElem_mem hj'))
        (hnd _ (List.getElem_mem hj')) (hadj _ (List.getElem_mem hj')) := by
      simp [L]
    rw [hgi, hgj, Set.disjoint_left]
    intro e hei hej
    rw [Walk.mem_edges_toSubgraph, hpiece_edges _ (List.getElem_mem hi')] at hei
    rw [Walk.mem_edges_toSubgraph, hpiece_edges _ (List.getElem_mem hj')] at hej
    -- Both `listAdjEdges ls[i]` and `listAdjEdges ls[j]` are disjoint because `ls.flatMap listAdjEdges` is Nodup!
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
        have hmem := hcover a b hab
        rcases List.mem_flatMap.mp hmem with ⟨l, hl, hel⟩
        refine ⟨mkFin7Piece G l (hlen l hl) (hnd l hl) (hadj l hl),
          List.mem_map.mpr ⟨⟨l, hl⟩, List.mem_attach _ _, rfl⟩, ?_⟩
        rw [Walk.mem_edges_toSubgraph, hpiece_edges l hl]; exact hel
  have hec : ∀ z : Fin 7, endCount L z =
      (ls.map (fun l => (if l.head! = z then 1 else 0) + (if l.getLast! = z then 1 else 0))).sum := by
    intro z
    have hgetLast : ∀ (l : List (Fin 7)) (hl : 1 ≤ l.length), l[l.length - 1] = l.getLast! := by
      intro l
      induction l with
      | nil => intro hl; simp at hl
      | cons x xs ih =>
        cases xs with
        | nil => intro _; rfl
        | cons y ys =>
          intro _
          have h1 := ih (by simp)
          simpa using h1
    have hsub : ∀ (xs : List {l // l ∈ ls}),
        endCount (xs.map (fun ⟨l, hl⟩ => mkFin7Piece G l (hlen l hl) (hnd l hl) (hadj l hl))) z =
          (xs.map (fun ⟨l, _⟩ => (if l.head! = z then 1 else 0) + (if l.getLast! = z then 1 else 0))).sum := by
      intro xs
      induction xs with
      | nil => simp [endCount]
      | cons x rest ih =>
        rcases x with ⟨l, hl⟩
        rw [List.map_cons, endCount_cons_add, ih, List.map_cons, List.sum_cons]
        have hlen_l := hlen l hl
        have hhead : l[0] = l.head! := by
          cases l with | nil => simp at hlen_l | cons _ _ => rfl
        have hlast : l[l.length - 1] = l.getLast! := hgetLast l (by omega)
        simp only [mkFin7Piece, hhead, hlast]
    have hmap_eq : ls.attach.map (fun x : {l // l ∈ ls} =>
          (if x.1.head! = z then 1 else 0) + (if x.1.getLast! = z then 1 else 0)) =
        ls.map (fun l => (if l.head! = z then 1 else 0) + (if l.getLast! = z then 1 else 0)) :=
      List.attach_map_val (l := ls) (f := fun l => (if l.head! = z then 1 else 0) + (if l.getLast! = z then 1 else 0))
    rw [← hmap_eq]
    exact hsub ls.attach
  exact ⟨L, ⟨hpd, hu⟩, hec⟩

/-- The 8 Eulerian 4-vertex graphs on `{3, 4, 5, 6}` extended by universal `0, 1` and `y = 2`
adjacent to `{0, 1, 3, 4}`! -/
private def excFin7Graph (b34 b35 b36 b45 b46 b56 : Bool) : SimpleGraph (Fin 7) where
  Adj a b :=
    a ≠ b ∧ (
      a = 0 ∨ b = 0 ∨
      a = 1 ∨ b = 1 ∨
      (a = 2 ∧ (b = 3 ∨ b = 4)) ∨ (b = 2 ∧ (a = 3 ∨ a = 4)) ∨
      (b34 ∧ ((a = 3 ∧ b = 4) ∨ (a = 4 ∧ b = 3))) ∨
      (b35 ∧ ((a = 3 ∧ b = 5) ∨ (a = 5 ∧ b = 3))) ∨
      (b36 ∧ ((a = 3 ∧ b = 6) ∨ (a = 6 ∧ b = 3))) ∨
      (b45 ∧ ((a = 4 ∧ b = 5) ∨ (a = 5 ∧ b = 4))) ∨
      (b46 ∧ ((a = 4 ∧ b = 6) ∨ (a = 6 ∧ b = 4))) ∨
      (b56 ∧ ((a = 5 ∧ b = 6) ∨ (a = 6 ∧ b = 5))))
  symm := ⟨fun _ _ ⟨hne, h⟩ => ⟨hne.symm, by
    rcases h with h | h | h | h | h | h | ⟨hb, h⟩ | ⟨hb, h⟩ | ⟨hb, h⟩ | ⟨hb, h⟩ | ⟨hb, h⟩ | ⟨hb, h⟩
    · exact Or.inr (Or.inl h)
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hb, h.symm.imp And.symm And.symm⟩))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hb, h.symm.imp And.symm And.symm⟩)))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hb, h.symm.imp And.symm And.symm⟩))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hb, h.symm.imp And.symm And.symm⟩)))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hb, h.symm.imp And.symm And.symm⟩))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hb, h.symm.imp And.symm And.symm⟩))))))))))⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ => hne rfl⟩

private instance instDecExcFin7 (b34 b35 b36 b45 b46 b56 : Bool) :
    DecidableRel (excFin7Graph b34 b35 b36 b45 b46 b56).Adj := by
  intro a b; unfold excFin7Graph; infer_instance

private def excTarget (v : Fin 7) : ℕ := if v = 6 then 1 else 0

/-- Helper verifying ONE explicit vertex-list decomposition on `excFin7Graph` by kernel `decide`! -/
private lemma check_exc_fin7 (b34 b35 b36 b45 b46 b56 : Bool) (ls : List (List (Fin 7)))
    (hlen : ∀ l ∈ ls, 2 ≤ l.length)
    (hnd : ∀ l ∈ ls, l.Nodup)
    (hadj : ∀ l ∈ ls, ∀ k : Fin (l.length - 1),
      (excFin7Graph b34 b35 b36 b45 b46 b56).Adj (l[k.val]'(by omega)) (l[k.val + 1]'(by omega)))
    (hedges_nd : (ls.flatMap listAdjEdges).Nodup)
    (hcover : ∀ a b : Fin 7, (excFin7Graph b34 b35 b36 b45 b46 b56).Adj a b →
      s(a, b) ∈ ls.flatMap listAdjEdges)
    (hec2 : (ls.map (fun l => (if l.head! = (2 : Fin 7) then 1 else 0) +
      (if l.getLast! = (2 : Fin 7) then 1 else 0))).sum = 2)
    (hphi : ∑ v ∈ (Finset.univ : Finset (Fin 7)).erase 2,
      Nat.dist ((ls.map (fun l => (if l.head! = v then 1 else 0) +
        (if l.getLast! = v then 1 else 0))).sum) (excTarget v) ≤ 5) :
    ∃ L : List (PathPiece (excFin7Graph b34 b35 b36 b45 b46 b56)),
      IsPathListDecomp (excFin7Graph b34 b35 b36 b45 b46 b56) L ∧
      (∑ v ∈ (Finset.univ : Finset (Fin 7)).erase 2, Nat.dist (endCount L v) (excTarget v)) ≤ 6 ∧
      endCount L 2 +
        (∑ v ∈ (Finset.univ : Finset (Fin 7)).erase 2, Nat.dist (endCount L v) (excTarget v)) ≤ 8 := by
  obtain ⟨L, hdec, hec⟩ :=
    isPathListDecomp_of_fin7_lists (excFin7Graph b34 b35 b36 b45 b46 b56) ls hlen hnd
      (fun l hl k hk => hadj l hl ⟨k, by omega⟩) hedges_nd hcover
  refine ⟨L, hdec, ?_, ?_⟩
  · have hsum_eq : ∑ v ∈ (Finset.univ : Finset (Fin 7)).erase 2, Nat.dist (endCount L v) (excTarget v) =
        ∑ v ∈ (Finset.univ : Finset (Fin 7)).erase 2,
          Nat.dist ((ls.map (fun l => (if l.head! = v then 1 else 0) +
            (if l.getLast! = v then 1 else 0))).sum) (excTarget v) :=
      Finset.sum_congr rfl (fun v _ => by rw [hec v])
    omega
  · have hsum_eq : ∑ v ∈ (Finset.univ : Finset (Fin 7)).erase 2, Nat.dist (endCount L v) (excTarget v) =
        ∑ v ∈ (Finset.univ : Finset (Fin 7)).erase 2,
          Nat.dist ((ls.map (fun l => (if l.head! = v then 1 else 0) +
            (if l.getLast! = v then 1 else 0))).sum) (excTarget v) :=
      Finset.sum_congr rfl (fun v _ => by rw [hec v])
    rw [hec 2, hec2, hsum_eq]
    omega

/-- **All 8 Eulerian 4-vertex configurations on `Fin 7` verified by kernel `decide`!** -/
theorem excFin7_all_eight (b34 b35 b36 b45 b46 b56 : Bool)
    (he3 : Even ((if b34 then 1 else 0) + (if b35 then 1 else 0) + (if b36 then 1 else 0)))
    (he4 : Even ((if b34 then 1 else 0) + (if b45 then 1 else 0) + (if b46 then 1 else 0)))
    (he5 : Even ((if b35 then 1 else 0) + (if b45 then 1 else 0) + (if b56 then 1 else 0)))
    (he6 : Even ((if b36 then 1 else 0) + (if b46 then 1 else 0) + (if b56 then 1 else 0))) :
    ∃ L : List (PathPiece (excFin7Graph b34 b35 b36 b45 b46 b56)),
      IsPathListDecomp (excFin7Graph b34 b35 b36 b45 b46 b56) L ∧
      (∑ v ∈ (Finset.univ : Finset (Fin 7)).erase 2, Nat.dist (endCount L v) (excTarget v)) ≤ 6 ∧
      endCount L 2 +
        (∑ v ∈ (Finset.univ : Finset (Fin 7)).erase 2, Nat.dist (endCount L v) (excTarget v)) ≤ 8 := by
  cases b34 <;> cases b35 <;> cases b36 <;> cases b45 <;> cases b46 <;> cases b56
  all_goals
    first
    | (exfalso; simp_all [Nat.even_iff]; done)
    | (apply check_exc_fin7 _ _ _ _ _ _ [[6, 0, 5, 1, 3, 2], [6, 1, 0, 4, 2], [3, 0, 2, 1, 4]] <;> decide)
    | (apply check_exc_fin7 _ _ _ _ _ _ [[6, 0, 5, 1, 3, 2], [6, 1, 0, 4, 2], [5, 3, 0, 2, 1, 4], [3, 4, 5]] <;> decide)
    | (apply check_exc_fin7 _ _ _ _ _ _ [[6, 0, 5, 1, 3, 2], [3, 6, 1, 0, 4, 2], [3, 0, 2, 1, 4], [3, 4, 6]] <;> decide)
    | (apply check_exc_fin7 _ _ _ _ _ _ [[6, 0, 5, 1, 3, 2], [3, 5, 6, 1, 0, 4, 2], [3, 0, 2, 1, 4], [3, 6]] <;> decide)
    | (apply check_exc_fin7 _ _ _ _ _ _ [[6, 0, 5, 1, 4, 2], [4, 5, 6, 1, 0, 3, 2], [4, 0, 2, 1, 3], [4, 6]] <;> decide)
    | (apply check_exc_fin7 _ _ _ _ _ _ [[6, 0, 5, 1, 3, 2], [5, 6, 1, 0, 4, 2], [3, 0, 2, 1, 4], [6, 3, 4, 5]] <;> decide)
    | (apply check_exc_fin7 _ _ _ _ _ _ [[6, 0, 5, 1, 3, 2], [5, 6, 1, 0, 4, 2], [3, 0, 2, 1, 4], [6, 4, 3, 5]] <;> decide)
    | (apply check_exc_fin7 _ _ _ _ _ _ [[6, 0, 5, 1, 3, 2], [5, 3, 6, 1, 0, 4, 2], [3, 0, 2, 1, 4], [5, 4, 6]] <;> decide)

/-- Transport `excFin7_all_eight` to an arbitrary 7-vertex graph `B` matching the sole
exceptional configuration (`u₁, u₂` universal, `N(y) = {u₁, u₂, o₁, o₂}`, `o₁, o₂` odd,
`w, z` even, `t = 0` on `{u₁, u₂, o₁, o₂, w}`, `t(z) = 1`). -/
theorem pTree_at_exceptional_card7 {W : Type*} [Fintype W] [DecidableEq W]
    {B : SimpleGraph W} [DecidableRel B.Adj]
    (hcard : Fintype.card W = 7)
    (u₁ u₂ y o₁ o₂ w z : W)
    (hnd : [u₁, u₂, y, o₁, o₂, w, z].Nodup)
    (hdu1 : B.degree u₁ = 6) (hdu2 : B.degree u₂ = 6)
    (hNy : B.neighborFinset y = {u₁, u₂, o₁, o₂})
    (ho1 : Odd (B.degree o₁)) (ho2 : Odd (B.degree o₂))
    (hw : Even (B.degree w)) (hz : Even (B.degree z))
    (t : W → ℕ)
    (ht_u1 : t u₁ = 0) (ht_u2 : t u₂ = 0) (ht_o1 : t o₁ = 0) (ht_o2 : t o₂ = 0)
    (ht_w : t w = 0) (ht_z : t z = 1) :
    ∃ L : List (PathPiece B),
      IsPathListDecomp B L ∧
      (∑ v ∈ Finset.univ.erase y, Nat.dist (endCount L v) (t v)) ≤ 6 ∧
      endCount L y + (∑ v ∈ Finset.univ.erase y, Nat.dist (endCount L v) (t v)) ≤ 8 := by
  classical
  let ls7 : List W := [u₁, u₂, y, o₁, o₂, w, z]
  have hlen7 : ls7.length = 7 := rfl
  let f : Fin 7 → W := fun i => ls7[i.val]'(by omega)
  have hf_inj : Function.Injective f := by
    intro a b hab
    rw [List.nodup_iff_injective_getElem] at hnd
    have := @hnd ⟨a.val, by simp⟩ ⟨b.val, by simp⟩ hab
    exact Fin.ext (Fin.mk.inj this)
  have hf_bij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, by rw [Fintype.card_fin, hcard]⟩
  let eqv : Fin 7 ≃ W := Equiv.ofBijective f hf_bij
  have heqv_vals : eqv 0 = u₁ ∧ eqv 1 = u₂ ∧ eqv 2 = y ∧ eqv 3 = o₁ ∧ eqv 4 = o₂ ∧ eqv 5 = w ∧ eqv 6 = z :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  let b34 : Bool := decide (B.Adj o₁ o₂)
  let b35 : Bool := decide (B.Adj o₁ w)
  let b36 : Bool := decide (B.Adj o₁ z)
  let b45 : Bool := decide (B.Adj o₂ w)
  let b46 : Bool := decide (B.Adj o₂ z)
  let b56 : Bool := decide (B.Adj w z)
  have hNu1 := neighborFinset_eq_erase_of_deg6_card7 hcard hdu1
  have hNu2 := neighborFinset_eq_erase_of_deg6_card7 hcard hdu2
  have hadj_u1 : ∀ v : W, v ≠ u₁ → B.Adj u₁ v := fun v hv =>
    (mem_neighborFinset B u₁ v).mp (hNu1 ▸ Finset.mem_erase.mpr ⟨hv, Finset.mem_univ v⟩)
  have hadj_u2 : ∀ v : W, v ≠ u₂ → B.Adj u₂ v := fun v hv =>
    (mem_neighborFinset B u₂ v).mp (hNu2 ▸ Finset.mem_erase.mpr ⟨hv, Finset.mem_univ v⟩)
  have hiso_rel : ∀ a b : Fin 7,
      (excFin7Graph b34 b35 b36 b45 b46 b56).Adj a b ↔ B.Adj (eqv a) (eqv b) := by
    have hneq : ∀ {i j : Fin 7}, i ≠ j → eqv i ≠ eqv j := fun h => eqv.injective.ne h
    have hNy_iff : ∀ v : W, B.Adj y v ↔ v = u₁ ∨ v = u₂ ∨ v = o₁ ∨ v = o₂ := by
      intro v; rw [← mem_neighborFinset, hNy]; simp
    have haux : ∀ a b : Fin 7, a.val < b.val →
        ((excFin7Graph b34 b35 b36 b45 b46 b56).Adj a b ↔ B.Adj (eqv a) (eqv b)) := by
      intro a b hlt
      have hab : a ≠ b := fun h => by omega
      have h0 : a = 0 → ((excFin7Graph b34 b35 b36 b45 b46 b56).Adj a b ↔ B.Adj (eqv a) (eqv b)) := by
        rintro rfl
        have h1 : B.Adj u₁ (eqv b) := hadj_u1 (eqv b) (hneq hab.symm)
        have h2 : (excFin7Graph b34 b35 b36 b45 b46 b56).Adj 0 b := ⟨hab, Or.inl rfl⟩
        exact ⟨fun _ => h1, fun _ => h2⟩
      by_cases ha0 : a = 0
      · exact h0 ha0
      by_cases ha1 : a = 1
      · subst ha1
        have h1 : B.Adj u₂ (eqv b) := hadj_u2 (eqv b) (hneq hab.symm)
        have h2 : (excFin7Graph b34 b35 b36 b45 b46 b56).Adj 1 b :=
          ⟨hab, Or.inr (Or.inr (Or.inl rfl))⟩
        exact ⟨fun _ => h1, fun _ => h2⟩
      by_cases ha2 : a = 2
      · subst ha2
        fin_cases b <;> dsimp at *
        all_goals try (exfalso; omega)
        · exact ⟨fun _ => (hNy_iff o₁).mpr (Or.inr (Or.inr (Or.inl rfl))),
            fun _ => ⟨by decide, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, Or.inl rfl⟩))))⟩⟩
        · exact ⟨fun _ => (hNy_iff o₂).mpr (Or.inr (Or.inr (Or.inr rfl))),
            fun _ => ⟨by decide, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, Or.inr rfl⟩))))⟩⟩
        · have hnw : ¬ B.Adj y w := by
            rw [hNy_iff]; rintro (h | h | h | h)
            · exact hneq (by decide : (5 : Fin 7) ≠ 0) h
            · exact hneq (by decide : (5 : Fin 7) ≠ 1) h
            · exact hneq (by decide : (5 : Fin 7) ≠ 3) h
            · exact hneq (by decide : (5 : Fin 7) ≠ 4) h
          exact ⟨fun h => by simp [excFin7Graph] at h, fun h => absurd h hnw⟩
        · have hnz : ¬ B.Adj y z := by
            rw [hNy_iff]; rintro (h | h | h | h)
            · exact hneq (by decide : (6 : Fin 7) ≠ 0) h
            · exact hneq (by decide : (6 : Fin 7) ≠ 1) h
            · exact hneq (by decide : (6 : Fin 7) ≠ 3) h
            · exact hneq (by decide : (6 : Fin 7) ≠ 4) h
          exact ⟨fun h => by simp [excFin7Graph] at h, fun h => absurd h hnz⟩
      -- Remaining 6 pairs: `(a, b) ∈ {(3,4), (3,5), (3,6), (4,5), (4,6), (5,6)}`!
      fin_cases a <;> fin_cases b <;> dsimp at *
      all_goals first
        | (exfalso; omega)
        | (simp [excFin7Graph, eqv, f, ls7, b34, b35, b36, b45, b46, b56])
    intro a b
    by_cases hab : a = b
    · subst hab; exact ⟨fun h => absurd h (SimpleGraph.irrefl _), fun h => absurd h (SimpleGraph.irrefl _)⟩
    · by_cases hlt : a.val < b.val
      · exact haux a b hlt
      · have hgt : b.val < a.val := by have := Fin.val_ne_of_ne hab; omega
        rw [SimpleGraph.adj_comm, B.adj_comm]
        exact haux b a hgt
  let iso : excFin7Graph b34 b35 b36 b45 b46 b56 ≃g B :=
    { toEquiv := eqv
      map_rel_iff' := fun {a b} => (hiso_rel a b).symm }
  -- Degree parity in `{3, 4, 5, 6}` comes from `iso` preserving degrees!
  have hdeg_eq : ∀ i : Fin 7, (excFin7Graph b34 b35 b36 b45 b46 b56).degree i = B.degree (eqv i) :=
    fun i => (iso.degree_eq i).symm
  have hd3 : (excFin7Graph b34 b35 b36 b45 b46 b56).degree 3 =
      3 + (if b34 then 1 else 0) + (if b35 then 1 else 0) + (if b36 then 1 else 0) := by
    cases b34 <;> cases b35 <;> cases b36 <;> cases b45 <;> cases b46 <;> cases b56 <;> decide
  have hd4 : (excFin7Graph b34 b35 b36 b45 b46 b56).degree 4 =
      3 + (if b34 then 1 else 0) + (if b45 then 1 else 0) + (if b46 then 1 else 0) := by
    cases b34 <;> cases b35 <;> cases b36 <;> cases b45 <;> cases b46 <;> cases b56 <;> decide
  have hd5 : (excFin7Graph b34 b35 b36 b45 b46 b56).degree 5 =
      2 + (if b35 then 1 else 0) + (if b45 then 1 else 0) + (if b56 then 1 else 0) := by
    cases b34 <;> cases b35 <;> cases b36 <;> cases b45 <;> cases b46 <;> cases b56 <;> decide
  have hd6 : (excFin7Graph b34 b35 b36 b45 b46 b56).degree 6 =
      2 + (if b36 then 1 else 0) + (if b46 then 1 else 0) + (if b56 then 1 else 0) := by
    cases b34 <;> cases b35 <;> cases b36 <;> cases b45 <;> cases b46 <;> cases b56 <;> decide
  have he3 : Even ((if b34 then 1 else 0) + (if b35 then 1 else 0) + (if b36 then 1 else 0)) := by
    have h := hdeg_eq 3; rw [heqv_vals.2.2.2.1, hd3] at h; rcases ho1 with ⟨m, hm⟩; exact ⟨m - 1, by omega⟩
  have he4 : Even ((if b34 then 1 else 0) + (if b45 then 1 else 0) + (if b46 then 1 else 0)) := by
    have h := hdeg_eq 4; rw [heqv_vals.2.2.2.2.1, hd4] at h; rcases ho2 with ⟨m, hm⟩; exact ⟨m - 1, by omega⟩
  have he5 : Even ((if b35 then 1 else 0) + (if b45 then 1 else 0) + (if b56 then 1 else 0)) := by
    have h := hdeg_eq 5; rw [heqv_vals.2.2.2.2.2.1, hd5] at h; rcases hw with ⟨m, hm⟩; exact ⟨m - 1, by omega⟩
  have he6 : Even ((if b36 then 1 else 0) + (if b46 then 1 else 0) + (if b56 then 1 else 0)) := by
    have h := hdeg_eq 6; rw [heqv_vals.2.2.2.2.2.2, hd6] at h; rcases hz with ⟨m, hm⟩; exact ⟨m - 1, by omega⟩
  obtain ⟨L0, hdec0, hphi0, hpsi0⟩ := excFin7_all_eight b34 b35 b36 b45 b46 b56 he3 he4 he5 he6
  let L : List (PathPiece B) := L0.map (PathPiece.map iso.toHom iso.injective)
  have hdec : IsPathListDecomp B L := by
    refine ⟨hdec0.1.map iso.toHom iso.injective, ?_⟩
    ext e
    rw [edgeUnion_map, hdec0.2]
    induction e using Sym2.ind with
    | _ a b =>
      simp only [SimpleGraph.mem_edgeSet]
      constructor
      · rintro ⟨e', he', hsym⟩
        induction e' using Sym2.ind with
        | _ x y =>
          have h1 : B.Adj (iso x) (iso y) := iso.map_rel_iff.mpr he'
          change Sym2.map iso s(x, y) = s(a, b) at hsym
          rw [Sym2.map_mk, Sym2.eq_iff] at hsym
          rcases hsym with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact h1
          · exact h1.symm
      · intro hab
        refine ⟨s(iso.symm a, iso.symm b), iso.symm.map_rel_iff.mpr hab, ?_⟩
        change Sym2.map iso s(iso.symm a, iso.symm b) = s(a, b)
        simp
  have hend_map : ∀ i : Fin 7, endCount L (eqv i) = endCount L0 i := by
    intro i
    have hcnt : ∀ (xs : List (PathPiece (excFin7Graph b34 b35 b36 b45 b46 b56))),
        endCount (xs.map (PathPiece.map iso.toHom iso.injective)) (eqv i) = endCount xs i := by
      intro xs
      induction xs with
      | nil => simp [endCount]
      | cons P rest ih =>
        rw [List.map_cons, endCount_cons_add, endCount_cons_add, ih]
        simp only [PathPiece.map, iso]
        change (if eqv P.fst = eqv i then 1 else 0) + (if eqv P.snd = eqv i then 1 else 0) + endCount rest i = _
        simp [eqv.apply_eq_iff_eq]
    exact hcnt L0
  have ht_eq : ∀ i : Fin 7, i ≠ 2 → t (eqv i) = excTarget i := by
    intro i hi
    fin_cases i <;> simp_all [excTarget]
  have hsum_eq : ∑ v ∈ Finset.univ.erase y, Nat.dist (endCount L v) (t v) =
      ∑ i ∈ (Finset.univ : Finset (Fin 7)).erase 2, Nat.dist (endCount L0 i) (excTarget i) := by
    have himg : ((Finset.univ : Finset (Fin 7)).erase 2).image eqv = Finset.univ.erase y := by
      ext v
      simp only [Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true]
      constructor
      · rintro ⟨i, hi, rfl⟩; exact fun h => hi (eqv.injective (h.trans heqv_vals.2.2.1.symm))
      · intro hvy; exact ⟨eqv.symm v, fun h => hvy (by rw [← eqv.apply_symm_apply v, h, heqv_vals.2.2.1]), eqv.apply_symm_apply v⟩
    rw [← himg, Finset.sum_image (fun a _ b _ hab => eqv.injective hab)]
    refine Finset.sum_congr rfl (fun i hi => ?_)
    rw [hend_map i, ht_eq i (Finset.mem_erase.mp hi).1]
  have hec_y : endCount L y = endCount L0 2 := by
    rw [← heqv_vals.2.2.1, hend_map 2]
  exact ⟨L, hdec, hsum_eq ▸ hphi0, by rw [hec_y, hsum_eq]; exact hpsi0⟩

end Erdos583.C4FullPTreeCard7
