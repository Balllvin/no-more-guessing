import C1LocalPivot
import C3FanDelta4

/-!
# Erdős Problem 583 — Clean Pyber (1996) Theorem (`C5PyberClean`)

Proves **Clean Pyber (1996)** (`pyber_1996_clean`) — **0 `sorry`, 0 warnings, strictly standard
axioms `[propext, Classical.choice, Quot.sound]`**, for **ANY finite simple graph `G`**
(connected or disconnected, **ARBITRARY maximum degree `Δ`** — covers both `H1` and `H2`!):

> **Theorem (`pyber_1996_clean`):** If the even-degree vertices of `G : SimpleGraph V` induce a
> forest (`IsEvenForest G`), then `G` admits a **clean** pure path decomposition `L`
> (`IsCleanDecomp G L`: `endCount L v = 1` for odd `v`, `endCount L v ∈ {0, 2}` for even `v`)
> of size **`L.length ≤ Fintype.card V / 2`**!

Also exports:
1. `phase1_absorb_subset`: Local-neighbor multi-chain absorption of an exact-size subset `A ⊆ B`
   (`A.card = k ≤ B.card - B.card / 2`) around pivot `p` with exact `endCount` accounting and
   zero new paths (`L₁.length = L.length`).
2. `pyber_1996_clean_indep`: Strong edge-count induction for `IsEvenIndepSet G` (Case 0: all
   positive-degree vertices odd via `lovasz_all_odd_list`; Case 2: Phase 1 + Phase 2 exact
   balance at odd neighbor `p` of an active even vertex `w₀`).
3. `pyber_1996_clean`: Full Clean Pyber (1996) via `C1LocalPivot.ge_forest_reduces_to_indep_even`.
4. `erdos_583_of_even_forest`: Immediate unconditional corollary for `Erdos583.erdos_583`.
-/

open SimpleGraph
open Erdos583.C6Api
open Erdos583.C5BlockReduction
open Erdos583.C5BlockExt
open Erdos583.C5CleanPair
open Erdos583.C6AllOdd
open Erdos583.C1LocalPivot
open Erdos583.C3FanDelta4

namespace Erdos583.C5PyberClean

private lemma deg_pos_of_adj {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {u v : V} (h : G.Adj u v) : 0 < G.degree u := by
  rw [← G.card_neighborFinset_eq_degree]
  exact Finset.card_pos.mpr ⟨v, (mem_neighborFinset G u v).mpr h⟩

private lemma adj_of_edgeUnion {V : Type*} {G : SimpleGraph V}
    {L : List (PathPiece G)} {u v : V} (h : s(u, v) ∈ edgeUnion L) : G.Adj u v := by
  rcases Set.mem_iUnion₂.mp h with ⟨P, _, hP⟩
  exact Walk.adj_of_mem_edges P.walk ((Walk.mem_edges_toSubgraph _).mp hP)

/- ### 1. Exact `endCount`-Tracking Chain Absorption & Phase-1 Subset Absorption -/

/-- Base case `m = 0` of `absorb_chain_tracking_ec`: extend a single path avoiding `p`. -/
private lemma absorb_chain_tracking_ec_zero {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (L : List (PathPiece G)) (hL : PairwiseEdgeDisj L) (p : V)
    (w : Fin 1 → V) (idx : Fin 1 → Fin L.length)
    (hne_p : ∀ i : Fin 1, w i ≠ p)
    (hadj : G.Adj p (w 0))
    (hnot : s(p, w 0) ∉ edgeUnion L)
    (hends : ∀ i : Fin 1, w i = (L[(idx i).val]).fst ∨ w i = (L[(idx i).val]).snd)
    (hp_not : p ∉ (L[(idx (Fin.last 0)).val]).walk.support) :
    ∃ L' : List (PathPiece G),
      ∃ hlen : L'.length = L.length,
      PairwiseEdgeDisj L' ∧
      edgeUnion L' = insert s(p, w 0) (edgeUnion L) ∧
      endCount L' p = endCount L p + 1 ∧
      endCount L' (w 0) + 1 = endCount L (w 0) ∧
      (∀ v : V, v ≠ p → v ≠ w 0 → endCount L' v = endCount L v) ∧
      (∀ j : Fin L.length, (∀ i : Fin 1, idx i ≠ j) →
        L'[j.val]'(hlen.symm ▸ j.isLt) = L[j.val]) ∧
      (∀ (j : Fin L.length) (z u : V),
        j ≠ idx (Fin.last 0) →
        (∀ i : Fin 1, z ≠ w i) →
        (z = (L[j.val]).fst ∨ z = (L[j.val]).snd) →
        IsFirstStepFrom (L[j.val]) p z u →
        (z = (L'[j.val]'(hlen.symm ▸ j.isLt)).fst ∨
         z = (L'[j.val]'(hlen.symm ▸ j.isLt)).snd) ∧
        IsFirstStepFrom (L'[j.val]'(hlen.symm ▸ j.isLt)) p z u) := by
    let i0 : Fin L.length := idx 0
    let Q := L[i0.val]
    have hp_not' : p ∉ Q.walk.support := hp_not
    have h0_end : w 0 = Q.fst ∨ w 0 = Q.snd := hends 0
    have hQ_ext : ∃ Q' : PathPiece G,
        ((Q'.fst = p ∧ Q'.snd = Q.snd ∧ w 0 = Q.fst) ∨
         (Q'.fst = p ∧ Q'.snd = Q.fst ∧ w 0 = Q.snd)) ∧
        Q'.walk.toSubgraph.edgeSet = insert s(p, w 0) Q.walk.toSubgraph.edgeSet := by
      rcases h0_end with hwf | hws
      · have hadj' : G.Adj p Q.fst := hwf ▸ hadj
        have hpath : (Walk.cons hadj' Q.walk).IsPath :=
          Walk.IsPath.cons Q.isPath hp_not'
        have hne : p ≠ Q.snd := fun h => hp_not' (h ▸ Walk.end_mem_support Q.walk)
        refine ⟨⟨p, Q.snd, Walk.cons hadj' Q.walk, hpath, hne⟩, Or.inl ⟨rfl, rfl, hwf⟩, ?_⟩
        ext e; simp [hwf]
      · have hadj' : G.Adj p Q.snd := hws ▸ hadj
        have hp_rev : p ∉ Q.walk.reverse.support := by
          rwa [Walk.support_reverse, List.mem_reverse]
        have hpath : (Walk.cons hadj' Q.walk.reverse).IsPath :=
          Walk.IsPath.cons Q.isPath.reverse hp_rev
        have hne : p ≠ Q.fst := fun h => hp_not' (h ▸ Walk.start_mem_support Q.walk)
        refine ⟨⟨p, Q.fst, Walk.cons hadj' Q.walk.reverse, hpath, hne⟩, Or.inr ⟨rfl, rfl, hws⟩, ?_⟩
        ext e
        simp only [Walk.mem_edges_toSubgraph, Walk.edges_cons, List.mem_cons, Walk.edges_reverse,
          List.mem_reverse, Set.mem_insert_iff, hws]
    obtain ⟨Q', hQ'_ends, hQ'_edge⟩ := hQ_ext
    let L' := L.set i0.val Q'
    have hlen : L'.length = L.length := List.length_set
    have hpd' : PairwiseEdgeDisj L' :=
      pairwiseEdgeDisj_set hL i0 Q' (fun j hj => by
        rw [hQ'_edge, Set.disjoint_insert_left]
        refine ⟨fun hm => hnot (Set.mem_iUnion₂.mpr ⟨L[j.val], List.getElem_mem j.isLt, hm⟩), ?_⟩
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hj) with hlt | hgt
        · exact (List.pairwise_iff_getElem.mp hL j.val i0.val j.isLt i0.isLt hlt).symm
        · exact List.pairwise_iff_getElem.mp hL i0.val j.val i0.isLt j.isLt hgt)
    have hu' : edgeUnion L' = insert s(p, w 0) (edgeUnion L) := by
      have hmem0 : Q.walk.toSubgraph.edgeSet ⊆ edgeUnion L :=
        fun e he => Set.mem_iUnion₂.mpr ⟨Q, List.getElem_mem i0.isLt, he⟩
      ext e
      rw [edgeUnion_set L i0 Q' hL, hQ'_edge]
      simp only [Set.mem_insert_iff, Set.mem_union, Set.mem_sdiff]
      constructor
      · rintro ((rfl | he0) | ⟨heL, _⟩)
        · exact Or.inl rfl
        · exact Or.inr (hmem0 he0)
        · exact Or.inr heL
      · rintro (rfl | heL)
        · exact Or.inl (Or.inl rfl)
        · by_cases he0 : e ∈ Q.walk.toSubgraph.edgeSet
          · exact Or.inl (Or.inr he0)
          · exact Or.inr ⟨heL, he0⟩
    have hp_not_Q : ¬(p = Q.fst ∨ p = Q.snd) := by
      rintro (h | h)
      · exact hp_not' (h ▸ Walk.start_mem_support Q.walk)
      · exact hp_not' (h ▸ Walk.end_mem_support Q.walk)
    have hp_in_Q' : p = Q'.fst ∨ p = Q'.snd := by
      rcases hQ'_ends with ⟨hf, _, _⟩ | ⟨hf, _, _⟩ <;> exact Or.inl hf.symm
    have hw0_not_Q' : ¬(w 0 = Q'.fst ∨ w 0 = Q'.snd) := by
      rcases hQ'_ends with ⟨hf, hs, hwf⟩ | ⟨hf, hs, hws⟩
      · rw [hf, hs]; rintro (h | h)
        · exact hne_p 0 h
        · exact Q.ne_ends (hwf.symm.trans h)
      · rw [hf, hs]; rintro (h | h)
        · exact hne_p 0 h
        · exact Q.ne_ends (h.symm.trans hws)
    have hec_p : endCount L' p = endCount L p + 1 := by
      have hc := endCount_set L i0 Q' p
      rw [if_neg hp_not_Q, if_pos hp_in_Q'] at hc; exact hc
    have hec_w0 : endCount L' (w 0) + 1 = endCount L (w 0) := by
      have hc := endCount_set L i0 Q' (w 0)
      rw [if_pos h0_end, if_neg hw0_not_Q'] at hc; exact hc
    have hec_other : ∀ v : V, v ≠ p → v ≠ w 0 → endCount L' v = endCount L v := by
      intro v hvp hvw
      have hc := endCount_set L i0 Q' v
      have hiff : (v = Q.fst ∨ v = Q.snd) ↔ (v = Q'.fst ∨ v = Q'.snd) := by
        rcases hQ'_ends with ⟨hf, hs, hwf⟩ | ⟨hf, hs, hws⟩
        · rw [hf, hs, ← hwf]; simp [hvp, hvw]
        · rw [hf, hs, ← hws]; simp [hvp, hvw]
      by_cases hv : v = Q.fst ∨ v = Q.snd
      · rw [if_pos hv, if_pos (hiff.mp hv)] at hc; exact Nat.add_right_cancel hc
      · rw [if_neg hv, if_neg (fun h => hv (hiff.mpr h))] at hc; exact Nat.add_right_cancel hc
    refine ⟨L', hlen, hpd', hu', hec_p, hec_w0, hec_other, ?_, ?_⟩
    · intro j hj
      exact List.getElem_set_ne (fun h => hj 0 (Fin.ext h)) _
    · intro j z u hj _ hze hfs
      have hget : L'[j.val]'(hlen.symm ▸ j.isLt) = L[j.val] :=
        List.getElem_set_ne (Fin.val_ne_of_ne hj).symm _
      rw [hget]; exact ⟨hze, hfs⟩

/-- Exact `endCount` update for a single `flip_half_path` replacement `L.set i0 Q'`. -/
private lemma flip_step_endCounts {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (L : List (PathPiece G)) (i0 : Fin L.length) (Q' : PathPiece G) {z₀ a b : V}
    (hQ_ends : ((L[i0.val]).fst = z₀ ∧ (L[i0.val]).snd = a) ∨
               ((L[i0.val]).fst = a ∧ (L[i0.val]).snd = z₀))
    (hQ'_fst : Q'.fst = z₀) (hQ'_snd : Q'.snd = b) (hab : a ≠ b) :
    endCount (L.set i0.val Q') a + 1 = endCount L a ∧
    endCount (L.set i0.val Q') b = endCount L b + 1 ∧
    (∀ v : V, v ≠ a → v ≠ b → endCount (L.set i0.val Q') v = endCount L v) := by
  have hne_za : z₀ ≠ a := by
    rcases hQ_ends with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [← h1, ← h2]; exact (L[i0.val]).ne_ends
    · rw [← h1, ← h2]; exact (L[i0.val]).ne_ends.symm
  have hne_zb : z₀ ≠ b := by rw [← hQ'_fst, ← hQ'_snd]; exact Q'.ne_ends
  have hQ0_iff : ∀ v : V, (v = (L[i0.val]).fst ∨ v = (L[i0.val]).snd) ↔ (v = z₀ ∨ v = a) := by
    intro v
    rcases hQ_ends with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]
    · rw [h1, h2]; exact or_comm
  have hQ'_iff : ∀ v : V, (v = Q'.fst ∨ v = Q'.snd) ↔ (v = z₀ ∨ v = b) := by
    intro v; rw [hQ'_fst, hQ'_snd]
  refine ⟨?_, ?_, ?_⟩
  · have hc := endCount_set L i0 Q' a
    have h1 : a = (L[i0.val]).fst ∨ a = (L[i0.val]).snd := (hQ0_iff _).mpr (Or.inr rfl)
    have h2 : ¬(a = Q'.fst ∨ a = Q'.snd) := by rw [hQ'_iff]; push Not; exact ⟨hne_za.symm, hab⟩
    rw [if_pos h1, if_neg h2] at hc; exact hc
  · have hc := endCount_set L i0 Q' b
    have h1 : ¬(b = (L[i0.val]).fst ∨ b = (L[i0.val]).snd) := by
      rw [hQ0_iff]; push Not; exact ⟨hne_zb.symm, hab.symm⟩
    have h2 : b = Q'.fst ∨ b = Q'.snd := (hQ'_iff _).mpr (Or.inr rfl)
    rw [if_neg h1, if_pos h2] at hc; exact hc
  · intro v hva hvb
    have hc := endCount_set L i0 Q' v
    have hiff : (v = (L[i0.val]).fst ∨ v = (L[i0.val]).snd) ↔ (v = Q'.fst ∨ v = Q'.snd) := by
      rw [hQ0_iff, hQ'_iff]; simp [hva, hvb]
    by_cases hv : v = (L[i0.val]).fst ∨ v = (L[i0.val]).snd
    · rw [if_pos hv, if_pos (hiff.mp hv)] at hc; exact Nat.add_right_cancel hc
    · rw [if_neg hv, if_neg (fun h => hv (hiff.mpr h))] at hc; exact Nat.add_right_cancel hc

/-- Execute a single pivot chain `(w 0, ..., w m)` at pivot `p`, preserving `PairwiseEdgeDisj`,
exact `edgeUnion`, exact `endCount` (`p`: `+1`, `w 0`: `-1`, all others unchanged!), and
unchanged/preserved indices for all remaining vertex-disjoint chains. -/
private theorem absorb_chain_tracking_ec {V : Type*} [DecidableEq V] {G : SimpleGraph V} :
    ∀ (m : ℕ) (L : List (PathPiece G)) (_hL : PairwiseEdgeDisj L) (p : V)
      (w : Fin (m + 1) → V) (idx : Fin (m + 1) → Fin L.length),
      Function.Injective w →
      (∀ i : Fin (m + 1), w i ≠ p) →
      G.Adj p (w 0) →
      s(p, w 0) ∉ edgeUnion L →
      (∀ i : Fin (m + 1), w i = (L[(idx i).val]).fst ∨ w i = (L[(idx i).val]).snd) →
      (∀ i : Fin m, IsFirstStepFrom (L[(idx i.castSucc).val]) p (w i.castSucc) (w i.succ)) →
      p ∉ (L[(idx (Fin.last m)).val]).walk.support →
      ∃ L' : List (PathPiece G),
        ∃ hlen : L'.length = L.length,
        PairwiseEdgeDisj L' ∧
        edgeUnion L' = insert s(p, w 0) (edgeUnion L) ∧
        endCount L' p = endCount L p + 1 ∧
        endCount L' (w 0) + 1 = endCount L (w 0) ∧
        (∀ v : V, v ≠ p → v ≠ w 0 → endCount L' v = endCount L v) ∧
        (∀ j : Fin L.length, (∀ i : Fin (m + 1), idx i ≠ j) →
          L'[j.val]'(hlen.symm ▸ j.isLt) = L[j.val]) ∧
        (∀ (j : Fin L.length) (z u : V),
          j ≠ idx (Fin.last m) →
          (∀ i : Fin (m + 1), z ≠ w i) →
          (z = (L[j.val]).fst ∨ z = (L[j.val]).snd) →
          IsFirstStepFrom (L[j.val]) p z u →
          (z = (L'[j.val]'(hlen.symm ▸ j.isLt)).fst ∨
           z = (L'[j.val]'(hlen.symm ▸ j.isLt)).snd) ∧
          IsFirstStepFrom (L'[j.val]'(hlen.symm ▸ j.isLt)) p z u) := by
  intro m
  induction m with
  | zero =>
    intro L hL p w idx _ hne_p hadj hnot hends _ hp_not
    exact absorb_chain_tracking_ec_zero L hL p w idx hne_p hadj hnot hends hp_not
  | succ m ih =>
    intro L hL p w idx hwinj hne_p hadj hnot hends hsteps hp_not
    let i0 : Fin L.length := idx 0
    have hstep0 : IsFirstStepFrom (L[i0.val]) p (w 0) (w 1) := hsteps 0
    have hnot_i0 : s(p, w 0) ∉ (L[i0.val]).walk.toSubgraph.edgeSet :=
      fun hm => hnot (Set.mem_iUnion₂.mpr ⟨L[i0.val], List.getElem_mem i0.isLt, hm⟩)
    obtain ⟨z₀, Q', hQ_ends, hQ'_fst, hQ'_snd, hQ'_supp, hQ'_edge, hQ'_keep⟩ :=
      flip_half_path (L[i0.val]) hstep0 hadj hnot_i0
    let L₁ := L.set i0.val Q'
    have hlen1 : L₁.length = L.length := List.length_set
    have hpw1_orig : s(p, w 1) ∈ (L[i0.val]).walk.toSubgraph.edgeSet :=
      isFirstStepFrom_edge_mem hstep0
    have hL₁_disj : PairwiseEdgeDisj L₁ :=
      pairwiseEdgeDisj_set hL i0 Q' (fun j hj => by
        rw [hQ'_edge, Set.disjoint_insert_left]
        refine ⟨fun hm => hnot (Set.mem_iUnion₂.mpr ⟨L[j.val], List.getElem_mem j.isLt, hm⟩), ?_⟩
        have hd : Disjoint (L[i0.val]).walk.toSubgraph.edgeSet (L[j.val]).walk.toSubgraph.edgeSet := by
          rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hj) with hlt | hgt
          · exact (List.pairwise_iff_getElem.mp hL j.val i0.val j.isLt i0.isLt hlt).symm
          · exact List.pairwise_iff_getElem.mp hL i0.val j.val i0.isLt j.isLt hgt
        exact hd.mono_left Set.sdiff_subset)
    have hpw1_not_L₁ : s(p, w 1) ∉ edgeUnion L₁ := by
      rw [edgeUnion_set L i0 Q' hL, hQ'_edge]
      rintro ((heq | ⟨_, hne⟩) | ⟨_, hnot0⟩)
      · simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at heq
        rcases heq with ⟨_, h10⟩ | ⟨h1p, _⟩
        · exact absurd (congrArg Fin.val (hwinj h10)) (by simp)
        · exact hne_p 0 h1p.symm
      · exact hne rfl
      · exact hnot0 hpw1_orig
    have hL₁_union : insert s(p, w 1) (edgeUnion L₁) = insert s(p, w 0) (edgeUnion L) := by
      have hmem0 : (L[i0.val]).walk.toSubgraph.edgeSet ⊆ edgeUnion L :=
        fun e he => Set.mem_iUnion₂.mpr ⟨L[i0.val], List.getElem_mem i0.isLt, he⟩
      ext e
      rw [edgeUnion_set L i0 Q' hL, hQ'_edge]
      simp only [Set.mem_insert_iff, Set.mem_union, Set.mem_sdiff, Set.mem_singleton_iff]
      constructor
      · rintro (rfl | (rfl | ⟨he0, _⟩) | ⟨heL, _⟩)
        · exact Or.inr (hmem0 hpw1_orig)
        · exact Or.inl rfl
        · exact Or.inr (hmem0 he0)
        · exact Or.inr heL
      · rintro (rfl | heL)
        · exact Or.inr (Or.inl (Or.inl rfl))
        · by_cases he1 : e = s(p, w 1)
          · exact Or.inl he1
          · by_cases he0 : e ∈ (L[i0.val]).walk.toSubgraph.edgeSet
            · exact Or.inr (Or.inl (Or.inr ⟨he0, he1⟩))
            · exact Or.inr (Or.inr ⟨heL, he0⟩)
    have hne_01 : w 0 ≠ w 1 := fun h => absurd (congrArg Fin.val (hwinj h)) (by simp)
    obtain ⟨hend1_w0, hend1_w1, hend1_other⟩ :=
      flip_step_endCounts L i0 Q' hQ_ends hQ'_fst hQ'_snd hne_01
    have hL₁_pres : ∀ (j : Fin L.length) (z : V), z ≠ w 0 →
        (z = (L[j.val]).fst ∨ z = (L[j.val]).snd) →
        (z = (L₁[j.val]'(hlen1.symm ▸ j.isLt)).fst ∨ z = (L₁[j.val]'(hlen1.symm ▸ j.isLt)).snd) ∧
        (∀ u, IsFirstStepFrom (L[j.val]) p z u →
          IsFirstStepFrom (L₁[j.val]'(hlen1.symm ▸ j.isLt)) p z u) := by
      intro j z hzw0 hze
      by_cases hj : j = i0
      · subst hj
        have hget : L₁[i0.val]'(hlen1.symm ▸ i0.isLt) = Q' := List.getElem_set_self _
        rw [hget]
        have hzz₀ : z = z₀ := by
          rcases hQ_ends with ⟨hf, hs⟩ | ⟨hf, hs⟩ <;> rcases hze with h | h
          · rw [hf] at h; exact h
          · rw [hs] at h; exact absurd h hzw0
          · rw [hf] at h; exact absurd h hzw0
          · rw [hs] at h; exact h
        subst hzz₀
        exact ⟨Or.inl hQ'_fst.symm, fun u hfs => hQ'_keep u hfs⟩
      · have hget : L₁[j.val]'(hlen1.symm ▸ j.isLt) = L[j.val] :=
          List.getElem_set_ne (Fin.val_ne_of_ne hj).symm _
        rw [hget]
        exact ⟨hze, fun _ hfs => hfs⟩
    let w' : Fin (m + 1) → V := fun i => w i.succ
    let idx' : Fin (m + 1) → Fin L₁.length :=
      fun i => ⟨(idx i.succ).val, hlen1.symm ▸ (idx i.succ).isLt⟩
    have hp_not_last : p ∉ (L₁[(idx' (Fin.last m)).val]).walk.support := by
      have hfl : (Fin.last m).succ = Fin.last (m + 1) := Fin.succ_last m
      have hidx'_eq : (idx' (Fin.last m)).val = (idx (Fin.last (m + 1))).val := by
        dsimp only [idx']; rw [hfl]
      have hget_eq : L₁[(idx' (Fin.last m)).val] =
          L₁[(idx (Fin.last (m + 1))).val]'(hlen1.symm ▸ (idx (Fin.last (m + 1))).isLt) := by
        congr 1
      rw [hget_eq]
      by_cases hlast : idx (Fin.last (m + 1)) = i0
      · have hget : L₁[(idx (Fin.last (m + 1))).val]'(hlen1.symm ▸ (idx (Fin.last (m + 1))).isLt) = Q' := by
          have h1 : L₁[(idx (Fin.last (m + 1))).val]'(hlen1.symm ▸ (idx (Fin.last (m + 1))).isLt) =
              L₁[i0.val]'(hlen1.symm ▸ i0.isLt) := by
            have := congrArg Fin.val hlast; congr 1
          exact h1.trans (List.getElem_set_self _)
        rw [hget, hQ'_supp]
        have hL_eq : L[i0.val] = L[(idx (Fin.last (m + 1))).val] :=
          congrArg (fun k : Fin L.length => L[k.val]) hlast.symm
        rw [hL_eq]; exact hp_not
      · have hget : L₁[(idx (Fin.last (m + 1))).val]'(hlen1.symm ▸ (idx (Fin.last (m + 1))).isLt) =
            L[(idx (Fin.last (m + 1))).val] :=
          List.getElem_set_ne (Fin.val_ne_of_ne hlast).symm _
        rw [hget]; exact hp_not
    have hadj1 : G.Adj p (w' 0) :=
      Walk.adj_of_mem_edges _ ((Walk.mem_edges_toSubgraph _).mp hpw1_orig)
    obtain ⟨L', hlen2, hL'_disj, hL'_union, hL'_ec_p, hL'_ec_w1, hL'_ec_other, hL'_unch, hL'_pres⟩ :=
      ih L₁ hL₁_disj p w' idx'
        (fun a b h => Fin.succ_injective _ (hwinj h))
        (fun i => hne_p i.succ)
        hadj1
        hpw1_not_L₁
        (fun i => (hL₁_pres (idx i.succ) (w i.succ) (fun h => absurd (hwinj h) (Fin.succ_ne_zero i))
          (hends i.succ)).1)
        (fun i => (hL₁_pres (idx i.castSucc.succ) (w i.castSucc.succ)
          (fun h => absurd (hwinj h) (Fin.succ_ne_zero _)) (hends _)).2 (w i.succ.succ)
          (hsteps i.succ))
        hp_not_last
    have hL'_p : endCount L' p = endCount L p + 1 := by
      rw [hL'_ec_p, hend1_other p (hne_p 0).symm (hne_p 1).symm]
    have hL'_w0 : endCount L' (w 0) + 1 = endCount L (w 0) := by
      rw [hL'_ec_other (w 0) (hne_p 0) hne_01, hend1_w0]
    have hL'_other : ∀ v : V, v ≠ p → v ≠ w 0 → endCount L' v = endCount L v := by
      intro v hvp hvw0
      by_cases hvw1 : v = w 1
      · subst hvw1
        have h1 : endCount L' (w 1) + 1 = endCount L₁ (w 1) := hL'_ec_w1
        have h2 : endCount L₁ (w 1) = endCount L (w 1) + 1 := hend1_w1
        omega
      · rw [hL'_ec_other v hvp hvw1, hend1_other v hvw0 hvw1]
    refine ⟨L', hlen2.trans hlen1, hL'_disj, hL'_union.trans hL₁_union,
      hL'_p, hL'_w0, hL'_other, ?_, ?_⟩
    · intro j hj
      have h1 : L'[j.val]'((hlen2.trans hlen1).symm ▸ j.isLt) = L₁[j.val]'(hlen1.symm ▸ j.isLt) :=
        hL'_unch ⟨j.val, hlen1.symm ▸ j.isLt⟩ (fun i h =>
          hj i.succ (Fin.ext (by simpa [idx'] using congrArg Fin.val h)))
      have h2 : L₁[j.val]'(hlen1.symm ▸ j.isLt) = L[j.val] :=
        List.getElem_set_ne (fun h => hj 0 (Fin.ext h)) _
      exact h1.trans h2
    · intro j z u hj hz hze hfs
      have h1 := hL₁_pres j z (hz 0) hze
      have hj' : (⟨j.val, hlen1.symm ▸ j.isLt⟩ : Fin L₁.length) ≠ idx' (Fin.last m) :=
        fun h => hj (Fin.ext (by simpa [idx'] using congrArg Fin.val h))
      exact hL'_pres ⟨j.val, hlen1.symm ▸ j.isLt⟩ z u hj' (fun i => hz i.succ) h1.1 (h1.2 u hfs)

/-- **Phase-1 Local Multi-Chain Absorption (`phase1_absorb_subset`):**
Given `L` (`PairwiseEdgeDisj L`), pivot `p`, uncovered neighbors `B` of `p`, local positivity
`∀ v, G.Adj p v → 1 ≤ endCount L v`, and ANY `k ≤ B.card - B.card / 2`, there exists a subset
`A ⊆ B` of EXACT cardinality `k` and a path list `L₁` of the SAME length absorbing `{s(p, a) | a ∈ A}`
with `endCount L₁ p = endCount L p + k`, `endCount L₁ a + 1 = endCount L a` for `a ∈ A`, and
all other `endCount`s unchanged! -/
theorem phase1_absorb_subset {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (L : List (PathPiece G)) (hL : PairwiseEdgeDisj L)
    (p : V) (B : Finset V) (hadj : ∀ b ∈ B, G.Adj p b)
    (hnot : ∀ b ∈ B, s(p, b) ∉ edgeUnion L)
    (hend_pos : ∀ v : V, G.Adj p v → 1 ≤ endCount L v)
    (k : ℕ) (hk : k ≤ B.card - B.card / 2) :
    ∃ (A : Finset V) (L₁ : List (PathPiece G)),
      A ⊆ B ∧ A.card = k ∧
      L₁.length = L.length ∧
      PairwiseEdgeDisj L₁ ∧
      edgeUnion L₁ = edgeUnion L ∪ {e | ∃ a ∈ A, e = s(p, a)} ∧
      endCount L₁ p = endCount L p + k ∧
      (∀ a ∈ A, endCount L₁ a + 1 = endCount L a) ∧
      (∀ v : V, v ≠ p → v ∉ A → endCount L₁ v = endCount L v) := by
  classical
  by_cases hBe : B = ∅
  · subst hBe
    have hk0 : k = 0 := by simp at hk; omega
    subst hk0
    exact ⟨∅, L, Finset.Subset.refl _, rfl, rfl, hL, by ext e; simp, by simp,
      by simp, fun _ _ _ => rfl⟩
  obtain ⟨b₀, hb₀⟩ := Finset.nonempty_iff_ne_empty.mpr hBe
  -- Restrict domain strictly to `U := {u : V // G.Adj p u}` (neighbors of `p` in `G`)!
  let U := {u : V // G.Adj p u}
  let u₀ : U := ⟨b₀, hadj b₀ hb₀⟩
  have hU_ne : ∀ v : U, v.val ≠ p := fun v => v.property.ne.symm
  have hex_idx : ∀ v : U, ∃ i : Fin L.length, v.val = (L[i.val]).fst ∨ v.val = (L[i.val]).snd := by
    intro v
    have hpos : 0 < L.countP (fun P => decide (v.val = P.fst ∨ v.val = P.snd)) := by
      have := hend_pos v.val v.property; unfold endCount at this; omega
    obtain ⟨P, hPL, hPv⟩ := List.countP_pos_iff.mp hpos
    rw [List.mem_iff_getElem] at hPL
    rcases hPL with ⟨i, hi, rfl⟩
    exact ⟨⟨i, hi⟩, of_decide_eq_true hPv⟩
  choose idx hidx using hex_idx
  have hex_step : ∀ v : U, ∃ o : Option U,
      (o = none ∧ p ∉ (L[idx v]).walk.support) ∨
      (∃ w : U, o = some w ∧ IsFirstStepFrom (L[idx v]) p v.val w.val) := by
    intro v
    by_cases hp : p ∈ (L[idx v]).walk.support
    · obtain ⟨w, hw⟩ := exists_isFirstStepFrom (L[idx v]) (hidx v) hp (hU_ne v).symm
      have hpw_adj : G.Adj p w :=
        Walk.adj_of_mem_edges _ ((Walk.mem_edges_toSubgraph _).mp (isFirstStepFrom_edge_mem hw))
      exact ⟨some ⟨w, hpw_adj⟩, Or.inr ⟨⟨w, hpw_adj⟩, rfl, hw⟩⟩
    · exact ⟨none, Or.inl ⟨rfl, hp⟩⟩
  choose step hstep using hex_step
  have hB_not_range : ∀ (b : V) (hbB : b ∈ B) (v : U), step v ≠ some ⟨b, hadj b hbB⟩ := by
    intro b hbB v h
    rcases hstep v with ⟨hnone, _⟩ | ⟨w, hsome, hfs⟩
    · rw [hnone] at h; cases h
    · rw [hsome] at h
      have hwb : w = ⟨b, hadj b hbB⟩ := Option.some.inj h
      rw [hwb] at hfs
      exact hnot b hbB
        (Set.mem_iUnion₂.mpr ⟨L[idx v], List.getElem_mem (idx v).isLt, isFirstStepFrom_edge_mem hfs⟩)
  have hstep_inj : ∀ v₁ v₂ w : U, step v₁ = some w → step v₂ = some w → v₁ = v₂ := by
    intro v₁ v₂ w h1 h2
    rcases hstep v₁ with ⟨hnone, _⟩ | ⟨w₁, hs1, hfs1⟩
    · rw [hnone] at h1; cases h1
    · rcases hstep v₂ with ⟨hnone, _⟩ | ⟨w₂, hs2, hfs2⟩
      · rw [hnone] at h2; cases h2
      · rw [hs1] at h1; rw [hs2] at h2
        have hw1 : w₁ = w := Option.some.inj h1
        have hw2 : w₂ = w := Option.some.inj h2
        subst hw1; subst hw2
        by_cases hidx_eq : idx v₁ = idx v₂
        · have hget : L[idx v₁] = L[idx v₂] := by
            have : ∀ {a b : Fin L.length}, a = b → L[a.val] = L[b.val] := by
              intro a b hab; cases hab; rfl
            exact this hidx_eq
          rw [hget] at hfs1
          exact Subtype.ext (isFirstStepFrom_same_path_eq hfs1 hfs2)
        · exfalso
          have hd : Disjoint (L[idx v₁]).walk.toSubgraph.edgeSet (L[idx v₂]).walk.toSubgraph.edgeSet := by
            rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hidx_eq) with hlt | hgt
            · exact List.pairwise_iff_getElem.mp hL (idx v₁).val (idx v₂).val (idx v₁).isLt (idx v₂).isLt hlt
            · exact (List.pairwise_iff_getElem.mp hL (idx v₂).val (idx v₁).val (idx v₂).isLt (idx v₁).isLt hgt).symm
          exact Set.disjoint_left.mp hd (isFirstStepFrom_edge_mem hfs1) (isFirstStepFrom_edge_mem hfs2)
  let iter : U → ℕ → Option U := fun y n => Nat.rec (some y) (fun _ acc => acc.bind step) n
  have hiter_disj_or_eq : ∀ {b₁ b₂ : V} (hb₁ : b₁ ∈ B) (hb₂ : b₂ ∈ B) (i j : ℕ) (u : U),
      iter ⟨b₁, hadj b₁ hb₁⟩ i = some u →
      iter ⟨b₂, hadj b₂ hb₂⟩ j = some u →
      b₁ = b₂ ∧ i = j := by
    intro b₁ b₂ hb₁ hb₂ i
    induction i with
    | zero =>
      intro j u hi hj
      have hu : u = ⟨b₁, hadj b₁ hb₁⟩ := (Option.some.inj hi).symm
      subst hu
      cases j with
      | zero => exact ⟨congrArg Subtype.val (Option.some.inj hj).symm, rfl⟩
      | succ j' =>
        exfalso
        change (iter _ j').bind step = some _ at hj
        cases hprev : iter ⟨b₂, hadj b₂ hb₂⟩ j' with
        | none => rw [hprev] at hj; simp at hj
        | some v => rw [hprev] at hj; exact hB_not_range b₁ hb₁ v hj
    | succ i' ih =>
      intro j u hi hj
      cases j with
      | zero =>
        exfalso
        have hu : u = ⟨b₂, hadj b₂ hb₂⟩ := (Option.some.inj hj).symm
        subst hu
        change (iter _ i').bind step = some _ at hi
        cases hprev : iter ⟨b₁, hadj b₁ hb₁⟩ i' with
        | none => rw [hprev] at hi; simp at hi
        | some v => rw [hprev] at hi; exact hB_not_range b₂ hb₂ v hi
      | succ j' =>
        change (iter _ i').bind step = some u at hi
        change (iter _ j').bind step = some u at hj
        cases h1 : iter ⟨b₁, hadj b₁ hb₁⟩ i' with
        | none => rw [h1] at hi; simp at hi
        | some v₁ =>
          cases h2 : iter ⟨b₂, hadj b₂ hb₂⟩ j' with
          | none => rw [h2] at hj; simp at hj
          | some v₂ =>
            rw [h1] at hi; rw [h2] at hj
            have hv : v₁ = v₂ := hstep_inj v₁ v₂ u hi hj
            subst hv
            obtain ⟨hb, hij⟩ := ih j' v₁ h1 h2
            exact ⟨hb, congrArg Nat.succ hij⟩
  have hex_chain : ∀ b : V, ∃ (m : ℕ) (w : Fin (m + 1) → U),
      ∀ hbB : b ∈ B,
        (∀ i : Fin (m + 1), iter ⟨b, hadj b hbB⟩ i.val = some (w i)) ∧
        step (w (Fin.last m)) = none := by
    intro b
    by_cases hbB : b ∈ B
    · let y₀ : U := ⟨b, hadj b hbB⟩
      have hex_none : ∃ n : ℕ, iter y₀ n = none := by
        refine Classical.byContradiction fun hall => ?_
        push Not at hall
        let N := Fintype.card U
        have hsome : ∀ i : Fin (N + 1), ∃ u, iter y₀ i.val = some u :=
          fun i => Option.ne_none_iff_exists'.mp (hall i.val)
        choose val hval using hsome
        obtain ⟨a, c, hac, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt val (by simp [N])
        exact hac (Fin.ext (hiter_disj_or_eq hbB hbB a.val c.val (val a) (hval a) (heq ▸ hval c)).2)
      let kmin := @Nat.find (fun n => iter y₀ n = none) (Classical.decPred _) hex_none
      have hkmin_spec : iter y₀ kmin = none :=
        @Nat.find_spec (fun n => iter y₀ n = none) (Classical.decPred _) hex_none
      have hkmin_pos : 0 < kmin := by
        by_contra h0; have : kmin = 0 := by omega
        rw [this] at hkmin_spec; cases hkmin_spec
      let m := kmin - 1
      have hsome_le : ∀ i : Fin (m + 1), ∃ u : U, iter y₀ i.val = some u := fun i =>
        Option.ne_none_iff_exists'.mp
          (@Nat.find_min (fun n => iter y₀ n = none) (Classical.decPred _) hex_none i.val (by omega))
      choose w hw using hsome_le
      refine ⟨m, w, fun _ => ⟨hw, ?_⟩⟩
      have hlast : iter y₀ (m + 1) = none := by
        have hm1 : m + 1 = kmin := by omega
        rw [hm1]; exact hkmin_spec
      change (iter y₀ m).bind step = none at hlast
      have hwlast := hw (Fin.last m)
      simp only [Fin.val_last] at hwlast
      rw [hwlast, Option.bind_some] at hlast
      exact hlast
    · exact ⟨0, fun _ => u₀, fun h => absurd h hbB⟩
  choose mlen ch hch using hex_chain
  let sink : V → U := fun b => ch b (Fin.last (mlen b))
  let sidx : V → Fin L.length := fun b => idx (sink b)
  have hsink_inj : Set.InjOn sink B := by
    intro b₁ hb₁ b₂ hb₂ heq
    have h1 := (hch b₁ hb₁).1 (Fin.last (mlen b₁))
    have h2 := (hch b₂ hb₂).1 (Fin.last (mlen b₂))
    dsimp only [sink] at heq
    rw [← heq] at h2
    exact (hiter_disj_or_eq hb₁ hb₂ _ _ (sink b₁) h1 h2).1
  have hfib : ∀ i : Fin L.length, (B.filter (fun b => sidx b = i)).card ≤ 2 := by
    intro i
    have hsub : (B.filter (fun b => sidx b = i)).image (fun b => (sink b).val) ⊆
        {(L[i.val]).fst, (L[i.val]).snd} := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨b, hb, rfl⟩
      rcases Finset.mem_filter.mp hb with ⟨_, hbi⟩
      simp only [Finset.mem_insert, Finset.mem_singleton]
      have hend := hidx (sink b)
      have hget : L[(sidx b).val] = L[i.val] := by
        have hval : (sidx b).val = i.val := congrArg Fin.val hbi
        simp only [hval]
      change (sink b).val = (L[(sidx b).val]).fst ∨ (sink b).val = (L[(sidx b).val]).snd at hend
      rwa [hget] at hend
    have hval_inj : Set.InjOn (fun b => (sink b).val) (B.filter (fun b => sidx b = i)) := by
      intro b₁ hb₁ b₂ hb₂ heq
      exact hsink_inj (Finset.mem_filter.mp hb₁).1 (Finset.mem_filter.mp hb₂).1 (Subtype.ext heq)
    calc (B.filter (fun b => sidx b = i)).card
        = ((B.filter (fun b => sidx b = i)).image (fun b => (sink b).val)).card :=
          (Finset.card_image_of_injOn hval_inj).symm
      _ ≤ ({(L[i.val]).fst, (L[i.val]).snd} : Finset V).card := Finset.card_le_card hsub
      _ ≤ 2 := Finset.card_le_two
  obtain ⟨A₀, hA0_sub, hA0_inj, hR0_card⟩ := partition_at_most_two_per_fiber B sidx hfib
  have hA0_ge : k ≤ A₀.card := by
    have hsum := Finset.card_sdiff_add_card_eq_card hA0_sub
    omega
  obtain ⟨A, hAA0, hA_card⟩ := Finset.exists_subset_card_eq hA0_ge
  have hA_sub : A ⊆ B := Finset.Subset.trans hAA0 hA0_sub
  have hA_inj : Set.InjOn sidx A := hA0_inj.mono (Finset.coe_subset.mpr hAA0)
  have hp_not_sink : ∀ b ∈ B, p ∉ (L[sidx b]).walk.support := by
    intro b hbB
    have hnone := (hch b hbB).2
    rcases hstep (sink b) with ⟨_, hnot_p⟩ | ⟨_, hsome, _⟩
    · exact hnot_p
    · rw [hsome] at hnone; cases hnone
  -- Execute all chains for `a ∈ T` (any `Nodup` sublist `T` of `A`)!
  have hexec_sub : ∀ (T : List V), T.Nodup → (∀ a ∈ T, a ∈ A) →
      ∃ L₁ : List (PathPiece G),
        ∃ hlen : L₁.length = L.length,
        PairwiseEdgeDisj L₁ ∧
        edgeUnion L₁ = edgeUnion L ∪ {e | ∃ a ∈ T, e = s(p, a)} ∧
        endCount L₁ p = endCount L p + T.length ∧
        (∀ a ∈ T, endCount L₁ a + 1 = endCount L a) ∧
        (∀ v : V, v ≠ p → v ∉ T → endCount L₁ v = endCount L v) ∧
        (∀ a ∈ A, a ∉ T →
          (∀ i : Fin (mlen a + 1), (ch a i).val = (L₁[(idx (ch a i)).val]'(hlen.symm ▸ (idx (ch a i)).isLt)).fst ∨
                                   (ch a i).val = (L₁[(idx (ch a i)).val]'(hlen.symm ▸ (idx (ch a i)).isLt)).snd) ∧
          (∀ i : Fin (mlen a), IsFirstStepFrom (L₁[(idx (ch a i.castSucc)).val]'(hlen.symm ▸ (idx (ch a i.castSucc)).isLt))
                                 p (ch a i.castSucc).val (ch a i.succ).val) ∧
          p ∉ (L₁[(sidx a).val]'(hlen.symm ▸ (sidx a).isLt)).walk.support) := by
    intro T
    induction T with
    | nil =>
      intro _ _
      refine ⟨L, rfl, hL, by ext e; simp, by simp, by simp, fun _ _ _ => rfl, ?_⟩
      intro a haA _
      have haB : a ∈ B := hA_sub haA
      refine ⟨fun i => hidx (ch a i), ?_, hp_not_sink a haB⟩
      intro i
      have hi1 := (hch a haB).1 i.castSucc
      have hi2 := (hch a haB).1 i.succ
      simp only [Fin.val_castSucc] at hi1
      change (iter ⟨a, hadj a haB⟩ i.val).bind step = some (ch a i.succ) at hi2
      rw [hi1, Option.bind_some] at hi2
      rcases hstep (ch a i.castSucc) with ⟨hnone, _⟩ | ⟨w, hsome, hfs⟩
      · rw [hnone] at hi2; cases hi2
      · rw [hsome] at hi2
        have hw : w = ch a i.succ := Option.some.inj hi2
        rwa [← hw]
    | cons a₀ T ih =>
      intro hnd hTA
      rw [List.nodup_cons] at hnd
      have ha₀A : a₀ ∈ A := hTA a₀ List.mem_cons_self
      have ha₀B : a₀ ∈ B := hA_sub ha₀A
      obtain ⟨L₀, hlen₀, hL₀_disj, hL₀_union, hL₀_ecp, hL₀_ecT, hL₀_ecO, hL₀_rem⟩ :=
        ih hnd.2 (fun a ha => hTA a (List.mem_cons_of_mem _ ha))
      obtain ⟨ha₀_ends, ha₀_steps, ha₀_sink_not⟩ := hL₀_rem a₀ ha₀A hnd.1
      have hch0_eq : (ch a₀ 0).val = a₀ := by
        have h0 := (hch a₀ ha₀B).1 0
        exact congrArg Subtype.val (Option.some.inj h0).symm
      have ha₀_not_L₀ : s(p, (ch a₀ 0).val) ∉ edgeUnion L₀ := by
        rw [hch0_eq, hL₀_union]
        rintro (hm | ⟨a, haT, heq⟩)
        · exact hnot a₀ ha₀B hm
        · simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at heq
          rcases heq with ⟨_, h⟩ | ⟨h, _⟩
          · subst h; exact hnd.1 haT
          · exact (hadj a (hA_sub (hTA a (List.mem_cons_of_mem _ haT)))).ne h
      let w₀ : Fin (mlen a₀ + 1) → V := fun i => (ch a₀ i).val
      let idx₀ : Fin (mlen a₀ + 1) → Fin L₀.length :=
        fun i => ⟨(idx (ch a₀ i)).val, hlen₀.symm ▸ (idx (ch a₀ i)).isLt⟩
      have hw₀_inj : Function.Injective w₀ := fun i j hij =>
        Fin.ext (hiter_disj_or_eq ha₀B ha₀B i.val j.val (ch a₀ i)
          ((hch a₀ ha₀B).1 i) (Subtype.ext hij ▸ (hch a₀ ha₀B).1 j)).2
      have hadj0 : G.Adj p (w₀ 0) := by dsimp only [w₀]; rw [hch0_eq]; exact hadj a₀ ha₀B
      obtain ⟨L₁, hlen₁, hL₁_disj, hL₁_union, hL₁_ecp, hL₁_eca0, hL₁_ecO, hL₁_unch, hL₁_pres⟩ :=
        absorb_chain_tracking_ec (mlen a₀) L₀ hL₀_disj p w₀ idx₀
          hw₀_inj (fun i => hU_ne (ch a₀ i)) hadj0
          ha₀_not_L₀ ha₀_ends ha₀_steps ha₀_sink_not
      have hw0_eq : w₀ 0 = a₀ := hch0_eq
      rw [hw0_eq] at hL₁_union hL₁_eca0 hL₁_ecO
      refine ⟨L₁, hlen₁.trans hlen₀, hL₁_disj, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hL₁_union, hL₀_union]
        ext e; simp only [Set.mem_insert_iff, Set.mem_union, Set.mem_ofPred_eq, List.mem_cons]
        constructor
        · rintro (rfl | heL | ⟨a, haT, rfl⟩)
          · exact Or.inr ⟨a₀, Or.inl rfl, rfl⟩
          · exact Or.inl heL
          · exact Or.inr ⟨a, Or.inr haT, rfl⟩
        · rintro (heL | ⟨a, rfl | haT, rfl⟩)
          · exact Or.inr (Or.inl heL)
          · exact Or.inl rfl
          · exact Or.inr (Or.inr ⟨a, haT, rfl⟩)
      · rw [hL₁_ecp, hL₀_ecp, List.length_cons]; omega
      · intro a ha
        rcases List.mem_cons.mp ha with rfl | haT
        · rw [hL₁_eca0, hL₀_ecO a (hadj a ha₀B).ne.symm hnd.1]
        · have ha_ne : a ≠ a₀ := fun h => hnd.1 (h ▸ haT)
          have ha_nep : a ≠ p := (hadj a (hA_sub (hTA a (List.mem_cons_of_mem _ haT)))).ne.symm
          rw [hL₁_ecO a ha_nep ha_ne, hL₀_ecT a haT]
      · intro v hvp hvnot
        rw [List.mem_cons, not_or] at hvnot
        rw [hL₁_ecO v hvp hvnot.1, hL₀_ecO v hvp hvnot.2]
      · intro a haA ha_not_cons
        rw [List.mem_cons, not_or] at ha_not_cons
        have ha_ne_a₀ : a ≠ a₀ := ha_not_cons.1
        have haB : a ∈ B := hA_sub haA
        obtain ⟨ha_ends, ha_steps, ha_sink_not⟩ := hL₀_rem a haA ha_not_cons.2
        have hdisj_ch : ∀ (i : Fin (mlen a + 1)) (k' : Fin (mlen a₀ + 1)), (ch a i).val ≠ w₀ k' := by
          intro i k' heq
          have := (hiter_disj_or_eq haB ha₀B i.val k'.val (ch a i)
            ((hch a haB).1 i) (Subtype.ext heq ▸ (hch a₀ ha₀B).1 k')).1
          exact ha_ne_a₀ this
        have hsidx_not_in_idx₀ : ∀ k' : Fin (mlen a₀ + 1),
            idx₀ k' ≠ ⟨(sidx a).val, hlen₀.symm ▸ (sidx a).isLt⟩ := by
          intro k' heq
          have heq' : idx (ch a₀ k') = sidx a := Fin.ext (by simpa [idx₀] using congrArg Fin.val heq)
          by_cases hlast : k' = Fin.last (mlen a₀)
          · subst hlast
            exact ha_ne_a₀ (hA_inj haA ha₀A heq'.symm)
          · have hk_lt : k'.val < mlen a₀ :=
              Nat.lt_of_le_of_ne (Nat.le_of_lt_succ k'.isLt) (fun h => hlast (Fin.ext h))
            have hk1 := (hch a₀ ha₀B).1 k'
            have hk2 := (hch a₀ ha₀B).1 ⟨k'.val + 1, by omega⟩
            change (iter _ k'.val).bind step = some _ at hk2
            rw [hk1, Option.bind_some] at hk2
            rcases hstep (ch a₀ k') with ⟨hnone, _⟩ | ⟨_, _, hfs⟩
            · rw [hnone] at hk2; cases hk2
            · have hp_in : p ∈ (L[(idx (ch a₀ k')).val]).walk.support :=
                Walk.fst_mem_support_of_mem_edges _
                  ((Walk.mem_edges_toSubgraph _).mp (isFirstStepFrom_edge_mem hfs))
              have hget : L[(idx (ch a₀ k')).val] = L[(sidx a).val] := by
                have hval : (idx (ch a₀ k')).val = (sidx a).val := congrArg Fin.val heq'
                simp only [hval]
              rw [hget] at hp_in
              exact hp_not_sink a haB hp_in
        have hsidx_unch : L₁[(sidx a).val]'((hlen₁.trans hlen₀).symm ▸ (sidx a).isLt) =
            L₀[(sidx a).val]'(hlen₀.symm ▸ (sidx a).isLt) :=
          hL₁_unch ⟨(sidx a).val, hlen₀.symm ▸ (sidx a).isLt⟩ hsidx_not_in_idx₀
        have hstep_ne_sink₀ : ∀ (i : Fin (mlen a)),
            (⟨(idx (ch a i.castSucc)).val, hlen₀.symm ▸ (idx (ch a i.castSucc)).isLt⟩ : Fin L₀.length) ≠
              idx₀ (Fin.last (mlen a₀)) := by
          intro i heq
          have heq' : idx (ch a i.castSucc) = sidx a₀ :=
            Fin.ext (by simpa [idx₀, sidx, sink] using congrArg Fin.val heq)
          have hk1 := (hch a haB).1 i.castSucc
          have hk2 := (hch a haB).1 i.succ
          simp only [Fin.val_castSucc] at hk1
          change (iter _ i.val).bind step = some _ at hk2
          rw [hk1, Option.bind_some] at hk2
          rcases hstep (ch a i.castSucc) with ⟨hnone, _⟩ | ⟨_, _, hfs0⟩
          · rw [hnone] at hk2; cases hk2
          · have hp_in : p ∈ (L[(idx (ch a i.castSucc)).val]).walk.support :=
              Walk.fst_mem_support_of_mem_edges _
                ((Walk.mem_edges_toSubgraph _).mp (isFirstStepFrom_edge_mem hfs0))
            have hget : L[(idx (ch a i.castSucc)).val] = L[(sidx a₀).val] := by
              have hval : (idx (ch a i.castSucc)).val = (sidx a₀).val := congrArg Fin.val heq'
              simp only [hval]
            rw [hget] at hp_in
            exact hp_not_sink a₀ ha₀B hp_in
        refine ⟨?_, ?_, ?_⟩
        · intro i
          by_cases hlast : i = Fin.last (mlen a)
          · subst hlast
            have h1 := ha_ends (Fin.last (mlen a))
            change (sink a).val = (L₀[(sidx a).val]'(hlen₀.symm ▸ (sidx a).isLt)).fst ∨
                   (sink a).val = (L₀[(sidx a).val]'(hlen₀.symm ▸ (sidx a).isLt)).snd at h1
            change (sink a).val = (L₁[(sidx a).val]'((hlen₁.trans hlen₀).symm ▸ (sidx a).isLt)).fst ∨
                   (sink a).val = (L₁[(sidx a).val]'((hlen₁.trans hlen₀).symm ▸ (sidx a).isLt)).snd
            rw [hsidx_unch]; exact h1
          · have hi_lt : i.val < mlen a :=
              Nat.lt_of_le_of_ne (Nat.le_of_lt_succ i.isLt) (fun h => hlast (Fin.ext h))
            let i' : Fin (mlen a) := ⟨i.val, hi_lt⟩
            have hi_eq : i = i'.castSucc := Fin.ext rfl
            rw [hi_eq]
            exact (hL₁_pres ⟨(idx (ch a i'.castSucc)).val, hlen₀.symm ▸ (idx (ch a i'.castSucc)).isLt⟩
              (ch a i'.castSucc).val (ch a i'.succ).val (hstep_ne_sink₀ i') (hdisj_ch i'.castSucc)
              (ha_ends i'.castSucc) (ha_steps i')).1
        · intro i
          exact (hL₁_pres ⟨(idx (ch a i.castSucc)).val, hlen₀.symm ▸ (idx (ch a i.castSucc)).isLt⟩
            (ch a i.castSucc).val (ch a i.succ).val (hstep_ne_sink₀ i) (hdisj_ch i.castSucc)
            (ha_ends i.castSucc) (ha_steps i)).2
        · rw [hsidx_unch]; exact ha_sink_not
  obtain ⟨L₁, hlen₁, hL₁_disj, hL₁_union, hL₁_ecp, hL₁_ecA, hL₁_ecO, _⟩ :=
    hexec_sub A.toList (Finset.nodup_toList A) (fun a ha => (Finset.mem_toList).mp ha)
  refine ⟨A, L₁, hA_sub, hA_card, hlen₁, hL₁_disj, ?_, ?_, ?_, ?_⟩
  · rw [hL₁_union]; ext e; simp [Finset.mem_toList]
  · rw [hL₁_ecp, Finset.length_toList, hA_card]
  · intro a ha; exact hL₁_ecA a (Finset.mem_toList.mpr ha)
  · intro v hvp hvA; exact hL₁_ecO v hvp (by simpa [Finset.mem_toList] using hvA)

/- ### 2. Case 0 (All Positive-Degree Vertices Odd) & Star-Deletion Degrees -/

/-- **Case 0:** If every even-degree vertex of `G` is isolated (`deg = 0`), then `G` admits a clean
pure path decomposition of size `≤ Fintype.card V / 2` (with empty even support!). -/
private theorem pyber_clean_case0 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (h0 : ∀ v : V, Even (G.degree v) → G.degree v = 0) :
    ∃ L : List (PathPiece G), IsCleanDecomp G L ∧ L.length ≤ Fintype.card V / 2 := by
  classical
  let VO : Set V := {v : V | Odd (G.degree v)}
  let GO := G.induce VO
  have hGO_deg : ∀ x : VO, GO.degree x = G.degree x.val := by
    intro x
    rw [← GO.card_neighborFinset_eq_degree, ← G.card_neighborFinset_eq_degree]
    have hinj : Function.Injective (Subtype.val : VO → V) := Subtype.val_injective
    rw [← Finset.card_image_of_injective _ hinj]
    congr 1
    ext z
    simp only [Finset.mem_image, mem_neighborFinset]
    constructor
    · rintro ⟨⟨z', _⟩, hxz, rfl⟩; exact hxz
    · intro hxz
      have hz_odd : Odd (G.degree z) := by
        rw [← Nat.not_even_iff_odd]
        intro hev
        have hpos : 0 < G.degree z := deg_pos_of_adj hxz.symm
        have hzero := h0 z hev
        omega
      exact ⟨⟨z, hz_odd⟩, hxz, rfl⟩
  have hGO_odd : ∀ x : VO, Odd (GO.degree x) := fun x => by rw [hGO_deg x]; exact x.property
  obtain ⟨LO, hLO_dec, hLO_len, hLO_ec⟩ := lovasz_all_odd_list GO hGO_odd
  let f : GO →g G := indHom G VO
  have hf_inj : Function.Injective f := indHom_injective G VO
  let L := LO.map (PathPiece.map f hf_inj)
  have hL_dec : IsPathListDecomp G L := by
    refine ⟨hLO_dec.1.map f hf_inj, ?_⟩
    rw [edgeUnion_map, hLO_dec.2]
    ext e
    simp only [Set.mem_image]
    constructor
    · rintro ⟨e', he', rfl⟩
      induction e' using Sym2.ind with
      | _ a b => exact he'
    · intro he
      induction e using Sym2.ind with
      | _ a b =>
        have he' : G.Adj a b := he
        have ha_odd : Odd (G.degree a) := by
          rw [← Nat.not_even_iff_odd]; intro hev
          have h1 := deg_pos_of_adj he'; have h2 := h0 a hev; omega
        have hb_odd : Odd (G.degree b) := by
          rw [← Nat.not_even_iff_odd]; intro hev
          have h1 := deg_pos_of_adj he'.symm; have h2 := h0 b hev; omega
        refine ⟨s(⟨a, ha_odd⟩, ⟨b, hb_odd⟩), he', ?_⟩
        rw [Sym2.map_mk]; rfl
  refine ⟨L, ⟨hL_dec, ?_, ?_⟩, ?_⟩
  · intro v hodd
    have h1 := endCount_map_apply f hf_inj LO ⟨v, hodd⟩
    change endCount L v = endCount LO ⟨v, hodd⟩ at h1
    rw [h1, hLO_ec ⟨v, hodd⟩]
  · intro v hev
    left
    refine endCount_map_of_notMem_range f hf_inj LO ?_
    rintro ⟨⟨u, hu_odd⟩, hu_eq⟩
    have hv_eq : u = v := hu_eq
    subst hv_eq
    exact (Nat.not_even_iff_odd.mpr hu_odd) hev
  · rw [List.length_map, hLO_len]
    exact Nat.div_le_div_right (Fintype.card_subtype_le _)

/-- Degree formulas when deleting a star `{s(p, w) | w ∈ B}` at `p` (where `∀ w ∈ B, G.Adj p w`). -/
private lemma degree_delStar {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (p : V) (B : Finset V) (hadj : ∀ w ∈ B, G.Adj p w)
    [DecidableRel (delEdges G {e | ∃ w ∈ B, e = s(p, w)}).Adj] :
    (delEdges G {e | ∃ w ∈ B, e = s(p, w)}).degree p + B.card = G.degree p ∧
    (∀ w ∈ B, (delEdges G {e | ∃ w ∈ B, e = s(p, w)}).degree w + 1 = G.degree w) ∧
    (∀ v : V, v ≠ p → v ∉ B → (delEdges G {e | ∃ w ∈ B, e = s(p, w)}).degree v = G.degree v) := by
  let S : Set (Sym2 V) := {e | ∃ w ∈ B, e = s(p, w)}
  let H := delEdges G S
  have hB_sub : B ⊆ G.neighborFinset p := fun w hw =>
    (mem_neighborFinset G p w).mpr (hadj w hw)
  have hHp : H.neighborFinset p = G.neighborFinset p \ B := by
    ext z
    rw [mem_neighborFinset, Finset.mem_sdiff, mem_neighborFinset]
    change (G.Adj p z ∧ s(p, z) ∉ S) ↔ G.Adj p z ∧ z ∉ B
    constructor
    · rintro ⟨hpz, hnot⟩
      exact ⟨hpz, fun hzB => hnot ⟨z, hzB, rfl⟩⟩
    · rintro ⟨hpz, hzB⟩
      refine ⟨hpz, ?_⟩
      rintro ⟨w, hwB, heq⟩
      simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at heq
      rcases heq with ⟨_, rfl⟩ | ⟨h1, _⟩
      · exact hzB hwB
      · exact (hadj w hwB).ne h1
  refine ⟨?_, ?_, ?_⟩
  · change H.degree p + B.card = G.degree p
    rw [← H.card_neighborFinset_eq_degree, ← G.card_neighborFinset_eq_degree, hHp,
      Finset.card_sdiff_add_card_eq_card hB_sub]
  · intro w hwB
    change H.degree w + 1 = G.degree w
    have hHw : H.neighborFinset w = (G.neighborFinset w).erase p := by
      ext z
      rw [mem_neighborFinset, Finset.mem_erase, mem_neighborFinset]
      change (G.Adj w z ∧ s(w, z) ∉ S) ↔ z ≠ p ∧ G.Adj w z
      constructor
      · rintro ⟨hwz, hnot⟩
        refine ⟨?_, hwz⟩
        rintro rfl
        exact hnot ⟨w, hwB, Sym2.eq_swap⟩
      · rintro ⟨hzp, hwz⟩
        refine ⟨hwz, ?_⟩
        rintro ⟨w', hw'B, heq⟩
        simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at heq
        rcases heq with ⟨hwp, _⟩ | ⟨_, hzp'⟩
        · exact (hadj w hwB).ne hwp.symm
        · exact hzp hzp'
    have hp_in : p ∈ G.neighborFinset w := (mem_neighborFinset G w p).mpr (hadj w hwB).symm
    rw [← H.card_neighborFinset_eq_degree, ← G.card_neighborFinset_eq_degree, hHw,
      Finset.card_erase_of_mem hp_in]
    have hpos : 0 < (G.neighborFinset w).card := Finset.card_pos.mpr ⟨p, hp_in⟩
    omega
  · intro v hvp hvB
    change H.degree v = G.degree v
    have hHv : H.neighborFinset v = G.neighborFinset v := by
      ext z
      rw [mem_neighborFinset, mem_neighborFinset]
      change (G.Adj v z ∧ s(v, z) ∉ S) ↔ G.Adj v z
      constructor
      · exact fun h => h.1
      · intro hvz
        refine ⟨hvz, ?_⟩
        rintro ⟨w, hwB, heq⟩
        simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at heq
        rcases heq with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact hvp h1
        · exact hvB (h1 ▸ hwB)
    rw [← H.card_neighborFinset_eq_degree, ← G.card_neighborFinset_eq_degree, hHv]

/- ### 3. Phase-2 Sequential Local Absorption & Clean Pyber (`IsEvenIndepSet` & `IsEvenForest`) -/

/-- **Phase-2 Absorption:** Given `D ⊆ E_p` (even neighbors of odd `p` in `G` with `IsEvenIndepSet G`),
absorb all edges `{s(p, w) | w ∈ D}` one by one using `local_absorb_uncovered_edge` with
`pivot = w, y = p`, keeping `L.length` constant! -/
private lemma phase2_absorb_deferred {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hind : IsEvenIndepSet G)
    (p : V) (D : Finset V)
    (hD_adj : ∀ w ∈ D, G.Adj p w)
    (hD_ev : ∀ w ∈ D, Even (G.degree w))
    (L : List (PathPiece G)) (hL : PairwiseEdgeDisj L)
    (hD_not : ∀ w ∈ D, s(p, w) ∉ edgeUnion L)
    (hL_p : endCount L p = D.card + 1)
    (hL_D : ∀ w ∈ D, endCount L w = 1)
    (hL_odd : ∀ u : V, u ≠ p → Odd (G.degree u) → endCount L u = 1) :
    ∃ L' : List (PathPiece G),
      L'.length = L.length ∧
      PairwiseEdgeDisj L' ∧
      edgeUnion L' = edgeUnion L ∪ {e | ∃ w ∈ D, e = s(p, w)} ∧
      endCount L' p = 1 ∧
      (∀ w ∈ D, endCount L' w = 2) ∧
      (∀ v : V, v ≠ p → v ∉ D → endCount L' v = endCount L v) := by
  induction D using Finset.induction_on generalizing L with
  | empty =>
    refine ⟨L, rfl, hL, by ext e; simp, by simpa using hL_p, by simp, fun _ _ _ => rfl⟩
  | insert w₀ s hw₀s ih =>
    have hw₀_adj : G.Adj p w₀ := hD_adj w₀ (Finset.mem_insert_self w₀ s)
    have hw₀_ev : Even (G.degree w₀) := hD_ev w₀ (Finset.mem_insert_self w₀ s)
    have hw₀_not : s(w₀, p) ∉ edgeUnion L := by
      rw [Sym2.eq_swap]; exact hD_not w₀ (Finset.mem_insert_self w₀ s)
    have hp_pos : 1 ≤ endCount L p := by rw [hL_p]; omega
    have hnb_pos : ∀ u : V, s(w₀, u) ∈ edgeUnion L → 1 ≤ endCount L u := by
      intro u hu
      have hw₀u : G.Adj w₀ u := adj_of_edgeUnion hu
      by_cases hup : u = p
      · rwa [hup]
      · have hu_odd : Odd (G.degree u) := hind w₀ u hw₀u hw₀_ev
        rw [hL_odd u hup hu_odd]
    obtain ⟨L₁, hL₁_len, hL₁_disj, hL₁_union, hL₁_w0, hL₁_p, hL₁_other⟩ :=
      local_absorb_uncovered_edge L hL w₀ p hw₀_adj.symm hw₀_not hp_pos hnb_pos
    have hcard_ins : (insert w₀ s).card = s.card + 1 := Finset.card_insert_of_notMem hw₀s
    have hL₁_p_eq : endCount L₁ p = s.card + 1 := by omega
    have hL₁_w0_eq : endCount L₁ w₀ = 2 := by
      have := hL_D w₀ (Finset.mem_insert_self w₀ s); omega
    have hs_not : ∀ w ∈ s, s(p, w) ∉ edgeUnion L₁ := by
      intro w hws
      rw [hL₁_union]
      rintro (heq | hm)
      · simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at heq
        rcases heq with ⟨hpw0, _⟩ | ⟨_, hww0⟩
        · exact hw₀_adj.ne hpw0
        · exact hw₀s (hww0 ▸ hws)
      · exact hD_not w (Finset.mem_insert_of_mem hws) hm
    have hs_ec : ∀ w ∈ s, endCount L₁ w = 1 := by
      intro w hws
      have hww0 : w ≠ w₀ := fun h => hw₀s (h ▸ hws)
      have hwp : w ≠ p := (hD_adj w (Finset.mem_insert_of_mem hws)).ne.symm
      rw [hL₁_other w hww0 hwp]
      exact hL_D w (Finset.mem_insert_of_mem hws)
    have hL₁_odd : ∀ u : V, u ≠ p → Odd (G.degree u) → endCount L₁ u = 1 := by
      intro u hup hu_odd
      have huw0 : u ≠ w₀ := fun h => (Nat.not_even_iff_odd.mpr hu_odd) (h ▸ hw₀_ev)
      rw [hL₁_other u huw0 hup]
      exact hL_odd u hup hu_odd
    obtain ⟨L', hL'_len, hL'_disj, hL'_union, hL'_p, hL'_s, hL'_other⟩ :=
      ih (fun w hw => hD_adj w (Finset.mem_insert_of_mem hw))
         (fun w hw => hD_ev w (Finset.mem_insert_of_mem hw))
         L₁ hL₁_disj hs_not hL₁_p_eq hs_ec hL₁_odd
    refine ⟨L', hL'_len.trans hL₁_len, hL'_disj, ?_, hL'_p, ?_, ?_⟩
    · rw [hL'_union, hL₁_union, Sym2.eq_swap]
      ext e
      simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_ofPred_eq, Finset.mem_insert]
      constructor
      · rintro ((rfl | heL) | ⟨w, hws, rfl⟩)
        · exact Or.inr ⟨w₀, Or.inl rfl, rfl⟩
        · exact Or.inl heL
        · exact Or.inr ⟨w, Or.inr hws, rfl⟩
      · rintro (heL | ⟨w, rfl | hws, rfl⟩)
        · exact Or.inl (Or.inr heL)
        · exact Or.inl (Or.inl rfl)
        · exact Or.inr ⟨w, hws, rfl⟩
    · intro w hw
      rcases Finset.mem_insert.mp hw with rfl | hws
      · rw [hL'_other w hw₀_adj.ne.symm hw₀s, hL₁_w0_eq]
      · exact hL'_s w hws
    · intro v hvp hvnot
      have hvw0 : v ≠ w₀ := fun h => hvnot (h ▸ Finset.mem_insert_self w₀ s)
      have hvs : v ∉ s := fun h => hvnot (Finset.mem_insert_of_mem h)
      rw [hL'_other v hvp hvs, hL₁_other v hvw0 hvp]

/-- **Clean Pyber (1996) for Even Independent Sets (`pyber_1996_clean_indep`):**
If `IsEvenIndepSet G`, then `G` admits a clean pure path decomposition `L` with
`L.length ≤ Fintype.card V / 2`. -/
theorem pyber_1996_clean_indep {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hind : IsEvenIndepSet G) :
    ∃ L : List (PathPiece G), IsCleanDecomp G L ∧ L.length ≤ Fintype.card V / 2 := by
  classical
  suffices ∀ (m : ℕ) (G : SimpleGraph V) [DecidableRel G.Adj],
      G.edgeFinset.card = m → IsEvenIndepSet G →
      ∃ L : List (PathPiece G), IsCleanDecomp G L ∧ L.length ≤ Fintype.card V / 2 from
    this G.edgeFinset.card G rfl hind
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro G _ hm hind
    by_cases hcase0 : ∀ v : V, Even (G.degree v) → G.degree v = 0
    · exact pyber_clean_case0 G hcase0
    push Not at hcase0
    obtain ⟨w₀, hw₀_ev, hw₀_ne0⟩ := hcase0
    have hw₀_pos : 0 < (G.neighborFinset w₀).card := by
      rw [G.card_neighborFinset_eq_degree]; omega
    obtain ⟨p, hp_mem⟩ := Finset.card_pos.mp hw₀_pos
    have hpw₀ : G.Adj p w₀ := ((mem_neighborFinset G w₀ p).mp hp_mem).symm
    have hp_odd : Odd (G.degree p) := hind w₀ p hpw₀.symm hw₀_ev
    -- `E_p`: all even-degree neighbors of `p` in `G`!
    let Ep : Finset V := Finset.univ.filter (fun w : V => G.Adj p w ∧ Even (G.degree w))
    have hw₀_Ep : w₀ ∈ Ep := Finset.mem_filter.mpr ⟨Finset.mem_univ w₀, hpw₀, hw₀_ev⟩
    have hEp_adj : ∀ w ∈ Ep, G.Adj p w := fun w hw => (Finset.mem_filter.mp hw).2.1
    have hEp_ev : ∀ w ∈ Ep, Even (G.degree w) := fun w hw => (Finset.mem_filter.mp hw).2.2
    let t := Ep.card
    have ht_pos : 1 ≤ t := Finset.card_pos.mpr ⟨w₀, hw₀_Ep⟩
    -- Delete star `S := {s(p, w) | w ∈ E_p}` to obtain `H`!
    let S : Set (Sym2 V) := {e | ∃ w ∈ Ep, e = s(p, w)}
    let H := delEdges G S
    have hH_le : H ≤ G := delEdges_le G S
    have hH_lt : H.edgeFinset.card < m := by
      rw [← hm]
      exact card_edgeFinset_delEdges_lt G S (e := s(p, w₀)) hpw₀ ⟨w₀, hw₀_Ep, rfl⟩
    obtain ⟨hdeg_p, hdeg_Ep, hdeg_other⟩ := degree_delStar G p Ep hEp_adj
    change H.degree p + t = G.degree p at hdeg_p
    change ∀ w ∈ Ep, H.degree w + 1 = G.degree w at hdeg_Ep
    change ∀ v : V, v ≠ p → v ∉ Ep → H.degree v = G.degree v at hdeg_other
    -- Every `w ∈ Ep` is ODD in `H`; every `v ∉ insert p Ep` keeps its exact `G`-degree!
    have hH_odd_Ep : ∀ w ∈ Ep, Odd (H.degree w) := by
      intro w hw
      have hdw := hdeg_Ep w hw
      rcases hEp_ev w hw with ⟨r, hr⟩
      have hpos : 1 ≤ G.degree w := deg_pos_of_adj (hEp_adj w hw).symm
      exact ⟨r - 1, by omega⟩
    -- `H` STILL satisfies `IsEvenIndepSet H`!
    have hH_ind : IsEvenIndepSet H := by
      intro u v huv hev_u
      have huv_G : G.Adj u v := hH_le huv
      have huv_notS : s(u, v) ∉ S := huv.2
      have hu_notEp : u ∉ Ep := fun huEp =>
        (Nat.not_even_iff_odd.mpr (hH_odd_Ep u huEp)) hev_u
      have hv_notEp : v ∉ Ep := by
        intro hvEp
        by_cases hup : u = p
        · subst hup; exact huv_notS ⟨v, hvEp, rfl⟩
        · have hu_ev_G : Even (G.degree u) := by rwa [← hdeg_other u hup hu_notEp]
          exact (Nat.not_even_iff_odd.mpr (hind u v huv_G hu_ev_G)) (hEp_ev v hvEp)
      by_cases hup : u = p
      · subst hup
        have hvp : v ≠ u := huv_G.ne.symm
        have hv_odd_G : Odd (G.degree v) := by
          rw [← Nat.not_even_iff_odd]
          intro hv_ev
          exact hv_notEp (Finset.mem_filter.mpr ⟨Finset.mem_univ v, huv_G, hv_ev⟩)
        rwa [hdeg_other v hvp hv_notEp]
      · have hu_ev_G : Even (G.degree u) := by rwa [← hdeg_other u hup hu_notEp]
        have hv_odd_G : Odd (G.degree v) := hind u v huv_G hu_ev_G
        by_cases hvp : v = p
        · subst hvp
          exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ u, huv_G.symm, hu_ev_G⟩) hu_notEp
        · rwa [hdeg_other v hvp hv_notEp]
    -- Apply IH to `H`!
    obtain ⟨L_H, hclean_H, hlen_H⟩ := ih H.edgeFinset.card hH_lt H rfl hH_ind
    -- Map `L_H` into `G` via `homLe hH_le`!
    let L := L_H.map (PathPiece.map (homLe hH_le) (homLe_injective hH_le))
    have hL_len : L.length = L_H.length := by simp [L]
    have hL_disj : PairwiseEdgeDisj L := hclean_H.1.1.map _ _
    have hL_union : edgeUnion L = H.edgeSet := by
      rw [edgeUnion_map, hclean_H.1.2]
      ext e; simp only [Set.mem_image]
      constructor
      · rintro ⟨e', he', rfl⟩
        induction e' using Sym2.ind with | _ a b => exact he'
      · intro he
        induction e using Sym2.ind with
        | _ a b => exact ⟨s(a, b), he, by simp [homLe]⟩
    have hL_ec : ∀ v : V, endCount L v = endCount L_H v := fun v =>
      endCount_map_apply (homLe hH_le) (homLe_injective hH_le) L_H v
    have hEp_not_L : ∀ w ∈ Ep, s(p, w) ∉ edgeUnion L := by
      intro w hw hm
      rw [hL_union] at hm
      exact hm.2 ⟨w, hw, rfl⟩
    -- Every `G`-neighbor `v` of `p` is ODD in `H`, hence `endCount L v = 1 ≥ 1`!
    have hnb_pos : ∀ v : V, G.Adj p v → 1 ≤ endCount L v := by
      intro v hpv
      rw [hL_ec v]
      by_cases hvEp : v ∈ Ep
      · rw [hclean_H.2.1 v (hH_odd_Ep v hvEp)]
      · have hv_odd_G : Odd (G.degree v) := by
          rw [← Nat.not_even_iff_odd]; intro hev
          exact hvEp (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hpv, hev⟩)
        have hv_odd_H : Odd (H.degree v) := by rwa [hdeg_other v hpv.ne.symm hvEp]
        rw [hclean_H.2.1 v hv_odd_H]
    -- Exact Phase-1 target size `k` balancing `endCount L p`!
    let k : ℕ := if Even t then t / 2 else if endCount L p = 0 then t / 2 + 1 else t / 2
    have hk_le : k ≤ Ep.card - Ep.card / 2 := by
      dsimp only [k, t]
      split_ifs with hevt _
      · rcases hevt with ⟨s, hs⟩; omega
      · rcases Nat.not_even_iff_odd.mp hevt with ⟨s, hs⟩; omega
      · omega
    -- Check `endCount L p` parity from `H.degree p + t = G.degree p` (odd)!
    have hec_p_cases :
        (Even t ∧ endCount L p = 1) ∨
        (Odd t ∧ (endCount L p = 0 ∨ endCount L p = 2)) := by
      rw [hL_ec p]
      by_cases hevt : Even t
      · left
        have hp_odd_H : Odd (H.degree p) := by
          rcases hp_odd with ⟨r, hr⟩; rcases hevt with ⟨s, hs⟩
          exact ⟨r - s, by omega⟩
        exact ⟨hevt, hclean_H.2.1 p hp_odd_H⟩
      · right
        have hoddt : Odd t := Nat.not_even_iff_odd.mp hevt
        have hp_ev_H : Even (H.degree p) := by
          rcases hp_odd with ⟨r, hr⟩; rcases hoddt with ⟨s, hs⟩
          exact ⟨r - s, by omega⟩
        exact ⟨hoddt, hclean_H.2.2 p hp_ev_H⟩
    -- Phase 1: Absorb `A ⊆ Ep` (`A.card = k`) around pivot `p`!
    obtain ⟨A, L₁, hA_sub, hA_card, hL₁_len, hL₁_disj, hL₁_union, hL₁_ecp, hL₁_ecA, hL₁_ecO⟩ :=
      phase1_absorb_subset L hL_disj p Ep hEp_adj hEp_not_L hnb_pos k hk_le
    -- Phase 2: Absorb `D := Ep \ A` (`D.card = t - k`) using `local_absorb_uncovered_edge`!
    let D := Ep \ A
    have hD_card : D.card + k = t := by
      dsimp only [D, t]; rw [← hA_card]; exact Finset.card_sdiff_add_card_eq_card hA_sub
    have hL₁_p_exact : endCount L₁ p = D.card + 1 := by
      rw [hL₁_ecp]
      rcases hec_p_cases with ⟨hevt, hep1⟩ | ⟨hoddt, hep0 | hep2⟩
      · have hk_eq : k = t / 2 := if_pos hevt
        rcases hevt with ⟨s, hs⟩; omega
      · have hnevt : ¬Even t := Nat.not_even_iff_odd.mpr hoddt
        have hk_eq : k = t / 2 + 1 := by simp [k, hnevt, hep0]
        rcases hoddt with ⟨s, hs⟩; omega
      · have hnevt : ¬Even t := Nat.not_even_iff_odd.mpr hoddt
        have hk_eq : k = t / 2 := by simp [k, hnevt, hep2]
        rcases hoddt with ⟨s, hs⟩; omega
    have hD_not_L₁ : ∀ w ∈ D, s(p, w) ∉ edgeUnion L₁ := by
      intro w hwD
      have hwEp : w ∈ Ep := (Finset.mem_sdiff.mp hwD).1
      have hwA : w ∉ A := (Finset.mem_sdiff.mp hwD).2
      rw [hL₁_union]
      rintro (hm | ⟨a, haA, heq⟩)
      · exact hEp_not_L w hwEp hm
      · simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at heq
        rcases heq with ⟨_, hwa⟩ | ⟨hpa, _⟩
        · exact hwA (hwa ▸ haA)
        · exact (hEp_adj a (hA_sub haA)).ne hpa
    have hL₁_D : ∀ w ∈ D, endCount L₁ w = 1 := by
      intro w hwD
      have hwEp : w ∈ Ep := (Finset.mem_sdiff.mp hwD).1
      have hwA : w ∉ A := (Finset.mem_sdiff.mp hwD).2
      rw [hL₁_ecO w (hEp_adj w hwEp).ne.symm hwA, hL_ec w]
      exact hclean_H.2.1 w (hH_odd_Ep w hwEp)
    have hL₁_odd : ∀ u : V, u ≠ p → Odd (G.degree u) → endCount L₁ u = 1 := by
      intro u hup hu_odd
      have huEp : u ∉ Ep := fun hu => (Nat.not_even_iff_odd.mpr hu_odd) (hEp_ev u hu)
      have huA : u ∉ A := fun hu => huEp (hA_sub hu)
      rw [hL₁_ecO u hup huA, hL_ec u]
      exact hclean_H.2.1 u (by rwa [hdeg_other u hup huEp])
    obtain ⟨L₂, hL₂_len, hL₂_disj, hL₂_union, hL₂_ecp, hL₂_ecD, hL₂_ecO⟩ :=
      phase2_absorb_deferred G hind p D
        (fun w hw => hEp_adj w (Finset.mem_sdiff.mp hw).1)
        (fun w hw => hEp_ev w (Finset.mem_sdiff.mp hw).1)
        L₁ hL₁_disj hD_not_L₁ hL₁_p_exact hL₁_D hL₁_odd
    have hL₂_edge : edgeUnion L₂ = G.edgeSet := by
      rw [hL₂_union, hL₁_union, hL_union]
      ext e
      simp only [Set.mem_union, Set.mem_ofPred_eq, H, delEdges_edgeSet, Set.mem_sdiff, S]
      constructor
      · rintro ((⟨heG, _⟩ | ⟨a, haA, rfl⟩) | ⟨w, hwD, rfl⟩)
        · exact heG
        · exact hEp_adj a (hA_sub haA)
        · exact hEp_adj w (Finset.mem_sdiff.mp hwD).1
      · intro heG
        by_cases heS : ∃ w ∈ Ep, e = s(p, w)
        · rcases heS with ⟨w, hwEp, rfl⟩
          by_cases hwA : w ∈ A
          · exact Or.inl (Or.inr ⟨w, hwA, rfl⟩)
          · exact Or.inr ⟨w, Finset.mem_sdiff.mpr ⟨hwEp, hwA⟩, rfl⟩
        · exact Or.inl (Or.inl ⟨heG, heS⟩)
    refine ⟨L₂, ⟨⟨hL₂_disj, hL₂_edge⟩, ?_, ?_⟩, ?_⟩
    · intro v hv_odd
      by_cases hvp : v = p
      · subst hvp; exact hL₂_ecp
      · have hvEp : v ∉ Ep := fun hv => (Nat.not_even_iff_odd.mpr hv_odd) (hEp_ev v hv)
        have hvD : v ∉ D := fun hv => hvEp (Finset.mem_sdiff.mp hv).1
        rw [hL₂_ecO v hvp hvD]
        exact hL₁_odd v hvp hv_odd
    · intro v hv_ev
      have hvp : v ≠ p := fun h => (Nat.not_even_iff_odd.mpr hp_odd) (h ▸ hv_ev)
      by_cases hvEp : v ∈ Ep
      · by_cases hvA : v ∈ A
        · left
          have hvD : v ∉ D := fun hv => (Finset.mem_sdiff.mp hv).2 hvA
          rw [hL₂_ecO v hvp hvD]
          have h1 := hL₁_ecA v hvA
          have h2 : endCount L v = 1 := by rw [hL_ec v]; exact hclean_H.2.1 v (hH_odd_Ep v hvEp)
          omega
        · right
          exact hL₂_ecD v (Finset.mem_sdiff.mpr ⟨hvEp, hvA⟩)
      · have hvD : v ∉ D := fun hv => hvEp (Finset.mem_sdiff.mp hv).1
        have hvA : v ∉ A := fun hv => hvEp (hA_sub hv)
        rw [hL₂_ecO v hvp hvD, hL₁_ecO v hvp hvA, hL_ec v]
        exact hclean_H.2.2 v (by rwa [hdeg_other v hvp hvEp])
    · rw [hL₂_len, hL₁_len, hL_len]; exact hlen_H

/-- **Clean Pyber (1996) Theorem (`pyber_1996_clean`):**
For ANY finite simple graph `G : SimpleGraph V` (connected or disconnected, ANY maximum degree `Δ`)
whose even-degree vertices induce a forest (`IsEvenForest G`), there exists a **clean** pure path
decomposition `L` of size **`L.length ≤ Fintype.card V / 2`**! -/
theorem pyber_1996_clean {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hfor : IsEvenForest G) :
    ∃ L : List (PathPiece G), IsCleanDecomp G L ∧ L.length ≤ Fintype.card V / 2 := by
  obtain ⟨H, instH, _, hHind, _, hlift_clean⟩ := ge_forest_reduces_to_indep_even G hfor
  obtain ⟨L_H, hclean_H, hlen_H⟩ := pyber_1996_clean_indep H hHind
  obtain ⟨L_G, hclean_G, hlen_G⟩ := hlift_clean L_H hclean_H
  exact ⟨L_G, hclean_G, hlen_G ▸ hlen_H⟩

/-- **Unconditional Erdős #583 / Gallai's Conjecture for All `G_E`-Forest Graphs (Pyber 1996):**
Every finite simple graph `G` (even disconnected, arbitrary `Δ`!) whose even-degree vertices induce
a forest decomposes into at most `Fintype.card V / 2 ≤ ⌈(Fintype.card V : ℚ) / 2⌉₊` edge-disjoint
paths! -/
theorem erdos_583_of_even_forest {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hfor : IsEvenForest G) :
    ∃ D : Finset G.Subgraph,
      (∀ H ∈ D, Erdos583.IsPathSubgraph H) ∧
      IsDecomposition G D ∧
      D.card ≤ ⌈(Fintype.card V : ℚ) / 2⌉₊ := by
  obtain ⟨L, hclean, hlen⟩ := pyber_1996_clean G hfor
  obtain ⟨D, hP, hDec, hCard⟩ := hclean.1.toFinset_decomp
  refine ⟨D, hP, hDec, ?_⟩
  rw [Erdos583.C6Api.ceil_div_two_eq]
  omega

end Erdos583.C5PyberClean
