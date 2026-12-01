import C5PyberClean

/-!
# Erdős Problem 583 — Unconditional `HasCleanPair` & Full `PTree` for ALL `IsEvenForest` Graphs (`C5ForestCleanPair`)

Proves — **0 `sorry`, 0 warnings, strictly standard axioms `[propext, Classical.choice, Quot.sound]`**,
for **EVERY finite simple graph `G`** (connected or disconnected, **ARBITRARY maximum degree `Δ`** —
covering BOTH `H1` and `H2`!):

> **Theorem (`hasCleanPair_of_evenForest`):** If the even-degree vertices of `G : SimpleGraph V`
> induce a forest (`IsEvenForest G`), then **`HasCleanPair G`** holds unconditionally!
>
> **Corollary (`pTree_of_evenForest`):** Every 2-connected `IsEvenForest` block `B : SimpleGraph (Fin k)`
> (`k ≥ 3`, arbitrary `Δ`) satisfies **FULL `PTree B`**!

Key primitives exported:
1. `balanced_two_fiber_partition`: Any finite set `B` with two `≤ 2`-fiber maps `f₁, f₂` admits
   a balanced 2-coloring `C₁ ⊔ C₂ = B` (`|C₁| = (|B|+1)/2, |C₂| = |B|/2`) making both `f₁, f₂`
   injective on both `C₁, C₂`, and forcing any unique-`f₂`-fiber element `b₀` into `C₁`.
2. `phase1_extract_sidx`: Generalized Phase-1 multi-chain extractor allowing an optional single
   excluded neighbor `p_opt` of pivot `a` (excluding at most ONE `b* ∈ B`).
3. `hasCleanPair_of_evenIndepSet`: Unconditional `HasCleanPair` for all `IsEvenIndepSet` graphs.
4. `hasCleanPair_of_evenForest`: Unconditional `HasCleanPair` for all `IsEvenForest` graphs.
5. `pTree_of_evenForest`: Full `PTree B` for every 2-connected `IsEvenForest` block (all `Δ`!).
-/

open SimpleGraph
open Erdos583.C6Api
open Erdos583.C5BlockReduction
open Erdos583.C5BlockExt
open Erdos583.C5CleanPair
open Erdos583.C6AllOdd
open Erdos583.C1LocalPivot
open Erdos583.C3FanDelta4
open Erdos583.C5PyberClean

namespace Erdos583.C5ForestCleanPair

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


/- ### 1. Balanced Two-Fiber Bipartition (`balanced_two_fiber_partition`) -/

/-- Pigeonhole helper: if `C₁ ⊔ C₂ = B` with `C₁.card = C₂.card + 1` and `f` is injective on `C₁`
and `C₂`, then some `x₀ ∈ C₁` has `f x₀ ∉ f '' C₂`, so `f` is injective on `insert x₀ C₂`. -/
lemma exists_insert_injOn_of_card_gt {α β : Type*} [DecidableEq α] [DecidableEq β]
    {C₁ C₂ : Finset α} {f : α → β}
    (hcard : C₂.card < C₁.card)
    (hinj₁ : Set.InjOn f C₁) (hinj₂ : Set.InjOn f C₂) :
    ∃ x₀ ∈ C₁, x₀ ∉ C₂ ∧ Set.InjOn f (insert x₀ C₂ : Finset α) := by
  have hlt : (C₂.image f).card < (C₁.image f).card := by
    rw [Finset.card_image_of_injOn hinj₁, Finset.card_image_of_injOn hinj₂]
    exact hcard
  obtain ⟨y, hy1, hy2⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  rcases Finset.mem_image.mp hy1 with ⟨x₀, hx₀, rfl⟩
  have hx₀_not : x₀ ∉ C₂ := fun hm => hy2 (Finset.mem_image_of_mem f hm)
  refine ⟨x₀, hx₀, hx₀_not, ?_⟩
  intro a ha b hb hab
  simp only [Finset.coe_insert, Set.mem_insert_iff] at ha hb
  rcases ha with rfl | ha' <;> rcases hb with rfl | hb'
  · rfl
  · exfalso; exact hy2 (Finset.mem_image.mpr ⟨b, hb', hab.symm⟩)
  · exfalso; exact hy2 (Finset.mem_image.mpr ⟨a, ha', hab⟩)
  · exact hinj₂ ha' hb' hab

/-- Helper: extract a single closed alternating component `K ⊆ B` (`K.Nonempty`) with a balanced
2-coloring `K = K₁ ⊔ K₂` (`K₁.card = (K.card + 1)/2`, `K₂.card = K.card/2`) closed under both
`f₁`-fibers and `f₂`-fibers, putting any specified `b₀ ∈ B` with unique `f₂`-fiber into `K₁`! -/
private lemma extract_two_fiber_component {α β₁ β₂ : Type*}
    [DecidableEq α] [DecidableEq β₁] [DecidableEq β₂]
    (B : Finset α) (hB : B.Nonempty)
    (f₁ : α → β₁) (hf₁ : ∀ y : β₁, (B.filter (fun x => f₁ x = y)).card ≤ 2)
    (f₂ : α → β₂) (hf₂ : ∀ y : β₂, (B.filter (fun x => f₂ x = y)).card ≤ 2)
    (b_opt : Option α)
    (hb_opt : ∀ b₀, b_opt = some b₀ → b₀ ∈ B ∧ ∀ x ∈ B, f₂ x = f₂ b₀ → x = b₀) :
    ∃ K₁ K₂ : Finset α,
      (K₁ ∪ K₂).Nonempty ∧
      K₁ ∪ K₂ ⊆ B ∧
      Disjoint K₁ K₂ ∧
      K₁.card = ((K₁ ∪ K₂).card + 1) / 2 ∧
      K₂.card = (K₁ ∪ K₂).card / 2 ∧
      Set.InjOn f₁ K₁ ∧ Set.InjOn f₁ K₂ ∧
      Set.InjOn f₂ K₁ ∧ Set.InjOn f₂ K₂ ∧
      (∀ x ∈ K₁ ∪ K₂, ∀ y ∈ B, f₁ y = f₁ x → y ∈ K₁ ∪ K₂) ∧
      (∀ x ∈ K₁ ∪ K₂, ∀ y ∈ B, f₂ y = f₂ x → y ∈ K₁ ∪ K₂) ∧
      (∀ b₀, b_opt = some b₀ → b₀ ∈ K₁) := by
  classical
  -- Uniqueness of mates from fiber size ≤ 2
  have huniq₁ : ∀ x ∈ B, ∀ y ∈ B, ∀ z ∈ B, y ≠ x → z ≠ x → f₁ y = f₁ x → f₁ z = f₁ x → y = z := by
    intro x hx y hy z hz hyx hzx hfy hfz
    by_contra hyz
    have hsub : ({x, y, z} : Finset α) ⊆ B.filter (fun u => f₁ u = f₁ x) := by
      intro u hu
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rw [Finset.mem_filter]
      rcases hu with rfl | rfl | rfl
      · exact ⟨hx, rfl⟩
      · exact ⟨hy, hfy⟩
      · exact ⟨hz, hfz⟩
    have hcard3 : ({x, y, z} : Finset α).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hyx.symm, hzx.symm]),
          Finset.card_insert_of_notMem (by simp [hyz]), Finset.card_singleton]
    have hle := Finset.card_le_card hsub
    have h2 := hf₁ (f₁ x)
    omega
  have huniq₂ : ∀ x ∈ B, ∀ y ∈ B, ∀ z ∈ B, y ≠ x → z ≠ x → f₂ y = f₂ x → f₂ z = f₂ x → y = z := by
    intro x hx y hy z hz hyx hzx hfy hfz
    by_contra hyz
    have hsub : ({x, y, z} : Finset α) ⊆ B.filter (fun u => f₂ u = f₂ x) := by
      intro u hu
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rw [Finset.mem_filter]
      rcases hu with rfl | rfl | rfl
      · exact ⟨hx, rfl⟩
      · exact ⟨hy, hfy⟩
      · exact ⟨hz, hfz⟩
    have hcard3 : ({x, y, z} : Finset α).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hyx.symm, hzx.symm]),
          Finset.card_insert_of_notMem (by simp [hyz]), Finset.card_singleton]
    have hle := Finset.card_le_card hsub
    have h2 := hf₂ (f₂ x)
    omega
  let mate₁ : α → Option α := fun x =>
    if hx : x ∈ B ∧ ∃ y ∈ B, y ≠ x ∧ f₁ y = f₁ x then
      some (Classical.choose hx.2)
    else none
  let mate₂ : α → Option α := fun x =>
    if hx : x ∈ B ∧ ∃ y ∈ B, y ≠ x ∧ f₂ y = f₂ x then
      some (Classical.choose hx.2)
    else none
  have hmate₁_iff : ∀ x y : α, mate₁ x = some y ↔ x ∈ B ∧ y ∈ B ∧ y ≠ x ∧ f₁ y = f₁ x := by
    intro x y
    dsimp only [mate₁]
    split_ifs with h
    · constructor
      · intro heq
        have hy := Option.some.inj heq
        subst hy
        have hspec := Classical.choose_spec h.2
        exact ⟨h.1, hspec.1, hspec.2.1, hspec.2.2⟩
      · rintro ⟨hx, hy, hyx, hfy⟩
        congr 1
        have hspec := Classical.choose_spec h.2
        exact huniq₁ x hx _ hspec.1 y hy hspec.2.1 hyx hspec.2.2 hfy
    · constructor
      · intro hc; cases hc
      · rintro ⟨hx, hy, hyx, hfy⟩; exact absurd ⟨hx, y, hy, hyx, hfy⟩ h
  have hmate₂_iff : ∀ x y : α, mate₂ x = some y ↔ x ∈ B ∧ y ∈ B ∧ y ≠ x ∧ f₂ y = f₂ x := by
    intro x y
    dsimp only [mate₂]
    split_ifs with h
    · constructor
      · intro heq
        have hy := Option.some.inj heq
        subst hy
        have hspec := Classical.choose_spec h.2
        exact ⟨h.1, hspec.1, hspec.2.1, hspec.2.2⟩
      · rintro ⟨hx, hy, hyx, hfy⟩
        congr 1
        have hspec := Classical.choose_spec h.2
        exact huniq₂ x hx _ hspec.1 y hy hspec.2.1 hyx hspec.2.2 hfy
    · constructor
      · intro hc; cases hc
      · rintro ⟨hx, hy, hyx, hfy⟩; exact absurd ⟨hx, y, hy, hyx, hfy⟩ h
  have hmate₁_symm : ∀ x y : α, mate₁ x = some y → mate₁ y = some x := fun x y h => by
    obtain ⟨hx, hy, hyx, hfy⟩ := (hmate₁_iff x y).mp h
    exact (hmate₁_iff y x).mpr ⟨hy, hx, hyx.symm, hfy.symm⟩
  have hmate₂_symm : ∀ x y : α, mate₂ x = some y → mate₂ y = some x := fun x y h => by
    obtain ⟨hx, hy, hyx, hfy⟩ := (hmate₂_iff x y).mp h
    exact (hmate₂_iff y x).mpr ⟨hy, hx, hyx.symm, hfy.symm⟩
  have hmate₁_none : ∀ x ∈ B, mate₁ x = none → ∀ y ∈ B, f₁ y = f₁ x → y = x := by
    intro x hx hn y hy hfy
    by_contra hyx
    have := (hmate₁_iff x y).mpr ⟨hx, hy, hyx, hfy⟩
    rw [hn] at this; cases this
  have hmate₂_none : ∀ x ∈ B, mate₂ x = none → ∀ y ∈ B, f₂ y = f₂ x → y = x := by
    intro x hx hn y hy hfy
    by_contra hyx
    have := (hmate₂_iff x y).mpr ⟨hx, hy, hyx, hfy⟩
    rw [hn] at this; cases this
  -- General path-component extractor starting from ANY `x₀ ∈ B` with `mateB x₀ = none`!
  -- Here `stepA`/`stepB` alternate (`stepA` at even indices, `stepB` at odd indices).
  have mk_path : ∀ (stepA stepB : α → Option α)
      (hA_mem : ∀ x y, stepA x = some y → x ∈ B ∧ y ∈ B ∧ y ≠ x)
      (hB_mem : ∀ x y, stepB x = some y → x ∈ B ∧ y ∈ B ∧ y ≠ x)
      (hA_symm : ∀ x y, stepA x = some y → stepA y = some x)
      (hB_symm : ∀ x y, stepB x = some y → stepB y = some x)
      (x₀ : α) (hx₀ : x₀ ∈ B) (hB0 : stepB x₀ = none),
      ∃ (K₁ K₂ : Finset α),
        x₀ ∈ K₁ ∧
        K₁ ∪ K₂ ⊆ B ∧
        Disjoint K₁ K₂ ∧
        K₁.card = ((K₁ ∪ K₂).card + 1) / 2 ∧
        K₂.card = (K₁ ∪ K₂).card / 2 ∧
        (∀ x ∈ K₁, ∀ y, stepA x = some y → y ∈ K₂) ∧
        (∀ x ∈ K₂, ∀ y, stepA x = some y → y ∈ K₁) ∧
        (∀ x ∈ K₁, ∀ y, stepB x = some y → y ∈ K₂) ∧
        (∀ x ∈ K₂, ∀ y, stepB x = some y → y ∈ K₁) := by
    intro stepA stepB hA_mem hB_mem hA_symm hB_symm x₀ hx₀ hB0
    let stepAt : ℕ → α → Option α := fun n => if n % 2 = 0 then stepA else stepB
    have hstepAt_mem : ∀ n x y, stepAt n x = some y → x ∈ B ∧ y ∈ B ∧ y ≠ x := by
      intro n x y h; dsimp only [stepAt] at h; split_ifs at h
      · exact hA_mem x y h
      · exact hB_mem x y h
    have hstepAt_symm : ∀ n x y, stepAt n x = some y → stepAt n y = some x := by
      intro n x y h; dsimp only [stepAt] at h ⊢; split_ifs at h ⊢
      · exact hA_symm x y h
      · exact hB_symm x y h
    let w : ℕ → Option α := Nat.rec (some x₀) (fun n acc => acc.bind (stepAt n))
    have hw_succ : ∀ n, w (n + 1) = (w n).bind (stepAt n) := fun _ => rfl
    have hw_some_prev : ∀ n y, w (n + 1) = some y → ∃ x, w n = some x ∧ stepAt n x = some y := by
      intro n y h
      rw [hw_succ] at h
      cases hprev : w n with
      | none => rw [hprev] at h; simp at h
      | some x => rw [hprev] at h; exact ⟨x, rfl, h⟩
    have hw_mem : ∀ n x, w n = some x → x ∈ B := by
      intro n; induction n with
      | zero => intro x h; exact (Option.some.inj h) ▸ hx₀
      | succ n _ =>
        intro y hy
        obtain ⟨x, _, hstep⟩ := hw_some_prev n y hy
        exact (hstepAt_mem n x y hstep).2.1
    -- Prove `w` is injective on all `some` values by strong induction on `j`!
    have hw_inj : ∀ j i x, i < j → w i = some x → w j = some x → False := by
      intro j
      induction j using Nat.strong_induction_on with
      | h j ih =>
        intro i x hij hi hj
        have hj1 : ∃ u, w (j - 1) = some u ∧ stepAt (j - 1) u = some x := by
          have : j = (j - 1) + 1 := by omega
          rw [this] at hj
          exact hw_some_prev (j - 1) x hj
        rcases hj1 with ⟨u, hwu, hstep_u⟩
        by_cases hi0 : i = 0
        · subst hi0
          have hx0 : x = x₀ := (Option.some.inj hi).symm
          rw [hx0] at hstep_u
          by_cases hpar : (j - 1) % 2 = 0
          · have hA_ux : stepA u = some x₀ := by simpa [stepAt, hpar] using hstep_u
            have hA_x0u : stepA x₀ = some u := hA_symm u x₀ hA_ux
            have hw1 : w 1 = some u := by
              change (some x₀).bind (stepAt 0) = some u
              simpa [stepAt] using hA_x0u
            have hjm1_ne0 : j - 1 ≠ 0 := by
              intro h0; rw [h0] at hwu
              have : u = x₀ := (Option.some.inj hwu).symm
              exact (hA_mem u x₀ hA_ux).2.2 this.symm
            have hjm1_gt1 : 1 < j - 1 := by omega
            exact ih (j - 1) (by omega) 1 u hjm1_gt1 hw1 hwu
          · have hB_ux : stepB u = some x₀ := by simpa [stepAt, hpar] using hstep_u
            have hB_x0u : stepB x₀ = some u := hB_symm u x₀ hB_ux
            rw [hB0] at hB_x0u; cases hB_x0u
        · have hi1 : ∃ v, w (i - 1) = some v ∧ stepAt (i - 1) v = some x := by
            have : i = (i - 1) + 1 := by omega
            rw [this] at hi
            exact hw_some_prev (i - 1) x hi
          rcases hi1 with ⟨v, hwv, hstep_v⟩
          by_cases hpar : (i - 1) % 2 = (j - 1) % 2
          · have hstep_eq : stepAt (i - 1) = stepAt (j - 1) := by
              dsimp only [stepAt]; rw [hpar]
            have h1 : stepAt (j - 1) x = some v := hstepAt_symm (j - 1) v x (hstep_eq ▸ hstep_v)
            have h2 : stepAt (j - 1) x = some u := hstepAt_symm (j - 1) u x hstep_u
            have hvu : v = u := Option.some.inj (h1.symm.trans h2)
            subst hvu
            exact ih (j - 1) (by omega) (i - 1) v (by omega) hwv hwu
          · -- `(i - 1) % 2 ≠ (j - 1) % 2`, so `i % 2 = (j - 1) % 2`!
            have hpar' : i % 2 = (j - 1) % 2 := by omega
            have hstep_eq : stepAt i = stepAt (j - 1) := by dsimp only [stepAt]; rw [hpar']
            have hxu : stepAt i x = some u := hstep_eq.symm ▸ hstepAt_symm (j - 1) u x hstep_u
            have hwi1 : w (i + 1) = some u := by
              rw [hw_succ, hi, Option.bind_some]; exact hxu
            by_cases hlt : i + 1 < j - 1
            · exact ih (j - 1) (by omega) (i + 1) u hlt hwi1 hwu
            · by_cases heq : i + 1 = j - 1
              · -- `j = i + 2`: `stepAt (i - 1) v = some x` and `stepAt i x = some u` and `stepAt (i + 1) u = some x`
                -- Since `(i - 1) % 2 = (i + 1) % 2`, `stepAt (i - 1) u = some x`, so `v = u`!
                have hpar2 : (i - 1) % 2 = (j - 1) % 2 := by
                  -- wait: `j = i + 2` has `(j - 1) = i + 1`, so `(i - 1) % 2 = (i + 1) % 2`!
                  omega
                exact hpar hpar2
              · -- `i + 1 = j`, so `i = j - 1`, contradicting `hstep_u : stepAt (j - 1) u = some x` with `u = x`!
                have hij1 : i = j - 1 := by omega
                rw [hij1] at hi
                have hux : u = x := Option.some.inj (hwu.symm.trans hi)
                exact (hstepAt_mem (j - 1) u x hstep_u).2.2 hux.symm
    -- Find first `L` with `w L = none`
    have hex_none : ∃ n, w n = none := by
      refine Classical.byContradiction fun hall => ?_
      push Not at hall
      let g : Fin (B.card + 1) → B := fun k =>
        let hne := Option.ne_none_iff_exists'.mp (hall k.val)
        ⟨Classical.choose hne, hw_mem k.val _ (Classical.choose_spec hne)⟩
      obtain ⟨k₁, k₂, hne_k, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt g (by simp)
      have h1 := Classical.choose_spec (Option.ne_none_iff_exists'.mp (hall k₁.val))
      have h2 := Classical.choose_spec (Option.ne_none_iff_exists'.mp (hall k₂.val))
      have hval : Classical.choose (Option.ne_none_iff_exists'.mp (hall k₁.val)) =
          Classical.choose (Option.ne_none_iff_exists'.mp (hall k₂.val)) := congrArg Subtype.val heq
      rw [hval] at h1
      rcases lt_or_gt_of_ne (fun h => hne_k (Fin.ext h)) with hlt | hgt
      · exact hw_inj k₂.val k₁.val _ hlt h1 h2
      · exact hw_inj k₁.val k₂.val _ hgt h2 h1
    let L := @Nat.find (fun n => w n = none) (Classical.decPred _) hex_none
    have hL_none : w L = none := @Nat.find_spec (fun n => w n = none) (Classical.decPred _) hex_none
    have hL_pos : 0 < L := by
      by_contra h0; have hL0 : L = 0 := by omega
      rw [hL0] at hL_none; cases hL_none
    have hL_some : ∀ i : Fin L, ∃ x, w i.val = some x := fun i =>
      Option.ne_none_iff_exists'.mp
        (@Nat.find_min (fun n => w n = none) (Classical.decPred _) hex_none i.val i.isLt)
    choose val hval using hL_some
    have hval_inj : Function.Injective val := by
      intro i j hij
      by_contra hne
      rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hgt
      · exact hw_inj j.val i.val (val j) hlt (hij ▸ hval i) (hval j)
      · exact hw_inj i.val j.val (val i) hgt (hij.symm ▸ hval j) (hval i)
    let I₁ : Finset (Fin L) := Finset.univ.filter (fun i : Fin L => i.val % 2 = 0)
    let I₂ : Finset (Fin L) := Finset.univ.filter (fun i : Fin L => i.val % 2 = 1)
    let K₁ : Finset α := I₁.image val
    let K₂ : Finset α := I₂.image val
    have hI_disj : Disjoint I₁ I₂ := by
      rw [Finset.disjoint_left]; intro i h1 h2
      simp only [I₁, I₂, Finset.mem_filter] at h1 h2; omega
    have hI_union : I₁ ∪ I₂ = Finset.univ := by
      ext i; simp only [I₁, I₂, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        iff_true]
      exact Nat.mod_two_eq_zero_or_one i.val
    have hK_disj : Disjoint K₁ K₂ := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      rcases Finset.mem_image.mp hx1 with ⟨i, hi, rfl⟩
      rcases Finset.mem_image.mp hx2 with ⟨j, hj, hji⟩
      exact Finset.disjoint_left.mp hI_disj hi (hval_inj hji ▸ hj)
    have hK_union : K₁ ∪ K₂ = Finset.univ.image val := by
      rw [← Finset.image_union, hI_union]
    have hK_card : (K₁ ∪ K₂).card = L := by
      rw [hK_union, Finset.card_image_of_injective _ hval_inj, Finset.card_univ, Fintype.card_fin]
    -- Compute `I₁.card = (L + 1) / 2` and `I₂.card = L / 2`
    have hI1_card : I₁.card = (L + 1) / 2 := by
      have hbij : I₁ = (Finset.range ((L + 1) / 2)).attach.image
          (fun k => (⟨2 * k.val, by have := Finset.mem_range.mp k.2; omega⟩ : Fin L)) := by
        ext i; simp only [I₁, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
          Finset.mem_attach, true_and, Subtype.exists, Finset.mem_range]
        constructor
        · intro hi
          have hilt := i.isLt
          exact ⟨i.val / 2, by omega, Fin.ext (by dsimp; omega)⟩
        · rintro ⟨k, _, rfl⟩; simp
      rw [hbij, Finset.card_image_of_injective]
      · simp
      · intro a b hab; exact Subtype.ext (by have := congrArg Fin.val hab; dsimp at this; omega)
    have hI2_card : I₂.card = L / 2 := by
      have hsum : I₁.card + I₂.card = L := by
        rw [← Finset.card_union_of_disjoint hI_disj, hI_union, Finset.card_univ, Fintype.card_fin]
      omega
    have hK1_card : K₁.card = (L + 1) / 2 := by
      rw [Finset.card_image_of_injective _ hval_inj, hI1_card]
    have hK2_card : K₂.card = L / 2 := by
      rw [Finset.card_image_of_injective _ hval_inj, hI2_card]
    have hx0_K1 : x₀ ∈ K₁ := by
      refine Finset.mem_image.mpr ⟨⟨0, hL_pos⟩, by simp [I₁], ?_⟩
      exact (Option.some.inj (hval ⟨0, hL_pos⟩)).symm
    have hK_sub : K₁ ∪ K₂ ⊆ B := by
      rw [hK_union]; intro x hx
      rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
      exact hw_mem i.val _ (hval i)
    -- Step closure on `val i`!
    have hstep_val : ∀ (i : Fin L) (y : α), stepAt i.val (val i) = some y →
        ∃ (j : Fin L), j.val = i.val + 1 ∧ val j = y := by
      intro i y hst
      have hw1 : w (i.val + 1) = some y := by rw [hw_succ, hval i, Option.bind_some]; exact hst
      have hlt : i.val + 1 < L := by
        by_contra hge
        have heq : i.val + 1 = L := by omega
        rw [heq, hL_none] at hw1; cases hw1
      exact ⟨⟨i.val + 1, hlt⟩, rfl, Option.some.inj ((hval ⟨i.val + 1, hlt⟩).symm.trans hw1)⟩
    have hprev_val : ∀ (i : Fin L) (y : α), 0 < i.val → stepAt (i.val - 1) (val i) = some y →
        ∃ (j : Fin L), j.val = i.val - 1 ∧ val j = y := by
      intro i y hi0 hst
      have hi_eq : i.val = (i.val - 1) + 1 := by omega
      have hvi := hval i
      rw [hi_eq] at hvi
      obtain ⟨z, hwz, hstepz⟩ := hw_some_prev (i.val - 1) (val i) hvi
      have h1 := hstepAt_symm (i.val - 1) z (val i) hstepz
      have hyz : y = z := Option.some.inj (hst.symm.trans h1)
      subst hyz
      refine ⟨⟨i.val - 1, by omega⟩, rfl, Option.some.inj ((hval ⟨i.val - 1, by omega⟩).symm.trans hwz)⟩
    refine ⟨K₁, K₂, hx0_K1, hK_sub, hK_disj, by rw [hK_card, hK1_card], by rw [hK_card, hK2_card],
      ?_, ?_, ?_, ?_⟩
    · -- `x ∈ K₁, stepA x = some y → y ∈ K₂`
      intro x hx y hst
      rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
      have hi_ev : i.val % 2 = 0 := (Finset.mem_filter.mp hi).2
      have hst' : stepAt i.val (val i) = some y := by simpa [stepAt, hi_ev] using hst
      obtain ⟨j, hj, rfl⟩ := hstep_val i y hst'
      exact Finset.mem_image.mpr ⟨j, by simp [I₂, hj]; omega, rfl⟩
    · -- `x ∈ K₂, stepA x = some y → y ∈ K₁`
      intro x hx y hst
      rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
      have hi_odd : i.val % 2 = 1 := (Finset.mem_filter.mp hi).2
      have hst' : stepAt (i.val - 1) (val i) = some y := by
        have hpar : (i.val - 1) % 2 = 0 := by omega
        simpa [stepAt, hpar] using hst
      obtain ⟨j, hj, rfl⟩ := hprev_val i y (by omega) hst'
      exact Finset.mem_image.mpr ⟨j, by simp [I₁, hj]; omega, rfl⟩
    · -- `x ∈ K₁, stepB x = some y → y ∈ K₂`
      intro x hx y hst
      rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
      have hi_ev : i.val % 2 = 0 := (Finset.mem_filter.mp hi).2
      by_cases hi0 : i.val = 0
      · have hval0 : val i = x₀ := by
          have := hval i; rw [hi0] at this; exact (Option.some.inj this).symm
        rw [hval0, hB0] at hst; cases hst
      · have hst' : stepAt (i.val - 1) (val i) = some y := by
          have hpar : (i.val - 1) % 2 = 1 := by omega
          simpa [stepAt, hpar] using hst
        obtain ⟨j, hj, rfl⟩ := hprev_val i y (by omega) hst'
        exact Finset.mem_image.mpr ⟨j, by simp [I₂, hj]; omega, rfl⟩
    · -- `x ∈ K₂, stepB x = some y → y ∈ K₁`
      intro x hx y hst
      rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
      have hi_odd : i.val % 2 = 1 := (Finset.mem_filter.mp hi).2
      have hst' : stepAt i.val (val i) = some y := by simpa [stepAt, hi_odd] using hst
      obtain ⟨j, hj, rfl⟩ := hstep_val i y hst'
      exact Finset.mem_image.mpr ⟨j, by simp [I₁, hj]; omega, rfl⟩
  -- Helper converting `(K₁, K₂)` closure under `mate₁`/`mate₂` into the full goal!
  have finish : ∀ (K₁ K₂ : Finset α),
      (K₁ ∪ K₂).Nonempty → K₁ ∪ K₂ ⊆ B → Disjoint K₁ K₂ →
      K₁.card = ((K₁ ∪ K₂).card + 1) / 2 → K₂.card = (K₁ ∪ K₂).card / 2 →
      (∀ x ∈ K₁, ∀ y, mate₁ x = some y → y ∈ K₂) →
      (∀ x ∈ K₂, ∀ y, mate₁ x = some y → y ∈ K₁) →
      (∀ x ∈ K₁, ∀ y, mate₂ x = some y → y ∈ K₂) →
      (∀ x ∈ K₂, ∀ y, mate₂ x = some y → y ∈ K₁) →
      (∀ b₀, b_opt = some b₀ → b₀ ∈ K₁) →
      ∃ K₁ K₂ : Finset α,
        (K₁ ∪ K₂).Nonempty ∧ K₁ ∪ K₂ ⊆ B ∧ Disjoint K₁ K₂ ∧
        K₁.card = ((K₁ ∪ K₂).card + 1) / 2 ∧ K₂.card = (K₁ ∪ K₂).card / 2 ∧
        Set.InjOn f₁ K₁ ∧ Set.InjOn f₁ K₂ ∧ Set.InjOn f₂ K₁ ∧ Set.InjOn f₂ K₂ ∧
        (∀ x ∈ K₁ ∪ K₂, ∀ y ∈ B, f₁ y = f₁ x → y ∈ K₁ ∪ K₂) ∧
        (∀ x ∈ K₁ ∪ K₂, ∀ y ∈ B, f₂ y = f₂ x → y ∈ K₁ ∪ K₂) ∧
        (∀ b₀, b_opt = some b₀ → b₀ ∈ K₁) := by
    intro K₁ K₂ hne hsub hdisj hc1 hc2 hm1_12 hm1_21 hm2_12 hm2_21 hbo
    refine ⟨K₁, K₂, hne, hsub, hdisj, hc1, hc2, ?_, ?_, ?_, ?_, ?_, ?_, hbo⟩
    · intro x hx y hy hxy
      by_contra hne_xy
      have h1 := (hmate₁_iff x y).mpr ⟨hsub (Finset.mem_union_left _ hx),
        hsub (Finset.mem_union_left _ hy), Ne.symm hne_xy, hxy.symm⟩
      exact Finset.disjoint_left.mp hdisj hy (hm1_12 x hx y h1)
    · intro x hx y hy hxy
      by_contra hne_xy
      have h1 := (hmate₁_iff x y).mpr ⟨hsub (Finset.mem_union_right _ hx),
        hsub (Finset.mem_union_right _ hy), Ne.symm hne_xy, hxy.symm⟩
      exact Finset.disjoint_right.mp hdisj hy (hm1_21 x hx y h1)
    · intro x hx y hy hxy
      by_contra hne_xy
      have h2 := (hmate₂_iff x y).mpr ⟨hsub (Finset.mem_union_left _ hx),
        hsub (Finset.mem_union_left _ hy), Ne.symm hne_xy, hxy.symm⟩
      exact Finset.disjoint_left.mp hdisj hy (hm2_12 x hx y h2)
    · intro x hx y hy hxy
      by_contra hne_xy
      have h2 := (hmate₂_iff x y).mpr ⟨hsub (Finset.mem_union_right _ hx),
        hsub (Finset.mem_union_right _ hy), Ne.symm hne_xy, hxy.symm⟩
      exact Finset.disjoint_right.mp hdisj hy (hm2_21 x hx y h2)
    · intro x hx y hy hfy
      by_cases hyx : y = x
      · exact hyx ▸ hx
      · have h1 := (hmate₁_iff x y).mpr ⟨hsub hx, hy, hyx, hfy⟩
        rcases Finset.mem_union.mp hx with hx1 | hx2
        · exact Finset.mem_union_right _ (hm1_12 x hx1 y h1)
        · exact Finset.mem_union_left _ (hm1_21 x hx2 y h1)
    · intro x hx y hy hfy
      by_cases hyx : y = x
      · exact hyx ▸ hx
      · have h2 := (hmate₂_iff x y).mpr ⟨hsub hx, hy, hyx, hfy⟩
        rcases Finset.mem_union.mp hx with hx1 | hx2
        · exact Finset.mem_union_right _ (hm2_12 x hx1 y h2)
        · exact Finset.mem_union_left _ (hm2_21 x hx2 y h2)
  -- Case 1: `b_opt = some b₀`! Then `mate₂ b₀ = none`, so `mk_path` starting at `b₀` works directly!
  rcases Option.eq_none_or_eq_some b_opt with hbo | ⟨b₀, hbo⟩
  swap
  · obtain ⟨hb₀_B, hb₀_uniq⟩ := hb_opt b₀ hbo
    have hB0 : mate₂ b₀ = none := by
      cases hm : mate₂ b₀ with
      | none => rfl
      | some y =>
        obtain ⟨_, hyB, hyne, hfy⟩ := (hmate₂_iff b₀ y).mp hm
        exact absurd (hb₀_uniq y hyB hfy) hyne
    obtain ⟨K₁, K₂, hx0, hsub, hdisj, hc1, hc2, h12, h21, g12, g21⟩ :=
      mk_path mate₁ mate₂
        (fun x y h => let t := (hmate₁_iff x y).mp h; ⟨t.1, t.2.1, t.2.2.1⟩)
        (fun x y h => let t := (hmate₂_iff x y).mp h; ⟨t.1, t.2.1, t.2.2.1⟩)
        hmate₁_symm hmate₂_symm b₀ hb₀_B hB0
    exact finish K₁ K₂ ⟨b₀, Finset.mem_union_left _ hx0⟩ hsub hdisj hc1 hc2 h12 h21 g12 g21
      (fun b' hb' => by rw [← Option.some.inj (hbo.symm.trans hb')]; exact hx0)
  · -- Case 2: `∃ x₀ ∈ B, mate₂ x₀ = none`
    by_cases hex2 : ∃ x₀ ∈ B, mate₂ x₀ = none
    · rcases hex2 with ⟨x₀, hx₀, hB0⟩
      obtain ⟨K₁, K₂, hx0, hsub, hdisj, hc1, hc2, h12, h21, g12, g21⟩ :=
        mk_path mate₁ mate₂
          (fun x y h => let t := (hmate₁_iff x y).mp h; ⟨t.1, t.2.1, t.2.2.1⟩)
          (fun x y h => let t := (hmate₂_iff x y).mp h; ⟨t.1, t.2.1, t.2.2.1⟩)
          hmate₁_symm hmate₂_symm x₀ hx₀ hB0
      exact finish K₁ K₂ ⟨x₀, Finset.mem_union_left _ hx0⟩ hsub hdisj hc1 hc2 h12 h21 g12 g21
        (fun _ h => by rw [hbo] at h; cases h)
    · -- Case 3: `∃ x₀ ∈ B, mate₁ x₀ = none`
      by_cases hex1 : ∃ x₀ ∈ B, mate₁ x₀ = none
      · rcases hex1 with ⟨x₀, hx₀, hA0⟩
        obtain ⟨K₁, K₂, hx0, hsub, hdisj, hc1, hc2, g12, g21, h12, h21⟩ :=
          mk_path mate₂ mate₁
            (fun x y h => let t := (hmate₂_iff x y).mp h; ⟨t.1, t.2.1, t.2.2.1⟩)
            (fun x y h => let t := (hmate₁_iff x y).mp h; ⟨t.1, t.2.1, t.2.2.1⟩)
            hmate₂_symm hmate₁_symm x₀ hx₀ hA0
        exact finish K₁ K₂ ⟨x₀, Finset.mem_union_left _ hx0⟩ hsub hdisj hc1 hc2 h12 h21 g12 g21
          (fun _ h => by rw [hbo] at h; cases h)
      · -- Case 4: EVERY `x ∈ B` has BOTH `mate₁ x ≠ none` AND `mate₂ x ≠ none` → even cycle!
        push Not at hex2 hex1
        rcases hB with ⟨x₀, hx₀⟩
        let stepAt : ℕ → α → Option α := fun n => if n % 2 = 0 then mate₁ else mate₂
        have hstepAt_mem : ∀ n x y, stepAt n x = some y → x ∈ B ∧ y ∈ B ∧ y ≠ x := by
          intro n x y h; dsimp only [stepAt] at h; split_ifs at h
          · let t := (hmate₁_iff x y).mp h; exact ⟨t.1, t.2.1, t.2.2.1⟩
          · let t := (hmate₂_iff x y).mp h; exact ⟨t.1, t.2.1, t.2.2.1⟩
        have hstepAt_symm : ∀ n x y, stepAt n x = some y → stepAt n y = some x := by
          intro n x y h; dsimp only [stepAt] at h ⊢; split_ifs at h ⊢
          · exact hmate₁_symm x y h
          · exact hmate₂_symm x y h
        have hstepAt_ne : ∀ n x, x ∈ B → stepAt n x ≠ none := by
          intro n x hx; dsimp only [stepAt]; split_ifs
          · exact hex1 x hx
          · exact hex2 x hx
        let w : ℕ → Option α := Nat.rec (some x₀) (fun n acc => acc.bind (stepAt n))
        have hw_some : ∀ n, ∃ x ∈ B, w n = some x := by
          intro n; induction n with
          | zero => exact ⟨x₀, hx₀, rfl⟩
          | succ n ih =>
            rcases ih with ⟨x, hx, hwx⟩
            obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.mp (hstepAt_ne n x hx)
            refine ⟨y, (hstepAt_mem n x y hy).2.1, ?_⟩
            change (w n).bind (stepAt n) = some y
            rw [hwx, Option.bind_some]; exact hy
        choose g hg_mem hg_eq using hw_some
        have hg_step : ∀ n, stepAt n (g n) = some (g (n + 1)) := by
          intro n
          have h1 := hg_eq (n + 1)
          change (w n).bind (stepAt n) = some (g (n + 1)) at h1
          rwa [hg_eq n, Option.bind_some] at h1
        have hex_rep : ∃ n, ∃ i < n, g i = g n := by
          let f : Fin (B.card + 1) → B := fun k => ⟨g k.val, hg_mem k.val⟩
          obtain ⟨k₁, k₂, hne_k, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simp)
          have hval : g k₁.val = g k₂.val := congrArg Subtype.val heq
          rcases lt_or_gt_of_ne (fun h => hne_k (Fin.ext h)) with hlt | hgt
          · exact ⟨k₂.val, k₁.val, hlt, hval⟩
          · exact ⟨k₁.val, k₂.val, hgt, hval.symm⟩
        let L := @Nat.find (fun n => ∃ i < n, g i = g n) (Classical.decPred _) hex_rep
        have hL_spec : ∃ i < L, g i = g L :=
          @Nat.find_spec (fun n => ∃ i < n, g i = g n) (Classical.decPred _) hex_rep
        have hL_min : ∀ n < L, ∀ i < n, g i ≠ g n := by
          intro n hn i hi heq
          exact @Nat.find_min (fun m => ∃ j < m, g j = g m) (Classical.decPred _) hex_rep n hn ⟨i, hi, heq⟩
        rcases hL_spec with ⟨i₀, hi₀_lt, hgi0⟩
        have hL_pos : 0 < L := by omega
        -- Prove `i₀ = 0`!
        have hi₀_zero : i₀ = 0 := by
          by_contra hi0
          have hgi_step := hg_step (i₀ - 1)
          have hgi_eq : (i₀ - 1) + 1 = i₀ := by omega
          rw [hgi_eq] at hgi_step
          have hgL_step := hg_step (L - 1)
          have hgL_eq : (L - 1) + 1 = L := by omega
          rw [hgL_eq] at hgL_step
          by_cases hpar : (i₀ - 1) % 2 = (L - 1) % 2
          · have hse : stepAt (i₀ - 1) = stepAt (L - 1) := by dsimp only [stepAt]; rw [hpar]
            have h1 := hstepAt_symm (L - 1) (g (i₀ - 1)) (g i₀) (hse ▸ hgi_step)
            have h2 := hstepAt_symm (L - 1) (g (L - 1)) (g L) hgL_step
            rw [hgi0] at h1
            have heq_prev : g (i₀ - 1) = g (L - 1) := Option.some.inj (h1.symm.trans h2)
            exact hL_min (L - 1) (by omega) (i₀ - 1) (by omega) heq_prev
          · have hpar' : i₀ % 2 = (L - 1) % 2 := by omega
            have hse : stepAt i₀ = stepAt (L - 1) := by dsimp only [stepAt]; rw [hpar']
            have h1 := hg_step i₀
            have h2 := hstepAt_symm (L - 1) (g (L - 1)) (g L) hgL_step
            rw [← hgi0, ← hse] at h2
            have heq_next : g (i₀ + 1) = g (L - 1) := Option.some.inj (h1.symm.trans h2)
            by_cases hlt : i₀ + 1 < L - 1
            · exact hL_min (L - 1) (by omega) (i₀ + 1) hlt heq_next
            · by_cases heq1 : i₀ + 1 = L - 1
              · omega
              · have : i₀ = L - 1 := by omega
                rw [this] at hgi0
                exact (hstepAt_mem (L - 1) (g (L - 1)) (g L) hgL_step).2.2 hgi0.symm
        subst hi₀_zero
        -- Prove `L % 2 = 0`!
        have hL_even : L % 2 = 0 := by
          by_contra hodd
          have hpar : (L - 1) % 2 = 0 := by omega
          have hgL_step := hg_step (L - 1)
          have hgL_eq : (L - 1) + 1 = L := by omega
          rw [hgL_eq, ← hgi0] at hgL_step
          have hA : mate₁ (g (L - 1)) = some (g 0) := by simpa [stepAt, hpar] using hgL_step
          have hA' : mate₁ (g 0) = some (g (L - 1)) := hmate₁_symm _ _ hA
          have hg1 : mate₁ (g 0) = some (g 1) := by simpa [stepAt] using hg_step 0
          have heq1 : g 1 = g (L - 1) := Option.some.inj (hg1.symm.trans hA')
          by_cases hL1 : L = 1
          · rw [hL1] at hgi0
            have hne := (hstepAt_mem 0 (g 0) (g 1) (hg_step 0)).2.2
            exact hne hgi0.symm
          · exact hL_min (L - 1) (by omega) 1 (by omega) heq1
        have hg_inj : Function.Injective (fun k : Fin L => g k.val) := by
          intro a b hab
          by_contra hne
          rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hgt
          · exact hL_min b.val b.isLt a.val hlt hab
          · exact hL_min a.val a.isLt b.val hgt hab.symm
        let I₁ : Finset (Fin L) := Finset.univ.filter (fun i : Fin L => i.val % 2 = 0)
        let I₂ : Finset (Fin L) := Finset.univ.filter (fun i : Fin L => i.val % 2 = 1)
        let val : Fin L → α := fun k => g k.val
        let K₁ : Finset α := I₁.image val
        let K₂ : Finset α := I₂.image val
        have hI_disj : Disjoint I₁ I₂ := by
          rw [Finset.disjoint_left]; intro i h1 h2
          simp only [I₁, I₂, Finset.mem_filter] at h1 h2; omega
        have hI_union : I₁ ∪ I₂ = Finset.univ := by
          ext i; simp only [I₁, I₂, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
            iff_true]
          exact Nat.mod_two_eq_zero_or_one i.val
        have hK_disj : Disjoint K₁ K₂ := by
          rw [Finset.disjoint_left]; intro x hx1 hx2
          rcases Finset.mem_image.mp hx1 with ⟨i, hi, rfl⟩
          rcases Finset.mem_image.mp hx2 with ⟨j, hj, hji⟩
          exact Finset.disjoint_left.mp hI_disj hi (hg_inj hji ▸ hj)
        have hK_union : K₁ ∪ K₂ = Finset.univ.image val := by rw [← Finset.image_union, hI_union]
        have hK_card : (K₁ ∪ K₂).card = L := by
          rw [hK_union, Finset.card_image_of_injective _ hg_inj, Finset.card_univ, Fintype.card_fin]
        have hI1_card : I₁.card = L / 2 := by
          have hbij : I₁ = (Finset.range (L / 2)).attach.image
              (fun k => (⟨2 * k.val, by have := Finset.mem_range.mp k.2; omega⟩ : Fin L)) := by
            ext i; simp only [I₁, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
              Finset.mem_attach, true_and, Subtype.exists, Finset.mem_range]
            constructor
            · intro hi
              have hilt := i.isLt
              exact ⟨i.val / 2, by omega, Fin.ext (by dsimp; omega)⟩
            · rintro ⟨k, _, rfl⟩; simp
          rw [hbij, Finset.card_image_of_injective]
          · simp
          · intro a b hab; exact Subtype.ext (by have := congrArg Fin.val hab; dsimp at this; omega)
        have hI2_card : I₂.card = L / 2 := by
          have hsum : I₁.card + I₂.card = L := by
            rw [← Finset.card_union_of_disjoint hI_disj, hI_union, Finset.card_univ, Fintype.card_fin]
          omega
        have hK1_card : K₁.card = (L + 1) / 2 := by
          rw [Finset.card_image_of_injective _ hg_inj, hI1_card]; omega
        have hK2_card : K₂.card = L / 2 := by
          rw [Finset.card_image_of_injective _ hg_inj, hI2_card]
        have hK_sub : K₁ ∪ K₂ ⊆ B := by
          rw [hK_union]; intro x hx
          rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩; exact hg_mem i.val
        refine finish K₁ K₂ ⟨val ⟨0, hL_pos⟩, Finset.mem_union_left _ (Finset.mem_image.mpr
          ⟨⟨0, hL_pos⟩, by simp [I₁], rfl⟩)⟩ hK_sub hK_disj (by rw [hK_card, hK1_card])
          (by rw [hK_card, hK2_card]) ?_ ?_ ?_ ?_ (fun _ h => by rw [hbo] at h; cases h)
        · -- `x ∈ K₁, mate₁ x = some y → y ∈ K₂`
          intro x hx y hst
          rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
          have hi_ev : i.val % 2 = 0 := (Finset.mem_filter.mp hi).2
          have h1 : mate₁ (g i.val) = some (g (i.val + 1)) := by simpa [stepAt, hi_ev] using hg_step i.val
          have hy : y = g (i.val + 1) := Option.some.inj (hst.symm.trans h1)
          have hlt : i.val + 1 < L := by omega
          exact Finset.mem_image.mpr ⟨⟨i.val + 1, hlt⟩, by simp [I₂]; omega, hy.symm⟩
        · -- `x ∈ K₂, mate₁ x = some y → y ∈ K₁`
          intro x hx y hst
          rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
          have hi_odd : i.val % 2 = 1 := (Finset.mem_filter.mp hi).2
          have hpar : (i.val - 1) % 2 = 0 := by omega
          have h1 := hg_step (i.val - 1)
          have hidx : (i.val - 1) + 1 = i.val := by omega
          rw [hidx] at h1
          have h2 : mate₁ (g i.val) = some (g (i.val - 1)) :=
            hmate₁_symm _ _ (by simpa [stepAt, hpar] using h1)
          have hy : y = g (i.val - 1) := Option.some.inj (hst.symm.trans h2)
          exact Finset.mem_image.mpr ⟨⟨i.val - 1, by omega⟩, by simp [I₁]; omega, hy.symm⟩
        · -- `x ∈ K₁, mate₂ x = some y → y ∈ K₂`
          intro x hx y hst
          rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
          have hi_ev : i.val % 2 = 0 := (Finset.mem_filter.mp hi).2
          by_cases hi0 : i.val = 0
          · have hpar : (L - 1) % 2 = 1 := by omega
            have h1 := hg_step (L - 1)
            have hidx : (L - 1) + 1 = L := by omega
            rw [hidx, ← hgi0] at h1
            have h2 : mate₂ (g 0) = some (g (L - 1)) :=
              hmate₂_symm _ _ (by simpa [stepAt, hpar] using h1)
            have hy : y = g (L - 1) := Option.some.inj (by
              dsimp only [val] at hst; rw [hi0] at hst; exact hst.symm.trans h2)
            exact Finset.mem_image.mpr ⟨⟨L - 1, by omega⟩, by simp [I₂]; omega, hy.symm⟩
          · have hpar : (i.val - 1) % 2 = 1 := by omega
            have h1 := hg_step (i.val - 1)
            have hidx : (i.val - 1) + 1 = i.val := by omega
            rw [hidx] at h1
            have h2 : mate₂ (g i.val) = some (g (i.val - 1)) :=
              hmate₂_symm _ _ (by simpa [stepAt, hpar] using h1)
            have hy : y = g (i.val - 1) := Option.some.inj (hst.symm.trans h2)
            exact Finset.mem_image.mpr ⟨⟨i.val - 1, by omega⟩, by simp [I₂]; omega, hy.symm⟩
        · -- `x ∈ K₂, mate₂ x = some y → y ∈ K₁`
          intro x hx y hst
          rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
          have hi_odd : i.val % 2 = 1 := (Finset.mem_filter.mp hi).2
          have h1 : mate₂ (g i.val) = some (g (i.val + 1)) := by simpa [stepAt, hi_odd] using hg_step i.val
          have hy : y = g (i.val + 1) := Option.some.inj (hst.symm.trans h1)
          by_cases hlast : i.val + 1 = L
          · rw [hlast, ← hgi0] at hy
            exact Finset.mem_image.mpr ⟨⟨0, hL_pos⟩, by simp [I₁], hy.symm⟩
          · exact Finset.mem_image.mpr ⟨⟨i.val + 1, by omega⟩, by simp [I₁]; omega, hy.symm⟩

/-- **Balanced Two-Fiber Bipartition Theorem (`balanced_two_fiber_partition`):**
Given any finite set `B` and two maps `f₁, f₂` whose fibers on `B` all have size `≤ 2`, there exist
disjoint `C₁, C₂ : Finset α` with `C₁ ∪ C₂ = B`, `C₁.card = (B.card + 1) / 2`,
`C₂.card = B.card / 2`, such that BOTH `f₁` and `f₂` are injective on BOTH `C₁` and `C₂`!
Moreover, if a distinguished element `b₀ ∈ B` has unique `f₂`-fiber on `B`, then `b₀ ∈ C₁`! -/
theorem balanced_two_fiber_partition {α β₁ β₂ : Type*}
    [DecidableEq α] [DecidableEq β₁] [DecidableEq β₂]
    (B : Finset α)
    (f₁ : α → β₁) (hf₁ : ∀ y : β₁, (B.filter (fun x => f₁ x = y)).card ≤ 2)
    (f₂ : α → β₂) (hf₂ : ∀ y : β₂, (B.filter (fun x => f₂ x = y)).card ≤ 2)
    (b_opt : Option α)
    (hb_opt : ∀ b₀, b_opt = some b₀ → b₀ ∈ B ∧ ∀ x ∈ B, f₂ x = f₂ b₀ → x = b₀) :
    ∃ C₁ C₂ : Finset α,
      Disjoint C₁ C₂ ∧
      C₁ ∪ C₂ = B ∧
      C₁.card = (B.card + 1) / 2 ∧
      C₂.card = B.card / 2 ∧
      Set.InjOn f₁ C₁ ∧ Set.InjOn f₁ C₂ ∧
      Set.InjOn f₂ C₁ ∧ Set.InjOn f₂ C₂ ∧
      (∀ b₀, b_opt = some b₀ → b₀ ∈ C₁) := by
  classical
  suffices ∀ (n : ℕ) (B : Finset α), B.card = n →
      (∀ y : β₁, (B.filter (fun x => f₁ x = y)).card ≤ 2) →
      (∀ y : β₂, (B.filter (fun x => f₂ x = y)).card ≤ 2) →
      ∀ (b_opt : Option α),
      (∀ b₀, b_opt = some b₀ → b₀ ∈ B ∧ ∀ x ∈ B, f₂ x = f₂ b₀ → x = b₀) →
      ∃ C₁ C₂ : Finset α,
        Disjoint C₁ C₂ ∧ C₁ ∪ C₂ = B ∧
        C₁.card = (B.card + 1) / 2 ∧ C₂.card = B.card / 2 ∧
        Set.InjOn f₁ C₁ ∧ Set.InjOn f₁ C₂ ∧ Set.InjOn f₂ C₁ ∧ Set.InjOn f₂ C₂ ∧
        (∀ b₀, b_opt = some b₀ → b₀ ∈ C₁) from
    this B.card B rfl hf₁ hf₂ b_opt hb_opt
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro B hcard hf₁ hf₂ b_opt hb_opt
    by_cases hne : B.Nonempty
    · obtain ⟨K₁, K₂, hKne, hKsub, hKdisj, hKc1, hKc2, hK1f1, hK2f1, hK1f2, hK2f2,
        hKcl1, hKcl2, hKbo⟩ :=
        extract_two_fiber_component B hne f₁ hf₁ f₂ hf₂ b_opt hb_opt
      let K := K₁ ∪ K₂
      let R := B \ K
      have hKR_disj : Disjoint K R := Finset.disjoint_sdiff
      have hKR_union : K ∪ R = B := Finset.union_sdiff_of_subset hKsub
      have hR_lt : R.card < n := by
        have h1 : K.card + R.card = B.card := by
          rw [← Finset.card_union_of_disjoint hKR_disj, hKR_union]
        have h2 : 0 < K.card := Finset.card_pos.mpr hKne
        omega
      have hf₁_R : ∀ y, (R.filter (fun x => f₁ x = y)).card ≤ 2 := fun y =>
        le_trans (Finset.card_le_card (Finset.filter_subset_filter _ Finset.sdiff_subset)) (hf₁ y)
      have hf₂_R : ∀ y, (R.filter (fun x => f₂ x = y)).card ≤ 2 := fun y =>
        le_trans (Finset.card_le_card (Finset.filter_subset_filter _ Finset.sdiff_subset)) (hf₂ y)
      obtain ⟨R₁, R₂, hRdisj, hRunion, hRc1, hRc2, hR1f1, hR2f1, hR1f2, hR2f2, _⟩ :=
        ih R.card hR_lt R rfl hf₁_R hf₂_R none (fun _ h => by cases h)
      have hcomb : ∀ (A₁ A₂ : Finset α),
          Disjoint A₁ A₂ → A₁ ∪ A₂ = R →
          Set.InjOn f₁ A₁ → Set.InjOn f₁ A₂ → Set.InjOn f₂ A₁ → Set.InjOn f₂ A₂ →
          Disjoint (K₁ ∪ A₁) (K₂ ∪ A₂) ∧
          (K₁ ∪ A₁) ∪ (K₂ ∪ A₂) = B ∧
          Set.InjOn f₁ (K₁ ∪ A₁ : Finset α) ∧ Set.InjOn f₁ (K₂ ∪ A₂ : Finset α) ∧
          Set.InjOn f₂ (K₁ ∪ A₁ : Finset α) ∧ Set.InjOn f₂ (K₂ ∪ A₂ : Finset α) ∧
          (K₁ ∪ A₁).card = K₁.card + A₁.card ∧ (K₂ ∪ A₂).card = K₂.card + A₂.card := by
        intro A₁ A₂ hAd hAu hA1f1 hA2f1 hA1f2 hA2f2
        have hK1R : Disjoint K₁ R := hKR_disj.mono_left Finset.subset_union_left
        have hK2R : Disjoint K₂ R := hKR_disj.mono_left Finset.subset_union_right
        have hA1R : A₁ ⊆ R := hAu ▸ Finset.subset_union_left
        have hA2R : A₂ ⊆ R := hAu ▸ Finset.subset_union_right
        have hK1A1 : Disjoint K₁ A₁ := hK1R.mono_right hA1R
        have hK2A2 : Disjoint K₂ A₂ := hK2R.mono_right hA2R
        have hK1A2 : Disjoint K₁ A₂ := hK1R.mono_right hA2R
        have hK2A1 : Disjoint K₂ A₁ := hK2R.mono_right hA1R
        have hdisj_all : Disjoint (K₁ ∪ A₁) (K₂ ∪ A₂) := by
          rw [Finset.disjoint_union_left, Finset.disjoint_union_right, Finset.disjoint_union_right]
          exact ⟨⟨hKdisj, hK1A2⟩, ⟨hK2A1.symm, hAd⟩⟩
        have hunion_all : (K₁ ∪ A₁) ∪ (K₂ ∪ A₂) = B := by
          rw [← hKR_union, ← hAu]; ext x; simp [K]; tauto
        have hinj_union1 : ∀ {S₁ S₂ : Finset α},
            S₁ ⊆ K → S₂ ⊆ R → Set.InjOn f₁ S₁ → Set.InjOn f₁ S₂ →
            Set.InjOn f₁ (S₁ ∪ S₂ : Finset α) := by
          intro S₁ S₂ hS1 hS2 hi1 hi2 a ha b hb hab
          simp only [Finset.coe_union, Set.mem_union] at ha hb
          rcases ha with ha1 | ha2 <;> rcases hb with hb1 | hb2
          · exact hi1 ha1 hb1 hab
          · exfalso
            have hbK := hKcl1 a (hS1 ha1) b (Finset.sdiff_subset (hS2 hb2)) hab.symm
            exact Finset.disjoint_left.mp hKR_disj hbK (hS2 hb2)
          · exfalso
            have haK := hKcl1 b (hS1 hb1) a (Finset.sdiff_subset (hS2 ha2)) hab
            exact Finset.disjoint_left.mp hKR_disj haK (hS2 ha2)
          · exact hi2 ha2 hb2 hab
        have hinj_union2 : ∀ {S₁ S₂ : Finset α},
            S₁ ⊆ K → S₂ ⊆ R → Set.InjOn f₂ S₁ → Set.InjOn f₂ S₂ →
            Set.InjOn f₂ (S₁ ∪ S₂ : Finset α) := by
          intro S₁ S₂ hS1 hS2 hi1 hi2 a ha b hb hab
          simp only [Finset.coe_union, Set.mem_union] at ha hb
          rcases ha with ha1 | ha2 <;> rcases hb with hb1 | hb2
          · exact hi1 ha1 hb1 hab
          · exfalso
            have hbK := hKcl2 a (hS1 ha1) b (Finset.sdiff_subset (hS2 hb2)) hab.symm
            exact Finset.disjoint_left.mp hKR_disj hbK (hS2 hb2)
          · exfalso
            have haK := hKcl2 b (hS1 hb1) a (Finset.sdiff_subset (hS2 ha2)) hab
            exact Finset.disjoint_left.mp hKR_disj haK (hS2 ha2)
          · exact hi2 ha2 hb2 hab
        refine ⟨hdisj_all, hunion_all,
          hinj_union1 Finset.subset_union_left hA1R hK1f1 hA1f1,
          hinj_union1 Finset.subset_union_right hA2R hK2f1 hA2f1,
          hinj_union2 Finset.subset_union_left hA1R hK1f2 hA1f2,
          hinj_union2 Finset.subset_union_right hA2R hK2f2 hA2f2,
          Finset.card_union_of_disjoint hK1A1, Finset.card_union_of_disjoint hK2A2⟩
      have hcard_sum : (K₁ ∪ K₂).card + R.card = B.card := by
        rw [← Finset.card_union_of_disjoint hKR_disj, hKR_union]
      by_cases hKev : (K₁ ∪ K₂).card % 2 = 0
      · obtain ⟨hd, hu, hf11, hf12, hf21, hf22, hc1, hc2⟩ :=
          hcomb R₁ R₂ hRdisj hRunion hR1f1 hR2f1 hR1f2 hR2f2
        exact ⟨K₁ ∪ R₁, K₂ ∪ R₂, hd, hu, by omega, by omega, hf11, hf12, hf21, hf22,
          fun b₀ hb => Finset.mem_union_left _ (hKbo b₀ hb)⟩
      · obtain ⟨hd, hu, hf11, hf12, hf21, hf22, hc1, hc2⟩ :=
          hcomb R₂ R₁ hRdisj.symm (by rw [Finset.union_comm, hRunion]) hR2f1 hR1f1 hR2f2 hR1f2
        exact ⟨K₁ ∪ R₂, K₂ ∪ R₁, hd, hu, by omega, by omega, hf11, hf12, hf21, hf22,
          fun b₀ hb => Finset.mem_union_left _ (hKbo b₀ hb)⟩
    · have hB0 : B = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
      subst hB0
      exact ⟨∅, ∅, by simp, by simp, by simp, by simp, by simp, by simp, by simp, by simp,
        fun b₀ hb => absurd (hb_opt b₀ hb).1 (by simp)⟩

/- ### 2. Generalized Phase-1 Chain Map (`phase1_extract_sidx`) & Phase-2 (`phase2_absorb_deferred_gen`) -/

/-- Helper executing a disjoint family of pre-extracted Phase-1 chains for `A ⊆ B_good` with
injective sink indices. Factored out to keep `phase1_extract_sidx` well below 200k heartbeats! -/
private lemma phase1_exec_chains {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (L : List (PathPiece G)) (hL : PairwiseEdgeDisj L)
    (a : V) (B B_good A : Finset V) (hBg_sub : B_good ⊆ B) (hA_sub : A ⊆ B_good)
    (hadj : ∀ b ∈ B, G.Adj a b)
    (hnot : ∀ b ∈ B, s(a, b) ∉ edgeUnion L)
    (idx : {v : V // G.Adj a v} → Fin L.length)
    (mlen : V → ℕ) (ch : ∀ b, Fin (mlen b + 1) → {v : V // G.Adj a v})
    (hch0 : ∀ b ∈ B, (ch b 0).val = b)
    (hch_disj : ∀ {b₁ b₂ : V}, b₁ ∈ B → b₂ ∈ B →
      ∀ (i : Fin (mlen b₁ + 1)) (j : Fin (mlen b₂ + 1)),
        ch b₁ i = ch b₂ j → b₁ = b₂ ∧ i.val = j.val)
    (hinit_ends : ∀ x ∈ B_good, ∀ i : Fin (mlen x + 1),
      (ch x i).val = (L[(idx (ch x i)).val]).fst ∨ (ch x i).val = (L[(idx (ch x i)).val]).snd)
    (hinit_steps : ∀ x ∈ B_good, ∀ i : Fin (mlen x),
      IsFirstStepFrom (L[(idx (ch x i.castSucc)).val]) a (ch x i.castSucc).val (ch x i.succ).val)
    (ha_not_sink : ∀ x ∈ B_good, a ∉ (L[(idx (ch x (Fin.last (mlen x)))).val]).walk.support)
    (hA_inj : Set.InjOn (fun x => idx (ch x (Fin.last (mlen x)))) A) :
    ∃ L₁ : List (PathPiece G),
      L₁.length = L.length ∧
      PairwiseEdgeDisj L₁ ∧
      edgeUnion L₁ = edgeUnion L ∪ {e | ∃ w ∈ A, e = s(a, w)} ∧
      endCount L₁ a = endCount L a + A.card ∧
      (∀ w ∈ A, endCount L₁ w + 1 = endCount L w) ∧
      (∀ v : V, v ≠ a → v ∉ A → endCount L₁ v = endCount L v) := by
  let sink : V → {v : V // G.Adj a v} := fun b => ch b (Fin.last (mlen b))
  let sidx_fin : V → Fin L.length := fun b => idx (sink b)
  have hexec_sub : ∀ (T : List V), T.Nodup → (∀ x ∈ T, x ∈ A) →
      ∃ L₁ : List (PathPiece G),
        ∃ hlen : L₁.length = L.length,
        PairwiseEdgeDisj L₁ ∧
        edgeUnion L₁ = edgeUnion L ∪ {e | ∃ x ∈ T, e = s(a, x)} ∧
        endCount L₁ a = endCount L a + T.length ∧
        (∀ x ∈ T, endCount L₁ x + 1 = endCount L x) ∧
        (∀ v : V, v ≠ a → v ∉ T → endCount L₁ v = endCount L v) ∧
        (∀ x ∈ A, x ∉ T →
          (∀ i : Fin (mlen x + 1), (ch x i).val = (L₁[(idx (ch x i)).val]'(hlen.symm ▸ (idx (ch x i)).isLt)).fst ∨
                                   (ch x i).val = (L₁[(idx (ch x i)).val]'(hlen.symm ▸ (idx (ch x i)).isLt)).snd) ∧
          (∀ i : Fin (mlen x), IsFirstStepFrom (L₁[(idx (ch x i.castSucc)).val]'(hlen.symm ▸ (idx (ch x i.castSucc)).isLt))
                                 a (ch x i.castSucc).val (ch x i.succ).val) ∧
          a ∉ (L₁[(sidx_fin x).val]'(hlen.symm ▸ (sidx_fin x).isLt)).walk.support) := by
    intro T
    induction T with
    | nil =>
      intro _ _
      refine ⟨L, rfl, hL, by ext e; simp, by simp, by simp, fun _ _ _ => rfl, ?_⟩
      intro x hxA _
      have hxBg : x ∈ B_good := hA_sub hxA
      exact ⟨hinit_ends x hxBg, hinit_steps x hxBg, ha_not_sink x hxBg⟩
    | cons a₀ T ih =>
      intro hnd hTA
      rw [List.nodup_cons] at hnd
      have ha₀A : a₀ ∈ A := hTA a₀ List.mem_cons_self
      have ha₀Bg : a₀ ∈ B_good := hA_sub ha₀A
      have ha₀B : a₀ ∈ B := hBg_sub ha₀Bg
      obtain ⟨L₀, hlen₀, hL₀_disj, hL₀_union, hL₀_eca, hL₀_ecT, hL₀_ecO, hL₀_rem⟩ :=
        ih hnd.2 (fun x hx => hTA x (List.mem_cons_of_mem _ hx))
      obtain ⟨ha₀_ends, ha₀_steps, ha₀_sink_not⟩ := hL₀_rem a₀ ha₀A hnd.1
      have hch0_eq : (ch a₀ 0).val = a₀ := hch0 a₀ ha₀B
      have ha₀_not_L₀ : s(a, (ch a₀ 0).val) ∉ edgeUnion L₀ := by
        rw [hch0_eq, hL₀_union]
        rintro (hm | ⟨x, hxT, heq⟩)
        · exact hnot a₀ ha₀B hm
        · simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at heq
          rcases heq with ⟨_, h⟩ | ⟨h, _⟩
          · subst h; exact hnd.1 hxT
          · exact (hadj x (hBg_sub (hA_sub (hTA x (List.mem_cons_of_mem _ hxT))))).ne h
      let w₀ : Fin (mlen a₀ + 1) → V := fun i => (ch a₀ i).val
      let idx₀ : Fin (mlen a₀ + 1) → Fin L₀.length :=
        fun i => ⟨(idx (ch a₀ i)).val, hlen₀.symm ▸ (idx (ch a₀ i)).isLt⟩
      have hw₀_inj : Function.Injective w₀ := fun i j hij =>
        Fin.ext (hch_disj ha₀B ha₀B i j (Subtype.ext hij)).2
      have hadj0 : G.Adj a (w₀ 0) := by dsimp only [w₀]; rw [hch0_eq]; exact hadj a₀ ha₀B
      obtain ⟨L₁, hlen₁, hL₁_disj, hL₁_union, hL₁_eca, hL₁_eca0, hL₁_ecO, hL₁_unch, hL₁_pres⟩ :=
        absorb_chain_tracking_ec (mlen a₀) L₀ hL₀_disj a w₀ idx₀
          hw₀_inj (fun i => (ch a₀ i).property.ne.symm) hadj0
          ha₀_not_L₀ ha₀_ends ha₀_steps ha₀_sink_not
      have hw0_eq : w₀ 0 = a₀ := hch0_eq
      rw [hw0_eq] at hL₁_union hL₁_eca0 hL₁_ecO
      refine ⟨L₁, hlen₁.trans hlen₀, hL₁_disj, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hL₁_union, hL₀_union]
        ext e; simp only [Set.mem_insert_iff, Set.mem_union, Set.mem_ofPred_eq, List.mem_cons]
        constructor
        · rintro (rfl | heL | ⟨x, hxT, rfl⟩)
          · exact Or.inr ⟨a₀, Or.inl rfl, rfl⟩
          · exact Or.inl heL
          · exact Or.inr ⟨x, Or.inr hxT, rfl⟩
        · rintro (heL | ⟨x, rfl | hxT, rfl⟩)
          · exact Or.inr (Or.inl heL)
          · exact Or.inl rfl
          · exact Or.inr (Or.inr ⟨x, hxT, rfl⟩)
      · rw [hL₁_eca, hL₀_eca, List.length_cons]; omega
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hxT
        · rw [hL₁_eca0, hL₀_ecO x (hadj x ha₀B).ne.symm hnd.1]
        · have hx_ne : x ≠ a₀ := fun h => hnd.1 (h ▸ hxT)
          have hx_nea : x ≠ a := (hadj x (hBg_sub (hA_sub (hTA x (List.mem_cons_of_mem _ hxT))))).ne.symm
          rw [hL₁_ecO x hx_nea hx_ne, hL₀_ecT x hxT]
      · intro v hva hvnot
        rw [List.mem_cons, not_or] at hvnot
        rw [hL₁_ecO v hva hvnot.1, hL₀_ecO v hva hvnot.2]
      · intro x hxA hx_not_cons
        rw [List.mem_cons, not_or] at hx_not_cons
        have hx_ne_a₀ : x ≠ a₀ := hx_not_cons.1
        have hxBg : x ∈ B_good := hA_sub hxA
        have hxB : x ∈ B := hBg_sub hxBg
        obtain ⟨hx_ends, hx_steps, hx_sink_not⟩ := hL₀_rem x hxA hx_not_cons.2
        have hdisj_ch : ∀ (i : Fin (mlen x + 1)) (k' : Fin (mlen a₀ + 1)), (ch x i).val ≠ w₀ k' :=
          fun i k' heq => hx_ne_a₀ (hch_disj hxB ha₀B i k' (Subtype.ext heq)).1
        have hsidx_not_in_idx₀ : ∀ k' : Fin (mlen a₀ + 1),
            idx₀ k' ≠ ⟨(sidx_fin x).val, hlen₀.symm ▸ (sidx_fin x).isLt⟩ := by
          intro k' heq
          have heq' : idx (ch a₀ k') = sidx_fin x := Fin.ext (by simpa [idx₀] using congrArg Fin.val heq)
          by_cases hlast : k' = Fin.last (mlen a₀)
          · subst hlast
            exact hx_ne_a₀ (hA_inj hxA ha₀A heq'.symm)
          · have hk_lt : k'.val < mlen a₀ :=
              Nat.lt_of_le_of_ne (Nat.le_of_lt_succ k'.isLt) (fun h => hlast (Fin.ext h))
            let k'' : Fin (mlen a₀) := ⟨k'.val, hk_lt⟩
            have hk_eq : k' = k''.castSucc := Fin.ext rfl
            rw [hk_eq] at heq'
            have hfs := hinit_steps a₀ ha₀Bg k''
            have ha_in : a ∈ (L[(idx (ch a₀ k''.castSucc)).val]).walk.support :=
              Walk.fst_mem_support_of_mem_edges _
                ((Walk.mem_edges_toSubgraph _).mp (isFirstStepFrom_edge_mem hfs))
            have hget : L[(idx (ch a₀ k''.castSucc)).val] = L[(sidx_fin x).val] := by
              have hval : (idx (ch a₀ k''.castSucc)).val = (sidx_fin x).val := congrArg Fin.val heq'
              simp only [hval]
            rw [hget] at ha_in
            exact ha_not_sink x hxBg ha_in
        have hsidx_unch : L₁[(sidx_fin x).val]'((hlen₁.trans hlen₀).symm ▸ (sidx_fin x).isLt) =
            L₀[(sidx_fin x).val]'(hlen₀.symm ▸ (sidx_fin x).isLt) :=
          hL₁_unch ⟨(sidx_fin x).val, hlen₀.symm ▸ (sidx_fin x).isLt⟩ hsidx_not_in_idx₀
        have hstep_ne_sink₀ : ∀ (i : Fin (mlen x)),
            (⟨(idx (ch x i.castSucc)).val, hlen₀.symm ▸ (idx (ch x i.castSucc)).isLt⟩ : Fin L₀.length) ≠
              idx₀ (Fin.last (mlen a₀)) := by
          intro i heq
          have heq' : idx (ch x i.castSucc) = sidx_fin a₀ :=
            Fin.ext (by simpa [idx₀, sidx_fin, sink] using congrArg Fin.val heq)
          have hfs0 := hinit_steps x hxBg i
          have ha_in : a ∈ (L[(idx (ch x i.castSucc)).val]).walk.support :=
            Walk.fst_mem_support_of_mem_edges _
              ((Walk.mem_edges_toSubgraph _).mp (isFirstStepFrom_edge_mem hfs0))
          have hget : L[(idx (ch x i.castSucc)).val] = L[(sidx_fin a₀).val] := by
            have hval : (idx (ch x i.castSucc)).val = (sidx_fin a₀).val := congrArg Fin.val heq'
            simp only [hval]
          rw [hget] at ha_in
          exact ha_not_sink a₀ ha₀Bg ha_in
        refine ⟨?_, ?_, ?_⟩
        · intro i
          by_cases hlast : i = Fin.last (mlen x)
          · subst hlast
            have h1 := hx_ends (Fin.last (mlen x))
            change (sink x).val = (L₀[(sidx_fin x).val]'(hlen₀.symm ▸ (sidx_fin x).isLt)).fst ∨
                   (sink x).val = (L₀[(sidx_fin x).val]'(hlen₀.symm ▸ (sidx_fin x).isLt)).snd at h1
            change (sink x).val = (L₁[(sidx_fin x).val]'((hlen₁.trans hlen₀).symm ▸ (sidx_fin x).isLt)).fst ∨
                   (sink x).val = (L₁[(sidx_fin x).val]'((hlen₁.trans hlen₀).symm ▸ (sidx_fin x).isLt)).snd
            rw [hsidx_unch]; exact h1
          · have hi_lt : i.val < mlen x :=
              Nat.lt_of_le_of_ne (Nat.le_of_lt_succ i.isLt) (fun h => hlast (Fin.ext h))
            let i' : Fin (mlen x) := ⟨i.val, hi_lt⟩
            have hi_eq : i = i'.castSucc := Fin.ext rfl
            rw [hi_eq]
            exact (hL₁_pres ⟨(idx (ch x i'.castSucc)).val, hlen₀.symm ▸ (idx (ch x i'.castSucc)).isLt⟩
              (ch x i'.castSucc).val (ch x i'.succ).val (hstep_ne_sink₀ i') (hdisj_ch i'.castSucc)
              (hx_ends i'.castSucc) (hx_steps i')).1
        · intro i
          exact (hL₁_pres ⟨(idx (ch x i.castSucc)).val, hlen₀.symm ▸ (idx (ch x i.castSucc)).isLt⟩
            (ch x i.castSucc).val (ch x i.succ).val (hstep_ne_sink₀ i) (hdisj_ch i.castSucc)
            (hx_ends i.castSucc) (hx_steps i)).2
        · rw [hsidx_unch]; exact hx_sink_not
  obtain ⟨L₁, hlen₁, hL₁_disj, hL₁_union, hL₁_eca, hL₁_ecA, hL₁_ecO, _⟩ :=
    hexec_sub A.toList (Finset.nodup_toList A) (fun x hx => (Finset.mem_toList).mp hx)
  refine ⟨L₁, hlen₁, hL₁_disj, ?_, ?_, ?_, ?_⟩
  · rw [hL₁_union]; ext e; simp [Finset.mem_toList]
  · rw [hL₁_eca, Finset.length_toList]
  · intro x hx; exact hL₁_ecA x (Finset.mem_toList.mpr hx)
  · intro v hva hvA; exact hL₁_ecO v hva (by simpa [Finset.mem_toList] using hvA)

/-- **Generalized Phase-1 Chain Extractor (`phase1_extract_sidx`):**
Given `L` (`PairwiseEdgeDisj L`), pivot `a`, uncovered neighbors `B` of `a`, and an optional single
excluded neighbor `p_opt` (the ONLY neighbor of `a` allowed to have `endCount L = 0`), produces:
- `B_good ⊆ B` with `B_good = B` if `p_opt = none` and `(B \ B_good).card ≤ 1` if `p_opt = some p`,
- a sink-index map `sidx : V → ℕ` whose fibers on `B_good` have size `≤ 2`,
- such that for **ANY** subset `A ⊆ B_good` on which `Set.InjOn sidx A`, all edges `{s(a, w) | w ∈ A}`
  absorb cleanly into `L` with ZERO new paths, `endCount L₁ a = endCount L a + A.card`,
  `endCount L₁ w + 1 = endCount L w` for `w ∈ A`, and all other `endCount`s unchanged! -/
theorem phase1_extract_sidx {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (L : List (PathPiece G)) (hL : PairwiseEdgeDisj L)
    (a : V) (B : Finset V) (hadj : ∀ b ∈ B, G.Adj a b)
    (hnot : ∀ b ∈ B, s(a, b) ∉ edgeUnion L)
    (p_opt : Option V) (hp_notB : ∀ p, p_opt = some p → p ∉ B)
    (hend_pos : ∀ v : V, G.Adj a v → (∀ p, p_opt = some p → v ≠ p) → 1 ≤ endCount L v) :
    ∃ (B_good : Finset V) (sidx : V → ℕ),
      B_good ⊆ B ∧
      (p_opt = none → B_good = B) ∧
      (∀ p, p_opt = some p → (B \ B_good).card ≤ 1) ∧
      (∀ i : ℕ, (B_good.filter (fun b => sidx b = i)).card ≤ 2) ∧
      (∀ A : Finset V, A ⊆ B_good → Set.InjOn sidx A →
        ∃ L₁ : List (PathPiece G),
          L₁.length = L.length ∧
          PairwiseEdgeDisj L₁ ∧
          edgeUnion L₁ = edgeUnion L ∪ {e | ∃ w ∈ A, e = s(a, w)} ∧
          endCount L₁ a = endCount L a + A.card ∧
          (∀ w ∈ A, endCount L₁ w + 1 = endCount L w) ∧
          (∀ v : V, v ≠ a → v ∉ A → endCount L₁ v = endCount L v)) := by
  classical
  by_cases hBne : B.Nonempty
  swap
  · have hB0 : B = ∅ := Finset.not_nonempty_iff_eq_empty.mp hBne
    subst hB0
    refine ⟨∅, fun _ => 0, Finset.Subset.refl _, fun _ => rfl, fun _ _ => by simp,
      fun _ => by simp, ?_⟩
    intro A hA _
    have hA0 : A = ∅ := Finset.subset_empty.mp hA
    subst hA0
    exact ⟨L, rfl, hL, by ext e; simp, by simp, by simp, fun _ _ _ => rfl⟩
  rcases hBne with ⟨b₀, hb₀B⟩
  let U := {v : V // G.Adj a v}
  let u₀ : U := ⟨b₀, hadj b₀ hb₀B⟩
  let isGood : U → Prop := fun u => ∀ p, p_opt = some p → u.val ≠ p
  have hpos_good : ∀ u : U, isGood u → 1 ≤ endCount L u.val := fun u hg => hend_pos u.val u.property hg
  have hex_idx : ∀ u : U, isGood u → ∃ i : Fin L.length, u.val = (L[i.val]).fst ∨ u.val = (L[i.val]).snd := by
    intro u hg
    have hpos : 0 < L.countP (fun P => decide (u.val = P.fst ∨ u.val = P.snd)) := by
      have := hpos_good u hg; unfold endCount at this; omega
    obtain ⟨P, hP_mem, hP_end⟩ := List.countP_pos_iff.mp hpos
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hP_mem
    exact ⟨⟨i, hi⟩, of_decide_eq_true hP_end⟩
  have hL_pos : 0 < L.length := by
    obtain ⟨i, _⟩ := hex_idx u₀ (fun p hp heq => hp_notB p hp (heq ▸ hb₀B))
    exact Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt
  let i₀ : Fin L.length := ⟨0, hL_pos⟩
  have hex_idx_all : ∀ u : U, ∃ i : Fin L.length,
      (¬isGood u) ∨ (u.val = (L[i.val]).fst ∨ u.val = (L[i.val]).snd) := fun u =>
    if hg : isGood u then
      let ⟨i, hi⟩ := hex_idx u hg
      ⟨i, Or.inr hi⟩
    else ⟨i₀, Or.inl hg⟩
  choose idx hidx_or using hex_idx_all
  have hidx_good : ∀ u : U, isGood u → u.val = (L[(idx u).val]).fst ∨ u.val = (L[(idx u).val]).snd :=
    fun u hg => (hidx_or u).resolve_left (not_not.mpr hg)
  have hex_step : ∀ u : U,
      ∃ o : Option U,
        (o = none ∧ (¬isGood u ∨ a ∉ (L[(idx u).val]).walk.support)) ∨
        (∃ w : U, o = some w ∧ isGood u ∧ IsFirstStepFrom (L[(idx u).val]) a u.val w.val) := by
    intro u
    by_cases hg : isGood u
    · by_cases ha_in : a ∈ (L[(idx u).val]).walk.support
      · obtain ⟨w, hfs⟩ := exists_isFirstStepFrom (L[(idx u).val]) (hidx_good u hg) ha_in u.property.ne
        have haw : G.Adj a w := Walk.adj_of_mem_edges (L[(idx u).val]).walk
          ((Walk.mem_edges_toSubgraph _).mp (isFirstStepFrom_edge_mem hfs))
        exact ⟨some ⟨w, haw⟩, Or.inr ⟨⟨w, haw⟩, rfl, hg, hfs⟩⟩
      · exact ⟨none, Or.inl ⟨rfl, Or.inr ha_in⟩⟩
    · exact ⟨none, Or.inl ⟨rfl, Or.inl hg⟩⟩
  choose step hstep using hex_step
  have hstep_inj : ∀ u₁ u₂ w : U, step u₁ = some w → step u₂ = some w → u₁ = u₂ := by
    intro u₁ u₂ w h1 h2
    rcases hstep u₁ with ⟨hnone, _⟩ | ⟨w₁, hsome₁, _, hfs₁⟩
    · rw [hnone] at h1; cases h1
    rcases hstep u₂ with ⟨hnone, _⟩ | ⟨w₂, hsome₂, _, hfs₂⟩
    · rw [hnone] at h2; cases h2
    have hw1 : w₁ = w := Option.some.inj (hsome₁.symm.trans h1)
    have hw2 : w₂ = w := Option.some.inj (hsome₂.symm.trans h2)
    rw [hw1] at hfs₁; rw [hw2] at hfs₂
    have he₁ := isFirstStepFrom_edge_mem hfs₁
    have he₂ := isFirstStepFrom_edge_mem hfs₂
    by_cases hidx_eq : idx u₁ = idx u₂
    · have hget : L[(idx u₁).val] = L[(idx u₂).val] := by
        have hval : (idx u₁).val = (idx u₂).val := congrArg Fin.val hidx_eq
        simp only [hval]
      rw [hget] at hfs₁
      exact Subtype.ext (isFirstStepFrom_same_path_eq hfs₁ hfs₂)
    · exfalso
      have hd : Disjoint (L[(idx u₁).val]).walk.toSubgraph.edgeSet
          (L[(idx u₂).val]).walk.toSubgraph.edgeSet := by
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hidx_eq) with hlt | hgt
        · exact List.pairwise_iff_getElem.mp hL (idx u₁).val (idx u₂).val (idx u₁).isLt (idx u₂).isLt hlt
        · exact (List.pairwise_iff_getElem.mp hL (idx u₂).val (idx u₁).val (idx u₂).isLt (idx u₁).isLt hgt).symm
      exact Set.disjoint_left.mp hd he₁ he₂
  have hB_not_range : ∀ b (hb : b ∈ B) (u : U), step u ≠ some ⟨b, hadj b hb⟩ := by
    intro b hb u h
    rcases hstep u with ⟨hnone, _⟩ | ⟨w, hsome, _, hfs⟩
    · rw [hnone] at h; cases h
    have hw : w = ⟨b, hadj b hb⟩ := Option.some.inj (hsome.symm.trans h)
    subst hw
    exact hnot b hb (Set.mem_iUnion₂.mpr ⟨L[(idx u).val], List.getElem_mem _, isFirstStepFrom_edge_mem hfs⟩)
  let iter : U → ℕ → Option U := fun u n => Nat.rec (some u) (fun _ acc => acc.bind step) n
  have hiter_disj_or_eq : ∀ {b₁ b₂ : V} (hb₁ : b₁ ∈ B) (hb₂ : b₂ ∈ B) (i j : ℕ) (u : U),
      iter ⟨b₁, hadj b₁ hb₁⟩ i = some u → iter ⟨b₂, hadj b₂ hb₂⟩ j = some u →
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
        obtain ⟨x, c, hxc, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt val (by simp [N])
        exact hxc (Fin.ext (hiter_disj_or_eq hbB hbB x.val c.val (val x) (hval x) (heq ▸ hval c)).2)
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
  let sidx_fin : V → Fin L.length := fun b => idx (sink b)
  let sidx : V → ℕ := fun b => (sidx_fin b).val
  have hsink_inj : Set.InjOn sink B := by
    intro b₁ hb₁ b₂ hb₂ heq
    have h1 := (hch b₁ hb₁).1 (Fin.last (mlen b₁))
    have h2 := (hch b₂ hb₂).1 (Fin.last (mlen b₂))
    dsimp only [sink] at heq
    rw [← heq] at h2
    exact (hiter_disj_or_eq hb₁ hb₂ _ _ (sink b₁) h1 h2).1
  let B_good : Finset V := B.filter (fun b => isGood (sink b))
  have hBg_sub : B_good ⊆ B := Finset.filter_subset _ _
  have hBg_none : p_opt = none → B_good = B := by
    intro hp0
    ext b; simp only [B_good, Finset.mem_filter, and_iff_left_iff_imp]
    intro _ p hp; rw [hp0] at hp; cases hp
  have hBg_some : ∀ p, p_opt = some p → (B \ B_good).card ≤ 1 := by
    intro p hp
    refine Finset.card_le_one.mpr ?_
    intro b₁ hb₁ b₂ hb₂
    simp only [Finset.mem_sdiff, B_good, Finset.mem_filter, not_and] at hb₁ hb₂
    have h1 : (sink b₁).val = p := by
      have := hb₁.2 hb₁.1; dsimp only [isGood] at this; push Not at this
      rcases this with ⟨p', hp', heq⟩
      rwa [← Option.some.inj (hp.symm.trans hp')] at heq
    have h2 : (sink b₂).val = p := by
      have := hb₂.2 hb₂.1; dsimp only [isGood] at this; push Not at this
      rcases this with ⟨p', hp', heq⟩
      rwa [← Option.some.inj (hp.symm.trans hp')] at heq
    exact hsink_inj hb₁.1 hb₂.1 (Subtype.ext (h1.trans h2.symm))
  have hch_good : ∀ b ∈ B_good, ∀ i : Fin (mlen b + 1), isGood (ch b i) := by
    intro b hbBg i
    have hbB : b ∈ B := hBg_sub hbBg
    by_cases hlast : i = Fin.last (mlen b)
    · subst hlast; exact (Finset.mem_filter.mp hbBg).2
    · have hilt : i.val < mlen b := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ i.isLt) (fun h => hlast (Fin.ext h))
      have h1 := (hch b hbB).1 i
      have h2 := (hch b hbB).1 ⟨i.val + 1, by omega⟩
      change (iter _ i.val).bind step = some _ at h2
      rw [h1, Option.bind_some] at h2
      rcases hstep (ch b i) with ⟨hnone, _⟩ | ⟨_, _, hg, _⟩
      · rw [hnone] at h2; cases h2
      · exact hg
  have ha_not_sink : ∀ b ∈ B_good, a ∉ (L[(sidx_fin b).val]).walk.support := by
    intro b hbBg
    have hbB : b ∈ B := hBg_sub hbBg
    have hnone := (hch b hbB).2
    have hg : isGood (sink b) := (Finset.mem_filter.mp hbBg).2
    rcases hstep (sink b) with ⟨_, hng | hnot_a⟩ | ⟨_, hsome, _, _⟩
    · exact absurd hg hng
    · exact hnot_a
    · rw [hsome] at hnone; cases hnone
  have hfib : ∀ i : ℕ, (B_good.filter (fun b => sidx b = i)).card ≤ 2 := by
    intro i
    by_cases hi : i < L.length
    · have hsub : (B_good.filter (fun b => sidx b = i)).image (fun b => (sink b).val) ⊆
          {(L[i]).fst, (L[i]).snd} := by
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨b, hb, rfl⟩
        rcases Finset.mem_filter.mp hb with ⟨hbBg, hbi⟩
        simp only [Finset.mem_insert, Finset.mem_singleton]
        have hend := hidx_good (sink b) (Finset.mem_filter.mp hbBg).2
        have hget : L[(sidx_fin b).val] = L[i] := by
          have hval : (sidx_fin b).val = i := hbi
          simp only [hval]
        change (sink b).val = (L[(sidx_fin b).val]).fst ∨ (sink b).val = (L[(sidx_fin b).val]).snd at hend
        rwa [hget] at hend
      have hval_inj : Set.InjOn (fun b => (sink b).val) (B_good.filter (fun b => sidx b = i)) := by
        intro b₁ hb₁ b₂ hb₂ heq
        exact hsink_inj (hBg_sub (Finset.mem_filter.mp hb₁).1)
          (hBg_sub (Finset.mem_filter.mp hb₂).1) (Subtype.ext heq)
      calc (B_good.filter (fun b => sidx b = i)).card
          = ((B_good.filter (fun b => sidx b = i)).image (fun b => (sink b).val)).card :=
            (Finset.card_image_of_injOn hval_inj).symm
        _ ≤ ({(L[i]).fst, (L[i]).snd} : Finset V).card := Finset.card_le_card hsub
        _ ≤ 2 := Finset.card_le_two
    · have hemp : B_good.filter (fun b => sidx b = i) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro b _ hbi
        exact hi (hbi ▸ (sidx_fin b).isLt)
      rw [hemp]; simp
  refine ⟨B_good, sidx, hBg_sub, hBg_none, hBg_some, hfib, ?_⟩
  intro A hA_sub hA_inj_nat
  have hA_inj : Set.InjOn (fun x => idx (ch x (Fin.last (mlen x)))) A :=
    fun x hx y hy hxy => hA_inj_nat hx hy (congrArg Fin.val hxy)
  refine phase1_exec_chains L hL a B B_good A hBg_sub hA_sub hadj hnot idx mlen ch
    (fun b hbB => congrArg Subtype.val (Option.some.inj ((hch b hbB).1 0)).symm)
    (fun hb₁ hb₂ i j hij => hiter_disj_or_eq hb₁ hb₂ i.val j.val (ch _ i)
      ((hch _ hb₁).1 i) (hij ▸ (hch _ hb₂).1 j))
    (fun x hxBg i => hidx_good (ch x i) (hch_good x hxBg i))
    (fun x hxBg i => by
      have hxB : x ∈ B := hBg_sub hxBg
      have hi1 := (hch x hxB).1 i.castSucc
      have hi2 := (hch x hxB).1 i.succ
      simp only [Fin.val_castSucc] at hi1
      change (iter _ i.val).bind step = some (ch x i.succ) at hi2
      rw [hi1, Option.bind_some] at hi2
      rcases hstep (ch x i.castSucc) with ⟨hnone, _⟩ | ⟨w, hsome, _, hfs⟩
      · rw [hnone] at hi2; cases hi2
      · rw [hsome] at hi2
        have hw : w = ch x i.succ := Option.some.inj hi2
        exact hw ▸ hfs)
    ha_not_sink hA_inj

/-- **Generalized Phase-2 Sequential Local Absorption (`phase2_absorb_deferred_gen`):**
Absorbs `{s(a, w) | w ∈ D}` around each `w ∈ D` (where every `G`-neighbor `u ≠ a` of `w` is odd in
`G` and has `endCount L u = 1`), turning `endCount L a = D.card + c₀` into `c₀` (for ANY `c₀ : ℕ`,
including `c₀ = 0, 1, 2`!), `endCount L w = 1 → 2` for `w ∈ D`, and keeping all other `endCount`s
and `L.length` unchanged! -/
private lemma phase2_absorb_deferred_gen {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (a : V) (D : Finset V) (c₀ : ℕ)
    (hD_adj : ∀ w ∈ D, G.Adj a w)
    (hD_ev : ∀ w ∈ D, Even (G.degree w))
    (hD_nb_odd : ∀ w ∈ D, ∀ u : V, u ≠ a → G.Adj w u → Odd (G.degree u))
    (L : List (PathPiece G)) (hL : PairwiseEdgeDisj L)
    (hD_not : ∀ w ∈ D, s(a, w) ∉ edgeUnion L)
    (hL_a : endCount L a = D.card + c₀)
    (hL_D : ∀ w ∈ D, endCount L w = 1)
    (hL_odd : ∀ u : V, u ≠ a → Odd (G.degree u) → endCount L u = 1) :
    ∃ L' : List (PathPiece G),
      L'.length = L.length ∧
      PairwiseEdgeDisj L' ∧
      edgeUnion L' = edgeUnion L ∪ {e | ∃ w ∈ D, e = s(a, w)} ∧
      endCount L' a = c₀ ∧
      (∀ w ∈ D, endCount L' w = 2) ∧
      (∀ v : V, v ≠ a → v ∉ D → endCount L' v = endCount L v) := by
  induction D using Finset.induction_on generalizing L with
  | empty =>
    refine ⟨L, rfl, hL, by ext e; simp, by simpa using hL_a, by simp, fun _ _ _ => rfl⟩
  | insert w₀ s hw₀s ih =>
    have hw₀_adj : G.Adj a w₀ := hD_adj w₀ (Finset.mem_insert_self w₀ s)
    have hw₀_ev : Even (G.degree w₀) := hD_ev w₀ (Finset.mem_insert_self w₀ s)
    have hw₀_not : s(w₀, a) ∉ edgeUnion L := by
      rw [Sym2.eq_swap]; exact hD_not w₀ (Finset.mem_insert_self w₀ s)
    have ha_pos : 1 ≤ endCount L a := by
      have hcard_ins : (insert w₀ s).card = s.card + 1 := Finset.card_insert_of_notMem hw₀s
      omega
    have hnb_pos : ∀ u : V, s(w₀, u) ∈ edgeUnion L → 1 ≤ endCount L u := by
      intro u hu
      have hw₀u : G.Adj w₀ u := adj_of_edgeUnion hu
      by_cases hua : u = a
      · rwa [hua]
      · have hu_odd : Odd (G.degree u) := hD_nb_odd w₀ (Finset.mem_insert_self w₀ s) u hua hw₀u
        rw [hL_odd u hua hu_odd]
    obtain ⟨L₁, hL₁_len, hL₁_disj, hL₁_union, hL₁_w0, hL₁_a, hL₁_other⟩ :=
      local_absorb_uncovered_edge L hL w₀ a hw₀_adj.symm hw₀_not ha_pos hnb_pos
    have hcard_ins : (insert w₀ s).card = s.card + 1 := Finset.card_insert_of_notMem hw₀s
    have hL₁_a_eq : endCount L₁ a = s.card + c₀ := by omega
    have hL₁_w0_eq : endCount L₁ w₀ = 2 := by
      have := hL_D w₀ (Finset.mem_insert_self w₀ s); omega
    have hs_not : ∀ w ∈ s, s(a, w) ∉ edgeUnion L₁ := by
      intro w hws
      rw [hL₁_union]
      rintro (heq | hm)
      · simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at heq
        rcases heq with ⟨haw0, _⟩ | ⟨_, hww0⟩
        · exact hw₀_adj.ne haw0
        · exact hw₀s (hww0 ▸ hws)
      · exact hD_not w (Finset.mem_insert_of_mem hws) hm
    have hs_ec : ∀ w ∈ s, endCount L₁ w = 1 := by
      intro w hws
      have hww0 : w ≠ w₀ := fun h => hw₀s (h ▸ hws)
      have hwa : w ≠ a := (hD_adj w (Finset.mem_insert_of_mem hws)).ne.symm
      rw [hL₁_other w hww0 hwa]
      exact hL_D w (Finset.mem_insert_of_mem hws)
    have hL₁_odd : ∀ u : V, u ≠ a → Odd (G.degree u) → endCount L₁ u = 1 := by
      intro u hua hu_odd
      have huw0 : u ≠ w₀ := fun h => (Nat.not_even_iff_odd.mpr hu_odd) (h ▸ hw₀_ev)
      rw [hL₁_other u huw0 hua]
      exact hL_odd u hua hu_odd
    obtain ⟨L', hL'_len, hL'_disj, hL'_union, hL'_a, hL'_s, hL'_other⟩ :=
      ih (fun w hw => hD_adj w (Finset.mem_insert_of_mem hw))
         (fun w hw => hD_ev w (Finset.mem_insert_of_mem hw))
         (fun w hw => hD_nb_odd w (Finset.mem_insert_of_mem hw))
         L₁ hL₁_disj hs_not hL₁_a_eq hs_ec hL₁_odd
    refine ⟨L', hL'_len.trans hL₁_len, hL'_disj, ?_, hL'_a, ?_, ?_⟩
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
    · intro v hva hvnot
      have hvw0 : v ≠ w₀ := fun h => hvnot (h ▸ Finset.mem_insert_self w₀ s)
      have hvs : v ∉ s := fun h => hvnot (Finset.mem_insert_of_mem h)
      rw [hL'_other v hva hvs, hL₁_other v hvw0 hva]

/- ### 3. Unconditional `HasCleanPair` for ALL `IsEvenIndepSet` Graphs (Arbitrary `Δ`!) -/

/-- **Unconditional `HasCleanPair` for Even Independent Sets (`hasCleanPair_of_evenIndepSet`):**
Every finite simple graph `G` (connected or disconnected, arbitrary `Δ`!) whose even-degree
vertices form an independent set satisfies `HasCleanPair G`! -/
theorem hasCleanPair_of_evenIndepSet {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hind : IsEvenIndepSet G) : HasCleanPair G := by
  classical
  suffices ∀ (m : ℕ) (G : SimpleGraph V) [DecidableRel G.Adj],
      G.edgeFinset.card = m → IsEvenIndepSet G → HasCleanPair G from
    this G.edgeFinset.card G rfl hind
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro G _ hm hind
    by_cases hcase0 : ∀ v : V, Even (G.degree v) → G.degree v = 0
    · obtain ⟨L, hclean, _⟩ := pyber_clean_case0 G hcase0
      have hemp : evenSupport G L = ∅ := by
        ext v; simp only [mem_evenSupport, Finset.notMem_empty, iff_false, not_and]
        intro hv_ev h2
        have h0 := hcase0 v hv_ev
        -- `endCount L v = 2` contradicts `G.degree v = 0`!
        have hpos_ec : 0 < L.countP (fun P => decide (v = P.fst ∨ v = P.snd)) := by
          unfold endCount at h2; omega
        obtain ⟨P, _, hP_end_d⟩ := List.countP_pos_iff.mp hpos_ec
        have hP_end : v = P.fst ∨ v = P.snd := of_decide_eq_true hP_end_d
        have hne : P.fst ≠ P.snd := P.ne_ends
        have hadj : ∃ w, G.Adj v w := by
          rcases hP_end with rfl | rfl
          · exact ⟨P.walk.snd, P.walk.adj_snd (fun h => hne (Walk.Nil.eq h))⟩
          · exact ⟨P.walk.reverse.snd, P.walk.reverse.adj_snd (fun h => hne (Walk.Nil.eq h).symm)⟩
        rcases hadj with ⟨w, hvw⟩
        have hpos := deg_pos_of_adj hvw
        omega
      exact ⟨L, L, hclean, hclean, by rw [hemp]; exact Finset.disjoint_empty_left _⟩
    · push Not at hcase0
      rcases hcase0 with ⟨w₀, hw₀_ev, hw₀_ne0⟩
      have hw₀_pos : 0 < (G.neighborFinset w₀).card := by
        rw [G.card_neighborFinset_eq_degree]; omega
      obtain ⟨p, hp_mem⟩ := Finset.card_pos.mp hw₀_pos
      have hpw₀ : G.Adj p w₀ := ((mem_neighborFinset G w₀ p).mp hp_mem).symm
      have hp_odd : Odd (G.degree p) := hind w₀ p hpw₀.symm hw₀_ev
      let Ep : Finset V := Finset.univ.filter (fun w => G.Adj p w ∧ Even (G.degree w))
      have hEp_adj : ∀ w ∈ Ep, G.Adj p w := fun w hw => (Finset.mem_filter.mp hw).2.1
      have hEp_ev : ∀ w ∈ Ep, Even (G.degree w) := fun w hw => (Finset.mem_filter.mp hw).2.2
      have hw₀_Ep : w₀ ∈ Ep := Finset.mem_filter.mpr ⟨Finset.mem_univ w₀, hpw₀, hw₀_ev⟩
      let S : Set (Sym2 V) := {e | ∃ w ∈ Ep, e = s(p, w)}
      let H := delEdges G S
      have hH_le : H ≤ G := delEdges_le G S
      obtain ⟨hdeg_p, hdeg_Ep, hdeg_other⟩ := degree_delStar G p Ep hEp_adj
      have hH_lt : H.edgeFinset.card < m := by
        rw [← hm]
        exact card_edgeFinset_delEdges_lt G S (e := s(p, w₀)) hpw₀ ⟨w₀, hw₀_Ep, rfl⟩
      have hH_odd_Ep : ∀ w ∈ Ep, Odd (H.degree w) := by
        intro w hw
        have hpos := deg_pos_of_adj (hEp_adj w hw).symm
        have hd : H.degree w + 1 = G.degree w := hdeg_Ep w hw
        rcases hEp_ev w hw with ⟨r, hr⟩
        exact ⟨r - 1, by omega⟩
      have hH_ind : IsEvenIndepSet H := by
        intro u v huv hev_u
        have huv_G : G.Adj u v := huv.1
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
            rw [← Nat.not_even_iff_odd]; intro hv_ev
            exact hv_notEp (Finset.mem_filter.mpr ⟨Finset.mem_univ v, huv_G, hv_ev⟩)
          rwa [hdeg_other v hvp hv_notEp]
        · have hu_ev_G : Even (G.degree u) := by rwa [← hdeg_other u hup hu_notEp]
          have hv_odd_G : Odd (G.degree v) := hind u v huv_G hu_ev_G
          by_cases hvp : v = p
          · subst hvp
            exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ u, huv_G.symm, hu_ev_G⟩) hu_notEp
          · rwa [hdeg_other v hvp hv_notEp]
      obtain ⟨L₁', L₂', hcl₁', hcl₂', hdisj'⟩ := ih H.edgeFinset.card hH_lt H rfl hH_ind
      -- Map helper `H → G`
      have mapH : ∀ (LH : List (PathPiece H)), IsCleanDecomp H LH →
          let LM := LH.map (PathPiece.map (homLe hH_le) (homLe_injective hH_le))
          PairwiseEdgeDisj LM ∧ edgeUnion LM = H.edgeSet ∧
          (∀ v : V, endCount LM v = endCount LH v) ∧
          (∀ w ∈ Ep, s(p, w) ∉ edgeUnion LM) ∧
          (∀ v : V, G.Adj p v → 1 ≤ endCount LM v) := by
        intro LH hclH
        refine ⟨hclH.1.1.map _ _, ?_,
          fun v => endCount_map_apply (homLe hH_le) (homLe_injective hH_le) LH v, ?_, ?_⟩
        · rw [edgeUnion_map, hclH.1.2]
          ext e; simp only [Set.mem_image]
          constructor
          · rintro ⟨e', he', rfl⟩; induction e' using Sym2.ind with | _ a b => exact he'
          · intro he; induction e using Sym2.ind with | _ a b => exact ⟨s(a, b), he, by simp [homLe]⟩
        · intro w hw hm
          rw [edgeUnion_map, hclH.1.2] at hm
          rcases hm with ⟨e', he', heq⟩
          have he_eq : e' = s(p, w) := by
            induction e' using Sym2.ind with | _ x y => simpa [homLe] using heq
          rw [he_eq] at he'
          exact he'.2 ⟨w, hw, rfl⟩
        · intro v hpv
          have hec_v : endCount (LH.map (PathPiece.map (homLe hH_le) (homLe_injective hH_le))) v =
              endCount LH v := endCount_map_apply (homLe hH_le) (homLe_injective hH_le) LH v
          change 1 ≤ endCount (LH.map (PathPiece.map (homLe hH_le) (homLe_injective hH_le))) v
          rw [hec_v]
          by_cases hvEp : v ∈ Ep
          · rw [hclH.2.1 v (hH_odd_Ep v hvEp)]
          · have hv_odd_G : Odd (G.degree v) := by
              rw [← Nat.not_even_iff_odd]; intro hev
              exact hvEp (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hpv, hev⟩)
            have hv_odd_H : Odd (H.degree v) := by rwa [hdeg_other v hpv.ne.symm hvEp]
            rw [hclH.2.1 v hv_odd_H]
      let LM₁ := L₁'.map (PathPiece.map (homLe hH_le) (homLe_injective hH_le))
      let LM₂ := L₂'.map (PathPiece.map (homLe hH_le) (homLe_injective hH_le))
      obtain ⟨hLM1_disj, hLM1_union, hLM1_ec, hLM1_not, hLM1_nb⟩ := mapH L₁' hcl₁'
      obtain ⟨hLM2_disj, hLM2_union, hLM2_ec, hLM2_not, hLM2_nb⟩ := mapH L₂' hcl₂'
      obtain ⟨Bg₁, sidx₁, _, hBg1_eq, _, hfib₁, hexec₁⟩ :=
        phase1_extract_sidx LM₁ hLM1_disj p Ep hEp_adj hLM1_not none (fun _ h => by cases h)
          (fun v hpv _ => hLM1_nb v hpv)
      obtain ⟨Bg₂, sidx₂, _, hBg2_eq, _, hfib₂, hexec₂⟩ :=
        phase1_extract_sidx LM₂ hLM2_disj p Ep hEp_adj hLM2_not none (fun _ h => by cases h)
          (fun v hpv _ => hLM2_nb v hpv)
      have hBg1 : Bg₁ = Ep := hBg1_eq rfl
      have hBg2 : Bg₂ = Ep := hBg2_eq rfl
      rw [hBg1] at hfib₁ hexec₁
      rw [hBg2] at hfib₂ hexec₂
      obtain ⟨C₁, C₂, hCdisj, hCunion, hCc1, hCc2, hC1f1, hC2f1, hC1f2, hC2f2, _⟩ :=
        balanced_two_fiber_partition Ep sidx₁ hfib₁ sidx₂ hfib₂ none (fun _ h => by cases h)
      -- Helper to lift `LM` using Phase 1 on `A ⊆ Ep` + Phase 2 on `D = Ep \ A`!
      have lift_side : ∀ (LH : List (PathPiece H)) (hclH : IsCleanDecomp H LH)
          (LM : List (PathPiece G)),
          LM = LH.map (PathPiece.map (homLe hH_le) (homLe_injective hH_le)) →
          ∀ (A : Finset V), A ⊆ Ep →
          (∃ L₁ : List (PathPiece G),
            L₁.length = LM.length ∧ PairwiseEdgeDisj L₁ ∧
            edgeUnion L₁ = edgeUnion LM ∪ {e | ∃ w ∈ A, e = s(p, w)} ∧
            endCount L₁ p = endCount LM p + A.card ∧
            (∀ w ∈ A, endCount L₁ w + 1 = endCount LM w) ∧
            (∀ v : V, v ≠ p → v ∉ A → endCount L₁ v = endCount LM v)) →
          endCount LM p + A.card = (Ep \ A).card + 1 →
          ∃ L_G : List (PathPiece G),
            IsCleanDecomp G L_G ∧
            (∀ v : V, Even (G.degree v) → v ∈ evenSupport G L_G →
              (v ∈ Ep \ A) ∨ (v ∉ Ep ∧ v ∈ evenSupport H LH)) := by
        intro LH hclH LM hLM_eq A hA_sub hP1 hbal
        subst hLM_eq
        obtain ⟨_, hLM_union, hLM_ec, hLM_not, _⟩ := mapH LH hclH
        obtain ⟨L₁, _, hL₁_disj, hL₁_union, hL₁_ecp, hL₁_ecA, hL₁_ecO⟩ := hP1
        let D := Ep \ A
        have hD_not : ∀ w ∈ D, s(p, w) ∉ edgeUnion L₁ := by
          intro w hwD
          have hwEp := (Finset.mem_sdiff.mp hwD).1
          have hwA := (Finset.mem_sdiff.mp hwD).2
          rw [hL₁_union]
          rintro (hm | ⟨x, hxA, heq⟩)
          · exact hLM_not w hwEp hm
          · simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at heq
            rcases heq with ⟨_, hwx⟩ | ⟨hpx, _⟩
            · exact hwA (hwx ▸ hxA)
            · exact (hEp_adj x (hA_sub hxA)).ne hpx
        have hL₁_D : ∀ w ∈ D, endCount L₁ w = 1 := by
          intro w hwD
          have hwEp := (Finset.mem_sdiff.mp hwD).1
          have hwA := (Finset.mem_sdiff.mp hwD).2
          rw [hL₁_ecO w (hEp_adj w hwEp).ne.symm hwA, hLM_ec w]
          exact hclH.2.1 w (hH_odd_Ep w hwEp)
        have hL₁_odd : ∀ u : V, u ≠ p → Odd (G.degree u) → endCount L₁ u = 1 := by
          intro u hup hu_odd
          have huEp : u ∉ Ep := fun hu => (Nat.not_even_iff_odd.mpr hu_odd) (hEp_ev u hu)
          have huA : u ∉ A := fun hu => huEp (hA_sub hu)
          rw [hL₁_ecO u hup huA, hLM_ec u]
          exact hclH.2.1 u (by rwa [hdeg_other u hup huEp])
        obtain ⟨L₂, _, hL₂_disj, hL₂_union, hL₂_ecp, hL₂_ecD, hL₂_ecO⟩ :=
          phase2_absorb_deferred_gen G p D 1
            (fun w hw => hEp_adj w (Finset.mem_sdiff.mp hw).1)
            (fun w hw => hEp_ev w (Finset.mem_sdiff.mp hw).1)
            (fun w hw u _ hwu => hind w u hwu (hEp_ev w (Finset.mem_sdiff.mp hw).1))
            L₁ hL₁_disj hD_not (by rw [hL₁_ecp]; exact hbal) hL₁_D hL₁_odd
        have hL₂_edge : edgeUnion L₂ = G.edgeSet := by
          rw [hL₂_union, hL₁_union, hLM_union]
          ext e; simp only [Set.mem_union, Set.mem_ofPred_eq, H, delEdges_edgeSet, Set.mem_sdiff, S]
          constructor
          · rintro ((⟨heG, _⟩ | ⟨x, hxA, rfl⟩) | ⟨w, hwD, rfl⟩)
            · exact heG
            · exact hEp_adj x (hA_sub hxA)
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
            rw [hL₂_ecO v hvp hvD]; exact hL₁_odd v hvp hv_odd
        · intro v hv_ev
          have hvp : v ≠ p := fun h => (Nat.not_even_iff_odd.mpr hp_odd) (h ▸ hv_ev)
          by_cases hvEp : v ∈ Ep
          · by_cases hvA : v ∈ A
            · left
              have hvD : v ∉ D := fun hv => (Finset.mem_sdiff.mp hv).2 hvA
              rw [hL₂_ecO v hvp hvD]
              have h1 := hL₁_ecA v hvA
              have h2 : endCount (LH.map (PathPiece.map (homLe hH_le) (homLe_injective hH_le))) v = 1 := by
                rw [hLM_ec v]; exact hclH.2.1 v (hH_odd_Ep v hvEp)
              omega
            · right; exact hL₂_ecD v (Finset.mem_sdiff.mpr ⟨hvEp, hvA⟩)
          · have hvD : v ∉ D := fun hv => hvEp (Finset.mem_sdiff.mp hv).1
            have hvA : v ∉ A := fun hv => hvEp (hA_sub hv)
            rw [hL₂_ecO v hvp hvD, hL₁_ecO v hvp hvA, hLM_ec v]
            exact hclH.2.2 v (by rwa [hdeg_other v hvp hvEp])
        · intro v hv_ev hv_supp
          have h2 := (mem_evenSupport.mp hv_supp).2
          have hvp : v ≠ p := fun h => (Nat.not_even_iff_odd.mpr hp_odd) (h ▸ hv_ev)
          by_cases hvEp : v ∈ Ep
          · by_cases hvA : v ∈ A
            · exfalso
              have hvD : v ∉ D := fun hv => (Finset.mem_sdiff.mp hv).2 hvA
              rw [hL₂_ecO v hvp hvD] at h2
              have h1 := hL₁_ecA v hvA
              have h3 : endCount (LH.map (PathPiece.map (homLe hH_le) (homLe_injective hH_le))) v = 1 := by
                rw [hLM_ec v]; exact hclH.2.1 v (hH_odd_Ep v hvEp)
              omega
            · exact Or.inl (Finset.mem_sdiff.mpr ⟨hvEp, hvA⟩)
          · refine Or.inr ⟨hvEp, mem_evenSupport.mpr ⟨by rwa [hdeg_other v hvp hvEp], ?_⟩⟩
            have hvD : v ∉ D := fun hv => hvEp (Finset.mem_sdiff.mp hv).1
            have hvA : v ∉ A := fun hv => hvEp (hA_sub hv)
            rwa [hL₂_ecO v hvp hvD, hL₁_ecO v hvp hvA, hLM_ec v] at h2
      have hC1_sub : C₁ ⊆ Ep := hCunion ▸ Finset.subset_union_left
      have hC2_sub : C₂ ⊆ Ep := hCunion ▸ Finset.subset_union_right
      have hEp_sdiff_C1 : Ep \ C₁ = C₂ := by
        rw [← hCunion, Finset.union_sdiff_cancel_left hCdisj]
      have hEp_sdiff_C2 : Ep \ C₂ = C₁ := by
        rw [← hCunion, Finset.union_sdiff_cancel_right hCdisj]
      -- Finish by checking parity of `Ep.card`!
      have hdp : H.degree p + Ep.card = G.degree p := hdeg_p
      by_cases hEv : Even Ep.card
      · have hp_odd_H : Odd (H.degree p) := by
          rcases hp_odd with ⟨r, hr⟩; rcases hEv with ⟨s, hs⟩; exact ⟨r - s, by omega⟩
        have he1p : endCount LM₁ p = 1 := by rw [hLM1_ec p, hcl₁'.2.1 p hp_odd_H]
        have he2p : endCount LM₂ p = 1 := by rw [hLM2_ec p, hcl₂'.2.1 p hp_odd_H]
        obtain ⟨LG₁, hclG₁, hsup₁⟩ := lift_side L₁' hcl₁' LM₁ rfl C₁ hC1_sub (hexec₁ C₁ hC1_sub hC1f1)
          (by rw [hEp_sdiff_C1, he1p, hCc1, hCc2]; rcases hEv with ⟨s, hs⟩; omega)
        obtain ⟨LG₂, hclG₂, hsup₂⟩ := lift_side L₂' hcl₂' LM₂ rfl C₂ hC2_sub (hexec₂ C₂ hC2_sub hC2f2)
          (by rw [hEp_sdiff_C2, he2p, hCc1, hCc2]; rcases hEv with ⟨s, hs⟩; omega)
        refine ⟨LG₁, LG₂, hclG₁, hclG₂, ?_⟩
        rw [Finset.disjoint_left]
        intro v hv1 hv2
        have hv_ev := (mem_evenSupport.mp hv1).1
        rcases hsup₁ v hv_ev hv1 with hvC2 | ⟨hvnot, hvH1⟩ <;>
          rcases hsup₂ v hv_ev hv2 with hvC1 | ⟨hvnot2, hvH2⟩
        · rw [hEp_sdiff_C1] at hvC2; rw [hEp_sdiff_C2] at hvC1
          exact Finset.disjoint_left.mp hCdisj hvC1 hvC2
        · exact hvnot2 (Finset.sdiff_subset hvC2)
        · exact hvnot (Finset.sdiff_subset hvC1)
        · exact Finset.disjoint_left.mp hdisj' hvH1 hvH2
      · have hOdd : Odd Ep.card := Nat.not_even_iff_odd.mp hEv
        have hp_ev_H : Even (H.degree p) := by
          rcases hp_odd with ⟨r, hr⟩; rcases hOdd with ⟨s, hs⟩; exact ⟨r - s, by omega⟩
        have hcases1 := hcl₁'.2.2 p hp_ev_H
        have hcases2 := hcl₂'.2.2 p hp_ev_H
        rcases hcases1 with he1p0 | he1p2 <;> rcases hcases2 with he2p0 | he2p2
        · -- `(0, 0)`: `A₁ = C₁` (`m+1`), `A₂ = insert x₀ C₂` (`m+1`) via 3-line pigeonhole!
          have hlt_C : C₂.card < C₁.card := by rcases hOdd with ⟨s, hs⟩; omega
          obtain ⟨x₀, hx₀C1, hx₀_notC2, hinjA2⟩ := exists_insert_injOn_of_card_gt hlt_C hC1f2 hC2f2
          let A₂ : Finset V := insert x₀ C₂
          have hA2_sub : A₂ ⊆ Ep := Finset.insert_subset (hC1_sub hx₀C1) hC2_sub
          have hA2_card : A₂.card = C₂.card + 1 := Finset.card_insert_of_notMem hx₀_notC2
          have hD2_card : (Ep \ A₂).card = C₂.card := by
            have := Finset.card_sdiff_add_card_eq_card hA2_sub; rcases hOdd with ⟨s, hs⟩; omega
          have hD2_sub_C1 : Ep \ A₂ ⊆ C₁ := by
            intro x hx
            have hxEp := (Finset.mem_sdiff.mp hx).1
            have hxnotA2 := (Finset.mem_sdiff.mp hx).2
            rw [← hCunion, Finset.mem_union] at hxEp
            exact hxEp.resolve_right (fun hxC2 => hxnotA2 (Finset.mem_insert_of_mem hxC2))
          obtain ⟨LG₁, hclG₁, hsup₁⟩ := lift_side L₁' hcl₁' LM₁ rfl C₁ hC1_sub (hexec₁ C₁ hC1_sub hC1f1)
            (by rw [hEp_sdiff_C1, hLM1_ec p, he1p0, hCc1, hCc2]; rcases hOdd with ⟨s, hs⟩; omega)
          obtain ⟨LG₂, hclG₂, hsup₂⟩ := lift_side L₂' hcl₂' LM₂ rfl A₂ hA2_sub (hexec₂ A₂ hA2_sub hinjA2)
            (by rw [hLM2_ec p, he2p0, hA2_card, hD2_card]; omega)
          refine ⟨LG₁, LG₂, hclG₁, hclG₂, ?_⟩
          rw [Finset.disjoint_left]
          intro v hv1 hv2
          have hv_ev := (mem_evenSupport.mp hv1).1
          rcases hsup₁ v hv_ev hv1 with hvC2 | ⟨hvnot, hvH1⟩ <;>
            rcases hsup₂ v hv_ev hv2 with hvD2 | ⟨hvnot2, hvH2⟩
          · rw [hEp_sdiff_C1] at hvC2
            exact Finset.disjoint_left.mp hCdisj (hD2_sub_C1 hvD2) hvC2
          · exact hvnot2 (Finset.sdiff_subset hvC2)
          · exact hvnot (Finset.sdiff_subset hvD2)
          · exact Finset.disjoint_left.mp hdisj' hvH1 hvH2
        · -- `(0, 2)`: `A₁ = C₁` (`m+1`, `D₁ = C₂`), `A₂ = C₂` (`m`, `D₂ = C₁`)!
          obtain ⟨LG₁, hclG₁, hsup₁⟩ := lift_side L₁' hcl₁' LM₁ rfl C₁ hC1_sub (hexec₁ C₁ hC1_sub hC1f1)
            (by rw [hEp_sdiff_C1, hLM1_ec p, he1p0, hCc1, hCc2]; rcases hOdd with ⟨s, hs⟩; omega)
          obtain ⟨LG₂, hclG₂, hsup₂⟩ := lift_side L₂' hcl₂' LM₂ rfl C₂ hC2_sub (hexec₂ C₂ hC2_sub hC2f2)
            (by rw [hEp_sdiff_C2, hLM2_ec p, he2p2, hCc1, hCc2]; rcases hOdd with ⟨s, hs⟩; omega)
          refine ⟨LG₁, LG₂, hclG₁, hclG₂, ?_⟩
          rw [Finset.disjoint_left]
          intro v hv1 hv2
          have hv_ev := (mem_evenSupport.mp hv1).1
          rcases hsup₁ v hv_ev hv1 with hvC2 | ⟨hvnot, hvH1⟩ <;>
            rcases hsup₂ v hv_ev hv2 with hvC1 | ⟨hvnot2, hvH2⟩
          · rw [hEp_sdiff_C1] at hvC2; rw [hEp_sdiff_C2] at hvC1
            exact Finset.disjoint_left.mp hCdisj hvC1 hvC2
          · exact hvnot2 (Finset.sdiff_subset hvC2)
          · exact hvnot (Finset.sdiff_subset hvC1)
          · exact Finset.disjoint_left.mp hdisj' hvH1 hvH2
        · -- `(2, 0)`: `A₁ = C₂` (`m`, `D₁ = C₁`), `A₂ = C₁` (`m+1`, `D₂ = C₂`)!
          obtain ⟨LG₁, hclG₁, hsup₁⟩ := lift_side L₁' hcl₁' LM₁ rfl C₂ hC2_sub (hexec₁ C₂ hC2_sub hC2f1)
            (by rw [hEp_sdiff_C2, hLM1_ec p, he1p2, hCc1, hCc2]; rcases hOdd with ⟨s, hs⟩; omega)
          obtain ⟨LG₂, hclG₂, hsup₂⟩ := lift_side L₂' hcl₂' LM₂ rfl C₁ hC1_sub (hexec₂ C₁ hC1_sub hC1f2)
            (by rw [hEp_sdiff_C1, hLM2_ec p, he2p0, hCc1, hCc2]; rcases hOdd with ⟨s, hs⟩; omega)
          refine ⟨LG₁, LG₂, hclG₁, hclG₂, ?_⟩
          rw [Finset.disjoint_left]
          intro v hv1 hv2
          have hv_ev := (mem_evenSupport.mp hv1).1
          rcases hsup₁ v hv_ev hv1 with hvC1 | ⟨hvnot, hvH1⟩ <;>
            rcases hsup₂ v hv_ev hv2 with hvC2 | ⟨hvnot2, hvH2⟩
          · rw [hEp_sdiff_C2] at hvC1; rw [hEp_sdiff_C1] at hvC2
            exact Finset.disjoint_left.mp hCdisj hvC1 hvC2
          · exact hvnot2 (Finset.sdiff_subset hvC1)
          · exact hvnot (Finset.sdiff_subset hvC2)
          · exact Finset.disjoint_left.mp hdisj' hvH1 hvH2
        · -- `(2, 2)`: IMPOSSIBLE by `Disjoint (evenSupport H L₁') (evenSupport H L₂')`!
          exfalso
          exact Finset.disjoint_left.mp hdisj'
            (mem_evenSupport.mpr ⟨hp_ev_H, he1p2⟩) (mem_evenSupport.mpr ⟨hp_ev_H, he2p2⟩)

/- ### 4. Penultimate Leaf-Star Lemma & Full `IsEvenForest G → HasCleanPair G` Theorem -/

/-- Every nonempty finite forest `F` has a vertex `a` with a nonempty set `B` of leaf neighbors
and AT MOST ONE non-leaf neighbor `p_opt`! -/
private lemma exists_leaf_star_of_isAcyclic_nonempty {V : Type*} [Fintype V] [DecidableEq V]
    (F : SimpleGraph V) [DecidableRel F.Adj] (hacyc : F.IsAcyclic) (hne : F.edgeSet.Nonempty) :
    ∃ (a : V) (B : Finset V) (p_opt : Option V),
      B.Nonempty ∧
      (∀ w ∈ B, F.Adj a w ∧ ∀ z : V, F.Adj w z → z = a) ∧
      (∀ p, p_opt = some p → F.Adj a p ∧ p ∉ B) ∧
      (∀ w : V, F.Adj a w → w ∈ B ∨ p_opt = some w) := by
  classical
  let S : Set ℕ := {k : ℕ | ∃ (u v : V) (p : F.Walk u v), p.IsPath ∧ p.length = k}
  have hS_ne : S.Nonempty := by
    rcases hne with ⟨e, he⟩
    induction e using Sym2.ind with | _ x y =>
    exact ⟨1, x, y, Walk.cons he .nil, Walk.IsPath.cons Walk.IsPath.nil (by simp [he.ne]), rfl⟩
  have hS_bdd : BddAbove S := by
    refine ⟨Fintype.card V, ?_⟩
    rintro k ⟨u, v, p, hp, rfl⟩
    have hlen : p.support.length = p.length + 1 := p.length_support
    have hcard : p.support.length ≤ Fintype.card V := hp.support_nodup.length_le_card
    omega
  have hkmax_mem : sSup S ∈ S := Nat.sSup_mem hS_ne hS_bdd
  have hkmax_ge1 : 1 ≤ sSup S := by
    rcases hne with ⟨e, he⟩
    induction e using Sym2.ind with | _ x y =>
    exact le_csSup hS_bdd ⟨x, y, Walk.cons he .nil, Walk.IsPath.cons Walk.IsPath.nil (by simp [he.ne]), rfl⟩
  rcases hkmax_mem with ⟨u, b, q, hq_path, hq_len⟩
  -- Decompose `q.reverse : b ⇝ u` as `cons hba q₁` where `a` is the penultimate vertex!
  cases hrev : q.reverse with
  | nil =>
    have : q.length = 0 := by rw [← Walk.length_reverse, hrev]; rfl
    omega
  | @cons _ a _ hba q₁ =>
    have hqrev_path : (Walk.cons hba q₁).IsPath := hrev ▸ hq_path.reverse
    have hq₁_path : q₁.IsPath := hqrev_path.of_cons
    have hb_not_q1 : b ∉ q₁.support := by
      have hnd := hqrev_path.support_nodup
      rw [Walk.support_cons, List.nodup_cons] at hnd
      exact hnd.1
    have hq₁_len : q₁.length + 1 = sSup S := by
      have h1 : (Walk.cons hba q₁).length = q.length := by rw [← hrev, Walk.length_reverse]
      simp only [Walk.length_cons] at h1; omega
    -- `b` is a leaf of `F`!
    have hb_leaf : ∀ z : V, F.Adj b z → z = a := by
      intro z hbz
      by_contra hza
      by_cases hz_in : z ∈ q₁.support
      · let r := q₁.takeUntil z hz_in
        have hr_path : r.IsPath := hq₁_path.takeUntil hz_in
        have hr_edges : s(b, z) ∉ (Walk.cons hba r).edges := by
          simp only [Walk.edges_cons, List.mem_cons, Sym2.eq_iff, not_or]
          refine ⟨⟨fun ⟨_, h⟩ => hza h, fun ⟨h, _⟩ => hba.ne h⟩, ?_⟩
          intro hm
          have hb_r : b ∈ r.support := Walk.fst_mem_support_of_mem_edges r hm
          exact hb_not_q1 (Walk.support_takeUntil_subset_support q₁ hz_in hb_r)
        have hcyc : (Walk.cons hbz.symm (Walk.cons hba r)).IsCycle := by
          rw [Walk.cons_isCycle_iff]
          exact ⟨Walk.IsPath.cons hr_path (fun hm => hb_not_q1 (Walk.support_takeUntil_subset_support q₁ hz_in hm)),
            by simpa [Sym2.eq_swap] using hr_edges⟩
        exact hacyc _ hcyc
      · have hzb : z ≠ b := hbz.ne.symm
        have hz_not_rev : z ∉ (Walk.cons hba q₁).support := by
          rw [Walk.support_cons, List.mem_cons]; push Not; exact ⟨hzb, hz_in⟩
        let p_ext := Walk.cons hbz.symm (Walk.cons hba q₁)
        have hp_ext : p_ext.IsPath := Walk.IsPath.cons hqrev_path hz_not_rev
        have hle := le_csSup hS_bdd ⟨z, u, p_ext, hp_ext, rfl⟩
        simp only [p_ext, Walk.length_cons] at hle; omega
    let B : Finset V := (F.neighborFinset a).filter (fun w => ∀ z : V, F.Adj w z → z = a)
    have hb_B : b ∈ B := Finset.mem_filter.mpr ⟨(mem_neighborFinset F a b).mpr hba.symm, hb_leaf⟩
    have hB_spec : ∀ w ∈ B, F.Adj a w ∧ ∀ z : V, F.Adj w z → z = a := fun w hw =>
      ⟨(mem_neighborFinset F a w).mp (Finset.mem_filter.mp hw).1, (Finset.mem_filter.mp hw).2⟩
    -- Inspect `q₁`: if `q₁ = nil` (`p_opt = none`), else `q₁ = cons hap q₂`!
    cases q₁ with
    | nil =>
      refine ⟨u, B, none, ⟨b, hb_B⟩, hB_spec, (fun _ h => nomatch h), ?_⟩
      intro w haw
      left
      refine Finset.mem_filter.mpr ⟨(mem_neighborFinset F u w).mpr haw, ?_⟩
      intro z hwz
      by_contra hza
      -- `sSup S = 1`, yet `u - w - z` is a path of length 2!
      have hne_z : z ≠ w := hwz.ne.symm
      have hp2 : (Walk.cons haw (Walk.cons hwz .nil)).IsPath := by
        refine Walk.IsPath.cons (Walk.IsPath.cons Walk.IsPath.nil (by simp [hne_z.symm])) ?_
        simp [haw.ne, Ne.symm hza]
      have hle := le_csSup hS_bdd ⟨u, z, Walk.cons haw (Walk.cons hwz .nil), hp2, rfl⟩
      simp only [Walk.length_cons, Walk.length_nil] at hle hq₁_len
      omega
    | @cons _ p _ hap q₂ =>
      have ha_not_q2 : a ∉ q₂.support := by
        have hnd := hq₁_path.support_nodup
        rw [Walk.support_cons, List.nodup_cons] at hnd; exact hnd.1
      have hall_or_p : ∀ w : V, F.Adj a w → w ∈ B ∨ w = p := by
        intro w haw
        by_cases hwB : w ∈ B
        · exact Or.inl hwB
        · right
          by_contra hwp
          -- Since `w ∉ B` and `F.Adj a w`, `∃ z ≠ a, F.Adj w z`!
          have hex_z : ∃ z : V, F.Adj w z ∧ z ≠ a := by
            by_contra hno; push Not at hno
            exact hwB (Finset.mem_filter.mpr ⟨(mem_neighborFinset F a w).mpr haw, hno⟩)
          rcases hex_z with ⟨z, hwz, hza⟩
          by_cases hw_q1 : w ∈ (Walk.cons hap q₂).support
          · rw [Walk.support_cons, List.mem_cons] at hw_q1
            have hw_q2 : w ∈ q₂.support := hw_q1.resolve_left haw.ne.symm
            let r := q₂.takeUntil w hw_q2
            have hr_path : r.IsPath := hq₁_path.of_cons.takeUntil hw_q2
            have ha_not_r : a ∉ r.support := fun hm =>
              ha_not_q2 (Walk.support_takeUntil_subset_support q₂ hw_q2 hm)
            have hw_not_eq_p : w ≠ p := hwp
            have hnot_edge : s(w, a) ∉ (Walk.cons hap r).edges := by
              simp only [Walk.edges_cons, List.mem_cons, Sym2.eq_iff, not_or]
              refine ⟨⟨fun ⟨h, _⟩ => haw.ne h.symm, fun ⟨h, _⟩ => hw_not_eq_p h⟩, ?_⟩
              intro hm
              have ha_r : a ∈ r.support := Walk.snd_mem_support_of_mem_edges r hm
              exact ha_not_r ha_r
            exact hacyc _ ((Walk.cons_isCycle_iff (Walk.cons hap r) haw.symm).mpr
              ⟨Walk.IsPath.cons hr_path ha_not_r, hnot_edge⟩)
          · -- `w ∉ q₁.support`: check `z ∈ q₁.support`!
            by_cases hz_q1 : z ∈ (Walk.cons hap q₂).support
            · let r := (Walk.cons hap q₂).takeUntil z hz_q1
              have hr_path : r.IsPath := hq₁_path.takeUntil hz_q1
              have hw_not_r : w ∉ r.support := fun hm =>
                hw_q1 (Walk.support_takeUntil_subset_support (Walk.cons hap q₂) hz_q1 hm)
              have hnot_edge : s(z, w) ∉ (Walk.cons haw.symm r).edges := by
                simp only [Walk.edges_cons, List.mem_cons, Sym2.eq_iff, not_or]
                refine ⟨⟨fun ⟨h, _⟩ => hwz.ne h.symm, fun ⟨h, _⟩ => hza h⟩, ?_⟩
                intro hm
                have hw_r : w ∈ r.support := Walk.snd_mem_support_of_mem_edges r hm
                exact hw_not_r hw_r
              exact hacyc _ ((Walk.cons_isCycle_iff (Walk.cons haw.symm r) hwz.symm).mpr
                ⟨Walk.IsPath.cons hr_path hw_not_r, hnot_edge⟩)
            · -- `z ∉ q₁.support` and `w ∉ q₁.support`: path `z - w - a - p - ... - u` has length `sSup S + 1`!
              let p_ext := Walk.cons hwz.symm (Walk.cons haw.symm (Walk.cons hap q₂))
              have hp_ext : p_ext.IsPath := by
                refine Walk.IsPath.cons (Walk.IsPath.cons hq₁_path hw_q1) ?_
                rw [Walk.support_cons, List.mem_cons]; push Not; exact ⟨hwz.ne.symm, hz_q1⟩
              have hle := le_csSup hS_bdd ⟨z, u, p_ext, hp_ext, rfl⟩
              simp only [p_ext, Walk.length_cons] at hle hq₁_len
              omega
      by_cases hpB : p ∈ B
      · refine ⟨a, B, none, ⟨b, hb_B⟩, hB_spec, (fun _ h => nomatch h), ?_⟩
        intro w haw
        left
        rcases hall_or_p w haw with hwB | rfl
        · exact hwB
        · exact hpB
      · refine ⟨a, B, some p, ⟨b, hb_B⟩, hB_spec, fun p' hp' => by
          rw [← Option.some.inj hp']; exact ⟨hap, hpB⟩, ?_⟩
        intro w haw
        rcases hall_or_p w haw with hwB | rfl
        · exact Or.inl hwB
        · exact Or.inr rfl

/-- **THEOREM (`hasCleanPair_of_evenForest` — Full Clean-Pair Pyber Across ALL `Δ`!):**
For EVERY finite simple graph `G : SimpleGraph V` (connected or disconnected, ARBITRARY maximum
degree `Δ` — covers BOTH `H1` and `H2`!) whose even-degree vertices induce a forest
(`IsEvenForest G`), `HasCleanPair G` holds unconditionally! -/
theorem hasCleanPair_of_evenForest {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hfor : IsEvenForest G) : HasCleanPair G := by
  classical
  suffices ∀ (m : ℕ) (G : SimpleGraph V) [DecidableRel G.Adj],
      G.edgeFinset.card = m → IsEvenForest G → HasCleanPair G from
    this G.edgeFinset.card G rfl hfor
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro G _ hm hfor
    by_cases hne : (evenSubgraph G).edgeSet.Nonempty
    swap
    · have hind : IsEvenIndepSet G := by
        intro u v huv hu_ev
        rw [← Nat.not_even_iff_odd]
        intro hv_ev
        exact hne ⟨s(u, v), ⟨huv, hu_ev, hv_ev⟩⟩
      exact hasCleanPair_of_evenIndepSet G hind
    obtain ⟨a, B, p_opt, hBne, hB_spec, hp_spec, hall_nbrs⟩ :=
      exists_leaf_star_of_isAcyclic_nonempty (evenSubgraph G) hfor hne
    rcases hBne with ⟨b₀, hb₀B⟩
    have ha_ev : Even (G.degree a) := (hB_spec b₀ hb₀B).1.2.1
    have hB_adj : ∀ w ∈ B, G.Adj a w := fun w hw => (hB_spec w hw).1.1
    have hB_ev : ∀ w ∈ B, Even (G.degree w) := fun w hw => (hB_spec w hw).1.2.2
    have hB_nb_odd : ∀ w ∈ B, ∀ u : V, u ≠ a → G.Adj w u → Odd (G.degree u) := by
      intro w hw u hua hwu
      rw [← Nat.not_even_iff_odd]
      intro hu_ev
      exact hua ((hB_spec w hw).2 u ⟨hwu, hB_ev w hw, hu_ev⟩)
    let S : Set (Sym2 V) := {e | ∃ w ∈ B, e = s(a, w)}
    let G' := delEdges G S
    have hG'_le : G' ≤ G := delEdges_le G S
    obtain ⟨hdeg_a, hdeg_B, hdeg_other⟩ := degree_delStar G a B hB_adj
    have hG'_lt : G'.edgeFinset.card < m := by
      rw [← hm]
      exact card_edgeFinset_delEdges_lt G S (e := s(a, b₀)) (hB_adj b₀ hb₀B) ⟨b₀, hb₀B, rfl⟩
    have hG'_odd_B : ∀ w ∈ B, Odd (G'.degree w) := by
      intro w hw
      have hpos := deg_pos_of_adj (hB_adj w hw).symm
      have hd : G'.degree w + 1 = G.degree w := hdeg_B w hw
      rcases hB_ev w hw with ⟨r, hr⟩
      exact ⟨r - 1, by omega⟩
    have hsub_E : evenSubgraph G' ≤ evenSubgraph G := by
      intro u v ⟨huv', hu', hv'⟩
      have hu_notB : u ∉ B := fun hu => (Nat.not_even_iff_odd.mpr (hG'_odd_B u hu)) hu'
      have hv_notB : v ∉ B := fun hv => (Nat.not_even_iff_odd.mpr (hG'_odd_B v hv)) hv'
      have hu_G : Even (G.degree u) := by
        by_cases hua : u = a
        · exact hua ▸ ha_ev
        · rwa [← hdeg_other u hua hu_notB]
      have hv_G : Even (G.degree v) := by
        by_cases hva : v = a
        · exact hva ▸ ha_ev
        · rwa [← hdeg_other v hva hv_notB]
      exact ⟨huv'.1, hu_G, hv_G⟩
    have hG'_for : IsEvenForest G' := fun v c hc =>
      hfor (c.map (homLe hsub_E)) (hc.map (homLe_injective hsub_E))
    -- IH on `G'` gives clean pair `(L₁₀, L₂₀)`!
    obtain ⟨L₁₀, L₂₀, hcl₁₀, hcl₂₀, hdisj₀⟩ := ih G'.edgeFinset.card hG'_lt G' rfl hG'_for
    -- Ensure `p` (if `p_opt = some p`) has `endCount = 2` in `L₁'` while keeping `S₁' ∩ S₂' = ∅`!
    have hex_aligned : ∃ L₁' L₂' : List (PathPiece G'),
        IsCleanDecomp G' L₁' ∧ IsCleanDecomp G' L₂' ∧
        Disjoint (evenSupport G' L₁') (evenSupport G' L₂') ∧
        (∀ p, p_opt = some p → 1 ≤ endCount L₁' p) := by
      rcases Option.eq_none_or_eq_some p_opt with hp0 | ⟨p, hp⟩
      · exact ⟨L₁₀, L₂₀, hcl₁₀, hcl₂₀, hdisj₀, fun _ h => by rw [hp0] at h; cases h⟩
      · obtain ⟨hapE, hp_notB⟩ := hp_spec p hp
        have hp_ne_a : p ≠ a := hapE.1.ne.symm
        have hp_ev_G' : Even (G'.degree p) := by rw [hdeg_other p hp_ne_a hp_notB]; exact hapE.2.2
        have hp_adj_a : G'.Adj p a := ⟨hapE.1.symm, by
          rintro ⟨w, hwB, heq⟩
          simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at heq
          rcases heq with ⟨hpa, _⟩ | ⟨hpw, _⟩
          · exact hp_ne_a hpa
          · exact hp_notB (hpw ▸ hwB)⟩
        rcases hcl₁₀.2.2 p hp_ev_G' with he1_0 | he1_2
        · -- `p ∉ evenSupport G' L₁₀`! Check `L₂₀`:
          rcases hcl₂₀.2.2 p hp_ev_G' with he2_0 | he2_2
          · obtain ⟨L₂s, hdec₂s, hp₂s, ho₂s⟩ := exists_split_at_internal hcl₂₀.1 hp_adj_a he2_0
            have hcl₂s : IsCleanDecomp G' L₂s := by
              refine ⟨hdec₂s, ?_, ?_⟩
              · intro v hv_odd
                have hvp : v ≠ p := fun h => (Nat.not_even_iff_odd.mpr hv_odd) (h ▸ hp_ev_G')
                rw [ho₂s v hvp]; exact hcl₂₀.2.1 v hv_odd
              · intro v hv_ev
                by_cases hvp : v = p
                · subst hvp; exact Or.inr hp₂s
                · rw [ho₂s v hvp]; exact hcl₂₀.2.2 v hv_ev
            refine ⟨L₂s, L₁₀, hcl₂s, hcl₁₀, ?_, fun p' hp' => by
              rw [← Option.some.inj (hp.symm.trans hp')]; omega⟩
            rw [Finset.disjoint_left]
            intro v hv2 hv1
            by_cases hvp : v = p
            · subst hvp
              have h1 := (mem_evenSupport.mp hv1).2; omega
            · have hv2' : v ∈ evenSupport G' L₂₀ := by
                rw [mem_evenSupport] at hv2 ⊢
                have h2 := hv2.2
                rw [ho₂s v hvp] at h2
                exact ⟨hv2.1, h2⟩
              exact Finset.disjoint_left.mp hdisj₀ hv1 hv2'
          · exact ⟨L₂₀, L₁₀, hcl₂₀, hcl₁₀, hdisj₀.symm, fun p' hp' => by
              rw [← Option.some.inj (hp.symm.trans hp')]; omega⟩
        · exact ⟨L₁₀, L₂₀, hcl₁₀, hcl₂₀, hdisj₀, fun p' hp' => by
            rw [← Option.some.inj (hp.symm.trans hp')]; omega⟩
    obtain ⟨L₁', L₂', hcl₁', hcl₂', hdisj', hp_pos₁⟩ := hex_aligned
    -- Map `G' → G`
    have mapG' : ∀ (LG' : List (PathPiece G')), IsCleanDecomp G' LG' →
        let LM := LG'.map (PathPiece.map (homLe hG'_le) (homLe_injective hG'_le))
        PairwiseEdgeDisj LM ∧ edgeUnion LM = G'.edgeSet ∧
        (∀ v : V, endCount LM v = endCount LG' v) ∧
        (∀ w ∈ B, s(a, w) ∉ edgeUnion LM) ∧
        (∀ v : V, G.Adj a v → (∀ p, p_opt = some p → v ≠ p) → 1 ≤ endCount LM v) := by
      intro LG' hcl'
      refine ⟨hcl'.1.1.map _ _, ?_,
        fun v => endCount_map_apply (homLe hG'_le) (homLe_injective hG'_le) LG' v, ?_, ?_⟩
      · rw [edgeUnion_map, hcl'.1.2]
        ext e; simp only [Set.mem_image]
        constructor
        · rintro ⟨e', he', rfl⟩; induction e' using Sym2.ind with | _ x y => exact he'
        · intro he; induction e using Sym2.ind with | _ x y => exact ⟨s(x, y), he, by simp [homLe]⟩
      · intro w hw hm
        rw [edgeUnion_map, hcl'.1.2] at hm
        rcases hm with ⟨e', he', heq⟩
        have he_eq : e' = s(a, w) := by
          induction e' using Sym2.ind with | _ x y => simpa [homLe] using heq
        rw [he_eq] at he'
        exact he'.2 ⟨w, hw, rfl⟩
      · intro v hav hvp_ne
        have hec_v : endCount (LG'.map (PathPiece.map (homLe hG'_le) (homLe_injective hG'_le))) v =
            endCount LG' v := endCount_map_apply (homLe hG'_le) (homLe_injective hG'_le) LG' v
        change 1 ≤ endCount (LG'.map (PathPiece.map (homLe hG'_le) (homLe_injective hG'_le))) v
        rw [hec_v]
        by_cases hvB : v ∈ B
        · rw [hcl'.2.1 v (hG'_odd_B v hvB)]
        · have hv_odd_G : Odd (G.degree v) := by
            rw [← Nat.not_even_iff_odd]; intro hv_ev
            rcases hall_nbrs v ⟨hav, ha_ev, hv_ev⟩ with hvB' | hvp
            · exact hvB hvB'
            · exact hvp_ne v hvp rfl
          have hv_odd_G' : Odd (G'.degree v) := by rwa [hdeg_other v hav.ne.symm hvB]
          rw [hcl'.2.1 v hv_odd_G']
    let LM₁ := L₁'.map (PathPiece.map (homLe hG'_le) (homLe_injective hG'_le))
    let LM₂ := L₂'.map (PathPiece.map (homLe hG'_le) (homLe_injective hG'_le))
    obtain ⟨hLM1_disj, hLM1_union, hLM1_ec, hLM1_not, hLM1_nb_other⟩ := mapG' L₁' hcl₁'
    obtain ⟨hLM2_disj, hLM2_union, hLM2_ec, hLM2_not, hLM2_nb⟩ := mapG' L₂' hcl₂'
    have hLM1_nb : ∀ v : V, G.Adj a v → 1 ≤ endCount LM₁ v := by
      intro v hav
      by_cases hvp : p_opt = some v
      · rw [hLM1_ec v]; exact hp_pos₁ v hvp
      · exact hLM1_nb_other v hav (fun p hp heq => hvp (heq ▸ hp))
    have hp_notB : ∀ p, p_opt = some p → p ∉ B := fun p hp => (hp_spec p hp).2
    obtain ⟨Bg₁, sidx₁, _, hBg1_eq, _, hfib₁, hexec₁⟩ :=
      phase1_extract_sidx LM₁ hLM1_disj a B hB_adj hLM1_not none (fun _ h => by cases h)
        (fun v hav _ => hLM1_nb v hav)
    obtain ⟨Bg₂, sidx₂, hBg2_sub, hBg2_none, hBg2_some, hfib₂, hexec₂⟩ :=
      phase1_extract_sidx LM₂ hLM2_disj a B hB_adj hLM2_not p_opt hp_notB hLM2_nb
    have hBg1 : Bg₁ = B := hBg1_eq rfl
    rw [hBg1] at hfib₁ hexec₁
    -- Wrap `sidx₂` as `f₂ : V → Option ℕ` mapping `B \ Bg₂` (size ≤ 1!) to `none`!
    let f₂ : V → Option ℕ := fun b => if b ∈ Bg₂ then some (sidx₂ b) else none
    have hcard_bad : (B \ Bg₂).card ≤ 1 := by
      rcases Option.eq_none_or_eq_some p_opt with hp0 | ⟨p, hp⟩
      · rw [hBg2_none hp0]; simp
      · exact hBg2_some p hp
    have hf₂_fib : ∀ y : Option ℕ, (B.filter (fun b => f₂ b = y)).card ≤ 2 := by
      intro y
      cases y with
      | none =>
        have hsub : B.filter (fun b => f₂ b = none) ⊆ B \ Bg₂ := by
          intro b hb
          rcases Finset.mem_filter.mp hb with ⟨hbB, hfn⟩
          refine Finset.mem_sdiff.mpr ⟨hbB, ?_⟩
          intro hbBg; dsimp only [f₂] at hfn; rw [if_pos hbBg] at hfn; cases hfn
        exact le_trans (Finset.card_le_card hsub) (by omega)
      | some i =>
        have hsub : B.filter (fun b => f₂ b = some i) ⊆ Bg₂.filter (fun b => sidx₂ b = i) := by
          intro b hb
          rcases Finset.mem_filter.mp hb with ⟨_, hfs⟩
          dsimp only [f₂] at hfs
          split_ifs at hfs with hbBg
          exact Finset.mem_filter.mpr ⟨hbBg, Option.some.inj hfs⟩
        exact le_trans (Finset.card_le_card hsub) (hfib₂ i)
    let b_bad_opt : Option V :=
      if h : (B \ Bg₂).Nonempty then some (Classical.choose h) else none
    have hb_bad_spec : ∀ b₀, b_bad_opt = some b₀ → b₀ ∈ B ∧ ∀ x ∈ B, f₂ x = f₂ b₀ → x = b₀ := by
      intro b₀ hb₀
      dsimp only [b_bad_opt] at hb₀
      split_ifs at hb₀ with hne_bad
      have heq := Option.some.inj hb₀
      subst heq
      have hmem := Classical.choose_spec hne_bad
      have hbB := (Finset.mem_sdiff.mp hmem).1
      have hbnot := (Finset.mem_sdiff.mp hmem).2
      refine ⟨hbB, ?_⟩
      intro x hxB hfx
      have hfb0 : f₂ (Classical.choose hne_bad) = none := by simp [f₂, hbnot]
      rw [hfb0] at hfx
      have hxnot : x ∉ Bg₂ := by
        intro hxBg; simp [f₂, hxBg] at hfx
      have hx_bad : x ∈ B \ Bg₂ := Finset.mem_sdiff.mpr ⟨hxB, hxnot⟩
      exact Finset.card_le_one.mp hcard_bad x hx_bad _ hmem
    obtain ⟨C₁, C₂, hCdisj, hCunion, hCc1, hCc2, hC1f1, _, _, hC2f2, hC1_bad⟩ :=
      balanced_two_fiber_partition B sidx₁ hfib₁ f₂ hf₂_fib b_bad_opt hb_bad_spec
    have hC1_sub : C₁ ⊆ B := hCunion ▸ Finset.subset_union_left
    have hC2_sub : C₂ ⊆ B := hCunion ▸ Finset.subset_union_right
    have hC2_good : C₂ ⊆ Bg₂ := by
      intro x hxC2
      by_contra hxnot
      have hne_bad : (B \ Bg₂).Nonempty := ⟨x, Finset.mem_sdiff.mpr ⟨hC2_sub hxC2, hxnot⟩⟩
      let b₀ := Classical.choose hne_bad
      have hb₀_mem : b₀ ∈ B \ Bg₂ := Classical.choose_spec hne_bad
      have hx_eq : x = b₀ := Finset.card_le_one.mp hcard_bad x
        (Finset.mem_sdiff.mpr ⟨hC2_sub hxC2, hxnot⟩) b₀ hb₀_mem
      have hb₀_C1 : b₀ ∈ C₁ := hC1_bad b₀ (by simp [b_bad_opt, hne_bad, b₀])
      exact Finset.disjoint_left.mp hCdisj hb₀_C1 (hx_eq ▸ hxC2)
    have hC2_inj2 : Set.InjOn sidx₂ C₂ := by
      intro x hx y hy hxy
      exact hC2f2 hx hy (by simp [f₂, hC2_good hx, hC2_good hy, hxy])
    have hB_sdiff_C1 : B \ C₁ = C₂ := by
      rw [← hCunion, Finset.union_sdiff_cancel_left hCdisj]
    have hB_sdiff_C2 : B \ C₂ = C₁ := by
      rw [← hCunion, Finset.union_sdiff_cancel_right hCdisj]
    -- Lift helper for forest star `B` around `a` with target `endCount L_G a = c₀` (`c₀ ∈ {0, 2}`)!
    have lift_star : ∀ (LG' : List (PathPiece G')) (hcl' : IsCleanDecomp G' LG')
        (LM : List (PathPiece G)),
        LM = LG'.map (PathPiece.map (homLe hG'_le) (homLe_injective hG'_le)) →
        ∀ (A : Finset V) (c₀ : ℕ), A ⊆ B → (c₀ = 0 ∨ c₀ = 2) →
        (∃ L₁ : List (PathPiece G),
          L₁.length = LM.length ∧ PairwiseEdgeDisj L₁ ∧
          edgeUnion L₁ = edgeUnion LM ∪ {e | ∃ w ∈ A, e = s(a, w)} ∧
          endCount L₁ a = endCount LM a + A.card ∧
          (∀ w ∈ A, endCount L₁ w + 1 = endCount LM w) ∧
          (∀ v : V, v ≠ a → v ∉ A → endCount L₁ v = endCount LM v)) →
        endCount LM a + A.card = (B \ A).card + c₀ →
        ∃ L_G : List (PathPiece G),
          IsCleanDecomp G L_G ∧
          endCount L_G a = c₀ ∧
          (∀ v : V, v ≠ a → Even (G.degree v) → v ∈ evenSupport G L_G →
            (v ∈ B \ A) ∨ (v ∉ B ∧ v ∈ evenSupport G' LG')) := by
      intro LG' hcl' LM hLM_eq A c₀ hA_sub hc₀ hP1 hbal
      subst hLM_eq
      obtain ⟨_, hLM_union, hLM_ec, hLM_not, _⟩ := mapG' LG' hcl'
      obtain ⟨L₁, _, hL₁_disj, hL₁_union, hL₁_eca, hL₁_ecA, hL₁_ecO⟩ := hP1
      let D := B \ A
      have hD_not : ∀ w ∈ D, s(a, w) ∉ edgeUnion L₁ := by
        intro w hwD
        have hwB := (Finset.mem_sdiff.mp hwD).1
        have hwA := (Finset.mem_sdiff.mp hwD).2
        rw [hL₁_union]
        rintro (hm | ⟨x, hxA, heq⟩)
        · exact hLM_not w hwB hm
        · simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at heq
          rcases heq with ⟨_, hwx⟩ | ⟨hax, _⟩
          · exact hwA (hwx ▸ hxA)
          · exact (hB_adj x (hA_sub hxA)).ne hax
      have hL₁_D : ∀ w ∈ D, endCount L₁ w = 1 := by
        intro w hwD
        have hwB := (Finset.mem_sdiff.mp hwD).1
        have hwA := (Finset.mem_sdiff.mp hwD).2
        rw [hL₁_ecO w (hB_adj w hwB).ne.symm hwA, hLM_ec w]
        exact hcl'.2.1 w (hG'_odd_B w hwB)
      have hL₁_odd : ∀ u : V, u ≠ a → Odd (G.degree u) → endCount L₁ u = 1 := by
        intro u hua hu_odd
        have huB : u ∉ B := fun hu => (Nat.not_even_iff_odd.mpr hu_odd) (hB_ev u hu)
        have huA : u ∉ A := fun hu => huB (hA_sub hu)
        rw [hL₁_ecO u hua huA, hLM_ec u]
        exact hcl'.2.1 u (by rwa [hdeg_other u hua huB])
      obtain ⟨L₂, _, hL₂_disj, hL₂_union, hL₂_eca, hL₂_ecD, hL₂_ecO⟩ :=
        phase2_absorb_deferred_gen G a D c₀
          (fun w hw => hB_adj w (Finset.mem_sdiff.mp hw).1)
          (fun w hw => hB_ev w (Finset.mem_sdiff.mp hw).1)
          (fun w hw => hB_nb_odd w (Finset.mem_sdiff.mp hw).1)
          L₁ hL₁_disj hD_not (by rw [hL₁_eca]; exact hbal) hL₁_D hL₁_odd
      have hL₂_edge : edgeUnion L₂ = G.edgeSet := by
        rw [hL₂_union, hL₁_union, hLM_union]
        ext e; simp only [Set.mem_union, Set.mem_ofPred_eq, G', delEdges_edgeSet, Set.mem_sdiff, S]
        constructor
        · rintro ((⟨heG, _⟩ | ⟨x, hxA, rfl⟩) | ⟨w, hwD, rfl⟩)
          · exact heG
          · exact hB_adj x (hA_sub hxA)
          · exact hB_adj w (Finset.mem_sdiff.mp hwD).1
        · intro heG
          by_cases heS : ∃ w ∈ B, e = s(a, w)
          · rcases heS with ⟨w, hwB, rfl⟩
            by_cases hwA : w ∈ A
            · exact Or.inl (Or.inr ⟨w, hwA, rfl⟩)
            · exact Or.inr ⟨w, Finset.mem_sdiff.mpr ⟨hwB, hwA⟩, rfl⟩
          · exact Or.inl (Or.inl ⟨heG, heS⟩)
      refine ⟨L₂, ⟨⟨hL₂_disj, hL₂_edge⟩, ?_, ?_⟩, hL₂_eca, ?_⟩
      · intro v hv_odd
        have hva : v ≠ a := fun h => (Nat.not_even_iff_odd.mpr hv_odd) (h ▸ ha_ev)
        have hvB : v ∉ B := fun hv => (Nat.not_even_iff_odd.mpr hv_odd) (hB_ev v hv)
        have hvD : v ∉ D := fun hv => hvB (Finset.mem_sdiff.mp hv).1
        rw [hL₂_ecO v hva hvD]; exact hL₁_odd v hva hv_odd
      · intro v hv_ev
        by_cases hva : v = a
        · subst hva; rw [hL₂_eca]; exact hc₀
        · by_cases hvB : v ∈ B
          · by_cases hvA : v ∈ A
            · left
              have hvD : v ∉ D := fun hv => (Finset.mem_sdiff.mp hv).2 hvA
              rw [hL₂_ecO v hva hvD]
              have h1 := hL₁_ecA v hvA
              have h2 : endCount (LG'.map (PathPiece.map (homLe hG'_le) (homLe_injective hG'_le))) v = 1 := by
                rw [hLM_ec v]; exact hcl'.2.1 v (hG'_odd_B v hvB)
              omega
            · right; exact hL₂_ecD v (Finset.mem_sdiff.mpr ⟨hvB, hvA⟩)
          · have hvD : v ∉ D := fun hv => hvB (Finset.mem_sdiff.mp hv).1
            have hvA : v ∉ A := fun hv => hvB (hA_sub hv)
            rw [hL₂_ecO v hva hvD, hL₁_ecO v hva hvA, hLM_ec v]
            exact hcl'.2.2 v (by rwa [hdeg_other v hva hvB])
      · intro v hva hv_ev hv_supp
        have h2 := (mem_evenSupport.mp hv_supp).2
        by_cases hvB : v ∈ B
        · by_cases hvA : v ∈ A
          · exfalso
            have hvD : v ∉ D := fun hv => (Finset.mem_sdiff.mp hv).2 hvA
            rw [hL₂_ecO v hva hvD] at h2
            have h1 := hL₁_ecA v hvA
            have h3 : endCount (LG'.map (PathPiece.map (homLe hG'_le) (homLe_injective hG'_le))) v = 1 := by
              rw [hLM_ec v]; exact hcl'.2.1 v (hG'_odd_B v hvB)
            omega
          · exact Or.inl (Finset.mem_sdiff.mpr ⟨hvB, hvA⟩)
        · refine Or.inr ⟨hvB, mem_evenSupport.mpr ⟨by rwa [hdeg_other v hva hvB], ?_⟩⟩
          have hvD : v ∉ D := fun hv => hvB (Finset.mem_sdiff.mp hv).1
          have hvA : v ∉ A := fun hv => hvB (hA_sub hv)
          rwa [hL₂_ecO v hva hvD, hL₁_ecO v hva hvA, hLM_ec v] at h2
    -- Split by parity of `B.card`!
    have hda : G'.degree a + B.card = G.degree a := hdeg_a
    by_cases hEv : Even B.card
    · have ha_ev_G' : Even (G'.degree a) := by
        rcases ha_ev with ⟨r, hr⟩; rcases hEv with ⟨s, hs⟩; exact ⟨r - s, by omega⟩
      have he1a := hcl₁'.2.2 a ha_ev_G'
      have he2a := hcl₂'.2.2 a ha_ev_G'
      obtain ⟨LG₁, hclG₁, heG1a, hsup₁⟩ := lift_star L₁' hcl₁' LM₁ rfl C₁ (endCount L₁' a) hC1_sub he1a
        (hexec₁ C₁ hC1_sub hC1f1)
        (by rw [hB_sdiff_C1, hLM1_ec a, hCc1, hCc2]; rcases hEv with ⟨s, hs⟩; omega)
      obtain ⟨LG₂, hclG₂, heG2a, hsup₂⟩ := lift_star L₂' hcl₂' LM₂ rfl C₂ (endCount L₂' a) hC2_sub he2a
        (hexec₂ C₂ hC2_good hC2_inj2)
        (by rw [hB_sdiff_C2, hLM2_ec a, hCc1, hCc2]; rcases hEv with ⟨s, hs⟩; omega)
      refine ⟨LG₁, LG₂, hclG₁, hclG₂, ?_⟩
      rw [Finset.disjoint_left]
      intro v hv1 hv2
      by_cases hva : v = a
      · subst hva
        have h1 := (mem_evenSupport.mp hv1).2
        have h2 := (mem_evenSupport.mp hv2).2
        rw [heG1a] at h1; rw [heG2a] at h2
        exact Finset.disjoint_left.mp hdisj'
          (mem_evenSupport.mpr ⟨ha_ev_G', h1⟩) (mem_evenSupport.mpr ⟨ha_ev_G', h2⟩)
      · have hv_ev := (mem_evenSupport.mp hv1).1
        rcases hsup₁ v hva hv_ev hv1 with hvC2 | ⟨hvnot, hvH1⟩ <;>
          rcases hsup₂ v hva hv_ev hv2 with hvC1 | ⟨hvnot2, hvH2⟩
        · rw [hB_sdiff_C1] at hvC2; rw [hB_sdiff_C2] at hvC1
          exact Finset.disjoint_left.mp hCdisj hvC1 hvC2
        · exact hvnot2 (Finset.sdiff_subset hvC2)
        · exact hvnot (Finset.sdiff_subset hvC1)
        · exact Finset.disjoint_left.mp hdisj' hvH1 hvH2
    · have hOdd : Odd B.card := Nat.not_even_iff_odd.mp hEv
      have ha_odd_G' : Odd (G'.degree a) := by
        rcases ha_ev with ⟨r, hr⟩; rcases hOdd with ⟨s, hs⟩; exact ⟨r - s - 1, by omega⟩
      have he1a : endCount LM₁ a = 1 := by rw [hLM1_ec a, hcl₁'.2.1 a ha_odd_G']
      have he2a : endCount LM₂ a = 1 := by rw [hLM2_ec a, hcl₂'.2.1 a ha_odd_G']
      obtain ⟨LG₁, hclG₁, heG1a, hsup₁⟩ := lift_star L₁' hcl₁' LM₁ rfl C₁ 2 hC1_sub (Or.inr rfl)
        (hexec₁ C₁ hC1_sub hC1f1)
        (by rw [hB_sdiff_C1, he1a, hCc1, hCc2]; rcases hOdd with ⟨s, hs⟩; omega)
      obtain ⟨LG₂, hclG₂, heG2a, hsup₂⟩ := lift_star L₂' hcl₂' LM₂ rfl C₂ 0 hC2_sub (Or.inl rfl)
        (hexec₂ C₂ hC2_good hC2_inj2)
        (by rw [hB_sdiff_C2, he2a, hCc1, hCc2]; rcases hOdd with ⟨s, hs⟩; omega)
      refine ⟨LG₁, LG₂, hclG₁, hclG₂, ?_⟩
      rw [Finset.disjoint_left]
      intro v hv1 hv2
      by_cases hva : v = a
      · subst hva
        have h2 := (mem_evenSupport.mp hv2).2; omega
      · have hv_ev := (mem_evenSupport.mp hv1).1
        rcases hsup₁ v hva hv_ev hv1 with hvC2 | ⟨hvnot, hvH1⟩ <;>
          rcases hsup₂ v hva hv_ev hv2 with hvC1 | ⟨hvnot2, hvH2⟩
        · rw [hB_sdiff_C1] at hvC2; rw [hB_sdiff_C2] at hvC1
          exact Finset.disjoint_left.mp hCdisj hvC1 hvC2
        · exact hvnot2 (Finset.sdiff_subset hvC2)
        · exact hvnot (Finset.sdiff_subset hvC1)
        · exact Finset.disjoint_left.mp hdisj' hvH1 hvH2

/-- **Immediate Landmark Corollary (`pTree_of_evenForest` — Full `PTree` for EVERY Pyber Block!):**
Every 2-connected graph `B : SimpleGraph W` (arbitrary `Δ` — both `H1` and `H2`!)
whose even-degree vertices induce a forest (`IsEvenForest B`) satisfies FULL `PTree B`! -/
theorem pTree_of_evenForest {W : Type*} [Fintype W] [DecidableEq W]
    (B : SimpleGraph W) [DecidableRel B.Adj]
    (h2c : IsTwoConnected B) (hfor : IsEvenForest B) : PTree B :=
  hasCleanPair_implies_pTree_of_twoConnected h2c (hasCleanPair_of_evenForest B hfor)

end Erdos583.C5ForestCleanPair
