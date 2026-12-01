import T2SingleV6Complete

/-!
# Erdős Problem 583 — `exc_full` Component Attachment Eliminator for Adjacent Degree-6 Pairs (`T2DExcAttachBase`)

Adapts `C3H2SingleV6Complete.singleV6Goal_of_exc_attach` to even-order connected graphs `G` with
`Δ(G) ≤ 6` and two degree-6 vertices `{v, v₂}`: deleting any `exc_full` component `S_C` of
`H = deleteVertexEdges G v` (`|S_C| ∈ {3, 5}`) leaves an odd-order connected graph `G' = G.induce S_Cᶜ`
satisfying `MaxDeg6AtMostOneV6 G'` (since `G'.degree v' ≤ 5` and only `v₂` can still have degree `6`!),
which is closed unconditionally by `T2SingleV6Complete.singleV6Goal_uncond`!

Exports:
- `Erdos583.T2DExcAttachBase.adjV6_of_exc_attach`
-/

namespace Erdos583.T2DExcAttachBase

open SimpleGraph
open Erdos583.C6Api
open Erdos583.C5BlockReduction
open Erdos583.C5BlockExt
open Erdos583.C6AllOdd
open Erdos583.C5CleanPair
open Erdos583.C1LocalPivot
open Erdos583.C3BPReductions
open Erdos583.C3BPComponentAssembly
open Erdos583.BonamyPerrett2019
open Erdos583.C3HalfCleanMasterSkeleton
open Erdos583.C3H2BookProofs7And8
open Erdos583.C3H2Deg6Lifts
open Erdos583.C3H2SingleV6Complete
open Erdos583.C3SingleV6C1C3
open Erdos583.T2SingleV6Complete

/-- Helper: orient a `PathPiece G` so its `fst` is `v` whenever `v = P.fst ∨ v = P.snd`. -/
private lemma orient_piece_fst {V : Type*} {G : SimpleGraph V}
    (P : PathPiece G) {v : V} (hv : v = P.fst ∨ v = P.snd) :
    ∃ Q : PathPiece G, Q.fst = v ∧
      Q.walk.toSubgraph.edgeSet = P.walk.toSubgraph.edgeSet ∧
      ∀ z : V, z ∈ Q.walk.support ↔ z ∈ P.walk.support := by
  rcases hv with rfl | rfl
  · exact ⟨P, rfl, rfl, fun _ => Iff.rfl⟩
  · refine ⟨⟨P.snd, P.fst, P.walk.reverse, P.isPath.reverse, P.ne_ends.symm⟩, rfl, ?_, ?_⟩
    · ext e; simp
    · intro z; simp [Walk.support_reverse]



/-- **One-End Component Attachment Glue (`glue_one_end_at_v`):**
Given a cut-vertex `v ∉ S_C` separating `S_C` from `S_Cᶜ`, a path decomposition `L'` of
`G' = G.induce S_Cᶜ` with at least one path ending at `v`, and a path decomposition `R₁ :: R_rest`
of the edges touching `S_C` (supported in `S_C ∪ {v}`) with `R₁.fst = v`, glues `R₁` onto the path
of `L'` ending at `v` to yield a path decomposition `L` of `G` with `L.length = L'.length + R_rest.length`. -/
private lemma glue_one_end_at_v {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {S_C : Set V} {v : V} (hv_notC : v ∉ S_C)
    {L' : List (PathPiece (G.induce S_Cᶜ))} (hL' : IsPathListDecomp (G.induce S_Cᶜ) L')
    (hQ_end : ∃ Q ∈ L', (⟨v, hv_notC⟩ : ↑(S_Cᶜ)) = Q.fst ∨ (⟨v, hv_notC⟩ : ↑(S_Cᶜ)) = Q.snd)
    (R₁ : PathPiece G) (R_rest : List (PathPiece G))
    (hR1_fst : R₁.fst = v)
    (hR_supp : ∀ R ∈ R₁ :: R_rest, ∀ z ∈ R.walk.support, z ∈ S_C ∨ z = v)
    (hR_pd : PairwiseEdgeDisj (R₁ :: R_rest))
    (hR_cov : edgeUnion (R₁ :: R_rest) = {e ∈ G.edgeSet | ∃ x ∈ S_C, x ∈ e}) :
    ∃ L : List (PathPiece G), IsPathListDecomp G L ∧ L.length = L'.length + R_rest.length := by
  classical
  let v' : ↑(S_Cᶜ) := ⟨v, hv_notC⟩
  have hpos : 0 < L'.countP (fun Q => decide (v' = Q.fst ∨ v' = Q.snd)) :=
    List.countP_pos_iff.mpr (by rcases hQ_end with ⟨Q, hQL, hQe⟩; exact ⟨Q, hQL, by simpa using hQe⟩)
  obtain ⟨Q₀, L'_rest, hpQ₀, _, _, hpd_fn, hunion_L', hlen_L', _⟩ := extract_piece L' _ hpos
  obtain ⟨hpd_rest, hdisj_Q₀⟩ := hpd_fn hL'.1
  have hvQ₀ : v = (liftInduce Q₀).fst ∨ v = (liftInduce Q₀).snd := by
    have h1 : v' = Q₀.fst ∨ v' = Q₀.snd := by simpa using hpQ₀
    rcases h1 with h | h <;> [exact Or.inl (congrArg Subtype.val h); exact Or.inr (congrArg Subtype.val h)]
  obtain ⟨Q₀o, hQ₀o_fst, hQ₀o_e, hQ₀o_supp⟩ := orient_piece_fst (liftInduce Q₀) hvQ₀
  obtain ⟨M, _, _, hM_e, _⟩ := merge_piece_start Q₀o R₁ (hQ₀o_fst.trans hR1_fst.symm) (fun z hz1 hz2 => by
    have h1 : z ∉ S_C := liftInduce_support_mem Q₀ ((hQ₀o_supp z).mp hz1)
    have h2 : z ∈ S_C ∨ z = v := hR_supp R₁ (List.mem_cons_self ..) z hz2
    exact hR1_fst.symm ▸ h2.resolve_left h1)
  have hdisj_EC : Disjoint (Sym2.map (Subtype.val : ↑(S_Cᶜ) → V) '' (G.induce S_Cᶜ).edgeSet)
      {e ∈ G.edgeSet | ∃ x ∈ S_C, x ∈ e} := by
    rw [Set.disjoint_left]; rintro e ⟨e₀, _, rfl⟩ ⟨_, x, hxC, hxe⟩
    induction e₀ using Sym2.ind with | _ a b =>
    simp only [Sym2.map_mk, Sym2.mem_iff] at hxe
    rcases hxe with rfl | rfl; exact a.2 hxC; exact b.2 hxC
  have hR_sub : ∀ R ∈ R₁ :: R_rest, R.walk.toSubgraph.edgeSet ⊆ {e ∈ G.edgeSet | ∃ x ∈ S_C, x ∈ e} :=
    fun R hR e he => hR_cov ▸ Set.mem_iUnion₂.mpr ⟨R, hR, he⟩
  have hG'_sub : ∀ P : PathPiece (G.induce S_Cᶜ),
      (liftInduce P).walk.toSubgraph.edgeSet ⊆ Sym2.map (Subtype.val : ↑(S_Cᶜ) → V) '' (G.induce S_Cᶜ).edgeSet :=
    fun P => by rw [liftInduce_edgeSet]; exact Set.image_mono P.walk.toSubgraph.edgeSet_subset
  let L_lift : List (PathPiece G) := L'_rest.map liftInduce
  have hpd_lift : PairwiseEdgeDisj L_lift := by
    rw [PairwiseEdgeDisj, List.pairwise_map]
    refine hpd_rest.imp_of_mem (fun {A B} _ _ hAB => ?_)
    rw [liftInduce_edgeSet, liftInduce_edgeSet]
    exact Set.disjoint_image_of_injective (Sym2.map.injective Subtype.val_injective) hAB
  have hpd_R_cons := (List.pairwise_cons.mp hR_pd)
  have hM_disj_lift : ∀ P ∈ L_lift, Disjoint M.walk.toSubgraph.edgeSet P.walk.toSubgraph.edgeSet := by
    intro P hP; rcases List.mem_map.mp hP with ⟨P', hP'm, rfl⟩
    rw [hM_e, hQ₀o_e, Set.disjoint_union_left]
    refine ⟨?_, (Disjoint.mono (hG'_sub P') (hR_sub R₁ (by simp)) hdisj_EC).symm⟩
    rw [liftInduce_edgeSet, liftInduce_edgeSet]
    exact Set.disjoint_image_of_injective (Sym2.map.injective Subtype.val_injective)
      (Disjoint.mono_right (fun e he => Set.mem_iUnion₂.mpr ⟨P', hP'm, he⟩) hdisj_Q₀)
  have hM_disj_Rrest : ∀ R ∈ R_rest, Disjoint M.walk.toSubgraph.edgeSet R.walk.toSubgraph.edgeSet := by
    intro R hR
    rw [hM_e, hQ₀o_e, Set.disjoint_union_left]
    exact ⟨Disjoint.mono (hG'_sub Q₀) (hR_sub R (List.mem_cons_of_mem _ hR)) hdisj_EC, hpd_R_cons.1 R hR⟩
  have hlift_disj_Rrest : ∀ P ∈ L_lift, ∀ R ∈ R_rest,
      Disjoint P.walk.toSubgraph.edgeSet R.walk.toSubgraph.edgeSet := by
    intro P hP R hR; rcases List.mem_map.mp hP with ⟨P', _, rfl⟩
    exact Disjoint.mono (hG'_sub P') (hR_sub R (List.mem_cons_of_mem _ hR)) hdisj_EC
  refine ⟨M :: (L_lift ++ R_rest), ⟨?_, ?_⟩, ?_⟩
  · rw [PairwiseEdgeDisj, List.pairwise_cons, List.pairwise_append]
    refine ⟨fun P hP => ?_, hpd_lift, hpd_R_cons.2, hlift_disj_Rrest⟩
    rcases List.mem_append.mp hP with h1 | h2
    · exact hM_disj_lift P h1
    · exact hM_disj_Rrest P h2
  · ext e; simp only [edgeUnion, Set.mem_iUnion, List.mem_cons, List.mem_append, L_lift, List.mem_map]
    constructor
    · rintro ⟨P, rfl | ⟨P', _, rfl⟩ | hR, heP⟩
      · exact P.walk.toSubgraph.edgeSet_subset heP
      · exact (liftInduce P').walk.toSubgraph.edgeSet_subset heP
      · exact P.walk.toSubgraph.edgeSet_subset heP
    · intro heG
      by_cases hC : ∃ x ∈ S_C, x ∈ e
      · have hm : e ∈ edgeUnion (R₁ :: R_rest) := hR_cov.symm ▸ ⟨heG, hC⟩
        rcases Set.mem_iUnion₂.mp hm with ⟨R, hRm, heR⟩
        rcases List.mem_cons.mp hRm with rfl | hRr
        · exact ⟨M, Or.inl rfl, hM_e ▸ Or.inr heR⟩
        · exact ⟨R, Or.inr (Or.inr hRr), heR⟩
      · induction e using Sym2.ind with | _ a b =>
        have ha : a ∉ S_C := fun h => hC ⟨a, h, by simp⟩
        have hb : b ∉ S_C := fun h => hC ⟨b, h, by simp⟩
        have he' : s(⟨a, ha⟩, ⟨b, hb⟩) ∈ edgeUnion L' := hL'.2.symm ▸ heG
        rw [hunion_L'] at he'
        rcases he' with hQ | hRest
        · exact ⟨M, Or.inl rfl, hM_e ▸ Or.inl (hQ₀o_e ▸ by rw [liftInduce_edgeSet]; exact ⟨_, hQ, rfl⟩)⟩
        · rcases Set.mem_iUnion₂.mp hRest with ⟨P', hP'm, heP'⟩
          exact ⟨liftInduce P', Or.inr (Or.inl ⟨P', hP'm, rfl⟩), by rw [liftInduce_edgeSet]; exact ⟨_, heP', rfl⟩⟩
  · simp only [List.length_cons, List.length_append, L_lift, List.length_map]; omega

/-- **Two-End Component Attachment Glue (`glue_two_ends_at_v`):**
Same setup as `glue_one_end_at_v`, but requires NO endpoint hypothesis on `L'` (only an edge
incident to `v` in `G'`, splitting a path internally at `v` if `endCount L' v = 0`) and takes
`R₁ :: R₂ :: R_rest` with `R₁.fst = v` and `R₂.fst = v`, yielding `L.length = L'.length + R_rest.length + 1`. -/
private lemma glue_two_ends_at_v {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {S_C : Set V} {v : V} (hv_notC : v ∉ S_C)
    (hex_u : ∃ u' : ↑(S_Cᶜ), (G.induce S_Cᶜ).Adj ⟨v, hv_notC⟩ u')
    {L' : List (PathPiece (G.induce S_Cᶜ))} (hL' : IsPathListDecomp (G.induce S_Cᶜ) L')
    (R₁ R₂ : PathPiece G) (R_rest : List (PathPiece G))
    (hR1_fst : R₁.fst = v) (hR2_fst : R₂.fst = v)
    (hR_supp : ∀ R ∈ R₁ :: R₂ :: R_rest, ∀ z ∈ R.walk.support, z ∈ S_C ∨ z = v)
    (hR_pd : PairwiseEdgeDisj (R₁ :: R₂ :: R_rest))
    (hR_cov : edgeUnion (R₁ :: R₂ :: R_rest) = {e ∈ G.edgeSet | ∃ x ∈ S_C, x ∈ e}) :
    ∃ L : List (PathPiece G), IsPathListDecomp G L ∧ L.length = L'.length + R_rest.length + 1 := by
  classical
  let G' := G.induce S_Cᶜ
  let v' : ↑(S_Cᶜ) := ⟨v, hv_notC⟩
  by_cases hQ_end : ∃ Q ∈ L', v' = Q.fst ∨ v' = Q.snd
  · obtain ⟨L, hL, hlen⟩ := glue_one_end_at_v hv_notC hL' hQ_end R₁ (R₂ :: R_rest)
      hR1_fst hR_supp hR_pd hR_cov
    exact ⟨L, hL, by simp only [List.length_cons] at hlen; omega⟩
  · -- `endCount L' v' = 0`, so split a path `Q₀ ∈ L'` internally at `v'` into `Q₁, Q₂`, and merge with `R₁, R₂`!
    obtain ⟨u', hvu'⟩ := hex_u
    have hmem_e : s(v', u') ∈ edgeUnion L' := hL'.2.symm ▸ hvu'
    rcases Set.mem_iUnion₂.mp hmem_e with ⟨Q_e, hQeL, heQe⟩
    have hpos : 0 < L'.countP (fun P => decide (s(v', u') ∈ P.walk.edges)) :=
      List.countP_pos_iff.mpr ⟨Q_e, hQeL, by simpa [Walk.mem_edges_toSubgraph] using heQe⟩
    obtain ⟨Q₀, L'_rest, hpQ₀, _, hQ₀L, hpd_fn, hunion_L', hlen_L', _⟩ := extract_piece L' _ hpos
    obtain ⟨hpd_rest, hdisj_Q₀⟩ := hpd_fn hL'.1
    have hv_supp : v' ∈ Q₀.walk.support :=
      Walk.fst_mem_support_of_mem_edges Q₀.walk (by simpa using hpQ₀)
    have hv_ne_ends : ¬ (v' = Q₀.fst ∨ v' = Q₀.snd) := fun h => hQ_end ⟨Q₀, hQ₀L, h⟩
    have hvf : Q₀.fst ≠ v' := fun h => hv_ne_ends (Or.inl h.symm)
    have hvs : v' ≠ Q₀.snd := fun h => hv_ne_ends (Or.inr h)
    obtain ⟨hp1, hp2, hdisj12, hunion12⟩ := path_split_at_vertex Q₀.walk Q₀.isPath hv_supp
    let Q₁ : PathPiece G' := ⟨Q₀.fst, v', Q₀.walk.takeUntil v' hv_supp, hp1, hvf⟩
    let Q₂ : PathPiece G' := ⟨v', Q₀.snd, Q₀.walk.dropUntil v' hv_supp, hp2, hvs⟩
    obtain ⟨Q₁o, hQ₁o_fst, hQ₁o_e, hQ₁o_supp⟩ := orient_piece_fst (liftInduce Q₁) (Or.inr rfl)
    obtain ⟨M₁, _, _, hM1_e, _⟩ := merge_piece_start Q₁o R₁ (hQ₁o_fst.trans hR1_fst.symm) (fun z hz1 hz2 => by
      have h1 : z ∉ S_C := liftInduce_support_mem Q₁ ((hQ₁o_supp z).mp hz1)
      have h2 : z ∈ S_C ∨ z = v := hR_supp R₁ (by simp) z hz2
      exact hR1_fst.symm ▸ h2.resolve_left h1)
    obtain ⟨M₂, _, _, hM2_e, _⟩ := merge_piece_start (liftInduce Q₂) R₂ hR2_fst.symm (fun z hz1 hz2 => by
      have h1 : z ∉ S_C := liftInduce_support_mem Q₂ hz1
      have h2 : z ∈ S_C ∨ z = v := hR_supp R₂ (by simp) z hz2
      exact hR2_fst.symm ▸ h2.resolve_left h1)
    have hdisj_EC : Disjoint (Sym2.map (Subtype.val : ↑(S_Cᶜ) → V) '' G'.edgeSet)
        {e ∈ G.edgeSet | ∃ x ∈ S_C, x ∈ e} := by
      rw [Set.disjoint_left]; rintro e ⟨e₀, _, rfl⟩ ⟨_, x, hxC, hxe⟩
      induction e₀ using Sym2.ind with | _ a b =>
      simp only [Sym2.map_mk, Sym2.mem_iff] at hxe
      rcases hxe with rfl | rfl; exact a.2 hxC; exact b.2 hxC
    have hR_sub : ∀ R ∈ R₁ :: R₂ :: R_rest, R.walk.toSubgraph.edgeSet ⊆ {e ∈ G.edgeSet | ∃ x ∈ S_C, x ∈ e} :=
      fun R hR e he => hR_cov ▸ Set.mem_iUnion₂.mpr ⟨R, hR, he⟩
    have hG'_sub : ∀ P : PathPiece G',
        (liftInduce P).walk.toSubgraph.edgeSet ⊆ Sym2.map (Subtype.val : ↑(S_Cᶜ) → V) '' G'.edgeSet :=
      fun P => by rw [liftInduce_edgeSet]; exact Set.image_mono P.walk.toSubgraph.edgeSet_subset
    have hQ1_sub_Q0 : Q₁.walk.toSubgraph.edgeSet ⊆ Q₀.walk.toSubgraph.edgeSet :=
      fun e he => hunion12 ▸ Or.inl he
    have hQ2_sub_Q0 : Q₂.walk.toSubgraph.edgeSet ⊆ Q₀.walk.toSubgraph.edgeSet :=
      fun e he => hunion12 ▸ Or.inr he
    have hpd_R1 := List.pairwise_cons.mp hR_pd
    have hpd_R2 := List.pairwise_cons.mp hpd_R1.2
    let L_lift : List (PathPiece G) := L'_rest.map liftInduce
    have hpd_lift : PairwiseEdgeDisj L_lift := by
      rw [PairwiseEdgeDisj, List.pairwise_map]
      refine hpd_rest.imp_of_mem (fun {A B} _ _ hAB => ?_)
      rw [liftInduce_edgeSet, liftInduce_edgeSet]
      exact Set.disjoint_image_of_injective (Sym2.map.injective Subtype.val_injective) hAB
    have hM12_disj : Disjoint M₁.walk.toSubgraph.edgeSet M₂.walk.toSubgraph.edgeSet := by
      rw [hM1_e, hQ₁o_e, hM2_e, Set.disjoint_union_left, Set.disjoint_union_right, Set.disjoint_union_right]
      refine ⟨⟨?_, Disjoint.mono (hG'_sub Q₁) (hR_sub R₂ (by simp)) hdisj_EC⟩,
        ⟨(Disjoint.mono (hG'_sub Q₂) (hR_sub R₁ (by simp)) hdisj_EC).symm, hpd_R1.1 R₂ (by simp)⟩⟩
      rw [liftInduce_edgeSet, liftInduce_edgeSet]
      exact Set.disjoint_image_of_injective (Sym2.map.injective Subtype.val_injective) hdisj12
    have hM1_disj_lift : ∀ P ∈ L_lift, Disjoint M₁.walk.toSubgraph.edgeSet P.walk.toSubgraph.edgeSet := by
      intro P hP; rcases List.mem_map.mp hP with ⟨P', hP'm, rfl⟩
      rw [hM1_e, hQ₁o_e, Set.disjoint_union_left]
      refine ⟨?_, (Disjoint.mono (hG'_sub P') (hR_sub R₁ (by simp)) hdisj_EC).symm⟩
      rw [liftInduce_edgeSet, liftInduce_edgeSet]
      exact Set.disjoint_image_of_injective (Sym2.map.injective Subtype.val_injective)
        (Disjoint.mono_left hQ1_sub_Q0 (Disjoint.mono_right (fun e he => Set.mem_iUnion₂.mpr ⟨P', hP'm, he⟩) hdisj_Q₀))
    have hM2_disj_lift : ∀ P ∈ L_lift, Disjoint M₂.walk.toSubgraph.edgeSet P.walk.toSubgraph.edgeSet := by
      intro P hP; rcases List.mem_map.mp hP with ⟨P', hP'm, rfl⟩
      rw [hM2_e, Set.disjoint_union_left]
      refine ⟨?_, (Disjoint.mono (hG'_sub P') (hR_sub R₂ (by simp)) hdisj_EC).symm⟩
      rw [liftInduce_edgeSet, liftInduce_edgeSet]
      exact Set.disjoint_image_of_injective (Sym2.map.injective Subtype.val_injective)
        (Disjoint.mono_left hQ2_sub_Q0 (Disjoint.mono_right (fun e he => Set.mem_iUnion₂.mpr ⟨P', hP'm, he⟩) hdisj_Q₀))
    have hM1_disj_Rrest : ∀ R ∈ R_rest, Disjoint M₁.walk.toSubgraph.edgeSet R.walk.toSubgraph.edgeSet := by
      intro R hR; rw [hM1_e, hQ₁o_e, Set.disjoint_union_left]
      exact ⟨Disjoint.mono (hG'_sub Q₁) (hR_sub R (by simp [hR])) hdisj_EC, hpd_R1.1 R (by simp [hR])⟩
    have hM2_disj_Rrest : ∀ R ∈ R_rest, Disjoint M₂.walk.toSubgraph.edgeSet R.walk.toSubgraph.edgeSet := by
      intro R hR; rw [hM2_e, Set.disjoint_union_left]
      exact ⟨Disjoint.mono (hG'_sub Q₂) (hR_sub R (by simp [hR])) hdisj_EC, hpd_R2.1 R hR⟩
    have hlift_disj_Rrest : ∀ P ∈ L_lift, ∀ R ∈ R_rest,
        Disjoint P.walk.toSubgraph.edgeSet R.walk.toSubgraph.edgeSet := by
      intro P hP R hR; rcases List.mem_map.mp hP with ⟨P', _, rfl⟩
      exact Disjoint.mono (hG'_sub P') (hR_sub R (by simp [hR])) hdisj_EC
    refine ⟨M₁ :: M₂ :: (L_lift ++ R_rest), ⟨?_, ?_⟩, ?_⟩
    · rw [PairwiseEdgeDisj, List.pairwise_cons, List.pairwise_cons, List.pairwise_append]
      refine ⟨fun P hP => ?_, fun P hP => ?_, hpd_lift, hpd_R2.2, hlift_disj_Rrest⟩
      · rcases List.mem_cons.mp hP with rfl | hPm
        · exact hM12_disj
        · rcases List.mem_append.mp hPm with h1 | h2
          · exact hM1_disj_lift P h1
          · exact hM1_disj_Rrest P h2
      · rcases List.mem_append.mp hP with h1 | h2
        · exact hM2_disj_lift P h1
        · exact hM2_disj_Rrest P h2
    · ext e; simp only [edgeUnion, Set.mem_iUnion, List.mem_cons, List.mem_append, L_lift, List.mem_map]
      constructor
      · rintro ⟨P, rfl | rfl | ⟨P', _, rfl⟩ | hR, heP⟩
        · exact P.walk.toSubgraph.edgeSet_subset heP
        · exact P.walk.toSubgraph.edgeSet_subset heP
        · exact (liftInduce P').walk.toSubgraph.edgeSet_subset heP
        · exact P.walk.toSubgraph.edgeSet_subset heP
      · intro heG
        by_cases hC : ∃ x ∈ S_C, x ∈ e
        · have hm : e ∈ edgeUnion (R₁ :: R₂ :: R_rest) := hR_cov.symm ▸ ⟨heG, hC⟩
          rcases Set.mem_iUnion₂.mp hm with ⟨R, hRm, heR⟩
          rcases List.mem_cons.mp hRm with rfl | hRm2
          · exact ⟨M₁, Or.inl rfl, hM1_e ▸ Or.inr heR⟩
          · rcases List.mem_cons.mp hRm2 with rfl | hRr
            · exact ⟨M₂, Or.inr (Or.inl rfl), hM2_e ▸ Or.inr heR⟩
            · exact ⟨R, Or.inr (Or.inr (Or.inr hRr)), heR⟩
        · induction e using Sym2.ind with | _ a b =>
          have ha : a ∉ S_C := fun h => hC ⟨a, h, by simp⟩
          have hb : b ∉ S_C := fun h => hC ⟨b, h, by simp⟩
          have he' : s(⟨a, ha⟩, ⟨b, hb⟩) ∈ edgeUnion L' := hL'.2.symm ▸ heG
          rw [hunion_L'] at he'
          rcases he' with hQ | hRest
          · rw [← hunion12] at hQ
            rcases hQ with h1 | h2
            · exact ⟨M₁, Or.inl rfl, hM1_e ▸ Or.inl (hQ₁o_e ▸ by rw [liftInduce_edgeSet]; exact ⟨_, h1, rfl⟩)⟩
            · exact ⟨M₂, Or.inr (Or.inl rfl), hM2_e ▸ Or.inl (by rw [liftInduce_edgeSet]; exact ⟨_, h2, rfl⟩)⟩
          · rcases Set.mem_iUnion₂.mp hRest with ⟨P', hP'm, heP'⟩
            exact ⟨liftInduce P', Or.inr (Or.inr (Or.inl ⟨P', hP'm, rfl⟩)),
              by rw [liftInduce_edgeSet]; exact ⟨_, heP', rfl⟩⟩
    · simp only [List.length_cons, List.length_append, L_lift, List.length_map]; omega

/- ### Reusable `Fin k` Attachment Template Engine (Kernel-Decided, Zero `native_decide`) -/

private lemma pairwiseEdgeDisj_of_list_disj {V : Type*} [DecidableEq V] {M : SimpleGraph V}
    {L : List (PathPiece M)}
    (h : L.Pairwise (fun P Q => ∀ e ∈ P.walk.edges, e ∉ Q.walk.edges)) :
    PairwiseEdgeDisj L :=
  h.imp (fun {_ _} hPQ => Set.disjoint_left.mpr (fun e h1 h2 =>
    hPQ e ((Walk.mem_edges_toSubgraph _).mp h1) ((Walk.mem_edges_toSubgraph _).mp h2)))

private lemma edgeUnion_eq_of_forall_adj {k : ℕ} {M : SimpleGraph (Fin k)}
    {L : List (PathPiece M)}
    (hcov : ∀ a b : Fin k, M.Adj a b → ∃ P ∈ L, s(a, b) ∈ P.walk.edges) :
    edgeUnion L = M.edgeSet := by
  ext e; induction e using Sym2.ind with | _ a b =>
  constructor
  · intro h; rcases Set.mem_iUnion₂.mp h with ⟨P, _, hPe⟩
    exact P.walk.toSubgraph.edgeSet_subset hPe
  · intro hab
    obtain ⟨P, hPL, hPe⟩ := hcov a b hab
    exact Set.mem_iUnion₂.mpr ⟨P, hPL, (Walk.mem_edges_toSubgraph _).mpr hPe⟩

/-- Lift a `Fin k` attachment template decomposition into `G` along an injective graph hom `f : M →g G`. -/
private lemma lift_attach_template {k : ℕ} {M : SimpleGraph (Fin k)}
    {V : Type*} [DecidableEq V] {G : SimpleGraph V} {S_C : Set V} {v : V}
    (f : M →g G) (hf_inj : Function.Injective f)
    (hf_range : ∀ i : Fin k, f i ∈ S_C ∨ f i = v)
    (hf_edges : Sym2.map f '' M.edgeSet = {e ∈ G.edgeSet | ∃ x ∈ S_C, x ∈ e})
    {L_M : List (PathPiece M)} (hL_M : IsPathListDecomp M L_M) :
    let L_G := L_M.map (PathPiece.map f hf_inj)
    PairwiseEdgeDisj L_G ∧
    edgeUnion L_G = {e ∈ G.edgeSet | ∃ x ∈ S_C, x ∈ e} ∧
    (∀ R ∈ L_G, ∀ z ∈ R.walk.support, z ∈ S_C ∨ z = v) := by
  refine ⟨hL_M.1.map f hf_inj, ?_, ?_⟩
  · rw [edgeUnion_map, hL_M.2, hf_edges]
  · intro R hR z hz
    rcases List.mem_map.mp hR with ⟨P, _, rfl⟩
    simp only [PathPiece.map, Walk.support_map, List.mem_map] at hz
    rcases hz with ⟨i, _, rfl⟩
    exact hf_range i

/-- Template graph constructor from a symmetric irreflexive `Bool` matrix on `Fin k`. -/
private def mkFinGraph {k : ℕ} (adjB : Fin k → Fin k → Bool)
    (hsym : ∀ a b : Fin k, adjB a b = adjB b a)
    (hlo : ∀ a : Fin k, adjB a a = false) : SimpleGraph (Fin k) where
  Adj a b := adjB a b = true
  symm := ⟨fun a b h => by rw [hsym]; exact h⟩
  loopless := ⟨fun a h => by rw [hlo] at h; cases h⟩

private instance {k : ℕ} (adjB : Fin k → Fin k → Bool)
    (hsym : ∀ a b : Fin k, adjB a b = adjB b a)
    (hlo : ∀ a : Fin k, adjB a a = false) :
    DecidableRel (mkFinGraph adjB hsym hlo).Adj :=
  fun a b => inferInstanceAs (Decidable (adjB a b = true))

private def adjK3_1 (a b : Fin 4) : Bool :=
  a != b && ((a != 0 && b != 0) || (a == 0 && b == 1) || (a == 1 && b == 0))
private def gK3_1 : SimpleGraph (Fin 4) := mkFinGraph adjK3_1 (by decide) (by decide)
private instance : DecidableRel gK3_1.Adj := fun a b => inferInstanceAs (Decidable (adjK3_1 a b = true))

private def adjK5_1 (a b : Fin 6) : Bool :=
  a != b && ((a != 0 && b != 0) || (a == 0 && b == 1) || (a == 1 && b == 0))
private def gK5_1 : SimpleGraph (Fin 6) := mkFinGraph adjK5_1 (by decide) (by decide)
private instance : DecidableRel gK5_1.Adj := fun a b => inferInstanceAs (Decidable (adjK5_1 a b = true))

private def isK5meEdge (a b : Fin 6) : Bool :=
  a != b && a != 0 && b != 0 && !((a == 4 && b == 5) || (a == 5 && b == 4))

private def adjK5me_1e (a b : Fin 6) : Bool :=
  isK5meEdge a b || (a == 0 && b == 1) || (a == 1 && b == 0)
private def gK5me_1e : SimpleGraph (Fin 6) := mkFinGraph adjK5me_1e (by decide) (by decide)
private instance : DecidableRel gK5me_1e.Adj := fun a b => inferInstanceAs (Decidable (adjK5me_1e a b = true))

private def adjK5me_1o (a b : Fin 6) : Bool :=
  isK5meEdge a b || (a == 0 && b == 4) || (a == 4 && b == 0)
private def gK5me_1o : SimpleGraph (Fin 6) := mkFinGraph adjK5me_1o (by decide) (by decide)
private instance : DecidableRel gK5me_1o.Adj := fun a b => inferInstanceAs (Decidable (adjK5me_1o a b = true))

private def adjK5me_2o (a b : Fin 6) : Bool :=
  isK5meEdge a b || (a == 0 && (b == 4 || b == 5)) || ((a == 4 || a == 5) && b == 0)
private def gK5me_2o : SimpleGraph (Fin 6) := mkFinGraph adjK5me_2o (by decide) (by decide)
private instance : DecidableRel gK5me_2o.Adj := fun a b => inferInstanceAs (Decidable (adjK5me_2o a b = true))

private def adjK5me_2m (a b : Fin 6) : Bool :=
  isK5meEdge a b || (a == 0 && (b == 4 || b == 3)) || ((a == 4 || a == 3) && b == 0)
private def gK5me_2m : SimpleGraph (Fin 6) := mkFinGraph adjK5me_2m (by decide) (by decide)
private instance : DecidableRel gK5me_2m.Adj := fun a b => inferInstanceAs (Decidable (adjK5me_2m a b = true))

private def adjK5me_3 (a b : Fin 6) : Bool :=
  isK5meEdge a b || (a == 0 && (b == 1 || b == 4 || b == 5)) || ((a == 1 || a == 4 || a == 5) && b == 0)
private def gK5me_3 : SimpleGraph (Fin 6) := mkFinGraph adjK5me_3 (by decide) (by decide)
private instance : DecidableRel gK5me_3.Adj := fun a b => inferInstanceAs (Decidable (adjK5me_3 a b = true))

private lemma decomp_gK3_1 :
    ∃ (R₁ : PathPiece gK3_1) (R₂ : PathPiece gK3_1),
      IsPathListDecomp gK3_1 [R₁, R₂] ∧ R₁.fst = 0 := by
  let R₁ : PathPiece gK3_1 := ⟨0, 3,
    Walk.cons (by decide : gK3_1.Adj 0 1) (Walk.cons (by decide : gK3_1.Adj 1 2)
      (Walk.cons (by decide : gK3_1.Adj 2 3) Walk.nil)),
    Walk.IsPath.mk' (by decide), by decide⟩
  let R₂ : PathPiece gK3_1 := ⟨1, 3,
    Walk.cons (by decide : gK3_1.Adj 1 3) Walk.nil,
    Walk.IsPath.mk' (by decide), by decide⟩
  exact ⟨R₁, R₂, ⟨pairwiseEdgeDisj_of_list_disj (by decide), edgeUnion_eq_of_forall_adj (by decide)⟩, rfl⟩

private lemma decomp_gK5_1 :
    ∃ (R₁ R₂ R₃ : PathPiece gK5_1),
      IsPathListDecomp gK5_1 [R₁, R₂, R₃] ∧ R₁.fst = 0 := by
  let R₁ : PathPiece gK5_1 := ⟨0, 5,
    Walk.cons (by decide : gK5_1.Adj 0 1) (Walk.cons (by decide : gK5_1.Adj 1 2)
      (Walk.cons (by decide : gK5_1.Adj 2 3) (Walk.cons (by decide : gK5_1.Adj 3 4)
        (Walk.cons (by decide : gK5_1.Adj 4 5) Walk.nil)))),
    Walk.IsPath.mk' (by decide), by decide⟩
  let R₂ : PathPiece gK5_1 := ⟨2, 5,
    Walk.cons (by decide : gK5_1.Adj 2 4) (Walk.cons (by decide : gK5_1.Adj 4 1)
      (Walk.cons (by decide : gK5_1.Adj 1 3) (Walk.cons (by decide : gK5_1.Adj 3 5) Walk.nil))),
    Walk.IsPath.mk' (by decide), by decide⟩
  let R₃ : PathPiece gK5_1 := ⟨1, 2,
    Walk.cons (by decide : gK5_1.Adj 1 5) (Walk.cons (by decide : gK5_1.Adj 5 2) Walk.nil),
    Walk.IsPath.mk' (by decide), by decide⟩
  exact ⟨R₁, R₂, R₃, ⟨pairwiseEdgeDisj_of_list_disj (by decide), edgeUnion_eq_of_forall_adj (by decide)⟩, rfl⟩

private lemma decomp_gK5me_1e :
    ∃ (R₁ R₂ R₃ : PathPiece gK5me_1e),
      IsPathListDecomp gK5me_1e [R₁, R₂, R₃] ∧ R₁.fst = 0 := by
  -- [[0, 1, 4, 2, 5, 3], [5, 1, 2, 3, 4], [1, 3]]
  let R₁ : PathPiece gK5me_1e := ⟨0, 3,
    Walk.cons (by decide : gK5me_1e.Adj 0 1) (Walk.cons (by decide : gK5me_1e.Adj 1 4)
      (Walk.cons (by decide : gK5me_1e.Adj 4 2) (Walk.cons (by decide : gK5me_1e.Adj 2 5)
        (Walk.cons (by decide : gK5me_1e.Adj 5 3) Walk.nil)))),
    Walk.IsPath.mk' (by decide), by decide⟩
  let R₂ : PathPiece gK5me_1e := ⟨5, 4,
    Walk.cons (by decide : gK5me_1e.Adj 5 1) (Walk.cons (by decide : gK5me_1e.Adj 1 2)
      (Walk.cons (by decide : gK5me_1e.Adj 2 3) (Walk.cons (by decide : gK5me_1e.Adj 3 4) Walk.nil))),
    Walk.IsPath.mk' (by decide), by decide⟩
  let R₃ : PathPiece gK5me_1e := ⟨1, 3,
    Walk.cons (by decide : gK5me_1e.Adj 1 3) Walk.nil,
    Walk.IsPath.mk' (by decide), by decide⟩
  exact ⟨R₁, R₂, R₃, ⟨pairwiseEdgeDisj_of_list_disj (by decide), edgeUnion_eq_of_forall_adj (by decide)⟩, rfl⟩

private lemma decomp_gK5me_1o :
    ∃ (R₁ R₂ R₃ : PathPiece gK5me_1o),
      IsPathListDecomp gK5me_1o [R₁, R₂, R₃] ∧ R₁.fst = 0 := by
  -- [[0, 4, 1, 2, 5, 3], [5, 1, 3, 4, 2], [2, 3]]
  let R₁ : PathPiece gK5me_1o := ⟨0, 3,
    Walk.cons (by decide : gK5me_1o.Adj 0 4) (Walk.cons (by decide : gK5me_1o.Adj 4 1)
      (Walk.cons (by decide : gK5me_1o.Adj 1 2) (Walk.cons (by decide : gK5me_1o.Adj 2 5)
        (Walk.cons (by decide : gK5me_1o.Adj 5 3) Walk.nil)))),
    Walk.IsPath.mk' (by decide), by decide⟩
  let R₂ : PathPiece gK5me_1o := ⟨5, 2,
    Walk.cons (by decide : gK5me_1o.Adj 5 1) (Walk.cons (by decide : gK5me_1o.Adj 1 3)
      (Walk.cons (by decide : gK5me_1o.Adj 3 4) (Walk.cons (by decide : gK5me_1o.Adj 4 2) Walk.nil))),
    Walk.IsPath.mk' (by decide), by decide⟩
  let R₃ : PathPiece gK5me_1o := ⟨2, 3,
    Walk.cons (by decide : gK5me_1o.Adj 2 3) Walk.nil,
    Walk.IsPath.mk' (by decide), by decide⟩
  exact ⟨R₁, R₂, R₃, ⟨pairwiseEdgeDisj_of_list_disj (by decide), edgeUnion_eq_of_forall_adj (by decide)⟩, rfl⟩

private lemma decomp_gK5me_2o :
    ∃ (R₁ R₂ R₃ : PathPiece gK5me_2o),
      IsPathListDecomp gK5me_2o [R₁, R₂, R₃] ∧ R₁.fst = 0 ∧ R₂.fst = 0 := by
  -- [[0, 4, 1, 2, 3], [0, 5, 1, 3, 4, 2], [2, 5, 3]]
  let R₁ : PathPiece gK5me_2o := ⟨0, 3,
    Walk.cons (by decide : gK5me_2o.Adj 0 4) (Walk.cons (by decide : gK5me_2o.Adj 4 1)
      (Walk.cons (by decide : gK5me_2o.Adj 1 2) (Walk.cons (by decide : gK5me_2o.Adj 2 3) Walk.nil))),
    Walk.IsPath.mk' (by decide), by decide⟩
  let R₂ : PathPiece gK5me_2o := ⟨0, 2,
    Walk.cons (by decide : gK5me_2o.Adj 0 5) (Walk.cons (by decide : gK5me_2o.Adj 5 1)
      (Walk.cons (by decide : gK5me_2o.Adj 1 3) (Walk.cons (by decide : gK5me_2o.Adj 3 4)
        (Walk.cons (by decide : gK5me_2o.Adj 4 2) Walk.nil)))),
    Walk.IsPath.mk' (by decide), by decide⟩
  let R₃ : PathPiece gK5me_2o := ⟨2, 3,
    Walk.cons (by decide : gK5me_2o.Adj 2 5) (Walk.cons (by decide : gK5me_2o.Adj 5 3) Walk.nil),
    Walk.IsPath.mk' (by decide), by decide⟩
  exact ⟨R₁, R₂, R₃, ⟨pairwiseEdgeDisj_of_list_disj (by decide), edgeUnion_eq_of_forall_adj (by decide)⟩, rfl, rfl⟩

private lemma decomp_gK5me_2m :
    ∃ (R₁ R₂ R₃ : PathPiece gK5me_2m),
      IsPathListDecomp gK5me_2m [R₁, R₂, R₃] ∧ R₁.fst = 0 ∧ R₂.fst = 0 := by
  -- [[0, 4, 1, 2, 3], [0, 3, 5, 2], [5, 1, 3, 4, 2]]
  let R₁ : PathPiece gK5me_2m := ⟨0, 3,
    Walk.cons (by decide : gK5me_2m.Adj 0 4) (Walk.cons (by decide : gK5me_2m.Adj 4 1)
      (Walk.cons (by decide : gK5me_2m.Adj 1 2) (Walk.cons (by decide : gK5me_2m.Adj 2 3) Walk.nil))),
    Walk.IsPath.mk' (by decide), by decide⟩
  let R₂ : PathPiece gK5me_2m := ⟨0, 2,
    Walk.cons (by decide : gK5me_2m.Adj 0 3) (Walk.cons (by decide : gK5me_2m.Adj 3 5)
      (Walk.cons (by decide : gK5me_2m.Adj 5 2) Walk.nil)),
    Walk.IsPath.mk' (by decide), by decide⟩
  let R₃ : PathPiece gK5me_2m := ⟨5, 2,
    Walk.cons (by decide : gK5me_2m.Adj 5 1) (Walk.cons (by decide : gK5me_2m.Adj 1 3)
      (Walk.cons (by decide : gK5me_2m.Adj 3 4) (Walk.cons (by decide : gK5me_2m.Adj 4 2) Walk.nil))),
    Walk.IsPath.mk' (by decide), by decide⟩
  exact ⟨R₁, R₂, R₃, ⟨pairwiseEdgeDisj_of_list_disj (by decide), edgeUnion_eq_of_forall_adj (by decide)⟩, rfl, rfl⟩

private lemma decomp_gK5me_3 :
    ∃ (R₁ R₂ R₃ : PathPiece gK5me_3),
      IsPathListDecomp gK5me_3 [R₁, R₂, R₃] ∧ R₁.fst = 0 := by
  -- [[0, 1, 2, 3], [3, 1, 4, 0, 5, 2], [2, 4, 3, 5, 1]]
  let R₁ : PathPiece gK5me_3 := ⟨0, 3,
    Walk.cons (by decide : gK5me_3.Adj 0 1) (Walk.cons (by decide : gK5me_3.Adj 1 2)
      (Walk.cons (by decide : gK5me_3.Adj 2 3) Walk.nil)),
    Walk.IsPath.mk' (by decide), by decide⟩
  let R₂ : PathPiece gK5me_3 := ⟨3, 2,
    Walk.cons (by decide : gK5me_3.Adj 3 1) (Walk.cons (by decide : gK5me_3.Adj 1 4)
      (Walk.cons (by decide : gK5me_3.Adj 4 0) (Walk.cons (by decide : gK5me_3.Adj 0 5)
        (Walk.cons (by decide : gK5me_3.Adj 5 2) Walk.nil)))),
    Walk.IsPath.mk' (by decide), by decide⟩
  let R₃ : PathPiece gK5me_3 := ⟨2, 1,
    Walk.cons (by decide : gK5me_3.Adj 2 4) (Walk.cons (by decide : gK5me_3.Adj 4 3)
      (Walk.cons (by decide : gK5me_3.Adj 3 5) (Walk.cons (by decide : gK5me_3.Adj 5 1) Walk.nil))),
    Walk.IsPath.mk' (by decide), by decide⟩
  exact ⟨R₁, R₂, R₃, ⟨pairwiseEdgeDisj_of_list_disj (by decide), edgeUnion_eq_of_forall_adj (by decide)⟩, rfl⟩

/-- Helper: build an attachment hom `f : M →g G` with exact edge-set image `{e ∈ G.edgeSet | ∃ x ∈ S_C, x ∈ e}`
from an explicit vertex map `vals : Fin k → V` covering `{v} ∪ S_C`. -/
private lemma mkAttachHom {k : ℕ} [NeZero k] {M : SimpleGraph (Fin k)}
    {V : Type*} [DecidableEq V] {G : SimpleGraph V} {S_C : Set V} {v : V}
    (hsep : ∀ a b : V, G.Adj a b → a ∈ S_C → b ∉ S_C → b = v)
    (vals : Fin k → V) (hv0 : vals 0 = v)
    (hinj : Function.Injective vals)
    (hmemC : ∀ i : Fin k, i ≠ 0 → vals i ∈ S_C)
    (hsurjC : ∀ x ∈ S_C, ∃ i : Fin k, i ≠ 0 ∧ vals i = x)
    (hadj : ∀ i j : Fin k, M.Adj i j ↔ G.Adj (vals i) (vals j)) :
    ∃ f : M →g G, Function.Injective f ∧
      f 0 = v ∧
      (∀ i : Fin k, f i ∈ S_C ∨ f i = v) ∧
      Sym2.map f '' M.edgeSet = {e ∈ G.edgeSet | ∃ x ∈ S_C, x ∈ e} := by
  let f : M →g G := ⟨vals, fun h => (hadj _ _).mp h⟩
  refine ⟨f, hinj, hv0, fun i => by
    by_cases h : i = 0
    · exact Or.inr (by subst h; exact hv0)
    · exact Or.inl (hmemC i h), ?_⟩
  ext e; induction e using Sym2.ind with | _ a b =>
  simp only [Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨e₀, he₀, heq⟩
    induction e₀ using Sym2.ind with | _ i j =>
    simp only [Sym2.map_mk] at heq
    have hij : G.Adj (f i) (f j) := (hadj i j).mp he₀
    have hab : G.Adj a b := by
      rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hij; exact hij.symm
    have hne : i ≠ j := he₀.ne
    have hnotboth0 : i ≠ 0 ∨ j ≠ 0 := by by_contra h; push Not at h; exact hne (h.1.trans h.2.symm)
    refine ⟨hab, ?_⟩
    rcases hnotboth0 with hi | hj
    · exact ⟨f i, hmemC i hi, by rw [← heq]; simp⟩
    · exact ⟨f j, hmemC j hj, by rw [← heq]; simp⟩
  · rintro ⟨hab, x, hxC, hxe⟩
    simp only [Sym2.mem_iff] at hxe
    have hpre : ∀ p q : V, G.Adj p q → p ∈ S_C → ∃ i j : Fin k, M.Adj i j ∧ f i = p ∧ f j = q := by
      intro p q hpq hpC
      obtain ⟨i, hi0, hfi⟩ := hsurjC p hpC
      by_cases hqC : q ∈ S_C
      · obtain ⟨j, _, hfj⟩ := hsurjC q hqC
        exact ⟨i, j, (hadj i j).mpr (by rw [hfi, hfj]; exact hpq), hfi, hfj⟩
      · have hqv : q = v := hsep p q hpq hpC hqC
        exact ⟨i, 0, (hadj i 0).mpr (by rw [hfi, hv0, ← hqv]; exact hpq), hfi, hv0.trans hqv.symm⟩
    rcases hxe with hxa | hxb
    · obtain ⟨i, j, hij, hfi, hfj⟩ := hpre a b hab (hxa ▸ hxC)
      exact ⟨s(i, j), hij, by simp [Sym2.map_mk, hfi, hfj]⟩
    · obtain ⟨i, j, hij, hfi, hfj⟩ := hpre b a hab.symm (hxb ▸ hxC)
      exact ⟨s(i, j), hij, by simp [Sym2.map_mk, hfi, hfj, Sym2.eq_swap]⟩

/-- Helper: in any path decomposition `L` of `H`, an odd-degree vertex `x` is an endpoint of some `Q ∈ L`. -/
private lemma exists_end_of_odd_deg {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} [DecidableRel H.Adj]
    {L : List (PathPiece H)} (hL : IsPathListDecomp H L) {x : V} (hodd : Odd (H.degree x)) :
    ∃ Q ∈ L, x = Q.fst ∨ x = Q.snd := by
  have hpos : 0 < endCount L x :=
    Nat.lt_of_lt_of_le Nat.zero_lt_one (C1LocalPivot.one_le_endCount_of_odd_degree hL hodd)
  exact List.countP_pos_iff.mp hpos |> fun ⟨Q, hQL, hQ⟩ => ⟨Q, hQL, by simpa using hQ⟩

/-- Helper: given a 5-element `Fintype` and `a ≠ b`, extract the remaining 3 pairwise distinct elements. -/
private lemma extract_three_of_five {W : Type*} [Fintype W] [DecidableEq W]
    (h5 : Fintype.card W = 5) {a b : W} (hab : a ≠ b) :
    ∃ c d e : W, c ≠ d ∧ c ≠ e ∧ d ≠ e ∧
      c ≠ a ∧ c ≠ b ∧ d ≠ a ∧ d ≠ b ∧ e ≠ a ∧ e ≠ b ∧
      ∀ z : W, z = a ∨ z = b ∨ z = c ∨ z = d ∨ z = e := by
  have hcard : (Finset.univ \ ({a, b} : Finset W)).card = 3 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, h5, Finset.card_pair hab]
  obtain ⟨c, d, e, hcd, hce, hde, heq⟩ := Finset.card_eq_three.mp hcard
  have hc : c ∈ Finset.univ \ ({a, b} : Finset W) := by rw [heq]; simp
  have hd : d ∈ Finset.univ \ ({a, b} : Finset W) := by rw [heq]; simp
  have he : e ∈ Finset.univ \ ({a, b} : Finset W) := by rw [heq]; simp
  simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton, not_or] at hc hd he
  refine ⟨c, d, e, hcd, hce, hde, hc.1, hc.2, hd.1, hd.2, he.1, he.2, fun z => ?_⟩
  by_cases h1 : z = a; · exact Or.inl h1
  by_cases h2 : z = b; · exact Or.inr (Or.inl h2)
  have hm : z ∈ ({c, d, e} : Finset W) := by rw [← heq]; simp [h1, h2]
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm
  rcases hm with rfl | rfl | rfl <;> tauto

private lemma gK5me_1e_inner : ∀ i j : Fin 6, i ≠ 0 → j ≠ 0 → (gK5me_1e.Adj i j ↔ i ≠ j ∧ s(i, j) ≠ s((4 : Fin 6), 5)) := by decide
private lemma gK5me_1o_inner : ∀ i j : Fin 6, i ≠ 0 → j ≠ 0 → (gK5me_1o.Adj i j ↔ i ≠ j ∧ s(i, j) ≠ s((4 : Fin 6), 5)) := by decide
private lemma gK5me_2o_inner : ∀ i j : Fin 6, i ≠ 0 → j ≠ 0 → (gK5me_2o.Adj i j ↔ i ≠ j ∧ s(i, j) ≠ s((4 : Fin 6), 5)) := by decide
private lemma gK5me_2m_inner : ∀ i j : Fin 6, i ≠ 0 → j ≠ 0 → (gK5me_2m.Adj i j ↔ i ≠ j ∧ s(i, j) ≠ s((4 : Fin 6), 5)) := by decide
private lemma gK5me_3_inner : ∀ i j : Fin 6, i ≠ 0 → j ≠ 0 → (gK5me_3.Adj i j ↔ i ≠ j ∧ s(i, j) ≠ s((4 : Fin 6), 5)) := by decide

/-- Helper: build `mkAttachHom` for any `K₅ - e` attachment template `M` on `Fin 6` in < 5k heartbeats. -/
private lemma k5me_attach_template_lift {M : SimpleGraph (Fin 6)}
    {V : Type*} [DecidableEq V] {G : SimpleGraph V} {S_C : Set V} {v : V} (hv_notC : v ∉ S_C)
    (hsep : ∀ a b : V, G.Adj a b → a ∈ S_C → b ∉ S_C → b = v)
    (e₁ e₂ e₃ o₄ o₅ : S_C)
    (he12 : e₁ ≠ e₂) (he13 : e₁ ≠ e₃) (he23 : e₂ ≠ e₃)
    (he14 : e₁ ≠ o₄) (he15 : e₁ ≠ o₅) (he24 : e₂ ≠ o₄) (he25 : e₂ ≠ o₅)
    (he34 : e₃ ≠ o₄) (he35 : e₃ ≠ o₅) (ho45 : o₄ ≠ o₅)
    (hall : ∀ z : S_C, z = o₄ ∨ z = o₅ ∨ z = e₁ ∨ z = e₂ ∨ z = e₃)
    (hG_adj_o : ∀ a b : S_C, G.Adj a.1 b.1 ↔ a ≠ b ∧ s(a, b) ≠ s(o₄, o₅))
    (hM_inner : ∀ i j : Fin 6, i ≠ 0 → j ≠ 0 → (M.Adj i j ↔ i ≠ j ∧ s(i, j) ≠ s((4 : Fin 6), 5)))
    (hM_hub : ∀ j : Fin 6, j ≠ 0 → (M.Adj 0 j ↔ G.Adj v ((![v, e₁.1, e₂.1, e₃.1, o₄.1, o₅.1] : Fin 6 → V) j))) :
    ∃ f : M →g G, Function.Injective f ∧
      f 0 = v ∧
      (∀ i : Fin 6, f i ∈ S_C ∨ f i = v) ∧
      Sym2.map f '' M.edgeSet = {e ∈ G.edgeSet | ∃ x ∈ S_C, x ∈ e} := by
  let u : Fin 5 → S_C := ![e₁, e₂, e₃, o₄, o₅]
  have hu_inj : Function.Injective u := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [u] at hij ⊢ <;>
    first
    | exact absurd hij he12 | exact absurd hij.symm he12
    | exact absurd hij he13 | exact absurd hij.symm he13
    | exact absurd hij he23 | exact absurd hij.symm he23
    | exact absurd hij he14 | exact absurd hij.symm he14
    | exact absurd hij he15 | exact absurd hij.symm he15
    | exact absurd hij he24 | exact absurd hij.symm he24
    | exact absurd hij he25 | exact absurd hij.symm he25
    | exact absurd hij he34 | exact absurd hij.symm he34
    | exact absurd hij he35 | exact absurd hij.symm he35
    | exact absurd hij ho45 | exact absurd hij.symm ho45
  let vals : Fin 6 → V := ![v, e₁.1, e₂.1, e₃.1, o₄.1, o₅.1]
  have hvals_succ : ∀ i : Fin 5, vals i.succ = (u i).1 := fun i => by fin_cases i <;> rfl
  have hinj : Function.Injective vals := by
    intro i j hij
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero => rfl
      | succ j' =>
        rw [hvals_succ] at hij
        have h0 : v = (u j').1 := hij
        exact absurd (h0 ▸ (u j').2) hv_notC
    | succ i' =>
      cases j using Fin.cases with
      | zero =>
        rw [hvals_succ] at hij
        have h0 : (u i').1 = v := hij
        exact absurd (h0 ▸ (u i').2) hv_notC
      | succ j' =>
        rw [hvals_succ, hvals_succ] at hij
        exact congrArg Fin.succ (hu_inj (Subtype.ext hij))
  have hmemC : ∀ i : Fin 6, i ≠ 0 → vals i ∈ S_C := fun i hi => by
    cases i using Fin.cases with
    | zero => exact absurd rfl hi
    | succ i' => rw [hvals_succ]; exact (u i').2
  have hsurjC : ∀ x ∈ S_C, ∃ i : Fin 6, i ≠ 0 ∧ vals i = x := fun x hx => by
    rcases hall ⟨x, hx⟩ with h | h | h | h | h
    · exact ⟨4, by decide, congrArg Subtype.val h.symm⟩
    · exact ⟨5, by decide, congrArg Subtype.val h.symm⟩
    · exact ⟨1, by decide, congrArg Subtype.val h.symm⟩
    · exact ⟨2, by decide, congrArg Subtype.val h.symm⟩
    · exact ⟨3, by decide, congrArg Subtype.val h.symm⟩
  refine mkAttachHom hsep vals rfl hinj hmemC hsurjC (fun i j => ?_)
  cases i using Fin.cases with
  | zero =>
    cases j using Fin.cases with
    | zero => simp [vals]
    | succ j' => exact hM_hub j'.succ (Fin.succ_ne_zero j')
  | succ i' =>
    cases j using Fin.cases with
    | zero =>
      rw [M.adj_comm, G.adj_comm]
      exact hM_hub i'.succ (Fin.succ_ne_zero i')
    | succ j' =>
      rw [hM_inner i'.succ j'.succ (Fin.succ_ne_zero i') (Fin.succ_ne_zero j'),
        hvals_succ, hvals_succ, hG_adj_o]
      have hne_iff : i'.succ ≠ j'.succ ↔ u i' ≠ u j' :=
        ⟨fun h heq => h (congrArg Fin.succ (hu_inj heq)), fun h heq => h (congrArg u (Fin.succ_injective _ heq))⟩
      have hpair_iff : s(i'.succ, j'.succ) ≠ s((4 : Fin 6), 5) ↔ s(u i', u j') ≠ s(o₄, o₅) := by
        have h4 : (4 : Fin 6) = (3 : Fin 5).succ := rfl
        have h5 : (5 : Fin 6) = (4 : Fin 5).succ := rfl
        have hu4 : u 3 = o₄ := rfl
        have hu5 : u 4 = o₅ := rfl
        rw [h4, h5, ← hu4, ← hu5]
        constructor <;> intro h heq <;> apply h <;> rcases Sym2.eq_iff.mp heq with ⟨l, r⟩ | ⟨l, r⟩
        · rw [congrArg Fin.succ (hu_inj l), congrArg Fin.succ (hu_inj r)]
        · rw [congrArg Fin.succ (hu_inj l), congrArg Fin.succ (hu_inj r), Sym2.eq_swap]
        · rw [congrArg u (Fin.succ_injective _ l), congrArg u (Fin.succ_injective _ r)]
        · rw [congrArg u (Fin.succ_injective _ l), congrArg u (Fin.succ_injective _ r), Sym2.eq_swap]
      rw [hne_iff, hpair_iff]

open scoped Classical in
/-- Standalone dispatcher for the 7 non-empty attachment patterns of a `K₅ - e` component `S_C`. -/
private lemma k5me_attach_dispatch {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {S_C : Set V} {v : V} (hv_notC : v ∉ S_C)
    (hsep : ∀ a b : V, G.Adj a b → a ∈ S_C → b ∉ S_C → b = v)
    {L' : List (PathPiece (G.induce S_Cᶜ))} (hL' : IsPathListDecomp (G.induce S_Cᶜ) L')
    [DecidableRel (G.induce S_Cᶜ).Adj] [Fintype ↑(S_Cᶜ)]
    (hG'deg_v : (G.induce S_Cᶜ).degree ⟨v, hv_notC⟩ + ((G.neighborFinset v).filter (fun w => w ∈ S_C)).card = 6)
    (hfinish : ((G.neighborFinset v).filter (fun w => w ∈ S_C)).card ≤ 3 →
      ∀ L : List (PathPiece G), IsPathListDecomp G L → L.length = L'.length + 2 → SingleV6Goal G)
    (e₁ e₂ e₃ o₄ o₅ : S_C)
    (he12 : e₁ ≠ e₂) (he13 : e₁ ≠ e₃) (he23 : e₂ ≠ e₃)
    (he14 : e₁ ≠ o₄) (he15 : e₁ ≠ o₅) (he24 : e₂ ≠ o₄) (he25 : e₂ ≠ o₅)
    (he34 : e₃ ≠ o₄) (he35 : e₃ ≠ o₅) (ho45 : o₄ ≠ o₅)
    (hall : ∀ z : S_C, z = o₄ ∨ z = o₅ ∨ z = e₁ ∨ z = e₂ ∨ z = e₃)
    (hG_adj_o : ∀ a b : S_C, G.Adj a.1 b.1 ↔ a ≠ b ∧ s(a, b) ≠ s(o₄, o₅))
    (hn2 : ¬ G.Adj v e₂.1) (hn3 : ¬ G.Adj v e₃.1)
    (hsome : G.Adj v e₁.1 ∨ G.Adj v o₄.1 ∨ G.Adj v o₅.1) :
    SingleV6Goal G := by
  classical
  let G' := G.induce S_Cᶜ
  let v' : ↑(S_Cᶜ) := ⟨v, hv_notC⟩
  let N_C : Finset V := (G.neighborFinset v).filter (fun w => w ∈ S_C)
  have hNC_card : N_C.card = (if G.Adj v e₁.1 then 1 else 0) +
      (if G.Adj v o₄.1 then 1 else 0) + (if G.Adj v o₅.1 then 1 else 0) := by
    have hsub : N_C = (({e₁.1, o₄.1, o₅.1} : Finset V).filter (fun w => G.Adj v w)) := by
      ext w; simp only [N_C, Finset.mem_filter, mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hvw, hwC⟩
        refine ⟨?_, hvw⟩
        rcases hall ⟨w, hwC⟩ with h | h | h | h | h
        · exact Or.inr (Or.inl (congrArg Subtype.val h))
        · exact Or.inr (Or.inr (congrArg Subtype.val h))
        · exact Or.inl (congrArg Subtype.val h)
        · exact absurd (congrArg Subtype.val h ▸ hvw) hn2
        · exact absurd (congrArg Subtype.val h ▸ hvw) hn3
      · rintro ⟨rfl | rfl | rfl, hvw⟩
        · exact ⟨hvw, e₁.2⟩
        · exact ⟨hvw, o₄.2⟩
        · exact ⟨hvw, o₅.2⟩
    rw [hsub, Finset.filter_insert, Finset.filter_insert, Finset.filter_singleton]
    have h14' : e₁.1 ≠ o₄.1 := fun h => he14 (Subtype.ext h)
    have h15' : e₁.1 ≠ o₅.1 := fun h => he15 (Subtype.ext h)
    have h45' : o₄.1 ≠ o₅.1 := fun h => ho45 (Subtype.ext h)
    split_ifs <;> simp [h14', h15', h45']
  have hNC_le3 : N_C.card ≤ 3 := by rw [hNC_card]; split_ifs <;> omega
  have hG'deg_pos : ∃ u' : ↑(S_Cᶜ), G'.Adj v' u' := by
    have hpos : 0 < G'.degree v' := by change G'.degree v' + N_C.card = 6 at hG'deg_v; omega
    rw [← G'.card_neighborFinset_eq_degree] at hpos
    obtain ⟨u', hu'⟩ := Finset.card_pos.mp hpos
    exact ⟨u', (mem_neighborFinset G' v' u').mp hu'⟩
  have hEnd_of_odd : Odd (G'.degree v') → ∃ Q ∈ L', v' = Q.fst ∨ v' = Q.snd :=
    fun hodd => exists_end_of_odd_deg hL' hodd
  by_cases hve1 : G.Adj v e₁.1 <;> by_cases hvo4 : G.Adj v o₄.1 <;> by_cases hvo5 : G.Adj v o₅.1
  · -- `(1, 1, 1)` → `gK5me_3`!
    obtain ⟨f, hf_inj, hf0, hfr, hfe⟩ := k5me_attach_template_lift (M := gK5me_3) hv_notC hsep
      e₁ e₂ e₃ o₄ o₅ he12 he13 he23 he14 he15 he24 he25 he34 he35 ho45 hall hG_adj_o
      gK5me_3_inner (fun j hj => by fin_cases j <;> simp [gK5me_3, mkFinGraph, adjK5me_3, isK5meEdge, hve1, hvo4, hvo5, hn2, hn3] at hj ⊢)
    obtain ⟨R₁, R₂, R₃, hdecM, hR1_0⟩ := decomp_gK5me_3
    have hlift := lift_attach_template f hf_inj hfr hfe hdecM
    obtain ⟨L, hL, hlen⟩ := glue_one_end_at_v hv_notC hL'
      (hEnd_of_odd ⟨1, by simp [hve1, hvo4, hvo5] at hNC_card; change G'.degree v' + N_C.card = 6 at hG'deg_v; omega⟩)
      (PathPiece.map f hf_inj R₁) [PathPiece.map f hf_inj R₂, PathPiece.map f hf_inj R₃]
      (by simp [PathPiece.map, hR1_0, hf0]) hlift.2.2 hlift.1 hlift.2.1
    exact hfinish hNC_le3 L hL (by simpa using hlen)
  · -- `(1, 1, 0)` → `gK5me_2m`!
    obtain ⟨f, hf_inj, hf0, hfr, hfe⟩ := k5me_attach_template_lift (M := gK5me_2m) hv_notC hsep
      e₃ e₂ e₁ o₄ o₅ he23.symm he13.symm he12.symm he34 he35 he24 he25 he14 he15 ho45
      (fun z => by rcases hall z with h | h | h | h | h
                   · exact Or.inl h
                   · exact Or.inr (Or.inl h)
                   · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
                   · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
                   · exact Or.inr (Or.inr (Or.inl h))) hG_adj_o
      gK5me_2m_inner (fun j hj => by fin_cases j <;> simp [gK5me_2m, mkFinGraph, adjK5me_2m, isK5meEdge, hve1, hvo4, hvo5, hn2, hn3] at hj ⊢)
    obtain ⟨R₁, R₂, R₃, hdecM, hR1_0, hR2_0⟩ := decomp_gK5me_2m
    have hlift := lift_attach_template f hf_inj hfr hfe hdecM
    obtain ⟨L, hL, hlen⟩ := glue_two_ends_at_v hv_notC hG'deg_pos hL'
      (PathPiece.map f hf_inj R₁) (PathPiece.map f hf_inj R₂) [PathPiece.map f hf_inj R₃]
      (by simp [PathPiece.map, hR1_0, hf0]) (by simp [PathPiece.map, hR2_0, hf0])
      hlift.2.2 hlift.1 hlift.2.1
    exact hfinish hNC_le3 L hL (by simpa using hlen)
  · -- `(1, 0, 1)` → `gK5me_2m` (swap `o₄, o₅`)!
    obtain ⟨f, hf_inj, hf0, hfr, hfe⟩ := k5me_attach_template_lift (M := gK5me_2m) hv_notC hsep
      e₃ e₂ e₁ o₅ o₄ he23.symm he13.symm he12.symm he35 he34 he25 he24 he15 he14 ho45.symm
      (fun z => by rcases hall z with h | h | h | h | h
                   · exact Or.inr (Or.inl h)
                   · exact Or.inl h
                   · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
                   · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
                   · exact Or.inr (Or.inr (Or.inl h)))
      (fun a b => by rw [hG_adj_o, Sym2.eq_swap (a := o₄) (b := o₅)])
      gK5me_2m_inner (fun j hj => by fin_cases j <;> simp [gK5me_2m, mkFinGraph, adjK5me_2m, isK5meEdge, hve1, hvo4, hvo5, hn2, hn3] at hj ⊢)
    obtain ⟨R₁, R₂, R₃, hdecM, hR1_0, hR2_0⟩ := decomp_gK5me_2m
    have hlift := lift_attach_template f hf_inj hfr hfe hdecM
    obtain ⟨L, hL, hlen⟩ := glue_two_ends_at_v hv_notC hG'deg_pos hL'
      (PathPiece.map f hf_inj R₁) (PathPiece.map f hf_inj R₂) [PathPiece.map f hf_inj R₃]
      (by simp [PathPiece.map, hR1_0, hf0]) (by simp [PathPiece.map, hR2_0, hf0])
      hlift.2.2 hlift.1 hlift.2.1
    exact hfinish hNC_le3 L hL (by simpa using hlen)
  · -- `(1, 0, 0)` → `gK5me_1e`!
    obtain ⟨f, hf_inj, hf0, hfr, hfe⟩ := k5me_attach_template_lift (M := gK5me_1e) hv_notC hsep
      e₁ e₂ e₃ o₄ o₅ he12 he13 he23 he14 he15 he24 he25 he34 he35 ho45 hall hG_adj_o
      gK5me_1e_inner (fun j hj => by fin_cases j <;> simp [gK5me_1e, mkFinGraph, adjK5me_1e, isK5meEdge, hve1, hvo4, hvo5, hn2, hn3] at hj ⊢)
    obtain ⟨R₁, R₂, R₃, hdecM, hR1_0⟩ := decomp_gK5me_1e
    have hlift := lift_attach_template f hf_inj hfr hfe hdecM
    obtain ⟨L, hL, hlen⟩ := glue_one_end_at_v hv_notC hL'
      (hEnd_of_odd ⟨2, by simp [hve1, hvo4, hvo5] at hNC_card; change G'.degree v' + N_C.card = 6 at hG'deg_v; omega⟩)
      (PathPiece.map f hf_inj R₁) [PathPiece.map f hf_inj R₂, PathPiece.map f hf_inj R₃]
      (by simp [PathPiece.map, hR1_0, hf0]) hlift.2.2 hlift.1 hlift.2.1
    exact hfinish hNC_le3 L hL (by simpa using hlen)
  · -- `(0, 1, 1)` → `gK5me_2o`!
    obtain ⟨f, hf_inj, hf0, hfr, hfe⟩ := k5me_attach_template_lift (M := gK5me_2o) hv_notC hsep
      e₁ e₂ e₃ o₄ o₅ he12 he13 he23 he14 he15 he24 he25 he34 he35 ho45 hall hG_adj_o
      gK5me_2o_inner (fun j hj => by fin_cases j <;> simp [gK5me_2o, mkFinGraph, adjK5me_2o, isK5meEdge, hve1, hvo4, hvo5, hn2, hn3] at hj ⊢)
    obtain ⟨R₁, R₂, R₃, hdecM, hR1_0, hR2_0⟩ := decomp_gK5me_2o
    have hlift := lift_attach_template f hf_inj hfr hfe hdecM
    obtain ⟨L, hL, hlen⟩ := glue_two_ends_at_v hv_notC hG'deg_pos hL'
      (PathPiece.map f hf_inj R₁) (PathPiece.map f hf_inj R₂) [PathPiece.map f hf_inj R₃]
      (by simp [PathPiece.map, hR1_0, hf0]) (by simp [PathPiece.map, hR2_0, hf0])
      hlift.2.2 hlift.1 hlift.2.1
    exact hfinish hNC_le3 L hL (by simpa using hlen)
  · -- `(0, 1, 0)` → `gK5me_1o`!
    obtain ⟨f, hf_inj, hf0, hfr, hfe⟩ := k5me_attach_template_lift (M := gK5me_1o) hv_notC hsep
      e₁ e₂ e₃ o₄ o₅ he12 he13 he23 he14 he15 he24 he25 he34 he35 ho45 hall hG_adj_o
      gK5me_1o_inner (fun j hj => by fin_cases j <;> simp [gK5me_1o, mkFinGraph, adjK5me_1o, isK5meEdge, hve1, hvo4, hvo5, hn2, hn3] at hj ⊢)
    obtain ⟨R₁, R₂, R₃, hdecM, hR1_0⟩ := decomp_gK5me_1o
    have hlift := lift_attach_template f hf_inj hfr hfe hdecM
    obtain ⟨L, hL, hlen⟩ := glue_one_end_at_v hv_notC hL'
      (hEnd_of_odd ⟨2, by simp [hve1, hvo4, hvo5] at hNC_card; change G'.degree v' + N_C.card = 6 at hG'deg_v; omega⟩)
      (PathPiece.map f hf_inj R₁) [PathPiece.map f hf_inj R₂, PathPiece.map f hf_inj R₃]
      (by simp [PathPiece.map, hR1_0, hf0]) hlift.2.2 hlift.1 hlift.2.1
    exact hfinish hNC_le3 L hL (by simpa using hlen)
  · -- `(0, 0, 1)` → `gK5me_1o` (swap `o₄, o₅`)!
    obtain ⟨f, hf_inj, hf0, hfr, hfe⟩ := k5me_attach_template_lift (M := gK5me_1o) hv_notC hsep
      e₁ e₂ e₃ o₅ o₄ he12 he13 he23 he15 he14 he25 he24 he35 he34 ho45.symm
      (fun z => by rcases hall z with h | h | h | h | h
                   · exact Or.inr (Or.inl h)
                   · exact Or.inl h
                   · exact Or.inr (Or.inr (Or.inl h))
                   · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
                   · exact Or.inr (Or.inr (Or.inr (Or.inr h))))
      (fun a b => by rw [hG_adj_o, Sym2.eq_swap (a := o₄) (b := o₅)])
      gK5me_1o_inner (fun j hj => by fin_cases j <;> simp [gK5me_1o, mkFinGraph, adjK5me_1o, isK5meEdge, hve1, hvo4, hvo5, hn2, hn3] at hj ⊢)
    obtain ⟨R₁, R₂, R₃, hdecM, hR1_0⟩ := decomp_gK5me_1o
    have hlift := lift_attach_template f hf_inj hfr hfe hdecM
    obtain ⟨L, hL, hlen⟩ := glue_one_end_at_v hv_notC hL'
      (hEnd_of_odd ⟨2, by simp [hve1, hvo4, hvo5] at hNC_card; change G'.degree v' + N_C.card = 6 at hG'deg_v; omega⟩)
      (PathPiece.map f hf_inj R₁) [PathPiece.map f hf_inj R₂, PathPiece.map f hf_inj R₃]
      (by simp [PathPiece.map, hR1_0, hf0]) hlift.2.2 hlift.1 hlift.2.1
    exact hfinish hNC_le3 L hL (by simpa using hlen)
  · rcases hsome with h | h | h <;> contradiction

open scoped Classical in

/-- **Unconditional `exc_full`-Component Attachment Eliminator for Even-Order `|V_6| = 2` (`adjV6_of_exc_attach`):**
If `G` is a connected even-order graph with `G.degree v = 6`, `G.degree v₂ = 6`, and all other
vertices of degree `≤ 5`, and `H = deleteVertexEdges G v` has a connected component `c` whose
induced subgraph `C = H_of c` is a Bonamy–Perrett exception (`K₃`, `K₅`, or `K₅ - e`) with at most
one odd-in-`G` neighbor of `v`, then `G` satisfies `SingleV6Goal G`! -/
theorem adjV6_of_exc_attach {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {v v₂ : V}
    (hconn : G.Connected) (heven : Even (Fintype.card V))
    (hdv : G.degree v = 6) (hdv₂ : G.degree v₂ = 6)
    (hother_le5 : ∀ w : V, w ≠ v → w ≠ v₂ → G.degree w ≤ 5)
    (c : (deleteVertexEdges G v).ConnectedComponent)
    (hexc : IsBPException ((deleteVertexEdges G v).induce {x : V | (deleteVertexEdges G v).connectedComponentMk x = c}))
    (hodd_le1 : ((G.neighborFinset v).filter
      (fun w => (deleteVertexEdges G v).connectedComponentMk w = c ∧ Odd (G.degree w))).card ≤ 1) :
    SingleV6Goal G := by
  classical
  let H := deleteVertexEdges G v
  let S_C : Set V := {x : V | H.connectedComponentMk x = c}
  let C := H.induce S_C
  change ((G.neighborFinset v).filter (fun w => H.connectedComponentMk w = c ∧ Odd (G.degree w))).card ≤ 1 at hodd_le1
  have hC_card35 : Fintype.card S_C = 3 ∨ Fintype.card S_C = 5 := card_of_isBPException hexc
  -- `v ∉ S_C` because `v` is isolated in `H`, whereas `|S_C| ∈ {3, 5}`!
  have hv_notC : v ∉ S_C := by
    intro hvC
    have hpos_er : 0 < (Finset.univ.erase (⟨v, hvC⟩ : S_C)).card := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
      rcases hC_card35 with h | h <;> rw [h] <;> omega
    obtain ⟨x, hx_er⟩ := Finset.card_pos.mp hpos_er
    have hx_ne : v ≠ x.1 := fun h => (Finset.mem_erase.mp hx_er).1 (Subtype.ext h.symm)
    have hreach : H.Reachable v x.1 := ConnectedComponent.exact (hvC.trans x.2.symm)
    obtain ⟨w⟩ := hreach
    have hstep : ∀ {a b : V} (p : H.Walk a b), a = v → a ≠ b → False := by
      intro a b p; cases p with
      | nil => intro _ hne; exact hne rfl
      | @cons _ y _ hay _ => intro hav _; exact (deleteVertexEdges_adj.mp hay).2.1 hav
    exact hstep w rfl hx_ne
  -- Every `G`-edge leaving `S_C` hits `v`!
  have hsep : ∀ a b : V, G.Adj a b → a ∈ S_C → b ∉ S_C → b = v := by
    intro a b hab haC hbC
    by_contra hbv
    have hav : a ≠ v := fun h => hv_notC (h ▸ haC)
    have habH : H.Adj a b := deleteVertexEdges_adj.mpr ⟨hab, hav, hbv⟩
    exact hbC ((ConnectedComponent.sound habH.reachable).symm.trans haC)
  -- `S_C` contains at least one neighbor of `v` in `G` (since `G` is connected and `S_C` is nonempty)!
  have hC_ne : Nonempty S_C := Fintype.card_pos_iff.mp (by omega)
  let N_C : Finset V := (G.neighborFinset v).filter (fun w => w ∈ S_C)
  have hNC_ne : N_C.Nonempty := by
    obtain ⟨x₀⟩ := hC_ne
    obtain ⟨p⟩ := hconn x₀.1 v
    have hfirst : ∀ {a b : V} (w : G.Walk a b), a ∈ S_C → b ∉ S_C →
        ∃ z ∈ S_C, G.Adj v z := by
      intro a b w; induction w with
      | nil => intro ha hb; exact absurd ha hb
      | @cons s1 s2 _ hs12 r ih =>
        intro hs1 hb
        by_cases hs2 : s2 ∈ S_C
        · exact ih hs2 hb
        · have h2v : s2 = v := hsep s1 s2 hs12 hs1 hs2
          exact ⟨s1, hs1, h2v ▸ hs12.symm⟩
    obtain ⟨z, hzC, hvz⟩ := hfirst p x₀.2 hv_notC
    exact ⟨z, Finset.mem_filter.mpr ⟨(mem_neighborFinset G v z).mpr hvz, hzC⟩⟩
  -- `G' := G.induce S_Cᶜ` is connected with `|V(G')| = n - |S_C|` and `Δ(G') ≤ 5`!
  let G' := G.induce S_Cᶜ
  let v' : ↑(S_Cᶜ) := ⟨v, hv_notC⟩
  have hG'conn : G'.Connected := by
    refine @SimpleGraph.Connected.mk _ _ ?_ ⟨v'⟩
    have hreach_v : ∀ x : ↑(S_Cᶜ), G'.Reachable x v' := by
      intro x
      obtain ⟨p⟩ := hconn x.1 v
      have hrec : ∀ {a b : V} (w : G.Walk a b), b = v → (ha : a ∉ S_C) → G'.Reachable ⟨a, ha⟩ v' := by
        intro a b w; induction w with
        | @nil u =>
          intro huv hu
          exact (show (⟨u, hu⟩ : ↑(S_Cᶜ)) = v' from Subtype.ext huv) ▸ SimpleGraph.Reachable.refl _
        | @cons s1 s2 _ hs12 r ih =>
          intro hbv hs1
          by_cases hs2 : s2 ∈ S_C
          · have h1v : s1 = v := hsep s2 s1 hs12.symm hs2 hs1
            exact (show (⟨s1, hs1⟩ : ↑(S_Cᶜ)) = v' from Subtype.ext h1v) ▸ SimpleGraph.Reachable.refl _
          · exact (show G'.Adj ⟨s1, hs1⟩ ⟨s2, hs2⟩ from hs12).reachable.trans (ih hbv hs2)
      exact hrec p rfl x.2
    intro a b; exact (hreach_v a).trans (hreach_v b).symm
  have hG'deg_v : G'.degree v' + N_C.card = 6 := by
    have hdisj : Disjoint ((G'.neighborFinset v').image Subtype.val) N_C := by
      rw [Finset.disjoint_left]; intro z h1 h2
      rcases Finset.mem_image.mp h1 with ⟨w, _, rfl⟩
      exact w.2 (Finset.mem_filter.mp h2).2
    have hunion : (G'.neighborFinset v').image Subtype.val ∪ N_C = G.neighborFinset v := by
      ext z; simp only [Finset.mem_union, Finset.mem_image, mem_neighborFinset, N_C, Finset.mem_filter, Subtype.exists]
      constructor
      · rintro (⟨w, _, hvw, rfl⟩ | ⟨hvz, _⟩); exact hvw; exact hvz
      · intro hvz
        by_cases hz : z ∈ S_C
        · exact Or.inr ⟨hvz, hz⟩
        · exact Or.inl ⟨z, hz, hvz, rfl⟩
    have hc := congrArg Finset.card hunion
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ Subtype.val_injective,
      G'.card_neighborFinset_eq_degree, G.card_neighborFinset_eq_degree, hdv] at hc
    exact hc
  have hG'deg_le : ∀ x : ↑(S_Cᶜ), G'.degree x ≤ G.degree x.1 := by
    intro x
    have hsub : (G'.neighborFinset x).image Subtype.val ⊆ G.neighborFinset x.1 := by
      intro z hz; rcases Finset.mem_image.mp hz with ⟨w, hw, rfl⟩
      exact (mem_neighborFinset G x.1 w.1).mpr ((mem_neighborFinset G' x w).mp hw)
    have hle := Finset.card_le_card hsub
    rwa [Finset.card_image_of_injective _ Subtype.val_injective, G'.card_neighborFinset_eq_degree,
      G.card_neighborFinset_eq_degree] at hle
  have hG'6 : MaxDeg6AtMostOneV6 G' := by
    refine ⟨fun x => ?_, fun a b ha6 hb6 => ?_⟩
    · by_cases hxv : x = v'
      · subst hxv; have hpos := Finset.card_pos.mpr hNC_ne; omega
      · by_cases hxv2 : x.1 = v₂
        · have := hG'deg_le x; rw [hxv2, hdv₂] at this; exact this
        · exact (hG'deg_le x).trans (by have := hother_le5 x.1 (fun h => hxv (Subtype.ext h)) hxv2; omega)
    · have ha_ne_v : a.1 ≠ v := fun h => by
        have hav : a = v' := Subtype.ext h
        rw [hav] at ha6; have hpos := Finset.card_pos.mpr hNC_ne; omega
      have hb_ne_v : b.1 ≠ v := fun h => by
        have hbv : b = v' := Subtype.ext h
        rw [hbv] at hb6; have hpos := Finset.card_pos.mpr hNC_ne; omega
      have ha_eq : a.1 = v₂ := by
        by_contra hne
        have := hG'deg_le a; have := hother_le5 a.1 ha_ne_v hne; omega
      have hb_eq : b.1 = v₂ := by
        by_contra hne
        have := hG'deg_le b; have := hother_le5 b.1 hb_ne_v hne; omega
      exact Subtype.ext (ha_eq.trans hb_eq.symm)
  have hG'card : Fintype.card ↑(S_Cᶜ) + Fintype.card S_C = Fintype.card V := by
    have h1 : Fintype.card ↑(S_Cᶜ) = Fintype.card V - Fintype.card S_C :=
      Fintype.card_subtype_compl (· ∈ S_C)
    have h2 : Fintype.card S_C ≤ Fintype.card V := Fintype.card_subtype_le (· ∈ S_C)
    omega
  obtain ⟨L', hL', hL'_len, _⟩ := singleV6Goal_uncond G' hG'conn hG'6
  have hC_deg_G : ∀ z : S_C, G.degree z.1 = C.degree z + (if G.Adj v z.1 then 1 else 0) := by
    intro z
    have h1 : C.degree z = H.degree z.1 := degree_induce_component c z
    rw [h1]
    have hzv : z.1 ≠ v := fun h => hv_notC (h ▸ z.2)
    by_cases hadj : G.Adj v z.1
    · rw [if_pos hadj]
      have hd := deleteVertexEdges_degree_adj G hadj
      change H.degree z.1 + 1 = G.degree z.1 at hd; omega
    · rw [if_neg hadj]
      have hd := deleteVertexEdges_degree_not_adj G hzv hadj
      change H.degree z.1 = G.degree z.1 at hd; omega
  have hfinish5 : Fintype.card S_C = 5 → N_C.card ≤ 3 →
      ∀ L : List (PathPiece G), IsPathListDecomp G L → L.length = L'.length + 2 → SingleV6Goal G := by
    intro h5 _ L hL hlen
    have hle : L.length ≤ Fintype.card V / 2 := by
      rcases heven with ⟨m, hm⟩
      omega
    exact ⟨L, hL, hle.trans (by omega), fun _ => hle⟩
  have hEnd_of_odd_d : Odd (G'.degree v') → ∃ Q ∈ L', v' = Q.fst ∨ v' = Q.snd :=
    fun hodd => exists_end_of_odd_deg hL' hodd
  rcases hexc with hK3 | hK5 | hK5e
  · -- **Case 1: `C ≅ K₃`!**
    have hNC_sub : N_C ⊆ (G.neighborFinset v).filter (fun w => H.connectedComponentMk w = c ∧ Odd (G.degree w)) := by
      intro w hw; simp only [N_C, Finset.mem_filter] at hw ⊢
      refine ⟨hw.1, hw.2, ?_⟩
      have hd2 := (degree_ge_of_isBPException (Or.inl hK3) ⟨w, hw.2⟩).1 hK3
      have hG := hC_deg_G ⟨w, hw.2⟩
      rw [hd2, if_pos ((mem_neighborFinset G v w).mp hw.1)] at hG
      exact ⟨1, by omega⟩
    have hNC1 : N_C.card = 1 := by
      have h1 := Finset.card_le_card hNC_sub
      have hpos := Finset.card_pos.mpr hNC_ne
      omega
    obtain ⟨w₁, hw₁_eq⟩ := Finset.card_eq_one.mp hNC1
    have hw₁_m : w₁ ∈ N_C := by rw [hw₁_eq]; simp
    have hw₁C : w₁ ∈ S_C := (Finset.mem_filter.mp hw₁_m).2
    have hvw₁ : G.Adj v w₁ := (mem_neighborFinset G v w₁).mp (Finset.mem_filter.mp hw₁_m).1
    have hcard_er : (Finset.univ.erase (⟨w₁, hw₁C⟩ : S_C)).card = 2 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hK3.1]
    obtain ⟨w₂, w₃, hw23, her_eq⟩ := Finset.card_eq_two.mp hcard_er
    have hw2_m : w₂ ∈ Finset.univ.erase (⟨w₁, hw₁C⟩ : S_C) := by rw [her_eq]; simp
    have hw3_m : w₃ ∈ Finset.univ.erase (⟨w₁, hw₁C⟩ : S_C) := by rw [her_eq]; simp
    have hw2_ne : w₂ ≠ ⟨w₁, hw₁C⟩ := (Finset.mem_erase.mp hw2_m).1
    have hw3_ne : w₃ ≠ ⟨w₁, hw₁C⟩ := (Finset.mem_erase.mp hw3_m).1
    have hallC : ∀ z : S_C, z = ⟨w₁, hw₁C⟩ ∨ z = w₂ ∨ z = w₃ := fun z => by
      by_cases h : z = ⟨w₁, hw₁C⟩; · exact Or.inl h
      have hm : z ∈ ({w₂, w₃} : Finset S_C) := by rw [← her_eq]; simp [h]
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm; exact Or.inr hm
    have hv_only_w1 : ∀ z : S_C, G.Adj v z.1 ↔ z = ⟨w₁, hw₁C⟩ := fun z => by
      constructor
      · intro hvz
        have hm : z.1 ∈ ({w₁} : Finset V) := hw₁_eq ▸ Finset.mem_filter.mpr ⟨(mem_neighborFinset G v z.1).mpr hvz, z.2⟩
        exact Subtype.ext (Finset.mem_singleton.mp hm)
      · rintro rfl; exact hvw₁
    let vals : Fin 4 → V := ![v, w₁, w₂.1, w₃.1]
    have hinj : Function.Injective vals := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp [vals] at hij ⊢
      · exact absurd hij.symm (fun h => hv_notC (h ▸ hw₁C))
      · exact absurd hij.symm (fun h => hv_notC (h ▸ w₂.2))
      · exact absurd hij.symm (fun h => hv_notC (h ▸ w₃.2))
      · exact absurd hij (fun h => hv_notC (h ▸ hw₁C))
      · exact absurd (Subtype.ext hij.symm) hw2_ne
      · exact absurd (Subtype.ext hij.symm) hw3_ne
      · exact absurd hij (fun h => hv_notC (h ▸ w₂.2))
      · exact absurd (Subtype.ext hij) hw2_ne
      · exact absurd (Subtype.ext hij) hw23
      · exact absurd hij (fun h => hv_notC (h ▸ w₃.2))
      · exact absurd (Subtype.ext hij) hw3_ne
      · exact absurd (Subtype.ext hij.symm) hw23
    have hC_adj_G : ∀ a b : S_C, G.Adj a.1 b.1 ↔ a ≠ b := fun a b => by
      constructor
      · intro h heq; subst heq; exact G.loopless.irrefl _ h
      · intro hne; exact (deleteVertexEdges_adj.mp (hK3.2 a b hne)).1
    obtain ⟨f, hf_inj, hf0, hfr, hfe⟩ := mkAttachHom (M := gK3_1) hsep vals rfl hinj
      (fun i hi => by fin_cases i <;> simp [vals, hw₁C, w₂.2, w₃.2] at hi ⊢)
      (fun x hx => by
        rcases hallC ⟨x, hx⟩ with h | h | h
        · exact ⟨1, by decide, congrArg Subtype.val h.symm⟩
        · exact ⟨2, by decide, congrArg Subtype.val h.symm⟩
        · exact ⟨3, by decide, congrArg Subtype.val h.symm⟩)
      (fun i j => by
        have hw12 : G.Adj w₁ w₂.1 := (hC_adj_G ⟨w₁, hw₁C⟩ w₂).mpr hw2_ne.symm
        have hw13 : G.Adj w₁ w₃.1 := (hC_adj_G ⟨w₁, hw₁C⟩ w₃).mpr hw3_ne.symm
        have hw23a : G.Adj w₂.1 w₃.1 := (hC_adj_G w₂ w₃).mpr hw23
        have hvn2 : ¬ G.Adj v w₂.1 := fun h => hw2_ne ((hv_only_w1 w₂).mp h)
        have hvn3 : ¬ G.Adj v w₃.1 := fun h => hw3_ne ((hv_only_w1 w₃).mp h)
        fin_cases i <;> fin_cases j <;>
        simp [vals, gK3_1, mkFinGraph, adjK3_1, hvw₁, hvn2, hvn3, hw12, hw13, hw23a,
          hvw₁.symm, hw12.symm, hw13.symm, hw23a.symm, G.adj_comm])
    obtain ⟨R₁, R₂, hdecM, hR1_0⟩ := decomp_gK3_1
    have hlift := lift_attach_template f hf_inj hfr hfe hdecM
    have hG'deg5 : G'.degree v' = 5 := by omega
    obtain ⟨L, hL, hlen⟩ := glue_one_end_at_v hv_notC hL'
      (hEnd_of_odd_d ⟨2, by omega⟩)
      (PathPiece.map f hf_inj R₁) [PathPiece.map f hf_inj R₂]
      (by simp [PathPiece.map, hR1_0, hf0]) hlift.2.2 hlift.1 hlift.2.1
    have h3 : Fintype.card S_C = 3 := hK3.1
    have hle : L.length ≤ Fintype.card V / 2 := by
      rcases heven with ⟨m, hm⟩
      simp at hlen; omega
    exact ⟨L, hL, hle.trans (by omega), fun _ => hle⟩
  · -- **Case 2: `C ≅ K₅`!**
    have hNC_sub : N_C ⊆ (G.neighborFinset v).filter (fun w => H.connectedComponentMk w = c ∧ Odd (G.degree w)) := by
      intro w hw; simp only [N_C, Finset.mem_filter] at hw ⊢
      refine ⟨hw.1, hw.2, ?_⟩
      have hd4 := (degree_ge_of_isBPException (Or.inr (Or.inl hK5)) ⟨w, hw.2⟩).2.1 hK5
      have hG := hC_deg_G ⟨w, hw.2⟩
      rw [hd4, if_pos ((mem_neighborFinset G v w).mp hw.1)] at hG
      exact ⟨2, by omega⟩
    have hNC1 : N_C.card = 1 := by
      have h1 := Finset.card_le_card hNC_sub; have hpos := Finset.card_pos.mpr hNC_ne; omega
    obtain ⟨w₁, hw₁_eq⟩ := Finset.card_eq_one.mp hNC1
    have hw₁_m : w₁ ∈ N_C := by rw [hw₁_eq]; simp
    have hw₁C : w₁ ∈ S_C := (Finset.mem_filter.mp hw₁_m).2
    have hvw₁ : G.Adj v w₁ := (mem_neighborFinset G v w₁).mp (Finset.mem_filter.mp hw₁_m).1
    have hpos_er : 0 < (Finset.univ.erase (⟨w₁, hw₁C⟩ : S_C)).card := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hK5.1]; omega
    obtain ⟨w₂, hw2_er⟩ := Finset.card_pos.mp hpos_er
    have hw2_ne : w₂ ≠ ⟨w₁, hw₁C⟩ := (Finset.mem_erase.mp hw2_er).1
    obtain ⟨w₃, w₄, w₅, h34, h35, h45, h31, h32, h41, h42, h51, h52, hallC⟩ :=
      extract_three_of_five hK5.1 hw2_ne.symm
    have hv_only_w1 : ∀ z : S_C, G.Adj v z.1 ↔ z = ⟨w₁, hw₁C⟩ := fun z => by
      constructor
      · intro hvz
        have hm : z.1 ∈ ({w₁} : Finset V) := hw₁_eq ▸ Finset.mem_filter.mpr ⟨(mem_neighborFinset G v z.1).mpr hvz, z.2⟩
        exact Subtype.ext (Finset.mem_singleton.mp hm)
      · rintro rfl; exact hvw₁
    let u : Fin 5 → S_C := ![⟨w₁, hw₁C⟩, w₂, w₃, w₄, w₅]
    have hu_inj : Function.Injective u := by
      intro i j hij; fin_cases i <;> fin_cases j <;> simp [u] at hij ⊢ <;>
      first
      | exact absurd hij hw2_ne | exact absurd hij.symm hw2_ne
      | exact absurd hij h31 | exact absurd hij.symm h31
      | exact absurd hij h32 | exact absurd hij.symm h32
      | exact absurd hij h41 | exact absurd hij.symm h41
      | exact absurd hij h42 | exact absurd hij.symm h42
      | exact absurd hij h51 | exact absurd hij.symm h51
      | exact absurd hij h52 | exact absurd hij.symm h52
      | exact absurd hij h34 | exact absurd hij.symm h34
      | exact absurd hij h35 | exact absurd hij.symm h35
      | exact absurd hij h45 | exact absurd hij.symm h45
    let vals : Fin 6 → V := ![v, w₁, w₂.1, w₃.1, w₄.1, w₅.1]
    have hvals_s : ∀ i : Fin 5, vals i.succ = (u i).1 := fun i => by fin_cases i <;> rfl
    have hinj : Function.Injective vals := by
      intro i j hij
      cases i using Fin.cases with
      | zero => cases j using Fin.cases with
        | zero => rfl
        | succ j' =>
          rw [hvals_s] at hij
          have h0 : v = (u j').1 := hij
          exact absurd (h0 ▸ (u j').2) hv_notC
      | succ i' => cases j using Fin.cases with
        | zero =>
          rw [hvals_s] at hij
          have h0 : (u i').1 = v := hij
          exact absurd (h0 ▸ (u i').2) hv_notC
        | succ j' => rw [hvals_s, hvals_s] at hij; exact congrArg Fin.succ (hu_inj (Subtype.ext hij))
    have hC_adj_G : ∀ a b : S_C, G.Adj a.1 b.1 ↔ a ≠ b := fun a b => by
      constructor
      · intro h heq; subst heq; exact G.loopless.irrefl _ h
      · intro hne; exact (deleteVertexEdges_adj.mp (hK5.2 a b hne)).1
    obtain ⟨f, hf_inj, hf0, hfr, hfe⟩ := mkAttachHom (M := gK5_1) hsep vals rfl hinj
      (fun i hi => by cases i using Fin.cases with | zero => exact absurd rfl hi | succ i' => rw [hvals_s]; exact (u i').2)
      (fun x hx => by
        rcases hallC ⟨x, hx⟩ with h | h | h | h | h
        · exact ⟨1, by decide, congrArg Subtype.val h.symm⟩
        · exact ⟨2, by decide, congrArg Subtype.val h.symm⟩
        · exact ⟨3, by decide, congrArg Subtype.val h.symm⟩
        · exact ⟨4, by decide, congrArg Subtype.val h.symm⟩
        · exact ⟨5, by decide, congrArg Subtype.val h.symm⟩)
      (fun i j => by
        cases i using Fin.cases with
        | zero => cases j using Fin.cases with
          | zero => simp [vals, gK5_1, mkFinGraph, adjK5_1]
          | succ j' => fin_cases j' <;> simp [vals, gK5_1, mkFinGraph, adjK5_1, hvw₁, hv_only_w1, hw2_ne, h31, h41, h51]
        | succ i' => cases j using Fin.cases with
          | zero => fin_cases i' <;> simp [vals, gK5_1, mkFinGraph, adjK5_1, G.adj_comm, hvw₁, hv_only_w1, hw2_ne, h31, h41, h51]
          | succ j' =>
            rw [hvals_s, hvals_s, hC_adj_G]
            have hM : gK5_1.Adj i'.succ j'.succ ↔ i' ≠ j' := by
              fin_cases i' <;> fin_cases j' <;> decide
            rw [hM]; exact ⟨fun h heq => h (hu_inj heq), fun h heq => h (congrArg u heq)⟩)
    obtain ⟨R₁, R₂, R₃, hdecM, hR1_0⟩ := decomp_gK5_1
    have hlift := lift_attach_template f hf_inj hfr hfe hdecM
    obtain ⟨L, hL, hlen⟩ := glue_one_end_at_v hv_notC hL'
      (hEnd_of_odd_d ⟨2, by omega⟩)
      (PathPiece.map f hf_inj R₁) [PathPiece.map f hf_inj R₂, PathPiece.map f hf_inj R₃]
      (by simp [PathPiece.map, hR1_0, hf0]) hlift.2.2 hlift.1 hlift.2.1
    exact hfinish5 hK5.1 (by omega) L hL (by simpa using hlen)
  · -- **Case 3: `C ≅ K₅ - e`!**
    have hC5 : Fintype.card S_C = 5 := hK5e.1
    have hex_miss : ∃ u₄ u₅ : S_C, u₄ ≠ u₅ ∧ ∀ a b : S_C, C.Adj a b ↔ a ≠ b ∧ s(a, b) ≠ s(u₄, u₅) := by
      have htop10 : (⊤ : SimpleGraph S_C).edgeFinset.card = 10 := by
        have hsum := (⊤ : SimpleGraph S_C).sum_degrees_eq_twice_card_edges
        have hdeg : ∀ z : S_C, (⊤ : SimpleGraph S_C).degree z = 4 := fun z => by
          rw [← (⊤ : SimpleGraph S_C).card_neighborFinset_eq_degree]
          have : (⊤ : SimpleGraph S_C).neighborFinset z = Finset.univ.erase z := by ext q; simp [ne_comm]
          rw [this, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hC5]
        simp only [hdeg, Finset.sum_const, Finset.card_univ, smul_eq_mul] at hsum
        rw [hC5] at hsum; omega
      have hdisj : Disjoint C.edgeFinset Cᶜ.edgeFinset := by
        rw [Finset.disjoint_left]; intro e h1 h2; rw [mem_edgeFinset] at h1 h2
        induction e using Sym2.ind with | _ a b => exact h2.2 h1
      have hunion : C.edgeFinset ∪ Cᶜ.edgeFinset = (⊤ : SimpleGraph S_C).edgeFinset := by
        ext e; simp only [Finset.mem_union, mem_edgeFinset]
        induction e using Sym2.ind with | _ a b =>
        simp only [SimpleGraph.mem_edgeSet, SimpleGraph.compl_adj, SimpleGraph.top_adj]
        by_cases h : C.Adj a b; · exact ⟨fun _ => h.ne, fun _ => Or.inl h⟩
        · exact ⟨fun h1 => h1.elim (fun ha => absurd ha h) (fun hb => hb.1), fun hne => Or.inr ⟨hne, h⟩⟩
      have hc1 : Cᶜ.edgeFinset.card = 1 := by
        have hce : C.edgeFinset.card = 9 := hK5e.2
        rw [← hunion, Finset.card_union_of_disjoint hdisj, hce] at htop10; omega
      obtain ⟨e₀, he₀⟩ := Finset.card_eq_one.mp hc1
      induction e₀ using Sym2.ind with | _ u₄ u₅ =>
      have hm : s(u₄, u₅) ∈ Cᶜ.edgeFinset := by rw [he₀]; simp
      rw [mem_edgeFinset] at hm
      refine ⟨u₄, u₅, hm.1, fun a b => ⟨fun hab => ⟨hab.ne, fun heq => ?_⟩, fun ⟨hne, hne_e⟩ => ?_⟩⟩
      · have : s(a, b) ∈ Cᶜ.edgeFinset := by rw [heq, he₀]; simp
        exact (mem_edgeFinset.mp this).2 hab
      · by_contra hna
        have : s(a, b) ∈ Cᶜ.edgeFinset := mem_edgeFinset.mpr ⟨hne, hna⟩
        rw [he₀, Finset.mem_singleton] at this; exact hne_e this
    obtain ⟨u₄, u₅, hu45, hC_adj⟩ := hex_miss
    obtain ⟨u₁, u₂, u₃, h12, h13, h23, h14, h15, h24, h25, h34, h35, hallC⟩ :=
      extract_three_of_five hC5 hu45
    have hC_deg4 : ∀ z : S_C, z ≠ u₄ → z ≠ u₅ → C.degree z = 4 := by
      intro z hz4 hz5
      rw [← C.card_neighborFinset_eq_degree]
      have hnb : C.neighborFinset z = Finset.univ.erase z := by
        ext q; simp only [mem_neighborFinset, Finset.mem_erase, Finset.mem_univ, and_true, hC_adj]
        refine ⟨fun h => h.1.symm, fun h => ⟨h.symm, fun heq => ?_⟩⟩
        rcases Sym2.eq_iff.mp heq with ⟨l, _⟩ | ⟨l, _⟩; exact hz4 l; exact hz5 l
      rw [hnb, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hC5]
    have hG_adj_C : ∀ a b : S_C, G.Adj a.1 b.1 ↔ a ≠ b ∧ s(a, b) ≠ s(u₄, u₅) := fun a b => by
      rw [← hC_adj a b]
      exact ⟨fun h => deleteVertexEdges_adj.mpr ⟨h, fun he => hv_notC (he ▸ a.2), fun he => hv_notC (he ▸ b.2)⟩,
        fun h => (deleteVertexEdges_adj.mp h).1⟩
    have hatmost1_ev : ∀ a b : S_C, a ≠ u₄ → a ≠ u₅ → b ≠ u₄ → b ≠ u₅ →
        G.Adj v a.1 → G.Adj v b.1 → a = b := by
      intro a b ha4 ha5 hb4 hb5 hva hvb
      by_contra hab
      have hsub : ({a.1, b.1} : Finset V) ⊆
          (G.neighborFinset v).filter (fun w => H.connectedComponentMk w = c ∧ Odd (G.degree w)) := by
        intro q hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq
        rw [Finset.mem_filter, mem_neighborFinset]
        rcases hq with rfl | rfl
        · refine ⟨hva, a.2, ?_⟩
          have hG := hC_deg_G a; rw [hC_deg4 a ha4 ha5, if_pos hva] at hG; exact ⟨2, by omega⟩
        · refine ⟨hvb, b.2, ?_⟩
          have hG := hC_deg_G b; rw [hC_deg4 b hb4 hb5, if_pos hvb] at hG; exact ⟨2, by omega⟩
      have h2 := Finset.card_le_card hsub
      rw [Finset.card_pair (fun h => hab (Subtype.ext h))] at h2
      omega
    have hsome_u : G.Adj v u₁.1 ∨ G.Adj v u₂.1 ∨ G.Adj v u₃.1 ∨ G.Adj v u₄.1 ∨ G.Adj v u₅.1 := by
      obtain ⟨w, hw⟩ := hNC_ne
      have hvw : G.Adj v w := (mem_neighborFinset G v w).mp (Finset.mem_filter.mp hw).1
      have hwC : w ∈ S_C := (Finset.mem_filter.mp hw).2
      rcases hallC ⟨w, hwC⟩ with h | h | h | h | h <;>
        [exact Or.inr (Or.inr (Or.inr (Or.inl (congrArg Subtype.val h ▸ hvw))));
         exact Or.inr (Or.inr (Or.inr (Or.inr (congrArg Subtype.val h ▸ hvw))));
         exact Or.inl (congrArg Subtype.val h ▸ hvw);
         exact Or.inr (Or.inl (congrArg Subtype.val h ▸ hvw));
         exact Or.inr (Or.inr (Or.inl (congrArg Subtype.val h ▸ hvw)))]
    by_cases h1 : G.Adj v u₁.1
    · exact k5me_attach_dispatch hv_notC hsep hL' hG'deg_v (hfinish5 hC5) u₁ u₂ u₃ u₄ u₅
        h12 h13 h23 h14 h15 h24 h25 h34 h35 hu45 hallC hG_adj_C
        (fun h2 => h12 (hatmost1_ev u₁ u₂ h14 h15 h24 h25 h1 h2))
        (fun h3 => h13 (hatmost1_ev u₁ u₃ h14 h15 h34 h35 h1 h3)) (Or.inl h1)
    · by_cases h2 : G.Adj v u₂.1
      · exact k5me_attach_dispatch hv_notC hsep hL' hG'deg_v (hfinish5 hC5) u₂ u₁ u₃ u₄ u₅
          h12.symm h23 h13 h24 h25 h14 h15 h34 h35 hu45
          (fun z => by rcases hallC z with h | h | h | h | h
                       · exact Or.inl h
                       · exact Or.inr (Or.inl h)
                       · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
                       · exact Or.inr (Or.inr (Or.inl h))
                       · exact Or.inr (Or.inr (Or.inr (Or.inr h)))) hG_adj_C
          h1 (fun h3 => h23 (hatmost1_ev u₂ u₃ h24 h25 h34 h35 h2 h3)) (Or.inl h2)
      · exact k5me_attach_dispatch hv_notC hsep hL' hG'deg_v (hfinish5 hC5) u₃ u₁ u₂ u₄ u₅
          h13.symm h23.symm h12 h34 h35 h14 h15 h24 h25 hu45
          (fun z => by rcases hallC z with h | h | h | h | h
                       · exact Or.inl h
                       · exact Or.inr (Or.inl h)
                       · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
                       · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
                       · exact Or.inr (Or.inr (Or.inl h))) hG_adj_C
          h1 h2 (by rcases hsome_u with ha | ha | ha | ha | ha
                    · exact absurd ha h1
                    · exact absurd ha h2
                    · exact Or.inl ha
                    · exact Or.inr (Or.inl ha)
                    · exact Or.inr (Or.inr ha))


end Erdos583.T2DExcAttachBase
