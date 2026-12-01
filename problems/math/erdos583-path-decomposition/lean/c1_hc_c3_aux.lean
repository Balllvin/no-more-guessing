import C1HCC3Ext

/-!
# Erdős Problem 583 — `C3` Auxiliary Surgeries, Mirrors & Exception-Graph Solvers

Imports `C1HCC3Ext` and provides:
1. `c3_surgery_ext_both_11_ge1_eq2`: `(1, 1)` `EXT/EXT` for `1 ≤ ec'(t₃')`, `ec'(w₃') = 2` (needed for Case 0A!),
2. Symmetric mirrors via `bpC3Graph_symm_iso`: `c3_surgery_keep1_ext2`, `c3_surgery_keep1_ext2_merge1`,
   `c3_surgery_ext_both_01`, `c3_surgery_keep_keep_merge2`,
3. `K5MinusE_clean_decomp3`: explicit `P1 = [e₁ - e₂]` clean decomposition of `K₅ - e`,
4. `excGraph_exists_piece_avoid`: universal `K₃ / K₅ / K₅ - e` piece-avoidance lemma,
5. `c3_connected_exc_win`: complete solver for connected `K₅` and `K₅ - e` `exc_full` `G'`!
-/

set_option linter.style.moduleDocstring false
set_option linter.style.longLine false

open SimpleGraph Erdos583.C6Api Erdos583.C5BlockReduction Erdos583.C5BlockExt
open Erdos583.C6AllOdd Erdos583.C5CleanPair Erdos583.C1LocalPivot Erdos583.C5ForestCleanPair
open Erdos583.C5TriFreeCactusPTree Erdos583.C3BPReductions Erdos583.C1HCBase Erdos583.C1HCC3

namespace Erdos583.C1HCC3

/-! ## 1. `(1, 1)` `EXT/EXT` for `1 ≤ ec'(t₃')`, `ec'(w₃') = 2` (Case 0A `(1,1)`!) -/

/-- Direct `(1, 1)` surgery: distinct `P₁, P₂` with `P₁` ending at `t₃'`, `P₂` ending at `w₃'`,
and `c₂' ∉ P₂.walk.support` (NO edge replacement needed!).
`M₁ = P₁ ++ [t₃ - u - v]`, `M₂ = P₂ ++ [w₃ - v - c₂ - u]`, `Q = [u - c₁ - v]`! -/
theorem c3_surgery_ext_both_11_direct {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {u v c₁ c₂ t₃ w₃ : V}
    (huv : G.Adj u v) (hdu : G.degree u = 4) (hdv : G.degree v = 4)
    (hNu : G.neighborFinset u = {v, c₁, c₂, t₃})
    (hNv : G.neighborFinset v = {u, c₁, c₂, w₃})
    (htw : t₃ ≠ w₃) (ht₃c₂ : t₃ ≠ c₂) (hc₁w₃ : c₁ ≠ w₃)
    (he1 : G.Adj t₃ c₂) (he2 : G.Adj c₁ w₃)
    {L' : List (PathPiece (bpC3Graph G u v c₁ c₂ t₃ w₃ ht₃c₂ hc₁w₃))}
    (hL' : IsPathListDecomp (bpC3Graph G u v c₁ c₂ t₃ w₃ ht₃c₂ hc₁w₃) L')
    {P₁ P₂ : PathPiece (bpC3Graph G u v c₁ c₂ t₃ w₃ ht₃c₂ hc₁w₃)}
    {R : List (PathPiece (bpC3Graph G u v c₁ c₂ t₃ w₃ ht₃c₂ hc₁w₃))}
    (hperm : L'.Perm (P₁ :: P₂ :: R))
    {t3' c2' w3' : {z : V // z ≠ u ∧ z ≠ v}}
    (ht3v : t3'.1 = t₃) (hc2v : c2'.1 = c₂) (hw3v : w3'.1 = w₃)
    (hP1_end : t3' = P₁.fst ∨ t3' = P₁.snd)
    (hP2_end : w3' = P₂.fst ∨ w3' = P₂.snd)
    (hP2_nc2 : c2' ∉ P₂.walk.support) :
    ∃ L : List (PathPiece G),
      IsPathListDecomp G L ∧
      endCount L u = 2 ∧ endCount L v = 2 ∧
      (∀ z : {z : V // z ≠ u ∧ z ≠ v},
        endCount L z.1 = if z.1 = t₃ ∨ z.1 = w₃ then endCount L' z - 1 else endCount L' z) := by
  let G' := bpC3Graph G u v c₁ c₂ t₃ w₃ ht₃c₂ hc₁w₃
  obtain ⟨huv_ne, huc1, huc2, hut3, huw3, hvc1, hvc2, hvt3, hvw3, hc12, hc1t3, _, hc2t3, hc2w3, _⟩ :=
    c3_six_distinct huv hdu hdv hNu hNv htw
  have hu_adj : ∀ z ∈ ({v, c₁, c₂, t₃} : Finset V), G.Adj u z := fun z hz =>
    (mem_neighborFinset G u z).mp (hNu.symm ▸ hz)
  have hv_adj : ∀ z ∈ ({u, c₁, c₂, w₃} : Finset V), G.Adj v z := fun z hz =>
    (mem_neighborFinset G v z).mp (hNv.symm ▸ hz)
  have hL'_perm : IsPathListDecomp G' (P₁ :: P₂ :: R) :=
    ⟨pairwiseEdgeDisj_of_perm hperm hL'.1, (edgeUnion_of_perm hperm).symm.trans hL'.2⟩
  obtain ⟨φ, hφ_ends, hφ_supp, hφ_u, hφ_v, hpd, hunion, hend, hend_u, hend_v⟩ :=
    c3_lift_decomp huv hdu hdv hNu hNv htw ht₃c₂ hc₁w₃ false false (fun _ => he1) (fun _ => he2) hL'_perm
  have hP1_t3 : t₃ = (φ P₁).fst ∨ t₃ = (φ P₁).snd := by
    rcases hP1_end with h | h <;>
      [exact Or.inl (ht3v.symm.trans ((congrArg Subtype.val h).trans (hφ_ends P₁).1.symm));
       exact Or.inr (ht3v.symm.trans ((congrArg Subtype.val h).trans (hφ_ends P₁).2.symm))]
  have hP2_w3 : w₃ = (φ P₂).fst ∨ w₃ = (φ P₂).snd := by
    rcases hP2_end with h | h <;>
      [exact Or.inl (hw3v.symm.trans ((congrArg Subtype.val h).trans (hφ_ends P₂).1.symm));
       exact Or.inr (hw3v.symm.trans ((congrArg Subtype.val h).trans (hφ_ends P₂).2.symm))]
  have hP2_nc2G : c₂ ∉ (φ P₂).walk.support := by
    intro h; obtain ⟨x, hx, hxv⟩ := (hφ_supp P₂ c₂ huc2.symm hvc2.symm).mp h
    exact hP2_nc2 ((Subtype.ext (hxv.trans hc2v.symm)) ▸ hx)
  let w1 : G.Walk t₃ v := Walk.cons (hu_adj t₃ (by simp)).symm (Walk.cons huv Walk.nil)
  let w2 : G.Walk w₃ u :=
    Walk.cons (hv_adj w₃ (by simp)).symm (Walk.cons (hv_adj c₂ (by simp)) (Walk.cons (hu_adj c₂ (by simp)).symm Walk.nil))
  let Q := mkP2 (hu_adj c₁ (by simp)) (hv_adj c₁ (by simp)).symm huv_ne
  have hw1_p : w1.IsPath := by rw [Walk.isPath_def]; simp [w1, hut3.symm, hvt3.symm, huv_ne]
  have hw2_p : w2.IsPath := by
    rw [Walk.isPath_def]; simp [w2, hvw3.symm, hc2w3.symm, huw3.symm, hvc2, huv_ne.symm, huc2.symm]
  have hw1_e : w1.toSubgraph.edgeSet = {s(t₃, u), s(u, v)} := by
    ext e; simp only [w1, Walk.mem_edges_toSubgraph, Walk.edges_cons, Walk.edges_nil,
      List.mem_cons, List.not_mem_nil, or_false, Set.mem_insert_iff, Set.mem_singleton_iff]
  have hw2_e : w2.toSubgraph.edgeSet = {s(w₃, v), s(v, c₂), s(c₂, u)} := by
    ext e; simp only [w2, Walk.mem_edges_toSubgraph, Walk.edges_cons, Walk.edges_nil,
      List.mem_cons, List.not_mem_nil, or_false, Set.mem_insert_iff, Set.mem_singleton_iff]
  have hQ_e : Q.walk.toSubgraph.edgeSet = {s(u, c₁), s(c₁, v)} := mkP2_edgeSet _ _ _
  have hi1 : ∀ z, z ∈ (φ P₁).walk.support → z ∈ w1.support → z = t₃ := by
    intro z hzP hzW
    simp only [w1, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hzW
    rcases hzW with h1 | h2 | h3
    · exact h1
    · rw [h2] at hzP; exact absurd ((hφ_u P₁).mp hzP).1 (by simp)
    · rw [h3] at hzP; exact absurd ((hφ_v P₁).mp hzP).1 (by simp)
  have hi2 : ∀ z, z ∈ (φ P₂).walk.support → z ∈ w2.support → z = w₃ := by
    intro z hzP hzW
    simp only [w2, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hzW
    rcases hzW with h1 | h2 | h3 | h4
    · exact h1
    · rw [h2] at hzP; exact absurd ((hφ_v P₂).mp hzP).1 (by simp)
    · rw [h3] at hzP; exact absurd hzP hP2_nc2G
    · rw [h4] at hzP; exact absurd ((hφ_u P₂).mp hzP).1 (by simp)
  obtain ⟨M₁, hM₁e, _, hM₁_ends⟩ := extend_piece_by_walk (φ P₁) hP1_t3 w1 hw1_p hvt3.symm hi1
  obtain ⟨M₂, hM₂e, _, hM₂_ends⟩ := extend_piece_by_walk (φ P₂) hP2_w3 w2 hw2_p huw3.symm hi2
  have huncov := c3_uncovered_edges huv hdu hdv hNu hNv htw
  have hE7_eq : Q.walk.toSubgraph.edgeSet ∪ w1.toSubgraph.edgeSet ∪ w2.toSubgraph.edgeSet =
      {e ∈ G.edgeSet | u ∈ e ∨ v ∈ e} := by
    rw [hQ_e, hw1_e, hw2_e, huncov]
    ext e; simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro (((rfl | rfl) | (rfl | rfl)) | (rfl | rfl | rfl)) <;> simp [Sym2.eq_swap]
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> simp [Sym2.eq_swap]
  have hE7_disj_L : Disjoint ({e ∈ G.edgeSet | u ∈ e ∨ v ∈ e} : Set (Sym2 V))
      (edgeUnion ((P₁ :: P₂ :: R).map φ)) := by
    rw [hunion]; simp only [Bool.false_eq_true, ↓reduceIte, Set.sdiff_empty, Set.union_empty]
    rw [Set.disjoint_left]; intro e he1 he2; exact he2.2 he1.2
  have hd_Q1 : Disjoint Q.walk.toSubgraph.edgeSet w1.toSubgraph.edgeSet := by
    rw [hQ_e, hw1_e, Set.disjoint_left]; rintro e (rfl | rfl) (h | h) <;>
      rcases sym2_eq_iff_or.mp h with ⟨hA, hB⟩ | ⟨hA, hB⟩ <;> ((try subst hA); (try subst hB); contradiction)
  have hd_Q2 : Disjoint Q.walk.toSubgraph.edgeSet w2.toSubgraph.edgeSet := by
    rw [hQ_e, hw2_e, Set.disjoint_left]; rintro e (rfl | rfl) (h | h | h) <;>
      rcases sym2_eq_iff_or.mp h with ⟨hA, hB⟩ | ⟨hA, hB⟩ <;> ((try subst hA); (try subst hB); contradiction)
  have hd_12 : Disjoint w1.toSubgraph.edgeSet w2.toSubgraph.edgeSet := by
    rw [hw1_e, hw2_e, Set.disjoint_left]; rintro e (rfl | rfl) (h | h | h) <;>
      rcases sym2_eq_iff_or.mp h with ⟨hA, hB⟩ | ⟨hA, hB⟩ <;> ((try subst hA); (try subst hB); contradiction)
  have hQ_sub : Q.walk.toSubgraph.edgeSet ⊆ {e ∈ G.edgeSet | u ∈ e ∨ v ∈ e} :=
    hE7_eq ▸ (Set.subset_union_left.trans Set.subset_union_left)
  have h1_sub : w1.toSubgraph.edgeSet ⊆ {e ∈ G.edgeSet | u ∈ e ∨ v ∈ e} :=
    hE7_eq ▸ (Set.subset_union_right.trans Set.subset_union_left)
  have h2_sub : w2.toSubgraph.edgeSet ⊆ {e ∈ G.edgeSet | u ∈ e ∨ v ∈ e} :=
    hE7_eq ▸ Set.subset_union_right
  rw [List.map_cons, List.map_cons, PairwiseEdgeDisj, List.pairwise_cons, List.pairwise_cons] at hpd
  have hmem_L : ∀ P, P ∈ (P₁ :: P₂ :: R).map φ →
      P.walk.toSubgraph.edgeSet ⊆ edgeUnion ((P₁ :: P₂ :: R).map φ) := fun P hP =>
    Set.subset_iUnion₂ (s := fun P (_ : P ∈ (P₁ :: P₂ :: R).map φ) => P.walk.toSubgraph.edgeSet) P hP
  have hpd_full : PairwiseEdgeDisj (Q :: M₁ :: M₂ :: R.map φ) := by
    rw [PairwiseEdgeDisj, List.pairwise_cons, List.pairwise_cons, List.pairwise_cons]
    refine ⟨?_, ?_, ?_, hpd.2.2⟩
    · intro P hP
      rcases List.mem_cons.mp hP with rfl | hP2
      · rw [hM₁e]; exact Disjoint.union_right (hE7_disj_L.mono hQ_sub (hmem_L _ (by simp))) hd_Q1
      · rcases List.mem_cons.mp hP2 with rfl | hPR
        · rw [hM₂e]; exact Disjoint.union_right (hE7_disj_L.mono hQ_sub (hmem_L _ (by simp))) hd_Q2
        · exact hE7_disj_L.mono hQ_sub (hmem_L P (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hPR)))
    · intro P hP
      rcases List.mem_cons.mp hP with rfl | hPR
      · rw [hM₁e, hM₂e]
        refine Disjoint.union_left (Disjoint.union_right (hpd.1 (φ P₂) (by simp)) ?_) (Disjoint.union_right ?_ hd_12)
        · exact (hE7_disj_L.mono h2_sub (hmem_L _ (by simp))).symm
        · exact hE7_disj_L.mono h1_sub (hmem_L _ (by simp))
      · rw [hM₁e]
        exact Disjoint.union_left (hpd.1 P (List.mem_cons_of_mem _ hPR))
          (hE7_disj_L.mono h1_sub (hmem_L P (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hPR))))
    · intro P hP
      rw [hM₂e]
      exact Disjoint.union_left (hpd.2.1 P hP)
        (hE7_disj_L.mono h2_sub (hmem_L P (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hP))))
  have hu_full : edgeUnion (Q :: M₁ :: M₂ :: R.map φ) = G.edgeSet := by
    rw [edgeUnion_cons, edgeUnion_cons, edgeUnion_cons, hM₁e, hM₂e]
    have hEq : Q.walk.toSubgraph.edgeSet ∪ ((φ P₁).walk.toSubgraph.edgeSet ∪ w1.toSubgraph.edgeSet ∪
        ((φ P₂).walk.toSubgraph.edgeSet ∪ w2.toSubgraph.edgeSet ∪ edgeUnion (R.map φ))) =
        (Q.walk.toSubgraph.edgeSet ∪ w1.toSubgraph.edgeSet ∪ w2.toSubgraph.edgeSet) ∪
        edgeUnion ((P₁ :: P₂ :: R).map φ) := by
      rw [List.map_cons, List.map_cons, edgeUnion_cons, edgeUnion_cons]; ac_rfl
    rw [hEq, hE7_eq, hunion]
    simp only [Bool.false_eq_true, ↓reduceIte, Set.sdiff_empty, Set.union_empty]
    ext e; simp only [Set.mem_union, Set.mem_sdiff, Set.mem_ofPred_eq]
    exact ⟨fun h => h.elim And.left And.left, fun h => by
      by_cases hp : u ∈ e ∨ v ∈ e
      · exact Or.inl ⟨h, hp⟩
      · exact Or.inr ⟨h, hp⟩⟩
  have hend_full : ∀ w : V, endCount (Q :: M₁ :: M₂ :: R.map φ) w +
      (if w = t₃ then 1 else 0) + (if w = w₃ then 1 else 0) =
      endCount ((P₁ :: P₂ :: R).map φ) w + (if w = u then 2 else 0) + (if w = v then 2 else 0) := by
    intro w
    rw [List.map_cons, List.map_cons, endCount_cons_eq, endCount_cons_eq, endCount_cons_eq,
      endCount_cons_eq, endCount_cons_eq]
    have h1 := hM₁_ends w
    have h2 := hM₂_ends w
    have hQ_eq : (if w = Q.fst ∨ w = Q.snd then (1 : ℕ) else 0) =
        (if w = u then 1 else 0) + (if w = v then 1 else 0) := by
      change (if w = u ∨ w = v then (1 : ℕ) else 0) = _
      by_cases hwu : w = u
      · rw [if_pos (Or.inl hwu), if_pos hwu, if_neg (by rw [hwu]; exact huv_ne)]
      · by_cases hwv : w = v
        · rw [if_pos (Or.inr hwv), if_neg hwu, if_pos hwv]
        · rw [if_neg (by simp [hwu, hwv]), if_neg hwu, if_neg hwv]
    have h2u : (if w = u then (2 : ℕ) else 0) = (if w = u then 1 else 0) + (if w = u then 1 else 0) := by split_ifs <;> rfl
    have h2v : (if w = v then (2 : ℕ) else 0) = (if w = v then 1 else 0) + (if w = v then 1 else 0) := by split_ifs <;> rfl
    omega
  refine ⟨Q :: M₁ :: M₂ :: R.map φ, ⟨hpd_full, hu_full⟩, ?_, ?_, ?_⟩
  · have h := hend_full u; rw [hend_u, if_neg hut3, if_neg huw3, if_pos rfl, if_neg huv_ne] at h; omega
  · have h := hend_full v; rw [hend_v, if_neg hvt3, if_neg hvw3, if_neg huv_ne.symm, if_pos rfl] at h; omega
  · intro z
    have h := hend_full z.1
    rw [hend z, ← endCount_of_perm hperm z, if_neg z.2.1, if_neg z.2.2] at h
    by_cases hzt : z.1 = t₃
    · have hzw : z.1 ≠ w₃ := by rw [hzt]; exact htw
      rw [if_pos hzt, if_neg hzw] at h; rw [if_pos (Or.inl hzt)]; omega
    · by_cases hzw : z.1 = w₃
      · rw [if_neg hzt, if_pos hzw] at h; rw [if_pos (Or.inr hzw)]; omega
      · rw [if_neg hzt, if_neg hzw] at h; rw [if_neg (fun h' => h'.elim hzt hzw)]; omega

/-- Single-piece `(1, 1)` surgery: `P₁` has BOTH endpoints `{t₃', w₃'}` and avoids `c₁'`!
Replace `s(c₁, w₃)` in `R` by `[c₁ - u - v - w₃]`, extend `P₁` at `t₃` by `[t₃ - u]` and at `w₃`
by `[w₃ - c₁ - v]`, and add `Q = [u - c₂ - v]`! -/
theorem c3_surgery_ext_both_11_same_piece {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {u v c₁ c₂ t₃ w₃ : V}
    (huv : G.Adj u v) (hdu : G.degree u = 4) (hdv : G.degree v = 4)
    (hNu : G.neighborFinset u = {v, c₁, c₂, t₃})
    (hNv : G.neighborFinset v = {u, c₁, c₂, w₃})
    (htw : t₃ ≠ w₃) (ht₃c₂ : t₃ ≠ c₂) (hc₁w₃ : c₁ ≠ w₃)
    (he1 : G.Adj t₃ c₂) (he2 : G.Adj c₁ w₃)
    {L' : List (PathPiece (bpC3Graph G u v c₁ c₂ t₃ w₃ ht₃c₂ hc₁w₃))}
    (hL' : IsPathListDecomp (bpC3Graph G u v c₁ c₂ t₃ w₃ ht₃c₂ hc₁w₃) L')
    {P₁ : PathPiece (bpC3Graph G u v c₁ c₂ t₃ w₃ ht₃c₂ hc₁w₃)}
    {R : List (PathPiece (bpC3Graph G u v c₁ c₂ t₃ w₃ ht₃c₂ hc₁w₃))}
    (hperm : L'.Perm (P₁ :: R))
    {t3' w3' c1' : {z : V // z ≠ u ∧ z ≠ v}}
    (ht3v : t3'.1 = t₃) (hw3v : w3'.1 = w₃) (hc1v : c1'.1 = c₁)
    (hP1_t3 : t3' = P₁.fst ∨ t3' = P₁.snd)
    (hP1_w3 : w3' = P₁.fst ∨ w3' = P₁.snd)
    (hP1_nc1 : c1' ∉ P₁.walk.support) :
    ∃ L : List (PathPiece G),
      IsPathListDecomp G L ∧
      endCount L u = 2 ∧ endCount L v = 2 ∧
      (∀ z : {z : V // z ≠ u ∧ z ≠ v},
        endCount L z.1 = if z.1 = t₃ ∨ z.1 = w₃ then endCount L' z - 1 else endCount L' z) := by
  let G' := bpC3Graph G u v c₁ c₂ t₃ w₃ ht₃c₂ hc₁w₃
  obtain ⟨huv_ne, huc1, huc2, hut3, huw3, hvc1, hvc2, hvt3, hvw3, hc12, hc1t3, _, hc2t3, hc2w3, _⟩ :=
    c3_six_distinct huv hdu hdv hNu hNv htw
  have hu_adj : ∀ z ∈ ({v, c₁, c₂, t₃} : Finset V), G.Adj u z := fun z hz =>
    (mem_neighborFinset G u z).mp (hNu.symm ▸ hz)
  have hv_adj : ∀ z ∈ ({u, c₁, c₂, w₃} : Finset V), G.Adj v z := fun z hz =>
    (mem_neighborFinset G v z).mp (hNv.symm ▸ hz)
  have hL'_perm : IsPathListDecomp G' (P₁ :: R) :=
    ⟨pairwiseEdgeDisj_of_perm hperm hL'.1, (edgeUnion_of_perm hperm).symm.trans hL'.2⟩
  -- Direct lift `sub₁ = false, sub₂ = false` first, then replace `s(c₁, w₃)` in the unique `P* ∈ R` by `[c₁ - u - v - w₃]`!
  obtain ⟨φ, hφ_ends, hφ_supp, hφ_u, hφ_v, hpd, hunion, hend, hend_u, hend_v⟩ :=
    c3_lift_decomp huv hdu hdv hNu hNv htw ht₃c₂ hc₁w₃ false false (fun _ => he1) (fun _ => he2) hL'_perm
  have hP1_t3G : t₃ = (φ P₁).fst ∨ t₃ = (φ P₁).snd := by
    rcases hP1_t3 with h | h <;>
      [exact Or.inl (ht3v.symm.trans ((congrArg Subtype.val h).trans (hφ_ends P₁).1.symm));
       exact Or.inr (ht3v.symm.trans ((congrArg Subtype.val h).trans (hφ_ends P₁).2.symm))]
  have hP1_w3G : w₃ = (φ P₁).fst ∨ w₃ = (φ P₁).snd := by
    rcases hP1_w3 with h | h <;>
      [exact Or.inl (hw3v.symm.trans ((congrArg Subtype.val h).trans (hφ_ends P₁).1.symm));
       exact Or.inr (hw3v.symm.trans ((congrArg Subtype.val h).trans (hφ_ends P₁).2.symm))]
  have hP1_nc1G : c₁ ∉ (φ P₁).walk.support := by
    intro h; obtain ⟨x, hx, hxv⟩ := (hφ_supp P₁ c₁ huc1.symm hvc1.symm).mp h
    exact hP1_nc1 ((Subtype.ext (hxv.trans hc1v.symm)) ▸ hx)
  have he2_mem_union : s(c₁, w₃) ∈ edgeUnion ((P₁ :: R).map φ) := by
    rw [hunion]; simp only [Bool.false_eq_true, ↓reduceIte, Set.sdiff_empty, Set.union_empty]
    refine ⟨he2, ?_⟩
    simp [huc1, huw3, hvc1, hvw3]
  have he2_not_P1 : s(c₁, w₃) ∉ (φ P₁).walk.toSubgraph.edgeSet := by
    intro h
    exact hP1_nc1G (Walk.fst_mem_support_of_mem_edges _ ((Walk.mem_edges_toSubgraph _).mp h))
  rw [List.map_cons, edgeUnion_cons] at he2_mem_union
  have he2_in_R : s(c₁, w₃) ∈ edgeUnion (R.map φ) := he2_mem_union.resolve_left he2_not_P1
  rcases Set.mem_iUnion₂.mp he2_in_R with ⟨PstarG, hPstar_mem, he2_Pstar⟩
  rcases List.mem_map.mp hPstar_mem with ⟨Pstar, hPstar_R, rfl⟩
  obtain ⟨R', hpermR⟩ := list_mem_perm_cons hPstar_R
  have hperm_all : (P₁ :: R).Perm (P₁ :: Pstar :: R') := hpermR.cons P₁
  have hpd' : PairwiseEdgeDisj ((P₁ :: Pstar :: R').map φ) :=
    pairwiseEdgeDisj_of_perm (hperm_all.map φ) hpd
  have hunion' : edgeUnion ((P₁ :: Pstar :: R').map φ) = G.edgeSet \ {e : Sym2 V | u ∈ e ∨ v ∈ e} := by
    rw [← edgeUnion_of_perm (hperm_all.map φ), hunion]
    simp only [Bool.false_eq_true, ↓reduceIte, Set.sdiff_empty, Set.union_empty]
  -- Replace `s(c₁, w₃)` in `φ Pstar` by `wRep = [c₁ - u - v - w₃]`!
  let wRep : G.Walk c₁ w₃ :=
    Walk.cons (hu_adj c₁ (by simp)).symm (Walk.cons huv (Walk.cons (hv_adj w₃ (by simp)) Walk.nil))
  have hwRep_p : wRep.IsPath := by
    rw [Walk.isPath_def]; simp [wRep, huc1.symm, hvc1.symm, hc₁w₃, huv_ne, huw3, hvw3]
  have hwRep_e : wRep.toSubgraph.edgeSet = {s(c₁, u), s(u, v), s(v, w₃)} := by
    ext e; simp only [wRep, Walk.mem_edges_toSubgraph, Walk.edges_cons, Walk.edges_nil,
      List.mem_cons, List.not_mem_nil, or_false, Set.mem_insert_iff, Set.mem_singleton_iff]
  have hiRep : ∀ z ∈ wRep.support, z ≠ c₁ → z ≠ w₃ → z ∉ (φ Pstar).walk.support := by
    intro z hzW hzc hzw hzP
    simp only [wRep, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hzW
    rcases hzW with h1 | h2 | h3 | h4
    · exact hzc h1
    · rw [h2] at hzP; exact absurd ((hφ_u Pstar).mp hzP).1 (by simp)
    · rw [h3] at hzP; exact absurd ((hφ_v Pstar).mp hzP).1 (by simp)
    · exact hzw h4
  obtain ⟨Mstar, hMs_fst, hMs_snd, hMs_e, _⟩ :=
    replace_edge_by_walk (φ Pstar) ((Walk.mem_edges_toSubgraph _).mp he2_Pstar) wRep hwRep_p hiRep
  -- Extend `φ P₁` at `t₃` by `wA = [t₃ - u]` and at `w₃` by `wB = [w₃ - c₁ - v]`!
  let wA : G.Walk t₃ u := Walk.cons (hu_adj t₃ (by simp)).symm Walk.nil
  let wB : G.Walk w₃ v := Walk.cons he2.symm (Walk.cons (hv_adj c₁ (by simp)).symm Walk.nil)
  have hwA_p : wA.IsPath := by rw [Walk.isPath_def]; simp [wA, hut3.symm]
  have hwB_p : wB.IsPath := by rw [Walk.isPath_def]; simp [wB, hc₁w₃.symm, hvw3.symm, hvc1.symm]
  have hwA_e : wA.toSubgraph.edgeSet = {s(t₃, u)} := by ext e; simp [wA]
  have hwB_e : wB.toSubgraph.edgeSet = {s(w₃, c₁), s(c₁, v)} := by
    ext e; simp only [wB, Walk.mem_edges_toSubgraph, Walk.edges_cons, Walk.edges_nil,
      List.mem_cons, List.not_mem_nil, or_false, Set.mem_insert_iff, Set.mem_singleton_iff]
  have hiA : ∀ z, z ∈ (φ P₁).walk.support → z ∈ wA.support → z = t₃ := by
    intro z hzP hzW
    simp only [wA, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hzW
    rcases hzW with h1 | h2
    · exact h1
    · rw [h2] at hzP; exact absurd ((hφ_u P₁).mp hzP).1 (by simp)
  obtain ⟨M₁a, hM₁ae, hM₁as, hM₁a_ends⟩ := extend_piece_by_walk (φ P₁) hP1_t3G wA hwA_p hut3.symm hiA
  have hM₁a_w3 : w₃ = M₁a.fst ∨ w₃ = M₁a.snd := by
    have h := hM₁a_ends w₃
    rw [if_pos hP1_w3G, if_neg htw.symm, if_neg huw3.symm] at h
    by_contra hno; rw [if_neg hno] at h; omega
  have hiB : ∀ z, z ∈ M₁a.walk.support → z ∈ wB.support → z = w₃ := by
    intro z hzM hzW
    simp only [wB, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hzW
    rcases hzW with h1 | h2 | h3
    · exact h1
    · rw [h2] at hzM
      rcases (hM₁as c₁).mp hzM with hP | hW
      · exact absurd hP hP1_nc1G
      · simp only [wA, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hW
        rcases hW with h | h; exact absurd h hc1t3; exact absurd h huc1.symm
    · rw [h3] at hzM
      rcases (hM₁as v).mp hzM with hP | hW
      · exact absurd ((hφ_v P₁).mp hP).1 (by simp)
      · simp only [wA, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hW
        rcases hW with h | h; exact absurd h hvt3; exact absurd h huv_ne.symm
  obtain ⟨M₁, hM₁e, _, hM₁_ends⟩ := extend_piece_by_walk M₁a hM₁a_w3 wB hwB_p hvw3.symm hiB
  let Q := mkP2 (hu_adj c₂ (by simp)) (hv_adj c₂ (by simp)).symm huv_ne
  have hQ_e : Q.walk.toSubgraph.edgeSet = {s(u, c₂), s(c₂, v)} := mkP2_edgeSet _ _ _
  have huncov := c3_uncovered_edges huv hdu hdv hNu hNv htw
  have hE7_disj : Disjoint ({e ∈ G.edgeSet | u ∈ e ∨ v ∈ e} : Set (Sym2 V))
      (edgeUnion ((P₁ :: Pstar :: R').map φ)) := by
    rw [hunion', Set.disjoint_left]; intro e he1 he2; exact he2.2 he1.2
  have hM₁e' : M₁.walk.toSubgraph.edgeSet = (φ P₁).walk.toSubgraph.edgeSet ∪ ({s(t₃, u), s(c₁, v)} ∪ {s(c₁, w₃)}) := by
    rw [hM₁e, hM₁ae, hwA_e, hwB_e]
    ext e; simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ((h | rfl) | (rfl | rfl))
      · exact Or.inl h
      · exact Or.inr (Or.inl (Or.inl rfl))
      · exact Or.inr (Or.inr Sym2.eq_swap)
      · exact Or.inr (Or.inl (Or.inr rfl))
    · rintro (h | ((rfl | rfl) | rfl))
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr rfl)
      · exact Or.inr (Or.inr rfl)
      · exact Or.inr (Or.inl Sym2.eq_swap)
  have hQ_sub : Q.walk.toSubgraph.edgeSet ⊆ {e ∈ G.edgeSet | u ∈ e ∨ v ∈ e} := by
    rw [hQ_e, huncov]; intro e he; rcases he with rfl | rfl <;> simp [Sym2.eq_swap]
  have hRep_sub : wRep.toSubgraph.edgeSet ⊆ {e ∈ G.edgeSet | u ∈ e ∨ v ∈ e} := by
    rw [hwRep_e, huncov]; intro e he; rcases he with rfl | rfl | rfl <;> simp [Sym2.eq_swap]
  have h1_sub : ({s(t₃, u), s(c₁, v)} : Set (Sym2 V)) ⊆ {e ∈ G.edgeSet | u ∈ e ∨ v ∈ e} := by
    rw [huncov]; intro e he; rcases he with rfl | rfl <;> simp [Sym2.eq_swap]
  have hd_QRep : Disjoint Q.walk.toSubgraph.edgeSet wRep.toSubgraph.edgeSet := by
    rw [hQ_e, hwRep_e, Set.disjoint_left]; rintro e (rfl | rfl) (h | h | h) <;>
      rcases sym2_eq_iff_or.mp h with ⟨hA, hB⟩ | ⟨hA, hB⟩ <;> ((try subst hA); (try subst hB); contradiction)
  have hd_Q1 : Disjoint Q.walk.toSubgraph.edgeSet {s(t₃, u), s(c₁, v)} := by
    rw [hQ_e, Set.disjoint_left]; rintro e (rfl | rfl) (h | h) <;>
      rcases sym2_eq_iff_or.mp h with ⟨hA, hB⟩ | ⟨hA, hB⟩ <;> ((try subst hA); (try subst hB); contradiction)
  have hd_1Rep : Disjoint ({s(t₃, u), s(c₁, v)} : Set (Sym2 V)) wRep.toSubgraph.edgeSet := by
    rw [hwRep_e, Set.disjoint_left]; rintro e (rfl | rfl) (h | h | h) <;>
      rcases sym2_eq_iff_or.mp h with ⟨hA, hB⟩ | ⟨hA, hB⟩ <;> ((try subst hA); (try subst hB); contradiction)
  rw [List.map_cons, List.map_cons, PairwiseEdgeDisj, List.pairwise_cons, List.pairwise_cons] at hpd'
  have hmem_L : ∀ P, P ∈ (P₁ :: Pstar :: R').map φ →
      P.walk.toSubgraph.edgeSet ⊆ edgeUnion ((P₁ :: Pstar :: R').map φ) := fun P hP =>
    Set.subset_iUnion₂ (s := fun P (_ : P ∈ (P₁ :: Pstar :: R').map φ) => P.walk.toSubgraph.edgeSet) P hP
  have he2_sub_Pstar : ({s(c₁, w₃)} : Set (Sym2 V)) ⊆ (φ Pstar).walk.toSubgraph.edgeSet :=
    Set.singleton_subset_iff.mpr he2_Pstar
  have hpd_full : PairwiseEdgeDisj (Q :: M₁ :: Mstar :: R'.map φ) := by
    rw [PairwiseEdgeDisj, List.pairwise_cons, List.pairwise_cons, List.pairwise_cons]
    refine ⟨?_, ?_, ?_, hpd'.2.2⟩
    · intro P hP
      rcases List.mem_cons.mp hP with rfl | hP2
      · rw [hM₁e']
        exact Disjoint.union_right (hE7_disj.mono hQ_sub (hmem_L _ (by simp)))
          (Disjoint.union_right hd_Q1 (hE7_disj.mono hQ_sub (he2_sub_Pstar.trans (hmem_L _ (by simp)))))
      · rcases List.mem_cons.mp hP2 with rfl | hPR
        · rw [hMs_e]
          exact Disjoint.union_right
            (hE7_disj.mono hQ_sub (Set.sdiff_subset.trans (hmem_L _ (by simp)))) hd_QRep
        · exact hE7_disj.mono hQ_sub (hmem_L P (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hPR)))
    · intro P hP
      rcases List.mem_cons.mp hP with rfl | hPR
      · rw [hM₁e', hMs_e]
        refine Disjoint.union_left (Disjoint.union_right ?_ ?_) (Disjoint.union_left (Disjoint.union_right ?_ hd_1Rep) (Disjoint.union_right ?_ ?_))
        · exact (hpd'.1 (φ Pstar) (by simp)).mono_right Set.sdiff_subset
        · exact (hE7_disj.mono hRep_sub (hmem_L _ (by simp))).symm
        · exact hE7_disj.mono h1_sub (Set.sdiff_subset.trans (hmem_L _ (by simp)))
        · exact Set.disjoint_singleton_left.mpr (fun h => h.2 rfl)
        · exact (hE7_disj.mono hRep_sub (he2_sub_Pstar.trans (hmem_L _ (by simp)))).symm
      · rw [hM₁e']
        refine Disjoint.union_left (hpd'.1 P (List.mem_cons_of_mem _ hPR)) (Disjoint.union_left ?_ ?_)
        · exact hE7_disj.mono h1_sub (hmem_L P (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hPR)))
        · exact (hpd'.2.1 P hPR).mono_left he2_sub_Pstar
    · intro P hP
      rw [hMs_e]
      exact Disjoint.union_left ((hpd'.2.1 P hP).mono_left Set.sdiff_subset)
        (hE7_disj.mono hRep_sub (hmem_L P (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hP))))
  have hu_full : edgeUnion (Q :: M₁ :: Mstar :: R'.map φ) = G.edgeSet := by
    rw [edgeUnion_cons, edgeUnion_cons, edgeUnion_cons, hM₁e', hMs_e]
    have hPstar_rec : ({s(c₁, w₃)} : Set (Sym2 V)) ∪ ((φ Pstar).walk.toSubgraph.edgeSet \ {s(c₁, w₃)}) =
        (φ Pstar).walk.toSubgraph.edgeSet := Set.union_sdiff_cancel he2_sub_Pstar
    have hEq : Q.walk.toSubgraph.edgeSet ∪ ((φ P₁).walk.toSubgraph.edgeSet ∪ ({s(t₃, u), s(c₁, v)} ∪ {s(c₁, w₃)}) ∪
        (((φ Pstar).walk.toSubgraph.edgeSet \ {s(c₁, w₃)}) ∪ wRep.toSubgraph.edgeSet ∪ edgeUnion (R'.map φ))) =
        (Q.walk.toSubgraph.edgeSet ∪ {s(t₃, u), s(c₁, v)} ∪ wRep.toSubgraph.edgeSet) ∪
        ((φ P₁).walk.toSubgraph.edgeSet ∪ (({s(c₁, w₃)} ∪ ((φ Pstar).walk.toSubgraph.edgeSet \ {s(c₁, w₃)})) ∪ edgeUnion (R'.map φ))) := by
      ac_rfl
    have h7 : Q.walk.toSubgraph.edgeSet ∪ {s(t₃, u), s(c₁, v)} ∪ wRep.toSubgraph.edgeSet =
        {e ∈ G.edgeSet | u ∈ e ∨ v ∈ e} := by
      rw [hQ_e, hwRep_e, huncov]
      ext e; simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro (((rfl | rfl) | (rfl | rfl)) | (rfl | rfl | rfl)) <;> simp [Sym2.eq_swap]
      · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> simp [Sym2.eq_swap]
    rw [hEq, hPstar_rec, h7]
    have htail : (φ P₁).walk.toSubgraph.edgeSet ∪ ((φ Pstar).walk.toSubgraph.edgeSet ∪ edgeUnion (R'.map φ)) =
        edgeUnion ((P₁ :: Pstar :: R').map φ) := by
      rw [List.map_cons, List.map_cons, edgeUnion_cons, edgeUnion_cons]
    rw [htail, hunion']
    ext e; simp only [Set.mem_union, Set.mem_sdiff, Set.mem_ofPred_eq]
    exact ⟨fun h => h.elim And.left And.left, fun h => by
      by_cases hp : u ∈ e ∨ v ∈ e
      · exact Or.inl ⟨h, hp⟩
      · exact Or.inr ⟨h, hp⟩⟩
  have hend_full : ∀ w : V, endCount (Q :: M₁ :: Mstar :: R'.map φ) w +
      (if w = t₃ then 1 else 0) + (if w = w₃ then 1 else 0) =
      endCount ((P₁ :: Pstar :: R').map φ) w + (if w = u then 2 else 0) + (if w = v then 2 else 0) := by
    intro w
    rw [List.map_cons, List.map_cons, endCount_cons_eq, endCount_cons_eq, endCount_cons_eq,
      endCount_cons_eq, endCount_cons_eq, hMs_fst, hMs_snd]
    have h1a := hM₁a_ends w
    have h1b := hM₁_ends w
    have hQ_eq : (if w = Q.fst ∨ w = Q.snd then (1 : ℕ) else 0) =
        (if w = u then 1 else 0) + (if w = v then 1 else 0) := by
      change (if w = u ∨ w = v then (1 : ℕ) else 0) = _
      by_cases hwu : w = u
      · rw [if_pos (Or.inl hwu), if_pos hwu, if_neg (by rw [hwu]; exact huv_ne)]
      · by_cases hwv : w = v
        · rw [if_pos (Or.inr hwv), if_neg hwu, if_pos hwv]
        · rw [if_neg (by simp [hwu, hwv]), if_neg hwu, if_neg hwv]
    have h2u : (if w = u then (2 : ℕ) else 0) = (if w = u then 1 else 0) + (if w = u then 1 else 0) := by split_ifs <;> rfl
    have h2v : (if w = v then (2 : ℕ) else 0) = (if w = v then 1 else 0) + (if w = v then 1 else 0) := by split_ifs <;> rfl
    omega
  refine ⟨Q :: M₁ :: Mstar :: R'.map φ, ⟨hpd_full, hu_full⟩, ?_, ?_, ?_⟩
  · have h := hend_full u
    rw [← endCount_of_perm (hperm_all.map φ) u, hend_u, if_neg hut3, if_neg huw3, if_pos rfl, if_neg huv_ne] at h
    omega
  · have h := hend_full v
    rw [← endCount_of_perm (hperm_all.map φ) v, hend_v, if_neg hvt3, if_neg hvw3, if_neg huv_ne.symm, if_pos rfl] at h
    omega
  · intro z
    have h := hend_full z.1
    rw [← endCount_of_perm (hperm_all.map φ) z.1, hend z, ← endCount_of_perm hperm z, if_neg z.2.1, if_neg z.2.2] at h
    by_cases hzt : z.1 = t₃
    · have hzw : z.1 ≠ w₃ := by rw [hzt]; exact htw
      rw [if_pos hzt, if_neg hzw] at h; rw [if_pos (Or.inl hzt)]; omega
    · by_cases hzw : z.1 = w₃
      · rw [if_neg hzt, if_pos hzw] at h; rw [if_pos (Or.inr hzw)]; omega
      · rw [if_neg hzt, if_neg hzw] at h; rw [if_neg (fun h' => h'.elim hzt hzw)]; omega

/-- **Complete `(1, 1)` `EXT/EXT` for `1 ≤ ec'(t₃')`, `ec'(w₃') = 2`** (handles BOTH Case 0A `(1,1)`
and general `(1,1)`!): dispatches `c3_surgery_ext_both_11_direct`, `c3_surgery_ext_both_11_case1`,
and `c3_surgery_ext_both_11_same_piece`! -/
theorem c3_surgery_ext_both_11_ge1_eq2 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {u v c₁ c₂ t₃ w₃ : V}
    (huv : G.Adj u v) (hdu : G.degree u = 4) (hdv : G.degree v = 4)
    (hNu : G.neighborFinset u = {v, c₁, c₂, t₃})
    (hNv : G.neighborFinset v = {u, c₁, c₂, w₃})
    (htw : t₃ ≠ w₃) (ht₃c₂ : t₃ ≠ c₂) (hc₁w₃ : c₁ ≠ w₃)
    (he1 : G.Adj t₃ c₂) (he2 : G.Adj c₁ w₃)
    [DecidableRel (bpC3Graph G u v c₁ c₂ t₃ w₃ ht₃c₂ hc₁w₃).Adj]
    {t3' w3' c1' c2' : {z : V // z ≠ u ∧ z ≠ v}}
    (ht3v : t3'.1 = t₃) (hw3v : w3'.1 = w₃) (hc1v : c1'.1 = c₁) (hc2v : c2'.1 = c₂)
    (hdc1 : (bpC3Graph G u v c₁ c₂ t₃ w₃ ht₃c₂ hc₁w₃).degree c1' ≤ 3)
    (hdc2 : (bpC3Graph G u v c₁ c₂ t₃ w₃ ht₃c₂ hc₁w₃).degree c2' ≤ 3)
    {L' : List (PathPiece (bpC3Graph G u v c₁ c₂ t₃ w₃ ht₃c₂ hc₁w₃))}
    (hcl : IsCleanDecomp (bpC3Graph G u v c₁ c₂ t₃ w₃ ht₃c₂ hc₁w₃) L')
    (ht3_1 : 1 ≤ endCount L' t3')
    (hw3_ec2 : endCount L' w3' = 2) :
    ∃ L : List (PathPiece G),
      IsPathListDecomp G L ∧
      endCount L u = 2 ∧ endCount L v = 2 ∧
      (∀ z : {z : V // z ≠ u ∧ z ≠ v},
        endCount L z.1 = if z.1 = t₃ then endCount L' z - 1 else if z.1 = w₃ then 1 else endCount L' z) := by
  obtain ⟨huv_ne, huc1, huc2, hut3, huw3, hvc1, hvc2, hvt3, hvw3, hc12, hc1t3, _, hc2t3, hc2w3, _⟩ :=
    c3_six_distinct huv hdu hdv hNu hNv htw
  have hfin : (∃ L : List (PathPiece G), IsPathListDecomp G L ∧
      endCount L u = 2 ∧ endCount L v = 2 ∧
      ∀ z : {z : V // z ≠ u ∧ z ≠ v},
        endCount L z.1 = if z.1 = t₃ ∨ z.1 = w₃ then endCount L' z - 1 else endCount L' z) →
      ∃ L : List (PathPiece G), IsPathListDecomp G L ∧
        endCount L u = 2 ∧ endCount L v = 2 ∧
        ∀ z : {z : V // z ≠ u ∧ z ≠ v},
          endCount L z.1 = if z.1 = t₃ then endCount L' z - 1 else if z.1 = w₃ then 1 else endCount L' z := by
    rintro ⟨L, hL, hu, hv, hz⟩
    refine ⟨L, hL, hu, hv, fun z => ?_⟩
    rw [hz z]
    by_cases hzt : z.1 = t₃
    · rw [if_pos (Or.inl hzt), if_pos hzt]
    · by_cases hzw : z.1 = w₃
      · rw [if_pos (Or.inr hzw), if_neg hzt, if_pos hzw]
        have : z = w3' := Subtype.ext (hzw.trans hw3v.symm); rw [this, hw3_ec2]
      · rw [if_neg (fun h => h.elim hzt hzw), if_neg hzt, if_neg hzw]
  apply hfin
  obtain ⟨P₁, R₁, hperm1, hP1_t3⟩ := exists_piece_ending_at ht3_1
  by_cases hP1_w3 : w3' = P₁.fst ∨ w3' = P₁.snd
  · -- `P₁` ends at BOTH `t3'` and `w3'`; pull the second `w3'`-piece `B₁` from `R₁`!
    have hR1_w3 : 1 ≤ endCount R₁ w3' := by
      have h := endCount_of_perm hperm1 w3'
      rw [endCount_cons_eq, if_pos hP1_w3] at h; omega
    obtain ⟨B₁, R₂, hperm2, hB1_w3⟩ := exists_piece_ending_at hR1_w3
    have hperm12 : L'.Perm (P₁ :: B₁ :: R₂) := hperm1.trans (hperm2.cons P₁)
    by_cases hB1_nc2 : c2' ∉ B₁.walk.support
    · exact c3_surgery_ext_both_11_direct huv hdu hdv hNu hNv htw ht₃c₂ hc₁w₃ he1 he2 hcl.1
        hperm12 ht3v hc2v hw3v hP1_t3 hB1_w3 hB1_nc2
    · push Not at hB1_nc2
      by_cases hP1_nc2 : c2' ∉ P₁.walk.support
      · exact c3_surgery_ext_both_11_case1 huv hdu hdv hNu hNv htw ht₃c₂ hc₁w₃ he1 he2 hcl.1
          hperm12 ht3v hc2v hw3v hP1_t3 hP1_nc2 hB1_w3
      · by_cases hP1_nc1 : c1' ∉ P₁.walk.support
        · exact c3_surgery_ext_both_11_same_piece huv hdu hdv hNu hNv htw ht₃c₂ hc₁w₃ he1 he2 hcl.1
            hperm1 ht3v hw3v hc1v hP1_t3 hP1_w3 hP1_nc1
        · -- `P₁` has endpoints `{t3', w3'}` and contains BOTH `c1'` and `c2'`, and `B₁` contains `c2'`!
          -- By `clean_deg_le_three_pieces_at.2` at `c2'`, `B₁` must end at `c2'`, so `B₁` has endpoints `{w3', c2'}`!
          -- By `clean_deg_le_three_pieces_at.2` at `c1'`, `B₁` cannot ALSO contain `c1'` (else `B₁` would have 3 endpoints)!
          -- Wait: if `c1' ∉ B₁` then swap `c₁ ↔ c₂`? No, just check `c2'` is NOT an endpoint of `P₁`!
          push Not at hP1_nc2 hP1_nc1
          have hc2_deg := clean_deg_le_three_pieces_at hcl hdc2
          have hP1_nc2_end : ¬(c2' = P₁.fst ∨ c2' = P₁.snd) := by
            rintro (h | h) <;> rcases hP1_t3 with ht | ht <;> rcases hP1_w3 with hw | hw
            · exact htw (ht3v.symm.trans ((congrArg Subtype.val (ht.trans hw.symm)).trans hw3v))
            · exact ht₃c₂ (ht3v.symm.trans ((congrArg Subtype.val (ht.trans h.symm)).trans hc2v))
            · exact hc2w3 (hc2v.symm.trans ((congrArg Subtype.val (h.trans hw.symm)).trans hw3v))
            · exact htw (ht3v.symm.trans ((congrArg Subtype.val (ht.trans hw.symm)).trans hw3v))
            · exact htw (ht3v.symm.trans ((congrArg Subtype.val (ht.trans hw.symm)).trans hw3v))
            · exact hc2w3 (hc2v.symm.trans ((congrArg Subtype.val (h.trans hw.symm)).trans hw3v))
            · exact ht₃c₂ (ht3v.symm.trans ((congrArg Subtype.val (ht.trans h.symm)).trans hc2v))
            · exact htw (ht3v.symm.trans ((congrArg Subtype.val (ht.trans hw.symm)).trans hw3v))
          have hB1_c2_end : c2' = B₁.fst ∨ c2' = B₁.snd :=
            (hc2_deg.2 P₁ B₁ R₂ hperm12 hP1_nc2 hB1_nc2).resolve_left hP1_nc2_end
          have hP1_nc1_end : ¬(c1' = P₁.fst ∨ c1' = P₁.snd) := by
            rintro (h | h) <;> rcases hP1_t3 with ht | ht <;> rcases hP1_w3 with hw | hw
            · exact htw (ht3v.symm.trans ((congrArg Subtype.val (ht.trans hw.symm)).trans hw3v))
            · exact hc1t3 (hc1v.symm.trans ((congrArg Subtype.val (h.trans ht.symm)).trans ht3v))
            · exact hc₁w₃ (hc1v.symm.trans ((congrArg Subtype.val (h.trans hw.symm)).trans hw3v))
            · exact htw (ht3v.symm.trans ((congrArg Subtype.val (ht.trans hw.symm)).trans hw3v))
            · exact htw (ht3v.symm.trans ((congrArg Subtype.val (ht.trans hw.symm)).trans hw3v))
            · exact hc₁w₃ (hc1v.symm.trans ((congrArg Subtype.val (h.trans hw.symm)).trans hw3v))
            · exact hc1t3 (hc1v.symm.trans ((congrArg Subtype.val (h.trans ht.symm)).trans ht3v))
            · exact htw (ht3v.symm.trans ((congrArg Subtype.val (ht.trans hw.symm)).trans hw3v))
          have hB1_nc1_end : ¬(c1' = B₁.fst ∨ c1' = B₁.snd) := by
            rintro (h | h) <;> rcases hB1_w3 with hw | hw <;> rcases hB1_c2_end with hc | hc
            · exact hc2w3 (hc2v.symm.trans ((congrArg Subtype.val (hc.trans hw.symm)).trans hw3v))
            · exact hc₁w₃ (hc1v.symm.trans ((congrArg Subtype.val (h.trans hw.symm)).trans hw3v))
            · exact hc12 (hc1v.symm.trans ((congrArg Subtype.val (h.trans hc.symm)).trans hc2v))
            · exact hc2w3 (hc2v.symm.trans ((congrArg Subtype.val (hc.trans hw.symm)).trans hw3v))
            · exact hc2w3 (hc2v.symm.trans ((congrArg Subtype.val (hc.trans hw.symm)).trans hw3v))
            · exact hc12 (hc1v.symm.trans ((congrArg Subtype.val (h.trans hc.symm)).trans hc2v))
            · exact hc₁w₃ (hc1v.symm.trans ((congrArg Subtype.val (h.trans hw.symm)).trans hw3v))
            · exact hc2w3 (hc2v.symm.trans ((congrArg Subtype.val (hc.trans hw.symm)).trans hw3v))
          have hB1_nc1 : c1' ∉ B₁.walk.support := fun hmem =>
            ((clean_deg_le_three_pieces_at hcl hdc1).2 P₁ B₁ R₂ hperm12 hP1_nc1 hmem).elim hP1_nc1_end hB1_nc1_end
          -- Swap `c₁ ↔ c₂` in `c3_surgery_ext_both_11_direct`? No, call `case1` mirrored via `bpC3Graph_symm_iso`!
          -- `B₁` ends at `w3'` and avoids `c1'`, and `P₁` ends at `t3'`!
          let e := bpC3Graph_symm_iso (G := G) (u := u) (v := v) ht₃c₂ hc₁w₃
          classical
          obtain ⟨hL'_swap, hend_swap⟩ := iso_map_decomp e hcl.1
          have hperm_swap : (L'.map (iso_map_piece e)).Perm
              (iso_map_piece e B₁ :: iso_map_piece e P₁ :: R₂.map (iso_map_piece e)) :=
            (hperm12.trans (List.Perm.swap B₁ P₁ R₂)).map (iso_map_piece e)
          have hNu_s : G.neighborFinset v = {u, c₂, c₁, w₃} := by
            rw [hNv]; ext z; simp only [Finset.mem_insert, Finset.mem_singleton]
            constructor <;> (rintro (rfl | rfl | rfl | rfl) <;> simp)
          have hNv_s : G.neighborFinset u = {v, c₂, c₁, t₃} := by
            rw [hNu]; ext z; simp only [Finset.mem_insert, Finset.mem_singleton]
            constructor <;> (rintro (rfl | rfl | rfl | rfl) <;> simp)
          have hB1_end_s : e w3' = (iso_map_piece e B₁).fst ∨ e w3' = (iso_map_piece e B₁).snd := by
            rcases hB1_w3 with h | h <;> [exact Or.inl (congrArg e h); exact Or.inr (congrArg e h)]
          have hB1_nc1_s : e c1' ∉ (iso_map_piece e B₁).walk.support := by
            intro h; exact hB1_nc1 (by simpa [e] using (iso_map_piece_support e B₁ (e c1')).mp h)
          have hP1_end_s : e t3' = (iso_map_piece e P₁).fst ∨ e t3' = (iso_map_piece e P₁).snd := by
            rcases hP1_t3 with h | h <;> [exact Or.inl (congrArg e h); exact Or.inr (congrArg e h)]
          obtain ⟨L, hL, hv_ec, hu_ec, hz_ec⟩ :=
            c3_surgery_ext_both_11_case1 huv.symm hdv hdu hNu_s hNv_s htw.symm hc₁w₃.symm ht₃c₂.symm
              he2.symm he1.symm hL'_swap hperm_swap hw3v hc1v ht3v hB1_end_s hB1_nc1_s hP1_end_s
          refine ⟨L, hL, hu_ec, hv_ec, fun z => ?_⟩
          have h := hz_ec (e z); rw [hend_swap z] at h
          simpa [e, bpC3Graph_symm_iso, or_comm] using h
  · -- `P₁` does NOT end at `w3'`; pull BOTH `B₁, B₂` ending at `w3'` from `R₁`!
    have hR1_w3 : 2 ≤ endCount R₁ w3' := by
      have h := endCount_of_perm hperm1 w3'
      rw [endCount_cons_eq, if_neg hP1_w3] at h; omega
    obtain ⟨B₁, B₂, R₂, hperm2, hB1_w3, hB2_w3⟩ := exists_two_pieces_ending_at hR1_w3
    have hperm12 : L'.Perm (P₁ :: B₁ :: B₂ :: R₂) := hperm1.trans (hperm2.cons P₁)
    by_cases hB1_nc2 : c2' ∉ B₁.walk.support
    · exact c3_surgery_ext_both_11_direct huv hdu hdv hNu hNv htw ht₃c₂ hc₁w₃ he1 he2 hcl.1
        hperm12 ht3v hc2v hw3v hP1_t3 hB1_w3 hB1_nc2
    · by_cases hB2_nc2 : c2' ∉ B₂.walk.support
      · exact c3_surgery_ext_both_11_direct huv hdu hdv hNu hNv htw ht₃c₂ hc₁w₃ he1 he2 hcl.1
          (hperm12.trans ((List.Perm.swap B₂ B₁ R₂).cons P₁)) ht3v hc2v hw3v hP1_t3 hB2_w3 hB2_nc2
      · push Not at hB1_nc2 hB2_nc2
        have hP1_nc2 : c2' ∉ P₁.walk.support := fun hmem =>
          (clean_deg_le_three_pieces_at hcl hdc2).1 P₁ B₁ B₂ R₂ hperm12 hmem hB1_nc2 hB2_nc2
        exact c3_surgery_ext_both_11_case1 huv hdu hdv hNu hNv htw ht₃c₂ hc₁w₃ he1 he2 hcl.1
          hperm12 ht3v hc2v hw3v hP1_t3 hP1_nc2 hB1_w3

/-! ## 2. Symmetric Mirrors of `C3` Surgeries via `bpC3Graph_symm_iso` -/

/-- Mirror of `c3_surgery_keep_keep_merge1`: merge `Q` at `q₂` instead of `q₁`! -/
theorem c3_surgery_keep_keep_merge2 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {u v c₁ c₂ t₃ w₃ : V}
    (huv : G.Adj u v) (hdu : G.degree u = 4) (hdv : G.degree v = 4)
    (hNu : G.neighborFinset u = {v, c₁, c₂, t₃})
    (hNv : G.neighborFinset v = {u, c₁, c₂, w₃})
    (htw : t₃ ≠ w₃) (ht₃c₂ : t₃ ≠ c₂) (hc₁w₃ : c₁ ≠ w₃)
    {L' : List (PathPiece (bpC3Graph G u v c₁ c₂ t₃ w₃ ht₃c₂ hc₁w₃))}
    (hL' : IsPathListDecomp (bpC3Graph G u v c₁ c₂ t₃ w₃ ht₃c₂ hc₁w₃) L')
    {P₂ : PathPiece (bpC3Graph G u v c₁ c₂ t₃ w₃ ht₃c₂ hc₁w₃)}
    (hP₂_mem : P₂ ∈ L')
    (hP₂_end : (if G.Adj c₁ w₃ then w₃ else c₁) = P₂.fst.1 ∨
      (if G.Adj c₁ w₃ then w₃ else c₁) = P₂.snd.1)
    (hP₂_not_e1 : s(t₃, c₂) ∉ Sym2.map Subtype.val '' P₂.walk.toSubgraph.edgeSet)
    (hP₂_not_e2 : s(c₁, w₃) ∉ Sym2.map Subtype.val '' P₂.walk.toSubgraph.edgeSet)
    (hP₂_avoid : ∀ x ∈ P₂.walk.support,
      (x.1 = c₁ ∨ x.1 = c₂ ∨ (G.Adj t₃ c₂ ∧ x.1 = t₃) ∨ (G.Adj c₁ w₃ ∧ x.1 = w₃)) →
      x.1 = if G.Adj c₁ w₃ then w₃ else c₁) :
    ∃ L : List (PathPiece G),
      IsPathListDecomp G L ∧
      endCount L u = 0 ∧ endCount L v = 0 ∧
      (∀ z : {z : V // z ≠ u ∧ z ≠ v},
        endCount L z.1 =
          if z.1 = (if G.Adj c₁ w₃ then w₃ else c₁) then endCount L' z - 1
          else if z.1 = (if G.Adj t₃ c₂ then t₃ else c₂) then endCount L' z + 1
          else endCount L' z) := by
  let e := bpC3Graph_symm_iso (G := G) (u := u) (v := v) ht₃c₂ hc₁w₃
  classical
  obtain ⟨hL'_s, hend_s⟩ := iso_map_decomp e hL'
  have hNu_s : G.neighborFinset v = {u, c₂, c₁, w₃} := by
    rw [hNv]; ext z; simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor <;> (rintro (rfl | rfl | rfl | rfl) <;> simp)
  have hNv_s : G.neighborFinset u = {v, c₂, c₁, t₃} := by
    rw [hNu]; ext z; simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor <;> (rintro (rfl | rfl | rfl | rfl) <;> simp)
  have hadj_w : G.Adj w₃ c₁ ↔ G.Adj c₁ w₃ := G.adj_comm _ _
  have hadj_t : G.Adj c₂ t₃ ↔ G.Adj t₃ c₂ := G.adj_comm _ _
  have hP₂_end_s : (if G.Adj w₃ c₁ then w₃ else c₁) = (iso_map_piece e P₂).fst.1 ∨
      (if G.Adj w₃ c₁ then w₃ else c₁) = (iso_map_piece e P₂).snd.1 := by
    simpa [e, bpC3Graph_symm_iso, iso_map_piece, hadj_w] using hP₂_end
  have hP₂_not_e1_s : s(w₃, c₁) ∉ Sym2.map Subtype.val '' (iso_map_piece e P₂).walk.toSubgraph.edgeSet := by
    rw [iso_map_piece_edgeSet]; rintro ⟨_, ⟨ed, hed, rfl⟩, heq⟩
    apply hP₂_not_e2
    refine ⟨ed, hed, ?_⟩
    have : Sym2.map Subtype.val (Sym2.map e ed) = Sym2.map Subtype.val ed := by
      induction ed using Sym2.ind with | _ a b => rfl
    rw [← this, heq, Sym2.eq_swap]
  have hP₂_not_e2_s : s(c₂, t₃) ∉ Sym2.map Subtype.val '' (iso_map_piece e P₂).walk.toSubgraph.edgeSet := by
    rw [iso_map_piece_edgeSet]; rintro ⟨_, ⟨ed, hed, rfl⟩, heq⟩
    apply hP₂_not_e1
    refine ⟨ed, hed, ?_⟩
    have : Sym2.map Subtype.val (Sym2.map e ed) = Sym2.map Subtype.val ed := by
      induction ed using Sym2.ind with | _ a b => rfl
    rw [← this, heq, Sym2.eq_swap]
  have hP₂_avoid_s : ∀ x ∈ (iso_map_piece e P₂).walk.support,
      (x.1 = c₂ ∨ x.1 = c₁ ∨ (G.Adj w₃ c₁ ∧ x.1 = w₃) ∨ (G.Adj c₂ t₃ ∧ x.1 = t₃)) →
      x.1 = if G.Adj w₃ c₁ then w₃ else c₁ := by
    intro x hx hcond
    have hx' := (iso_map_piece_support e P₂ x).mp hx
    have hval : (e.symm x).1 = x.1 := rfl
    have h1 := hP₂_avoid (e.symm x) hx' (by
      rw [hval]
      rcases hcond with h | h | ⟨ha, h⟩ | ⟨ha, h⟩
      · exact Or.inr (Or.inl h)
      · exact Or.inl h
      · exact Or.inr (Or.inr (Or.inr ⟨hadj_w.mp ha, h⟩))
      · exact Or.inr (Or.inr (Or.inl ⟨hadj_t.mp ha, h⟩)))
    simpa [hval, hadj_w] using h1
  obtain ⟨L, hL, hv_ec, hu_ec, hz_ec⟩ :=
    c3_surgery_keep_keep_merge1 huv.symm hdv hdu hNu_s hNv_s htw.symm hc₁w₃.symm ht₃c₂.symm
      hL'_s (List.mem_map_of_mem hP₂_mem) hP₂_end_s hP₂_not_e1_s hP₂_not_e2_s hP₂_avoid_s
  refine ⟨L, hL, hu_ec, hv_ec, fun z => ?_⟩
  have h := hz_ec (e z); rw [hend_s z] at h
  simpa [e, bpC3Graph_symm_iso, hadj_w, hadj_t] using h

/-- Mirror of `c3_surgery_ext1_keep2`: `KEEP` side 1, `EXT` side 2 (`ec_G(u) = 2, ec_G(v) = 0`)! -/
theorem c3_surgery_keep1_ext2 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {u v c₁ c₂ t₃ w₃ : V}
    (huv : G.Adj u v) (hdu : G.degree u = 4) (hdv : G.degree v = 4)
    (hNu : G.neighborFinset u = {v, c₁, c₂, t₃})
    (hNv : G.neighborFinset v = {u, c₁, c₂, w₃})
    (htw : t₃ ≠ w₃) (ht₃c₂ : t₃ ≠ c₂) (hc₁w₃ : c₁ ≠ w₃)
    {L' : List (PathPiece (bpC3Graph G u v c₁ c₂ t₃ w₃ ht₃c₂ hc₁w₃))}
    (hL' : IsPathListDecomp (bpC3Graph G u v c₁ c₂ t₃ w₃ ht₃c₂ hc₁w₃) L')
    (hq2_ec2 : endCount L' ⟨if G.Adj c₁ w₃ then w₃ else c₁, by
      obtain ⟨_, huc1, _, _, huw3, hvc1, _, _, hvw3, _⟩ := c3_six_distinct huv hdu hdv hNu hNv htw
      split_ifs; exact ⟨huw3.symm, hvw3.symm⟩; exact ⟨huc1.symm, hvc1.symm⟩⟩ = 2) :
    let q₁ := if G.Adj t₃ c₂ then t₃ else c₂
    let q₂ := if G.Adj c₁ w₃ then w₃ else c₁
    ∃ L : List (PathPiece G),
      IsPathListDecomp G L ∧
      endCount L u = 2 ∧ endCount L v = 0 ∧
      (∀ z : {z : V // z ≠ u ∧ z ≠ v},
        endCount L z.1 =
          if z.1 = q₂ then 1
          else if z.1 = q₁ then endCount L' z + 1
          else endCount L' z) := by
  dsimp only
  let e := bpC3Graph_symm_iso (G := G) (u := u) (v := v) ht₃c₂ hc₁w₃
  classical
  obtain ⟨hL'_s, hend_s⟩ := iso_map_decomp e hL'
  have hNu_s : G.neighborFinset v = {u, c₂, c₁, w₃} := by
    rw [hNv]; ext z; simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor <;> (rintro (rfl | rfl | rfl | rfl) <;> simp)
  have hNv_s : G.neighborFinset u = {v, c₂, c₁, t₃} := by
    rw [hNu]; ext z; simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor <;> (rintro (rfl | rfl | rfl | rfl) <;> simp)
  have hadj_w : G.Adj w₃ c₁ ↔ G.Adj c₁ w₃ := G.adj_comm _ _
  have hadj_t : G.Adj c₂ t₃ ↔ G.Adj t₃ c₂ := G.adj_comm _ _
  have hq2_s : endCount (L'.map (iso_map_piece e)) ⟨if G.Adj w₃ c₁ then w₃ else c₁, by
      obtain ⟨_, _, hvc1, hvw3, _, _, huc1, huw3, _⟩ := c3_six_distinct huv.symm hdv hdu hNu_s hNv_s htw.symm
      split_ifs; exact ⟨hvw3.symm, huw3.symm⟩; exact ⟨hvc1.symm, huc1.symm⟩⟩ = 2 := by
    have h := hend_s ⟨if G.Adj c₁ w₃ then w₃ else c₁, by
      obtain ⟨_, huc1, _, _, huw3, hvc1, _, _, hvw3, _⟩ := c3_six_distinct huv hdu hdv hNu hNv htw
      split_ifs; exact ⟨huw3.symm, hvw3.symm⟩; exact ⟨huc1.symm, hvc1.symm⟩⟩
    rw [hq2_ec2] at h
    convert h using 2
    ext; simp [e, bpC3Graph_symm_iso, hadj_w]
  obtain ⟨Q, L_rest, hL, _, _, _, _, hv_ec, hu_ec, hz_ec⟩ :=
    c3_surgery_ext1_keep2 huv.symm hdv hdu hNu_s hNv_s htw.symm hc₁w₃.symm ht₃c₂.symm hL'_s hq2_s
  refine ⟨Q :: L_rest, hL, hu_ec, hv_ec, fun z => ?_⟩
  have h := hz_ec (e z); rw [hend_s z] at h
  simpa [e, bpC3Graph_symm_iso, hadj_w, hadj_t] using h

/-- Mirror of `c3_surgery_ext1_keep2_merge2`: `EXT` side 2 AND merge `Q` at `q₁`! -/
theorem c3_surgery_keep1_ext2_merge1 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {u v c₁ c₂ t₃ w₃ : V}
    (huv : G.Adj u v) (hdu : G.degree u = 4) (hdv : G.degree v = 4)
    (hNu : G.neighborFinset u = {v, c₁, c₂, t₃})
    (hNv : G.neighborFinset v = {u, c₁, c₂, w₃})
    (htw : t₃ ≠ w₃) (ht₃c₂ : t₃ ≠ c₂) (hc₁w₃ : c₁ ≠ w₃)
    {L' : List (PathPiece (bpC3Graph G u v c₁ c₂ t₃ w₃ ht₃c₂ hc₁w₃))}
    (hL' : IsPathListDecomp (bpC3Graph G u v c₁ c₂ t₃ w₃ ht₃c₂ hc₁w₃) L')
    (hq2_ec2 : endCount L' ⟨if G.Adj c₁ w₃ then w₃ else c₁, by
      obtain ⟨_, huc1, _, _, huw3, hvc1, _, _, hvw3, _⟩ := c3_six_distinct huv hdu hdv hNu hNv htw
      split_ifs; exact ⟨huw3.symm, hvw3.symm⟩; exact ⟨huc1.symm, hvc1.symm⟩⟩ = 2)
    {P₁ : PathPiece (bpC3Graph G u v c₁ c₂ t₃ w₃ ht₃c₂ hc₁w₃)}
    (hP₁_mem : P₁ ∈ L')
    (hP₁_end : (if G.Adj t₃ c₂ then t₃ else c₂) = P₁.fst.1 ∨
      (if G.Adj t₃ c₂ then t₃ else c₂) = P₁.snd.1)
    (hP₁_not_q2 : (if G.Adj c₁ w₃ then w₃ else c₁) ≠ P₁.fst.1 ∧
      (if G.Adj c₁ w₃ then w₃ else c₁) ≠ P₁.snd.1)
    (hP₁_not_e1 : s(t₃, c₂) ∉ Sym2.map Subtype.val '' P₁.walk.toSubgraph.edgeSet)
    (hP₁_not_e2 : s(c₁, w₃) ∉ Sym2.map Subtype.val '' P₁.walk.toSubgraph.edgeSet)
    (hP₁_avoid : ∀ x ∈ P₁.walk.support,
      (x.1 = c₂ ∨ x.1 = c₁ ∨ (G.Adj t₃ c₂ ∧ x.1 = t₃)) →
      x.1 = if G.Adj t₃ c₂ then t₃ else c₂) :
    let q₁ := if G.Adj t₃ c₂ then t₃ else c₂
    let q₂ := if G.Adj c₁ w₃ then w₃ else c₁
    ∃ L : List (PathPiece G),
      IsPathListDecomp G L ∧
      endCount L u = 2 ∧ endCount L v = 0 ∧
      (∀ z : {z : V // z ≠ u ∧ z ≠ v},
        endCount L z.1 =
          if z.1 = q₂ then 1
          else if z.1 = q₁ then endCount L' z - 1
          else endCount L' z) := by
  dsimp only
  let e := bpC3Graph_symm_iso (G := G) (u := u) (v := v) ht₃c₂ hc₁w₃
  classical
  obtain ⟨hL'_s, hend_s⟩ := iso_map_decomp e hL'
  have hNu_s : G.neighborFinset v = {u, c₂, c₁, w₃} := by
    rw [hNv]; ext z; simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor <;> (rintro (rfl | rfl | rfl | rfl) <;> simp)
  have hNv_s : G.neighborFinset u = {v, c₂, c₁, t₃} := by
    rw [hNu]; ext z; simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor <;> (rintro (rfl | rfl | rfl | rfl) <;> simp)
  have hadj_w : G.Adj w₃ c₁ ↔ G.Adj c₁ w₃ := G.adj_comm _ _
  have hadj_t : G.Adj c₂ t₃ ↔ G.Adj t₃ c₂ := G.adj_comm _ _
  have hq2_s : endCount (L'.map (iso_map_piece e)) ⟨if G.Adj w₃ c₁ then w₃ else c₁, by
      obtain ⟨_, _, hvc1, hvw3, _, _, huc1, huw3, _⟩ := c3_six_distinct huv.symm hdv hdu hNu_s hNv_s htw.symm
      split_ifs; exact ⟨hvw3.symm, huw3.symm⟩; exact ⟨hvc1.symm, huc1.symm⟩⟩ = 2 := by
    have h := hend_s ⟨if G.Adj c₁ w₃ then w₃ else c₁, by
      obtain ⟨_, huc1, _, _, huw3, hvc1, _, _, hvw3, _⟩ := c3_six_distinct huv hdu hdv hNu hNv htw
      split_ifs; exact ⟨huw3.symm, hvw3.symm⟩; exact ⟨huc1.symm, hvc1.symm⟩⟩
    rw [hq2_ec2] at h; convert h using 2; ext; simp [e, bpC3Graph_symm_iso, hadj_w]
  have hP₁_end_s : (if G.Adj c₂ t₃ then t₃ else c₂) = (iso_map_piece e P₁).fst.1 ∨
      (if G.Adj c₂ t₃ then t₃ else c₂) = (iso_map_piece e P₁).snd.1 := by
    simpa [e, bpC3Graph_symm_iso, iso_map_piece, hadj_t] using hP₁_end
  have hP₁_not_q2_s : (if G.Adj w₃ c₁ then w₃ else c₁) ≠ (iso_map_piece e P₁).fst.1 ∧
      (if G.Adj w₃ c₁ then w₃ else c₁) ≠ (iso_map_piece e P₁).snd.1 := by
    simpa [e, bpC3Graph_symm_iso, iso_map_piece, hadj_w] using hP₁_not_q2
  have hP₁_not_e1_s : s(w₃, c₁) ∉ Sym2.map Subtype.val '' (iso_map_piece e P₁).walk.toSubgraph.edgeSet := by
    rw [iso_map_piece_edgeSet]; rintro ⟨_, ⟨ed, hed, rfl⟩, heq⟩
    apply hP₁_not_e2; refine ⟨ed, hed, ?_⟩
    have : Sym2.map Subtype.val (Sym2.map e ed) = Sym2.map Subtype.val ed := by
      induction ed using Sym2.ind with | _ a b => rfl
    rw [← this, heq, Sym2.eq_swap]
  have hP₁_not_e2_s : s(c₂, t₃) ∉ Sym2.map Subtype.val '' (iso_map_piece e P₁).walk.toSubgraph.edgeSet := by
    rw [iso_map_piece_edgeSet]; rintro ⟨_, ⟨ed, hed, rfl⟩, heq⟩
    apply hP₁_not_e1; refine ⟨ed, hed, ?_⟩
    have : Sym2.map Subtype.val (Sym2.map e ed) = Sym2.map Subtype.val ed := by
      induction ed using Sym2.ind with | _ a b => rfl
    rw [← this, heq, Sym2.eq_swap]
  have hP₁_avoid_s : ∀ x ∈ (iso_map_piece e P₁).walk.support,
      (x.1 = c₂ ∨ x.1 = c₁ ∨ (G.Adj c₂ t₃ ∧ x.1 = t₃)) →
      x.1 = if G.Adj c₂ t₃ then t₃ else c₂ := by
    intro x hx hcond
    have hx' := (iso_map_piece_support e P₁ x).mp hx
    have hval : (e.symm x).1 = x.1 := rfl
    have h1 := hP₁_avoid (e.symm x) hx' (by
      rw [hval]; rcases hcond with h | h | ⟨ha, h⟩
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr ⟨hadj_t.mp ha, h⟩))
    simpa [hval, hadj_t] using h1
  obtain ⟨L, hL, hv_ec, hu_ec, hz_ec⟩ :=
    c3_surgery_ext1_keep2_merge2 huv.symm hdv hdu hNu_s hNv_s htw.symm hc₁w₃.symm ht₃c₂.symm
      hL'_s hq2_s (List.mem_map_of_mem hP₁_mem) hP₁_end_s hP₁_not_q2_s hP₁_not_e1_s hP₁_not_e2_s hP₁_avoid_s
  refine ⟨L, hL, hu_ec, hv_ec, fun z => ?_⟩
  have h := hz_ec (e z); rw [hend_s z] at h
  simpa [e, bpC3Graph_symm_iso, hadj_w, hadj_t] using h

/-- Mirror of `c3_surgery_ext_both_10`: `¬G.Adj t₃ c₂`, `G.Adj c₁ w₃`, `ec'(c₂') = 2`, `1 ≤ ec'(w₃')`! -/
theorem c3_surgery_ext_both_01 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {u v c₁ c₂ t₃ w₃ : V}
    (huv : G.Adj u v) (hdu : G.degree u = 4) (hdv : G.degree v = 4)
    (hNu : G.neighborFinset u = {v, c₁, c₂, t₃})
    (hNv : G.neighborFinset v = {u, c₁, c₂, w₃})
    (htw : t₃ ≠ w₃) (ht₃c₂ : t₃ ≠ c₂) (hc₁w₃ : c₁ ≠ w₃)
    (hne1 : ¬G.Adj t₃ c₂) (he2 : G.Adj c₁ w₃)
    {L' : List (PathPiece (bpC3Graph G u v c₁ c₂ t₃ w₃ ht₃c₂ hc₁w₃))}
    (hL' : IsPathListDecomp (bpC3Graph G u v c₁ c₂ t₃ w₃ ht₃c₂ hc₁w₃) L')
    (hc2_ec2 : endCount L' ⟨c₂, (c3_six_distinct huv hdu hdv hNu hNv htw).2.2.1.symm,
      (c3_six_distinct huv hdu hdv hNu hNv htw).2.2.2.2.2.2.1.symm⟩ = 2)
    (hw3_1 : 1 ≤ endCount L' ⟨w₃, (c3_six_distinct huv hdu hdv hNu hNv htw).2.2.2.2.1.symm,
      (c3_six_distinct huv hdu hdv hNu hNv htw).2.2.2.2.2.2.2.2.1.symm⟩) :
    ∃ L : List (PathPiece G),
      IsPathListDecomp G L ∧
      endCount L u = 2 ∧ endCount L v = 2 ∧
      (∀ z : {z : V // z ≠ u ∧ z ≠ v},
        endCount L z.1 = if z.1 = w₃ then endCount L' z - 1 else if z.1 = c₂ then 1 else endCount L' z) := by
  let e := bpC3Graph_symm_iso (G := G) (u := u) (v := v) ht₃c₂ hc₁w₃
  classical
  obtain ⟨hL'_s, hend_s⟩ := iso_map_decomp e hL'
  have hNu_s : G.neighborFinset v = {u, c₂, c₁, w₃} := by
    rw [hNv]; ext z; simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor <;> (rintro (rfl | rfl | rfl | rfl) <;> simp)
  have hNv_s : G.neighborFinset u = {v, c₂, c₁, t₃} := by
    rw [hNu]; ext z; simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor <;> (rintro (rfl | rfl | rfl | rfl) <;> simp)
  have hw3_s : 1 ≤ endCount (L'.map (iso_map_piece e)) ⟨w₃, (c3_six_distinct huv.symm hdv hdu hNu_s hNv_s htw.symm).2.2.2.1.symm,
      (c3_six_distinct huv.symm hdv hdu hNu_s hNv_s htw.symm).2.2.2.2.2.2.2.1.symm⟩ := by
    have h := hend_s ⟨w₃, (c3_six_distinct huv hdu hdv hNu hNv htw).2.2.2.2.1.symm,
      (c3_six_distinct huv hdu hdv hNu hNv htw).2.2.2.2.2.2.2.2.1.symm⟩
    have heq : e ⟨w₃, (c3_six_distinct huv hdu hdv hNu hNv htw).2.2.2.2.1.symm,
      (c3_six_distinct huv hdu hdv hNu hNv htw).2.2.2.2.2.2.2.2.1.symm⟩ =
      ⟨w₃, (c3_six_distinct huv.symm hdv hdu hNu_s hNv_s htw.symm).2.2.2.1.symm,
        (c3_six_distinct huv.symm hdv hdu hNu_s hNv_s htw.symm).2.2.2.2.2.2.2.1.symm⟩ := rfl
    rw [← heq, h]; exact hw3_1
  have hc2_s : endCount (L'.map (iso_map_piece e)) ⟨c₂, (c3_six_distinct huv.symm hdv hdu hNu_s hNv_s htw.symm).2.1.symm,
      (c3_six_distinct huv.symm hdv hdu hNu_s hNv_s htw.symm).2.2.2.2.2.1.symm⟩ = 2 := by
    have h := hend_s ⟨c₂, (c3_six_distinct huv hdu hdv hNu hNv htw).2.2.1.symm,
      (c3_six_distinct huv hdu hdv hNu hNv htw).2.2.2.2.2.2.1.symm⟩
    have heq : e ⟨c₂, (c3_six_distinct huv hdu hdv hNu hNv htw).2.2.1.symm,
      (c3_six_distinct huv hdu hdv hNu hNv htw).2.2.2.2.2.2.1.symm⟩ =
      ⟨c₂, (c3_six_distinct huv.symm hdv hdu hNu_s hNv_s htw.symm).2.1.symm,
        (c3_six_distinct huv.symm hdv hdu hNu_s hNv_s htw.symm).2.2.2.2.2.1.symm⟩ := rfl
    rw [← heq, h]; exact hc2_ec2
  obtain ⟨L, hL, hv_ec, hu_ec, hz_ec⟩ :=
    c3_surgery_ext_both_10 huv.symm hdv hdu hNu_s hNv_s htw.symm hc₁w₃.symm ht₃c₂.symm
      he2.symm (fun h => hne1 h.symm) hL'_s hw3_s hc2_s
  refine ⟨L, hL, hu_ec, hv_ec, fun z => ?_⟩
  have h := hz_ec (e z); rw [hend_s z] at h; exact h

/-! ## 3. `K5MinusE_clean_decomp3` & Universal `excGraph_exists_piece_avoid` -/

private lemma sym2_ne {V : Type*} {a b c d : V} (h1 : a ≠ c ∨ b ≠ d) (h2 : a ≠ d ∨ b ≠ c) :
    s(a, b) ≠ s(c, d) := by
  intro h
  rcases sym2_eq_iff_or.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact h1.elim (fun hc => hc rfl) (fun hc => hc rfl)
  · exact h2.elim (fun hc => hc rfl) (fun hc => hc rfl)

/-- Explicit clean decomposition of `K₅ - e` containing the single-edge piece `P1 = [e₁ - e₂]`,
with `evenSupport = {e₁, e₂}`! -/
theorem K5MinusE_clean_decomp3 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hcard : Fintype.card V = 5) {oa ob e₁ e₂ e₃ : V}
    (hoab : oa ≠ ob) (hnadj : ¬G.Adj oa ob)
    (hfull : ∀ u v : V, u ≠ v → s(u, v) ≠ s(oa, ob) → G.Adj u v)
    (hoae1 : oa ≠ e₁) (hoae2 : oa ≠ e₂) (hoae3 : oa ≠ e₃)
    (hobe1 : ob ≠ e₁) (hobe2 : ob ≠ e₂) (hobe3 : ob ≠ e₃)
    (he12 : e₁ ≠ e₂) (he13 : e₁ ≠ e₃) (he23 : e₂ ≠ e₃) :
    let adj' : ∀ {x y : V}, x ≠ y → s(x, y) ≠ s(oa, ob) → G.Adj x y := fun h1 h2 => hfull _ _ h1 h2
    let P1 := mkP1 (adj' he12 (sym2_ne (Or.inl hoae1.symm) (Or.inl hobe1.symm)))
    let P2 := mkP4
      (adj' hoae1 (sym2_ne (Or.inr hobe1.symm) (Or.inl hoab)))
      (adj' he13 (sym2_ne (Or.inl hoae1.symm) (Or.inl hobe1.symm)))
      (adj' he23.symm (sym2_ne (Or.inl hoae3.symm) (Or.inl hobe3.symm)))
      (adj' hobe2.symm (sym2_ne (Or.inl hoae2.symm) (Or.inl hobe2.symm)))
      hoae3 hoae2 hoab he12 hobe1.symm hobe3.symm
    let P3 := mkP4
      (adj' hobe1.symm (sym2_ne (Or.inl hoae1.symm) (Or.inl hobe1.symm)))
      (adj' hobe3 (sym2_ne (Or.inl hoab.symm) (Or.inr hoae3.symm)))
      (adj' hoae3.symm (sym2_ne (Or.inl hoae3.symm) (Or.inl hobe3.symm)))
      (adj' hoae2 (sym2_ne (Or.inr hobe2.symm) (Or.inl hoab)))
      he13 hoae1.symm he12 hoab.symm hobe2 he23.symm
    IsCleanDecomp G [P1, P2, P3] ∧
    evenSupport G [P1, P2, P3] = {e₁, e₂} ∧
    (∀ z, z ∈ P1.walk.support ↔ z = e₁ ∨ z = e₂) := by
  let adj' : ∀ {x y : V}, x ≠ y → s(x, y) ≠ s(oa, ob) → G.Adj x y := fun h1 h2 => hfull _ _ h1 h2
  let P1 := mkP1 (adj' he12 (sym2_ne (Or.inl hoae1.symm) (Or.inl hobe1.symm)))
  let P2 := mkP4
    (adj' hoae1 (sym2_ne (Or.inr hobe1.symm) (Or.inl hoab)))
    (adj' he13 (sym2_ne (Or.inl hoae1.symm) (Or.inl hobe1.symm)))
    (adj' he23.symm (sym2_ne (Or.inl hoae3.symm) (Or.inl hobe3.symm)))
    (adj' hobe2.symm (sym2_ne (Or.inl hoae2.symm) (Or.inl hobe2.symm)))
    hoae3 hoae2 hoab he12 hobe1.symm hobe3.symm
  let P3 := mkP4
    (adj' hobe1.symm (sym2_ne (Or.inl hoae1.symm) (Or.inl hobe1.symm)))
    (adj' hobe3 (sym2_ne (Or.inl hoab.symm) (Or.inr hoae3.symm)))
    (adj' hoae3.symm (sym2_ne (Or.inl hoae3.symm) (Or.inl hobe3.symm)))
    (adj' hoae2 (sym2_ne (Or.inr hobe2.symm) (Or.inl hoab)))
    he13 hoae1.symm he12 hoab.symm hobe2 he23.symm
  have h1e : P1.walk.toSubgraph.edgeSet = {s(e₁, e₂)} := mkP1_edgeSet _
  have h2e : P2.walk.toSubgraph.edgeSet = {s(oa, e₁), s(e₁, e₃), s(e₃, e₂), s(e₂, ob)} := mkP4_edgeSet _ _ _ _ _ _ _ _ _ _
  have h3e : P3.walk.toSubgraph.edgeSet = {s(e₁, ob), s(ob, e₃), s(e₃, oa), s(oa, e₂)} := mkP4_edgeSet _ _ _ _ _ _ _ _ _ _
  have hdisj : PairwiseEdgeDisj [P1, P2, P3] := pairwiseEdgeDisj_three
    (by rw [h1e, h2e, Set.disjoint_left]; rintro e rfl (h | h | h | h) <;>
        rcases sym2_eq_iff_or.mp h with ⟨hA, hB⟩ | ⟨hA, hB⟩ <;> ((try subst hA); (try subst hB); contradiction))
    (by rw [h1e, h3e, Set.disjoint_left]; rintro e rfl (h | h | h | h) <;>
        rcases sym2_eq_iff_or.mp h with ⟨hA, hB⟩ | ⟨hA, hB⟩ <;> ((try subst hA); (try subst hB); contradiction))
    (by rw [h2e, h3e, Set.disjoint_left]; rintro e (rfl | rfl | rfl | rfl) (h | h | h | h) <;>
        rcases sym2_eq_iff_or.mp h with ⟨hA, hB⟩ | ⟨hA, hB⟩ <;> ((try subst hA); (try subst hB); contradiction))
  have hexh := card5_exhaust hcard hoab hoae1 hoae2 hoae3 hobe1 hobe2 hobe3 he12 he13 he23
  have hunion : edgeUnion [P1, P2, P3] = G.edgeSet := by
    rw [edgeUnion_cons, edgeUnion_cons, edgeUnion_cons,
      show edgeUnion ([] : List (PathPiece G)) = ∅ by simp [edgeUnion], Set.union_empty, h1e, h2e, h3e]
    ext e
    simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro (rfl | (rfl | rfl | rfl | rfl) | (rfl | rfl | rfl | rfl))
      · exact adj' he12 (sym2_ne (Or.inl hoae1.symm) (Or.inl hobe1.symm))
      · exact adj' hoae1 (sym2_ne (Or.inr hobe1.symm) (Or.inl hoab))
      · exact adj' he13 (sym2_ne (Or.inl hoae1.symm) (Or.inl hobe1.symm))
      · exact adj' he23.symm (sym2_ne (Or.inl hoae3.symm) (Or.inl hobe3.symm))
      · exact adj' hobe2.symm (sym2_ne (Or.inl hoae2.symm) (Or.inl hobe2.symm))
      · exact adj' hobe1.symm (sym2_ne (Or.inl hoae1.symm) (Or.inl hobe1.symm))
      · exact adj' hobe3 (sym2_ne (Or.inl hoab.symm) (Or.inr hoae3.symm))
      · exact adj' hoae3.symm (sym2_ne (Or.inl hoae3.symm) (Or.inl hobe3.symm))
      · exact adj' hoae2 (sym2_ne (Or.inr hobe2.symm) (Or.inl hoab))
    · induction e using Sym2.ind with | _ a b =>
      intro hab
      have hne : a ≠ b := hab.ne
      rcases hexh a with rfl | rfl | rfl | rfl | rfl <;>
        rcases hexh b with rfl | rfl | rfl | rfl | rfl
      · exact absurd rfl hne
      · exact absurd hab hnadj
      · exact Or.inr (Or.inl (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl Sym2.eq_swap))))
      · exact absurd hab.symm hnadj
      · exact absurd rfl hne
      · exact Or.inr (Or.inr (Or.inl Sym2.eq_swap))
      · exact Or.inr (Or.inl (Or.inr (Or.inr (Or.inr Sym2.eq_swap))))
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inl (Or.inl Sym2.eq_swap))
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact absurd rfl hne
      · exact Or.inl rfl
      · exact Or.inr (Or.inl (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr Sym2.eq_swap))))
      · exact Or.inr (Or.inl (Or.inr (Or.inr (Or.inr rfl))))
      · exact Or.inl Sym2.eq_swap
      · exact absurd rfl hne
      · exact Or.inr (Or.inl (Or.inr (Or.inr (Or.inl Sym2.eq_swap))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      · exact Or.inr (Or.inr (Or.inr (Or.inl Sym2.eq_swap)))
      · exact Or.inr (Or.inl (Or.inr (Or.inl Sym2.eq_swap)))
      · exact Or.inr (Or.inl (Or.inr (Or.inr (Or.inl rfl))))
      · exact absurd rfl hne
  have hdeg := fun v => isK5MinusE_degree hcard hoab hnadj hfull v
  have hec : ∀ v : V, endCount [P1, P2, P3] v =
      if v = oa ∨ v = ob then 1 else if v = e₁ ∨ v = e₂ then 2 else 0 := by
    intro v
    have hstep : endCount [P1, P2, P3] v =
        (if v = e₁ ∨ v = e₂ then 1 else 0) + (if v = oa ∨ v = ob then 1 else 0) +
        (if v = e₁ ∨ v = e₂ then 1 else 0) := by
      rw [endCount_cons_eq, endCount_cons_eq, endCount_cons_eq, show endCount ([] : List (PathPiece G)) v = 0 by rfl]
      change 0 + (if v = e₁ ∨ v = e₂ then 1 else 0) + (if v = oa ∨ v = ob then 1 else 0) +
        (if v = e₁ ∨ v = e₂ then 1 else 0) = _
      omega
    rw [hstep]
    rcases hexh v with rfl | rfl | rfl | rfl | rfl <;>
      simp [hoab, hoae1, hoae2, hobe1, hobe2, he12,
        hoab.symm, hoae1.symm, hoae2.symm, hoae3.symm, hobe1.symm, hobe2.symm, hobe3.symm,
        he12.symm, he13.symm, he23.symm]
  have hcl : IsCleanDecomp G [P1, P2, P3] := by
    refine ⟨⟨hdisj, hunion⟩, ?_, ?_⟩
    · intro v hv
      rw [hec v]; have hd := hdeg v
      by_cases h : v = oa ∨ v = ob
      · rw [if_pos h]
      · rw [if_neg h] at hd; rw [hd] at hv; exact absurd hv (by decide)
    · intro v hv
      rw [hec v]; have hd := hdeg v
      by_cases h : v = oa ∨ v = ob
      · rw [if_pos h] at hd; rw [hd] at hv; exact absurd hv (by decide)
      · rw [if_neg h]; split_ifs <;> [exact Or.inr rfl; exact Or.inl rfl]
  refine ⟨hcl, ?_, ?_⟩
  · ext v
    rw [mem_evenSupport, hec v, hdeg v]
    have hev4 : Even 4 := by decide
    have hnev3 : ¬Even 3 := by decide
    rcases hexh v with rfl | rfl | rfl | rfl | rfl <;>
      simp [hev4, hnev3, hoab, hoae1, hoae2, hobe1, hobe2, he12,
        hoab.symm, hoae1.symm, hoae2.symm, hoae3.symm, hobe1.symm, hobe2.symm, hobe3.symm,
        he12.symm, he13.symm, he23.symm]
  · intro z; simp [mkP1]

/-- Helper: extract remaining 3 distinct vertices from a 5-vertex type given 2 distinct vertices. -/
lemma fin5_other3 {W : Type*} [Fintype W] [DecidableEq W]
    (hcard : Fintype.card W = 5) {a b : W} (hab : a ≠ b) :
    ∃ c d e : W, a ≠ c ∧ a ≠ d ∧ a ≠ e ∧ b ≠ c ∧ b ≠ d ∧ b ≠ e ∧ c ≠ d ∧ c ≠ e ∧ d ≠ e := by
  let S : Finset W := Finset.univ.erase a |>.erase b
  have hS : S.card = 3 := by
    have hb_in : b ∈ (Finset.univ : Finset W).erase a := Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ _⟩
    rw [Finset.card_erase_of_mem hb_in, Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, hcard]
  obtain ⟨c, d, e, hcd, hce, hde, hSeq⟩ := Finset.card_eq_three.mp hS
  have hmem : ∀ z, z ∈ ({c, d, e} : Finset W) → z ≠ a ∧ z ≠ b := fun z hz => by
    have := hSeq ▸ hz
    rw [Finset.mem_erase, Finset.mem_erase] at this
    exact ⟨this.2.1, this.1⟩
  have hc := hmem c (by simp); have hd := hmem d (by simp); have he := hmem e (by simp)
  exact ⟨c, d, e, hc.1.symm, hd.1.symm, he.1.symm, hc.2.symm, hd.2.symm, he.2.symm, hcd, hce, hde⟩

/-- Helper: extract remaining 1 distinct vertex from a 3-vertex type given 2 distinct vertices. -/
lemma fin3_other1 {W : Type*} [Fintype W] [DecidableEq W]
    (hcard : Fintype.card W = 3) {a b : W} (hab : a ≠ b) :
    ∃ c : W, a ≠ c ∧ b ≠ c := by
  let S : Finset W := Finset.univ.erase a |>.erase b
  have hS : S.card = 1 := by
    have hb_in : b ∈ (Finset.univ : Finset W).erase a := Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ _⟩
    rw [Finset.card_erase_of_mem hb_in, Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, hcard]
  obtain ⟨c, hSeq⟩ := Finset.card_eq_one.mp hS
  have hc : c ∈ S := hSeq ▸ Finset.mem_singleton_self c
  rw [Finset.mem_erase, Finset.mem_erase] at hc
  exact ⟨c, hc.2.1.symm, hc.1.symm⟩

/-- **Universal Exception-Graph Piece-Avoidance Lemma (`excGraph_exists_piece_avoid`):**
On ANY exception graph `H ∈ {K₃, K₅, K₅ - e}` and ANY two distinct vertices `q ≠ bad` of `H`,
there exists a clean decomposition `Lc` of `H` such that:
1. `2 * (evenSupport H Lc).card ≤ (evenVerts H).card + 1`,
2. If `Even (H.degree q)`, then `q ∈ evenSupport H Lc`,
3. Some `P ∈ Lc` has `q` as an endpoint and avoids `bad`! -/
theorem excGraph_exists_piece_avoid {W : Type*} [Fintype W] [DecidableEq W]
    {H : SimpleGraph W} [DecidableRel H.Adj]
    (hexc : IsExcGraph H) {q bad : W} (hqb : q ≠ bad) :
    ∃ Lc : List (PathPiece H), IsCleanDecomp H Lc ∧
      2 * (evenSupport H Lc).card ≤ (Finset.univ.filter (fun v : W => Even (H.degree v))).card + 1 ∧
      (Even (H.degree q) → q ∈ evenSupport H Lc) ∧
      ∃ P ∈ Lc, (q = P.fst ∨ q = P.snd) ∧ bad ∉ P.walk.support := by
  rcases hexc with hK3 | hK5 | hK5me
  · obtain ⟨c, hqc, hbc⟩ := fin3_other1 hK3.1 hqb
    obtain ⟨hcl, hsupp, hnot⟩ := K3_clean_decomp hK3 hqb.symm hbc hqc
    have hev : (Finset.univ.filter (fun v : W => Even (H.degree v))).card = 3 := by
      have : Finset.univ.filter (fun v : W => Even (H.degree v)) = Finset.univ := by
        ext v; simp [isK3_degree hK3 v]
      rw [this, Finset.card_univ, hK3.1]
    refine ⟨_, hcl, ?_, ?_, _, List.mem_cons_self, Or.inl rfl, hnot⟩
    · rw [hsupp, Finset.card_pair hqc, hev]
    · intro _; rw [hsupp]; simp
  · obtain ⟨s1, s2, z1, hqs1, hqs2, hqz1, hbs1, hbs2, hbz1, hs12, hs1z1, hs2z1⟩ := fin5_other3 hK5.1 hqb
    obtain ⟨hcl, hsupp, hnot, _⟩ :=
      K5_clean_decomp hK5 hbz1 hqb.symm hbs1 hbs2 hqz1.symm hs1z1.symm hs2z1.symm hqs1 hqs2 hs12
    have hev : (Finset.univ.filter (fun v : W => Even (H.degree v))).card = 5 := by
      have : Finset.univ.filter (fun v : W => Even (H.degree v)) = Finset.univ := by
        ext v; simp [isK5_degree hK5 v, show Even 4 by decide]
      rw [this, Finset.card_univ, hK5.1]
    have hcard3 : ({q, s1, s2} : Finset W).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hqs1, hqs2]), Finset.card_pair hs12]
    refine ⟨_, hcl, ?_, ?_, _, by simp, Or.inl rfl, hnot⟩
    · rw [hsupp, hcard3, hev]
    · intro _; rw [hsupp]; simp
  · obtain ⟨hcard, oa, ob, hoab, hnadj, hfull⟩ := hK5me
    obtain ⟨e1, e2, e3, hoae1, hoae2, hoae3, hobe1, hobe2, hobe3, he12, he13, he23⟩ := fin5_other3 hcard hoab
    have hdeg := fun v => isK5MinusE_degree hcard hoab hnadj hfull v
    have hexh := card5_exhaust hcard hoab hoae1 hoae2 hoae3 hobe1 hobe2 hobe3 he12 he13 he23
    have hev_card : (Finset.univ.filter (fun v : W => Even (H.degree v))).card = 3 := by
      have hev4 : Even 4 := by decide
      have hnev3 : ¬Even 3 := by decide
      have : Finset.univ.filter (fun v : W => Even (H.degree v)) = {e1, e2, e3} := by
        ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
        rw [hdeg v]
        rcases hexh v with rfl | rfl | rfl | rfl | rfl <;>
          simp [hev4, hnev3, hoab, hoae1, hoae2, hoae3, hobe1, hobe2, hobe3, he12, he13, he23,
            hoab.symm, hoae1.symm, hoae2.symm, hoae3.symm, hobe1.symm, hobe2.symm, hobe3.symm,
            he12.symm, he13.symm, he23.symm]
      rw [this, Finset.card_insert_of_notMem (by simp [he12, he13]), Finset.card_pair he23]
    -- Helper: run `K5MinusE_clean_decomp1` with arbitrary labeling `(oa', ob', a1, a2, a3)`
    have runD1 : ∀ (oa' ob' a1 a2 a3 : W),
        oa' ≠ ob' → ¬H.Adj oa' ob' → (∀ u v, u ≠ v → s(u, v) ≠ s(oa', ob') → H.Adj u v) →
        oa' ≠ a1 → oa' ≠ a2 → oa' ≠ a3 → ob' ≠ a1 → ob' ≠ a2 → ob' ≠ a3 →
        a1 ≠ a2 → a1 ≠ a3 → a2 ≠ a3 →
        (q = oa' ∨ q = a2) → (bad = ob' ∨ bad = a3) →
        ∃ Lc : List (PathPiece H), IsCleanDecomp H Lc ∧
          2 * (evenSupport H Lc).card ≤ 3 + 1 ∧
          (Even (H.degree q) → q ∈ evenSupport H Lc) ∧
          ∃ P ∈ Lc, (q = P.fst ∨ q = P.snd) ∧ bad ∉ P.walk.support := by
      intro oa' ob' a1 a2 a3 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 hq hb
      obtain ⟨hcl, hsupp, hnob, hne3, _⟩ :=
        K5MinusE_clean_decomp1 hcard h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
      refine ⟨_, hcl, by rw [hsupp, Finset.card_pair h10], ?_, _, List.mem_cons_self, ?_, ?_⟩
      · intro hev_q
        rw [hsupp]
        rcases hq with hqo | hqa
        · have hd := isK5MinusE_degree hcard h1 h2 h3 oa'
          simp only [true_or, ↓reduceIte] at hd; rw [hqo, hd] at hev_q; exact absurd hev_q (by decide)
        · rw [hqa]; simp
      · rcases hq with hqo | hqa; exact Or.inl hqo; exact Or.inr hqa
      · rcases hb with hbo | hba; exact hbo ▸ hnob; exact hba ▸ hne3
    have hfull_sw : ∀ u v : W, u ≠ v → s(u, v) ≠ s(ob, oa) → H.Adj u v := fun u v h1 h2 =>
      hfull u v h1 (by rwa [Sym2.eq_swap (a := oa) (b := ob)])
    have runD2 : ∀ (a1 a2 a3 : W),
        oa ≠ a1 → oa ≠ a2 → oa ≠ a3 → ob ≠ a1 → ob ≠ a2 → ob ≠ a3 →
        a1 ≠ a2 → a1 ≠ a3 → a2 ≠ a3 →
        q = a1 → (bad = oa ∨ bad = ob) →
        ∃ Lc : List (PathPiece H), IsCleanDecomp H Lc ∧
          2 * (evenSupport H Lc).card ≤ 3 + 1 ∧
          (Even (H.degree q) → q ∈ evenSupport H Lc) ∧
          ∃ P ∈ Lc, (q = P.fst ∨ q = P.snd) ∧ bad ∉ P.walk.support := by
      intro a1 a2 a3 h4 h5 h6 h7 h8 h9 h10 h11 h12 hq hb
      obtain ⟨hcl, hsupp, hnoa, hnob⟩ :=
        K5MinusE_clean_decomp2 hcard hoab hnadj hfull h4 h5 h6 h7 h8 h9 h10 h11 h12
      refine ⟨_, hcl, by rw [hsupp, Finset.card_pair h10], ?_, _,
        List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self), Or.inl hq, ?_⟩
      · intro _; rw [hsupp, hq]; simp
      · rcases hb with hba | hbb; exact hba ▸ hnoa; exact hbb ▸ hnob
    rw [hev_card]
    rcases hexh q with hq | hq | hq | hq | hq <;> rcases hexh bad with hb | hb | hb | hb | hb
    · exact absurd (hq.trans hb.symm) hqb
    · exact runD1 oa ob e1 e2 e3 hoab hnadj hfull hoae1 hoae2 hoae3 hobe1 hobe2 hobe3 he12 he13 he23 (Or.inl hq) (Or.inl hb)
    · exact runD1 oa ob e2 e3 e1 hoab hnadj hfull hoae2 hoae3 hoae1 hobe2 hobe3 hobe1 he23 he12.symm he13.symm (Or.inl hq) (Or.inr hb)
    · exact runD1 oa ob e1 e3 e2 hoab hnadj hfull hoae1 hoae3 hoae2 hobe1 hobe3 hobe2 he13 he12 he23.symm (Or.inl hq) (Or.inr hb)
    · exact runD1 oa ob e1 e2 e3 hoab hnadj hfull hoae1 hoae2 hoae3 hobe1 hobe2 hobe3 he12 he13 he23 (Or.inl hq) (Or.inr hb)
    · exact runD1 ob oa e1 e2 e3 hoab.symm (fun h => hnadj h.symm) hfull_sw hobe1 hobe2 hobe3 hoae1 hoae2 hoae3 he12 he13 he23 (Or.inl hq) (Or.inl hb)
    · exact absurd (hq.trans hb.symm) hqb
    · exact runD1 ob oa e2 e3 e1 hoab.symm (fun h => hnadj h.symm) hfull_sw hobe2 hobe3 hobe1 hoae2 hoae3 hoae1 he23 he12.symm he13.symm (Or.inl hq) (Or.inr hb)
    · exact runD1 ob oa e1 e3 e2 hoab.symm (fun h => hnadj h.symm) hfull_sw hobe1 hobe3 hobe2 hoae1 hoae3 hoae2 he13 he12 he23.symm (Or.inl hq) (Or.inr hb)
    · exact runD1 ob oa e1 e2 e3 hoab.symm (fun h => hnadj h.symm) hfull_sw hobe1 hobe2 hobe3 hoae1 hoae2 hoae3 he12 he13 he23 (Or.inl hq) (Or.inr hb)
    · exact runD2 e1 e2 e3 hoae1 hoae2 hoae3 hobe1 hobe2 hobe3 he12 he13 he23 hq (Or.inl hb)
    · exact runD2 e1 e2 e3 hoae1 hoae2 hoae3 hobe1 hobe2 hobe3 he12 he13 he23 hq (Or.inr hb)
    · exact absurd (hq.trans hb.symm) hqb
    · exact runD1 oa ob e3 e1 e2 hoab hnadj hfull hoae3 hoae1 hoae2 hobe3 hobe1 hobe2 he13.symm he23.symm he12 (Or.inr hq) (Or.inr hb)
    · exact runD1 oa ob e2 e1 e3 hoab hnadj hfull hoae2 hoae1 hoae3 hobe2 hobe1 hobe3 he12.symm he23 he13 (Or.inr hq) (Or.inr hb)
    · exact runD2 e2 e1 e3 hoae2 hoae1 hoae3 hobe2 hobe1 hobe3 he12.symm he23 he13 hq (Or.inl hb)
    · exact runD2 e2 e1 e3 hoae2 hoae1 hoae3 hobe2 hobe1 hobe3 he12.symm he23 he13 hq (Or.inr hb)
    · exact runD1 oa ob e3 e2 e1 hoab hnadj hfull hoae3 hoae2 hoae1 hobe3 hobe2 hobe1 he23.symm he13.symm he12.symm (Or.inr hq) (Or.inr hb)
    · exact absurd (hq.trans hb.symm) hqb
    · exact runD1 oa ob e1 e2 e3 hoab hnadj hfull hoae1 hoae2 hoae3 hobe1 hobe2 hobe3 he12 he13 he23 (Or.inr hq) (Or.inr hb)
    · exact runD2 e3 e1 e2 hoae3 hoae1 hoae2 hobe3 hobe1 hobe2 he13.symm he23.symm he12 hq (Or.inl hb)
    · exact runD2 e3 e1 e2 hoae3 hoae1 hoae2 hobe3 hobe1 hobe2 he13.symm he23.symm he12 hq (Or.inr hb)
    · exact runD1 oa ob e2 e3 e1 hoab hnadj hfull hoae2 hoae3 hoae1 hobe2 hobe3 hobe1 he23 he12.symm he13.symm (Or.inr hq) (Or.inr hb)
    · exact runD1 oa ob e1 e3 e2 hoab hnadj hfull hoae1 hoae3 hoae2 hobe1 hobe3 hobe2 he13 he12 he23.symm (Or.inr hq) (Or.inr hb)
    · exact absurd (hq.trans hb.symm) hqb

/-! ## 4. Connected `exc_full` `G'` Solver (`c3_connected_exc_win`) -/

/-- **Connected `exc_full` `G'` Solver (`c3_connected_exc_win`):**
When `G' = bpC3Graph G u v c₁ c₂ t₃ w₃` is an exception graph (`K₃`, `K₅`, or `K₅ - e`),
`Δ(G) ≤ 5`, and `NoRule2 G B₀`, returns a clean decomposition `L'` of `G'` together with a
mergeable piece `P ∈ L'` at `q₁` OR `q₂` (or a direct `KEEP/KEEP` win when `q₁ ∉ B₀` / `q₂ ∉ B₀`)!
Specifically, returns a clean decomposition `L` of `G` with `2 * (B₀ ∩ evenSupport G L).card ≤ B₀.card`
directly! -/
theorem c3_connected_exc_win {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hΔ : ∀ v : V, G.degree v ≤ 5)
    {B₀ : Finset V} (hB₀ : ∀ v ∈ B₀, Even (G.degree v)) (hNR2 : NoRule2 G B₀)
    {u v c₁ c₂ t₃ w₃ : V}
    (huv : G.Adj u v) (hdu : G.degree u = 4) (hdv : G.degree v = 4)
    (hNu : G.neighborFinset u = {v, c₁, c₂, t₃})
    (hNv : G.neighborFinset v = {u, c₁, c₂, w₃})
    (htw : t₃ ≠ w₃) (ht₃c₂ : t₃ ≠ c₂) (hc₁w₃ : c₁ ≠ w₃)
    [DecidableRel (bpC3Graph G u v c₁ c₂ t₃ w₃ ht₃c₂ hc₁w₃).Adj]
    (hexc : IsExcGraph (bpC3Graph G u v c₁ c₂ t₃ w₃ ht₃c₂ hc₁w₃))
    (hnot0A : ¬(G.Adj t₃ c₂ ∧ Even (G.degree t₃) ∧ v ∉ B₀ ∧ t₃ ∈ B₀))
    (hnot0B : ¬(G.Adj c₁ w₃ ∧ Even (G.degree w₃) ∧ u ∉ B₀ ∧ w₃ ∈ B₀))
    (hfull_B0' : ∀ z : {z : V // z ≠ u ∧ z ≠ v},
      Even ((bpC3Graph G u v c₁ c₂ t₃ w₃ ht₃c₂ hc₁w₃).degree z) →
      (if z.1 = (if G.Adj t₃ c₂ then t₃ else c₂) then Odd (G.degree z.1) ∧ v ∈ B₀
       else if z.1 = (if G.Adj c₁ w₃ then w₃ else c₁) then Odd (G.degree z.1) ∧ u ∈ B₀
       else z.1 ∈ B₀)) :
    HalfCleanAt G B₀ := by
  let G' := bpC3Graph G u v c₁ c₂ t₃ w₃ ht₃c₂ hc₁w₃
  obtain ⟨huv_ne, huc1, huc2, hut3, huw3, hvc1, hvc2, hvt3, hvw3, hc12, hc1t3, _, hc2t3, hc2w3, _⟩ :=
    c3_six_distinct huv hdu hdv hNu hNv htw
  let c1' : {z : V // z ≠ u ∧ z ≠ v} := ⟨c₁, huc1.symm, hvc1.symm⟩
  let c2' : {z : V // z ≠ u ∧ z ≠ v} := ⟨c₂, huc2.symm, hvc2.symm⟩
  let t3' : {z : V // z ≠ u ∧ z ≠ v} := ⟨t₃, hut3.symm, hvt3.symm⟩
  let w3' : {z : V // z ≠ u ∧ z ≠ v} := ⟨w₃, huw3.symm, hvw3.symm⟩
  have h4ne : c1' ≠ c2' ∧ c1' ≠ t3' ∧ c1' ≠ w3' ∧ c2' ≠ t3' ∧ c2' ≠ w3' ∧ t3' ≠ w3' :=
    ⟨fun h => hc12 (congrArg Subtype.val h), fun h => hc1t3 (congrArg Subtype.val h),
     fun h => hc₁w₃ (congrArg Subtype.val h), fun h => hc2t3 (congrArg Subtype.val h),
     fun h => hc2w3 (congrArg Subtype.val h), fun h => htw (congrArg Subtype.val h)⟩
  have hcard_ge4 : 4 ≤ Fintype.card {z : V // z ≠ u ∧ z ≠ v} := by
    have hsub : ({c1', c2', t3', w3'} : Finset {z : V // z ≠ u ∧ z ≠ v}) ⊆ Finset.univ := Finset.subset_univ _
    have h4 : ({c1', c2', t3', w3'} : Finset {z : V // z ≠ u ∧ z ≠ v}).card = 4 := by
      rw [Finset.card_insert_of_notMem (by simp [h4ne.1, h4ne.2.1, h4ne.2.2.1]),
        Finset.card_insert_of_notMem (by simp [h4ne.2.2.2.1, h4ne.2.2.2.2.1]),
        Finset.card_pair h4ne.2.2.2.2.2]
    simpa [h4] using Finset.card_le_card hsub
  have hu_adj : ∀ z ∈ ({v, c₁, c₂, t₃} : Finset V), G.Adj u z := fun z hz =>
    (mem_neighborFinset G u z).mp (hNu.symm ▸ hz)
  have hv_adj : ∀ z ∈ ({u, c₁, c₂, w₃} : Finset V), G.Adj v z := fun z hz =>
    (mem_neighborFinset G v z).mp (hNv.symm ▸ hz)
  have hdeg_ex := bpC3Graph_degree_exact huv hdu hdv hNu hNv htw ht₃c₂ hc₁w₃
  have hdeg_c1' : G'.degree c1' = if G.Adj c₁ w₃ then G.degree c₁ - 2 else G.degree c₁ - 1 := by
    have h := hdeg_ex c1'
    simp only [c1', hc1t3, hc12, hc₁w₃, ↓reduceIte] at h; exact h
  have hdeg_c2' : G'.degree c2' = if G.Adj t₃ c₂ then G.degree c₂ - 2 else G.degree c₂ - 1 := by
    have h := hdeg_ex c2'
    simp only [c2', hc2t3, ↓reduceIte] at h; exact h
  have hdeg_t3' : G'.degree t3' = if G.Adj t₃ c₂ then G.degree t₃ - 1 else G.degree t₃ := by
    have h := hdeg_ex t3'
    simp only [t3', ↓reduceIte] at h; exact h
  have hdeg_w3' : G'.degree w3' = if G.Adj c₁ w₃ then G.degree w₃ - 1 else G.degree w₃ := by
    have h := hdeg_ex w3'
    simp only [w3', htw.symm, hc2w3.symm, ↓reduceIte] at h; exact h
  let q₁ := if G.Adj t₃ c₂ then t₃ else c₂
  let q₂ := if G.Adj c₁ w₃ then w₃ else c₁
  let q1' : {z : V // z ≠ u ∧ z ≠ v} := if G.Adj t₃ c₂ then t3' else c2'
  let q2' : {z : V // z ≠ u ∧ z ≠ v} := if G.Adj c₁ w₃ then w3' else c1'
  have hq1'_val : q1'.1 = q₁ := by dsimp [q1', q₁]; split_ifs <;> rfl
  have hq2'_val : q2'.1 = q₂ := by dsimp [q2', q₂]; split_ifs <;> rfl
  have hq12 : q₁ ≠ q₂ := by
    dsimp [q₁, q₂]; split_ifs; exact htw; exact hc1t3.symm; exact hc2w3; exact hc12.symm
  -- Helper: given clean `L'` of `G'` and `L` of `G` with `IsPathListDecomp G L`, `endCount L u = 0`, `endCount L v = 0`,
  -- and exact `endCount L z.1` formula, verify `HalfCleanAt G B₀`!
  -- Actually even cleaner: prove the direct card bound for `merge1`, `merge2`, and `keep_keep`!
  have hB0_card_eq : ∀ (L : List (PathPiece G)),
      IsPathListDecomp G L → endCount L u = 0 → endCount L v = 0 →
      (∀ z : {z : V // z ≠ u ∧ z ≠ v},
        (Even (G.degree z.1) → endCount L z.1 = 0 ∨ endCount L z.1 = 2) ∧
        (Odd (G.degree z.1) → endCount L z.1 = 1)) →
      2 * (B₀ ∩ evenSupport G L).card ≤ B₀.card →
      HalfCleanAt G B₀ := by
    intro L hL hu0 hv0 hpar hbd
    refine ⟨L, ⟨hL, ?_, ?_⟩, hbd⟩
    · intro x hodd
      by_cases hxu : x = u
      · rw [hxu, hdu] at hodd; exact absurd hodd (by decide)
      · by_cases hxv : x = v
        · rw [hxv, hdv] at hodd; exact absurd hodd (by decide)
        · exact (hpar ⟨x, hxu, hxv⟩).2 hodd
    · intro x hev
      by_cases hxu : x = u
      · rw [hxu, hu0]; exact Or.inl rfl
      · by_cases hxv : x = v
        · rw [hxv, hv0]; exact Or.inl rfl
        · exact (hpar ⟨x, hxu, hxv⟩).1 hev
  -- Helper: compute parity of `G.degree z.1` vs `G'.degree z`
  have hpar_flip : ∀ z : {z : V // z ≠ u ∧ z ≠ v},
      (z.1 = q₁ ∨ z.1 = q₂ → (Even (G'.degree z) ↔ Odd (G.degree z.1))) ∧
      (z.1 ≠ q₁ → z.1 ≠ q₂ → (Even (G'.degree z) ↔ Even (G.degree z.1))) := by
    intro z
    have hdg := hdeg_ex z
    have hge1 : ∀ w ∈ ({v, c₁, c₂, t₃} : Finset V), 1 ≤ G.degree w := fun w hw => by
      rw [← G.card_neighborFinset_eq_degree]
      exact Finset.card_pos.mpr ⟨u, (mem_neighborFinset G w u).mpr (hu_adj w hw).symm⟩
    have hge1v : ∀ w ∈ ({u, c₁, c₂, w₃} : Finset V), 1 ≤ G.degree w := fun w hw => by
      rw [← G.card_neighborFinset_eq_degree]
      exact Finset.card_pos.mpr ⟨v, (mem_neighborFinset G w v).mpr (hv_adj w hw).symm⟩
    have hge2_c : ∀ c ∈ ({c₁, c₂} : Finset V), 2 ≤ G.degree c := fun c hc => by
      rw [← G.card_neighborFinset_eq_degree]
      have hsub : ({u, v} : Finset V) ⊆ G.neighborFinset c := by
        intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rw [mem_neighborFinset]
        rcases Finset.mem_insert.mp hc with hc1 | hc2
        · rw [hc1]; rcases hw with rfl | rfl; exact (hu_adj c₁ (by simp)).symm; exact (hv_adj c₁ (by simp)).symm
        · rw [Finset.mem_singleton.mp hc2]
          rcases hw with rfl | rfl; exact (hu_adj c₂ (by simp)).symm; exact (hv_adj c₂ (by simp)).symm
      exact (Finset.card_pair huv_ne).symm ▸ Finset.card_le_card hsub
    constructor
    · intro hq
      rcases hq with hq | hq
      · dsimp [q₁] at hq
        by_cases he1 : G.Adj t₃ c₂
        · rw [if_pos he1] at hq
          have : z = t3' := Subtype.ext hq
          rw [this, hdeg_t3', if_pos he1]; dsimp [t3']
          have h1 := hge1 t₃ (by simp)
          rw [Nat.even_iff, Nat.odd_iff]; omega
        · rw [if_neg he1] at hq
          have : z = c2' := Subtype.ext hq
          rw [this, hdeg_c2', if_neg he1]; dsimp [c2']
          have h1 := hge1 c₂ (by simp)
          rw [Nat.even_iff, Nat.odd_iff]; omega
      · dsimp [q₂] at hq
        by_cases he2 : G.Adj c₁ w₃
        · rw [if_pos he2] at hq
          have : z = w3' := Subtype.ext hq
          rw [this, hdeg_w3', if_pos he2]; dsimp [w3']
          have h1 := hge1v w₃ (by simp)
          rw [Nat.even_iff, Nat.odd_iff]; omega
        · rw [if_neg he2] at hq
          have : z = c1' := Subtype.ext hq
          rw [this, hdeg_c1', if_neg he2]; dsimp [c1']
          have h1 := hge1 c₁ (by simp)
          rw [Nat.even_iff, Nat.odd_iff]; omega
    · intro hnq1 hnq2
      by_cases hzt : z.1 = t₃
      · have hne1 : ¬G.Adj t₃ c₂ := fun h => hnq1 (by dsimp [q₁]; rw [if_pos h]; exact hzt)
        have : z = t3' := Subtype.ext hzt
        rw [this, hdeg_t3', if_neg hne1]
      · by_cases hzc2 : z.1 = c₂
        · have he1 : G.Adj t₃ c₂ := by_contra fun h => hnq1 (by dsimp [q₁]; rw [if_neg h]; exact hzc2)
          have : z = c2' := Subtype.ext hzc2
          rw [this, hdeg_c2', if_pos he1]; dsimp [c2']
          have h2 := hge2_c c₂ (by simp)
          rw [Nat.even_iff, Nat.even_iff]; omega
        · by_cases hzw : z.1 = w₃
          · have hne2 : ¬G.Adj c₁ w₃ := fun h => hnq2 (by dsimp [q₂]; rw [if_pos h]; exact hzw)
            have : z = w3' := Subtype.ext hzw
            rw [this, hdeg_w3', if_neg hne2]
          · by_cases hzc1 : z.1 = c₁
            · have he2 : G.Adj c₁ w₃ := by_contra fun h => hnq2 (by dsimp [q₂]; rw [if_neg h]; exact hzc1)
              have : z = c1' := Subtype.ext hzc1
              rw [this, hdeg_c1', if_pos he2]; dsimp [c1']
              have h2 := hge2_c c₁ (by simp)
              rw [Nat.even_iff, Nat.even_iff]; omega
            · simp only [hzt, hzc2, hzw, hzc1, ↓reduceIte] at hdg; rw [hdg]
  -- Helper: verify `HalfCleanAt G B₀` from a `keep_keep_merge1` lift!
  -- Requires: `hcl : IsCleanDecomp G' L'`, `2 * (evenSupport G' L').card ≤ (evenVerts G').card + 1`,
  -- `ec'(q₂') ≠ 2` (so `q₂` stays clean under `KEEP2`),
  -- `P₁ ∈ L'` mergeable at `q₁`, AND (`Odd (G.degree q₁)` with `q1' ∈ evenSupport G' L'` OR `Even (G.degree q₁) ∧ q₁ ∈ B₀`)!
  have hwin_merge1 : ∀ (L' : List (PathPiece G')) (P₁ : PathPiece G'),
      IsCleanDecomp G' L' →
      2 * (evenSupport G' L').card ≤ (Finset.univ.filter (fun z : {z : V // z ≠ u ∧ z ≠ v} => Even (G'.degree z))).card + 1 →
      endCount L' q2' ≠ 2 →
      P₁ ∈ L' → (q₁ = P₁.fst.1 ∨ q₁ = P₁.snd.1) →
      s(t₃, c₂) ∉ Sym2.map Subtype.val '' P₁.walk.toSubgraph.edgeSet →
      s(c₁, w₃) ∉ Sym2.map Subtype.val '' P₁.walk.toSubgraph.edgeSet →
      (∀ x ∈ P₁.walk.support,
        (x.1 = c₁ ∨ x.1 = c₂ ∨ (G.Adj t₃ c₂ ∧ x.1 = t₃) ∨ (G.Adj c₁ w₃ ∧ x.1 = w₃)) → x.1 = q₁) →
      ((Odd (G.degree q₁) ∧ q1' ∈ evenSupport G' L') ∨ (Even (G.degree q₁) ∧ q₁ ∈ B₀)) →
      HalfCleanAt G B₀ := by
    intro L' P₁ hcl' hbd' hq2_ne2 hP1_mem hP1_end hP1_ne1 hP1_ne2 hP1_av hsave
    obtain ⟨L, hL, hu0, hv0, hz_ec⟩ :=
      c3_surgery_keep_keep_merge1 huv hdu hdv hNu hNv htw ht₃c₂ hc₁w₃ hcl'.1
        hP1_mem hP1_end hP1_ne1 hP1_ne2 hP1_av
    apply hB0_card_eq L hL hu0 hv0
    · intro z
      have h := hz_ec z
      by_cases hz1 : z.1 = q₁
      · rw [if_pos hz1] at h
        have hzq : z = q1' := Subtype.ext (hz1.trans hq1'_val.symm)
        have hfl := (hpar_flip z).1 (Or.inl hz1)
        constructor
        · intro hev
          have hodd' : Odd (G'.degree z) := Nat.not_even_iff_odd.mp (fun h' =>
            (Nat.not_even_iff_odd.mpr (hfl.mp h')) hev)
          rw [hcl'.2.1 z hodd'] at h; exact Or.inl h
        · intro hodd
          have hev' : Even (G'.degree z) := hfl.mpr hodd
          have hmem : z ∈ evenSupport G' L' := by
            rcases hsave with ⟨_, hm⟩ | ⟨hev_q, _⟩
            · exact hzq ▸ hm
            · rw [hz1] at hodd; exact absurd hev_q (Nat.not_even_iff_odd.mpr hodd)
          rw [mem_evenSupport] at hmem; rw [hmem.2] at h; exact h
      · by_cases hz2 : z.1 = q₂
        · rw [if_neg hz1, if_pos hz2] at h
          have hzq : z = q2' := Subtype.ext (hz2.trans hq2'_val.symm)
          have hfl := (hpar_flip z).1 (Or.inr hz2)
          constructor
          · intro hev
            have hodd' : Odd (G'.degree z) := Nat.not_even_iff_odd.mp (fun h' =>
              (Nat.not_even_iff_odd.mpr (hfl.mp h')) hev)
            rw [hcl'.2.1 z hodd'] at h; exact Or.inr h
          · intro hodd
            have hev' : Even (G'.degree z) := hfl.mpr hodd
            rcases hcl'.2.2 z hev' with h0 | h2
            · rw [h0] at h; exact h
            · exact absurd (hzq ▸ h2) hq2_ne2
        · rw [if_neg hz1, if_neg hz2] at h
          have hfl := (hpar_flip z).2 hz1 hz2
          constructor
          · intro hev; rw [h]; exact hcl'.2.2 z (hfl.mpr hev)
          · intro hodd; rw [h]; exact hcl'.2.1 z (Nat.not_even_iff_odd.mp (mt hfl.mp (Nat.not_even_iff_odd.mpr hodd)))
    · -- Arithmetic! Compare `(B₀ ∩ evenSupport G L).card` to `(evenSupport G' L').card`
      -- and `B₀.card` to `(evenVerts G').card`!
      -- Every `z ∈ B₀ \ {u, v, q₁, q₂}` has `z' ∈ evenVerts G'` and `z ∈ S_G ↔ z' ∈ S'`!
      -- Furthermore `u, v ∉ evenSupport G L` (since `hu0, hv0`), and `q₁ ∉ evenSupport G L`!
      let V_E' := Finset.univ.filter (fun z : {z : V // z ≠ u ∧ z ≠ v} => Even (G'.degree z))
      have hB0_map : ∀ z : {z : V // z ≠ u ∧ z ≠ v}, z.1 ≠ q₁ → z.1 ≠ q₂ →
          (z.1 ∈ B₀ ↔ z ∈ V_E') := by
        intro z hz1 hz2
        constructor
        · intro hzB
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ((hpar_flip z).2 hz1 hz2).mpr (hB₀ z.1 hzB)⟩
        · intro hzE
          have hspec := hfull_B0' z (Finset.mem_filter.mp hzE).2
          simpa [q₁, q₂, hz1, hz2] using hspec
      have hS_map : ∀ z : {z : V // z ≠ u ∧ z ≠ v}, z.1 ≠ q₁ → z.1 ≠ q₂ →
          (z.1 ∈ B₀ ∩ evenSupport G L ↔ z ∈ evenSupport G' L') := by
        intro z hz1 hz2
        rw [Finset.mem_inter, mem_evenSupport, mem_evenSupport, hB0_map z hz1 hz2]
        have hfl := (hpar_flip z).2 hz1 hz2
        have hec := hz_ec z; rw [if_neg hz1, if_neg hz2] at hec
        simp only [V_E', Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun ⟨h1, _, h3⟩ => ⟨h1, hec ▸ h3⟩, fun ⟨h1, h2⟩ => ⟨h1, hfl.mp h1, hec.symm ▸ h2⟩⟩
      -- Count `B₀ \ {u, v, q₁, q₂}` vs `V_E' \ {q1', q2'}` and same for `S`!
      have hrest_B : (B₀.filter (fun x => x ≠ u ∧ x ≠ v ∧ x ≠ q₁ ∧ x ≠ q₂)).card =
          (V_E'.filter (fun z => z ≠ q1' ∧ z ≠ q2')).card := by
        refine Finset.card_bij (fun x hx => ⟨x, (Finset.mem_filter.mp hx).2.1, (Finset.mem_filter.mp hx).2.2.1⟩)
          ?_ (fun _ _ _ _ h => congrArg Subtype.val h) ?_
        · intro x hx
          obtain ⟨hxB, hxu, hxv, hxq1, hxq2⟩ := Finset.mem_filter.mp hx
          refine Finset.mem_filter.mpr ⟨(hB0_map ⟨x, hxu, hxv⟩ hxq1 hxq2).mp hxB, ?_, ?_⟩
          · intro h; exact hxq1 ((congrArg Subtype.val h).trans hq1'_val)
          · intro h; exact hxq2 ((congrArg Subtype.val h).trans hq2'_val)
        · rintro ⟨x, hxu, hxv⟩ hz
          obtain ⟨hzE, hzq1, hzq2⟩ := Finset.mem_filter.mp hz
          have hx1 : x ≠ q₁ := fun h => hzq1 (Subtype.ext (h.trans hq1'_val.symm))
          have hx2 : x ≠ q₂ := fun h => hzq2 (Subtype.ext (h.trans hq2'_val.symm))
          exact ⟨x, Finset.mem_filter.mpr ⟨(hB0_map ⟨x, hxu, hxv⟩ hx1 hx2).mpr hzE, hxu, hxv, hx1, hx2⟩, rfl⟩
      have hrest_S : ((B₀ ∩ evenSupport G L).filter (fun x => x ≠ u ∧ x ≠ v ∧ x ≠ q₁ ∧ x ≠ q₂)).card =
          ((evenSupport G' L').filter (fun z => z ≠ q1' ∧ z ≠ q2')).card := by
        refine Finset.card_bij (fun x hx => ⟨x, (Finset.mem_filter.mp hx).2.1, (Finset.mem_filter.mp hx).2.2.1⟩)
          ?_ (fun _ _ _ _ h => congrArg Subtype.val h) ?_
        · intro x hx
          obtain ⟨hxS, hxu, hxv, hxq1, hxq2⟩ := Finset.mem_filter.mp hx
          refine Finset.mem_filter.mpr ⟨(hS_map ⟨x, hxu, hxv⟩ hxq1 hxq2).mp hxS, ?_, ?_⟩
          · intro h; exact hxq1 ((congrArg Subtype.val h).trans hq1'_val)
          · intro h; exact hxq2 ((congrArg Subtype.val h).trans hq2'_val)
        · rintro ⟨x, hxu, hxv⟩ hz
          obtain ⟨hzS, hzq1, hzq2⟩ := Finset.mem_filter.mp hz
          have hx1 : x ≠ q₁ := fun h => hzq1 (Subtype.ext (h.trans hq1'_val.symm))
          have hx2 : x ≠ q₂ := fun h => hzq2 (Subtype.ext (h.trans hq2'_val.symm))
          exact ⟨x, Finset.mem_filter.mpr ⟨(hS_map ⟨x, hxu, hxv⟩ hx1 hx2).mpr hzS, hxu, hxv, hx1, hx2⟩, rfl⟩
      have hpart4 : ∀ (A : Finset V), A.card =
          (A.filter (fun x => x ≠ u ∧ x ≠ v ∧ x ≠ q₁ ∧ x ≠ q₂)).card +
          (if u ∈ A then 1 else 0) + (if v ∈ A then 1 else 0) +
          (if q₁ ∈ A then 1 else 0) + (if q₂ ∈ A then 1 else 0) := by
        intro A
        have hq1u : q₁ ≠ u := hq1'_val ▸ q1'.2.1; have hq1v : q₁ ≠ v := hq1'_val ▸ q1'.2.2
        have hq2u : q₂ ≠ u := hq2'_val ▸ q2'.2.1; have hq2v : q₂ ≠ v := hq2'_val ▸ q2'.2.2
        have hdisj : Disjoint (A.filter (fun x => x ≠ u ∧ x ≠ v ∧ x ≠ q₁ ∧ x ≠ q₂))
            (A ∩ {u, v, q₁, q₂}) := by
          rw [Finset.disjoint_left]; intro x h1 h2
          simp only [Finset.mem_filter, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at h1 h2
          rcases h2.2 with rfl | rfl | rfl | rfl <;> [exact h1.2.1 rfl; exact h1.2.2.1 rfl; exact h1.2.2.2.1 rfl; exact h1.2.2.2.2 rfl]
        have hu4 : A = A.filter (fun x => x ≠ u ∧ x ≠ v ∧ x ≠ q₁ ∧ x ≠ q₂) ∪ (A ∩ {u, v, q₁, q₂}) := by
          ext x; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
          by_cases hA : x ∈ A <;> simp [hA]
          by_cases h1 : x = u; · exact Or.inr (Or.inl h1)
          by_cases h2 : x = v; · exact Or.inr (Or.inr (Or.inl h2))
          by_cases h3 : x = q₁; · exact Or.inr (Or.inr (Or.inr (Or.inl h3)))
          by_cases h4 : x = q₂; · exact Or.inr (Or.inr (Or.inr (Or.inr h4)))
          exact Or.inl ⟨h1, h2, h3, h4⟩
        have h4c : (A ∩ {u, v, q₁, q₂}).card =
            (if u ∈ A then 1 else 0) + (if v ∈ A then 1 else 0) +
            (if q₁ ∈ A then 1 else 0) + (if q₂ ∈ A then 1 else 0) := by
          have hEq : A ∩ {u, v, q₁, q₂} = ({u, v, q₁, q₂} : Finset V).filter (· ∈ A) := by
            ext x; simp [and_comm]
          rw [hEq, Finset.card_filter, Finset.sum_insert (by simp [huv_ne, hq1u.symm, hq2u.symm]),
            Finset.sum_insert (by simp [hq1v.symm, hq2v.symm]),
            Finset.sum_insert (by simp [hq12]), Finset.sum_singleton]
          omega
        conv_lhs => rw [hu4]
        rw [Finset.card_union_of_disjoint hdisj, h4c]; omega
      have hpart2 : ∀ (A : Finset {z : V // z ≠ u ∧ z ≠ v}), A.card =
          (A.filter (fun z => z ≠ q1' ∧ z ≠ q2')).card +
          (if q1' ∈ A then 1 else 0) + (if q2' ∈ A then 1 else 0) := by
        intro A
        have hq12' : q1' ≠ q2' := fun h => hq12 (hq1'_val.symm.trans ((congrArg Subtype.val h).trans hq2'_val))
        have hdisj : Disjoint (A.filter (fun z => z ≠ q1' ∧ z ≠ q2')) (A ∩ {q1', q2'}) := by
          rw [Finset.disjoint_left]; intro z h1 h2
          simp only [Finset.mem_filter, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at h1 h2
          rcases h2.2 with rfl | rfl; exact h1.2.1 rfl; exact h1.2.2 rfl
        have hu2 : A = A.filter (fun z => z ≠ q1' ∧ z ≠ q2') ∪ (A ∩ {q1', q2'}) := by
          ext z; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
          by_cases hA : z ∈ A <;> simp [hA]
          by_cases h1 : z = q1'; · exact Or.inr (Or.inl h1)
          by_cases h2 : z = q2'; · exact Or.inr (Or.inr h2)
          exact Or.inl ⟨h1, h2⟩
        have h2c : (A ∩ {q1', q2'}).card = (if q1' ∈ A then 1 else 0) + (if q2' ∈ A then 1 else 0) := by
          have hEq : A ∩ {q1', q2'} = ({q1', q2'} : Finset _).filter (· ∈ A) := by ext z; simp [and_comm]
          rw [hEq, Finset.card_filter, Finset.sum_insert (by simp [hq12']), Finset.sum_singleton]
        conv_lhs => rw [hu2]
        rw [Finset.card_union_of_disjoint hdisj, h2c]; omega
      -- Now evaluate membership of `u, v, q₁, q₂` in `B₀ ∩ S_G` and `q1', q2'` in `S'`, `V_E'`!
      have hu_nS : u ∉ B₀ ∩ evenSupport G L := fun h => by
        have := (mem_evenSupport.mp (Finset.mem_inter.mp h).2).2; rw [hu0] at this; omega
      have hv_nS : v ∉ B₀ ∩ evenSupport G L := fun h => by
        have := (mem_evenSupport.mp (Finset.mem_inter.mp h).2).2; rw [hv0] at this; omega
      have hq1_nS : q₁ ∉ B₀ ∩ evenSupport G L := fun h => by
        have hS := mem_evenSupport.mp (Finset.mem_inter.mp h).2
        have h1 := hz_ec q1'; rw [hq1'_val, if_pos rfl] at h1
        have hfl := (hpar_flip q1').1 (Or.inl hq1'_val)
        have hodd' : Odd (G'.degree q1') := Nat.not_even_iff_odd.mp (fun h' =>
          (Nat.not_even_iff_odd.mpr (hfl.mp h')) (hq1'_val ▸ hS.1))
        rw [hcl'.2.1 q1' hodd'] at h1; rw [h1] at hS; exact absurd hS.2 (by decide)
      have hq2'_nS : q2' ∉ evenSupport G' L' := fun h => hq2_ne2 (mem_evenSupport.mp h).2
      have hB_card := hpart4 B₀
      have hS_card := hpart4 (B₀ ∩ evenSupport G L)
      have hVE'_card := hpart2 V_E'
      have hS'_card := hpart2 (evenSupport G' L')
      rw [if_neg hu_nS, if_neg hv_nS, if_neg hq1_nS] at hS_card
      rw [if_neg hq2'_nS] at hS'_card
      -- Side 1 + Side 2 combined (all 4 branches give `≥ 2` using `hNR2`, `hnot0A`, `hnot0B`!):
      have hside12 : (if q1' ∈ V_E' then 1 else 0) + (if q2' ∈ V_E' then 1 else 0) +
          2 * (if q₂ ∈ B₀ ∩ evenSupport G L then 1 else 0) + 2 ≤
          2 * (if q1' ∈ evenSupport G' L' then 1 else 0) + (if u ∈ B₀ then 1 else 0) +
          (if v ∈ B₀ then 1 else 0) + (if q₁ ∈ B₀ then 1 else 0) + (if q₂ ∈ B₀ then 1 else 0) := by
        have hq2_S_le : (if q₂ ∈ B₀ ∩ evenSupport G L then 1 else 0) ≤ (if q₂ ∈ B₀ then 1 else 0) := by
          by_cases h1 : q₂ ∈ B₀ ∩ evenSupport G L
          · rw [if_pos h1, if_pos (Finset.mem_inter.mp h1).1]
          · rw [if_neg h1]; split_ifs <;> omega
        rcases hsave with ⟨hodd1, hq1S⟩ | ⟨hev1, hq1B⟩
        · have hq1E : q1' ∈ V_E' :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, ((hpar_flip q1').1 (Or.inl hq1'_val)).mpr (hq1'_val ▸ hodd1)⟩
          have hvB : v ∈ B₀ := by
            have hs := hfull_B0' q1' (Finset.mem_filter.mp hq1E).2
            rw [hq1'_val, if_pos rfl] at hs; exact hs.2
          rw [if_pos hq1E, if_pos hq1S, if_pos hvB]
          by_cases hq2E : q2' ∈ V_E'
          · have hq2_odd : Odd (G.degree q₂) :=
              hq2'_val ▸ ((hpar_flip q2').1 (Or.inr hq2'_val)).mp (Finset.mem_filter.mp hq2E).2
            have hq2_nB : q₂ ∉ B₀ := fun h => (Nat.not_even_iff_odd.mpr hq2_odd) (hB₀ q₂ h)
            have huB : u ∈ B₀ := by
              have hs := hfull_B0' q2' (Finset.mem_filter.mp hq2E).2
              rw [hq2'_val, if_neg hq12.symm, if_pos rfl] at hs; exact hs.2
            rw [if_pos hq2E, if_pos huB, if_neg hq2_nB]
            rw [if_neg (fun h => hq2_nB (Finset.mem_inter.mp h).1)]; omega
          · rw [if_neg hq2E]
            by_cases hq2B : q₂ ∈ B₀
            · have huB : u ∈ B₀ := by
                by_cases he2 : G.Adj c₁ w₃
                · by_contra hun
                  apply hnot0B
                  have hq2w : q₂ = w₃ := by dsimp [q₂]; rw [if_pos he2]
                  exact ⟨he2, hB₀ w₃ (hq2w ▸ hq2B), hun, hq2w ▸ hq2B⟩
                · have hq2c : q₂ = c₁ := by dsimp [q₂]; rw [if_neg he2]
                  exact mem_B0_of_noRule2 hNR2 hdu huv (hu_adj c₁ (by simp)) hvc1 (by rw [hdv]; decide)
                    (hB₀ c₁ (hq2c ▸ hq2B))
              rw [if_pos hq2B] at hq2_S_le; rw [if_pos huB, if_pos hq2B]; omega
            · rw [if_neg hq2B, if_neg (fun h => hq2B (Finset.mem_inter.mp h).1)]; omega
        · have hq1nE : q1' ∉ V_E' := fun h =>
            (Nat.not_even_iff_odd.mpr (((hpar_flip q1').1 (Or.inl hq1'_val)).mp (Finset.mem_filter.mp h).2))
              (hq1'_val ▸ hev1)
          have huB : u ∈ B₀ := by
            have hq1_adj : G.Adj u q₁ := by
              dsimp [q₁]; split_ifs; exact hu_adj t₃ (by simp); exact hu_adj c₂ (by simp)
            exact mem_B0_of_noRule2 hNR2 hdu huv hq1_adj (hq1'_val ▸ q1'.2.2).symm (by rw [hdv]; decide) hev1
          have hvB : v ∈ B₀ := by
            by_cases he1 : G.Adj t₃ c₂
            · by_contra hvn
              apply hnot0A
              have hq1t : q₁ = t₃ := by dsimp [q₁]; rw [if_pos he1]
              exact ⟨he1, hq1t ▸ hev1, hvn, hq1t ▸ hq1B⟩
            · have hq1c : q₁ = c₂ := by dsimp [q₁]; rw [if_neg he1]
              exact mem_B0_of_noRule2 hNR2 hdv huv.symm (hv_adj c₂ (by simp)) huc2 (by rw [hdu]; decide)
                (hq1c ▸ hev1)
          rw [if_neg hq1nE, if_pos huB, if_pos hvB, if_pos hq1B]
          by_cases hq2E : q2' ∈ V_E'
          · have hq2_odd : Odd (G.degree q₂) :=
              hq2'_val ▸ ((hpar_flip q2').1 (Or.inr hq2'_val)).mp (Finset.mem_filter.mp hq2E).2
            have hq2_nB : q₂ ∉ B₀ := fun h => (Nat.not_even_iff_odd.mpr hq2_odd) (hB₀ q₂ h)
            rw [if_pos hq2E, if_neg hq2_nB, if_neg (fun h => hq2_nB (Finset.mem_inter.mp h).1)]; omega
          · rw [if_neg hq2E]
            split_ifs at hq2_S_le ⊢ <;> omega
      change 2 * (evenSupport G' L').card ≤ V_E'.card + 1 at hbd'
      omega
  -- Symmetric helper `hwin_merge2`: merge at `q₂` via `c3_surgery_keep_keep_merge2`!
  have hwin_merge2 : ∀ (L' : List (PathPiece G')) (P₂ : PathPiece G'),
      IsCleanDecomp G' L' →
      2 * (evenSupport G' L').card ≤ (Finset.univ.filter (fun z : {z : V // z ≠ u ∧ z ≠ v} => Even (G'.degree z))).card + 1 →
      endCount L' q1' ≠ 2 →
      P₂ ∈ L' → (q₂ = P₂.fst.1 ∨ q₂ = P₂.snd.1) →
      s(t₃, c₂) ∉ Sym2.map Subtype.val '' P₂.walk.toSubgraph.edgeSet →
      s(c₁, w₃) ∉ Sym2.map Subtype.val '' P₂.walk.toSubgraph.edgeSet →
      (∀ x ∈ P₂.walk.support,
        (x.1 = c₁ ∨ x.1 = c₂ ∨ (G.Adj t₃ c₂ ∧ x.1 = t₃) ∨ (G.Adj c₁ w₃ ∧ x.1 = w₃)) → x.1 = q₂) →
      ((Odd (G.degree q₂) ∧ q2' ∈ evenSupport G' L') ∨ (Even (G.degree q₂) ∧ q₂ ∈ B₀)) →
      HalfCleanAt G B₀ := by
    intro L' P₂ hcl' hbd' hq1_ne2 hP2_mem hP2_end hP2_ne1 hP2_ne2 hP2_av hsave
    obtain ⟨L, hL, hu0, hv0, hz_ec⟩ :=
      c3_surgery_keep_keep_merge2 huv hdu hdv hNu hNv htw ht₃c₂ hc₁w₃ hcl'.1
        hP2_mem hP2_end hP2_ne1 hP2_ne2 hP2_av
    apply hB0_card_eq L hL hu0 hv0
    · intro z
      have h := hz_ec z
      by_cases hz2 : z.1 = q₂
      · rw [if_pos hz2] at h
        have hzq : z = q2' := Subtype.ext (hz2.trans hq2'_val.symm)
        have hfl := (hpar_flip z).1 (Or.inr hz2)
        constructor
        · intro hev
          have hodd' : Odd (G'.degree z) := Nat.not_even_iff_odd.mp (fun h' =>
            (Nat.not_even_iff_odd.mpr (hfl.mp h')) hev)
          rw [hcl'.2.1 z hodd'] at h; exact Or.inl h
        · intro hodd
          have hmem : z ∈ evenSupport G' L' := by
            rcases hsave with ⟨_, hm⟩ | ⟨hev_q, _⟩
            · exact hzq ▸ hm
            · rw [hz2] at hodd; exact absurd hev_q (Nat.not_even_iff_odd.mpr hodd)
          rw [mem_evenSupport] at hmem; rw [hmem.2] at h; exact h
      · by_cases hz1 : z.1 = q₁
        · rw [if_neg hz2, if_pos hz1] at h
          have hzq : z = q1' := Subtype.ext (hz1.trans hq1'_val.symm)
          have hfl := (hpar_flip z).1 (Or.inl hz1)
          constructor
          · intro hev
            have hodd' : Odd (G'.degree z) := Nat.not_even_iff_odd.mp (fun h' =>
              (Nat.not_even_iff_odd.mpr (hfl.mp h')) hev)
            rw [hcl'.2.1 z hodd'] at h; exact Or.inr h
          · intro hodd
            have hev' : Even (G'.degree z) := hfl.mpr hodd
            rcases hcl'.2.2 z hev' with h0 | h2
            · rw [h0] at h; exact h
            · exact absurd (hzq ▸ h2) hq1_ne2
        · rw [if_neg hz2, if_neg hz1] at h
          have hfl := (hpar_flip z).2 hz1 hz2
          constructor
          · intro hev; rw [h]; exact hcl'.2.2 z (hfl.mpr hev)
          · intro hodd; rw [h]; exact hcl'.2.1 z (Nat.not_even_iff_odd.mp (mt hfl.mp (Nat.not_even_iff_odd.mpr hodd)))
    · let V_E' := Finset.univ.filter (fun z : {z : V // z ≠ u ∧ z ≠ v} => Even (G'.degree z))
      have hB0_map : ∀ z : {z : V // z ≠ u ∧ z ≠ v}, z.1 ≠ q₁ → z.1 ≠ q₂ → (z.1 ∈ B₀ ↔ z ∈ V_E') := by
        intro z hz1 hz2
        exact ⟨fun hzB => Finset.mem_filter.mpr ⟨Finset.mem_univ _, ((hpar_flip z).2 hz1 hz2).mpr (hB₀ z.1 hzB)⟩,
          fun hzE => by have hspec := hfull_B0' z (Finset.mem_filter.mp hzE).2; simpa [q₁, q₂, hz1, hz2] using hspec⟩
      have hS_map : ∀ z : {z : V // z ≠ u ∧ z ≠ v}, z.1 ≠ q₁ → z.1 ≠ q₂ →
          (z.1 ∈ B₀ ∩ evenSupport G L ↔ z ∈ evenSupport G' L') := by
        intro z hz1 hz2
        rw [Finset.mem_inter, mem_evenSupport, mem_evenSupport, hB0_map z hz1 hz2]
        have hfl := (hpar_flip z).2 hz1 hz2
        have hec := hz_ec z; rw [if_neg hz2, if_neg hz1] at hec
        simp only [V_E', Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun ⟨h1, _, h3⟩ => ⟨h1, hec ▸ h3⟩, fun ⟨h1, h2⟩ => ⟨h1, hfl.mp h1, hec.symm ▸ h2⟩⟩
      have hrest_B : (B₀.filter (fun x => x ≠ u ∧ x ≠ v ∧ x ≠ q₁ ∧ x ≠ q₂)).card =
          (V_E'.filter (fun z => z ≠ q1' ∧ z ≠ q2')).card := by
        refine Finset.card_bij (fun x hx => ⟨x, (Finset.mem_filter.mp hx).2.1, (Finset.mem_filter.mp hx).2.2.1⟩)
          ?_ (fun _ _ _ _ h => congrArg Subtype.val h) ?_
        · intro x hx; obtain ⟨hxB, hxu, hxv, hxq1, hxq2⟩ := Finset.mem_filter.mp hx
          refine Finset.mem_filter.mpr ⟨(hB0_map ⟨x, hxu, hxv⟩ hxq1 hxq2).mp hxB,
            fun h => hxq1 ((congrArg Subtype.val h).trans hq1'_val),
            fun h => hxq2 ((congrArg Subtype.val h).trans hq2'_val)⟩
        · rintro ⟨x, hxu, hxv⟩ hz; obtain ⟨hzE, hzq1, hzq2⟩ := Finset.mem_filter.mp hz
          have hx1 : x ≠ q₁ := fun h => hzq1 (Subtype.ext (h.trans hq1'_val.symm))
          have hx2 : x ≠ q₂ := fun h => hzq2 (Subtype.ext (h.trans hq2'_val.symm))
          exact ⟨x, Finset.mem_filter.mpr ⟨(hB0_map ⟨x, hxu, hxv⟩ hx1 hx2).mpr hzE, hxu, hxv, hx1, hx2⟩, rfl⟩
      have hrest_S : ((B₀ ∩ evenSupport G L).filter (fun x => x ≠ u ∧ x ≠ v ∧ x ≠ q₁ ∧ x ≠ q₂)).card =
          ((evenSupport G' L').filter (fun z => z ≠ q1' ∧ z ≠ q2')).card := by
        refine Finset.card_bij (fun x hx => ⟨x, (Finset.mem_filter.mp hx).2.1, (Finset.mem_filter.mp hx).2.2.1⟩)
          ?_ (fun _ _ _ _ h => congrArg Subtype.val h) ?_
        · intro x hx; obtain ⟨hxS, hxu, hxv, hxq1, hxq2⟩ := Finset.mem_filter.mp hx
          refine Finset.mem_filter.mpr ⟨(hS_map ⟨x, hxu, hxv⟩ hxq1 hxq2).mp hxS,
            fun h => hxq1 ((congrArg Subtype.val h).trans hq1'_val),
            fun h => hxq2 ((congrArg Subtype.val h).trans hq2'_val)⟩
        · rintro ⟨x, hxu, hxv⟩ hz; obtain ⟨hzS, hzq1, hzq2⟩ := Finset.mem_filter.mp hz
          have hx1 : x ≠ q₁ := fun h => hzq1 (Subtype.ext (h.trans hq1'_val.symm))
          have hx2 : x ≠ q₂ := fun h => hzq2 (Subtype.ext (h.trans hq2'_val.symm))
          exact ⟨x, Finset.mem_filter.mpr ⟨(hS_map ⟨x, hxu, hxv⟩ hx1 hx2).mpr hzS, hxu, hxv, hx1, hx2⟩, rfl⟩
      have hpart4 : ∀ (A : Finset V), A.card =
          (A.filter (fun x => x ≠ u ∧ x ≠ v ∧ x ≠ q₁ ∧ x ≠ q₂)).card +
          (if u ∈ A then 1 else 0) + (if v ∈ A then 1 else 0) +
          (if q₁ ∈ A then 1 else 0) + (if q₂ ∈ A then 1 else 0) := by
        intro A
        have hq1u : q₁ ≠ u := hq1'_val ▸ q1'.2.1; have hq1v : q₁ ≠ v := hq1'_val ▸ q1'.2.2
        have hq2u : q₂ ≠ u := hq2'_val ▸ q2'.2.1; have hq2v : q₂ ≠ v := hq2'_val ▸ q2'.2.2
        have hdisj : Disjoint (A.filter (fun x => x ≠ u ∧ x ≠ v ∧ x ≠ q₁ ∧ x ≠ q₂)) (A ∩ {u, v, q₁, q₂}) := by
          rw [Finset.disjoint_left]; intro x h1 h2
          simp only [Finset.mem_filter, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at h1 h2
          rcases h2.2 with rfl | rfl | rfl | rfl <;> [exact h1.2.1 rfl; exact h1.2.2.1 rfl; exact h1.2.2.2.1 rfl; exact h1.2.2.2.2 rfl]
        have hu4 : A = A.filter (fun x => x ≠ u ∧ x ≠ v ∧ x ≠ q₁ ∧ x ≠ q₂) ∪ (A ∩ {u, v, q₁, q₂}) := by
          ext x; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
          by_cases hA : x ∈ A <;> simp [hA]
          by_cases h1 : x = u; · exact Or.inr (Or.inl h1)
          by_cases h2 : x = v; · exact Or.inr (Or.inr (Or.inl h2))
          by_cases h3 : x = q₁; · exact Or.inr (Or.inr (Or.inr (Or.inl h3)))
          by_cases h4 : x = q₂; · exact Or.inr (Or.inr (Or.inr (Or.inr h4)))
          exact Or.inl ⟨h1, h2, h3, h4⟩
        have h4c : (A ∩ {u, v, q₁, q₂}).card =
            (if u ∈ A then 1 else 0) + (if v ∈ A then 1 else 0) +
            (if q₁ ∈ A then 1 else 0) + (if q₂ ∈ A then 1 else 0) := by
          have hEq : A ∩ {u, v, q₁, q₂} = ({u, v, q₁, q₂} : Finset V).filter (· ∈ A) := by ext x; simp [and_comm]
          rw [hEq, Finset.card_filter, Finset.sum_insert (by simp [huv_ne, hq1u.symm, hq2u.symm]),
            Finset.sum_insert (by simp [hq1v.symm, hq2v.symm]), Finset.sum_insert (by simp [hq12]), Finset.sum_singleton]
          omega
        conv_lhs => rw [hu4]
        rw [Finset.card_union_of_disjoint hdisj, h4c]; omega
      have hpart2 : ∀ (A : Finset {z : V // z ≠ u ∧ z ≠ v}), A.card =
          (A.filter (fun z => z ≠ q1' ∧ z ≠ q2')).card + (if q1' ∈ A then 1 else 0) + (if q2' ∈ A then 1 else 0) := by
        intro A
        have hq12' : q1' ≠ q2' := fun h => hq12 (hq1'_val.symm.trans ((congrArg Subtype.val h).trans hq2'_val))
        have hdisj : Disjoint (A.filter (fun z => z ≠ q1' ∧ z ≠ q2')) (A ∩ {q1', q2'}) := by
          rw [Finset.disjoint_left]; intro z h1 h2
          simp only [Finset.mem_filter, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at h1 h2
          rcases h2.2 with rfl | rfl; exact h1.2.1 rfl; exact h1.2.2 rfl
        have hu2 : A = A.filter (fun z => z ≠ q1' ∧ z ≠ q2') ∪ (A ∩ {q1', q2'}) := by
          ext z; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
          by_cases hA : z ∈ A <;> simp [hA]
          by_cases h1 : z = q1'; · exact Or.inr (Or.inl h1)
          by_cases h2 : z = q2'; · exact Or.inr (Or.inr h2)
          exact Or.inl ⟨h1, h2⟩
        have h2c : (A ∩ {q1', q2'}).card = (if q1' ∈ A then 1 else 0) + (if q2' ∈ A then 1 else 0) := by
          have hEq : A ∩ {q1', q2'} = ({q1', q2'} : Finset _).filter (· ∈ A) := by ext z; simp [and_comm]
          rw [hEq, Finset.card_filter, Finset.sum_insert (by simp [hq12']), Finset.sum_singleton]
        conv_lhs => rw [hu2]
        rw [Finset.card_union_of_disjoint hdisj, h2c]; omega
      have hu_nS : u ∉ B₀ ∩ evenSupport G L := fun h => by
        have := (mem_evenSupport.mp (Finset.mem_inter.mp h).2).2; rw [hu0] at this; omega
      have hv_nS : v ∉ B₀ ∩ evenSupport G L := fun h => by
        have := (mem_evenSupport.mp (Finset.mem_inter.mp h).2).2; rw [hv0] at this; omega
      have hq2_nS : q₂ ∉ B₀ ∩ evenSupport G L := fun h => by
        have hS := mem_evenSupport.mp (Finset.mem_inter.mp h).2
        have h1 := hz_ec q2'; rw [hq2'_val, if_pos rfl] at h1
        have hfl := (hpar_flip q2').1 (Or.inr hq2'_val)
        have hodd' : Odd (G'.degree q2') := Nat.not_even_iff_odd.mp (fun h' =>
          (Nat.not_even_iff_odd.mpr (hfl.mp h')) (hq2'_val ▸ hS.1))
        rw [hcl'.2.1 q2' hodd'] at h1; rw [h1] at hS; exact absurd hS.2 (by decide)
      have hq1'_nS : q1' ∉ evenSupport G' L' := fun h => hq1_ne2 (mem_evenSupport.mp h).2
      have hB_card := hpart4 B₀
      have hS_card := hpart4 (B₀ ∩ evenSupport G L)
      have hVE'_card := hpart2 V_E'
      have hS'_card := hpart2 (evenSupport G' L')
      rw [if_neg hu_nS, if_neg hv_nS, if_neg hq2_nS] at hS_card
      rw [if_neg hq1'_nS] at hS'_card
      have hside12 : (if q1' ∈ V_E' then 1 else 0) + (if q2' ∈ V_E' then 1 else 0) +
          2 * (if q₁ ∈ B₀ ∩ evenSupport G L then 1 else 0) + 2 ≤
          2 * (if q2' ∈ evenSupport G' L' then 1 else 0) + (if u ∈ B₀ then 1 else 0) +
          (if v ∈ B₀ then 1 else 0) + (if q₁ ∈ B₀ then 1 else 0) + (if q₂ ∈ B₀ then 1 else 0) := by
        have hq1_S_le : (if q₁ ∈ B₀ ∩ evenSupport G L then 1 else 0) ≤ (if q₁ ∈ B₀ then 1 else 0) := by
          by_cases h1 : q₁ ∈ B₀ ∩ evenSupport G L
          · rw [if_pos h1, if_pos (Finset.mem_inter.mp h1).1]
          · rw [if_neg h1]; split_ifs <;> omega
        rcases hsave with ⟨hodd2, hq2S⟩ | ⟨hev2, hq2B⟩
        · have hq2E : q2' ∈ V_E' :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, ((hpar_flip q2').1 (Or.inr hq2'_val)).mpr (hq2'_val ▸ hodd2)⟩
          have huB : u ∈ B₀ := by
            have hs := hfull_B0' q2' (Finset.mem_filter.mp hq2E).2
            rw [hq2'_val, if_neg hq12.symm, if_pos rfl] at hs; exact hs.2
          rw [if_pos hq2E, if_pos hq2S, if_pos huB]
          by_cases hq1E : q1' ∈ V_E'
          · have hq1_odd : Odd (G.degree q₁) :=
              hq1'_val ▸ ((hpar_flip q1').1 (Or.inl hq1'_val)).mp (Finset.mem_filter.mp hq1E).2
            have hq1_nB : q₁ ∉ B₀ := fun h => (Nat.not_even_iff_odd.mpr hq1_odd) (hB₀ q₁ h)
            have hvB : v ∈ B₀ := by
              have hs := hfull_B0' q1' (Finset.mem_filter.mp hq1E).2
              rw [hq1'_val, if_pos rfl] at hs; exact hs.2
            rw [if_pos hq1E, if_pos hvB, if_neg hq1_nB, if_neg (fun h => hq1_nB (Finset.mem_inter.mp h).1)]; omega
          · rw [if_neg hq1E]
            by_cases hq1B : q₁ ∈ B₀
            · have hvB : v ∈ B₀ := by
                by_cases he1 : G.Adj t₃ c₂
                · by_contra hvn
                  apply hnot0A
                  have hq1t : q₁ = t₃ := by dsimp [q₁]; rw [if_pos he1]
                  exact ⟨he1, hB₀ t₃ (hq1t ▸ hq1B), hvn, hq1t ▸ hq1B⟩
                · have hq1c : q₁ = c₂ := by dsimp [q₁]; rw [if_neg he1]
                  exact mem_B0_of_noRule2 hNR2 hdv huv.symm (hv_adj c₂ (by simp)) huc2 (by rw [hdu]; decide)
                    (hB₀ c₂ (hq1c ▸ hq1B))
              rw [if_pos hq1B] at hq1_S_le; rw [if_pos hvB, if_pos hq1B]; omega
            · rw [if_neg hq1B, if_neg (fun h => hq1B (Finset.mem_inter.mp h).1)]; omega
        · have hq2nE : q2' ∉ V_E' := fun h =>
            (Nat.not_even_iff_odd.mpr (((hpar_flip q2').1 (Or.inr hq2'_val)).mp (Finset.mem_filter.mp h).2))
              (hq2'_val ▸ hev2)
          have hvB : v ∈ B₀ := by
            have hq2_adj : G.Adj v q₂ := by
              dsimp [q₂]; split_ifs; exact hv_adj w₃ (by simp); exact hv_adj c₁ (by simp)
            exact mem_B0_of_noRule2 hNR2 hdv huv.symm hq2_adj (hq2'_val ▸ q2'.2.1).symm (by rw [hdu]; decide) hev2
          have huB : u ∈ B₀ := by
            by_cases he2 : G.Adj c₁ w₃
            · by_contra hun
              apply hnot0B
              have hq2w : q₂ = w₃ := by dsimp [q₂]; rw [if_pos he2]
              exact ⟨he2, hq2w ▸ hev2, hun, hq2w ▸ hq2B⟩
            · have hq2c : q₂ = c₁ := by dsimp [q₂]; rw [if_neg he2]
              exact mem_B0_of_noRule2 hNR2 hdu huv (hu_adj c₁ (by simp)) hvc1 (by rw [hdv]; decide)
                (hq2c ▸ hev2)
          rw [if_neg hq2nE, if_pos huB, if_pos hvB, if_pos hq2B]
          by_cases hq1E : q1' ∈ V_E'
          · have hq1_odd : Odd (G.degree q₁) :=
              hq1'_val ▸ ((hpar_flip q1').1 (Or.inl hq1'_val)).mp (Finset.mem_filter.mp hq1E).2
            have hq1_nB : q₁ ∉ B₀ := fun h => (Nat.not_even_iff_odd.mpr hq1_odd) (hB₀ q₁ h)
            rw [if_pos hq1E, if_neg hq1_nB, if_neg (fun h => hq1_nB (Finset.mem_inter.mp h).1)]; omega
          · rw [if_neg hq1E]; split_ifs at hq1_S_le ⊢ <;> omega
      change 2 * (evenSupport G' L').card ≤ V_E'.card + 1 at hbd'
      omega
  -- Now dispatch `hexc : IsK3 G' ∨ IsK5 G' ∨ IsK5MinusE G'`!
  rcases hexc with hK3 | hK5 | hK5me
  · have := hK3.1; omega
  · -- **Case `IsK5 G'`:** Since `Δ(G) ≤ 5` and all degrees in `G'` are 4, MUST have `¬G.Adj t₃ c₂` and `¬G.Adj c₁ w₃`!
    have hne1 : ¬G.Adj t₃ c₂ := by
      intro he1
      have h1 := isK5_degree hK5 c2'
      rw [hdeg_c2', if_pos he1] at h1
      have h2 := hΔ c₂; omega
    have hne2 : ¬G.Adj c₁ w₃ := by
      intro he2
      have h1 := isK5_degree hK5 c1'
      rw [hdeg_c1', if_pos he2] at h1
      have h2 := hΔ c₁; omega
    -- Extract the 5th vertex `x' ∉ {c1', c2', t3', w3'}`!
    have hex_x : ∃ x' : {z : V // z ≠ u ∧ z ≠ v}, x' ≠ c1' ∧ x' ≠ c2' ∧ x' ≠ t3' ∧ x' ≠ w3' := by
      let S : Finset {z : V // z ≠ u ∧ z ≠ v} := Finset.univ \ {c1', c2', t3', w3'}
      have h4 : ({c1', c2', t3', w3'} : Finset _).card = 4 := by
        rw [Finset.card_insert_of_notMem (by simp [h4ne.1, h4ne.2.1, h4ne.2.2.1]),
          Finset.card_insert_of_notMem (by simp [h4ne.2.2.2.1, h4ne.2.2.2.2.1]),
          Finset.card_pair h4ne.2.2.2.2.2]
      have hS : S.card = 1 := by
        have hU : S.card + ({c1', c2', t3', w3'} : Finset _).card = Fintype.card {z : V // z ≠ u ∧ z ≠ v} := by
          rw [← Finset.card_union_of_disjoint Finset.sdiff_disjoint,
            Finset.sdiff_union_of_subset (Finset.subset_univ _), Finset.card_univ]
        rw [hK5.1, h4] at hU; omega
      obtain ⟨x', hx'⟩ := Finset.card_eq_one.mp hS
      have hmem : x' ∈ S := hx' ▸ Finset.mem_singleton_self x'
      simp only [S, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, not_or] at hmem
      exact ⟨x', hmem.1, hmem.2.1, hmem.2.2.1, hmem.2.2.2⟩
    obtain ⟨x', hxc1, hxc2, hxt3, hxw3⟩ := hex_x
    -- `K5_clean_decomp` with `z₀ = c1', z₁ = t3', s₀ = c2', s₁ = w3', s₂ = x'`!
    -- `P3 = [c2' - x' - w3']` ends at `c2' = q₁`, avoids `c1'` and `t3'`!
    obtain ⟨hcl', hsupp', hnot_c1, hnot_t3⟩ :=
      K5_clean_decomp hK5 h4ne.2.1 h4ne.1 h4ne.2.2.1 hxc1.symm h4ne.2.2.2.1.symm h4ne.2.2.2.2.2 hxt3.symm
        h4ne.2.2.2.2.1 hxc2.symm hxw3.symm
    have hq1_eq : q₁ = c₂ := by dsimp [q₁]; rw [if_neg hne1]
    have hq2_eq : q₂ = c₁ := by dsimp [q₂]; rw [if_neg hne2]
    have hq1'_eq : q1' = c2' := by dsimp [q1']; rw [if_neg hne1]
    have hq2'_eq : q2' = c1' := by dsimp [q2']; rw [if_neg hne2]
    have hve_card : (Finset.univ.filter (fun z : {z : V // z ≠ u ∧ z ≠ v} => Even (G'.degree z))).card = 5 := by
      have : Finset.univ.filter (fun z : {z : V // z ≠ u ∧ z ≠ v} => Even (G'.degree z)) = Finset.univ := by
        ext z; rw [Finset.mem_filter]; simp only [Finset.mem_univ, true_and, iff_true]
        rw [isK5_degree hK5 z]; decide
      rw [this, Finset.card_univ, hK5.1]
    have hq1_odd : Odd (G.degree q₁) := by
      have := (hpar_flip q1').1 (Or.inl hq1'_val)
      rw [hq1'_val] at this; exact this.mp (by rw [isK5_degree hK5 q1']; decide)
    refine hwin_merge1 _ _ hcl' ?_ ?_ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
      (Or.inl hq1_eq) ?_ ?_ ?_ (Or.inl ⟨hq1_odd, by rw [hsupp', hq1'_eq]; simp⟩)
    · rw [hve_card, hsupp', Finset.card_insert_of_notMem (by simp [h4ne.2.2.2.2.1, hxc2.symm]),
        Finset.card_pair hxw3.symm]
    · intro h2
      have hmem : q2' ∈ evenSupport G' _ :=
        mem_evenSupport.mpr ⟨by rw [isK5_degree hK5 q2']; decide, h2⟩
      rw [hsupp', hq2'_eq] at hmem
      simp [h4ne.1, h4ne.2.2.1, hxc1.symm] at hmem
    · rintro ⟨e, he, heq⟩
      have ht_mem : t₃ ∈ Sym2.map Subtype.val e := heq ▸ (by simp)
      induction e using Sym2.ind with | _ a b =>
      simp only [Sym2.map_mk, Sym2.mem_iff] at ht_mem
      have hab := (Walk.mem_edges_toSubgraph _).mp he
      rcases ht_mem with ha | hb
      · have hmem := Walk.fst_mem_support_of_mem_edges _ hab
        rw [show a = t3' from Subtype.ext ha.symm] at hmem; exact hnot_t3 hmem
      · have hmem := Walk.snd_mem_support_of_mem_edges _ hab
        rw [show b = t3' from Subtype.ext hb.symm] at hmem; exact hnot_t3 hmem
    · rintro ⟨e, he, heq⟩
      have hc_mem : c₁ ∈ Sym2.map Subtype.val e := heq ▸ (by simp)
      induction e using Sym2.ind with | _ a b =>
      simp only [Sym2.map_mk, Sym2.mem_iff] at hc_mem
      have hab := (Walk.mem_edges_toSubgraph _).mp he
      rcases hc_mem with ha | hb
      · have hmem := Walk.fst_mem_support_of_mem_edges _ hab
        rw [show a = c1' from Subtype.ext ha.symm] at hmem; exact hnot_c1 hmem
      · have hmem := Walk.snd_mem_support_of_mem_edges _ hab
        rw [show b = c1' from Subtype.ext hb.symm] at hmem; exact hnot_c1 hmem
    · intro x hx hcond
      rcases hcond with h | h | ⟨ha, _⟩ | ⟨ha, _⟩
      · rw [show x = c1' from Subtype.ext h] at hx; exact absurd hx hnot_c1
      · rw [h, hq1_eq]
      · exact absurd ha hne1
      · exact absurd ha hne2
  · -- **Case `IsK5MinusE G'`:** Our 2-line `D3 + D1` rule kills 180/180 cases!
    obtain ⟨hcard, oa, ob, hoab, hnadj, hfull⟩ := hK5me
    obtain ⟨e1, e2, e3, hoae1, hoae2, hoae3, hobe1, hobe2, hobe3, he12, he13, he23⟩ := fin5_other3 hcard hoab
    have hdeg := fun z => isK5MinusE_degree hcard hoab hnadj hfull z
    have hexh := card5_exhaust hcard hoab hoae1 hoae2 hoae3 hobe1 hobe2 hobe3 he12 he13 he23
    have hve_card : (Finset.univ.filter (fun z : {z : V // z ≠ u ∧ z ≠ v} => Even (G'.degree z))).card = 3 := by
      have hev4 : Even 4 := by decide
      have hnev3 : ¬Even 3 := by decide
      have : Finset.univ.filter (fun z : {z : V // z ≠ u ∧ z ≠ v} => Even (G'.degree z)) = {e1, e2, e3} := by
        ext z; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
        rw [hdeg z]
        rcases hexh z with rfl | rfl | rfl | rfl | rfl <;>
          simp [hev4, hnev3, hoab, hoae1, hoae2, hoae3, hobe1, hobe2, hobe3, he12, he13, he23,
            hoab.symm, hoae1.symm, hoae2.symm, hoae3.symm, hobe1.symm, hobe2.symm, hobe3.symm,
            he12.symm, he13.symm, he23.symm]
      rw [this, Finset.card_insert_of_notMem (by simp [he12, he13]), Finset.card_pair he23]
    -- Key `Δ ≤ 5` constraints: `e₁_in ⇒ c2' ∈ {oa, ob}` and `e₂_in ⇒ c1' ∈ {oa, ob}`!
    have hc2_odd_of_e1 : G.Adj t₃ c₂ → c2' = oa ∨ c2' = ob := by
      intro he1
      have h1 := hdeg c2'; rw [hdeg_c2', if_pos he1] at h1
      have h2 := hΔ c₂
      by_contra hno; rw [if_neg hno] at h1; omega
    have hc1_odd_of_e2 : G.Adj c₁ w₃ → c1' = oa ∨ c1' = ob := by
      intro he2
      have h1 := hdeg c1'; rw [hdeg_c1', if_pos he2] at h1
      have h2 := hΔ c₁
      by_contra hno; rw [if_neg hno] at h1; omega
    -- Helper: run `K5MinusE_clean_decomp3` with `(a1, a2, a3)` to merge at `a1 = q1'`!
    have runD3_q1 : ∀ (a1 a2 a3 : {z : V // z ≠ u ∧ z ≠ v}),
        oa ≠ a1 → oa ≠ a2 → oa ≠ a3 → ob ≠ a1 → ob ≠ a2 → ob ≠ a3 →
        a1 ≠ a2 → a1 ≠ a3 → a2 ≠ a3 →
        a1 = q1' → (q2' = oa ∨ q2' = ob ∨ q2' = a3) →
        a2 ≠ c1' → a2 ≠ c2' → (G.Adj t₃ c₂ → a2 ≠ t3') → (G.Adj c₁ w₃ → a2 ≠ w3') →
        s(a1.1, a2.1) ≠ s(t₃, c₂) → s(a1.1, a2.1) ≠ s(c₁, w₃) →
        HalfCleanAt G B₀ := by
      intro a1 a2 a3 h1 h2 h3 h4 h5 h6 h7 h8 h9 ha1 hq2_ok ha2c1 ha2c2 ha2t3 ha2w3 hne_e1 hne_e2
      obtain ⟨hcl', hsupp', hP1s⟩ :=
        K5MinusE_clean_decomp3 hcard hoab hnadj hfull h1 h2 h3 h4 h5 h6 h7 h8 h9
      have hq1_odd : Odd (G.degree q₁) := by
        have hfl := (hpar_flip q1').1 (Or.inl hq1'_val)
        rw [hq1'_val] at hfl
        exact hfl.mp (by rw [hdeg q1', if_neg (by rw [← ha1]; simp [h1.symm, h4.symm])]; decide)
      refine hwin_merge1 _ _ hcl' ?_ ?_ List.mem_cons_self
        (Or.inl (by change q₁ = a1.1; rw [ha1, hq1'_val])) ?_ ?_ ?_
        (Or.inl ⟨hq1_odd, by rw [hsupp', ← ha1]; simp⟩)
      · rw [hve_card, hsupp', Finset.card_pair h7]
      · intro hc
        rcases hq2_ok with hq | hq | hq
        · have hd : Odd (G'.degree q2') := by rw [hdeg q2', if_pos (Or.inl hq)]; decide
          rw [hcl'.2.1 q2' hd] at hc; omega
        · have hd : Odd (G'.degree q2') := by rw [hdeg q2', if_pos (Or.inr hq)]; decide
          rw [hcl'.2.1 q2' hd] at hc; omega
        · have hmem : q2' ∈ evenSupport G' _ :=
            mem_evenSupport.mpr ⟨by rw [hdeg q2', if_neg (by rw [hq]; simp [h3.symm, h6.symm])]; decide, hc⟩
          rw [hsupp', hq] at hmem; simp [h8.symm, h9.symm] at hmem
      · rw [mkP1_edgeSet]; rintro ⟨_, rfl, heq⟩; exact hne_e1 heq
      · rw [mkP1_edgeSet]; rintro ⟨_, rfl, heq⟩; exact hne_e2 heq
      · intro x hx hcond
        rcases (hP1s x).mp hx with rfl | rfl
        · rw [ha1, hq1'_val]
        · exfalso
          rcases hcond with h | h | ⟨ha, h⟩ | ⟨ha, h⟩
          · exact ha2c1 (Subtype.ext h)
          · exact ha2c2 (Subtype.ext h)
          · exact ha2t3 ha (Subtype.ext h)
          · exact ha2w3 ha (Subtype.ext h)
    -- Symmetric helper `runD3_q2`: merge at `a1 = q2'`!
    have runD3_q2 : ∀ (a1 a2 a3 : {z : V // z ≠ u ∧ z ≠ v}),
        oa ≠ a1 → oa ≠ a2 → oa ≠ a3 → ob ≠ a1 → ob ≠ a2 → ob ≠ a3 →
        a1 ≠ a2 → a1 ≠ a3 → a2 ≠ a3 →
        a1 = q2' → (q1' = oa ∨ q1' = ob ∨ q1' = a3) →
        a2 ≠ c1' → a2 ≠ c2' → (G.Adj t₃ c₂ → a2 ≠ t3') → (G.Adj c₁ w₃ → a2 ≠ w3') →
        s(a1.1, a2.1) ≠ s(t₃, c₂) → s(a1.1, a2.1) ≠ s(c₁, w₃) →
        HalfCleanAt G B₀ := by
      intro a1 a2 a3 h1 h2 h3 h4 h5 h6 h7 h8 h9 ha1 hq1_ok ha2c1 ha2c2 ha2t3 ha2w3 hne_e1 hne_e2
      obtain ⟨hcl', hsupp', hP1s⟩ :=
        K5MinusE_clean_decomp3 hcard hoab hnadj hfull h1 h2 h3 h4 h5 h6 h7 h8 h9
      have hq2_odd : Odd (G.degree q₂) := by
        have hfl := (hpar_flip q2').1 (Or.inr hq2'_val)
        rw [hq2'_val] at hfl
        exact hfl.mp (by rw [hdeg q2', if_neg (by rw [← ha1]; simp [h1.symm, h4.symm])]; decide)
      refine hwin_merge2 _ _ hcl' ?_ ?_ List.mem_cons_self
        (Or.inl (by change q₂ = a1.1; rw [ha1, hq2'_val])) ?_ ?_ ?_
        (Or.inl ⟨hq2_odd, by rw [hsupp', ← ha1]; simp⟩)
      · rw [hve_card, hsupp', Finset.card_pair h7]
      · intro hc
        rcases hq1_ok with hq | hq | hq
        · have hd : Odd (G'.degree q1') := by rw [hdeg q1', if_pos (Or.inl hq)]; decide
          rw [hcl'.2.1 q1' hd] at hc; omega
        · have hd : Odd (G'.degree q1') := by rw [hdeg q1', if_pos (Or.inr hq)]; decide
          rw [hcl'.2.1 q1' hd] at hc; omega
        · have hmem : q1' ∈ evenSupport G' _ :=
            mem_evenSupport.mpr ⟨by rw [hdeg q1', if_neg (by rw [hq]; simp [h3.symm, h6.symm])]; decide, hc⟩
          rw [hsupp', hq] at hmem; simp [h8.symm, h9.symm] at hmem
      · rw [mkP1_edgeSet]; rintro ⟨_, rfl, heq⟩; exact hne_e1 heq
      · rw [mkP1_edgeSet]; rintro ⟨_, rfl, heq⟩; exact hne_e2 heq
      · intro x hx hcond
        rcases (hP1s x).mp hx with rfl | rfl
        · rw [ha1, hq2'_val]
        · exfalso
          rcases hcond with h | h | ⟨ha, h⟩ | ⟨ha, h⟩
          · exact ha2c1 (Subtype.ext h)
          · exact ha2c2 (Subtype.ext h)
          · exact ha2t3 ha (Subtype.ext h)
          · exact ha2w3 ha (Subtype.ext h)
    -- Helper: ANY `a ∈ {e1, e2, e3}` distinct from `q1', q2'` satisfies `a ∉ V(Q)`!
    have hnot_VQ : ∀ a : {z : V // z ≠ u ∧ z ≠ v}, a ≠ oa → a ≠ ob → a ≠ q1' → a ≠ q2' →
        a ≠ c1' ∧ a ≠ c2' ∧ (G.Adj t₃ c₂ → a ≠ t3') ∧ (G.Adj c₁ w₃ → a ≠ w3') := by
      intro a haoa haob haq1 haq2
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro h; subst h
        by_cases he2 : G.Adj c₁ w₃
        · exact (hc1_odd_of_e2 he2).elim haoa haob
        · apply haq2; dsimp [q2']; rw [if_neg he2]
      · intro h; subst h
        by_cases he1 : G.Adj t₃ c₂
        · exact (hc2_odd_of_e1 he1).elim haoa haob
        · apply haq1; dsimp [q1']; rw [if_neg he1]
      · intro he1 h; apply haq1; dsimp [q1']; rw [if_pos he1]; exact h
      · intro he2 h; apply haq2; dsimp [q2']; rw [if_pos he2]; exact h
    -- Helper: given `a1 = q1' ∈ {e1, e2, e3}` and `a2 ≠ oa, ob, q1', q2'`, `s(a1.1, a2.1) ≠ s(c₁, w₃)` ALWAYS,
    -- and `s(a1.1, a2.1) ≠ s(t₃, c₂)` UNLESS `a2 = t3'`!
    have hD3_q1_of_ne_t3 : ∀ (a1 a2 a3 : {z : V // z ≠ u ∧ z ≠ v}),
        oa ≠ a1 → oa ≠ a2 → oa ≠ a3 → ob ≠ a1 → ob ≠ a2 → ob ≠ a3 →
        a1 ≠ a2 → a1 ≠ a3 → a2 ≠ a3 →
        a1 = q1' → (q2' = oa ∨ q2' = ob ∨ q2' = a3) → a2 ≠ t3' → HalfCleanAt G B₀ := by
      intro a1 a2 a3 h1 h2 h3 h4 h5 h6 h7 h8 h9 ha1 hq2_ok ha2t3
      have ha2q2 : a2 ≠ q2' := by
        rcases hq2_ok with hq | hq | hq
        · rw [hq]; exact h2.symm
        · rw [hq]; exact h5.symm
        · rw [hq]; exact h9
      obtain ⟨ha2c1, ha2c2, _, ha2w3⟩ := hnot_VQ a2 h2.symm h5.symm (ha1 ▸ h7.symm) ha2q2
      refine runD3_q1 a1 a2 a3 h1 h2 h3 h4 h5 h6 h7 h8 h9 ha1 hq2_ok ha2c1 ha2c2 (fun _ => ha2t3) ha2w3 ?_ ?_
      · intro heq
        rcases sym2_eq_iff_or.mp heq with ⟨hA, hB⟩ | ⟨hA, hB⟩
        · exact ha2c2 (Subtype.ext hB)
        · exact ha2t3 (Subtype.ext hB)
      · intro heq
        have ha1c1 : a1.1 ≠ c₁ := by
          rw [ha1, hq1'_val]; dsimp [q₁]; split_ifs; exact hc1t3.symm; exact hc12.symm
        rcases sym2_eq_iff_or.mp heq with ⟨hA, hB⟩ | ⟨hA, hB⟩
        · exact ha1c1 hA
        · exact ha2c1 (Subtype.ext hB)
    have hD3_q2_of_ne_w3 : ∀ (a1 a2 a3 : {z : V // z ≠ u ∧ z ≠ v}),
        oa ≠ a1 → oa ≠ a2 → oa ≠ a3 → ob ≠ a1 → ob ≠ a2 → ob ≠ a3 →
        a1 ≠ a2 → a1 ≠ a3 → a2 ≠ a3 →
        a1 = q2' → (q1' = oa ∨ q1' = ob ∨ q1' = a3) → a2 ≠ w3' → HalfCleanAt G B₀ := by
      intro a1 a2 a3 h1 h2 h3 h4 h5 h6 h7 h8 h9 ha1 hq1_ok ha2w3
      have ha2q1 : a2 ≠ q1' := by
        rcases hq1_ok with hq | hq | hq
        · rw [hq]; exact h2.symm
        · rw [hq]; exact h5.symm
        · rw [hq]; exact h9
      obtain ⟨ha2c1, ha2c2, ha2t3, _⟩ := hnot_VQ a2 h2.symm h5.symm ha2q1 (ha1 ▸ h7.symm)
      refine runD3_q2 a1 a2 a3 h1 h2 h3 h4 h5 h6 h7 h8 h9 ha1 hq1_ok ha2c1 ha2c2 ha2t3 (fun _ => ha2w3) ?_ ?_
      · intro heq
        have ha1c2 : a1.1 ≠ c₂ := by
          rw [ha1, hq2'_val]; dsimp [q₂]; split_ifs; exact hc2w3.symm; exact hc12
        rcases sym2_eq_iff_or.mp heq with ⟨hA, hB⟩ | ⟨hA, hB⟩
        · exact ha2c2 (Subtype.ext hB)
        · exact ha1c2 hA
      · intro heq
        rcases sym2_eq_iff_or.mp heq with ⟨hA, hB⟩ | ⟨hA, hB⟩
        · exact ha2w3 (Subtype.ext hB)
        · exact ha2c1 (Subtype.ext hB)
    have hq12' : q1' ≠ q2' := fun h => hq12 (hq1'_val.symm.trans ((congrArg Subtype.val h).trans hq2'_val))
    -- Now dispatch on `(q1', q2') ∈ {oa, ob, e1, e2, e3}²`!
    -- Subcase 1: `q1' ∈ {e1, e2, e3}` and `q2' ∈ {e1, e2, e3}`
    -- Subcase 2: `q1' ∈ {e1, e2, e3}` and `q2' ∈ {oa, ob}`
    -- Subcase 3: `q1' ∈ {oa, ob}` and `q2' ∈ {e1, e2, e3}`
    -- Subcase 4: `q1' ∈ {oa, ob}` and `q2' ∈ {oa, ob}` (forces `¬e₁_in ∧ ¬e₂_in`, `{c1', c2'} = {oa, ob}`!)
    have hsub1 : ∀ (a1 a2 a3 : {z : V // z ≠ u ∧ z ≠ v}),
        oa ≠ a1 → oa ≠ a2 → oa ≠ a3 → ob ≠ a1 → ob ≠ a2 → ob ≠ a3 →
        a1 ≠ a2 → a1 ≠ a3 → a2 ≠ a3 → a1 = q1' → a3 = q2' → HalfCleanAt G B₀ := by
      intro a1 a2 a3 h1 h2 h3 h4 h5 h6 h7 h8 h9 ha1 ha3
      by_cases ht : a2 = t3'
      · have hw : a2 ≠ w3' := by rw [ht]; exact h4ne.2.2.2.2.2
        exact hD3_q2_of_ne_w3 a3 a2 a1 h3 h2 h1 h6 h5 h4 h9.symm h8.symm h7.symm ha3 (Or.inr (Or.inr ha1.symm)) hw
      · exact hD3_q1_of_ne_t3 a1 a2 a3 h1 h2 h3 h4 h5 h6 h7 h8 h9 ha1 (Or.inr (Or.inr ha3.symm)) ht
    have hsub2 : ∀ (a1 a2 a3 : {z : V // z ≠ u ∧ z ≠ v}),
        oa ≠ a1 → oa ≠ a2 → oa ≠ a3 → ob ≠ a1 → ob ≠ a2 → ob ≠ a3 →
        a1 ≠ a2 → a1 ≠ a3 → a2 ≠ a3 → a1 = q1' → (q2' = oa ∨ q2' = ob) → HalfCleanAt G B₀ := by
      intro a1 a2 a3 h1 h2 h3 h4 h5 h6 h7 h8 h9 ha1 hq2o
      by_cases ht : a2 = t3'
      · have ht3 : a3 ≠ t3' := by rw [← ht]; exact h9.symm
        exact hD3_q1_of_ne_t3 a1 a3 a2 h1 h3 h2 h4 h6 h5 h8 h7 h9.symm ha1 (hq2o.imp id Or.inl) ht3
      · exact hD3_q1_of_ne_t3 a1 a2 a3 h1 h2 h3 h4 h5 h6 h7 h8 h9 ha1 (hq2o.imp id Or.inl) ht
    have hsub3 : ∀ (a1 a2 a3 : {z : V // z ≠ u ∧ z ≠ v}),
        oa ≠ a1 → oa ≠ a2 → oa ≠ a3 → ob ≠ a1 → ob ≠ a2 → ob ≠ a3 →
        a1 ≠ a2 → a1 ≠ a3 → a2 ≠ a3 → a1 = q2' → (q1' = oa ∨ q1' = ob) → HalfCleanAt G B₀ := by
      intro a1 a2 a3 h1 h2 h3 h4 h5 h6 h7 h8 h9 ha1 hq1o
      by_cases hw : a2 = w3'
      · have hw3 : a3 ≠ w3' := by rw [← hw]; exact h9.symm
        exact hD3_q2_of_ne_w3 a1 a3 a2 h1 h3 h2 h4 h6 h5 h8 h7 h9.symm ha1 (hq1o.imp id Or.inl) hw3
      · exact hD3_q2_of_ne_w3 a1 a2 a3 h1 h2 h3 h4 h5 h6 h7 h8 h9 ha1 (hq1o.imp id Or.inl) hw
    have hsub4 : (q1' = oa ∧ q2' = ob) ∨ (q1' = ob ∧ q2' = oa) → HalfCleanAt G B₀ := by
      intro hboth
      -- Force `¬G.Adj t₃ c₂` and `¬G.Adj c₁ w₃` (else `{t3', c2'} = {oa, ob}` or `{c1', w3'} = {oa, ob}`, contradicting `hnadj`!)
      have hne1 : ¬G.Adj t₃ c₂ := by
        intro he1
        have hq1t : q1' = t3' := by dsimp [q1']; rw [if_pos he1]
        have hadj' : G'.Adj t3' c2' := Or.inl he1
        rcases hc2_odd_of_e1 he1 with hc | hc <;> rcases hboth with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact h4ne.2.2.2.1.symm ((hq1t.symm.trans h1).trans hc.symm)
        · exact hnadj ((hq1t.symm.trans h1).symm ▸ hc ▸ hadj'.symm)
        · exact hnadj ((hq1t.symm.trans h1).symm ▸ hc ▸ hadj')
        · exact h4ne.2.2.2.1.symm ((hq1t.symm.trans h1).trans hc.symm)
      have hne2 : ¬G.Adj c₁ w₃ := by
        intro he2
        have hq2w : q2' = w3' := by dsimp [q2']; rw [if_pos he2]
        have hadj' : G'.Adj c1' w3' := Or.inl he2
        rcases hc1_odd_of_e2 he2 with hc | hc <;> rcases hboth with ⟨_, h2⟩ | ⟨_, h2⟩
        · exact hnadj (hc ▸ (hq2w.symm.trans h2) ▸ hadj')
        · exact h4ne.2.2.1 (hc.trans (hq2w.symm.trans h2).symm)
        · exact h4ne.2.2.1 (hc.trans (hq2w.symm.trans h2).symm)
        · exact hnadj (hc ▸ (hq2w.symm.trans h2) ▸ hadj'.symm)
      have hq1_eq : q₁ = c₂ := by dsimp [q₁]; rw [if_neg hne1]
      have hq2_eq : q₂ = c₁ := by dsimp [q₂]; rw [if_neg hne2]
      have hq1'_eq : q1' = c2' := by dsimp [q1']; rw [if_neg hne1]
      have hq2'_eq : q2' = c1' := by dsimp [q2']; rw [if_neg hne2]
      have hc2_ev : Even (G.degree c₂) := by
        have h1 := hdeg c2'; rw [hdeg_c2', if_neg hne1] at h1
        have hmem : c2' = oa ∨ c2' = ob := by
          rcases hboth with ⟨h, _⟩ | ⟨h, _⟩; exact Or.inl (hq1'_eq.symm.trans h); exact Or.inr (hq1'_eq.symm.trans h)
        rw [if_pos hmem] at h1; rw [Nat.even_iff]; omega
      have hc1_ev : Even (G.degree c₁) := by
        have h1 := hdeg c1'; rw [hdeg_c1', if_neg hne2] at h1
        have hmem : c1' = oa ∨ c1' = ob := by
          rcases hboth with ⟨_, h⟩ | ⟨_, h⟩; exact Or.inr (hq2'_eq.symm.trans h); exact Or.inl (hq2'_eq.symm.trans h)
        rw [if_pos hmem] at h1; rw [Nat.even_iff]; omega
      -- If `c₂ ∈ B₀`, merge at `c₂` via `K5MinusE_clean_decomp1` (with `oa' = c2', ob' = c1', e₃' = t3'`)!
      -- If `c₂ ∉ B₀`, `u ∈ B₀` (by `NoRule2`) ALREADY gives `+1` slack for plain `keep_keep`!
      by_cases hc2B : c₂ ∈ B₀
      · have hrunD1 : ∀ (oa' ob' a1 a2 a3 : {z : V // z ≠ u ∧ z ≠ v}),
            oa' ≠ ob' → ¬G'.Adj oa' ob' → (∀ x y, x ≠ y → s(x, y) ≠ s(oa', ob') → G'.Adj x y) →
            oa' ≠ a1 → oa' ≠ a2 → oa' ≠ a3 → ob' ≠ a1 → ob' ≠ a2 → ob' ≠ a3 →
            a1 ≠ a2 → a1 ≠ a3 → a2 ≠ a3 →
            oa' = c2' → ob' = c1' → a3 = t3' → HalfCleanAt G B₀ := by
          intro oa' ob' a1 a2 a3 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 hoa' hob' ha3'
          obtain ⟨hcl', hsupp', hnob, hne3, _⟩ :=
            K5MinusE_clean_decomp1 hcard h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
          refine hwin_merge1 _ _ hcl' ?_ ?_ List.mem_cons_self
            (Or.inl (by change q₁ = oa'.1; rw [hoa', hq1_eq])) ?_ ?_ ?_
            (Or.inr ⟨hq1_eq ▸ hc2_ev, hq1_eq ▸ hc2B⟩)
          · rw [hve_card, hsupp', Finset.card_pair h10]
          · have hd : Odd (G'.degree q2') := by
              rw [isK5MinusE_degree hcard h1 h2 h3 q2', if_pos (Or.inr (hq2'_eq.trans hob'.symm))]; decide
            rw [hcl'.2.1 q2' hd]; omega
          · rintro ⟨e, he, heq⟩
            have ht_mem : t₃ ∈ Sym2.map Subtype.val e := heq ▸ (by simp)
            induction e using Sym2.ind with | _ a b =>
            simp only [Sym2.map_mk, Sym2.mem_iff] at ht_mem
            have hab := (Walk.mem_edges_toSubgraph _).mp he
            rcases ht_mem with ha | hb
            · have hmem := Walk.fst_mem_support_of_mem_edges _ hab
              rw [show a = a3 from Subtype.ext (ha.symm.trans (congrArg Subtype.val ha3'.symm))] at hmem; exact hne3 hmem
            · have hmem := Walk.snd_mem_support_of_mem_edges _ hab
              rw [show b = a3 from Subtype.ext (hb.symm.trans (congrArg Subtype.val ha3'.symm))] at hmem; exact hne3 hmem
          · rintro ⟨e, he, heq⟩
            have hc_mem : c₁ ∈ Sym2.map Subtype.val e := heq ▸ (by simp)
            induction e using Sym2.ind with | _ a b =>
            simp only [Sym2.map_mk, Sym2.mem_iff] at hc_mem
            have hab := (Walk.mem_edges_toSubgraph _).mp he
            rcases hc_mem with ha | hb
            · have hmem := Walk.fst_mem_support_of_mem_edges _ hab
              rw [show a = ob' from Subtype.ext (ha.symm.trans (congrArg Subtype.val hob'.symm))] at hmem; exact hnob hmem
            · have hmem := Walk.snd_mem_support_of_mem_edges _ hab
              rw [show b = ob' from Subtype.ext (hb.symm.trans (congrArg Subtype.val hob'.symm))] at hmem; exact hnob hmem
          · intro x hx hcond
            rcases hcond with h | h | ⟨ha, _⟩ | ⟨ha, _⟩
            · rw [show x = ob' from Subtype.ext (h.trans (congrArg Subtype.val hob'.symm))] at hx
              exact absurd hx hnob
            · rw [h, hq1_eq]
            · exact absurd ha hne1
            · exact absurd ha hne2
        have hfull_sw : ∀ x y, x ≠ y → s(x, y) ≠ s(ob, oa) → G'.Adj x y := fun x y h1 h2 =>
          hfull x y h1 (by rwa [Sym2.eq_swap (a := oa) (b := ob)])
        rcases hboth with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have hoa_eq : oa = c2' := h1.symm.trans hq1'_eq
          have hob_eq : ob = c1' := h2.symm.trans hq2'_eq
          rcases hexh t3' with ht | ht | ht | ht | ht
          · exact absurd (ht.trans hoa_eq) h4ne.2.2.2.1.symm
          · exact absurd (ht.trans hob_eq) h4ne.2.1.symm
          · exact hrunD1 oa ob e2 e3 e1 hoab hnadj hfull hoae2 hoae3 hoae1 hobe2 hobe3 hobe1 he23 he12.symm he13.symm hoa_eq hob_eq ht.symm
          · exact hrunD1 oa ob e1 e3 e2 hoab hnadj hfull hoae1 hoae3 hoae2 hobe1 hobe3 hobe2 he13 he12 he23.symm hoa_eq hob_eq ht.symm
          · exact hrunD1 oa ob e1 e2 e3 hoab hnadj hfull hoae1 hoae2 hoae3 hobe1 hobe2 hobe3 he12 he13 he23 hoa_eq hob_eq ht.symm
        · have hob_eq : ob = c2' := h1.symm.trans hq1'_eq
          have hoa_eq : oa = c1' := h2.symm.trans hq2'_eq
          rcases hexh t3' with ht | ht | ht | ht | ht
          · exact absurd (ht.trans hoa_eq) h4ne.2.1.symm
          · exact absurd (ht.trans hob_eq) h4ne.2.2.2.1.symm
          · exact hrunD1 ob oa e2 e3 e1 hoab.symm (fun h => hnadj h.symm) hfull_sw hobe2 hobe3 hobe1 hoae2 hoae3 hoae1 he23 he12.symm he13.symm hob_eq hoa_eq ht.symm
          · exact hrunD1 ob oa e1 e3 e2 hoab.symm (fun h => hnadj h.symm) hfull_sw hobe1 hobe3 hobe2 hoae1 hoae3 hoae2 he13 he12 he23.symm hob_eq hoa_eq ht.symm
          · exact hrunD1 ob oa e1 e2 e3 hoab.symm (fun h => hnadj h.symm) hfull_sw hobe1 hobe2 hobe3 hoae1 hoae2 hoae3 he12 he13 he23 hob_eq hoa_eq ht.symm
      · -- `c₂ ∉ B₀`! Plain `K5MinusE_clean_decomp1` + `c3_surgery_keep_keep` wins directly!
        -- `u ∈ B₀` and `v ∈ B₀` by `NoRule2` (since `c₂` is an even neighbor of BOTH `u` and `v`!),
        -- and `u, v ∉ S_G` and `c₂ ∉ B₀`, so `Δb ≥ 2 + 1_{c₁∈B₀}` while `Δs ≤ 1_{c₁∈B₀}`, giving `2 Δs - Δb ≤ -1`!
        obtain ⟨hcl', hsupp', _, _, _⟩ :=
          K5MinusE_clean_decomp1 hcard hoab hnadj hfull hoae1 hoae2 hoae3 hobe1 hobe2 hobe3 he12 he13 he23
        obtain ⟨L, hL, hu0, hv0, hz_ec⟩ :=
          c3_surgery_keep_keep huv hdu hdv hNu hNv htw ht₃c₂ hc₁w₃ hcl'.1
        have huB : u ∈ B₀ := mem_B0_of_noRule2 hNR2 hdu huv (hu_adj c₂ (by simp)) hvc2 (by rw [hdv]; decide) hc2_ev
        have hvB : v ∈ B₀ := mem_B0_of_noRule2 hNR2 hdv huv.symm (hv_adj c₂ (by simp)) huc2 (by rw [hdu]; decide) hc2_ev
        apply hB0_card_eq L hL hu0 hv0
        · intro z
          have h := hz_ec z
          by_cases hz1 : z.1 = q₁
          · have hz2 : z.1 ≠ q₂ := by rw [hz1]; exact hq12
            rw [if_pos hz1, if_neg hz2] at h
            have hodd' : Odd (G'.degree z) := by
              have : z = q1' := Subtype.ext (hz1.trans hq1'_val.symm)
              rw [this, hdeg q1']; rcases hboth with ⟨ha, _⟩ | ⟨ha, _⟩ <;> [rw [if_pos (Or.inl ha)]; rw [if_pos (Or.inr ha)]] <;> decide
            rw [hcl'.2.1 z hodd'] at h
            exact ⟨fun _ => Or.inr (by omega), fun hodd => by rw [hz1, hq1_eq] at hodd; exact absurd hc2_ev (Nat.not_even_iff_odd.mpr hodd)⟩
          · by_cases hz2 : z.1 = q₂
            · rw [if_neg hz1, if_pos hz2] at h
              have hodd' : Odd (G'.degree z) := by
                have : z = q2' := Subtype.ext (hz2.trans hq2'_val.symm)
                rw [this, hdeg q2']; rcases hboth with ⟨_, hb⟩ | ⟨_, hb⟩ <;> [rw [if_pos (Or.inr hb)]; rw [if_pos (Or.inl hb)]] <;> decide
              rw [hcl'.2.1 z hodd'] at h
              exact ⟨fun _ => Or.inr (by omega), fun hodd => by rw [hz2, hq2_eq] at hodd; exact absurd hc1_ev (Nat.not_even_iff_odd.mpr hodd)⟩
            · rw [if_neg hz1, if_neg hz2] at h
              have hfl := (hpar_flip z).2 hz1 hz2
              exact ⟨fun hev => by rw [h]; simp only [add_zero]; exact hcl'.2.2 z (hfl.mpr hev),
                fun hodd => by rw [h]; simp only [add_zero]; exact hcl'.2.1 z (Nat.not_even_iff_odd.mp (mt hfl.mp (Nat.not_even_iff_odd.mpr hodd)))⟩
        · -- Direct card bound: `B₀ ∩ S_G ⊆ {c₁} ∪ {e1.1, e2.1}`, while `{u, v, e1.1, e2.1, e3.1} ⊆ B₀` (plus `c₁` if `c₁ ∈ B₀`)!
          have he_in_B0 : e1.1 ∈ B₀ ∧ e2.1 ∈ B₀ ∧ e3.1 ∈ B₀ := by
            have hne_q : ∀ x : {z : V // z ≠ u ∧ z ≠ v}, x ≠ oa → x ≠ ob → x.1 ≠ q₁ ∧ x.1 ≠ q₂ := by
              intro x hxa hxb
              rcases hboth with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · exact ⟨fun h => hxa ((Subtype.ext (h.trans hq1'_val.symm)).trans h1),
                       fun h => hxb ((Subtype.ext (h.trans hq2'_val.symm)).trans h2)⟩
              · exact ⟨fun h => hxb ((Subtype.ext (h.trans hq1'_val.symm)).trans h1),
                       fun h => hxa ((Subtype.ext (h.trans hq2'_val.symm)).trans h2)⟩
            have h1 := hfull_B0' e1 (by rw [hdeg e1, if_neg (by simp [hoae1.symm, hobe1.symm])]; decide)
            have h2 := hfull_B0' e2 (by rw [hdeg e2, if_neg (by simp [hoae2.symm, hobe2.symm])]; decide)
            have h3 := hfull_B0' e3 (by rw [hdeg e3, if_neg (by simp [hoae3.symm, hobe3.symm])]; decide)
            have hq1 := hne_q e1 hoae1.symm hobe1.symm
            have hq2 := hne_q e2 hoae2.symm hobe2.symm
            have hq3 := hne_q e3 hoae3.symm hobe3.symm
            rw [if_neg hq1.1, if_neg hq1.2] at h1
            rw [if_neg hq2.1, if_neg hq2.2] at h2
            rw [if_neg hq3.1, if_neg hq3.2] at h3
            exact ⟨h1, h2, h3⟩
          have h5_sub : ({u, v, e1.1, e2.1, e3.1} : Finset V) ⊆ B₀ := by
            intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl | rfl | rfl | rfl
            · exact huB
            · exact hvB
            · exact he_in_B0.1
            · exact he_in_B0.2.1
            · exact he_in_B0.2.2
          have h5_card : ({u, v, e1.1, e2.1, e3.1} : Finset V).card = 5 := by
            have he12' : e1.1 ≠ e2.1 := fun h => he12 (Subtype.ext h)
            have he13' : e1.1 ≠ e3.1 := fun h => he13 (Subtype.ext h)
            have he23' : e2.1 ≠ e3.1 := fun h => he23 (Subtype.ext h)
            rw [Finset.card_insert_of_notMem (by simp [huv_ne, e1.2.1.symm, e2.2.1.symm, e3.2.1.symm]),
              Finset.card_insert_of_notMem (by simp [e1.2.2.symm, e2.2.2.symm, e3.2.2.symm]),
              Finset.card_insert_of_notMem (by simp [he12', he13']), Finset.card_pair he23']
          have hB0_ge5 : 5 ≤ B₀.card := h5_card ▸ Finset.card_le_card h5_sub
          have hS_sub : B₀ ∩ evenSupport G L ⊆ {c₁, e1.1, e2.1} := by
            intro x hx
            obtain ⟨hxB, hxS⟩ := Finset.mem_inter.mp hx
            have hxu : x ≠ u := fun h => by
              have := (mem_evenSupport.mp hxS).2; rw [h, hu0] at this; omega
            have hxv : x ≠ v := fun h => by
              have := (mem_evenSupport.mp hxS).2; rw [h, hv0] at this; omega
            let x' : {z : V // z ≠ u ∧ z ≠ v} := ⟨x, hxu, hxv⟩
            rcases hexh x' with hx' | hx' | hx' | hx' | hx'
            · rcases hboth with ⟨h1, _⟩ | ⟨_, h2⟩
              · exfalso; exact hc2B (by have : x = c₂ := congrArg Subtype.val (hx'.trans (h1.symm.trans hq1'_eq)); rwa [← this])
              · have : x = c₁ := congrArg Subtype.val (hx'.trans (h2.symm.trans hq2'_eq)); simp [this]
            · rcases hboth with ⟨_, h2⟩ | ⟨h1, _⟩
              · have : x = c₁ := congrArg Subtype.val (hx'.trans (h2.symm.trans hq2'_eq)); simp [this]
              · exfalso; exact hc2B (by have : x = c₂ := congrArg Subtype.val (hx'.trans (h1.symm.trans hq1'_eq)); rwa [← this])
            · simp [show x = e1.1 from congrArg Subtype.val hx']
            · simp [show x = e2.1 from congrArg Subtype.val hx']
            · exfalso
              have hx_eq : x = e3.1 := congrArg Subtype.val hx'
              have he3_nq : e3.1 ≠ q₁ ∧ e3.1 ≠ q₂ := by
                rcases hboth with ⟨h1, h2⟩ | ⟨h1, h2⟩
                · exact ⟨fun h => hoae3 ((Subtype.ext (h.trans hq1'_val.symm)).trans h1).symm,
                         fun h => hobe3 ((Subtype.ext (h.trans hq2'_val.symm)).trans h2).symm⟩
                · exact ⟨fun h => hobe3 ((Subtype.ext (h.trans hq1'_val.symm)).trans h1).symm,
                         fun h => hoae3 ((Subtype.ext (h.trans hq2'_val.symm)).trans h2).symm⟩
              have hec := hz_ec e3; rw [if_neg he3_nq.1, if_neg he3_nq.2] at hec
              simp only [add_zero] at hec
              have hS2 := (mem_evenSupport.mp hxS).2
              rw [hx_eq, hec] at hS2
              have hmem : e3 ∈ evenSupport G' _ :=
                mem_evenSupport.mpr ⟨by rw [hdeg e3, if_neg (by simp [hoae3.symm, hobe3.symm])]; decide, hS2⟩
              rw [hsupp'] at hmem; simp [he13.symm, he23.symm] at hmem
          by_cases hc1B : c₁ ∈ B₀
          · have h6_sub : ({c₁, u, v, e1.1, e2.1, e3.1} : Finset V) ⊆ B₀ := by
              intro x hx; rcases Finset.mem_insert.mp hx with rfl | h; exact hc1B; exact h5_sub h
            have hc1_not5 : c₁ ∉ ({u, v, e1.1, e2.1, e3.1} : Finset V) := by
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
              have hc1_o : c1' = oa ∨ c1' = ob := by
                rcases hboth with ⟨_, h⟩ | ⟨_, h⟩
                · exact Or.inr (hq2'_eq.symm.trans h)
                · exact Or.inl (hq2'_eq.symm.trans h)
              refine ⟨huc1.symm, hvc1.symm, ?_, ?_, ?_⟩
              · intro h; exact hc1_o.elim (fun ho => hoae1 (ho.symm.trans (Subtype.ext h))) (fun ho => hobe1 (ho.symm.trans (Subtype.ext h)))
              · intro h; exact hc1_o.elim (fun ho => hoae2 (ho.symm.trans (Subtype.ext h))) (fun ho => hobe2 (ho.symm.trans (Subtype.ext h)))
              · intro h; exact hc1_o.elim (fun ho => hoae3 (ho.symm.trans (Subtype.ext h))) (fun ho => hobe3 (ho.symm.trans (Subtype.ext h)))
            have hB0_ge6 : 6 ≤ B₀.card := by
              have hle := Finset.card_le_card h6_sub
              rw [Finset.card_insert_of_notMem hc1_not5, h5_card] at hle; exact hle
            have hS_le3 : (B₀ ∩ evenSupport G L).card ≤ 3 :=
              (Finset.card_le_card hS_sub).trans (by exact Finset.card_le_three)
            omega
          · have hS_sub2 : B₀ ∩ evenSupport G L ⊆ {e1.1, e2.1} := by
              intro x hx
              have h1 := hS_sub hx
              rcases Finset.mem_insert.mp h1 with rfl | h2
              · exact absurd (Finset.mem_inter.mp hx).1 hc1B
              · exact h2
            have hS_le2 : (B₀ ∩ evenSupport G L).card ≤ 2 :=
              (Finset.card_le_card hS_sub2).trans (Finset.card_le_two)
            omega
    rcases hexh q1' with h1 | h1 | h1 | h1 | h1 <;> rcases hexh q2' with h2 | h2 | h2 | h2 | h2
    · exact absurd (h1.trans h2.symm) hq12'
    · exact hsub4 (Or.inl ⟨h1, h2⟩)
    · exact hsub3 e1 e2 e3 hoae1 hoae2 hoae3 hobe1 hobe2 hobe3 he12 he13 he23 h2.symm (Or.inl h1)
    · exact hsub3 e2 e1 e3 hoae2 hoae1 hoae3 hobe2 hobe1 hobe3 he12.symm he23 he13 h2.symm (Or.inl h1)
    · exact hsub3 e3 e1 e2 hoae3 hoae1 hoae2 hobe3 hobe1 hobe2 he13.symm he23.symm he12 h2.symm (Or.inl h1)
    · exact hsub4 (Or.inr ⟨h1, h2⟩)
    · exact absurd (h1.trans h2.symm) hq12'
    · exact hsub3 e1 e2 e3 hoae1 hoae2 hoae3 hobe1 hobe2 hobe3 he12 he13 he23 h2.symm (Or.inr h1)
    · exact hsub3 e2 e1 e3 hoae2 hoae1 hoae3 hobe2 hobe1 hobe3 he12.symm he23 he13 h2.symm (Or.inr h1)
    · exact hsub3 e3 e1 e2 hoae3 hoae1 hoae2 hobe3 hobe1 hobe2 he13.symm he23.symm he12 h2.symm (Or.inr h1)
    · exact hsub2 e1 e2 e3 hoae1 hoae2 hoae3 hobe1 hobe2 hobe3 he12 he13 he23 h1.symm (Or.inl h2)
    · exact hsub2 e1 e2 e3 hoae1 hoae2 hoae3 hobe1 hobe2 hobe3 he12 he13 he23 h1.symm (Or.inr h2)
    · exact absurd (h1.trans h2.symm) hq12'
    · exact hsub1 e1 e3 e2 hoae1 hoae3 hoae2 hobe1 hobe3 hobe2 he13 he12 he23.symm h1.symm h2.symm
    · exact hsub1 e1 e2 e3 hoae1 hoae2 hoae3 hobe1 hobe2 hobe3 he12 he13 he23 h1.symm h2.symm
    · exact hsub2 e2 e1 e3 hoae2 hoae1 hoae3 hobe2 hobe1 hobe3 he12.symm he23 he13 h1.symm (Or.inl h2)
    · exact hsub2 e2 e1 e3 hoae2 hoae1 hoae3 hobe2 hobe1 hobe3 he12.symm he23 he13 h1.symm (Or.inr h2)
    · exact hsub1 e2 e3 e1 hoae2 hoae3 hoae1 hobe2 hobe3 hobe1 he23 he12.symm he13.symm h1.symm h2.symm
    · exact absurd (h1.trans h2.symm) hq12'
    · exact hsub1 e2 e1 e3 hoae2 hoae1 hoae3 hobe2 hobe1 hobe3 he12.symm he23 he13 h1.symm h2.symm
    · exact hsub2 e3 e1 e2 hoae3 hoae1 hoae2 hobe3 hobe1 hobe2 he13.symm he23.symm he12 h1.symm (Or.inl h2)
    · exact hsub2 e3 e1 e2 hoae3 hoae1 hoae2 hobe3 hobe1 hobe2 he13.symm he23.symm he12 h1.symm (Or.inr h2)
    · exact hsub1 e3 e2 e1 hoae3 hoae2 hoae1 hobe3 hobe2 hobe1 he23.symm he13.symm he12.symm h1.symm h2.symm
    · exact hsub1 e3 e1 e2 hoae3 hoae1 hoae2 hobe3 hobe1 hobe2 he13.symm he23.symm he12 h1.symm h2.symm
    · exact absurd (h1.trans h2.symm) hq12'

end Erdos583.C1HCC3