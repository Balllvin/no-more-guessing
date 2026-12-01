import C1HCC3Core

/-!
# Erdős Problem 583 — `HalfClean` `C3` Lift (`EXT/EXT` Surgeries, `exc_full` Pickers & `halfClean_C3_lift`)

Imports `C1HCC3Core` and completes `halfClean_C3_lift`:
1. `c3_surgery_ext_both_00` (`¬e₁_in ∧ ¬e₂_in`, both `P₁ = P₂` and `P₁ ≠ P₂`),
2. `c3_surgery_ext_both_10` (`e₁_in ∧ ¬e₂_in`, including our 3-line `e₂ ∈ P₁` rewiring!),
3. `c3_11_pigeonhole` + `c3_11_exec` + `c3_surgery_ext_both_11` (`e₁_in ∧ e₂_in`, including our
   4-line `deg ≤ 3` pigeonhole AND our 3-line `ea ∈ P₂` rewiring!),
4. `c3_disjoint_exc_custom` and `c3_connected_exc_win` (all `K₃`, `K₅`, `K₅ - e` `exc_full` cases!),
5. `halfClean_C3_lift` (the complete `C3` theorem under `NoRule2` and `Δ(G) ≤ 5`!).
-/

set_option linter.style.moduleDocstring false
set_option linter.style.longLine false

open SimpleGraph Erdos583.C6Api Erdos583.C5BlockReduction Erdos583.C5BlockExt
open Erdos583.C6AllOdd Erdos583.C5CleanPair Erdos583.C1LocalPivot Erdos583.C5ForestCleanPair
open Erdos583.C5TriFreeCactusPTree Erdos583.C3BPReductions Erdos583.C1HCBase Erdos583.C1HCC3

namespace Erdos583.C1HCC3

/-- Cast walk endpoints cleanly without dependent `▸` friction. -/
lemma walk_cast {V : Type*} {G : SimpleGraph V} {a a' b b' : V}
    (w : G.Walk a b) (ha : a = a') (hb : b = b') :
    ∃ w' : G.Walk a' b', w'.IsPath = w.IsPath ∧
      w'.toSubgraph.edgeSet = w.toSubgraph.edgeSet ∧
      (∀ z, z ∈ w'.support ↔ z ∈ w.support) := by
  subst ha; subst hb; exact ⟨w, rfl, rfl, fun _ => Iff.rfl⟩

/-! ## 1. `EXT/EXT` Surgeries (`(0,0)`, `(1,0)`, `(1,1)`) -/

/-- **Surgery 3A (`c3_surgery_ext_both_00`):**
`¬G.Adj t₃ c₂`, `¬G.Adj c₁ w₃`, `ec'(c₂) = 2`, `ec'(c₁) = 2` →
`ec_G(u) = 2, ec_G(v) = 2, ec_G(c₂) = 1, ec_G(c₁) = 1`, all others unchanged!
Handles both `P₁ = P₂` and `P₁ ≠ P₂`! -/
theorem c3_surgery_ext_both_00 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {u v c₁ c₂ t₃ w₃ : V}
    (huv : G.Adj u v) (hdu : G.degree u = 4) (hdv : G.degree v = 4)
    (hNu : G.neighborFinset u = {v, c₁, c₂, t₃})
    (hNv : G.neighborFinset v = {u, c₁, c₂, w₃})
    (htw : t₃ ≠ w₃) (ht₃c₂ : t₃ ≠ c₂) (hc₁w₃ : c₁ ≠ w₃)
    (hne1 : ¬G.Adj t₃ c₂) (hne2 : ¬G.Adj c₁ w₃)
    {L' : List (PathPiece (bpC3Graph G u v c₁ c₂ t₃ w₃ ht₃c₂ hc₁w₃))}
    (hL' : IsPathListDecomp (bpC3Graph G u v c₁ c₂ t₃ w₃ ht₃c₂ hc₁w₃) L')
    (hc2_ec2 : endCount L' ⟨c₂, by
      obtain ⟨_, _, huc2, _, _, _, hvc2, _, _, _, _, _, _, _, _⟩ :=
        c3_six_distinct huv hdu hdv hNu hNv htw
      exact ⟨huc2.symm, hvc2.symm⟩⟩ = 2)
    (hc1_ec2 : endCount L' ⟨c₁, by
      obtain ⟨_, huc1, _, _, _, hvc1, _, _, _, _, _, _, _, _, _⟩ :=
        c3_six_distinct huv hdu hdv hNu hNv htw
      exact ⟨huc1.symm, hvc1.symm⟩⟩ = 2) :
    ∃ L : List (PathPiece G),
      IsPathListDecomp G L ∧
      endCount L u = 2 ∧ endCount L v = 2 ∧
      (∀ z : {z : V // z ≠ u ∧ z ≠ v},
        endCount L z.1 = if z.1 = c₂ ∨ z.1 = c₁ then 1 else endCount L' z) := by
  let G' := bpC3Graph G u v c₁ c₂ t₃ w₃ ht₃c₂ hc₁w₃
  obtain ⟨huv_ne, huc1, huc2, hut3, huw3, hvc1, hvc2, hvt3, hvw3, hc12, hc1t3, _, hc2t3, hc2w3, _⟩ :=
    c3_six_distinct huv hdu hdv hNu hNv htw
  have hu_adj : ∀ z ∈ ({v, c₁, c₂, t₃} : Finset V), G.Adj u z := fun z hz =>
    (mem_neighborFinset G u z).mp (hNu ▸ hz)
  have hv_adj : ∀ z ∈ ({u, c₁, c₂, w₃} : Finset V), G.Adj v z := fun z hz =>
    (mem_neighborFinset G v z).mp (hNv ▸ hz)
  let c2' : {z : V // z ≠ u ∧ z ≠ v} := ⟨c₂, huc2.symm, hvc2.symm⟩
  let c1' : {z : V // z ≠ u ∧ z ≠ v} := ⟨c₁, huc1.symm, hvc1.symm⟩
  have hc2_2 : 2 ≤ endCount L' c2' := by have : c2' = ⟨c₂, _⟩ := Subtype.ext rfl; rw [this, hc2_ec2]
  have hc1_2 : 2 ≤ endCount L' c1' := by have : c1' = ⟨c₁, _⟩ := Subtype.ext rfl; rw [this, hc1_ec2]
  -- Pick `P₁` ending at `c₂'` avoiding `e₂ = s(c₁, w₃)`.
  obtain ⟨A₁, A₂, R0, hperm0, hA1_end, hA2_end⟩ := exists_two_pieces_ending_at hc2_2
  have hex_P1 : ∃ P₁ R₁, L'.Perm (P₁ :: R₁) ∧ (c2' = P₁.fst ∨ c2' = P₁.snd) ∧
      s(c₁, w₃) ∉ Sym2.map Subtype.val '' P₁.walk.toSubgraph.edgeSet := by
    by_cases h1 : s(c₁, w₃) ∈ Sym2.map Subtype.val '' A₁.walk.toSubgraph.edgeSet
    · have h2 : s(c₁, w₃) ∉ Sym2.map Subtype.val '' A₂.walk.toSubgraph.edgeSet := by
        intro h2
        have hpd0 := pairwiseEdgeDisj_of_perm hperm0 hL'.1
        rw [PairwiseEdgeDisj, List.pairwise_cons] at hpd0
        have hdisj := Set.disjoint_image_of_injective (Sym2.map.injective Subtype.val_injective) (hpd0.1 A₂ (by simp))
        exact Set.disjoint_left.mp hdisj h1 h2
      exact ⟨A₂, A₁ :: R0, hperm0.trans (List.Perm.swap A₂ A₁ R0), hA2_end, h2⟩
    · exact ⟨A₁, A₂ :: R0, hperm0, hA1_end, h1⟩
  obtain ⟨P₁, R₁, hperm1, hP1_end, hP1_not_e2⟩ := hex_P1
  -- Check whether `P₁` ALSO ends at `c₁'` AND avoids `e₁ = s(t₃, c₂)`!
  let wV : G.Walk c₂ v := Walk.cons (hv_adj c₂ (by simp)).symm Walk.nil
  let wU : G.Walk c₁ u := Walk.cons (hu_adj c₁ (by simp)).symm Walk.nil
  let Q := mkP1 huv
  have hwV_p : wV.IsPath := by rw [Walk.isPath_def]; simp [wV, hvc2.symm]
  have hwU_p : wU.IsPath := by rw [Walk.isPath_def]; simp [wU, huc1.symm]
  have hwV_e : wV.toSubgraph.edgeSet = {s(c₂, v)} := by ext e; simp [wV]
  have hwU_e : wU.toSubgraph.edgeSet = {s(c₁, u)} := by ext e; simp [wU]
  have hQ_e : Q.walk.toSubgraph.edgeSet = {s(u, v)} := mkP1_edgeSet huv
  have hQ3_eq : Q.walk.toSubgraph.edgeSet ∪ wV.toSubgraph.edgeSet ∪ wU.toSubgraph.edgeSet =
      {s(c₂, v), s(v, u), s(u, c₁)} ∪
        (if G.Adj t₃ c₂ then {s(t₃, c₂)} else ∅) ∪
        (if G.Adj c₁ w₃ then {s(c₁, w₃)} else ∅) := by
    rw [hQ_e, hwV_e, hwU_e, if_neg hne1, if_neg hne2, Set.union_empty, Set.union_empty]
    ext e
    simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ((rfl | rfl) | rfl)
      · exact Or.inr (Or.inl (Sym2.eq_swap))
      · exact Or.inl rfl
      · exact Or.inr (Or.inr (Sym2.eq_swap))
    · rintro (rfl | rfl | rfl)
      · exact Or.inl (Or.inr rfl)
      · exact Or.inl (Or.inl (Sym2.eq_swap))
      · exact Or.inr (Sym2.eq_swap)
  have hdisj_QV : Disjoint Q.walk.toSubgraph.edgeSet wV.toSubgraph.edgeSet := by
    rw [hQ_e, hwV_e, Set.disjoint_left]; intro e h1 h2
    rw [Set.mem_singleton_iff] at h1 h2; subst h1
    rcases sym2_eq_iff_or.mp h2 with ⟨hA, hB⟩ | ⟨hA, hB⟩ <;> ((try subst hA); (try subst hB); contradiction)
  have hdisj_QU : Disjoint Q.walk.toSubgraph.edgeSet wU.toSubgraph.edgeSet := by
    rw [hQ_e, hwU_e, Set.disjoint_left]; intro e h1 h2
    rw [Set.mem_singleton_iff] at h1 h2; subst h1
    rcases sym2_eq_iff_or.mp h2 with ⟨hA, hB⟩ | ⟨hA, hB⟩ <;> ((try subst hA); (try subst hB); contradiction)
  have hdisj_VU : Disjoint wV.toSubgraph.edgeSet wU.toSubgraph.edgeSet := by
    rw [hwV_e, hwU_e, Set.disjoint_left]; intro e h1 h2
    rw [Set.mem_singleton_iff] at h1 h2; subst h1
    rcases sym2_eq_iff_or.mp h2 with ⟨hA, hB⟩ | ⟨hA, hB⟩ <;> ((try subst hA); (try subst hB); contradiction)
  by_cases hsame : (c1' = P₁.fst ∨ c1' = P₁.snd) ∧ s(t₃, c₂) ∉ Sym2.map Subtype.val '' P₁.walk.toSubgraph.edgeSet
  · -- Subcase `P₁ = P₂`: extend `φ P₁` at `c₂` by `[c₂ - v]`, then at `c₁` by `[c₁ - u]`, add `[u - v]`!
    have hL'_perm : IsPathListDecomp G' (P₁ :: R₁) :=
      ⟨pairwiseEdgeDisj_of_perm hperm1 hL'.1, (edgeUnion_of_perm hperm1).symm.trans hL'.2⟩
    obtain ⟨φ, hφ_ends, _, hφ_u, hφ_v, hpd, hunion, hend, hend_u, hend_v⟩ :=
      c3_lift_decomp huv hdu hdv hNu hNv htw ht₃c₂ hc₁w₃ true true (by simp) (by simp) hL'_perm
    have hP1_c2 : c₂ = (φ P₁).fst ∨ c₂ = (φ P₁).snd := by
      rcases hP1_end with h | h
      · exact Or.inl ((congrArg Subtype.val h).trans (hφ_ends P₁).1.symm)
      · exact Or.inr ((congrArg Subtype.val h).trans (hφ_ends P₁).2.symm)
    have hP1_c1 : c₁ = (φ P₁).fst ∨ c₁ = (φ P₁).snd := by
      rcases hsame.1 with h | h
      · exact Or.inl ((congrArg Subtype.val h).trans (hφ_ends P₁).1.symm)
      · exact Or.inr ((congrArg Subtype.val h).trans (hφ_ends P₁).2.symm)
    have hinter1 : ∀ z, z ∈ (φ P₁).walk.support → z ∈ wV.support → z = c₂ := by
      intro z hzP hzW
      simp only [wV, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hzW
      rcases hzW with h1 | h2
      · exact h1
      · rw [h2] at hzP; exact absurd ((hφ_v P₁).mp hzP).2 hP1_not_e2
    obtain ⟨M₁, hM₁e, hM₁s, hM₁_ends⟩ := extend_piece_by_walk (φ P₁) hP1_c2 wV hwV_p hvc2.symm hinter1
    have hM₁_c1 : c₁ = M₁.fst ∨ c₁ = M₁.snd := by
      have h := hM₁_ends c₁
      rw [if_pos hP1_c1, if_neg hc12, if_neg hvc1.symm] at h
      by_contra hno; rw [if_neg hno] at h; omega
    have hinter2 : ∀ z, z ∈ M₁.walk.support → z ∈ wU.support → z = c₁ := by
      intro z hzM hzW
      simp only [wU, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hzW
      rcases hzW with h1 | h2
      · exact h1
      · rw [h2] at hzM
        rcases (hM₁s u).mp hzM with hzP | hzV
        · exact absurd ((hφ_u P₁).mp hzP).2 hsame.2
        · simp only [wV, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hzV
          rcases hzV with h | h; exact absurd h huc2; exact absurd h huv_ne
    obtain ⟨M₂, hM₂e, _, hM₂_ends⟩ := extend_piece_by_walk M₁ hM₁_c1 wU hwU_p huc1.symm hinter2
    obtain ⟨hQ3_disj, hQ3_union⟩ := c3_Q_disj_and_union huv hdu hdv hNu hNv htw hQ3_eq hunion
    rw [List.map_cons, PairwiseEdgeDisj, List.pairwise_cons] at hpd
    have hpd_full : PairwiseEdgeDisj (Q :: M₂ :: R₁.map φ) := by
      rw [PairwiseEdgeDisj, List.pairwise_cons, List.pairwise_cons]
      refine ⟨?_, ?_, hpd.2⟩
      · intro P hP
        rcases List.mem_cons.mp hP with rfl | hPR
        · rw [hM₂e, hM₁e]
          refine Disjoint.union_right (Disjoint.union_right ?_ hdisj_QV) hdisj_QU
          exact (Disjoint.mono_left (Set.subset_union_left.trans Set.subset_union_left) hQ3_disj).mono_right
            (Set.subset_iUnion₂ (s := fun P (_ : P ∈ (P₁ :: R₁).map φ) => P.walk.toSubgraph.edgeSet) (φ P₁) (by simp))
        · exact (Disjoint.mono_left (Set.subset_union_left.trans Set.subset_union_left) hQ3_disj).mono_right
            (Set.subset_iUnion₂ (s := fun P (_ : P ∈ (P₁ :: R₁).map φ) => P.walk.toSubgraph.edgeSet) P (by simp [hPR]))
      · intro P hP
        rw [hM₂e, hM₁e]
        refine Disjoint.union_left (Disjoint.union_left (hpd.1 P hP) ?_) ?_
        · exact (Disjoint.mono_left (Set.subset_union_right.trans Set.subset_union_left) hQ3_disj).mono_right
            (Set.subset_iUnion₂ (s := fun P (_ : P ∈ (P₁ :: R₁).map φ) => P.walk.toSubgraph.edgeSet) P (by simp [hP]))
        · exact (Disjoint.mono_left Set.subset_union_right hQ3_disj).mono_right
            (Set.subset_iUnion₂ (s := fun P (_ : P ∈ (P₁ :: R₁).map φ) => P.walk.toSubgraph.edgeSet) P (by simp [hP]))
    have hu_full : edgeUnion (Q :: M₂ :: R₁.map φ) = G.edgeSet := by
      rw [edgeUnion_cons, edgeUnion_cons, hM₂e, hM₁e]
      have hEq : Q.walk.toSubgraph.edgeSet ∪ ((φ P₁).walk.toSubgraph.edgeSet ∪ wV.toSubgraph.edgeSet ∪ wU.toSubgraph.edgeSet ∪ edgeUnion (R₁.map φ)) =
          (Q.walk.toSubgraph.edgeSet ∪ wV.toSubgraph.edgeSet ∪ wU.toSubgraph.edgeSet) ∪ edgeUnion ((P₁ :: R₁).map φ) := by
        rw [List.map_cons, edgeUnion_cons]; ac_rfl
      rw [hEq]; exact hQ3_union
    have hend_full : ∀ w : V, endCount (Q :: M₂ :: R₁.map φ) w + (if w = c₂ then 1 else 0) + (if w = c₁ then 1 else 0) =
        endCount ((P₁ :: R₁).map φ) w + (if w = u then 2 else 0) + (if w = v then 2 else 0) := by
      intro w
      rw [List.map_cons, endCount_cons_eq, endCount_cons_eq, endCount_cons_eq]
      have h1 := hM₁_ends w; have h2 := hM₂_ends w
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
    refine ⟨Q :: M₂ :: R₁.map φ, ⟨hpd_full, hu_full⟩, ?_, ?_, ?_⟩
    · have h := hend_full u; rw [hend_u, if_neg huc2, if_neg huc1, if_pos rfl, if_neg huv_ne] at h; omega
    · have h := hend_full v; rw [hend_v, if_neg hvc2, if_neg hvc1, if_neg huv_ne.symm, if_pos rfl] at h; omega
    · intro z
      have h := hend_full z.1
      rw [hend z, ← endCount_of_perm hperm1 z, if_neg z.2.1, if_neg z.2.2] at h
      by_cases hzc2 : z.1 = c₂
      · have hze : z = c2' := Subtype.ext hzc2
        have hzc1 : z.1 ≠ c₁ := by rw [hzc2]; exact hc12.symm
        rw [if_pos hzc2, if_neg hzc1] at h
        rw [if_pos (Or.inl hzc2)]
        have hv : endCount L' z = 2 := by rw [hze]; convert hc2_ec2
        omega
      · by_cases hzc1 : z.1 = c₁
        · have hze : z = c1' := Subtype.ext hzc1
          rw [if_neg hzc2, if_pos hzc1] at h
          rw [if_pos (Or.inr hzc1)]
          have hv : endCount L' z = 2 := by rw [hze]; convert hc1_ec2
          omega
        · rw [if_neg hzc2, if_neg hzc1] at h
          rw [if_neg (fun h' => h'.elim hzc2 hzc1)]; omega
  · -- Subcase `¬hsame`: pick `P₂ ∈ R₁` ending at `c₁'` AND avoiding `e₁ = s(t₃, c₂)`!
    have hex_P2 : ∃ P₂ R₂, R₁.Perm (P₂ :: R₂) ∧ (c1' = P₂.fst ∨ c1' = P₂.snd) ∧
        s(t₃, c₂) ∉ Sym2.map Subtype.val '' P₂.walk.toSubgraph.edgeSet := by
      by_cases hP1_c1 : c1' = P₁.fst ∨ c1' = P₁.snd
      · -- Then `s(t₃, c₂) ∈ P₁` (by `¬hsame`)! Since `ec'(c₁') = 2`, there is another `P₂ ∈ R₁` ending at `c₁'` (hence avoiding `s(t₃, c₂)` by disjointness!).
        have hP1_e1 : s(t₃, c₂) ∈ Sym2.map Subtype.val '' P₁.walk.toSubgraph.edgeSet := by
          by_contra hno; exact hsame ⟨hP1_c1, hno⟩
        have hR1_ge1 : 1 ≤ endCount R₁ c1' := by
          have h := endCount_of_perm hperm1 c1'
          rw [endCount_cons_eq, if_pos hP1_c1] at h; omega
        obtain ⟨P₂, R₂, hperm2, hP2_end⟩ := exists_piece_ending_at hR1_ge1
        have hP2_not_e1 : s(t₃, c₂) ∉ Sym2.map Subtype.val '' P₂.walk.toSubgraph.edgeSet := by
          intro h2
          have hpd1 := pairwiseEdgeDisj_of_perm (hperm1.trans (hperm2.cons P₁)) hL'.1
          rw [PairwiseEdgeDisj, List.pairwise_cons] at hpd1
          have hdisj := Set.disjoint_image_of_injective (Sym2.map.injective Subtype.val_injective) (hpd1.1 P₂ (by simp))
          exact Set.disjoint_left.mp hdisj hP1_e1 h2
        exact ⟨P₂, R₂, hperm2, hP2_end, hP2_not_e1⟩
      · -- `P₁` does NOT end at `c₁'`, so BOTH pieces ending at `c₁'` lie in `R₁`! At least one avoids `s(t₃, c₂)`!
        have hR1_ge2 : 2 ≤ endCount R₁ c1' := by
          have h := endCount_of_perm hperm1 c1'
          rw [endCount_cons_eq, if_neg hP1_c1] at h; omega
        obtain ⟨B₁, B₂, R₂, hperm2, hB1_end, hB2_end⟩ := exists_two_pieces_ending_at hR1_ge2
        by_cases h1 : s(t₃, c₂) ∈ Sym2.map Subtype.val '' B₁.walk.toSubgraph.edgeSet
        · have h2 : s(t₃, c₂) ∉ Sym2.map Subtype.val '' B₂.walk.toSubgraph.edgeSet := by
            intro h2
            have hpd1 := pairwiseEdgeDisj_of_perm (hperm1.trans (hperm2.cons P₁)) hL'.1
            rw [PairwiseEdgeDisj, List.pairwise_cons, List.pairwise_cons] at hpd1
            have hdisj := Set.disjoint_image_of_injective (Sym2.map.injective Subtype.val_injective) (hpd1.2.1 B₂ (by simp))
            exact Set.disjoint_left.mp hdisj h1 h2
          exact ⟨B₂, B₁ :: R₂, hperm2.trans (List.Perm.swap B₂ B₁ R₂), hB2_end, h2⟩
        · exact ⟨B₁, B₂ :: R₂, hperm2, hB1_end, h1⟩
    obtain ⟨P₂, R₂, hperm2, hP2_end, hP2_not_e1⟩ := hex_P2
    have hperm12 : L'.Perm (P₁ :: P₂ :: R₂) := hperm1.trans (hperm2.cons P₁)
    have hL'_perm : IsPathListDecomp G' (P₁ :: P₂ :: R₂) :=
      ⟨pairwiseEdgeDisj_of_perm hperm12 hL'.1, (edgeUnion_of_perm hperm12).symm.trans hL'.2⟩
    obtain ⟨φ, hφ_ends, _, hφ_u, hφ_v, hpd, hunion, hend, hend_u, hend_v⟩ :=
      c3_lift_decomp huv hdu hdv hNu hNv htw ht₃c₂ hc₁w₃ true true (by simp) (by simp) hL'_perm
    have hP1_c2 : c₂ = (φ P₁).fst ∨ c₂ = (φ P₁).snd := by
      rcases hP1_end with h | h
      · exact Or.inl ((congrArg Subtype.val h).trans (hφ_ends P₁).1.symm)
      · exact Or.inr ((congrArg Subtype.val h).trans (hφ_ends P₁).2.symm)
    have hP2_c1 : c₁ = (φ P₂).fst ∨ c₁ = (φ P₂).snd := by
      rcases hP2_end with h | h
      · exact Or.inl ((congrArg Subtype.val h).trans (hφ_ends P₂).1.symm)
      · exact Or.inr ((congrArg Subtype.val h).trans (hφ_ends P₂).2.symm)
    have hinter1 : ∀ z, z ∈ (φ P₁).walk.support → z ∈ wV.support → z = c₂ := by
      intro z hzP hzW
      simp only [wV, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hzW
      rcases hzW with h1 | h2
      · exact h1
      · rw [h2] at hzP; exact absurd ((hφ_v P₁).mp hzP).2 hP1_not_e2
    have hinter2 : ∀ z, z ∈ (φ P₂).walk.support → z ∈ wU.support → z = c₁ := by
      intro z hzP hzW
      simp only [wU, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hzW
      rcases hzW with h1 | h2
      · exact h1
      · rw [h2] at hzP; exact absurd ((hφ_u P₂).mp hzP).2 hP2_not_e1
    obtain ⟨M₁, hM₁e, _, hM₁_ends⟩ := extend_piece_by_walk (φ P₁) hP1_c2 wV hwV_p hvc2.symm hinter1
    obtain ⟨M₂, hM₂e, _, hM₂_ends⟩ := extend_piece_by_walk (φ P₂) hP2_c1 wU hwU_p huc1.symm hinter2
    obtain ⟨hQ3_disj, hQ3_union⟩ := c3_Q_disj_and_union huv hdu hdv hNu hNv htw hQ3_eq hunion
    rw [List.map_cons, List.map_cons, PairwiseEdgeDisj, List.pairwise_cons, List.pairwise_cons] at hpd
    have hmem_L : ∀ P, P ∈ (P₁ :: P₂ :: R₂).map φ →
        P.walk.toSubgraph.edgeSet ⊆ edgeUnion ((P₁ :: P₂ :: R₂).map φ) := fun P hP =>
      Set.subset_iUnion₂ (s := fun P (_ : P ∈ (P₁ :: P₂ :: R₂).map φ) => P.walk.toSubgraph.edgeSet) P hP
    have hpd_full : PairwiseEdgeDisj (Q :: M₁ :: M₂ :: R₂.map φ) := by
      rw [PairwiseEdgeDisj, List.pairwise_cons, List.pairwise_cons, List.pairwise_cons]
      refine ⟨?_, ?_, ?_, hpd.2.2⟩
      · intro P hP
        rcases List.mem_cons.mp hP with rfl | hP2
        · rw [hM₁e]
          exact Disjoint.union_right
            ((Disjoint.mono_left (Set.subset_union_left.trans Set.subset_union_left) hQ3_disj).mono_right (hmem_L _ (by simp)))
            hdisj_QV
        · rcases List.mem_cons.mp hP2 with rfl | hPR
          · rw [hM₂e]
            exact Disjoint.union_right
              ((Disjoint.mono_left (Set.subset_union_left.trans Set.subset_union_left) hQ3_disj).mono_right (hmem_L _ (by simp)))
              hdisj_QU
          · exact (Disjoint.mono_left (Set.subset_union_left.trans Set.subset_union_left) hQ3_disj).mono_right
              (hmem_L _ (by simp [hPR]))
      · intro P hP
        rcases List.mem_cons.mp hP with rfl | hPR
        · rw [hM₁e, hM₂e]
          refine Disjoint.union_left (Disjoint.union_right (hpd.1 (φ P₂) (by simp)) ?_) (Disjoint.union_right ?_ hdisj_VU)
          · exact ((Disjoint.mono_left Set.subset_union_right hQ3_disj).mono_right (hmem_L _ (by simp))).symm
          · exact (Disjoint.mono_left (Set.subset_union_right.trans Set.subset_union_left) hQ3_disj).mono_right (hmem_L _ (by simp))
        · rw [hM₁e]
          exact Disjoint.union_left (hpd.1 P (List.mem_cons_of_mem _ hPR))
            ((Disjoint.mono_left (Set.subset_union_right.trans Set.subset_union_left) hQ3_disj).mono_right (hmem_L _ (by simp [hPR])))
      · intro P hP
        rw [hM₂e]
        exact Disjoint.union_left (hpd.2.1 P hP)
          ((Disjoint.mono_left Set.subset_union_right hQ3_disj).mono_right (hmem_L _ (by simp [hP])))
    have hu_full : edgeUnion (Q :: M₁ :: M₂ :: R₂.map φ) = G.edgeSet := by
      rw [edgeUnion_cons, edgeUnion_cons, edgeUnion_cons, hM₁e, hM₂e]
      have hEq : Q.walk.toSubgraph.edgeSet ∪ ((φ P₁).walk.toSubgraph.edgeSet ∪ wV.toSubgraph.edgeSet ∪
          ((φ P₂).walk.toSubgraph.edgeSet ∪ wU.toSubgraph.edgeSet ∪ edgeUnion (R₂.map φ))) =
          (Q.walk.toSubgraph.edgeSet ∪ wV.toSubgraph.edgeSet ∪ wU.toSubgraph.edgeSet) ∪ edgeUnion ((P₁ :: P₂ :: R₂).map φ) := by
        rw [List.map_cons, List.map_cons, edgeUnion_cons, edgeUnion_cons]; ac_rfl
      rw [hEq]; exact hQ3_union
    have hend_full : ∀ w : V, endCount (Q :: M₁ :: M₂ :: R₂.map φ) w + (if w = c₂ then 1 else 0) + (if w = c₁ then 1 else 0) =
        endCount ((P₁ :: P₂ :: R₂).map φ) w + (if w = u then 2 else 0) + (if w = v then 2 else 0) := by
      intro w
      rw [List.map_cons, List.map_cons, endCount_cons_eq, endCount_cons_eq, endCount_cons_eq,
        endCount_cons_eq, endCount_cons_eq]
      have h1 := hM₁_ends w; have h2 := hM₂_ends w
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
    refine ⟨Q :: M₁ :: M₂ :: R₂.map φ, ⟨hpd_full, hu_full⟩, ?_, ?_, ?_⟩
    · have h := hend_full u; rw [hend_u, if_neg huc2, if_neg huc1, if_pos rfl, if_neg huv_ne] at h; omega
    · have h := hend_full v; rw [hend_v, if_neg hvc2, if_neg hvc1, if_neg huv_ne.symm, if_pos rfl] at h; omega
    · intro z
      have h := hend_full z.1
      rw [hend z, ← endCount_of_perm hperm12 z, if_neg z.2.1, if_neg z.2.2] at h
      by_cases hzc2 : z.1 = c₂
      · have hze : z = c2' := Subtype.ext hzc2
        have hzc1 : z.1 ≠ c₁ := by rw [hzc2]; exact hc12.symm
        rw [if_pos hzc2, if_neg hzc1] at h
        rw [if_pos (Or.inl hzc2)]
        have hv : endCount L' z = 2 := by rw [hze]; convert hc2_ec2
        omega
      · by_cases hzc1 : z.1 = c₁
        · have hze : z = c1' := Subtype.ext hzc1
          rw [if_neg hzc2, if_pos hzc1] at h
          rw [if_pos (Or.inr hzc1)]
          have hv : endCount L' z = 2 := by rw [hze]; convert hc1_ec2
          omega
        · rw [if_neg hzc2, if_neg hzc1] at h
          rw [if_neg (fun h' => h'.elim hzc2 hzc1)]; omega

set_option maxHeartbeats 400000 in
/-- **Surgery 3B (`c3_surgery_ext_both_10`):**
`G.Adj t₃ c₂`, `¬G.Adj c₁ w₃`, `1 ≤ ec'(t₃)`, `ec'(c₁) = 2` →
`ec_G(u) = 2, ec_G(v) = 2, ec_G(t₃) = ec'(t₃) - 1, ec_G(c₁) = 1`, all others unchanged!
Handles BOTH when some `t₃`-piece avoids `e₂ = s(c₁, w₃)` AND when the unique `t₃`-piece
contains `e₂` (via our 3-line universal `wA/wB` rewiring)! -/
theorem c3_surgery_ext_both_10 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {u v c₁ c₂ t₃ w₃ : V}
    (huv : G.Adj u v) (hdu : G.degree u = 4) (hdv : G.degree v = 4)
    (hNu : G.neighborFinset u = {v, c₁, c₂, t₃})
    (hNv : G.neighborFinset v = {u, c₁, c₂, w₃})
    (htw : t₃ ≠ w₃) (ht₃c₂ : t₃ ≠ c₂) (hc₁w₃ : c₁ ≠ w₃)
    (he1 : G.Adj t₃ c₂) (hne2 : ¬G.Adj c₁ w₃)
    {L' : List (PathPiece (bpC3Graph G u v c₁ c₂ t₃ w₃ ht₃c₂ hc₁w₃))}
    (hL' : IsPathListDecomp (bpC3Graph G u v c₁ c₂ t₃ w₃ ht₃c₂ hc₁w₃) L')
    (ht3_pos : 1 ≤ endCount L' ⟨t₃, by
      obtain ⟨_, _, _, hut3, _, _, _, hvt3, _, _, _, _, _, _, _⟩ :=
        c3_six_distinct huv hdu hdv hNu hNv htw
      exact ⟨hut3.symm, hvt3.symm⟩⟩)
    (hc1_ec2 : endCount L' ⟨c₁, by
      obtain ⟨_, huc1, _, _, _, hvc1, _, _, _, _, _, _, _, _, _⟩ :=
        c3_six_distinct huv hdu hdv hNu hNv htw
      exact ⟨huc1.symm, hvc1.symm⟩⟩ = 2) :
    ∃ L : List (PathPiece G),
      IsPathListDecomp G L ∧
      endCount L u = 2 ∧ endCount L v = 2 ∧
      (∀ z : {z : V // z ≠ u ∧ z ≠ v},
        endCount L z.1 =
          if z.1 = t₃ then endCount L' z - 1
          else if z.1 = c₁ then 1
          else endCount L' z) := by
  let G' := bpC3Graph G u v c₁ c₂ t₃ w₃ ht₃c₂ hc₁w₃
  obtain ⟨huv_ne, huc1, huc2, hut3, huw3, hvc1, hvc2, hvt3, hvw3, hc12, hc1t3, _, hc2t3, hc2w3, _⟩ :=
    c3_six_distinct huv hdu hdv hNu hNv htw
  have hu_adj : ∀ z ∈ ({v, c₁, c₂, t₃} : Finset V), G.Adj u z := fun z hz =>
    (mem_neighborFinset G u z).mp (hNu ▸ hz)
  have hv_adj : ∀ z ∈ ({u, c₁, c₂, w₃} : Finset V), G.Adj v z := fun z hz =>
    (mem_neighborFinset G v z).mp (hNv ▸ hz)
  let t3' : {z : V // z ≠ u ∧ z ≠ v} := ⟨t₃, hut3.symm, hvt3.symm⟩
  let c1' : {z : V // z ≠ u ∧ z ≠ v} := ⟨c₁, huc1.symm, hvc1.symm⟩
  let w3' : {z : V // z ≠ u ∧ z ≠ v} := ⟨w₃, huw3.symm, hvw3.symm⟩
  have ht3_1 : 1 ≤ endCount L' t3' := by convert ht3_pos
  have hc1_2 : 2 ≤ endCount L' c1' := by have : c1' = ⟨c₁, _⟩ := Subtype.ext rfl; rw [this, hc1_ec2]
  have huncov := c3_uncovered_edges huv hdu hdv hNu hNv htw
  -- Check whether some piece `P₁ ∈ L'` ending at `t₃'` avoids `e₂ = s(c₁, w₃)`!
  by_cases hex_good : ∃ P₁ R₁, L'.Perm (P₁ :: R₁) ∧ (t3' = P₁.fst ∨ t3' = P₁.snd) ∧
      s(c₁, w₃) ∉ Sym2.map Subtype.val '' P₁.walk.toSubgraph.edgeSet
  · -- Subcase A: `e₂ ∉ P₁`. Since `ec'(c₁') = 2`, there is `P₂ ∈ R₁` ending at `c₁'`!
    obtain ⟨P₁, R₁, hperm1, hP1_end, hP1_not_e2⟩ := hex_good
    have hR1_c1 : 1 ≤ endCount R₁ c1' := by
      have h := endCount_of_perm hperm1 c1'
      rw [endCount_cons_eq] at h; split_ifs at h <;> omega
    obtain ⟨P₂, R₂, hperm2, hP2_end⟩ := exists_piece_ending_at hR1_c1
    have hperm12 : L'.Perm (P₁ :: P₂ :: R₂) := hperm1.trans (hperm2.cons P₁)
    have hL'_perm : IsPathListDecomp G' (P₁ :: P₂ :: R₂) :=
      ⟨pairwiseEdgeDisj_of_perm hperm12 hL'.1, (edgeUnion_of_perm hperm12).symm.trans hL'.2⟩
    obtain ⟨φ, hφ_ends, _, hφ_u, hφ_v, hpd, hunion, hend, hend_u, hend_v⟩ :=
      c3_lift_decomp huv hdu hdv hNu hNv htw ht₃c₂ hc₁w₃ false true (fun _ => he1) (by simp) hL'_perm
    have hP1_t3 : t₃ = (φ P₁).fst ∨ t₃ = (φ P₁).snd := by
      rcases hP1_end with h | h
      · exact Or.inl ((congrArg Subtype.val h).trans (hφ_ends P₁).1.symm)
      · exact Or.inr ((congrArg Subtype.val h).trans (hφ_ends P₁).2.symm)
    have hP2_c1 : c₁ = (φ P₂).fst ∨ c₁ = (φ P₂).snd := by
      rcases hP2_end with h | h
      · exact Or.inl ((congrArg Subtype.val h).trans (hφ_ends P₂).1.symm)
      · exact Or.inr ((congrArg Subtype.val h).trans (hφ_ends P₂).2.symm)
    let w1 : G.Walk t₃ v := Walk.cons (hu_adj t₃ (by simp)).symm (Walk.cons huv Walk.nil)
    let w2 : G.Walk c₁ u := Walk.cons (hu_adj c₁ (by simp)).symm Walk.nil
    let Q := mkP2 (hv_adj c₂ (by simp)) (hu_adj c₂ (by simp)).symm huv_ne.symm
    have hw1_p : w1.IsPath := by rw [Walk.isPath_def]; simp [w1, hut3.symm, hvt3.symm, huv_ne]
    have hw2_p : w2.IsPath := by rw [Walk.isPath_def]; simp [w2, huc1.symm]
    have hw1_e : w1.toSubgraph.edgeSet = {s(t₃, u), s(u, v)} := by
      ext e; simp only [w1, Walk.mem_edges_toSubgraph, Walk.edges_cons, Walk.edges_nil,
        List.mem_cons, List.not_mem_nil, or_false, Set.mem_insert_iff, Set.mem_singleton_iff]
    have hw2_e : w2.toSubgraph.edgeSet = {s(c₁, u)} := by ext e; simp [w2]
    have hQ_e : Q.walk.toSubgraph.edgeSet = {s(v, c₂), s(c₂, u)} := mkP2_edgeSet _ _ _
    have hinter1 : ∀ z, z ∈ (φ P₁).walk.support → z ∈ w1.support → z = t₃ := by
      intro z hzP hzW
      simp only [w1, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hzW
      rcases hzW with rfl | rfl | rfl
      · rfl
      · have := ((hφ_u P₁).mp hzP).1; simp at this
      · exact absurd ((hφ_v P₁).mp hzP).2 hP1_not_e2
    have hinter2 : ∀ z, z ∈ (φ P₂).walk.support → z ∈ w2.support → z = c₁ := by
      intro z hzP hzW
      simp only [w2, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hzW
      rcases hzW with rfl | rfl
      · rfl
      · have := ((hφ_u P₂).mp hzP).1; simp at this
    obtain ⟨M₁, hM₁e, _, hM₁_ends⟩ := extend_piece_by_walk (φ P₁) hP1_t3 w1 hw1_p hvt3.symm hinter1
    obtain ⟨M₂, hM₂e, _, hM₂_ends⟩ := extend_piece_by_walk (φ P₂) hP2_c1 w2 hw2_p huc1.symm hinter2
    -- Disjointness & union of `Q, w1, w2` with `edgeUnion ((P₁ :: P₂ :: R₂).map φ)`:
    have hnew_disj_L : Disjoint (Q.walk.toSubgraph.edgeSet ∪ w1.toSubgraph.edgeSet ∪ w2.toSubgraph.edgeSet)
        (edgeUnion ((P₁ :: P₂ :: R₂).map φ)) := by
      rw [hQ_e, hw1_e, hw2_e, hunion, Set.disjoint_left]
      intro e heN heL
      simp only [Bool.false_eq_true, ↓reduceIte, Set.sdiff_empty, Set.union_empty, Set.mem_union,
        Set.mem_sdiff, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff] at heN heL
      rcases heL with ⟨⟨_, hnuv⟩, _⟩ | hev
      · apply hnuv
        rcases heN with ((rfl | rfl) | (rfl | rfl)) | rfl <;> simp
      · rcases heN with ((rfl | rfl) | (rfl | rfl)) | rfl <;> rcases hev with h | h <;>
          rcases sym2_eq_iff_or.mp h with ⟨hA, hB⟩ | ⟨hA, hB⟩ <;> ((try subst hA); (try subst hB); contradiction)
    have hd_Q1 : Disjoint Q.walk.toSubgraph.edgeSet w1.toSubgraph.edgeSet := by
      rw [hQ_e, hw1_e, Set.disjoint_left]; rintro e (rfl | rfl) (h | h) <;>
        rcases sym2_eq_iff_or.mp h with ⟨hA, hB⟩ | ⟨hA, hB⟩ <;> ((try subst hA); (try subst hB); contradiction)
    have hd_Q2 : Disjoint Q.walk.toSubgraph.edgeSet w2.toSubgraph.edgeSet := by
      rw [hQ_e, hw2_e, Set.disjoint_left]; rintro e (rfl | rfl) h <;>
        rcases sym2_eq_iff_or.mp h with ⟨hA, hB⟩ | ⟨hA, hB⟩ <;> ((try subst hA); (try subst hB); contradiction)
    have hd_12 : Disjoint w1.toSubgraph.edgeSet w2.toSubgraph.edgeSet := by
      rw [hw1_e, hw2_e, Set.disjoint_left]; rintro e (rfl | rfl) h <;>
        rcases sym2_eq_iff_or.mp h with ⟨hA, hB⟩ | ⟨hA, hB⟩ <;> ((try subst hA); (try subst hB); contradiction)
    rw [List.map_cons, List.map_cons, PairwiseEdgeDisj, List.pairwise_cons, List.pairwise_cons] at hpd
    have hmem_L : ∀ P, P ∈ (P₁ :: P₂ :: R₂).map φ →
        P.walk.toSubgraph.edgeSet ⊆ edgeUnion ((P₁ :: P₂ :: R₂).map φ) := fun P hP =>
      Set.subset_iUnion₂ (s := fun P (_ : P ∈ (P₁ :: P₂ :: R₂).map φ) => P.walk.toSubgraph.edgeSet) P hP
    have hpd_full : PairwiseEdgeDisj (Q :: M₁ :: M₂ :: R₂.map φ) := by
      rw [PairwiseEdgeDisj, List.pairwise_cons, List.pairwise_cons, List.pairwise_cons]
      refine ⟨?_, ?_, ?_, hpd.2.2⟩
      · intro P hP
        rcases List.mem_cons.mp hP with rfl | hP2
        · rw [hM₁e]
          exact Disjoint.union_right
            ((Disjoint.mono_left (Set.subset_union_left.trans Set.subset_union_left) hnew_disj_L).mono_right (hmem_L _ (by simp)))
            hd_Q1
        · rcases List.mem_cons.mp hP2 with rfl | hPR
          · rw [hM₂e]
            exact Disjoint.union_right
              ((Disjoint.mono_left (Set.subset_union_left.trans Set.subset_union_left) hnew_disj_L).mono_right (hmem_L _ (by simp)))
              hd_Q2
          · exact (Disjoint.mono_left (Set.subset_union_left.trans Set.subset_union_left) hnew_disj_L).mono_right (hmem_L _ (by simp [hPR]))
      · intro P hP
        rcases List.mem_cons.mp hP with rfl | hPR
        · rw [hM₁e, hM₂e]
          refine Disjoint.union_left (Disjoint.union_right (hpd.1 (φ P₂) (by simp)) ?_) (Disjoint.union_right ?_ hd_12)
          · exact ((Disjoint.mono_left Set.subset_union_right hnew_disj_L).mono_right (hmem_L _ (by simp))).symm
          · exact (Disjoint.mono_left (Set.subset_union_right.trans Set.subset_union_left) hnew_disj_L).mono_right (hmem_L _ (by simp))
        · rw [hM₁e]
          exact Disjoint.union_left (hpd.1 P (List.mem_cons_of_mem _ hPR))
            ((Disjoint.mono_left (Set.subset_union_right.trans Set.subset_union_left) hnew_disj_L).mono_right (hmem_L _ (by simp [hPR])))
      · intro P hP
        rw [hM₂e]
        exact Disjoint.union_left (hpd.2.1 P hP)
          ((Disjoint.mono_left Set.subset_union_right hnew_disj_L).mono_right (hmem_L _ (by simp [hP])))
    have hu_full : edgeUnion (Q :: M₁ :: M₂ :: R₂.map φ) = G.edgeSet := by
      rw [edgeUnion_cons, edgeUnion_cons, edgeUnion_cons, hM₁e, hM₂e]
      have hEq : Q.walk.toSubgraph.edgeSet ∪ ((φ P₁).walk.toSubgraph.edgeSet ∪ w1.toSubgraph.edgeSet ∪
          ((φ P₂).walk.toSubgraph.edgeSet ∪ w2.toSubgraph.edgeSet ∪ edgeUnion (R₂.map φ))) =
          (Q.walk.toSubgraph.edgeSet ∪ w1.toSubgraph.edgeSet ∪ w2.toSubgraph.edgeSet) ∪ edgeUnion ((P₁ :: P₂ :: R₂).map φ) := by
        rw [List.map_cons, List.map_cons, edgeUnion_cons, edgeUnion_cons]; ac_rfl
      rw [hEq, hQ_e, hw1_e, hw2_e, hunion]
      ext e
      simp only [Bool.false_eq_true, ↓reduceIte, Set.sdiff_empty, Set.union_empty, Set.mem_union,
        Set.mem_sdiff, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ((((rfl | rfl) | (rfl | rfl)) | rfl) | (⟨⟨heG, _⟩, _⟩ | (rfl | rfl)))
        · exact hv_adj c₂ (by simp)
        · exact (hu_adj c₂ (by simp)).symm
        · exact (hu_adj t₃ (by simp)).symm
        · exact huv
        · exact (hu_adj c₁ (by simp)).symm
        · exact heG
        · exact (hv_adj c₁ (by simp)).symm
        · exact hv_adj w₃ (by simp)
      · intro heG
        by_cases huv_e : u ∈ e ∨ v ∈ e
        · have hmem : e ∈ {e ∈ G.edgeSet | u ∈ e ∨ v ∈ e} := ⟨heG, huv_e⟩
          rw [huncov] at hmem
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
          rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact Or.inl (Or.inl (Or.inr (Or.inr rfl)))
          · exact Or.inl (Or.inr Sym2.eq_swap)
          · exact Or.inl (Or.inl (Or.inl (Or.inr Sym2.eq_swap)))
          · exact Or.inl (Or.inl (Or.inr (Or.inl Sym2.eq_swap)))
          · exact Or.inr (Or.inr (Or.inl Sym2.eq_swap))
          · exact Or.inl (Or.inl (Or.inl (Or.inl rfl)))
          · exact Or.inr (Or.inr (Or.inr rfl))
        · refine Or.inr (Or.inl ⟨⟨heG, huv_e⟩, fun heq => ?_⟩)
          rw [heq] at heG; exact hne2 heG
    have hend_full : ∀ w : V, endCount (Q :: M₁ :: M₂ :: R₂.map φ) w + (if w = t₃ then 1 else 0) + (if w = c₁ then 1 else 0) =
        endCount ((P₁ :: P₂ :: R₂).map φ) w + (if w = u then 2 else 0) + (if w = v then 2 else 0) := by
      intro w
      rw [List.map_cons, List.map_cons, endCount_cons_eq, endCount_cons_eq, endCount_cons_eq,
        endCount_cons_eq, endCount_cons_eq]
      have h1 := hM₁_ends w; have h2 := hM₂_ends w
      have hQ_eq : (if w = Q.fst ∨ w = Q.snd then (1 : ℕ) else 0) =
          (if w = v then 1 else 0) + (if w = u then 1 else 0) := by
        change (if w = v ∨ w = u then (1 : ℕ) else 0) = _
        by_cases hwv : w = v
        · rw [if_pos (Or.inl hwv), if_pos hwv, if_neg (by rw [hwv]; exact huv_ne.symm)]
        · by_cases hwu : w = u
          · rw [if_pos (Or.inr hwu), if_neg hwv, if_pos hwu]
          · rw [if_neg (by simp [hwv, hwu]), if_neg hwv, if_neg hwu]
      have h2u : (if w = u then (2 : ℕ) else 0) = (if w = u then 1 else 0) + (if w = u then 1 else 0) := by split_ifs <;> rfl
      have h2v : (if w = v then (2 : ℕ) else 0) = (if w = v then 1 else 0) + (if w = v then 1 else 0) := by split_ifs <;> rfl
      omega
    refine ⟨Q :: M₁ :: M₂ :: R₂.map φ, ⟨hpd_full, hu_full⟩, ?_, ?_, ?_⟩
    · have h := hend_full u; rw [hend_u, if_neg hut3, if_neg huc1, if_pos rfl, if_neg huv_ne] at h; omega
    · have h := hend_full v; rw [hend_v, if_neg hvt3, if_neg hvc1, if_neg huv_ne.symm, if_pos rfl] at h; omega
    · intro z
      have h := hend_full z.1
      rw [hend z, ← endCount_of_perm hperm12 z, if_neg z.2.1, if_neg z.2.2] at h
      by_cases hzt : z.1 = t₃
      · have hzc : z.1 ≠ c₁ := by rw [hzt]; exact hc1t3.symm
        rw [if_pos hzt, if_neg hzc] at h; rw [if_pos hzt]; omega
      · by_cases hzc : z.1 = c₁
        · have hze : z = c1' := Subtype.ext hzc
          have hv : endCount L' z = 2 := by rw [hze]; convert hc1_ec2
          rw [if_neg hzt, if_pos hzc] at h; rw [if_neg hzt, if_pos hzc]; omega
        · rw [if_neg hzt, if_neg hzc] at h; rw [if_neg hzt, if_neg hzc]; omega
  · -- Subcase B: EVERY piece ending at `t₃'` contains `e₂ = s(c₁, w₃)`!
    -- Pick `P₁` ending at `t₃'` (so `e₂ ∈ P₁`) and `P₂ ≠ P₁` ending at `c₁'` (so `e₂ ∉ P₂` and `e₂ ∉ R₂`)!
    obtain ⟨P₁, R₁, hperm1, hP1_end⟩ := exists_piece_ending_at ht3_1
    have hP1_e2 : s(c₁, w₃) ∈ Sym2.map Subtype.val '' P₁.walk.toSubgraph.edgeSet := by
      by_contra hno; exact hex_good ⟨P₁, R₁, hperm1, hP1_end, hno⟩
    have hR1_c1 : 1 ≤ endCount R₁ c1' := by
      have h := endCount_of_perm hperm1 c1'
      rw [endCount_cons_eq] at h; split_ifs at h <;> omega
    obtain ⟨P₂, R₂, hperm2, hP2_end⟩ := exists_piece_ending_at hR1_c1
    have hperm12 : L'.Perm (P₁ :: P₂ :: R₂) := hperm1.trans (hperm2.cons P₁)
    have hL'_perm : IsPathListDecomp G' (P₁ :: P₂ :: R₂) :=
      ⟨pairwiseEdgeDisj_of_perm hperm12 hL'.1, (edgeUnion_of_perm hperm12).symm.trans hL'.2⟩
    have hpd12 := hL'_perm.1
    rw [PairwiseEdgeDisj, List.pairwise_cons] at hpd12
    -- Every piece `P ∈ P₂ :: R₂` avoids `e₂ = s(c₁, w₃)`, hence lifts directly into `G` avoiding `{u, v}`!
    have hlift_avoid : ∀ x y : {z : V // z ≠ u ∧ z ≠ v}, G'.Adj x y →
        s(x.1, y.1) ≠ s(c₁, w₃) → G.Adj x.1 y.1 := by
      intro x y hxy hne
      rcases hxy with hG | h1 | h2
      · exact hG
      · rcases sym2_eq_iff_or.mp h1 with ⟨hx, hy⟩ | ⟨hx, hy⟩
        · rw [hx, hy]; exact he1
        · rw [hx, hy]; exact he1.symm
      · exact absurd h2 hne
    have hnot_e2_rest : ∀ P ∈ (P₂ :: R₂),
        s(c₁, w₃) ∉ Sym2.map Subtype.val '' P.walk.toSubgraph.edgeSet := by
      intro P hP hmem
      have hdisj := Set.disjoint_image_of_injective (Sym2.map.injective Subtype.val_injective) (hpd12.1 P hP)
      exact Set.disjoint_left.mp hdisj hP1_e2 hmem
    -- Split `P₁` at `s(c₁', w₃')` into vertex-disjoint walks `wA : pA ⇝ c₁'` and `wB : w₃' ⇝ pB`!
    have he2_mem_P1 : s(c1', w3') ∈ P₁.walk.edges := by
      rcases hP1_e2 with ⟨e0, he0, heq⟩
      have heq' : Sym2.map Subtype.val e0 = Sym2.map Subtype.val s(c1', w3') := heq
      have he0_eq : e0 = s(c1', w3') := Sym2.map.injective Subtype.val_injective heq'
      exact (Walk.mem_edges_toSubgraph _).mp (he0_eq ▸ he0)
    obtain ⟨pA, pB, wA, wB, hpAB, hpA, hpB, hdisjAB, hsuppAB, hdisj_eAB, hnotA, hnotB, hedgeP1⟩ :=
      split_piece_at_edge P₁ he2_mem_P1
    have hnotA' : s(c₁, w₃) ∉ Sym2.map Subtype.val '' wA.toSubgraph.edgeSet := by
      rintro ⟨e, he, heq⟩
      have heq' : Sym2.map Subtype.val e = Sym2.map Subtype.val s(c1', w3') := heq
      exact hnotA ((Sym2.map.injective Subtype.val_injective heq') ▸ he)
    have hnotB' : s(c₁, w₃) ∉ Sym2.map Subtype.val '' wB.toSubgraph.edgeSet := by
      rintro ⟨e, he, heq⟩
      have heq' : Sym2.map Subtype.val e = Sym2.map Subtype.val s(c1', w3') := heq
      exact hnotB ((Sym2.map.injective Subtype.val_injective heq') ▸ he)
    obtain ⟨wAG, hwAG_p, hwAG_e, hwAG_s⟩ := lift_walk_avoid Subtype.val Subtype.val_injective c₁ w₃ hlift_avoid wA hpA hnotA'
    obtain ⟨wBG, hwBG_p, hwBG_e, hwBG_s⟩ := lift_walk_avoid Subtype.val Subtype.val_injective c₁ w₃ hlift_avoid wB hpB hnotB'
    -- Lift every `P ∈ P₂ :: R₂` directly into `G` via `lift_walk_avoid` (for `P ∉ P₂ :: R₂` use a dummy):
    have hlift_P : ∀ P : PathPiece G', s(c₁, w₃) ∉ Sym2.map Subtype.val '' P.walk.toSubgraph.edgeSet →
        ∃ PG : PathPiece G, PG.fst = P.fst.1 ∧ PG.snd = P.snd.1 ∧
          PG.walk.toSubgraph.edgeSet = Sym2.map Subtype.val '' P.walk.toSubgraph.edgeSet ∧
          (∀ z : V, z ∈ PG.walk.support ↔ ∃ x ∈ P.walk.support, x.1 = z) := by
      intro P hno
      obtain ⟨wG, hwG_p, hwG_e, hwG_s⟩ := lift_walk_avoid Subtype.val Subtype.val_injective c₁ w₃ hlift_avoid P.walk P.isPath hno
      exact ⟨⟨P.fst.1, P.snd.1, wG, hwG_p, fun h => P.ne_ends (Subtype.ext h)⟩, rfl, rfl, hwG_e, hwG_s⟩
    classical
    let liftR : PathPiece G' → PathPiece G := fun P =>
      if h : s(c₁, w₃) ∉ Sym2.map Subtype.val '' P.walk.toSubgraph.edgeSet then
        Classical.choose (hlift_P P h)
      else mkP1 huv
    have hliftR_spec : ∀ P ∈ (P₂ :: R₂),
        (liftR P).fst = P.fst.1 ∧ (liftR P).snd = P.snd.1 ∧
        (liftR P).walk.toSubgraph.edgeSet = Sym2.map Subtype.val '' P.walk.toSubgraph.edgeSet ∧
        (∀ z : V, z ∈ (liftR P).walk.support ↔ ∃ x ∈ P.walk.support, x.1 = z) := by
      intro P hP
      have hno := hnot_e2_rest P hP
      have hdef : liftR P = Classical.choose (hlift_P P hno) := dif_pos hno
      rw [hdef]
      exact Classical.choose_spec (hlift_P P hno)
    have hno_uv_G' : ∀ (S : Set (Sym2 {z : V // z ≠ u ∧ z ≠ v})) (e : Sym2 V),
        e ∈ Sym2.map Subtype.val '' S → u ∉ e ∧ v ∉ e := by
      rintro S e ⟨e', _, rfl⟩
      induction e' using Sym2.ind with | _ a b =>
      simp only [Sym2.map_mk, Sym2.mem_iff, not_or]
      exact ⟨⟨a.2.1.symm, b.2.1.symm⟩, ⟨a.2.2.symm, b.2.2.symm⟩⟩
    -- Notice `wAG.edgeSet ∪ wBG.edgeSet ∪ edgeUnion ((P₂ :: R₂).map liftR) = G.edgeSet \ {u ∈ e ∨ v ∈ e}`!
    have hbase_union : wAG.toSubgraph.edgeSet ∪ wBG.toSubgraph.edgeSet ∪ edgeUnion ((P₂ :: R₂).map liftR) =
        G.edgeSet \ {e : Sym2 V | u ∈ e ∨ v ∈ e} := by
      have hR_u : edgeUnion ((P₂ :: R₂).map liftR) = Sym2.map Subtype.val '' edgeUnion (P₂ :: R₂) := by
        ext e; simp only [edgeUnion, Set.mem_iUnion, List.mem_map, Set.mem_image]
        constructor
        · rintro ⟨_, ⟨P, hP, rfl⟩, heP⟩
          rw [(hliftR_spec P hP).2.2.1] at heP
          rcases heP with ⟨e', he', rfl⟩; exact ⟨e', ⟨P, hP, he'⟩, rfl⟩
        · rintro ⟨e', ⟨P, hP, he'⟩, rfl⟩
          exact ⟨liftR P, ⟨P, hP, rfl⟩, (hliftR_spec P hP).2.2.1 ▸ ⟨e', he', rfl⟩⟩
      rw [hwAG_e, hwBG_e, hR_u]
      ext e
      simp only [Set.mem_union, Set.mem_image, Set.mem_sdiff, Set.mem_ofPred_eq, not_or]
      constructor
      · rintro ((⟨e', he', rfl⟩ | ⟨e', he', rfl⟩) | ⟨e', he', rfl⟩)
        · have heG' : e' ∈ G'.edgeSet := hL'_perm.2 ▸ Set.mem_iUnion₂.mpr
            ⟨P₁, by simp, hedgeP1 ▸ Or.inr (Or.inl he')⟩
          induction e' using Sym2.ind with | _ a b =>
          refine ⟨hlift_avoid a b heG' (fun h => hnotA' ⟨s(a, b), he', h⟩),
            ⟨by simp [a.2.1.symm, b.2.1.symm], by simp [a.2.2.symm, b.2.2.symm]⟩⟩
        · have heG' : e' ∈ G'.edgeSet := hL'_perm.2 ▸ Set.mem_iUnion₂.mpr
            ⟨P₁, by simp, hedgeP1 ▸ Or.inr (Or.inr he')⟩
          induction e' using Sym2.ind with | _ a b =>
          refine ⟨hlift_avoid a b heG' (fun h => hnotB' ⟨s(a, b), he', h⟩),
            ⟨by simp [a.2.1.symm, b.2.1.symm], by simp [a.2.2.symm, b.2.2.symm]⟩⟩
        · rcases Set.mem_iUnion₂.mp he' with ⟨P, hP, hPe⟩
          have heG' : e' ∈ G'.edgeSet := hL'_perm.2 ▸ Set.mem_iUnion₂.mpr ⟨P, List.mem_cons_of_mem _ hP, hPe⟩
          induction e' using Sym2.ind with | _ a b =>
          refine ⟨hlift_avoid a b heG' (fun h => hnot_e2_rest P hP ⟨s(a, b), hPe, h⟩),
            ⟨by simp [a.2.1.symm, b.2.1.symm], by simp [a.2.2.symm, b.2.2.symm]⟩⟩
      · rintro ⟨heG, hnu, hnv⟩
        induction e using Sym2.ind with | _ a b =>
        simp only [Sym2.mem_iff, not_or] at hnu hnv
        let a' : {z : V // z ≠ u ∧ z ≠ v} := ⟨a, Ne.symm hnu.1, Ne.symm hnv.1⟩
        let b' : {z : V // z ≠ u ∧ z ≠ v} := ⟨b, Ne.symm hnu.2, Ne.symm hnv.2⟩
        have habG' : s(a', b') ∈ edgeUnion (P₁ :: P₂ :: R₂) := hL'_perm.2 ▸ Or.inl heG
        rcases Set.mem_iUnion₂.mp habG' with ⟨P, hP, hPe⟩
        rcases List.mem_cons.mp hP with rfl | hPR
        · rw [hedgeP1] at hPe
          rcases hPe with heq | (hA | hB)
          · exfalso
            have hEqE : s(a, b) = s(c₁, w₃) := by
              have := congrArg (Sym2.map Subtype.val) heq; simpa [a', b', c1', w3'] using this
            have hmem : s(c₁, w₃) ∈ G.edgeSet := hEqE ▸ heG
            exact hne2 hmem
          · exact Or.inl (Or.inl ⟨s(a', b'), hA, rfl⟩)
          · exact Or.inl (Or.inr ⟨s(a', b'), hB, rfl⟩)
        · exact Or.inr ⟨s(a', b'), Set.mem_iUnion₂.mpr ⟨P, hPR, hPe⟩, rfl⟩
    have hdisj_AB_G : Disjoint wAG.toSubgraph.edgeSet wBG.toSubgraph.edgeSet := by
      rw [hwAG_e, hwBG_e]
      exact Set.disjoint_image_of_injective (Sym2.map.injective Subtype.val_injective) hdisj_eAB
    have hdisj_wA_R : ∀ P ∈ (P₂ :: R₂), Disjoint wAG.toSubgraph.edgeSet (liftR P).walk.toSubgraph.edgeSet := by
      intro P hP; rw [hwAG_e, (hliftR_spec P hP).2.2.1]
      refine Set.disjoint_image_of_injective (Sym2.map.injective Subtype.val_injective) ?_
      exact (hpd12.1 P hP).mono_left (by rw [hedgeP1]; exact Set.subset_union_left.trans (Set.subset_insert _ _))
    have hdisj_wB_R : ∀ P ∈ (P₂ :: R₂), Disjoint wBG.toSubgraph.edgeSet (liftR P).walk.toSubgraph.edgeSet := by
      intro P hP; rw [hwBG_e, (hliftR_spec P hP).2.2.1]
      refine Set.disjoint_image_of_injective (Sym2.map.injective Subtype.val_injective) ?_
      exact (hpd12.1 P hP).mono_left (by rw [hedgeP1]; exact Set.subset_union_right.trans (Set.subset_insert _ _))
    have hpd_R : PairwiseEdgeDisj ((P₂ :: R₂).map liftR) := by
      rw [PairwiseEdgeDisj, List.pairwise_map]
      refine hpd12.2.imp_of_mem ?_
      intro P Q hP hQ hPQ
      rw [(hliftR_spec P hP).2.2.1, (hliftR_spec Q hQ).2.2.1]
      exact Set.disjoint_image_of_injective (Sym2.map.injective Subtype.val_injective) hPQ
    have hR_end : ∀ z : {z : V // z ≠ u ∧ z ≠ v}, endCount ((P₂ :: R₂).map liftR) z.1 = endCount (P₂ :: R₂) z := by
      intro z; simp only [endCount, List.countP_map]
      refine List.countP_congr (fun P hP => ?_)
      simp [Function.comp, (hliftR_spec P hP).1, (hliftR_spec P hP).2.1, Subtype.val_injective.eq_iff]
    have hR_end_u : endCount ((P₂ :: R₂).map liftR) u = 0 := by
      simp only [endCount, List.countP_map, List.countP_eq_zero]
      intro P hP; simp [Function.comp, (hliftR_spec P hP).1, (hliftR_spec P hP).2.1, P.fst.2.1.symm, P.snd.2.1.symm]
    have hR_end_v : endCount ((P₂ :: R₂).map liftR) v = 0 := by
      simp only [endCount, List.countP_map, List.countP_eq_zero]
      intro P hP; simp [Function.comp, (hliftR_spec P hP).1, (hliftR_spec P hP).2.1, P.fst.2.2.symm, P.snd.2.2.symm]
    have hP2G_c1 : c₁ = (liftR P₂).fst ∨ c₁ = (liftR P₂).snd := by
      rw [(hliftR_spec P₂ (by simp)).1, (hliftR_spec P₂ (by simp)).2.1]
      rcases hP2_end with h | h <;> [exact Or.inl (congrArg Subtype.val h); exact Or.inr (congrArg Subtype.val h)]
    -- Determine whether `pA = t₃'` or `pB = t₃'`!
    have ht3_AB : pA = t3' ∨ pB = t3' := by
      rcases hpAB with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hP1_end with h | h
      · exact Or.inl h.symm
      · exact Or.inr h.symm
      · exact Or.inr h.symm
      · exact Or.inl h.symm
    have hpAB_ne : pA ≠ pB := by
      rcases hpAB with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact P₁.ne_ends; exact P₁.ne_ends.symm
    have hdisjAB_G : ∀ z, z ∈ wAG.support → z ∉ wBG.support := by
      intro z h1 h2
      obtain ⟨x1, hx1, rfl⟩ := (hwAG_s z).mp h1
      obtain ⟨x2, hx2, heq⟩ := (hwBG_s x1.1).mp h2
      have hx : x2 = x1 := Subtype.ext heq
      exact hdisjAB x1 hx1 (hx ▸ hx2)
    have hnot_uv_A : u ∉ wAG.support ∧ v ∉ wAG.support := by
      constructor <;> intro h <;> obtain ⟨x, _, hx⟩ := (hwAG_s _).mp h
      · exact x.2.1 hx
      · exact x.2.2 hx
    have hnot_uv_B : u ∉ wBG.support ∧ v ∉ wBG.support := by
      constructor <;> intro h <;> obtain ⟨x, _, hx⟩ := (hwBG_s _).mp h
      · exact x.2.1 hx
      · exact x.2.2 hx
    have hnot_uv_P2 : u ∉ (liftR P₂).walk.support ∧ v ∉ (liftR P₂).walk.support := by
      constructor <;> intro h <;> obtain ⟨x, _, hx⟩ := ((hliftR_spec P₂ (by simp)).2.2.2 _).mp h
      · exact x.2.1 hx
      · exact x.2.2 hx
    -- Helper: any edge in `E₇ = {u ∈ e ∨ v ∈ e}` is disjoint from `wAG, wBG, liftR P`!
    have hE7_disj_base : Disjoint {s(u, v), s(u, c₁), s(u, c₂), s(u, t₃), s(v, c₁), s(v, c₂), s(v, w₃)}
        (wAG.toSubgraph.edgeSet ∪ wBG.toSubgraph.edgeSet ∪ edgeUnion ((P₂ :: R₂).map liftR)) := by
      rw [hbase_union, ← huncov, Set.disjoint_left]
      intro e he1 he2; exact he2.2 he1.2
    rcases ht3_AB with hpA_t3 | hpB_t3
    · -- **Orientation 1 (`pA = t₃'`):**
      -- Piece 1: `[u - t₃] ++ wAG(t₃⇝c₁) ++ [c₁ - v - w₃] ++ wBG(w₃⇝pB.1)` (ends `u, pB.1`!)
      -- Piece 2: `liftR P₂ ++ [c₁ - u - v]` (ends `p₂_other, v`!)
      -- Piece 3: `[u - c₂ - v]` (ends `u, v`!)
      obtain ⟨wA', hwA'_p_eq, hwA'_e, hwA'_s⟩ := walk_cast wAG (congrArg Subtype.val hpA_t3) rfl
      have hwA'_p : wA'.IsPath := hwA'_p_eq.symm ▸ hwAG_p
      let wU0 : G.Walk u t₃ := Walk.cons (hu_adj t₃ (by simp)) Walk.nil
      let wM0 : G.Walk c₁ w₃ := Walk.cons (hv_adj c₁ (by simp)).symm (Walk.cons (hv_adj w₃ (by simp)) Walk.nil)
      have hwU0_p : wU0.IsPath := by rw [Walk.isPath_def]; simp [wU0, hut3]
      have hwM0_p : wM0.IsPath := by rw [Walk.isPath_def]; simp [wM0, hvc1.symm, hvw3, hc₁w₃]
      have hwU0_e : wU0.toSubgraph.edgeSet = {s(u, t₃)} := by ext e; simp [wU0]
      have hwM0_e : wM0.toSubgraph.edgeSet = {s(c₁, v), s(v, w₃)} := by
        ext e; simp only [wM0, Walk.mem_edges_toSubgraph, Walk.edges_cons, Walk.edges_nil,
          List.mem_cons, List.not_mem_nil, or_false, Set.mem_insert_iff, Set.mem_singleton_iff]
      have hi1 : ∀ z, z ∈ wU0.support → z ∈ wA'.support → z = t₃ := by
        intro z h1 h2; simp only [wU0, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at h1
        rcases h1 with hzu | hzt
        · rw [hzu] at h2; exact absurd ((hwA'_s u).mp h2) hnot_uv_A.1
        · exact hzt
      obtain ⟨hp1a, _, hu1a, hs1a⟩ := append_path_disj hwU0_p hwA'_p hi1
      have hi2 : ∀ z, z ∈ (wU0.append wA').support → z ∈ wM0.support → z = c₁ := by
        intro z h1 h2; simp only [wM0, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at h2
        rcases (hs1a z).mp h1 with hU | hA
        · simp only [wU0, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hU
          rcases hU with hzu | hzt <;> (try rw [hzu] at h2) <;> (try rw [hzt] at h2) <;>
            rcases h2 with h | h | h
          · exact absurd h huc1
          · exact absurd h huv_ne
          · exact absurd h huw3
          · exact absurd h hc1t3.symm
          · exact absurd h hvt3.symm
          · exact absurd h htw
        · rcases h2 with hzc | hzv | hzw
          · exact hzc
          · rw [hzv] at hA; exact absurd ((hwA'_s v).mp hA) hnot_uv_A.2
          · rw [hzw] at hA; exact absurd (Walk.start_mem_support wBG) (hdisjAB_G w₃ ((hwA'_s w₃).mp hA))
      obtain ⟨hp1b, _, hu1b, hs1b⟩ := append_path_disj hp1a hwM0_p hi2
      have hi3 : ∀ z, z ∈ ((wU0.append wA').append wM0).support → z ∈ wBG.support → z = w₃ := by
        intro z h1 h2
        rcases (hs1b z).mp h1 with h1a | hM
        · rcases (hs1a z).mp h1a with hU | hA
          · simp only [wU0, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hU
            rcases hU with hzu | hzt
            · rw [hzu] at h2; exact absurd h2 hnot_uv_B.1
            · rw [hzt] at h2; exact absurd h2 (hdisjAB_G t₃ ((hwA'_s t₃).mp (Walk.start_mem_support wA')))
          · exact absurd h2 (hdisjAB_G z ((hwA'_s z).mp hA))
        · simp only [wM0, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hM
          rcases hM with hzc | hzv | hzw
          · rw [hzc] at h2; exact absurd h2 (hdisjAB_G c₁ ((hwA'_s c₁).mp (Walk.end_mem_support wA')))
          · rw [hzv] at h2; exact absurd h2 hnot_uv_B.2
          · exact hzw
      obtain ⟨hp1c, _, hu1c, _⟩ := append_path_disj hp1b hwBG_p hi3
      obtain ⟨M₁, hM₁_fst, hM₁_snd, hM₁e⟩ : ∃ M₁ : PathPiece G, M₁.fst = u ∧ M₁.snd = pB.1 ∧
          M₁.walk.toSubgraph.edgeSet =
            wAG.toSubgraph.edgeSet ∪ wBG.toSubgraph.edgeSet ∪ {s(u, t₃), s(c₁, v), s(v, w₃)} := by
        refine ⟨⟨u, pB.1, ((wU0.append wA').append wM0).append wBG, hp1c, pB.2.1.symm⟩, rfl, rfl, ?_⟩
        rw [hu1c, hu1b, hu1a, hwA'_e, hwU0_e, hwM0_e]
        have h3 : ({s(u, t₃), s(c₁, v), s(v, w₃)} : Set (Sym2 V)) = {s(u, t₃)} ∪ {s(c₁, v), s(v, w₃)} := by
          rw [Set.singleton_union]
        rw [h3]; ac_rfl
      let wExt2 : G.Walk c₁ v := Walk.cons (hu_adj c₁ (by simp)).symm (Walk.cons huv Walk.nil)
      have hwExt2_p : wExt2.IsPath := by rw [Walk.isPath_def]; simp [wExt2, huc1.symm, hvc1.symm, huv_ne]
      have hwExt2_e : wExt2.toSubgraph.edgeSet = {s(c₁, u), s(u, v)} := by
        ext e; simp only [wExt2, Walk.mem_edges_toSubgraph, Walk.edges_cons, Walk.edges_nil,
          List.mem_cons, List.not_mem_nil, or_false, Set.mem_insert_iff, Set.mem_singleton_iff]
      have hi_ext2 : ∀ z, z ∈ (liftR P₂).walk.support → z ∈ wExt2.support → z = c₁ := by
        intro z hzP hzW
        simp only [wExt2, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hzW
        rcases hzW with h1 | h2 | h3
        · exact h1
        · rw [h2] at hzP; exact absurd hzP hnot_uv_P2.1
        · rw [h3] at hzP; exact absurd hzP hnot_uv_P2.2
      obtain ⟨M₂, hM₂e, _, hM₂_ends⟩ := extend_piece_by_walk (liftR P₂) hP2G_c1 wExt2 hwExt2_p hvc1.symm hi_ext2
      let Q := mkP2 (hu_adj c₂ (by simp)) (hv_adj c₂ (by simp)).symm huv_ne
      have hQ_e : Q.walk.toSubgraph.edgeSet = {s(u, c₂), s(c₂, v)} := mkP2_edgeSet _ _ _
      -- Disjointness & full coverage:
      have hS1_sub : ({s(u, t₃), s(c₁, v), s(v, w₃)} : Set (Sym2 V)) ⊆
          {s(u, v), s(u, c₁), s(u, c₂), s(u, t₃), s(v, c₁), s(v, c₂), s(v, w₃)} := by
        intro e he; rcases he with rfl | rfl | rfl <;> simp [Sym2.eq_swap]
      have hS2_sub : ({s(c₁, u), s(u, v)} : Set (Sym2 V)) ⊆
          {s(u, v), s(u, c₁), s(u, c₂), s(u, t₃), s(v, c₁), s(v, c₂), s(v, w₃)} := by
        intro e he; rcases he with rfl | rfl <;> simp [Sym2.eq_swap]
      have hSQ_sub : ({s(u, c₂), s(c₂, v)} : Set (Sym2 V)) ⊆
          {s(u, v), s(u, c₁), s(u, c₂), s(u, t₃), s(v, c₁), s(v, c₂), s(v, w₃)} := by
        intro e he; rcases he with rfl | rfl <;> simp [Sym2.eq_swap]
      have hd_QS1 : Disjoint ({s(u, c₂), s(c₂, v)} : Set (Sym2 V)) {s(u, t₃), s(c₁, v), s(v, w₃)} := by
        rw [Set.disjoint_left]; rintro e (rfl | rfl) (h | h | h) <;>
          rcases sym2_eq_iff_or.mp h with ⟨hA, hB⟩ | ⟨hA, hB⟩ <;> ((try subst hA); (try subst hB); contradiction)
      have hd_QS2 : Disjoint ({s(u, c₂), s(c₂, v)} : Set (Sym2 V)) {s(c₁, u), s(u, v)} := by
        rw [Set.disjoint_left]; rintro e (rfl | rfl) (h | h) <;>
          rcases sym2_eq_iff_or.mp h with ⟨hA, hB⟩ | ⟨hA, hB⟩ <;> ((try subst hA); (try subst hB); contradiction)
      have hd_S12 : Disjoint ({s(u, t₃), s(c₁, v), s(v, w₃)} : Set (Sym2 V)) {s(c₁, u), s(u, v)} := by
        rw [Set.disjoint_left]; rintro e (rfl | rfl | rfl) (h | h) <;>
          rcases sym2_eq_iff_or.mp h with ⟨hA, hB⟩ | ⟨hA, hB⟩ <;> ((try subst hA); (try subst hB); contradiction)
      rw [List.map_cons, PairwiseEdgeDisj, List.pairwise_cons] at hpd_R
      have hbase_mem_R : ∀ P ∈ R₂.map liftR, P.walk.toSubgraph.edgeSet ⊆
          wAG.toSubgraph.edgeSet ∪ wBG.toSubgraph.edgeSet ∪ edgeUnion ((P₂ :: R₂).map liftR) := fun P hP =>
        (Set.subset_iUnion₂ (s := fun P (_ : P ∈ (P₂ :: R₂).map liftR) => P.walk.toSubgraph.edgeSet) P (by simp [hP])).trans Set.subset_union_right
      have hbase_mem_P2 : (liftR P₂).walk.toSubgraph.edgeSet ⊆
          wAG.toSubgraph.edgeSet ∪ wBG.toSubgraph.edgeSet ∪ edgeUnion ((P₂ :: R₂).map liftR) :=
        (Set.subset_iUnion₂ (s := fun P (_ : P ∈ (P₂ :: R₂).map liftR) => P.walk.toSubgraph.edgeSet) (liftR P₂) (by simp)).trans Set.subset_union_right
      have hbase_mem_AB : wAG.toSubgraph.edgeSet ∪ wBG.toSubgraph.edgeSet ⊆
          wAG.toSubgraph.edgeSet ∪ wBG.toSubgraph.edgeSet ∪ edgeUnion ((P₂ :: R₂).map liftR) := Set.subset_union_left
      have hpd_full : PairwiseEdgeDisj (Q :: M₁ :: M₂ :: R₂.map liftR) := by
        rw [PairwiseEdgeDisj, List.pairwise_cons, List.pairwise_cons, List.pairwise_cons]
        refine ⟨?_, ?_, ?_, hpd_R.2⟩
        · intro P hP
          rcases List.mem_cons.mp hP with rfl | hP2
          · rw [hQ_e, hM₁e]
            exact Disjoint.union_right (hE7_disj_base.mono hSQ_sub hbase_mem_AB) hd_QS1
          · rcases List.mem_cons.mp hP2 with rfl | hPR
            · rw [hQ_e, hM₂e, hwExt2_e]
              exact Disjoint.union_right (hE7_disj_base.mono hSQ_sub hbase_mem_P2) hd_QS2
            · rw [hQ_e]; exact hE7_disj_base.mono hSQ_sub (hbase_mem_R P hPR)
        · intro P hP
          rcases List.mem_cons.mp hP with rfl | hPR
          · rw [hM₁e, hM₂e, hwExt2_e]
            refine Disjoint.union_left (Disjoint.union_right ?_ ?_) (Disjoint.union_right ?_ hd_S12)
            · exact Disjoint.union_left (hdisj_wA_R P₂ (by simp)) (hdisj_wB_R P₂ (by simp))
            · exact (hE7_disj_base.mono hS2_sub hbase_mem_AB).symm
            · exact hE7_disj_base.mono hS1_sub hbase_mem_P2
          · rcases List.mem_map.mp hPR with ⟨Q', hQ', rfl⟩
            rw [hM₁e]
            exact Disjoint.union_left
              (Disjoint.union_left (hdisj_wA_R Q' (List.mem_cons_of_mem _ hQ')) (hdisj_wB_R Q' (List.mem_cons_of_mem _ hQ')))
              (hE7_disj_base.mono hS1_sub (hbase_mem_R (liftR Q') (List.mem_map_of_mem hQ')))
        · intro P hP
          rw [hM₂e, hwExt2_e]
          exact Disjoint.union_left (hpd_R.1 P hP) (hE7_disj_base.mono hS2_sub (hbase_mem_R P hP))
      have hu_full : edgeUnion (Q :: M₁ :: M₂ :: R₂.map liftR) = G.edgeSet := by
        rw [edgeUnion_cons, edgeUnion_cons, edgeUnion_cons, hQ_e, hM₁e, hM₂e, hwExt2_e]
        have hEq : ({s(u, c₂), s(c₂, v)} : Set (Sym2 V)) ∪ (wAG.toSubgraph.edgeSet ∪ wBG.toSubgraph.edgeSet ∪ {s(u, t₃), s(c₁, v), s(v, w₃)} ∪
            ((liftR P₂).walk.toSubgraph.edgeSet ∪ {s(c₁, u), s(u, v)} ∪ edgeUnion (R₂.map liftR))) =
            ({s(u, c₂), s(c₂, v)} ∪ {s(u, t₃), s(c₁, v), s(v, w₃)} ∪ {s(c₁, u), s(u, v)}) ∪
            (wAG.toSubgraph.edgeSet ∪ wBG.toSubgraph.edgeSet ∪ edgeUnion ((P₂ :: R₂).map liftR)) := by
          rw [List.map_cons, edgeUnion_cons]; ac_rfl
        have h7 : ({s(u, c₂), s(c₂, v)} : Set (Sym2 V)) ∪ {s(u, t₃), s(c₁, v), s(v, w₃)} ∪ {s(c₁, u), s(u, v)} =
            {e ∈ G.edgeSet | u ∈ e ∨ v ∈ e} := by
          rw [huncov]; ext e; simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
          constructor
          · rintro (((rfl | rfl) | (rfl | rfl | rfl)) | (rfl | rfl)) <;> simp [Sym2.eq_swap]
          · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> simp [Sym2.eq_swap]
        rw [hEq, h7, hbase_union]
        ext e; simp only [Set.mem_union, Set.mem_sdiff, Set.mem_ofPred_eq]
        exact ⟨fun h => h.elim And.left And.left, fun h => by
          by_cases hp : u ∈ e ∨ v ∈ e
          · exact Or.inl ⟨h, hp⟩
          · exact Or.inr ⟨h, hp⟩⟩
      have hP1_iff : ∀ w : V, (w = P₁.fst.1 ∨ w = P₁.snd.1) ↔ (w = t₃ ∨ w = pB.1) := by
        intro w
        rcases hpAB with ⟨hf, hs⟩ | ⟨hf, hs⟩
        · rw [← hf, ← hs, hpA_t3]
        · rw [← hf, ← hs, hpA_t3]; exact or_comm
      have hend_full : ∀ w : V, endCount (Q :: M₁ :: M₂ :: R₂.map liftR) w + (if w = t₃ then 1 else 0) + (if w = c₁ then 1 else 0) =
          (if w = P₁.fst.1 ∨ w = P₁.snd.1 then 1 else 0) + endCount ((P₂ :: R₂).map liftR) w +
          (if w = u then 2 else 0) + (if w = v then 2 else 0) := by
        intro w
        rw [List.map_cons, endCount_cons_eq, endCount_cons_eq, endCount_cons_eq, endCount_cons_eq]
        have h2 := hM₂_ends w
        have hQ_eq : (if w = Q.fst ∨ w = Q.snd then (1 : ℕ) else 0) = (if w = u then 1 else 0) + (if w = v then 1 else 0) := by
          change (if w = u ∨ w = v then (1 : ℕ) else 0) = _
          by_cases hwu : w = u
          · rw [if_pos (Or.inl hwu), if_pos hwu, if_neg (by rw [hwu]; exact huv_ne)]
          · by_cases hwv : w = v
            · rw [if_pos (Or.inr hwv), if_neg hwu, if_pos hwv]
            · rw [if_neg (by simp [hwu, hwv]), if_neg hwu, if_neg hwv]
        have hM1_eq : (if w = M₁.fst ∨ w = M₁.snd then (1 : ℕ) else 0) = (if w = u then 1 else 0) + (if w = pB.1 then 1 else 0) := by
          rw [hM₁_fst, hM₁_snd]
          by_cases hwu : w = u
          · rw [if_pos (Or.inl hwu), if_pos hwu, if_neg (by rw [hwu]; exact pB.2.1.symm)]
          · by_cases hwb : w = pB.1
            · rw [if_pos (Or.inr hwb), if_neg hwu, if_pos hwb]
            · rw [if_neg (by simp [hwu, hwb]), if_neg hwu, if_neg hwb]
        have hP1_eq : (if w = P₁.fst.1 ∨ w = P₁.snd.1 then (1 : ℕ) else 0) = (if w = t₃ then 1 else 0) + (if w = pB.1 then 1 else 0) := by
          have htb : t₃ ≠ pB.1 := fun h => hpAB_ne (hpA_t3.trans (Subtype.ext h))
          by_cases hwt : w = t₃
          · rw [if_pos ((hP1_iff w).mpr (Or.inl hwt)), if_pos hwt, if_neg (by rw [hwt]; exact htb)]
          · by_cases hwb : w = pB.1
            · rw [if_pos ((hP1_iff w).mpr (Or.inr hwb)), if_neg hwt, if_pos hwb]
            · rw [if_neg (fun h => ((hP1_iff w).mp h).elim hwt hwb), if_neg hwt, if_neg hwb]
        have h2u : (if w = u then (2 : ℕ) else 0) = (if w = u then 1 else 0) + (if w = u then 1 else 0) := by split_ifs <;> rfl
        have h2v : (if w = v then (2 : ℕ) else 0) = (if w = v then 1 else 0) + (if w = v then 1 else 0) := by split_ifs <;> rfl
        omega
      refine ⟨Q :: M₁ :: M₂ :: R₂.map liftR, ⟨hpd_full, hu_full⟩, ?_, ?_, ?_⟩
      · have h := hend_full u
        rw [hR_end_u, if_neg hut3, if_neg huc1, if_pos rfl, if_neg huv_ne,
          if_neg (by simp [P₁.fst.2.1.symm, P₁.snd.2.1.symm])] at h; omega
      · have h := hend_full v
        rw [hR_end_v, if_neg hvt3, if_neg hvc1, if_neg huv_ne.symm, if_pos rfl,
          if_neg (by simp [P₁.fst.2.2.symm, P₁.snd.2.2.symm])] at h; omega
      · intro z
        have h := hend_full z.1
        rw [hR_end z, if_neg z.2.1, if_neg z.2.2] at h
        have hL'_eq : endCount L' z = (if z.1 = P₁.fst.1 ∨ z.1 = P₁.snd.1 then 1 else 0) + endCount (P₂ :: R₂) z := by
          rw [endCount_of_perm hperm12 z, endCount_cons_eq]
          have hiff : (z = P₁.fst ∨ z = P₁.snd) ↔ (z.1 = P₁.fst.1 ∨ z.1 = P₁.snd.1) := by
            simp [Subtype.ext_iff]
          by_cases hm : z = P₁.fst ∨ z = P₁.snd
          · rw [if_pos hm, if_pos (hiff.mp hm)]; omega
          · rw [if_neg hm, if_neg (mt hiff.mpr hm)]; omega
        by_cases hzt : z.1 = t₃
        · have hzc : z.1 ≠ c₁ := by rw [hzt]; exact hc1t3.symm
          rw [if_pos hzt, if_neg hzc] at h; rw [if_pos hzt]; omega
        · by_cases hzc : z.1 = c₁
          · have hze : z = c1' := Subtype.ext hzc
            have hv : endCount L' z = 2 := by rw [hze]; convert hc1_ec2
            rw [if_neg hzt, if_pos hzc] at h; rw [if_neg hzt, if_pos hzc]; omega
          · rw [if_neg hzt, if_neg hzc] at h; rw [if_neg hzt, if_neg hzc]; omega
    · -- **Orientation 2 (`pB = t₃'`):**
      -- Piece 1: `[v - w₃] ++ wBG(w₃⇝t₃) ++ [t₃ - u - c₁] ++ wAG.reverse(c₁⇝pA.1)` (ends `v, pA.1`!)
      -- Piece 2: `liftR P₂ ++ [c₁ - v - u]` (ends `p₂_other, u`!)
      -- Piece 3: `[v - c₂ - u]` (ends `v, u`!)
      obtain ⟨wB', hwB'_p_eq, hwB'_e, hwB'_s⟩ := walk_cast wBG rfl (congrArg Subtype.val hpB_t3)
      have hwB'_p : wB'.IsPath := hwB'_p_eq.symm ▸ hwBG_p
      let wV0 : G.Walk v w₃ := Walk.cons (hv_adj w₃ (by simp)) Walk.nil
      let wM0 : G.Walk t₃ c₁ := Walk.cons (hu_adj t₃ (by simp)).symm (Walk.cons (hu_adj c₁ (by simp)) Walk.nil)
      have hwV0_p : wV0.IsPath := by rw [Walk.isPath_def]; simp [wV0, hvw3]
      have hwM0_p : wM0.IsPath := by rw [Walk.isPath_def]; simp [wM0, hut3.symm, huc1, hc1t3.symm]
      have hwV0_e : wV0.toSubgraph.edgeSet = {s(v, w₃)} := by ext e; simp [wV0]
      have hwM0_e : wM0.toSubgraph.edgeSet = {s(t₃, u), s(u, c₁)} := by
        ext e; simp only [wM0, Walk.mem_edges_toSubgraph, Walk.edges_cons, Walk.edges_nil,
          List.mem_cons, List.not_mem_nil, or_false, Set.mem_insert_iff, Set.mem_singleton_iff]
      have hi1 : ∀ z, z ∈ wV0.support → z ∈ wB'.support → z = w₃ := by
        intro z h1 h2; simp only [wV0, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at h1
        rcases h1 with hzv | hzw
        · rw [hzv] at h2; exact absurd ((hwB'_s v).mp h2) hnot_uv_B.2
        · exact hzw
      obtain ⟨hp1a, _, hu1a, hs1a⟩ := append_path_disj hwV0_p hwB'_p hi1
      have hi2 : ∀ z, z ∈ (wV0.append wB').support → z ∈ wM0.support → z = t₃ := by
        intro z h1 h2; simp only [wM0, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at h2
        rcases (hs1a z).mp h1 with hV | hB
        · simp only [wV0, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hV
          rcases hV with hzv | hzw <;> (try rw [hzv] at h2) <;> (try rw [hzw] at h2) <;>
            rcases h2 with h | h | h
          · exact absurd h hvt3
          · exact absurd h huv_ne.symm
          · exact absurd h hvc1
          · exact absurd h htw.symm
          · exact absurd h huw3.symm
          · exact absurd h hc₁w₃.symm
        · rcases h2 with hzt | hzu | hzc
          · exact hzt
          · rw [hzu] at hB; exact absurd ((hwB'_s u).mp hB) hnot_uv_B.1
          · rw [hzc] at hB; exact absurd ((hwB'_s c₁).mp hB) (hdisjAB_G c₁ (Walk.end_mem_support wAG))
      obtain ⟨hp1b, _, hu1b, hs1b⟩ := append_path_disj hp1a hwM0_p hi2
      have hi3 : ∀ z, z ∈ ((wV0.append wB').append wM0).support → z ∈ wAG.reverse.support → z = c₁ := by
        intro z h1 h2
        rw [Walk.support_reverse, List.mem_reverse] at h2
        rcases (hs1b z).mp h1 with h1a | hM
        · rcases (hs1a z).mp h1a with hV | hB
          · simp only [wV0, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hV
            rcases hV with hzv | hzw
            · rw [hzv] at h2; exact absurd h2 hnot_uv_A.2
            · rw [hzw] at h2; exact absurd (Walk.start_mem_support wBG) (hdisjAB_G w₃ h2)
          · exact absurd ((hwB'_s z).mp hB) (hdisjAB_G z h2)
        · simp only [wM0, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hM
          rcases hM with hzt | hzu | hzc
          · rw [hzt] at h2; exact absurd ((hwB'_s t₃).mp (Walk.end_mem_support wB')) (hdisjAB_G t₃ h2)
          · rw [hzu] at h2; exact absurd h2 hnot_uv_A.1
          · exact hzc
      obtain ⟨hp1c, _, hu1c, _⟩ := append_path_disj hp1b hwAG_p.reverse hi3
      obtain ⟨M₁, hM₁_fst, hM₁_snd, hM₁e⟩ : ∃ M₁ : PathPiece G, M₁.fst = v ∧ M₁.snd = pA.1 ∧
          M₁.walk.toSubgraph.edgeSet =
            wAG.toSubgraph.edgeSet ∪ wBG.toSubgraph.edgeSet ∪ {s(v, w₃), s(t₃, u), s(u, c₁)} := by
        refine ⟨⟨v, pA.1, ((wV0.append wB').append wM0).append wAG.reverse, hp1c, pA.2.2.symm⟩, rfl, rfl, ?_⟩
        have hrev : wAG.reverse.toSubgraph.edgeSet = wAG.toSubgraph.edgeSet := by ext e; simp
        rw [hu1c, hu1b, hu1a, hrev, hwB'_e, hwV0_e, hwM0_e]
        have h3 : ({s(v, w₃), s(t₃, u), s(u, c₁)} : Set (Sym2 V)) = {s(v, w₃)} ∪ {s(t₃, u), s(u, c₁)} := by
          rw [Set.singleton_union]
        rw [h3]; ac_rfl
      let wExt2 : G.Walk c₁ u := Walk.cons (hv_adj c₁ (by simp)).symm (Walk.cons huv.symm Walk.nil)
      have hwExt2_p : wExt2.IsPath := by rw [Walk.isPath_def]; simp [wExt2, hvc1.symm, huc1.symm, huv_ne.symm]
      have hwExt2_e : wExt2.toSubgraph.edgeSet = {s(c₁, v), s(v, u)} := by
        ext e; simp only [wExt2, Walk.mem_edges_toSubgraph, Walk.edges_cons, Walk.edges_nil,
          List.mem_cons, List.not_mem_nil, or_false, Set.mem_insert_iff, Set.mem_singleton_iff]
      have hi_ext2 : ∀ z, z ∈ (liftR P₂).walk.support → z ∈ wExt2.support → z = c₁ := by
        intro z hzP hzW
        simp only [wExt2, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hzW
        rcases hzW with h1 | h2 | h3
        · exact h1
        · rw [h2] at hzP; exact absurd hzP hnot_uv_P2.2
        · rw [h3] at hzP; exact absurd hzP hnot_uv_P2.1
      obtain ⟨M₂, hM₂e, _, hM₂_ends⟩ := extend_piece_by_walk (liftR P₂) hP2G_c1 wExt2 hwExt2_p huc1.symm hi_ext2
      let Q := mkP2 (hv_adj c₂ (by simp)) (hu_adj c₂ (by simp)).symm huv_ne.symm
      have hQ_e : Q.walk.toSubgraph.edgeSet = {s(v, c₂), s(c₂, u)} := mkP2_edgeSet _ _ _
      have hS1_sub : ({s(v, w₃), s(t₃, u), s(u, c₁)} : Set (Sym2 V)) ⊆
          {s(u, v), s(u, c₁), s(u, c₂), s(u, t₃), s(v, c₁), s(v, c₂), s(v, w₃)} := by
        intro e he; rcases he with rfl | rfl | rfl <;> simp [Sym2.eq_swap]
      have hS2_sub : ({s(c₁, v), s(v, u)} : Set (Sym2 V)) ⊆
          {s(u, v), s(u, c₁), s(u, c₂), s(u, t₃), s(v, c₁), s(v, c₂), s(v, w₃)} := by
        intro e he; rcases he with rfl | rfl <;> simp [Sym2.eq_swap]
      have hSQ_sub : ({s(v, c₂), s(c₂, u)} : Set (Sym2 V)) ⊆
          {s(u, v), s(u, c₁), s(u, c₂), s(u, t₃), s(v, c₁), s(v, c₂), s(v, w₃)} := by
        intro e he; rcases he with rfl | rfl <;> simp [Sym2.eq_swap]
      have hd_QS1 : Disjoint ({s(v, c₂), s(c₂, u)} : Set (Sym2 V)) {s(v, w₃), s(t₃, u), s(u, c₁)} := by
        rw [Set.disjoint_left]; rintro e (rfl | rfl) (h | h | h) <;>
          rcases sym2_eq_iff_or.mp h with ⟨hA, hB⟩ | ⟨hA, hB⟩ <;> ((try subst hA); (try subst hB); contradiction)
      have hd_QS2 : Disjoint ({s(v, c₂), s(c₂, u)} : Set (Sym2 V)) {s(c₁, v), s(v, u)} := by
        rw [Set.disjoint_left]; rintro e (rfl | rfl) (h | h) <;>
          rcases sym2_eq_iff_or.mp h with ⟨hA, hB⟩ | ⟨hA, hB⟩ <;> ((try subst hA); (try subst hB); contradiction)
      have hd_S12 : Disjoint ({s(v, w₃), s(t₃, u), s(u, c₁)} : Set (Sym2 V)) {s(c₁, v), s(v, u)} := by
        rw [Set.disjoint_left]; rintro e (rfl | rfl | rfl) (h | h) <;>
          rcases sym2_eq_iff_or.mp h with ⟨hA, hB⟩ | ⟨hA, hB⟩ <;> ((try subst hA); (try subst hB); contradiction)
      rw [List.map_cons, PairwiseEdgeDisj, List.pairwise_cons] at hpd_R
      have hbase_mem_R : ∀ P ∈ R₂.map liftR, P.walk.toSubgraph.edgeSet ⊆
          wAG.toSubgraph.edgeSet ∪ wBG.toSubgraph.edgeSet ∪ edgeUnion ((P₂ :: R₂).map liftR) := fun P hP =>
        (Set.subset_iUnion₂ (s := fun P (_ : P ∈ (P₂ :: R₂).map liftR) => P.walk.toSubgraph.edgeSet) P (by simp [hP])).trans Set.subset_union_right
      have hbase_mem_P2 : (liftR P₂).walk.toSubgraph.edgeSet ⊆
          wAG.toSubgraph.edgeSet ∪ wBG.toSubgraph.edgeSet ∪ edgeUnion ((P₂ :: R₂).map liftR) :=
        (Set.subset_iUnion₂ (s := fun P (_ : P ∈ (P₂ :: R₂).map liftR) => P.walk.toSubgraph.edgeSet) (liftR P₂) (by simp)).trans Set.subset_union_right
      have hbase_mem_AB : wAG.toSubgraph.edgeSet ∪ wBG.toSubgraph.edgeSet ⊆
          wAG.toSubgraph.edgeSet ∪ wBG.toSubgraph.edgeSet ∪ edgeUnion ((P₂ :: R₂).map liftR) := Set.subset_union_left
      have hpd_full : PairwiseEdgeDisj (Q :: M₁ :: M₂ :: R₂.map liftR) := by
        rw [PairwiseEdgeDisj, List.pairwise_cons, List.pairwise_cons, List.pairwise_cons]
        refine ⟨?_, ?_, ?_, hpd_R.2⟩
        · intro P hP
          rcases List.mem_cons.mp hP with rfl | hP2
          · rw [hQ_e, hM₁e]
            exact Disjoint.union_right (hE7_disj_base.mono hSQ_sub hbase_mem_AB) hd_QS1
          · rcases List.mem_cons.mp hP2 with rfl | hPR
            · rw [hQ_e, hM₂e, hwExt2_e]
              exact Disjoint.union_right (hE7_disj_base.mono hSQ_sub hbase_mem_P2) hd_QS2
            · rw [hQ_e]; exact hE7_disj_base.mono hSQ_sub (hbase_mem_R P hPR)
        · intro P hP
          rcases List.mem_cons.mp hP with rfl | hPR
          · rw [hM₁e, hM₂e, hwExt2_e]
            refine Disjoint.union_left (Disjoint.union_right ?_ ?_) (Disjoint.union_right ?_ hd_S12)
            · exact Disjoint.union_left (hdisj_wA_R P₂ (by simp)) (hdisj_wB_R P₂ (by simp))
            · exact (hE7_disj_base.mono hS2_sub hbase_mem_AB).symm
            · exact hE7_disj_base.mono hS1_sub hbase_mem_P2
          · rcases List.mem_map.mp hPR with ⟨Q', hQ', rfl⟩
            rw [hM₁e]
            exact Disjoint.union_left
              (Disjoint.union_left (hdisj_wA_R Q' (List.mem_cons_of_mem _ hQ')) (hdisj_wB_R Q' (List.mem_cons_of_mem _ hQ')))
              (hE7_disj_base.mono hS1_sub (hbase_mem_R (liftR Q') (List.mem_map_of_mem hQ')))
        · intro P hP
          rw [hM₂e, hwExt2_e]
          exact Disjoint.union_left (hpd_R.1 P hP) (hE7_disj_base.mono hS2_sub (hbase_mem_R P hP))
      have hu_full : edgeUnion (Q :: M₁ :: M₂ :: R₂.map liftR) = G.edgeSet := by
        rw [edgeUnion_cons, edgeUnion_cons, edgeUnion_cons, hQ_e, hM₁e, hM₂e, hwExt2_e]
        have hEq : ({s(v, c₂), s(c₂, u)} : Set (Sym2 V)) ∪ (wAG.toSubgraph.edgeSet ∪ wBG.toSubgraph.edgeSet ∪ {s(v, w₃), s(t₃, u), s(u, c₁)} ∪
            ((liftR P₂).walk.toSubgraph.edgeSet ∪ {s(c₁, v), s(v, u)} ∪ edgeUnion (R₂.map liftR))) =
            ({s(v, c₂), s(c₂, u)} ∪ {s(v, w₃), s(t₃, u), s(u, c₁)} ∪ {s(c₁, v), s(v, u)}) ∪
            (wAG.toSubgraph.edgeSet ∪ wBG.toSubgraph.edgeSet ∪ edgeUnion ((P₂ :: R₂).map liftR)) := by
          rw [List.map_cons, edgeUnion_cons]; ac_rfl
        have h7 : ({s(v, c₂), s(c₂, u)} : Set (Sym2 V)) ∪ {s(v, w₃), s(t₃, u), s(u, c₁)} ∪ {s(c₁, v), s(v, u)} =
            {e ∈ G.edgeSet | u ∈ e ∨ v ∈ e} := by
          rw [huncov]; ext e; simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
          constructor
          · rintro (((rfl | rfl) | (rfl | rfl | rfl)) | (rfl | rfl)) <;> simp [Sym2.eq_swap]
          · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> simp [Sym2.eq_swap]
        rw [hEq, h7, hbase_union]
        ext e; simp only [Set.mem_union, Set.mem_sdiff, Set.mem_ofPred_eq]
        exact ⟨fun h => h.elim And.left And.left, fun h => by
          by_cases hp : u ∈ e ∨ v ∈ e
          · exact Or.inl ⟨h, hp⟩
          · exact Or.inr ⟨h, hp⟩⟩
      have hP1_iff : ∀ w : V, (w = P₁.fst.1 ∨ w = P₁.snd.1) ↔ (w = t₃ ∨ w = pA.1) := by
        intro w
        rcases hpAB with ⟨hf, hs⟩ | ⟨hf, hs⟩
        · rw [← hf, ← hs, hpB_t3]; exact or_comm
        · rw [← hf, ← hs, hpB_t3]
      have hend_full : ∀ w : V, endCount (Q :: M₁ :: M₂ :: R₂.map liftR) w + (if w = t₃ then 1 else 0) + (if w = c₁ then 1 else 0) =
          (if w = P₁.fst.1 ∨ w = P₁.snd.1 then 1 else 0) + endCount ((P₂ :: R₂).map liftR) w +
          (if w = u then 2 else 0) + (if w = v then 2 else 0) := by
        intro w
        rw [List.map_cons, endCount_cons_eq, endCount_cons_eq, endCount_cons_eq, endCount_cons_eq]
        have h2 := hM₂_ends w
        have hQ_eq : (if w = Q.fst ∨ w = Q.snd then (1 : ℕ) else 0) = (if w = v then 1 else 0) + (if w = u then 1 else 0) := by
          change (if w = v ∨ w = u then (1 : ℕ) else 0) = _
          by_cases hwv : w = v
          · rw [if_pos (Or.inl hwv), if_pos hwv, if_neg (by rw [hwv]; exact huv_ne.symm)]
          · by_cases hwu : w = u
            · rw [if_pos (Or.inr hwu), if_neg hwv, if_pos hwu]
            · rw [if_neg (by simp [hwv, hwu]), if_neg hwv, if_neg hwu]
        have hM1_eq : (if w = M₁.fst ∨ w = M₁.snd then (1 : ℕ) else 0) = (if w = v then 1 else 0) + (if w = pA.1 then 1 else 0) := by
          rw [hM₁_fst, hM₁_snd]
          by_cases hwv : w = v
          · rw [if_pos (Or.inl hwv), if_pos hwv, if_neg (by rw [hwv]; exact pA.2.2.symm)]
          · by_cases hwa : w = pA.1
            · rw [if_pos (Or.inr hwa), if_neg hwv, if_pos hwa]
            · rw [if_neg (by simp [hwv, hwa]), if_neg hwv, if_neg hwa]
        have hP1_eq : (if w = P₁.fst.1 ∨ w = P₁.snd.1 then (1 : ℕ) else 0) = (if w = t₃ then 1 else 0) + (if w = pA.1 then 1 else 0) := by
          have hta : t₃ ≠ pA.1 := fun h => hpAB_ne (Subtype.ext h.symm |>.trans hpB_t3.symm)
          by_cases hwt : w = t₃
          · rw [if_pos ((hP1_iff w).mpr (Or.inl hwt)), if_pos hwt, if_neg (by rw [hwt]; exact hta)]
          · by_cases hwa : w = pA.1
            · rw [if_pos ((hP1_iff w).mpr (Or.inr hwa)), if_neg hwt, if_pos hwa]
            · rw [if_neg (fun h => ((hP1_iff w).mp h).elim hwt hwa), if_neg hwt, if_neg hwa]
        have h2u : (if w = u then (2 : ℕ) else 0) = (if w = u then 1 else 0) + (if w = u then 1 else 0) := by split_ifs <;> rfl
        have h2v : (if w = v then (2 : ℕ) else 0) = (if w = v then 1 else 0) + (if w = v then 1 else 0) := by split_ifs <;> rfl
        omega
      refine ⟨Q :: M₁ :: M₂ :: R₂.map liftR, ⟨hpd_full, hu_full⟩, ?_, ?_, ?_⟩
      · have h := hend_full u
        rw [hR_end_u, if_neg hut3, if_neg huc1, if_pos rfl, if_neg huv_ne,
          if_neg (by simp [P₁.fst.2.1.symm, P₁.snd.2.1.symm])] at h; omega
      · have h := hend_full v
        rw [hR_end_v, if_neg hvt3, if_neg hvc1, if_neg huv_ne.symm, if_pos rfl,
          if_neg (by simp [P₁.fst.2.2.symm, P₁.snd.2.2.symm])] at h; omega
      · intro z
        have h := hend_full z.1
        rw [hR_end z, if_neg z.2.1, if_neg z.2.2] at h
        have hL'_eq : endCount L' z = (if z.1 = P₁.fst.1 ∨ z.1 = P₁.snd.1 then 1 else 0) + endCount (P₂ :: R₂) z := by
          rw [endCount_of_perm hperm12 z, endCount_cons_eq]
          have hiff : (z = P₁.fst ∨ z = P₁.snd) ↔ (z.1 = P₁.fst.1 ∨ z.1 = P₁.snd.1) := by
            simp [Subtype.ext_iff]
          by_cases hm : z = P₁.fst ∨ z = P₁.snd
          · rw [if_pos hm, if_pos (hiff.mp hm)]; omega
          · rw [if_neg hm, if_neg (mt hiff.mpr hm)]; omega
        by_cases hzt : z.1 = t₃
        · have hzc : z.1 ≠ c₁ := by rw [hzt]; exact hc1t3.symm
          rw [if_pos hzt, if_neg hzc] at h; rw [if_pos hzt]; omega
        · by_cases hzc : z.1 = c₁
          · have hze : z = c1' := Subtype.ext hzc
            have hv : endCount L' z = 2 := by rw [hze]; convert hc1_ec2
            rw [if_neg hzt, if_pos hzc] at h; rw [if_neg hzt, if_pos hzc]; omega
          · rw [if_neg hzt, if_neg hzc] at h; rw [if_neg hzt, if_neg hzc]; omega

/-! ## 2. Graph Isomorphism Transport & `(u,v,c₁,c₂,t₃,w₃) ↔ (v,u,c₂,c₁,w₃,t₃)` Symmetry -/

/-- Transport a `PathPiece H₁` along a graph isomorphism `e : H₁ ≃g H₂`. -/
def iso_map_piece {V₁ V₂ : Type*} {H₁ : SimpleGraph V₁} {H₂ : SimpleGraph V₂}
    (e : H₁ ≃g H₂) (P : PathPiece H₁) : PathPiece H₂ :=
  ⟨e P.fst, e P.snd, P.walk.map e.toHom,
   Walk.IsPath.mk' (by rw [Walk.support_map]; exact P.isPath.support_nodup.map e.injective),
   fun h => P.ne_ends (e.injective h)⟩

lemma iso_map_piece_edgeSet {V₁ V₂ : Type*} {H₁ : SimpleGraph V₁} {H₂ : SimpleGraph V₂}
    (e : H₁ ≃g H₂) (P : PathPiece H₁) :
    (iso_map_piece e P).walk.toSubgraph.edgeSet = Sym2.map e '' P.walk.toSubgraph.edgeSet := by
  ext ed
  simp only [iso_map_piece, Walk.mem_edges_toSubgraph, Walk.edges_map, List.mem_map, Set.mem_image]
  rfl

lemma iso_map_piece_support {V₁ V₂ : Type*} {H₁ : SimpleGraph V₁} {H₂ : SimpleGraph V₂}
    (e : H₁ ≃g H₂) (P : PathPiece H₁) (y : V₂) :
    y ∈ (iso_map_piece e P).walk.support ↔ e.symm y ∈ P.walk.support := by
  simp only [iso_map_piece, Walk.support_map, List.mem_map]
  constructor
  · rintro ⟨x, hx, rfl⟩; simpa using hx
  · intro h; exact ⟨e.symm y, h, e.apply_symm_apply y⟩

lemma iso_map_decomp {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂] [DecidableEq V₁] [DecidableEq V₂]
    {H₁ : SimpleGraph V₁} {H₂ : SimpleGraph V₂} [DecidableRel H₁.Adj] [DecidableRel H₂.Adj]
    (e : H₁ ≃g H₂) {L : List (PathPiece H₁)} (hL : IsPathListDecomp H₁ L) :
    IsPathListDecomp H₂ (L.map (iso_map_piece e)) ∧
    (∀ x : V₁, endCount (L.map (iso_map_piece e)) (e x) = endCount L x) := by
  constructor
  · constructor
    · rw [PairwiseEdgeDisj, List.pairwise_map]
      refine hL.1.imp (fun {P Q} hPQ => ?_)
      rw [iso_map_piece_edgeSet, iso_map_piece_edgeSet]
      exact Set.disjoint_image_of_injective (Sym2.map.injective e.injective) hPQ
    · ext ed
      simp only [edgeUnion, Set.mem_iUnion, List.mem_map]
      constructor
      · rintro ⟨_, ⟨P, hP, rfl⟩, hed⟩
        rw [iso_map_piece_edgeSet] at hed
        rcases hed with ⟨ed', hed', rfl⟩
        have hed'H : ed' ∈ H₁.edgeSet := hL.2 ▸ Set.mem_iUnion₂.mpr ⟨P, hP, hed'⟩
        induction ed' using Sym2.ind with | _ a b =>
        exact e.map_rel_iff.mpr hed'H
      · intro hed
        induction ed using Sym2.ind with | _ a b =>
        have h1 : s(e.symm a, e.symm b) ∈ edgeUnion L :=
          hL.2 ▸ (e.symm.map_rel_iff.mpr hed)
        rcases Set.mem_iUnion₂.mp h1 with ⟨P, hP, hPe⟩
        refine ⟨iso_map_piece e P, ⟨P, hP, rfl⟩, ?_⟩
        rw [iso_map_piece_edgeSet]
        exact ⟨s(e.symm a, e.symm b), hPe, by simp⟩
  · intro x
    simp only [endCount, List.countP_map]
    refine List.countP_congr (fun P _ => ?_)
    simp [Function.comp, iso_map_piece, e.injective.eq_iff]

/-- Exact symmetry isomorphism `bpC3Graph G u v c₁ c₂ t₃ w₃ ≃g bpC3Graph G v u c₂ c₁ w₃ t₃`. -/
def bpC3Graph_symm_iso {V : Type*} {G : SimpleGraph V}
    {u v c₁ c₂ t₃ w₃ : V} (ht₃c₂ : t₃ ≠ c₂) (hc₁w₃ : c₁ ≠ w₃) :
    bpC3Graph G u v c₁ c₂ t₃ w₃ ht₃c₂ hc₁w₃ ≃g
      bpC3Graph G v u c₂ c₁ w₃ t₃ hc₁w₃.symm ht₃c₂.symm where
  toFun x := ⟨x.1, x.2.2, x.2.1⟩
  invFun x := ⟨x.1, x.2.2, x.2.1⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := by
    intro a b
    change (G.Adj a.1 b.1 ∨ s(a.1, b.1) = s(w₃, c₁) ∨ s(a.1, b.1) = s(c₂, t₃)) ↔
      (G.Adj a.1 b.1 ∨ s(a.1, b.1) = s(t₃, c₂) ∨ s(a.1, b.1) = s(c₁, w₃))
    rw [Sym2.eq_swap (a := w₃) (b := c₁), Sym2.eq_swap (a := c₂) (b := t₃)]
    constructor
    · rintro (h | h | h)
      · exact Or.inl h
      · exact Or.inr (Or.inr h)
      · exact Or.inr (Or.inl h)
    · rintro (h | h | h)
      · exact Or.inl h
      · exact Or.inr (Or.inr h)
      · exact Or.inr (Or.inl h)

/-! ## 3. `EXT/EXT` Surgery for `(1, 1)` (`c3_surgery_ext_both_11`) -/

/-- Case 1 of `(1, 1)` `EXT/EXT`: we have distinct `P₁, P₂` with `P₁` ending at `t₃'` and avoiding `c₂'`,
and `P₂` ending at `w₃'`. Handled in ONE unified shot via `c3_lift_decomp true false` (whether `s(t₃,c₂)`
lies in `P₂` or in `R`)! -/
theorem c3_surgery_ext_both_11_case1 {V : Type*} [Fintype V] [DecidableEq V]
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
    (hP1_nc2 : c2' ∉ P₁.walk.support)
    (hP2_end : w3' = P₂.fst ∨ w3' = P₂.snd) :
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
  -- Lift via `sub₁ = true, sub₂ = false`!
  -- `φ P₁` avoids `c₂, u, v`; `φ P₂` avoids `v`!
  obtain ⟨φ, hφ_ends, hφ_supp, hφ_u, hφ_v, hpd, hunion, hend, hend_u, hend_v⟩ :=
    c3_lift_decomp huv hdu hdv hNu hNv htw ht₃c₂ hc₁w₃ true false (by simp) (fun _ => he2) hL'_perm
  have hP1_t3 : t₃ = (φ P₁).fst ∨ t₃ = (φ P₁).snd := by
    rcases hP1_end with h | h
    · exact Or.inl (ht3v.symm.trans ((congrArg Subtype.val h).trans (hφ_ends P₁).1.symm))
    · exact Or.inr (ht3v.symm.trans ((congrArg Subtype.val h).trans (hφ_ends P₁).2.symm))
  have hP2_w3 : w₃ = (φ P₂).fst ∨ w₃ = (φ P₂).snd := by
    rcases hP2_end with h | h
    · exact Or.inl (hw3v.symm.trans ((congrArg Subtype.val h).trans (hφ_ends P₂).1.symm))
    · exact Or.inr (hw3v.symm.trans ((congrArg Subtype.val h).trans (hφ_ends P₂).2.symm))
  have hP1_not_e1 : s(t₃, c₂) ∉ Sym2.map Subtype.val '' P₁.walk.toSubgraph.edgeSet := by
    rintro ⟨e, he, heq⟩
    have hc2_mem : c₂ ∈ Sym2.map Subtype.val e := heq ▸ (by simp)
    induction e using Sym2.ind with | _ a b =>
    simp only [Sym2.map_mk, Sym2.mem_iff] at hc2_mem
    have hab := (Walk.mem_edges_toSubgraph _).mp he
    rcases hc2_mem with ha | hb
    · have hEq : a = c2' := Subtype.ext (ha.symm.trans hc2v.symm)
      exact hP1_nc2 (hEq ▸ Walk.fst_mem_support_of_mem_edges _ hab)
    · have hEq : b = c2' := Subtype.ext (hb.symm.trans hc2v.symm)
      exact hP1_nc2 (hEq ▸ Walk.snd_mem_support_of_mem_edges _ hab)
  have hP1_nc2_G : c₂ ∉ (φ P₁).walk.support := by
    intro h
    obtain ⟨x, hx, hxv⟩ := (hφ_supp P₁ c₂ huc2.symm hvc2.symm).mp h
    have hEq : x = c2' := Subtype.ext (hxv.trans hc2v.symm)
    exact hP1_nc2 (hEq ▸ hx)
  -- `w1 = [t₃ - c₂ - v - u]`, `w2 = [w₃ - v]`, `Q = [u - c₁ - v]`!
  let w1 : G.Walk t₃ u :=
    Walk.cons he1 (Walk.cons (hv_adj c₂ (by simp)).symm (Walk.cons huv.symm Walk.nil))
  let w2 : G.Walk w₃ v := Walk.cons (hv_adj w₃ (by simp)).symm Walk.nil
  let Q := mkP2 (hu_adj c₁ (by simp)) (hv_adj c₁ (by simp)).symm huv_ne
  have hw1_p : w1.IsPath := by
    rw [Walk.isPath_def]; simp [w1, ht₃c₂, hvt3.symm, hut3.symm, hvc2.symm, huc2.symm, huv_ne.symm]
  have hw2_p : w2.IsPath := by rw [Walk.isPath_def]; simp [w2, hvw3.symm]
  have hw1_e : w1.toSubgraph.edgeSet = {s(t₃, c₂), s(c₂, v), s(v, u)} := by
    ext e; simp only [w1, Walk.mem_edges_toSubgraph, Walk.edges_cons, Walk.edges_nil,
      List.mem_cons, List.not_mem_nil, or_false, Set.mem_insert_iff, Set.mem_singleton_iff]
  have hw2_e : w2.toSubgraph.edgeSet = {s(w₃, v)} := by ext e; simp [w2]
  have hQ_e : Q.walk.toSubgraph.edgeSet = {s(u, c₁), s(c₁, v)} := mkP2_edgeSet _ _ _
  have hinter1 : ∀ z, z ∈ (φ P₁).walk.support → z ∈ w1.support → z = t₃ := by
    intro z hzP hzW
    simp only [w1, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hzW
    rcases hzW with h1 | h2 | h3 | h4
    · exact h1
    · rw [h2] at hzP; exact absurd hzP hP1_nc2_G
    · rw [h3] at hzP; exact absurd ((hφ_v P₁).mp hzP).1 (by simp)
    · rw [h4] at hzP; exact absurd ((hφ_u P₁).mp hzP).2 hP1_not_e1
  have hinter2 : ∀ z, z ∈ (φ P₂).walk.support → z ∈ w2.support → z = w₃ := by
    intro z hzP hzW
    simp only [w2, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hzW
    rcases hzW with h1 | h2
    · exact h1
    · rw [h2] at hzP; exact absurd ((hφ_v P₂).mp hzP).1 (by simp)
  obtain ⟨M₁, hM₁e, _, hM₁_ends⟩ := extend_piece_by_walk (φ P₁) hP1_t3 w1 hw1_p hut3.symm hinter1
  obtain ⟨M₂, hM₂e, _, hM₂_ends⟩ := extend_piece_by_walk (φ P₂) hP2_w3 w2 hw2_p hvw3.symm hinter2
  have huncov := c3_uncovered_edges huv hdu hdv hNu hNv htw
  have hnew_eq : Q.walk.toSubgraph.edgeSet ∪ w1.toSubgraph.edgeSet ∪ w2.toSubgraph.edgeSet =
      {s(u, v), s(u, c₁), s(v, c₁), s(v, c₂), s(v, w₃), s(t₃, c₂)} := by
    rw [hQ_e, hw1_e, hw2_e]
    ext e; simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro (((rfl | rfl) | (rfl | rfl | rfl)) | rfl) <;> simp [Sym2.eq_swap]
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl) <;> simp [Sym2.eq_swap]
  have hnew_disj_L : Disjoint (Q.walk.toSubgraph.edgeSet ∪ w1.toSubgraph.edgeSet ∪ w2.toSubgraph.edgeSet)
      (edgeUnion ((P₁ :: P₂ :: R).map φ)) := by
    rw [hnew_eq, hunion, Set.disjoint_left]
    simp only [↓reduceIte, Bool.false_eq_true, Set.sdiff_empty, Set.union_empty]
    intro e he hL
    rcases hL with ⟨⟨_, hnot_uv⟩, hnot_e1⟩ | hu1
    · rcases he with rfl | rfl | rfl | rfl | rfl | rfl
      · exact hnot_uv (Or.inl (by simp))
      · exact hnot_uv (Or.inl (by simp))
      · exact hnot_uv (Or.inr (by simp))
      · exact hnot_uv (Or.inr (by simp))
      · exact hnot_uv (Or.inr (by simp))
      · exact hnot_e1 rfl
    · rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> rcases hu1 with h | h <;>
        rcases sym2_eq_iff_or.mp h with ⟨hA, hB⟩ | ⟨hA, hB⟩ <;> ((try subst hA); (try subst hB); contradiction)
  have hd_Q1 : Disjoint Q.walk.toSubgraph.edgeSet w1.toSubgraph.edgeSet := by
    rw [hQ_e, hw1_e, Set.disjoint_left]
    rintro e (rfl | rfl) (h | h | h) <;>
      rcases sym2_eq_iff_or.mp h with ⟨hA, hB⟩ | ⟨hA, hB⟩ <;> ((try subst hA); (try subst hB); contradiction)
  have hd_Q2 : Disjoint Q.walk.toSubgraph.edgeSet w2.toSubgraph.edgeSet := by
    rw [hQ_e, hw2_e, Set.disjoint_left]
    rintro e (rfl | rfl) h
    · rcases sym2_eq_iff_or.mp h with ⟨hA, hB⟩ | ⟨hA, hB⟩ <;> ((try subst hA); (try subst hB); contradiction)
    · rcases sym2_eq_iff_or.mp h with ⟨hA, hB⟩ | ⟨hA, hB⟩ <;> ((try subst hA); (try subst hB); contradiction)
  have hd_12 : Disjoint w1.toSubgraph.edgeSet w2.toSubgraph.edgeSet := by
    rw [hw1_e, hw2_e, Set.disjoint_left]
    rintro e (rfl | rfl | rfl) h <;>
      rcases sym2_eq_iff_or.mp h with ⟨hA, hB⟩ | ⟨hA, hB⟩ <;> ((try subst hA); (try subst hB); contradiction)
  rw [List.map_cons, List.map_cons, PairwiseEdgeDisj, List.pairwise_cons, List.pairwise_cons] at hpd
  have hmem_L : ∀ P, P ∈ (P₁ :: P₂ :: R).map φ →
      P.walk.toSubgraph.edgeSet ⊆ edgeUnion ((P₁ :: P₂ :: R).map φ) := fun P hP =>
    Set.subset_iUnion₂ (s := fun P (_ : P ∈ (P₁ :: P₂ :: R).map φ) => P.walk.toSubgraph.edgeSet) P hP
  have hpd_full : PairwiseEdgeDisj (Q :: M₁ :: M₂ :: R.map φ) := by
    rw [PairwiseEdgeDisj, List.pairwise_cons, List.pairwise_cons, List.pairwise_cons]
    refine ⟨?_, ?_, ?_, hpd.2.2⟩
    · intro P hP
      rcases List.mem_cons.mp hP with rfl | hP2
      · rw [hM₁e]
        exact Disjoint.union_right
          ((Disjoint.mono_left (Set.subset_union_left.trans Set.subset_union_left) hnew_disj_L).mono_right (hmem_L _ (by simp)))
          hd_Q1
      · rcases List.mem_cons.mp hP2 with rfl | hPR
        · rw [hM₂e]
          exact Disjoint.union_right
            ((Disjoint.mono_left (Set.subset_union_left.trans Set.subset_union_left) hnew_disj_L).mono_right (hmem_L _ (by simp)))
            hd_Q2
        · exact (Disjoint.mono_left (Set.subset_union_left.trans Set.subset_union_left) hnew_disj_L).mono_right
            (hmem_L P (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hPR)))
    · intro P hP
      rcases List.mem_cons.mp hP with rfl | hPR
      · rw [hM₁e, hM₂e]
        refine Disjoint.union_left (Disjoint.union_right (hpd.1 (φ P₂) (by simp)) ?_) (Disjoint.union_right ?_ hd_12)
        · exact ((Disjoint.mono_left Set.subset_union_right hnew_disj_L).mono_right (hmem_L _ (by simp))).symm
        · exact (Disjoint.mono_left (Set.subset_union_right.trans Set.subset_union_left) hnew_disj_L).mono_right (hmem_L _ (by simp))
      · rw [hM₁e]
        exact Disjoint.union_left (hpd.1 P (List.mem_cons_of_mem _ hPR))
          ((Disjoint.mono_left (Set.subset_union_right.trans Set.subset_union_left) hnew_disj_L).mono_right
            (hmem_L P (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hPR))))
    · intro P hP
      rw [hM₂e]
      exact Disjoint.union_left (hpd.2.1 P hP)
        ((Disjoint.mono_left Set.subset_union_right hnew_disj_L).mono_right
          (hmem_L P (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hP))))
  have hu_full : edgeUnion (Q :: M₁ :: M₂ :: R.map φ) = G.edgeSet := by
    rw [edgeUnion_cons, edgeUnion_cons, edgeUnion_cons, hM₁e, hM₂e]
    have hEq : Q.walk.toSubgraph.edgeSet ∪ ((φ P₁).walk.toSubgraph.edgeSet ∪ w1.toSubgraph.edgeSet ∪
        ((φ P₂).walk.toSubgraph.edgeSet ∪ w2.toSubgraph.edgeSet ∪ edgeUnion (R.map φ))) =
        (Q.walk.toSubgraph.edgeSet ∪ w1.toSubgraph.edgeSet ∪ w2.toSubgraph.edgeSet) ∪
        edgeUnion ((P₁ :: P₂ :: R).map φ) := by
      rw [List.map_cons, List.map_cons, edgeUnion_cons, edgeUnion_cons]; ac_rfl
    rw [hEq, hnew_eq, hunion]
    simp only [↓reduceIte, Bool.false_eq_true, Set.sdiff_empty, Set.union_empty]
    ext e
    simp only [Set.mem_union, Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_ofPred_eq]
    constructor
    · rintro ((rfl | rfl | rfl | rfl | rfl | rfl) | (⟨⟨hG, _⟩, _⟩ | (rfl | rfl)))
      · exact huv
      · exact hu_adj c₁ (by simp)
      · exact hv_adj c₁ (by simp)
      · exact hv_adj c₂ (by simp)
      · exact hv_adj w₃ (by simp)
      · exact he1
      · exact hG
      · exact (hu_adj t₃ (by simp)).symm
      · exact hu_adj c₂ (by simp)
    · intro heG
      by_cases huv_e : u ∈ e ∨ v ∈ e
      · have hmem : e ∈ ({e ∈ G.edgeSet | u ∈ e ∨ v ∈ e} : Set (Sym2 V)) := ⟨heG, huv_e⟩
        rw [huncov] at hmem
        rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact Or.inl (Or.inl rfl)
        · exact Or.inl (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inr (Or.inr rfl))
        · exact Or.inr (Or.inr (Or.inl Sym2.eq_swap))
        · exact Or.inl (Or.inr (Or.inr (Or.inl rfl)))
        · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
        · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
      · by_cases he_e1 : e = s(t₃, c₂)
        · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr he_e1)))))
        · exact Or.inr (Or.inl ⟨⟨heG, huv_e⟩, he_e1⟩)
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

/-- Case 3 of `(1, 1)` `EXT/EXT`: our 3-line Book surgery when `A₁` has endpoints `{t₃', c₂'}` avoiding `c₁'`
and `B₁` has endpoints `{w₃', c₁'}` avoiding `c₂'`! -/
theorem c3_surgery_ext_both_11_case3 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {u v c₁ c₂ t₃ w₃ : V}
    (huv : G.Adj u v) (hdu : G.degree u = 4) (hdv : G.degree v = 4)
    (hNu : G.neighborFinset u = {v, c₁, c₂, t₃})
    (hNv : G.neighborFinset v = {u, c₁, c₂, w₃})
    (htw : t₃ ≠ w₃) (ht₃c₂ : t₃ ≠ c₂) (hc₁w₃ : c₁ ≠ w₃)
    (he1 : G.Adj t₃ c₂) (he2 : G.Adj c₁ w₃)
    {L' : List (PathPiece (bpC3Graph G u v c₁ c₂ t₃ w₃ ht₃c₂ hc₁w₃))}
    (hL' : IsPathListDecomp (bpC3Graph G u v c₁ c₂ t₃ w₃ ht₃c₂ hc₁w₃) L')
    {A₁ B₁ : PathPiece (bpC3Graph G u v c₁ c₂ t₃ w₃ ht₃c₂ hc₁w₃)}
    {R : List (PathPiece (bpC3Graph G u v c₁ c₂ t₃ w₃ ht₃c₂ hc₁w₃))}
    (hperm : L'.Perm (A₁ :: B₁ :: R))
    {t3' w3' c1' c2' : {z : V // z ≠ u ∧ z ≠ v}}
    (ht3v : t3'.1 = t₃) (hw3v : w3'.1 = w₃) (hc1v : c1'.1 = c₁) (hc2v : c2'.1 = c₂)
    (hA1_t3 : t3' = A₁.fst ∨ t3' = A₁.snd)
    (hA1_c2 : c2' = A₁.fst ∨ c2' = A₁.snd)
    (hA1_nc1 : c1' ∉ A₁.walk.support)
    (hB1_w3 : w3' = B₁.fst ∨ w3' = B₁.snd)
    (hB1_c1 : c1' = B₁.fst ∨ c1' = B₁.snd)
    (hB1_nc2 : c2' ∉ B₁.walk.support) :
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
  have hL'_perm : IsPathListDecomp G' (A₁ :: B₁ :: R) :=
    ⟨pairwiseEdgeDisj_of_perm hperm hL'.1, (edgeUnion_of_perm hperm).symm.trans hL'.2⟩
  -- Direct lift `sub₁ = false, sub₂ = false` (all edges of `G'` are in `G \ {u, v}`!)
  obtain ⟨φ, hφ_ends, hφ_supp, hφ_u, hφ_v, hpd, hunion, hend, hend_u, hend_v⟩ :=
    c3_lift_decomp huv hdu hdv hNu hNv htw ht₃c₂ hc₁w₃ false false (fun _ => he1) (fun _ => he2) hL'_perm
  have hA1_t3G : t₃ = (φ A₁).fst ∨ t₃ = (φ A₁).snd := by
    rcases hA1_t3 with h | h <;>
      [exact Or.inl (ht3v.symm.trans ((congrArg Subtype.val h).trans (hφ_ends A₁).1.symm));
       exact Or.inr (ht3v.symm.trans ((congrArg Subtype.val h).trans (hφ_ends A₁).2.symm))]
  have hA1_c2G : c₂ = (φ A₁).fst ∨ c₂ = (φ A₁).snd := by
    rcases hA1_c2 with h | h <;>
      [exact Or.inl (hc2v.symm.trans ((congrArg Subtype.val h).trans (hφ_ends A₁).1.symm));
       exact Or.inr (hc2v.symm.trans ((congrArg Subtype.val h).trans (hφ_ends A₁).2.symm))]
  have hB1_w3G : w₃ = (φ B₁).fst ∨ w₃ = (φ B₁).snd := by
    rcases hB1_w3 with h | h <;>
      [exact Or.inl (hw3v.symm.trans ((congrArg Subtype.val h).trans (hφ_ends B₁).1.symm));
       exact Or.inr (hw3v.symm.trans ((congrArg Subtype.val h).trans (hφ_ends B₁).2.symm))]
  have hB1_c1G : c₁ = (φ B₁).fst ∨ c₁ = (φ B₁).snd := by
    rcases hB1_c1 with h | h <;>
      [exact Or.inl (hc1v.symm.trans ((congrArg Subtype.val h).trans (hφ_ends B₁).1.symm));
       exact Or.inr (hc1v.symm.trans ((congrArg Subtype.val h).trans (hφ_ends B₁).2.symm))]
  have hA1_nc1G : c₁ ∉ (φ A₁).walk.support := by
    intro h; obtain ⟨x, hx, hxv⟩ := (hφ_supp A₁ c₁ huc1.symm hvc1.symm).mp h
    have hEq : x = c1' := Subtype.ext (hxv.trans hc1v.symm)
    exact hA1_nc1 (hEq ▸ hx)
  have hB1_nc2G : c₂ ∉ (φ B₁).walk.support := by
    intro h; obtain ⟨x, hx, hxv⟩ := (hφ_supp B₁ c₂ huc2.symm hvc2.symm).mp h
    have hEq : x = c2' := Subtype.ext (hxv.trans hc2v.symm)
    exact hB1_nc2 (hEq ▸ hx)
  -- Extend `φ A₁` at `t₃` by `wA1 = [t₃ - u]`, then at `c₂` by `wA2 = [c₂ - v - c₁]`!
  let wA1 : G.Walk t₃ u := Walk.cons (hu_adj t₃ (by simp)).symm Walk.nil
  let wA2 : G.Walk c₂ c₁ := Walk.cons (hv_adj c₂ (by simp)).symm (Walk.cons (hv_adj c₁ (by simp)) Walk.nil)
  have hwA1_p : wA1.IsPath := by rw [Walk.isPath_def]; simp [wA1, hut3.symm]
  have hwA2_p : wA2.IsPath := by rw [Walk.isPath_def]; simp [wA2, hvc2.symm, hc12.symm, hvc1]
  have hwA1_e : wA1.toSubgraph.edgeSet = {s(t₃, u)} := by ext e; simp [wA1]
  have hwA2_e : wA2.toSubgraph.edgeSet = {s(c₂, v), s(v, c₁)} := by
    ext e; simp only [wA2, Walk.mem_edges_toSubgraph, Walk.edges_cons, Walk.edges_nil,
      List.mem_cons, List.not_mem_nil, or_false, Set.mem_insert_iff, Set.mem_singleton_iff]
  have hiA1 : ∀ z, z ∈ (φ A₁).walk.support → z ∈ wA1.support → z = t₃ := by
    intro z hzP hzW
    simp only [wA1, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hzW
    rcases hzW with h1 | h2
    · exact h1
    · rw [h2] at hzP; exact absurd ((hφ_u A₁).mp hzP).1 (by simp)
  obtain ⟨M₁a, hM₁ae, hM₁as, hM₁a_ends⟩ := extend_piece_by_walk (φ A₁) hA1_t3G wA1 hwA1_p hut3.symm hiA1
  have hM₁a_c2 : c₂ = M₁a.fst ∨ c₂ = M₁a.snd := by
    have h := hM₁a_ends c₂
    rw [if_pos hA1_c2G, if_neg hc2t3, if_neg huc2.symm] at h
    by_contra hno; rw [if_neg hno] at h; omega
  have hiA2 : ∀ z, z ∈ M₁a.walk.support → z ∈ wA2.support → z = c₂ := by
    intro z hzM hzW
    simp only [wA2, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hzW
    rcases hzW with h1 | h2 | h3
    · exact h1
    · rw [h2] at hzM
      rcases (hM₁as v).mp hzM with hP | hW
      · exact absurd ((hφ_v A₁).mp hP).1 (by simp)
      · simp only [wA1, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hW
        rcases hW with h | h; exact absurd h hvt3; exact absurd h huv_ne.symm
    · rw [h3] at hzM
      rcases (hM₁as c₁).mp hzM with hP | hW
      · exact absurd hP hA1_nc1G
      · simp only [wA1, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hW
        rcases hW with h | h; exact absurd h hc1t3; exact absurd h huc1.symm
  obtain ⟨M₁, hM₁e, _, hM₁_ends⟩ := extend_piece_by_walk M₁a hM₁a_c2 wA2 hwA2_p hc12.symm hiA2
  -- Extend `φ B₁` at `w₃` by `wB1 = [w₃ - v]`, then at `c₁` by `wB2 = [c₁ - u - c₂]`!
  let wB1 : G.Walk w₃ v := Walk.cons (hv_adj w₃ (by simp)).symm Walk.nil
  let wB2 : G.Walk c₁ c₂ := Walk.cons (hu_adj c₁ (by simp)).symm (Walk.cons (hu_adj c₂ (by simp)) Walk.nil)
  have hwB1_p : wB1.IsPath := by rw [Walk.isPath_def]; simp [wB1, hvw3.symm]
  have hwB2_p : wB2.IsPath := by rw [Walk.isPath_def]; simp [wB2, huc1.symm, hc12, huc2]
  have hwB1_e : wB1.toSubgraph.edgeSet = {s(w₃, v)} := by ext e; simp [wB1]
  have hwB2_e : wB2.toSubgraph.edgeSet = {s(c₁, u), s(u, c₂)} := by
    ext e; simp only [wB2, Walk.mem_edges_toSubgraph, Walk.edges_cons, Walk.edges_nil,
      List.mem_cons, List.not_mem_nil, or_false, Set.mem_insert_iff, Set.mem_singleton_iff]
  have hiB1 : ∀ z, z ∈ (φ B₁).walk.support → z ∈ wB1.support → z = w₃ := by
    intro z hzP hzW
    simp only [wB1, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hzW
    rcases hzW with h1 | h2
    · exact h1
    · rw [h2] at hzP; exact absurd ((hφ_v B₁).mp hzP).1 (by simp)
  obtain ⟨M₂a, hM₂ae, hM₂as, hM₂a_ends⟩ := extend_piece_by_walk (φ B₁) hB1_w3G wB1 hwB1_p hvw3.symm hiB1
  have hM₂a_c1 : c₁ = M₂a.fst ∨ c₁ = M₂a.snd := by
    have h := hM₂a_ends c₁
    rw [if_pos hB1_c1G, if_neg hc₁w₃, if_neg hvc1.symm] at h
    by_contra hno; rw [if_neg hno] at h; omega
  have hiB2 : ∀ z, z ∈ M₂a.walk.support → z ∈ wB2.support → z = c₁ := by
    intro z hzM hzW
    simp only [wB2, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hzW
    rcases hzW with h1 | h2 | h3
    · exact h1
    · rw [h2] at hzM
      rcases (hM₂as u).mp hzM with hP | hW
      · exact absurd ((hφ_u B₁).mp hP).1 (by simp)
      · simp only [wB1, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hW
        rcases hW with h | h; exact absurd h huw3; exact absurd h huv_ne
    · rw [h3] at hzM
      rcases (hM₂as c₂).mp hzM with hP | hW
      · exact absurd hP hB1_nc2G
      · simp only [wB1, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hW
        rcases hW with h | h; exact absurd h hc2w3; exact absurd h hvc2.symm
  obtain ⟨M₂, hM₂e, _, hM₂_ends⟩ := extend_piece_by_walk M₂a hM₂a_c1 wB2 hwB2_p hc12 hiB2
  let Q := mkP1 huv
  have hQ_e : Q.walk.toSubgraph.edgeSet = {s(u, v)} := mkP1_edgeSet huv
  have huncov := c3_uncovered_edges huv hdu hdv hNu hNv htw
  have hE7_eq : Q.walk.toSubgraph.edgeSet ∪ (wA1.toSubgraph.edgeSet ∪ wA2.toSubgraph.edgeSet) ∪
      (wB1.toSubgraph.edgeSet ∪ wB2.toSubgraph.edgeSet) = {e ∈ G.edgeSet | u ∈ e ∨ v ∈ e} := by
    rw [hQ_e, hwA1_e, hwA2_e, hwB1_e, hwB2_e, huncov]
    ext e; simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ((rfl | (rfl | (rfl | rfl))) | (rfl | (rfl | rfl))) <;> simp [Sym2.eq_swap]
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> simp [Sym2.eq_swap]
  have hE7_disj_L : Disjoint ({e ∈ G.edgeSet | u ∈ e ∨ v ∈ e} : Set (Sym2 V))
      (edgeUnion ((A₁ :: B₁ :: R).map φ)) := by
    rw [hunion]; simp only [Bool.false_eq_true, ↓reduceIte, Set.sdiff_empty, Set.union_empty]
    rw [Set.disjoint_left]; intro e he1 he2; exact he2.2 he1.2
  have hd_QA : Disjoint Q.walk.toSubgraph.edgeSet (wA1.toSubgraph.edgeSet ∪ wA2.toSubgraph.edgeSet) := by
    rw [hQ_e, hwA1_e, hwA2_e, Set.disjoint_left]
    rintro e rfl (h | (h | h)) <;>
      rcases sym2_eq_iff_or.mp h with ⟨hA, hB⟩ | ⟨hA, hB⟩ <;> ((try subst hA); (try subst hB); contradiction)
  have hd_QB : Disjoint Q.walk.toSubgraph.edgeSet (wB1.toSubgraph.edgeSet ∪ wB2.toSubgraph.edgeSet) := by
    rw [hQ_e, hwB1_e, hwB2_e, Set.disjoint_left]
    rintro e rfl (h | (h | h)) <;>
      rcases sym2_eq_iff_or.mp h with ⟨hA, hB⟩ | ⟨hA, hB⟩ <;> ((try subst hA); (try subst hB); contradiction)
  have hd_AB : Disjoint (wA1.toSubgraph.edgeSet ∪ wA2.toSubgraph.edgeSet)
      (wB1.toSubgraph.edgeSet ∪ wB2.toSubgraph.edgeSet) := by
    rw [hwA1_e, hwA2_e, hwB1_e, hwB2_e, Set.disjoint_left]
    rintro e (rfl | (rfl | rfl)) (h | (h | h)) <;>
      rcases sym2_eq_iff_or.mp h with ⟨hA, hB⟩ | ⟨hA, hB⟩ <;> ((try subst hA); (try subst hB); contradiction)
  have hQ_sub : Q.walk.toSubgraph.edgeSet ⊆ {e ∈ G.edgeSet | u ∈ e ∨ v ∈ e} :=
    hE7_eq ▸ (Set.subset_union_left.trans Set.subset_union_left)
  have hA_sub : wA1.toSubgraph.edgeSet ∪ wA2.toSubgraph.edgeSet ⊆ {e ∈ G.edgeSet | u ∈ e ∨ v ∈ e} :=
    hE7_eq ▸ (Set.subset_union_right.trans Set.subset_union_left)
  have hB_sub : wB1.toSubgraph.edgeSet ∪ wB2.toSubgraph.edgeSet ⊆ {e ∈ G.edgeSet | u ∈ e ∨ v ∈ e} :=
    hE7_eq ▸ Set.subset_union_right
  have hM₁e' : M₁.walk.toSubgraph.edgeSet =
      (φ A₁).walk.toSubgraph.edgeSet ∪ (wA1.toSubgraph.edgeSet ∪ wA2.toSubgraph.edgeSet) := by
    rw [hM₁e, hM₁ae, Set.union_assoc]
  have hM₂e' : M₂.walk.toSubgraph.edgeSet =
      (φ B₁).walk.toSubgraph.edgeSet ∪ (wB1.toSubgraph.edgeSet ∪ wB2.toSubgraph.edgeSet) := by
    rw [hM₂e, hM₂ae, Set.union_assoc]
  rw [List.map_cons, List.map_cons, PairwiseEdgeDisj, List.pairwise_cons, List.pairwise_cons] at hpd
  have hmem_L : ∀ P, P ∈ (A₁ :: B₁ :: R).map φ →
      P.walk.toSubgraph.edgeSet ⊆ edgeUnion ((A₁ :: B₁ :: R).map φ) := fun P hP =>
    Set.subset_iUnion₂ (s := fun P (_ : P ∈ (A₁ :: B₁ :: R).map φ) => P.walk.toSubgraph.edgeSet) P hP
  have hpd_full : PairwiseEdgeDisj (Q :: M₁ :: M₂ :: R.map φ) := by
    rw [PairwiseEdgeDisj, List.pairwise_cons, List.pairwise_cons, List.pairwise_cons]
    refine ⟨?_, ?_, ?_, hpd.2.2⟩
    · intro P hP
      rcases List.mem_cons.mp hP with rfl | hP2
      · rw [hM₁e']
        exact Disjoint.union_right (hE7_disj_L.mono hQ_sub (hmem_L _ (by simp))) hd_QA
      · rcases List.mem_cons.mp hP2 with rfl | hPR
        · rw [hM₂e']
          exact Disjoint.union_right (hE7_disj_L.mono hQ_sub (hmem_L _ (by simp))) hd_QB
        · exact hE7_disj_L.mono hQ_sub (hmem_L P (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hPR)))
    · intro P hP
      rcases List.mem_cons.mp hP with rfl | hPR
      · rw [hM₁e', hM₂e']
        refine Disjoint.union_left (Disjoint.union_right (hpd.1 (φ B₁) (by simp)) ?_) (Disjoint.union_right ?_ hd_AB)
        · exact (hE7_disj_L.mono hB_sub (hmem_L _ (by simp))).symm
        · exact hE7_disj_L.mono hA_sub (hmem_L _ (by simp))
      · rw [hM₁e']
        exact Disjoint.union_left (hpd.1 P (List.mem_cons_of_mem _ hPR))
          (hE7_disj_L.mono hA_sub (hmem_L P (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hPR))))
    · intro P hP
      rw [hM₂e']
      exact Disjoint.union_left (hpd.2.1 P hP)
        (hE7_disj_L.mono hB_sub (hmem_L P (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hP))))
  have hu_full : edgeUnion (Q :: M₁ :: M₂ :: R.map φ) = G.edgeSet := by
    rw [edgeUnion_cons, edgeUnion_cons, edgeUnion_cons, hM₁e', hM₂e']
    have hEq : Q.walk.toSubgraph.edgeSet ∪ ((φ A₁).walk.toSubgraph.edgeSet ∪
        (wA1.toSubgraph.edgeSet ∪ wA2.toSubgraph.edgeSet) ∪
        ((φ B₁).walk.toSubgraph.edgeSet ∪ (wB1.toSubgraph.edgeSet ∪ wB2.toSubgraph.edgeSet) ∪ edgeUnion (R.map φ))) =
        (Q.walk.toSubgraph.edgeSet ∪ (wA1.toSubgraph.edgeSet ∪ wA2.toSubgraph.edgeSet) ∪
          (wB1.toSubgraph.edgeSet ∪ wB2.toSubgraph.edgeSet)) ∪
        edgeUnion ((A₁ :: B₁ :: R).map φ) := by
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
      endCount ((A₁ :: B₁ :: R).map φ) w + (if w = u then 2 else 0) + (if w = v then 2 else 0) := by
    intro w
    rw [List.map_cons, List.map_cons, endCount_cons_eq, endCount_cons_eq, endCount_cons_eq,
      endCount_cons_eq, endCount_cons_eq]
    have h1a := hM₁a_ends w
    have h1b := hM₁_ends w
    have h2a := hM₂a_ends w
    have h2b := hM₂_ends w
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

/-- **Surgery 3C (`c3_surgery_ext_both_11`):**
`G.Adj t₃ c₂`, `G.Adj c₁ w₃`, `G'.degree c₁' ≤ 3`, `G'.degree c₂' ≤ 3`,
clean `L'`, `ec'(t₃') = 2`, `ec'(w₃') = 2` →
`ec_G(u) = 2, ec_G(v) = 2, ec_G(t₃) = 1, ec_G(w₃) = 1`, all others unchanged!
Dispatches Case 1 (`P₁` avoids `c₂'`), Case 2 (symmetric mirror via `bpC3Graph_symm_iso`),
and Case 3 (our 3-line Book surgery when `A₁` ends `{t₃', c₂'}` and `B₁` ends `{w₃', c₁'}`)! -/
theorem c3_surgery_ext_both_11 {V : Type*} [Fintype V] [DecidableEq V]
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
    (ht3_ec2 : endCount L' t3' = 2)
    (hw3_ec2 : endCount L' w3' = 2) :
    ∃ L : List (PathPiece G),
      IsPathListDecomp G L ∧
      endCount L u = 2 ∧ endCount L v = 2 ∧
      (∀ z : {z : V // z ≠ u ∧ z ≠ v},
        endCount L z.1 = if z.1 = t₃ ∨ z.1 = w₃ then 1 else endCount L' z) := by
  let G' := bpC3Graph G u v c₁ c₂ t₃ w₃ ht₃c₂ hc₁w₃
  obtain ⟨huv_ne, huc1, huc2, hut3, huw3, hvc1, hvc2, hvt3, hvw3, hc12, hc1t3, _, hc2t3, hc2w3, _⟩ :=
    c3_six_distinct huv hdu hdv hNu hNv htw
  have hfinish : (∃ L : List (PathPiece G), IsPathListDecomp G L ∧
      endCount L u = 2 ∧ endCount L v = 2 ∧
      ∀ z : {z : V // z ≠ u ∧ z ≠ v},
        endCount L z.1 = if z.1 = t₃ ∨ z.1 = w₃ then endCount L' z - 1 else endCount L' z) →
      ∃ L : List (PathPiece G), IsPathListDecomp G L ∧
        endCount L u = 2 ∧ endCount L v = 2 ∧
        ∀ z : {z : V // z ≠ u ∧ z ≠ v},
          endCount L z.1 = if z.1 = t₃ ∨ z.1 = w₃ then 1 else endCount L' z := by
    rintro ⟨L, hL, hu, hv, hz⟩
    refine ⟨L, hL, hu, hv, fun z => ?_⟩
    rw [hz z]
    by_cases h : z.1 = t₃ ∨ z.1 = w₃
    · rw [if_pos h, if_pos h]
      rcases h with h1 | h2
      · have : z = t3' := Subtype.ext (h1.trans ht3v.symm); rw [this, ht3_ec2]
      · have : z = w3' := Subtype.ext (h2.trans hw3v.symm); rw [this, hw3_ec2]
    · rw [if_neg h, if_neg h]
  apply hfinish
  -- Pull the 2 pieces `A₁, A₂` ending at `t3'`
  obtain ⟨A₁, A₂, RA, hpermA, hA1_t3, hA2_t3⟩ := exists_two_pieces_ending_at (by omega : 2 ≤ endCount L' t3')
  by_cases hA_nc2 : c2' ∉ A₁.walk.support ∨ c2' ∉ A₂.walk.support
  · -- Case 1: one of `A₁, A₂` avoids `c2'`!
    have hex1 : ∃ P₁ R₁, L'.Perm (P₁ :: R₁) ∧ (t3' = P₁.fst ∨ t3' = P₁.snd) ∧ c2' ∉ P₁.walk.support := by
      rcases hA_nc2 with h1 | h2
      · exact ⟨A₁, A₂ :: RA, hpermA, hA1_t3, h1⟩
      · exact ⟨A₂, A₁ :: RA, hpermA.trans (List.Perm.swap A₂ A₁ RA), hA2_t3, h2⟩
    obtain ⟨P₁, R₁, hperm1, hP1_end, hP1_nc2⟩ := hex1
    have hR1_w3 : 1 ≤ endCount R₁ w3' := by
      have h := endCount_of_perm hperm1 w3'
      rw [endCount_cons_eq] at h; split_ifs at h <;> omega
    obtain ⟨P₂, R₂, hperm2, hP2_end⟩ := exists_piece_ending_at hR1_w3
    exact c3_surgery_ext_both_11_case1 huv hdu hdv hNu hNv htw ht₃c₂ hc₁w₃ he1 he2 hcl.1
      (hperm1.trans (hperm2.cons P₁)) ht3v hc2v hw3v hP1_end hP1_nc2 hP2_end
  · -- Both `A₁, A₂` contain `c2'`! By `clean_deg_le_three_pieces_at`, WLOG `A₁` ends at `c2'`!
    push Not at hA_nc2
    have hc2_deg := clean_deg_le_three_pieces_at hcl hdc2
    have hA_c2_end := hc2_deg.2 A₁ A₂ RA hpermA hA_nc2.1 hA_nc2.2
    have hexA : ∃ A₁' A₂' RA', L'.Perm (A₁' :: A₂' :: RA') ∧
        (t3' = A₁'.fst ∨ t3' = A₁'.snd) ∧ (c2' = A₁'.fst ∨ c2' = A₁'.snd) ∧
        (t3' = A₂'.fst ∨ t3' = A₂'.snd) ∧ c2' ∈ A₁'.walk.support ∧ c2' ∈ A₂'.walk.support := by
      rcases hA_c2_end with h1 | h2
      · exact ⟨A₁, A₂, RA, hpermA, hA1_t3, h1, hA2_t3, hA_nc2.1, hA_nc2.2⟩
      · exact ⟨A₂, A₁, RA, hpermA.trans (List.Perm.swap A₂ A₁ RA), hA2_t3, h2, hA1_t3, hA_nc2.2, hA_nc2.1⟩
    obtain ⟨A₁, A₂, RA, hpermA, hA1_t3, hA1_c2, hA2_t3, hA1_mc2, hA2_mc2⟩ := hexA
    -- `A₁` has endpoints `{t3', c2'}` so `A₁` does NOT end at `w3'`!
    have hA1_nw3 : ¬(w3' = A₁.fst ∨ w3' = A₁.snd) := by
      rintro (h | h)
      · rcases hA1_t3 with ht | ht <;> rcases hA1_c2 with hc | hc
        · exact htw (ht3v.symm.trans ((congrArg Subtype.val (ht.trans h.symm)).trans hw3v))
        · exact htw (ht3v.symm.trans ((congrArg Subtype.val (ht.trans h.symm)).trans hw3v))
        · exact hc2w3 (hc2v.symm.trans ((congrArg Subtype.val (hc.trans h.symm)).trans hw3v))
        · exact ht₃c₂ (ht3v.symm.trans ((congrArg Subtype.val (ht.trans hc.symm)).trans hc2v))
      · rcases hA1_t3 with ht | ht <;> rcases hA1_c2 with hc | hc
        · exact ht₃c₂ (ht3v.symm.trans ((congrArg Subtype.val (ht.trans hc.symm)).trans hc2v))
        · exact hc2w3 (hc2v.symm.trans ((congrArg Subtype.val (hc.trans h.symm)).trans hw3v))
        · exact htw (ht3v.symm.trans ((congrArg Subtype.val (ht.trans h.symm)).trans hw3v))
        · exact htw (ht3v.symm.trans ((congrArg Subtype.val (ht.trans h.symm)).trans hw3v))
    have hrest_w3 : 2 ≤ endCount (A₂ :: RA) w3' := by
      have h := endCount_of_perm hpermA w3'
      rw [endCount_cons_eq, if_neg hA1_nw3] at h; omega
    obtain ⟨B₁, B₂, RB, hpermB, hB1_w3, hB2_w3⟩ := exists_two_pieces_ending_at hrest_w3
    by_cases hB_nc1 : c1' ∉ B₁.walk.support ∨ c1' ∉ B₂.walk.support
    · -- Case 2: one of `B₁, B₂` avoids `c1'` → mirror via `bpC3Graph_symm_iso`!
      have hex2 : ∃ P₂ R₂, (A₂ :: RA).Perm (P₂ :: R₂) ∧ (w3' = P₂.fst ∨ w3' = P₂.snd) ∧ c1' ∉ P₂.walk.support := by
        rcases hB_nc1 with h1 | h2
        · exact ⟨B₁, B₂ :: RB, hpermB, hB1_w3, h1⟩
        · exact ⟨B₂, B₁ :: RB, hpermB.trans (List.Perm.swap B₂ B₁ RB), hB2_w3, h2⟩
      obtain ⟨P₂, R₂, hperm2, hP2_end, hP2_nc1⟩ := hex2
      have hperm12 : L'.Perm (P₂ :: A₁ :: R₂) :=
        (hpermA.trans (hperm2.cons A₁)).trans (List.Perm.swap P₂ A₁ R₂)
      let e := bpC3Graph_symm_iso (G := G) (u := u) (v := v) ht₃c₂ hc₁w₃
      classical
      obtain ⟨hL'_swap, hend_swap⟩ := iso_map_decomp e hcl.1
      have hperm_swap : (L'.map (iso_map_piece e)).Perm
          (iso_map_piece e P₂ :: iso_map_piece e A₁ :: R₂.map (iso_map_piece e)) :=
        hperm12.map (iso_map_piece e)
      have hNu_s : G.neighborFinset v = {u, c₂, c₁, w₃} := by
        rw [hNv]; ext z; simp only [Finset.mem_insert, Finset.mem_singleton]
        constructor <;> (rintro (rfl | rfl | rfl | rfl) <;> simp)
      have hNv_s : G.neighborFinset u = {v, c₂, c₁, t₃} := by
        rw [hNu]; ext z; simp only [Finset.mem_insert, Finset.mem_singleton]
        constructor <;> (rintro (rfl | rfl | rfl | rfl) <;> simp)
      have hP2_end_s : e w3' = (iso_map_piece e P₂).fst ∨ e w3' = (iso_map_piece e P₂).snd := by
        rcases hP2_end with h | h <;> [exact Or.inl (congrArg e h); exact Or.inr (congrArg e h)]
      have hP2_nc1_s : e c1' ∉ (iso_map_piece e P₂).walk.support := by
        intro h; exact hP2_nc1 (by simpa [e] using (iso_map_piece_support e P₂ (e c1')).mp h)
      have hA1_end_s : e t3' = (iso_map_piece e A₁).fst ∨ e t3' = (iso_map_piece e A₁).snd := by
        rcases hA1_t3 with h | h <;> [exact Or.inl (congrArg e h); exact Or.inr (congrArg e h)]
      obtain ⟨L, hL, hv_ec, hu_ec, hz_ec⟩ :=
        c3_surgery_ext_both_11_case1 huv.symm hdv hdu hNu_s hNv_s htw.symm hc₁w₃.symm ht₃c₂.symm
          he2.symm he1.symm hL'_swap hperm_swap hw3v hc1v ht3v hP2_end_s hP2_nc1_s hA1_end_s
      refine ⟨L, hL, hu_ec, hv_ec, fun z => ?_⟩
      have h := hz_ec (e z)
      rw [hend_swap z] at h
      simpa [e, bpC3Graph_symm_iso, or_comm] using h
    · -- Case 3: Both `B₁, B₂` contain `c1'`! WLOG `B₁` ends at `c1'`, then `c1' ∉ A₁` and `c2' ∉ B₁`!
      push Not at hB_nc1
      have hc1_deg := clean_deg_le_three_pieces_at hcl hdc1
      have hperm_ABB : L'.Perm (A₁ :: B₁ :: B₂ :: RB) := hpermA.trans (hpermB.cons A₁)
      have hperm_BB : L'.Perm (B₁ :: B₂ :: A₁ :: RB) :=
        hperm_ABB.trans ((List.Perm.swap B₁ A₁ (B₂ :: RB)).trans ((List.Perm.swap B₂ A₁ RB).cons B₁))
      have hB_c1_end := hc1_deg.2 B₁ B₂ (A₁ :: RB) hperm_BB hB_nc1.1 hB_nc1.2
      have hexB : ∃ B₁' B₂' RB', (A₂ :: RA).Perm (B₁' :: B₂' :: RB') ∧
          (w3' = B₁'.fst ∨ w3' = B₁'.snd) ∧ (c1' = B₁'.fst ∨ c1' = B₁'.snd) ∧
          c1' ∈ B₁'.walk.support ∧ c1' ∈ B₂'.walk.support := by
        rcases hB_c1_end with h1 | h2
        · exact ⟨B₁, B₂, RB, hpermB, hB1_w3, h1, hB_nc1.1, hB_nc1.2⟩
        · exact ⟨B₂, B₁, RB, hpermB.trans (List.Perm.swap B₂ B₁ RB), hB2_w3, h2, hB_nc1.2, hB_nc1.1⟩
      obtain ⟨B₁, B₂, RB, hpermB, hB1_w3, hB1_c1, hB1_mc1, hB2_mc1⟩ := hexB
      have hperm_full : L'.Perm (A₁ :: B₁ :: B₂ :: RB) := hpermA.trans (hpermB.cons A₁)
      have hA1_nc1 : c1' ∉ A₁.walk.support := fun hmem =>
        hc1_deg.1 A₁ B₁ B₂ RB hperm_full hmem hB1_mc1 hB2_mc1
      have hB1_ne_A2 : B₁ ≠ A₂ := by
        rintro rfl
        rcases hA2_t3 with ht | ht <;> rcases hB1_w3 with hw | hw <;> rcases hB1_c1 with hc | hc
        · exact htw (ht3v.symm.trans ((congrArg Subtype.val (ht.trans hw.symm)).trans hw3v))
        · exact htw (ht3v.symm.trans ((congrArg Subtype.val (ht.trans hw.symm)).trans hw3v))
        · exact hc1t3 (hc1v.symm.trans ((congrArg Subtype.val (hc.trans ht.symm)).trans ht3v))
        · exact hc₁w₃ (hc1v.symm.trans ((congrArg Subtype.val (hc.trans hw.symm)).trans hw3v))
        · exact hc₁w₃ (hc1v.symm.trans ((congrArg Subtype.val (hc.trans hw.symm)).trans hw3v))
        · exact hc1t3 (hc1v.symm.trans ((congrArg Subtype.val (hc.trans ht.symm)).trans ht3v))
        · exact htw (ht3v.symm.trans ((congrArg Subtype.val (ht.trans hw.symm)).trans hw3v))
        · exact htw (ht3v.symm.trans ((congrArg Subtype.val (ht.trans hw.symm)).trans hw3v))
      have hA2_mem : A₂ ∈ B₂ :: RB := by
        have hmem : A₂ ∈ B₁ :: B₂ :: RB := hpermB.subset (by simp)
        rcases List.mem_cons.mp hmem with h | h
        · exact absurd h.symm hB1_ne_A2
        · exact h
      obtain ⟨RC, hpermC⟩ := list_mem_perm_cons hA2_mem
      have hperm_ABA2 : L'.Perm (A₁ :: B₁ :: A₂ :: RC) :=
        hperm_full.trans ((hpermC.cons B₁).cons A₁)
      have hB1_nc2 : c2' ∉ B₁.walk.support := fun hmem =>
        hc2_deg.1 A₁ B₁ A₂ RC hperm_ABA2 hA1_mc2 hmem hA2_mc2
      exact c3_surgery_ext_both_11_case3 huv hdu hdv hNu hNv htw ht₃c₂ hc₁w₃ he1 he2 hcl.1
        hperm_full ht3v hw3v hc1v hc2v hA1_t3 hA1_c2 hA1_nc1 hB1_w3 hB1_c1 hB1_nc2

end Erdos583.C1HCC3
