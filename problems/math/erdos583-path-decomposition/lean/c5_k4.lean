import C5BlockExt

/-!
# Erdős Problem 583 — `PTree` for All 2-Connected Graphs on 4 Vertices & `k ≥ 5` Reduction (Coworker 5)

Proves (zero `sorry`, zero warnings, standard axioms only):
1. `two_le_degree_of_isTwoConnected`: Every vertex of a 2-connected graph has degree `≥ 2`.
2. `pTree_of_card_four`: Every 2-connected graph `B : SimpleGraph (Fin 4)` satisfies `PTree B`
   (by classifying into `K₄`, `K₄ - e`, and `C₄` via missing-edge matching).
3. `erdos_583_of_pTree_twoConnected_ge_five`: Upgrades `erdos_583_of_pTree_twoConnected_two_even`
   so that conditional on `Lovasz1968`, ALL of `Erdos583.erdos_583` reduces to `PTree B` ONLY
   for 2-connected graphs `B : SimpleGraph (Fin k)` with **`5 ≤ k`** and **`2 ≤ n_even B`**!
-/

set_option linter.style.moduleDocstring false

open SimpleGraph Erdos583.C6Api Erdos583.C6Lovasz Erdos583.C5BlockReduction Erdos583.C5BlockExt

namespace Erdos583.C5K4

/-! ## 1. Minimum Degree ≥ 2 in 2-Connected Graphs -/

lemma two_le_degree_of_isTwoConnected {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (h2c : IsTwoConnected G) (a : V) :
    2 ≤ G.degree a := by
  rw [← G.card_neighborFinset_eq_degree]
  by_contra hlt
  push Not at hlt
  by_cases h0 : (G.neighborFinset a).card = 0
  · have h1 : 1 < Fintype.card V := by have := h2c.1; omega
    obtain ⟨u, hua⟩ := Fintype.exists_ne_of_one_lt_card h1 a
    obtain ⟨w⟩ := h2c.2.1 a u
    cases w with
    | nil => exact hua rfl
    | @cons _ b _ hadj _ =>
      have := Finset.card_pos.mpr ⟨b, (mem_neighborFinset G a b).mpr hadj⟩
      omega
  · have h1 : (G.neighborFinset a).card = 1 := by omega
    obtain ⟨b, hb_eq⟩ := Finset.card_eq_one.mp h1
    have hba : b ≠ a :=
      ((mem_neighborFinset G a b).mp (by rw [hb_eq]; exact Finset.mem_singleton_self b)).ne.symm
    have hc_card : 1 ≤ (Finset.univ \ ({a, b} : Finset V)).card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Finset.card_pair hba.symm]
      have := h2c.1; omega
    obtain ⟨c, hc⟩ := Finset.card_pos.mp (by omega : 0 < (Finset.univ \ ({a, b} : Finset V)).card)
    simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
      true_and, not_or] at hc
    obtain ⟨w⟩ := h2c.2.2 b ⟨a, hba.symm⟩ ⟨c, hc.2⟩
    cases w with
    | nil => exact hc.1 rfl
    | @cons _ d _ hadj _ =>
      have hd_nbr : d.1 ∈ G.neighborFinset a := (mem_neighborFinset G a d.1).mpr hadj
      rw [hb_eq, Finset.mem_singleton] at hd_nbr
      exact d.2 hd_nbr

/-! ## 2. Tiny Walk & Edge-Set Constructors on `Fin 4` -/

private def mkEdge {G : SimpleGraph (Fin 4)} {u v : Fin 4} (h : G.Adj u v) : PathPiece G :=
  ⟨u, v, Walk.cons h Walk.nil, Walk.IsPath.cons Walk.IsPath.nil (by simp [h.ne]), h.ne⟩

private def mkP2 {G : SimpleGraph (Fin 4)} {u v w : Fin 4}
    (h1 : G.Adj u v) (h2 : G.Adj v w) (huw : u ≠ w) : PathPiece G :=
  ⟨u, w, Walk.cons h1 (Walk.cons h2 Walk.nil),
    Walk.IsPath.cons (Walk.IsPath.cons Walk.IsPath.nil (by simp [h2.ne]))
      (by simp [h1.ne, huw]), huw⟩

private def mkP3 {G : SimpleGraph (Fin 4)} {a b c d : Fin 4}
    (h1 : G.Adj a b) (h2 : G.Adj b c) (h3 : G.Adj c d)
    (hac : a ≠ c) (had : a ≠ d) (hbd : b ≠ d) : PathPiece G :=
  ⟨a, d, Walk.cons h1 (Walk.cons h2 (Walk.cons h3 Walk.nil)),
    Walk.IsPath.cons
      (Walk.IsPath.cons (Walk.IsPath.cons Walk.IsPath.nil (by simp [h3.ne]))
        (by simp [h2.ne, hbd]))
      (by simp [h1.ne, hac, had]), had⟩

private lemma pair_disj_of_edges {G : SimpleGraph (Fin 4)} {P Q : PathPiece G}
    (h : ∀ e ∈ P.walk.edges, e ∉ Q.walk.edges) :
    Disjoint P.walk.toSubgraph.edgeSet Q.walk.toSubgraph.edgeSet := by
  rw [Set.disjoint_left]
  intro e he1 he2
  rw [Walk.mem_edges_toSubgraph] at he1 he2
  exact h e he1 he2

private lemma edgeUnion_eq_of_iff {G : SimpleGraph (Fin 4)} [DecidableRel G.Adj]
    {L : List (PathPiece G)}
    (h : ∀ a b : Fin 4, (∃ P ∈ L, s(a, b) ∈ P.walk.edges) ↔ G.Adj a b) :
    edgeUnion L = G.edgeSet := by
  ext e
  induction e using Sym2.ind with | _ a b =>
  simp only [edgeUnion, Set.mem_iUnion, exists_prop, Walk.mem_edges_toSubgraph, SimpleGraph.mem_edgeSet]
  exact h a b

private lemma sum_erase_fin4_0 (f : Fin 4 → ℕ) :
    ∑ v ∈ Finset.univ.erase (0 : Fin 4), f v = f 1 + f 2 + f 3 := by
  have h : Finset.univ.erase (0 : Fin 4) = {1, 2, 3} := by decide
  rw [h]; simp [add_assoc]

private lemma sum_erase_fin4_1 (f : Fin 4 → ℕ) :
    ∑ v ∈ Finset.univ.erase (1 : Fin 4), f v = f 0 + f 2 + f 3 := by
  have h : Finset.univ.erase (1 : Fin 4) = {0, 2, 3} := by decide
  rw [h]; simp [add_assoc]

private lemma sum_erase_fin4_2 (f : Fin 4 → ℕ) :
    ∑ v ∈ Finset.univ.erase (2 : Fin 4), f v = f 0 + f 1 + f 3 := by
  have h : Finset.univ.erase (2 : Fin 4) = {0, 1, 3} := by decide
  rw [h]; simp [add_assoc]

private lemma sum_erase_fin4_3 (f : Fin 4 → ℕ) :
    ∑ v ∈ Finset.univ.erase (3 : Fin 4), f v = f 0 + f 1 + f 2 := by
  have h : Finset.univ.erase (3 : Fin 4) = {0, 1, 2} := by decide
  rw [h]; simp [add_assoc]

/-! ## 3. Canonical Graphs `K₄ - e` and `C₄` on `Fin 4` -/

/-- `K₄ - e` on `Fin 4`: 4-cycle `0-1-2-3-0` plus chord `1-3` (missing edge `{0, 2}`). -/
def K4mE : SimpleGraph (Fin 4) where
  Adj a b := a ≠ b ∧ ¬ ((a = 0 ∧ b = 2) ∨ (a = 2 ∧ b = 0))
  symm := ⟨fun _ _ ⟨hne, h⟩ => ⟨hne.symm, by tauto⟩⟩
  loopless := ⟨fun _ ⟨h, _⟩ => h rfl⟩

instance : DecidableRel K4mE.Adj := fun a b =>
  show Decidable (a ≠ b ∧ ¬ ((a = 0 ∧ b = 2) ∨ (a = 2 ∧ b = 0))) from inferInstance

/-- `C₄` on `Fin 4`: 4-cycle `0-1-2-3-0` (missing edges `{0, 2}` and `{1, 3}`). -/
def C4 : SimpleGraph (Fin 4) where
  Adj a b :=
    (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) ∨
    (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1) ∨
    (a = 2 ∧ b = 3) ∨ (a = 3 ∧ b = 2) ∨
    (a = 3 ∧ b = 0) ∨ (a = 0 ∧ b = 3)
  symm := ⟨fun _ _ h => by tauto⟩
  loopless := ⟨fun a => by fin_cases a <;> decide⟩

instance : DecidableRel C4.Adj := fun a b =>
  show Decidable ((a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) ∨
    (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1) ∨
    (a = 2 ∧ b = 3) ∨ (a = 3 ∧ b = 2) ∨
    (a = 3 ∧ b = 0) ∨ (a = 0 ∧ b = 3)) from inferInstance

lemma pTree_K4mE : PTree K4mE := by
  -- 3 explicit path decompositions of K4mE:
  -- L0 = [3-0-1-2, 1-3-2]     -> endCount = (0, 1, 2, 1)
  -- L2 = [3-2-1-0, 1-3-0]     -> endCount = (2, 1, 0, 1)
  -- L02 = [3-0, 0-1-2, 1-3-2] -> endCount = (2, 1, 2, 1)
  let L0 : List (PathPiece K4mE) :=
    [mkP3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
       (a := 3) (b := 0) (c := 1) (d := 2),
     mkP2 (by decide) (by decide) (by decide) (u := 1) (v := 3) (w := 2)]
  let L2 : List (PathPiece K4mE) :=
    [mkP3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
       (a := 3) (b := 2) (c := 1) (d := 0),
     mkP2 (by decide) (by decide) (by decide) (u := 1) (v := 3) (w := 0)]
  let L02 : List (PathPiece K4mE) :=
    [mkEdge (by decide) (u := 3) (v := 0),
     mkP2 (by decide) (by decide) (by decide) (u := 0) (v := 1) (w := 2),
     mkP2 (by decide) (by decide) (by decide) (u := 1) (v := 3) (w := 2)]
  have hdec0 : IsPathListDecomp K4mE L0 := by
    refine ⟨List.pairwise_pair.mpr (pair_disj_of_edges (by decide)),
      edgeUnion_eq_of_iff (fun a b => ?_)⟩
    fin_cases a <;> fin_cases b <;> decide
  have hdec2 : IsPathListDecomp K4mE L2 := by
    refine ⟨List.pairwise_pair.mpr (pair_disj_of_edges (by decide)),
      edgeUnion_eq_of_iff (fun a b => ?_)⟩
    fin_cases a <;> fin_cases b <;> decide
  have hdec02 : IsPathListDecomp K4mE L02 := by
    refine ⟨?_, edgeUnion_eq_of_iff (fun a b => ?_)⟩
    · rw [PairwiseEdgeDisj]
      refine List.pairwise_cons.mpr ⟨?_, List.pairwise_pair.mpr (pair_disj_of_edges (by decide))⟩
      intro Q hQ
      rcases List.mem_cons.mp hQ with rfl | hQ'
      · exact pair_disj_of_edges (by decide)
      · rw [List.mem_singleton.mp hQ']; exact pair_disj_of_edges (by decide)
    · fin_cases a <;> fin_cases b <;> decide
  have he0 : endCount L0 0 = 0 ∧ endCount L0 1 = 1 ∧ endCount L0 2 = 2 ∧ endCount L0 3 = 1 := by
    decide
  have he2 : endCount L2 0 = 2 ∧ endCount L2 1 = 1 ∧ endCount L2 2 = 0 ∧ endCount L2 3 = 1 := by
    decide
  have he02 : endCount L02 0 = 2 ∧ endCount L02 1 = 1 ∧ endCount L02 2 = 2 ∧ endCount L02 3 = 1 := by
    decide
  intro y t ht
  have hy_cases : y = 0 ∨ y = 1 ∨ y = 2 ∨ y = 3 := by fin_cases y <;> decide
  rcases hy_cases with rfl | rfl | rfl | rfl
  · -- y = 0
    have ht1 : t 1 ≤ 2 := ht 1 (by decide)
    have ht2 : t 2 ≤ 2 := ht 2 (by decide)
    have ht3 : t 3 ≤ 2 := ht 3 (by decide)
    by_cases h2 : t 2 = 2
    · refine ⟨L0, hdec0, ?_, ?_⟩ <;>
      · simp only [sum_erase_fin4_0, he0, h2, Fintype.card_fin]; unfold Nat.dist; omega
    · refine ⟨L2, hdec2, ?_, ?_⟩ <;>
      · simp only [sum_erase_fin4_0, he2, Fintype.card_fin]; unfold Nat.dist; omega
  · -- y = 1
    have ht0 : t 0 ≤ 2 := ht 0 (by decide)
    have ht2 : t 2 ≤ 2 := ht 2 (by decide)
    have ht3 : t 3 ≤ 2 := ht 3 (by decide)
    by_cases h02 : t 0 = 2 ∧ t 2 = 2
    · refine ⟨L02, hdec02, ?_, ?_⟩ <;>
      · simp only [sum_erase_fin4_1, he02, h02.1, h02.2, Fintype.card_fin]; unfold Nat.dist; omega
    · by_cases hle : t 0 ≤ t 2
      · refine ⟨L0, hdec0, ?_, ?_⟩ <;>
        · simp only [sum_erase_fin4_1, he0, Fintype.card_fin]; unfold Nat.dist; omega
      · refine ⟨L2, hdec2, ?_, ?_⟩ <;>
        · simp only [sum_erase_fin4_1, he2, Fintype.card_fin]; unfold Nat.dist; omega
  · -- y = 2
    have ht0 : t 0 ≤ 2 := ht 0 (by decide)
    have ht1 : t 1 ≤ 2 := ht 1 (by decide)
    have ht3 : t 3 ≤ 2 := ht 3 (by decide)
    by_cases h0 : t 0 = 2
    · refine ⟨L2, hdec2, ?_, ?_⟩ <;>
      · simp only [sum_erase_fin4_2, he2, h0, Fintype.card_fin]; unfold Nat.dist; omega
    · refine ⟨L0, hdec0, ?_, ?_⟩ <;>
      · simp only [sum_erase_fin4_2, he0, Fintype.card_fin]; unfold Nat.dist; omega
  · -- y = 3
    have ht0 : t 0 ≤ 2 := ht 0 (by decide)
    have ht1 : t 1 ≤ 2 := ht 1 (by decide)
    have ht2 : t 2 ≤ 2 := ht 2 (by decide)
    by_cases h02 : t 0 = 2 ∧ t 2 = 2
    · refine ⟨L02, hdec02, ?_, ?_⟩ <;>
      · simp only [sum_erase_fin4_3, he02, h02.1, h02.2, Fintype.card_fin]; unfold Nat.dist; omega
    · by_cases hle : t 0 ≤ t 2
      · refine ⟨L0, hdec0, ?_, ?_⟩ <;>
        · simp only [sum_erase_fin4_3, he0, Fintype.card_fin]; unfold Nat.dist; omega
      · refine ⟨L2, hdec2, ?_, ?_⟩ <;>
        · simp only [sum_erase_fin4_3, he2, Fintype.card_fin]; unfold Nat.dist; omega

/-- Cyclic shift automorphism `x ↦ x + y` of `C₄`. -/
def C4Rot (y : Fin 4) : C4 ≃g C4 where
  toFun x := x + y
  invFun x := x - y
  left_inv x := add_sub_cancel_right x y
  right_inv x := sub_add_cancel x y
  map_rel_iff' := by
    intro a b
    fin_cases y <;> fin_cases a <;> fin_cases b <;> decide

lemma pTree_C4 : PTree C4 := by
  -- Prove y = 0 first via 7 explicit path decompositions of C4, then rotate by C4Rot y!
  have hzero : ∀ (t : Fin 4 → ℕ), (∀ v, v ≠ 0 → t v ≤ 2) →
      ∃ L : List (PathPiece C4),
        IsPathListDecomp C4 L ∧
        (∑ v ∈ Finset.univ.erase (0 : Fin 4), Nat.dist (endCount L v) (t v)) + 1 ≤
          Fintype.card (Fin 4) ∧
        endCount L 0 + (∑ v ∈ Finset.univ.erase (0 : Fin 4), Nat.dist (endCount L v) (t v)) ≤
          Fintype.card (Fin 4) + 1 := by
    -- 7 decompositions covering all 7 nonempty endpoint subsets of {1, 2, 3} with e_0 = 2:
    let L1 : List (PathPiece C4) :=
      [mkEdge (by decide) (u := 0) (v := 1),
       mkP3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
         (a := 0) (b := 3) (c := 2) (d := 1)]
    let L2 : List (PathPiece C4) :=
      [mkP2 (by decide) (by decide) (by decide) (u := 0) (v := 1) (w := 2),
       mkP2 (by decide) (by decide) (by decide) (u := 0) (v := 3) (w := 2)]
    let L3 : List (PathPiece C4) :=
      [mkEdge (by decide) (u := 0) (v := 3),
       mkP3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
         (a := 0) (b := 1) (c := 2) (d := 3)]
    let L12 : List (PathPiece C4) :=
      [mkEdge (by decide) (u := 0) (v := 1),
       mkEdge (by decide) (u := 1) (v := 2),
       mkP2 (by decide) (by decide) (by decide) (u := 2) (v := 3) (w := 0)]
    let L13 : List (PathPiece C4) :=
      [mkEdge (by decide) (u := 0) (v := 1),
       mkP2 (by decide) (by decide) (by decide) (u := 1) (v := 2) (w := 3),
       mkEdge (by decide) (u := 3) (v := 0)]
    let L23 : List (PathPiece C4) :=
      [mkP2 (by decide) (by decide) (by decide) (u := 0) (v := 1) (w := 2),
       mkEdge (by decide) (u := 2) (v := 3),
       mkEdge (by decide) (u := 3) (v := 0)]
    let L123 : List (PathPiece C4) :=
      [mkEdge (by decide) (u := 0) (v := 1),
       mkEdge (by decide) (u := 1) (v := 2),
       mkEdge (by decide) (u := 2) (v := 3),
       mkEdge (by decide) (u := 3) (v := 0)]
    have hpd3 : ∀ {A B C : PathPiece C4},
        (∀ e ∈ A.walk.edges, e ∉ B.walk.edges) →
        (∀ e ∈ A.walk.edges, e ∉ C.walk.edges) →
        (∀ e ∈ B.walk.edges, e ∉ C.walk.edges) →
        PairwiseEdgeDisj [A, B, C] := by
      intro A B C hAB hAC hBC
      rw [PairwiseEdgeDisj]
      refine List.pairwise_cons.mpr ⟨?_, List.pairwise_pair.mpr (pair_disj_of_edges hBC)⟩
      intro Q hQ
      rcases List.mem_cons.mp hQ with rfl | hQ'
      · exact pair_disj_of_edges hAB
      · rw [List.mem_singleton.mp hQ']; exact pair_disj_of_edges hAC
    have hd1 : IsPathListDecomp C4 L1 :=
      ⟨List.pairwise_pair.mpr (pair_disj_of_edges (by decide)),
        edgeUnion_eq_of_iff (fun a b => by fin_cases a <;> fin_cases b <;> decide)⟩
    have hd2 : IsPathListDecomp C4 L2 :=
      ⟨List.pairwise_pair.mpr (pair_disj_of_edges (by decide)),
        edgeUnion_eq_of_iff (fun a b => by fin_cases a <;> fin_cases b <;> decide)⟩
    have hd3 : IsPathListDecomp C4 L3 :=
      ⟨List.pairwise_pair.mpr (pair_disj_of_edges (by decide)),
        edgeUnion_eq_of_iff (fun a b => by fin_cases a <;> fin_cases b <;> decide)⟩
    have hd12 : IsPathListDecomp C4 L12 :=
      ⟨hpd3 (by decide) (by decide) (by decide),
        edgeUnion_eq_of_iff (fun a b => by fin_cases a <;> fin_cases b <;> decide)⟩
    have hd13 : IsPathListDecomp C4 L13 :=
      ⟨hpd3 (by decide) (by decide) (by decide),
        edgeUnion_eq_of_iff (fun a b => by fin_cases a <;> fin_cases b <;> decide)⟩
    have hd23 : IsPathListDecomp C4 L23 :=
      ⟨hpd3 (by decide) (by decide) (by decide),
        edgeUnion_eq_of_iff (fun a b => by fin_cases a <;> fin_cases b <;> decide)⟩
    have hd123 : IsPathListDecomp C4 L123 := by
      refine ⟨?_, edgeUnion_eq_of_iff (fun a b => by fin_cases a <;> fin_cases b <;> decide)⟩
      rw [PairwiseEdgeDisj]
      refine List.pairwise_cons.mpr ⟨?_, hpd3 (by decide) (by decide) (by decide)⟩
      intro Q hQ
      rcases List.mem_cons.mp hQ with rfl | hQ'
      · exact pair_disj_of_edges (by decide)
      · rcases List.mem_cons.mp hQ' with rfl | hQ''
        · exact pair_disj_of_edges (by decide)
        · rw [List.mem_singleton.mp hQ'']; exact pair_disj_of_edges (by decide)
    have he1 : endCount L1 0 = 2 ∧ endCount L1 1 = 2 ∧ endCount L1 2 = 0 ∧ endCount L1 3 = 0 := by decide
    have he2 : endCount L2 0 = 2 ∧ endCount L2 1 = 0 ∧ endCount L2 2 = 2 ∧ endCount L2 3 = 0 := by decide
    have he3 : endCount L3 0 = 2 ∧ endCount L3 1 = 0 ∧ endCount L3 2 = 0 ∧ endCount L3 3 = 2 := by decide
    have he12 : endCount L12 0 = 2 ∧ endCount L12 1 = 2 ∧ endCount L12 2 = 2 ∧ endCount L12 3 = 0 := by decide
    have he13 : endCount L13 0 = 2 ∧ endCount L13 1 = 2 ∧ endCount L13 2 = 0 ∧ endCount L13 3 = 2 := by decide
    have he23 : endCount L23 0 = 2 ∧ endCount L23 1 = 0 ∧ endCount L23 2 = 2 ∧ endCount L23 3 = 2 := by decide
    have he123 : endCount L123 0 = 2 ∧ endCount L123 1 = 2 ∧ endCount L123 2 = 2 ∧ endCount L123 3 = 2 := by decide
    intro t ht
    have ht1 : t 1 ≤ 2 := ht 1 (by decide)
    have ht2 : t 2 ≤ 2 := ht 2 (by decide)
    have ht3 : t 3 ≤ 2 := ht 3 (by decide)
    by_cases h1 : t 1 = 2 <;> by_cases h2 : t 2 = 2 <;> by_cases h3 : t 3 = 2
    · refine ⟨L123, hd123, ?_, ?_⟩ <;> (simp only [sum_erase_fin4_0, he123, h1, h2, h3, Fintype.card_fin]; unfold Nat.dist; omega)
    · refine ⟨L12, hd12, ?_, ?_⟩ <;> (simp only [sum_erase_fin4_0, he12, h1, h2, Fintype.card_fin]; unfold Nat.dist; omega)
    · refine ⟨L13, hd13, ?_, ?_⟩ <;> (simp only [sum_erase_fin4_0, he13, h1, h3, Fintype.card_fin]; unfold Nat.dist; omega)
    · refine ⟨L1, hd1, ?_, ?_⟩ <;> (simp only [sum_erase_fin4_0, he1, h1, Fintype.card_fin]; unfold Nat.dist; omega)
    · refine ⟨L23, hd23, ?_, ?_⟩ <;> (simp only [sum_erase_fin4_0, he23, h2, h3, Fintype.card_fin]; unfold Nat.dist; omega)
    · refine ⟨L2, hd2, ?_, ?_⟩ <;> (simp only [sum_erase_fin4_0, he2, h2, Fintype.card_fin]; unfold Nat.dist; omega)
    · refine ⟨L3, hd3, ?_, ?_⟩ <;> (simp only [sum_erase_fin4_0, he3, h3, Fintype.card_fin]; unfold Nat.dist; omega)
    · -- All t 1, t 2, t 3 ≤ 1: pick L1 if t 1 = 1 or all 0, L2 if t 2 = 1, L3 if t 3 = 1!
      by_cases k2 : t 2 = 1
      · refine ⟨L2, hd2, ?_, ?_⟩ <;> (simp only [sum_erase_fin4_0, he2, k2, Fintype.card_fin]; unfold Nat.dist; omega)
      · by_cases k3 : t 3 = 1
        · refine ⟨L3, hd3, ?_, ?_⟩ <;> (simp only [sum_erase_fin4_0, he3, k3, Fintype.card_fin]; unfold Nat.dist; omega)
        · refine ⟨L1, hd1, ?_, ?_⟩ <;> (simp only [sum_erase_fin4_0, he1, Fintype.card_fin]; unfold Nat.dist; omega)
  -- Rotate any root y : Fin 4 to 0 using C4Rot y!
  intro y t ht
  let e := C4Rot y
  let t0 : Fin 4 → ℕ := fun x => t (e x)
  have ht0 : ∀ v, v ≠ 0 → t0 v ≤ 2 := by
    intro v hv
    apply ht (e v)
    intro heq
    apply hv
    have : e v = e 0 := by simpa [e, C4Rot] using heq
    exact e.injective this
  obtain ⟨L0, hdec0, hsum0, htot0⟩ := hzero t0 ht0
  let L := L0.map (PathPiece.map e.toHom e.injective)
  have hend_eq : ∀ v : Fin 4, endCount L v = endCount L0 (e.symm v) := by
    intro v
    have h := endCount_map_apply e.toHom e.injective L0 (e.symm v)
    simpa [L] using h
  have hsum_eq : (∑ v ∈ Finset.univ.erase y, Nat.dist (endCount L v) (t v)) =
      ∑ w ∈ Finset.univ.erase (0 : Fin 4), Nat.dist (endCount L0 w) (t0 w) := by
    refine Finset.sum_bij (fun v _ => e.symm v) ?_ ?_ ?_ ?_
    · intro v hv
      simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hv ⊢
      intro h
      exact hv (by have := congrArg e h; simpa [e, C4Rot] using this)
    · intro v₁ _ v₂ _ h; exact e.symm.injective h
    · intro w hw
      refine ⟨e w, ?_, e.symm_apply_apply w⟩
      simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hw ⊢
      intro h
      exact hw (e.injective (by simpa [e, C4Rot] using h))
    · intro v _
      simp [hend_eq v, t0]
  have hey : endCount L y = endCount L0 0 := by
    rw [hend_eq y]; simp [e, C4Rot]
  refine ⟨L, ⟨hdec0.1.map _ _, ?_⟩, ?_, ?_⟩
  · rw [edgeUnion_map, hdec0.2]; exact edgeSet_iso_image e
  · rw [hsum_eq]; exact hsum0
  · rw [hey, hsum_eq]; exact htot0

/-! ## 4. Classification & `pTree_of_card_four` -/

/-- Every 2-connected graph on `Fin 4` satisfies `PTree` unconditionally! -/
theorem pTree_of_card_four (B : SimpleGraph (Fin 4)) (h2c : IsTwoConnected B) :
    PTree B := by
  classical
  have hdeg2 : ∀ v : Fin 4, 2 ≤ B.degree v := two_le_degree_of_isTwoConnected h2c
  -- Every vertex has at most one non-neighbor ≠ itself!
  have huniq_nonadj : ∀ v a b : Fin 4, a ≠ v → b ≠ v → ¬ B.Adj v a → ¬ B.Adj v b → a = b := by
    intro v a b hav hbv hna hnb
    by_contra hab
    have hsub : B.neighborFinset v ⊆ Finset.univ \ ({v, a, b} : Finset (Fin 4)) := by
      intro x hx
      have hxv : B.Adj v x := (mem_neighborFinset B v x).mp hx
      simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
        true_and, not_or]
      exact ⟨hxv.ne.symm, fun h => hna (h ▸ hxv), fun h => hnb (h ▸ hxv)⟩
    have h3 : ({v, a, b} : Finset (Fin 4)).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hav.symm, hbv.symm]), Finset.card_pair hab]
    have hle : (B.neighborFinset v).card ≤ 1 := by
      calc (B.neighborFinset v).card
          ≤ (Finset.univ \ ({v, a, b} : Finset (Fin 4))).card := Finset.card_le_card hsub
        _ = 4 - 3 := by
            rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
              Fintype.card_fin, h3]
        _ = 1 := rfl
    have := hdeg2 v
    rw [← B.card_neighborFinset_eq_degree] at this
    omega
  by_cases hcomplete : ∀ u v : Fin 4, u ≠ v → B.Adj u v
  · -- Case 1: B = K₄ (all vertices have odd degree 3)!
    have hodd : ∀ v : Fin 4, Odd (B.degree v) := by
      intro v
      have hnbr : B.neighborFinset v = Finset.univ.erase v := by
        ext x
        simp only [mem_neighborFinset, Finset.mem_erase, Finset.mem_univ, and_true]
        exact ⟨fun h => h.ne.symm, fun h => hcomplete v x h.symm⟩
      rw [← B.card_neighborFinset_eq_degree, hnbr,
        Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin]
      exact ⟨1, rfl⟩
    let L : List (PathPiece B) :=
      [mkP3 (hcomplete 0 1 (by decide)) (hcomplete 1 2 (by decide)) (hcomplete 2 3 (by decide))
         (by decide) (by decide) (by decide),
       mkP3 (hcomplete 1 3 (by decide)) (hcomplete 3 0 (by decide)) (hcomplete 0 2 (by decide))
         (by decide) (by decide) (by decide)]
    have hdec : IsPathListDecomp B L := by
      refine ⟨List.pairwise_pair.mpr (pair_disj_of_edges ?_),
        edgeUnion_eq_of_iff (fun a b => ?_)⟩
      · intro e he1 he2
        simp only [mkP3, Walk.edges_cons, Walk.edges_nil, List.mem_cons, List.not_mem_nil,
          or_false] at he1 he2
        rcases he1 with rfl | rfl | rfl <;> rcases he2 with h | h | h <;>
          exact absurd h (by decide)
      · constructor
        · intro h; apply hcomplete; fin_cases a <;> fin_cases b <;> simp [L, mkP3] at h ⊢
        · intro hab; have hne := hab.ne; fin_cases a <;> fin_cases b <;> simp [L, mkP3] at hne ⊢
    exact pTree_of_all_odd_decomp B hodd hdec (by simp [L])
  · -- Case 2: ∃ missing edge u ≠ v with ¬ B.Adj u v!
    push Not at hcomplete
    rcases hcomplete with ⟨u, v, huv, hnuv⟩
    -- Let {a, b} = Fin 4 \ {u, v}!
    have hrem : (Finset.univ \ ({u, v} : Finset (Fin 4))).card = 2 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
        Fintype.card_fin, Finset.card_pair huv]
    obtain ⟨a, b, hab, hab_eq⟩ := Finset.card_eq_two.mp hrem
    have ha_ne : a ≠ u ∧ a ≠ v := by
      have hm : a ∈ Finset.univ \ ({u, v} : Finset (Fin 4)) := by rw [hab_eq]; simp
      simpa using hm
    have hb_ne : b ≠ u ∧ b ≠ v := by
      have hm : b ∈ Finset.univ \ ({u, v} : Finset (Fin 4)) := by rw [hab_eq]; simp
      simpa using hm
    have hall : ∀ x : Fin 4, x = u ∨ x = a ∨ x = v ∨ x = b := by
      intro x
      by_cases hxu : x = u
      · exact Or.inl hxu
      · by_cases hxv : x = v
        · exact Or.inr (Or.inr (Or.inl hxv))
        · have hm : x ∈ Finset.univ \ ({u, v} : Finset (Fin 4)) := by simp [hxu, hxv]
          rw [hab_eq, Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with rfl | rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr (Or.inr rfl))
    -- By huniq_nonadj, u and v are both adjacent to both a and b!
    have hua : B.Adj u a := by
      by_contra h; exact ha_ne.2 (huniq_nonadj u a v ha_ne.1 huv.symm h hnuv)
    have hub : B.Adj u b := by
      by_contra h; exact hb_ne.2 (huniq_nonadj u b v hb_ne.1 huv.symm h hnuv)
    have hva : B.Adj v a := by
      by_contra h; exact ha_ne.1 (huniq_nonadj v a u ha_ne.2 huv h (fun h' => hnuv h'.symm))
    have hvb : B.Adj v b := by
      by_contra h; exact hb_ne.1 (huniq_nonadj v b u hb_ne.2 huv h (fun h' => hnuv h'.symm))
    -- Explicit equivalence Fin 4 ≃ Fin 4 sending 0 ↦ u, 1 ↦ a, 2 ↦ v, 3 ↦ b!
    let f : Fin 4 → Fin 4 := fun i => match i with
      | 0 => u | 1 => a | 2 => v | 3 => b
    have hf_inj : Function.Injective f := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp [f] at hij ⊢
      all_goals first | exact absurd hij ha_ne.1.symm | exact absurd hij huv
                      | exact absurd hij hb_ne.1.symm | exact absurd hij ha_ne.1
                      | exact absurd hij ha_ne.2 | exact absurd hij hab
                      | exact absurd hij huv.symm | exact absurd hij ha_ne.2.symm
                      | exact absurd hij hb_ne.2.symm | exact absurd hij hb_ne.1
                      | exact absurd hij hab.symm | exact absurd hij hb_ne.2
    let eqv : Fin 4 ≃ Fin 4 := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
    have hnuv' : ¬ B.Adj v u := fun h => hnuv h.symm
    by_cases hadj_ab : B.Adj a b
    · -- Subcase 2a: B ≃g K4mE!
      let iso : K4mE ≃g B :=
        { toEquiv := eqv
          map_rel_iff' := by
            intro i j
            fin_cases i <;> fin_cases j <;>
              simp [eqv, f, K4mE, hua, hub, hva, hvb, hadj_ab,
                hua.symm, hub.symm, hva.symm, hvb.symm, hadj_ab.symm, hnuv, hnuv'] }
      exact pTree_of_iso iso.symm pTree_K4mE
    · -- Subcase 2b: B ≃g C4!
      have hnab' : ¬ B.Adj b a := fun h => hadj_ab h.symm
      let iso : C4 ≃g B :=
        { toEquiv := eqv
          map_rel_iff' := by
            intro i j
            fin_cases i <;> fin_cases j <;>
              simp [eqv, f, C4, hua, hub, hva, hvb, hadj_ab,
                hua.symm, hub.symm, hva.symm, hvb.symm, hnab', hnuv, hnuv'] }
      exact pTree_of_iso iso.symm pTree_C4

/-! ## 5. Upgraded Grand Reduction (`k ≥ 5` and `≥ 2` Even Vertices) -/

/-- **Upgraded Grand Reduction Theorem (`erdos_583_of_pTree_twoConnected_ge_five`):**
Conditional on Lovász's 1968 theorem (`Lovasz1968`), ALL of `Erdos583.erdos_583` reduces to
`PTree B` ONLY for 2-connected graphs `B : SimpleGraph (Fin k)` with **`5 ≤ k`** and
at least **`2`** even-degree vertices! -/
theorem erdos_583_of_pTree_twoConnected_ge_five
    (hLov : Lovasz1968)
    (hGe5 : ∀ (k : ℕ) (B : SimpleGraph (Fin k)) [DecidableRel B.Adj],
      5 ≤ k → IsTwoConnected B →
      2 ≤ (Finset.univ.filter (fun v : Fin k => Even (B.degree v))).card →
      PTree B) :
    ∀ {V : Type*} [Fintype V] (G : SimpleGraph V), G.Connected →
      ∃ D : Finset G.Subgraph,
        (∀ H ∈ D, Erdos583.IsPathSubgraph H) ∧
        IsDecomposition G D ∧
        D.card ≤ ⌈(Fintype.card V : ℚ) / 2⌉₊ := by
  refine erdos_583_of_pTree_twoConnected_two_even hLov ?_
  intro k B _ hk4 h2c h2ev
  by_cases hk_eq4 : k = 4
  · subst hk_eq4
    exact pTree_of_card_four B h2c
  · exact hGe5 k B (by omega) h2c h2ev

end Erdos583.C5K4
