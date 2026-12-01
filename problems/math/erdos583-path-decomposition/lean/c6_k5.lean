import C6H2Complete
import C1SeriesInline

/-!
# Unconditional `PTree` for ALL 2-Connected Graphs on 5 Vertices (`pTree_of_card_five`)

Combines `pTree_of_all_odd`, `pTree_of_one_even`, `pTree_of_two_even`,
`pTree_of_two_connected_max_deg_le_two`, `pTree_series_odd_fin` + `pTree_of_card_four`,
`pTree_of_complete`, `pTree_of_complementary_pair`, and explicit decompositions of the
4 remaining isomorphism classes (`K_5 - e`, `K_5 - P_3`, `Fan_5`, `K_5 - K_3`) to prove:

  `theorem pTree_of_card_five (B : SimpleGraph (Fin 5)) (h2c : IsTwoConnected B) : PTree B`

unconditionally! Together with `C5K4.pTree_of_card_four` and `C5BlockExt.pTree_of_card_three`,
this pushes the unconditional `PTree` threshold for all 2-connected blocks to **`k ≥ 6`**!
-/

set_option linter.style.moduleDocstring false

namespace Erdos583.C6K5

open SimpleGraph Erdos583.C6Api Erdos583.C6Lovasz Erdos583.C5BlockReduction
  Erdos583.C5BlockExt Erdos583.C5K4 Erdos583.C3Deg2Inline Erdos583.C1SeriesInline
  Erdos583.C6AllOdd Erdos583.C6H2Complete

/-! ## 1. Reusable Concrete Path-Piece Builders on `Fin 5` -/

/-- Build a 1-edge `PathPiece B` from `u - v`. -/
def mkP1 {B : SimpleGraph (Fin 5)} {u v : Fin 5} (h : B.Adj u v) : PathPiece B :=
  ⟨u, v, Walk.cons h Walk.nil, Walk.IsPath.cons Walk.IsPath.nil (by simp [h.ne]), h.ne⟩

/-- Build a 2-edge `PathPiece B` from `a - b - c`. -/
def mkP2 {B : SimpleGraph (Fin 5)} {a b c : Fin 5}
    (h1 : B.Adj a b) (h2 : B.Adj b c) (hac : a ≠ c) : PathPiece B :=
  ⟨a, c, Walk.cons h1 (Walk.cons h2 Walk.nil),
    Walk.IsPath.cons (Walk.IsPath.cons Walk.IsPath.nil (by simp [h2.ne]))
      (by simp [h1.ne, hac]), hac⟩

/-- Build a 3-edge `PathPiece B` from `a - b - c - d`. -/
def mkP3 {B : SimpleGraph (Fin 5)} {a b c d : Fin 5}
    (h1 : B.Adj a b) (h2 : B.Adj b c) (h3 : B.Adj c d)
    (hac : a ≠ c) (had : a ≠ d) (hbd : b ≠ d) : PathPiece B :=
  ⟨a, d, Walk.cons h1 (Walk.cons h2 (Walk.cons h3 Walk.nil)),
    Walk.IsPath.cons
      (Walk.IsPath.cons (Walk.IsPath.cons Walk.IsPath.nil (by simp [h3.ne]))
        (by simp [h2.ne, hbd]))
      (by simp [h1.ne, hac, had]), had⟩

/-- Build a 4-edge `PathPiece B` from `a - b - c - d - e`. -/
def mkP4 {B : SimpleGraph (Fin 5)} {a b c d e : Fin 5}
    (h1 : B.Adj a b) (h2 : B.Adj b c) (h3 : B.Adj c d) (h4 : B.Adj d e)
    (hac : a ≠ c) (had : a ≠ d) (hae : a ≠ e)
    (hbd : b ≠ d) (hbe : b ≠ e) (hce : c ≠ e) : PathPiece B :=
  ⟨a, e, Walk.cons h1 (Walk.cons h2 (Walk.cons h3 (Walk.cons h4 Walk.nil))),
    Walk.IsPath.cons
      (Walk.IsPath.cons
        (Walk.IsPath.cons (Walk.IsPath.cons Walk.IsPath.nil (by simp [h4.ne]))
          (by simp [h3.ne, hce]))
        (by simp [h2.ne, hbd, hbe]))
      (by simp [h1.ne, hac, had, hae]), hae⟩

/-- Decidable check for `IsPathListDecomp B L` on `Fin 5` via finite edge-list partition! -/
lemma isPathListDecomp_of_edgeLists {B : SimpleGraph (Fin 5)} [DecidableRel B.Adj]
    (L : List (PathPiece B))
    (hdisj : L.Pairwise (fun P Q => ∀ e : Sym2 (Fin 5), e ∈ P.walk.edges → e ∉ Q.walk.edges))
    (hcov : ∀ u v : Fin 5, B.Adj u v → ∃ P ∈ L, s(u, v) ∈ P.walk.edges) :
    IsPathListDecomp B L := by
  refine ⟨?_, ?_⟩
  · exact hdisj.imp fun {P Q} h => by
      rw [Set.disjoint_left]
      intro e he1 he2
      rw [Walk.mem_edges_toSubgraph] at he1 he2
      exact h e he1 he2
  · ext e
    induction e using Sym2.ind with | _ u v =>
    simp only [edgeUnion, Set.mem_iUnion, exists_prop, Walk.mem_edges_toSubgraph, SimpleGraph.mem_edgeSet]
    constructor
    · rintro ⟨P, _, he⟩
      exact P.walk.toSubgraph.adj_sub ((Walk.mem_edges_toSubgraph P.walk).mpr he)
    · exact hcov u v

/-! ## 2. The Four Canonical Non-Complete 2-Connected `Fin 5` Graphs -/

/-- `K_5 - K_3` (book of 3 triangles sharing edge `0 - 1`, degrees `(4, 4, 2, 2, 2)`). -/
def G_K5mK3 : SimpleGraph (Fin 5) where
  Adj u v := u ≠ v ∧ (u.val < 2 ∨ v.val < 2)
  symm := ⟨fun _ _ ⟨hne, h⟩ => ⟨hne.symm, h.symm⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ => hne rfl⟩

instance : DecidableRel G_K5mK3.Adj := fun _ _ => inferInstanceAs (Decidable (_ ∧ _))

/-- `Fan_5` (apex `0` joined to path `4 - 1 - 2 - 3`, degrees `(4, 3, 3, 2, 2)`). -/
def G_Fan5 : SimpleGraph (Fin 5) where
  Adj u v := u ≠ v ∧ ¬((u = 1 ∧ v = 3) ∨ (u = 3 ∧ v = 1) ∨
    (u = 2 ∧ v = 4) ∨ (u = 4 ∧ v = 2) ∨ (u = 3 ∧ v = 4) ∨ (u = 4 ∧ v = 3))
  symm := ⟨by
    intro u v ⟨hne, h⟩
    refine ⟨hne.symm, ?_⟩
    tauto⟩
  loopless := ⟨fun _ ⟨hne, _⟩ => hne rfl⟩

instance : DecidableRel G_Fan5.Adj := fun _ _ => inferInstanceAs (Decidable (_ ∧ _))

/-- `K_5 - P_3` (non-edges `(2, 4)` and `(3, 4)`, degrees `(4, 4, 3, 3, 2)`). -/
def G_K5mP3 : SimpleGraph (Fin 5) where
  Adj u v := u ≠ v ∧ ¬((u = 2 ∧ v = 4) ∨ (u = 4 ∧ v = 2) ∨ (u = 3 ∧ v = 4) ∨ (u = 4 ∧ v = 3))
  symm := ⟨by intro u v ⟨hne, h⟩; exact ⟨hne.symm, by tauto⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ => hne rfl⟩

instance : DecidableRel G_K5mP3.Adj := fun _ _ => inferInstanceAs (Decidable (_ ∧ _))

/-- `K_5 - e` (unique non-edge `(3, 4)`, degrees `(4, 4, 4, 3, 3)`). -/
def G_K5me : SimpleGraph (Fin 5) where
  Adj u v := u ≠ v ∧ ¬((u = 3 ∧ v = 4) ∨ (u = 4 ∧ v = 3))
  symm := ⟨by intro u v ⟨hne, h⟩; exact ⟨hne.symm, by tauto⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ => hne rfl⟩

instance : DecidableRel G_K5me.Adj := fun _ _ => inferInstanceAs (Decidable (_ ∧ _))

/-! ## 3. `PTree` for the 4 Canonical Graphs (`K_5-K_3`, `Fan_5`, `K_5-P_3`, `K_5-e`) -/

theorem pTree_G_K5mK3 : PTree G_K5mK3 := by
  -- L₁: [(0, 1), (0, 2, 1, 3), (1, 4, 0, 3)] -> prof = (2, 2, 0, 2, 0)
  -- L₂: [(2, 0, 1, 4), (2, 1, 3, 0, 4)]      -> prof = (0, 0, 2, 0, 2)
  let L₁ : List (PathPiece G_K5mK3) :=
    [ mkP1 (show G_K5mK3.Adj 0 1 by decide),
      mkP3 (show G_K5mK3.Adj 0 2 by decide) (show G_K5mK3.Adj 2 1 by decide)
        (show G_K5mK3.Adj 1 3 by decide) (by decide) (by decide) (by decide),
      mkP3 (show G_K5mK3.Adj 1 4 by decide) (show G_K5mK3.Adj 4 0 by decide)
        (show G_K5mK3.Adj 0 3 by decide) (by decide) (by decide) (by decide) ]
  let L₂ : List (PathPiece G_K5mK3) :=
    [ mkP3 (show G_K5mK3.Adj 2 0 by decide) (show G_K5mK3.Adj 0 1 by decide)
        (show G_K5mK3.Adj 1 4 by decide) (by decide) (by decide) (by decide),
      mkP4 (show G_K5mK3.Adj 2 1 by decide) (show G_K5mK3.Adj 1 3 by decide)
        (show G_K5mK3.Adj 3 0 by decide) (show G_K5mK3.Adj 0 4 by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ]
  have hL₁ : IsPathListDecomp G_K5mK3 L₁ := isPathListDecomp_of_edgeLists L₁ (by decide) (by decide)
  have hL₂ : IsPathListDecomp G_K5mK3 L₂ := isPathListDecomp_of_edgeLists L₂ (by decide) (by decide)
  exact pTree_of_complementary_pair G_K5mK3 hL₁ hL₂ (by decide)

theorem pTree_G_Fan5 : PTree G_Fan5 := by
  -- L₁: [(0, 1), (0, 2, 1, 4), (2, 3, 0, 4)] -> prof = (2, 1, 1, 0, 2)
  -- L₂: [(1, 0, 2, 3), (2, 1, 4, 0, 3)]      -> prof = (0, 1, 1, 2, 0)
  let L₁ : List (PathPiece G_Fan5) :=
    [ mkP1 (show G_Fan5.Adj 0 1 by decide),
      mkP3 (show G_Fan5.Adj 0 2 by decide) (show G_Fan5.Adj 2 1 by decide)
        (show G_Fan5.Adj 1 4 by decide) (by decide) (by decide) (by decide),
      mkP3 (show G_Fan5.Adj 2 3 by decide) (show G_Fan5.Adj 3 0 by decide)
        (show G_Fan5.Adj 0 4 by decide) (by decide) (by decide) (by decide) ]
  let L₂ : List (PathPiece G_Fan5) :=
    [ mkP3 (show G_Fan5.Adj 1 0 by decide) (show G_Fan5.Adj 0 2 by decide)
        (show G_Fan5.Adj 2 3 by decide) (by decide) (by decide) (by decide),
      mkP4 (show G_Fan5.Adj 2 1 by decide) (show G_Fan5.Adj 1 4 by decide)
        (show G_Fan5.Adj 4 0 by decide) (show G_Fan5.Adj 0 3 by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ]
  have hL₁ : IsPathListDecomp G_Fan5 L₁ := isPathListDecomp_of_edgeLists L₁ (by decide) (by decide)
  have hL₂ : IsPathListDecomp G_Fan5 L₂ := isPathListDecomp_of_edgeLists L₂ (by decide) (by decide)
  exact pTree_of_complementary_pair G_Fan5 hL₁ hL₂ (by decide)

theorem pTree_G_K5mP3 : PTree G_K5mP3 := by
  -- L₁: [(0, 1), (0, 2, 1, 3), (1, 4, 0, 3, 2)] -> prof = (2, 2, 1, 1, 0)
  -- L₂: [(2, 3, 0, 1, 4), (3, 1, 2, 0, 4)]      -> prof = (0, 0, 1, 1, 2)
  let L₁ : List (PathPiece G_K5mP3) :=
    [ mkP1 (show G_K5mP3.Adj 0 1 by decide),
      mkP3 (show G_K5mP3.Adj 0 2 by decide) (show G_K5mP3.Adj 2 1 by decide)
        (show G_K5mP3.Adj 1 3 by decide) (by decide) (by decide) (by decide),
      mkP4 (show G_K5mP3.Adj 1 4 by decide) (show G_K5mP3.Adj 4 0 by decide)
        (show G_K5mP3.Adj 0 3 by decide) (show G_K5mP3.Adj 3 2 by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ]
  let L₂ : List (PathPiece G_K5mP3) :=
    [ mkP4 (show G_K5mP3.Adj 2 3 by decide) (show G_K5mP3.Adj 3 0 by decide)
        (show G_K5mP3.Adj 0 1 by decide) (show G_K5mP3.Adj 1 4 by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      mkP4 (show G_K5mP3.Adj 3 1 by decide) (show G_K5mP3.Adj 1 2 by decide)
        (show G_K5mP3.Adj 2 0 by decide) (show G_K5mP3.Adj 0 4 by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ]
  have hL₁ : IsPathListDecomp G_K5mP3 L₁ := isPathListDecomp_of_edgeLists L₁ (by decide) (by decide)
  have hL₂ : IsPathListDecomp G_K5mP3 L₂ := isPathListDecomp_of_edgeLists L₂ (by decide) (by decide)
  exact pTree_of_complementary_pair G_K5mP3 hL₁ hL₂ (by decide)

theorem pTree_G_K5me : PTree G_K5me := by
  -- 4 explicit decompositions with endpoint profiles:
  -- L₁: (2, 2, 0, 1, 1)
  -- L₂: (2, 0, 2, 1, 1)
  -- L₃: (0, 2, 2, 1, 1)
  -- L₄: (0, 0, 0, 3, 3)
  let L₁ : List (PathPiece G_K5me) :=
    [ mkP1 (show G_K5me.Adj 0 1 by decide),
      mkP4 (show G_K5me.Adj 0 2 by decide) (show G_K5me.Adj 2 3 by decide)
        (show G_K5me.Adj 3 1 by decide) (show G_K5me.Adj 1 4 by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      mkP4 (show G_K5me.Adj 1 2 by decide) (show G_K5me.Adj 2 4 by decide)
        (show G_K5me.Adj 4 0 by decide) (show G_K5me.Adj 0 3 by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ]
  let L₂ : List (PathPiece G_K5me) :=
    [ mkP2 (show G_K5me.Adj 0 1 by decide) (show G_K5me.Adj 1 2 by decide) (by decide),
      mkP4 (show G_K5me.Adj 0 2 by decide) (show G_K5me.Adj 2 3 by decide)
        (show G_K5me.Adj 3 1 by decide) (show G_K5me.Adj 1 4 by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      mkP3 (show G_K5me.Adj 2 4 by decide) (show G_K5me.Adj 4 0 by decide)
        (show G_K5me.Adj 0 3 by decide) (by decide) (by decide) (by decide) ]
  let L₃ : List (PathPiece G_K5me) :=
    [ mkP2 (show G_K5me.Adj 1 0 by decide) (show G_K5me.Adj 0 2 by decide) (by decide),
      mkP4 (show G_K5me.Adj 1 2 by decide) (show G_K5me.Adj 2 3 by decide)
        (show G_K5me.Adj 3 0 by decide) (show G_K5me.Adj 0 4 by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      mkP3 (show G_K5me.Adj 2 4 by decide) (show G_K5me.Adj 4 1 by decide)
        (show G_K5me.Adj 1 3 by decide) (by decide) (by decide) (by decide) ]
  let L₄ : List (PathPiece G_K5me) :=
    [ mkP4 (show G_K5me.Adj 3 0 by decide) (show G_K5me.Adj 0 1 by decide)
        (show G_K5me.Adj 1 2 by decide) (show G_K5me.Adj 2 4 by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      mkP3 (show G_K5me.Adj 3 2 by decide) (show G_K5me.Adj 2 0 by decide)
        (show G_K5me.Adj 0 4 by decide) (by decide) (by decide) (by decide),
      mkP2 (show G_K5me.Adj 3 1 by decide) (show G_K5me.Adj 1 4 by decide) (by decide) ]
  have hL₁ : IsPathListDecomp G_K5me L₁ := isPathListDecomp_of_edgeLists L₁ (by decide) (by decide)
  have hL₂ : IsPathListDecomp G_K5me L₂ := isPathListDecomp_of_edgeLists L₂ (by decide) (by decide)
  have hL₃ : IsPathListDecomp G_K5me L₃ := isPathListDecomp_of_edgeLists L₃ (by decide) (by decide)
  have hL₄ : IsPathListDecomp G_K5me L₄ := isPathListDecomp_of_edgeLists L₄ (by decide) (by decide)
  have he1 : ∀ v : Fin 5, endCount L₁ v = (![2, 2, 0, 1, 1] : Fin 5 → ℕ) v := by decide
  have he2 : ∀ v : Fin 5, endCount L₂ v = (![2, 0, 2, 1, 1] : Fin 5 → ℕ) v := by decide
  have he3 : ∀ v : Fin 5, endCount L₃ v = (![0, 2, 2, 1, 1] : Fin 5 → ℕ) v := by decide
  have he4 : ∀ v : Fin 5, endCount L₄ v = (![0, 0, 0, 3, 3] : Fin 5 → ℕ) v := by decide
  -- Pure arithmetic check for any `y : Fin 5` and `t : Fin 5 → ℕ` with `∀ v ≠ y, t v ≤ 2`:
  intro y t ht
  have hsum_eq : ∀ (L : List (PathPiece G_K5me)) (e : Fin 5 → ℕ),
      (∀ v : Fin 5, endCount L v = e v) →
      ∑ v ∈ Finset.univ.erase y, Nat.dist (endCount L v) (t v) =
      ∑ v ∈ Finset.univ.erase y, Nat.dist (e v) (t v) := fun L e he =>
    Finset.sum_congr rfl fun v _ => by rw [he v]
  have hpick : ∀ (L : List (PathPiece G_K5me)) (e : Fin 5 → ℕ),
      IsPathListDecomp G_K5me L → (∀ v : Fin 5, endCount L v = e v) →
      (∑ v ∈ Finset.univ.erase y, Nat.dist (e v) (t v)) + 1 ≤ 5 →
      e y + (∑ v ∈ Finset.univ.erase y, Nat.dist (e v) (t v)) ≤ 6 →
      ∃ L' : List (PathPiece G_K5me), IsPathListDecomp G_K5me L' ∧
        (∑ v ∈ Finset.univ.erase y, Nat.dist (endCount L' v) (t v)) + 1 ≤ Fintype.card (Fin 5) ∧
        endCount L' y + (∑ v ∈ Finset.univ.erase y, Nat.dist (endCount L' v) (t v)) ≤
          Fintype.card (Fin 5) + 1 := by
    intro L e hL he h1 h2
    refine ⟨L, hL, ?_, ?_⟩
    · rw [hsum_eq L e he, Fintype.card_fin]; exact h1
    · rw [he y, hsum_eq L e he, Fintype.card_fin]; exact h2
  have hfin_sum : ∀ (e : Fin 5 → ℕ),
      (y = 0 → ∑ v ∈ Finset.univ.erase y, Nat.dist (e v) (t v) =
        Nat.dist (e 1) (t 1) + Nat.dist (e 2) (t 2) + Nat.dist (e 3) (t 3) + Nat.dist (e 4) (t 4)) ∧
      (y = 1 → ∑ v ∈ Finset.univ.erase y, Nat.dist (e v) (t v) =
        Nat.dist (e 0) (t 0) + Nat.dist (e 2) (t 2) + Nat.dist (e 3) (t 3) + Nat.dist (e 4) (t 4)) ∧
      (y = 2 → ∑ v ∈ Finset.univ.erase y, Nat.dist (e v) (t v) =
        Nat.dist (e 0) (t 0) + Nat.dist (e 1) (t 1) + Nat.dist (e 3) (t 3) + Nat.dist (e 4) (t 4)) ∧
      (y = 3 → ∑ v ∈ Finset.univ.erase y, Nat.dist (e v) (t v) =
        Nat.dist (e 0) (t 0) + Nat.dist (e 1) (t 1) + Nat.dist (e 2) (t 2) + Nat.dist (e 4) (t 4)) ∧
      (y = 4 → ∑ v ∈ Finset.univ.erase y, Nat.dist (e v) (t v) =
        Nat.dist (e 0) (t 0) + Nat.dist (e 1) (t 1) + Nat.dist (e 2) (t 2) + Nat.dist (e 3) (t 3)) := by
    intro e
    have hadd := Finset.sum_erase_add Finset.univ (fun v => Nat.dist (e v) (t v)) (Finset.mem_univ y)
    rw [Fin.sum_univ_five] at hadd
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (rintro rfl; omega)
  have hy_cases : y = 0 ∨ y = 1 ∨ y = 2 ∨ y = 3 ∨ y = 4 := by
    fin_cases y <;> simp
  rcases hy_cases with rfl | rfl | rfl | rfl | rfl
  · have h1 := ht 1 (by decide); have h2 := ht 2 (by decide)
    have h3 := ht 3 (by decide); have h4 := ht 4 (by decide)
    have hs1 := (hfin_sum ![2, 2, 0, 1, 1]).1 rfl
    have hs2 := (hfin_sum ![2, 0, 2, 1, 1]).1 rfl
    have hs3 := (hfin_sum ![0, 2, 2, 1, 1]).1 rfl
    have hs4 := (hfin_sum ![0, 0, 0, 3, 3]).1 rfl
    simp only [Matrix.cons_val] at hs1 hs2 hs3 hs4
    by_cases c1 : Nat.dist 2 (t 1) + Nat.dist 0 (t 2) + Nat.dist 1 (t 3) + Nat.dist 1 (t 4) ≤ 4
    · exact hpick L₁ _ hL₁ he1 (by omega) (by change 2 + _ ≤ 6; omega)
    · by_cases c2 : Nat.dist 0 (t 1) + Nat.dist 2 (t 2) + Nat.dist 1 (t 3) + Nat.dist 1 (t 4) ≤ 4
      · exact hpick L₂ _ hL₂ he2 (by omega) (by change 2 + _ ≤ 6; omega)
      · by_cases c3 : Nat.dist 2 (t 1) + Nat.dist 2 (t 2) + Nat.dist 1 (t 3) + Nat.dist 1 (t 4) ≤ 4
        · exact hpick L₃ _ hL₃ he3 (by omega) (by change 0 + _ ≤ 6; omega)
        · have c4 : Nat.dist 0 (t 1) + Nat.dist 0 (t 2) + Nat.dist 3 (t 3) + Nat.dist 3 (t 4) ≤ 4 := by
            unfold Nat.dist at c1 c2 c3 ⊢; omega
          exact hpick L₄ _ hL₄ he4 (by omega) (by change 0 + _ ≤ 6; omega)
  · have h0 := ht 0 (by decide); have h2 := ht 2 (by decide)
    have h3 := ht 3 (by decide); have h4 := ht 4 (by decide)
    have hs1 := (hfin_sum ![2, 2, 0, 1, 1]).2.1 rfl
    have hs2 := (hfin_sum ![2, 0, 2, 1, 1]).2.1 rfl
    have hs3 := (hfin_sum ![0, 2, 2, 1, 1]).2.1 rfl
    have hs4 := (hfin_sum ![0, 0, 0, 3, 3]).2.1 rfl
    simp only [Matrix.cons_val_zero, Matrix.cons_val] at hs1 hs2 hs3 hs4
    by_cases c1 : Nat.dist 2 (t 0) + Nat.dist 0 (t 2) + Nat.dist 1 (t 3) + Nat.dist 1 (t 4) ≤ 4
    · exact hpick L₁ _ hL₁ he1 (by omega) (by change 2 + _ ≤ 6; omega)
    · by_cases c2 : Nat.dist 2 (t 0) + Nat.dist 2 (t 2) + Nat.dist 1 (t 3) + Nat.dist 1 (t 4) ≤ 4
      · exact hpick L₂ _ hL₂ he2 (by omega) (by change 0 + _ ≤ 6; omega)
      · by_cases c3 : Nat.dist 0 (t 0) + Nat.dist 2 (t 2) + Nat.dist 1 (t 3) + Nat.dist 1 (t 4) ≤ 4
        · exact hpick L₃ _ hL₃ he3 (by omega) (by change 2 + _ ≤ 6; omega)
        · have c4 : Nat.dist 0 (t 0) + Nat.dist 0 (t 2) + Nat.dist 3 (t 3) + Nat.dist 3 (t 4) ≤ 4 := by
            unfold Nat.dist at c1 c2 c3 ⊢; omega
          exact hpick L₄ _ hL₄ he4 (by omega) (by change 0 + _ ≤ 6; omega)
  · have h0 := ht 0 (by decide); have h1 := ht 1 (by decide)
    have h3 := ht 3 (by decide); have h4 := ht 4 (by decide)
    have hs1 := (hfin_sum ![2, 2, 0, 1, 1]).2.2.1 rfl
    have hs2 := (hfin_sum ![2, 0, 2, 1, 1]).2.2.1 rfl
    have hs3 := (hfin_sum ![0, 2, 2, 1, 1]).2.2.1 rfl
    have hs4 := (hfin_sum ![0, 0, 0, 3, 3]).2.2.1 rfl
    simp only [Matrix.cons_val_zero, Matrix.cons_val] at hs1 hs2 hs3 hs4
    by_cases c1 : Nat.dist 2 (t 0) + Nat.dist 2 (t 1) + Nat.dist 1 (t 3) + Nat.dist 1 (t 4) ≤ 4
    · exact hpick L₁ _ hL₁ he1 (by omega) (by change 0 + _ ≤ 6; omega)
    · by_cases c2 : Nat.dist 2 (t 0) + Nat.dist 0 (t 1) + Nat.dist 1 (t 3) + Nat.dist 1 (t 4) ≤ 4
      · exact hpick L₂ _ hL₂ he2 (by omega) (by change 2 + _ ≤ 6; omega)
      · by_cases c3 : Nat.dist 0 (t 0) + Nat.dist 2 (t 1) + Nat.dist 1 (t 3) + Nat.dist 1 (t 4) ≤ 4
        · exact hpick L₃ _ hL₃ he3 (by omega) (by change 2 + _ ≤ 6; omega)
        · have c4 : Nat.dist 0 (t 0) + Nat.dist 0 (t 1) + Nat.dist 3 (t 3) + Nat.dist 3 (t 4) ≤ 4 := by
            unfold Nat.dist at c1 c2 c3 ⊢; omega
          exact hpick L₄ _ hL₄ he4 (by omega) (by change 0 + _ ≤ 6; omega)
  · have h0 := ht 0 (by decide); have h1 := ht 1 (by decide)
    have h2 := ht 2 (by decide); have h4 := ht 4 (by decide)
    have hs1 := (hfin_sum ![2, 2, 0, 1, 1]).2.2.2.1 rfl
    have hs2 := (hfin_sum ![2, 0, 2, 1, 1]).2.2.2.1 rfl
    have hs3 := (hfin_sum ![0, 2, 2, 1, 1]).2.2.2.1 rfl
    have hs4 := (hfin_sum ![0, 0, 0, 3, 3]).2.2.2.1 rfl
    simp only [Matrix.cons_val_zero, Matrix.cons_val] at hs1 hs2 hs3 hs4
    by_cases c1 : Nat.dist 2 (t 0) + Nat.dist 2 (t 1) + Nat.dist 0 (t 2) + Nat.dist 1 (t 4) ≤ 4
    · exact hpick L₁ _ hL₁ he1 (by omega) (by change 1 + _ ≤ 6; omega)
    · by_cases c2 : Nat.dist 2 (t 0) + Nat.dist 0 (t 1) + Nat.dist 2 (t 2) + Nat.dist 1 (t 4) ≤ 4
      · exact hpick L₂ _ hL₂ he2 (by omega) (by change 1 + _ ≤ 6; omega)
      · by_cases c3 : Nat.dist 0 (t 0) + Nat.dist 2 (t 1) + Nat.dist 2 (t 2) + Nat.dist 1 (t 4) ≤ 4
        · exact hpick L₃ _ hL₃ he3 (by omega) (by change 1 + _ ≤ 6; omega)
        · have c4 : Nat.dist 0 (t 0) + Nat.dist 0 (t 1) + Nat.dist 0 (t 2) + Nat.dist 3 (t 4) ≤ 3 := by
            unfold Nat.dist at c1 c2 c3 ⊢; omega
          exact hpick L₄ _ hL₄ he4 (by omega) (by change 3 + _ ≤ 6; omega)
  · have h0 := ht 0 (by decide); have h1 := ht 1 (by decide)
    have h2 := ht 2 (by decide); have h3 := ht 3 (by decide)
    have hs1 := (hfin_sum ![2, 2, 0, 1, 1]).2.2.2.2 rfl
    have hs2 := (hfin_sum ![2, 0, 2, 1, 1]).2.2.2.2 rfl
    have hs3 := (hfin_sum ![0, 2, 2, 1, 1]).2.2.2.2 rfl
    have hs4 := (hfin_sum ![0, 0, 0, 3, 3]).2.2.2.2 rfl
    simp only [Matrix.cons_val_zero, Matrix.cons_val] at hs1 hs2 hs3 hs4
    by_cases c1 : Nat.dist 2 (t 0) + Nat.dist 2 (t 1) + Nat.dist 0 (t 2) + Nat.dist 1 (t 3) ≤ 4
    · exact hpick L₁ _ hL₁ he1 (by omega) (by change 1 + _ ≤ 6; omega)
    · by_cases c2 : Nat.dist 2 (t 0) + Nat.dist 0 (t 1) + Nat.dist 2 (t 2) + Nat.dist 1 (t 3) ≤ 4
      · exact hpick L₂ _ hL₂ he2 (by omega) (by change 1 + _ ≤ 6; omega)
      · by_cases c3 : Nat.dist 0 (t 0) + Nat.dist 2 (t 1) + Nat.dist 2 (t 2) + Nat.dist 1 (t 3) ≤ 4
        · exact hpick L₃ _ hL₃ he3 (by omega) (by change 1 + _ ≤ 6; omega)
        · have c4 : Nat.dist 0 (t 0) + Nat.dist 0 (t 1) + Nat.dist 0 (t 2) + Nat.dist 3 (t 3) ≤ 3 := by
            unfold Nat.dist at c1 c2 c3 ⊢; omega
          exact hpick L₄ _ hL₄ he4 (by omega) (by change 3 + _ ≤ 6; omega)

/-! ## 4. Complete Classification & Unconditional `pTree_of_card_five` -/

/-- Helper: build an `Equiv.Perm (Fin 5)` from 5 distinct vertices `v0, v1, v2, v3, v4 : Fin 5`. -/
noncomputable def fin5Equiv (v0 v1 v2 v3 v4 : Fin 5)
    (h01 : v0 ≠ v1) (h02 : v0 ≠ v2) (h03 : v0 ≠ v3) (h04 : v0 ≠ v4)
    (h12 : v1 ≠ v2) (h13 : v1 ≠ v3) (h14 : v1 ≠ v4)
    (h23 : v2 ≠ v3) (h24 : v2 ≠ v4) (h34 : v3 ≠ v4) : Fin 5 ≃ Fin 5 :=
  let f : Fin 5 → Fin 5 := ![v0, v1, v2, v3, v4]
  have hf_inj : Function.Injective f := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [f, Ne.symm]
  Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)

lemma pTree_of_compl_K5me (B : SimpleGraph (Fin 5)) (v0 v1 v2 v3 v4 : Fin 5)
    (h01 : v0 ≠ v1) (h02 : v0 ≠ v2) (h03 : v0 ≠ v3) (h04 : v0 ≠ v4)
    (h12 : v1 ≠ v2) (h13 : v1 ≠ v3) (h14 : v1 ≠ v4)
    (h23 : v2 ≠ v3) (h24 : v2 ≠ v4) (h34 : v3 ≠ v4)
    (hC : ∀ u v : Fin 5, Bᶜ.Adj u v ↔ (u = v3 ∧ v = v4) ∨ (u = v4 ∧ v = v3)) :
    PTree B := by
  let eqv := fin5Equiv v0 v1 v2 v3 v4 h01 h02 h03 h04 h12 h13 h14 h23 h24 h34
  let iso : G_K5me ≃g B :=
    { toEquiv := eqv
      map_rel_iff' := by
        intro i j
        have hB_iff : ∀ x y : Fin 5, B.Adj x y ↔ x ≠ y ∧ ¬Bᶜ.Adj x y := fun x y => by
          simp only [compl_adj]; constructor
          · intro h; exact ⟨h.ne, fun hc => hc.2 h⟩
          · rintro ⟨hne, hnc⟩; by_contra h; exact hnc ⟨hne, h⟩
        rw [hB_iff, hC]
        fin_cases i <;> fin_cases j <;>
          simp [eqv, fin5Equiv, G_K5me, h01, h01.symm, h02, h02.symm, h03, h03.symm,
            h04, h04.symm, h12, h12.symm, h13, h13.symm, h14, h14.symm,
            h23, h23.symm, h24, h24.symm, h34, h34.symm] }
  exact pTree_of_iso iso.symm pTree_G_K5me

lemma pTree_of_compl_K5mP3 (B : SimpleGraph (Fin 5)) (v0 v1 v2 v3 v4 : Fin 5)
    (h01 : v0 ≠ v1) (h02 : v0 ≠ v2) (h03 : v0 ≠ v3) (h04 : v0 ≠ v4)
    (h12 : v1 ≠ v2) (h13 : v1 ≠ v3) (h14 : v1 ≠ v4)
    (h23 : v2 ≠ v3) (h24 : v2 ≠ v4) (h34 : v3 ≠ v4)
    (hC : ∀ u v : Fin 5, Bᶜ.Adj u v ↔
      (u = v2 ∧ v = v4) ∨ (u = v4 ∧ v = v2) ∨ (u = v3 ∧ v = v4) ∨ (u = v4 ∧ v = v3)) :
    PTree B := by
  let eqv := fin5Equiv v0 v1 v2 v3 v4 h01 h02 h03 h04 h12 h13 h14 h23 h24 h34
  let iso : G_K5mP3 ≃g B :=
    { toEquiv := eqv
      map_rel_iff' := by
        intro i j
        have hB_iff : ∀ x y : Fin 5, B.Adj x y ↔ x ≠ y ∧ ¬Bᶜ.Adj x y := fun x y => by
          simp only [compl_adj]; constructor
          · intro h; exact ⟨h.ne, fun hc => hc.2 h⟩
          · rintro ⟨hne, hnc⟩; by_contra h; exact hnc ⟨hne, h⟩
        rw [hB_iff, hC]
        fin_cases i <;> fin_cases j <;>
          simp [eqv, fin5Equiv, G_K5mP3, h01, h01.symm, h02, h02.symm, h03, h03.symm,
            h04, h04.symm, h12, h12.symm, h13, h13.symm, h14, h14.symm,
            h23, h23.symm, h24, h24.symm, h34, h34.symm] }
  exact pTree_of_iso iso.symm pTree_G_K5mP3

lemma pTree_of_compl_K5mK3 (B : SimpleGraph (Fin 5)) (v0 v1 v2 v3 v4 : Fin 5)
    (h01 : v0 ≠ v1) (h02 : v0 ≠ v2) (h03 : v0 ≠ v3) (h04 : v0 ≠ v4)
    (h12 : v1 ≠ v2) (h13 : v1 ≠ v3) (h14 : v1 ≠ v4)
    (h23 : v2 ≠ v3) (h24 : v2 ≠ v4) (h34 : v3 ≠ v4)
    (hC : ∀ u v : Fin 5, Bᶜ.Adj u v ↔
      (u = v2 ∧ v = v3) ∨ (u = v3 ∧ v = v2) ∨ (u = v2 ∧ v = v4) ∨ (u = v4 ∧ v = v2) ∨
      (u = v3 ∧ v = v4) ∨ (u = v4 ∧ v = v3)) :
    PTree B := by
  let eqv := fin5Equiv v0 v1 v2 v3 v4 h01 h02 h03 h04 h12 h13 h14 h23 h24 h34
  let iso : G_K5mK3 ≃g B :=
    { toEquiv := eqv
      map_rel_iff' := by
        intro i j
        have hB_iff : ∀ x y : Fin 5, B.Adj x y ↔ x ≠ y ∧ ¬Bᶜ.Adj x y := fun x y => by
          simp only [compl_adj]; constructor
          · intro h; exact ⟨h.ne, fun hc => hc.2 h⟩
          · rintro ⟨hne, hnc⟩; by_contra h; exact hnc ⟨hne, h⟩
        rw [hB_iff, hC]
        fin_cases i <;> fin_cases j <;>
          simp [eqv, fin5Equiv, G_K5mK3, h01, h01.symm, h02, h02.symm, h03, h03.symm,
            h04, h04.symm, h12, h12.symm, h13, h13.symm, h14, h14.symm,
            h23, h23.symm, h24, h24.symm, h34, h34.symm] }
  exact pTree_of_iso iso.symm pTree_G_K5mK3

lemma pTree_of_compl_Fan5 (B : SimpleGraph (Fin 5)) (v0 v1 v2 v3 v4 : Fin 5)
    (h01 : v0 ≠ v1) (h02 : v0 ≠ v2) (h03 : v0 ≠ v3) (h04 : v0 ≠ v4)
    (h12 : v1 ≠ v2) (h13 : v1 ≠ v3) (h14 : v1 ≠ v4)
    (h23 : v2 ≠ v3) (h24 : v2 ≠ v4) (h34 : v3 ≠ v4)
    (hC : ∀ u v : Fin 5, Bᶜ.Adj u v ↔
      (u = v1 ∧ v = v3) ∨ (u = v3 ∧ v = v1) ∨ (u = v2 ∧ v = v4) ∨ (u = v4 ∧ v = v2) ∨
      (u = v3 ∧ v = v4) ∨ (u = v4 ∧ v = v3)) :
    PTree B := by
  let eqv := fin5Equiv v0 v1 v2 v3 v4 h01 h02 h03 h04 h12 h13 h14 h23 h24 h34
  let iso : G_Fan5 ≃g B :=
    { toEquiv := eqv
      map_rel_iff' := by
        intro i j
        have hB_iff : ∀ x y : Fin 5, B.Adj x y ↔ x ≠ y ∧ ¬Bᶜ.Adj x y := fun x y => by
          simp only [compl_adj]; constructor
          · intro h; exact ⟨h.ne, fun hc => hc.2 h⟩
          · rintro ⟨hne, hnc⟩; by_contra h; exact hnc ⟨hne, h⟩
        rw [hB_iff, hC]
        fin_cases i <;> fin_cases j <;>
          simp [eqv, fin5Equiv, G_Fan5, h01, h01.symm, h02, h02.symm, h03, h03.symm,
            h04, h04.symm, h12, h12.symm, h13, h13.symm, h14, h14.symm,
            h23, h23.symm, h24, h24.symm, h34, h34.symm] }
  exact pTree_of_iso iso.symm pTree_G_Fan5

/-- Every 2-connected graph on `Fin 5` satisfies `PTree B` unconditionally! -/
theorem pTree_of_card_five (B : SimpleGraph (Fin 5)) (h2c : IsTwoConnected B) :
    PTree B := by
  classical
  -- Step 1: Discharge all cases already handled by our general theorems (`n_even ≤ 2`, `Δ ≤ 2`, odd-series)!
  let E := Finset.univ.filter (fun v : Fin 5 => Even (B.degree v))
  have hmemE : ∀ v : Fin 5, v ∈ E ↔ Even (B.degree v) := fun v => by simp [E]
  by_cases hE_lt3 : E.card < 3
  · have hcases : E.card = 0 ∨ E.card = 1 ∨ E.card = 2 := by omega
    rcases hcases with h0 | h1 | h2
    · have hodd : ∀ v : Fin 5, Odd (B.degree v) := fun v =>
        Nat.not_even_iff_odd.mp fun hv =>
          Finset.notMem_empty v (Finset.card_eq_zero.mp h0 ▸ (hmemE v).mpr hv)
      exact pTree_of_all_odd B hodd
    · obtain ⟨z, hz_eq⟩ := Finset.card_eq_one.mp h1
      have hz : Even (B.degree z) := (hmemE z).mp (hz_eq ▸ Finset.mem_singleton_self z)
      have hodd : ∀ v : Fin 5, v ≠ z → Odd (B.degree v) := fun v hvz =>
        Nat.not_even_iff_odd.mp fun hv =>
          hvz (Finset.mem_singleton.mp (hz_eq ▸ (hmemE v).mpr hv))
      exact pTree_of_one_even B h2c.2.1 (by simp) z hz hodd
    · obtain ⟨a, b, hab, hab_eq⟩ := Finset.card_eq_two.mp h2
      have ha : Even (B.degree a) := (hmemE a).mp (hab_eq ▸ Finset.mem_insert_self a {b})
      have hb : Even (B.degree b) :=
        (hmemE b).mp (hab_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
      have hodd : ∀ v : Fin 5, v ≠ a → v ≠ b → Odd (B.degree v) := fun v hva hvb =>
        Nat.not_even_iff_odd.mp fun hv => by
          have hm : v ∈ ({a, b} : Finset (Fin 5)) := hab_eq ▸ (hmemE v).mpr hv
          simp [hva, hvb] at hm
      exact pTree_of_two_even B h2c.2.1 hab ha hb hodd
  by_cases hmax2 : ∀ v : Fin 5, B.degree v ≤ 2
  · exact pTree_of_two_connected_max_deg_le_two B h2c hmax2
  by_cases hseries : ∀ w a b : Fin 5, B.degree w = 2 → B.Adj w a → B.Adj w b → a ≠ b → B.Adj a b
  · -- Remaining core: `3 ≤ E.card`, `∃ v, 3 ≤ B.degree v`, and every deg-2 vertex lies in a triangle!
    have hdeg_ge2 : ∀ v : Fin 5, 2 ≤ B.degree v := two_le_degree_of_isTwoConnected h2c
    have hdeg_le4 : ∀ v : Fin 5, B.degree v ≤ 4 := fun v => by
      have := B.degree_lt_card_verts v; rw [Fintype.card_fin] at this; omega
    -- Work in the complement graph `C := Bᶜ`! Every vertex has `C.degree v = 4 - B.degree v ≤ 2`!
    let C : SimpleGraph (Fin 5) := Bᶜ
    have hC_deg : ∀ v : Fin 5, C.degree v + B.degree v = 4 := by
      intro v
      rw [← C.card_neighborFinset_eq_degree, ← B.card_neighborFinset_eq_degree]
      have hd : Disjoint (C.neighborFinset v) (B.neighborFinset v) := by
        rw [Finset.disjoint_left]; intro u h1 h2
        rw [mem_neighborFinset] at h1 h2
        exact h1.2 h2
      have hu : C.neighborFinset v ∪ B.neighborFinset v = Finset.univ.erase v := by
        ext u
        simp only [Finset.mem_union, mem_neighborFinset, Finset.mem_erase, Finset.mem_univ,
          and_true, C, compl_adj]
        constructor
        · rintro (⟨hne, _⟩ | hadj)
          · exact hne.symm
          · exact hadj.ne.symm
        · intro huv
          by_cases hadj : B.Adj v u
          · exact Or.inr hadj
          · exact Or.inl ⟨huv.symm, hadj⟩
      rw [← Finset.card_union_of_disjoint hd, hu, Finset.card_erase_of_mem (Finset.mem_univ v),
          Finset.card_univ, Fintype.card_fin]
    have hC_deg_le2 : ∀ v : Fin 5, C.degree v ≤ 2 := fun v => by have := hC_deg v; have := hdeg_ge2 v; omega
    have hhand : ∑ v : Fin 5, C.degree v = 2 * C.edgeFinset.card := C.sum_degrees_eq_twice_card_edges
    have hmC_le5 : C.edgeFinset.card ≤ 5 := by
      have hsum_le : ∑ v : Fin 5, C.degree v ≤ 10 := by
        calc ∑ v : Fin 5, C.degree v ≤ ∑ _v : Fin 5, 2 := Finset.sum_le_sum fun v _ => hC_deg_le2 v
          _ = 10 := by simp
      omega
    -- Helper: pick remaining vertices of `Fin 5` cleanly!
    have hex_ne : ∀ (S : Finset (Fin 5)), S.card < 5 → ∃ x : Fin 5, x ∉ S := by
      intro S hS
      have hpos : 0 < (Finset.univ \ S).card := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ, Fintype.card_fin]; omega
      obtain ⟨x, hx⟩ := Finset.card_pos.mp hpos
      exact ⟨x, (Finset.mem_sdiff.mp hx).2⟩
    have hmC_cases : C.edgeFinset.card = 0 ∨ C.edgeFinset.card = 1 ∨ C.edgeFinset.card = 2 ∨
        C.edgeFinset.card = 3 ∨ C.edgeFinset.card = 4 ∨ C.edgeFinset.card = 5 := by omega
    rcases hmC_cases with hm0 | hm1 | hm2 | hm3 | hm4 | hm5
    · -- `mᶜ = 0`: `B = ⊤ = K_5`!
      have hB_top : B = ⊤ := by
        ext u v
        simp only [top_adj]
        constructor
        · exact fun h => h.ne
        · intro huv
          by_contra hnot
          have hmem : s(u, v) ∈ C.edgeFinset := mem_edgeFinset.mpr ⟨huv, hnot⟩
          rw [Finset.card_eq_zero.mp hm0] at hmem
          exact Finset.notMem_empty _ hmem
      rw [hB_top]
      exact pTree_of_complete (by simp)
    · -- `mᶜ = 1`: unique non-edge `{v3, v4}` → `B ≃g G_K5me`!
      obtain ⟨e0, he0_eq⟩ := Finset.card_eq_one.mp hm1
      have he0_mem : e0 ∈ C.edgeSet := mem_edgeFinset.mp (he0_eq ▸ Finset.mem_singleton_self e0)
      induction e0 using Sym2.ind with | _ v3 v4 =>
      have hv34 : v3 ≠ v4 := C.ne_of_adj he0_mem
      have hC_iff : ∀ u v : Fin 5, C.Adj u v ↔ (u = v3 ∧ v = v4) ∨ (u = v4 ∧ v = v3) := by
        intro u v
        rw [← mem_edgeSet, ← mem_edgeFinset, he0_eq, Finset.mem_singleton, Sym2.eq, Sym2.rel_iff']
        simp [Prod.mk.injEq]
      obtain ⟨v0, hv0⟩ := hex_ne {v3, v4} (by rw [Finset.card_pair hv34]; omega)
      have hv03 : v0 ≠ v3 := fun h => hv0 (by simp [h])
      have hv04 : v0 ≠ v4 := fun h => hv0 (by simp [h])
      obtain ⟨v1, hv1⟩ := hex_ne {v0, v3, v4} (by
        rw [Finset.card_insert_of_notMem hv0, Finset.card_pair hv34]; omega)
      have hv10 : v1 ≠ v0 := fun h => hv1 (by simp [h])
      have hv13 : v1 ≠ v3 := fun h => hv1 (by simp [h])
      have hv14 : v1 ≠ v4 := fun h => hv1 (by simp [h])
      obtain ⟨v2, hv2⟩ := hex_ne {v1, v0, v3, v4} (by
        rw [Finset.card_insert_of_notMem hv1, Finset.card_insert_of_notMem hv0, Finset.card_pair hv34]; omega)
      have hv21 : v2 ≠ v1 := fun h => hv2 (by simp [h])
      have hv20 : v2 ≠ v0 := fun h => hv2 (by simp [h])
      have hv23 : v2 ≠ v3 := fun h => hv2 (by simp [h])
      have hv24 : v2 ≠ v4 := fun h => hv2 (by simp [h])
      exact pTree_of_compl_K5me B v0 v1 v2 v3 v4 hv10.symm hv20.symm hv03 hv04 hv21.symm hv13 hv14 hv23 hv24 hv34 hC_iff
    · -- `mᶜ = 2`: two non-edges! If disjoint, `n_even = 1 < 3`; else they form `P_3` → `B ≃g G_K5mP3`!
      obtain ⟨e1, e2, he12, he_eq⟩ := Finset.card_eq_two.mp hm2
      have he1_mem : e1 ∈ C.edgeSet := mem_edgeFinset.mp (he_eq ▸ Finset.mem_insert_self e1 {e2})
      have he2_mem : e2 ∈ C.edgeSet :=
        mem_edgeFinset.mp (he_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self e2))
      induction e1 using Sym2.ind with | _ a b =>
      induction e2 using Sym2.ind with | _ c d =>
      have hab : a ≠ b := C.ne_of_adj he1_mem
      have hcd : c ≠ d := C.ne_of_adj he2_mem
      have hC_iff : ∀ u v : Fin 5, C.Adj u v ↔
          (u = a ∧ v = b) ∨ (u = b ∧ v = a) ∨ (u = c ∧ v = d) ∨ (u = d ∧ v = c) := by
        intro u v
        rw [← mem_edgeSet, ← mem_edgeFinset, he_eq, Finset.mem_insert, Finset.mem_singleton,
            Sym2.eq, Sym2.rel_iff', Sym2.eq, Sym2.rel_iff']
        simp only [Prod.mk.injEq, Prod.swap_prod_mk, or_assoc]
      -- Check whether `{a, b}` and `{c, d}` share a vertex!
      by_cases hshare : a = c ∨ a = d ∨ b = c ∨ b = d
      · -- They share a center `v4` with distinct neighbors `v2, v3` in `C`!
        have hex_P3 : ∃ v2 v3 v4 : Fin 5, v2 ≠ v3 ∧ v2 ≠ v4 ∧ v3 ≠ v4 ∧
            ∀ u v : Fin 5, C.Adj u v ↔
              (u = v2 ∧ v = v4) ∨ (u = v4 ∧ v = v2) ∨ (u = v3 ∧ v = v4) ∨ (u = v4 ∧ v = v3) := by
          rcases hshare with rfl | rfl | rfl | rfl
          · have hbd : b ≠ d := fun h => he12 (by subst h; rfl)
            refine ⟨b, d, a, hbd, hab.symm, hcd.symm, fun u v => ?_⟩
            rw [hC_iff]; constructor <;> rintro (h | h | h | h) <;>
              [exact Or.inr (Or.inl h); exact Or.inl h; exact Or.inr (Or.inr (Or.inr h)); exact Or.inr (Or.inr (Or.inl h));
               exact Or.inr (Or.inl h); exact Or.inl h; exact Or.inr (Or.inr (Or.inr h)); exact Or.inr (Or.inr (Or.inl h))]
          · have hbc : b ≠ c := fun h => he12 (by subst h; exact Sym2.eq_swap)
            refine ⟨b, c, a, hbc, hab.symm, hcd, fun u v => ?_⟩
            rw [hC_iff]; constructor <;> rintro (h | h | h | h) <;>
              [exact Or.inr (Or.inl h); exact Or.inl h; exact Or.inr (Or.inr (Or.inl h)); exact Or.inr (Or.inr (Or.inr h));
               exact Or.inr (Or.inl h); exact Or.inl h; exact Or.inr (Or.inr (Or.inl h)); exact Or.inr (Or.inr (Or.inr h))]
          · have had : a ≠ d := fun h => he12 (by subst h; exact Sym2.eq_swap)
            refine ⟨a, d, b, had, hab, hcd.symm, fun u v => ?_⟩
            rw [hC_iff]; constructor <;> rintro (h | h | h | h) <;>
              [exact Or.inl h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr (Or.inr h)); exact Or.inr (Or.inr (Or.inl h));
               exact Or.inl h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr (Or.inr h)); exact Or.inr (Or.inr (Or.inl h))]
          · have hac : a ≠ c := fun h => he12 (by subst h; rfl)
            exact ⟨a, c, b, hac, hab, hcd, hC_iff⟩
        rcases hex_P3 with ⟨v2, v3, v4, hv23, hv24, hv34, hC_p3⟩
        obtain ⟨v0, hv0⟩ := hex_ne {v2, v3, v4} (by
          rw [Finset.card_insert_of_notMem (by simp [hv23, hv24]), Finset.card_pair hv34]; omega)
        have hv02 : v0 ≠ v2 := fun h => hv0 (by simp [h])
        have hv03 : v0 ≠ v3 := fun h => hv0 (by simp [h])
        have hv04 : v0 ≠ v4 := fun h => hv0 (by simp [h])
        obtain ⟨v1, hv1⟩ := hex_ne {v0, v2, v3, v4} (by
          rw [Finset.card_insert_of_notMem hv0,
              Finset.card_insert_of_notMem (by simp [hv23, hv24]), Finset.card_pair hv34]; omega)
        have hv10 : v1 ≠ v0 := fun h => hv1 (by simp [h])
        have hv12 : v1 ≠ v2 := fun h => hv1 (by simp [h])
        have hv13 : v1 ≠ v3 := fun h => hv1 (by simp [h])
        have hv14 : v1 ≠ v4 := fun h => hv1 (by simp [h])
        exact pTree_of_compl_K5mP3 B v0 v1 v2 v3 v4 hv10.symm hv02 hv03 hv04 hv12 hv13 hv14 hv23 hv24 hv34 hC_p3
      · -- Disjoint non-edges `{a, b}` and `{c, d}`: `a, b, c, d` all have `C.degree = 1` ⇒ `B.degree = 3` (odd)!
        push Not at hshare
        rcases hshare with ⟨hac, had, hbc, hbd⟩
        have hC_deg1 : ∀ x ∈ ({a, b, c, d} : Finset (Fin 5)), C.degree x = 1 := by
          intro x hx
          rw [← C.card_neighborFinset_eq_degree]
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl | rfl
          · have heq : C.neighborFinset x = {b} := by
              ext u; rw [mem_neighborFinset, hC_iff, Finset.mem_singleton]
              constructor
              · rintro (⟨_, rfl⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩)
                · rfl
                · exact absurd h hab
                · exact absurd h hac
                · exact absurd h had
              · rintro rfl; exact Or.inl ⟨rfl, rfl⟩
            rw [heq, Finset.card_singleton]
          · have heq : C.neighborFinset x = {a} := by
              ext u; rw [mem_neighborFinset, hC_iff, Finset.mem_singleton]
              constructor
              · rintro (⟨h, _⟩ | ⟨_, rfl⟩ | ⟨h, _⟩ | ⟨h, _⟩)
                · exact absurd h hab.symm
                · rfl
                · exact absurd h hbc
                · exact absurd h hbd
              · rintro rfl; exact Or.inr (Or.inl ⟨rfl, rfl⟩)
            rw [heq, Finset.card_singleton]
          · have heq : C.neighborFinset x = {d} := by
              ext u; rw [mem_neighborFinset, hC_iff, Finset.mem_singleton]
              constructor
              · rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨_, rfl⟩ | ⟨h, _⟩)
                · exact absurd h hac.symm
                · exact absurd h hbc.symm
                · rfl
                · exact absurd h hcd
              · rintro rfl; exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
            rw [heq, Finset.card_singleton]
          · have heq : C.neighborFinset x = {c} := by
              ext u; rw [mem_neighborFinset, hC_iff, Finset.mem_singleton]
              constructor
              · rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, rfl⟩)
                · exact absurd h had.symm
                · exact absurd h hbd.symm
                · exact absurd h hcd.symm
                · rfl
              · rintro rfl; exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))
            rw [heq, Finset.card_singleton]
        have hE_disj : Disjoint E ({a, b, c, d} : Finset (Fin 5)) := by
          rw [Finset.disjoint_left]; intro x hxE hx4
          have h1 := hC_deg1 x hx4
          have h2 := hC_deg x
          have hev := (hmemE x).mp hxE
          rcases hev with ⟨t, ht⟩; omega
        have h4_card : ({a, b, c, d} : Finset (Fin 5)).card = 4 := by
          rw [Finset.card_insert_of_notMem (by simp [hab, hac, had]),
              Finset.card_insert_of_notMem (by simp [hbc, hbd]),
              Finset.card_pair hcd]
        have hsum_le5 : E.card + 4 ≤ 5 := by
          rw [← h4_card, ← Finset.card_union_of_disjoint hE_disj]
          exact le_trans (Finset.card_le_univ _) (by simp)
        omega
    · -- `mᶜ = 3`: `∑ C.degree v = 6` with `C.degree v ≤ 2`, so either `K_3`, `P_4`, or `P_3 + K_2`!
      -- Pick a vertex `u` with `C.degree u = 2` (exists since `∑ = 6 > 5`)!
      have hex_deg2 : ∃ u : Fin 5, C.degree u = 2 := by
        by_contra hall
        push Not at hall
        have hle1 : ∀ v : Fin 5, C.degree v ≤ 1 := fun v => by have := hC_deg_le2 v; have := hall v; omega
        have hsum : ∑ v : Fin 5, C.degree v ≤ 5 := by
          calc ∑ v : Fin 5, C.degree v ≤ ∑ _v : Fin 5, 1 := Finset.sum_le_sum fun v _ => hle1 v
            _ = 5 := by simp
        omega
      obtain ⟨w, hw_deg2⟩ := hex_deg2
      have hcard_nw : (C.neighborFinset w).card = 2 := by rw [C.card_neighborFinset_eq_degree, hw_deg2]
      obtain ⟨a, b, hab, hnw_eq⟩ := Finset.card_eq_two.mp hcard_nw
      have hwa : C.Adj w a := (mem_neighborFinset C w a).mp (hnw_eq ▸ Finset.mem_insert_self a {b})
      have hwb : C.Adj w b :=
        (mem_neighborFinset C w b).mp (hnw_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
      -- The 3rd edge `e3` of `C` is the unique element of `C.edgeFinset \ {s(w, a), s(w, b)}`!
      have hne_wa_wb : s(w, a) ≠ s(w, b) := by
        intro h; simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at h
        rcases h with ⟨_, h1⟩ | ⟨h1, _⟩
        · exact hab h1
        · exact hwb.ne h1
      have hsub2 : ({s(w, a), s(w, b)} : Finset (Sym2 (Fin 5))) ⊆ C.edgeFinset := by
        intro e he; simp only [Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl <;> exact mem_edgeFinset.mpr (by assumption)
      have hrem1 : (C.edgeFinset \ {s(w, a), s(w, b)}).card = 1 := by
        rw [Finset.card_sdiff_of_subset hsub2, Finset.card_pair hne_wa_wb, hm3]
      obtain ⟨e3, he3_eq⟩ := Finset.card_eq_one.mp hrem1
      have he3_sdiff : e3 ∈ C.edgeFinset \ {s(w, a), s(w, b)} := he3_eq ▸ Finset.mem_singleton_self e3
      have he3_mem : e3 ∈ C.edgeSet := mem_edgeFinset.mp (Finset.mem_sdiff.mp he3_sdiff).1
      have he3_ne_wa : e3 ≠ s(w, a) := fun h => (Finset.mem_sdiff.mp he3_sdiff).2 (by simp [h])
      have he3_ne_wb : e3 ≠ s(w, b) := fun h => (Finset.mem_sdiff.mp he3_sdiff).2 (by simp [h])
      have hC_edges3 : C.edgeFinset = {s(w, a), s(w, b), e3} := by
        ext e
        by_cases h : e ∈ ({s(w, a), s(w, b)} : Finset (Sym2 (Fin 5)))
        · simp only [Finset.mem_insert, Finset.mem_singleton] at h ⊢
          rcases h with rfl | rfl
          · exact ⟨fun _ => Or.inl rfl, fun _ => mem_edgeFinset.mpr hwa⟩
          · exact ⟨fun _ => Or.inr (Or.inl rfl), fun _ => mem_edgeFinset.mpr hwb⟩
        · have h1 : e ∈ C.edgeFinset ↔ e ∈ C.edgeFinset \ {s(w, a), s(w, b)} := by simp [h]
          rw [h1, he3_eq, Finset.mem_singleton]
          simp only [Finset.mem_insert, Finset.mem_singleton] at h ⊢
          push Not at h
          exact ⟨fun heq => Or.inr (Or.inr heq),
            fun h' => by rcases h' with h' | h' | h' <;> [exact absurd h' h.1; exact absurd h' h.2; exact h']⟩
      induction e3 using Sym2.ind with | _ c d =>
      have hcd : c ≠ d := C.ne_of_adj he3_mem
      have hcw : c ≠ w := by
        intro h; subst h
        have hd_mem : d ∈ C.neighborFinset c := (mem_neighborFinset C c d).mpr he3_mem
        rw [hnw_eq, Finset.mem_insert, Finset.mem_singleton] at hd_mem
        rcases hd_mem with rfl | rfl <;> [exact he3_ne_wa rfl; exact he3_ne_wb rfl]
      have hdw : d ≠ w := by
        intro h; subst h
        have hc_mem : c ∈ C.neighborFinset d := (mem_neighborFinset C d c).mpr he3_mem.symm
        rw [hnw_eq, Finset.mem_insert, Finset.mem_singleton] at hc_mem
        rcases hc_mem with rfl | rfl <;> [exact he3_ne_wa Sym2.eq_swap; exact he3_ne_wb Sym2.eq_swap]
      have hC_iff : ∀ u v : Fin 5, C.Adj u v ↔
          (u = w ∧ v = a) ∨ (u = a ∧ v = w) ∨ (u = w ∧ v = b) ∨ (u = b ∧ v = w) ∨
          (u = c ∧ v = d) ∨ (u = d ∧ v = c) := by
        intro u v
        rw [← mem_edgeSet, ← mem_edgeFinset, hC_edges3]
        simp only [Finset.mem_insert, Finset.mem_singleton, Sym2.eq, Sym2.rel_iff',
          Prod.mk.injEq, Prod.swap_prod_mk, or_assoc]
      -- Split on how `{c, d}` intersects `{a, b}`: both (`K_3`), one (`P_4`), or none (`P_3 + K_2`)!
      by_cases hboth : (c = a ∧ d = b) ∨ (c = b ∧ d = a)
      · -- `C = K_3` on `{w, a, b}` → `B ≃g G_K5mK3`!
        obtain ⟨v0, hv0⟩ := hex_ne {w, a, b} (by
          rw [Finset.card_insert_of_notMem (by simp [hwa.ne, hwb.ne]), Finset.card_pair hab]; omega)
        have hv0w : v0 ≠ w := fun h => hv0 (by simp [h])
        have hv0a : v0 ≠ a := fun h => hv0 (by simp [h])
        have hv0b : v0 ≠ b := fun h => hv0 (by simp [h])
        obtain ⟨v1, hv1⟩ := hex_ne {v0, w, a, b} (by
          rw [Finset.card_insert_of_notMem hv0,
              Finset.card_insert_of_notMem (by simp [hwa.ne, hwb.ne]), Finset.card_pair hab]; omega)
        have hv10 : v1 ≠ v0 := fun h => hv1 (by simp [h])
        have hv1w : v1 ≠ w := fun h => hv1 (by simp [h])
        have hv1a : v1 ≠ a := fun h => hv1 (by simp [h])
        have hv1b : v1 ≠ b := fun h => hv1 (by simp [h])
        have hC_k3 : ∀ u v : Fin 5, C.Adj u v ↔
            (u = w ∧ v = a) ∨ (u = a ∧ v = w) ∨ (u = w ∧ v = b) ∨ (u = b ∧ v = w) ∨
            (u = a ∧ v = b) ∨ (u = b ∧ v = a) := by
          intro u v; rw [hC_iff]
          rcases hboth with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rfl
          · constructor <;> rintro (h | h | h | h | h | h)
            · exact Or.inl h
            · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr (Or.inl h))
            · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
            · exact Or.inl h
            · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr (Or.inl h))
            · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
        exact pTree_of_compl_K5mK3 B v0 v1 w a b hv10.symm hv0w hv0a hv0b hv1w hv1a hv1b hwa.ne hwb.ne hab hC_k3
      · by_cases hone : c = a ∨ c = b ∨ d = a ∨ d = b
        · -- `C = P_4`: edges `(1, 3), (3, 4), (4, 2)` in `G_Fan5`!
          have hex_P4 : ∃ v1 v2 v3 v4 : Fin 5,
              v1 ≠ v2 ∧ v1 ≠ v3 ∧ v1 ≠ v4 ∧ v2 ≠ v3 ∧ v2 ≠ v4 ∧ v3 ≠ v4 ∧
              ∀ u v : Fin 5, C.Adj u v ↔
                (u = v1 ∧ v = v3) ∨ (u = v3 ∧ v = v1) ∨
                (u = v2 ∧ v = v4) ∨ (u = v4 ∧ v = v2) ∨
                (u = v3 ∧ v = v4) ∨ (u = v4 ∧ v = v3) := by
            rcases hone with rfl | rfl | rfl | rfl
            · have hdb : d ≠ b := fun h => hboth (Or.inl ⟨rfl, h⟩)
              refine ⟨d, b, c, w, hdb, hcd.symm, hdw, hab.symm, hwb.ne.symm, hwa.ne.symm, fun u v => ?_⟩
              rw [hC_iff]
              constructor <;> rintro (h | h | h | h | h | h)
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
              · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
              · exact Or.inr (Or.inr (Or.inl h))
              · exact Or.inr (Or.inl h)
              · exact Or.inl h
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
              · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
              · exact Or.inr (Or.inr (Or.inl h))
              · exact Or.inr (Or.inl h)
              · exact Or.inl h
            · have hda : d ≠ a := fun h => hboth (Or.inr ⟨rfl, h⟩)
              refine ⟨d, a, c, w, hda, hcd.symm, hdw, hab, hwa.ne.symm, hwb.ne.symm, fun u v => ?_⟩
              rw [hC_iff]
              constructor <;> rintro (h | h | h | h | h | h)
              · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
              · exact Or.inr (Or.inr (Or.inl h))
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
              · exact Or.inr (Or.inl h)
              · exact Or.inl h
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
              · exact Or.inr (Or.inl h)
              · exact Or.inl h
              · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
              · exact Or.inr (Or.inr (Or.inl h))
            · have hcb : c ≠ b := fun h => hboth (Or.inr ⟨h, rfl⟩)
              refine ⟨c, b, d, w, hcb, hcd, hcw, hab.symm, hwb.ne.symm, hwa.ne.symm, fun u v => ?_⟩
              rw [hC_iff]
              constructor <;> rintro (h | h | h | h | h | h)
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
              · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
              · exact Or.inr (Or.inr (Or.inl h))
              · exact Or.inl h
              · exact Or.inr (Or.inl h)
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))
              · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
              · exact Or.inr (Or.inr (Or.inl h))
              · exact Or.inr (Or.inl h)
              · exact Or.inl h
            · have hca : c ≠ a := fun h => hboth (Or.inl ⟨h, rfl⟩)
              refine ⟨c, a, d, w, hca, hcd, hcw, hab, hwa.ne.symm, hwb.ne.symm, fun u v => ?_⟩
              rw [hC_iff]
              constructor <;> rintro (h | h | h | h | h | h)
              · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
              · exact Or.inr (Or.inr (Or.inl h))
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
              · exact Or.inl h
              · exact Or.inr (Or.inl h)
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))
              · exact Or.inr (Or.inl h)
              · exact Or.inl h
              · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
              · exact Or.inr (Or.inr (Or.inl h))
          rcases hex_P4 with ⟨v1, v2, v3, v4, h12, h13, h14, h23, h24, h34, hC_p4⟩
          obtain ⟨v0, hv0⟩ := hex_ne {v1, v2, v3, v4} (by
            rw [Finset.card_insert_of_notMem (by simp [h12, h13, h14]),
                Finset.card_insert_of_notMem (by simp [h23, h24]), Finset.card_pair h34]; omega)
          have h01 : v0 ≠ v1 := fun h => hv0 (by simp [h])
          have h02 : v0 ≠ v2 := fun h => hv0 (by simp [h])
          have h03 : v0 ≠ v3 := fun h => hv0 (by simp [h])
          have h04 : v0 ≠ v4 := fun h => hv0 (by simp [h])
          exact pTree_of_compl_Fan5 B v0 v1 v2 v3 v4 h01 h02 h03 h04 h12 h13 h14 h23 h24 h34 hC_p4
        · -- `C = P_3 + K_2`: `w` has `B.degree w = 2` with neighbors `c, d`, and `¬ B.Adj c d`, contradicting `hseries`!
          push Not at hone
          rcases hone with ⟨hca, hcb, hda, hdb⟩
          have hw_Bdeg : B.degree w = 2 := by have := hC_deg w; omega
          have hwc_B : B.Adj w c := by
            by_contra hnot
            have : C.Adj w c := ⟨hcw.symm, hnot⟩
            rw [hC_iff] at this
            rcases this with ⟨_, h⟩ | ⟨h, _⟩ | ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;>
              [exact hca h; exact hwa.ne h; exact hcb h; exact hwb.ne h; exact hcw h.symm; exact hdw h.symm]
          have hwd_B : B.Adj w d := by
            by_contra hnot
            have : C.Adj w d := ⟨hdw.symm, hnot⟩
            rw [hC_iff] at this
            rcases this with ⟨_, h⟩ | ⟨h, _⟩ | ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;>
              [exact hda h; exact hwa.ne h; exact hdb h; exact hwb.ne h; exact hcw h.symm; exact hdw h.symm]
          exact absurd (hseries w c d hw_Bdeg hwc_B hwd_B hcd) he3_mem.2
    · -- `mᶜ = 4`: `∑ C.degree v = 8`, `C.degree v ≤ 2` ⇒ EITHER `(2,2,2,2,0)` (`B-z` disconnected!) OR `(2,2,2,1,1)` (`hseries` fails!)!
      by_cases hex0 : ∃ z : Fin 5, C.degree z = 0
      · -- `C.degree z = 0`: the other 4 vertices all have `C.degree = 2` ⇒ `B.degree = 2`!
        -- In `B - z`, every vertex has degree `1` (`2K_2`), so `B - z` is DISCONNECTED!
        obtain ⟨z, hz0⟩ := hex0
        have hdeg_ne : ∀ v : Fin 5, v ≠ z → C.degree v = 2 := by
          intro v hvz
          by_contra hne
          have hlt : C.degree v ≤ 1 := by have := hC_deg_le2 v; omega
          have hsum_le : ∑ u : Fin 5, C.degree u ≤ 7 := by
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ z), hz0, zero_add,
                ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hvz, Finset.mem_univ v⟩)]
            have hrest : ∑ u ∈ (Finset.univ.erase z).erase v, C.degree u ≤ 6 := by
              calc ∑ u ∈ (Finset.univ.erase z).erase v, C.degree u
                  ≤ ∑ _u ∈ (Finset.univ.erase z).erase v, 2 :=
                    Finset.sum_le_sum fun u _ => hC_deg_le2 u
                _ = 2 * ((Finset.univ.erase z).erase v).card := by simp [mul_comm]
                _ = 6 := by
                    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hvz, Finset.mem_univ v⟩),
                        Finset.card_erase_of_mem (Finset.mem_univ z), Finset.card_univ, Fintype.card_fin]
            omega
          omega
        -- Every vertex `v ≠ z` has `B.degree v = 2`, and `B.Adj z v` (since `C.degree z = 0`),
        -- so `v` has ONLY ONE neighbor in `B - z`!
        have hBz_adj : ∀ v : Fin 5, v ≠ z → B.Adj z v := by
          intro v hvz
          by_contra hnot
          have hmem : v ∈ C.neighborFinset z := (mem_neighborFinset C z v).mpr ⟨hvz.symm, hnot⟩
          have hpos : 0 < (C.neighborFinset z).card := Finset.card_pos.mpr ⟨v, hmem⟩
          rw [C.card_neighborFinset_eq_degree] at hpos; omega
        let Bz := B.induce ({z}ᶜ : Set (Fin 5))
        have hBz_deg1 : ∀ x : ({z}ᶜ : Set (Fin 5)), Bz.degree x = 1 := by
          intro x
          have hBdeg2 : B.degree x.val = 2 := by have := hC_deg x.val; have := hdeg_ne x.val x.property; omega
          rw [← Bz.card_neighborFinset_eq_degree]
          have hbi : (Bz.neighborFinset x).card = ((B.neighborFinset x.val).erase z).card := by
            refine Finset.card_bij (fun y _ => y.val) ?_ ?_ ?_
            · intro y hy; rw [mem_neighborFinset] at hy
              exact Finset.mem_erase.mpr ⟨y.property, (mem_neighborFinset B _ _).mpr hy⟩
            · intro y₁ _ y₂ _ h; exact Subtype.ext h
            · intro u hu; rw [Finset.mem_erase, mem_neighborFinset] at hu
              exact ⟨⟨u, hu.1⟩, (mem_neighborFinset Bz _ _).mpr hu.2, rfl⟩
          rw [hbi, Finset.card_erase_of_mem ((mem_neighborFinset B _ _).mpr (hBz_adj x.val x.property).symm),
              B.card_neighborFinset_eq_degree, hBdeg2]
        -- A connected 1-regular graph on 4 vertices is impossible!
        have hBz_conn : Bz.Connected := h2c.2.2 z
        have hcard_Bz : Fintype.card ({z}ᶜ : Set (Fin 5)) = 4 := by
          rw [Fintype.card_of_subtype (Finset.univ.erase z) (fun u => by simp),
              Finset.card_erase_of_mem (Finset.mem_univ z), Finset.card_univ, Fintype.card_fin]
        obtain ⟨x0⟩ := hBz_conn.nonempty
        obtain ⟨x1, hx1_mem⟩ := Finset.card_pos.mp (by rw [Bz.card_neighborFinset_eq_degree, hBz_deg1 x0]; omega)
        have hx01 : Bz.Adj x0 x1 := (mem_neighborFinset Bz x0 x1).mp hx1_mem
        have huniq_nbr : ∀ a b c : ({z}ᶜ : Set (Fin 5)), Bz.Adj a b → Bz.Adj a c → b = c := by
          intro a b c hab hac
          have hcard1 : (Bz.neighborFinset a).card = 1 := by rw [Bz.card_neighborFinset_eq_degree, hBz_deg1 a]
          obtain ⟨u, hu⟩ := Finset.card_eq_one.mp hcard1
          have hb : b = u := Finset.mem_singleton.mp (hu ▸ (mem_neighborFinset Bz a b).mpr hab)
          have hc : c = u := Finset.mem_singleton.mp (hu ▸ (mem_neighborFinset Bz a c).mpr hac)
          exact hb.trans hc.symm
        have hreach_sub' : ∀ x : ({z}ᶜ : Set (Fin 5)), x = x0 ∨ x = x1 := by
          intro x
          obtain ⟨q⟩ := hBz_conn x0 x
          have haux : ∀ {a b : ({z}ᶜ : Set (Fin 5))} (r : Bz.Walk a b),
              (a = x0 ∨ a = x1) → (b = x0 ∨ b = x1) := by
            intro a b r
            induction r with
            | nil => exact id
            | @cons a₁ a₂ a₃ h12 r' ih' =>
              intro ha1
              apply ih'
              rcases ha1 with h | h
              · rw [h] at h12; exact Or.inr (huniq_nbr x0 a₂ x1 h12 hx01)
              · rw [h] at h12; exact Or.inl (huniq_nbr x1 a₂ x0 h12 hx01.symm)
          exact haux q (Or.inl rfl)
        have hle2 : Fintype.card ({z}ᶜ : Set (Fin 5)) ≤ 2 := by
          calc Fintype.card ({z}ᶜ : Set (Fin 5))
              = (Finset.univ : Finset ({z}ᶜ : Set (Fin 5))).card := rfl
            _ ≤ ({x0, x1} : Finset _).card := Finset.card_le_card fun x _ => by
                simp [hreach_sub' x]
            _ ≤ 2 := Finset.card_le_two
        omega
      · -- No vertex has `C.degree = 0`, so `∑ C.degree v = 8` with `1 ≤ C.degree v ≤ 2` ⇒
        -- there exists a vertex `x` with `C.degree x = 1`!
        push Not at hex0
        have hex1 : ∃ x : Fin 5, C.degree x = 1 := by
          by_contra hall
          push Not at hall
          have hge2 : ∀ v : Fin 5, C.degree v = 2 := fun v => by
            have := hC_deg_le2 v; have := hex0 v; have := hall v; omega
          have hsum : ∑ v : Fin 5, C.degree v = 10 := by
            simp [hge2]
          omega
        obtain ⟨x, hx1⟩ := hex1
        obtain ⟨w, hw_mem⟩ := Finset.card_pos.mp (by rw [C.card_neighborFinset_eq_degree, hx1]; omega)
        have hxw : C.Adj x w := (mem_neighborFinset C x w).mp hw_mem
        -- Wait: could `C.degree w = 1` too (so `xw` is an isolated edge of `C` and the other 3 vertices form `K_3`)?
        -- YES (`K_3 + K_2`)! Either way, there is a deg-2 vertex `w'` of `C`!
        -- Actually even simpler: check if `C.degree w = 1` (`K_3 + K_2`!) vs `C.degree w = 2` (`P_5`!)!
        by_cases hw1 : C.degree w = 1
        · -- `x - w` is a `K_2` component of `C`, and the other 3 vertices `{u1, u2, u3}` have `C.degree = 2`!
          -- Pick ANY `u1 ∉ {x, w}`: its 2 neighbors in `B` are `{x, w}`, and `¬ B.Adj x w` (since `C.Adj x w`)!
          obtain ⟨u1, hu1⟩ := hex_ne {x, w} (by rw [Finset.card_pair hxw.ne]; omega)
          have hu1x : u1 ≠ x := fun h => hu1 (by simp [h])
          have hu1w : u1 ≠ w := fun h => hu1 (by simp [h])
          have hsum_rest : ∑ v ∈ (Finset.univ.erase x).erase w, C.degree v = 6 := by
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x), hx1,
                ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hxw.ne.symm, Finset.mem_univ w⟩), hw1] at hhand
            omega
          have hu1_Cdeg2 : C.degree u1 = 2 := by
            by_contra hne
            have hle1 : C.degree u1 ≤ 1 := by have := hC_deg_le2 u1; omega
            have hu1_mem : u1 ∈ (Finset.univ.erase x).erase w :=
              Finset.mem_erase.mpr ⟨hu1w, Finset.mem_erase.mpr ⟨hu1x, Finset.mem_univ u1⟩⟩
            rw [← Finset.add_sum_erase _ _ hu1_mem] at hsum_rest
            have h2 : ∑ v ∈ ((Finset.univ.erase x).erase w).erase u1, C.degree v ≤ 4 := by
              calc ∑ v ∈ ((Finset.univ.erase x).erase w).erase u1, C.degree v
                  ≤ ∑ _v ∈ ((Finset.univ.erase x).erase w).erase u1, 2 :=
                    Finset.sum_le_sum fun v _ => hC_deg_le2 v
                _ = 2 * (((Finset.univ.erase x).erase w).erase u1).card := by simp [mul_comm]
                _ = 4 := by
                    rw [Finset.card_erase_of_mem hu1_mem,
                        Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hxw.ne.symm, Finset.mem_univ w⟩),
                        Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ, Fintype.card_fin]
            omega
          have hu1_Bdeg2 : B.degree u1 = 2 := by have := hC_deg u1; omega
          have hx_uniq : ∀ v, C.Adj x v → v = w := by
            intro v hxv
            have hc1 : (C.neighborFinset x).card = 1 := by rw [C.card_neighborFinset_eq_degree, hx1]
            obtain ⟨z0, hz0⟩ := Finset.card_eq_one.mp hc1
            have h1 := Finset.mem_singleton.mp (hz0 ▸ (mem_neighborFinset C x w).mpr hxw)
            have h2 := Finset.mem_singleton.mp (hz0 ▸ (mem_neighborFinset C x v).mpr hxv)
            exact h2.trans h1.symm
          have hw_uniq : ∀ v, C.Adj w v → v = x := by
            intro v hwv
            have hc1 : (C.neighborFinset w).card = 1 := by rw [C.card_neighborFinset_eq_degree, hw1]
            obtain ⟨z0, hz0⟩ := Finset.card_eq_one.mp hc1
            have h1 := Finset.mem_singleton.mp (hz0 ▸ (mem_neighborFinset C w x).mpr hxw.symm)
            have h2 := Finset.mem_singleton.mp (hz0 ▸ (mem_neighborFinset C w v).mpr hwv)
            exact h2.trans h1.symm
          have hB_u1x : B.Adj u1 x := by
            by_contra hnot; exact hu1w (hx_uniq u1 ⟨hu1x.symm, fun h => hnot h.symm⟩)
          have hB_u1w : B.Adj u1 w := by
            by_contra hnot; exact hu1x (hw_uniq u1 ⟨hu1w.symm, fun h => hnot h.symm⟩)
          exact absurd (hseries u1 x w hu1_Bdeg2 hB_u1x hB_u1w hxw.ne) hxw.2
        · -- `C.degree w = 2`! Let `y` be the other neighbor of `w` in `C`, and `{u, v}` the other 2 vertices!
          have hw2 : C.degree w = 2 := by have := hC_deg_le2 w; have := hex0 w; omega
          have hw_Bdeg2 : B.degree w = 2 := by have := hC_deg w; omega
          have hcard_nw : (C.neighborFinset w).card = 2 := by rw [C.card_neighborFinset_eq_degree, hw2]
          have hcard_nw_er : ((C.neighborFinset w).erase x).card = 1 := by
            rw [Finset.card_erase_of_mem ((mem_neighborFinset C w x).mpr hxw.symm), hcard_nw]
          obtain ⟨y, hy_eq⟩ := Finset.card_eq_one.mp hcard_nw_er
          have hy_mem : y ∈ (C.neighborFinset w).erase x := hy_eq ▸ Finset.mem_singleton_self y
          have hyx : y ≠ x := (Finset.mem_erase.mp hy_mem).1
          have hwy : C.Adj w y := (mem_neighborFinset C w y).mp (Finset.mem_erase.mp hy_mem).2
          have hnw_pair : C.neighborFinset w = {x, y} := by
            ext v
            by_cases hvx : v = x
            · subst hvx; simp [mem_neighborFinset, hxw.symm]
            · have h1 : v ∈ (C.neighborFinset w).erase x ↔ v ∈ C.neighborFinset w := by simp [hvx]
              rw [← h1, hy_eq]; simp [hvx]
          -- Let `{u, v}` be the 2 vertices of `B.neighborFinset w` (`= Finset.univ \ {w, x, y}`)!
          have hcard_Bnw : (B.neighborFinset w).card = 2 := by rw [B.card_neighborFinset_eq_degree, hw_Bdeg2]
          obtain ⟨u, v, huv, hBnw_eq⟩ := Finset.card_eq_two.mp hcard_Bnw
          have hwu : B.Adj w u := (mem_neighborFinset B w u).mp (hBnw_eq ▸ Finset.mem_insert_self u {v})
          have hwv : B.Adj w v :=
            (mem_neighborFinset B w v).mp (hBnw_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self v))
          -- Prove `C.Adj u v` (contradicting `hseries w u v`)!
          have hBuv : B.Adj u v := hseries w u v hw_Bdeg2 hwu hwv huv
          have hnotCuv : ¬ C.Adj u v := fun h => h.2 hBuv
          -- Since `x` has ONLY neighbor `w` in `C`, and `w` has ONLY neighbors `{x, y}`,
          -- every edge of `C` OTHER than `s(x, w)` and `s(w, y)` must connect two vertices in `{y, u, v}`!
          -- Since `¬ C.Adj u v`, the ONLY possible remaining edges in `{y, u, v}` are `s(y, u)` and `s(y, v)` —
          -- but `C.degree y ≤ 2` and `y` ALREADY has edge `s(w, y)`, so `y` can have AT MOST ONE of `{s(y, u), s(y, v)}`!
          -- Therefore `C.edgeFinset.card ≤ 3`, contradicting `hm4 : C.edgeFinset.card = 4`!!
          have hx_uniq : ∀ z, C.Adj x z → z = w := by
            intro z hxz
            have hc1 : (C.neighborFinset x).card = 1 := by rw [C.card_neighborFinset_eq_degree, hx1]
            obtain ⟨z0, hz0⟩ := Finset.card_eq_one.mp hc1
            have h1 := Finset.mem_singleton.mp (hz0 ▸ (mem_neighborFinset C x w).mpr hxw)
            have h2 := Finset.mem_singleton.mp (hz0 ▸ (mem_neighborFinset C x z).mpr hxz)
            exact h2.trans h1.symm
          have hux : u ≠ x := fun h => hxw.2 (h ▸ hwu.symm)
          have hvx : v ≠ x := fun h => hxw.2 (h ▸ hwv.symm)
          have huy : u ≠ y := fun h => hwy.2 (h ▸ hwu)
          have hvy : v ≠ y := fun h => hwy.2 (h ▸ hwv)
          have hall5 : ∀ z : Fin 5, z = w ∨ z = x ∨ z = y ∨ z = u ∨ z = v := by
            intro z
            by_cases hzw : z = w
            · exact Or.inl hzw
            · by_cases hBz : B.Adj w z
              · have hm : z ∈ ({u, v} : Finset (Fin 5)) := hBnw_eq ▸ (mem_neighborFinset B w z).mpr hBz
                simp only [Finset.mem_insert, Finset.mem_singleton] at hm
                rcases hm with rfl | rfl <;> tauto
              · have hm : z ∈ ({x, y} : Finset (Fin 5)) :=
                  hnw_pair ▸ (mem_neighborFinset C w z).mpr ⟨Ne.symm hzw, hBz⟩
                simp only [Finset.mem_insert, Finset.mem_singleton] at hm
                rcases hm with rfl | rfl <;> tauto
          -- Count `C.degree u + C.degree v`: every C-neighbor of `u` (or `v`) MUST be `y`!
          have hCu_sub : C.neighborFinset u ⊆ {y} := by
            intro z hz; rw [mem_neighborFinset] at hz; rw [Finset.mem_singleton]
            rcases hall5 z with rfl | rfl | rfl | rfl | rfl
            · exact absurd hwu.symm hz.2
            · exact absurd (hx_uniq u hz.symm) hwu.ne.symm
            · rfl
            · exact absurd rfl hz.ne
            · exact absurd hz hnotCuv
          have hCv_sub : C.neighborFinset v ⊆ {y} := by
            intro z hz; rw [mem_neighborFinset] at hz; rw [Finset.mem_singleton]
            rcases hall5 z with rfl | rfl | rfl | rfl | rfl
            · exact absurd hwv.symm hz.2
            · exact absurd (hx_uniq v hz.symm) hwv.ne.symm
            · rfl
            · exact absurd hz.symm hnotCuv
            · exact absurd rfl hz.ne
          -- So `C.degree u ≤ 1`, `C.degree v ≤ 1`, AND `y` has `w ∈ C.neighborFinset y`,
          -- wait: `C.degree u = 1 ∧ C.degree v = 1` would give `y` THREE neighbors `{w, u, v}` in `C`!
          have hCu_eq1 : C.degree u = 1 := by
            have hle1 : C.degree u ≤ 1 := by
              rw [← C.card_neighborFinset_eq_degree]
              exact le_trans (Finset.card_le_card hCu_sub) (by simp)
            have hne0 := hex0 u; omega
          have hCv_eq1 : C.degree v = 1 := by
            have hle1 : C.degree v ≤ 1 := by
              rw [← C.card_neighborFinset_eq_degree]
              exact le_trans (Finset.card_le_card hCv_sub) (by simp)
            have hne0 := hex0 v; omega
          have hy_u : C.Adj y u := by
            obtain ⟨z, hz⟩ := Finset.card_pos.mp (by rw [C.card_neighborFinset_eq_degree, hCu_eq1]; omega)
            have hzy : z = y := Finset.mem_singleton.mp (hCu_sub hz)
            exact ((mem_neighborFinset C u z).mp hz).symm |> (hzy ▸ ·)
          have hy_v : C.Adj y v := by
            obtain ⟨z, hz⟩ := Finset.card_pos.mp (by rw [C.card_neighborFinset_eq_degree, hCv_eq1]; omega)
            have hzy : z = y := Finset.mem_singleton.mp (hCv_sub hz)
            exact ((mem_neighborFinset C v z).mp hz).symm |> (hzy ▸ ·)
          have hy_ge3 : 3 ≤ C.degree y := by
            rw [← C.card_neighborFinset_eq_degree]
            have hsub3 : ({w, u, v} : Finset (Fin 5)) ⊆ C.neighborFinset y := by
              intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz with rfl | rfl | rfl
              · exact (mem_neighborFinset C y _).mpr hwy.symm
              · exact (mem_neighborFinset C y _).mpr hy_u
              · exact (mem_neighborFinset C y _).mpr hy_v
            have h3 : ({w, u, v} : Finset (Fin 5)).card = 3 := by
              rw [Finset.card_insert_of_notMem (by simp [hwu.ne, hwv.ne]), Finset.card_pair huv]
            rw [← h3]; exact Finset.card_le_card hsub3
          have := hC_deg_le2 y; omega
    · -- `mᶜ = 5`: `∑ C.degree v = 10` with `C.degree v ≤ 2` ⇒ `∀ v, C.degree v = 2`, so `∀ v, B.degree v = 2`!
      exfalso
      apply hmax2
      intro v
      have hCv2 : C.degree v = 2 := by
        by_contra hne
        have hlt : C.degree v ≤ 1 := by have := hC_deg_le2 v; omega
        have hsum_le : ∑ u : Fin 5, C.degree u ≤ 9 := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v)]
          have hrest : ∑ u ∈ Finset.univ.erase v, C.degree u ≤ 8 := by
            calc ∑ u ∈ Finset.univ.erase v, C.degree u
                ≤ ∑ _u ∈ Finset.univ.erase v, 2 := Finset.sum_le_sum fun u _ => hC_deg_le2 u
              _ = 2 * (Finset.univ.erase v).card := by simp [mul_comm]
              _ = 8 := by rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin]
          omega
        omega
      have := hC_deg v; omega
  · -- Non-triangle degree-2 vertex on odd `k = 5` → contract to `Fin 4` via `pTree_series_odd_fin` + `pTree_of_card_four`!
    push Not at hseries
    rcases hseries with ⟨w, a, b, hdeg_w, hwa, hwb, hab, hnab⟩
    exact pTree_series_odd_fin ⟨2, rfl⟩ (by omega) B h2c w hdeg_w a b hwa hwb hab hnab pTree_of_card_four

end Erdos583.C6K5
