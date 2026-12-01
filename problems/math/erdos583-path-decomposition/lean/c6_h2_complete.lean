import C6EvenExt
import C5K4
import C3Deg2Inline
import C2MinCE

/-!
# Unconditional `PTree` for All Complete Graphs `K_n` (`n ≥ 2`) & Small-Order Blocks (`C6H2Complete`)

Proves:
1. `complete_odd_pathListDecomp`: explicit `(k + 1)`-path decomposition of `K_{2k+1}` (`k ≥ 1`)
   via Walecki's opened Hamiltonian cycles + spine, with `endCount L v = if v.val ≤ k then 2 else 0`.
2. `complete_odd_decomp_of_finset`: by `S_{2k+1}` symmetry of `K_{2k+1}`, for ANY subset
   `A : Finset (Fin (2 * k + 1))` of cardinality `k + 1`, there is a `(k + 1)`-path decomposition
   with `endCount L v = if v ∈ A then 2 else 0`.
3. `pTree_of_complete_odd` & `pTree_of_complete`: **unconditional `PTree (⊤ : SimpleGraph V)`**
   for ALL finite complete graphs on `n ≥ 2` vertices!
-/

set_option linter.style.moduleDocstring false

namespace Erdos583.C6H2Complete

open SimpleGraph Erdos583.C6Api Erdos583.C6Lovasz Erdos583.C5BlockReduction
  Erdos583.C5BlockExt Erdos583.C5K4 Erdos583.C3Deg2Inline Erdos583.C6AllOdd
  Erdos583.C2MinCE

/-! ## 1. Walecki `(k + 1)`-Path Decomposition of `K_{2k+1}` with Exact `endCount` -/

/-- Explicit `(k + 1)`-path list decomposition of `K_{2k+1}` (`k ≥ 1`) with
`endCount L v = 2` for `v.val ≤ k` and `0` for `v.val > k`. -/
theorem complete_odd_pathListDecomp (k : ℕ) (hk : 0 < k) :
    ∃ L : List (PathPiece (⊤ : SimpleGraph (Fin (2 * k + 1)))),
      IsPathListDecomp (⊤ : SimpleGraph (Fin (2 * k + 1))) L ∧
      L.length = k + 1 ∧
      ∀ v : Fin (2 * k + 1), endCount L v = if v.val ≤ k then 2 else 0 := by
  classical
  let spineF : ℕ → Fin (2 * k + 1) := fun i => ⟨i % (2 * k + 1), Nat.mod_lt _ (by omega)⟩
  have hspine_inj : ∀ i₁ i₂, i₁ ≤ k → i₂ ≤ k → spineF i₁ = spineF i₂ → i₁ = i₂ := by
    intro i₁ i₂ h1 h2 heq
    have hv := congrArg Fin.val heq
    dsimp only [spineF] at hv
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hv
    exact hv
  have hspine_ne : spineF 0 ≠ spineF k := fun h => by
    have := hspine_inj 0 k (by omega) le_rfl h; omega
  let S_walk := topWalkOfSeq spineF k
    (fun i hi h => by have := hspine_inj i (i + 1) (by omega) (by omega) h; omega)
  let S_piece : PathPiece (⊤ : SimpleGraph (Fin (2 * k + 1))) :=
    ⟨spineF 0, spineF k, S_walk, topWalkOfSeq_isPath spineF k hspine_inj, hspine_ne⟩
  let P_walk := fun j : Fin k =>
    topWalkOfSeq (waleckiOddSeq k hk j) (2 * k)
      (fun i hi h => by have := waleckiOddSeq_inj k hk j i (i + 1) (by omega) (by omega) h; omega)
  let P_piece : Fin k → PathPiece (⊤ : SimpleGraph (Fin (2 * k + 1))) := fun j =>
    ⟨waleckiOddSeq k hk j 0, waleckiOddSeq k hk j (2 * k), P_walk j,
      topWalkOfSeq_isPath (waleckiOddSeq k hk j) (2 * k) (waleckiOddSeq_inj k hk j),
      fun h => by have := waleckiOddSeq_inj k hk j 0 (2 * k) (by omega) le_rfl h; omega⟩
  -- Key endpoint values of `waleckiSeq k hk j` at `0`, `1`, and `2 * k - 1`:
  have hw0 : ∀ j : Fin k, (waleckiSeq k hk j 0).val = j.val := by
    intro j; unfold waleckiSeq; simp [Nat.mod_eq_of_lt (by omega : j.val < 2 * k)]
  have hw1 : ∀ j : Fin k, (waleckiSeq k hk j 1).val = j.val + 1 := by
    intro j; unfold waleckiSeq; simp [Nat.mod_eq_of_lt (by omega : j.val + 1 < 2 * k)]
  have hwlast : ∀ j : Fin k, (waleckiSeq k hk j (2 * k - 1)).val = j.val + k := by
    intro j; unfold waleckiSeq
    have hp : (2 * k - 1) % 2 ≠ 0 := by omega
    have hd : (2 * k - 1) / 2 = k - 1 := by omega
    simp only [hp, ↓reduceIte, hd]
    have : j.val + (k - 1) + 1 = j.val + k := by omega
    rw [this, Nat.mod_eq_of_lt (by omega)]
  -- Endpoint coordinates of `S_piece` and `P_piece j`:
  have hS_fst : S_piece.fst.val = 0 := by simp [S_piece, spineF]
  have hS_snd : S_piece.snd.val = k := by
    simp [S_piece, spineF, Nat.mod_eq_of_lt (by omega : k < 2 * k + 1)]
  have hP_fst : ∀ j : Fin k, (P_piece j).fst.val = j.val + 1 := by
    intro j
    change (waleckiOddSeq k hk j 0).val = j.val + 1
    unfold waleckiOddSeq
    have h0 : 0 < 2 * k - 1 := by omega
    simp only [h0, ↓reduceIte, Fin.val_castSucc, hw1]
  have hP_snd : ∀ j : Fin k, (P_piece j).snd.val = j.val := by
    intro j
    change (waleckiOddSeq k hk j (2 * k)).val = j.val
    unfold waleckiOddSeq
    have h1 : ¬ (2 * k < 2 * k - 1) := by omega
    have h2 : ¬ (2 * k = 2 * k - 1) := by omega
    simp only [h1, h2, ↓reduceIte, Fin.val_castSucc, hw0]
  -- Characterize edges of `P_piece j` and `S_piece`:
  have hP_edges : ∀ j : Fin k, ∀ e : Sym2 (Fin (2 * k + 1)),
      e ∈ (P_piece j).walk.toSubgraph.edgeSet ↔
      (∃ i, 1 ≤ i ∧ i < 2 * k - 1 ∧
        e = s(Fin.castSucc (waleckiSeq k hk j i), Fin.castSucc (waleckiSeq k hk j (i + 1)))) ∨
      e = s(Fin.castSucc (waleckiSeq k hk j (2 * k - 1)), Fin.last (2 * k)) ∨
      e = s(Fin.last (2 * k), Fin.castSucc (waleckiSeq k hk j 0)) := by
    intro j e
    change e ∈ (P_walk j).toSubgraph.edgeSet ↔ _
    rw [topWalkOfSeq_mem_edgeSet]
    constructor
    · rintro ⟨i, hi, rfl⟩
      by_cases h1 : i < 2 * k - 2
      · left; refine ⟨i + 1, by omega, by omega, ?_⟩
        unfold waleckiOddSeq
        have ha : i < 2 * k - 1 := by omega
        have hb : i + 1 < 2 * k - 1 := by omega
        simp only [ha, hb, ↓reduceIte]
      · by_cases h2 : i = 2 * k - 2
        · right; left; subst h2
          unfold waleckiOddSeq
          have ha : 2 * k - 2 < 2 * k - 1 := by omega
          have hc : 2 * k - 2 + 1 = 2 * k - 1 := by omega
          simp only [ha, hc, lt_irrefl, ↓reduceIte]
        · right; right
          have h3 : i = 2 * k - 1 := by omega
          subst h3
          unfold waleckiOddSeq
          have ha : ¬ (2 * k - 1 < 2 * k - 1) := by omega
          have hc : ¬ (2 * k - 1 + 1 = 2 * k - 1) := by omega
          have hd : ¬ (2 * k - 1 + 1 < 2 * k - 1) := by omega
          simp only [ha, hc, hd, ↓reduceIte]
    · rintro (⟨i, hi1, hi2, rfl⟩ | rfl | rfl)
      · refine ⟨i - 1, by omega, ?_⟩
        unfold waleckiOddSeq
        have ha : i - 1 < 2 * k - 1 := by omega
        have hc : i - 1 + 1 = i := by omega
        simp only [ha, hc, hi2, ↓reduceIte]
      · refine ⟨2 * k - 2, by omega, ?_⟩
        unfold waleckiOddSeq
        have ha : 2 * k - 2 < 2 * k - 1 := by omega
        have hc : 2 * k - 2 + 1 = 2 * k - 1 := by omega
        simp only [ha, hc, lt_irrefl, ↓reduceIte]
      · refine ⟨2 * k - 1, by omega, ?_⟩
        unfold waleckiOddSeq
        have ha : ¬ (2 * k - 1 < 2 * k - 1) := by omega
        have hc : ¬ (2 * k - 1 + 1 = 2 * k - 1) := by omega
        have hd : ¬ (2 * k - 1 + 1 < 2 * k - 1) := by omega
        simp only [ha, hc, hd, ↓reduceIte]
  have hS_edges : ∀ e : Sym2 (Fin (2 * k + 1)), e ∈ S_piece.walk.toSubgraph.edgeSet ↔
      ∃ j : Fin k, e = s(Fin.castSucc (waleckiSeq k hk j 0), Fin.castSucc (waleckiSeq k hk j 1)) := by
    intro e
    change e ∈ S_walk.toSubgraph.edgeSet ↔ _
    rw [topWalkOfSeq_mem_edgeSet]
    constructor
    · rintro ⟨i, hi, rfl⟩
      refine ⟨⟨i, hi⟩, ?_⟩
      have h0 : spineF i = Fin.castSucc (waleckiSeq k hk ⟨i, hi⟩ 0) := by
        apply Fin.ext; simp [spineF, hw0, Nat.mod_eq_of_lt (by omega : i < 2 * k + 1)]
      have h1 : spineF (i + 1) = Fin.castSucc (waleckiSeq k hk ⟨i, hi⟩ 1) := by
        apply Fin.ext; simp [spineF, hw1, Nat.mod_eq_of_lt (by omega : i + 1 < 2 * k + 1)]
      rw [h0, h1]
    · rintro ⟨j, rfl⟩
      refine ⟨j.val, j.isLt, ?_⟩
      have h0 : spineF j.val = Fin.castSucc (waleckiSeq k hk j 0) := by
        apply Fin.ext; simp [spineF, hw0, Nat.mod_eq_of_lt (by omega : j.val < 2 * k + 1)]
      have h1 : spineF (j.val + 1) = Fin.castSucc (waleckiSeq k hk j 1) := by
        apply Fin.ext; simp [spineF, hw1, Nat.mod_eq_of_lt (by omega : j.val + 1 < 2 * k + 1)]
      rw [h0, h1]
  have hedge_unique : ∀ (j₁ j₂ : Fin k) (i₁ i₂ : ℕ), i₁ < 2 * k - 1 → i₂ < 2 * k - 1 →
      s(Fin.castSucc (waleckiSeq k hk j₁ i₁), Fin.castSucc (waleckiSeq k hk j₁ (i₁ + 1))) =
      s(Fin.castSucc (waleckiSeq k hk j₂ i₂), Fin.castSucc (waleckiSeq k hk j₂ (i₂ + 1))) →
      j₁ = j₂ ∧ i₁ = i₂ := by
    intro j₁ j₂ i₁ i₂ hi₁ hi₂ heq
    have heq' : s(waleckiSeq k hk j₁ i₁, waleckiSeq k hk j₁ (i₁ + 1)) =
        s(waleckiSeq k hk j₂ i₂, waleckiSeq k hk j₂ (i₂ + 1)) :=
      sym2_map_injective (Fin.castSucc_injective (2 * k)) heq
    have hsum1 := waleckiSeq_adj_sum k hk j₁ hi₁
    have hsum2 := waleckiSeq_adj_sum k hk j₂ hi₂
    have heq_sum : (waleckiSeq k hk j₁ i₁).val + (waleckiSeq k hk j₁ (i₁ + 1)).val =
        (waleckiSeq k hk j₂ i₂).val + (waleckiSeq k hk j₂ (i₂ + 1)).val := by
      simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at heq'
      rcases heq' with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, h2]
      · rw [h1, h2, Nat.add_comm]
    have hj : j₁ = j₂ := Fin.ext (by rw [← hsum1, heq_sum, hsum2])
    subst hj
    refine ⟨rfl, ?_⟩
    simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at heq'
    rcases heq' with ⟨h1, _⟩ | ⟨h1, h2⟩
    · exact waleckiSeq_inj k hk j₁ i₁ i₂ (by omega) (by omega) h1
    · have ha := waleckiSeq_inj k hk j₁ i₁ (i₂ + 1) (by omega) (by omega) h1
      have hb := waleckiSeq_inj k hk j₁ (i₁ + 1) i₂ (by omega) (by omega) h2
      omega
  have hS_disj_P : ∀ j : Fin k, Disjoint S_piece.walk.toSubgraph.edgeSet (P_piece j).walk.toSubgraph.edgeSet := by
    intro j
    rw [Set.disjoint_left]
    intro e heS heP
    rw [hS_edges] at heS; rcases heS with ⟨j₀, rfl⟩
    rw [hP_edges] at heP
    rcases heP with ⟨i, hi1, hi2, heq⟩ | heq | heq
    · have ⟨_, hi0⟩ := hedge_unique j₀ j 0 i (by omega) hi2 heq
      omega
    · simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at heq
      rcases heq with ⟨_, h⟩ | ⟨h, _⟩ <;> exact Fin.castSucc_ne_last _ h
    · simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at heq
      rcases heq with ⟨h, _⟩ | ⟨_, h⟩ <;> exact Fin.castSucc_ne_last _ h
  have hP_disj_P : ∀ j₁ j₂ : Fin k, j₁ ≠ j₂ →
      Disjoint (P_piece j₁).walk.toSubgraph.edgeSet (P_piece j₂).walk.toSubgraph.edgeSet := by
    intro j₁ j₂ hjne
    rw [Set.disjoint_left]
    intro e he1 he2
    rw [hP_edges] at he1 he2
    rcases he1 with ⟨i₁, hi1a, hi1b, rfl⟩ | rfl | rfl <;>
    rcases he2 with ⟨i₂, hi2a, hi2b, heq⟩ | heq | heq
    · exact hjne (hedge_unique j₁ j₂ i₁ i₂ hi1b hi2b heq).1
    · simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at heq
      rcases heq with ⟨_, h⟩ | ⟨h, _⟩ <;> exact Fin.castSucc_ne_last _ h
    · simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at heq
      rcases heq with ⟨h, _⟩ | ⟨_, h⟩ <;> exact Fin.castSucc_ne_last _ h
    · simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at heq
      rcases heq with ⟨_, h⟩ | ⟨_, h⟩ <;> exact Fin.castSucc_ne_last _ h.symm
    · simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at heq
      rcases heq with ⟨h, _⟩ | ⟨h, _⟩
      · have hv := congrArg Fin.val (Fin.castSucc_injective _ h)
        rw [hwlast, hwlast] at hv; exact hjne (Fin.ext (by omega))
      · exact Fin.castSucc_ne_last _ h
    · simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at heq
      rcases heq with ⟨h, _⟩ | ⟨h, _⟩
      · exact Fin.castSucc_ne_last _ h
      · have hv := congrArg Fin.val (Fin.castSucc_injective _ h)
        rw [hwlast, hw0] at hv; omega
    · simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at heq
      rcases heq with ⟨h, _⟩ | ⟨h, _⟩ <;> exact Fin.castSucc_ne_last _ h.symm
    · simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at heq
      rcases heq with ⟨h, _⟩ | ⟨_, h⟩
      · exact Fin.castSucc_ne_last _ h.symm
      · have hv := congrArg Fin.val (Fin.castSucc_injective _ h)
        rw [hw0, hwlast] at hv; omega
    · simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at heq
      rcases heq with ⟨_, h⟩ | ⟨_, h⟩
      · have hv := congrArg Fin.val (Fin.castSucc_injective _ h)
        rw [hw0, hw0] at hv; exact hjne (Fin.ext hv)
      · exact Fin.castSucc_ne_last _ h
  let L : List (PathPiece (⊤ : SimpleGraph (Fin (2 * k + 1)))) :=
    S_piece :: (List.finRange k).map P_piece
  refine ⟨L, ⟨?_, ?_⟩, ?_, ?_⟩
  · -- `PairwiseEdgeDisj L`
    rw [PairwiseEdgeDisj, List.pairwise_cons]
    refine ⟨?_, ?_⟩
    · intro Q hQ
      rcases List.mem_map.mp hQ with ⟨j, _, rfl⟩
      exact hS_disj_P j
    · rw [List.pairwise_map]
      exact (List.nodup_finRange k).imp fun {a b} hne => hP_disj_P a b hne
  · -- `edgeUnion L = ⊤.edgeSet`
    ext e
    induction e using Sym2.ind with | _ a b =>
    simp only [L, edgeUnion, Set.mem_iUnion, List.mem_cons, List.mem_map, List.mem_finRange,
      true_and, exists_prop, SimpleGraph.mem_edgeSet, top_adj]
    constructor
    · rintro ⟨Q, rfl | ⟨j, rfl⟩, he⟩
      · rw [hS_edges] at he; rcases he with ⟨j, heq⟩
        intro hab; subst hab
        have hne : waleckiSeq k hk j 0 ≠ waleckiSeq k hk j 1 :=
          fun h => by have := waleckiSeq_inj k hk j 0 1 (by omega) (by omega) h; omega
        simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at heq
        rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact hne (Fin.castSucc_injective _ (h1.symm.trans h2))
        · exact hne (Fin.castSucc_injective _ (h2.symm.trans h1))
      · change s(a, b) ∈ (P_walk j).toSubgraph.edgeSet at he
        rw [topWalkOfSeq_mem_edgeSet] at he; rcases he with ⟨i, hi, heq⟩
        intro hab; subst hab
        have hne : waleckiOddSeq k hk j i ≠ waleckiOddSeq k hk j (i + 1) :=
          fun h => by have := waleckiOddSeq_inj k hk j i (i + 1) (by omega) (by omega) h; omega
        simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at heq
        rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact hne (h1.symm.trans h2)
        · exact hne (h2.symm.trans h1)
    · refine Fin.lastCases ?_ (fun a' => ?_) a
      · refine Fin.lastCases (fun h => absurd rfl h) (fun b' _ => ?_) b
        by_cases hbk : b'.val < k
        · let j : Fin k := ⟨b'.val, hbk⟩
          refine ⟨P_piece j, Or.inr ⟨j, rfl⟩, (hP_edges j _).mpr (Or.inr (Or.inr ?_))⟩
          have hb' : b' = waleckiSeq k hk j 0 := Fin.ext (hw0 j).symm
          rw [hb']
        · let j : Fin k := ⟨b'.val - k, by omega⟩
          refine ⟨P_piece j, Or.inr ⟨j, rfl⟩, (hP_edges j _).mpr (Or.inr (Or.inl ?_))⟩
          have hb' : b' = waleckiSeq k hk j (2 * k - 1) :=
            Fin.ext (by rw [hwlast]; dsimp only [j]; omega)
          rw [hb', Sym2.eq_swap]
      · refine Fin.lastCases (fun _ => ?_) (fun b' hab' => ?_) b
        · by_cases hak : a'.val < k
          · let j : Fin k := ⟨a'.val, hak⟩
            refine ⟨P_piece j, Or.inr ⟨j, rfl⟩, (hP_edges j _).mpr (Or.inr (Or.inr ?_))⟩
            have ha' : a' = waleckiSeq k hk j 0 := Fin.ext (hw0 j).symm
            rw [ha', Sym2.eq_swap]
          · let j : Fin k := ⟨a'.val - k, by omega⟩
            refine ⟨P_piece j, Or.inr ⟨j, rfl⟩, (hP_edges j _).mpr (Or.inr (Or.inl ?_))⟩
            have ha' : a' = waleckiSeq k hk j (2 * k - 1) :=
              Fin.ext (by rw [hwlast]; dsimp only [j]; omega)
            rw [ha']
        · have ha'b' : a' ≠ b' := fun h => hab' (congrArg Fin.castSucc h)
          let j : Fin k :=
            ⟨((a'.val + b'.val) % (2 * k)) / 2, Nat.div_lt_of_lt_mul (Nat.mod_lt _ (by omega))⟩
          obtain ⟨i, hi, heq⟩ := waleckiSeq_cover k hk a' b' ha'b'
          have hmap : s(Fin.castSucc a', Fin.castSucc b') =
              s(Fin.castSucc (waleckiSeq k hk j i), Fin.castSucc (waleckiSeq k hk j (i + 1))) :=
            congrArg (Sym2.map Fin.castSucc) heq
          by_cases hi0 : i = 0
          · subst hi0
            exact ⟨S_piece, Or.inl rfl, (hS_edges _).mpr ⟨j, hmap⟩⟩
          · exact ⟨P_piece j, Or.inr ⟨j, rfl⟩, (hP_edges j _).mpr (Or.inl ⟨i, by omega, hi, hmap⟩)⟩
  · -- `L.length = k + 1`
    simp [L]
  · -- `∀ v, endCount L v = if v.val ≤ k then 2 else 0`
    intro v
    rw [show L = S_piece :: (List.finRange k).map P_piece from rfl, endCount_cons]
    have hmap_count : endCount ((List.finRange k).map P_piece) v =
        (Finset.univ.filter (fun j : Fin k => v.val = j.val + 1 ∨ v.val = j.val)).card := by
      unfold endCount
      rw [List.countP_map]
      have hpred : (fun j : Fin k => decide (v = (P_piece j).fst ∨ v = (P_piece j).snd)) =
          (fun j : Fin k => decide (v.val = j.val + 1 ∨ v.val = j.val)) := by
        funext j
        simp only [Fin.ext_iff, hP_fst j, hP_snd j]
      change (List.finRange k).countP (fun j => decide (v = (P_piece j).fst ∨ v = (P_piece j).snd)) = _
      rw [hpred, List.countP_eq_length_filter]
      have hnd : ((List.finRange k).filter (fun j : Fin k => decide (v.val = j.val + 1 ∨ v.val = j.val))).Nodup :=
        (List.nodup_finRange k).filter _
      rw [← List.toFinset_card_of_nodup hnd]
      congr 1
      ext j
      simp
    rw [hmap_count]
    have hS_iff : (v = S_piece.fst ∨ v = S_piece.snd) ↔ (v.val = 0 ∨ v.val = k) := by
      simp only [Fin.ext_iff, hS_fst, hS_snd]
    by_cases hv0 : v.val = 0
    · have hS1 : v = S_piece.fst ∨ v = S_piece.snd := hS_iff.mpr (Or.inl hv0)
      have hF : Finset.univ.filter (fun j : Fin k => v.val = j.val + 1 ∨ v.val = j.val) = {⟨0, hk⟩} := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]
        omega
      rw [hF, Finset.card_singleton]; simp [hS1, hv0]
    · by_cases hvk : v.val = k
      · have hS1 : v = S_piece.fst ∨ v = S_piece.snd := hS_iff.mpr (Or.inr hvk)
        have hF : Finset.univ.filter (fun j : Fin k => v.val = j.val + 1 ∨ v.val = j.val) = {⟨k - 1, by omega⟩} := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]
          have := j.isLt; omega
        rw [hF, Finset.card_singleton]; simp [hS1, hvk]
      · have hS0 : ¬(v = S_piece.fst ∨ v = S_piece.snd) := by rw [hS_iff]; omega
        by_cases hlt : v.val < k
        · have hne : (⟨v.val - 1, by omega⟩ : Fin k) ≠ ⟨v.val, hlt⟩ := by
            intro h; have hv := congrArg Fin.val h; dsimp at hv; omega
          have hF : Finset.univ.filter (fun j : Fin k => v.val = j.val + 1 ∨ v.val = j.val) =
              {⟨v.val - 1, by omega⟩, ⟨v.val, hlt⟩} := by
            ext j
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
              Finset.mem_singleton, Fin.ext_iff]
            omega
          rw [hF, Finset.card_pair hne]; simp [hS0, show v.val ≤ k by omega]
        · have hF : Finset.univ.filter (fun j : Fin k => v.val = j.val + 1 ∨ v.val = j.val) = ∅ := by
            ext j
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
            have := j.isLt; omega
          rw [hF, Finset.card_empty]; simp [hS0, show ¬(v.val ≤ k) by omega]

/-! ## 2. Prescribed `{0, 2}` Endpoint Profile on `K_{2k+1}` via `S_{2k+1}` Symmetry -/

/-- For ANY subset `A : Finset (Fin (2 * k + 1))` of size `k + 1` (`k ≥ 1`), `K_{2k+1}` admits
a `(k + 1)`-path decomposition with `endCount L v = 2` on `A` and `0` outside `A`! -/
theorem complete_odd_decomp_of_finset (k : ℕ) (hk : 0 < k)
    (A : Finset (Fin (2 * k + 1))) (hA : A.card = k + 1) :
    ∃ L : List (PathPiece (⊤ : SimpleGraph (Fin (2 * k + 1)))),
      IsPathListDecomp (⊤ : SimpleGraph (Fin (2 * k + 1))) L ∧
      L.length = k + 1 ∧
      ∀ v : Fin (2 * k + 1), endCount L v = if v ∈ A then 2 else 0 := by
  classical
  obtain ⟨L₀, hL₀_dec, hL₀_len, hL₀_end⟩ := complete_odd_pathListDecomp k hk
  let B : Finset (Fin (2 * k + 1)) := Finset.univ.filter (fun v : Fin (2 * k + 1) => v.val ≤ k)
  have hB_card : B.card = k + 1 := by
    have hbij : B.card = (Finset.univ : Finset (Fin (k + 1))).card := by
      refine Finset.card_bij (fun v hv => ⟨v.val, by have := (Finset.mem_filter.mp hv).2; omega⟩) ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro x _ y _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
      · intro i _
        exact ⟨⟨i.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, show i.val ≤ k by have := i.isLt; omega⟩, Fin.ext rfl⟩
    rw [hbij, Finset.card_univ, Fintype.card_fin]
  have hBc_card : Bᶜ.card = Aᶜ.card := by
    rw [Finset.card_compl, Finset.card_compl, hB_card, hA]
  let e1 : {x // x ∈ B} ≃ {x // x ∈ A} := Fintype.equivOfCardEq (by simp [hB_card, hA])
  let e2 : {x // x ∉ B} ≃ {x // x ∉ A} := Fintype.equivOfCardEq (by
    have h1 : Fintype.card {x // x ∉ B} = Bᶜ.card := by
      rw [← Fintype.card_coe]; exact Fintype.card_congr (Equiv.subtypeEquivRight fun x => by simp)
    have h2 : Fintype.card {x // x ∉ A} = Aᶜ.card := by
      rw [← Fintype.card_coe]; exact Fintype.card_congr (Equiv.subtypeEquivRight fun x => by simp)
    rw [h1, h2, hBc_card])
  let σ : Fin (2 * k + 1) ≃ Fin (2 * k + 1) :=
    (Equiv.sumCompl (· ∈ B)).symm.trans ((Equiv.sumCongr e1 e2).trans (Equiv.sumCompl (· ∈ A)))
  have hσ_mem : ∀ v : Fin (2 * k + 1), σ v ∈ A ↔ v ∈ B := by
    intro v
    by_cases hv : v ∈ B
    · have h1 : σ v = (e1 ⟨v, hv⟩).val := by
        simp [σ, Equiv.sumCompl_symm_apply_of_pos hv]
      rw [h1]; exact ⟨fun _ => hv, fun _ => (e1 ⟨v, hv⟩).property⟩
    · have h1 : σ v = (e2 ⟨v, hv⟩).val := by
        simp [σ, Equiv.sumCompl_symm_apply_of_neg hv]
      rw [h1]; exact ⟨fun h => absurd h (e2 ⟨v, hv⟩).property, fun h => absurd h hv⟩
  let iso : (⊤ : SimpleGraph (Fin (2 * k + 1))) ≃g (⊤ : SimpleGraph (Fin (2 * k + 1))) :=
    { toEquiv := σ
      map_rel_iff' := by intro a b; simp [top_adj] }
  let L := L₀.map (PathPiece.map iso.toHom iso.injective)
  refine ⟨L, ⟨hL₀_dec.1.map iso.toHom iso.injective, ?_⟩, by simp [L, hL₀_len], ?_⟩
  · rw [edgeUnion_map, hL₀_dec.2]
    ext e
    induction e using Sym2.ind with | _ a b =>
    simp only [Set.mem_image, SimpleGraph.mem_edgeSet, top_adj]
    constructor
    · rintro ⟨e₀, he₀, heq⟩
      induction e₀ using Sym2.ind with | _ x y =>
      simp only [Sym2.map_mk, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at heq
      rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact fun h => he₀ (iso.injective h)
      · exact fun h => he₀ (iso.injective h.symm)
    · intro hab
      refine ⟨s(iso.symm a, iso.symm b), fun h => hab (iso.symm.injective h), ?_⟩
      rw [Sym2.map_mk]
      change s(iso (iso.symm a), iso (iso.symm b)) = s(a, b)
      rw [iso.apply_symm_apply, iso.apply_symm_apply]
  · intro v
    have h1 := endCount_map_apply iso.toHom iso.injective L₀ (iso.symm v)
    change endCount L (iso (iso.symm v)) = endCount L₀ (iso.symm v) at h1
    rw [iso.apply_symm_apply] at h1
    rw [h1, hL₀_end (iso.symm v)]
    have hiff : v ∈ A ↔ (iso.symm v).val ≤ k := by
      have h2 := hσ_mem (iso.symm v)
      have h3 : σ (iso.symm v) = v := iso.apply_symm_apply v
      rw [h3] at h2
      simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at h2
      exact h2
    by_cases hvA : v ∈ A
    · simp [hvA, hiff.mp hvA]
    · simp [hvA, show ¬((iso.symm v).val ≤ k) from fun h => hvA (hiff.mpr h)]

/-! ## 3. Unconditional `PTree` for ALL Complete Graphs `K_n` (`n ≥ 2`)! -/

/-- **Unconditional `PTree` for every odd complete graph `K_{2k+1}` (`k ≥ 1`)!** -/
theorem pTree_of_complete_odd (k : ℕ) (hk : 0 < k) :
    PTree (⊤ : SimpleGraph (Fin (2 * k + 1))) := by
  classical
  intro y t ht
  let U := Finset.univ.erase y
  have hU_card : U.card = 2 * k := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ y), Finset.card_univ, Fintype.card_fin]; omega
  let Z := U.filter (fun v => t v = 0)
  let T2 := U.filter (fun v => t v = 2)
  by_cases hZ : k ≤ Z.card
  · -- Case 1: At least `k` vertices in `U` have `t v = 0`! Put `B ⊆ Z` (`|B| = k`) in `Aᶜ`!
    obtain ⟨B, hBZ, hBcard⟩ := Finset.exists_subset_card_eq hZ
    let A : Finset (Fin (2 * k + 1)) := Finset.univ \ B
    have hAcard : A.card = k + 1 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ B), Finset.card_univ, Fintype.card_fin, hBcard]
      omega
    obtain ⟨L, hL_dec, _, hL_end⟩ := complete_odd_decomp_of_finset k hk A hAcard
    have hBU : B ⊆ U := hBZ.trans (Finset.filter_subset _ _)
    have hsum : ∑ v ∈ U, Nat.dist (endCount L v) (t v) ≤ 2 * k := by
      rw [← Finset.sum_sdiff hBU]
      have hsumB : ∑ v ∈ B, Nat.dist (endCount L v) (t v) = 0 := by
        refine Finset.sum_eq_zero fun v hv => ?_
        have hvA : v ∉ A := by simp [A, hv]
        have htv0 : t v = 0 := (Finset.mem_filter.mp (hBZ hv)).2
        rw [hL_end v, if_neg hvA, htv0]; rfl
      have hsumRest : ∑ v ∈ U \ B, Nat.dist (endCount L v) (t v) ≤ 2 * (U \ B).card := by
        calc ∑ v ∈ U \ B, Nat.dist (endCount L v) (t v)
            ≤ ∑ _v ∈ U \ B, 2 := by
              refine Finset.sum_le_sum fun v hv => ?_
              have hvU : v ∈ U := (Finset.mem_sdiff.mp hv).1
              have hvy : v ≠ y := (Finset.mem_erase.mp hvU).1
              have htv : t v ≤ 2 := ht v hvy
              rw [hL_end v]; split_ifs <;> (unfold Nat.dist; omega)
          _ = 2 * (U \ B).card := by simp [mul_comm]
      have hcardRest : (U \ B).card = k := by
        rw [Finset.card_sdiff_of_subset hBU, hU_card, hBcard]; omega
      omega
    have hey_le : endCount L y ≤ 2 := by rw [hL_end y]; split_ifs <;> omega
    change ∑ v ∈ Finset.univ.erase y, Nat.dist (endCount L v) (t v) ≤ 2 * k at hsum
    refine ⟨L, hL_dec, ?_, ?_⟩
    · rw [Fintype.card_fin]; omega
    · rw [Fintype.card_fin]; omega
  · -- Case 2: `Z.card < k`, so `(U \ Z).card ≥ k + 1`!
    by_cases hT2 : k + 1 ≤ T2.card
    · -- Subcase 2a: At least `k + 1` vertices in `U` have `t v = 2`! Pick `A ⊆ T2` (`y ∉ A`)!
      obtain ⟨A, hAT2, hAcard⟩ := Finset.exists_subset_card_eq hT2
      obtain ⟨L, hL_dec, _, hL_end⟩ := complete_odd_decomp_of_finset k hk A hAcard
      have hAU : A ⊆ U := hAT2.trans (Finset.filter_subset _ _)
      have hyA : y ∉ A := fun h => (Finset.mem_erase.mp (hAU h)).1 rfl
      have hsum : ∑ v ∈ U, Nat.dist (endCount L v) (t v) ≤ 2 * k := by
        rw [← Finset.sum_sdiff hAU]
        have hsumA : ∑ v ∈ A, Nat.dist (endCount L v) (t v) = 0 := by
          refine Finset.sum_eq_zero fun v hv => ?_
          have htv2 : t v = 2 := (Finset.mem_filter.mp (hAT2 hv)).2
          rw [hL_end v, if_pos hv, htv2]; rfl
        have hsumRest : ∑ v ∈ U \ A, Nat.dist (endCount L v) (t v) ≤ 2 * (U \ A).card := by
          calc ∑ v ∈ U \ A, Nat.dist (endCount L v) (t v)
              ≤ ∑ _v ∈ U \ A, 2 := by
                refine Finset.sum_le_sum fun v hv => ?_
                have hvU : v ∈ U := (Finset.mem_sdiff.mp hv).1
                have hvy : v ≠ y := (Finset.mem_erase.mp hvU).1
                have htv : t v ≤ 2 := ht v hvy
                rw [hL_end v]; split_ifs <;> (unfold Nat.dist; omega)
            _ = 2 * (U \ A).card := by simp [mul_comm]
        have hcardRest : (U \ A).card = k - 1 := by
          rw [Finset.card_sdiff_of_subset hAU, hU_card, hAcard]; omega
        omega
      change ∑ v ∈ Finset.univ.erase y, Nat.dist (endCount L v) (t v) ≤ 2 * k at hsum
      refine ⟨L, hL_dec, ?_, ?_⟩
      · rw [Fintype.card_fin]; omega
      · rw [Fintype.card_fin, hL_end y, if_neg hyA]; omega
    · -- Subcase 2b: `T2.card ≤ k` and `(U \ Z).card ≥ k + 1`! Pick `T2 ⊆ A ⊆ U \ Z` (`|A| = k + 1`)!
      have hT2_sub : T2 ⊆ U \ Z := by
        intro v hv
        rw [Finset.mem_filter] at hv
        rw [Finset.mem_sdiff, Finset.mem_filter]
        exact ⟨hv.1, fun h => by omega⟩
      have hZ_sub : Z ⊆ U := Finset.filter_subset _ _
      have hUZ_card : k + 1 ≤ (U \ Z).card := by
        rw [Finset.card_sdiff_of_subset hZ_sub, hU_card]; omega
      have hrem_card : k + 1 - T2.card ≤ ((U \ Z) \ T2).card := by
        rw [Finset.card_sdiff_of_subset hT2_sub]; omega
      obtain ⟨C, hC_sub, hC_card⟩ := Finset.exists_subset_card_eq hrem_card
      let A := T2 ∪ C
      have hdisj : Disjoint T2 C := Finset.disjoint_left.mpr fun v hv1 hv2 =>
        (Finset.mem_sdiff.mp (hC_sub hv2)).2 hv1
      have hAcard : A.card = k + 1 := by
        rw [Finset.card_union_of_disjoint hdisj, hC_card]; omega
      have hA_sub_UZ : A ⊆ U \ Z := Finset.union_subset hT2_sub (hC_sub.trans Finset.sdiff_subset)
      have hyA : y ∉ A := fun h => (Finset.mem_erase.mp (Finset.mem_sdiff.mp (hA_sub_UZ h)).1).1 rfl
      obtain ⟨L, hL_dec, _, hL_end⟩ := complete_odd_decomp_of_finset k hk A hAcard
      have hsum : ∑ v ∈ U, Nat.dist (endCount L v) (t v) ≤ 2 * k := by
        calc ∑ v ∈ U, Nat.dist (endCount L v) (t v)
            ≤ ∑ _v ∈ U, 1 := by
              refine Finset.sum_le_sum fun v hv => ?_
              have hvy : v ≠ y := (Finset.mem_erase.mp hv).1
              have htv : t v ≤ 2 := ht v hvy
              rw [hL_end v]
              by_cases hvA : v ∈ A
              · have hv_notZ : v ∉ Z := (Finset.mem_sdiff.mp (hA_sub_UZ hvA)).2
                have htv_ne0 : t v ≠ 0 := fun h0 => hv_notZ (Finset.mem_filter.mpr ⟨hv, h0⟩)
                simp only [hvA, ↓reduceIte]; unfold Nat.dist; omega
              · have hv_notT2 : v ∉ T2 := fun h => hvA (Finset.mem_union_left C h)
                have htv_ne2 : t v ≠ 2 := fun h2 => hv_notT2 (Finset.mem_filter.mpr ⟨hv, h2⟩)
                simp only [hvA, ↓reduceIte]; unfold Nat.dist; omega
          _ = U.card := by simp
          _ = 2 * k := hU_card
      change ∑ v ∈ Finset.univ.erase y, Nat.dist (endCount L v) (t v) ≤ 2 * k at hsum
      refine ⟨L, hL_dec, ?_, ?_⟩
      · rw [Fintype.card_fin]; omega
      · rw [Fintype.card_fin, hL_end y, if_neg hyA]; omega

/-- **Unconditional `PTree` for EVERY finite complete graph `K_n` (`n ≥ 2`)!** -/
theorem pTree_of_complete {V : Type*} [Fintype V] [DecidableEq V]
    (hcard : 2 ≤ Fintype.card V) :
    PTree (⊤ : SimpleGraph V) := by
  classical
  rcases Nat.even_or_odd (Fintype.card V) with ⟨k, hk⟩ | ⟨k, hk⟩
  · -- Even `|V| = 2k`: every vertex has odd degree `2k - 1`!
    have hodd : ∀ v : V, Odd ((⊤ : SimpleGraph V).degree v) := by
      intro v
      have hdeg : (⊤ : SimpleGraph V).degree v = Fintype.card V - 1 := by
        rw [← card_neighborFinset_eq_degree]
        have heq : (⊤ : SimpleGraph V).neighborFinset v = Finset.univ.erase v := by
          ext u; simp [ne_comm]
        rw [heq, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ]
      rw [hdeg]
      exact ⟨k - 1, by omega⟩
    exact pTree_of_all_odd (⊤ : SimpleGraph V) hodd
  · -- Odd `|V| = 2k + 1` (`k ≥ 1`): transport `pTree_of_complete_odd` via `Fintype.equivFinOfCardEq`!
    have hk_pos : 0 < k := by omega
    let eqv : V ≃ Fin (2 * k + 1) := Fintype.equivFinOfCardEq hk
    let iso : (⊤ : SimpleGraph V) ≃g (⊤ : SimpleGraph (Fin (2 * k + 1))) :=
      { toEquiv := eqv
        map_rel_iff' := by intro a b; simp [top_adj] }
    exact pTree_of_iso iso (pTree_of_complete_odd k hk_pos)

/-! ## 4. Universal Complementary-Pair Criterion for `PTree` -/

/-- **Universal Complementary-Pair Criterion (`pTree_of_complementary_pair`):**
If a finite graph `B` admits TWO path list decompositions `L₁, L₂` whose endpoint counts sum to
`2` at EVERY vertex (`∀ v, endCount L₁ v + endCount L₂ v = 2`), then `PTree B` holds immediately! -/
theorem pTree_of_complementary_pair {W : Type*} [Fintype W] [DecidableEq W]
    (B : SimpleGraph W) {L₁ L₂ : List (PathPiece B)}
    (hL₁ : IsPathListDecomp B L₁) (hL₂ : IsPathListDecomp B L₂)
    (hcomp : ∀ v : W, endCount L₁ v + endCount L₂ v = 2) :
    PTree B := by
  intro y t ht
  have hcard_pos : 1 ≤ Fintype.card W := Fintype.card_pos_iff.mpr ⟨y⟩
  have hsum_add :
      (∑ v ∈ Finset.univ.erase y, Nat.dist (endCount L₁ v) (t v)) +
      (∑ v ∈ Finset.univ.erase y, Nat.dist (endCount L₂ v) (t v)) ≤
      2 * (Fintype.card W - 1) := by
    rw [← Finset.sum_add_distrib]
    calc ∑ v ∈ Finset.univ.erase y,
          (Nat.dist (endCount L₁ v) (t v) + Nat.dist (endCount L₂ v) (t v))
        ≤ ∑ _v ∈ Finset.univ.erase y, 2 := by
          refine Finset.sum_le_sum fun v hv => ?_
          have hvy : v ≠ y := (Finset.mem_erase.mp hv).1
          have htv : t v ≤ 2 := ht v hvy
          have hc := hcomp v
          unfold Nat.dist; omega
      _ = 2 * (Finset.univ.erase y).card := by simp [mul_comm]
      _ = 2 * (Fintype.card W - 1) := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ y), Finset.card_univ]
  have hyc := hcomp y
  by_cases h1 : ∑ v ∈ Finset.univ.erase y, Nat.dist (endCount L₁ v) (t v) ≤ Fintype.card W - 1
  · exact ⟨L₁, hL₁, by omega, by omega⟩
  · exact ⟨L₂, hL₂, by omega, by omega⟩

end Erdos583.C6H2Complete
