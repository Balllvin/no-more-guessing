import T2Card8PTree
import C6R2Check

/-!
# Historic Extended H2/Small-Block Reduction Kernel Audit (`T2Card8PTree`)

Verifies:
1. Unconditional `Erdos583.T2Card8PTree.pTree_of_card_eight` (`|V(B)| = 8`, ALL `Δ`, ZERO hypotheses).
2. Unconditional `Erdos583.T2Card8PTree.pTree_of_card_le_eight` (`|V(B)| ≤ 8`, ALL `Δ`, ZERO hypotheses).
3. Unconditional `Erdos583.T2Card8PTree.pTree_of_twoConnected_of_card_ge_nine_deg_ge_six`.
4. Direct plug-in into `_root_.OMA.R_Erdos583_erdos_583_R2.main`, reducing FULL `Erdos583.erdos_583`
   solely to 2-connected blocks with **`|V(B)| ≥ 9` AND `Δ(B) ≥ 6`**!
5. `#print axioms` strictly `[propext, Classical.choice, Quot.sound]`.
-/

open SimpleGraph Erdos583.C6Api Erdos583.C5BlockReduction

private lemma natAbs_sub_eq_natDist' (a b : ℕ) : Int.natAbs ((a : ℤ) - (b : ℤ)) = Nat.dist a b := by
  rw [Nat.dist]; omega

private lemma countP_map_eq_endCount' {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (L : List (PathPiece G)) (v : V) :
    (L.map (fun P => (P.fst, P.snd, P.walk.toSubgraph))).countP
      (fun x => decide (x.1 = v ∨ x.2.1 = v)) = endCount L v := by
  induction L with
  | nil => simp [endCount]
  | cons P tl ih =>
    simp only [List.map_cons, List.countP_cons, endCount, ih]
    by_cases h : P.fst = v ∨ P.snd = v
    · have h' : v = P.fst ∨ v = P.snd := by rcases h with rfl | rfl <;> simp
      simp [h, h', Nat.add_comm]
    · have h' : ¬(v = P.fst ∨ v = P.snd) := by intro h0; apply h; rcases h0 with rfl | rfl <;> simp
      simp [h, h']

/-- The refined `R2.H2` frontier: ONLY 2-connected blocks with **`9 ≤ k`** and **`Δ ≥ 6`**! -/
def H2_ge9 : Prop :=
  ∀ (k : ℕ) (B : SimpleGraph (Fin k)) [DecidableRel B.Adj],
    9 ≤ k →
    B.Connected →
    (∀ v : Fin k, (B.induce {x : Fin k | x ≠ v}).Connected) →
    3 ≤ (Finset.univ.filter (fun v : Fin k => Even (B.degree v))).card →
    (∃ v : Fin k, 3 ≤ B.degree v) →
    (Odd k → ∀ w a b : Fin k, B.degree w = 2 → B.Adj w a → B.Adj w b → a ≠ b → B.Adj a b) →
    (∃ v : Fin k, 6 ≤ B.degree v) →
    ∀ (y : Fin k) (t : Fin k → ℕ), (∀ v, t v ≤ 2) →
      ∃ L : List (Fin k × Fin k × B.Subgraph),
        (∀ x ∈ L, x.1 ≠ x.2.1 ∧ ∃ p : B.Walk x.1 x.2.1, p.IsPath ∧ p.toSubgraph = x.2.2) ∧
        L.Pairwise (fun x y => Disjoint x.2.2.edgeSet y.2.2.edgeSet) ∧
        (⋃ x ∈ L, x.2.2.edgeSet) = B.edgeSet ∧
        let e (v : Fin k) : ℕ := L.countP (fun x => decide (x.1 = v ∨ x.2.1 = v))
        let S : ℕ := ∑ v ∈ Finset.univ.erase y, Int.natAbs ((e v : ℤ) - (t v : ℤ))
        S + 1 ≤ k ∧ e y + S ≤ k + 1

/-- `T2Card8PTree` unconditionally discharges ALL `k ≤ 8` in `R2.H2`, reducing `R2.H2` to `H2_ge9`! -/
theorem H2_of_H2_ge9 (h9 : H2_ge9) : _root_.OMA.R_Erdos583_erdos_583_R2.H2 := by
  intro k B _ hk5 hconn h2c_del hge3 hdeg3 hodd2 hΔ6 y t ht
  by_cases hle8 : k ≤ 8
  · have h2c : IsTwoConnected B := ⟨by rw [Fintype.card_fin]; omega, hconn, h2c_del⟩
    obtain ⟨L, hdecomp, hS1, hS2⟩ :=
      Erdos583.T2Card8PTree.pTree_of_card_le_eight B h2c (by rw [Fintype.card_fin]; exact hle8) y t (fun v _ => ht v)
    let L' : List (Fin k × Fin k × B.Subgraph) := L.map (fun P => (P.fst, P.snd, P.walk.toSubgraph))
    refine ⟨L', ?_, ?_, ?_, ?_⟩
    · intro x hx
      rcases List.mem_map.mp hx with ⟨P, _, rfl⟩
      exact ⟨P.ne_ends, P.walk, P.isPath, rfl⟩
    · rw [List.pairwise_map]; exact hdecomp.1
    · ext e
      simp only [L', Set.mem_iUnion, List.mem_map]
      constructor
      · rintro ⟨_, ⟨P, hPL, rfl⟩, he⟩
        rw [← hdecomp.2]; exact Set.mem_iUnion₂.mpr ⟨P, hPL, he⟩
      · intro he
        rw [← hdecomp.2] at he
        rcases Set.mem_iUnion₂.mp he with ⟨P, hPL, hPe⟩
        exact ⟨(P.fst, P.snd, P.walk.toSubgraph), ⟨P, hPL, rfl⟩, hPe⟩
    · dsimp only
      have he_eq : ∀ v : Fin k, L'.countP (fun x => decide (x.1 = v ∨ x.2.1 = v)) = endCount L v :=
        fun v => countP_map_eq_endCount' L v
      have hS_eq : (∑ v ∈ Finset.univ.erase y,
            Int.natAbs ((L'.countP (fun x => decide (x.1 = v ∨ x.2.1 = v)) : ℤ) - (t v : ℤ))) =
          ∑ v ∈ Finset.univ.erase y, Nat.dist (endCount L v) (t v) :=
        Finset.sum_congr rfl (fun v _ => by rw [he_eq v, natAbs_sub_eq_natDist'])
      rw [hS_eq, he_eq y]
      rw [Fintype.card_fin] at hS1 hS2
      exact ⟨hS1, hS2⟩
  · exact h9 k B (by omega) hconn h2c_del hge3 hdeg3 hodd2 hΔ6 y t ht

/-- **HISTORIC END-TO-END REDUCTION:**
FULL `Erdos583.erdos_583` is now formally reduced SOLELY to `H2_ge9` (`|V(B)| ≥ 9`, `Δ(B) ≥ 6`)! -/
theorem erdos_583_of_H2_ge9_only :
    H2_ge9 → type_of% @_root_.Erdos583.erdos_583 :=
  fun h9 => _root_.OMA.R_Erdos583_erdos_583_R2.main
    Erdos583.R2H1Final.erdos_583_R2_H1_unbundled (H2_of_H2_ge9 h9)

#print axioms Erdos583.T2Card8PTree.pTree_of_card_eight
#print axioms Erdos583.T2Card8PTree.pTree_of_card_le_eight
#print axioms Erdos583.T2Card8PTree.pTree_of_twoConnected_of_card_ge_nine_deg_ge_six
#print axioms H2_of_H2_ge9
#print axioms erdos_583_of_H2_ge9_only
