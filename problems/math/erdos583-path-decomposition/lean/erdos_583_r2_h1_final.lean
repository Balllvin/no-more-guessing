import C5R2H1SnapC3C5Deg2
import C1HalfCleanC3AndC5

/-!
# Erdős Problem 583 — Complete Unconditional Proof of Delta<=5 stage (`Erdos583.erdos_583.R2.H1`)

Seals ALL 8 contracts of `Erdos583.C3HalfCleanMasterSkeleton.erdos_583_R2_H1_of_steps` with
ZERO hypotheses, ZERO `sorry`, ZERO `axiom`, ZERO `native_decide`, ZERO `maxHeartbeats`, and
strictly standard axioms `[propext, Classical.choice, Quot.sound]`:

1. `HCBaseLeFiveHyp` — `C5R2H1Bridge.hcBaseLeFiveHyp_proved`
2. `HCRule2StepHyp` — `C5R2H1Bridge.hcRule2StepHyp_proved`
3. `HCC1StepHyp` — `C5R2H1Bridge.hcC1StepHyp_proved`
4. `HCC2StepHyp` — `C5R2H1Bridge.hcC2StepHyp_proved`
5. `HCC5Deg2StepHyp` — `C5R2H1SnapC3C5Deg2.hcC5Deg2StepHyp_proved` (from `C1HCC5Deg2`)
6. `HCC3StepHyp` — `C5R2H1SnapC3C5Deg2.hcC3StepHyp_proved` (from `C1HCC3`)
7. `HCC4StepHyp` — `C5R2H1Bridge.hcC4StepHyp_proved`
8. `HCC5444StepHyp` — `Erdos583.R2H1Final.hcC5444StepHyp_proved` (from `C1HalfCleanC3AndC5`)

Exports:
- `Erdos583.R2H1Final.erdos_583_R2_H1`: Every 2-connected finite simple graph `B` with `Δ(B) ≤ 5`
  satisfies `PTree B`.
- `Erdos583.R2H1Final.erdos_583_R2_H1_unbundled`: Exact unbundled `OMA.R_Erdos583_erdos_583_R2.H1`
  statement ready for direct submission!
-/

namespace Erdos583.R2H1Final

open SimpleGraph
open scoped Classical
open Erdos583.C5BlockReduction
open Erdos583.C3HalfCleanMasterSkeleton
open Erdos583.C5R2H1SnapC3C5Deg2

/- ### 1. Unconditional Proof of `HCC5444StepHyp` (from `C1HalfCleanC3AndC5.halfClean_C5_444_lift`) -/

theorem hcC5444StepHyp_proved : HCC5444StepHyp := by
  intro n G _ hconn hΔ h6 _ _ _ _ hnC3 hnC4 hC5_444 B₀ hB₀ hnR2 hIH
  obtain ⟨u, v, w, huv, hvw, hwu, hdu, hdv, hdw⟩ := hC5_444
  have hcard : 6 ≤ Fintype.card (Fin n) := by rw [Fintype.card_fin]; exact h6
  have hIH_sub : ∀ (S : Finset (Fin n)) (H : SimpleGraph S) [DecidableRel H.Adj],
      S.card < Fintype.card (Fin n) → (∀ z, H.degree z ≤ 5) → H.Connected →
      Erdos583.C1HCBase.HalfCleanExc H := by
    intro S H _ hlt hHΔ hHconn
    rw [Fintype.card_fin] at hlt
    exact c1HalfCleanExc_of_hcIH hIH H (by rw [Fintype.card_coe]; exact hlt) hHconn hHΔ
  exact Erdos583.C1HalfCleanC3AndC5.halfClean_C5_444_lift
    hconn hcard hΔ hB₀ (noRule2_of_not_hasRule2 hnR2) hnC3 hnC4
    huv hvw hwu hdu hdv hdw hIH_sub

/- ### 2. ZERO-HYPOTHESIS UNCONDITIONAL Delta<=5 stage MASTER THEOREM (`erdos_583_R2_H1`) -/

/-- **Unconditional Delta<=5 stage Master Theorem (`Erdos583.R2H1Final.erdos_583_R2_H1`):**
Every 2-connected finite simple graph `B` with maximum degree `Δ(B) ≤ 5` satisfies `PTree B`! -/
theorem erdos_583_R2_H1
    {V : Type*} [Fintype V] [DecidableEq V]
    (B : SimpleGraph V) [DecidableRel B.Adj]
    (h2c : Erdos583.C5BlockReduction.IsTwoConnected B)
    (hΔ : ∀ v : V, B.degree v ≤ 5) :
    Erdos583.C5BlockReduction.PTree B :=
  erdos_583_R2_H1_of_C5_444 hcC5444StepHyp_proved B h2c hΔ

/- ### 3. Exact Unbundled Statement Matching `_root_.OMA.R_Erdos583_erdos_583_R2.H1` -/

private lemma countP_map_eq_endCount {V : Type*} [DecidableEq V] {B : SimpleGraph V}
    (L : List (PathPiece B)) (v : V) :
    (L.map (fun P => (P.fst, P.snd, P.walk.toSubgraph))).countP
        (fun x => decide (x.1 = v ∨ x.2.1 = v)) =
      endCount L v := by
  induction L with
  | nil => rfl
  | cons P rest ih =>
    simp only [List.map_cons, List.countP_cons, endCount_cons]
    have hiff : (P.fst = v ∨ P.snd = v) ↔ (v = P.fst ∨ v = P.snd) := by
      constructor <;> (rintro (h | h); exact Or.inl h.symm; exact Or.inr h.symm)
    by_cases h : v = P.fst ∨ v = P.snd
    · rw [if_pos h, decide_eq_true (hiff.mpr h), ih, if_pos rfl, Nat.add_comm]
    · rw [if_neg h, decide_eq_false (fun hp => h (hiff.mp hp)), ih]; simp

private lemma natAbs_sub_eq_natDist (a b : ℕ) :
    Int.natAbs ((a : ℤ) - (b : ℤ)) = Nat.dist a b := by
  unfold Nat.dist
  omega

/-- **Exact Unbundled `OMA.R_Erdos583_erdos_583_R2.H1` Theorem (`erdos_583_R2_H1_unbundled`):**
Definitionally matches `_root_.OMA.R_Erdos583_erdos_583_R2.H1` (PR `#134240` child goal `H1`)! -/
theorem erdos_583_R2_H1_unbundled :
    ∀ (k : ℕ) (B : SimpleGraph (Fin k)) [DecidableRel B.Adj],
      5 ≤ k →
      B.Connected →
      (∀ v : Fin k, (B.induce {x : Fin k | x ≠ v}).Connected) →
      3 ≤ (Finset.univ.filter (fun v : Fin k => Even (B.degree v))).card →
      (∃ v : Fin k, 3 ≤ B.degree v) →
      (Odd k → ∀ w a b : Fin k, B.degree w = 2 → B.Adj w a → B.Adj w b → a ≠ b → B.Adj a b) →
      (∀ v : Fin k, B.degree v ≤ 5) →
      ∀ (y : Fin k) (t : Fin k → ℕ), (∀ v, t v ≤ 2) →
        ∃ L : List (Fin k × Fin k × B.Subgraph),
          (∀ x ∈ L, x.1 ≠ x.2.1 ∧ ∃ p : B.Walk x.1 x.2.1, p.IsPath ∧ p.toSubgraph = x.2.2) ∧
          L.Pairwise (fun x y => Disjoint x.2.2.edgeSet y.2.2.edgeSet) ∧
          (⋃ x ∈ L, x.2.2.edgeSet) = B.edgeSet ∧
          let e (v : Fin k) : ℕ := L.countP (fun x => decide (x.1 = v ∨ x.2.1 = v))
          let S : ℕ := ∑ v ∈ Finset.univ.erase y, Int.natAbs ((e v : ℤ) - (t v : ℤ))
          S + 1 ≤ k ∧ e y + S ≤ k + 1 := by
  intro k B _ hk5 hconn h2c_del _ _ _ hΔ y t ht
  have h2c : IsTwoConnected B := ⟨by rw [Fintype.card_fin]; omega, hconn, h2c_del⟩
  obtain ⟨L, hdecomp, hS1, hS2⟩ := erdos_583_R2_H1 B h2c hΔ y t (fun v _ => ht v)
  let L' : List (Fin k × Fin k × B.Subgraph) := L.map (fun P => (P.fst, P.snd, P.walk.toSubgraph))
  refine ⟨L', ?_, ?_, ?_, ?_⟩
  · intro x hx
    rcases List.mem_map.mp hx with ⟨P, _, rfl⟩
    exact ⟨P.ne_ends, P.walk, P.isPath, rfl⟩
  · rw [List.pairwise_map]
    exact hdecomp.1
  · ext e
    simp only [L', Set.mem_iUnion, List.mem_map]
    constructor
    · rintro ⟨_, ⟨P, hPL, rfl⟩, he⟩
      rw [← hdecomp.2]
      exact Set.mem_iUnion₂.mpr ⟨P, hPL, he⟩
    · intro he
      rw [← hdecomp.2] at he
      rcases Set.mem_iUnion₂.mp he with ⟨P, hPL, hPe⟩
      exact ⟨(P.fst, P.snd, P.walk.toSubgraph), ⟨P, hPL, rfl⟩, hPe⟩
  · dsimp only
    have he_eq : ∀ v : Fin k, L'.countP (fun x => decide (x.1 = v ∨ x.2.1 = v)) = endCount L v :=
      fun v => countP_map_eq_endCount L v
    have hS_eq : (∑ v ∈ Finset.univ.erase y,
          Int.natAbs ((L'.countP (fun x => decide (x.1 = v ∨ x.2.1 = v)) : ℤ) - (t v : ℤ))) =
        ∑ v ∈ Finset.univ.erase y, Nat.dist (endCount L v) (t v) :=
      Finset.sum_congr rfl (fun v _ => by rw [he_eq v, natAbs_sub_eq_natDist])
    rw [hS_eq, he_eq y]
    rw [Fintype.card_fin] at hS1 hS2
    exact ⟨hS1, hS2⟩

end Erdos583.R2H1Final
