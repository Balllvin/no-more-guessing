import C3SingleV6C5
import C3SingleV6C4
import Erdos583R2H1Final

/-!
# Erdős Problem 583 — Unconditional `Δ ≤ 6, |V_6| ≤ 1` Theorem (`T2SingleV6Complete`)

**100% UNCONDITIONAL, ZERO-HYPOTHESIS, ZERO-`sorry`, ZERO-`maxHeartbeats` PROOF** of Gallai's
Conjecture (plus the even-`n` floor `n / 2` bound!) for EVERY connected finite simple graph `G`
with maximum degree `Δ(G) ≤ 6` and at most ONE vertex of degree `6` (`|V_6(G)| ≤ 1`):

- Snaps directly onto Delta<=5 stage (`Erdos583R2H1Final.olean`) to discharge `H1HalfCleanExcHyp`
  unconditionally across ALL connected `Δ ≤ 5` graphs.
- Closes ALL `k(v₀) ≥ 3` cases via `C3SingleV6Base.singleV6Goal_of_k_ge_three` (with ZERO
  `exc_full` gaps via the 7 kernel-verified attachment templates).
- Closes ALL `k(v₀) ≤ 2` apex-forest cases via `C4ApexForest` (`singleV6Goal_of_apex_forest`).
- Closes ALL remaining `k(v₀) ≤ 2` cases (`|V| ≥ 8`) by strong induction through the exact
  priority chain `C1 → C3 → C5Deg2_Off → C4 → C5_444_Off` (`C3SingleV6C1C3`, `C3SingleV6C5`,
  `C3SingleV6C4`).

Exports:
- `Erdos583.T2SingleV6Complete.h1HalfCleanExcHyp_proved`
- `Erdos583.T2SingleV6Complete.singleV6Goal_uncond`
- `Erdos583.T2SingleV6Complete.erdos_583_of_maxDeg6_single_v6`
- `Erdos583.T2SingleV6Complete.erdos_583_of_maxDeg6_single_v6_pathList`
-/

open SimpleGraph
open Erdos583.C6Api
open Erdos583.C5BlockReduction
open Erdos583.C3H2Deg6Lifts
open Erdos583.C3BPReductions
open Erdos583.C3HalfCleanMasterSkeleton
open Erdos583.C5R2H1Bridge
open Erdos583.C5R2H1SnapC3C5Deg2
open Erdos583.R2H1Final
open Erdos583.C3H2SingleV6Complete
open Erdos583.C3SingleV6C1C3
open Erdos583.C3SingleV6C5
open Erdos583.C3SingleV6C4

namespace Erdos583.T2SingleV6Complete

/- ## Section 1: Unconditional `H1HalfCleanExcHyp` from Sealed Delta<=5 stage (`Erdos583R2H1Final`) -/

/-- **Unconditional `H1HalfCleanExcHyp`:**
Every connected finite simple graph on `Fin n` with `Δ ≤ 5` satisfies `HalfCleanExc` —
discharged unconditionally by snapping all 8 proved Delta<=5 stage step contracts onto
`C3HalfCleanMasterSkeleton.halfCleanExc_master_of_steps`! -/
theorem h1HalfCleanExcHyp_proved : H1HalfCleanExcHyp := fun _ H _ hconn hΔ =>
  halfCleanExc_master_of_steps
    hcBaseLeFiveHyp_proved
    hcRule2StepHyp_proved
    hcC1StepHyp_proved
    hcC2StepHyp_proved
    hcC5Deg2StepHyp_proved
    hcC3StepHyp_proved
    hcC4StepHyp_proved
    hcC5444StepHyp_proved
    H hconn hΔ

/- ## Section 2: Master Strong Induction for `Δ ≤ 6, |V_6| ≤ 1` -/

private theorem singleV6Goal_fin_uncond (n : ℕ) :
    ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      G.Connected → MaxDeg6AtMostOneV6 G → SingleV6Goal G := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro G _ hconn h6
    have hIH : SingleV6IH (Fintype.card (Fin n)) := fun m hm H _ hHconn hH6 =>
      ih m (by simpa using hm) H hHconn hH6
    by_cases hle5 : ∀ w : Fin n, G.degree w ≤ 5
    · exact singleV6Goal_of_maxDeg_le_five G hconn hle5
    · push Not at hle5
      obtain ⟨v₀, hv₀_gt⟩ := hle5
      have hv₀ : G.degree v₀ = 6 := le_antisymm (h6.1 v₀) hv₀_gt
      have hother_le5 : ∀ w : Fin n, w ≠ v₀ → G.degree w ≤ 5 := fun w hw => by
        have hle := h6.1 w
        have hne6 : G.degree w ≠ 6 := fun h => hw (h6.2 w v₀ h hv₀)
        omega
      by_cases hk3 : 3 ≤ ((G.neighborFinset v₀).filter (fun w => Even (G.degree w))).card
      · exact singleV6Goal_of_k_ge_three hconn hv₀ hother_le5 hk3 h1HalfCleanExcHyp_proved
      · have hk2 : ((G.neighborFinset v₀).filter (fun w => Even (G.degree w))).card ≤ 2 := by omega
        by_cases haf : IsApexForest G v₀
        · exact singleV6Goal_of_apex_forest G (by rw [hv₀]; exact ⟨3, rfl⟩) haf
        · have h8 : 8 ≤ Fintype.card (Fin n) :=
            eight_le_card_of_k_le2_not_apex_forest hv₀ hk2 haf
          have h6_card : 6 ≤ Fintype.card (Fin n) := by omega
          by_cases hC1 : HasC1 G
          · exact singleV6Goal_of_HasC1 hconn h6 hC1 hIH
          · by_cases hC3 : HasC3 G
            · exact singleV6Goal_of_HasC3 hconn h6 h8 hC3 hIH
            · by_cases hC5d2 : HasC5Deg2_Off G v₀
              · exact singleV6Goal_of_HasC5Deg2_Off hconn h6 h6_card hC3 hC5d2 hIH
              · by_cases hC4 : HasC4 G
                · exact singleV6Goal_of_HasC4 hconn h6 h6_card hC1 hC3
                    (not_hasC5Deg2_of_not_off hv₀ hC5d2) hC4 hIH
                · have hdich := single_v6_k_le2_dichotomy G hconn hother_le5 hk2 haf
                  have hC5_444 : HasC5_444_Off G v₀ := by
                    rcases hdich with h | h | h | h | h
                    · exact absurd h hC1
                    · exact absurd h hC3
                    · exact absurd h hC5d2
                    · exact absurd h hC4
                    · exact h
                  exact singleV6Goal_of_HasC5_444_Off hconn h6 h6_card hv₀ hk2 hC3 hC4 hC5_444 hIH

/- ## Section 3: Unconditional Landmark Theorems (Arbitrary `[Fintype V]`) -/

/-- **Unconditional `SingleV6Goal` Theorem (`singleV6Goal_uncond`):**
Every connected finite simple graph `G` with `Δ(G) ≤ 6` and at most ONE degree-6 vertex
decomposes into `≤ (|V| + 1) / 2` edge-disjoint pure simple paths — AND `≤ |V| / 2` when
`|V|` is even! ZERO hypotheses, ZERO `sorry`, strictly standard axioms! -/
theorem singleV6Goal_uncond {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hconn : G.Connected) (h6 : MaxDeg6AtMostOneV6 G) :
    SingleV6Goal G := by
  classical
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let G' : SimpleGraph (Fin (Fintype.card V)) := SimpleGraph.comap e.symm G
  let iso : G ≃g G' := { toEquiv := e, map_rel_iff' := by intro a b; simp [G'] }
  have hconn' : G'.Connected := by
    obtain ⟨w₀⟩ := hconn.nonempty
    refine @SimpleGraph.Connected.mk _ _ ?_ ⟨e w₀⟩
    intro x y
    obtain ⟨p⟩ := hconn (e.symm x) (e.symm y)
    exact ⟨(p.map iso.toHom).copy (by simp [iso]) (by simp [iso])⟩
  have hdeg' : ∀ x : Fin (Fintype.card V), G'.degree x = G.degree (e.symm x) := fun x => by
    have h1 := iso.degree_eq (e.symm x)
    have h2 : iso (e.symm x) = x := e.apply_symm_apply x
    rwa [h2] at h1
  have h6' : MaxDeg6AtMostOneV6 G' :=
    maxDeg6AtMostOneV6_of_inj_deg_le h6 e.symm e.symm.injective (fun x => (hdeg' x).le)
  exact singleV6Goal_of_iso iso.symm (singleV6Goal_fin_uncond (Fintype.card V) G' hconn' h6')

/-- **Unconditional `Δ ≤ 6, |V_6| ≤ 1` Path-List Theorem (`erdos_583_of_maxDeg6_single_v6_pathList`):**
Every connected finite simple graph `G` with `∀ v, G.degree v ≤ 6` and
`(Finset.univ.filter (fun v => G.degree v = 6)).card ≤ 1` decomposes into `≤ (|V| + 1) / 2`
edge-disjoint pure simple paths (and `≤ |V| / 2` when `Even |V|`). -/
theorem erdos_583_of_maxDeg6_single_v6_pathList {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hconn : G.Connected)
    (hΔ : ∀ v : V, G.degree v ≤ 6)
    (hv6 : (Finset.univ.filter (fun v : V => G.degree v = 6)).card ≤ 1) :
    ∃ L : List (PathPiece G),
      IsPathListDecomp G L ∧
      L.length ≤ (Fintype.card V + 1) / 2 ∧
      (Even (Fintype.card V) → L.length ≤ Fintype.card V / 2) := by
  have h6 : MaxDeg6AtMostOneV6 G := ⟨hΔ, fun u w hu hw =>
    Finset.card_le_one.mp hv6 u (Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu⟩)
      w (Finset.mem_filter.mpr ⟨Finset.mem_univ w, hw⟩)⟩
  exact singleV6Goal_uncond G hconn h6

/-- **Unconditional `Δ ≤ 6, |V_6| ≤ 1` Gallai Conjecture (`erdos_583_of_maxDeg6_single_v6`):**
Every connected finite simple graph `G` with `Δ(G) ≤ 6` and at most ONE vertex of degree `6`
satisfies the exact Erdős #583 / Gallai's Conjecture statement (`∃ D : Finset G.Subgraph`,
pure simple path subgraphs, edge-disjoint decomposition, `D.card ≤ ⌈|V|/2⌉₊`)!
ZERO hypotheses, ZERO `sorry`, ZERO `maxHeartbeats`, strictly `[propext, Classical.choice, Quot.sound]`! -/
theorem erdos_583_of_maxDeg6_single_v6 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hconn : G.Connected)
    (hΔ : ∀ v : V, G.degree v ≤ 6)
    (hv6 : (Finset.univ.filter (fun v : V => G.degree v = 6)).card ≤ 1) :
    ∃ D : Finset G.Subgraph,
      (∀ H ∈ D, Erdos583.IsPathSubgraph H) ∧
      IsDecomposition G D ∧
      D.card ≤ ⌈(Fintype.card V : ℚ) / 2⌉₊ := by
  obtain ⟨L, hL, hlen, _⟩ := erdos_583_of_maxDeg6_single_v6_pathList G hconn hΔ hv6
  obtain ⟨D, hP, hDec, hCard⟩ := hL.toFinset_decomp
  exact ⟨D, hP, hDec, by rw [ceil_div_two_eq]; exact hCard.trans hlen⟩

end Erdos583.T2SingleV6Complete
