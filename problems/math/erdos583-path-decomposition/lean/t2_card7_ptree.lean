import C4Card7Sec45
import Erdos583R2H1Final

/-!
# Extended H2/Small-Block Reduction (`T2Card7PTree`): Unconditional `PTree B` for ALL 2-Connected `|V(B)| ≤ 7`

Snaps `C4Card7Sec45` directly onto zero-hypothesis `Erdos583R2H1Final` to prove:
1. `halfClean_of_connected_card_ge_six_deg_le_five`: Unconditional `HalfClean G` for every
   connected graph `G` with `6 ≤ |V(G)|` and `Δ(G) ≤ 5`.
2. `pTree_at_del_y_card_seven`: Complete Branch 3D (`del-y`) lift on `|W| = 7`, dispatching the
   sole exceptional configuration to `C4FullPTreeCard7.pTree_at_exceptional_card7`.
3. `pTree_of_card_seven`: Unconditional `PTree B` for EVERY 2-connected graph `B` with `|V(B)| = 7`.
4. `pTree_of_card_le_seven`: Unconditional `PTree B` for EVERY 2-connected graph `B` with `|V(B)| ≤ 7`
   (ALL `Δ`, ZERO hypotheses, strictly `[propext, Classical.choice, Quot.sound]`).
-/

namespace Erdos583.T2Card7PTree

open SimpleGraph
open Erdos583.C5BlockReduction
open Erdos583.C5CleanPair
open Erdos583.C5ForestCleanPair
open Erdos583.C5HalfCleanCore
open Erdos583.C5TriFreeCactusPTree
open Erdos583.C3HalfCleanMasterSkeleton
open Erdos583.C3H2BookProofs7And8
open Erdos583.C6H2Complete
open Erdos583.C4FullPTreeCard7

/- ## 1. Unconditional `HalfClean` for Connected `|V| ≥ 6, Δ ≤ 5` Graphs -/

/-- **Unconditional `HalfClean` for every connected graph with `6 ≤ |V|` and `Δ ≤ 5`!** -/
theorem halfClean_of_connected_card_ge_six_deg_le_five
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hconn : G.Connected) (h6 : 6 ≤ Fintype.card V) (hΔ : ∀ v : V, G.degree v ≤ 5) :
    HalfClean G :=
  halfClean_of_halfCleanExc_of_card_ge_six h6
    (halfCleanExc_master_of_steps
      Erdos583.C5R2H1Bridge.hcBaseLeFiveHyp_proved
      Erdos583.C5R2H1Bridge.hcRule2StepHyp_proved
      Erdos583.C5R2H1Bridge.hcC1StepHyp_proved
      Erdos583.C5R2H1Bridge.hcC2StepHyp_proved
      Erdos583.C5R2H1SnapC3C5Deg2.hcC5Deg2StepHyp_proved
      Erdos583.C5R2H1SnapC3C5Deg2.hcC3StepHyp_proved
      Erdos583.C5R2H1Bridge.hcC4StepHyp_proved
      Erdos583.R2H1Final.hcC5444StepHyp_proved
      G hconn hΔ)

/-- For any 2-connected `7`-vertex graph `B` and any vertex `v`, the `6`-vertex induced subgraph
`B.induce {z | z ≠ v}` is connected with `Δ ≤ 5`, hence unconditionally satisfies `HalfClean`! -/
theorem halfClean_induce_erase_of_twoConnected_card7
    {W : Type*} [Fintype W] [DecidableEq W]
    {B : SimpleGraph W} [DecidableRel B.Adj]
    (h2c : IsTwoConnected B) (hcard : Fintype.card W = 7) (v : W)
    [DecidableRel (B.induce {z : W | z ≠ v}).Adj] :
    HalfClean (B.induce {z : W | z ≠ v}) := by
  have hcard6 : Fintype.card {z : W | z ≠ v} = 6 := by
    have h1 : Fintype.card {z : W // z = v} = 1 := Fintype.card_unique
    change Fintype.card {z : W // z ≠ v} = 6
    rw [Fintype.card_subtype_compl, h1, hcard]
  have hΔ5 : ∀ x : {z : W // z ≠ v}, (B.induce {z : W | z ≠ v}).degree x ≤ 5 := by
    intro x
    have hlt := (B.induce {z : W | z ≠ v}).degree_lt_card_verts x
    omega
  exact halfClean_of_connected_card_ge_six_deg_le_five
    (B.induce {z : W | z ≠ v}) (h2c.2.2 v) (by omega) hΔ5

/-- Every vertex of a 2-connected finite graph has degree `≥ 2`. -/
private lemma min_deg_ge_two {W : Type*} [Fintype W] [DecidableEq W]
    {B : SimpleGraph W} [DecidableRel B.Adj] (h2c : IsTwoConnected B) (v : W) :
    2 ≤ B.degree v := by
  by_contra hlt
  have hle1 : (B.neighborFinset v).card ≤ 1 := by
    rw [B.card_neighborFinset_eq_degree]; omega
  -- Pick `w ≠ v` covering `B.neighborFinset v` (if nonempty, its unique element; else any `w ≠ v`).
  have hge3 : 3 ≤ Fintype.card W := h2c.1
  have hex_w : ∃ w : W, w ≠ v ∧ ∀ u : W, B.Adj v u → u = w := by
    by_cases hne : (B.neighborFinset v).Nonempty
    · obtain ⟨w, hw⟩ := Finset.card_eq_one.mp (le_antisymm hle1 (Finset.card_pos.mpr hne))
      have hwv : w ≠ v := ((mem_neighborFinset B v w).mp (hw ▸ Finset.mem_singleton_self w)).ne.symm
      refine ⟨w, hwv, fun u hu => ?_⟩
      have := (mem_neighborFinset B v u).mpr hu
      rw [hw, Finset.mem_singleton] at this; exact this
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      have hpos : 0 < (Finset.univ.erase v).card := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ]; omega
      obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos
      refine ⟨w, (Finset.mem_erase.mp hw).1, fun u hu => ?_⟩
      have := (mem_neighborFinset B v u).mpr hu
      rw [hne] at this; exact absurd this (Finset.notMem_empty u)
  rcases hex_w with ⟨w, hwv, huniq⟩
  -- Pick `z ∉ {v, w}` (`|W| ≥ 3`).
  have hz_ex : ∃ z : W, z ≠ v ∧ z ≠ w := by
    have hcard_er : ((Finset.univ.erase v).erase w).card = Fintype.card W - 2 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hwv, Finset.mem_univ w⟩),
        Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ]; omega
    obtain ⟨z, hz⟩ := Finset.card_pos.mp (by omega : 0 < ((Finset.univ.erase v).erase w).card)
    exact ⟨z, (Finset.mem_erase.mp (Finset.mem_of_mem_erase hz)).1, (Finset.mem_erase.mp hz).1⟩
  rcases hz_ex with ⟨z, hzv, hzw⟩
  -- By `h2c.2.2 w`, `v` and `z` are connected in `B.induce {x | x ≠ w}`!
  have hreach := (h2c.2.2 w) ⟨v, hwv.symm⟩ ⟨z, hzw⟩
  obtain ⟨p⟩ := hreach
  cases p with
  | nil => exact hzv rfl
  | @cons _ u _ hadj _ =>
    exact u.2 (huniq u.1 hadj)

/- ## 2. Exact Universal `del-y` `Φ`-Identity (Section 6A) -/

/-- On a 7-vertex graph `B` in Branch 3D (no slack vertices: even vertices ≠ `y` have `t ∈ {0, 1}`,
odd vertices ≠ `y` have `t ∈ {0, 2}`), lifting a clean decomposition `L_H` of `H = deleteVertexEdges B y`
by extending `S_ext = R_ext ∪ Q_hit` satisfies the exact universal identity:
`Φ + 2 * R_ext.card + B₀'.card = 6 + R.card + 2 * B_hit.card`! -/
private lemma del_y_phi_eq {W : Type*} [Fintype W] [DecidableEq W]
    {B : SimpleGraph W} [DecidableRel B.Adj]
    (hcard : Fintype.card W = 7)
    (y : W) (t : W → ℕ)
    (ht_ev : ∀ v : W, v ≠ y → Even (B.degree v) → t v = 0 ∨ t v = 1)
    (ht_odd : ∀ v : W, v ≠ y → Odd (B.degree v) → t v = 0 ∨ t v = 2)
    {L_H : List (PathPiece (deleteVertexEdges B y))}
    (hclean_H : IsCleanDecomp (deleteVertexEdges B y) L_H)
    {R_ext : Finset W}
    (hR_ext_sub : R_ext ⊆ (B.neighborFinset y).filter (fun v => Even (B.degree v) ∧ t v = 0))
    {L : List (PathPiece B)}
    (hec_nbr : ∀ w ∈ B.neighborFinset y,
      endCount L w =
        if w ∈ R_ext ∪ ((B.neighborFinset y).filter (fun v => Odd (B.degree v) ∧ t v = 0) ∩
            evenSupport (deleteVertexEdges B y) L_H)
        then endCount L_H w - 1 else endCount L_H w + 1)
    (hec_out : ∀ w : W, w ≠ y → w ∉ B.neighborFinset y → endCount L w = endCount L_H w) :
    let H := deleteVertexEdges B y
    let N := B.neighborFinset y
    let M := (Finset.univ.erase y) \ N
    let R := N.filter (fun v => Even (B.degree v) ∧ t v = 0)
    let B₀' := M.filter (fun v => Even (B.degree v) ∧ t v = 0)
    let B_hit := B₀' ∩ evenSupport H L_H
    (∑ v ∈ Finset.univ.erase y, Nat.dist (endCount L v) (t v)) + 2 * R_ext.card + B₀'.card =
      6 + R.card + 2 * B_hit.card := by
  classical
  dsimp only
  let H := deleteVertexEdges B y
  let N := B.neighborFinset y
  let M := (Finset.univ.erase y) \ N
  let R := N.filter (fun v => Even (B.degree v) ∧ t v = 0)
  let Q₀ := N.filter (fun v => Odd (B.degree v) ∧ t v = 0)
  let Q_hit := Q₀ ∩ evenSupport H L_H
  let B₀' := M.filter (fun v => Even (B.degree v) ∧ t v = 0)
  let B_hit := B₀' ∩ evenSupport H L_H
  have hpt : ∀ v ∈ Finset.univ.erase y,
      Nat.dist (endCount L v) (t v) + (if v ∈ R_ext then 2 else 0) + (if v ∈ B₀' then 1 else 0) =
        1 + (if v ∈ R then 1 else 0) + (if v ∈ B_hit then 2 else 0) := by
    intro v hv
    have hvy : v ≠ y := (Finset.mem_erase.mp hv).1
    by_cases hvN : v ∈ N
    · have hv_notM : v ∉ M := fun h => (Finset.mem_sdiff.mp h).2 hvN
      have hv_notB0' : v ∉ B₀' := fun h => hv_notM (Finset.mem_filter.mp h).1
      have hv_notBhit : v ∉ B_hit := fun h => hv_notB0' (Finset.mem_inter.mp h).1
      rw [if_neg hv_notB0', if_neg hv_notBhit]
      have hyadj : B.Adj y v := (mem_neighborFinset B y v).mp hvN
      have hdegH : H.degree v + 1 = B.degree v := deleteVertexEdges_degree_adj B hyadj
      have hposB : 0 < B.degree v := by
        rw [← B.card_neighborFinset_eq_degree]
        exact Finset.card_pos.mpr ⟨y, (mem_neighborFinset B v y).mpr hyadj.symm⟩
      rw [hec_nbr v hvN]
      by_cases hevB : Even (B.degree v)
      · have hoddH : Odd (H.degree v) := by rcases hevB with ⟨m, hm⟩; exact ⟨m - 1, by omega⟩
        have hecH1 : endCount L_H v = 1 := hclean_H.2.1 v hoddH
        have hv_notQhit : v ∉ Q_hit := fun h =>
          Nat.not_even_iff_odd.mpr (Finset.mem_filter.mp (Finset.mem_inter.mp h).1).2.1 hevB
        rcases ht_ev v hvy hevB with ht0 | ht1
        · have hvR : v ∈ R := Finset.mem_filter.mpr ⟨hvN, hevB, ht0⟩
          rw [if_pos hvR, ht0, hecH1]
          by_cases hvRe : v ∈ R_ext
          · rw [if_pos (Finset.mem_union_left _ hvRe), if_pos hvRe]; simp [Nat.dist]
          · have hv_notU : v ∉ R_ext ∪ Q_hit := Finset.notMem_union.mpr ⟨hvRe, hv_notQhit⟩
            rw [if_neg hv_notU, if_neg hvRe]; simp [Nat.dist]
        · have hv_notR : v ∉ R := fun h => by have := (Finset.mem_filter.mp h).2.2; omega
          have hv_notRe : v ∉ R_ext := fun h => hv_notR (hR_ext_sub h)
          have hv_notU : v ∉ R_ext ∪ Q_hit := Finset.notMem_union.mpr ⟨hv_notRe, hv_notQhit⟩
          rw [if_neg hv_notR, if_neg hv_notRe, if_neg hv_notU, ht1, hecH1]
          simp [Nat.dist]
      · have hoddB : Odd (B.degree v) := Nat.not_even_iff_odd.mp hevB
        have hevH : Even (H.degree v) := by rcases hoddB with ⟨m, hm⟩; exact ⟨m, by omega⟩
        have hv_notR : v ∉ R := fun h => hevB (Finset.mem_filter.mp h).2.1
        have hv_notRe : v ∉ R_ext := fun h => hv_notR (hR_ext_sub h)
        rw [if_neg hv_notR, if_neg hv_notRe]
        rcases ht_odd v hvy hoddB with ht0 | ht2
        · have hvQ0 : v ∈ Q₀ := Finset.mem_filter.mpr ⟨hvN, hoddB, ht0⟩
          rw [ht0]
          by_cases hvQh : v ∈ Q_hit
          · have hecH2 : endCount L_H v = 2 := (mem_evenSupport.mp (Finset.mem_inter.mp hvQh).2).2
            rw [if_pos (Finset.mem_union_right _ hvQh), hecH2]; simp [Nat.dist]
          · have hv_notU : v ∉ R_ext ∪ Q_hit := Finset.notMem_union.mpr ⟨hv_notRe, hvQh⟩
            rcases hclean_H.2.2 v hevH with h0 | h2
            · rw [if_neg hv_notU, h0]; simp [Nat.dist]
            · exact absurd (Finset.mem_inter.mpr ⟨hvQ0, mem_evenSupport.mpr ⟨hevH, h2⟩⟩) hvQh
        · have hv_notQ0 : v ∉ Q₀ := fun h => by have := (Finset.mem_filter.mp h).2.2; omega
          have hv_notQh : v ∉ Q_hit := fun h => hv_notQ0 (Finset.mem_inter.mp h).1
          have hv_notU : v ∉ R_ext ∪ Q_hit := Finset.notMem_union.mpr ⟨hv_notRe, hv_notQh⟩
          rw [if_neg hv_notU, ht2]
          rcases hclean_H.2.2 v hevH with h0 | h2
          · rw [h0]; simp [Nat.dist]
          · rw [h2]; simp [Nat.dist]
    · have hvM : v ∈ M := Finset.mem_sdiff.mpr ⟨hv, hvN⟩
      have hv_notR : v ∉ R := fun h => hvN (Finset.mem_filter.mp h).1
      have hv_notRe : v ∉ R_ext := fun h => hv_notR (hR_ext_sub h)
      rw [if_neg hv_notR, if_neg hv_notRe, hec_out v hvy hvN]
      have hdegH : H.degree v = B.degree v :=
        deleteVertexEdges_degree_not_adj B hvy (fun h => hvN ((mem_neighborFinset B y v).mpr h))
      by_cases hevB : Even (B.degree v)
      · have hevH : Even (H.degree v) := hdegH.symm ▸ hevB
        rcases ht_ev v hvy hevB with ht0 | ht1
        · have hvB0' : v ∈ B₀' := Finset.mem_filter.mpr ⟨hvM, hevB, ht0⟩
          rw [if_pos hvB0', ht0]
          by_cases hvBh : v ∈ B_hit
          · have hecH2 : endCount L_H v = 2 := (mem_evenSupport.mp (Finset.mem_inter.mp hvBh).2).2
            rw [if_pos hvBh, hecH2]; simp [Nat.dist]
          · rcases hclean_H.2.2 v hevH with h0 | h2
            · rw [if_neg hvBh, h0]; simp [Nat.dist]
            · exact absurd (Finset.mem_inter.mpr ⟨hvB0', mem_evenSupport.mpr ⟨hevH, h2⟩⟩) hvBh
        · have hv_notB0' : v ∉ B₀' := fun h => by have := (Finset.mem_filter.mp h).2.2; omega
          have hv_notBh : v ∉ B_hit := fun h => hv_notB0' (Finset.mem_inter.mp h).1
          rw [if_neg hv_notB0', if_neg hv_notBh, ht1]
          rcases hclean_H.2.2 v hevH with h0 | h2
          · rw [h0]; simp [Nat.dist]
          · rw [h2]; simp [Nat.dist]
      · have hoddB : Odd (B.degree v) := Nat.not_even_iff_odd.mp hevB
        have hoddH : Odd (H.degree v) := hdegH.symm ▸ hoddB
        have hv_notB0' : v ∉ B₀' := fun h => hevB (Finset.mem_filter.mp h).2.1
        have hv_notBh : v ∉ B_hit := fun h => hv_notB0' (Finset.mem_inter.mp h).1
        rw [if_neg hv_notB0', if_neg hv_notBh, hclean_H.2.1 v hoddH]
        rcases ht_odd v hvy hoddB with ht0 | ht2
        · rw [ht0]; simp [Nat.dist]
        · rw [ht2]; simp [Nat.dist]
  have hsum := Finset.sum_congr rfl hpt
  simp only [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one] at hsum
  have hcard_er : (Finset.univ.erase y).card = 6 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ y), Finset.card_univ, hcard]
  have hN_sub : N ⊆ Finset.univ.erase y := fun v hv =>
    Finset.mem_erase.mpr ⟨((mem_neighborFinset B y v).mp hv).ne.symm, Finset.mem_univ v⟩
  have hR_sub : R ⊆ Finset.univ.erase y := (Finset.filter_subset _ _).trans hN_sub
  have hRe_sub : R_ext ⊆ Finset.univ.erase y := hR_ext_sub.trans hR_sub
  have hB0'_sub : B₀' ⊆ Finset.univ.erase y := (Finset.filter_subset _ _).trans Finset.sdiff_subset
  have hBhit_sub : B_hit ⊆ Finset.univ.erase y := Finset.inter_subset_left.trans hB0'_sub
  have hsum_ind : ∀ (S : Finset W) (c : ℕ), S ⊆ Finset.univ.erase y →
      ∑ v ∈ Finset.univ.erase y, (if v ∈ S then c else 0) = c * S.card := by
    intro S c hS
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hS,
      Finset.sum_const, smul_eq_mul, mul_comm]
  rw [hsum_ind R_ext 2 hRe_sub, hsum_ind B₀' 1 hB0'_sub, hsum_ind R 1 hR_sub,
    hsum_ind B_hit 2 hBhit_sub, hcard_er, one_mul, one_mul] at hsum
  exact hsum

/- ## 3. Complete Branch 3D (`pTree_at_del_y_card_seven`) -/

/-- **Branch 3D (`del-y`) Theorem on `|W| = 7`:**
Under Branch 3D hypotheses (`2 ≤ deg y ≤ 5`, `Odd |B₀|`, `∃ u, deg u = 6`, all universal vertices
in `B₀`, no slack vertices), deleting `y` and lifting `HalfClean (B - y)` via 0-cont / 1-cont
succeeds for ALL cases except the sole exceptional configuration (`d = 4, b' = 1, r = 2, q₀ = 2`,
both `R` universal), which is dispatched directly to `pTree_at_exceptional_card7`! -/
theorem pTree_at_del_y_card_seven {W : Type*} [Fintype W] [DecidableEq W]
    {B : SimpleGraph W} [DecidableRel B.Adj]
    (hcard : Fintype.card W = 7)
    (y : W) (t : W → ℕ)
    (hd_ge2 : 2 ≤ B.degree y) (hd_le5 : B.degree y ≤ 5)
    (hodd_B0 : Odd ((Finset.univ.erase y).filter (fun v => Even (B.degree v) ∧ t v = 0)).card)
    (huniv_ex : ∃ u : W, B.degree u = 6)
    (huniv_in_B0 : ∀ u : W, B.degree u = 6 →
      u ∈ (Finset.univ.erase y).filter (fun v => Even (B.degree v) ∧ t v = 0))
    (ht_ev : ∀ v : W, v ≠ y → Even (B.degree v) → t v = 0 ∨ t v = 1)
    (ht_odd : ∀ v : W, v ≠ y → Odd (B.degree v) → t v = 0 ∨ t v = 2)
    [DecidableRel (B.induce {z : W | z ≠ y}).Adj]
    (hH : HalfClean (B.induce {z : W | z ≠ y})) :
    ∃ L : List (PathPiece B),
      IsPathListDecomp B L ∧
      (∑ v ∈ Finset.univ.erase y, Nat.dist (endCount L v) (t v)) + 1 ≤ 7 ∧
      endCount L y + ∑ v ∈ Finset.univ.erase y, Nat.dist (endCount L v) (t v) ≤ 8 := by
  classical
  let H := deleteVertexEdges B y
  let N := B.neighborFinset y
  let M := (Finset.univ.erase y) \ N
  let B₀ := (Finset.univ.erase y).filter (fun v => Even (B.degree v) ∧ t v = 0)
  let R := N.filter (fun v => Even (B.degree v) ∧ t v = 0)
  let Q₀ := N.filter (fun v => Odd (B.degree v) ∧ t v = 0)
  let B₀' := M.filter (fun v => Even (B.degree v) ∧ t v = 0)
  change Odd B₀.card at hodd_B0
  have hN_card : N.card = B.degree y := B.card_neighborFinset_eq_degree y
  have hN_sub : N ⊆ Finset.univ.erase y := fun v hv =>
    Finset.mem_erase.mpr ⟨((mem_neighborFinset B y v).mp hv).ne.symm, Finset.mem_univ v⟩
  have hM_card : M.card = 6 - B.degree y := by
    have h1 : (Finset.univ.erase y).card = 6 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ y), Finset.card_univ, hcard]
    rw [Finset.card_sdiff_of_subset hN_sub, h1, hN_card]
  have hB0'_le_M : B₀'.card ≤ M.card := Finset.card_le_card (Finset.filter_subset _ _)
  have hB0_split : B₀.card = R.card + B₀'.card := by
    have hdisj : Disjoint R B₀' := by
      rw [Finset.disjoint_left]; intro v hvR hvB
      exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hvB).1).2 (Finset.mem_filter.mp hvR).1
    have hunion : R ∪ B₀' = B₀ := by
      ext v
      simp only [R, B₀', B₀, M, Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff]
      constructor
      · rintro (⟨hvN, h⟩ | ⟨⟨hve, _⟩, h⟩)
        · exact ⟨hN_sub hvN, h⟩
        · exact ⟨hve, h⟩
      · rintro ⟨hve, h⟩
        by_cases hvN : v ∈ N
        · exact Or.inl ⟨hvN, h⟩
        · exact Or.inr ⟨⟨hve, hvN⟩, h⟩
    rw [← hunion, Finset.card_union_of_disjoint hdisj]
  have hdisj_RQ : Disjoint R Q₀ := by
    rw [Finset.disjoint_left]; intro v hvR hvQ
    exact Nat.not_even_iff_odd.mpr (Finset.mem_filter.mp hvQ).2.1 (Finset.mem_filter.mp hvR).2.1
  have hRQ_le_d : R.card + Q₀.card ≤ B.degree y := by
    rw [← Finset.card_union_of_disjoint hdisj_RQ, ← hN_card]
    exact Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
  -- `1 ≤ R.card` because every universal vertex is adjacent to `y` and lies in `B₀`!
  have hR_pos : 1 ≤ R.card := by
    rcases huniv_ex with ⟨u, hdu⟩
    have huB0 := huniv_in_B0 u hdu
    have huy : u ≠ y := (Finset.mem_erase.mp (Finset.mem_filter.mp huB0).1).1
    have huN : u ∈ N := by
      have hNu := neighborFinset_eq_erase_of_deg6_card7 hcard hdu
      have hadj : B.Adj u y :=
        (mem_neighborFinset B u y).mp (hNu ▸ Finset.mem_erase.mpr ⟨huy.symm, Finset.mem_univ y⟩)
      exact (mem_neighborFinset B y u).mpr hadj.symm
    exact Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr ⟨huN, (Finset.mem_filter.mp huB0).2⟩⟩
  have hR_le_d : R.card ≤ B.degree y := by omega
  -- Helper: parity of degrees in `H` for `R`, `Q₀`, `B₀'`.
  have hQ0_evH : ∀ v ∈ Q₀, Even (H.degree v) := by
    intro v hv
    have h1 := Finset.mem_filter.mp hv
    have hdeg : H.degree v + 1 = B.degree v := deleteVertexEdges_degree_adj B ((mem_neighborFinset B y v).mp h1.1)
    rcases h1.2.1 with ⟨m, hm⟩; exact ⟨m, by omega⟩
  have hB0'_evH : ∀ v ∈ B₀', Even (H.degree v) := by
    intro v hv
    have h1 := Finset.mem_filter.mp hv
    have h2 := Finset.mem_sdiff.mp h1.1
    have hvy : v ≠ y := (Finset.mem_erase.mp h2.1).1
    have hdeg := deleteVertexEdges_degree_not_adj B hvy (fun h => h2.2 ((mem_neighborFinset B y v).mpr h))
    exact hdeg.symm ▸ h1.2.1
  have hQ0_noty : y ∉ Q₀ := fun h =>
    B.loopless.irrefl y ((mem_neighborFinset B y y).mp (Finset.mem_filter.mp h).1)
  have hB0'_noty : y ∉ B₀' := fun h =>
    (Finset.mem_erase.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp h).1).1).1 rfl
  -- Helper: given `L_H` clean on `H` and `ext` matching `R_ext ∪ Q_hit`, run 0-cont lift and check bounds!
  have hzero_lift : ∀ (L_H : List (PathPiece H)) (hclean_H : IsCleanDecomp H L_H)
      (R_ext : Finset W) (hRe_sub : R_ext ⊆ R)
      (ext : List (W × Fin L_H.length)),
      (ext.map Prod.fst).Nodup → (ext.map Prod.snd).Nodup →
      (ext.map Prod.fst).toFinset = R_ext ∪ (Q₀ ∩ evenSupport H L_H) →
      (∀ p ∈ ext, (L_H[p.2]).fst = p.1 ∨ (L_H[p.2]).snd = p.1) →
      (6 + R.card + 2 * (B₀' ∩ evenSupport H L_H).card ≤ 6 + 2 * R_ext.card + B₀'.card) →
      (ext.length + (B.degree y - ext.length) % 2) +
        (6 + R.card + 2 * (B₀' ∩ evenSupport H L_H).card) ≤
        8 + 2 * R_ext.card + B₀'.card →
      ∃ L : List (PathPiece B),
        IsPathListDecomp B L ∧
        (∑ v ∈ Finset.univ.erase y, Nat.dist (endCount L v) (t v)) + 1 ≤ 7 ∧
        endCount L y + ∑ v ∈ Finset.univ.erase y, Nat.dist (endCount L v) (t v) ≤ 8 := by
    intro L_H hclean_H R_ext hRe_sub ext hnd_v hnd_i hset hend hphi_b hpsi_b
    have hadj_ext : ∀ p ∈ ext, B.Adj y p.1 := by
      intro p hp
      have hm : p.1 ∈ R_ext ∪ (Q₀ ∩ evenSupport H L_H) :=
        hset ▸ List.mem_toFinset.mpr (List.mem_map.mpr ⟨p, hp, rfl⟩)
      rcases Finset.mem_union.mp hm with h1 | h2
      · exact (mem_neighborFinset B y p.1).mp (Finset.mem_filter.mp (hRe_sub h1)).1
      · exact (mem_neighborFinset B y p.1).mp (Finset.mem_filter.mp (Finset.mem_inter.mp h2).1).1
    obtain ⟨L, hdec, hec_y, hec_nbr, hec_out⟩ :=
      insert_vertex_zero_cont y L_H hclean_H.1 ext hnd_v hnd_i hadj_ext hend
    have hnbr' : ∀ w ∈ N, endCount L w =
        if w ∈ R_ext ∪ (Q₀ ∩ evenSupport H L_H) then endCount L_H w - 1 else endCount L_H w + 1 := by
      intro w hw; rw [hec_nbr w hw]
      by_cases hm : w ∈ ext.map Prod.fst
      · rw [if_pos hm, if_pos (hset ▸ List.mem_toFinset.mpr hm)]
      · rw [if_neg hm, if_neg (fun h => hm (List.mem_toFinset.mp (hset.symm ▸ h)))]
    have hphi := del_y_phi_eq hcard y t ht_ev ht_odd hclean_H hRe_sub hnbr' hec_out
    change (∑ v ∈ Finset.univ.erase y, Nat.dist (endCount L v) (t v)) + 2 * R_ext.card + B₀'.card =
      6 + R.card + 2 * (B₀' ∩ evenSupport H L_H).card at hphi
    exact ⟨L, hdec, by omega, by omega⟩
  -- Helper: given `L_H` clean on `H`, `ext` matching `R_ext ∪ Q_hit`, and `x ∈ N \ (R_ext ∪ Q_hit)`
  -- with `H.degree x + endCount L_H x < 2 * ext.length`, run 1-cont lift and check bounds!
  have hone_lift : ∀ (L_H : List (PathPiece H)) (hclean_H : IsCleanDecomp H L_H)
      (R_ext : Finset W) (hRe_sub : R_ext ⊆ R)
      (ext : List (W × Fin L_H.length)),
      (ext.map Prod.fst).Nodup → (ext.map Prod.snd).Nodup →
      (ext.map Prod.fst).toFinset = R_ext ∪ (Q₀ ∩ evenSupport H L_H) →
      (∀ p ∈ ext, (L_H[p.2]).fst = p.1 ∨ (L_H[p.2]).snd = p.1) →
      ∀ (x : W), x ∈ N → x ∉ R_ext ∪ (Q₀ ∩ evenSupport H L_H) →
      H.degree x + endCount L_H x < 2 * ext.length →
      (6 + R.card + 2 * (B₀' ∩ evenSupport H L_H).card ≤ 6 + 2 * R_ext.card + B₀'.card) →
      (ext.length - 1 + (B.degree y - (ext.length + 1)) % 2) +
        (6 + R.card + 2 * (B₀' ∩ evenSupport H L_H).card) ≤
        8 + 2 * R_ext.card + B₀'.card →
      ∃ L : List (PathPiece B),
        IsPathListDecomp B L ∧
        (∑ v ∈ Finset.univ.erase y, Nat.dist (endCount L v) (t v)) + 1 ≤ 7 ∧
        endCount L y + ∑ v ∈ Finset.univ.erase y, Nat.dist (endCount L v) (t v) ≤ 8 := by
    intro L_H hclean_H R_ext hRe_sub ext hnd_v hnd_i hset hend x hxN hx_not hdeg_lt hphi_b hpsi_b
    obtain ⟨w₀, i₀, ext_rest, hp0_mem, hx_not_supp, hrest_mem, hnd_v1, hnd_i1, hset1, hlen1⟩ :=
      exists_avoiding_in_matching hclean_H.1.1 ext hnd_v hnd_i x hdeg_lt
    have hadj_ext : ∀ p ∈ ext, B.Adj y p.1 := by
      intro p hp
      have hm : p.1 ∈ R_ext ∪ (Q₀ ∩ evenSupport H L_H) :=
        hset ▸ List.mem_toFinset.mpr (List.mem_map.mpr ⟨p, hp, rfl⟩)
      rcases Finset.mem_union.mp hm with h1 | h2
      · exact (mem_neighborFinset B y p.1).mp (Finset.mem_filter.mp (hRe_sub h1)).1
      · exact (mem_neighborFinset B y p.1).mp (Finset.mem_filter.mp (Finset.mem_inter.mp h2).1).1
    have hx_not_list : x ∉ w₀ :: ext_rest.map Prod.fst := fun h =>
      hx_not (hset ▸ hset1 ▸ List.mem_toFinset.mpr h)
    obtain ⟨L, hdec, hec_y, hec_nbr, hec_out⟩ :=
      insert_vertex_one_cont y L_H hclean_H.1 w₀ i₀ ext_rest x hnd_v1 hnd_i1
        (hadj_ext (w₀, i₀) hp0_mem) ((mem_neighborFinset B y x).mp hxN)
        (fun p hp => hadj_ext p (hrest_mem p hp))
        (hend (w₀, i₀) hp0_mem) (fun p hp => hend p (hrest_mem p hp))
        hx_not_list hx_not_supp
    have hnbr' : ∀ w ∈ N, endCount L w =
        if w ∈ R_ext ∪ (Q₀ ∩ evenSupport H L_H) then endCount L_H w - 1 else endCount L_H w + 1 := by
      intro w hw; rw [hec_nbr w hw]
      by_cases hm : w ∈ w₀ :: ext_rest.map Prod.fst
      · rw [if_pos hm, if_pos (hset ▸ hset1 ▸ List.mem_toFinset.mpr hm)]
      · rw [if_neg hm, if_neg (fun h => hm (List.mem_toFinset.mp (hset1.symm ▸ hset.symm ▸ h)))]
    have hphi := del_y_phi_eq hcard y t ht_ev ht_odd hclean_H hRe_sub hnbr' hec_out
    change (∑ v ∈ Finset.univ.erase y, Nat.dist (endCount L v) (t v)) + 2 * R_ext.card + B₀'.card =
      6 + R.card + 2 * (B₀' ∩ evenSupport H L_H).card at hphi
    have hec_y' : endCount L y = ext.length - 1 + (B.degree y - (ext.length + 1)) % 2 := by
      rw [hec_y, show ext_rest.length = ext.length - 1 by omega,
        show ext.length - 1 + 2 = ext.length + 1 by omega]
    exact ⟨L, hdec, by omega, by omega⟩
  -- Helper: from any clean `L_H` on `H`, construct trimmed matching `ext'` of size `(R.card + 1)/2 + Q_hit.card`!
  have hmk_match : ∀ (L_H : List (PathPiece H)), IsCleanDecomp H L_H →
      ∃ (R_ext : Finset W) (ext' : List (W × Fin L_H.length)),
        R_ext ⊆ R ∧ R_ext.card = (R.card + 1) / 2 ∧
        (ext'.map Prod.fst).Nodup ∧ (ext'.map Prod.snd).Nodup ∧
        (ext'.map Prod.fst).toFinset = R_ext ∪ (Q₀ ∩ evenSupport H L_H) ∧
        ext'.length = R_ext.card + (Q₀ ∩ evenSupport H L_H).card ∧
        (∀ p ∈ ext', (L_H[p.2]).fst = p.1 ∨ (L_H[p.2]).snd = p.1) := by
    intro L_H hclean_H
    let Q_hit := Q₀ ∩ evenSupport H L_H
    have hR_ec1 : ∀ w ∈ R, endCount L_H w = 1 := by
      intro w hw
      have h1 := Finset.mem_filter.mp hw
      have hyw : B.Adj y w := (mem_neighborFinset B y w).mp h1.1
      have hdeg : H.degree w + 1 = B.degree w := deleteVertexEdges_degree_adj B hyw
      have hpos : 0 < B.degree w := by
        rw [← B.card_neighborFinset_eq_degree]
        exact Finset.card_pos.mpr ⟨y, (mem_neighborFinset B w y).mpr hyw.symm⟩
      rcases h1.2.1 with ⟨m, hm⟩
      exact hclean_H.2.1 w ⟨m - 1, by omega⟩
    have hQ_ec2 : ∀ o ∈ Q_hit, endCount L_H o = 2 := fun o ho =>
      (mem_evenSupport.mp (Finset.mem_inter.mp ho).2).2
    have hdisj_RQh : Disjoint R Q_hit := Disjoint.mono_right Finset.inter_subset_left hdisj_RQ
    obtain ⟨R', ext, hR'sub, hR'card, hnd_v, hnd_i, hset, hend⟩ :=
      exists_endpoint_matching L_H R Q_hit hdisj_RQh hR_ec1 hQ_ec2
    obtain ⟨R_ext, hRe_sub_R', hRe_card⟩ :=
      Finset.exists_subset_card_eq (s := R') (n := (R.card + 1) / 2) (by omega)
    have hRe_sub : R_ext ⊆ R := hRe_sub_R'.trans hR'sub
    obtain ⟨ext', hnd_v', hnd_i', hset', hend'⟩ :=
      filter_matching_subset ext hnd_v hnd_i hend (R_ext ∪ Q_hit)
        (by rw [hset]; exact Finset.union_subset_union_left hRe_sub_R')
    have hlen' : ext'.length = R_ext.card + Q_hit.card := by
      rw [← List.length_map Prod.fst, ← List.toFinset_card_of_nodup hnd_v', hset',
        Finset.card_union_of_disjoint (Disjoint.mono_left hRe_sub hdisj_RQh)]
    exact ⟨R_ext, ext', hRe_sub, hRe_card, hnd_v', hnd_i', hset', hlen', hend'⟩
  -- NOW DISPATCH ON `B.degree y ∈ {2, 3, 4, 5}`!
  by_cases hd_le3 : B.degree y ≤ 3
  · -- Case `d ∈ {2, 3}`: `X_H = B₀'`, 0-cont unconditional!
    obtain ⟨L_H, hclean_H, hhalf_H⟩ := lift_induce_clean y hH B₀' hB0'_noty hB0'_evH
    obtain ⟨R_ext, ext', hRe_sub, hRe_card, hnd_v, hnd_i, hset, hlen, hend⟩ := hmk_match L_H hclean_H
    have hQh_le : (Q₀ ∩ evenSupport H L_H).card ≤ Q₀.card := Finset.card_le_card Finset.inter_subset_left
    have hB_half : 2 * (B₀' ∩ evenSupport H L_H).card ≤ B₀'.card := hhalf_H
    rcases hodd_B0 with ⟨k0, hk0⟩
    exact hzero_lift L_H hclean_H R_ext hRe_sub ext' hnd_v hnd_i hset hend (by omega) (by omega)
  · by_cases hd5 : B.degree y = 5
    · -- Case `d = 5`: `M.card = 1`, so `B₀'.card ∈ {0, 1}`!
      by_cases hb0 : B₀'.card = 0
      · -- Subcase `d = 5, b' = 0`: `X_H = Q₀`, 0-cont unconditional!
        obtain ⟨L_H, hclean_H, hhalf_H⟩ := lift_induce_clean y hH Q₀ hQ0_noty hQ0_evH
        obtain ⟨R_ext, ext', hRe_sub, hRe_card, hnd_v, hnd_i, hset, hlen, hend⟩ := hmk_match L_H hclean_H
        have hQ_half : 2 * (Q₀ ∩ evenSupport H L_H).card ≤ Q₀.card := hhalf_H
        have hBh0 : (B₀' ∩ evenSupport H L_H).card = 0 :=
          Nat.eq_zero_of_le_zero ((Finset.card_le_card Finset.inter_subset_left).trans (by omega))
        rcases hodd_B0 with ⟨k0, hk0⟩
        exact hzero_lift L_H hclean_H R_ext hRe_sub ext' hnd_v hnd_i hset hend (by omega) (by omega)
      · -- Subcase `d = 5, b' = 1`: `X_H = B₀'`, `b_hit = 0`; 0-cont if `a ≤ 3`, else 1-cont via `x ∈ R \ R_ext`!
        have hb1 : B₀'.card = 1 := by omega
        obtain ⟨L_H, hclean_H, hhalf_H⟩ := lift_induce_clean y hH B₀' hB0'_noty hB0'_evH
        obtain ⟨R_ext, ext', hRe_sub, hRe_card, hnd_v, hnd_i, hset, hlen, hend⟩ := hmk_match L_H hclean_H
        have hB_half : 2 * (B₀' ∩ evenSupport H L_H).card ≤ B₀'.card := hhalf_H
        have hBh0 : (B₀' ∩ evenSupport H L_H).card = 0 := by omega
        have hQh_le : (Q₀ ∩ evenSupport H L_H).card ≤ Q₀.card := Finset.card_le_card Finset.inter_subset_left
        rcases hodd_B0 with ⟨k0, hk0⟩
        by_cases ha3 : ext'.length ≤ 3
        · exact hzero_lift L_H hclean_H R_ext hRe_sub ext' hnd_v hnd_i hset hend (by omega) (by omega)
        · -- `ext'.length = 4`, `R.card = 2`, `R_ext.card = 1` ⇒ `R \ R_ext` nonempty!
          have hlen4 : ext'.length = 4 := by omega
          have hRsdiff : (R \ R_ext).Nonempty := by
            rw [← Finset.card_pos, Finset.card_sdiff_of_subset hRe_sub]; omega
          rcases hRsdiff with ⟨x, hx⟩
          have hxR : x ∈ R := (Finset.mem_sdiff.mp hx).1
          have hx_notRe : x ∉ R_ext := (Finset.mem_sdiff.mp hx).2
          have hxN : x ∈ N := (Finset.mem_filter.mp hxR).1
          have hx_notQh : x ∉ Q₀ ∩ evenSupport H L_H := fun h =>
            Finset.disjoint_left.mp hdisj_RQ hxR (Finset.mem_inter.mp h).1
          have hx_notU : x ∉ R_ext ∪ (Q₀ ∩ evenSupport H L_H) := by simp [hx_notRe, hx_notQh]
          have hdegH_x : H.degree x ≤ 5 := by
            have : H.degree x + 1 = B.degree x := deleteVertexEdges_degree_adj B ((mem_neighborFinset B y x).mp hxN)
            have := deg_le_six_of_card7 B hcard x
            omega
          have hecH_x : endCount L_H x = 1 := by
            have hyx : B.Adj y x := (mem_neighborFinset B y x).mp hxN
            have hdeg : (deleteVertexEdges B y).degree x + 1 = B.degree x := deleteVertexEdges_degree_adj B hyx
            have hpos : 0 < B.degree x := by
              rw [← B.card_neighborFinset_eq_degree]
              exact Finset.card_pos.mpr ⟨y, (mem_neighborFinset B x y).mpr hyx.symm⟩
            rcases (Finset.mem_filter.mp hxR).2.1 with ⟨m, hm⟩
            exact hclean_H.2.1 x ⟨m - 1, by omega⟩
          exact hone_lift L_H hclean_H R_ext hRe_sub ext' hnd_v hnd_i hset hend
            x hxN hx_notU (by omega) (by omega) (by omega)
    · -- Case `d = 4`: `M.card = 2`, so `B₀'.card ∈ {0, 1, 2}`!
      have hd4 : B.degree y = 4 := by omega
      by_cases hb0 : B₀'.card = 0
      · -- Subcase `d = 4, b' = 0`: `X_H = Q₀`, 0-cont unconditional!
        obtain ⟨L_H, hclean_H, hhalf_H⟩ := lift_induce_clean y hH Q₀ hQ0_noty hQ0_evH
        obtain ⟨R_ext, ext', hRe_sub, hRe_card, hnd_v, hnd_i, hset, hlen, hend⟩ := hmk_match L_H hclean_H
        have hQ_half : 2 * (Q₀ ∩ evenSupport H L_H).card ≤ Q₀.card := hhalf_H
        have hBh0 : (B₀' ∩ evenSupport H L_H).card = 0 :=
          Nat.eq_zero_of_le_zero ((Finset.card_le_card Finset.inter_subset_left).trans (by omega))
        rcases hodd_B0 with ⟨k0, hk0⟩
        exact hzero_lift L_H hclean_H R_ext hRe_sub ext' hnd_v hnd_i hset hend (by omega) (by omega)
      · by_cases hb2 : B₀'.card = 2
        · -- Subcase `d = 4, b' = 2`!
          by_cases hq0 : Q₀.card = 0
          · -- `q₀ = 0`: `X_H = B₀'`, `a ≤ 2`, 0-cont unconditional!
            obtain ⟨L_H, hclean_H, hhalf_H⟩ := lift_induce_clean y hH B₀' hB0'_noty hB0'_evH
            obtain ⟨R_ext, ext', hRe_sub, hRe_card, hnd_v, hnd_i, hset, hlen, hend⟩ := hmk_match L_H hclean_H
            have hB_half : 2 * (B₀' ∩ evenSupport H L_H).card ≤ B₀'.card := hhalf_H
            have hQh0 : (Q₀ ∩ evenSupport H L_H).card = 0 :=
              Nat.eq_zero_of_le_zero ((Finset.card_le_card Finset.inter_subset_left).trans (by omega))
            rcases hodd_B0 with ⟨k0, hk0⟩
            exact hzero_lift L_H hclean_H R_ext hRe_sub ext' hnd_v hnd_i hset hend (by omega) (by omega)
          · -- `q₀ ≥ 1`: pick `o₁ ∈ Q₀` and set `X_H = insert o₁ B₀'` (`|X_H| = 3`)!
            obtain ⟨o₁, ho₁⟩ := Finset.card_pos.mp (by omega : 0 < Q₀.card)
            have ho₁_notB0' : o₁ ∉ B₀' := fun h =>
              (Finset.mem_sdiff.mp (Finset.mem_filter.mp h).1).2 (Finset.mem_filter.mp ho₁).1
            let X_H : Finset W := insert o₁ B₀'
            have hXH_noty : y ∉ X_H := by
              simp only [X_H, Finset.mem_insert, not_or]
              exact ⟨fun h => hQ0_noty (h ▸ ho₁), hB0'_noty⟩
            have hXH_ev : ∀ v ∈ X_H, Even (H.degree v) := by
              intro v hv
              rcases Finset.mem_insert.mp hv with hvo | hvB
              · rw [hvo]; exact hQ0_evH o₁ ho₁
              · exact hB0'_evH v hvB
            obtain ⟨L_H, hclean_H, hhalf_H⟩ := lift_induce_clean y hH X_H hXH_noty hXH_ev
            obtain ⟨R_ext, ext', hRe_sub, hRe_card, hnd_v, hnd_i, hset, hlen, hend⟩ := hmk_match L_H hclean_H
            have hXH_card : X_H.card = 3 := by
              rw [Finset.card_insert_of_notMem ho₁_notB0', hb2]
            have hXH_hit_le1 : (X_H ∩ evenSupport H L_H).card ≤ 1 := by
              have : 2 * (X_H ∩ evenSupport H L_H).card ≤ X_H.card := hhalf_H
              omega
            have hBh_le1 : (B₀' ∩ evenSupport H L_H).card ≤ 1 := by
              have hsub : B₀' ∩ evenSupport H L_H ⊆ X_H ∩ evenSupport H L_H := fun v hv =>
                Finset.mem_inter.mpr ⟨Finset.mem_insert_of_mem (Finset.mem_inter.mp hv).1,
                  (Finset.mem_inter.mp hv).2⟩
              exact (Finset.card_le_card hsub).trans hXH_hit_le1
            rcases hodd_B0 with ⟨k0, hk0⟩
            by_cases hbh0 : (B₀' ∩ evenSupport H L_H).card = 0
            · -- `b_hit = 0 ⇒ Φ = 3`, 0-cont unconditional (`Ψ ≤ 4 + 3 = 7 ≤ 8`)!
              have hQh_le : (Q₀ ∩ evenSupport H L_H).card ≤ Q₀.card :=
                Finset.card_le_card Finset.inter_subset_left
              exact hzero_lift L_H hclean_H R_ext hRe_sub ext' hnd_v hnd_i hset hend (by omega) (by omega)
            · -- `b_hit = 1 ⇒ o₁ ∉ evenSupport H L_H`!
              have hbh1 : (B₀' ∩ evenSupport H L_H).card = 1 := by omega
              have ho₁_notS : o₁ ∉ evenSupport H L_H := by
                intro hS
                have hsub : insert o₁ (B₀' ∩ evenSupport H L_H) ⊆ X_H ∩ evenSupport H L_H := by
                  intro v hv
                  rcases Finset.mem_insert.mp hv with hvo | hv'
                  · rw [hvo]; exact Finset.mem_inter.mpr ⟨Finset.mem_insert_self o₁ B₀', hS⟩
                  · exact Finset.mem_inter.mpr ⟨Finset.mem_insert_of_mem (Finset.mem_inter.mp hv').1,
                      (Finset.mem_inter.mp hv').2⟩
                have hle := Finset.card_le_card hsub
                rw [Finset.card_insert_of_notMem (fun h => ho₁_notB0' (Finset.mem_inter.mp h).1)] at hle
                omega
              have hQh_lt : (Q₀ ∩ evenSupport H L_H).card + 1 ≤ Q₀.card := by
                have hsub : Q₀ ∩ evenSupport H L_H ⊆ Q₀.erase o₁ := fun v hv =>
                  Finset.mem_erase.mpr ⟨fun h => ho₁_notS (h ▸ (Finset.mem_inter.mp hv).2),
                    (Finset.mem_inter.mp hv).1⟩
                have hle := Finset.card_le_card hsub
                rw [Finset.card_erase_of_mem ho₁] at hle; omega
              by_cases ha2 : ext'.length ≤ 2
              · exact hzero_lift L_H hclean_H R_ext hRe_sub ext' hnd_v hnd_i hset hend (by omega) (by omega)
              · -- `ext'.length = 3`: 1-cont via `o₁` (`deg_H o₁ ≤ 4, ec_H o₁ = 0 ⇒ 4 < 6`)!
                have hlen3 : ext'.length = 3 := by omega
                have ho₁N : o₁ ∈ N := (Finset.mem_filter.mp ho₁).1
                have ho₁_notRe : o₁ ∉ R_ext := fun h =>
                  Finset.disjoint_left.mp hdisj_RQ (hRe_sub h) ho₁
                have ho₁_notQh : o₁ ∉ Q₀ ∩ evenSupport H L_H := fun h =>
                  ho₁_notS (Finset.mem_inter.mp h).2
                have ho₁_notU : o₁ ∉ R_ext ∪ (Q₀ ∩ evenSupport H L_H) := by simp [ho₁_notRe, ho₁_notQh]
                have hdegH_o1 : H.degree o₁ ≤ 4 := by
                  have h1 : H.degree o₁ + 1 = B.degree o₁ := deleteVertexEdges_degree_adj B ((mem_neighborFinset B y o₁).mp ho₁N)
                  have h2 := deg_le_six_of_card7 B hcard o₁
                  rcases (Finset.mem_filter.mp ho₁).2.1 with ⟨m, hm⟩
                  omega
                have hecH_o1 : endCount L_H o₁ = 0 := by
                  rcases hclean_H.2.2 o₁ (hQ0_evH o₁ ho₁) with h0 | h2
                  · exact h0
                  · exact absurd (mem_evenSupport.mpr ⟨hQ0_evH o₁ ho₁, h2⟩) ho₁_notS
                exact hone_lift L_H hclean_H R_ext hRe_sub ext' hnd_v hnd_i hset hend
                  o₁ ho₁N ho₁_notU (by omega) (by omega) (by omega)
        · -- Subcase `d = 4, b' = 1`!
          have hb1 : B₀'.card = 1 := by omega
          obtain ⟨L_H, hclean_H, hhalf_H⟩ := lift_induce_clean y hH B₀' hB0'_noty hB0'_evH
          obtain ⟨R_ext, ext', hRe_sub, hRe_card, hnd_v, hnd_i, hset, hlen, hend⟩ := hmk_match L_H hclean_H
          have hB_half : 2 * (B₀' ∩ evenSupport H L_H).card ≤ B₀'.card := hhalf_H
          have hBh0 : (B₀' ∩ evenSupport H L_H).card = 0 := by omega
          have hQh_le : (Q₀ ∩ evenSupport H L_H).card ≤ Q₀.card := Finset.card_le_card Finset.inter_subset_left
          rcases hodd_B0 with ⟨k0, hk0⟩
          by_cases ha2 : ext'.length ≤ 2
          · exact hzero_lift L_H hclean_H R_ext hRe_sub ext' hnd_v hnd_i hset hend (by omega) (by omega)
          · -- `ext'.length = 3`, `R.card = 2`, `Q₀.card = 2`, `(Q₀ ∩ S(H)).card = 2`!
            have hR2 : R.card = 2 := by omega
            have hQ2 : Q₀.card = 2 := by omega
            by_cases hnonuniv : ∃ u ∈ R, B.degree u < 6
            · -- Some `u ∈ R` has `deg_B u ≤ 4 ⇒ deg_H u ≤ 3`: force the OTHER `u' ∈ R` and 1-cont via `u`!
              rcases hnonuniv with ⟨u, huR, hdu_lt6⟩
              have hR_er_pos : (R.erase u).Nonempty := by
                rw [← Finset.card_pos, Finset.card_erase_of_mem huR]; omega
              rcases hR_er_pos with ⟨u', hu'er⟩
              have hu'R : u' ∈ R := Finset.mem_of_mem_erase hu'er
              have hu'_ne : u' ≠ u := (Finset.mem_erase.mp hu'er).1
              let Q_hit := Q₀ ∩ evenSupport H L_H
              have hu'_notQh : u' ∉ Q_hit := fun h =>
                Finset.disjoint_left.mp hdisj_RQ hu'R (Finset.mem_inter.mp h).1
              have hu'_ec1 : endCount L_H u' = 1 := by
                have hyu' : B.Adj y u' := (mem_neighborFinset B y u').mp (Finset.mem_filter.mp hu'R).1
                have hdeg : (deleteVertexEdges B y).degree u' + 1 = B.degree u' := deleteVertexEdges_degree_adj B hyu'
                have hpos : 0 < B.degree u' := by
                  rw [← B.card_neighborFinset_eq_degree]
                  exact Finset.card_pos.mpr ⟨y, (mem_neighborFinset B u' y).mpr hyu'.symm⟩
                rcases (Finset.mem_filter.mp hu'R).2.1 with ⟨m, hm⟩
                exact hclean_H.2.1 u' ⟨m - 1, by omega⟩
              have hQ_ec2 : ∀ o ∈ Q_hit, endCount L_H o = 2 := fun o ho =>
                (mem_evenSupport.mp (Finset.mem_inter.mp ho).2).2
              obtain ⟨ext_f, hnd_vf, hnd_if, hsetf, hendf⟩ :=
                exists_endpoint_matching_singleton_forced L_H u' Q_hit hu'_notQh hu'_ec1 hQ_ec2
              have hsetf' : (ext_f.map Prod.fst).toFinset = {u'} ∪ Q_hit := by
                simpa [Finset.singleton_union] using hsetf
              have hlenf : ext_f.length = 3 := by
                rw [← List.length_map Prod.fst, ← List.toFinset_card_of_nodup hnd_vf, hsetf,
                  Finset.card_insert_of_notMem hu'_notQh]
                dsimp only [Q_hit]; omega
              have huN : u ∈ N := (Finset.mem_filter.mp huR).1
              have hu_notU : u ∉ ({u'} : Finset W) ∪ Q_hit := by
                simp only [Finset.mem_union, Finset.mem_singleton, not_or]
                exact ⟨hu'_ne.symm, fun h => Finset.disjoint_left.mp hdisj_RQ huR (Finset.mem_inter.mp h).1⟩
              have hdegH_u : H.degree u ≤ 3 := by
                have h1 : H.degree u + 1 = B.degree u := deleteVertexEdges_degree_adj B ((mem_neighborFinset B y u).mp huN)
                rcases (Finset.mem_filter.mp huR).2.1 with ⟨m, hm⟩
                omega
              have hecH_u : endCount L_H u = 1 := by
                have hyu : B.Adj y u := (mem_neighborFinset B y u).mp huN
                have hdeg : (deleteVertexEdges B y).degree u + 1 = B.degree u := deleteVertexEdges_degree_adj B hyu
                have hpos : 0 < B.degree u := by
                  rw [← B.card_neighborFinset_eq_degree]
                  exact Finset.card_pos.mpr ⟨y, (mem_neighborFinset B u y).mpr hyu.symm⟩
                rcases (Finset.mem_filter.mp huR).2.1 with ⟨m, hm⟩
                exact hclean_H.2.1 u ⟨m - 1, by omega⟩
              exact hone_lift L_H hclean_H {u'} (Finset.singleton_subset_iff.mpr hu'R) ext_f
                hnd_vf hnd_if hsetf' hendf u huN hu_notU (by omega)
                (by simp [Finset.card_singleton]; omega) (by simp [Finset.card_singleton]; omega)
            · -- SOLE EXCEPTIONAL CONFIGURATION: ALL `u ∈ R` have `deg_B u = 6`!
              push Not at hnonuniv
              have hR_univ : ∀ u ∈ R, B.degree u = 6 := fun u hu =>
                le_antisymm (deg_le_six_of_card7 B hcard u) (hnonuniv u hu)
              obtain ⟨u₁, u₂, hu12, hR_eq⟩ := Finset.card_eq_two.mp hR2
              obtain ⟨o₁, o₂, ho12, hQ_eq⟩ := Finset.card_eq_two.mp hQ2
              obtain ⟨w, hB0'_eq⟩ := Finset.card_eq_one.mp hb1
              have hM_er : (M.erase w).card = 1 := by
                have hwM : w ∈ M := (Finset.mem_filter.mp (hB0'_eq ▸ Finset.mem_singleton_self w)).1
                rw [Finset.card_erase_of_mem hwM, hM_card, hd4]
              obtain ⟨z, hMz_eq⟩ := Finset.card_eq_one.mp hM_er
              have hwM : w ∈ M := (Finset.mem_filter.mp (hB0'_eq ▸ Finset.mem_singleton_self w)).1
              have hz_er : z ∈ M.erase w := hMz_eq ▸ Finset.mem_singleton_self z
              have hzw : z ≠ w := (Finset.mem_erase.mp hz_er).1
              have hzM : z ∈ M := Finset.mem_of_mem_erase hz_er
              have hN_eq : N = {u₁, u₂, o₁, o₂} := by
                have hRQ_sub : R ∪ Q₀ ⊆ N :=
                  Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
                have hRQ_eq : R ∪ Q₀ = N := Finset.eq_of_subset_of_card_le hRQ_sub (by
                  rw [Finset.card_union_of_disjoint hdisj_RQ, hR2, hQ2, hN_card, hd4])
                rw [← hRQ_eq, hR_eq, hQ_eq]
                ext v
                simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, or_assoc]
              -- Extract all vertex properties (`u₁, u₂, y, o₁, o₂, w, z` nodup, degrees, targets)!
              have hu1R : u₁ ∈ R := hR_eq ▸ Finset.mem_insert_self u₁ {u₂}
              have hu2R : u₂ ∈ R := hR_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self u₂)
              have ho1Q : o₁ ∈ Q₀ := hQ_eq ▸ Finset.mem_insert_self o₁ {o₂}
              have ho2Q : o₂ ∈ Q₀ := hQ_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self o₂)
              have hwB : w ∈ B₀' := hB0'_eq ▸ Finset.mem_singleton_self w
              have hM_eq : M = {w, z} := by
                ext v; constructor
                · intro hv
                  by_cases hvw : v = w
                  · exact Finset.mem_insert.mpr (Or.inl hvw)
                  · have : v ∈ M.erase w := Finset.mem_erase.mpr ⟨hvw, hv⟩
                    rw [hMz_eq] at this; exact Finset.mem_insert_of_mem this
                · intro hv; rcases Finset.mem_insert.mp hv with rfl | hv'
                  · exact hwM
                  · rw [Finset.mem_singleton.mp hv']; exact hzM
              -- Prove `[u₁, u₂, y, o₁, o₂, w, z].Nodup`!
              have hdisj_NM : Disjoint N M := Finset.disjoint_sdiff
              have hnd7 : [u₁, u₂, y, o₁, o₂, w, z].Nodup := by
                have hyN : y ∉ N := fun h => B.loopless.irrefl y ((mem_neighborFinset B y y).mp h)
                have hyM : y ∉ M := fun h => (Finset.mem_erase.mp (Finset.mem_sdiff.mp h).1).1 rfl
                have hRN : ∀ v ∈ R, v ∈ N := fun v hv => (Finset.mem_filter.mp hv).1
                have hQN : ∀ v ∈ Q₀, v ∈ N := fun v hv => (Finset.mem_filter.mp hv).1
                have hne_RQ : ∀ a ∈ R, ∀ b ∈ Q₀, a ≠ b := fun a ha b hb hab =>
                  Finset.disjoint_left.mp hdisj_RQ ha (hab ▸ hb)
                have hne_NM : ∀ a ∈ N, ∀ b ∈ M, a ≠ b := fun a ha b hb hab =>
                  Finset.disjoint_left.mp hdisj_NM ha (hab ▸ hb)
                simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
                  List.nodup_nil, and_true]
                refine ⟨⟨hu12, fun h => hyN (h ▸ hRN u₁ hu1R), hne_RQ u₁ hu1R o₁ ho1Q,
                    hne_RQ u₁ hu1R o₂ ho2Q, hne_NM u₁ (hRN u₁ hu1R) w hwM, hne_NM u₁ (hRN u₁ hu1R) z hzM⟩,
                  ⟨fun h => hyN (h ▸ hRN u₂ hu2R), hne_RQ u₂ hu2R o₁ ho1Q,
                    hne_RQ u₂ hu2R o₂ ho2Q, hne_NM u₂ (hRN u₂ hu2R) w hwM, hne_NM u₂ (hRN u₂ hu2R) z hzM⟩,
                  ⟨fun h => hyN (h.symm ▸ hQN o₁ ho1Q), fun h => hyN (h.symm ▸ hQN o₂ ho2Q),
                    fun h => hyM (h.symm ▸ hwM), fun h => hyM (h.symm ▸ hzM)⟩,
                  ⟨ho12, hne_NM o₁ (hQN o₁ ho1Q) w hwM, hne_NM o₁ (hQN o₁ ho1Q) z hzM⟩,
                  ⟨hne_NM o₂ (hQN o₂ ho2Q) w hwM, hne_NM o₂ (hQN o₂ ho2Q) z hzM⟩,
                  ⟨hzw.symm, not_false⟩⟩
              -- Parity of `deg z`: all 7 vertices are `[u₁, u₂, y, o₁, o₂, w, z]`, and ONLY `o₁, o₂` can be odd!
              have hall_v : ∀ v : W, v = u₁ ∨ v = u₂ ∨ v = y ∨ v = o₁ ∨ v = o₂ ∨ v = w ∨ v = z := by
                intro v
                by_cases hvy : v = y
                · exact Or.inr (Or.inr (Or.inl hvy))
                · by_cases hvN : v ∈ N
                  · rw [hN_eq] at hvN
                    simp only [Finset.mem_insert, Finset.mem_singleton] at hvN
                    rcases hvN with h | h | h | h
                    · exact Or.inl h
                    · exact Or.inr (Or.inl h)
                    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
                    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
                  · have hvM : v ∈ M := Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hvy, Finset.mem_univ v⟩, hvN⟩
                    rw [hM_eq] at hvM
                    simp only [Finset.mem_insert, Finset.mem_singleton] at hvM
                    rcases hvM with h | h
                    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
                    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))
              have hdu1 : B.degree u₁ = 6 := hR_univ u₁ hu1R
              have hdu2 : B.degree u₂ = 6 := hR_univ u₂ hu2R
              have ho1_odd : Odd (B.degree o₁) := (Finset.mem_filter.mp ho1Q).2.1
              have ho2_odd : Odd (B.degree o₂) := (Finset.mem_filter.mp ho2Q).2.1
              have hw_ev : Even (B.degree w) := (Finset.mem_filter.mp hwB).2.1
              have hz_ev : Even (B.degree z) := by
                by_contra hz_not
                have hz_odd : Odd (B.degree z) := Nat.not_even_iff_odd.mp hz_not
                have hodd_eq : Finset.univ.filter (fun v : W => Odd (B.degree v)) = {o₁, o₂, z} := by
                  ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
                    Finset.mem_insert, Finset.mem_singleton]
                  constructor
                  · intro hv
                    rcases hall_v v with rfl | rfl | rfl | rfl | rfl | rfl | rfl
                    · exact absurd (hdu1 ▸ ⟨3, rfl⟩) (Nat.not_even_iff_odd.mpr hv)
                    · exact absurd (hdu2 ▸ ⟨3, rfl⟩) (Nat.not_even_iff_odd.mpr hv)
                    · exact absurd (hd4 ▸ ⟨2, rfl⟩) (Nat.not_even_iff_odd.mpr hv)
                    · exact Or.inl rfl
                    · exact Or.inr (Or.inl rfl)
                    · exact absurd hw_ev (Nat.not_even_iff_odd.mpr hv)
                    · exact Or.inr (Or.inr rfl)
                  · rintro (rfl | rfl | rfl)
                    · exact ho1_odd
                    · exact ho2_odd
                    · exact hz_odd
                have hev_odd := even_card_oddVerts B
                rw [hodd_eq] at hev_odd
                have hnd_oz : o₁ ≠ o₂ ∧ o₁ ≠ z ∧ o₂ ≠ z := by
                  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
                    List.nodup_nil, and_true] at hnd7
                  exact ⟨hnd7.2.2.2.1.1, hnd7.2.2.2.1.2.2, hnd7.2.2.2.2.1.2⟩
                have hcard3 : ({o₁, o₂, z} : Finset W).card = 3 := by
                  rw [Finset.card_insert_of_notMem (by simp [hnd_oz.1, hnd_oz.2.1]),
                    Finset.card_insert_of_notMem (by simp [hnd_oz.2.2]), Finset.card_singleton]
                rw [hcard3] at hev_odd
                rcases hev_odd with ⟨m, hm⟩; omega
              have htz1 : t z = 1 := by
                have hzy : z ≠ y := (Finset.mem_erase.mp (Finset.mem_sdiff.mp hzM).1).1
                rcases ht_ev z hzy hz_ev with ht0 | ht1
                · have hzB0' : z ∈ B₀' := Finset.mem_filter.mpr ⟨hzM, hz_ev, ht0⟩
                  rw [hB0'_eq, Finset.mem_singleton] at hzB0'
                  exact absurd hzB0' hzw
                · exact ht1
              obtain ⟨L, hdec, hphi, hpsi⟩ :=
                pTree_at_exceptional_card7 hcard u₁ u₂ y o₁ o₂ w z hnd7 hdu1 hdu2 hN_eq
                  ho1_odd ho2_odd hw_ev hz_ev t
                  (Finset.mem_filter.mp hu1R).2.2 (Finset.mem_filter.mp hu2R).2.2
                  (Finset.mem_filter.mp ho1Q).2.2 (Finset.mem_filter.mp ho2Q).2.2
                  (Finset.mem_filter.mp hwB).2.2 htz1
              exact ⟨L, hdec, by omega, hpsi⟩

/- ## 4. FULL UNCONDITIONAL `pTree_of_card_seven` & `pTree_of_card_le_seven`! -/

/-- **Unconditional `PTree` for EVERY 2-connected 7-vertex graph (ALL `Δ`, ZERO hypotheses)!** -/
theorem pTree_of_card_seven {W : Type*} [Fintype W] [DecidableEq W]
    (B : SimpleGraph W) [DecidableRel B.Adj]
    (h2c : IsTwoConnected B) (hcard : Fintype.card W = 7) :
    PTree B := by
  classical
  -- Branch 1: `Δ(B) ≤ 5` → ZERO-HYPOTHESIS `Erdos583.R2H1Final.erdos_583_R2_H1`!
  by_cases hΔ5 : ∀ v : W, B.degree v ≤ 5
  · exact Erdos583.R2H1Final.erdos_583_R2_H1 B h2c hΔ5
  -- Branch 2: `B = K_7` (`∀ v, deg v = 6`) → `C6H2Complete.pTree_of_complete`!
  by_cases hall6 : ∀ v : W, B.degree v = 6
  · have htop : B = ⊤ := by
      ext a b
      simp only [top_adj]
      constructor
      · exact fun h => h.ne
      · intro hab
        have hNa := neighborFinset_eq_erase_of_deg6_card7 hcard (hall6 a)
        exact (mem_neighborFinset B a b).mp (hNa ▸ Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩)
    rw [htop]
    exact pTree_of_complete (by omega)
  -- Now `∃ u, B.degree u = 6` and `B` is 2-connected (`∀ v, 2 ≤ B.degree v`).
  have huniv_ex : ∃ u : W, B.degree u = 6 := by
    push Not at hΔ5
    rcases hΔ5 with ⟨u, hu⟩
    exact ⟨u, le_antisymm (deg_le_six_of_card7 B hcard u) (by omega)⟩
  have hpos_ev : ∀ v : W, Even (B.degree v) → ∃ u : W, B.Adj v u := by
    intro v _
    have hge2 : 2 ≤ B.degree v := min_deg_ge_two h2c v
    rw [← B.card_neighborFinset_eq_degree] at hge2
    obtain ⟨u, hu⟩ := Finset.card_pos.mp (by omega : 0 < (B.neighborFinset v).card)
    exact ⟨u, (mem_neighborFinset B v u).mp hu⟩
  intro y t ht
  rw [hcard]
  let B₀ := (Finset.univ.erase y).filter (fun v => Even (B.degree v) ∧ t v = 0)
  have hB₀_ev : ∀ v ∈ B₀, Even (B.degree v) := fun v hv => (Finset.mem_filter.mp hv).2.1
  have hcard_er : (Finset.univ.erase y).card = 6 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ y), Finset.card_univ, hcard]
  -- Helper: from `HalfCleanAt B B₀` (clean decomp `L₀` with `2 * |B₀ ∩ S| ≤ |B₀|`), conclude `PTree` at `(y, t)`!
  have hfrom_clean : ∀ (L₀ : List (PathPiece B)), IsCleanDecomp B L₀ →
      2 * (B₀ ∩ evenSupport B L₀).card ≤ B₀.card →
      ∃ L : List (PathPiece B), IsPathListDecomp B L ∧
        (∑ v ∈ Finset.univ.erase y, Nat.dist (endCount L v) (t v)) + 1 ≤ 7 ∧
        endCount L y + ∑ v ∈ Finset.univ.erase y, Nat.dist (endCount L v) (t v) ≤ 8 := by
    intro L₀ hclean hhalf
    obtain ⟨L, hdec, hec_y, hbound⟩ := clean_split_bound_pub hpos_ev hclean y t ht
    change (∑ v ∈ Finset.univ.erase y, Nat.dist (endCount L v) (t v)) + B₀.card ≤
      (Finset.univ.erase y).card + 2 * (B₀ ∩ evenSupport B L₀).card at hbound
    have hec_y_le2 : endCount L₀ y ≤ 2 := by
      rcases Nat.even_or_odd (B.degree y) with hev | hodd
      · rcases hclean.2.2 y hev with h0 | h2 <;> omega
      · rw [hclean.2.1 y hodd]; omega
    exact ⟨L, hdec, by omega, by omega⟩
  -- Branch 3A: `∃ u ∉ B₀, B.degree u = 6`!
  by_cases h3A : ∃ u : W, B.degree u = 6 ∧ u ∉ B₀
  · rcases h3A with ⟨u, hdu, hu_notB0⟩
    obtain ⟨L₀, hclean, hhalf⟩ :=
      halfCleanAt_deg6_notB0_card_seven hcard hdu hB₀_ev hu_notB0
        (halfClean_induce_erase_of_twoConnected_card7 h2c hcard u)
    exact hfrom_clean L₀ hclean hhalf
  push Not at h3A
  -- Now EVERY universal vertex `u` (`B.degree u = 6`) satisfies `u ∈ B₀`!
  -- Branch 3B: `Even B₀.card`!
  by_cases h3B : Even B₀.card
  · rcases huniv_ex with ⟨u, hdu⟩
    obtain ⟨L₀, hclean, hhalf⟩ :=
      halfCleanAt_deg6_even_card_seven hcard hdu hB₀_ev (h3A u hdu) h3B
        (halfClean_induce_erase_of_twoConnected_card7 h2c hcard u)
    exact hfrom_clean L₀ hclean hhalf
  have hodd_B0 : Odd B₀.card := Nat.not_even_iff_odd.mp h3B
  -- Branch 3C: slack vertex `v₀ ∈ univ.erase y` with `(Even deg ∧ t = 2) ∨ (Odd deg ∧ t = 1)`!
  by_cases h3C : ∃ v₀ ∈ Finset.univ.erase y,
      (Even (B.degree v₀) ∧ t v₀ = 2) ∨ (Odd (B.degree v₀) ∧ t v₀ = 1)
  · rcases h3C with ⟨v₀, hv₀, hslack⟩
    rcases huniv_ex with ⟨u, hdu⟩
    have huB0 : u ∈ B₀ := h3A u hdu
    obtain ⟨L₀, hclean, hhalf_er⟩ :=
      halfCleanAt_deg6_notB0_card_seven hcard hdu
        (fun w hw => hB₀_ev w (Finset.erase_subset u B₀ hw))
        (Finset.notMem_erase u B₀)
        (halfClean_induce_erase_of_twoConnected_card7 h2c hcard u)
    have hsub : B₀ ∩ evenSupport B L₀ ⊆ insert u (B₀.erase u ∩ evenSupport B L₀) := by
      intro w hw
      rcases Finset.mem_inter.mp hw with ⟨hwB, hwS⟩
      by_cases hwu : w = u
      · exact Finset.mem_insert.mpr (Or.inl hwu)
      · exact Finset.mem_insert_of_mem (Finset.mem_inter.mpr ⟨Finset.mem_erase.mpr ⟨hwu, hwB⟩, hwS⟩)
    have hle : (B₀ ∩ evenSupport B L₀).card ≤ (B₀.erase u ∩ evenSupport B L₀).card + 1 :=
      (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
    have her : (B₀.erase u).card + 1 = B₀.card := Finset.card_erase_add_one huB0
    obtain ⟨L, hdec, hec_y, hbound⟩ :=
      clean_split_bound_with_slack hpos_ev hclean y t ht v₀ hv₀ hslack
    change (∑ v ∈ Finset.univ.erase y, Nat.dist (endCount L v) (t v)) + B₀.card + 1 ≤
      (Finset.univ.erase y).card + 2 * (B₀ ∩ evenSupport B L₀).card at hbound
    have hec_y_le2 : endCount L₀ y ≤ 2 := by
      rcases Nat.even_or_odd (B.degree y) with hev | hodd
      · rcases hclean.2.2 y hev with h0 | h2 <;> omega
      · rw [hclean.2.1 y hodd]; omega
    exact ⟨L, hdec, by omega, by omega⟩
  -- Branch 3D: `y` non-universal (`2 ≤ deg y ≤ 5`), `Odd |B₀|`, all univs in `B₀`, no slack vertices!
  push Not at h3C
  have hd_ge2 : 2 ≤ B.degree y := min_deg_ge_two h2c y
  have hd_le5 : B.degree y ≤ 5 := by
    have hle6 := deg_le_six_of_card7 B hcard y
    by_contra hgt5
    have hdy6 : B.degree y = 6 := by omega
    exact (Finset.mem_erase.mp (Finset.mem_filter.mp (h3A y hdy6)).1).1 rfl
  have ht_ev : ∀ v : W, v ≠ y → Even (B.degree v) → t v = 0 ∨ t v = 1 := by
    intro v hvy hev
    have h2 : t v ≤ 2 := ht v hvy
    have hne2 : t v ≠ 2 := fun h => (h3C v (Finset.mem_erase.mpr ⟨hvy, Finset.mem_univ v⟩)).1 hev h
    omega
  have ht_odd : ∀ v : W, v ≠ y → Odd (B.degree v) → t v = 0 ∨ t v = 2 := by
    intro v hvy hodd
    have h2 : t v ≤ 2 := ht v hvy
    have hne1 : t v ≠ 1 := fun h => (h3C v (Finset.mem_erase.mpr ⟨hvy, Finset.mem_univ v⟩)).2 hodd h
    omega
  exact pTree_at_del_y_card_seven hcard y t hd_ge2 hd_le5 hodd_B0 huniv_ex h3A ht_ev ht_odd
    (halfClean_induce_erase_of_twoConnected_card7 h2c hcard y)

/-- **MAIN MILESTONE 2 THEOREM (`pTree_of_card_le_seven`):**
EVERY 2-connected finite simple graph `B` with `|V(B)| ≤ 7` (ALL `Δ`, ZERO hypotheses!)
satisfies **FULL `PTree B`**! -/
theorem pTree_of_card_le_seven {W : Type*} [Fintype W] [DecidableEq W]
    (B : SimpleGraph W) [DecidableRel B.Adj]
    (h2c : IsTwoConnected B) (hcard : Fintype.card W ≤ 7) :
    PTree B := by
  by_cases h7 : Fintype.card W = 7
  · exact pTree_of_card_seven B h2c h7
  · have hΔ5 : ∀ v : W, B.degree v ≤ 5 := by
      intro v
      have hlt := B.degree_lt_card_verts v
      omega
    exact Erdos583.R2H1Final.erdos_583_R2_H1 B h2c hΔ5

end Erdos583.T2Card7PTree
