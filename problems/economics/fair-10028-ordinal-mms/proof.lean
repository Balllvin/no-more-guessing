import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Universal 1-out-of-⌈(4n - 1)/3⌉ Maximin Share (MMS) Existence for Additive Valuations

Complete, self-contained, zero-reduction Lean 4.36.0 proof of the new universal ordinal
MMS existence theorem (FAIR-10028):

> For every `n ≥ 1`, `d ≥ 1` with `3 * d ≥ 4 * n - 1` (equivalently `d ≥ ⌈(4n - 1)/3⌉`),
> every finite set of indivisible goods `M`, and every `n` nonnegative additive valuations
> `v : Fin n → M → ℝ`, there exists a complete allocation `A : M → Fin n` such that
> `∀ i : Fin n, mms (v i) d hd ≤ ∑ g ∈ Finset.univ.filter (fun g => A g = i), v i g`.

This strictly beats the prior state of the art `min(⌊3n/2⌋, 4⌈n/3⌉)` for every
`n ≥ 7` with `n ≢ 0 (mod 3)` (e.g., `n = 7 → d = 9`, `n = 8 → d = 11`, `n = 10 → d = 13`,
`n = 11 → d = 15`), and gives a unified zero-reduction proof of `n = 3 → d = 4` (HSSH 2021)
and `n = 4 → d = 5` (Schwerdtfeger 2026).

## Proof Structure (5 Modular Lemmas)
1. **Lemma 1 (`H_beta_binpack`)**: Tight 5-piece universal bin-packing weight function `H_beta`.
2. **Lemma 2 (`phi_H_nonneg`, `H_beta_tail`, `H_beta_H1`, `H_beta_H2`)**: Elementary tail and
   mirror-pair bounds for `H_beta` and `phi_H x := x - H_beta x`.
3. **Lemma 3 (`core_residual_bound`)**: Closed-form `β ∈ [1/3, 1/2)` proving that removing `a`
   mirror pairs and `b = n - 1 - a` pool items leaves residual value `≥ b + 1`.
4. **Lemma 4 (`ordered_bag_filling`)**: Direct reverse-paired bag-filling on ordered instances.
5. **Lemma 5 (`exists_ordinal_mms_allocation`)**: Full reduction from arbitrary additive
   valuations (zero-MMS agents, normalization, 0-padding, Bouveret–Lemaître picking sequence).
-/

open scoped BigOperators
open Finset

noncomputable section

namespace OrdinalMMS4n1

/-! ## Section 1: Lemma 1 — Universal Bin-Packing Inequality for `H_beta` -/

/-- The 5-piece universal bin-packing weight function `H_β` for `β ∈ [1/3, 1/2]`. -/
def H_beta (β x : ℝ) : ℝ :=
  min x (1 - 2 * β) + min (1 - 2 * β) (max 0 (x - β)) + max 0 (x - 2 * β)

/-- The residual surplus function `φ_H(x) := x - H_β(x)`. -/
def phi_H (β x : ℝ) : ℝ := x - H_beta β x

lemma H_beta_nonneg {β x : ℝ} (hβ2 : β ≤ 1 / 2) (hx0 : 0 ≤ x) :
    0 ≤ H_beta β x := by
  unfold H_beta
  have h1 : 0 ≤ min x (1 - 2 * β) := le_min hx0 (by linarith)
  have h2 : 0 ≤ min (1 - 2 * β) (max 0 (x - β)) := le_min (by linarith) (le_max_left _ _)
  have h3 : 0 ≤ max 0 (x - 2 * β) := le_max_left _ _
  linarith

lemma H_beta_eq_of_lt_c {β x : ℝ} (hβ1 : 1 / 3 ≤ β) (hβ2 : β ≤ 1 / 2)
    (hx : x ≤ 1 - 2 * β) : H_beta β x = x := by
  unfold H_beta
  rw [min_eq_left hx, max_eq_left (by linarith), min_eq_right (by linarith),
      max_eq_left (by linarith)]
  ring

lemma H_beta_ge_c {β x : ℝ} (hβ2 : β ≤ 1 / 2) (hx : 1 - 2 * β ≤ x) :
    1 - 2 * β ≤ H_beta β x := by
  unfold H_beta
  have h1 : min x (1 - 2 * β) = 1 - 2 * β := min_eq_right hx
  have h2 : 0 ≤ min (1 - 2 * β) (max 0 (x - β)) := le_min (by linarith) (le_max_left _ _)
  have h3 : 0 ≤ max 0 (x - 2 * β) := le_max_left _ _
  linarith

lemma H_beta_ge_two_c {β x : ℝ} (hβ1 : 1 / 3 ≤ β) (hβ2 : β ≤ 1 / 2)
    (hx : 1 - β ≤ x) : 2 * (1 - 2 * β) ≤ H_beta β x := by
  unfold H_beta
  have h1 : min x (1 - 2 * β) = 1 - 2 * β := min_eq_right (by linarith)
  have h2 : min (1 - 2 * β) (max 0 (x - β)) = 1 - 2 * β := by
    rw [max_eq_right (by linarith), min_eq_left (by linarith)]
  have h3 : 0 ≤ max 0 (x - 2 * β) := le_max_left _ _
  linarith

lemma H_beta_eq_mid {β x : ℝ} (hβ1 : 1 / 3 ≤ β) (hβ2 : β ≤ 1 / 2)
    (hx1 : 1 - 2 * β ≤ x) (hx2 : x ≤ 1 - β) :
    H_beta β x = (1 - 2 * β) + max 0 (x - β) := by
  unfold H_beta
  have h1 : min x (1 - 2 * β) = 1 - 2 * β := min_eq_right hx1
  have h2 : min (1 - 2 * β) (max 0 (x - β)) = max 0 (x - β) :=
    min_eq_right (max_le (by linarith) (by linarith))
  have h3 : max 0 (x - 2 * β) = 0 := max_eq_left (by linarith)
  rw [h1, h2, h3]
  ring

lemma H_beta_le_three_c {β x : ℝ} (_hβ1 : 1 / 3 ≤ β) (hβ2 : β ≤ 1 / 2) (hx1 : x ≤ 1) :
    H_beta β x ≤ 3 * (1 - 2 * β) := by
  unfold H_beta
  have h1 : min x (1 - 2 * β) ≤ 1 - 2 * β := min_le_right _ _
  have h2 : min (1 - 2 * β) (max 0 (x - β)) ≤ 1 - 2 * β := min_le_left _ _
  have h3 : max 0 (x - 2 * β) ≤ 1 - 2 * β := max_le (by linarith) (by linarith)
  linarith

lemma K_add_H_beta_ge_self {β x : ℝ} (hβ1 : 1 / 3 ≤ β) (hβ2 : β ≤ 1 / 2)
    (_hx0 : 0 ≤ x) (_hx1 : x ≤ 1) :
    x ≤ (6 * β - 2) + H_beta β x := by
  rcases le_total x (1 - 2 * β) with h1 | h1
  · rw [H_beta_eq_of_lt_c hβ1 hβ2 h1]; linarith
  · rcases le_total x (1 - β) with h2 | h2
    · rw [H_beta_eq_mid hβ1 hβ2 h1 h2]
      have := le_max_right (0 : ℝ) (x - β)
      linarith
    · rcases le_total x (2 * β) with h3 | h3
      · have := H_beta_ge_two_c hβ1 hβ2 h2; linarith
      · unfold H_beta
        rw [min_eq_right (by linarith), max_eq_right (by linarith),
            min_eq_left (by linarith), max_eq_right (by linarith)]
        linarith

/-- **Lemma 1 (Universal Bin-Packing Inequality for `H_beta`)**:
For every `β ∈ [1/3, 1/2]`, every finite set `Q`, and `u : Q → [0, 1]`,
`min 1 (∑ q ∈ Q, u q) ≤ (6 * β - 2) + ∑ q ∈ Q, H_beta β (u q)`. -/
lemma H_beta_binpack {α : Type*} [DecidableEq α] (Q : Finset α) (u : α → ℝ)
    {β : ℝ} (hβ1 : 1 / 3 ≤ β) (hβ2 : β ≤ 1 / 2)
    (hu0 : ∀ q ∈ Q, 0 ≤ u q) (hu1 : ∀ q ∈ Q, u q ≤ 1) :
    min 1 (∑ q ∈ Q, u q) ≤ (6 * β - 2) + ∑ q ∈ Q, H_beta β (u q) := by
  classical
  let c := 1 - 2 * β
  let Qbig := Q.filter (fun q => c ≤ u q)
  let Qsmall := Q.filter (fun q => ¬ c ≤ u q)
  have hsum_H : ∑ q ∈ Q, H_beta β (u q) =
      (∑ q ∈ Qbig, H_beta β (u q)) + ∑ q ∈ Qsmall, H_beta β (u q) :=
    (Finset.sum_filter_add_sum_filter_not Q (fun q => c ≤ u q) (fun q => H_beta β (u q))).symm
  have hsum_u : ∑ q ∈ Q, u q = (∑ q ∈ Qbig, u q) + ∑ q ∈ Qsmall, u q :=
    (Finset.sum_filter_add_sum_filter_not Q (fun q => c ≤ u q) u).symm
  have hsmall_eq : ∑ q ∈ Qsmall, H_beta β (u q) = ∑ q ∈ Qsmall, u q := by
    refine Finset.sum_congr rfl fun q hq => ?_
    have hlt : u q < c := not_le.mp (Finset.mem_filter.mp hq).2
    exact H_beta_eq_of_lt_c hβ1 hβ2 (le_of_lt hlt)
  have hsmall_nonneg : 0 ≤ ∑ q ∈ Qsmall, H_beta β (u q) :=
    Finset.sum_nonneg fun q hq => H_beta_nonneg hβ2 (hu0 q (Finset.mem_filter.mp hq).1)
  have hbig_ge_c : ∀ q ∈ Qbig, c ≤ H_beta β (u q) := fun q hq =>
    H_beta_ge_c hβ2 (Finset.mem_filter.mp hq).2
  by_cases h3 : 3 ≤ Qbig.card
  · -- Case 1: |Qbig| ≥ 3
    have hsum_big : (Qbig.card : ℝ) * c ≤ ∑ q ∈ Qbig, H_beta β (u q) := by
      calc (Qbig.card : ℝ) * c = ∑ _q ∈ Qbig, c := by simp
        _ ≤ ∑ q ∈ Qbig, H_beta β (u q) := Finset.sum_le_sum hbig_ge_c
    have hcard3 : (3 : ℝ) ≤ (Qbig.card : ℝ) := by exact_mod_cast h3
    have hc0 : 0 ≤ c := by dsimp [c]; linarith
    have h1 : 1 ≤ (6 * β - 2) + ∑ q ∈ Q, H_beta β (u q) := by
      rw [hsum_H]
      have : 3 * c ≤ (Qbig.card : ℝ) * c := by nlinarith
      dsimp [c] at *
      linarith
    exact (min_le_left _ _).trans h1
  · push Not at h3
    interval_cases hcard : Qbig.card
    · -- Case 4: |Qbig| = 0
      have hQbig0 : Qbig = ∅ := Finset.card_eq_zero.mp hcard
      have hle : ∑ q ∈ Q, u q ≤ (6 * β - 2) + ∑ q ∈ Q, H_beta β (u q) := by
        rw [hsum_H, hsum_u, hQbig0, Finset.sum_empty, Finset.sum_empty, hsmall_eq]
        linarith
      exact (min_le_right _ _).trans hle
    · -- Case 3: |Qbig| = 1
      rcases Finset.card_eq_one.mp hcard with ⟨q₁, hq₁⟩
      have hq₁mem : q₁ ∈ Qbig := by rw [hq₁]; exact Finset.mem_singleton_self q₁
      have hq₁Q : q₁ ∈ Q := (Finset.mem_filter.mp hq₁mem).1
      have hsingle := K_add_H_beta_ge_self hβ1 hβ2 (hu0 q₁ hq₁Q) (hu1 q₁ hq₁Q)
      have hle : ∑ q ∈ Q, u q ≤ (6 * β - 2) + ∑ q ∈ Q, H_beta β (u q) := by
        rw [hsum_H, hsum_u, hq₁, Finset.sum_singleton, Finset.sum_singleton, hsmall_eq]
        linarith
      exact (min_le_right _ _).trans hle
    · -- Case 2: |Qbig| = 2
      rcases Finset.card_eq_two.mp hcard with ⟨q₁, q₂, hne, hq12⟩
      have hq₁mem : q₁ ∈ Qbig := by rw [hq12]; simp
      have hq₂mem : q₂ ∈ Qbig := by rw [hq12]; simp
      have hq₁c : c ≤ u q₁ := (Finset.mem_filter.mp hq₁mem).2
      have hq₂c : c ≤ u q₂ := (Finset.mem_filter.mp hq₂mem).2
      by_cases hhi : 1 - β ≤ u q₁ ∨ 1 - β ≤ u q₂
      · -- Subcase 2a: one big element ≥ 1 - β
        have hsum_big : 3 * c ≤ H_beta β (u q₁) + H_beta β (u q₂) := by
          rcases hhi with h1 | h2
          · have ha := H_beta_ge_two_c hβ1 hβ2 h1
            have hb := hbig_ge_c q₂ hq₂mem
            dsimp [c] at *; linarith
          · have ha := hbig_ge_c q₁ hq₁mem
            have hb := H_beta_ge_two_c hβ1 hβ2 h2
            dsimp [c] at *; linarith
        have h1 : 1 ≤ (6 * β - 2) + ∑ q ∈ Q, H_beta β (u q) := by
          rw [hsum_H, hq12, Finset.sum_pair hne]
          dsimp [c] at *; linarith
        exact (min_le_left _ _).trans h1
      · -- Subcase 2b: both big elements in [c, 1 - β)
        push Not at hhi
        have hH1 := H_beta_eq_mid hβ1 hβ2 hq₁c (le_of_lt hhi.1)
        have hH2 := H_beta_eq_mid hβ1 hβ2 hq₂c (le_of_lt hhi.2)
        have hm1 : u q₁ - β ≤ max 0 (u q₁ - β) := le_max_right _ _
        have hm2 : u q₂ - β ≤ max 0 (u q₂ - β) := le_max_right _ _
        have hle : ∑ q ∈ Q, u q ≤ (6 * β - 2) + ∑ q ∈ Q, H_beta β (u q) := by
          rw [hsum_H, hsum_u, hq12, Finset.sum_pair hne, Finset.sum_pair hne, hsmall_eq, hH1, hH2]
          linarith
        exact (min_le_right _ _).trans hle

/-! ## Section 2: Lemma 2 — Mirror-Pair and Tail Bounds for `H_beta` and `phi_H` -/

lemma phi_H_nonneg {β x : ℝ} (hβ1 : 1 / 3 ≤ β) (hβ2 : β ≤ 1 / 2)
    (_hx0 : 0 ≤ x) (_hx1 : x ≤ 1) : 0 ≤ phi_H β x := by
  unfold phi_H H_beta
  rcases le_total x (1 - 2 * β) with h1 | h1
  · rw [min_eq_left h1, max_eq_left (by linarith), min_eq_right (by linarith),
        max_eq_left (by linarith)]; linarith
  · rcases le_total x β with h2 | h2
    · rw [min_eq_right h1, max_eq_left (by linarith), min_eq_right (by linarith),
          max_eq_left (by linarith)]; linarith
    · rcases le_total x (1 - β) with h3 | h3
      · rw [min_eq_right h1, max_eq_right (by linarith), min_eq_right (by linarith),
            max_eq_left (by linarith)]; linarith
      · rcases le_total x (2 * β) with h4 | h4
        · rw [min_eq_right h1, max_eq_right (by linarith), min_eq_left (by linarith),
              max_eq_left (by linarith)]; linarith
        · rw [min_eq_right h1, max_eq_right (by linarith), min_eq_left (by linarith),
              max_eq_right (by linarith)]; linarith

lemma phi_H_ge_of_ge_beta {β x : ℝ} (hβ1 : 1 / 3 ≤ β) (_hβ2 : β ≤ 1 / 2)
    (hx : β ≤ x) (_hx1 : x ≤ 1) : 3 * β - 1 ≤ phi_H β x := by
  unfold phi_H H_beta
  rcases le_total x (1 - β) with h1 | h1
  · rw [min_eq_right (by linarith), max_eq_right (by linarith), min_eq_right (by linarith),
        max_eq_left (by linarith)]; linarith
  · rcases le_total x (2 * β) with h2 | h2
    · rw [min_eq_right (by linarith), max_eq_right (by linarith), min_eq_left (by linarith),
          max_eq_left (by linarith)]; linarith
    · rw [min_eq_right (by linarith), max_eq_right (by linarith), min_eq_left (by linarith),
          max_eq_right (by linarith)]; linarith

lemma phi_H_ge_of_ge_two_beta {β x : ℝ} (hβ1 : 1 / 3 ≤ β) (_hβ2 : β ≤ 1 / 2)
    (hx : 2 * β ≤ x) : 2 * (3 * β - 1) ≤ phi_H β x := by
  unfold phi_H H_beta
  rw [min_eq_right (by linarith), max_eq_right (by linarith), min_eq_left (by linarith),
      max_eq_right (by linarith)]
  linarith

/-- **Lemma 2 (Tail Bound)**: `z ≤ β ⇒ H_β(z) ≤ 1 - 2β`. -/
lemma H_beta_tail {β z : ℝ} (hβ1 : 1 / 3 ≤ β) (hβ2 : β ≤ 1 / 2) (hz : z ≤ β) :
    H_beta β z ≤ 1 - 2 * β := by
  unfold H_beta
  have h1 : min z (1 - 2 * β) ≤ 1 - 2 * β := min_le_right _ _
  have h2 : max 0 (z - β) = 0 := max_eq_left (by linarith)
  have h3 : max 0 (z - 2 * β) = 0 := max_eq_left (by linarith)
  have h4 : min (1 - 2 * β) 0 = 0 := min_eq_right (by linarith)
  rw [h2, h3, h4]
  linarith

lemma H_beta_le_two_c_of_le_two_beta {β x : ℝ} (hx : x ≤ 2 * β) :
    H_beta β x ≤ 2 * (1 - 2 * β) := by
  unfold H_beta
  have h1 : min x (1 - 2 * β) ≤ 1 - 2 * β := min_le_right _ _
  have h2 : min (1 - 2 * β) (max 0 (x - β)) ≤ 1 - 2 * β := min_le_left _ _
  have h3 : max 0 (x - 2 * β) = 0 := max_eq_left (by linarith)
  rw [h3]
  linarith

/-- **Lemma 2 (H1 — `T_A` Pair Upper Bound)**. -/
lemma H_beta_H1 {β x y : ℝ} (hβ1 : 1 / 3 ≤ β) (hβ2 : β ≤ 1 / 2)
    (hyx : y ≤ x) (hx1 : x ≤ 1) (hcond : y ≤ β ∨ x ≤ 2 * β) :
    H_beta β x + H_beta β y ≤ 4 * (1 - 2 * β) := by
  rcases hcond with hy | hx
  · have h1 := H_beta_le_three_c hβ1 hβ2 hx1
    have h2 := H_beta_tail hβ1 hβ2 hy
    linarith
  · have h1 := H_beta_le_two_c_of_le_two_beta hx
    have h2 := H_beta_le_two_c_of_le_two_beta (hyx.trans hx)
    linarith

/-- **Lemma 2 (H2 — `T_B*` Pair Lower Bound)**. -/
lemma H_beta_H2 {β x y : ℝ} (hβ1 : 1 / 3 ≤ β) (hβ2 : β ≤ 1 / 2)
    (hy0 : 0 ≤ y) (hyx : y ≤ x) (hx1 : x ≤ 1)
    (hcond : β ≤ y ∨ 2 * β ≤ x ∨ 1 ≤ x + y) :
    2 * (3 * β - 1) ≤ phi_H β x + phi_H β y := by
  rcases hcond with hy | hx | hsum
  · have h1 := phi_H_ge_of_ge_beta hβ1 hβ2 (hy.trans hyx) hx1
    have h2 := phi_H_ge_of_ge_beta hβ1 hβ2 hy (hyx.trans hx1)
    linarith
  · have h1 := phi_H_ge_of_ge_two_beta hβ1 hβ2 hx
    have h2 := phi_H_nonneg hβ1 hβ2 hy0 (hyx.trans hx1)
    linarith
  · by_cases hyb : β ≤ y
    · have h1 := phi_H_ge_of_ge_beta hβ1 hβ2 (hyb.trans hyx) hx1
      have h2 := phi_H_ge_of_ge_beta hβ1 hβ2 hyb (hyx.trans hx1)
      linarith
    · by_cases hx2b : 2 * β ≤ x
      · have h1 := phi_H_ge_of_ge_two_beta hβ1 hβ2 hx2b
        have h2 := phi_H_nonneg hβ1 hβ2 hy0 (hyx.trans hx1)
        linarith
      · push Not at hyb hx2b
        have h1 := H_beta_le_two_c_of_le_two_beta (le_of_lt hx2b)
        have h2 := H_beta_tail hβ1 hβ2 (le_of_lt hyb)
        unfold phi_H
        linarith

/-! ## Section 3: Lemma 3 — Core Residual-Value Lower Bound (Closed-Form `β`) -/

/-- Mirror pair `{j, 2n - 1 - j}` inside `Fin m` (given `2n ≤ m`). -/
def mirrorPair {n m : ℕ} (hm : 2 * n ≤ m) (j : Fin n) : Finset (Fin m) :=
  {⟨j.val, by omega⟩, ⟨2 * n - 1 - j.val, by omega⟩}

lemma mirrorPair_disjoint {n m : ℕ} (hm : 2 * n ≤ m) {i j : Fin n} (hij : i ≠ j) :
    Disjoint (mirrorPair hm i) (mirrorPair hm j) := by
  rw [Finset.disjoint_left]
  intro g hgi hgj
  simp only [mirrorPair, mem_insert, mem_singleton, Fin.ext_iff] at hgi hgj
  have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
  omega

lemma mirrorPair_sum {n m : ℕ} (hm : 2 * n ≤ m) (j : Fin n) (f : Fin m → ℝ) :
    ∑ g ∈ mirrorPair hm j, f g = f ⟨j.val, by omega⟩ + f ⟨2 * n - 1 - j.val, by omega⟩ := by
  have hne : (⟨j.val, by omega⟩ : Fin m) ≠ ⟨2 * n - 1 - j.val, by omega⟩ := by
    intro h; have := congrArg Fin.val h; dsimp at this; omega
  exact Finset.sum_pair hne

/-- Shifting any `b`-element pool subset `L ⊆ {2n, ..., m-1}` to the leftmost `b` pool items
`L₀ = {2n, ..., 2n+b-1}` can only increase the sum of an antitone valuation `v`. -/
lemma sum_pool_le_prefix {n m b : ℕ} (hmb : 2 * n + b ≤ m)
    {L : Finset (Fin m)} (hL_pool : ∀ g ∈ L, 2 * n ≤ g.val) (hL_card : L.card = b)
    {v : Fin m → ℝ} (hv_anti : Antitone v) :
    ∑ g ∈ L, v g ≤ ∑ t : Fin b, v ⟨2 * n + t.val, by omega⟩ := by
  let e := L.orderEmbOfFin hL_card
  have hsumL : ∑ t : Fin b, v (e t) = ∑ g ∈ L, v g := by
    refine Finset.sum_bij (fun (t : Fin b) _ => e t) ?_ ?_ ?_ ?_
    · intro t _; exact L.orderEmbOfFin_mem hL_card t
    · intro t₁ _ t₂ _ h; exact e.injective h
    · intro g hg
      have hmem : g ∈ Set.range e := by rw [L.range_orderEmbOfFin hL_card]; exact hg
      rcases hmem with ⟨t, rfl⟩
      exact ⟨t, Finset.mem_univ _, rfl⟩
    · intro _ _; rfl
  rw [← hsumL]
  refine Finset.sum_le_sum fun t _ => ?_
  have hge : ∀ k (hk : k < b), 2 * n + k ≤ (e ⟨k, hk⟩).val := by
    intro k
    induction k with
    | zero =>
      intro hk
      have hmem : e ⟨0, hk⟩ ∈ L := L.orderEmbOfFin_mem hL_card ⟨0, hk⟩
      simpa using hL_pool (e ⟨0, hk⟩) hmem
    | succ k ih =>
      intro hk
      have ih' := ih (by omega)
      have hlt : e ⟨k, by omega⟩ < e ⟨k + 1, hk⟩ := e.strictMono (show (⟨k, by omega⟩ : Fin b) < ⟨k + 1, hk⟩ from Nat.lt_succ_self k)
      have hlt_val : (e ⟨k, by omega⟩).val < (e ⟨k + 1, hk⟩).val := hlt
      omega
  exact hv_anti (show (⟨2 * n + t.val, by omega⟩ : Fin m) ≤ e t from hge t.val t.isLt)

/-- **Lemma 3 (Core Residual-Value Lower Bound — The Closed-Form `β` Theorem)**:
If `3d ≥ 4n - 1`, `v : Fin m → ℝ≥0` is antitone and admits a `d`-partition with every pile `≥ 1`,
and we remove `a = |T_A|` mirror pairs and `b = n - 1 - a` pool items `L`, then the remaining
items have total value at least `b + 1`. -/
theorem core_residual_bound {n d m : ℕ} (hn : 1 ≤ n) (_hd : 1 ≤ d)
    (h3d : 4 * n - 1 ≤ 3 * d)
    (TA : Finset (Fin n)) (ha : TA.card ≤ n - 1)
    (hm : 2 * n + (n - 1 - TA.card) ≤ m)
    (v : Fin m → ℝ) (hv0 : ∀ k, 0 ≤ v k) (hv_anti : Antitone v)
    (P : Fin m → Fin d)
    (hP : ∀ r : Fin d, (1 : ℝ) ≤ ∑ k ∈ Finset.univ.filter (fun k => P k = r), v k)
    (L : Finset (Fin m)) (hL_pool : ∀ k ∈ L, 2 * n ≤ k.val) (hL_card : L.card = n - 1 - TA.card) :
    let a := TA.card
    let b := n - 1 - a
    let hm2n : 2 * n ≤ m := by omega
    let S := TA.biUnion (mirrorPair hm2n) ∪ L
    ((b : ℝ) + 1) ≤ ∑ k ∈ Finset.univ \ S, v k := by
  intro a b hm2n S
  classical
  -- Step 3.1: Shift L to L₀ = {2n, ..., 2n + b - 1} and cap v at 1
  let L0 : Finset (Fin m) := Finset.univ.filter (fun k => 2 * n ≤ k.val ∧ k.val < 2 * n + b)
  let M0 : Finset (Fin m) := Finset.univ.filter (fun k => k.val < 2 * n + b)
  let Textra : Finset (Fin m) := Finset.univ.filter (fun k => 2 * n + b ≤ k.val)
  let S_pairs : Finset (Fin m) := TA.biUnion (mirrorPair hm2n)
  let S0 : Finset (Fin m) := S_pairs ∪ L0
  let TB : Finset (Fin n) := Finset.univ \ TA
  have hTB_card : TB.card = b + 1 := by
    change (Finset.univ \ TA).card = b + 1
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ TA), Finset.card_univ, Fintype.card_fin]
    dsimp [a, b]
    omega
  have hdisj_pairs_L : Disjoint S_pairs L := by
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    rcases Finset.mem_biUnion.mp hk1 with ⟨j, _, hkj⟩
    simp only [mirrorPair, mem_insert, mem_singleton] at hkj
    have hge := hL_pool k hk2
    rcases hkj with rfl | rfl <;> dsimp at hge <;> omega
  have hdisj_pairs_L0 : Disjoint S_pairs L0 := by
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    rcases Finset.mem_biUnion.mp hk1 with ⟨j, _, hkj⟩
    simp only [mirrorPair, mem_insert, mem_singleton] at hkj
    have hge := (Finset.mem_filter.mp hk2).2.1
    rcases hkj with rfl | rfl <;> dsimp at hge <;> omega
  have hsum_L0_eq : ∀ f : Fin m → ℝ, ∑ k ∈ L0, f k = ∑ t : Fin b, f ⟨2 * n + t.val, by omega⟩ := by
    intro f
    refine Finset.sum_bij (fun k hk => ⟨k.val - 2 * n, by
        have := (Finset.mem_filter.mp hk).2; omega⟩) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro k₁ hk₁ k₂ hk₂ heq
      have h1 := (Finset.mem_filter.mp hk₁).2
      have h2 := (Finset.mem_filter.mp hk₂).2
      have hval : k₁.val - 2 * n = k₂.val - 2 * n := congrArg Fin.val heq
      exact Fin.ext (by omega)
    · intro t _
      refine ⟨⟨2 * n + t.val, by omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega, by dsimp; omega⟩, ?_⟩
      ext; dsimp; omega
    · intro k hk
      have h1 := (Finset.mem_filter.mp hk).2
      congr 1; ext; dsimp; omega
  have hL_le_L0 : ∑ k ∈ L, v k ≤ ∑ k ∈ L0, v k := by
    rw [hsum_L0_eq v]
    exact sum_pool_le_prefix hm hL_pool hL_card hv_anti
  have hR_ge_Rfull : ∑ k ∈ Finset.univ \ S0, v k ≤ ∑ k ∈ Finset.univ \ S, v k := by
    have h1 : ∑ k ∈ Finset.univ \ S, v k + ∑ k ∈ S, v k = ∑ k : Fin m, v k :=
      Finset.sum_sdiff (Finset.subset_univ S)
    have h2 : ∑ k ∈ Finset.univ \ S0, v k + ∑ k ∈ S0, v k = ∑ k : Fin m, v k :=
      Finset.sum_sdiff (Finset.subset_univ S0)
    have hS : ∑ k ∈ S, v k = ∑ k ∈ S_pairs, v k + ∑ k ∈ L, v k :=
      Finset.sum_union hdisj_pairs_L
    have hS0 : ∑ k ∈ S0, v k = ∑ k ∈ S_pairs, v k + ∑ k ∈ L0, v k :=
      Finset.sum_union hdisj_pairs_L0
    linarith
  -- Capped valuation vb k := min 1 (v k)
  let vb : Fin m → ℝ := fun k => min 1 (v k)
  have hvb0 : ∀ k, 0 ≤ vb k := fun k => le_min zero_le_one (hv0 k)
  have hvb1 : ∀ k, vb k ≤ 1 := fun k => min_le_left _ _
  have hvb_le : ∀ k, vb k ≤ v k := fun k => min_le_right _ _
  have hvb_anti : Antitone vb := fun k₁ k₂ hle => min_le_min le_rfl (hv_anti hle)
  have hP_vb : ∀ r : Fin d, (1 : ℝ) ≤ ∑ k ∈ Finset.univ.filter (fun k => P k = r), vb k := by
    intro r
    let Fr := Finset.univ.filter (fun k => P k = r)
    by_cases hex : ∃ k ∈ Fr, 1 ≤ v k
    · rcases hex with ⟨k₀, hk₀, hvk₀⟩
      have h1 : vb k₀ = 1 := min_eq_left hvk₀
      calc (1 : ℝ) = vb k₀ := h1.symm
        _ ≤ ∑ k ∈ Fr, vb k := Finset.single_le_sum (fun k _ => hvb0 k) hk₀
    · push Not at hex
      have heq : ∑ k ∈ Fr, vb k = ∑ k ∈ Fr, v k :=
        Finset.sum_congr rfl fun k hk => min_eq_right (le_of_lt (hex k hk))
      rw [heq]; exact hP r
  -- Step 3.2: Partition M0 = R0 ⊔ S0 and Fin m = M0 ⊔ Textra
  let R0 : Finset (Fin m) := TB.biUnion (mirrorPair hm2n)
  have hS0_sub_M0 : S0 ⊆ M0 := by
    intro k hk
    simp only [S0, S_pairs, L0, M0, mem_union, mem_biUnion, mem_filter, mem_univ, true_and] at hk ⊢
    rcases hk with ⟨j, _, hkj⟩ | ⟨_, hlt⟩
    · simp only [mirrorPair, mem_insert, mem_singleton] at hkj
      rcases hkj with rfl | rfl <;> dsimp <;> omega
    · exact hlt
  have hR0_eq : M0 \ S0 = R0 := by
    ext k
    simp only [M0, S0, S_pairs, L0, R0, TB, mem_sdiff, mem_filter, mem_univ, true_and,
      mem_union, mem_biUnion]
    constructor
    · rintro ⟨hkM0, hnot⟩
      push Not at hnot
      rcases hnot with ⟨hnotTA, hnotL0⟩
      have hk2n : k.val < 2 * n := by
        by_contra hge; push Not at hge; have := hnotL0 hge; omega
      by_cases hlt : k.val < n
      · refine ⟨⟨k.val, hlt⟩, ?_, ?_⟩
        · intro hmem
          exact hnotTA ⟨k.val, hlt⟩ hmem (by simp [mirrorPair])
        · simp [mirrorPair]
      · push Not at hlt
        let j : Fin n := ⟨2 * n - 1 - k.val, by omega⟩
        have hkj : k ∈ mirrorPair hm2n j := by
          simp only [mirrorPair, j, mem_insert, mem_singleton, Fin.ext_iff]
          right; omega
        refine ⟨j, fun hmem => hnotTA j hmem hkj, hkj⟩
    · rintro ⟨j, hjnotTA, hkj_orig⟩
      have hkj := hkj_orig
      simp only [mirrorPair, mem_insert, mem_singleton] at hkj
      refine ⟨by rcases hkj with rfl | rfl <;> dsimp <;> omega, ?_⟩
      rintro (⟨i, hiTA, hki⟩ | ⟨hge, _⟩)
      · have hij : i ≠ j := fun h => hjnotTA (h ▸ hiTA)
        exact Finset.disjoint_left.mp (mirrorPair_disjoint hm2n hij) hki hkj_orig
      · rcases hkj with rfl | rfl <;> dsimp at hge <;> omega
  have hRfull_eq : Finset.univ \ S0 = R0 ∪ Textra := by
    ext k
    simp only [mem_sdiff, mem_univ, true_and, mem_union, Textra, mem_filter]
    rw [← hR0_eq]
    simp only [M0, mem_sdiff, mem_filter, mem_univ, true_and]
    constructor
    · intro hnotS0
      by_cases hlt : k.val < 2 * n + b
      · exact Or.inl ⟨hlt, hnotS0⟩
      · exact Or.inr (by omega)
    · rintro (⟨_, hnot⟩ | hge)
      · exact hnot
      · intro hS0; have := (Finset.mem_filter.mp (hS0_sub_M0 hS0)).2; omega
  have hdisj_R0_Textra : Disjoint R0 Textra := by
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    rw [← hR0_eq] at hk1
    have h1 := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hk1).1).2
    have h2 := (Finset.mem_filter.mp hk2).2
    omega
  have hsum_Rfull_split : ∑ k ∈ Finset.univ \ S0, vb k =
      (∑ k ∈ R0, vb k) + ∑ k ∈ Textra, vb k := by
    rw [hRfull_eq, Finset.sum_union hdisj_R0_Textra]
  have hsum_M0_split : ∀ f : Fin m → ℝ,
      ∑ k ∈ M0, f k = (∑ k ∈ R0, f k) + (∑ k ∈ S_pairs, f k) + ∑ k ∈ L0, f k := by
    intro f
    have h1 := Finset.sum_sdiff hS0_sub_M0 (f := f)
    rw [hR0_eq, Finset.sum_union hdisj_pairs_L0] at h1
    linarith
  have hsum_pairs : ∀ (G : Finset (Fin n)) (f : Fin m → ℝ),
      ∑ k ∈ G.biUnion (mirrorPair hm2n), f k =
        ∑ j ∈ G, (f ⟨j.val, by omega⟩ + f ⟨2 * n - 1 - j.val, by omega⟩) := by
    intro G f
    rw [Finset.sum_biUnion (fun i _ j _ hij => mirrorPair_disjoint hm2n hij)]
    exact Finset.sum_congr rfl fun j _ => mirrorPair_sum hm2n j f
  -- Suffices to show b + 1 ≤ ∑ k ∈ univ \ S0, vb k
  suffices hvb_goal : (b : ℝ) + 1 ≤ ∑ k ∈ Finset.univ \ S0, vb k by
    calc (b : ℝ) + 1 ≤ ∑ k ∈ Finset.univ \ S0, vb k := hvb_goal
      _ ≤ ∑ k ∈ Finset.univ \ S0, v k := Finset.sum_le_sum fun k _ => hvb_le k
      _ ≤ ∑ k ∈ Finset.univ \ S, v k := hR_ge_Rfull
  -- Define x j, y j, z t
  let x : Fin n → ℝ := fun j => vb ⟨j.val, by omega⟩
  let y : Fin n → ℝ := fun j => vb ⟨2 * n - 1 - j.val, by omega⟩
  let z : Fin b → ℝ := fun t => vb ⟨2 * n + t.val, by omega⟩
  have hxy_ord : ∀ j : Fin n, 0 ≤ y j ∧ y j ≤ x j ∧ x j ≤ 1 := fun j =>
    ⟨hvb0 _, hvb_anti (show (⟨j.val, by omega⟩ : Fin m) ≤ ⟨2 * n - 1 - j.val, by omega⟩ by
      show j.val ≤ 2 * n - 1 - j.val; omega), hvb1 _⟩
  -- Step 3.3: Case split on B1 := {j ∈ TB : x j + y j < 1}
  let B1 : Finset (Fin n) := TB.filter (fun j => x j + y j < 1)
  by_cases hB1 : B1.Nonempty
  · -- Case B: B1 nonempty — pick closed-form β = max(1/3, min_{j ∈ B1} max(y j, x j / 2))
    let μ : Fin n → ℝ := fun j => max (y j) (x j / 2)
    rcases Finset.exists_min_image B1 μ hB1 with ⟨jstar, hjstar_B1, hjstar_min⟩
    have hjstar_TB : jstar ∈ TB := (Finset.mem_filter.mp hjstar_B1).1
    have hjstar_lt1 : x jstar + y jstar < 1 := (Finset.mem_filter.mp hjstar_B1).2
    have hμ_lt_half : μ jstar < 1 / 2 := by
      have ⟨hy0, hyx, _⟩ := hxy_ord jstar
      exact max_lt (by linarith) (by linarith)
    let β : ℝ := max (1 / 3) (μ jstar)
    have hβ1 : 1 / 3 ≤ β := le_max_left _ _
    have hβ2 : β ≤ 1 / 2 := max_le (by norm_num) (le_of_lt hμ_lt_half)
    -- Apply Lemma 1 across all d piles P⁻¹(r) ∩ M0
    have hd_ineq : (d : ℝ) ≤ (d : ℝ) * (6 * β - 2) + (∑ k ∈ M0, H_beta β (vb k)) +
        ∑ k ∈ Textra, vb k := by
      have hper : ∀ r : Fin d,
          (1 : ℝ) ≤ (6 * β - 2) +
            (∑ k ∈ M0.filter (fun k => P k = r), H_beta β (vb k)) +
            ∑ k ∈ Textra.filter (fun k => P k = r), vb k := by
        intro r
        have hpart : Finset.univ.filter (fun k => P k = r) =
            M0.filter (fun k => P k = r) ∪ Textra.filter (fun k => P k = r) := by
          ext k; simp only [mem_filter, mem_union, mem_univ, true_and, M0, Textra]; omega
        have hdisj_r : Disjoint (M0.filter (fun k => P k = r)) (Textra.filter (fun k => P k = r)) := by
          rw [Finset.disjoint_left]; intro k h1 h2
          have hm1 := (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).2
          have hm2 := (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).2
          omega
        have hsum_r : ∑ k ∈ M0.filter (fun k => P k = r), vb k +
            ∑ k ∈ Textra.filter (fun k => P k = r), vb k ≥ 1 := by
          rw [← Finset.sum_union hdisj_r, ← hpart]; exact hP_vb r
        have hmin : (1 : ℝ) ≤ min 1 (∑ k ∈ M0.filter (fun k => P k = r), vb k) +
            ∑ k ∈ Textra.filter (fun k => P k = r), vb k := by
          have hTnonneg : 0 ≤ ∑ k ∈ Textra.filter (fun k => P k = r), vb k :=
            Finset.sum_nonneg fun k _ => hvb0 k
          rcases le_total 1 (∑ k ∈ M0.filter (fun k => P k = r), vb k) with h | h
          · rw [min_eq_left h]; linarith
          · rw [min_eq_right h]; linarith
        have hbp := H_beta_binpack (M0.filter (fun k => P k = r)) vb hβ1 hβ2
          (fun k _ => hvb0 k) (fun k _ => hvb1 k)
        linarith
      have hsum_d := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin d))) (fun r _ => hper r)
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
        Finset.sum_add_distrib] at hsum_d
      have hfibM : ∑ r : Fin d, ∑ k ∈ M0.filter (fun k => P k = r), H_beta β (vb k) =
          ∑ k ∈ M0, H_beta β (vb k) :=
        Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) _
      have hfibT : ∑ r : Fin d, ∑ k ∈ Textra.filter (fun k => P k = r), vb k =
          ∑ k ∈ Textra, vb k :=
        Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) _
      rw [hfibM, hfibT] at hsum_d
      linarith
    -- Rearrange into F_H(β)
    have hFH_le : (d : ℝ) * (3 - 6 * β) +
        (∑ j ∈ TB, (phi_H β (x j) + phi_H β (y j))) -
        (∑ i ∈ TA, (H_beta β (x i) + H_beta β (y i))) -
        (∑ t : Fin b, H_beta β (z t)) ≤ ∑ k ∈ Finset.univ \ S0, vb k := by
      rw [hsum_Rfull_split]
      have hM0H := hsum_M0_split (fun k => H_beta β (vb k))
      have hR0v : ∑ k ∈ R0, vb k = ∑ j ∈ TB, (x j + y j) := hsum_pairs TB vb
      have hR0H : ∑ k ∈ R0, H_beta β (vb k) = ∑ j ∈ TB, (H_beta β (x j) + H_beta β (y j)) :=
        hsum_pairs TB (fun k => H_beta β (vb k))
      have hSpH : ∑ k ∈ S_pairs, H_beta β (vb k) = ∑ i ∈ TA, (H_beta β (x i) + H_beta β (y i)) :=
        hsum_pairs TA (fun k => H_beta β (vb k))
      have hL0H : ∑ k ∈ L0, H_beta β (vb k) = ∑ t : Fin b, H_beta β (z t) :=
        hsum_L0_eq (fun k => H_beta β (vb k))
      have hphi_sum : ∑ j ∈ TB, (phi_H β (x j) + phi_H β (y j)) =
          (∑ j ∈ TB, (x j + y j)) - ∑ j ∈ TB, (H_beta β (x j) + H_beta β (y j)) := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun j _ => by unfold phi_H; ring
      rw [hR0v]
      linarith
    -- Bound each of the 3 sums using Lemma 2
    have hTail : ∑ t : Fin b, H_beta β (z t) ≤ (b : ℝ) * (1 - 2 * β) := by
      calc ∑ t : Fin b, H_beta β (z t)
          ≤ ∑ _t : Fin b, (1 - 2 * β) := by
            refine Finset.sum_le_sum fun t _ => H_beta_tail hβ1 hβ2 ?_
            have hzy : z t ≤ y jstar := hvb_anti (show (⟨2 * n - 1 - jstar.val, by omega⟩ : Fin m) ≤
              ⟨2 * n + t.val, by omega⟩ by show 2 * n - 1 - jstar.val ≤ 2 * n + t.val; omega)
            have hyμ : y jstar ≤ μ jstar := le_max_left _ _
            have hμβ : μ jstar ≤ β := le_max_right _ _
            linarith
        _ = (b : ℝ) * (1 - 2 * β) := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hTA_bound : ∑ i ∈ TA, (H_beta β (x i) + H_beta β (y i)) ≤ (a : ℝ) * (4 * (1 - 2 * β)) := by
      calc ∑ i ∈ TA, (H_beta β (x i) + H_beta β (y i))
          ≤ ∑ _i ∈ TA, (4 * (1 - 2 * β)) := by
            refine Finset.sum_le_sum fun i hi => ?_
            have ⟨_, hyx, hx1⟩ := hxy_ord i
            have hne : i ≠ jstar := fun h => (Finset.mem_sdiff.mp hjstar_TB).2 (h ▸ hi)
            refine H_beta_H1 hβ1 hβ2 hyx hx1 ?_
            rcases lt_or_gt_of_ne hne with hlt | hgt
            · left
              have hyi : y i ≤ y jstar := hvb_anti (show (⟨2 * n - 1 - jstar.val, by omega⟩ : Fin m) ≤
                ⟨2 * n - 1 - i.val, by omega⟩ by
                  show 2 * n - 1 - jstar.val ≤ 2 * n - 1 - i.val; have : i.val < jstar.val := hlt; omega)
              have hyμ : y jstar ≤ μ jstar := le_max_left _ _
              have hμβ : μ jstar ≤ β := le_max_right _ _
              linarith
            · right
              have hxi : x i ≤ x jstar := hvb_anti (show (⟨jstar.val, by omega⟩ : Fin m) ≤
                ⟨i.val, by omega⟩ by show jstar.val ≤ i.val; exact le_of_lt hgt)
              have hxμ : x jstar / 2 ≤ μ jstar := le_max_right _ _
              have hμβ : μ jstar ≤ β := le_max_right _ _
              linarith
        _ = (a : ℝ) * (4 * (1 - 2 * β)) := by simp [a]
    have hTB_bound : ((b : ℝ) + 1) * (2 * (3 * β - 1)) ≤ ∑ j ∈ TB, (phi_H β (x j) + phi_H β (y j)) := by
      calc ((b : ℝ) + 1) * (2 * (3 * β - 1))
          = ∑ _j ∈ TB, (2 * (3 * β - 1)) := by rw [Finset.sum_const, hTB_card, nsmul_eq_mul]; push_cast; ring
        _ ≤ ∑ j ∈ TB, (phi_H β (x j) + phi_H β (y j)) := by
            refine Finset.sum_le_sum fun j hj => ?_
            have ⟨hy0, hyx, hx1⟩ := hxy_ord j
            by_cases hjB1 : j ∈ B1
            · by_cases hβeq : β = 1 / 3
              · have h1 := phi_H_nonneg hβ1 hβ2 (hy0.trans hyx) hx1
                have h2 := phi_H_nonneg hβ1 hβ2 hy0 (hyx.trans hx1)
                rw [hβeq] at h1 h2 ⊢; linarith
              · have hβ_eq_μ : β = μ jstar := by
                  rcases le_total (1 / 3 : ℝ) (μ jstar) with h | h
                  · exact max_eq_right h
                  · exfalso; exact hβeq (max_eq_left h)
                have hle : β ≤ μ j := hβ_eq_μ ▸ hjstar_min j hjB1
                rcases le_max_iff.mp hle with hy | hx
                · exact H_beta_H2 hβ1 hβ2 hy0 hyx hx1 (Or.inl hy)
                · exact H_beta_H2 hβ1 hβ2 hy0 hyx hx1 (Or.inr (Or.inl (by linarith)))
            · have hge1 : 1 ≤ x j + y j := by
                by_contra hlt; push Not at hlt
                exact hjB1 (Finset.mem_filter.mpr ⟨hj, hlt⟩)
              exact H_beta_H2 hβ1 hβ2 hy0 hyx hx1 (Or.inr (Or.inr hge1))
    -- Final 1-line arithmetic punchline!
    have h3d_real : (3 : ℝ) * ((b : ℝ) + 1) ≤ 3 * (d : ℝ) - 4 * (a : ℝ) - (b : ℝ) := by
      have hnat : 3 * (b + 1) + 4 * a + b ≤ 3 * d := by omega
      have hcast : ((3 * (b + 1) + 4 * a + b : ℕ) : ℝ) ≤ ((3 * d : ℕ) : ℝ) := by exact_mod_cast hnat
      push_cast at hcast
      linarith
    have hc0 : 0 ≤ 1 - 2 * β := by linarith
    have hkey : ((3 : ℝ) * ((b : ℝ) + 1)) * (1 - 2 * β) ≤
        (3 * (d : ℝ) - 4 * (a : ℝ) - (b : ℝ)) * (1 - 2 * β) :=
      mul_le_mul_of_nonneg_right h3d_real hc0
    linarith
  · -- Case A: B1 = ∅ ⇒ every j ∈ TB has x j + y j ≥ 1
    rw [Finset.not_nonempty_iff_eq_empty] at hB1
    have hTnonneg : 0 ≤ ∑ k ∈ Textra, vb k := Finset.sum_nonneg fun k _ => hvb0 k
    have hR0v : ∑ k ∈ R0, vb k = ∑ j ∈ TB, (x j + y j) := hsum_pairs TB vb
    have hge : (b : ℝ) + 1 ≤ ∑ j ∈ TB, (x j + y j) := by
      calc (b : ℝ) + 1 = ∑ _j ∈ TB, (1 : ℝ) := by rw [Finset.sum_const, hTB_card, nsmul_eq_mul]; push_cast; ring
        _ ≤ ∑ j ∈ TB, (x j + y j) := by
            refine Finset.sum_le_sum fun j hj => ?_
            by_contra hlt; push Not at hlt
            have hmem : j ∈ B1 := Finset.mem_filter.mpr ⟨hj, hlt⟩
            rw [hB1] at hmem
            exact Finset.notMem_empty j hmem
    rw [hsum_Rfull_split, hR0v]
    linarith

/-! ## Section 4: Lemma 4 — Reverse-Paired Bag-Filling on Ordered Instances -/

/-- Helper: greedily add items from `pool` to `base` until some agent in `U` reaches `≥ 1`,
or exhaust `pool`. Returns either a bag `base ∪ used` satisfying some `i ∈ U` (where either
`used = ∅` or removing its last item `ℓ ∈ used` drops EVERY `i ∈ U` below `1`), or proves
`∀ i ∈ U, ∑ g ∈ base ∪ pool, v i g < 1`. -/
lemma fill_one_bag {n m : ℕ} (v : Fin n → Fin m → ℝ) (_hv0 : ∀ i g, 0 ≤ v i g)
    (U : Finset (Fin n)) (base pool : Finset (Fin m)) (hdisj : Disjoint base pool) :
    (∃ used ⊆ pool,
      (∃ i ∈ U, (1 : ℝ) ≤ ∑ g ∈ base ∪ used, v i g) ∧
      (used = ∅ ∨ ∃ ℓ ∈ used, ∀ i ∈ U, ∑ g ∈ (base ∪ used) \ {ℓ}, v i g < 1)) ∨
    (∀ i ∈ U, ∑ g ∈ base ∪ pool, v i g < 1) := by
  classical
  -- Induction on pool.card
  suffices ∀ s (pool : Finset (Fin m)), pool.card ≤ s → Disjoint base pool →
      (∃ used ⊆ pool,
        (∃ i ∈ U, (1 : ℝ) ≤ ∑ g ∈ base ∪ used, v i g) ∧
        (used = ∅ ∨ ∃ ℓ ∈ used, ∀ i ∈ U, ∑ g ∈ (base ∪ used) \ {ℓ}, v i g < 1)) ∨
      (∀ i ∈ U, ∑ g ∈ base ∪ pool, v i g < 1) by
    exact this pool.card pool le_rfl hdisj
  intro s
  induction s with
  | zero =>
    intro pool hcard _
    have h0 : pool = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hcard)
    subst h0
    by_cases hex : ∃ i ∈ U, (1 : ℝ) ≤ ∑ g ∈ base, v i g
    · left; exact ⟨∅, Subset.rfl, by simpa using hex, Or.inl rfl⟩
    · right; push Not at hex; simpa using hex
  | succ s ih =>
    intro pool hcard hdp
    by_cases hex : ∃ i ∈ U, (1 : ℝ) ≤ ∑ g ∈ base, v i g
    · left; exact ⟨∅, Finset.empty_subset _, by simpa using hex, Or.inl rfl⟩
    · push Not at hex
      by_cases hpe : pool.Nonempty
      · rcases hpe with ⟨ℓ, hℓpool⟩
        let pool' := pool.erase ℓ
        have hcard' : pool'.card ≤ s := by
          have := Finset.card_erase_of_mem hℓpool
          dsimp only [pool']; omega
        have hdp' : Disjoint base pool' := hdp.mono_right (Finset.erase_subset ℓ pool)
        rcases ih pool' hcard' hdp' with ⟨used, hused_sub, hsat, hlast⟩ | hall_lt
        · left
          exact ⟨used, hused_sub.trans (Finset.erase_subset ℓ pool), hsat, hlast⟩
        · -- Every agent in U has value < 1 on base ∪ pool'; now try adding ℓ
          by_cases hex2 : ∃ i ∈ U, (1 : ℝ) ≤ ∑ g ∈ base ∪ pool, v i g
          · left
            refine ⟨pool, Subset.rfl, hex2, Or.inr ⟨ℓ, hℓpool, fun i hi => ?_⟩⟩
            have hsdiff : (base ∪ pool) \ {ℓ} = base ∪ pool' := by
              ext g
              simp only [pool', mem_sdiff, mem_union, mem_singleton, mem_erase]
              by_cases hgl : g = ℓ
              · subst hgl; exact ⟨fun h => absurd rfl h.2, fun h => h.elim (fun hb => absurd hℓpool (Finset.disjoint_left.mp hdp hb)) (fun hp => absurd rfl hp.1)⟩
              · simp [hgl]
            rw [hsdiff]
            exact hall_lt i hi
          · right; push Not at hex2; exact hex2
      · rw [Finset.not_nonempty_iff_eq_empty] at hpe
        subst hpe
        right; simpa using hex

/-- Standalone helper: if a surviving agent `i*` sees value `< 1` on `Bcur` and `< |TB|` on `R_prev`,
where `(R_prev ∪ Bcur) ⊔ (TA_full.biUnion mirrorPair ∪ L) = univ`, this contradicts Lemma 3. -/
lemma bag_failure_contradiction {n d m : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d)
    (h3d : 4 * n - 1 ≤ 3 * d) (hm : 2 * n ≤ m)
    (v : Fin m → ℝ) (hv0 : ∀ g, 0 ≤ v g) (hv_anti : Antitone v)
    (P : Fin m → Fin d) (hP : ∀ r, (1 : ℝ) ≤ ∑ g ∈ Finset.univ.filter (fun g => P g = r), v g)
    (jstar : Fin n) (TB : Finset (Fin n)) (hjnot : jstar ∉ TB)
    (L : Finset (Fin m)) (hL_pool : ∀ g ∈ L, 2 * n ≤ g.val) (hL_card : L.card = TB.card)
    (R_prev Bcur : Finset (Fin m))
    (hdisj_RB : Disjoint R_prev Bcur)
    (hpart_disj : Disjoint (R_prev ∪ Bcur) (((Finset.univ.erase jstar) \ TB).biUnion (mirrorPair hm) ∪ L))
    (hpart_cov : (R_prev ∪ Bcur) ∪ (((Finset.univ.erase jstar) \ TB).biUnion (mirrorPair hm) ∪ L) = Finset.univ)
    (hR_prev_lt : (TB = ∅ → R_prev = ∅) ∧ (TB.Nonempty → ∑ g ∈ R_prev, v g < (TB.card : ℝ)))
    (hBcur_lt : ∑ g ∈ Bcur, v g < 1) : False := by
  classical
  let TA_full : Finset (Fin n) := (Finset.univ.erase jstar) \ TB
  have hsub : TB ⊆ Finset.univ.erase jstar := fun j hj =>
    Finset.mem_erase.mpr ⟨fun h => hjnot (h ▸ hj), Finset.mem_univ _⟩
  have hTB_le : TB.card ≤ n - 1 := by
    calc TB.card ≤ (Finset.univ.erase jstar).card := Finset.card_le_card hsub
      _ = n - 1 := by rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  have hTA_card : TA_full.card = n - 1 - TB.card := by
    rw [Finset.card_sdiff_of_subset hsub, Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ, Fintype.card_fin]
  have ha_le : TA_full.card ≤ n - 1 := by omega
  have hb_eq : n - 1 - TA_full.card = TB.card := by omega
  have hmb : 2 * n + (n - 1 - TA_full.card) ≤ m := by
    let initPool : Finset (Fin m) := Finset.univ.filter (fun g => 2 * n ≤ g.val)
    have hL_sub : L ⊆ initPool := fun g hg => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hL_pool g hg⟩
    have hL_le : L.card ≤ initPool.card := Finset.card_le_card hL_sub
    have hinit_card : initPool.card = m - 2 * n := by
      have heq : initPool = Finset.univ \ Finset.univ.filter (fun g : Fin m => g.val < 2 * n) := by
        ext g; simp only [initPool, mem_sdiff, mem_univ, true_and, mem_filter]; omega
      have hlt_card : (Finset.univ.filter (fun g : Fin m => g.val < 2 * n)).card = 2 * n := by
        refine Finset.card_eq_of_bijective (fun i hi => ⟨i, by omega⟩) ?_ ?_ ?_
        · intro g hg; exact ⟨g.val, (Finset.mem_filter.mp hg).2, rfl⟩
        · intro i hi; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
        · intro i j _ _ h; exact congrArg Fin.val h
      rw [heq, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, hlt_card]
    omega
  have hcore := core_residual_bound hn hd h3d TA_full ha_le hmb v hv0 hv_anti P hP L hL_pool (by omega)
  dsimp only at hcore
  have hR_tot_eq : Finset.univ \ (TA_full.biUnion (mirrorPair hm) ∪ L) = R_prev ∪ Bcur := by
    ext g
    simp only [mem_sdiff, mem_univ, true_and]
    constructor
    · intro hnot
      have hmem : g ∈ (R_prev ∪ Bcur) ∪ (TA_full.biUnion (mirrorPair hm) ∪ L) := by
        rw [hpart_cov]; exact Finset.mem_univ g
      exact (Finset.mem_union.mp hmem).resolve_right hnot
    · intro hg
      exact Finset.disjoint_left.mp hpart_disj hg
  have hsum_lt : ∑ g ∈ Finset.univ \ (TA_full.biUnion (mirrorPair hm) ∪ L), v g < (TB.card : ℝ) + 1 := by
    rw [hR_tot_eq, Finset.sum_union hdisj_RB]
    by_cases hTB0 : TB = ∅
    · have hR0 := hR_prev_lt.1 hTB0
      rw [hR0, Finset.sum_empty, hTB0, Finset.card_empty]; push_cast; linarith
    · have hlt_prev := hR_prev_lt.2 (Finset.nonempty_iff_ne_empty.mpr hTB0)
      linarith
  have hcast : ((n - 1 - TA_full.card : ℕ) : ℝ) = (TB.card : ℝ) := by exact_mod_cast hb_eq
  linarith [hcore, hsum_lt, hcast]

/-- Helper invariant for `ordered_bag_filling`: after completing `k ≤ n - 1` rounds of
reverse-paired bag filling (`j = 0, ..., k - 1`), `k` agents have received disjoint bundles
of value `≥ 1` and the residual tracking invariant holds. -/
private lemma ordered_bag_filling_inv {n d m : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d)
    (h3d : 4 * n - 1 ≤ 3 * d) (hm : 2 * n ≤ m)
    (v : Fin n → Fin m → ℝ) (hv0 : ∀ i g, 0 ≤ v i g) (hv_anti : ∀ i, Antitone (v i))
    (P : Fin n → Fin m → Fin d)
    (hP : ∀ i r, (1 : ℝ) ≤ ∑ g ∈ Finset.univ.filter (fun g => P i g = r), v i g) :
    let initPool : Finset (Fin m) := Finset.univ.filter (fun g => 2 * n ≤ g.val)
    let tailPairs (k : ℕ) : Finset (Fin m) :=
      (Finset.univ.filter (fun j : Fin n => k ≤ j.val)).biUnion (mirrorPair hm)
    ∀ k ≤ n - 1,
      ∃ (alloc : Finset (Fin n)) (B : Fin n → Finset (Fin m))
        (pool : Finset (Fin m)) (TB : Finset (Fin n))
        (L : Finset (Fin m)) (R_prev : Finset (Fin m)),
        alloc.card = k ∧
        (∀ i ∈ alloc, (1 : ℝ) ≤ ∑ g ∈ B i, v i g) ∧
        (alloc : Set (Fin n)).Pairwise (fun i₁ i₂ => Disjoint (B i₁) (B i₂)) ∧
        pool ⊆ initPool ∧
        Disjoint (alloc.biUnion B) pool ∧
        Disjoint (alloc.biUnion B) (tailPairs k) ∧
        Disjoint pool (tailPairs k) ∧
        alloc.biUnion B ∪ pool ∪ tailPairs k = Finset.univ ∧
        (∀ j ∈ TB, j.val < k) ∧
        L ⊆ initPool ∧
        L.card = TB.card ∧
        Disjoint R_prev (pool ∪ tailPairs k) ∧
        (let TA_done := Finset.univ.filter (fun j : Fin n => j.val < k ∧ j ∉ TB)
         R_prev ∪ (TA_done.biUnion (mirrorPair hm) ∪ L) = alloc.biUnion B ∧
         Disjoint R_prev (TA_done.biUnion (mirrorPair hm) ∪ L)) ∧
        (∀ i, i ∉ alloc →
          (TB = ∅ → R_prev = ∅) ∧ (TB.Nonempty → ∑ g ∈ R_prev, v i g < (TB.card : ℝ))) := by
  classical
  intro initPool tailPairs k
  induction k with
    | zero =>
      intro _
      refine ⟨∅, fun _ => ∅, initPool, ∅, ∅, ∅, by simp, by simp, by simp, Subset.rfl,
        by simp, by simp, ?_, ?_, by simp, Finset.empty_subset _, by simp, by simp, ?_,
        fun _ _ => ⟨fun _ => rfl, fun h => absurd h (by simp)⟩⟩
      · rw [Finset.disjoint_left]; intro g hg1 hg2
        have h1 := (Finset.mem_filter.mp hg1).2
        rcases Finset.mem_biUnion.mp hg2 with ⟨j, _, hgj⟩
        simp only [mirrorPair, mem_insert, mem_singleton] at hgj
        rcases hgj with rfl | rfl <;> dsimp at h1 <;> omega
      · ext g
        simp only [Finset.biUnion_empty, Finset.empty_union, mem_union, mem_univ, iff_true,
          initPool, tailPairs, mem_filter, mem_biUnion, true_and]
        by_cases hge : 2 * n ≤ g.val
        · exact Or.inl hge
        · push Not at hge
          right
          by_cases hlt : g.val < n
          · exact ⟨⟨g.val, hlt⟩, Nat.zero_le _, by simp [mirrorPair]⟩
          · push Not at hlt
            refine ⟨⟨2 * n - 1 - g.val, by omega⟩, Nat.zero_le _, ?_⟩
            simp only [mirrorPair, mem_insert, mem_singleton, Fin.ext_iff]
            right; omega
      · simp
    | succ k ih =>
      intro hk_le
      rcases ih (by omega) with
        ⟨alloc, B, pool, TB, L, R_prev, hcard, hsat, hpair, hpool_sub, hdisj_ap, hdisj_at,
          hdisj_pt, hcov, hTB_lt, hL_sub, hL_card, hR_disj, ⟨hR_eq, hR_disj_done⟩, hR_val⟩
      let jk : Fin n := ⟨k, by omega⟩
      let Ak := mirrorPair hm jk
      let U : Finset (Fin n) := Finset.univ \ alloc
      have hU_nonempty : U.Nonempty := by
        have hcardU : U.card = n - k := by
          rw [Finset.card_sdiff_of_subset (Finset.subset_univ alloc), Finset.card_univ, Fintype.card_fin, hcard]
        exact Finset.card_pos.mp (by omega)
      have hAk_sub_tail : Ak ⊆ tailPairs k := fun g hg =>
        Finset.mem_biUnion.mpr ⟨jk, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩, hg⟩
      have htail_split : tailPairs k = Ak ∪ tailPairs (k + 1) := by
        ext g
        simp only [tailPairs, Ak, mem_union, mem_biUnion, mem_filter, mem_univ, true_and]
        constructor
        · rintro ⟨j, hj, hgj⟩
          by_cases hjk : j.val = k
          · left; have : j = jk := Fin.ext hjk; rwa [← this]
          · right; exact ⟨j, by omega, hgj⟩
        · rintro (hg | ⟨j, hj, hgj⟩)
          · exact ⟨jk, le_rfl, hg⟩
          · exact ⟨j, by omega, hgj⟩
      have hdisj_Ak_tail1 : Disjoint Ak (tailPairs (k + 1)) := by
        rw [Finset.disjoint_left]; intro g hg1 hg2
        rcases Finset.mem_biUnion.mp hg2 with ⟨j, hj, hgj⟩
        have hjlt : k + 1 ≤ j.val := (Finset.mem_filter.mp hj).2
        have hne : jk ≠ j := fun h => by have := congrArg Fin.val h; dsimp [jk] at this; omega
        exact Finset.disjoint_left.mp (mirrorPair_disjoint hm hne) hg1 hgj
      have hdisj_Ak_pool : Disjoint Ak pool := hdisj_pt.symm.mono_left hAk_sub_tail
      rcases fill_one_bag v hv0 U Ak pool hdisj_Ak_pool with
        ⟨used, hused_sub, ⟨i_win, hi_win_U, hi_win_sat⟩, hlast⟩ | hall_fail
      · have hi_not_alloc : i_win ∉ alloc := (Finset.mem_sdiff.mp hi_win_U).2
        let bag := Ak ∪ used
        let alloc' := insert i_win alloc
        let B' : Fin n → Finset (Fin m) := fun i => if i = i_win then bag else B i
        let pool' := pool \ used
        have hbag_disj_alloc : Disjoint (alloc.biUnion B) bag :=
          Finset.disjoint_union_right.mpr ⟨hdisj_at.mono_right hAk_sub_tail, hdisj_ap.mono_right hused_sub⟩
        have hbiUnion' : alloc'.biUnion B' = alloc.biUnion B ∪ bag := by
          ext g
          simp only [alloc', B', mem_biUnion, mem_insert, mem_union]
          constructor
          · rintro ⟨i, rfl | hi, hgi⟩
            · exact Or.inr (by simpa using hgi)
            · have hne : i ≠ i_win := fun h => hi_not_alloc (h ▸ hi)
              exact Or.inl ⟨i, hi, by simpa [hne] using hgi⟩
          · rintro (⟨i, hi, hgi⟩ | hgb)
            · have hne : i ≠ i_win := fun h => hi_not_alloc (h ▸ hi)
              exact ⟨i, Or.inr hi, by simpa [hne] using hgi⟩
            · exact ⟨i_win, Or.inl rfl, by simpa using hgb⟩
        have hcard' : alloc'.card = k + 1 := by
          rw [Finset.card_insert_of_notMem hi_not_alloc, hcard]
        have hsat' : ∀ i ∈ alloc', (1 : ℝ) ≤ ∑ g ∈ B' i, v i g := by
          intro i hi
          simp only [alloc', mem_insert] at hi
          rcases hi with rfl | hi
          · simpa [B', bag] using hi_win_sat
          · have hne : i ≠ i_win := fun h => hi_not_alloc (h ▸ hi)
            simpa [B', hne] using hsat i hi
        have hpair' : (alloc' : Set (Fin n)).Pairwise (fun i₁ i₂ => Disjoint (B' i₁) (B' i₂)) := by
          intro i₁ hi₁ i₂ hi₂ hne
          simp only [alloc', Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hi₁ hi₂
          rcases hi₁ with rfl | hi₁ <;> rcases hi₂ with rfl | hi₂
          · exact absurd rfl hne
          · have hne2 : i₂ ≠ i₁ := hne.symm
            simp only [B', ↓reduceIte, hne2]
            exact (hbag_disj_alloc.mono_left (Finset.subset_biUnion_of_mem B hi₂)).symm
          · simp only [B', ↓reduceIte, hne]
            exact hbag_disj_alloc.mono_left (Finset.subset_biUnion_of_mem B hi₁)
          · have hne1 : i₁ ≠ i_win := fun h => hi_not_alloc (h ▸ hi₁)
            have hne2 : i₂ ≠ i_win := fun h => hi_not_alloc (h ▸ hi₂)
            simp only [B', hne1, hne2, ↓reduceIte]
            exact hpair hi₁ hi₂ hne
        have hpool'_sub : pool' ⊆ initPool := Finset.sdiff_subset.trans hpool_sub
        have hdisj_ap' : Disjoint (alloc'.biUnion B') pool' := by
          rw [hbiUnion']
          refine Finset.disjoint_union_left.mpr ⟨hdisj_ap.mono_right Finset.sdiff_subset, ?_⟩
          exact Finset.disjoint_union_left.mpr ⟨hdisj_Ak_pool.mono_right Finset.sdiff_subset,
            Finset.disjoint_left.mpr fun g h1 h2 => (Finset.mem_sdiff.mp h2).2 h1⟩
        have hdisj_at' : Disjoint (alloc'.biUnion B') (tailPairs (k + 1)) := by
          rw [hbiUnion']
          have hsub_t : tailPairs (k + 1) ⊆ tailPairs k := by
            rw [htail_split]; exact Finset.subset_union_right
          refine Finset.disjoint_union_left.mpr ⟨hdisj_at.mono_right hsub_t, ?_⟩
          exact Finset.disjoint_union_left.mpr ⟨hdisj_Ak_tail1,
            (hdisj_pt.mono_left hused_sub).mono_right hsub_t⟩
        have hdisj_pt' : Disjoint pool' (tailPairs (k + 1)) := by
          have hsub_t : tailPairs (k + 1) ⊆ tailPairs k := by
            rw [htail_split]; exact Finset.subset_union_right
          exact (hdisj_pt.mono_left Finset.sdiff_subset).mono_right hsub_t
        have hcov' : alloc'.biUnion B' ∪ pool' ∪ tailPairs (k + 1) = Finset.univ := by
          rw [hbiUnion', ← hcov, htail_split]
          ext g
          simp only [bag, pool', mem_union, mem_sdiff]
          by_cases hgu : g ∈ used
          · have hgp : g ∈ pool := hused_sub hgu
            constructor
            · intro _; exact Or.inl (Or.inr hgp)
            · intro _; exact Or.inl (Or.inl (Or.inr (Or.inr hgu)))
          · constructor
            · rintro (((h | h | h) | ⟨h, _⟩) | h)
              · exact Or.inl (Or.inl h)
              · exact Or.inr (Or.inl h)
              · exact absurd h hgu
              · exact Or.inl (Or.inr h)
              · exact Or.inr (Or.inr h)
            · rintro ((h | h) | (h | h))
              · exact Or.inl (Or.inl (Or.inl h))
              · exact Or.inl (Or.inr ⟨h, hgu⟩)
              · exact Or.inl (Or.inl (Or.inr (Or.inl h)))
              · exact Or.inr h
        have hjk_not_TB : jk ∉ TB := fun h => by have := hTB_lt jk h; dsimp [jk] at this; omega
        rcases hlast with hused_empty | ⟨ℓ, hℓused, hℓlt⟩
        · have hbag_eq : bag = Ak := by simp [bag, hused_empty]
          refine ⟨alloc', B', pool', TB, L, R_prev, hcard', hsat', hpair', hpool'_sub,
            hdisj_ap', hdisj_at', hdisj_pt', hcov',
            fun j hj => Nat.lt_succ_of_lt (hTB_lt j hj), hL_sub, hL_card, ?_, ?_, ?_⟩
          · refine hR_disj.mono_right ?_
            have hsub_t : tailPairs (k + 1) ⊆ tailPairs k := by
              rw [htail_split]; exact Finset.subset_union_right
            exact Finset.union_subset_union Finset.sdiff_subset hsub_t
          · dsimp only
            have hTAdone_eq : Finset.univ.filter (fun j : Fin n => j.val < k + 1 ∧ j ∉ TB) =
                insert jk (Finset.univ.filter (fun j : Fin n => j.val < k ∧ j ∉ TB)) := by
              ext j
              simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff, jk]
              constructor
              · rintro ⟨hlt, hnot⟩
                by_cases heq : j.val = k
                · exact Or.inl heq
                · exact Or.inr ⟨by omega, hnot⟩
              · rintro (heq | ⟨hlt, hnot⟩)
                · exact ⟨by omega, by rwa [show j = jk from Fin.ext heq]⟩
                · exact ⟨by omega, hnot⟩
            rw [hTAdone_eq, Finset.biUnion_insert, hbiUnion', hbag_eq]
            have hR_disj_Ak : Disjoint R_prev Ak :=
              hR_disj.mono_right (hAk_sub_tail.trans Finset.subset_union_right)
            constructor
            · rw [← hR_eq]; ext g; simp only [mem_union]; tauto
            · exact Finset.disjoint_union_right.mpr
                ⟨Finset.disjoint_union_right.mpr
                  ⟨hR_disj_Ak, hR_disj_done.mono_right Finset.subset_union_left⟩,
                 hR_disj_done.mono_right Finset.subset_union_right⟩
          · intro i hi
            exact hR_val i (fun h => hi (Finset.mem_insert_of_mem h))
        · let TB' := insert jk TB
          let L' := insert ℓ L
          let R_prev' := R_prev ∪ (bag \ {ℓ})
          have hℓ_not_L : ℓ ∉ L := by
            intro hℓL
            have hℓA : ℓ ∈ alloc.biUnion B := by
              rw [← hR_eq]; exact Finset.mem_union_right _ (Finset.mem_union_right _ hℓL)
            exact Finset.disjoint_left.mp hdisj_ap hℓA (hused_sub hℓused)
          have hbag_disj_R : Disjoint R_prev (bag \ {ℓ}) :=
            hR_disj.mono_right (Finset.sdiff_subset.trans
              (Finset.union_subset (hAk_sub_tail.trans Finset.subset_union_right)
                (hused_sub.trans Finset.subset_union_left)))
          have hbag_mem_ℓ : ℓ ∈ bag := Finset.mem_union_right _ hℓused
          have hTAdone_eq : Finset.univ.filter (fun j : Fin n => j.val < k + 1 ∧ j ∉ TB') =
              Finset.univ.filter (fun j : Fin n => j.val < k ∧ j ∉ TB) := by
            ext j
            simp only [TB', mem_filter, mem_univ, true_and, mem_insert, not_or, Fin.ext_iff, jk]
            constructor
            · rintro ⟨hlt, hne, hnot⟩; exact ⟨by omega, hnot⟩
            · rintro ⟨hlt, hnot⟩; exact ⟨by omega, by omega, hnot⟩
          refine ⟨alloc', B', pool', TB', L', R_prev', hcard', hsat', hpair', hpool'_sub,
            hdisj_ap', hdisj_at', hdisj_pt', hcov', ?_, ?_, ?_, ?_, ?_, ?_⟩
          · intro j hj
            simp only [TB', mem_insert] at hj
            rcases hj with rfl | hj
            · dsimp [jk]; omega
            · exact Nat.lt_succ_of_lt (hTB_lt j hj)
          · exact Finset.insert_subset_iff.mpr ⟨hpool_sub (hused_sub hℓused), hL_sub⟩
          · rw [Finset.card_insert_of_notMem hℓ_not_L, Finset.card_insert_of_notMem hjk_not_TB, hL_card]
          · have hsub_t : tailPairs (k + 1) ⊆ tailPairs k := by
              rw [htail_split]; exact Finset.subset_union_right
            refine Finset.disjoint_union_left.mpr
              ⟨hR_disj.mono_right (Finset.union_subset_union Finset.sdiff_subset hsub_t), ?_⟩
            have h1 : Disjoint (bag \ {ℓ}) pool' :=
              hdisj_ap'.mono_left (Finset.sdiff_subset.trans
                (by rw [hbiUnion']; exact Finset.subset_union_right))
            have h2 : Disjoint (bag \ {ℓ}) (tailPairs (k + 1)) :=
              hdisj_at'.mono_left (Finset.sdiff_subset.trans
                (by rw [hbiUnion']; exact Finset.subset_union_right))
            exact Finset.disjoint_union_right.mpr ⟨h1, h2⟩
          · dsimp only
            rw [hTAdone_eq, hbiUnion']
            have hdone_sub : (Finset.univ.filter (fun j : Fin n => j.val < k ∧ j ∉ TB)).biUnion (mirrorPair hm) ∪ L ⊆
                alloc.biUnion B := by
              rw [← hR_eq]; exact Finset.subset_union_right
            have hbag_disj_done : Disjoint (bag \ {ℓ})
                ((Finset.univ.filter (fun j : Fin n => j.val < k ∧ j ∉ TB)).biUnion (mirrorPair hm) ∪ L) :=
              (hbag_disj_alloc.symm.mono_left Finset.sdiff_subset).mono_right hdone_sub
            have hR_not_ℓ : ℓ ∉ R_prev := fun h =>
              Finset.disjoint_left.mp hR_disj h (Finset.mem_union_left _ (hused_sub hℓused))
            constructor
            · rw [← hR_eq]
              ext g
              simp only [R_prev', L', mem_union, mem_insert, mem_sdiff, mem_singleton]
              by_cases hgl : g = ℓ
              · subst hgl; simp [hbag_mem_ℓ]
              · simp only [hgl, false_or, and_true, not_false_eq_true]
                constructor
                · rintro ((h | h) | (h | h))
                  · exact Or.inl (Or.inl h)
                  · exact Or.inr h
                  · exact Or.inl (Or.inr (Or.inl h))
                  · exact Or.inl (Or.inr (Or.inr h))
                · rintro ((h | (h | h)) | h)
                  · exact Or.inl (Or.inl h)
                  · exact Or.inr (Or.inl h)
                  · exact Or.inr (Or.inr h)
                  · exact Or.inl (Or.inr h)
            · refine Finset.disjoint_left.mpr fun g hg1 hg2 => ?_
              simp only [R_prev', L', mem_union, mem_insert, mem_sdiff, mem_singleton] at hg1 hg2
              rcases hg1 with hgR | ⟨hgbag, hgne⟩
              · rcases hg2 with hgTA | rfl | hgL
                · exact Finset.disjoint_left.mp hR_disj_done hgR (Finset.mem_union_left _ hgTA)
                · exact hR_not_ℓ hgR
                · exact Finset.disjoint_left.mp hR_disj_done hgR (Finset.mem_union_right _ hgL)
              · rcases hg2 with hgTA | rfl | hgL
                · exact Finset.disjoint_left.mp hbag_disj_done (Finset.mem_sdiff.mpr ⟨hgbag, by simpa using hgne⟩)
                    (Finset.mem_union_left _ hgTA)
                · exact hgne rfl
                · exact Finset.disjoint_left.mp hbag_disj_done (Finset.mem_sdiff.mpr ⟨hgbag, by simpa using hgne⟩)
                    (Finset.mem_union_right _ hgL)
          · intro i hi
            have hi' : i ∉ alloc := fun h => hi (Finset.mem_insert_of_mem h)
            have hiU : i ∈ U := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hi'⟩
            refine ⟨fun h => absurd h (Finset.insert_ne_empty _ _), fun _ => ?_⟩
            rw [Finset.sum_union hbag_disj_R, Finset.card_insert_of_notMem hjk_not_TB]
            push_cast
            have hlt_bag : ∑ g ∈ bag \ {ℓ}, v i g < 1 := hℓlt i hiU
            by_cases hTB0 : TB = ∅
            · have hR0 := (hR_val i hi').1 hTB0
              rw [hR0, Finset.sum_empty, hTB0, Finset.card_empty]
              push_cast; linarith
            · have hlt_prev := (hR_val i hi').2 (Finset.nonempty_iff_ne_empty.mpr hTB0)
              linarith
      · -- Round k failed → invoke bag_failure_contradiction!
        exfalso
        rcases hU_nonempty with ⟨i_star, hi_star_U⟩
        have hi_not_alloc : i_star ∉ alloc := (Finset.mem_sdiff.mp hi_star_U).2
        have hjk_not_TB : jk ∉ TB := fun h => by have := hTB_lt jk h; dsimp [jk] at this; omega
        have hTA_split : (Finset.univ.erase jk) \ TB =
            Finset.univ.filter (fun j : Fin n => j.val < k ∧ j ∉ TB) ∪
            Finset.univ.filter (fun j : Fin n => k + 1 ≤ j.val) := by
          ext j
          simp only [mem_sdiff, mem_erase, mem_univ, true_and, and_true, mem_union, mem_filter]
          have hjk_val : jk.val = k := rfl
          constructor
          · rintro ⟨hne, hnotTB⟩
            have hnev : j.val ≠ k := fun h => hne (Fin.ext (h.trans hjk_val.symm))
            by_cases hlt : j.val < k
            · exact Or.inl ⟨hlt, hnotTB⟩
            · exact Or.inr (by omega)
          · rintro (⟨hlt, hnotTB⟩ | hge)
            · exact ⟨fun h => by have := congrArg Fin.val h; omega, hnotTB⟩
            · exact ⟨fun h => by have := congrArg Fin.val h; omega, fun h => by have := hTB_lt j h; omega⟩
        have hS_union : ((Finset.univ.erase jk) \ TB).biUnion (mirrorPair hm) ∪ L =
            ((Finset.univ.filter (fun j : Fin n => j.val < k ∧ j ∉ TB)).biUnion (mirrorPair hm) ∪ L) ∪
            tailPairs (k + 1) := by
          rw [hTA_split, Finset.union_biUnion]
          dsimp only [tailPairs]
          rw [Finset.union_right_comm]
        refine bag_failure_contradiction hn hd h3d hm (v i_star) (hv0 i_star) (hv_anti i_star)
          (P i_star) (hP i_star) jk TB hjk_not_TB L
          (fun g hg => (Finset.mem_filter.mp (hL_sub hg)).2) hL_card R_prev (Ak ∪ pool) ?_ ?_ ?_
          (hR_val i_star hi_not_alloc) (hall_fail i_star hi_star_U)
        · exact hR_disj.mono_right (Finset.union_subset (hAk_sub_tail.trans Finset.subset_union_right)
            Finset.subset_union_left)
        · rw [hS_union]
          have hsub_t : tailPairs (k + 1) ⊆ tailPairs k := by
            rw [htail_split]; exact Finset.subset_union_right
          have h1 : Disjoint R_prev (tailPairs (k + 1)) :=
            hR_disj.mono_right (hsub_t.trans Finset.subset_union_right)
          have hdone_sub : (Finset.univ.filter (fun j : Fin n => j.val < k ∧ j ∉ TB)).biUnion (mirrorPair hm) ∪ L ⊆
              alloc.biUnion B := by rw [← hR_eq]; exact Finset.subset_union_right
          have h2a : Disjoint (Ak ∪ pool) (alloc.biUnion B) :=
            Finset.disjoint_union_left.mpr ⟨(hdisj_at.mono_right hAk_sub_tail).symm, hdisj_ap.symm⟩
          have h2 : Disjoint (Ak ∪ pool)
              ((Finset.univ.filter (fun j : Fin n => j.val < k ∧ j ∉ TB)).biUnion (mirrorPair hm) ∪ L) :=
            h2a.mono_right hdone_sub
          have h3 : Disjoint (Ak ∪ pool) (tailPairs (k + 1)) :=
            Finset.disjoint_union_left.mpr ⟨hdisj_Ak_tail1, hdisj_pt.mono_right hsub_t⟩
          exact Finset.disjoint_union_left.mpr
            ⟨Finset.disjoint_union_right.mpr ⟨hR_disj_done, h1⟩,
             Finset.disjoint_union_right.mpr ⟨h2, h3⟩⟩
        · rw [hS_union, ← hcov, htail_split, ← hR_eq]
          ext g; simp only [mem_union]
          constructor
          · rintro ((h | (h | h)) | (h | h))
            · exact Or.inl (Or.inl (Or.inl h))
            · exact Or.inr (Or.inl h)
            · exact Or.inl (Or.inr h)
            · exact Or.inl (Or.inl (Or.inr h))
            · exact Or.inr (Or.inr h)
          · rintro (((h | h) | h) | (h | h))
            · exact Or.inl (Or.inl h)
            · exact Or.inr (Or.inl h)
            · exact Or.inl (Or.inr (Or.inr h))
            · exact Or.inl (Or.inr (Or.inl h))
            · exact Or.inr (Or.inr h)

/-- **Lemma 4 (Reverse-Paired Bag-Filling on Ordered Instances)**:
For `3d ≥ 4n - 1`, `m ≥ 2n`, and antitone nonnegative valuations `v : Fin n → Fin m → ℝ`
each admitting a `d`-partition with every pile `≥ 1`, there exists a complete partition
`X : Fin m → Fin n` such that `∀ i, 1 ≤ ∑ g ∈ univ.filter (X · = i), v i g`. -/
theorem ordered_bag_filling {n d m : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d)
    (h3d : 4 * n - 1 ≤ 3 * d) (hm : 2 * n ≤ m)
    (v : Fin n → Fin m → ℝ) (hv0 : ∀ i g, 0 ≤ v i g) (hv_anti : ∀ i, Antitone (v i))
    (P : Fin n → Fin m → Fin d)
    (hP : ∀ i r, (1 : ℝ) ≤ ∑ g ∈ Finset.univ.filter (fun g => P i g = r), v i g) :
    ∃ X : Fin m → Fin n,
      ∀ i : Fin n, (1 : ℝ) ≤ ∑ g ∈ Finset.univ.filter (fun g => X g = i), v i g := by
  classical
  -- Final round k = n - 1: assign remaining agent i_last to A_{n-1} ∪ pool!
  rcases ordered_bag_filling_inv hn hd h3d hm v hv0 hv_anti P hP (n - 1) le_rfl with
    ⟨alloc, B, pool, TB, L, R_prev, hcard, hsat, hpair, hpool_sub, hdisj_ap, hdisj_at,
      hdisj_pt, hcov, hTB_lt, hL_sub, hL_card, hR_disj, ⟨hR_eq, hR_disj_done⟩, hR_val⟩
  dsimp only at hdisj_at hdisj_pt hcov hR_disj
  have hU_card : (Finset.univ \ alloc).card = 1 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ alloc), Finset.card_univ, Fintype.card_fin, hcard]
    omega
  rcases Finset.card_eq_one.mp hU_card with ⟨i_last, hi_last_eq⟩
  have hi_last_not : i_last ∉ alloc := by
    have : i_last ∈ Finset.univ \ alloc := by rw [hi_last_eq]; simp
    exact (Finset.mem_sdiff.mp this).2
  let jlast : Fin n := ⟨n - 1, by omega⟩
  have htail_eq : (Finset.univ.filter (fun j : Fin n => n - 1 ≤ j.val)).biUnion (mirrorPair hm) =
      mirrorPair hm jlast := by
    ext g
    simp only [mem_biUnion, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨j, hj, hgj⟩
      have : j = jlast := Fin.ext (by dsimp [jlast]; omega)
      rwa [← this]
    · intro hg; exact ⟨jlast, le_rfl, hg⟩
  rw [htail_eq] at hdisj_at hdisj_pt hcov hR_disj
  let Blast := mirrorPair hm jlast ∪ pool
  have hBlast_disj : Disjoint Blast (alloc.biUnion B) :=
    Finset.disjoint_union_left.mpr ⟨hdisj_at.symm, hdisj_ap.symm⟩
  have hlast_sat : (1 : ℝ) ≤ ∑ g ∈ Blast, v i_last g := by
    by_contra hlt
    push Not at hlt
    have hjlast_not_TB : jlast ∉ TB := fun h => by have := hTB_lt jlast h; dsimp [jlast] at this; omega
    have hTA_eq_done : (Finset.univ.erase jlast) \ TB =
        Finset.univ.filter (fun j : Fin n => j.val < n - 1 ∧ j ∉ TB) := by
      ext j
      simp only [mem_sdiff, mem_erase, mem_univ, true_and, and_true, mem_filter]
      have hjlast_val : jlast.val = n - 1 := rfl
      constructor
      · rintro ⟨hne, hnot⟩
        have hnev : j.val ≠ n - 1 := fun h => hne (Fin.ext (h.trans hjlast_val.symm))
        exact ⟨by omega, hnot⟩
      · rintro ⟨hlt', hnot⟩
        exact ⟨fun h => by have := congrArg Fin.val h; omega, hnot⟩
    refine bag_failure_contradiction hn hd h3d hm (v i_last) (hv0 i_last) (hv_anti i_last)
      (P i_last) (hP i_last) jlast TB hjlast_not_TB L
      (fun g hg => (Finset.mem_filter.mp (hL_sub hg)).2) hL_card R_prev Blast ?_ ?_ ?_
      (hR_val i_last hi_last_not) hlt
    · exact hR_disj.mono_right (Finset.union_subset Finset.subset_union_right Finset.subset_union_left)
    · rw [hTA_eq_done]
      have hdone_sub : (Finset.univ.filter (fun j : Fin n => j.val < n - 1 ∧ j ∉ TB)).biUnion (mirrorPair hm) ∪ L ⊆
          alloc.biUnion B := by rw [← hR_eq]; exact Finset.subset_union_right
      exact Finset.disjoint_union_left.mpr ⟨hR_disj_done, hBlast_disj.mono_right hdone_sub⟩
    · rw [hTA_eq_done, ← hcov, ← hR_eq]; ext g; simp only [Blast, mem_union]; tauto
  -- Convert the complete disjoint bundle cover into a total allocation X : Fin m → Fin n
  let Bfinal : Fin n → Finset (Fin m) := fun i => if i = i_last then Blast else B i
  have hBfinal_cov : ∀ g : Fin m, ∃ i : Fin n, g ∈ Bfinal i := by
    intro g
    have hmem : g ∈ alloc.biUnion B ∪ pool ∪ mirrorPair hm jlast := by rw [hcov]; exact Finset.mem_univ g
    simp only [mem_union, mem_biUnion] at hmem
    rcases hmem with (⟨i, hi, hgi⟩ | hgp) | hgt
    · have hne : i ≠ i_last := fun h => hi_last_not (h ▸ hi)
      exact ⟨i, by simp [Bfinal, hne, hgi]⟩
    · exact ⟨i_last, by simp [Bfinal, Blast, hgp]⟩
    · exact ⟨i_last, by simp [Bfinal, Blast, hgt]⟩
  have hBfinal_disj : ∀ i₁ i₂ : Fin n, i₁ ≠ i₂ → Disjoint (Bfinal i₁) (Bfinal i₂) := by
    intro i₁ i₂ hne
    by_cases h1 : i₁ = i_last
    · subst h1
      have h2 : i₂ ≠ i₁ := hne.symm
      have hi₂_alloc : i₂ ∈ alloc := by
        by_contra hnot
        have : i₂ ∈ Finset.univ \ alloc := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnot⟩
        rw [hi_last_eq, Finset.mem_singleton] at this
        exact h2 this
      simp only [Bfinal, ↓reduceIte, h2]
      exact hBlast_disj.mono_right (Finset.subset_biUnion_of_mem B hi₂_alloc)
    · by_cases h2 : i₂ = i_last
      · subst h2
        have hi₁_alloc : i₁ ∈ alloc := by
          by_contra hnot
          have : i₁ ∈ Finset.univ \ alloc := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnot⟩
          rw [hi_last_eq, Finset.mem_singleton] at this
          exact h1 this
        simp only [Bfinal, h1, ↓reduceIte]
        exact (hBlast_disj.mono_right (Finset.subset_biUnion_of_mem B hi₁_alloc)).symm
      · have hi₁_alloc : i₁ ∈ alloc := by
          by_contra hnot
          have : i₁ ∈ Finset.univ \ alloc := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnot⟩
          rw [hi_last_eq, Finset.mem_singleton] at this
          exact h1 this
        have hi₂_alloc : i₂ ∈ alloc := by
          by_contra hnot
          have : i₂ ∈ Finset.univ \ alloc := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnot⟩
          rw [hi_last_eq, Finset.mem_singleton] at this
          exact h2 this
        simp only [Bfinal, h1, h2, ↓reduceIte]
        exact hpair hi₁_alloc hi₂_alloc hne
  let X : Fin m → Fin n := fun g => Classical.choose (hBfinal_cov g)
  refine ⟨X, fun i => ?_⟩
  have hfiber : Finset.univ.filter (fun g => X g = i) = Bfinal i := by
    ext g
    simp only [mem_filter, mem_univ, true_and]
    have hgX : g ∈ Bfinal (X g) := Classical.choose_spec (hBfinal_cov g)
    constructor
    · intro h; rwa [← h]
    · intro hgi
      by_contra hne
      exact Finset.disjoint_left.mp (hBfinal_disj (X g) i hne) hgX hgi
  rw [hfiber]
  by_cases hi : i = i_last
  · subst hi; simpa [Bfinal] using hlast_sat
  · have hi_alloc : i ∈ alloc := by
      by_contra hnot
      have : i ∈ Finset.univ \ alloc := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnot⟩
      rw [hi_last_eq, Finset.mem_singleton] at this
      exact hi this
    simpa [Bfinal, hi] using hsat i hi_alloc

/-! ## Section 5: Lemma 5 — General Reduction & Main Theorem (`1-out-of-⌈(4n-1)/3⌉` MMS) -/

/-- The exact `1-out-of-d` maximin share of valuation `v` over a finite set of goods `M`:
`MMS_i^d(M) = max_{P : M → Fin d} min_{r : Fin d} ∑_{P(g) = r} v(g)`. -/
def mms {M : Type*} [Fintype M] (v : M → ℝ) (d : ℕ) (hd : 0 < d) : ℝ :=
  letI : DecidableEq M := Classical.decEq M
  Finset.sup' Finset.univ (Finset.univ_nonempty_iff.mpr ⟨fun _ => ⟨0, hd⟩⟩)
    (fun P : M → Fin d =>
      Finset.inf' Finset.univ (Finset.univ_nonempty_iff.mpr ⟨⟨0, hd⟩⟩)
        (fun r : Fin d => ∑ g ∈ Finset.univ.filter (fun g => P g = r), v g))

lemma mms_nonneg {M : Type*} [Fintype M] (v : M → ℝ) (hv0 : ∀ g, 0 ≤ v g)
    (d : ℕ) (hd : 0 < d) : 0 ≤ mms v d hd := by
  let : DecidableEq M := Classical.decEq M
  unfold mms
  refine le_trans ?_ (Finset.le_sup' (f := fun P : M → Fin d =>
    Finset.inf' Finset.univ (Finset.univ_nonempty_iff.mpr ⟨⟨0, hd⟩⟩)
      (fun r : Fin d => ∑ g ∈ Finset.univ.filter (fun g => P g = r), v g))
    (Finset.mem_univ (fun _ => ⟨0, hd⟩)))
  refine Finset.le_inf' _ _ fun r _ => Finset.sum_nonneg fun g _ => hv0 g

lemma exists_mms_partition {M : Type*} [Fintype M] (v : M → ℝ) (d : ℕ) (hd : 0 < d) :
    ∃ P : M → Fin d, ∀ r : Fin d,
      mms v d hd ≤ ∑ g ∈ Finset.univ.filter (fun g => P g = r), v g := by
  let : DecidableEq M := Classical.decEq M
  let f : (M → Fin d) → ℝ := fun P =>
    Finset.inf' Finset.univ (Finset.univ_nonempty_iff.mpr ⟨⟨0, hd⟩⟩)
      (fun r : Fin d => ∑ g ∈ Finset.univ.filter (fun g => P g = r), v g)
  rcases Finset.exists_mem_eq_sup' (s := Finset.univ)
      (Finset.univ_nonempty_iff.mpr ⟨fun _ => ⟨0, hd⟩⟩) f with ⟨P, _, hPeq⟩
  refine ⟨P, fun r => ?_⟩
  change Finset.sup' Finset.univ _ f ≤ _
  rw [hPeq]
  exact Finset.inf'_le _ (Finset.mem_univ r)

/-- Bouveret–Lemaître (2016) Picking-Sequence Reduction:
Given any picking order `c : Fin m → Fin n` on a finite set `M` of size `m` and sorting
bijections `π i : Fin m ≃ M` making `w i ∘ π i` antitone, there exists a bijection
`σ : Fin m ≃ M` such that `w (c k) (π (c k) k) ≤ w (c k) (σ k)` for every `k : Fin m`. -/
lemma bouveret_lemaitre_picking {n m : ℕ} {M : Type*} [Fintype M] [DecidableEq M]
    (hcard : Fintype.card M = m) (w : Fin n → M → ℝ)
    (π : Fin n → Fin m ≃ M) (hanti : ∀ i, Antitone (fun k => w i (π i k)))
    (c : Fin m → Fin n) :
    ∃ σ : Fin m ≃ M, ∀ k : Fin m, w (c k) (π (c k) k) ≤ w (c k) (σ k) := by
  classical
  -- Recursively pick items for indices 0, 1, ..., s - 1
  have hrec : ∀ s ≤ m,
      ∃ (picked : Finset M) (f : ∀ k : Fin m, k.val < s → M),
        picked.card = s ∧
        (∀ k (hk : k.val < s), f k hk ∈ picked) ∧
        (∀ k₁ hk₁ k₂ hk₂, f k₁ hk₁ = f k₂ hk₂ → k₁ = k₂) ∧
        (∀ k (hk : k.val < s), w (c k) (π (c k) k) ≤ w (c k) (f k hk)) := by
    intro s
    induction s with
    | zero =>
      intro _
      exact ⟨∅, fun _ h => absurd h (Nat.not_lt_zero _), rfl,
        fun _ h => absurd h (Nat.not_lt_zero _),
        fun _ h => absurd h (Nat.not_lt_zero _),
        fun _ h => absurd h (Nat.not_lt_zero _)⟩
    | succ s ih =>
      intro hs_le
      rcases ih (by omega) with ⟨picked, f, hpc, hmem, hinj, hval⟩
      let rem : Finset M := Finset.univ \ picked
      have hrem_ne : rem.Nonempty := by
        have hrc : rem.card = m - s := by
          rw [Finset.card_sdiff_of_subset (Finset.subset_univ picked), Finset.card_univ, hcard, hpc]
        exact Finset.card_pos.mp (by omega)
      let ks : Fin m := ⟨s, by omega⟩
      rcases Finset.exists_max_image rem (w (c ks)) hrem_ne with ⟨g_best, hg_rem, hg_max⟩
      have hg_not : g_best ∉ picked := (Finset.mem_sdiff.mp hg_rem).2
      -- Pigeonhole: among {π (c ks) 0, ..., π (c ks) s} (size s + 1), at least one is in rem
      have hg_ge : w (c ks) (π (c ks) ks) ≤ w (c ks) g_best := by
        let pref : Finset (Fin m) := Finset.univ.filter (fun r => r.val ≤ s)
        let prefM : Finset M := pref.image (π (c ks))
        have hpref_card : pref.card = s + 1 := by
          refine Finset.card_eq_of_bijective (fun i hi => ⟨i, by omega⟩) ?_ ?_ ?_
          · intro r hr; exact ⟨r.val, Nat.lt_succ_of_le (Finset.mem_filter.mp hr).2, rfl⟩
          · intro i hi; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.le_of_lt_succ hi⟩
          · intro i j _ _ h; exact congrArg Fin.val h
        have hprefM_card : prefM.card = s + 1 := by
          rw [Finset.card_image_of_injective _ (π (c ks)).injective, hpref_card]
        have hnot_sub : ¬ prefM ⊆ picked := by
          intro hsub
          have := Finset.card_le_card hsub
          omega
        rcases Finset.not_subset.mp hnot_sub with ⟨g₀, hg₀_pref, hg₀_not⟩
        rcases Finset.mem_image.mp hg₀_pref with ⟨r, hr_pref, rfl⟩
        have hr_le : r ≤ ks := (Finset.mem_filter.mp hr_pref).2
        have h1 : w (c ks) (π (c ks) ks) ≤ w (c ks) (π (c ks) r) := hanti (c ks) hr_le
        have h2 : w (c ks) (π (c ks) r) ≤ w (c ks) g_best :=
          hg_max _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hg₀_not⟩)
        linarith
      let f' : ∀ k : Fin m, k.val < s + 1 → M := fun k hk =>
        if hlt : k.val < s then f k hlt else g_best
      refine ⟨insert g_best picked, f', by rw [Finset.card_insert_of_notMem hg_not, hpc], ?_, ?_, ?_⟩
      · intro k hk
        dsimp [f']
        split_ifs with hlt
        · exact Finset.mem_insert_of_mem (hmem k hlt)
        · exact Finset.mem_insert_self _ _
      · intro k₁ hk₁ k₂ hk₂ heq
        dsimp [f'] at heq
        by_cases h1 : k₁.val < s <;> by_cases h2 : k₂.val < s
        · simp only [h1, h2, ↓reduceDIte] at heq
          exact hinj k₁ h1 k₂ h2 heq
        · simp only [h1, h2, ↓reduceDIte] at heq
          exfalso; exact hg_not (heq ▸ hmem k₁ h1)
        · simp only [h1, h2, ↓reduceDIte] at heq
          exfalso; exact hg_not (heq.symm ▸ hmem k₂ h2)
        · exact Fin.ext (by omega)
      · intro k hk
        dsimp [f']
        split_ifs with hlt
        · exact hval k hlt
        · have heq : k = ks := Fin.ext (by dsimp [ks]; omega)
          subst heq
          exact hg_ge
  rcases hrec m le_rfl with ⟨picked, f, _, _, hinj, hval⟩
  let gfn : Fin m → M := fun k => f k k.isLt
  have hginj : Function.Injective gfn := fun k₁ k₂ h => hinj k₁ k₁.isLt k₂ k₂.isLt h
  have hgbij : Function.Bijective gfn :=
    (Fintype.bijective_iff_injective_and_card gfn).mpr ⟨hginj, by rw [Fintype.card_fin, hcard]⟩
  exact ⟨Equiv.ofBijective gfn hgbij, fun k => hval k k.isLt⟩

/-- Helper: every function `w : M → ℝ` on a finite type `M` of cardinality `m` admits a sorting
bijection `π : Fin m ≃ M` such that `w ∘ π` is antitone (non-increasing). -/
lemma exists_antitone_sort {M : Type*} [Fintype M] {m : ℕ} (hcard : Fintype.card M = m)
    (w : M → ℝ) : ∃ π : Fin m ≃ M, Antitone (fun k => w (π k)) := by
  classical
  let e0 : Fin m ≃ M := (Fintype.equivFinOfCardEq hcard).symm
  let p := Tuple.sort (fun k : Fin m => OrderDual.toDual (w (e0 k)))
  refine ⟨p.trans e0, ?_⟩
  intro k₁ k₂ hle
  have hmono := Tuple.monotone_sort (fun k : Fin m => OrderDual.toDual (w (e0 k))) hle
  exact hmono

/-- **Main Theorem (Universal `1-out-of-⌈(4n-1)/3⌉` MMS Existence)**:
For every `n ≥ 1`, `d ≥ 1` with `3 * d ≥ 4 * n - 1`, every finite set of indivisible goods `M`,
and every `n` nonnegative additive valuations `v : Fin n → M → ℝ`, there exists a complete
allocation `A : M → Fin n` giving every agent `i` at least their `1-out-of-d` maximin share
`mms (v i) d hd`. -/
theorem exists_ordinal_mms_allocation {M : Type*} [Fintype M]
    {n d : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d) (h3d : 4 * n - 1 ≤ 3 * d)
    (v : Fin n → M → ℝ) (hv0 : ∀ i g, 0 ≤ v i g) :
    ∃ A : M → Fin n,
      ∀ i : Fin n,
        mms (v i) d (by omega) ≤ ∑ g ∈ Finset.univ.filter (fun g => A g = i), v i g := by
  classical
  have hd0 : 0 < d := by omega
  let τ : Fin n → ℝ := fun i => mms (v i) d hd0
  let Ipos : Finset (Fin n) := Finset.univ.filter (fun i => 0 < τ i)
  by_cases hIpos : Ipos.Nonempty
  · -- Reduce to the n' = |Ipos| ≥ 1 agents with strictly positive MMS
    let n' := Ipos.card
    have hn'1 : 1 ≤ n' := Finset.card_pos.mpr hIpos
    have hn'_le : n' ≤ n := by
      calc n' ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_card (Finset.subset_univ _)
        _ = n := by simp
    have h3d' : 4 * n' - 1 ≤ 3 * d := by omega
    let eI : Fin n' ≃ {i : Fin n // i ∈ Ipos} := (Fintype.equivFinOfCardEq (Fintype.card_coe Ipos)).symm
    let idx : Fin n' → Fin n := fun j => (eI j).1
    have hidx_pos : ∀ j : Fin n', 0 < τ (idx j) := fun j => (Finset.mem_filter.mp (eI j).2).2
    -- Normalize valuations w_j(g) = v_{idx j}(g) / τ_{idx j}, and pad M with dummy zero items to m ≥ 2n'
    let m : ℕ := max (Fintype.card M) (2 * n')
    have hm2n' : 2 * n' ≤ m := le_max_right _ _
    let padN : ℕ := m - Fintype.card M
    let Mpad := M ⊕ Fin padN
    have hMpad_card : Fintype.card Mpad = m := by
      simp only [Mpad, Fintype.card_sum, Fintype.card_fin, padN]
      have : Fintype.card M ≤ m := le_max_left _ _
      omega
    let w : Fin n' → Mpad → ℝ := fun j x =>
      match x with
      | Sum.inl g => v (idx j) g / τ (idx j)
      | Sum.inr _ => 0
    have hw0 : ∀ j x, 0 ≤ w j x := fun j x => by
      cases x with
      | inl g => exact div_nonneg (hv0 (idx j) g) (le_of_lt (hidx_pos j))
      | inr _ => exact le_rfl
    -- Witness d-partitions on Mpad with every pile value ≥ 1
    have hPw : ∀ j : Fin n', ∃ Pj : Mpad → Fin d,
        ∀ r : Fin d, (1 : ℝ) ≤ ∑ x ∈ Finset.univ.filter (fun x => Pj x = r), w j x := by
      intro j
      rcases exists_mms_partition (v (idx j)) d hd0 with ⟨P0, hP0⟩
      let Pj : Mpad → Fin d := fun x =>
        match x with
        | Sum.inl g => P0 g
        | Sum.inr _ => ⟨0, hd0⟩
      refine ⟨Pj, fun r => ?_⟩
      have hpos := hidx_pos j
      have hsum_eq : ∑ x ∈ Finset.univ.filter (fun x => Pj x = r), w j x =
          (∑ g ∈ Finset.univ.filter (fun g => P0 g = r), v (idx j) g) / τ (idx j) := by
        rw [Finset.sum_div]
        have hsplit := Fintype.sum_sum_type (f := fun x : Mpad => if Pj x = r then w j x else 0)
        rw [← Finset.sum_filter, ← Finset.sum_filter, ← Finset.sum_filter] at hsplit
        have hzero : ∑ u ∈ Finset.univ.filter (fun u : Fin padN => Pj (Sum.inr u) = r), w j (Sum.inr u) = 0 := by
          simp [w]
        rw [hzero, add_zero] at hsplit
        simpa only [Pj, w] using hsplit
      rw [hsum_eq, one_le_div hpos]
      exact hP0 r
    -- Sort Mpad for each agent j ∈ Fin n'
    have hsort : ∀ j : Fin n', ∃ πj : Fin m ≃ Mpad, Antitone (fun k => w j (πj k)) :=
      fun j => exists_antitone_sort hMpad_card (w j)
    let π : Fin n' → Fin m ≃ Mpad := fun j => Classical.choose (hsort j)
    have hπ_anti : ∀ j, Antitone (fun k => w j (π j k)) := fun j => Classical.choose_spec (hsort j)
    let vord : Fin n' → Fin m → ℝ := fun j k => w j (π j k)
    have hvord0 : ∀ j k, 0 ≤ vord j k := fun j k => hw0 j (π j k)
    let Pord : Fin n' → Fin m → Fin d := fun j k => (Classical.choose (hPw j)) (π j k)
    have hPord : ∀ j r, (1 : ℝ) ≤ ∑ k ∈ Finset.univ.filter (fun k => Pord j k = r), vord j k := by
      intro j r
      have hspec := Classical.choose_spec (hPw j) r
      let Pj := Classical.choose (hPw j)
      have heq : ∑ k ∈ Finset.univ.filter (fun k => Pord j k = r), vord j k =
          ∑ x ∈ Finset.univ.filter (fun x => Pj x = r), w j x := by
        refine Finset.sum_bij (fun k _ => π j k) ?_ ?_ ?_ ?_
        · intro k hk; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hk).2⟩
        · intro _ _ _ _ h; exact (π j).injective h
        · intro x hx
          refine ⟨(π j).symm x, ?_, (π j).apply_symm_apply x⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [Pord, Pj] using (Finset.mem_filter.mp hx).2⟩
        · intro _ _; rfl
      rw [heq]
      exact hspec
    -- Apply Lemma 4 on the ordered instance!
    rcases ordered_bag_filling hn'1 hd h3d' hm2n' vord hvord0 hπ_anti Pord hPord with ⟨X, hX⟩
    -- Apply Bouveret–Lemaître picking sequence to map back to Mpad
    rcases bouveret_lemaitre_picking hMpad_card w π hπ_anti X with ⟨σ, hσ⟩
    -- Pull back allocation to M (sending dummy items nowhere, mapping j ∈ Fin n' to idx j ∈ Fin n)
    let A : M → Fin n := fun g => idx (X (σ.symm (Sum.inl g)))
    refine ⟨A, fun i => ?_⟩
    by_cases hi : i ∈ Ipos
    · let j : Fin n' := eI.symm ⟨i, hi⟩
      have hidxj : idx j = i := by simp [idx, j]
      have hpos := hidx_pos j
      -- Value on M under w j equals value on Mpad under w j (dummy items have value 0)
      have hMpad_ge : (1 : ℝ) ≤ ∑ g ∈ Finset.univ.filter (fun g : M => A g = i), w j (Sum.inl g) := by
        have hstep1 : (1 : ℝ) ≤ ∑ k ∈ Finset.univ.filter (fun k => X k = j), w j (σ k) :=
          (hX j).trans (Finset.sum_le_sum fun k hk => by
            have hXk : X k = j := (Finset.mem_filter.mp hk).2
            simpa only [vord, hXk] using hσ k)
        have hstep2 : ∑ k ∈ Finset.univ.filter (fun k => X k = j), w j (σ k) =
            ∑ x ∈ Finset.univ.filter (fun x : Mpad => X (σ.symm x) = j), w j x := by
          refine Finset.sum_bij (fun k _ => σ k) ?_ ?_ ?_ ?_
          · intro k hk
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using (Finset.mem_filter.mp hk).2⟩
          · intro _ _ _ _ h; exact σ.injective h
          · intro x hx
            exact ⟨σ.symm x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩,
              σ.apply_symm_apply x⟩
          · intro _ _; rfl
        have hstep3 : ∑ x ∈ Finset.univ.filter (fun x : Mpad => X (σ.symm x) = j), w j x =
            ∑ g ∈ Finset.univ.filter (fun g : M => A g = i), w j (Sum.inl g) := by
          have hsplit := Fintype.sum_sum_type (f := fun x : Mpad =>
            if X (σ.symm x) = j then w j x else 0)
          rw [← Finset.sum_filter] at hsplit
          have hzero : ∑ u : Fin padN, (if X (σ.symm (Sum.inr u)) = j then w j (Sum.inr u) else 0) = 0 := by
            simp [w]
          rw [hzero, add_zero, ← Finset.sum_filter] at hsplit
          rw [hsplit]
          refine Finset.sum_congr ?_ (fun _ _ => rfl)
          ext g
          simp only [A, mem_filter, mem_univ, true_and]
          constructor
          · intro h; rw [h, hidxj]
          · intro h
            have heq : idx (X (σ.symm (Sum.inl g))) = idx j := by rwa [hidxj]
            have : eI (X (σ.symm (Sum.inl g))) = eI j := Subtype.ext heq
            exact eI.injective this
        linarith
      have hmul : ∑ g ∈ Finset.univ.filter (fun g : M => A g = i), w j (Sum.inl g) =
          (∑ g ∈ Finset.univ.filter (fun g : M => A g = i), v i g) / τ i := by
        rw [Finset.sum_div]
        exact Finset.sum_congr rfl fun g _ => by simp [w, hidxj]
      rw [hmul, one_le_div (by rwa [← hidxj])] at hMpad_ge
      exact hMpad_ge
    · -- Zero-MMS agent: mms (v i) d hd0 ≤ 0 ≤ sum of nonnegative values
      have hle0 : τ i ≤ 0 := by
        by_contra hgt; push Not at hgt
        exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩)
      exact hle0.trans (Finset.sum_nonneg fun g _ => hv0 i g)
  · -- Every agent has MMS = 0: assign all goods to agent 0
    rw [Finset.not_nonempty_iff_eq_empty] at hIpos
    refine ⟨fun _ => ⟨0, by omega⟩, fun i => ?_⟩
    have hle0 : τ i ≤ 0 := by
      by_contra hgt; push Not at hgt
      have hmem : i ∈ Ipos := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩
      rw [hIpos] at hmem
      exact Finset.notMem_empty i hmem
    exact hle0.trans (Finset.sum_nonneg fun g _ => hv0 i g)

/-! ## Section 6: Explicit Corollaries (SOTA Improvements & Classical Milestones) -/

/-- **Ceiling Form**: `d ≥ (4n + 1) / 3` (i.e. `d ≥ ⌈(4n - 1)/3⌉`) always guarantees a complete
`1-out-of-d` MMS allocation for all `n ≥ 1` agents. -/
theorem exists_ordinal_mms_ceil {M : Type*} [Fintype M]
    {n d : ℕ} (hn : 1 ≤ n) (hd_ceil : (4 * n + 1) / 3 ≤ d)
    (v : Fin n → M → ℝ) (hv0 : ∀ i g, 0 ≤ v i g) :
    ∃ A : M → Fin n,
      ∀ i : Fin n,
        mms (v i) d (by omega) ≤ ∑ g ∈ Finset.univ.filter (fun g => A g = i), v i g :=
  exists_ordinal_mms_allocation hn (by omega) (by omega) v hv0

/-- **HSSH (2021) as an immediate corollary**: `n = 3` agents admit a `1-out-of-4` MMS allocation. -/
theorem mms_3_agents_out_of_4 {M : Type*} [Fintype M]
    (v : Fin 3 → M → ℝ) (hv0 : ∀ i g, 0 ≤ v i g) :
    ∃ A : M → Fin 3,
      ∀ i : Fin 3, mms (v i) 4 (by omega) ≤ ∑ g ∈ Finset.univ.filter (fun g => A g = i), v i g :=
  exists_ordinal_mms_allocation (by omega) (by omega) (by omega) v hv0

/-- **Schwerdtfeger (July 2026) zero-reduction corollary**: `n = 4` agents admit a `1-out-of-5` MMS allocation. -/
theorem mms_4_agents_out_of_5 {M : Type*} [Fintype M]
    (v : Fin 4 → M → ℝ) (hv0 : ∀ i g, 0 ≤ v i g) :
    ∃ A : M → Fin 4,
      ∀ i : Fin 4, mms (v i) 5 (by omega) ≤ ∑ g ∈ Finset.univ.filter (fun g => A g = i), v i g :=
  exists_ordinal_mms_allocation (by omega) (by omega) (by omega) v hv0

/-- **First strict SOTA improvement (`n = 7 → d = 9`, beating `min(10, 12) = 10`)**. -/
theorem mms_7_agents_out_of_9 {M : Type*} [Fintype M]
    (v : Fin 7 → M → ℝ) (hv0 : ∀ i g, 0 ≤ v i g) :
    ∃ A : M → Fin 7,
      ∀ i : Fin 7, mms (v i) 9 (by omega) ≤ ∑ g ∈ Finset.univ.filter (fun g => A g = i), v i g :=
  exists_ordinal_mms_allocation (by omega) (by omega) (by omega) v hv0

/-- **Strict SOTA improvement (`n = 8 → d = 11`, beating `min(12, 12) = 12`)**. -/
theorem mms_8_agents_out_of_11 {M : Type*} [Fintype M]
    (v : Fin 8 → M → ℝ) (hv0 : ∀ i g, 0 ≤ v i g) :
    ∃ A : M → Fin 8,
      ∀ i : Fin 8, mms (v i) 11 (by omega) ≤ ∑ g ∈ Finset.univ.filter (fun g => A g = i), v i g :=
  exists_ordinal_mms_allocation (by omega) (by omega) (by omega) v hv0

/-- **Strict SOTA improvement (`n = 10 → d = 13`, beating `min(15, 16) = 15`)**. -/
theorem mms_10_agents_out_of_13 {M : Type*} [Fintype M]
    (v : Fin 10 → M → ℝ) (hv0 : ∀ i g, 0 ≤ v i g) :
    ∃ A : M → Fin 10,
      ∀ i : Fin 10, mms (v i) 13 (by omega) ≤ ∑ g ∈ Finset.univ.filter (fun g => A g = i), v i g :=
  exists_ordinal_mms_allocation (by omega) (by omega) (by omega) v hv0

end OrdinalMMS4n1

end
