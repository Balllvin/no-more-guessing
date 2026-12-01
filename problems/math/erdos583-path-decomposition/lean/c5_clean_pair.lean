import C6EvenExt
import C1SeriesInline
import C3Deg2Inline

/-!
# Erdős Problem 583 — `HasCleanPair ⇒ PTreeStrong ⇒ PTree` & Series Lift (`C5CleanPair`)

A clean decomposition `IsCleanDecomp B L` has `endCount L v = 1` at every odd-degree vertex
and `endCount L v ∈ {0, 2}` at every even-degree vertex. Its even support is
`evenSupport B L = {v : Even (B.degree v) ∧ endCount L v = 2}`.

`HasCleanPair B` asks for two clean decompositions `L₁, L₂` with **disjoint** even supports.
This completely eliminates the `(y, t)` quantifier from `PTree`:

1. `hasCleanPair_implies_pTreeStrong`: Any graph `B` where every even-degree vertex has at least
   one neighbor (in particular any 2-connected graph or connected graph on `≥ 2` vertices) with
   `HasCleanPair B` satisfies **`PTreeStrong B`** (`Φ ≤ n - 1 ∧ Ψ ≤ n`, 1 full unit of slack!)
   and hence **`PTree B`**.
2. `hasCleanPair_series_lift`: Suppressing a degree-2 vertex `w` with non-adjacent neighbors
   `a, b` lifts `HasCleanPair` unconditionally for ALL orders (even AND odd) and ALL `Δ`,
   with zero `y = w` or `t ≡ 0` obstruction!
3. Immediate unconditional instances: `hasCleanPair_of_all_odd` (`g = 0`),
   `hasCleanPair_of_one_even` (`g = 1`), `hasCleanPair_of_two_even` (`g = 2`),
   and `hasCleanPair_of_cycle_ge_four` (`C_k`, `k ≥ 4`).
-/

open SimpleGraph
open Erdos583.C5BlockReduction
open Erdos583.C5BlockExt
open Erdos583.C6AllOdd
open Erdos583.C1SeriesInline
open Erdos583.C3Deg2Inline

namespace Erdos583.C5CleanPair

/-- Strengthened `PTree` invariant with 1 full unit of slack in `Ψ` (`Ψ ≤ n` instead of `n + 1`). -/
def PTreeStrong {W : Type*} [Fintype W] [DecidableEq W] (B : SimpleGraph W) : Prop :=
  ∀ (y : W) (t : W → ℕ), (∀ v : W, v ≠ y → t v ≤ 2) →
    ∃ L : List (PathPiece B),
      IsPathListDecomp B L ∧
      (∑ v ∈ Finset.univ.erase y, Nat.dist (endCount L v) (t v)) + 1 ≤ Fintype.card W ∧
      endCount L y + ∑ v ∈ Finset.univ.erase y, Nat.dist (endCount L v) (t v) ≤ Fintype.card W

lemma pTreeStrong_implies_pTree {W : Type*} [Fintype W] [DecidableEq W] {B : SimpleGraph W}
    (h : PTreeStrong B) : PTree B := by
  intro y t ht
  obtain ⟨L, hL, hΦ, hΨ⟩ := h y t ht
  exact ⟨L, hL, hΦ, le_trans hΨ (Nat.le_succ _)⟩

/-- A path-list decomposition `L` of `B` is **clean** if every odd-degree vertex has
`endCount L v = 1` and every even-degree vertex has `endCount L v ∈ {0, 2}`. -/
def IsCleanDecomp {W : Type*} [Fintype W] [DecidableEq W]
    (B : SimpleGraph W) [DecidableRel B.Adj] (L : List (PathPiece B)) : Prop :=
  IsPathListDecomp B L ∧
  (∀ v : W, Odd (B.degree v) → endCount L v = 1) ∧
  (∀ v : W, Even (B.degree v) → endCount L v = 0 ∨ endCount L v = 2)

/-- The **even support** of a decomposition `L`: the even-degree vertices where `endCount L v = 2`. -/
def evenSupport {W : Type*} [Fintype W] [DecidableEq W]
    (B : SimpleGraph W) [DecidableRel B.Adj] (L : List (PathPiece B)) : Finset W :=
  Finset.univ.filter (fun v : W => Even (B.degree v) ∧ endCount L v = 2)

/-- `HasCleanPair B` asserts the existence of two clean decompositions of `B` with disjoint
even supports. -/
def HasCleanPair {W : Type*} [Fintype W] [DecidableEq W]
    (B : SimpleGraph W) [DecidableRel B.Adj] : Prop :=
  ∃ L₁ L₂ : List (PathPiece B),
    IsCleanDecomp B L₁ ∧ IsCleanDecomp B L₂ ∧
    Disjoint (evenSupport B L₁) (evenSupport B L₂)

lemma mem_evenSupport {W : Type*} [Fintype W] [DecidableEq W]
    {B : SimpleGraph W} [DecidableRel B.Adj] {L : List (PathPiece B)} {v : W} :
    v ∈ evenSupport B L ↔ Even (B.degree v) ∧ endCount L v = 2 := by
  simp [evenSupport]

/-- Repeatedly split a decomposition internally at every vertex in a finset `A` where
`endCount L w = 0` and `w` has at least one incident edge. -/
lemma split_at_finset {W : Type*} [DecidableEq W] {B : SimpleGraph W}
    (A : Finset W) {L : List (PathPiece B)} (hL : IsPathListDecomp B L)
    (hA_adj : ∀ w ∈ A, ∃ u : W, B.Adj w u)
    (hA_zero : ∀ w ∈ A, endCount L w = 0) :
    ∃ L' : List (PathPiece B),
      IsPathListDecomp B L' ∧
      (∀ w ∈ A, endCount L' w = 2) ∧
      (∀ v : W, v ∉ A → endCount L' v = endCount L v) := by
  induction A using Finset.induction_on generalizing L with
  | empty =>
    exact ⟨L, hL, by simp, fun _ _ => rfl⟩
  | insert a s has ih =>
    obtain ⟨u, hau⟩ := hA_adj a (Finset.mem_insert_self a s)
    have ha0 : endCount L a = 0 := hA_zero a (Finset.mem_insert_self a s)
    obtain ⟨L₁, hL₁, hL₁a, hL₁ne⟩ := exists_split_at_internal hL hau ha0
    have hs_adj : ∀ w ∈ s, ∃ x : W, B.Adj w x :=
      fun w hw => hA_adj w (Finset.mem_insert_of_mem hw)
    have hs_zero : ∀ w ∈ s, endCount L₁ w = 0 := by
      intro w hw
      have hwa : w ≠ a := fun h => has (h ▸ hw)
      rw [hL₁ne w hwa]
      exact hA_zero w (Finset.mem_insert_of_mem hw)
    obtain ⟨L₂, hL₂, hL₂s, hL₂ne⟩ := ih hL₁ hs_adj hs_zero
    refine ⟨L₂, hL₂, ?_, ?_⟩
    · intro w hw
      rcases Finset.mem_insert.mp hw with rfl | hws
      · rw [hL₂ne w has, hL₁a]
      · exact hL₂s w hws
    · intro v hv
      have hva : v ≠ a := fun h => hv (h ▸ Finset.mem_insert_self a s)
      have hvs : v ∉ s := fun h => hv (Finset.mem_insert_of_mem h)
      rw [hL₂ne v hvs, hL₁ne v hva]

/-- Core helper: given a clean decomposition `L₀` of `B`, a root `y`, and a demand `t` with
`∀ v ≠ y, t v ≤ 2`, splitting internally at `A = {v ≠ y : Even (deg v) ∧ t v = 2 ∧ v ∉ S}`
yields `Φ + |B₀| ≤ (n - 1) + 2 * |B₀ ∩ S|` while preserving `endCount y`. -/
private lemma clean_split_bound {W : Type*} [Fintype W] [DecidableEq W]
    {B : SimpleGraph W} [DecidableRel B.Adj]
    (hpos_ev : ∀ v : W, Even (B.degree v) → ∃ u : W, B.Adj v u)
    {L₀ : List (PathPiece B)} (hclean : IsCleanDecomp B L₀)
    (y : W) (t : W → ℕ) (ht : ∀ v : W, v ≠ y → t v ≤ 2) :
    ∃ L : List (PathPiece B),
      IsPathListDecomp B L ∧
      endCount L y = endCount L₀ y ∧
      (∑ v ∈ Finset.univ.erase y, Nat.dist (endCount L v) (t v)) +
        ((Finset.univ.erase y).filter (fun v : W => Even (B.degree v) ∧ t v = 0)).card ≤
        (Finset.univ.erase y).card +
          2 * (((Finset.univ.erase y).filter (fun v : W => Even (B.degree v) ∧ t v = 0)) ∩
            evenSupport B L₀).card := by
  let B₀ := (Finset.univ.erase y).filter (fun v : W => Even (B.degree v) ∧ t v = 0)
  let S := evenSupport B L₀
  let A := (Finset.univ.erase y).filter (fun v : W => Even (B.degree v) ∧ t v = 2 ∧ v ∉ S)
  have hA_adj : ∀ w ∈ A, ∃ u : W, B.Adj w u := fun w hw =>
    hpos_ev w (Finset.mem_filter.mp hw).2.1
  have hA_zero : ∀ w ∈ A, endCount L₀ w = 0 := by
    intro w hw
    have hw' := (Finset.mem_filter.mp hw).2
    rcases hclean.2.2 w hw'.1 with h0 | h2
    · exact h0
    · exact absurd (mem_evenSupport.mpr ⟨hw'.1, h2⟩) hw'.2.2
  obtain ⟨L, hL, hLA, hLnotA⟩ := split_at_finset A hclean.1 hA_adj hA_zero
  have hy_notA : y ∉ A := by simp [A]
  refine ⟨L, hL, hLnotA y hy_notA, ?_⟩
  have hpt : ∀ v ∈ Finset.univ.erase y,
      Nat.dist (endCount L v) (t v) + (if v ∈ B₀ then 1 else 0) ≤
        1 + (if v ∈ B₀ ∩ S then 2 else 0) := by
    intro v hv
    have hvy : v ≠ y := (Finset.mem_erase.mp hv).1
    have htv : t v ≤ 2 := ht v hvy
    by_cases hev : Even (B.degree v)
    · have htv_cases : t v = 0 ∨ t v = 1 ∨ t v = 2 := by omega
      rcases htv_cases with ht0 | ht1 | ht2
      · have hvB0 : v ∈ B₀ := Finset.mem_filter.mpr ⟨hv, hev, ht0⟩
        have hv_notA : v ∉ A := by simp [A, ht0]
        rw [hLnotA v hv_notA, ht0]
        by_cases hvS : v ∈ S
        · have hvBS : v ∈ B₀ ∩ S := Finset.mem_inter.mpr ⟨hvB0, hvS⟩
          have he2 : endCount L₀ v = 2 := (mem_evenSupport.mp hvS).2
          simp [hvB0, hvBS, he2, Nat.dist]
        · have hvBS : v ∉ B₀ ∩ S := fun h => hvS (Finset.mem_inter.mp h).2
          have he0 : endCount L₀ v = 0 := by
            rcases hclean.2.2 v hev with h0 | h2
            · exact h0
            · exact absurd (mem_evenSupport.mpr ⟨hev, h2⟩) hvS
          simp [hvB0, hvBS, he0, Nat.dist]
      · have hvB0 : v ∉ B₀ := by simp [B₀, ht1]
        have hvBS : v ∉ B₀ ∩ S := fun h => hvB0 (Finset.mem_inter.mp h).1
        have hv_notA : v ∉ A := by simp [A, ht1]
        rw [hLnotA v hv_notA, ht1]
        rcases hclean.2.2 v hev with h0 | h2
        · simp [hvB0, hvBS, h0, Nat.dist]
        · simp [hvB0, hvBS, h2, Nat.dist]
      · have hvB0 : v ∉ B₀ := by simp [B₀, ht2]
        have hvBS : v ∉ B₀ ∩ S := fun h => hvB0 (Finset.mem_inter.mp h).1
        have he2 : endCount L v = 2 := by
          by_cases hvS : v ∈ S
          · have hv_notA : v ∉ A := by simp [A, hvS]
            rw [hLnotA v hv_notA]
            exact (mem_evenSupport.mp hvS).2
          · exact hLA v (Finset.mem_filter.mpr ⟨hv, hev, ht2, hvS⟩)
        simp [hvB0, hvBS, he2, ht2, Nat.dist]
    · have hodd : Odd (B.degree v) := Nat.not_even_iff_odd.mp hev
      have hvB0 : v ∉ B₀ := by simp [B₀, hev]
      have hvBS : v ∉ B₀ ∩ S := fun h => hvB0 (Finset.mem_inter.mp h).1
      have hv_notA : v ∉ A := by simp [A, hev]
      rw [hLnotA v hv_notA, hclean.2.1 v hodd]
      simp only [hvB0, hvBS, ↓reduceIte, add_zero]
      unfold Nat.dist; omega
  have hsum := Finset.sum_le_sum hpt
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one] at hsum
  have hB0_sub : B₀ ⊆ Finset.univ.erase y := Finset.filter_subset _ _
  have hBS_sub : B₀ ∩ S ⊆ Finset.univ.erase y :=
    Finset.Subset.trans Finset.inter_subset_left hB0_sub
  have hsum_B0 : (∑ v ∈ Finset.univ.erase y, if v ∈ B₀ then (1 : ℕ) else 0) = B₀.card := by
    rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr hB0_sub, Finset.sum_const,
      smul_eq_mul, mul_one]
  have hsum_BS : (∑ v ∈ Finset.univ.erase y, if v ∈ B₀ ∩ S then (2 : ℕ) else 0) =
      2 * (B₀ ∩ S).card := by
    rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr hBS_sub, Finset.sum_const,
      smul_eq_mul, mul_comm]
  rw [hsum_B0, hsum_BS] at hsum
  exact hsum

/-- **Main Theorem (`HasCleanPair ⇒ PTreeStrong`):**
Any graph `B` where every even-degree vertex has at least one neighbor (in particular, any
2-connected graph or any connected graph on `≥ 2` vertices) with two disjoint-support clean
decompositions satisfies `PTreeStrong B` (`Φ ≤ n - 1 ∧ Ψ ≤ n`)! -/
theorem hasCleanPair_implies_pTreeStrong {W : Type*} [Fintype W] [DecidableEq W]
    {B : SimpleGraph W} [DecidableRel B.Adj]
    (hpos_ev : ∀ v : W, Even (B.degree v) → ∃ u : W, B.Adj v u)
    (hcp : HasCleanPair B) : PTreeStrong B := by
  obtain ⟨L₁, L₂, h1, h2, hdisj⟩ := hcp
  intro y t ht
  set B₀ := (Finset.univ.erase y).filter (fun v : W => Even (B.degree v) ∧ t v = 0) with hB0_def
  have herase : (Finset.univ.erase y).card + 1 = Fintype.card W := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ y), Finset.card_univ]
    have hpos : 0 < Fintype.card W := Fintype.card_pos_iff.mpr ⟨y⟩
    omega
  have hdisj_B0 : Disjoint (B₀ ∩ evenSupport B L₁) (B₀ ∩ evenSupport B L₂) :=
    hdisj.mono Finset.inter_subset_right Finset.inter_subset_right
  have hsum_le : (B₀ ∩ evenSupport B L₁).card + (B₀ ∩ evenSupport B L₂).card ≤ B₀.card := by
    rw [← Finset.card_union_of_disjoint hdisj_B0]
    exact Finset.card_le_card (Finset.union_subset Finset.inter_subset_left Finset.inter_subset_left)
  have hey_le2 : ∀ {L : List (PathPiece B)}, IsCleanDecomp B L → endCount L y ≤ 2 := by
    intro L hc
    by_cases hev : Even (B.degree y)
    · rcases hc.2.2 y hev with h0 | h2 <;> omega
    · rw [hc.2.1 y (Nat.not_even_iff_odd.mp hev)]; omega
  have hey_le1_of_not_mem : ∀ {L : List (PathPiece B)}, IsCleanDecomp B L →
      y ∉ evenSupport B L → endCount L y ≤ 1 := by
    intro L hc hyS
    by_cases hev : Even (B.degree y)
    · rcases hc.2.2 y hev with h0 | h2
      · omega
      · exact absurd (mem_evenSupport.mpr ⟨hev, h2⟩) hyS
    · rw [hc.2.1 y (Nat.not_even_iff_odd.mp hev)]
  by_cases hlt1 : 2 * (B₀ ∩ evenSupport B L₁).card < B₀.card
  · obtain ⟨L, hL, hLy, hbound⟩ := clean_split_bound hpos_ev h1 y t ht
    rw [← hB0_def] at hbound
    have hLy2 : endCount L y ≤ 2 := hLy ▸ hey_le2 h1
    exact ⟨L, hL, by omega, by omega⟩
  · by_cases hlt2 : 2 * (B₀ ∩ evenSupport B L₂).card < B₀.card
    · obtain ⟨L, hL, hLy, hbound⟩ := clean_split_bound hpos_ev h2 y t ht
      rw [← hB0_def] at hbound
      have hLy2 : endCount L y ≤ 2 := hLy ▸ hey_le2 h2
      exact ⟨L, hL, by omega, by omega⟩
    · have hle1 : 2 * (B₀ ∩ evenSupport B L₁).card ≤ B₀.card := by omega
      have hle2 : 2 * (B₀ ∩ evenSupport B L₂).card ≤ B₀.card := by omega
      by_cases hy1 : y ∉ evenSupport B L₁
      · obtain ⟨L, hL, hLy, hbound⟩ := clean_split_bound hpos_ev h1 y t ht
        rw [← hB0_def] at hbound
        have hLy1 : endCount L y ≤ 1 := hLy ▸ hey_le1_of_not_mem h1 hy1
        exact ⟨L, hL, by omega, by omega⟩
      · push Not at hy1
        have hy2 : y ∉ evenSupport B L₂ := Finset.disjoint_left.mp hdisj hy1
        obtain ⟨L, hL, hLy, hbound⟩ := clean_split_bound hpos_ev h2 y t ht
        rw [← hB0_def] at hbound
        have hLy1 : endCount L y ≤ 1 := hLy ▸ hey_le1_of_not_mem h2 hy2
        exact ⟨L, hL, by omega, by omega⟩

/-- Corollary: `HasCleanPair B` implies `PTree B`. -/
theorem hasCleanPair_implies_pTree {W : Type*} [Fintype W] [DecidableEq W]
    {B : SimpleGraph W} [DecidableRel B.Adj]
    (hpos_ev : ∀ v : W, Even (B.degree v) → ∃ u : W, B.Adj v u)
    (hcp : HasCleanPair B) : PTree B :=
  pTreeStrong_implies_pTree (hasCleanPair_implies_pTreeStrong hpos_ev hcp)

/-- Corollary for 2-connected graphs: `HasCleanPair B → PTree B`. -/
theorem hasCleanPair_implies_pTree_of_twoConnected {W : Type*} [Fintype W] [DecidableEq W]
    {B : SimpleGraph W} [DecidableRel B.Adj]
    (h2c : IsTwoConnected B) (hcp : HasCleanPair B) : PTree B := by
  refine hasCleanPair_implies_pTree (fun v _ => ?_) hcp
  have hcard : 2 ≤ Fintype.card W := by have := h2c.1; omega
  obtain ⟨u, huv⟩ := Fintype.exists_ne_of_one_lt_card hcard v
  obtain ⟨p⟩ := h2c.2.1 v u
  cases p with
  | nil => exact absurd rfl huv
  | @cons _ w _ hvw _ => exact ⟨w, hvw⟩

/-- `HasCleanPair` is invariant under graph isomorphism. -/
theorem hasCleanPair_of_iso {W₁ W₂ : Type*} [Fintype W₁] [Fintype W₂]
    [DecidableEq W₁] [DecidableEq W₂]
    {B₁ : SimpleGraph W₁} {B₂ : SimpleGraph W₂}
    [DecidableRel B₁.Adj] [DecidableRel B₂.Adj]
    (e : B₁ ≃g B₂) (hcp : HasCleanPair B₁) : HasCleanPair B₂ := by
  obtain ⟨L₁, L₂, h1, h2, hdisj⟩ := hcp
  have hdeg : ∀ v : W₂, B₂.degree v = B₁.degree (e.symm v) := fun v =>
    (e.symm.degree_eq v).symm
  have map_clean : ∀ {L : List (PathPiece B₁)}, IsCleanDecomp B₁ L →
      IsCleanDecomp B₂ (L.map (PathPiece.map e.toHom e.injective)) ∧
      ∀ v : W₂, endCount (L.map (PathPiece.map e.toHom e.injective)) v = endCount L (e.symm v) := by
    intro L hc
    have hend : ∀ v : W₂,
        endCount (L.map (PathPiece.map e.toHom e.injective)) v = endCount L (e.symm v) := by
      intro v
      have h := endCount_map_apply e.toHom e.injective L (e.symm v)
      simpa using h
    refine ⟨⟨⟨hc.1.1.map _ _, ?_⟩, ?_, ?_⟩, hend⟩
    · rw [edgeUnion_map, hc.1.2]
      ext s
      simp only [Set.mem_image]
      constructor
      · rintro ⟨t, ht, rfl⟩
        induction t using Sym2.ind with
        | _ u v =>
          rw [Sym2.map_mk]
          exact e.map_rel_iff.mpr ht
      · intro hs
        induction s using Sym2.ind with
        | _ u v =>
          refine ⟨s(e.symm u, e.symm v), e.symm.map_rel_iff.mpr hs, ?_⟩
          simp
    · intro v hodd
      rw [hend v]
      exact hc.2.1 (e.symm v) (by rw [← hdeg v]; exact hodd)
    · intro v hev
      rw [hend v]
      exact hc.2.2 (e.symm v) (by rw [← hdeg v]; exact hev)
  obtain ⟨hc1', hend1⟩ := map_clean h1
  obtain ⟨hc2', hend2⟩ := map_clean h2
  refine ⟨L₁.map (PathPiece.map e.toHom e.injective),
    L₂.map (PathPiece.map e.toHom e.injective), hc1', hc2', ?_⟩
  rw [Finset.disjoint_left]
  intro v hv1 hv2
  rw [mem_evenSupport] at hv1 hv2
  have h1m : e.symm v ∈ evenSupport B₁ L₁ :=
    mem_evenSupport.mpr ⟨by rw [← hdeg v]; exact hv1.1, by rw [← hend1 v]; exact hv1.2⟩
  have h2m : e.symm v ∈ evenSupport B₁ L₂ :=
    mem_evenSupport.mpr ⟨by rw [← hdeg v]; exact hv2.1, by rw [← hend2 v]; exact hv2.2⟩
  exact Finset.disjoint_left.mp hdisj h1m h2m

/- ### Degree-2 Series Contraction Preserves Degrees and Lifts `HasCleanPair` Unconditionally -/

/-- Suppressing a degree-2 vertex `w` with non-adjacent neighbors `a ≠ b` preserves the exact
degree of every remaining vertex `x ≠ w`! -/
lemma degree_contractDeg2 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {w a b : V} {haw : a ≠ w} {hbw : b ≠ w} {hab : a ≠ b}
    (hwa : G.Adj w a) (hwb : G.Adj w b) (hnab : ¬G.Adj a b)
    (hdeg2 : ∀ z : V, G.Adj w z → z = a ∨ z = b)
    [DecidableRel (contractDeg2 G w a b haw hbw hab).Adj]
    (x : {z : V // z ≠ w}) :
    (contractDeg2 G w a b haw hbw hab).degree x = G.degree x.val := by
  let G' := contractDeg2 G w a b haw hbw hab
  have hcard : ∀ s : Finset {z : V // z ≠ w},
      s.card = (s.image Subtype.val).card := fun s =>
    (Finset.card_image_of_injective s Subtype.val_injective).symm
  rw [← G'.card_neighborFinset_eq_degree, ← G.card_neighborFinset_eq_degree, hcard]
  by_cases hxa : x.val = a
  · have himg : (G'.neighborFinset x).image Subtype.val =
        insert b ((G.neighborFinset a).erase w) := by
      ext z
      simp only [Finset.mem_image, mem_neighborFinset, Finset.mem_insert, Finset.mem_erase]
      constructor
      · rintro ⟨⟨z', hz'w⟩, hadj, rfl⟩
        rcases hadj with hG | hsym
        · rw [hxa] at hG; exact Or.inr ⟨hz'w, hG⟩
        · simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk, Subtype.mk.injEq] at hsym
          rcases hsym with ⟨_, rfl⟩ | ⟨h1, _⟩
          · exact Or.inl rfl
          · exact absurd (hxa.symm.trans (congrArg Subtype.val h1)) hab
      · rintro (hz | ⟨hzw, haz⟩)
        · refine ⟨⟨b, hbw⟩, Or.inr ?_, hz.symm⟩
          have hx_eq : x = ⟨a, haw⟩ := Subtype.ext hxa
          rw [hx_eq]
        · refine ⟨⟨z, hzw⟩, Or.inl ?_, rfl⟩
          rwa [hxa]
    have hb_not : b ∉ (G.neighborFinset a).erase w := by
      simp [mem_neighborFinset, hnab]
    have hw_in : w ∈ G.neighborFinset a := by
      simp [mem_neighborFinset, hwa.symm]
    rw [himg, Finset.card_insert_of_notMem hb_not, Finset.card_erase_of_mem hw_in, hxa]
    have hpos : 0 < (G.neighborFinset a).card := Finset.card_pos.mpr ⟨w, hw_in⟩
    omega
  · by_cases hxb : x.val = b
    · have himg : (G'.neighborFinset x).image Subtype.val =
          insert a ((G.neighborFinset b).erase w) := by
        ext z
        simp only [Finset.mem_image, mem_neighborFinset, Finset.mem_insert, Finset.mem_erase]
        constructor
        · rintro ⟨⟨z', hz'w⟩, hadj, rfl⟩
          rcases hadj with hG | hsym
          · rw [hxb] at hG; exact Or.inr ⟨hz'w, hG⟩
          · simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk, Subtype.mk.injEq] at hsym
            rcases hsym with ⟨h1, _⟩ | ⟨_, rfl⟩
            · exact absurd ((congrArg Subtype.val h1).symm.trans hxb) hab
            · exact Or.inl rfl
        · rintro (hz | ⟨hzw, hbz⟩)
          · refine ⟨⟨a, haw⟩, Or.inr ?_, hz.symm⟩
            have hx_eq : x = ⟨b, hbw⟩ := Subtype.ext hxb
            rw [hx_eq, Sym2.eq_swap]
          · refine ⟨⟨z, hzw⟩, Or.inl ?_, rfl⟩
            rwa [hxb]
      have ha_not : a ∉ (G.neighborFinset b).erase w := by
        intro hm
        exact hnab ((mem_neighborFinset _ _ _).mp (Finset.mem_of_mem_erase hm)).symm
      have hw_in : w ∈ G.neighborFinset b := by
        simp [mem_neighborFinset, hwb.symm]
      rw [himg, Finset.card_insert_of_notMem ha_not, Finset.card_erase_of_mem hw_in, hxb]
      have hpos : 0 < (G.neighborFinset b).card := Finset.card_pos.mpr ⟨w, hw_in⟩
      omega
    · have himg : (G'.neighborFinset x).image Subtype.val = G.neighborFinset x.val := by
        ext z
        simp only [Finset.mem_image, mem_neighborFinset]
        constructor
        · rintro ⟨⟨z', _⟩, hadj, rfl⟩
          rcases hadj with hG | hsym
          · exact hG
          · simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at hsym
            rcases hsym with ⟨h1, _⟩ | ⟨h1, _⟩
            · exact absurd (congrArg Subtype.val h1) hxa
            · exact absurd (congrArg Subtype.val h1) hxb
        · intro hxz
          have hzw : z ≠ w := by
            rintro rfl
            rcases hdeg2 x.val hxz.symm with rfl | rfl
            · exact hxa rfl
            · exact hxb rfl
          exact ⟨⟨z, hzw⟩, Or.inl hxz, rfl⟩
      rw [himg]

/-- **Unconditional Series-Contraction Lift for `HasCleanPair`:**
For ANY order `n` (even OR odd!) and ANY `Δ`, suppressing a degree-2 vertex `w` with non-adjacent
neighbors `a ≠ b` lifts `HasCleanPair` cleanly (`endCount L₁ w = endCount L₂ w = 0`)! -/
theorem hasCleanPair_series_lift {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {w a b : V} {haw : a ≠ w} {hbw : b ≠ w} {hab : a ≠ b}
    (hwa : G.Adj w a) (hwb : G.Adj w b) (hnab : ¬G.Adj a b)
    (hdeg2 : ∀ z : V, G.Adj w z → z = a ∨ z = b)
    [DecidableRel (contractDeg2 G w a b haw hbw hab).Adj]
    (hcp' : HasCleanPair (contractDeg2 G w a b haw hbw hab)) :
    HasCleanPair G := by
  let G' := contractDeg2 G w a b haw hbw hab
  have hw_deg : G.degree w = 2 := by
    have hnbr : G.neighborFinset w = {a, b} := by
      ext z
      simp only [mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨hdeg2 z, fun h => h.elim (fun hz => hz ▸ hwa) (fun hz => hz ▸ hwb)⟩
    rw [← G.card_neighborFinset_eq_degree, hnbr, Finset.card_pair hab]
  have hw_even : Even (G.degree w) := ⟨1, by omega⟩
  have lift_one : ∀ {L' : List (PathPiece G')}, IsCleanDecomp G' L' →
      ∃ L : List (PathPiece G),
        IsCleanDecomp G L ∧ endCount L w = 0 ∧
        ∀ x : {z : V // z ≠ w}, endCount L x.val = endCount L' x := by
    intro L' hc'
    obtain ⟨L, hL, hLw, hLx⟩ := subdivide_deg2_list hwa hwb hnab hdeg2 hc'.1
    refine ⟨L, ⟨hL, ?_, ?_⟩, hLw, hLx⟩
    · intro v hodd
      have hvw : v ≠ w := by
        rintro rfl
        exact (Nat.not_even_iff_odd.mpr hodd) hw_even
      rw [hLx ⟨v, hvw⟩]
      exact hc'.2.1 ⟨v, hvw⟩ (by rw [degree_contractDeg2 hwa hwb hnab hdeg2 ⟨v, hvw⟩]; exact hodd)
    · intro v hev
      by_cases hvw : v = w
      · subst hvw; exact Or.inl hLw
      · rw [hLx ⟨v, hvw⟩]
        exact hc'.2.2 ⟨v, hvw⟩ (by rw [degree_contractDeg2 hwa hwb hnab hdeg2 ⟨v, hvw⟩]; exact hev)
  obtain ⟨L₁', L₂', hc1', hc2', hdisj'⟩ := hcp'
  obtain ⟨L₁, hc1, hL1w, hL1x⟩ := lift_one hc1'
  obtain ⟨L₂, hc2, hL2w, hL2x⟩ := lift_one hc2'
  refine ⟨L₁, L₂, hc1, hc2, ?_⟩
  rw [Finset.disjoint_left]
  intro v hv1 hv2
  rw [mem_evenSupport] at hv1 hv2
  have hvw : v ≠ w := by rintro rfl; omega
  have h1' : (⟨v, hvw⟩ : {z : V // z ≠ w}) ∈ evenSupport G' L₁' :=
    mem_evenSupport.mpr
      ⟨by rw [degree_contractDeg2 hwa hwb hnab hdeg2 ⟨v, hvw⟩]; exact hv1.1,
       by rw [← hL1x ⟨v, hvw⟩]; exact hv1.2⟩
  have h2' : (⟨v, hvw⟩ : {z : V // z ≠ w}) ∈ evenSupport G' L₂' :=
    mem_evenSupport.mpr
      ⟨by rw [degree_contractDeg2 hwa hwb hnab hdeg2 ⟨v, hvw⟩]; exact hv2.1,
       by rw [← hL2x ⟨v, hvw⟩]; exact hv2.2⟩
  exact Finset.disjoint_left.mp hdisj' h1' h2'

/- ### Immediate Unconditional Instances (`g = 0`, `g = 1`, `g = 2`, `C_k` for `k ≥ 4`) -/

/-- `g = 0`: Every all-odd graph satisfies `HasCleanPair` (empty even support!). -/
theorem hasCleanPair_of_all_odd {W : Type*} [Fintype W] [DecidableEq W]
    (B : SimpleGraph W) [DecidableRel B.Adj]
    (hodd : ∀ v : W, Odd (B.degree v)) : HasCleanPair B := by
  obtain ⟨L, hL, _, hend⟩ := lovasz_all_odd_list B hodd
  have hc : IsCleanDecomp B L :=
    ⟨hL, fun v _ => hend v, fun v hev => absurd hev (Nat.not_even_iff_odd.mpr (hodd v))⟩
  refine ⟨L, L, hc, hc, ?_⟩
  rw [Finset.disjoint_left]
  intro v hv _
  exact absurd (mem_evenSupport.mp hv).1 (Nat.not_even_iff_odd.mpr (hodd v))

/-- `g = 1`: Every graph with exactly one even-degree vertex satisfies `HasCleanPair`
(empty even support!). -/
theorem hasCleanPair_of_one_even {W : Type*} [Fintype W] [DecidableEq W]
    (B : SimpleGraph W) [DecidableRel B.Adj]
    {z : W} (hz : Even (B.degree z))
    (hodd : ∀ v : W, v ≠ z → Odd (B.degree v)) : HasCleanPair B := by
  obtain ⟨L, hL, _, hz0, hend⟩ := lovasz_one_even_list B z hz hodd
  have hc : IsCleanDecomp B L := by
    refine ⟨hL, fun v hv => ?_, fun v hv => ?_⟩
    · have hvz : v ≠ z := fun h => (Nat.not_even_iff_odd.mpr hv) (h ▸ hz)
      exact hend v hvz
    · by_cases hvz : v = z
      · subst hvz; exact Or.inl hz0
      · exact absurd hv (Nat.not_even_iff_odd.mpr (hodd v hvz))
  refine ⟨L, L, hc, hc, ?_⟩
  rw [Finset.disjoint_left]
  intro v hv _
  have hv' := mem_evenSupport.mp hv
  by_cases hvz : v = z
  · subst hvz; omega
  · exact absurd hv'.1 (Nat.not_even_iff_odd.mpr (hodd v hvz))

/-- `g = 2`: Every connected graph with exactly two even-degree vertices satisfies `HasCleanPair`
(supports `{a}` and `{b}` are disjoint!). -/
theorem hasCleanPair_of_two_even {W : Type*} [Fintype W] [DecidableEq W]
    (B : SimpleGraph W) [DecidableRel B.Adj]
    (hB : B.Connected) {a b : W} (hab : a ≠ b)
    (ha : Even (B.degree a)) (hb : Even (B.degree b))
    (hodd : ∀ v : W, v ≠ a → v ≠ b → Odd (B.degree v)) : HasCleanPair B := by
  obtain ⟨L₁, hL1, _, ha2, hb0, ho1⟩ := path_decomp_two_even B hB hab ha hb hodd
  obtain ⟨L₂, hL2, _, hb2, ha0, ho2⟩ :=
    path_decomp_two_even B hB hab.symm hb ha (fun v h1 h2 => hodd v h2 h1)
  have mk_clean : ∀ {L : List (PathPiece B)} {p q : W},
      IsPathListDecomp B L → endCount L p = 2 → endCount L q = 0 →
      (p = a ∧ q = b ∨ p = b ∧ q = a) →
      (∀ v : W, v ≠ p → v ≠ q → endCount L v = 1) →
      IsCleanDecomp B L := by
    intro L p q hL hp2 hq0 hpq ho
    refine ⟨hL, fun v hv => ?_, fun v hv => ?_⟩
    · have hvp : v ≠ p := by
        rintro rfl
        rcases hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact (Nat.not_even_iff_odd.mpr hv) ha
        · exact (Nat.not_even_iff_odd.mpr hv) hb
      have hvq : v ≠ q := by
        rintro rfl
        rcases hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact (Nat.not_even_iff_odd.mpr hv) hb
        · exact (Nat.not_even_iff_odd.mpr hv) ha
      exact ho v hvp hvq
    · by_cases hvp : v = p
      · subst hvp; exact Or.inr hp2
      · by_cases hvq : v = q
        · subst hvq; exact Or.inl hq0
        · exfalso
          rcases hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact (Nat.not_even_iff_odd.mpr (hodd v hvp hvq)) hv
          · exact (Nat.not_even_iff_odd.mpr (hodd v hvq hvp)) hv
  refine ⟨L₁, L₂, mk_clean hL1 ha2 hb0 (Or.inl ⟨rfl, rfl⟩) ho1,
    mk_clean hL2 hb2 ha0 (Or.inr ⟨rfl, rfl⟩) ho2, ?_⟩
  rw [Finset.disjoint_left]
  intro v hv1 hv2
  have hv1' := mem_evenSupport.mp hv1
  have hv2' := mem_evenSupport.mp hv2
  by_cases hva : v = a
  · subst hva; omega
  · by_cases hvb : v = b
    · subst hvb; omega
    · exact (Nat.not_even_iff_odd.mpr (hodd v hva hvb)) hv1'.1

/-- Every simple cycle graph `C_k` with `k ≥ 4` satisfies `HasCleanPair`
(choose 4 distinct vertices `{v₁, v₂}` and `{v₃, v₄}` and split the Hamiltonian cycle!). -/
theorem hasCleanPair_of_cycle_ge_four {W : Type*} [Fintype W] [DecidableEq W]
    (B : SimpleGraph W) [DecidableRel B.Adj]
    (hcyc : IsCycleGraph B) (hk : 4 ≤ Fintype.card W) : HasCleanPair B := by
  obtain ⟨v₀, c, hc, hce, hcsup⟩ := hcyc
  have h1 : (Finset.univ : Finset W).Nonempty :=
    Finset.card_pos.mp (by rw [Finset.card_univ]; omega)
  obtain ⟨v₁, _⟩ := h1
  have h2 : ((Finset.univ : Finset W).erase v₁).Nonempty :=
    Finset.card_pos.mp (by rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]; omega)
  obtain ⟨v₂, hv2⟩ := h2
  have hv21 : v₂ ≠ v₁ := (Finset.mem_erase.mp hv2).1
  have h3 : (((Finset.univ : Finset W).erase v₁).erase v₂).Nonempty :=
    Finset.card_pos.mp (by
      rw [Finset.card_erase_of_mem hv2, Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ]; omega)
  obtain ⟨v₃, hv3⟩ := h3
  have hv32 : v₃ ≠ v₂ := (Finset.mem_erase.mp hv3).1
  have hv31 : v₃ ≠ v₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hv3).2).1
  have h4 : ((((Finset.univ : Finset W).erase v₁).erase v₂).erase v₃).Nonempty :=
    Finset.card_pos.mp (by
      rw [Finset.card_erase_of_mem hv3, Finset.card_erase_of_mem hv2,
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]; omega)
  obtain ⟨v₄, hv4⟩ := h4
  have hv43 : v₄ ≠ v₃ := (Finset.mem_erase.mp hv4).1
  have hv42 : v₄ ≠ v₂ := (Finset.mem_erase.mp (Finset.mem_erase.mp hv4).2).1
  have hv41 : v₄ ≠ v₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hv4).2).2).1
  let S₁ : Finset W := {v₁, v₂}
  let S₂ : Finset W := {v₃, v₄}
  have hS1_card : 2 ≤ S₁.card := by rw [Finset.card_pair hv21.symm]
  have hS2_card : 2 ≤ S₂.card := by rw [Finset.card_pair hv43.symm]
  have hS_disj : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]
    intro v h1m h2m
    simp only [S₁, S₂, Finset.mem_insert, Finset.mem_singleton] at h1m h2m
    rcases h1m with rfl | rfl <;> rcases h2m with h | h
    · exact hv31 h.symm
    · exact hv41 h.symm
    · exact hv32 h.symm
    · exact hv42 h.symm
  obtain ⟨L₁, hpd1, hu1, he1⟩ := split_cycle_at_finset c hc S₁ hS1_card (fun w _ => hcsup w)
  obtain ⟨L₂, hpd2, hu2, he2⟩ := split_cycle_at_finset c hc S₂ hS2_card (fun w _ => hcsup w)
  have hL1 : IsPathListDecomp B L₁ := ⟨hpd1, hu1.trans hce⟩
  have hL2 : IsPathListDecomp B L₂ := ⟨hpd2, hu2.trans hce⟩
  -- Every vertex has even degree (if `Odd (B.degree v)`, `endCount ≥ 1` in both `L₁` and `L₂`,
  -- forcing `v ∈ S₁ ∩ S₂`, impossible!).
  have hall_even : ∀ v : W, Even (B.degree v) := by
    intro v
    rw [← Nat.not_odd_iff_even]
    intro hodd
    have hge1 := one_le_endCount_of_odd_degree hL1 hodd
    have hge2 := one_le_endCount_of_odd_degree hL2 hodd
    rw [he1 v] at hge1; rw [he2 v] at hge2
    have hm1 : v ∈ S₁ := by by_contra h; simp [h] at hge1
    have hm2 : v ∈ S₂ := by by_contra h; simp [h] at hge2
    exact Finset.disjoint_left.mp hS_disj hm1 hm2
  have hc1 : IsCleanDecomp B L₁ :=
    ⟨hL1, fun v ho => absurd (hall_even v) (Nat.not_even_iff_odd.mpr ho),
     fun v _ => by rw [he1 v]; split_ifs <;> simp⟩
  have hc2 : IsCleanDecomp B L₂ :=
    ⟨hL2, fun v ho => absurd (hall_even v) (Nat.not_even_iff_odd.mpr ho),
     fun v _ => by rw [he2 v]; split_ifs <;> simp⟩
  refine ⟨L₁, L₂, hc1, hc2, ?_⟩
  rw [Finset.disjoint_left]
  intro v hv1 hv2'
  have h1e := (mem_evenSupport.mp hv1).2
  have h2e := (mem_evenSupport.mp hv2').2
  rw [he1 v] at h1e; rw [he2 v] at h2e
  have hm1 : v ∈ S₁ := by by_contra h; simp [h] at h1e
  have hm2 : v ∈ S₂ := by by_contra h; simp [h] at h2e
  exact Finset.disjoint_left.mp hS_disj hm1 hm2

end Erdos583.C5CleanPair
