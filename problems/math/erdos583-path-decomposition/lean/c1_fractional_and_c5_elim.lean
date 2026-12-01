import C1C5CycleKill
import C3C5Rigidity

/-!
# Fractional Clean Decompositions (`HasCleanFractional`), Universal Sealed-`C_k` (`k ≥ 5`) Vertex-Contraction Lifts (Including `G.Adj a b`!), and Complete `C₅` Elimination in Minimal 2-Connected `Δ ≤ 4` Graphs (`C1FractionalAndC5Elim`)

Imports `C1C5CycleKill` and `C3C5Rigidity` (zero overlap!).

Main exported theorems (0 errors, 0 warnings, 0 `sorry`, strictly `[propext, Classical.choice, Quot.sound]`):
1. **`HasCleanFractional` → `PTreeStrong` & `PTree` (ALL `Δ`!):**
   - `HasCleanFractional`: non-empty list `Ls` of clean decompositions where every even-degree vertex `v`
     appears in `evenSupport B L` for at most half of `Ls` (`2 * countP ≤ Ls.length`).
   - `hasCleanFractional_implies_pTreeStrong`, `hasCleanFractional_implies_pTree`,
     `hasCleanFractional_implies_pTree_of_twoConnected`, `hasCleanPair_implies_hasCleanFractional`,
     `hasCleanFractional_of_iso`.
2. **Universal Vertex-Contraction of Sealed `C_k` (`k ≥ 5`) Blocks (BOTH `G.Adj a b` AND `¬G.Adj a b`, ALL `Δ`!):**
   - `contractBlockToVertex G S a b`: contracts sealed 2-edge-attached block `S` into a single fresh
     degree-2 vertex `none` adjacent only to `some a` and `some b` (100% simple even when `G.Adj a b`!).
   - Preserves `IsTwoConnected` and EVERY external vertex degree identically (`deg none = 2`, hence preserves `Δ ≤ 4`),
     while shrinking `|V|` by `|S| - 1 ≥ 4`!
   - `erdos_583_sealed_block5_lift`, `hasCleanPair_sealed_block5_lift`, `hasCleanFractional_sealed_block5_lift`
     via the single piece-by-piece `liftPiece` (with `liftVert none = x₁`, `liftVert (some u) = u.val`!).
3. **Complete `C₅` Elimination in Minimal 2-Connected `Δ ≤ 4` Graphs:**
   - `exists_sealed_block5_of_C5_in_two_connected_delta4`: EVERY 5-cycle `C₁ ∈ D` in a 2-connected
     `Δ ≤ 4` graph (`6 ≤ |V|`, `3 ≤ B`, `IsMinCycleDecomp G B D`) sits inside an exact `IsSealedCycleBlock5`
     (unifying cycle-touch via `C1C5CycleKill` and path-touch via `C1C5CycleKill` + `C3C5Rigidity`)!
   - `minimal_six_le_all_cycles_of_two_connected_delta4` (no 5-cycle in any minimal 2-connected `Δ ≤ 4`
     counterexample to `Erdos583`: `∀ C ∈ D, 6 ≤ C.walk.length`!), plus twins
     `minimal_six_le_all_cycles_of_not_hasCleanPair_delta4` and
     `minimal_six_le_all_cycles_of_not_hasCleanFractional_delta4`!
-/

set_option linter.style.moduleDocstring false

namespace Erdos583.C1FractionalAndC5Elim

open SimpleGraph Erdos583.C6Api Erdos583.C6Lovasz Erdos583.C5BlockReduction
  Erdos583.C5CleanPair Erdos583.C6LovaszFull Erdos583.C6LovaszExtremal
  Erdos583.C3CycleKill Erdos583.C3CycleKillExt Erdos583.C3MinCycleStruct
  Erdos583.C3Delta4Close Erdos583.C3C5Rigidity
  Erdos583.C1CycleAnnihilate Erdos583.C1Delta4VertexLock Erdos583.C1C5CycleKill

/-! ## 1. Fractional Clean Decompositions (`HasCleanFractional` → `PTreeStrong` & `PTree`) -/

/-- `HasCleanFractional B`: there exists a non-empty list `Ls` of clean path decompositions of `B`
such that every even-degree vertex `v` belongs to `evenSupport B L` in at most half of `Ls`. -/
def HasCleanFractional {W : Type*} [Fintype W] [DecidableEq W]
    (B : SimpleGraph W) [DecidableRel B.Adj] : Prop :=
  ∃ Ls : List (List (PathPiece B)),
    Ls ≠ [] ∧
    (∀ L ∈ Ls, IsCleanDecomp B L) ∧
    (∀ v : W, Even (B.degree v) →
      2 * Ls.countP (fun L => decide (v ∈ evenSupport B L)) ≤ Ls.length)

/-- Public split bound from `C5CleanPair.split_at_finset`: given a clean decomposition `L₀` of `B`,
splitting internally at `{v ≠ y : Even (deg v) ∧ t v = 2 ∧ v ∉ evenSupport B L₀}` gives
`Φ + |B₀| ≤ (n - 1) + 2 * |B₀ ∩ evenSupport B L₀|` while preserving `endCount y`. -/
theorem clean_split_bound_pub {W : Type*} [Fintype W] [DecidableEq W]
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
    · have hcases : t v = 0 ∨ t v = 1 ∨ t v = 2 := by omega
      rcases hcases with ht0 | ht1 | ht2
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

/-- Discrete averaging on non-empty lists: if `(Ls.map f).sum ≤ K * Ls.length`, some `L ∈ Ls` has `f L ≤ K`. -/
private lemma exists_le_of_list_sum_le {α : Type*} (Ls : List α) (hne : Ls ≠ [])
    (f : α → ℕ) (K : ℕ) (hsum : (Ls.map f).sum ≤ K * Ls.length) :
    ∃ x ∈ Ls, f x ≤ K := by
  by_contra h
  push Not at h
  have hgt : ∀ x ∈ Ls, K + 1 ≤ f x := fun x hx => h x hx
  have hlb : (K + 1) * Ls.length ≤ (Ls.map f).sum := by
    clear hne hsum h
    induction Ls with
    | nil => simp
    | cons a tl ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      have ha : K + 1 ≤ f a := hgt a List.mem_cons_self
      have htl := ih (fun x hx => hgt x (List.mem_cons_of_mem _ hx))
      have : (K + 1) * (tl.length + 1) = (K + 1) + (K + 1) * tl.length := by ring
      omega
  have hpos : 0 < Ls.length := List.length_pos_of_ne_nil hne
  nlinarith

/-- Double-counting identity: summing `(B₀ ∩ g L).card` over `L ∈ Ls` equals summing `countP` over `v ∈ B₀`. -/
private lemma list_sum_inter_card {W α : Type*} [DecidableEq W]
    (Ls : List α) (B₀ : Finset W) (g : α → Finset W) :
    (Ls.map (fun L => (B₀ ∩ g L).card)).sum =
      ∑ v ∈ B₀, Ls.countP (fun L => decide (v ∈ g L)) := by
  induction Ls with
  | nil => simp
  | cons a tl ih =>
    simp only [List.map_cons, List.sum_cons, List.countP_cons, ih]
    rw [Finset.sum_add_distrib, add_comm]
    congr 1
    have hcard : (B₀ ∩ g a).card = ∑ v ∈ B₀, (if v ∈ g a then (1 : ℕ) else 0) := by
      rw [Finset.sum_ite_mem, Finset.sum_const, smul_eq_mul, mul_one]
    rw [hcard]
    refine Finset.sum_congr rfl fun v _ => ?_
    by_cases hv : v ∈ g a <;> simp [hv]

private lemma list_map_mul_sum {α : Type*} (Ls : List α) (c : ℕ) (f : α → ℕ) :
    (Ls.map (fun L => c * f L)).sum = c * (Ls.map f).sum := by
  induction Ls with
  | nil => simp
  | cons a tl ih => simp only [List.map_cons, List.sum_cons, ih]; ring

private lemma list_map_add_sum {α : Type*} (Ls : List α) (f₁ f₂ : α → ℕ) :
    (Ls.map (fun L => f₁ L + f₂ L)).sum = (Ls.map f₁).sum + (Ls.map f₂).sum := by
  induction Ls with
  | nil => simp
  | cons a tl ih => simp only [List.map_cons, List.sum_cons, ih]; ring

private lemma list_map_ite_one_sum {α : Type*} (Ls : List α) (p : α → Prop) [DecidablePred p] :
    (Ls.map (fun L => if p L then (1 : ℕ) else 0)).sum = Ls.countP (fun L => decide (p L)) := by
  induction Ls with
  | nil => simp
  | cons a tl ih =>
    simp only [List.map_cons, List.sum_cons, List.countP_cons, ih]
    by_cases ha : p a <;> simp [ha, add_comm]

/-- **Theorem 1 (`HasCleanFractional ⇒ PTreeStrong` — ALL `Δ`!):**
If every even-degree vertex of `B` has a neighbor and `HasCleanFractional B`, then `PTreeStrong B`! -/
theorem hasCleanFractional_implies_pTreeStrong {W : Type*} [Fintype W] [DecidableEq W]
    {B : SimpleGraph W} [DecidableRel B.Adj]
    (hpos_ev : ∀ v : W, Even (B.degree v) → ∃ u : W, B.Adj v u)
    (hcf : HasCleanFractional B) : PTreeStrong B := by
  obtain ⟨Ls, hne, hclean_all, hfrac⟩ := hcf
  intro y t ht
  set B₀ := (Finset.univ.erase y).filter (fun v : W => Even (B.degree v) ∧ t v = 0) with hB0_def
  have herase : (Finset.univ.erase y).card + 1 = Fintype.card W := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ y), Finset.card_univ]
    have hpos : 0 < Fintype.card W := Fintype.card_pos_iff.mpr ⟨y⟩
    omega
  -- Weighted score `g(L) = 4 * |B₀ ∩ evenSupport B L| + 2 * 1_{y ∈ evenSupport B L}`!
  let g : List (PathPiece B) → ℕ := fun L =>
    4 * (B₀ ∩ evenSupport B L).card + 2 * (if y ∈ evenSupport B L then 1 else 0)
  have hsum_B0 : (Ls.map (fun L => 4 * (B₀ ∩ evenSupport B L).card)).sum ≤
      2 * B₀.card * Ls.length := by
    rw [list_map_mul_sum, list_sum_inter_card]
    have hle : ∑ v ∈ B₀, 2 * Ls.countP (fun L => decide (v ∈ evenSupport B L)) ≤
        ∑ _v ∈ B₀, Ls.length := by
      refine Finset.sum_le_sum fun v hv => ?_
      exact hfrac v (Finset.mem_filter.mp hv).2.1
    rw [← Finset.mul_sum, Finset.sum_const, smul_eq_mul] at hle
    have hmul : 2 * B₀.card * Ls.length = 2 * (B₀.card * Ls.length) := Nat.mul_assoc _ _ _
    omega
  have hsum_y : (Ls.map (fun L => 2 * (if y ∈ evenSupport B L then 1 else 0))).sum ≤ Ls.length := by
    rw [list_map_mul_sum, list_map_ite_one_sum]
    by_cases hev : Even (B.degree y)
    · exact hfrac y hev
    · have hzero : Ls.countP (fun L => decide (y ∈ evenSupport B L)) = 0 := by
        rw [List.countP_eq_zero]
        intro L _ hdec
        exact hev (mem_evenSupport.mp (of_decide_eq_true hdec)).1
      omega
  have hsum_g : (Ls.map g).sum ≤ (2 * B₀.card + 1) * Ls.length := by
    change (Ls.map (fun L => 4 * (B₀ ∩ evenSupport B L).card +
      2 * (if y ∈ evenSupport B L then 1 else 0))).sum ≤ _
    rw [list_map_add_sum]
    have : (2 * B₀.card + 1) * Ls.length = 2 * B₀.card * Ls.length + Ls.length := by ring
    omega
  obtain ⟨L₀, hL₀_mem, hg_le⟩ := exists_le_of_list_sum_le Ls hne g (2 * B₀.card + 1) hsum_g
  have hclean0 : IsCleanDecomp B L₀ := hclean_all L₀ hL₀_mem
  obtain ⟨L, hL, hLy, hbound⟩ := clean_split_bound_pub hpos_ev hclean0 y t ht
  rw [← hB0_def] at hbound
  have hey_le2 : endCount L₀ y ≤ 2 := by
    by_cases hev : Even (B.degree y)
    · rcases hclean0.2.2 y hev with h0 | h2 <;> omega
    · rw [hclean0.2.1 y (Nat.not_even_iff_odd.mp hev)]; omega
  by_cases hyS : y ∈ evenSupport B L₀
  · simp only [g, hyS, ↓reduceIte, mul_one] at hg_le
    exact ⟨L, hL, by omega, by omega⟩
  · simp only [g, hyS, ↓reduceIte, mul_zero, add_zero] at hg_le
    have hey_le1 : endCount L₀ y ≤ 1 := by
      by_cases hev : Even (B.degree y)
      · rcases hclean0.2.2 y hev with h0 | h2
        · omega
        · exact absurd (mem_evenSupport.mpr ⟨hev, h2⟩) hyS
      · rw [hclean0.2.1 y (Nat.not_even_iff_odd.mp hev)]
    exact ⟨L, hL, by omega, by omega⟩

/-- Corollary: `HasCleanFractional B` implies `PTree B`. -/
theorem hasCleanFractional_implies_pTree {W : Type*} [Fintype W] [DecidableEq W]
    {B : SimpleGraph W} [DecidableRel B.Adj]
    (hpos_ev : ∀ v : W, Even (B.degree v) → ∃ u : W, B.Adj v u)
    (hcf : HasCleanFractional B) : PTree B :=
  pTreeStrong_implies_pTree (hasCleanFractional_implies_pTreeStrong hpos_ev hcf)

/-- Corollary for 2-connected graphs: `IsTwoConnected B → HasCleanFractional B → PTree B`. -/
theorem hasCleanFractional_implies_pTree_of_twoConnected {W : Type*} [Fintype W] [DecidableEq W]
    {B : SimpleGraph W} [DecidableRel B.Adj]
    (h2c : IsTwoConnected B) (hcf : HasCleanFractional B) : PTree B := by
  refine hasCleanFractional_implies_pTree (fun v _ => ?_) hcf
  have hcard : 2 ≤ Fintype.card W := by have := h2c.1; omega
  obtain ⟨u, huv⟩ := Fintype.exists_ne_of_one_lt_card hcard v
  obtain ⟨p⟩ := h2c.2.1 v u
  cases p with
  | nil => exact absurd rfl huv
  | @cons _ w _ hvw _ => exact ⟨w, hvw⟩

/-- `HasCleanPair B` immediately implies `HasCleanFractional B` via the 2-element list `[L₁, L₂]`. -/
theorem hasCleanPair_implies_hasCleanFractional {W : Type*} [Fintype W] [DecidableEq W]
    {B : SimpleGraph W} [DecidableRel B.Adj]
    (hcp : HasCleanPair B) : HasCleanFractional B := by
  obtain ⟨L₁, L₂, h1, h2, hdisj⟩ := hcp
  refine ⟨[L₁, L₂], by simp, ?_, ?_⟩
  · intro L hL
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hL
    rcases hL with rfl | rfl <;> assumption
  · intro v _
    simp only [List.countP_cons, List.countP_nil, List.length_cons, List.length_nil]
    by_cases hv1 : v ∈ evenSupport B L₁
    · have hv2 : v ∉ evenSupport B L₂ := Finset.disjoint_left.mp hdisj hv1
      simp [hv1, hv2]
    · by_cases hv2 : v ∈ evenSupport B L₂ <;> simp [hv1, hv2]

/-- `HasCleanFractional` is invariant under graph isomorphism `e : B₁ ≃g B₂`. -/
theorem hasCleanFractional_of_iso {W₁ W₂ : Type*} [Fintype W₁] [Fintype W₂]
    [DecidableEq W₁] [DecidableEq W₂]
    {B₁ : SimpleGraph W₁} {B₂ : SimpleGraph W₂}
    [DecidableRel B₁.Adj] [DecidableRel B₂.Adj]
    (e : B₁ ≃g B₂) (hcf : HasCleanFractional B₁) : HasCleanFractional B₂ := by
  obtain ⟨Ls, hne, hclean, hfrac⟩ := hcf
  have hdeg : ∀ v : W₂, B₂.degree v = B₁.degree (e.symm v) := fun v => (e.symm.degree_eq v).symm
  let mapL : List (PathPiece B₁) → List (PathPiece B₂) :=
    fun L => L.map (PathPiece.map e.toHom e.injective)
  have hend : ∀ (L : List (PathPiece B₁)) (v : W₂), endCount (mapL L) v = endCount L (e.symm v) := by
    intro L v
    simpa [mapL] using endCount_map_apply e.toHom e.injective L (e.symm v)
  have hev_iff : ∀ (L : List (PathPiece B₁)) (v : W₂),
      v ∈ evenSupport B₂ (mapL L) ↔ e.symm v ∈ evenSupport B₁ L := by
    intro L v
    simp only [mem_evenSupport, hdeg v, hend L v]
  refine ⟨Ls.map mapL, by simpa using hne, ?_, ?_⟩
  · intro L' hL'
    rcases List.mem_map.mp hL' with ⟨L, hL, rfl⟩
    have hc := hclean L hL
    refine ⟨⟨hc.1.1.map _ _, ?_⟩, ?_, ?_⟩
    · rw [edgeUnion_map, hc.1.2]
      ext s
      simp only [Set.mem_image]
      constructor
      · rintro ⟨t, ht, rfl⟩
        induction t using Sym2.ind with
        | _ u v => rw [Sym2.map_mk]; exact e.map_rel_iff.mpr ht
      · intro hs
        induction s using Sym2.ind with
        | _ u v => exact ⟨s(e.symm u, e.symm v), e.symm.map_rel_iff.mpr hs, by simp⟩
    · intro v hodd; rw [hend L v]; exact hc.2.1 (e.symm v) (by rw [← hdeg v]; exact hodd)
    · intro v hev; rw [hend L v]; exact hc.2.2 (e.symm v) (by rw [← hdeg v]; exact hev)
  · intro v hev
    rw [List.length_map, List.countP_map]
    have heq : (Ls.countP ((fun L' => decide (v ∈ evenSupport B₂ L')) ∘ mapL)) =
        Ls.countP (fun L => decide (e.symm v ∈ evenSupport B₁ L)) := by
      refine List.countP_congr fun L _ => ?_
      simp [Function.comp, hev_iff L v]
    rw [heq]
    exact hfrac (e.symm v) (by rw [← hdeg v]; exact hev)

/-! ## 2. Universal Vertex-Contraction of Sealed `C_k` (`k ≥ 5`) Blocks (BOTH `G.Adj a b` AND `¬G.Adj a b`!) -/

section SealedCycleBlock5

variable {V : Type*} [DecidableEq V]

/-- Contract a sealed 2-edge-attached block `S : Finset V` (attached at `a ≠ b`, `a, b ∉ S`) into a
single fresh degree-2 vertex `none` adjacent ONLY to `some ⟨a, ha⟩` and `some ⟨b, hb⟩`.
Always a simple graph (even when `G.Adj a b`!), preserving ALL external vertex degrees identically! -/
def contractBlockToVertex (G : SimpleGraph V) (S : Finset V) (a b : V)
    (_ha : a ∉ S) (_hb : b ∉ S) :
    SimpleGraph (Option {z : V // z ∉ S}) where
  Adj u v := match u, v with
    | some x, some y => G.Adj x.val y.val
    | none, some y => y.val = a ∨ y.val = b
    | some x, none => x.val = a ∨ x.val = b
    | none, none => False
  symm := ⟨fun u v h => by cases u <;> cases v <;> simp_all [SimpleGraph.adj_comm]⟩
  loopless := ⟨fun u h => by cases u <;> simp_all⟩

instance instDecidableRelContractBlockToVertex (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) (a b : V) (ha : a ∉ S) (hb : b ∉ S) :
    DecidableRel (contractBlockToVertex G S a b ha hb).Adj := fun u v => by
  cases u <;> cases v <;> dsimp [contractBlockToVertex] <;> infer_instance

/-- A sealed 2-edge-attached `C_k` (`k ≥ 5`) block `S` with NO `¬G.Adj a b` restriction:
works uniformly for BOTH `G.Adj a b` AND `¬G.Adj a b`! -/
structure IsSealedCycleBlock5 (G : SimpleGraph V) (S : Finset V) (a b x₀ x₁ : V) where
  hx₀ : x₀ ∈ S
  hx₁ : x₁ ∈ S
  hx₀₁ : x₀ ≠ x₁
  ha_not : a ∉ S
  hb_not : b ∉ S
  hab : a ≠ b
  h0a : G.Adj x₀ a
  h1b : G.Adj x₁ b
  hsealed : ∀ s ∈ S, ∀ z ∉ S, G.Adj s z → (s = x₀ ∧ z = a) ∨ (s = x₁ ∧ z = b)
  pIn : G.Walk x₀ x₁
  hpIn_path : pIn.IsPath
  hpIn_sub : ∀ z ∈ pIn.support, z ∈ S
  v₀ : V
  cIn : G.Walk v₀ v₀
  hcIn : cIn.IsCycle
  hcIn_len : 5 ≤ cIn.length
  hcIn_sub : ∀ z ∈ cIn.support, z ∈ S
  hdisj_in : Disjoint pIn.toSubgraph.edgeSet cIn.toSubgraph.edgeSet
  hcov_in : ∀ u ∈ S, ∀ v ∈ S, G.Adj u v →
    s(u, v) ∈ pIn.toSubgraph.edgeSet ∨ s(u, v) ∈ cIn.toSubgraph.edgeSet

namespace IsSealedCycleBlock5

variable {G : SimpleGraph V} {S : Finset V} {a b x₀ x₁ : V}
  (B : IsSealedCycleBlock5 G S a b x₀ x₁)
include B

/-- Shorthand for the contracted simple graph `G / S`. -/
abbrev Gsub : SimpleGraph (Option {z : V // z ∉ S}) :=
  contractBlockToVertex G S a b B.ha_not B.hb_not

/-- Vertex map `Option {z : V // z ∉ S} → V` mapping `none ↦ x₁` and `some u ↦ u.val`. -/
abbrev liftVert (_B : IsSealedCycleBlock5 G S a b x₀ x₁) : Option {z : V // z ∉ S} → V
  | none => x₁
  | some u => u.val

omit [DecidableEq V] in
lemma liftVert_injective : Function.Injective B.liftVert := by
  intro u v h
  cases u with
  | none =>
    cases v with
    | none => rfl
    | some y =>
      dsimp only [liftVert] at h
      exact absurd (h.symm ▸ B.hx₁) y.property
  | some x =>
    cases v with
    | none =>
      dsimp only [liftVert] at h
      exact absurd (h ▸ B.hx₁) x.property
    | some y =>
      dsimp only [liftVert] at h
      exact congrArg some (Subtype.ext h)

lemma five_le_card_S : 5 ≤ S.card := by
  have hsub : B.cIn.support.tail.toFinset ⊆ S := fun z hz =>
    B.hcIn_sub z (List.mem_of_mem_tail (List.mem_toFinset.mp hz))
  have hlen : B.cIn.support.tail.length = B.cIn.length := by
    rw [List.length_tail, Walk.length_support]; omega
  have hcard : B.cIn.support.tail.toFinset.card = B.cIn.length := by
    rw [List.toFinset_card_of_nodup B.hcIn.support_nodup, hlen]
  have hle := Finset.card_le_card hsub
  have hc5 := B.hcIn_len
  omega

omit B in
lemma card_Gsub [Fintype V] :
    Fintype.card (Option {z : V // z ∉ S}) + S.card = Fintype.card V + 1 := by
  rw [Fintype.card_option, Fintype.card_subtype_compl, Fintype.card_coe]
  have hle : S.card ≤ Fintype.card V := Finset.card_le_univ S
  omega

lemma card_Gsub_lt [Fintype V] :
    Fintype.card (Option {z : V // z ∉ S}) < Fintype.card V := by
  have h1 := card_Gsub (S := S)
  have h5 := B.five_le_card_S
  omega

lemma three_le_card_Gsub [Fintype V] :
    3 ≤ Fintype.card (Option {z : V // z ∉ S}) := by
  have hsub : ({⟨a, B.ha_not⟩, ⟨b, B.hb_not⟩} : Finset {z : V // z ∉ S}).card = 2 := by
    rw [Finset.card_pair]
    intro heq
    exact B.hab (congrArg Subtype.val heq)
  have h2 : 2 ≤ Fintype.card {z : V // z ∉ S} := by
    rw [← hsub]; exact Finset.card_le_univ _
  rw [Fintype.card_option]; omega

/-- Degree of the contracted vertex `none` is ALWAYS `2` (neighbors `{some a, some b}`). -/
lemma degree_Gsub_none [Fintype V] [DecidableRel G.Adj] :
    B.Gsub.degree none = 2 := by
  classical
  have hnf : B.Gsub.neighborFinset none = {some ⟨a, B.ha_not⟩, some ⟨b, B.hb_not⟩} := by
    ext v
    simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
    cases v with
    | none => simp [Gsub, contractBlockToVertex]
    | some u =>
      simp only [Gsub, contractBlockToVertex, Option.some.injEq, Subtype.ext_iff]
  rw [← SimpleGraph.card_neighborFinset_eq_degree, hnf, Finset.card_pair]
  intro h; exact B.hab (congrArg Subtype.val (Option.some.inj h))

/-- Every external vertex `u ∉ S` has the EXACT SAME degree in `Gsub` as in `G`! -/
lemma degree_Gsub_some [Fintype V] [DecidableRel G.Adj] (u : {z : V // z ∉ S}) :
    B.Gsub.degree (some u) = G.degree u.val := by
  classical
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
  refine Finset.card_bij (fun (w : Option {z : V // z ∉ S}) _ =>
    match w with
    | some y => y.val
    | none => if u.val = a then x₀ else x₁) ?_ ?_ ?_
  · intro w hw
    rw [SimpleGraph.mem_neighborFinset] at hw ⊢
    cases w with
    | some y => exact hw
    | none =>
      dsimp only [Gsub, contractBlockToVertex] at hw
      rcases hw with ha_eq | hb_eq
      · simp only [ha_eq, ↓reduceIte]; exact B.h0a.symm
      · simp only [hb_eq, B.hab.symm, ↓reduceIte]; exact B.h1b.symm
  · intro w₁ hw₁ w₂ hw₂ heq
    cases w₁ with
    | some y₁ =>
      cases w₂ with
      | some y₂ => exact congrArg some (Subtype.ext heq)
      | none =>
        exfalso
        dsimp only at heq
        split_ifs at heq
        · exact y₁.property (heq ▸ B.hx₀)
        · exact y₁.property (heq ▸ B.hx₁)
    | none =>
      cases w₂ with
      | some y₂ =>
        exfalso
        dsimp only at heq
        split_ifs at heq
        · exact y₂.property (heq.symm ▸ B.hx₀)
        · exact y₂.property (heq.symm ▸ B.hx₁)
      | none => rfl
  · intro v hv
    rw [SimpleGraph.mem_neighborFinset] at hv
    by_cases hvS : v ∈ S
    · refine ⟨none, ?_, ?_⟩
      · rw [SimpleGraph.mem_neighborFinset]
        dsimp [Gsub, contractBlockToVertex]
        rcases B.hsealed v hvS u.val u.property hv.symm with ⟨_, h2⟩ | ⟨_, h2⟩
        · exact Or.inl h2
        · exact Or.inr h2
      · rcases B.hsealed v hvS u.val u.property hv.symm with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · simp [h2, h1]
        · have hne : u.val ≠ a := fun h => B.hab (h.symm.trans h2)
          simp [hne, h1]
    · exact ⟨some ⟨v, hvS⟩, by rw [SimpleGraph.mem_neighborFinset]; exact hv, rfl⟩

/-- Contracting preserves `Δ ≤ 4`! -/
lemma deg_le_four_Gsub [Fintype V] [DecidableRel G.Adj]
    (hΔ : ∀ v : V, G.degree v ≤ 4) (w : Option {z : V // z ∉ S}) :
    B.Gsub.degree w ≤ 4 := by
  cases w with
  | none => rw [B.degree_Gsub_none]; omega
  | some u => rw [B.degree_Gsub_some]; exact hΔ u.val

omit B in
/-- Helper: any walk starting inside `S` and ending at `v0 ∉ S` has a first exit edge `s → r`
(`s ∈ S, r ∉ S`) with strictly shorter suffix `rest' : r ⇝ v0`. -/
private lemma walk_first_exit_S {s₀ v0 : V} (p : G.Walk s₀ v0) (hs₀ : s₀ ∈ S) (hv : v0 ∉ S) :
    ∃ (s r : V) (rest' : G.Walk r v0),
      s ∈ S ∧ r ∉ S ∧ G.Adj s r ∧ rest'.length < p.length ∧
      (∀ z ∈ rest'.support, z ∈ p.support) ∧ s ∈ p.support := by
  induction p with
  | nil => exact absurd hs₀ hv
  | @cons s₁ s₂ _ h12 p' ihp =>
    by_cases h2S : s₂ ∈ S
    · obtain ⟨s, r, rest', hs, hr, hsr, hlt, hsub, hsmem⟩ := ihp h2S hv
      exact ⟨s, r, rest', hs, hr, hsr, by simp [Walk.length_cons]; omega,
        fun z hz => List.mem_cons_of_mem _ (hsub z hz), List.mem_cons_of_mem _ hsmem⟩
    · exact ⟨s₁, s₂, p', hs₀, h2S, h12, by simp [Walk.length_cons],
        fun z hz => List.mem_cons_of_mem _ hz, List.mem_cons_self⟩

/-- Helper: any walk in `G` between two external vertices `u, v ∉ S` (avoiding a forbidden set `F`
disjoint from `S`, or avoiding `x₀`) projects to a walk in `Gsub`! -/
private lemma reachable_Gsub_of_walk_avoid {z_forbid : Option {z : V // z ∉ S}}
    {u v : {z : V // z ∉ S}}
    (q : G.Walk u.val v.val)
    (havoid : ∀ w ∈ q.support, ∀ hu : w ∉ S, some ⟨w, hu⟩ ≠ z_forbid)
    (hnone_ok : z_forbid = none → ∀ w ∈ q.support, w ≠ x₀) :
    (B.Gsub.induce ({z_forbid}ᶜ : Set (Option {z : V // z ∉ S}))).Reachable
      ⟨some u, havoid u.val (Walk.start_mem_support q) u.property⟩
      ⟨some v, havoid v.val (Walk.end_mem_support q) v.property⟩ := by
  suffices ∀ (k : ℕ) {u0 v0 : V} (hu : u0 ∉ S) (hv : v0 ∉ S) (q : G.Walk u0 v0),
      q.length ≤ k →
      ∀ (hav : ∀ w ∈ q.support, ∀ hw : w ∉ S, some ⟨w, hw⟩ ≠ z_forbid),
      (z_forbid = none → ∀ w ∈ q.support, w ≠ x₀) →
      (B.Gsub.induce ({z_forbid}ᶜ : Set (Option {z : V // z ∉ S}))).Reachable
        ⟨some ⟨u0, hu⟩, hav u0 (Walk.start_mem_support q) hu⟩
        ⟨some ⟨v0, hv⟩, hav v0 (Walk.end_mem_support q) hv⟩ from
    this q.length u.property v.property q le_rfl havoid hnone_ok
  intro k
  induction k with
  | zero =>
    intro u0 v0 hu hv q hlen hav _
    cases q with
    | nil => exact Reachable.refl _
    | cons _ _ => simp at hlen
  | succ k ih =>
    intro u0 v0 hu hv q hlen hav hno
    cases q with
    | nil => exact Reachable.refl _
    | @cons _ w _ huw rest =>
      have hrest_len : rest.length ≤ k := by rw [Walk.length_cons] at hlen; omega
      have hrest_av : ∀ z ∈ rest.support, ∀ hz : z ∉ S, some ⟨z, hz⟩ ≠ z_forbid :=
        fun z hz => hav z (List.mem_cons_of_mem _ hz)
      have hrest_no : z_forbid = none → ∀ z ∈ rest.support, z ≠ x₀ :=
        fun h z hz => hno h z (List.mem_cons_of_mem _ hz)
      by_cases hwS : w ∈ S
      · obtain ⟨s, r, rest', hsS, hrS, hsr, hlt, hsub, hsmem⟩ := walk_first_exit_S (S := S) rest hwS hv
        have hstep_tail := ih hrS hv rest' (by omega)
          (fun z hz => hrest_av z (hsub z hz))
          (fun h z hz => hrest_no h z (hsub z hz))
        have hu_ab : (w = x₀ ∧ u0 = a) ∨ (w = x₁ ∧ u0 = b) :=
          B.hsealed w hwS u0 hu huw.symm
        have hr_ab : (s = x₀ ∧ r = a) ∨ (s = x₁ ∧ r = b) :=
          B.hsealed s hsS r hrS hsr
        have hreach_ur : (B.Gsub.induce ({z_forbid}ᶜ : Set (Option {z : V // z ∉ S}))).Reachable
            ⟨some ⟨u0, hu⟩, hav u0 List.mem_cons_self hu⟩
            ⟨some ⟨r, hrS⟩, hrest_av r (hsub r (Walk.start_mem_support rest')) hrS⟩ := by
          by_cases heq_ur : u0 = r
          · subst heq_ur; exact Reachable.refl _
          · have hzf_ne : z_forbid ≠ none := by
              intro hzn
              have hw_ne0 : w ≠ x₀ := hno hzn w (List.mem_cons_of_mem _ (Walk.start_mem_support rest))
              have hs_ne0 : s ≠ x₀ := hno hzn s (List.mem_cons_of_mem _ hsmem)
              rcases hu_ab with ⟨h1, _⟩ | ⟨_, h2⟩
              · exact hw_ne0 h1
              · rcases hr_ab with ⟨h3, _⟩ | ⟨_, h4⟩
                · exact hs_ne0 h3
                · exact heq_ur (h2.trans h4.symm)
            have h1 : B.Gsub.Adj (some ⟨u0, hu⟩) none := hu_ab.elim (fun h => Or.inl h.2) (fun h => Or.inr h.2)
            have h2 : B.Gsub.Adj none (some ⟨r, hrS⟩) := hr_ab.elim (fun h => Or.inl h.2) (fun h => Or.inr h.2)
            have h_u_n : (B.Gsub.induce ({z_forbid}ᶜ : Set (Option {z : V // z ∉ S}))).Adj
                ⟨some ⟨u0, hu⟩, hav u0 List.mem_cons_self hu⟩ ⟨none, hzf_ne.symm⟩ := h1
            have h_n_r : (B.Gsub.induce ({z_forbid}ᶜ : Set (Option {z : V // z ∉ S}))).Adj
                ⟨none, hzf_ne.symm⟩ ⟨some ⟨r, hrS⟩, hrest_av r (hsub r (Walk.start_mem_support rest')) hrS⟩ := h2
            exact h_u_n.reachable.trans h_n_r.reachable
        exact hreach_ur.trans hstep_tail
      · have hstep : (B.Gsub.induce ({z_forbid}ᶜ : Set (Option {z : V // z ∉ S}))).Adj
            ⟨some ⟨u0, hu⟩, hav u0 List.mem_cons_self hu⟩
            ⟨some ⟨w, hwS⟩, hrest_av w (Walk.start_mem_support rest) hwS⟩ := huw
        exact hstep.reachable.trans (ih hwS hv rest hrest_len hrest_av hrest_no)

/-- Contracting a sealed `C_k` (`k ≥ 5`) block preserves 2-connectivity (`IsTwoConnected`)! -/
theorem isTwoConnected_Gsub [Fintype V] (h2c : IsTwoConnected G) :
    IsTwoConnected B.Gsub := by
  refine ⟨B.three_le_card_Gsub, ?_, ?_⟩
  · -- `Gsub.Connected`
    have ha_adj : B.Gsub.Adj none (some ⟨a, B.ha_not⟩) := Or.inl rfl
    refine ⟨fun u v => ?_⟩
    have hreach_some : ∀ x y : {z : V // z ∉ S}, B.Gsub.Reachable (some x) (some y) := by
      intro x y
      obtain ⟨q⟩ := h2c.2.1 x.val y.val
      suffices ∀ (k : ℕ) {x0 y0 : V} (hx : x0 ∉ S) (hy : y0 ∉ S) (p : G.Walk x0 y0),
          p.length ≤ k → B.Gsub.Reachable (some ⟨x0, hx⟩) (some ⟨y0, hy⟩) from
        this q.length x.property y.property q le_rfl
      intro k
      induction k with
      | zero =>
        intro x0 y0 hx hy p hp
        cases p with
        | nil => exact Reachable.refl _
        | cons _ _ => simp at hp
      | succ k ih =>
        intro x0 y0 hx hy p hp
        cases p with
        | nil => exact Reachable.refl _
        | @cons _ w _ hxw rest =>
          by_cases hwS : w ∈ S
          · obtain ⟨s, r, rest', hsS, hrS, hsr, hlt, _, _⟩ := walk_first_exit_S (S := S) rest hwS hy
            have h1 : B.Gsub.Adj (some ⟨x0, hx⟩) none :=
              (B.hsealed w hwS x0 hx hxw.symm).elim (fun h => Or.inl h.2) (fun h => Or.inr h.2)
            have h2 : B.Gsub.Adj none (some ⟨r, hrS⟩) :=
              (B.hsealed s hsS r hrS hsr).elim (fun h => Or.inl h.2) (fun h => Or.inr h.2)
            exact (h1.reachable.trans h2.reachable).trans (ih hrS hy rest' (by rw [Walk.length_cons] at hp; omega))
          · exact (show B.Gsub.Adj (some ⟨x0, hx⟩) (some ⟨w, hwS⟩) from hxw).reachable.trans
              (ih hwS hy rest (by rw [Walk.length_cons] at hp; omega))
    cases u with
    | none =>
      cases v with
      | none => exact Reachable.refl _
      | some y => exact ha_adj.reachable.trans (hreach_some ⟨a, B.ha_not⟩ y)
    | some x =>
      cases v with
      | none => exact (hreach_some x ⟨a, B.ha_not⟩).trans ha_adj.symm.reachable
      | some y => exact hreach_some x y
  · -- `∀ z, (Gsub.induce {z}ᶜ).Connected`
    intro z
    cases z with
    | none =>
      have : Nonempty ({none}ᶜ : Set (Option {z : V // z ∉ S})) :=
        ⟨⟨some ⟨a, B.ha_not⟩, Option.some_ne_none _⟩⟩
      refine ⟨fun ⟨u, hu⟩ ⟨v, hv⟩ => ?_⟩
      cases u with
      | none => exact absurd rfl hu
      | some x =>
        cases v with
        | none => exact absurd rfl hv
        | some y =>
          have hx0 : x.val ∈ ({x₀}ᶜ : Set V) := fun h => x.property (by rw [Set.mem_singleton_iff.mp h]; exact B.hx₀)
          have hy0 : y.val ∈ ({x₀}ᶜ : Set V) := fun h => y.property (by rw [Set.mem_singleton_iff.mp h]; exact B.hx₀)
          obtain ⟨q⟩ := (h2c.2.2 x₀) ⟨x.val, hx0⟩ ⟨y.val, hy0⟩
          let qG : G.Walk x.val y.val := q.map (SimpleGraph.Embedding.induce ({x₀}ᶜ : Set V)).toHom
          have hno0 : ∀ w ∈ qG.support, w ≠ x₀ := by
            intro w hw
            have hw' : w ∈ (q.map (SimpleGraph.Embedding.induce ({x₀}ᶜ : Set V)).toHom).support := hw
            rw [Walk.support_map, List.mem_map] at hw'
            rcases hw' with ⟨⟨u', hu'⟩, _, rfl⟩
            exact hu'
          exact B.reachable_Gsub_of_walk_avoid qG (fun _ _ _ => Option.some_ne_none _) (fun _ => hno0)
    | some z₀ =>
      have hnone_mem : (none : Option {z : V // z ∉ S}) ∈ ({some z₀}ᶜ : Set (Option {z : V // z ∉ S})) := by
        simp only [Set.mem_compl_iff, Set.mem_singleton_iff]; intro h; cases h
      have : Nonempty ({some z₀}ᶜ : Set (Option {z : V // z ∉ S})) := ⟨⟨none, hnone_mem⟩⟩
      refine ⟨fun ⟨u, hu⟩ ⟨v, hv⟩ => ?_⟩
      -- Helper: any two `some x, some y ≠ some z₀` are reachable via `G - z₀.val`!
      have hreach_pair : ∀ (x y : {z : V // z ∉ S}) (hx : some x ≠ some z₀) (hy : some y ≠ some z₀),
          (B.Gsub.induce ({some z₀}ᶜ : Set (Option {z : V // z ∉ S}))).Reachable ⟨some x, hx⟩ ⟨some y, hy⟩ := by
        intro x y hx hy
        have hxz : x.val ∈ ({z₀.val}ᶜ : Set V) := fun h => hx (congrArg some (Subtype.ext (Set.mem_singleton_iff.mp h)))
        have hyz : y.val ∈ ({z₀.val}ᶜ : Set V) := fun h => hy (congrArg some (Subtype.ext (Set.mem_singleton_iff.mp h)))
        obtain ⟨q⟩ := (h2c.2.2 z₀.val) ⟨x.val, hxz⟩ ⟨y.val, hyz⟩
        let qG : G.Walk x.val y.val := q.map (SimpleGraph.Embedding.induce ({z₀.val}ᶜ : Set V)).toHom
        have hav : ∀ w ∈ qG.support, ∀ hw : w ∉ S, some ⟨w, hw⟩ ≠ some z₀ := by
          intro w hw hwS heq
          have hw' : w ∈ (q.map (SimpleGraph.Embedding.induce ({z₀.val}ᶜ : Set V)).toHom).support := hw
          rw [Walk.support_map, List.mem_map] at hw'
          rcases hw' with ⟨⟨u', hu'⟩, _, rfl⟩
          exact hu' (congrArg Subtype.val (Option.some.inj heq))
        exact B.reachable_Gsub_of_walk_avoid qG hav (fun h => False.elim (Option.some_ne_none z₀ h))
      -- Helper: `none` connects to either `some a` or `some b` (whichever ≠ `some z₀`)!
      have hex_ab : ∃ c : {z : V // z ∉ S}, (some c ≠ some z₀) ∧ B.Gsub.Adj none (some c) := by
        by_cases hza : z₀.val = a
        · refine ⟨⟨b, B.hb_not⟩, fun h => B.hab (hza.symm.trans (congrArg Subtype.val (Option.some.inj h)).symm), Or.inr rfl⟩
        · refine ⟨⟨a, B.ha_not⟩, fun h => hza (congrArg Subtype.val (Option.some.inj h)).symm, Or.inl rfl⟩
      obtain ⟨c, hc_ne, hnc⟩ := hex_ab
      have hnc_ind : (B.Gsub.induce ({some z₀}ᶜ : Set (Option {z : V // z ∉ S}))).Adj
          ⟨none, hnone_mem⟩ ⟨some c, hc_ne⟩ := hnc
      cases u with
      | none =>
        cases v with
        | none => exact Reachable.refl _
        | some y => exact hnc_ind.reachable.trans (hreach_pair c y hc_ne hv)
      | some x =>
        cases v with
        | none => exact (hreach_pair x c hu hc_ne).trans hnc_ind.symm.reachable
        | some y => exact hreach_pair x y hu hv

/-- Bridge path `a - x₀ ⇝(pIn)⇝ x₁ - b` through `S`. -/
def bridgeWalk : G.Walk a b := Walk.cons B.h0a.symm (B.pIn.concat B.h1b)

omit [DecidableEq V] in
lemma bridgeWalk_isPath : B.bridgeWalk.IsPath := by
  have hp_cat : (B.pIn.concat B.h1b).IsPath := by
    rw [Walk.isPath_def, Walk.support_concat, List.nodup_append]
    refine ⟨B.hpIn_path.support_nodup, List.nodup_singleton _, fun u hu w hw heq => ?_⟩
    rw [List.mem_singleton] at hw; subst hw; subst heq
    exact B.hb_not (B.hpIn_sub u hu)
  rw [Walk.isPath_def]
  simp only [bridgeWalk, Walk.support_cons, List.nodup_cons]
  refine ⟨fun ha_in => ?_, hp_cat.support_nodup⟩
  rw [Walk.support_concat, List.mem_append, List.mem_singleton] at ha_in
  rcases ha_in with h1 | h2
  · exact B.ha_not (B.hpIn_sub a h1)
  · exact B.hab h2

omit [DecidableEq V] in
lemma bridgeWalk_edges :
    B.bridgeWalk.toSubgraph.edgeSet =
      insert s(a, x₀) (insert s(x₁, b) B.pIn.toSubgraph.edgeSet) := by
  ext e
  simp only [bridgeWalk, Walk.mem_edges_toSubgraph, Walk.edges_cons, Walk.edges_concat,
    List.concat_eq_append, List.mem_cons, List.mem_append, Set.mem_insert_iff]
  tauto

/-- Every vertex `z ∈ S` has EVEN degree in `G`! -/
lemma even_degree_in_S [Fintype V] [DecidableRel G.Adj] {z : V} (hz : z ∈ S) :
    Even (G.degree z) := by
  classical
  let Pbr : PathPiece G := ⟨a, b, B.bridgeWalk, B.bridgeWalk_isPath, B.hab⟩
  let Cpiece : CyclePiece G := ⟨B.v₀, B.cIn, B.hcIn⟩
  have hz_ne_a : z ≠ a := fun h => B.ha_not (h ▸ hz)
  have hz_ne_b : z ≠ b := fun h => B.hb_not (h ▸ hz)
  -- `incEdges` of `G` at `z` = disjoint union of `incEdges Pbr z` and `incEdges Cpiece z`!
  have hdisj_br : Disjoint (incEdges Pbr.walk.toSubgraph z) (incEdges Cpiece.walk.toSubgraph z) := by
    rw [Finset.disjoint_left]
    intro e h1 h2
    simp only [incEdges, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    have h1' : e ∈ insert s(a, x₀) (insert s(x₁, b) B.pIn.toSubgraph.edgeSet) := by
      simpa [Pbr, B.bridgeWalk_edges] using h1.1
    rcases h1' with rfl | rfl | hpIn
    · exact B.ha_not (B.hcIn_sub a (Walk.fst_mem_support_of_mem_edges B.cIn ((Walk.mem_edges_toSubgraph B.cIn).mp h2.1)))
    · exact B.hb_not (B.hcIn_sub b (Walk.snd_mem_support_of_mem_edges B.cIn ((Walk.mem_edges_toSubgraph B.cIn).mp h2.1)))
    · exact Set.disjoint_left.mp B.hdisj_in hpIn h2.1
  have hunion : incEdges (⊤ : G.Subgraph) z =
      incEdges Pbr.walk.toSubgraph z ∪ incEdges Cpiece.walk.toSubgraph z := by
    ext e
    simp only [incEdges, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    constructor
    · rintro ⟨heG, hz_e⟩
      induction e using Sym2.ind with
      | _ u v =>
        have huv : G.Adj u v := heG
        rcases Sym2.mem_iff.mp hz_e with rfl | rfl
        · by_cases hvS : v ∈ S
          · rcases B.hcov_in z hz v hvS huv with hp | hc
            · exact Or.inl ⟨by rw [show Pbr.walk = B.bridgeWalk from rfl, B.bridgeWalk_edges]; exact Or.inr (Or.inr hp), hz_e⟩
            · exact Or.inr ⟨hc, hz_e⟩
          · rcases B.hsealed z hz v hvS huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact Or.inl ⟨by simp [Pbr, B.bridgeWalk_edges, Sym2.eq_swap], hz_e⟩
            · exact Or.inl ⟨by simp [Pbr, B.bridgeWalk_edges], hz_e⟩
        · by_cases huS : u ∈ S
          · rcases B.hcov_in u huS z hz huv with hp | hc
            · exact Or.inl ⟨by rw [show Pbr.walk = B.bridgeWalk from rfl, B.bridgeWalk_edges]; exact Or.inr (Or.inr hp), hz_e⟩
            · exact Or.inr ⟨hc, hz_e⟩
          · rcases B.hsealed z hz u huS huv.symm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact Or.inl ⟨by simp [Pbr, B.bridgeWalk_edges], hz_e⟩
            · exact Or.inl ⟨by simp [Pbr, B.bridgeWalk_edges, Sym2.eq_swap], hz_e⟩
    · rintro (⟨h1, hz_e⟩ | ⟨h2, hz_e⟩)
      · exact ⟨Pbr.walk.toSubgraph.edgeSet_subset h1, hz_e⟩
      · exact ⟨Cpiece.walk.toSubgraph.edgeSet_subset h2, hz_e⟩
  have hdeg_eq : G.degree z = (incEdges (⊤ : G.Subgraph) z).card := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    refine Finset.card_bij (fun w _ => s(z, w)) ?_ ?_ ?_
    · intro w hw
      simp only [SimpleGraph.mem_neighborFinset] at hw
      simp only [incEdges, Finset.mem_filter, Finset.mem_univ, true_and, Sym2.mem_iff, true_or]
      exact ⟨hw, trivial⟩
    · intro w₁ _ w₂ _ heq
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨_, h⟩ | ⟨h1, h2⟩
      · exact h
      · exact h2.trans h1
    · intro e he
      simp only [incEdges, Finset.mem_filter, Finset.mem_univ, true_and] at he
      induction e using Sym2.ind with
      | _ u v =>
        have huv : G.Adj u v := he.1
        rcases Sym2.mem_iff.mp he.2 with rfl | rfl
        · exact ⟨v, by rw [SimpleGraph.mem_neighborFinset]; exact huv, rfl⟩
        · exact ⟨u, by rw [SimpleGraph.mem_neighborFinset]; exact huv.symm, Sym2.eq_swap⟩
  rw [hdeg_eq, hunion, Finset.card_union_of_disjoint hdisj_br]
  have hev_br : Even (incEdges Pbr.walk.toSubgraph z).card := by
    by_cases hz_in : z ∈ Pbr.walk.support
    · rw [card_incEdges_path_internal_eq_two Pbr hz_in hz_ne_a hz_ne_b]; exact even_two
    · change Even (incEdges (Piece.path Pbr).toSubgraph z).card
      rw [card_incEdges_zero_of_not_mem_piece (P := Piece.path Pbr) (by simpa [pieceSupport] using hz_in)]
      exact Even.zero
  have hev_c : Even (incEdges Cpiece.walk.toSubgraph z).card := by
    by_cases hz_in : z ∈ Cpiece.walk.support
    · rw [card_incEdges_cycle_eq_two Cpiece hz_in]; exact even_two
    · change Even (incEdges (Piece.cycle Cpiece).toSubgraph z).card
      rw [card_incEdges_zero_of_not_mem_piece (P := Piece.cycle Cpiece) (by simpa [pieceSupport] using hz_in)]
      exact Even.zero
  exact hev_br.add hev_c

omit B in
/-- Helper: split ANY simple cycle `c` at two distinct vertices `p ≠ q` on `c` into 2 edge-disjoint
simple paths `Q₁ : p ⇝ q` and `Q₂ : q ⇝ p` covering `c` with `endCount = 2` at `{p, q}` only! -/
private lemma cycle_split_at_two_verts {u₀ p q : V} (c : G.Walk u₀ u₀) (hc : c.IsCycle)
    (hp : p ∈ c.support) (hq : q ∈ c.support) (hpq : p ≠ q) :
    ∃ (Q₁ Q₂ : PathPiece G),
      Disjoint Q₁.walk.toSubgraph.edgeSet Q₂.walk.toSubgraph.edgeSet ∧
      Q₁.walk.toSubgraph.edgeSet ∪ Q₂.walk.toSubgraph.edgeSet = c.toSubgraph.edgeSet ∧
      Q₁.fst = p ∧ Q₁.snd = q ∧ Q₂.fst = q ∧ Q₂.snd = p := by
  let c' := c.rotate p hp
  have hc' : c'.IsCycle := hc.rotate hp
  have hc'_edge : c'.toSubgraph.edgeSet = c.toSubgraph.edgeSet :=
    congrArg Subgraph.edgeSet (Walk.toSubgraph_rotate c hp)
  have hq' : q ∈ c'.support := (Walk.mem_support_rotate_iff c p hp).mpr hq
  cases hcons : c' with
  | nil => exact absurd (hcons ▸ hc') Walk.not_isCycle_nil
  | @cons _ x _ hpx r =>
    have hr_path : r.IsPath := ((Walk.cons_isCycle_iff r hpx).mp (hcons ▸ hc')).1
    have hq_r : q ∈ r.support := by
      rw [hcons, Walk.support_cons, List.mem_cons] at hq'
      exact hq'.resolve_left hpq.symm
    let w₁ : G.Walk p q := Walk.cons hpx (r.takeUntil q hq_r)
    let w₂ : G.Walk q p := r.dropUntil q hq_r
    have hsplit : c' = w₁.append w₂ := by
      rw [hcons]
      change Walk.cons hpx r = Walk.cons hpx ((r.takeUntil q hq_r).append (r.dropUntil q hq_r))
      rw [Walk.take_spec r hq_r]
    have hw1_path : w₁.IsPath := by
      rw [Walk.isPath_def, Walk.support_cons, List.nodup_cons]
      have hnd_r : (r.takeUntil q hq_r).support.Nodup := (hr_path.takeUntil hq_r).support_nodup
      refine ⟨fun hp_in => ?_, hnd_r⟩
      have htake_drop : r = (r.takeUntil q hq_r).append (r.dropUntil q hq_r) := (Walk.take_spec r hq_r).symm
      have hnd_all := hr_path.support_nodup
      rw [htake_drop, Walk.support_append, List.nodup_append] at hnd_all
      cases hdrop : r.dropUntil q hq_r with
      | nil => exact hpq rfl
      | cons _ rest_d =>
        have hp_tail : p ∈ (r.dropUntil q hq_r).support.tail := by
          rw [hdrop, Walk.support_cons, List.tail_cons]; exact Walk.end_mem_support rest_d
        exact hnd_all.2.2 p hp_in p hp_tail rfl
    have hw2_path : w₂.IsPath := hr_path.dropUntil hq_r
    have hdisj : Disjoint w₁.toSubgraph.edgeSet w₂.toSubgraph.edgeSet := by
      have hnd := hc'.isTrail.edges_nodup
      rw [hsplit, Walk.edges_append, List.nodup_append] at hnd
      rw [Set.disjoint_left]
      intro e h1 h2
      exact hnd.2.2 e ((Walk.mem_edges_toSubgraph w₁).mp h1) e ((Walk.mem_edges_toSubgraph w₂).mp h2) rfl
    have hunion : w₁.toSubgraph.edgeSet ∪ w₂.toSubgraph.edgeSet = c.toSubgraph.edgeSet := by
      rw [← hc'_edge, hsplit]
      ext e
      simp only [Set.mem_union, Walk.mem_edges_toSubgraph, Walk.edges_append, List.mem_append]
    exact ⟨⟨p, q, w₁, hw1_path, hpq⟩, ⟨q, p, w₂, hw2_path, hpq.symm⟩, hdisj, hunion, rfl, rfl, rfl, rfl⟩

/-- Since `5 ≤ B.cIn.length`, `B.cIn` has TWO completely disjoint 2-path splits `C₁, C₂` whose
even supports `{p₁, q₁}` and `{p₂, q₂}` are BOTH disjoint from `{x₁}` and from each other! -/
lemma exists_two_disjoint_cycle_splits_avoiding_x1 :
    ∃ (p₁ q₁ p₂ q₂ : V) (C₁ C₂ : List (PathPiece G)),
      p₁ ≠ q₁ ∧ p₂ ≠ q₂ ∧ p₁ ∈ S ∧ q₁ ∈ S ∧ p₂ ∈ S ∧ q₂ ∈ S ∧
      p₁ ≠ x₁ ∧ q₁ ≠ x₁ ∧ p₂ ≠ x₁ ∧ q₂ ≠ x₁ ∧
      p₁ ≠ p₂ ∧ p₁ ≠ q₂ ∧ q₁ ≠ p₂ ∧ q₁ ≠ q₂ ∧
      PairwiseEdgeDisj C₁ ∧ edgeUnion C₁ = B.cIn.toSubgraph.edgeSet ∧ C₁.length = 2 ∧
      (∀ z : V, endCount C₁ z = (if z = p₁ then 2 else 0) + (if z = q₁ then 2 else 0)) ∧
      PairwiseEdgeDisj C₂ ∧ edgeUnion C₂ = B.cIn.toSubgraph.edgeSet ∧ C₂.length = 2 ∧
      (∀ z : V, endCount C₂ z = (if z = p₂ then 2 else 0) + (if z = q₂ then 2 else 0)) := by
  let L := B.cIn.support.tail.erase x₁
  have hnd : L.Nodup := B.hcIn.support_nodup.erase x₁
  have hlen_tail : B.cIn.support.tail.length = B.cIn.length := by
    rw [List.length_tail, Walk.length_support]; omega
  have hlen4 : 4 ≤ L.length := by
    by_cases hx : x₁ ∈ B.cIn.support.tail
    · have h1 : L.length = B.cIn.support.tail.length - 1 := List.length_erase_of_mem hx
      have := B.hcIn_len; omega
    · have h1 : L = B.cIn.support.tail := List.erase_of_not_mem hx
      rw [h1, hlen_tail]; have := B.hcIn_len; omega
  have hL_not_x1 : x₁ ∉ L := fun h => by
    have hnd_orig := B.hcIn.support_nodup
    exact (List.Nodup.not_mem_erase hnd_orig) h
  have hL_sub : ∀ z ∈ L, z ∈ B.cIn.support := fun z hz =>
    List.mem_of_mem_tail (List.mem_of_mem_erase hz)
  match hL : L with
  | p₁ :: q₁ :: p₂ :: q₂ :: rest =>
    simp only [List.nodup_cons, List.mem_cons, not_or] at hnd hL_not_x1
    have hp1c : p₁ ∈ B.cIn.support := hL_sub p₁ (by simp)
    have hq1c : q₁ ∈ B.cIn.support := hL_sub q₁ (by simp)
    have hp2c : p₂ ∈ B.cIn.support := hL_sub p₂ (by simp)
    have hq2c : q₂ ∈ B.cIn.support := hL_sub q₂ (by simp)
    obtain ⟨Q₁, Q₂, hd1, hu1, hf1, hs1, hf2, hs2⟩ :=
      cycle_split_at_two_verts B.cIn B.hcIn hp1c hq1c hnd.1.1
    obtain ⟨R₁, R₂, hd2, hu2, rf1, rs1, rf2, rs2⟩ :=
      cycle_split_at_two_verts B.cIn B.hcIn hp2c hq2c hnd.2.2.1.1
    refine ⟨p₁, q₁, p₂, q₂, [Q₁, Q₂], [R₁, R₂],
      hnd.1.1, hnd.2.2.1.1,
      B.hcIn_sub p₁ hp1c, B.hcIn_sub q₁ hq1c, B.hcIn_sub p₂ hp2c, B.hcIn_sub q₂ hq2c,
      Ne.symm hL_not_x1.1, Ne.symm hL_not_x1.2.1, Ne.symm hL_not_x1.2.2.1, Ne.symm hL_not_x1.2.2.2.1,
      hnd.1.2.1, hnd.1.2.2.1, hnd.2.1.1, hnd.2.1.2.1,
      ?_, ?_, rfl, ?_, ?_, ?_, rfl, ?_⟩
    · simpa [PairwiseEdgeDisj] using hd1
    · simp only [edgeUnion, List.mem_cons, List.not_mem_nil, or_false]
      ext e; simp [← hu1]
    · intro z
      simp only [endCount, List.countP_cons, List.countP_nil, hf1, hs1, hf2, hs2]
      by_cases h1 : z = p₁ <;> by_cases h2 : z = q₁ <;> simp [h1, h2, hnd.1.1, Ne.symm hnd.1.1]
    · simpa [PairwiseEdgeDisj] using hd2
    · simp only [edgeUnion, List.mem_cons, List.not_mem_nil, or_false]
      ext e; simp [← hu2]
    · intro z
      simp only [endCount, List.countP_cons, List.countP_nil, rf1, rs1, rf2, rs2]
      by_cases h1 : z = p₂ <;> by_cases h2 : z = q₂ <;> simp [h1, h2, hnd.2.2.1.1, Ne.symm hnd.2.2.1.1]
  | [] | [_] | [_, _] | [_, _, _] => simp at hlen4

/-- Edge-set image map `phi` for lifting edges of `Gsub` into `G \ cIn`:
- `s(some u, some v) ↦ {s(u.val, v.val)}`
- `s(none, some a) ↦ insert s(a, x₀) pIn.toSubgraph.edgeSet`
- `s(none, some b) ↦ {s(b, x₁)}`! -/
def edgeLiftImage (e : Sym2 (Option {z : V // z ∉ S})) : Set (Sym2 V) :=
  Sym2.lift ⟨fun u v =>
    match u, v with
    | some x, some y => {s(x.val, y.val)}
    | none, some y => if y.val = a then insert s(a, x₀) B.pIn.toSubgraph.edgeSet else {s(b, x₁)}
    | some x, none => if x.val = a then insert s(a, x₀) B.pIn.toSubgraph.edgeSet else {s(b, x₁)}
    | none, none => ∅,
    fun u v => by cases u <;> cases v <;> simp [Sym2.eq_swap]⟩ e

lemma edgeLiftImage_disjoint {e₁ e₂ : Sym2 (Option {z : V // z ∉ S})}
    (h1 : e₁ ∈ B.Gsub.edgeSet) (h2 : e₂ ∈ B.Gsub.edgeSet) (hne : e₁ ≠ e₂) :
    Disjoint (B.edgeLiftImage e₁) (B.edgeLiftImage e₂) := by
  induction e₁ using Sym2.ind with
  | _ u₁ v₁ =>
    induction e₂ using Sym2.ind with
    | _ u₂ v₂ =>
      have hadj1 : B.Gsub.Adj u₁ v₁ := h1
      have hadj2 : B.Gsub.Adj u₂ v₂ := h2
      rw [Set.disjoint_left]
      intro e he1 he2
      -- Helper: every edge in `insert s(a, x₀) pIn.edges` has an endpoint in `S` and is ≠ `s(b, x₁)`!
      have ha_has_S : ∀ t ∈ insert s(a, x₀) B.pIn.toSubgraph.edgeSet, ∃ s ∈ S, s ∈ t := by
        rintro t (rfl | hp)
        · exact ⟨x₀, B.hx₀, Sym2.mem_iff.mpr (Or.inr rfl)⟩
        · induction t using Sym2.ind with
          | _ r s =>
            exact ⟨r, B.hpIn_sub r (Walk.fst_mem_support_of_mem_edges B.pIn ((Walk.mem_edges_toSubgraph B.pIn).mp hp)),
              Sym2.mem_iff.mpr (Or.inl rfl)⟩
      have hnone_has_S : ∀ {y : {z : V // z ∉ S}} {t : Sym2 V},
          t ∈ (if y.val = a then insert s(a, x₀) B.pIn.toSubgraph.edgeSet else {s(b, x₁)}) →
          ∃ s ∈ S, s ∈ t := by
        intro y t ht
        split_ifs at ht
        · exact ha_has_S t ht
        · rw [Set.mem_singleton_iff] at ht; subst ht
          exact ⟨x₁, B.hx₁, Sym2.mem_iff.mpr (Or.inr rfl)⟩
      have hb_not_in_a : s(b, x₁) ∉ insert s(a, x₀) B.pIn.toSubgraph.edgeSet := by
        rintro (heq | hp)
        · rw [Sym2.eq_iff] at heq
          rcases heq with ⟨h, _⟩ | ⟨h, _⟩
          · exact B.hab h.symm
          · exact B.hb_not (h ▸ B.hx₀)
        · exact B.hb_not (B.hpIn_sub b (Walk.fst_mem_support_of_mem_edges B.pIn ((Walk.mem_edges_toSubgraph B.pIn).mp hp)))
      have hdisj_none_some : ∀ (y : {z : V // z ∉ S}) (x₂ y₂ : {z : V // z ∉ S}),
          e ∈ (if y.val = a then insert s(a, x₀) B.pIn.toSubgraph.edgeSet else {s(b, x₁)}) →
          e ∈ ({s(x₂.val, y₂.val)} : Set (Sym2 V)) → False := by
        intro y x₂ y₂ h_in h_eq
        rw [Set.mem_singleton_iff] at h_eq; subst h_eq
        obtain ⟨s, hsS, hmem⟩ := hnone_has_S h_in
        rcases Sym2.mem_iff.mp hmem with rfl | rfl
        · exact x₂.property hsS
        · exact y₂.property hsS
      cases u₁ with
      | none =>
        cases v₁ with
        | none => exact False.elim hadj1
        | some y₁ =>
          cases u₂ with
          | none =>
            cases v₂ with
            | none => exact False.elim hadj2
            | some y₂ =>
              dsimp only [edgeLiftImage, Sym2.lift_mk] at he1 he2
              dsimp only [Gsub, contractBlockToVertex] at hadj1 hadj2
              rcases hadj1 with h1a | h1b <;> rcases hadj2 with h2a | h2b
              · exact hne (by congr 1; exact congrArg some (Subtype.ext (h1a.trans h2a.symm)))
              · simp only [h1a, ↓reduceIte, show y₂.val ≠ a from fun h => B.hab (h.symm.trans h2b)] at he1 he2
                exact hb_not_in_a (he2 ▸ he1)
              · simp only [show y₁.val ≠ a from fun h => B.hab (h.symm.trans h1b), ↓reduceIte, h2a] at he1 he2
                exact hb_not_in_a (he1 ▸ he2)
              · exact hne (by congr 1; exact congrArg some (Subtype.ext (h1b.trans h2b.symm)))
          | some x₂ =>
            cases v₂ with
            | none =>
              dsimp only [edgeLiftImage, Sym2.lift_mk] at he1 he2
              dsimp only [Gsub, contractBlockToVertex] at hadj1 hadj2
              rcases hadj1 with h1a | h1b <;> rcases hadj2 with h2a | h2b
              · exact hne (by rw [Sym2.eq_swap]; congr 1; exact congrArg some (Subtype.ext (h1a.trans h2a.symm)))
              · simp only [h1a, ↓reduceIte, show x₂.val ≠ a from fun h => B.hab (h.symm.trans h2b)] at he1 he2
                exact hb_not_in_a (he2 ▸ he1)
              · simp only [show y₁.val ≠ a from fun h => B.hab (h.symm.trans h1b), ↓reduceIte, h2a] at he1 he2
                exact hb_not_in_a (he1 ▸ he2)
              · exact hne (by rw [Sym2.eq_swap]; congr 1; exact congrArg some (Subtype.ext (h1b.trans h2b.symm)))
            | some y₂ =>
              dsimp only [edgeLiftImage, Sym2.lift_mk] at he1 he2
              exact hdisj_none_some y₁ x₂ y₂ he1 he2
      | some x₁' =>
        cases v₁ with
        | none =>
          cases u₂ with
          | none =>
            cases v₂ with
            | none => exact False.elim hadj2
            | some y₂ =>
              dsimp only [edgeLiftImage, Sym2.lift_mk] at he1 he2
              dsimp only [Gsub, contractBlockToVertex] at hadj1 hadj2
              rcases hadj1 with h1a | h1b <;> rcases hadj2 with h2a | h2b
              · exact hne (by rw [Sym2.eq_swap]; congr 1; exact congrArg some (Subtype.ext (h1a.trans h2a.symm)))
              · simp only [h1a, ↓reduceIte, show y₂.val ≠ a from fun h => B.hab (h.symm.trans h2b)] at he1 he2
                exact hb_not_in_a (he2 ▸ he1)
              · simp only [show x₁'.val ≠ a from fun h => B.hab (h.symm.trans h1b), ↓reduceIte, h2a] at he1 he2
                exact hb_not_in_a (he1 ▸ he2)
              · exact hne (by rw [Sym2.eq_swap]; congr 1; exact congrArg some (Subtype.ext (h1b.trans h2b.symm)))
          | some x₂ =>
            cases v₂ with
            | none =>
              dsimp only [edgeLiftImage, Sym2.lift_mk] at he1 he2
              dsimp only [Gsub, contractBlockToVertex] at hadj1 hadj2
              rcases hadj1 with h1a | h1b <;> rcases hadj2 with h2a | h2b
              · exact hne (by congr 1; exact congrArg some (Subtype.ext (h1a.trans h2a.symm)))
              · simp only [h1a, ↓reduceIte, show x₂.val ≠ a from fun h => B.hab (h.symm.trans h2b)] at he1 he2
                exact hb_not_in_a (he2 ▸ he1)
              · simp only [show x₁'.val ≠ a from fun h => B.hab (h.symm.trans h1b), ↓reduceIte, h2a] at he1 he2
                exact hb_not_in_a (he1 ▸ he2)
              · exact hne (by congr 1; exact congrArg some (Subtype.ext (h1b.trans h2b.symm)))
            | some y₂ =>
              dsimp only [edgeLiftImage, Sym2.lift_mk] at he1 he2
              exact hdisj_none_some x₁' x₂ y₂ he1 he2
        | some y₁ =>
          cases u₂ with
          | none =>
            cases v₂ with
            | none => exact False.elim hadj2
            | some y₂ =>
              dsimp only [edgeLiftImage, Sym2.lift_mk] at he1 he2
              exact hdisj_none_some y₂ x₁' y₁ he2 he1
          | some x₂ =>
            cases v₂ with
            | none =>
              dsimp only [edgeLiftImage, Sym2.lift_mk] at he1 he2
              exact hdisj_none_some x₂ x₁' y₁ he2 he1
            | some y₂ =>
              dsimp only [edgeLiftImage, Sym2.lift_mk] at he1 he2
              rw [Set.mem_singleton_iff] at he1 he2
              have h := he1.symm.trans he2
              rw [Sym2.eq_iff] at h
              rcases h with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
              · exact hne (by congr 1; exact congrArg some (Subtype.ext h1'); exact congrArg some (Subtype.ext h2'))
              · exact hne (by rw [Sym2.eq_swap]; congr 1; exact congrArg some (Subtype.ext h2'); exact congrArg some (Subtype.ext h1'))

lemma edgeLiftImage_disjoint_cIn {e : Sym2 (Option {z : V // z ∉ S})}
    (he : e ∈ B.Gsub.edgeSet) :
    Disjoint (B.edgeLiftImage e) B.cIn.toSubgraph.edgeSet := by
  induction e using Sym2.ind with
  | _ u v =>
    rw [Set.disjoint_left]
    intro t ht1 ht2
    cases u with
    | none =>
      cases v with
      | none => exact False.elim he
      | some v' =>
        dsimp only [edgeLiftImage, Sym2.lift_mk] at ht1
        split_ifs at ht1
        · rcases ht1 with rfl | hp
          · exact B.ha_not (B.hcIn_sub a (Walk.fst_mem_support_of_mem_edges B.cIn ((Walk.mem_edges_toSubgraph B.cIn).mp ht2)))
          · exact Set.disjoint_left.mp B.hdisj_in hp ht2
        · rw [Set.mem_singleton_iff] at ht1; subst ht1
          exact B.hb_not (B.hcIn_sub b (Walk.fst_mem_support_of_mem_edges B.cIn ((Walk.mem_edges_toSubgraph B.cIn).mp ht2)))
    | some u' =>
      cases v with
      | none =>
        dsimp only [edgeLiftImage, Sym2.lift_mk] at ht1
        split_ifs at ht1
        · rcases ht1 with rfl | hp
          · exact B.ha_not (B.hcIn_sub a (Walk.fst_mem_support_of_mem_edges B.cIn ((Walk.mem_edges_toSubgraph B.cIn).mp ht2)))
          · exact Set.disjoint_left.mp B.hdisj_in hp ht2
        · rw [Set.mem_singleton_iff] at ht1; subst ht1
          exact B.hb_not (B.hcIn_sub b (Walk.fst_mem_support_of_mem_edges B.cIn ((Walk.mem_edges_toSubgraph B.cIn).mp ht2)))
      | some v' =>
        dsimp only [edgeLiftImage, Sym2.lift_mk] at ht1
        rw [Set.mem_singleton_iff] at ht1; subst ht1
        exact u'.property (B.hcIn_sub u'.val (Walk.fst_mem_support_of_mem_edges B.cIn ((Walk.mem_edges_toSubgraph B.cIn).mp ht2)))

lemma iUnion_edgeLiftImage_union_cIn :
    (⋃ e ∈ B.Gsub.edgeSet, B.edgeLiftImage e) ∪ B.cIn.toSubgraph.edgeSet = G.edgeSet := by
  ext e
  simp only [Set.mem_union, Set.mem_iUnion]
  constructor
  · rintro (⟨e', he', he⟩ | hc)
    · induction e' using Sym2.ind with
      | _ u v =>
        cases u <;> cases v
        · exact False.elim he'
        · dsimp only [edgeLiftImage, Sym2.lift_mk] at he
          split_ifs at he
          · rcases he with rfl | hp
            · exact B.h0a.symm
            · exact B.pIn.toSubgraph.edgeSet_subset hp
          · rw [Set.mem_singleton_iff] at he; subst he; exact B.h1b.symm
        · dsimp only [edgeLiftImage, Sym2.lift_mk] at he
          split_ifs at he
          · rcases he with rfl | hp
            · exact B.h0a.symm
            · exact B.pIn.toSubgraph.edgeSet_subset hp
          · rw [Set.mem_singleton_iff] at he; subst he; exact B.h1b.symm
        · dsimp only [edgeLiftImage, Sym2.lift_mk] at he
          rw [Set.mem_singleton_iff] at he; subst he; exact he'
    · exact B.cIn.toSubgraph.edgeSet_subset hc
  · intro heG
    induction e using Sym2.ind with
    | _ u v =>
      have huv : G.Adj u v := heG
      by_cases huS : u ∈ S <;> by_cases hvS : v ∈ S
      · rcases B.hcov_in u huS v hvS huv with hp | hc
        · refine Or.inl ⟨s(none, some ⟨a, B.ha_not⟩), Or.inl rfl, ?_⟩
          dsimp only [edgeLiftImage, Sym2.lift_mk]
          simp only [↓reduceIte]
          exact Or.inr hp
        · exact Or.inr hc
      · rcases B.hsealed u huS v hvS huv with ⟨hu0, hva⟩ | ⟨hu1, hvb⟩
        · refine Or.inl ⟨s(none, some ⟨a, B.ha_not⟩), Or.inl rfl, ?_⟩
          dsimp only [edgeLiftImage, Sym2.lift_mk]
          simp only [↓reduceIte, hu0, hva]
          exact Or.inl Sym2.eq_swap
        · refine Or.inl ⟨s(none, some ⟨b, B.hb_not⟩), Or.inr rfl, ?_⟩
          dsimp only [edgeLiftImage, Sym2.lift_mk]
          simp only [B.hab.symm, ↓reduceIte, hu1, hvb]
          exact Sym2.eq_swap
      · rcases B.hsealed v hvS u huS huv.symm with ⟨hv0, hua⟩ | ⟨hv1, hub⟩
        · refine Or.inl ⟨s(none, some ⟨a, B.ha_not⟩), Or.inl rfl, ?_⟩
          dsimp only [edgeLiftImage, Sym2.lift_mk]
          simp only [↓reduceIte, hv0, hua]
          exact Or.inl rfl
        · refine Or.inl ⟨s(none, some ⟨b, B.hb_not⟩), Or.inr rfl, ?_⟩
          dsimp only [edgeLiftImage, Sym2.lift_mk]
          simp only [B.hab.symm, ↓reduceIte, hv1, hub]
          exact rfl
      · exact Or.inl ⟨s(some ⟨u, huS⟩, some ⟨v, hvS⟩), huv, by
          dsimp only [edgeLiftImage, Sym2.lift_mk]; rfl⟩

/-- Lift ANY walk `q : Gsub.Walk u v` to a walk `G.Walk (B.liftVert u) (B.liftVert v)` by replacing:
- `some x → some y` by `x.val → y.val`
- `some a → none` by `a → x₀ ⇝(pIn)⇝ x₁`
- `some b → none` by `b → x₁`
- `none → some a` by `x₁ ⇝(pIn.rev)⇝ x₀ → a`
- `none → some b` by `x₁ → b`! -/
def liftWalk :
    ∀ {u v : Option {z : V // z ∉ S}}, B.Gsub.Walk u v → G.Walk (B.liftVert u) (B.liftVert v)
  | _, _, Walk.nil => Walk.nil
  | some x, _, @Walk.cons _ _ _ (some y) _ h rest => Walk.cons h (liftWalk rest)
  | some x, _, @Walk.cons _ _ _ none _ h rest =>
      if hxa : x.val = a then
        (Walk.cons (hxa ▸ B.h0a.symm) B.pIn).append (liftWalk rest)
      else
        have hxb : x.val = b := Or.resolve_left h hxa
        Walk.cons (hxb ▸ B.h1b.symm) (liftWalk rest)
  | none, _, @Walk.cons _ _ _ (some y) _ h rest =>
      if hya : y.val = a then
        (B.pIn.reverse.concat (hya ▸ B.h0a)).append (liftWalk rest)
      else
        have hyb : y.val = b := Or.resolve_left h hya
        Walk.cons (hyb ▸ B.h1b) (liftWalk rest)
  | none, _, @Walk.cons _ _ _ none _ h _ => False.elim h

lemma liftWalk_edges {u v : Option {z : V // z ∉ S}} (q : B.Gsub.Walk u v) :
    (B.liftWalk q).toSubgraph.edgeSet = ⋃ e ∈ q.toSubgraph.edgeSet, B.edgeLiftImage e := by
  induction q with
  | nil => simp [liftWalk]
  | @cons x y z hxy rest ih =>
    have hcons_u : (⋃ e ∈ (Walk.cons hxy rest).toSubgraph.edgeSet, B.edgeLiftImage e) =
        B.edgeLiftImage s(x, y) ∪ ⋃ e ∈ rest.toSubgraph.edgeSet, B.edgeLiftImage e := by
      ext e
      simp only [Set.mem_iUnion, Set.mem_union, Walk.mem_edges_toSubgraph, Walk.edges_cons, List.mem_cons]
      constructor
      · rintro ⟨e', rfl | hr, he⟩
        · exact Or.inl he
        · exact Or.inr ⟨e', hr, he⟩
      · rintro (he | ⟨e', hr, he⟩)
        · exact ⟨s(x, y), Or.inl rfl, he⟩
        · exact ⟨e', Or.inr hr, he⟩
    rw [hcons_u, ← ih]
    cases x with
    | none =>
      cases y with
      | none => exact False.elim hxy
      | some y' =>
        dsimp only [liftWalk, edgeLiftImage, Sym2.lift_mk]
        split_ifs with hya
        · ext e
          simp only [Walk.mem_edges_toSubgraph, Walk.edges_append, Walk.edges_concat,
            Walk.edges_reverse, List.concat_eq_append, List.mem_append, List.mem_reverse,
            List.mem_singleton, Set.mem_union, Set.mem_insert_iff]
          subst hya
          constructor
          · rintro ((h | rfl) | h)
            · exact Or.inl (Or.inr h)
            · exact Or.inl (Or.inl Sym2.eq_swap)
            · exact Or.inr h
          · rintro ((rfl | h) | h)
            · exact Or.inl (Or.inr Sym2.eq_swap)
            · exact Or.inl (Or.inl h)
            · exact Or.inr h
        · have hyb : y'.val = b := hxy.resolve_left hya
          ext e
          simp only [Walk.mem_edges_toSubgraph, Walk.edges_cons, List.mem_cons, Set.mem_union,
            Set.mem_singleton_iff]
          subst hyb
          constructor
          · rintro (rfl | h)
            · exact Or.inl Sym2.eq_swap
            · exact Or.inr h
          · rintro (rfl | h)
            · exact Or.inl Sym2.eq_swap
            · exact Or.inr h
    | some x' =>
      cases y with
      | none =>
        dsimp only [liftWalk, edgeLiftImage, Sym2.lift_mk]
        split_ifs with hxa
        · ext e
          simp only [Walk.mem_edges_toSubgraph, Walk.edges_append, Walk.edges_cons,
            List.mem_append, List.mem_cons, Set.mem_union, Set.mem_insert_iff]
          subst hxa; tauto
        · have hxb : x'.val = b := hxy.resolve_left hxa
          ext e
          simp only [Walk.mem_edges_toSubgraph, Walk.edges_cons, List.mem_cons, Set.mem_union,
            Set.mem_singleton_iff]
          subst hxb; tauto
      | some y' =>
        dsimp only [liftWalk, edgeLiftImage, Sym2.lift_mk]
        have hxyG : G.Adj x'.val y'.val := hxy
        change (Walk.cons hxyG (B.liftWalk rest)).toSubgraph.edgeSet = _
        ext e
        simp only [Walk.mem_edges_toSubgraph, Walk.edges_cons, List.mem_cons, Set.mem_union,
          Set.mem_singleton_iff]

/-- Vertices of `B.liftWalk q` when `none ∉ q.support` are simply `q.support.map B.liftVert`! -/
lemma liftWalk_support_of_not_mem_none {u v : Option {z : V // z ∉ S}} (q : B.Gsub.Walk u v)
    (hno : none ∉ q.support) :
    (B.liftWalk q).support = q.support.map B.liftVert := by
  induction q with
  | nil => simp [liftWalk]
  | @cons x y z hxy rest ih =>
    rw [Walk.support_cons, List.mem_cons, not_or] at hno
    cases x with
    | none => exact absurd rfl hno.1
    | some x' =>
      cases y with
      | none => exact absurd (Walk.start_mem_support rest) hno.2
      | some y' =>
        dsimp only [liftWalk]
        have hxyG : G.Adj x'.val y'.val := hxy
        change (Walk.cons hxyG (B.liftWalk rest)).support = _
        rw [Walk.support_cons, Walk.support_cons, List.map_cons, ih hno.2]

/-- `liftWalk` preserves `IsPath` for EVERY simple path `q` of `Gsub`! -/
lemma liftWalk_isPath {u v : Option {z : V // z ∉ S}} {q : B.Gsub.Walk u v} (hq : q.IsPath) :
    (B.liftWalk q).IsPath := by
  have hno_none : ∀ {s t : Option {z : V // z ∉ S}} (p : B.Gsub.Walk s t),
      p.IsPath → none ∉ p.support →
      (B.liftWalk p).support.Nodup ∧ (∀ w ∈ (B.liftWalk p).support, w ∉ S) := by
    intro s t p hp hno
    rw [B.liftWalk_support_of_not_mem_none p hno]
    refine ⟨hp.support_nodup.map B.liftVert_injective, ?_⟩
    intro w hw
    rcases List.mem_map.mp hw with ⟨x, hx, rfl⟩
    cases x with
    | none => exact absurd hx hno
    | some x' => exact x'.property
  have hlift_append : ∀ {s t r : Option {z : V // z ∉ S}} (p₁ : B.Gsub.Walk s t) (p₂ : B.Gsub.Walk t r),
      B.liftWalk (p₁.append p₂) = (B.liftWalk p₁).append (B.liftWalk p₂) := by
    intro s t r p₁ p₂
    induction p₁ with
    | nil => rfl
    | @cons x y z hxy rest ih =>
      cases x <;> cases y
      · exact False.elim hxy
      · dsimp only [Walk.cons_append, liftWalk]
        split_ifs <;> rw [ih]
        · exact Walk.append_assoc _ _ _
        · rfl
      · dsimp only [Walk.cons_append, liftWalk]
        split_ifs <;> rw [ih]
        · rw [Walk.cons_append, Walk.append_assoc]
        · rfl
      · dsimp only [Walk.cons_append, liftWalk]
        rw [ih]; rfl
  by_cases hnone : none ∈ q.support
  · -- Split `q` at `none`: `q = q₁.append q₂` where `q₁ : u ⇝ none`, `q₂ : none ⇝ v`!
    let q₁ : B.Gsub.Walk u none := q.takeUntil none hnone
    let q₂ : B.Gsub.Walk none v := q.dropUntil none hnone
    have hsplit : q = q₁.append q₂ := (Walk.take_spec q hnone).symm
    have hq1_path : q₁.IsPath := hq.takeUntil hnone
    have hq2_path : q₂.IsPath := hq.dropUntil hnone
    have hnd_q := hq.support_nodup
    rw [hsplit, Walk.support_append, List.nodup_append] at hnd_q
    rw [hsplit, hlift_append]
    -- Case split on whether `q₁` is nil (`u = none`) and whether `q₂` is nil (`v = none`)!
    cases hq2_eq : q₂ with
    | nil =>
      -- `q₂ = nil`: only `q₁` remains!
      rw [liftWalk, Walk.append_nil]
      cases hq1_rev : q₁.reverse with
      | nil =>
        have hq1_nil : q₁ = Walk.nil := by
          have := congrArg Walk.reverse hq1_rev; rwa [Walk.reverse_reverse] at this
        rw [hq1_nil]; exact Walk.IsPath.nil
      | @cons _ y _ hny r =>
        cases y with
        | none => exact False.elim hny
        | some y' =>
          have hq1_cat : q₁ = r.reverse.append (Walk.cons hny.symm Walk.nil) := by
            have := congrArg Walk.reverse hq1_rev
            rw [Walk.reverse_reverse, Walk.reverse_cons] at this
            exact this
          have hr_nd : r.reverse.support.Nodup ∧ none ∉ r.reverse.support := by
            have h1 := (hq1_cat ▸ hq1_path).support_nodup
            rw [Walk.support_append, Walk.support_cons, Walk.support_nil, List.tail_cons,
              List.nodup_append] at h1
            exact ⟨h1.1, fun hm => h1.2.2 none hm none List.mem_cons_self rfl⟩
          have hr_path : r.reverse.IsPath := by rw [Walk.isPath_def]; exact hr_nd.1
          obtain ⟨hrr_nd, hrr_notS⟩ := hno_none r.reverse hr_path hr_nd.2
          rw [hq1_cat, hlift_append, Walk.isPath_def, Walk.support_append, List.nodup_append]
          dsimp only [liftWalk]
          split_ifs with hya
          · rw [Walk.append_nil, Walk.support_cons, List.tail_cons]
            exact ⟨hrr_nd, B.hpIn_path.support_nodup, fun w hw1 w2 hw2 heq =>
              hrr_notS w hw1 (heq ▸ B.hpIn_sub w2 hw2)⟩
          · rw [Walk.support_cons, Walk.support_nil, List.tail_cons]
            exact ⟨hrr_nd, List.nodup_singleton _, fun w hw1 w2 hw2 heq => by
              rw [List.mem_singleton] at hw2; subst hw2; subst heq
              exact hrr_notS w hw1 B.hx₁⟩
    | @cons _ y _ hny r2 =>
      cases y with
      | none => exact False.elim hny
      | some y' =>
        have hr2_nd : r2.support.Nodup ∧ none ∉ r2.support := by
          have h1 := (hq2_eq ▸ hq2_path).support_nodup
          rw [Walk.support_cons, List.nodup_cons] at h1
          exact ⟨h1.2, h1.1⟩
        have hr2_path : r2.IsPath := by rw [Walk.isPath_def]; exact hr2_nd.1
        obtain ⟨hr2_lift_nd, hr2_notS⟩ := hno_none r2 hr2_path hr2_nd.2
        cases hq1_rev : q₁.reverse with
        | nil =>
          -- `q₁ = nil`, `q₂ = cons hny r2`!
          have hq1_nil : q₁ = Walk.nil := by
            have := congrArg Walk.reverse hq1_rev; rwa [Walk.reverse_reverse] at this
          rw [hq1_nil, liftWalk, Walk.nil_append, Walk.isPath_def]
          dsimp only [liftWalk]
          split_ifs with hya
          · rw [Walk.support_append, Walk.support_concat, List.nodup_append]
            have hcat_nd : (B.pIn.reverse.support ++ [y'.val]).Nodup := by
              rw [List.nodup_append]
              refine ⟨B.hpIn_path.reverse.support_nodup, List.nodup_singleton _, fun w hw1 w2 hw2 heq => ?_⟩
              rw [List.mem_singleton] at hw2; subst hw2; subst heq
              rw [Walk.support_reverse, List.mem_reverse] at hw1
              exact y'.property (B.hpIn_sub y'.val hw1)
            refine ⟨hcat_nd, hr2_lift_nd.tail, fun w hw1 w2 hw2 heq => ?_⟩
            subst heq
            rw [List.mem_append, List.mem_singleton] at hw1
            rcases hw1 with hrev | rfl
            · rw [Walk.support_reverse, List.mem_reverse] at hrev
              exact hr2_notS w (List.mem_of_mem_tail hw2) (B.hpIn_sub w hrev)
            · have hcons := (Walk.cons_tail_support (B.liftWalk r2)).symm
              rw [hcons, List.nodup_cons] at hr2_lift_nd
              exact hr2_lift_nd.1 hw2
          · rw [Walk.support_cons, List.nodup_cons]
            exact ⟨fun h => hr2_notS x₁ h B.hx₁, hr2_lift_nd⟩
        | @cons _ x _ hnx r1 =>
          -- BOTH `q₁` and `q₂` non-nil: `x' ≠ y'` so ONE is `a` and the OTHER is `b`!
          cases x with
          | none => exact False.elim hnx
          | some x' =>
            have hq1_cat : q₁ = r1.reverse.append (Walk.cons hnx.symm Walk.nil) := by
              have := congrArg Walk.reverse hq1_rev
              rw [Walk.reverse_reverse, Walk.reverse_cons] at this
              exact this
            have hr1_nd : r1.reverse.support.Nodup ∧ none ∉ r1.reverse.support := by
              have h1 := (hq1_cat ▸ hq1_path).support_nodup
              rw [Walk.support_append, Walk.support_cons, Walk.support_nil, List.tail_cons,
                List.nodup_append] at h1
              exact ⟨h1.1, fun hm => h1.2.2 none hm none List.mem_cons_self rfl⟩
            have hr1_path : r1.reverse.IsPath := by rw [Walk.isPath_def]; exact hr1_nd.1
            obtain ⟨hr1_lift_nd, hr1_notS⟩ := hno_none r1.reverse hr1_path hr1_nd.2
            -- `r1.reverse` and `r2` have disjoint supports in `Gsub`, hence their lifts are disjoint in `G`!
            have hr12_disj : ∀ w₁ ∈ (B.liftWalk r1.reverse).support, ∀ w₂ ∈ (B.liftWalk r2).support, w₁ ≠ w₂ := by
              intro w₁ hw1 w₂ hw2 heq
              rw [B.liftWalk_support_of_not_mem_none r1.reverse hr1_nd.2, List.mem_map] at hw1
              rw [B.liftWalk_support_of_not_mem_none r2 hr2_nd.2, List.mem_map] at hw2
              rcases hw1 with ⟨u₁, hu1, rfl⟩
              rcases hw2 with ⟨u₂, hu2, h2eq⟩
              have hu12 : u₁ = u₂ := B.liftVert_injective (heq.trans h2eq.symm)
              subst hu12
              have hu1_q1 : u₁ ∈ q₁.support := by
                rw [hq1_cat, Walk.support_append]; exact List.mem_append_left _ hu1
              have hu1_q2t : u₁ ∈ q₂.support.tail := by
                rw [hq2_eq, Walk.support_cons, List.tail_cons]; exact hu2
              exact hnd_q.2.2 u₁ hu1_q1 u₁ hu1_q2t rfl
            -- `x'.val ≠ y'.val`!
            have hxy_ne : x'.val ≠ y'.val :=
              hr12_disj x'.val (Walk.end_mem_support (B.liftWalk r1.reverse))
                y'.val (Walk.start_mem_support (B.liftWalk r2))
            -- Now rewrite `liftWalk q₁ ++ liftWalk q₂`!
            rw [hq1_cat, hlift_append, ← Walk.append_assoc, Walk.isPath_def]
            dsimp only [liftWalk]
            by_cases hxa : x'.val = a
            · have hya : y'.val ≠ a := fun h => hxy_ne (hxa.trans h.symm)
              simp only [hxa, hya, ↓reduceDIte, Walk.append_nil]
              rw [Walk.support_append, Walk.support_append, Walk.support_cons, Walk.support_cons,
                List.tail_cons, List.cons_append, List.tail_cons, List.nodup_append, List.nodup_append]
              refine ⟨hr1_lift_nd, ⟨B.hpIn_path.support_nodup, hr2_lift_nd, fun w₁ hw1 w₂ hw2 heq =>
                hr2_notS w₂ hw2 (heq ▸ B.hpIn_sub w₁ hw1)⟩, fun w₁ hw1 w₂ hw2 heq => ?_⟩
              rw [List.mem_append] at hw2
              rcases hw2 with h1 | h1
              · exact hr1_notS w₁ hw1 (heq ▸ B.hpIn_sub w₂ h1)
              · exact hr12_disj w₁ hw1 w₂ h1 heq
            · have hxb : x'.val = b := hnx.resolve_left hxa
              have hya : y'.val = a := hny.resolve_right (fun hyb => hxy_ne (hxb.trans hyb.symm))
              simp only [hxa, hya, ↓reduceDIte, Walk.cons_append, Walk.nil_append]
              rw [Walk.support_append, Walk.support_cons, List.tail_cons,
                Walk.support_append, Walk.support_concat, List.nodup_append]
              have hcat_nd : (B.pIn.reverse.support ++ [y'.val]).Nodup := by
                rw [List.nodup_append]
                refine ⟨B.hpIn_path.reverse.support_nodup, List.nodup_singleton _, fun w hw1 w2 hw2 heq => ?_⟩
                rw [List.mem_singleton] at hw2; subst hw2; subst heq
                rw [Walk.support_reverse, List.mem_reverse] at hw1
                exact y'.property (B.hpIn_sub y'.val hw1)
              have hmid_nd : (B.pIn.reverse.support ++ [y'.val] ++ (B.liftWalk r2).support.tail).Nodup := by
                rw [List.nodup_append]
                refine ⟨hcat_nd, hr2_lift_nd.tail, fun w₁ hw1 w₂ hw2 heq => ?_⟩
                subst heq
                rw [List.mem_append, List.mem_singleton] at hw1
                rcases hw1 with hrev | rfl
                · rw [Walk.support_reverse, List.mem_reverse] at hrev
                  exact hr2_notS w₁ (List.mem_of_mem_tail hw2) (B.hpIn_sub w₁ hrev)
                · have hcons := (Walk.cons_tail_support (B.liftWalk r2)).symm
                  rw [hcons, List.nodup_cons] at hr2_lift_nd
                  exact hr2_lift_nd.1 hw2
              refine ⟨hr1_lift_nd, hmid_nd, fun w₁ hw1 w₂ hw2 heq => ?_⟩
              rw [List.mem_append, List.mem_append, List.mem_singleton] at hw2
              rcases hw2 with (hrev | rfl) | htl
              · rw [Walk.support_reverse, List.mem_reverse] at hrev
                exact hr1_notS w₁ hw1 (heq ▸ B.hpIn_sub w₂ hrev)
              · exact hr12_disj w₁ hw1 y'.val (Walk.start_mem_support (B.liftWalk r2)) heq
              · exact hr12_disj w₁ hw1 w₂ (List.mem_of_mem_tail htl) heq
  · rw [Walk.isPath_def]
    exact (hno_none q hq hnone).1

/-- Piece-by-piece lift `PathPiece B.Gsub → PathPiece G`! -/
def liftPiece (P : PathPiece B.Gsub) : PathPiece G where
  fst := B.liftVert P.fst
  snd := B.liftVert P.snd
  walk := B.liftWalk P.walk
  isPath := B.liftWalk_isPath P.isPath
  ne_ends := fun h => P.ne_ends (B.liftVert_injective h)

/-- Lifting an entire path-list decomposition `L'` of `Gsub` gives a pairwise edge-disjoint list
of length `L'.length` covering `G \ cIn`, with endpoints pushed forward by `B.liftVert`! -/
lemma liftList_decomp {L' : List (PathPiece B.Gsub)} (hL' : IsPathListDecomp B.Gsub L') :
    PairwiseEdgeDisj (L'.map B.liftPiece) ∧
    Disjoint (edgeUnion (L'.map B.liftPiece)) B.cIn.toSubgraph.edgeSet ∧
    edgeUnion (L'.map B.liftPiece) ∪ B.cIn.toSubgraph.edgeSet = G.edgeSet ∧
    (∀ z : V, (hz : z ∉ S) → endCount (L'.map B.liftPiece) z = endCount L' (some ⟨z, hz⟩)) ∧
    endCount (L'.map B.liftPiece) x₁ = endCount L' none ∧
    (∀ z ∈ S, z ≠ x₁ → endCount (L'.map B.liftPiece) z = 0) := by
  have hpw : PairwiseEdgeDisj (L'.map B.liftPiece) := by
    rw [PairwiseEdgeDisj, List.pairwise_map]
    refine hL'.1.imp fun {P Q} hPQ => ?_
    change Disjoint (B.liftWalk P.walk).toSubgraph.edgeSet (B.liftWalk Q.walk).toSubgraph.edgeSet
    rw [B.liftWalk_edges, B.liftWalk_edges, Set.disjoint_left]
    intro e h1 h2
    rcases Set.mem_iUnion₂.mp h1 with ⟨e₁, he₁, ht1⟩
    rcases Set.mem_iUnion₂.mp h2 with ⟨e₂, he₂, ht2⟩
    have hne : e₁ ≠ e₂ := fun heq => Set.disjoint_left.mp hPQ he₁ (heq ▸ he₂)
    exact Set.disjoint_left.mp (B.edgeLiftImage_disjoint (P.walk.toSubgraph.edgeSet_subset he₁)
      (Q.walk.toSubgraph.edgeSet_subset he₂) hne) ht1 ht2
  have hunion_eq : edgeUnion (L'.map B.liftPiece) = ⋃ e ∈ B.Gsub.edgeSet, B.edgeLiftImage e := by
    ext e
    simp only [edgeUnion, Set.mem_iUnion, List.mem_map]
    constructor
    · rintro ⟨_, ⟨P, hP, rfl⟩, he⟩
      change e ∈ (B.liftWalk P.walk).toSubgraph.edgeSet at he
      rw [B.liftWalk_edges] at he
      rcases Set.mem_iUnion₂.mp he with ⟨e', he', ht⟩
      exact ⟨e', P.walk.toSubgraph.edgeSet_subset he', ht⟩
    · rintro ⟨e', he', ht⟩
      rw [← hL'.2] at he'
      rcases Set.mem_iUnion₂.mp he' with ⟨P, hP, heP⟩
      refine ⟨B.liftPiece P, ⟨P, hP, rfl⟩, ?_⟩
      change e ∈ (B.liftWalk P.walk).toSubgraph.edgeSet
      rw [B.liftWalk_edges]
      exact Set.mem_iUnion₂.mpr ⟨e', heP, ht⟩
  have hdisj_c : Disjoint (edgeUnion (L'.map B.liftPiece)) B.cIn.toSubgraph.edgeSet := by
    rw [hunion_eq, Set.disjoint_left]
    intro e h1 h2
    rcases Set.mem_iUnion₂.mp h1 with ⟨e', he', ht⟩
    exact Set.disjoint_left.mp (B.edgeLiftImage_disjoint_cIn he') ht h2
  have hcov : edgeUnion (L'.map B.liftPiece) ∪ B.cIn.toSubgraph.edgeSet = G.edgeSet := by
    rw [hunion_eq, B.iUnion_edgeLiftImage_union_cIn]
  have hend_of : ∀ (u : Option {z : V // z ∉ S}),
      endCount (L'.map B.liftPiece) (B.liftVert u) = endCount L' u := by
    intro u
    simp only [endCount, List.countP_map]
    refine List.countP_congr fun P _ => ?_
    simp [Function.comp, liftPiece, B.liftVert_injective.eq_iff]
  have hend_S : ∀ z ∈ S, z ≠ x₁ → endCount (L'.map B.liftPiece) z = 0 := by
    intro z hz hne
    have hne_lv : ∀ u : Option {z : V // z ∉ S}, z ≠ B.liftVert u := by
      intro u; cases u with
      | none => exact hne
      | some u' => exact fun h => u'.property ((show z = u'.val from h) ▸ hz)
    rw [endCount, List.countP_map, List.countP_eq_zero]
    intro P _
    simp [Function.comp, liftPiece, hne_lv P.fst, hne_lv P.snd]
  exact ⟨hpw, hdisj_c, hcov, fun z hz => hend_of (some ⟨z, hz⟩), hend_of none, hend_S⟩

/-- Helper: lift a single clean decomposition `L'` of `Gsub` using a 2-path split `C` of `cIn`
whose endpoints `{p, q}` avoid `x₁`! -/
lemma lift_clean_one [Fintype V] [DecidableRel G.Adj]
    {L' : List (PathPiece B.Gsub)} (hclean' : IsCleanDecomp B.Gsub L')
    {C : List (PathPiece G)} {p q : V}
    (hpq : p ≠ q) (hpS : p ∈ S) (hqS : q ∈ S) (hpx1 : p ≠ x₁) (hqx1 : q ≠ x₁)
    (hC_pw : PairwiseEdgeDisj C) (hC_u : edgeUnion C = B.cIn.toSubgraph.edgeSet)
    (hC_end : ∀ z : V, endCount C z = (if z = p then 2 else 0) + (if z = q then 2 else 0)) :
    IsCleanDecomp G (L'.map B.liftPiece ++ C) ∧
    (∀ z : V, (hz : z ∉ S) → (z ∈ evenSupport G (L'.map B.liftPiece ++ C) ↔
      some ⟨z, hz⟩ ∈ evenSupport B.Gsub L')) ∧
    (x₁ ∈ evenSupport G (L'.map B.liftPiece ++ C) ↔ none ∈ evenSupport B.Gsub L') ∧
    (∀ z ∈ S, z ≠ x₁ → (z ∈ evenSupport G (L'.map B.liftPiece ++ C) ↔ z = p ∨ z = q)) := by
  obtain ⟨hL_pw, hL_disj, hL_cov, hend_out, hend_x1, hend_S⟩ := B.liftList_decomp hclean'.1
  have hDecomp : IsPathListDecomp G (L'.map B.liftPiece ++ C) := by
    refine ⟨?_, ?_⟩
    · rw [PairwiseEdgeDisj, List.pairwise_append]
      refine ⟨hL_pw, hC_pw, fun P hP Q hQ => ?_⟩
      rw [Set.disjoint_left]
      intro e heP heQ
      exact Set.disjoint_left.mp hL_disj (Set.mem_iUnion₂.mpr ⟨P, hP, heP⟩)
        (hC_u ▸ Set.mem_iUnion₂.mpr ⟨Q, hQ, heQ⟩)
    · rw [edgeUnion_append, hC_u, hL_cov]
  have hend_app : ∀ z : V, endCount (L'.map B.liftPiece ++ C) z =
      endCount (L'.map B.liftPiece) z + endCount C z := fun z => by
    simp [endCount, List.countP_append]
  have hClean : IsCleanDecomp G (L'.map B.liftPiece ++ C) := by
    refine ⟨hDecomp, ?_, ?_⟩
    · intro z hodd
      have hz_not : z ∉ S := fun hzS => (Nat.not_even_iff_odd.mpr hodd) (B.even_degree_in_S hzS)
      have hzp : z ≠ p := fun h => hz_not (h ▸ hpS)
      have hzq : z ≠ q := fun h => hz_not (h ▸ hqS)
      rw [hend_app, hend_out z hz_not, hC_end z]
      simp only [hzp, hzq, ↓reduceIte, add_zero]
      exact hclean'.2.1 (some ⟨z, hz_not⟩) (by rw [B.degree_Gsub_some]; exact hodd)
    · intro z hev
      by_cases hzS : z ∈ S
      · rw [hend_app, hC_end z]
        by_cases hzx1 : z = x₁
        · subst hzx1
          rw [hend_x1]
          simp only [hpx1.symm, hqx1.symm, ↓reduceIte, add_zero]
          exact hclean'.2.2 none (by rw [B.degree_Gsub_none]; exact even_two)
        · rw [hend_S z hzS hzx1, zero_add]
          by_cases hzp : z = p
          · subst hzp; simp [hpq]
          · by_cases hzq : z = q <;> simp [hzp, hzq, hpq.symm]
      · have hzp : z ≠ p := fun h => hzS (h ▸ hpS)
        have hzq : z ≠ q := fun h => hzS (h ▸ hqS)
        rw [hend_app, hend_out z hzS, hC_end z]
        simp only [hzp, hzq, ↓reduceIte, add_zero]
        exact hclean'.2.2 (some ⟨z, hzS⟩) (by rw [B.degree_Gsub_some]; exact hev)
  refine ⟨hClean, ?_, ?_, ?_⟩
  · intro z hz
    have hzp : z ≠ p := fun h => hz (h ▸ hpS)
    have hzq : z ≠ q := fun h => hz (h ▸ hqS)
    simp only [mem_evenSupport, hend_app, hend_out z hz, hC_end z, hzp, hzq, ↓reduceIte, add_zero,
      B.degree_Gsub_some ⟨z, hz⟩]
  · simp only [mem_evenSupport, hend_app, hend_x1, hC_end x₁, hpx1.symm, hqx1.symm, ↓reduceIte,
      add_zero, B.degree_Gsub_none, even_two, true_and, B.even_degree_in_S B.hx₁]
  · intro z hz hne
    simp only [mem_evenSupport, hend_app, hend_S z hz hne, zero_add, hC_end z,
      B.even_degree_in_S hz, true_and]
    by_cases hzp : z = p
    · subst hzp; simp [hpq]
    · by_cases hzq : z = q <;> simp [hzp, hzq, hpq.symm]

end IsSealedCycleBlock5

/-- **Theorem 2A (`erdos_583_sealed_block5_lift` — ALL `Δ`, BOTH `G.Adj a b` AND `¬G.Adj a b`!):**
Any path decomposition of `G / S` of length `≤ (|V(G/S)| + 1) / 2` lifts to a path decomposition
of `G` of length `≤ (|V(G)| + 1) / 2` (using `+2` paths for `cIn` and `|V(G/S)| ≤ |V(G)| - 4`)! -/
theorem erdos_583_sealed_block5_lift [Fintype V]
    {G : SimpleGraph V} {S : Finset V} {a b x₀ x₁ : V}
    (B : IsSealedCycleBlock5 G S a b x₀ x₁)
    {L' : List (PathPiece B.Gsub)}
    (hL' : IsPathListDecomp B.Gsub L')
    (hlen' : L'.length ≤ (Fintype.card (Option {z : V // z ∉ S}) + 1) / 2) :
    ∃ L : List (PathPiece G),
      IsPathListDecomp G L ∧ L.length ≤ (Fintype.card V + 1) / 2 := by
  obtain ⟨_, _, _, _, C₁, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    hC1_pw, hC1_u, hC1_len, _, _, _, _, _⟩ := B.exists_two_disjoint_cycle_splits_avoiding_x1
  obtain ⟨hL_pw, hL_disj, hL_cov, _, _, _⟩ := B.liftList_decomp hL'
  refine ⟨L'.map B.liftPiece ++ C₁, ⟨?_, ?_⟩, ?_⟩
  · rw [PairwiseEdgeDisj, List.pairwise_append]
    refine ⟨hL_pw, hC1_pw, fun P hP Q hQ => ?_⟩
    rw [Set.disjoint_left]
    intro e heP heQ
    exact Set.disjoint_left.mp hL_disj (Set.mem_iUnion₂.mpr ⟨P, hP, heP⟩)
      (hC1_u ▸ Set.mem_iUnion₂.mpr ⟨Q, hQ, heQ⟩)
  · rw [edgeUnion_append, hC1_u, hL_cov]
  · rw [List.length_append, List.length_map, hC1_len]
    have hcard := IsSealedCycleBlock5.card_Gsub (S := S)
    have h5 := B.five_le_card_S
    omega

/-- **Theorem 2B (`hasCleanPair_sealed_block5_lift` — ALL `Δ`, BOTH `G.Adj a b` AND `¬G.Adj a b`!):**
`HasCleanPair (G / S)` immediately lifts to `HasCleanPair G`! -/
theorem hasCleanPair_sealed_block5_lift [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {S : Finset V} {a b x₀ x₁ : V}
    (B : IsSealedCycleBlock5 G S a b x₀ x₁)
    (hcp' : HasCleanPair B.Gsub) :
    HasCleanPair G := by
  obtain ⟨L₁', L₂', hc1', hc2', hdisj'⟩ := hcp'
  obtain ⟨p₁, q₁, p₂, q₂, C₁, C₂, hpq1, hpq2, hp1S, hq1S, hp2S, hq2S,
    hp1x, hq1x, hp2x, hq2x, h13, h14, h23, h24,
    hC1_pw, hC1_u, _, hC1_end, hC2_pw, hC2_u, _, hC2_end⟩ :=
    B.exists_two_disjoint_cycle_splits_avoiding_x1
  obtain ⟨hClean1, hout1, hx1_1, hS1⟩ :=
    B.lift_clean_one hc1' hpq1 hp1S hq1S hp1x hq1x hC1_pw hC1_u hC1_end
  obtain ⟨hClean2, hout2, hx1_2, hS2⟩ :=
    B.lift_clean_one hc2' hpq2 hp2S hq2S hp2x hq2x hC2_pw hC2_u hC2_end
  refine ⟨L₁'.map B.liftPiece ++ C₁, L₂'.map B.liftPiece ++ C₂, hClean1, hClean2, ?_⟩
  rw [Finset.disjoint_left]
  intro z hz1 hz2
  by_cases hzS : z ∈ S
  · by_cases hzx1 : z = x₁
    · subst hzx1
      exact Finset.disjoint_left.mp hdisj' (hx1_1.mp hz1) (hx1_2.mp hz2)
    · rcases (hS1 z hzS hzx1).mp hz1 with rfl | rfl <;>
      rcases (hS2 z hzS hzx1).mp hz2 with h | h
      · exact h13 h
      · exact h14 h
      · exact h23 h
      · exact h24 h
  · exact Finset.disjoint_left.mp hdisj' ((hout1 z hzS).mp hz1) ((hout2 z hzS).mp hz2)

/-- **Theorem 2C (`hasCleanFractional_sealed_block5_lift` — ALL `Δ`, BOTH `G.Adj a b` AND `¬G.Adj a b`!):**
`HasCleanFractional (G / S)` immediately lifts to `HasCleanFractional G` (by lifting `Ls'` once
with `C₁` and once with `C₂`)! -/
theorem hasCleanFractional_sealed_block5_lift [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {S : Finset V} {a b x₀ x₁ : V}
    (B : IsSealedCycleBlock5 G S a b x₀ x₁)
    (hcf' : HasCleanFractional B.Gsub) :
    HasCleanFractional G := by
  obtain ⟨Ls', hne', hclean', hfrac'⟩ := hcf'
  obtain ⟨p₁, q₁, p₂, q₂, C₁, C₂, hpq1, hpq2, hp1S, hq1S, hp2S, hq2S,
    hp1x, hq1x, hp2x, hq2x, h13, h14, h23, h24,
    hC1_pw, hC1_u, _, hC1_end, hC2_pw, hC2_u, _, hC2_end⟩ :=
    B.exists_two_disjoint_cycle_splits_avoiding_x1
  let f₁ : List (PathPiece B.Gsub) → List (PathPiece G) := fun L' => L'.map B.liftPiece ++ C₁
  let f₂ : List (PathPiece B.Gsub) → List (PathPiece G) := fun L' => L'.map B.liftPiece ++ C₂
  refine ⟨Ls'.map f₁ ++ Ls'.map f₂, ?_, ?_, ?_⟩
  · intro hemp
    rw [List.append_eq_nil_iff, List.map_eq_nil_iff] at hemp
    exact hne' hemp.1
  · intro L hL
    rw [List.mem_append, List.mem_map, List.mem_map] at hL
    rcases hL with ⟨L', hL', rfl⟩ | ⟨L', hL', rfl⟩
    · exact (B.lift_clean_one (hclean' L' hL') hpq1 hp1S hq1S hp1x hq1x hC1_pw hC1_u hC1_end).1
    · exact (B.lift_clean_one (hclean' L' hL') hpq2 hp2S hq2S hp2x hq2x hC2_pw hC2_u hC2_end).1
  · intro z hev
    rw [List.countP_append, List.countP_map, List.countP_map,
      List.length_append, List.length_map, List.length_map]
    by_cases hzS : z ∈ S
    · by_cases hzx1 : z = x₁
      · subst hzx1
        have hc1 : Ls'.countP ((fun L => decide (z ∈ evenSupport G L)) ∘ f₁) =
            Ls'.countP (fun L' => decide (none ∈ evenSupport B.Gsub L')) := by
          refine List.countP_congr fun L' hL' => ?_
          have h := (B.lift_clean_one (hclean' L' hL') hpq1 hp1S hq1S hp1x hq1x hC1_pw hC1_u hC1_end).2.2.1
          simp [Function.comp, f₁, h]
        have hc2 : Ls'.countP ((fun L => decide (z ∈ evenSupport G L)) ∘ f₂) =
            Ls'.countP (fun L' => decide (none ∈ evenSupport B.Gsub L')) := by
          refine List.countP_congr fun L' hL' => ?_
          have h := (B.lift_clean_one (hclean' L' hL') hpq2 hp2S hq2S hp2x hq2x hC2_pw hC2_u hC2_end).2.2.1
          simp [Function.comp, f₂, h]
        rw [hc1, hc2]
        have hfn := hfrac' none (by rw [B.degree_Gsub_none]; exact even_two)
        omega
      · -- `z ∈ S \ {x₁}`: in `{p₁, q₁}` -> `C₂`-half is 0; in `{p₂, q₂}` -> `C₁`-half is 0; else both 0!
        have hle1 : Ls'.countP ((fun L => decide (z ∈ evenSupport G L)) ∘ f₁) ≤ Ls'.length :=
          List.countP_le_length
        have hle2 : Ls'.countP ((fun L => decide (z ∈ evenSupport G L)) ∘ f₂) ≤ Ls'.length :=
          List.countP_le_length
        by_cases hz1 : z = p₁ ∨ z = q₁
        · have hz2 : ¬(z = p₂ ∨ z = q₂) := by
            rcases hz1 with rfl | rfl
            · rintro (h | h); exact h13 h; exact h14 h
            · rintro (h | h); exact h23 h; exact h24 h
          have h0 : Ls'.countP ((fun L => decide (z ∈ evenSupport G L)) ∘ f₂) = 0 := by
            rw [List.countP_eq_zero]
            intro L' hL' hdec
            have h := (B.lift_clean_one (hclean' L' hL') hpq2 hp2S hq2S hp2x hq2x hC2_pw hC2_u hC2_end).2.2.2 z hzS hzx1
            exact hz2 (h.mp (of_decide_eq_true hdec))
          omega
        · have h0 : Ls'.countP ((fun L => decide (z ∈ evenSupport G L)) ∘ f₁) = 0 := by
            rw [List.countP_eq_zero]
            intro L' hL' hdec
            have h := (B.lift_clean_one (hclean' L' hL') hpq1 hp1S hq1S hp1x hq1x hC1_pw hC1_u hC1_end).2.2.2 z hzS hzx1
            exact hz1 (h.mp (of_decide_eq_true hdec))
          omega
    · have hc1 : Ls'.countP ((fun L => decide (z ∈ evenSupport G L)) ∘ f₁) =
          Ls'.countP (fun L' => decide (some ⟨z, hzS⟩ ∈ evenSupport B.Gsub L')) := by
        refine List.countP_congr fun L' hL' => ?_
        have h := (B.lift_clean_one (hclean' L' hL') hpq1 hp1S hq1S hp1x hq1x hC1_pw hC1_u hC1_end).2.1 z hzS
        simp [Function.comp, f₁, h]
      have hc2 : Ls'.countP ((fun L => decide (z ∈ evenSupport G L)) ∘ f₂) =
          Ls'.countP (fun L' => decide (some ⟨z, hzS⟩ ∈ evenSupport B.Gsub L')) := by
        refine List.countP_congr fun L' hL' => ?_
        have h := (B.lift_clean_one (hclean' L' hL') hpq2 hp2S hq2S hp2x hq2x hC2_pw hC2_u hC2_end).2.1 z hzS
        simp [Function.comp, f₂, h]
      rw [hc1, hc2]
      have hfz := hfrac' (some ⟨z, hzS⟩) (by rw [B.degree_Gsub_some]; exact hev)
      omega

end SealedCycleBlock5

/-! ## 3. Complete `C₅` Elimination in Minimal 2-Connected `Δ ≤ 4` Graphs -/

private lemma exists_exit_edge_of_walk' {V : Type*} {G : SimpleGraph V} (P : V → Prop)
    {x y : V} (q : G.Walk x y) (hx : P x) (hy : ¬P y) :
    ∃ s z : V, P s ∧ ¬P z ∧ G.Adj s z := by
  induction q with
  | nil => exact absurd hx hy
  | @cons a b c hab q' ih =>
    by_cases hb : P b
    · exact ih hb hy
    · exact ⟨a, b, hx, hb, hab⟩

/-- **Theorem 3A (`exists_sealed_block5_of_C5_in_two_connected_delta4`):**
In ANY 2-connected `Δ ≤ 4` graph (`6 ≤ |V|`) with `IsMinCycleDecomp G B D` (`3 ≤ B`),
EVERY 5-cycle `C₁ ∈ D` sits inside an exact 2-edge-cut sealed block `IsSealedCycleBlock5 G S a b x₀ x₁`
with `S = C₁.walk.support.toFinset` (unifying cycle-touch via `C1C5CycleKill` AND path-touch via
`C1C5CycleKill` + `C3C5Rigidity.minimal_C5_contiguous`)! -/
theorem exists_sealed_block5_of_C5_in_two_connected_delta4
    {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (h2c : IsTwoConnected G) (hcard : 6 ≤ Fintype.card V)
    (hdeg4 : ∀ v : V, G.degree v ≤ 4)
    {B : ℕ} (hB3 : 3 ≤ B)
    {D : List (Piece G)} (hmin : IsMinCycleDecomp G B D)
    {i : Fin D.length} {C₁ : CyclePiece G}
    (hi : D[i.val] = Piece.cycle C₁) (hlen : C₁.walk.length = 5) :
    ∃ (a b x₀ x₁ : V), Nonempty (IsSealedCycleBlock5 G C₁.walk.support.toFinset a b x₀ x₁) := by
  by_cases hcyc : ∃ (j : Fin D.length) (C₂ : CyclePiece G),
      j ≠ i ∧ D[j.val] = Piece.cycle C₂ ∧ ¬C₁.walk.support.Disjoint C₂.walk.support
  · -- Case 1: Another cycle `C₂ ∈ D` touches `C₁` -> `C1C5CycleKill.C5_cycle_touch_sealed_block_of_two_connected_delta4`!
    obtain ⟨j, C₂, hji, hj, htouch⟩ := hcyc
    obtain ⟨a, b, x₀, x₁, pIn, hx₀, hx₁, hx₀₁, ha_not, hb_not, hab, h0a, h1b, hsealed,
      hpIn_path, hpIn_sub, hdisj_in, hcov_in⟩ :=
      C5_cycle_touch_sealed_block_of_two_connected_delta4 h2c hcard hdeg4 hB3 hmin hji.symm hi hj hlen htouch
    exact ⟨a, b, x₀, x₁, ⟨⟨hx₀, hx₁, hx₀₁, ha_not, hb_not, hab, h0a, h1b, hsealed,
      pIn, hpIn_path, hpIn_sub, C₁.base, C₁.walk, C₁.isCycle, by omega,
      fun z hz => List.mem_toFinset.mpr hz, hdisj_in, hcov_in⟩⟩⟩
  · -- Case 2: No other cycle touches `C₁` -> unique path `P ∈ D` visiting `C₁` contiguously!
    push Not at hcyc
    obtain ⟨p, P, hpi, hp, hsub, _, hcov_PC⟩ :=
      unique_path_touches_C5_of_no_cycle_touch_delta4 h2c.2.1 hcard hdeg4 hmin hi hlen
        (fun j hji C₂ hj => hcyc j C₂ hji hj)
    have htouch : ¬P.walk.support.Disjoint C₁.walk.support := fun hd =>
      hd (hsub C₁.base (Walk.start_mem_support C₁.walk)) (Walk.start_mem_support C₁.walk)
    obtain ⟨u₁, u₂, pA, pMid, pB, hP_eq, hpMid_len, hmid_iff⟩ :=
      minimal_C5_contiguous hmin hpi hp hi hlen htouch
    let S : Finset V := C₁.walk.support.toFinset
    have hu1_S : u₁ ∈ S := List.mem_toFinset.mpr ((hmid_iff u₁).mp (Walk.start_mem_support pMid))
    have hu2_S : u₂ ∈ S := List.mem_toFinset.mpr ((hmid_iff u₂).mp (Walk.end_mem_support pMid))
    -- Support nodup decomposition of `P.walk = pA ++ (pMid ++ pB)`!
    have hnd_P := P.isPath.support_nodup
    rw [hP_eq, Walk.support_append, Walk.support_append, List.nodup_append] at hnd_P
    have hpMid_path : pMid.IsPath := by
      have hcons : pMid.support = u₁ :: pMid.support.tail := (Walk.cons_tail_support pMid).symm
      rw [Walk.isPath_def, hcons, List.nodup_cons]
      have h2 := hnd_P.2.1
      rw [List.tail_append_of_ne_nil (Walk.support_ne_nil pMid), List.nodup_append] at h2
      refine ⟨fun hu1_t => ?_, h2.1⟩
      have hu1_in : u₁ ∈ (pMid.support ++ pB.support.tail).tail := by
        rw [List.tail_append_of_ne_nil (Walk.support_ne_nil pMid)]
        exact List.mem_append_left _ hu1_t
      exact hnd_P.2.2 u₁ (Walk.end_mem_support pA) u₁ hu1_in rfl
    have hu12_ne : u₁ ≠ u₂ := by
      intro heq
      have hnil : pMid.length = 0 := by
        cases hm : pMid with
        | nil => rfl
        | cons _ rest =>
          exfalso
          have hnd := (hm ▸ hpMid_path).support_nodup
          rw [Walk.support_cons, List.nodup_cons] at hnd
          exact hnd.1 (heq ▸ Walk.end_mem_support rest)
      omega
    -- Every vertex of `pA` except `u₁` lies outside `S`, and every vertex of `pB` except `u₂` lies outside `S`!
    have hpA_out : ∀ z ∈ pA.support, z ∈ S → z = u₁ := by
      intro z hzA hzS
      have hzM : z ∈ pMid.support := (hmid_iff z).mpr (List.mem_toFinset.mp hzS)
      have hcons : pMid.support = u₁ :: pMid.support.tail := (Walk.cons_tail_support pMid).symm
      rw [hcons, List.mem_cons] at hzM
      rcases hzM with rfl | htl
      · rfl
      · exfalso
        exact hnd_P.2.2 z hzA z (by rw [List.tail_append_of_ne_nil (Walk.support_ne_nil pMid)]; exact List.mem_append_left _ htl) rfl
    have hpB_out : ∀ z ∈ pB.support.tail, z ∉ S := by
      intro z hzBt hzS
      have hzM : z ∈ pMid.support := (hmid_iff z).mpr (List.mem_toFinset.mp hzS)
      have hcons : pMid.support = u₁ :: pMid.support.tail := (Walk.cons_tail_support pMid).symm
      rw [hcons, List.mem_cons] at hzM
      rcases hzM with rfl | htl
      · exact hnd_P.2.2 z (Walk.end_mem_support pA) z
          (by rw [List.tail_append_of_ne_nil (Walk.support_ne_nil pMid)]; exact List.mem_append_right _ hzBt) rfl
      · have h2 := hnd_P.2.1
        rw [List.tail_append_of_ne_nil (Walk.support_ne_nil pMid), List.nodup_append] at h2
        exact h2.2.2 z htl z hzBt rfl
    -- Helper: `pA` CANNOT be nil and `pB` CANNOT be nil (otherwise cut vertex or spanning `P ∪ C₁`)!
    have hcard_S : S.card = 5 := by
      have hsub_eq : S = C₁.walk.support.tail.toFinset := by
        ext w; simp only [S, List.mem_toFinset]
        exact ⟨fun hw => by
          cases hcw : C₁.walk with
          | nil => exact absurd (hcw ▸ C₁.isCycle) Walk.not_isCycle_nil
          | cons hab' rest =>
            rw [hcw, Walk.support_cons, List.mem_cons] at hw
            rw [Walk.support_cons, List.tail_cons]
            rcases hw with rfl | ht
            · exact Walk.end_mem_support rest
            · exact ht,
          fun ht => List.mem_of_mem_tail ht⟩
      rw [hsub_eq, List.toFinset_card_of_nodup C₁.isCycle.support_nodup, List.length_tail,
        Walk.length_support, hlen]
    have hlt_S : S.card < (Finset.univ : Finset V).card := by
      rw [hcard_S, Finset.card_univ]; omega
    obtain ⟨y_out, _, hy_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt_S
    have hpA_ne : pA.length ≠ 0 := by
      intro h0
      have hpA_nil : pA.edges = [] := by
        cases pA with
        | nil => rfl
        | cons _ _ => simp at h0
      -- Every edge leaving `S` comes from `pB` -> ONLY `u₂` can have an edge leaving `S` -> `u₂` is a cut vertex!
      have hy_ne_u2 : y_out ≠ u₂ := fun h => hy_not (h ▸ hu2_S)
      obtain ⟨q⟩ := (h2c.2.2 u₂) ⟨u₁, hu12_ne⟩ ⟨y_out, hy_ne_u2⟩
      obtain ⟨⟨s, hs_ne⟩, ⟨z, _⟩, hsS, hzS, hsz⟩ :=
        exists_exit_edge_of_walk' (fun w : ({u₂}ᶜ : Set V) => w.val ∈ S) q hu1_S hy_not
      have hszG : G.Adj s z := hsz
      rcases hcov_PC s (List.mem_toFinset.mp hsS) z hszG with hP_e | hC_e
      · rw [Walk.mem_edges_toSubgraph, hP_eq, Walk.edges_append, Walk.edges_append, hpA_nil,
          List.nil_append, List.mem_append] at hP_e
        rcases hP_e with hM | hB
        · exact hzS (List.mem_toFinset.mpr ((hmid_iff z).mp (Walk.snd_mem_support_of_mem_edges pMid hM)))
        · have hs_B : s ∈ pB.support := Walk.fst_mem_support_of_mem_edges pB hB
          have hcons : pB.support = u₂ :: pB.support.tail := (Walk.cons_tail_support pB).symm
          rw [hcons, List.mem_cons] at hs_B
          exact hs_B.elim hs_ne (fun ht => hpB_out s ht hsS)
      · exact hzS (List.mem_toFinset.mpr (Walk.snd_mem_support_of_mem_edges C₁.walk ((Walk.mem_edges_toSubgraph C₁.walk).mp hC_e)))
    have hpB_ne : pB.length ≠ 0 := by
      intro h0
      have hpB_nil : pB.edges = [] := by
        cases pB with
        | nil => rfl
        | cons _ _ => simp at h0
      have hy_ne_u1 : y_out ≠ u₁ := fun h => hy_not (h ▸ hu1_S)
      obtain ⟨q⟩ := (h2c.2.2 u₁) ⟨u₂, hu12_ne.symm⟩ ⟨y_out, hy_ne_u1⟩
      obtain ⟨⟨s, hs_ne⟩, ⟨z, _⟩, hsS, hzS, hsz⟩ :=
        exists_exit_edge_of_walk' (fun w : ({u₁}ᶜ : Set V) => w.val ∈ S) q hu2_S hy_not
      have hszG : G.Adj s z := hsz
      rcases hcov_PC s (List.mem_toFinset.mp hsS) z hszG with hP_e | hC_e
      · rw [Walk.mem_edges_toSubgraph, hP_eq, Walk.edges_append, Walk.edges_append, hpB_nil,
          List.append_nil, List.mem_append] at hP_e
        rcases hP_e with hA | hM
        · exact hs_ne (hpA_out s (Walk.fst_mem_support_of_mem_edges pA hA) hsS)
        · exact hzS (List.mem_toFinset.mpr ((hmid_iff z).mp (Walk.snd_mem_support_of_mem_edges pMid hM)))
      · exact hzS (List.mem_toFinset.mpr (Walk.snd_mem_support_of_mem_edges C₁.walk ((Walk.mem_edges_toSubgraph C₁.walk).mp hC_e)))
    -- Peel last step of `pA` (`a - u₁`) and first step of `pB` (`u₂ - b`)!
    cases hpA_rev : pA.reverse with
    | nil =>
      have := congrArg Walk.reverse hpA_rev; rw [Walk.reverse_reverse] at this
      exact absurd (by rw [this]; rfl) hpA_ne
    | @cons _ a _ hu1a pA_rest =>
      have hpA_cat : pA = pA_rest.reverse.concat hu1a.symm := by
        have := congrArg Walk.reverse hpA_rev
        rw [Walk.reverse_reverse, Walk.reverse_cons, ← Walk.concat_eq_append] at this
        exact this
      cases hpB_eq : pB with
      | nil => exact absurd (by rw [hpB_eq]; rfl) hpB_ne
      | @cons _ b _ hu2b pB_rest =>
        have ha_in_A : a ∈ pA.support := by
          rw [hpA_cat, Walk.support_concat]; exact List.mem_append_left _ (Walk.end_mem_support _)
        have ha_not : a ∉ S := fun haS => (G.ne_of_adj hu1a.symm) (hpA_out a ha_in_A haS)
        have hb_in_Bt : b ∈ pB.support.tail := by
          rw [hpB_eq, Walk.support_cons, List.tail_cons]; exact Walk.start_mem_support pB_rest
        have hb_not : b ∉ S := hpB_out b hb_in_Bt
        have hab : a ≠ b := fun heq =>
          hnd_P.2.2 a ha_in_A b
            (by rw [List.tail_append_of_ne_nil (Walk.support_ne_nil pMid)]; exact List.mem_append_right _ hb_in_Bt) heq
        -- Prove that NO edge of `pA_rest.reverse` or `pB_rest` touches `S`!
        have hpA_rest_out : ∀ w ∈ pA_rest.reverse.support, w ∉ S := by
          intro w hw hwS
          have hw_eq : w = u₁ := hpA_out w (by rw [hpA_cat, Walk.support_concat]; exact List.mem_append_left _ hw) hwS
          subst hw_eq
          have hndA := hnd_P.1
          rw [hpA_cat, Walk.support_concat, List.nodup_append] at hndA
          exact hndA.2.2 w hw w List.mem_cons_self rfl
        have hpB_rest_out : ∀ w ∈ pB_rest.support, w ∉ S := fun w hw =>
          hpB_out w (by rw [hpB_eq, Walk.support_cons, List.tail_cons]; exact hw)
        -- `hsealed` and `hcov_in`!
        have hsealed : ∀ s ∈ S, ∀ z ∉ S, G.Adj s z → (s = u₁ ∧ z = a) ∨ (s = u₂ ∧ z = b) := by
          intro s hsS z hzS hsz
          rcases hcov_PC s (List.mem_toFinset.mp hsS) z hsz with hP_e | hC_e
          · rw [Walk.mem_edges_toSubgraph, hP_eq, hpA_cat, hpB_eq, Walk.edges_append, Walk.edges_concat,
              List.concat_eq_append, Walk.edges_append, Walk.edges_cons, List.mem_append, List.mem_append,
              List.mem_singleton, List.mem_append, List.mem_cons] at hP_e
            rcases hP_e with (hAr | h_au1) | (hM | (h_u2b | hBr))
            · exact absurd hsS (hpA_rest_out s (Walk.fst_mem_support_of_mem_edges _ hAr))
            · rw [Sym2.eq_iff] at h_au1
              rcases h_au1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact absurd hsS ha_not
              · exact Or.inl ⟨rfl, rfl⟩
            · exact absurd (List.mem_toFinset.mpr ((hmid_iff z).mp (Walk.snd_mem_support_of_mem_edges pMid hM))) hzS
            · rw [Sym2.eq_iff] at h_u2b
              rcases h_u2b with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact Or.inr ⟨rfl, rfl⟩
              · exact absurd hsS hb_not
            · exact absurd hsS (hpB_rest_out s (Walk.fst_mem_support_of_mem_edges _ hBr))
          · exact absurd (List.mem_toFinset.mpr (Walk.snd_mem_support_of_mem_edges C₁.walk ((Walk.mem_edges_toSubgraph C₁.walk).mp hC_e))) hzS
        have hcov_in : ∀ u ∈ S, ∀ v ∈ S, G.Adj u v →
            s(u, v) ∈ pMid.toSubgraph.edgeSet ∨ s(u, v) ∈ C₁.walk.toSubgraph.edgeSet := by
          intro u huS v hvS huv
          rcases hcov_PC u (List.mem_toFinset.mp huS) v huv with hP_e | hC_e
          · rw [Walk.mem_edges_toSubgraph, hP_eq, hpA_cat, hpB_eq, Walk.edges_append, Walk.edges_concat,
              List.concat_eq_append, Walk.edges_append, Walk.edges_cons, List.mem_append, List.mem_append,
              List.mem_singleton, List.mem_append, List.mem_cons] at hP_e
            rcases hP_e with (hAr | h_au1) | (hM | (h_u2b | hBr))
            · exact absurd huS (hpA_rest_out u (Walk.fst_mem_support_of_mem_edges _ hAr))
            · rw [Sym2.eq_iff] at h_au1
              rcases h_au1 with ⟨rfl, _⟩ | ⟨_, rfl⟩
              · exact absurd huS ha_not
              · exact absurd hvS ha_not
            · exact Or.inl ((Walk.mem_edges_toSubgraph pMid).mpr hM)
            · rw [Sym2.eq_iff] at h_u2b
              rcases h_u2b with ⟨_, rfl⟩ | ⟨rfl, _⟩
              · exact absurd hvS hb_not
              · exact absurd huS hb_not
            · exact absurd huS (hpB_rest_out u (Walk.fst_mem_support_of_mem_edges _ hBr))
          · exact Or.inr hC_e
        have hdisj_in : Disjoint pMid.toSubgraph.edgeSet C₁.walk.toSubgraph.edgeSet := by
          have hdisj_PC : Disjoint P.walk.toSubgraph.edgeSet C₁.walk.toSubgraph.edgeSet := by
            have := piecePairwiseDisj_getElem_disjoint hmin.decomp.1 hpi
            rwa [hp, hi] at this
          rw [Set.disjoint_left]
          intro e heM heC
          have heP : e ∈ P.walk.toSubgraph.edgeSet := by
            rw [Walk.mem_edges_toSubgraph, hP_eq, Walk.edges_append, Walk.edges_append]
            exact List.mem_append_right _ (List.mem_append_left _ ((Walk.mem_edges_toSubgraph pMid).mp heM))
          exact Set.disjoint_left.mp hdisj_PC heP heC
        exact ⟨a, b, u₁, u₂, ⟨⟨hu1_S, hu2_S, hu12_ne, ha_not, hb_not, hab, hu1a, hu2b, hsealed,
          pMid, hpMid_path, fun z hz => List.mem_toFinset.mpr ((hmid_iff z).mp hz),
          C₁.base, C₁.walk, C₁.isCycle, by omega, fun z hz => List.mem_toFinset.mpr hz,
          hdisj_in, hcov_in⟩⟩⟩

/-- Helper: `IsTwoConnected` is invariant under graph isomorphism `e : G₁ ≃g G₂`. -/
private lemma isTwoConnected_of_iso {W₁ W₂ : Type*} [Fintype W₁] [Fintype W₂]
    {G₁ : SimpleGraph W₁} {G₂ : SimpleGraph W₂}
    (e : G₁ ≃g G₂) (h2c : IsTwoConnected G₁) : IsTwoConnected G₂ := by
  refine ⟨by rw [← Fintype.card_congr e.toEquiv]; exact h2c.1, ?_, ?_⟩
  · have : Nonempty W₂ := ⟨e (Classical.choice h2c.2.1.nonempty)⟩
    refine ⟨fun u v => ?_⟩
    obtain ⟨q⟩ := h2c.2.1 (e.symm u) (e.symm v)
    exact ⟨(q.map e.toHom).copy (e.apply_symm_apply u) (e.apply_symm_apply v)⟩
  · intro z
    have hconn1 := h2c.2.2 (e.symm z)
    have : Nonempty ({z}ᶜ : Set W₂) := by
      obtain ⟨⟨x, hx⟩⟩ := hconn1.nonempty
      refine ⟨⟨e x, fun h => hx ?_⟩⟩
      simp only [Set.mem_singleton_iff] at h ⊢
      rw [← h, e.symm_apply_apply]
    refine ⟨fun ⟨u, hu⟩ ⟨v, hv⟩ => ?_⟩
    have hu' : e.symm u ≠ e.symm z := fun h => hu (e.symm.injective h)
    have hv' : e.symm v ≠ e.symm z := fun h => hv (e.symm.injective h)
    obtain ⟨q⟩ := hconn1 ⟨e.symm u, hu'⟩ ⟨e.symm v, hv'⟩
    let f : (G₁.induce ({e.symm z}ᶜ : Set W₁)) →g (G₂.induce ({z}ᶜ : Set W₂)) :=
      ⟨fun x => ⟨e x.val, fun h => x.property (by
          have h' : e x.val = z := Set.mem_singleton_iff.mp h
          have hx_eq : x.val = e.symm z := (e.symm_apply_apply x.val).symm.trans (congrArg e.symm h')
          exact Set.mem_singleton_iff.mpr hx_eq)⟩,
       fun {x y} hxy => e.map_rel_iff.mpr hxy⟩
    exact ⟨(q.map f).copy (Subtype.ext (e.apply_symm_apply u)) (Subtype.ext (e.apply_symm_apply v))⟩

/-- **Theorem 3B (`minimal_six_le_all_cycles_of_two_connected_delta4`):**
In ANY minimal 2-connected `Δ ≤ 4` counterexample `G` to Erdős–Gallai (`6 ≤ |V|`,
`¬HasPathDecomp G ((|V| + 1) / 2)`, while every smaller 2-connected `Δ ≤ 4` graph on `Fin m`
satisfies `HasPathDecomp`), EVERY cycle in ANY `IsMinCycleDecomp G ((|V| + 1) / 2) D` has length **`≥ 6`**! -/
theorem minimal_six_le_all_cycles_of_two_connected_delta4
    {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (h2c : IsTwoConnected G) (hcard : 6 ≤ Fintype.card V)
    (hdeg4 : ∀ v : V, G.degree v ≤ 4)
    (hIH : ∀ (m : ℕ), m < Fintype.card V → ∀ (H : SimpleGraph (Fin m)) [DecidableRel H.Adj],
      IsTwoConnected H → (∀ v, H.degree v ≤ 4) →
      ∃ L : List (PathPiece H), IsPathListDecomp H L ∧ L.length ≤ (m + 1) / 2)
    (hno : ¬∃ L : List (PathPiece G), IsPathListDecomp G L ∧ L.length ≤ (Fintype.card V + 1) / 2)
    {D : List (Piece G)} (hmin : IsMinCycleDecomp G ((Fintype.card V + 1) / 2) D)
    {i : Fin D.length} {C : CyclePiece G} (hi : D[i.val] = Piece.cycle C) :
    6 ≤ C.walk.length := by
  have hge5 : 5 ≤ C.walk.length := minimal_five_le_all_cycles h2c.2.1 (by omega) hmin hi
  by_contra hlt6
  have hlen5 : C.walk.length = 5 := by omega
  have hB3 : 3 ≤ (Fintype.card V + 1) / 2 := by omega
  obtain ⟨a, b, x₀, x₁, ⟨Blk⟩⟩ :=
    exists_sealed_block5_of_C5_in_two_connected_delta4 h2c hcard hdeg4 hB3 hmin hi hlen5
  -- Transport `Blk.Gsub` to `Fin m` (`m < Fintype.card V`)!
  let m := Fintype.card (Option {z : V // z ∉ C.walk.support.toFinset})
  let eFin : Option {z : V // z ∉ C.walk.support.toFinset} ≃ Fin m := Fintype.equivFin _
  let H : SimpleGraph (Fin m) := Blk.Gsub.map eFin.toEmbedding
  have iso : Blk.Gsub ≃g H := SimpleGraph.Iso.map eFin Blk.Gsub
  classical
  have h2c_H : IsTwoConnected H := isTwoConnected_of_iso iso (Blk.isTwoConnected_Gsub h2c)
  have hdeg4_H : ∀ v : Fin m, H.degree v ≤ 4 := fun v => by
    rw [← iso.symm.degree_eq v]; exact Blk.deg_le_four_Gsub hdeg4 (iso.symm v)
  obtain ⟨L_H, hL_H, hlen_H⟩ := hIH m Blk.card_Gsub_lt H h2c_H hdeg4_H
  -- Pull `L_H` back along `iso.symm` to `Blk.Gsub`!
  let L' : List (PathPiece Blk.Gsub) := L_H.map (PathPiece.map iso.symm.toHom iso.symm.injective)
  have hL' : IsPathListDecomp Blk.Gsub L' := by
    refine ⟨hL_H.1.map _ _, ?_⟩
    rw [edgeUnion_map, hL_H.2]
    ext s
    simp only [Set.mem_image]
    constructor
    · rintro ⟨t, ht, rfl⟩
      induction t using Sym2.ind with
      | _ u v => rw [Sym2.map_mk]; exact iso.symm.map_rel_iff.mpr ht
    · intro hs
      induction s using Sym2.ind with
      | _ u v => exact ⟨s(iso u, iso v), iso.map_rel_iff.mpr hs, by simp⟩
  have hlen' : L'.length ≤ (m + 1) / 2 := by rw [List.length_map]; exact hlen_H
  exact hno (erdos_583_sealed_block5_lift Blk hL' hlen')

/-- **Theorem 3C (`minimal_six_le_all_cycles_of_not_hasCleanPair_delta4`):**
In ANY minimal 2-connected `Δ ≤ 4` graph without `HasCleanPair` (`6 ≤ |V|`, `3 ≤ B`),
EVERY cycle in ANY `IsMinCycleDecomp G B D` has length **`≥ 6`**! -/
theorem minimal_six_le_all_cycles_of_not_hasCleanPair_delta4
    {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (h2c : IsTwoConnected G) (hcard : 6 ≤ Fintype.card V)
    (hdeg4 : ∀ v : V, G.degree v ≤ 4)
    (hIH : ∀ (m : ℕ), m < Fintype.card V → ∀ (H : SimpleGraph (Fin m)) [DecidableRel H.Adj],
      IsTwoConnected H → (∀ v, H.degree v ≤ 4) → HasCleanPair H)
    (hno : ¬HasCleanPair G)
    {B : ℕ} (hB3 : 3 ≤ B)
    {D : List (Piece G)} (hmin : IsMinCycleDecomp G B D)
    {i : Fin D.length} {C : CyclePiece G} (hi : D[i.val] = Piece.cycle C) :
    6 ≤ C.walk.length := by
  have hge5 : 5 ≤ C.walk.length := minimal_five_le_all_cycles h2c.2.1 (by omega) hmin hi
  by_contra hlt6
  have hlen5 : C.walk.length = 5 := by omega
  obtain ⟨a, b, x₀, x₁, ⟨Blk⟩⟩ :=
    exists_sealed_block5_of_C5_in_two_connected_delta4 h2c hcard hdeg4 hB3 hmin hi hlen5
  let m := Fintype.card (Option {z : V // z ∉ C.walk.support.toFinset})
  let eFin : Option {z : V // z ∉ C.walk.support.toFinset} ≃ Fin m := Fintype.equivFin _
  let H : SimpleGraph (Fin m) := Blk.Gsub.map eFin.toEmbedding
  have iso : Blk.Gsub ≃g H := SimpleGraph.Iso.map eFin Blk.Gsub
  classical
  have h2c_H : IsTwoConnected H := isTwoConnected_of_iso iso (Blk.isTwoConnected_Gsub h2c)
  have hdeg4_H : ∀ v : Fin m, H.degree v ≤ 4 := fun v => by
    rw [← iso.symm.degree_eq v]; exact Blk.deg_le_four_Gsub hdeg4 (iso.symm v)
  have hcp_H : HasCleanPair H := hIH m Blk.card_Gsub_lt H h2c_H hdeg4_H
  have hcp_sub : HasCleanPair Blk.Gsub := hasCleanPair_of_iso iso.symm hcp_H
  exact hno (hasCleanPair_sealed_block5_lift Blk hcp_sub)

/-- **Theorem 3D (`minimal_six_le_all_cycles_of_not_hasCleanFractional_delta4`):**
In ANY minimal 2-connected `Δ ≤ 4` graph without `HasCleanFractional` (`6 ≤ |V|`, `3 ≤ B`),
EVERY cycle in ANY `IsMinCycleDecomp G B D` has length **`≥ 6`**! -/
theorem minimal_six_le_all_cycles_of_not_hasCleanFractional_delta4
    {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (h2c : IsTwoConnected G) (hcard : 6 ≤ Fintype.card V)
    (hdeg4 : ∀ v : V, G.degree v ≤ 4)
    (hIH : ∀ (m : ℕ), m < Fintype.card V → ∀ (H : SimpleGraph (Fin m)) [DecidableRel H.Adj],
      IsTwoConnected H → (∀ v, H.degree v ≤ 4) → HasCleanFractional H)
    (hno : ¬HasCleanFractional G)
    {B : ℕ} (hB3 : 3 ≤ B)
    {D : List (Piece G)} (hmin : IsMinCycleDecomp G B D)
    {i : Fin D.length} {C : CyclePiece G} (hi : D[i.val] = Piece.cycle C) :
    6 ≤ C.walk.length := by
  have hge5 : 5 ≤ C.walk.length := minimal_five_le_all_cycles h2c.2.1 (by omega) hmin hi
  by_contra hlt6
  have hlen5 : C.walk.length = 5 := by omega
  obtain ⟨a, b, x₀, x₁, ⟨Blk⟩⟩ :=
    exists_sealed_block5_of_C5_in_two_connected_delta4 h2c hcard hdeg4 hB3 hmin hi hlen5
  let m := Fintype.card (Option {z : V // z ∉ C.walk.support.toFinset})
  let eFin : Option {z : V // z ∉ C.walk.support.toFinset} ≃ Fin m := Fintype.equivFin _
  let H : SimpleGraph (Fin m) := Blk.Gsub.map eFin.toEmbedding
  have iso : Blk.Gsub ≃g H := SimpleGraph.Iso.map eFin Blk.Gsub
  classical
  have h2c_H : IsTwoConnected H := isTwoConnected_of_iso iso (Blk.isTwoConnected_Gsub h2c)
  have hdeg4_H : ∀ v : Fin m, H.degree v ≤ 4 := fun v => by
    rw [← iso.symm.degree_eq v]; exact Blk.deg_le_four_Gsub hdeg4 (iso.symm v)
  have hcf_H : HasCleanFractional H := hIH m Blk.card_Gsub_lt H h2c_H hdeg4_H
  have hcf_sub : HasCleanFractional Blk.Gsub := hasCleanFractional_of_iso iso.symm hcf_H
  exact hno (hasCleanFractional_sealed_block5_lift Blk hcf_sub)

end Erdos583.C1FractionalAndC5Elim
