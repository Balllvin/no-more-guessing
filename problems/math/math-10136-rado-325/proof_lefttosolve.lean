import OMAStatements.S_wp_covering_problem_of_rado

/-!
# Radó's Covering Problem for Axis-Parallel Squares: F(square) ≥ 3/25

Complete, self-contained Lean 4 formalization of the new world-record lower bound
  F(square) ≥ 3 / 25 = 0.12 = 1 / 8.333...
for Radó's 1928 covering problem on finite families of axis-parallel squares in ℝ²,
strictly improving the 2008/2010 Bereg–Dumitrescu–Jiang record of 1/8.4797... ≈ 0.117929.

## Architecture of the Proof
1. **Inductive Reduction**: Strong induction on `F.card` reduces the global covering theorem
   to the Local Selection Lemma: every nonempty finite family `F` admits a nonempty pairwise
   strictly disjoint subfamily `J ⊆ F` (with `|J| ∈ {1, 2}`) whose closed-neighborhood union
   has area at most `(25 / 3) * Area(⋃ J)`.
2. **Normalization & Symmetries**: Scale/translate a largest square to `[0, 1]²`, swap axes
   if `W < H`, enlarge the neighborhood bounding box to a `W × W` square `R̃₀` (with
   `3 * W² ≥ 25`), pick left/right extreme neighbors `S_L, S_R`, and apply vertical reflection
   and 180° rotation so `0 ≤ d_L ≤ d_R` and `d_L + d_R ≤ 1 + (l_L + l_R)/2`.
3. **2-Step Lookahead Forbidden-Strip Charging**: Any point `p ∉ [-1, 2]²` forces every
   square `V ∈ F` containing `p` to be strictly disjoint from `S_0 = [0, 1]²`. Failure of
   `{S_0, V}` yields a quadratic obstruction excluding `p` from `⋃ K({T})`. Using one
   unified left-staircase lemma and one universal middle-rectangle lemma transported by
   measure-preserving involutions (`id`, `rot180`, `swap`, `rot180 ∘ swap`), we carve out
   up to 4 pairwise disjoint forbidden regions inside `B(S_L) ∪ B(S_R)`.
4. **7-Case Rational Polynomial Certificates**: Every `(d_L, d_R)` with `0 ≤ d_L ≤ d_R` falls
   into one of 7 exhaustive cases, each closed by an explicit exact rational sum-of-nonnegative
   polynomial identity (`ring` + `positivity`), contradicting failure of `{S_L, S_R}`.
-/

open MeasureTheory Set
open scoped BigOperators Pointwise

noncomputable section

namespace RadoCovering325

/-! ## Section 1: Axis-Parallel Squares, Rectangles, and Lebesgue Area -/

/-- An axis-parallel square `[x, x + s] × [y, y + s]` in `ℝ × ℝ` with positive side length `s`. -/
structure Square where
  x : ℝ
  y : ℝ
  s : ℝ
  hs : 0 < s
  deriving DecidableEq

/-- Closed axis-parallel rectangle `[a, b] × [c, d]`. -/
def rect (a b c d : ℝ) : Set (ℝ × ℝ) := Icc a b ×ˢ Icc c d

/-- Open axis-parallel rectangle `(a, b) × (c, d)`. -/
def orect (a b c d : ℝ) : Set (ℝ × ℝ) := Ioo a b ×ˢ Ioo c d

/-- The closed square `[S.x, S.x + S.s] × [S.y, S.y + S.s]`. -/
def Square.closedSet (S : Square) : Set (ℝ × ℝ) :=
  rect S.x (S.x + S.s) S.y (S.y + S.s)

/-- The open square `(S.x, S.x + S.s) × (S.y, S.y + S.s)`. -/
def Square.openSet (S : Square) : Set (ℝ × ℝ) :=
  orect S.x (S.x + S.s) S.y (S.y + S.s)

/-- The inflated influence box `[S.x - 1, S.x + S.s + 1] × [S.y - 1, S.y + S.s + 1]`. -/
def Square.inflatedBox (S : Square) : Set (ℝ × ℝ) :=
  rect (S.x - 1) (S.x + S.s + 1) (S.y - 1) (S.y + S.s + 1)

/-- Real-valued 2D Lebesgue area `(volume A).toReal`. -/
noncomputable def area (A : Set (ℝ × ℝ)) : ℝ :=
  (volume A).toReal

/-- Union of closed squares in a finite family `F`. -/
def unionClosed (F : Finset Square) : Set (ℝ × ℝ) :=
  ⋃ S ∈ F, S.closedSet

/-- Union of open squares in a finite family `F`. -/
def unionOpen (F : Finset Square) : Set (ℝ × ℝ) :=
  ⋃ S ∈ F, S.openSet

/-- The neighborhood `K(J)` of squares in `F` whose closed sets meet some square in `J`. -/
def interNeigh (F J : Finset Square) : Finset Square :=
  open Classical in
  F.filter (fun S => ∃ T ∈ J, (S.closedSet ∩ T.closedSet).Nonempty)

lemma mem_interNeigh {F J : Finset Square} {S : Square} :
    S ∈ interNeigh F J ↔ S ∈ F ∧ ∃ T ∈ J, (S.closedSet ∩ T.closedSet).Nonempty := by
  classical
  simp [interNeigh]

lemma mem_interNeigh_singleton {F : Finset Square} {S T : Square} :
    S ∈ interNeigh F {T} ↔ S ∈ F ∧ (S.closedSet ∩ T.closedSet).Nonempty := by
  simp [mem_interNeigh]

lemma measurableSet_rect (a b c d : ℝ) : MeasurableSet (rect a b c d) :=
  measurableSet_Icc.prod measurableSet_Icc

lemma measurableSet_orect (a b c d : ℝ) : MeasurableSet (orect a b c d) :=
  measurableSet_Ioo.prod measurableSet_Ioo

lemma measurableSet_closedSet (S : Square) : MeasurableSet S.closedSet :=
  measurableSet_rect _ _ _ _

lemma measurableSet_openSet (S : Square) : MeasurableSet S.openSet :=
  measurableSet_orect _ _ _ _

lemma measurableSet_inflatedBox (S : Square) : MeasurableSet S.inflatedBox :=
  measurableSet_rect _ _ _ _

lemma measurableSet_unionClosed (F : Finset Square) : MeasurableSet (unionClosed F) :=
  Finset.measurableSet_biUnion F (fun S _ => measurableSet_closedSet S)

lemma measurableSet_unionOpen (F : Finset Square) : MeasurableSet (unionOpen F) :=
  Finset.measurableSet_biUnion F (fun S _ => measurableSet_openSet S)

lemma volume_rect (a b c d : ℝ) :
    volume (rect a b c d) = ENNReal.ofReal (b - a) * ENNReal.ofReal (d - c) := by
  rw [rect, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc]

lemma volume_orect (a b c d : ℝ) :
    volume (orect a b c d) = ENNReal.ofReal (b - a) * ENNReal.ofReal (d - c) := by
  rw [orect, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo, Real.volume_Ioo]

lemma volume_rect_ne_top (a b c d : ℝ) : volume (rect a b c d) ≠ ⊤ := by
  rw [volume_rect]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top

lemma volume_orect_ne_top (a b c d : ℝ) : volume (orect a b c d) ≠ ⊤ := by
  rw [volume_orect]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top

lemma area_rect (a b c d : ℝ) (hab : a ≤ b) (hcd : c ≤ d) :
    area (rect a b c d) = (b - a) * (d - c) := by
  rw [area, volume_rect, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by linarith), ENNReal.toReal_ofReal (by linarith)]

lemma area_orect (a b c d : ℝ) (hab : a ≤ b) (hcd : c ≤ d) :
    area (orect a b c d) = (b - a) * (d - c) := by
  rw [area, volume_orect, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by linarith), ENNReal.toReal_ofReal (by linarith)]

lemma area_orect_ge (a b c d : ℝ) (hcd : c ≤ d) :
    (b - a) * (d - c) ≤ area (orect a b c d) := by
  by_cases hab : a ≤ b
  · rw [area_orect a b c d hab hcd]
  · have hle : b - a ≤ 0 := by linarith
    have hnonneg : 0 ≤ area (orect a b c d) := ENNReal.toReal_nonneg
    nlinarith

lemma rect_inter_rect (a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : ℝ) :
    rect a₁ b₁ c₁ d₁ ∩ rect a₂ b₂ c₂ d₂ =
      rect (max a₁ a₂) (min b₁ b₂) (max c₁ c₂) (min d₁ d₂) := by
  ext ⟨x, y⟩
  simp [rect, mem_Icc]
  tauto

lemma area_rect_inter_rect_ge (a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ wx wy : ℝ)
    (hwx0 : 0 ≤ wx) (hwy0 : 0 ≤ wy)
    (hx : wx ≤ min b₁ b₂ - max a₁ a₂) (hy : wy ≤ min d₁ d₂ - max c₁ c₂) :
    wx * wy ≤ area (rect a₁ b₁ c₁ d₁ ∩ rect a₂ b₂ c₂ d₂) := by
  rw [rect_inter_rect, area_rect _ _ _ _ (by linarith) (by linarith)]
  exact mul_le_mul hx hy hwy0 (by linarith)

lemma area_rect_union_rect (a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : ℝ)
    (h1x : a₁ ≤ b₁) (h1y : c₁ ≤ d₁) (h2x : a₂ ≤ b₂) (h2y : c₂ ≤ d₂) :
    area (rect a₁ b₁ c₁ d₁ ∪ rect a₂ b₂ c₂ d₂) =
      (b₁ - a₁) * (d₁ - c₁) + (b₂ - a₂) * (d₂ - c₂) -
        area (rect a₁ b₁ c₁ d₁ ∩ rect a₂ b₂ c₂ d₂) := by
  have hmeas := measure_union_add_inter (μ := volume)
    (rect a₁ b₁ c₁ d₁) (measurableSet_rect a₂ b₂ c₂ d₂)
  have h1 : volume (rect a₁ b₁ c₁ d₁) ≠ ⊤ := volume_rect_ne_top _ _ _ _
  have h2 : volume (rect a₂ b₂ c₂ d₂) ≠ ⊤ := volume_rect_ne_top _ _ _ _
  have hu : volume (rect a₁ b₁ c₁ d₁ ∪ rect a₂ b₂ c₂ d₂) ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨h1, h2⟩) (measure_union_le _ _)
  have hi : volume (rect a₁ b₁ c₁ d₁ ∩ rect a₂ b₂ c₂ d₂) ≠ ⊤ :=
    ne_top_of_le_ne_top h1 (measure_mono inter_subset_left)
  have hreal : area (rect a₁ b₁ c₁ d₁ ∪ rect a₂ b₂ c₂ d₂) +
      area (rect a₁ b₁ c₁ d₁ ∩ rect a₂ b₂ c₂ d₂) =
      area (rect a₁ b₁ c₁ d₁) + area (rect a₂ b₂ c₂ d₂) := by
    unfold area
    rw [← ENNReal.toReal_add hu hi, ← ENNReal.toReal_add h1 h2, hmeas]
  rw [area_rect a₁ b₁ c₁ d₁ h1x h1y, area_rect a₂ b₂ c₂ d₂ h2x h2y] at hreal
  linarith

lemma volume_closedSet (S : Square) :
    volume S.closedSet = ENNReal.ofReal (S.s ^ 2) := by
  rw [Square.closedSet, volume_rect]
  have hs : 0 ≤ S.s := le_of_lt S.hs
  rw [show S.x + S.s - S.x = S.s by ring, show S.y + S.s - S.y = S.s by ring,
    ← ENNReal.ofReal_mul hs, sq]

lemma volume_openSet (S : Square) :
    volume S.openSet = ENNReal.ofReal (S.s ^ 2) := by
  rw [Square.openSet, volume_orect]
  have hs : 0 ≤ S.s := le_of_lt S.hs
  rw [show S.x + S.s - S.x = S.s by ring, show S.y + S.s - S.y = S.s by ring,
    ← ENNReal.ofReal_mul hs, sq]

lemma area_closedSet (S : Square) : area S.closedSet = S.s ^ 2 := by
  rw [area, volume_closedSet, ENNReal.toReal_ofReal (sq_nonneg S.s)]

lemma volume_closedSet_ne_top (S : Square) : volume S.closedSet ≠ ⊤ := by
  rw [volume_closedSet]; exact ENNReal.ofReal_ne_top

lemma volume_unionClosed_ne_top (F : Finset Square) : volume (unionClosed F) ≠ ⊤ := by
  refine ne_top_of_le_ne_top ?_ (measure_biUnion_finset_le F Square.closedSet)
  exact ENNReal.sum_ne_top.mpr (fun S _ => volume_closedSet_ne_top S)

lemma openSet_subset_closedSet (S : Square) : S.openSet ⊆ S.closedSet :=
  prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self

lemma volume_closedSet_diff_openSet (S : Square) :
    volume (S.closedSet \ S.openSet) = 0 := by
  rw [measure_sdiff (openSet_subset_closedSet S) (measurableSet_openSet S).nullMeasurableSet
    (by rw [volume_openSet]; exact ENNReal.ofReal_ne_top),
    volume_closedSet, volume_openSet, tsub_self]

lemma volume_unionClosed_eq_unionOpen (F : Finset Square) :
    volume (unionClosed F) = volume (unionOpen F) := by
  have hsub : unionOpen F ⊆ unionClosed F :=
    iUnion₂_mono (fun S _ => openSet_subset_closedSet S)
  have hdiff : unionClosed F \ unionOpen F ⊆ ⋃ S ∈ F, (S.closedSet \ S.openSet) := by
    intro p ⟨hp1, hp2⟩
    simp only [unionClosed, unionOpen, mem_iUnion] at hp1 hp2 ⊢
    rcases hp1 with ⟨S, hS, hpS⟩
    refine ⟨S, hS, hpS, ?_⟩
    intro hpO
    exact hp2 ⟨S, hS, hpO⟩
  have hzero : volume (unionClosed F \ unionOpen F) = 0 := by
    refine measure_mono_null hdiff ?_
    refine le_antisymm ?_ bot_le
    calc volume (⋃ S ∈ F, (S.closedSet \ S.openSet))
        ≤ ∑ S ∈ F, volume (S.closedSet \ S.openSet) := measure_biUnion_finset_le F _
      _ = 0 := by simp [volume_closedSet_diff_openSet]
  have hle1 : volume (unionOpen F) ≤ volume (unionClosed F) := measure_mono hsub
  have hle2 : volume (unionClosed F) ≤ volume (unionOpen F) := by
    calc volume (unionClosed F)
        ≤ volume (unionOpen F ∪ (unionClosed F \ unionOpen F)) :=
          measure_mono (fun p hp => by by_cases h : p ∈ unionOpen F <;> simp [h, hp])
      _ ≤ volume (unionOpen F) + volume (unionClosed F \ unionOpen F) := measure_union_le _ _
      _ = volume (unionOpen F) := by rw [hzero, add_zero]
  exact le_antisymm hle2 hle1

lemma area_mono {A B : Set (ℝ × ℝ)} (hAB : A ⊆ B) (hB : volume B ≠ ⊤) :
    area A ≤ area B :=
  ENNReal.toReal_mono hB (measure_mono hAB)

lemma area_union_le {A B : Set (ℝ × ℝ)} (hA : volume A ≠ ⊤) (hB : volume B ≠ ⊤) :
    area (A ∪ B) ≤ area A + area B := by
  unfold area
  rw [← ENNReal.toReal_add hA hB]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hA, hB⟩) (measure_union_le A B)

lemma area_union_disjoint {A B : Set (ℝ × ℝ)}
    (hdisj : Disjoint A B) (hBmeas : MeasurableSet B)
    (hA : volume A ≠ ⊤) (hB : volume B ≠ ⊤) :
    area (A ∪ B) = area A + area B := by
  unfold area
  rw [measure_union hdisj hBmeas, ENNReal.toReal_add hA hB]

lemma area_unionClosed_pairwise_disjoint (I : Finset Square)
    (hI : (I : Set Square).Pairwise (fun S T => Disjoint S.closedSet T.closedSet)) :
    area (unionClosed I) = ∑ S ∈ I, S.s ^ 2 := by
  unfold area unionClosed
  rw [measure_biUnion_finset hI (fun S _ => measurableSet_closedSet S)]
  rw [ENNReal.toReal_sum (fun S _ => volume_closedSet_ne_top S)]
  exact Finset.sum_congr rfl (fun S _ => area_closedSet S)

lemma area_unionClosed_pair_disjoint (S T : Square) (hST : Disjoint S.closedSet T.closedSet) :
    area (unionClosed ({S, T} : Finset Square)) = S.s ^ 2 + T.s ^ 2 := by
  have hne : S ≠ T := by
    intro h
    subst h
    have hp : (S.x, S.y) ∈ S.closedSet := by
      simp [Square.closedSet, rect, le_of_lt S.hs]
    exact Set.disjoint_left.mp hST hp hp
  rw [area_unionClosed_pairwise_disjoint]
  · rw [Finset.sum_pair hne]
  · intro A hA B hB hAB
    simp only [Finset.coe_insert, Finset.coe_singleton, mem_insert_iff, mem_singleton_iff] at hA hB
    rcases hA with rfl | rfl <;> rcases hB with rfl | rfl
    · exact absurd rfl hAB
    · exact hST
    · exact hST.symm
    · exact absurd rfl hAB

lemma area_unionClosed_singleton (S : Square) :
    area (unionClosed ({S} : Finset Square)) = S.s ^ 2 := by
  simp [unionClosed, area_closedSet]

/-- Measure subtraction without `ENNReal` subtraction: if `K ⊆ U` and `E ⊆ U` is measurable
and disjoint from `K`, then `area K + area E ≤ area U`. -/
lemma area_add_le_of_disjoint_subset {K E U : Set (ℝ × ℝ)}
    (hKU : K ⊆ U) (hEU : E ⊆ U) (hdisj : Disjoint K E)
    (hEmeas : MeasurableSet E) (hU : volume U ≠ ⊤) :
    area K + area E ≤ area U := by
  have hK : volume K ≠ ⊤ := ne_top_of_le_ne_top hU (measure_mono hKU)
  have hE : volume E ≠ ⊤ := ne_top_of_le_ne_top hU (measure_mono hEU)
  rw [← area_union_disjoint hdisj hEmeas hK hE]
  exact area_mono (union_subset hKU hEU) hU

/-- Pairwise disjoint union of 4 measurable sets inside `U` all disjoint from `K`. -/
lemma area_add_four_le_of_disjoint_subset {K E₁ E₂ E₃ E₄ U : Set (ℝ × ℝ)}
    (hKU : K ⊆ U) (h1U : E₁ ⊆ U) (h2U : E₂ ⊆ U) (h3U : E₃ ⊆ U) (h4U : E₄ ⊆ U)
    (hm1 : MeasurableSet E₁) (hm2 : MeasurableSet E₂)
    (hm3 : MeasurableSet E₃) (hm4 : MeasurableSet E₄)
    (hK1 : Disjoint K E₁) (hK2 : Disjoint K E₂) (hK3 : Disjoint K E₃) (hK4 : Disjoint K E₄)
    (h12 : Disjoint E₁ E₂) (h13 : Disjoint E₁ E₃) (h14 : Disjoint E₁ E₄)
    (h23 : Disjoint E₂ E₃) (h24 : Disjoint E₂ E₄) (h34 : Disjoint E₃ E₄)
    (hU : volume U ≠ ⊤) :
    area K + area E₁ + area E₂ + area E₃ + area E₄ ≤ area U := by
  have hE12 : MeasurableSet (E₁ ∪ E₂) := hm1.union hm2
  have hE34 : MeasurableSet (E₃ ∪ E₄) := hm3.union hm4
  have hEall : MeasurableSet ((E₁ ∪ E₂) ∪ (E₃ ∪ E₄)) := hE12.union hE34
  have hE1 : volume E₁ ≠ ⊤ := ne_top_of_le_ne_top hU (measure_mono h1U)
  have hE2 : volume E₂ ≠ ⊤ := ne_top_of_le_ne_top hU (measure_mono h2U)
  have hE3 : volume E₃ ≠ ⊤ := ne_top_of_le_ne_top hU (measure_mono h3U)
  have hE4 : volume E₄ ≠ ⊤ := ne_top_of_le_ne_top hU (measure_mono h4U)
  have hE12fin : volume (E₁ ∪ E₂) ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hE1, hE2⟩) (measure_union_le _ _)
  have hE34fin : volume (E₃ ∪ E₄) ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hE3, hE4⟩) (measure_union_le _ _)
  have hd12_34 : Disjoint (E₁ ∪ E₂) (E₃ ∪ E₄) :=
    (h13.union_right h14).union_left (h23.union_right h24)
  have hdK : Disjoint K ((E₁ ∪ E₂) ∪ (E₃ ∪ E₄)) :=
    (hK1.union_right hK2).union_right (hK3.union_right hK4)
  have hsub : (E₁ ∪ E₂) ∪ (E₃ ∪ E₄) ⊆ U :=
    union_subset (union_subset h1U h2U) (union_subset h3U h4U)
  have hmain := area_add_le_of_disjoint_subset hKU hsub hdK hEall hU
  rw [area_union_disjoint hd12_34 hE34 hE12fin hE34fin,
      area_union_disjoint h12 hm2 hE1 hE2,
      area_union_disjoint h34 hm4 hE3 hE4] at hmain
  linarith

/-- Pairwise disjoint union of 5 measurable finite-measure sets. -/
lemma area_five_disjoint {E₀ E₁ E₂ E₃ E₄ : Set (ℝ × ℝ)}
    (hm1 : MeasurableSet E₁) (hm2 : MeasurableSet E₂)
    (hm3 : MeasurableSet E₃) (hm4 : MeasurableSet E₄)
    (h01 : Disjoint E₀ E₁) (h02 : Disjoint E₀ E₂) (h03 : Disjoint E₀ E₃) (h04 : Disjoint E₀ E₄)
    (h12 : Disjoint E₁ E₂) (h13 : Disjoint E₁ E₃) (h14 : Disjoint E₁ E₄)
    (h23 : Disjoint E₂ E₃) (h24 : Disjoint E₂ E₄) (h34 : Disjoint E₃ E₄)
    (hf0 : volume E₀ ≠ ⊤) (hf1 : volume E₁ ≠ ⊤) (hf2 : volume E₂ ≠ ⊤)
    (hf3 : volume E₃ ≠ ⊤) (hf4 : volume E₄ ≠ ⊤) :
    area (E₀ ∪ E₁ ∪ E₂ ∪ E₃ ∪ E₄) = area E₀ + area E₁ + area E₂ + area E₃ + area E₄ := by
  have hf01 : volume (E₀ ∪ E₁) ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hf0, hf1⟩) (measure_union_le _ _)
  have hf012 : volume (E₀ ∪ E₁ ∪ E₂) ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hf01, hf2⟩) (measure_union_le _ _)
  have hf0123 : volume (E₀ ∪ E₁ ∪ E₂ ∪ E₃) ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hf012, hf3⟩) (measure_union_le _ _)
  rw [area_union_disjoint (((h04.union_left h14).union_left h24).union_left h34) hm4 hf0123 hf4,
      area_union_disjoint ((h03.union_left h13).union_left h23) hm3 hf012 hf3,
      area_union_disjoint (h02.union_left h12) hm2 hf01 hf2,
      area_union_disjoint h01 hm1 hf0 hf1]

lemma closedSet_inter_nonempty_iff (S T : Square) :
    (S.closedSet ∩ T.closedSet).Nonempty ↔
      S.x ≤ T.x + T.s ∧ T.x ≤ S.x + S.s ∧ S.y ≤ T.y + T.s ∧ T.y ≤ S.y + S.s := by
  constructor
  · rintro ⟨⟨px, py⟩, ⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩, ⟨⟨gx1, gx2⟩, ⟨gy1, gy2⟩⟩⟩
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨(max S.x T.x, max S.y T.y), ?_, ?_⟩
    · exact ⟨⟨le_max_left _ _, max_le (by linarith [S.hs]) h2⟩,
             ⟨le_max_left _ _, max_le (by linarith [S.hs]) h4⟩⟩
    · exact ⟨⟨le_max_right _ _, max_le h1 (by linarith [T.hs])⟩,
             ⟨le_max_right _ _, max_le h3 (by linarith [T.hs])⟩⟩

lemma closedSet_subset_inflatedBox {S T : Square} (hS : S.s ≤ 1)
    (hinter : (S.closedSet ∩ T.closedSet).Nonempty) :
    S.closedSet ⊆ T.inflatedBox := by
  rw [closedSet_inter_nonempty_iff] at hinter
  intro ⟨px, py⟩ ⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

lemma unionClosed_interNeigh_singleton_subset_inflatedBox {F : Finset Square} {T : Square}
    (hle : ∀ S ∈ F, S.s ≤ 1) :
    unionClosed (interNeigh F {T}) ⊆ T.inflatedBox := by
  intro p hp
  simp only [unionClosed, mem_iUnion, mem_interNeigh_singleton] at hp
  rcases hp with ⟨S, ⟨hSF, hinter⟩, hpS⟩
  exact closedSet_subset_inflatedBox (hle S hSF) hinter hpS

lemma interNeigh_pair_eq (F : Finset Square) (S T : Square) :
    interNeigh F {S, T} = interNeigh F {S} ∪ interNeigh F {T} := by
  ext U
  simp only [Finset.mem_union, mem_interNeigh, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hUF, V, hV, h⟩
    rcases hV with rfl | rfl
    · exact Or.inl ⟨hUF, V, rfl, h⟩
    · exact Or.inr ⟨hUF, V, rfl, h⟩
  · rintro (⟨hUF, V, hV, h⟩ | ⟨hUF, V, hV, h⟩)
    · exact ⟨hUF, V, Or.inl hV, h⟩
    · exact ⟨hUF, V, Or.inr hV, h⟩

lemma unionClosed_union (A B : Finset Square) :
    unionClosed (A ∪ B) = unionClosed A ∪ unionClosed B := by
  ext p
  simp [unionClosed, or_and_right, exists_or]

/-! ## Section 2: Local Selection Predicate and Measure-Preserving / Scaling Symmetries -/

/-- Negation of the Local Selection Lemma with constant `λ = 25/3`. -/
def LocalSelectionFails (F : Finset Square) : Prop :=
  ∀ J ⊆ F, J.Nonempty →
    (J : Set Square).Pairwise (fun S T => Disjoint S.closedSet T.closedSet) →
    (25 / 3 : ℝ) * area (unionClosed J) < area (unionClosed (interNeigh F J))

/-- A bijective coordinate transformation mapping squares to squares with constant area scaling. -/
structure SquareTransform where
  sqMap : Square → Square
  ptMap : ℝ × ℝ → ℝ × ℝ
  sqMap_inj : Function.Injective sqMap
  ptMap_inj : Function.Injective ptMap
  image_closedSet : ∀ S, ptMap '' S.closedSet = (sqMap S).closedSet
  scale : ℝ
  hscale : 0 < scale
  volume_image : ∀ A, MeasurableSet A → volume (ptMap '' A) = ENNReal.ofReal scale * volume A

lemma SquareTransform.area_image (Φ : SquareTransform) {A : Set (ℝ × ℝ)} (hA : MeasurableSet A) :
    area (Φ.ptMap '' A) = Φ.scale * area A := by
  unfold area
  rw [Φ.volume_image A hA, ENNReal.toReal_mul, ENNReal.toReal_ofReal (le_of_lt Φ.hscale)]

lemma SquareTransform.disjoint_iff (Φ : SquareTransform) (S T : Square) :
    Disjoint (Φ.sqMap S).closedSet (Φ.sqMap T).closedSet ↔ Disjoint S.closedSet T.closedSet := by
  rw [← Φ.image_closedSet, ← Φ.image_closedSet, Set.disjoint_image_iff Φ.ptMap_inj]

lemma SquareTransform.inter_nonempty_iff (Φ : SquareTransform) (S T : Square) :
    ((Φ.sqMap S).closedSet ∩ (Φ.sqMap T).closedSet).Nonempty ↔
      (S.closedSet ∩ T.closedSet).Nonempty := by
  rw [← Φ.image_closedSet, ← Φ.image_closedSet, ← Set.image_inter Φ.ptMap_inj]
  exact Set.image_nonempty

lemma SquareTransform.unionClosed_image (Φ : SquareTransform) (G : Finset Square) :
    unionClosed (G.image Φ.sqMap) = Φ.ptMap '' unionClosed G := by
  ext p
  simp only [unionClosed, mem_iUnion, Finset.mem_image, mem_image]
  constructor
  · rintro ⟨_, ⟨S, hSG, rfl⟩, hp⟩
    rw [← Φ.image_closedSet] at hp
    rcases hp with ⟨q, hq, rfl⟩
    exact ⟨q, ⟨S, hSG, hq⟩, rfl⟩
  · rintro ⟨q, ⟨S, hSG, hq⟩, rfl⟩
    refine ⟨Φ.sqMap S, ⟨S, hSG, rfl⟩, ?_⟩
    rw [← Φ.image_closedSet]
    exact ⟨q, hq, rfl⟩

lemma SquareTransform.interNeigh_image (Φ : SquareTransform) (F J : Finset Square) :
    interNeigh (F.image Φ.sqMap) (J.image Φ.sqMap) = (interNeigh F J).image Φ.sqMap := by
  ext U
  simp only [interNeigh, Finset.mem_filter, Finset.mem_image]
  constructor
  · rintro ⟨⟨S, hSF, rfl⟩, ⟨_, ⟨T, hTJ, rfl⟩, hinter⟩⟩
    exact ⟨S, ⟨hSF, T, hTJ, (Φ.inter_nonempty_iff S T).mp hinter⟩, rfl⟩
  · rintro ⟨S, ⟨hSF, T, hTJ, hinter⟩, rfl⟩
    exact ⟨⟨S, hSF, rfl⟩, Φ.sqMap T, ⟨T, hTJ, rfl⟩, (Φ.inter_nonempty_iff S T).mpr hinter⟩

lemma SquareTransform.preserves_localSelectionFails (Φ : SquareTransform) {F : Finset Square}
    (hfail : LocalSelectionFails F) : LocalSelectionFails (F.image Φ.sqMap) := by
  intro J' hJ'F hJ'ne hJ'disj
  classical
  let J : Finset Square := F.filter (fun S => Φ.sqMap S ∈ J')
  have hJsub : J ⊆ F := Finset.filter_subset _ _
  have hJimg : J.image Φ.sqMap = J' := by
    ext U
    simp only [J, Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨S, ⟨_, hS⟩, rfl⟩; exact hS
    · intro hU
      rcases Finset.mem_image.mp (hJ'F hU) with ⟨S, hSF, rfl⟩
      exact ⟨S, ⟨hSF, hU⟩, rfl⟩
  have hJne : J.Nonempty := by
    rcases hJ'ne with ⟨U, hU⟩
    rcases Finset.mem_image.mp (hJ'F hU) with ⟨S, hSF, rfl⟩
    exact ⟨S, Finset.mem_filter.mpr ⟨hSF, hU⟩⟩
  have hJdisj : (J : Set Square).Pairwise (fun S T => Disjoint S.closedSet T.closedSet) := by
    intro S hS T hT hST
    have hS' : Φ.sqMap S ∈ J' := (Finset.mem_filter.mp hS).2
    have hT' : Φ.sqMap T ∈ J' := (Finset.mem_filter.mp hT).2
    have hne' : Φ.sqMap S ≠ Φ.sqMap T := fun h => hST (Φ.sqMap_inj h)
    exact (Φ.disjoint_iff S T).mp (hJ'disj hS' hT' hne')
  have hlt := hfail J hJsub hJne hJdisj
  rw [← hJimg, Φ.interNeigh_image, Φ.unionClosed_image, Φ.unionClosed_image,
      Φ.area_image (measurableSet_unionClosed _), Φ.area_image (measurableSet_unionClosed _)]
  nlinarith [Φ.hscale]

/-- Helper for involutions (`g ∘ g = id`) that preserve Lebesgue measure on `ℝ × ℝ`. -/
lemma volume_image_of_measurePreserving_invol {g : ℝ × ℝ → ℝ × ℝ}
    (hmp : MeasurePreserving g volume volume) (hinvol : Function.Involutive g) (A : Set (ℝ × ℝ)) :
    volume (g '' A) = volume A := by
  have heq : ∀ s : Set (ℝ × ℝ), g '' s = g ⁻¹' s := fun s => by
    ext p
    constructor
    · rintro ⟨q, hq, rfl⟩; simp [hinvol q, hq]
    · intro hp; exact ⟨g p, hp, hinvol p⟩
  rw [heq A]
  exact hmp.measure_preimage_emb
    ⟨hinvol.bijective.injective, hmp.measurable, fun s hs => by rw [heq s]; exact hmp.measurable hs⟩ A

lemma real_measurePreserving_sub_left (a : ℝ) :
    MeasurePreserving (fun x : ℝ => a - x) volume volume := by
  have h1 : MeasurePreserving (fun x : ℝ => -x) volume volume := by
    refine ⟨measurable_neg, ?_⟩
    ext s hs
    rw [Measure.map_apply measurable_neg hs]
    have hpre : Neg.neg ⁻¹' s = ((-1 : ℝ) • ·) ⁻¹' s := by ext x; simp
    rw [hpre, Measure.addHaar_preimage_smul volume (by norm_num : (-1 : ℝ) ≠ 0)]
    simp
  have h2 : MeasurePreserving (fun x : ℝ => a + x) volume volume :=
    measurePreserving_add_left volume a
  simpa only [Function.comp_def, sub_eq_add_neg] using h2.comp h1

/-- Axis swap `(x, y) ↦ (y, x)`. -/
def swapSq (S : Square) : Square := ⟨S.y, S.x, S.s, S.hs⟩

lemma swapSq_invol : Function.Involutive swapSq := fun ⟨_, _, _, _⟩ => rfl

def swapTransform : SquareTransform where
  sqMap := swapSq
  ptMap := Prod.swap
  sqMap_inj := swapSq_invol.injective
  ptMap_inj := Prod.swap_injective
  image_closedSet := fun S => by
    ext ⟨x, y⟩
    simp [swapSq, Square.closedSet, rect, mem_image, Prod.swap]
    tauto
  scale := 1
  hscale := one_pos
  volume_image := fun A _ => by
    rw [ENNReal.ofReal_one, one_mul]
    have hmp : MeasurePreserving Prod.swap (volume : Measure (ℝ × ℝ)) volume := by
      rw [Measure.volume_eq_prod]
      exact Measure.measurePreserving_swap
    exact volume_image_of_measurePreserving_invol hmp Prod.swap_swap A

/-- Vertical reflection `(x, y) ↦ (x, 1 - y)`. -/
def reflYSq (S : Square) : Square := ⟨S.x, 1 - (S.y + S.s), S.s, S.hs⟩

def reflYPt (p : ℝ × ℝ) : ℝ × ℝ := (p.1, 1 - p.2)

lemma reflYSq_invol : Function.Involutive reflYSq := fun ⟨x, y, s, hs⟩ => by
  simp only [reflYSq]
  congr 1
  ring

lemma reflYPt_invol : Function.Involutive reflYPt := fun ⟨x, y⟩ => by
  simp [reflYPt]

def reflYTransform : SquareTransform where
  sqMap := reflYSq
  ptMap := reflYPt
  sqMap_inj := reflYSq_invol.injective
  ptMap_inj := reflYPt_invol.injective
  image_closedSet := fun S => by
    ext ⟨x, y⟩
    simp only [reflYSq, reflYPt, Square.closedSet, rect, mem_image, mem_prod, mem_Icc, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨a, b⟩, ⟨⟨ha1, ha2⟩, ⟨hb1, hb2⟩⟩, rfl, rfl⟩
      exact ⟨⟨ha1, ha2⟩, ⟨by linarith, by linarith⟩⟩
    · rintro ⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩
      exact ⟨(x, 1 - y), ⟨⟨hx1, hx2⟩, ⟨by linarith, by linarith⟩⟩, rfl, by ring⟩
  scale := 1
  hscale := one_pos
  volume_image := fun A _ => by
    rw [ENNReal.ofReal_one, one_mul]
    have hmp : MeasurePreserving reflYPt (volume : Measure (ℝ × ℝ)) volume := by
      rw [Measure.volume_eq_prod]
      exact (MeasurePreserving.id volume).prod (real_measurePreserving_sub_left 1)
    exact volume_image_of_measurePreserving_invol hmp reflYPt_invol A

/-- 180° rotation `(x, y) ↦ (1 - x, 1 - y)`. -/
def rot180Sq (S : Square) : Square := ⟨1 - (S.x + S.s), 1 - (S.y + S.s), S.s, S.hs⟩

def rot180Pt (p : ℝ × ℝ) : ℝ × ℝ := (1 - p.1, 1 - p.2)

lemma rot180Sq_invol : Function.Involutive rot180Sq := fun ⟨x, y, s, hs⟩ => by
  simp only [rot180Sq]
  congr 1 <;> ring

lemma rot180Pt_invol : Function.Involutive rot180Pt := fun ⟨x, y⟩ => by
  simp [rot180Pt]

def rot180Transform : SquareTransform where
  sqMap := rot180Sq
  ptMap := rot180Pt
  sqMap_inj := rot180Sq_invol.injective
  ptMap_inj := rot180Pt_invol.injective
  image_closedSet := fun S => by
    ext ⟨x, y⟩
    simp only [rot180Sq, rot180Pt, Square.closedSet, rect, mem_image, mem_prod, mem_Icc, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨a, b⟩, ⟨⟨ha1, ha2⟩, ⟨hb1, hb2⟩⟩, rfl, rfl⟩
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    · rintro ⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩
      exact ⟨(1 - x, 1 - y), ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩,
        by ring, by ring⟩
  scale := 1
  hscale := one_pos
  volume_image := fun A _ => by
    rw [ENNReal.ofReal_one, one_mul]
    have hmp : MeasurePreserving rot180Pt (volume : Measure (ℝ × ℝ)) volume := by
      rw [Measure.volume_eq_prod]
      exact (real_measurePreserving_sub_left 1).prod (real_measurePreserving_sub_left 1)
    exact volume_image_of_measurePreserving_invol hmp rot180Pt_invol A

/-- Translation + isotropic scaling `(x, y) ↦ ((x - x₀) / s₀, (y - y₀) / s₀)`. -/
def scaleTransSq (x₀ y₀ s₀ : ℝ) (hs₀ : 0 < s₀) (S : Square) : Square :=
  ⟨(S.x - x₀) / s₀, (S.y - y₀) / s₀, S.s / s₀, div_pos S.hs hs₀⟩

def scaleTransPt (x₀ y₀ s₀ : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  ((p.1 - x₀) / s₀, (p.2 - y₀) / s₀)

lemma real_map_affine (c s₀ : ℝ) (hs₀ : 0 < s₀) :
    Measure.map (fun x : ℝ => s₀ * x + c) volume = ENNReal.ofReal s₀⁻¹ • volume := by
  have hsne : s₀ ≠ 0 := ne_of_gt hs₀
  ext A hA
  rw [Measure.map_apply (by fun_prop) hA, Measure.smul_apply, smul_eq_mul]
  have hpre : (fun x : ℝ => s₀ * x + c) ⁻¹' A = (s₀ • ·) ⁻¹' ((· + c) ⁻¹' A) := by
    ext x; simp [smul_eq_mul]
  rw [hpre, Measure.addHaar_preimage_smul volume hsne,
      measure_preimage_add_right volume c A,
      Module.finrank_self, pow_one, abs_of_pos (inv_pos.mpr hs₀)]

def scaleTransTransform (x₀ y₀ s₀ : ℝ) (hs₀ : 0 < s₀) : SquareTransform where
  sqMap := scaleTransSq x₀ y₀ s₀ hs₀
  ptMap := scaleTransPt x₀ y₀ s₀
  sqMap_inj := fun S T h => by
    cases S; cases T
    simp only [scaleTransSq, Square.mk.injEq] at h
    rcases h with ⟨h1, h2, h3⟩
    have hsne : s₀ ≠ 0 := ne_of_gt hs₀
    field_simp [hsne] at h1 h2 h3
    congr 1 <;> linarith
  ptMap_inj := fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h => by
    simp only [scaleTransPt, Prod.mk.injEq] at h
    have hsne : s₀ ≠ 0 := ne_of_gt hs₀
    have h1 := h.1
    have h2 := h.2
    field_simp [hsne] at h1 h2
    ext <;> dsimp <;> linarith
  image_closedSet := fun S => by
    ext ⟨x, y⟩
    have hsne : s₀ ≠ 0 := ne_of_gt hs₀
    simp only [scaleTransSq, scaleTransPt, Square.closedSet, rect, mem_image, mem_prod, mem_Icc,
      Prod.mk.injEq]
    constructor
    · rintro ⟨⟨a, b⟩, ⟨⟨ha1, ha2⟩, ⟨hb1, hb2⟩⟩, rfl, rfl⟩
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
      · exact div_le_div_of_nonneg_right (by linarith) (le_of_lt hs₀)
      · rw [← add_div]; exact div_le_div_of_nonneg_right (by linarith) (le_of_lt hs₀)
      · exact div_le_div_of_nonneg_right (by linarith) (le_of_lt hs₀)
      · rw [← add_div]; exact div_le_div_of_nonneg_right (by linarith) (le_of_lt hs₀)
    · rintro ⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩
      refine ⟨(x₀ + s₀ * x, y₀ + s₀ * y), ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ?_, ?_⟩
      · have := (div_le_iff₀ hs₀).mp hx1; linarith
      · rw [← add_div] at hx2; have := (le_div_iff₀ hs₀).mp hx2; linarith
      · have := (div_le_iff₀ hs₀).mp hy1; linarith
      · rw [← add_div] at hy2; have := (le_div_iff₀ hs₀).mp hy2; linarith
      · field_simp; ring
      · field_simp; ring
  scale := s₀⁻¹ ^ 2
  hscale := sq_pos_of_pos (inv_pos.mpr hs₀)
  volume_image := fun A hA => by
    have hsne : s₀ ≠ 0 := ne_of_gt hs₀
    let gx : ℝ → ℝ := fun x => s₀ * x + x₀
    let gy : ℝ → ℝ := fun y => s₀ * y + y₀
    have hpre : scaleTransPt x₀ y₀ s₀ '' A = Prod.map gx gy ⁻¹' A := by
      ext ⟨x, y⟩
      simp only [scaleTransPt, gx, gy, mem_image, mem_preimage, Prod.map_apply, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨a, b⟩, hab, rfl, rfl⟩
        convert hab using 1
        ext <;> dsimp <;> field_simp <;> ring
      · intro h
        exact ⟨(s₀ * x + x₀, s₀ * y + y₀), h, by field_simp; ring, by field_simp; ring⟩
    rw [hpre, Measure.volume_eq_prod]
    have hmap : Measure.map (Prod.map gx gy) ((volume : Measure ℝ).prod volume) =
        ENNReal.ofReal (s₀⁻¹ ^ 2) • ((volume : Measure ℝ).prod volume) := by
      have hgx : Measurable gx := by fun_prop
      have hgy : Measurable gy := by fun_prop
      rw [← Measure.map_prod_map volume volume hgx hgy,
          real_map_affine x₀ s₀ hs₀, real_map_affine y₀ s₀ hs₀,
          Measure.prod_smul_left, Measure.prod_smul_right, smul_smul,
          ← ENNReal.ofReal_mul (inv_nonneg.mpr (le_of_lt hs₀)), sq]
    have hmeas : Measurable (Prod.map gx gy) := (by fun_prop : Measurable gx).prodMap (by fun_prop)
    have heval := congrArg (fun μ => μ A) hmap
    rw [Measure.map_apply hmeas hA, Measure.smul_apply, smul_eq_mul] at heval
    exact heval

/-! ## Section 3: Exact Rational Algebraic Core (Zero Calculus, Zero Square Roots) -/

noncomputable def bTop (W l d : ℝ) : ℝ :=
  782/1000 + 70/100 * (W - 29/10) - 12/100 * (l - 95/100) + 12/100 * d
noncomputable def b1 (W l d : ℝ) : ℝ :=
  826/1000 + 72/100 * (W - 29/10) - 12/100 * (l - 95/100) + 12/100 * d
noncomputable def b2 (W l d : ℝ) : ℝ :=
  866/1000 + 68/100 * (W - 29/10) - 12/100 * (l - 95/100) + 12/100 * d
noncomputable def b3 (W l d : ℝ) : ℝ :=
  908/1000 + 64/100 * (W - 29/10) - 10/100 * (l - 95/100) + 10/100 * d
noncomputable def b4 (W l d : ℝ) : ℝ :=
  948/1000 + 60/100 * (W - 29/10) - 10/100 * (l - 95/100) + 10/100 * d
noncomputable def bUniv (W : ℝ) : ℝ :=
  866/1000 + 54/100 * (W - 29/10)

noncomputable def FStrip (W span l d : ℝ) : ℝ :=
  span * (1 - bTop W l d)
  + (1 - b1 W l d) * (bTop W l d - 45/100)
  + 35/100 * (1 - b2 W l d)
  + 35/100 * (1 - b3 W l d)
  + 40/100 * (1 - b4 W l d)

noncomputable def FUniv (W : ℝ) : ℝ := 70/100 * (1 - bUniv W)

lemma W_ge_28867 {W : ℝ} (hW0 : 0 ≤ W) (hW2 : 3 * W^2 ≥ 25) : 28867/10000 ≤ W := by
  nlinarith

lemma bTop_bounds {W l d : ℝ} (hW0 : 0 ≤ W) (hW2 : 3 * W^2 ≥ 25) (_hW3 : W ≤ 3)
    (_hl1 : W - 2 ≤ l) (hl2 : l ≤ 1) (hd1 : 0 ≤ d) (_hd2 : d ≤ 45/100) :
    45/100 < bTop W l d ∧ bTop W l d ≤ W - 2 ∧ bTop W l d < 1 ∧ 3/11 ≤ bTop W l d := by
  have hWlo : 28867/10000 ≤ W := W_ge_28867 hW0 hW2
  unfold bTop
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

lemma bk_bounds {W l d : ℝ} (hW0 : 0 ≤ W) (hW2 : 3 * W^2 ≥ 25) (_hW3 : W ≤ 3)
    (_hl1 : W - 2 ≤ l) (hl2 : l ≤ 1) (hd1 : 0 ≤ d) (_hd2 : d ≤ 45/100) :
    (3/11 ≤ b1 W l d ∧ 1 - b1 W l d ≤ 19/100) ∧
    (3/11 ≤ b2 W l d ∧ 1 - b2 W l d ≤ 19/100) ∧
    (3/11 ≤ b3 W l d ∧ 1 - b3 W l d ≤ 19/100) ∧
    (3/11 ≤ b4 W l d ∧ 1 - b4 W l d ≤ 19/100) := by
  have hWlo : 28867/10000 ≤ W := W_ge_28867 hW0 hW2
  unfold b1 b2 b3 b4
  refine ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩,
          ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

lemma bUniv_bounds {W : ℝ} (hW0 : 0 ≤ W) (hW2 : 3 * W^2 ≥ 25) (hW3 : W ≤ 3) :
    3/11 ≤ bUniv W ∧ 85/100 ≤ bUniv W ∧ bUniv W < 1 := by
  have hWlo : 28867/10000 ≤ W := W_ge_28867 hW0 hW2
  unfold bUniv
  exact ⟨by linarith, by linarith, by linarith⟩

lemma q_top (W l d : ℝ) (hW0 : 0 ≤ W) (hW2 : 3 * W^2 ≥ 25) (hW3 : W ≤ 3)
    (hl1 : W - 2 ≤ l) (hl2 : l ≤ 1) (hd1 : 0 ≤ d) (hd2 : d ≤ 45/100) :
    22/3 * (bTop W l d)^2 - 3 * (bTop W l d) + (16/3 - W^2 + l - d) ≥ 0 := by
  have hWlo : 2886/1000 ≤ W := by nlinarith
  unfold bTop
  nlinarith [sq_nonneg (W - 29/10), sq_nonneg (l - 95/100), sq_nonneg (d - 2/10)]

lemma q_s1 (W l d : ℝ) (hW0 : 0 ≤ W) (hW2 : 3 * W^2 ≥ 25) (_hW3 : W ≤ 3)
    (hl1 : W - 2 ≤ l) (hl2 : l ≤ 1) (hd1 : 0 ≤ d) (hd2 : d ≤ 45/100) :
    22/3 * (b1 W l d)^2 - 4 * (b1 W l d) + (16/3 - W^2 + l + 45/100 - d) ≥ 0 := by
  have hWlo : 2886/1000 ≤ W := by nlinarith
  unfold b1
  nlinarith [sq_nonneg (W - 29/10), sq_nonneg (l - 95/100), sq_nonneg (d - 2/10)]

lemma q_s2 (W l d : ℝ) (hW0 : 0 ≤ W) (hW2 : 3 * W^2 ≥ 25) (_hW3 : W ≤ 3)
    (hl1 : W - 2 ≤ l) (hl2 : l ≤ 1) (hd1 : 0 ≤ d) (hd2 : d ≤ 45/100) :
    22/3 * (b2 W l d)^2 - 4 * (b2 W l d) + (16/3 - W^2 + l + 10/100 - d) ≥ 0 := by
  have hWlo : 2886/1000 ≤ W := by nlinarith
  unfold b2
  nlinarith [sq_nonneg (W - 29/10), sq_nonneg (l - 95/100), sq_nonneg (d - 2/10)]

lemma q_s3 (W l d : ℝ) (hW0 : 0 ≤ W) (hW2 : 3 * W^2 ≥ 25) (_hW3 : W ≤ 3)
    (hl1 : W - 2 ≤ l) (hl2 : l ≤ 1) (hd1 : 0 ≤ d) (hd2 : d ≤ 45/100) :
    22/3 * (b3 W l d)^2 - 4 * (b3 W l d) + (16/3 - W^2 + l - 25/100 - d) ≥ 0 := by
  have hWlo : 2886/1000 ≤ W := by nlinarith
  unfold b3
  nlinarith [sq_nonneg (W - 29/10), sq_nonneg (l - 95/100), sq_nonneg (d - 2/10)]

lemma q_s4 (W l d : ℝ) (hW0 : 0 ≤ W) (hW2 : 3 * W^2 ≥ 25) (_hW3 : W ≤ 3)
    (hl1 : W - 2 ≤ l) (hl2 : l ≤ 1) (hd1 : 0 ≤ d) (hd2 : d ≤ 45/100) :
    22/3 * (b4 W l d)^2 - 4 * (b4 W l d) + (16/3 - W^2 + l - 65/100 - d) ≥ 0 := by
  have hWlo : 2886/1000 ≤ W := by nlinarith
  unfold b4
  nlinarith [sq_nonneg (W - 29/10), sq_nonneg (l - 95/100), sq_nonneg (d - 2/10)]

lemma q_univ (W : ℝ) (hW0 : 0 ≤ W) (hW2 : 3 * W^2 ≥ 25) (hW3 : W ≤ 3) :
    22/3 * (bUniv W)^2 - 4 * (bUniv W) + (13/3 - W^2 + W - 85/100) ≥ 0 := by
  have hWlo : 2886/1000 ≤ W := by nlinarith
  unfold bUniv
  nlinarith [sq_nonneg (W - 29/10)]

/-! ## Section 4: 2-Step Lookahead Forbidden Point Criterion and Unified Left Strips -/

/-- The unit square `[0, 1] × [0, 1]`. -/
def unitSquare : Square := ⟨0, 0, 1, one_pos⟩

/-- A normalized failing configuration centered at `S₀ = [0, 1]²` inside a square box
`R̃₀ = [-a₁, 1 + a₂] × [-c₁, 1 + c₂]` of side `W = 1 + a₁ + a₂ = 1 + c₁ + c₂`. -/
structure NormalizedConfig where
  F : Finset Square
  hS0 : unitSquare ∈ F
  hle1 : ∀ S ∈ F, S.s ≤ 1
  hfail : LocalSelectionFails F
  a₁ : ℝ
  a₂ : ℝ
  c₁ : ℝ
  c₂ : ℝ
  ha₁0 : 0 ≤ a₁
  ha₁1 : a₁ ≤ 1
  ha₂0 : 0 ≤ a₂
  ha₂1 : a₂ ≤ 1
  hc₁0 : 0 ≤ c₁
  hc₁1 : c₁ ≤ 1
  hc₂0 : 0 ≤ c₂
  hc₂1 : c₂ ≤ 1
  hsq : a₁ + a₂ = c₁ + c₂
  hW2 : 3 * (1 + a₁ + a₂)^2 ≥ 25
  hR0 : unionClosed (interNeigh F {unitSquare}) ⊆ rect (-a₁) (1 + a₂) (-c₁) (1 + c₂)

def NormalizedConfig.W (C : NormalizedConfig) : ℝ := 1 + C.a₁ + C.a₂

def NormalizedConfig.R0 (C : NormalizedConfig) : Set (ℝ × ℝ) :=
  rect (-C.a₁) (1 + C.a₂) (-C.c₁) (1 + C.c₂)

lemma NormalizedConfig.W_bounds (C : NormalizedConfig) :
    28867/10000 ≤ C.W ∧ C.W ≤ 3 ∧ 0 ≤ C.W := by
  have hW0 : 0 ≤ C.W := by unfold NormalizedConfig.W; linarith [C.ha₁0, C.ha₂0]
  have hW3 : C.W ≤ 3 := by unfold NormalizedConfig.W; linarith [C.ha₁1, C.ha₂1]
  have hWlo : 28867/10000 ≤ C.W := W_ge_28867 hW0 C.hW2
  exact ⟨hWlo, hW3, hW0⟩

lemma NormalizedConfig.reaches_ge (C : NormalizedConfig) :
    C.W - 2 ≤ C.a₁ ∧ C.W - 2 ≤ C.a₂ ∧ C.W - 2 ≤ C.c₁ ∧ C.W - 2 ≤ C.c₂ := by
  unfold NormalizedConfig.W
  refine ⟨by linarith [C.ha₂1], by linarith [C.ha₁1],
          by linarith [C.hc₂1, C.hsq], by linarith [C.hc₁1, C.hsq]⟩

/-- Transporting a `NormalizedConfig` by axis swap `(x, y) ↦ (y, x)`. -/
def NormalizedConfig.swap (C : NormalizedConfig) : NormalizedConfig where
  F := C.F.image swapSq
  hS0 := Finset.mem_image.mpr ⟨unitSquare, C.hS0, rfl⟩
  hle1 := fun S hS => by
    rcases Finset.mem_image.mp hS with ⟨U, hU, rfl⟩
    exact C.hle1 U hU
  hfail := swapTransform.preserves_localSelectionFails C.hfail
  a₁ := C.c₁
  a₂ := C.c₂
  c₁ := C.a₁
  c₂ := C.a₂
  ha₁0 := C.hc₁0
  ha₁1 := C.hc₁1
  ha₂0 := C.hc₂0
  ha₂1 := C.hc₂1
  hc₁0 := C.ha₁0
  hc₁1 := C.ha₁1
  hc₂0 := C.ha₂0
  hc₂1 := C.ha₂1
  hsq := C.hsq.symm
  hW2 := by
    have : 1 + C.c₁ + C.c₂ = 1 + C.a₁ + C.a₂ := by linarith [C.hsq]
    rw [this]; exact C.hW2
  hR0 := fun ⟨x, y⟩ hp => by
    have hunit : ({unitSquare} : Finset Square) = ({unitSquare} : Finset Square).image swapSq := by
      ext U; simp [unitSquare, swapSq]
    rw [hunit] at hp
    change (x, y) ∈ unionClosed
      (interNeigh (C.F.image swapTransform.sqMap) (({unitSquare} : Finset Square).image swapTransform.sqMap)) at hp
    rw [swapTransform.interNeigh_image, swapTransform.unionClosed_image] at hp
    rcases hp with ⟨⟨u, v⟩, huv, heq⟩
    simp only [swapTransform, Prod.swap_prod_mk, Prod.mk.injEq] at heq
    rcases heq with ⟨rfl, rfl⟩
    have hmem := C.hR0 huv
    exact ⟨hmem.2, hmem.1⟩

/-- Transporting a `NormalizedConfig` by 180° rotation `(x, y) ↦ (1 - x, 1 - y)`. -/
def NormalizedConfig.rot180 (C : NormalizedConfig) : NormalizedConfig where
  F := C.F.image rot180Sq
  hS0 := Finset.mem_image.mpr ⟨unitSquare, C.hS0, by simp [unitSquare, rot180Sq]⟩
  hle1 := fun S hS => by
    rcases Finset.mem_image.mp hS with ⟨U, hU, rfl⟩
    exact C.hle1 U hU
  hfail := rot180Transform.preserves_localSelectionFails C.hfail
  a₁ := C.a₂
  a₂ := C.a₁
  c₁ := C.c₂
  c₂ := C.c₁
  ha₁0 := C.ha₂0
  ha₁1 := C.ha₂1
  ha₂0 := C.ha₁0
  ha₂1 := C.ha₁1
  hc₁0 := C.hc₂0
  hc₁1 := C.hc₂1
  hc₂0 := C.hc₁0
  hc₂1 := C.hc₁1
  hsq := by linarith [C.hsq]
  hW2 := by
    have : 1 + C.a₂ + C.a₁ = 1 + C.a₁ + C.a₂ := by ring
    rw [this]; exact C.hW2
  hR0 := fun ⟨x, y⟩ hp => by
    have hunit : ({unitSquare} : Finset Square) = ({unitSquare} : Finset Square).image rot180Sq := by
      ext U; simp [unitSquare, rot180Sq]
    rw [hunit] at hp
    change (x, y) ∈ unionClosed
      (interNeigh (C.F.image rot180Transform.sqMap) (({unitSquare} : Finset Square).image rot180Transform.sqMap)) at hp
    rw [rot180Transform.interNeigh_image, rot180Transform.unionClosed_image] at hp
    rcases hp with ⟨⟨u, v⟩, huv, heq⟩
    simp only [rot180Transform, rot180Pt, Prod.mk.injEq] at heq
    rcases heq with ⟨rfl, rfl⟩
    have ⟨⟨hu1, hu2⟩, ⟨hv1, hv2⟩⟩ := C.hR0 huv
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

/-- **2-Step Lookahead Forbidden Point Criterion**:
If `p` lies outside `[-1, 2]²` and every square `V ∈ F` containing `p` and meeting `T`
satisfies `b₀ ≤ V.s` and `M ≤ area (R̃₀ ∩ B(V))`, where `3/11 ≤ b₀` and
`22/3 * b₀² - 4 * b₀ + (13/3 - W² + M) ≥ 0`, then `p ∉ ⋃ K({T})`. -/
lemma forbidden_point_criterion (C : NormalizedConfig) {T : Square} {p : ℝ × ℝ}
    (hpout : p.1 < -1 ∨ 2 < p.1 ∨ p.2 < -1 ∨ 2 < p.2)
    {b₀ M : ℝ} (hb₀ : 3/11 ≤ b₀)
    (hq : 22/3 * b₀^2 - 4 * b₀ + (13/3 - C.W^2 + M) ≥ 0)
    (hV : ∀ V ∈ C.F, p ∈ V.closedSet → (V.closedSet ∩ T.closedSet).Nonempty →
      b₀ ≤ V.s ∧ M ≤ area (C.R0 ∩ V.inflatedBox)) :
    p ∉ unionClosed (interNeigh C.F {T}) := by
  intro hp
  simp only [unionClosed, mem_iUnion, mem_interNeigh_singleton] at hp
  rcases hp with ⟨V, ⟨hVF, hVT⟩, hpV⟩
  have hVs1 : V.s ≤ 1 := C.hle1 V hVF
  have ⟨hbV, hMV⟩ := hV V hVF hpV hVT
  have hdisj : Disjoint unitSquare.closedSet V.closedSet := by
    rw [Set.disjoint_left]
    intro ⟨qx, qy⟩ ⟨⟨hux1, hux2⟩, ⟨huy1, huy2⟩⟩ ⟨⟨hvx1, hvx2⟩, ⟨hvy1, hvy2⟩⟩
    rcases hpV with ⟨⟨hpx1, hpx2⟩, ⟨hpy1, hpy2⟩⟩
    simp only [unitSquare] at hux1 hux2 huy1 huy2
    rcases hpout with h | h | h | h <;> linarith
  have hJsub : ({unitSquare, V} : Finset Square) ⊆ C.F := by
    intro U hU
    simp only [Finset.mem_insert, Finset.mem_singleton] at hU
    rcases hU with rfl | rfl
    · exact C.hS0
    · exact hVF
  have hJdisj : (({unitSquare, V} : Finset Square) : Set Square).Pairwise
      (fun A B => Disjoint A.closedSet B.closedSet) := by
    intro A hA B hB hAB
    simp only [Finset.coe_insert, Finset.coe_singleton, mem_insert_iff, mem_singleton_iff] at hA hB
    rcases hA with rfl | rfl <;> rcases hB with rfl | rfl
    · exact absurd rfl hAB
    · exact hdisj
    · exact hdisj.symm
    · exact absurd rfl hAB
  have hfail := C.hfail {unitSquare, V} hJsub (Finset.insert_nonempty _ _) hJdisj
  rw [area_unionClosed_pair_disjoint unitSquare V hdisj,
      show unitSquare.s ^ 2 = 1 by simp [unitSquare]] at hfail
  have hsub : unionClosed (interNeigh C.F {unitSquare, V}) ⊆ C.R0 ∪ V.inflatedBox := by
    rw [interNeigh_pair_eq, unionClosed_union]
    exact union_subset_union C.hR0 (unionClosed_interNeigh_singleton_subset_inflatedBox C.hle1)
  have hUfin : volume (C.R0 ∪ V.inflatedBox) ≠ ⊤ :=
    ne_top_of_le_ne_top
      (ENNReal.add_ne_top.mpr ⟨volume_rect_ne_top _ _ _ _, volume_rect_ne_top _ _ _ _⟩)
      (measure_union_le _ _)
  have harea_le : area (unionClosed (interNeigh C.F {unitSquare, V})) ≤
      area (C.R0 ∪ V.inflatedBox) := area_mono hsub hUfin
  have hunion_eq : area (C.R0 ∪ V.inflatedBox) =
      C.W^2 + (2 + V.s)^2 - area (C.R0 ∩ V.inflatedBox) := by
    unfold NormalizedConfig.R0 Square.inflatedBox
    rw [area_rect_union_rect (-C.a₁) (1 + C.a₂) (-C.c₁) (1 + C.c₂)
        (V.x - 1) (V.x + V.s + 1) (V.y - 1) (V.y + V.s + 1)
        (by linarith [C.ha₁0, C.ha₂0]) (by linarith [C.hc₁0, C.hc₂0])
        (by linarith [V.hs]) (by linarith [V.hs])]
    have h1 : (1 + C.a₂ - -C.a₁) * (1 + C.c₂ - -C.c₁) = C.W^2 := by
      unfold NormalizedConfig.W
      rw [show 1 + C.c₂ - -C.c₁ = 1 + C.a₁ + C.a₂ by linarith [C.hsq]]
      ring
    have h2 : (V.x + V.s + 1 - (V.x - 1)) * (V.y + V.s + 1 - (V.y - 1)) = (2 + V.s)^2 := by
      ring
    rw [h1, h2]
  have hmono : 0 ≤ (V.s - b₀) * (22/3 * (V.s + b₀) - 4) := by
    have h1 : 0 ≤ V.s - b₀ := by linarith
    have h2 : 0 ≤ 22/3 * (V.s + b₀) - 4 := by linarith
    exact mul_nonneg h1 h2
  have hquad : 22/3 * V.s^2 - 4 * V.s + (13/3 - C.W^2 + M) ≥ 0 := by
    nlinarith
  nlinarith

/-- **Universal Left Middle Rectangle Lemma**:
For `T ∈ interNeigh C.F {unitSquare}` touching the left wall `T.x = -C.a₁`,
there is a measurable set `E ⊆ T.inflatedBox ∩ {p | p.1 < -1 ∧ -1 < p.2 ∧ p.2 < 2}`
disjoint from `unionClosed (interNeigh C.F {T})` with `FUniv C.W ≤ area E`. -/
lemma left_univ_forbidden (C : NormalizedConfig) {T : Square}
    (hT : T ∈ interNeigh C.F {unitSquare}) (hTx : T.x = -C.a₁) :
    ∃ E : Set (ℝ × ℝ), MeasurableSet E ∧
      E ⊆ T.inflatedBox ∧
      E ⊆ {p : ℝ × ℝ | p.1 < -1 ∧ -1 < p.2 ∧ p.2 < 2} ∧
      Disjoint (unionClosed (interNeigh C.F {T})) E ∧
      FUniv C.W ≤ area E := by
  have ⟨hWlo, hW3, hW0⟩ := C.W_bounds
  have ⟨ha1_lo, ha2_lo, hc1_lo, hc2_lo⟩ := C.reaches_ge
  have ⟨hbU_lo, hbU_85, hbU_lt1⟩ := bUniv_bounds hW0 C.hW2 hW3
  have hTinter : (T.closedSet ∩ unitSquare.closedSet).Nonempty := (mem_interNeigh_singleton.mp hT).2
  rw [closedSet_inter_nonempty_iff] at hTinter
  simp only [unitSquare] at hTinter
  let E := orect (-1 - C.a₁) (-C.a₁ - bUniv C.W) (15/100) (85/100)
  refine ⟨E, measurableSet_orect _ _ _ _, ?_, ?_, ?_, ?_⟩
  · intro ⟨px, py⟩ ⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩
    exact ⟨⟨by linarith, by linarith [T.hs]⟩, ⟨by linarith, by linarith⟩⟩
  · intro ⟨px, py⟩ ⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩
    exact ⟨by linarith, by linarith, by linarith⟩
  · rw [Set.disjoint_right]
    intro p hpE
    rcases hpE with ⟨⟨hpx1, hpx2⟩, ⟨hpy1, hpy2⟩⟩
    refine forbidden_point_criterion C (Or.inl (by linarith)) hbU_lo
      (M := C.W - 85/100) (by linarith [q_univ C.W hW0 C.hW2 hW3]) ?_
    intro V hVF hpV hVT
    rcases hpV with ⟨⟨hvx1, hvx2⟩, ⟨hvy1, hvy2⟩⟩
    rw [closedSet_inter_nonempty_iff] at hVT
    have hb : bUniv C.W ≤ V.s := by linarith
    refine ⟨hb, ?_⟩
    unfold NormalizedConfig.R0 Square.inflatedBox
    have hM := area_rect_inter_rect_ge (-C.a₁) (1 + C.a₂) (-C.c₁) (1 + C.c₂)
      (V.x - 1) (V.x + V.s + 1) (V.y - 1) (V.y + V.s + 1)
      1 (C.W - 85/100) (by norm_num) (by linarith) ?_ ?_
    · simpa only [one_mul] using hM
    · have hx1 : max (-C.a₁) (V.x - 1) = -C.a₁ := max_eq_left (by linarith [C.ha₁1])
      rw [hx1, le_sub_iff_add_le, le_min_iff]
      exact ⟨by linarith [C.ha₁0, C.ha₂0], by linarith⟩
    · have hWdef : C.W = 1 + C.c₁ + C.c₂ := by unfold NormalizedConfig.W; linarith [C.hsq]
      rw [le_sub_iff_add_le]
      rcases le_total (-C.c₁) (V.y - 1) with hmy | hmy
      · rw [max_eq_right hmy, le_min_iff]
        exact ⟨by linarith, by linarith⟩
      · rw [max_eq_left hmy, le_min_iff]
        exact ⟨by linarith, by linarith⟩
  · unfold E FUniv
    rw [area_orect (-1 - C.a₁) (-C.a₁ - bUniv C.W) (15/100) (85/100)
        (by linarith) (by norm_num)]
    linarith

/-- Overlap lower bound helper for the left-staircase forbidden rectangles. -/
lemma left_staircase_overlap (C : NormalizedConfig) {T V : Square} {p : ℝ × ℝ} {xCap t : ℝ}
    (hT : T ∈ interNeigh C.F {unitSquare})
    (hTl : C.W - 2 ≤ T.s) (hd0 : 0 ≤ T.y + T.s) (hd1 : T.y + T.s ≤ 45/100) (hxCap : xCap ≤ -1)
    (hpV : p ∈ V.closedSet) (hVT : (V.closedSet ∩ T.closedSet).Nonempty)
    (hpx : p.1 < xCap) (hpy : T.y + T.s + t < p.2)
    (ht_ge : -65/100 ≤ t) (ht_hi : t ≤ C.W - 2) (ht_Vs : t < V.s) :
    1 + T.s + t - (T.y + T.s) ≤ area (C.R0 ∩ V.inflatedBox) := by
  have ⟨hWlo, hW3, hW0⟩ := C.W_bounds
  have ⟨ha1_lo, ha2_lo, hc1_lo, hc2_lo⟩ := C.reaches_ge
  have hTl1 : T.s ≤ 1 := C.hle1 T (mem_interNeigh_singleton.mp hT).1
  have hT_corners_lo : -C.a₁ ≤ T.x ∧ -C.c₁ ≤ T.y := by
    have hp : (T.x, T.y) ∈ T.closedSet := by
      simp [Square.closedSet, rect, le_of_lt T.hs]
    have hmem := C.hR0 (mem_iUnion₂.mpr ⟨T, hT, hp⟩)
    exact ⟨hmem.1.1, hmem.2.1⟩
  rcases hpV with ⟨⟨hvx1, hvx2⟩, ⟨hvy1, hvy2⟩⟩
  rw [closedSet_inter_nonempty_iff] at hVT
  unfold NormalizedConfig.R0 Square.inflatedBox
  have hM := area_rect_inter_rect_ge (-C.a₁) (1 + C.a₂) (-C.c₁) (1 + C.c₂)
    (V.x - 1) (V.x + V.s + 1) (V.y - 1) (V.y + V.s + 1)
    1 (1 + T.s + t - (T.y + T.s)) (by norm_num) (by linarith) ?_ ?_
  · simpa only [one_mul] using hM
  · have hx1 : max (-C.a₁) (V.x - 1) = -C.a₁ := max_eq_left (by linarith [C.ha₁1])
    rw [hx1, le_sub_iff_add_le, le_min_iff]
    exact ⟨by linarith [C.ha₁0, C.ha₂0], by linarith [hT_corners_lo.1]⟩
  · have hWdef : C.W = 1 + C.c₁ + C.c₂ := by unfold NormalizedConfig.W; linarith [C.hsq]
    rw [le_sub_iff_add_le]
    rcases le_total (-C.c₁) (V.y - 1) with hmy | hmy
    · rw [max_eq_right hmy, le_min_iff]
      exact ⟨by linarith, by linarith⟩
    · rw [max_eq_left hmy, le_min_iff]
      exact ⟨by linarith, by linarith [hT_corners_lo.2]⟩

/-- Disjointness helper for one horizontal step rectangle of the left staircase. -/
lemma left_staircase_step_disjoint (C : NormalizedConfig) {T : Square} {xCap bk t_lo t_hi : ℝ}
    (hT : T ∈ interNeigh C.F {unitSquare})
    (hTl : C.W - 2 ≤ T.s) (hd0 : 0 ≤ T.y + T.s) (hd1 : T.y + T.s ≤ 45/100) (hxCap : xCap ≤ -1)
    (hspan : 19/100 ≤ xCap - (T.x - 1))
    (hbk_311 : 3/11 ≤ bk) (ht_ge : -65/100 ≤ t_lo) (ht_hi : t_lo ≤ C.W - 2)
    (hbk_19 : 1 - bk ≤ 19/100) (ht_bk : t_lo < bk)
    (hq : 22/3 * bk^2 - 4 * bk + (16/3 - C.W^2 + T.s + t_lo - (T.y + T.s)) ≥ 0) :
    Disjoint (unionClosed (interNeigh C.F {T}))
      (orect (T.x - 1) (T.x - bk) (T.y + T.s + t_lo) (T.y + T.s + t_hi)) := by
  rw [Set.disjoint_right]
  intro p ⟨⟨_, hpx2⟩, ⟨hpy1, _⟩⟩
  have hq' : 22/3 * bk^2 - 4 * bk + (13/3 - C.W^2 + (1 + T.s + t_lo - (T.y + T.s))) ≥ 0 := by linarith
  refine forbidden_point_criterion C (Or.inl (by linarith)) hbk_311 hq' ?_
  intro V _ hpV hVT
  have hb : bk < V.s := by
    rcases hpV with ⟨⟨hvx1, _⟩, _⟩
    rw [closedSet_inter_nonempty_iff] at hVT
    linarith
  exact ⟨le_of_lt hb,
    left_staircase_overlap C hT hTl hd0 hd1 hxCap hpV hVT (by linarith) hpy1 ht_ge ht_hi (by linarith)⟩

/-- **Unified 5-Rectangle Left Staircase Lemma**:
Given `T ∈ interNeigh C.F {unitSquare}` with `C.W - 2 ≤ T.s`, `d := T.y + T.s ∈ [0, 45/100]`,
and an X-cutoff `xCap ≤ -1` with `span := xCap - (T.x - 1) ≥ 19/100`, there exists a measurable
set `E ⊆ T.inflatedBox ∩ {p | p.1 < xCap ∧ -1 < p.2 ∧ p.2 < 2}` disjoint from
`unionClosed (interNeigh C.F {T})` with `FStrip C.W span T.s d ≤ area E`. -/
lemma left_staircase_forbidden (C : NormalizedConfig) {T : Square}
    (hT : T ∈ interNeigh C.F {unitSquare})
    (hTl : C.W - 2 ≤ T.s)
    (hd0 : 0 ≤ T.y + T.s) (hd1 : T.y + T.s ≤ 45/100)
    {xCap : ℝ} (hxCap : xCap ≤ -1) (hspan : 19/100 ≤ xCap - (T.x - 1)) :
    ∃ E : Set (ℝ × ℝ), MeasurableSet E ∧
      E ⊆ T.inflatedBox ∧
      E ⊆ {p : ℝ × ℝ | p.1 < xCap ∧ -1 < p.2 ∧ p.2 < 2} ∧
      Disjoint (unionClosed (interNeigh C.F {T})) E ∧
      FStrip C.W (xCap - (T.x - 1)) T.s (T.y + T.s) ≤ area E := by
  have ⟨hWlo, hW3, hW0⟩ := C.W_bounds
  have hTl1 : T.s ≤ 1 := C.hle1 T (mem_interNeigh_singleton.mp hT).1
  have hTinter := (closedSet_inter_nonempty_iff T unitSquare).mp (mem_interNeigh_singleton.mp hT).2
  simp only [unitSquare] at hTinter
  let d := T.y + T.s
  let bt := bTop C.W T.s d
  let s1 := b1 C.W T.s d
  let s2 := b2 C.W T.s d
  let s3 := b3 C.W T.s d
  let s4 := b4 C.W T.s d
  have ⟨hbt_lo, hbt_hi, hbt_lt1, hbt_311⟩ := bTop_bounds hW0 C.hW2 hW3 hTl hTl1 hd0 hd1
  have ⟨⟨hs1_311, hs1_19⟩, ⟨hs2_311, hs2_19⟩, ⟨hs3_311, hs3_19⟩, ⟨hs4_311, hs4_19⟩⟩ :=
    bk_bounds hW0 C.hW2 hW3 hTl hTl1 hd0 hd1
  let E₀ := orect (T.x - 1) xCap (d + bt) (d + 1)
  let E₁ := orect (T.x - 1) (T.x - s1) (d + 45/100) (d + bt)
  let E₂ := orect (T.x - 1) (T.x - s2) (d + 10/100) (d + 45/100)
  let E₃ := orect (T.x - 1) (T.x - s3) (d - 25/100) (d + 10/100)
  let E₄ := orect (T.x - 1) (T.x - s4) (d - 65/100) (d - 25/100)
  have hsub_gen : ∀ (xhi ylo yhi : ℝ), xhi ≤ xCap → d - 65/100 ≤ ylo → yhi ≤ d + 1 →
      orect (T.x - 1) xhi ylo yhi ⊆ T.inflatedBox ∧
      orect (T.x - 1) xhi ylo yhi ⊆ {p : ℝ × ℝ | p.1 < xCap ∧ -1 < p.2 ∧ p.2 < 2} := by
    intro xhi ylo yhi hx hyl hyh
    refine ⟨fun ⟨px, py⟩ ⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩ =>
        ⟨⟨by linarith, by linarith [hTinter.2.1]⟩, ⟨by linarith [hTl, hWlo], by linarith⟩⟩,
      fun ⟨px, py⟩ ⟨⟨_, hx2⟩, ⟨hy1, hy2⟩⟩ =>
        ⟨by linarith, by linarith, by linarith⟩⟩
  have ⟨hE0_sub, hE0_strip⟩ := hsub_gen xCap (d + bt) (d + 1) le_rfl (by linarith) le_rfl
  have ⟨hE1_sub, hE1_strip⟩ := hsub_gen (T.x - s1) (d + 45/100) (d + bt) (by linarith) (by linarith) (by linarith)
  have ⟨hE2_sub, hE2_strip⟩ := hsub_gen (T.x - s2) (d + 10/100) (d + 45/100) (by linarith) (by linarith) (by linarith)
  have ⟨hE3_sub, hE3_strip⟩ := hsub_gen (T.x - s3) (d - 25/100) (d + 10/100) (by linarith) (by linarith) (by linarith)
  have ⟨hE4_sub, hE4_strip⟩ := hsub_gen (T.x - s4) (d - 65/100) (d - 25/100) (by linarith) le_rfl (by linarith)
  have hd0' : Disjoint (unionClosed (interNeigh C.F {T})) E₀ := by
    rw [Set.disjoint_right]
    intro p ⟨⟨_, hpx2⟩, ⟨hpy1, _⟩⟩
    have hq := q_top C.W T.s d hW0 C.hW2 hW3 hTl hTl1 hd0 hd1
    have hq' : 22/3 * bt^2 - 4 * bt + (13/3 - C.W^2 + (1 + T.s + bt - d)) ≥ 0 := by linarith
    refine forbidden_point_criterion C (Or.inl (by linarith)) hbt_311 hq' ?_
    intro V _ hpV hVT
    have hb : bt < V.s := by
      rcases hpV with ⟨_, ⟨_, hvy2⟩⟩
      rw [closedSet_inter_nonempty_iff] at hVT
      linarith
    exact ⟨le_of_lt hb,
      left_staircase_overlap C hT hTl hd0 hd1 hxCap hpV hVT hpx2 hpy1 (by linarith) hbt_hi hb⟩
  have hd1' : Disjoint (unionClosed (interNeigh C.F {T})) E₁ :=
    left_staircase_step_disjoint C hT hTl hd0 hd1 hxCap hspan hs1_311 (by norm_num)
      (by linarith) hs1_19 (by linarith) (q_s1 C.W T.s d hW0 C.hW2 hW3 hTl hTl1 hd0 hd1)
  have hd2' : Disjoint (unionClosed (interNeigh C.F {T})) E₂ :=
    left_staircase_step_disjoint C hT hTl hd0 hd1 hxCap hspan hs2_311 (by norm_num)
      (by linarith) hs2_19 (by linarith) (q_s2 C.W T.s d hW0 C.hW2 hW3 hTl hTl1 hd0 hd1)
  have hd3' : Disjoint (unionClosed (interNeigh C.F {T})) E₃ := by
    have h := left_staircase_step_disjoint C hT hTl hd0 hd1 hxCap hspan hs3_311 (by norm_num)
      (by linarith) hs3_19 (by linarith)
      (t_lo := -25/100) (t_hi := 10/100)
      (by linarith [q_s3 C.W T.s d hW0 C.hW2 hW3 hTl hTl1 hd0 hd1])
    convert h using 2; dsimp only [d]; ring
  have hd4' : Disjoint (unionClosed (interNeigh C.F {T})) E₄ := by
    have h := left_staircase_step_disjoint C hT hTl hd0 hd1 hxCap hspan hs4_311 (by norm_num)
      (by linarith) hs4_19 (by linarith)
      (t_lo := -65/100) (t_hi := -25/100)
      (by linarith [q_s4 C.W T.s d hW0 C.hW2 hW3 hTl hTl1 hd0 hd1])
    convert h using 2 <;> (dsimp only [d]; ring)
  have disj_y : ∀ {a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : ℝ}, d₂ ≤ c₁ →
      Disjoint (orect a₁ b₁ c₁ d₁) (orect a₂ b₂ c₂ d₂) := by
    intro a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ hle
    rw [Set.disjoint_left]
    intro ⟨_, y⟩ ⟨_, ⟨hy1, _⟩⟩ ⟨_, ⟨_, hy2⟩⟩
    linarith
  refine ⟨E₀ ∪ E₁ ∪ E₂ ∪ E₃ ∪ E₄,
    (((measurableSet_orect _ _ _ _).union (measurableSet_orect _ _ _ _)).union
      (measurableSet_orect _ _ _ _)).union (measurableSet_orect _ _ _ _) |>.union
      (measurableSet_orect _ _ _ _),
    union_subset (union_subset (union_subset (union_subset hE0_sub hE1_sub) hE2_sub) hE3_sub) hE4_sub,
    union_subset (union_subset (union_subset (union_subset hE0_strip hE1_strip) hE2_strip) hE3_strip) hE4_strip,
    (((hd0'.union_right hd1').union_right hd2').union_right hd3').union_right hd4',
    ?_⟩
  rw [area_five_disjoint (measurableSet_orect _ _ _ _) (measurableSet_orect _ _ _ _)
      (measurableSet_orect _ _ _ _) (measurableSet_orect _ _ _ _)
      (disj_y le_rfl) (disj_y (by linarith)) (disj_y (by linarith)) (disj_y (by linarith))
      (disj_y le_rfl) (disj_y (by linarith)) (disj_y (by linarith))
      (disj_y le_rfl) (disj_y (by linarith))
      (disj_y le_rfl)
      (volume_orect_ne_top _ _ _ _) (volume_orect_ne_top _ _ _ _)
      (volume_orect_ne_top _ _ _ _) (volume_orect_ne_top _ _ _ _)
      (volume_orect_ne_top _ _ _ _)]
  have ha0 : (xCap - (T.x - 1)) * (1 - bt) ≤ area E₀ := by
    calc (xCap - (T.x - 1)) * (1 - bt)
        = (xCap - (T.x - 1)) * (d + 1 - (d + bt)) := by ring
      _ ≤ area E₀ := area_orect_ge (T.x - 1) xCap (d + bt) (d + 1) (by linarith)
  have ha1 : (1 - s1) * (bt - 45/100) ≤ area E₁ := by
    calc (1 - s1) * (bt - 45/100)
        = (T.x - s1 - (T.x - 1)) * (d + bt - (d + 45/100)) := by ring
      _ ≤ area E₁ := area_orect_ge (T.x - 1) (T.x - s1) (d + 45/100) (d + bt) (by linarith)
  have ha2 : 35/100 * (1 - s2) ≤ area E₂ := by
    calc 35/100 * (1 - s2)
        = (T.x - s2 - (T.x - 1)) * (d + 45/100 - (d + 10/100)) := by ring
      _ ≤ area E₂ := area_orect_ge (T.x - 1) (T.x - s2) (d + 10/100) (d + 45/100) (by linarith)
  have ha3 : 35/100 * (1 - s3) ≤ area E₃ := by
    calc 35/100 * (1 - s3)
        = (T.x - s3 - (T.x - 1)) * (d + 10/100 - (d - 25/100)) := by ring
      _ ≤ area E₃ := area_orect_ge (T.x - 1) (T.x - s3) (d - 25/100) (d + 10/100) (by linarith)
  have ha4 : 40/100 * (1 - s4) ≤ area E₄ := by
    calc 40/100 * (1 - s4)
        = (T.x - s4 - (T.x - 1)) * (d - 25/100 - (d - 65/100)) := by ring
      _ ≤ area E₄ := area_orect_ge (T.x - 1) (T.x - s4) (d - 65/100) (d - 25/100) (by linarith)
  exact add_le_add (add_le_add (add_le_add (add_le_add ha0 ha1) ha2) ha3) ha4

/-! ## Section 5: 7-Case Exact Rational Certificates & Local Selection Lemma -/

lemma poly_case1 (xL xR eL eR dL dR : ℝ)
    (hxL0 : 0 ≤ xL) (hxL1 : xL ≤ 1) (hxR0 : 0 ≤ xR) (hxR1 : xR ≤ 1)
    (hW2 : 3 * (1 + xL + xR)^2 ≥ 25) (heL0 : 0 ≤ eL) (heL1 : xL + eL ≤ 1)
    (heR0 : 0 ≤ eR) (heR1 : xR + eR ≤ 1) (hdL0 : 0 ≤ dL) (hdL1 : dL ≤ 45/100)
    (hdR0 : 0 ≤ dR) (hdR1 : dR ≤ 45/100) :
    let W := 1 + xL + xR; let lL := xL + eL; let lR := xR + eR
    let raw := (2 + lL)^2 + (2 + lR)^2 - (1 + eL + eR) * (1 + dL + dR)
    let forb := FStrip W xL lL dL + FStrip W xR lR dR + FStrip W (lL - dL) lL eL + FStrip W (lR - dR) lR eR
    25/3 * (lL^2 + lR^2) - (raw - forb) > 0 := by
  intro W lL lR raw forb
  have hWlo : 2886/1000 ≤ 1 + xL + xR := by nlinarith
  have h1 : 0 ≤ 1 + xL + xR - 2886/1000 := by linarith
  have h2 : 0 ≤ 1 - xL := by linarith
  have h3 : 0 ≤ 1 - xR := by linarith
  have h4 : 0 ≤ 1 - xL - eL := by linarith
  have h5 : 0 ≤ 1 - xR - eR := by linarith
  have h6 : 0 ≤ 45/100 - dL := by linarith
  have h7 : 0 ≤ 45/100 - dR := by linarith
  have h8 : 0 ≤ 3 * (1 + xL + xR)^2 - 25 := by linarith
  have hid : 25/3 * (lL^2 + lR^2) - (raw - forb) =
    (100988033/3310875000 : ℝ)
    + (4680226/16554375 : ℝ) * ((3 * (1 + xL + xR)^2 - 25))
    + (4239211/375000 : ℝ) * ((eL))
    + (4239211/375000 : ℝ) * ((eR))
    + (15867/31250 : ℝ) * ((dL))
    + (15867/31250 : ℝ) * ((dR))
    + (33349/220725 : ℝ) * ((1 + xL + xR - 2886/1000) * (1 - xL))
    + (33349/220725 : ℝ) * ((1 + xL + xR - 2886/1000) * (1 - xR))
    + (2591/375 : ℝ) * ((1 + xL + xR - 2886/1000) * (eL))
    + (2591/375 : ℝ) * ((1 + xL + xR - 2886/1000) * (eR))
    + (53/125 : ℝ) * ((1 + xL + xR - 2886/1000) * (dL))
    + (53/125 : ℝ) * ((1 + xL + xR - 2886/1000) * (dR))
    + (6/25 : ℝ) * ((eL) * (eR))
    + (709/625 : ℝ) * ((eL) * (dL))
    + (559/625 : ℝ) * ((eL) * (dR))
    + (559/625 : ℝ) * ((eR) * (dL))
    + (709/625 : ℝ) * ((eR) * (dR))
    + (51/1250 : ℝ) * ((dL) * (45/100 - dL))
    + (33/625 : ℝ) * ((dL) * (dR))
    + (51/1250 : ℝ) * ((dR) * (45/100 - dR))
    + (33/625 : ℝ) * ((xL - xR)^2)
    + (6776/1875 : ℝ) * ((xL - xR + eL - eR)^2)
    + (6749/1875 : ℝ) * ((eL + eR)^2)
    + (33/1250 : ℝ) * ((2*(lL - lR) - (dL - dR))^2) := by
    dsimp [W, lL, lR, raw, forb, FStrip, FUniv, bTop, b1, b2, b3, b4, bUniv]
    ring
  rw [hid]
  positivity

lemma poly_case2a (xL xR eL eR dL dR : ℝ)
    (hxL0 : 0 ≤ xL) (hxL1 : xL ≤ 1) (hxR0 : 0 ≤ xR) (hxR1 : xR ≤ 1)
    (hW2 : 3 * (1 + xL + xR)^2 ≥ 25) (heL0 : 0 ≤ eL) (heL1 : xL + eL ≤ 1)
    (heR0 : 0 ≤ eR) (heR1 : xR + eR ≤ 1) (hdL0 : 0 ≤ dL) (hdL1 : dL ≤ 45/100)
    (hdR0 : 45/100 ≤ dR) (hdR1 : dR ≤ 68/100) :
    let W := 1 + xL + xR; let lL := xL + eL; let lR := xR + eR
    let raw := (2 + lL)^2 + (2 + lR)^2 - (1 + eL + eR) * (1 + dL + dR)
    let forb := FStrip W xL lL dL + FUniv W + FStrip W (lL - dL) lL eL + FStrip W (lR - dR) lR eR
    25/3 * (lL^2 + lR^2) - (raw - forb) > 0 := by
  intro W lL lR raw forb
  have hWlo : 2886/1000 ≤ 1 + xL + xR := by nlinarith
  have h1 : 0 ≤ 1 + xL + xR - 2886/1000 := by linarith
  have h2 : 0 ≤ 1 - xL := by linarith
  have h3 : 0 ≤ 1 - xR := by linarith
  have h4 : 0 ≤ 1 - xL - eL := by linarith
  have h5 : 0 ≤ 1 - xR - eR := by linarith
  have h6 : 0 ≤ 45/100 - dL := by linarith
  have h7 : 0 ≤ dR - 45/100 := by linarith
  have h8 : 0 ≤ 68/100 - dR := by linarith
  have h9 : 0 ≤ 3 * (1 + xL + xR)^2 - 25 := by linarith
  have hid : 25/3 * (lL^2 + lR^2) - (raw - forb) =
    (712337867/8775000000 : ℝ)
    + (615853/1755000 : ℝ) * ((3 * (1 + xL + xR)^2 - 25))
    + (5427211/468750 : ℝ) * ((eL))
    + (3649669/312500 : ℝ) * ((eR))
    + (317241/625000 : ℝ) * ((dL))
    + (3831/5000 : ℝ) * ((dR - 45/100))
    + (15589/11700 : ℝ) * ((1 + xL + xR - 2886/1000) * (1 + xL + xR - 2886/1000))
    + (631/150 : ℝ) * ((1 + xL + xR - 2886/1000) * (1 - xR))
    + (95149/11250 : ℝ) * ((1 + xL + xR - 2886/1000) * (eL))
    + (29197/5625 : ℝ) * ((1 + xL + xR - 2886/1000) * (eR))
    + (331/625 : ℝ) * ((1 + xL + xR - 2886/1000) * (dL))
    + (7/10 : ℝ) * ((1 + xL + xR - 2886/1000) * (dR - 45/100))
    + (132/625 : ℝ) * ((1 - xL) * (dL))
    + (3689/2250 : ℝ) * ((1 - xR) * (1 - xR))
    + (17419/5625 : ℝ) * ((1 - xR) * (eL))
    + (16744/5625 : ℝ) * ((1 - xR) * (1 - xR - eR))
    + (3/25 : ℝ) * ((1 - xR) * (dR - 45/100))
    + (643/625 : ℝ) * ((eL) * (dL))
    + (1 : ℝ) * ((eL) * (dR - 45/100))
    + (1 : ℝ) * ((eR) * (dL))
    + (1 : ℝ) * ((eR) * (dR - 45/100))
    + (9/625 : ℝ) * ((1 - xR - eR) * (1 - xR - eR))
    + (9/625 : ℝ) * ((dL) * (45/100 - dL))
    + (502/225 : ℝ) * ((xL - xR + eL - eR)^2)
    + (16069/45000 : ℝ) * ((xL - xR + 2*(eL - eR))^2)
    + (13723/3750 : ℝ) * ((eL + eR)^2) := by
    dsimp [W, lL, lR, raw, forb, FStrip, FUniv, bTop, b1, b2, b3, b4, bUniv]
    ring
  rw [hid]
  positivity

lemma poly_case2b (xL xR eL eR dL dR : ℝ)
    (hxL0 : 0 ≤ xL) (hxL1 : xL ≤ 1) (hxR0 : 0 ≤ xR) (hxR1 : xR ≤ 1)
    (hW2 : 3 * (1 + xL + xR)^2 ≥ 25) (heL0 : 0 ≤ eL) (heL1 : xL + eL ≤ 1)
    (heR0 : 0 ≤ eR) (heR1 : xR + eR ≤ 1) (hdL0 : 0 ≤ dL) (hdL1 : dL ≤ 45/100)
    (hdR0 : 68/100 ≤ dR) (hdR1 : dR ≤ 1) :
    let W := 1 + xL + xR; let lL := xL + eL; let lR := xR + eR
    let raw := (2 + lL)^2 + (2 + lR)^2 - (1 + eL + eR) * (1 + dL + dR)
    let forb := FStrip W xL lL dL + FUniv W + FStrip W (lL - dL) lL eL
    25/3 * (lL^2 + lR^2) - (raw - forb) > 0 := by
  intro W lL lR raw forb
  have hWlo : 2886/1000 ≤ 1 + xL + xR := by nlinarith
  have h1 : 0 ≤ 1 + xL + xR - 2886/1000 := by linarith
  have h2 : 0 ≤ 1 - xL := by linarith
  have h3 : 0 ≤ 1 - xR := by linarith
  have h4 : 0 ≤ 1 - xL - eL := by linarith
  have h5 : 0 ≤ 1 - xR - eR := by linarith
  have h6 : 0 ≤ 45/100 - dL := by linarith
  have h7 : 0 ≤ dR - 68/100 := by linarith
  have h8 : 0 ≤ 1 - dR := by linarith
  have h9 : 0 ≤ 3 * (1 + xL + xR)^2 - 25 := by linarith
  have hid : 25/3 * (lL^2 + lR^2) - (raw - forb) =
    (43748999/2193750000 : ℝ)
    + (356861/877500 : ℝ) * ((3 * (1 + xL + xR)^2 - 25))
    + (1458009/125000 : ℝ) * ((eL))
    + (2770106/234375 : ℝ) * ((eR))
    + (317241/625000 : ℝ) * ((dL))
    + (1 : ℝ) * ((dR - 68/100))
    + (145402/55575 : ℝ) * ((1 + xL + xR - 2886/1000) * (1 + xL + xR - 2886/1000))
    + (10639/1425 : ℝ) * ((1 + xL + xR - 2886/1000) * (1 - xR))
    + (207779/21375 : ℝ) * ((1 + xL + xR - 2886/1000) * (eL))
    + (494576/106875 : ℝ) * ((1 + xL + xR - 2886/1000) * (eR))
    + (331/625 : ℝ) * ((1 + xL + xR - 2886/1000) * (dL))
    + (132/625 : ℝ) * ((1 - xL) * (dL))
    + (311746/106875 : ℝ) * ((1 - xR) * (1 - xR))
    + (120184/21375 : ℝ) * ((1 - xR) * (eL))
    + (115054/21375 : ℝ) * ((1 - xR) * (1 - xR - eR))
    + (643/625 : ℝ) * ((eL) * (dL))
    + (1 : ℝ) * ((eL) * (dR - 68/100))
    + (1 : ℝ) * ((eR) * (dL))
    + (1 : ℝ) * ((eR) * (dR - 68/100))
    + (9/625 : ℝ) * ((1 - xR - eR) * (1 - xR - eR))
    + (9/625 : ℝ) * ((dL) * (45/100 - dL))
    + (206941/213750 : ℝ) * ((xL - xR + eL - eR)^2)
    + (57527/85500 : ℝ) * ((xL - xR + 2*(eL - eR))^2)
    + (13723/3750 : ℝ) * ((eL + eR)^2) := by
    dsimp [W, lL, lR, raw, forb, FStrip, FUniv, bTop, b1, b2, b3, b4, bUniv]
    ring
  rw [hid]
  positivity

lemma poly_case3a (xL xR eL eR dL dR : ℝ)
    (hxL0 : 0 ≤ xL) (hxL1 : xL ≤ 1) (hxR0 : 0 ≤ xR) (hxR1 : xR ≤ 1)
    (hW2 : 3 * (1 + xL + xR)^2 ≥ 25) (heL0 : 0 ≤ eL) (heL1 : xL + eL ≤ 1)
    (heR0 : 0 ≤ eR) (heR1 : xR + eR ≤ 1) (hdL0 : 0 ≤ dL) (hdL1 : dL ≤ 45/100)
    (hdR0 : 1 ≤ dR) (hdS : dL + dR ≤ 135/100) :
    let W := 1 + xL + xR; let lL := xL + eL; let lR := xR + eR
    let raw := (2 + lL)^2 + (2 + lR)^2 - (1 + eL + eR) * (1 + dL + dR)
    let forb := FStrip W xL lL dL + FUniv W + FStrip W (1 + lL - dL - dR) lL eL
    25/3 * (lL^2 + lR^2) - (raw - forb) > 0 := by
  intro W lL lR raw forb
  have hWlo : 2886/1000 ≤ 1 + xL + xR := by nlinarith
  have h1 : 0 ≤ 1 + xL + xR - 2886/1000 := by linarith
  have h2 : 0 ≤ 1 - xL := by linarith
  have h3 : 0 ≤ 1 - xR := by linarith
  have h4 : 0 ≤ 1 - xL - eL := by linarith
  have h5 : 0 ≤ 1 - xR - eR := by linarith
  have h6 : 0 ≤ 45/100 - dL := by linarith
  have h7 : 0 ≤ dR - 1 := by linarith
  have h8 : 0 ≤ 135/100 - dL - dR := by linarith
  have h9 : 0 ≤ 3 * (1 + xL + xR)^2 - 25 := by linarith
  have hid : 25/3 * (lL^2 + lR^2) - (raw - forb) =
    (745748999/2193750000 : ℝ)
    + (356861/877500 : ℝ) * ((3 * (1 + xL + xR)^2 - 25))
    + (1498009/125000 : ℝ) * ((eL))
    + (2845106/234375 : ℝ) * ((eR))
    + (317241/625000 : ℝ) * ((dL))
    + (3831/5000 : ℝ) * ((dR - 1))
    + (145402/55575 : ℝ) * ((1 + xL + xR - 2886/1000) * (1 + xL + xR - 2886/1000))
    + (10639/1425 : ℝ) * ((1 + xL + xR - 2886/1000) * (1 - xR))
    + (207779/21375 : ℝ) * ((1 + xL + xR - 2886/1000) * (eL))
    + (494576/106875 : ℝ) * ((1 + xL + xR - 2886/1000) * (eR))
    + (331/625 : ℝ) * ((1 + xL + xR - 2886/1000) * (dL))
    + (7/10 : ℝ) * ((1 + xL + xR - 2886/1000) * (dR - 1))
    + (132/625 : ℝ) * ((1 - xL) * (dL))
    + (3/25 : ℝ) * ((1 - xL) * (dR - 1))
    + (311746/106875 : ℝ) * ((1 - xR) * (1 - xR))
    + (120184/21375 : ℝ) * ((1 - xR) * (eL))
    + (115054/21375 : ℝ) * ((1 - xR) * (1 - xR - eR))
    + (643/625 : ℝ) * ((eL) * (dL))
    + (1 : ℝ) * ((eL) * (dR - 1))
    + (1 : ℝ) * ((eR) * (dL))
    + (1 : ℝ) * ((eR) * (dR - 1))
    + (9/625 : ℝ) * ((1 - xR - eR) * (1 - xR - eR))
    + (9/625 : ℝ) * ((dL) * (45/100 - dL))
    + (206941/213750 : ℝ) * ((xL - xR + eL - eR)^2)
    + (57527/85500 : ℝ) * ((xL - xR + 2*(eL - eR))^2)
    + (13723/3750 : ℝ) * ((eL + eR)^2) := by
    dsimp [W, lL, lR, raw, forb, FStrip, FUniv, bTop, b1, b2, b3, b4, bUniv]
    ring
  rw [hid]
  positivity

lemma poly_case3b (xL xR eL eR : ℝ)
    (hxL0 : 0 ≤ xL) (hxL1 : xL ≤ 1) (hxR0 : 0 ≤ xR) (hxR1 : xR ≤ 1)
    (hW2 : 3 * (1 + xL + xR)^2 ≥ 25) (heL0 : 0 ≤ eL) (heL1 : xL + eL ≤ 1)
    (heR0 : 0 ≤ eR) (heR1 : xR + eR ≤ 1) :
    let W := 1 + xL + xR; let lL := xL + eL; let lR := xR + eR
    let raw := (2 + lL)^2 + (2 + lR)^2 - (1 + eL + eR) * (235/100)
    let forb := 2 * FUniv W
    25/3 * (lL^2 + lR^2) - (raw - forb) > 0 := by
  intro W lL lR raw forb
  have hWlo : 2886/1000 ≤ 1 + xL + xR := by nlinarith
  have h1 : 0 ≤ 1 + xL + xR - 2886/1000 := by linarith
  have h2 : 0 ≤ 1 - xL := by linarith
  have h3 : 0 ≤ 1 - xR := by linarith
  have h4 : 0 ≤ 1 - xL - eL := by linarith
  have h5 : 0 ≤ 1 - xR - eR := by linarith
  have h9 : 0 ≤ 3 * (1 + xL + xR)^2 - 25 := by linarith
  have hid : 25/3 * (lL^2 + lR^2) - (raw - forb) =
    (173122451/3246750000 : ℝ)
    + (6806/12987 : ℝ) * ((3 * (1 + xL + xR)^2 - 25))
    + (18271/1500 : ℝ) * ((eL))
    + (18271/1500 : ℝ) * ((eR))
    + (9067/4329 : ℝ) * ((1 + xL + xR - 2886/1000) * (1 + xL + xR - 2886/1000))
    + (22/3 : ℝ) * ((1 + xL + xR - 2886/1000) * (eL))
    + (22/3 : ℝ) * ((1 + xL + xR - 2886/1000) * (eR))
    + (11/3 : ℝ) * ((xL - xR + eL - eR)^2)
    + (11/3 : ℝ) * ((eL + eR)^2) := by
    dsimp [W, lL, lR, raw, forb, FStrip, FUniv, bTop, b1, b2, b3, b4, bUniv]
    ring
  rw [hid]
  positivity

lemma poly_case4a (xL xR eL eR dL dR : ℝ)
    (hxL0 : 0 ≤ xL) (hxL1 : xL ≤ 1) (hxR0 : 0 ≤ xR) (hxR1 : xR ≤ 1)
    (hW2 : 3 * (1 + xL + xR)^2 ≥ 25) (heL0 : 0 ≤ eL) (heL1 : xL + eL ≤ 1)
    (heR0 : 0 ≤ eR) (heR1 : xR + eR ≤ 1) (hdL0 : 45/100 ≤ dL)
    (hdLR : dL ≤ dR) (hdR1 : dR ≤ 68/100) :
    let W := 1 + xL + xR; let lL := xL + eL; let lR := xR + eR
    let raw := (2 + lL)^2 + (2 + lR)^2 - (1 + eL + eR) * (1 + dL + dR)
    let forb := 2 * FUniv W + FStrip W (lL - dL) lL eL + FStrip W (lR - dR) lR eR
    25/3 * (lL^2 + lR^2) - (raw - forb) > 0 := by
  intro W lL lR raw forb
  have hWlo : 2886/1000 ≤ 1 + xL + xR := by nlinarith
  have h1 : 0 ≤ 1 + xL + xR - 2886/1000 := by linarith
  have h2 : 0 ≤ 1 - xL := by linarith
  have h3 : 0 ≤ 1 - xR := by linarith
  have h4 : 0 ≤ 1 - xL - eL := by linarith
  have h5 : 0 ≤ 1 - xR - eR := by linarith
  have h6 : 0 ≤ dL - 45/100 := by linarith
  have h7 : 0 ≤ dR - dL := by linarith
  have h8 : 0 ≤ 68/100 - dR := by linarith
  have h9 : 0 ≤ 3 * (1 + xL + xR)^2 - 25 := by linarith
  have hid : 25/3 * (lL^2 + lR^2) - (raw - forb) =
    (52563291503/324675000000 : ℝ)
    + (13484477/32467500 : ℝ) * ((3 * (1 + xL + xR)^2 - 25))
    + (448411/37500 : ℝ) * ((eL))
    + (448411/37500 : ℝ) * ((eR))
    + (9663/6250 : ℝ) * ((dL - 45/100))
    + (336289/600000 : ℝ) * ((dR - dL))
    + (405151/432900 : ℝ) * ((1 + xL + xR - 2886/1000) * (1 + xL + xR - 2886/1000))
    + (502/75 : ℝ) * ((1 + xL + xR - 2886/1000) * (eL))
    + (502/75 : ℝ) * ((1 + xL + xR - 2886/1000) * (eR))
    + (32/25 : ℝ) * ((1 + xL + xR - 2886/1000) * (dL - 45/100))
    + (16/25 : ℝ) * ((1 + xL + xR - 2886/1000) * (dR - dL))
    + (3/25 : ℝ) * ((eL) * (eR))
    + (2 : ℝ) * ((eL) * (dL - 45/100))
    + (47/50 : ℝ) * ((eL) * (dR - dL))
    + (2 : ℝ) * ((eR) * (dL - 45/100))
    + (53/50 : ℝ) * ((eR) * (dR - dL))
    + (1109/1200 : ℝ) * ((dL - 45/100) * (dR - dL))
    + (1109/1200 : ℝ) * ((dR - dL) * (68/100 - dR))
    + (57/2500 : ℝ) * ((xL - xR)^2)
    + (1091/300 : ℝ) * ((eL + eR)^2)
    + (1091/2400 : ℝ) * ((2*(lL - lR) + (dL - dR))^2)
    + (1127/2400 : ℝ) * ((2*(lL - lR) - (dL - dR))^2) := by
    dsimp [W, lL, lR, raw, forb, FStrip, FUniv, bTop, b1, b2, b3, b4, bUniv]
    ring
  rw [hid]
  positivity

lemma poly_case4b (xL xR eL eR dL dR : ℝ)
    (hxL0 : 0 ≤ xL) (hxL1 : xL ≤ 1) (hxR0 : 0 ≤ xR) (hxR1 : xR ≤ 1)
    (hW2 : 3 * (1 + xL + xR)^2 ≥ 25) (heL0 : 0 ≤ eL) (heL1 : xL + eL ≤ 1)
    (heR0 : 0 ≤ eR) (heR1 : xR + eR ≤ 1) (hdL0 : 45/100 ≤ dL)
    (hdR0 : 68/100 ≤ dR) (hdS : dL + dR ≤ 135/100) :
    let W := 1 + xL + xR; let lL := xL + eL; let lR := xR + eR
    let raw := (2 + lL)^2 + (2 + lR)^2 - (1 + eL + eR) * (1 + dL + dR)
    let forb := 2 * FUniv W + FStrip W (lL - dL) lL eL
    25/3 * (lL^2 + lR^2) - (raw - forb) > 0 := by
  intro W lL lR raw forb
  have hWlo : 2886/1000 ≤ 1 + xL + xR := by nlinarith
  have h1 : 0 ≤ 1 + xL + xR - 2886/1000 := by linarith
  have h2 : 0 ≤ 1 - xL := by linarith
  have h3 : 0 ≤ 1 - xR := by linarith
  have h4 : 0 ≤ 1 - xL - eL := by linarith
  have h5 : 0 ≤ 1 - xR - eR := by linarith
  have h6 : 0 ≤ dL - 45/100 := by linarith
  have h7 : 0 ≤ dR - 68/100 := by linarith
  have h8 : 0 ≤ 135/100 - dL - dR := by linarith
  have h9 : 0 ≤ 3 * (1 + xL + xR)^2 - 25 := by linarith
  have hid : 25/3 * (lL^2 + lR^2) - (raw - forb) =
    (130605932861/1298700000000 : ℝ)
    + (30590107/64935000 : ℝ) * ((3 * (1 + xL + xR)^2 - 25))
    + (44935903/3750000 : ℝ) * ((eL))
    + (45594547/3750000 : ℝ) * ((eR))
    + (4233507/5750000 : ℝ) * ((dL - 45/100))
    + (2215481/2875000 : ℝ) * ((dR - 68/100))
    + (1216451/865800 : ℝ) * ((1 + xL + xR - 2886/1000) * (1 + xL + xR - 2886/1000))
    + (25723/3750 : ℝ) * ((1 + xL + xR - 2886/1000) * (eL))
    + (4517/625 : ℝ) * ((1 + xL + xR - 2886/1000) * (eR))
    + (15959/11500 : ℝ) * ((1 + xL + xR - 2886/1000) * (dL - 45/100))
    + (9289/11500 : ℝ) * ((1 + xL + xR - 2886/1000) * (dR - 68/100))
    + (9289/5750 : ℝ) * ((1 - xL) * (dR - 68/100))
    + (397/1875 : ℝ) * ((1 - xR) * (1 - xR))
    + (623/1875 : ℝ) * ((1 - xR) * (eL))
    + (398/1875 : ℝ) * ((1 - xR) * (1 - xR - eR))
    + (8599/5750 : ℝ) * ((1 - xR) * (dL - 45/100))
    + (20789/11500 : ℝ) * ((eL) * (dL - 45/100))
    + (2211/11500 : ℝ) * ((eL) * (dR - 68/100))
    + (2211/11500 : ℝ) * ((eR) * (dL - 45/100))
    + (20789/11500 : ℝ) * ((eR) * (dR - 68/100))
    + (9289/11500 : ℝ) * ((dL - 45/100) * (dR - 68/100))
    + (9289/46000 : ℝ) * ((dL - 45/100) * (135/100 - dL - dR))
    + (9289/46000 : ℝ) * ((dR - 68/100) * (135/100 - dL - dR))
    + (474857/172500 : ℝ) * ((xL - xR + eL - eR)^2)
    + (199/7500 : ℝ) * ((xL - xR + 2*(eL - eR))^2)
    + (11/3 : ℝ) * ((eL + eR)^2)
    + (9289/46000 : ℝ) * ((2*(lL - lR) - (dL - dR))^2) := by
    dsimp [W, lL, lR, raw, forb, FStrip, FUniv, bTop, b1, b2, b3, b4, bUniv]
    ring
  rw [hid]
  positivity

/-- Transporting a `NormalizedConfig` by vertical reflection `(x, y) ↦ (x, 1 - y)`. -/
def NormalizedConfig.reflY (C : NormalizedConfig) : NormalizedConfig where
  F := C.F.image reflYSq
  hS0 := Finset.mem_image.mpr ⟨unitSquare, C.hS0, by simp [unitSquare, reflYSq]⟩
  hle1 := fun S hS => by
    rcases Finset.mem_image.mp hS with ⟨U, hU, rfl⟩
    exact C.hle1 U hU
  hfail := reflYTransform.preserves_localSelectionFails C.hfail
  a₁ := C.a₁
  a₂ := C.a₂
  c₁ := C.c₂
  c₂ := C.c₁
  ha₁0 := C.ha₁0
  ha₁1 := C.ha₁1
  ha₂0 := C.ha₂0
  ha₂1 := C.ha₂1
  hc₁0 := C.hc₂0
  hc₁1 := C.hc₂1
  hc₂0 := C.hc₁0
  hc₂1 := C.hc₁1
  hsq := by linarith [C.hsq]
  hW2 := C.hW2
  hR0 := fun ⟨x, y⟩ hp => by
    have hunit : ({unitSquare} : Finset Square) = ({unitSquare} : Finset Square).image reflYSq := by
      ext U; simp [unitSquare, reflYSq]
    rw [hunit] at hp
    change (x, y) ∈ unionClosed
      (interNeigh (C.F.image reflYTransform.sqMap) (({unitSquare} : Finset Square).image reflYTransform.sqMap)) at hp
    rw [reflYTransform.interNeigh_image, reflYTransform.unionClosed_image] at hp
    rcases hp with ⟨⟨u, v⟩, huv, heq⟩
    simp only [reflYTransform, reflYPt, Prod.mk.injEq] at heq
    rcases heq with ⟨rfl, rfl⟩
    have ⟨⟨hu1, hu2⟩, ⟨hv1, hv2⟩⟩ := C.hR0 huv
    exact ⟨⟨hu1, hu2⟩, ⟨by linarith, by linarith⟩⟩

/-- Transporting a measurable forbidden set back along an involutive `SquareTransform`. -/
lemma transport_forbidden (Φ : SquareTransform) (_hinvol_sq : Function.Involutive Φ.sqMap)
    (hinvol_pt : Function.Involutive Φ.ptMap) (hmeas_pt : Measurable Φ.ptMap)
    (hscale1 : Φ.scale = 1)
    {F : Finset Square} {T : Square} {E' : Set (ℝ × ℝ)}
    (hE'meas : MeasurableSet E')
    (hE'disj : Disjoint (unionClosed (interNeigh (F.image Φ.sqMap) {Φ.sqMap T})) E') :
    MeasurableSet (Φ.ptMap '' E') ∧
      Disjoint (unionClosed (interNeigh F {T})) (Φ.ptMap '' E') ∧
      area (Φ.ptMap '' E') = area E' := by
  have himg_eq_pre : Φ.ptMap '' E' = Φ.ptMap ⁻¹' E' := by
    ext p; constructor
    · rintro ⟨q, hq, rfl⟩; simpa [hinvol_pt q] using hq
    · intro hp; exact ⟨Φ.ptMap p, hp, hinvol_pt p⟩
  have hmeas : MeasurableSet (Φ.ptMap '' E') := by
    rw [himg_eq_pre]; exact hmeas_pt hE'meas
  have harea : area (Φ.ptMap '' E') = area E' := by
    rw [Φ.area_image hE'meas, hscale1, one_mul]
  have hdisj : Disjoint (unionClosed (interNeigh F {T})) (Φ.ptMap '' E') := by
    rw [Set.disjoint_left]
    intro p hpK hpE
    rcases hpE with ⟨q, hqE, rfl⟩
    have hqK : q ∈ unionClosed (interNeigh (F.image Φ.sqMap) {Φ.sqMap T}) := by
      have hsing : ({Φ.sqMap T} : Finset Square) = ({T} : Finset Square).image Φ.sqMap := by
        ext U; simp
      rw [hsing, Φ.interNeigh_image, Φ.unionClosed_image]
      exact ⟨Φ.ptMap q, hpK, hinvol_pt q⟩
    exact Set.disjoint_left.mp hE'disj hqK hqE
  exact ⟨hmeas, hdisj, harea⟩

/-- The four pairwise disjoint axis-separated forbidden strip zones around `[-1, 2]²`. -/
def zoneL : Set (ℝ × ℝ) := {p | p.1 < -1 ∧ -1 < p.2 ∧ p.2 < 2}
def zoneR : Set (ℝ × ℝ) := {p | 2 < p.1 ∧ -1 < p.2 ∧ p.2 < 2}
def zoneB : Set (ℝ × ℝ) := {p | -1 < p.1 ∧ p.1 < 2 ∧ p.2 < -1}
def zoneT : Set (ℝ × ℝ) := {p | -1 < p.1 ∧ p.1 < 2 ∧ 2 < p.2}

/-- Right universal forbidden rectangle for `SR`, transported by 180° rotation. -/
lemma right_univ_forbidden (C : NormalizedConfig) {SL SR : Square}
    (hSL : SL ∈ interNeigh C.F {unitSquare}) (hSR : SR ∈ interNeigh C.F {unitSquare})
    (hSLx : SL.x = -C.a₁) (hSRx : SR.x + SR.s = 1 + C.a₂) :
    ∃ E : Set (ℝ × ℝ), MeasurableSet E ∧
      E ⊆ SL.inflatedBox ∪ SR.inflatedBox ∧ E ⊆ zoneR ∧
      Disjoint (unionClosed (interNeigh C.F {SL, SR})) E ∧ FUniv C.W ≤ area E := by
  have ⟨hWlo, _, _⟩ := C.W_bounds
  have ⟨ha1_lo, _, _, _⟩ := C.reaches_ge
  have hlL1 : SL.s ≤ 1 := C.hle1 SL (mem_interNeigh_singleton.mp hSL).1
  have hSR_rot : rot180Sq SR ∈ interNeigh C.rot180.F {unitSquare} := by
    have hsing : ({unitSquare} : Finset Square) = ({unitSquare} : Finset Square).image rot180Sq := by
      ext V; simp [unitSquare, rot180Sq]
    change rot180Sq SR ∈ interNeigh (C.F.image rot180Transform.sqMap) {unitSquare}
    rw [hsing]
    change rot180Sq SR ∈ interNeigh (C.F.image rot180Transform.sqMap)
      (({unitSquare} : Finset Square).image rot180Transform.sqMap)
    rw [rot180Transform.interNeigh_image]
    exact Finset.mem_image.mpr ⟨SR, hSR, rfl⟩
  have hrot_W : C.rot180.W = C.W := by unfold NormalizedConfig.W NormalizedConfig.rot180; ring
  have hrot_meas : Measurable rot180Pt :=
    (measurable_const.sub measurable_fst).prodMk (measurable_const.sub measurable_snd)
  have hTx : (rot180Sq SR).x = -C.rot180.a₁ := by
    simp only [rot180Sq, NormalizedConfig.rot180]; linarith
  rcases left_univ_forbidden C.rot180 hSR_rot hTx with ⟨E', hm', hsub', hstrip', hdisjR', harea'⟩
  have ⟨hm, hdisjR, harea_eq⟩ := transport_forbidden rot180Transform rot180Sq_invol rot180Pt_invol
    hrot_meas rfl hm' hdisjR'
  dsimp only [rot180Transform] at hm hdisjR harea_eq
  refine ⟨rot180Pt '' E', hm, ?_, ?_, ?_, by rw [harea_eq, ← hrot_W]; exact harea'⟩
  · rintro p ⟨⟨qx, qy⟩, hq, rfl⟩
    have ⟨⟨hqx1, hqx2⟩, ⟨hqy1, hqy2⟩⟩ := hsub' hq
    simp only [rot180Sq] at hqx1 hqx2 hqy1 hqy2
    exact Or.inr ⟨⟨by dsimp [rot180Pt]; linarith, by dsimp [rot180Pt]; linarith⟩,
                  ⟨by dsimp [rot180Pt]; linarith, by dsimp [rot180Pt]; linarith⟩⟩
  · rintro p ⟨⟨qx, qy⟩, hq, rfl⟩
    have ⟨h1, h2, h3⟩ := hstrip' hq
    exact ⟨by dsimp [rot180Pt]; linarith, by dsimp [rot180Pt]; linarith, by dsimp [rot180Pt]; linarith⟩
  · rw [interNeigh_pair_eq, unionClosed_union]
    refine Disjoint.union_left ?_ hdisjR
    refine Set.disjoint_left.mpr fun p hpL hpE => ?_
    rcases hpE with ⟨⟨qx, qy⟩, hq, rfl⟩
    have hB := unionClosed_interNeigh_singleton_subset_inflatedBox C.hle1 hpL
    have h1 := (hstrip' hq).1
    dsimp [rot180Pt] at hB
    linarith [hB.1.2]

/-- Right 5-rectangle staircase for `SR` (when `dR = 1 - SR.y ≤ 45/100`), transported by 180° rotation. -/
lemma right_staircase_forbidden (C : NormalizedConfig) {SL SR : Square}
    (hSL : SL ∈ interNeigh C.F {unitSquare}) (hSR : SR ∈ interNeigh C.F {unitSquare})
    (hSLx : SL.x = -C.a₁) (hSRx : SR.x + SR.s = 1 + C.a₂)
    (hdR45 : 1 - SR.y ≤ 45/100) :
    ∃ E : Set (ℝ × ℝ), MeasurableSet E ∧
      E ⊆ SL.inflatedBox ∪ SR.inflatedBox ∧ E ⊆ zoneR ∧
      Disjoint (unionClosed (interNeigh C.F {SL, SR})) E ∧
      FStrip C.W C.a₂ SR.s (1 - SR.y) ≤ area E := by
  have ⟨hWlo, _, _⟩ := C.W_bounds
  have ⟨ha1_lo, ha2_lo, _, _⟩ := C.reaches_ge
  have hlL1 : SL.s ≤ 1 := C.hle1 SL (mem_interNeigh_singleton.mp hSL).1
  have hSR_inter := (closedSet_inter_nonempty_iff SR unitSquare).mp (mem_interNeigh_singleton.mp hSR).2
  simp only [unitSquare] at hSR_inter
  have hSR_rot : rot180Sq SR ∈ interNeigh C.rot180.F {unitSquare} := by
    have hsing : ({unitSquare} : Finset Square) = ({unitSquare} : Finset Square).image rot180Sq := by
      ext V; simp [unitSquare, rot180Sq]
    change rot180Sq SR ∈ interNeigh (C.F.image rot180Transform.sqMap) {unitSquare}
    rw [hsing]
    change rot180Sq SR ∈ interNeigh (C.F.image rot180Transform.sqMap)
      (({unitSquare} : Finset Square).image rot180Transform.sqMap)
    rw [rot180Transform.interNeigh_image]
    exact Finset.mem_image.mpr ⟨SR, hSR, rfl⟩
  have hrot_W : C.rot180.W = C.W := by unfold NormalizedConfig.W NormalizedConfig.rot180; ring
  have hrot_meas : Measurable rot180Pt :=
    (measurable_const.sub measurable_fst).prodMk (measurable_const.sub measurable_snd)
  have hTy : (rot180Sq SR).y + (rot180Sq SR).s = 1 - SR.y := by simp only [rot180Sq]; linarith
  have hTs : (rot180Sq SR).s = SR.s := rfl
  have hTx : (rot180Sq SR).x = -C.a₂ := by simp only [rot180Sq]; linarith
  have hspan_eq : -1 - ((rot180Sq SR).x - 1) = C.a₂ := by linarith
  rcases left_staircase_forbidden C.rot180 hSR_rot (by rw [hrot_W, hTs]; linarith)
      (by rw [hTy]; linarith) (by rw [hTy]; exact hdR45) (xCap := -1) le_rfl (by linarith) with
    ⟨E', hm', hsub', hstrip', hdisjR', harea'⟩
  have ⟨hm, hdisjR, harea_eq⟩ := transport_forbidden rot180Transform rot180Sq_invol rot180Pt_invol
    hrot_meas rfl hm' hdisjR'
  dsimp only [rot180Transform] at hm hdisjR harea_eq
  refine ⟨rot180Pt '' E', hm, ?_, ?_, ?_, ?_⟩
  · rintro p ⟨⟨qx, qy⟩, hq, rfl⟩
    have ⟨⟨hqx1, hqx2⟩, ⟨hqy1, hqy2⟩⟩ := hsub' hq
    simp only [rot180Sq] at hqx1 hqx2 hqy1 hqy2
    exact Or.inr ⟨⟨by dsimp [rot180Pt]; linarith, by dsimp [rot180Pt]; linarith⟩,
                  ⟨by dsimp [rot180Pt]; linarith, by dsimp [rot180Pt]; linarith⟩⟩
  · rintro p ⟨⟨qx, qy⟩, hq, rfl⟩
    have ⟨h1, h2, h3⟩ := hstrip' hq
    exact ⟨by dsimp [rot180Pt]; linarith, by dsimp [rot180Pt]; linarith, by dsimp [rot180Pt]; linarith⟩
  · rw [interNeigh_pair_eq, unionClosed_union]
    refine Disjoint.union_left ?_ hdisjR
    refine Set.disjoint_left.mpr fun p hpL hpE => ?_
    rcases hpE with ⟨⟨qx, qy⟩, hq, rfl⟩
    have hB := unionClosed_interNeigh_singleton_subset_inflatedBox C.hle1 hpL
    have h1 := (hstrip' hq).1
    dsimp [rot180Pt] at hB
    linarith [hB.1.2]
  · rw [harea_eq]
    rw [hrot_W, hspan_eq, hTy, hTs] at harea'
    exact harea'

/-- Bottom 5-rectangle staircase for `SL`, transported by axis swap. -/
lemma bottom_staircase_forbidden (C : NormalizedConfig) {SL SR : Square}
    (hSL : SL ∈ interNeigh C.F {unitSquare})
    (hSLx : SL.x = -C.a₁) {span : ℝ}
    (hspan_def : span = -max 1 (1 - SR.y) - (SL.y - 1)) (hspan19 : 19/100 ≤ span) :
    ∃ E : Set (ℝ × ℝ), MeasurableSet E ∧
      E ⊆ SL.inflatedBox ∪ SR.inflatedBox ∧ E ⊆ zoneB ∧
      Disjoint (unionClosed (interNeigh C.F {SL, SR})) E ∧
      FStrip C.W span SL.s (SL.s - C.a₁) ≤ area E := by
  have ⟨hWlo, _, _⟩ := C.W_bounds
  have ⟨ha1_lo, _, _, _⟩ := C.reaches_ge
  have hlL1 : SL.s ≤ 1 := C.hle1 SL (mem_interNeigh_singleton.mp hSL).1
  have hSL_inter := (closedSet_inter_nonempty_iff SL unitSquare).mp (mem_interNeigh_singleton.mp hSL).2
  simp only [unitSquare] at hSL_inter
  have hSL_swap : swapSq SL ∈ interNeigh C.swap.F {unitSquare} := by
    have hsing : ({unitSquare} : Finset Square) = ({unitSquare} : Finset Square).image swapSq := by
      ext V; simp [unitSquare, swapSq]
    change swapSq SL ∈ interNeigh (C.F.image swapTransform.sqMap) {unitSquare}
    rw [hsing]
    change swapSq SL ∈ interNeigh (C.F.image swapTransform.sqMap)
      (({unitSquare} : Finset Square).image swapTransform.sqMap)
    rw [swapTransform.interNeigh_image]
    exact Finset.mem_image.mpr ⟨SL, hSL, rfl⟩
  have hswap_W : C.swap.W = C.W := by
    unfold NormalizedConfig.W NormalizedConfig.swap; linarith [C.hsq]
  have hTy : (swapSq SL).y + (swapSq SL).s = SL.s - C.a₁ := by simp only [swapSq]; linarith
  have hTs : (swapSq SL).s = SL.s := rfl
  have hTx : (swapSq SL).x = SL.y := rfl
  rcases left_staircase_forbidden C.swap hSL_swap (by rw [hswap_W, hTs]; linarith)
      (by rw [hTy]; linarith) (by rw [hTy]; linarith)
      (xCap := -max 1 (1 - SR.y)) (by linarith [le_max_left 1 (1 - SR.y)])
      (by rw [hTx, ← hspan_def]; exact hspan19) with
    ⟨E', hm', hsub', hstrip', hdisjL', harea'⟩
  have ⟨hm, hdisjL, harea_eq⟩ := transport_forbidden swapTransform swapSq_invol Prod.swap_swap
    measurable_swap rfl hm' hdisjL'
  dsimp only [swapTransform] at hm hdisjL harea_eq
  refine ⟨Prod.swap '' E', hm, ?_, ?_, ?_, ?_⟩
  · rintro p ⟨⟨qx, qy⟩, hq, rfl⟩
    have ⟨⟨hqx1, hqx2⟩, ⟨hqy1, hqy2⟩⟩ := hsub' hq
    simp only [swapSq] at hqx1 hqx2 hqy1 hqy2
    exact Or.inl ⟨⟨hqy1, hqy2⟩, ⟨hqx1, hqx2⟩⟩
  · rintro p ⟨⟨qx, qy⟩, hq, rfl⟩
    have ⟨h1, h2, h3⟩ := hstrip' hq
    exact ⟨h2, h3, by dsimp; linarith [le_max_left 1 (1 - SR.y)]⟩
  · rw [interNeigh_pair_eq, unionClosed_union]
    refine hdisjL.union_left ?_
    refine Set.disjoint_left.mpr fun p hpR hpE => ?_
    rcases hpE with ⟨⟨qx, qy⟩, hq, rfl⟩
    have hB := unionClosed_interNeigh_singleton_subset_inflatedBox C.hle1 hpR
    have h1 := (hstrip' hq).1
    dsimp at hB
    linarith [hB.2.1, le_max_right 1 (1 - SR.y)]
  · rw [harea_eq]
    rw [hswap_W, hTx, ← hspan_def, hTy, hTs] at harea'
    exact harea'

/-- Top 5-rectangle staircase for `SR` (when `SL.y + SL.s ≤ 1`), transported by `rot180 ∘ swap`. -/
lemma top_staircase_forbidden (C : NormalizedConfig) {SL SR : Square}
    (hSR : SR ∈ interNeigh C.F {unitSquare})
    (hSRx : SR.x + SR.s = 1 + C.a₂)
    (hdL1 : SL.y + SL.s ≤ 1) (hspan19 : 19/100 ≤ SR.s - (1 - SR.y)) :
    ∃ E : Set (ℝ × ℝ), MeasurableSet E ∧
      E ⊆ SL.inflatedBox ∪ SR.inflatedBox ∧ E ⊆ zoneT ∧
      Disjoint (unionClosed (interNeigh C.F {SL, SR})) E ∧
      FStrip C.W (SR.s - (1 - SR.y)) SR.s (SR.s - C.a₂) ≤ area E := by
  have ⟨hWlo, _, _⟩ := C.W_bounds
  have ⟨_, ha2_lo, _, _⟩ := C.reaches_ge
  have hlR1 : SR.s ≤ 1 := C.hle1 SR (mem_interNeigh_singleton.mp hSR).1
  have hSR_inter := (closedSet_inter_nonempty_iff SR unitSquare).mp (mem_interNeigh_singleton.mp hSR).2
  simp only [unitSquare] at hSR_inter
  have hSR_rot : rot180Sq SR ∈ interNeigh C.rot180.F {unitSquare} := by
    have hsing : ({unitSquare} : Finset Square) = ({unitSquare} : Finset Square).image rot180Sq := by
      ext V; simp [unitSquare, rot180Sq]
    change rot180Sq SR ∈ interNeigh (C.F.image rot180Transform.sqMap) {unitSquare}
    rw [hsing]
    change rot180Sq SR ∈ interNeigh (C.F.image rot180Transform.sqMap)
      (({unitSquare} : Finset Square).image rot180Transform.sqMap)
    rw [rot180Transform.interNeigh_image]
    exact Finset.mem_image.mpr ⟨SR, hSR, rfl⟩
  let T1 := rot180Sq SR
  let T2 := swapSq T1
  have hT2 : T2 ∈ interNeigh C.rot180.swap.F {unitSquare} := by
    have hsing : ({unitSquare} : Finset Square) = ({unitSquare} : Finset Square).image swapSq := by
      ext V; simp [unitSquare, swapSq]
    change swapSq T1 ∈ interNeigh (C.rot180.F.image swapTransform.sqMap) {unitSquare}
    rw [hsing]
    change swapSq T1 ∈ interNeigh (C.rot180.F.image swapTransform.sqMap)
      (({unitSquare} : Finset Square).image swapTransform.sqMap)
    rw [swapTransform.interNeigh_image]
    exact Finset.mem_image.mpr ⟨T1, hSR_rot, rfl⟩
  have hW2' : C.rot180.swap.W = C.W := by
    unfold NormalizedConfig.W NormalizedConfig.swap NormalizedConfig.rot180; linarith [C.hsq]
  have hrot_meas : Measurable rot180Pt :=
    (measurable_const.sub measurable_fst).prodMk (measurable_const.sub measurable_snd)
  have hT2y : T2.y + T2.s = SR.s - C.a₂ := by simp only [T2, T1, swapSq, rot180Sq]; linarith
  have hT2s : T2.s = SR.s := rfl
  have hT2x : T2.x = 1 - SR.y - SR.s := by simp only [T2, T1, swapSq, rot180Sq]; linarith
  have hspan_eq : -1 - (T2.x - 1) = SR.s - (1 - SR.y) := by linarith
  rcases left_staircase_forbidden C.rot180.swap hT2 (by rw [hW2', hT2s]; linarith)
      (by rw [hT2y]; linarith) (by rw [hT2y]; linarith)
      (xCap := -1) le_rfl (by linarith) with
    ⟨E'', hm'', hsub'', hstrip'', hdisj'', harea''⟩
  have ⟨hm', hdisj', harea_eq'⟩ := transport_forbidden swapTransform swapSq_invol Prod.swap_swap
    measurable_swap rfl hm'' hdisj''
  dsimp only [swapTransform] at hm' hdisj' harea_eq'
  have ⟨hm, hdisjR, harea_eq⟩ := transport_forbidden rot180Transform rot180Sq_invol rot180Pt_invol
    hrot_meas rfl hm' hdisj'
  dsimp only [rot180Transform] at hm hdisjR harea_eq
  refine ⟨rot180Pt '' (Prod.swap '' E''), hm, ?_, ?_, ?_, ?_⟩
  · rintro p ⟨r, ⟨⟨qx, qy⟩, hq, rfl⟩, rfl⟩
    have ⟨⟨hqx1, hqx2⟩, ⟨hqy1, hqy2⟩⟩ := hsub'' hq
    simp only [T2, T1, swapSq, rot180Sq] at hqx1 hqx2 hqy1 hqy2
    exact Or.inr ⟨⟨by dsimp [rot180Pt]; linarith, by dsimp [rot180Pt]; linarith⟩,
                  ⟨by dsimp [rot180Pt]; linarith, by dsimp [rot180Pt]; linarith⟩⟩
  · rintro p ⟨r, ⟨⟨qx, qy⟩, hq, rfl⟩, rfl⟩
    have ⟨h1, h2, h3⟩ := hstrip'' hq
    exact ⟨by dsimp [rot180Pt]; linarith, by dsimp [rot180Pt]; linarith,
           by dsimp [rot180Pt]; linarith⟩
  · rw [interNeigh_pair_eq, unionClosed_union]
    refine Disjoint.union_left ?_ hdisjR
    refine Set.disjoint_left.mpr fun p hpL hpE => ?_
    rcases hpE with ⟨r, ⟨⟨qx, qy⟩, hq, rfl⟩, rfl⟩
    have hB := unionClosed_interNeigh_singleton_subset_inflatedBox C.hle1 hpL
    have h1 := (hstrip'' hq).1
    dsimp [rot180Pt] at hB
    linarith [hB.2.2]
  · rw [harea_eq, harea_eq']
    rw [hW2', hspan_eq, hT2y, hT2s] at harea''
    exact harea''

/-- Core 7-case contradiction for a normalized failing configuration with extreme squares
`S_L, S_R` satisfying `0 ≤ d_L ≤ d_R` and `d_L + d_R ≤ 1 + (l_L + l_R)/2`. -/
lemma normalized_extremes_contradiction (C : NormalizedConfig) {SL SR : Square}
    (hSL : SL ∈ interNeigh C.F {unitSquare}) (hSR : SR ∈ interNeigh C.F {unitSquare})
    (hSLx : SL.x = -C.a₁) (hSRx : SR.x + SR.s = 1 + C.a₂)
    (hdLR : SL.y + SL.s ≤ 1 - SR.y)
    (hsum_d : 2 * SL.y + SL.s ≤ 2 * SR.y + SR.s) : False := by
  have ⟨hWlo, hW3, hW0⟩ := C.W_bounds
  have ⟨ha1_lo, ha2_lo, _, _⟩ := C.reaches_ge
  set xL := C.a₁
  set xR := C.a₂
  set W := 1 + xL + xR
  set lL := SL.s
  set lR := SR.s
  set eL := lL - xL
  set eR := lR - xR
  set dL := SL.y + SL.s
  set dR := 1 - SR.y
  have hSLF : SL ∈ C.F := (mem_interNeigh_singleton.mp hSL).1
  have hSRF : SR ∈ C.F := (mem_interNeigh_singleton.mp hSR).1
  have hlL1 : lL ≤ 1 := C.hle1 SL hSLF
  have hlR1 : lR ≤ 1 := C.hle1 SR hSRF
  have hSL_inter := (closedSet_inter_nonempty_iff SL unitSquare).mp (mem_interNeigh_singleton.mp hSL).2
  have hSR_inter := (closedSet_inter_nonempty_iff SR unitSquare).mp (mem_interNeigh_singleton.mp hSR).2
  simp only [unitSquare] at hSL_inter hSR_inter
  have heL0 : 0 ≤ eL := by linarith
  have heR0 : 0 ≤ eR := by linarith
  have heL1 : xL + eL ≤ 1 := by linarith
  have heR1 : xR + eR ≤ 1 := by linarith
  have hdL0 : 0 ≤ dL := by linarith
  have hdR0 : 0 ≤ dR := by linarith
  have hlL_lo : C.W - 2 ≤ lL := by linarith
  have hlR_lo : C.W - 2 ≤ lR := by linarith
  have hxlL : xL + eL = lL := by ring
  have hxrR : xR + eR = lR := by ring
  have hdisj_LR : Disjoint SL.closedSet SR.closedSet := by
    rw [Set.disjoint_left]
    intro ⟨px, _⟩ ⟨⟨_, hxL2⟩, _⟩ ⟨⟨hxR1, _⟩, _⟩
    linarith
  have hJsub : ({SL, SR} : Finset Square) ⊆ C.F := by
    intro U hU
    simp only [Finset.mem_insert, Finset.mem_singleton] at hU
    rcases hU with rfl | rfl <;> assumption
  have hJdisj : (({SL, SR} : Finset Square) : Set Square).Pairwise
      (fun A B => Disjoint A.closedSet B.closedSet) := by
    intro A hA B hB hAB
    simp only [Finset.coe_insert, Finset.coe_singleton, mem_insert_iff, mem_singleton_iff] at hA hB
    rcases hA with rfl | rfl <;> rcases hB with rfl | rfl
    · exact absurd rfl hAB
    · exact hdisj_LR
    · exact hdisj_LR.symm
    · exact absurd rfl hAB
  have hfail_LR := C.hfail {SL, SR} hJsub (Finset.insert_nonempty _ _) hJdisj
  rw [area_unionClosed_pair_disjoint SL SR hdisj_LR] at hfail_LR
  set K := unionClosed (interNeigh C.F {SL, SR})
  set U := SL.inflatedBox ∪ SR.inflatedBox
  have hKU : K ⊆ U := by
    change unionClosed (interNeigh C.F {SL, SR}) ⊆ SL.inflatedBox ∪ SR.inflatedBox
    rw [interNeigh_pair_eq, unionClosed_union]
    exact union_subset_union
      (unionClosed_interNeigh_singleton_subset_inflatedBox C.hle1)
      (unionClosed_interNeigh_singleton_subset_inflatedBox C.hle1)
  have hUfin : volume U ≠ ⊤ :=
    ne_top_of_le_ne_top
      (ENNReal.add_ne_top.mpr ⟨volume_rect_ne_top _ _ _ _, volume_rect_ne_top _ _ _ _⟩)
      (measure_union_le _ _)
  have hraw_bound : ∀ oy : ℝ, 0 ≤ oy →
      oy ≤ 2 + lL → oy ≤ 2 + lR → oy ≤ 1 + dL + dR →
      area U ≤ (2 + lL)^2 + (2 + lR)^2 - (1 + eL + eR) * oy := by
    intro oy hoy0 hoy1 hoy2 hoy3
    have hoy4 : oy ≤ 3 + lL + lR - dL - dR := by linarith
    have hu_eq : area U = (2 + lL)^2 + (2 + lR)^2 - area (SL.inflatedBox ∩ SR.inflatedBox) := by
      change area (SL.inflatedBox ∪ SR.inflatedBox) = _
      unfold Square.inflatedBox
      rw [area_rect_union_rect (SL.x - 1) (SL.x + SL.s + 1) (SL.y - 1) (SL.y + SL.s + 1)
          (SR.x - 1) (SR.x + SR.s + 1) (SR.y - 1) (SR.y + SR.s + 1)
          (by linarith [SL.hs]) (by linarith [SL.hs]) (by linarith [SR.hs]) (by linarith [SR.hs])]
      have h1 : (SL.x + SL.s + 1 - (SL.x - 1)) * (SL.y + SL.s + 1 - (SL.y - 1)) = (2 + lL)^2 := by
        ring
      have h2 : (SR.x + SR.s + 1 - (SR.x - 1)) * (SR.y + SR.s + 1 - (SR.y - 1)) = (2 + lR)^2 := by
        ring
      rw [h1, h2]
    have hinter_ge : (1 + eL + eR) * oy ≤ area (SL.inflatedBox ∩ SR.inflatedBox) := by
      unfold Square.inflatedBox
      refine area_rect_inter_rect_ge _ _ _ _ _ _ _ _ (1 + eL + eR) oy (by linarith) hoy0 ?_ ?_
      · rw [le_sub_iff_add_le]
        rcases le_total (SL.x - 1) (SR.x - 1) with hmx | hmx
        · rw [max_eq_right hmx, le_min_iff]; exact ⟨by linarith, by linarith⟩
        · rw [max_eq_left hmx, le_min_iff]; exact ⟨by linarith, by linarith⟩
      · rw [le_sub_iff_add_le]
        rcases le_total (SL.y - 1) (SR.y - 1) with hmy | hmy
        · rw [max_eq_right hmy, le_min_iff]; exact ⟨by linarith, by linarith⟩
        · rw [max_eq_left hmy, le_min_iff]; exact ⟨by linarith, by linarith⟩
    linarith
  have hclose : ∀ (EL ER EB ET : Set (ℝ × ℝ)) (oy fL fR fB fT : ℝ),
      MeasurableSet EL → MeasurableSet ER → MeasurableSet EB → MeasurableSet ET →
      EL ⊆ U → ER ⊆ U → EB ⊆ U → ET ⊆ U →
      EL ⊆ zoneL → ER ⊆ zoneR → EB ⊆ zoneB → ET ⊆ zoneT →
      Disjoint K EL → Disjoint K ER → Disjoint K EB → Disjoint K ET →
      fL ≤ area EL → fR ≤ area ER → fB ≤ area EB → fT ≤ area ET →
      0 ≤ oy → oy ≤ 2 + lL → oy ≤ 2 + lR → oy ≤ 1 + dL + dR →
      25/3 * (lL^2 + lR^2) - ((2 + lL)^2 + (2 + lR)^2 - (1 + eL + eR) * oy - (fL + fR + fB + fT)) > 0 →
      False := by
    intro EL ER EB ET oy fL fR fB fT hmL hmR hmB hmT hLU hRU hBU hTU hLQ hRQ hBQ hTQ
      hKL hKR hKB hKT haL haR haB haT hoy0 hoy1 hoy2 hoy3 hpoly
    have hLR : Disjoint zoneL zoneR := Set.disjoint_left.mpr fun p h1 h2 => by linarith [h1.1, h2.1]
    have hLB : Disjoint zoneL zoneB := Set.disjoint_left.mpr fun p h1 h2 => by linarith [h1.1, h2.1]
    have hLT : Disjoint zoneL zoneT := Set.disjoint_left.mpr fun p h1 h2 => by linarith [h1.1, h2.1]
    have hRB : Disjoint zoneR zoneB := Set.disjoint_left.mpr fun p h1 h2 => by linarith [h1.1, h2.2.1]
    have hRT : Disjoint zoneR zoneT := Set.disjoint_left.mpr fun p h1 h2 => by linarith [h1.1, h2.2.1]
    have hBT : Disjoint zoneB zoneT := Set.disjoint_left.mpr fun p h1 h2 => by linarith [h1.2.2, h2.2.2]
    have hsum := area_add_four_le_of_disjoint_subset hKU hLU hRU hBU hTU hmL hmR hmB hmT
      hKL hKR hKB hKT
      (hLR.mono hLQ hRQ) (hLB.mono hLQ hBQ) (hLT.mono hLQ hTQ)
      (hRB.mono hRQ hBQ) (hRT.mono hRQ hTQ) (hBT.mono hBQ hTQ) hUfin
    have hraw := hraw_bound oy hoy0 hoy1 hoy2 hoy3
    linarith
  have mk_EL_univ : ∃ E : Set (ℝ × ℝ), MeasurableSet E ∧ E ⊆ U ∧ E ⊆ zoneL ∧
      Disjoint K E ∧ FUniv W ≤ area E := by
    rcases left_univ_forbidden C hSL hSLx with ⟨E, hm, hsub, hstrip, hdisjL, harea⟩
    refine ⟨E, hm, hsub.trans subset_union_left, hstrip, ?_, harea⟩
    change Disjoint (unionClosed (interNeigh C.F {SL, SR})) E
    rw [interNeigh_pair_eq, unionClosed_union]
    refine hdisjL.union_left (Set.disjoint_left.mpr fun p hpR hpE => ?_)
    have hB := unionClosed_interNeigh_singleton_subset_inflatedBox C.hle1 hpR
    linarith [hB.1.1, (hstrip hpE).1]
  have mk_EL_stair : dL ≤ 45/100 → ∃ E : Set (ℝ × ℝ), MeasurableSet E ∧ E ⊆ U ∧ E ⊆ zoneL ∧
      Disjoint K E ∧ FStrip W xL lL dL ≤ area E := by
    intro hdL45
    have hspan_eq : -1 - (SL.x - 1) = xL := by linarith
    rcases left_staircase_forbidden C hSL hlL_lo hdL0 hdL45 (xCap := -1) le_rfl (by linarith) with
      ⟨E, hm, hsub, hstrip, hdisjL, harea⟩
    rw [hspan_eq] at harea
    refine ⟨E, hm, hsub.trans subset_union_left, hstrip, ?_, harea⟩
    change Disjoint (unionClosed (interNeigh C.F {SL, SR})) E
    rw [interNeigh_pair_eq, unionClosed_union]
    refine hdisjL.union_left (Set.disjoint_left.mpr fun p hpR hpE => ?_)
    have hB := unionClosed_interNeigh_singleton_subset_inflatedBox C.hle1 hpR
    linarith [hB.1.1, (hstrip hpE).1]
  have hE_empty : ∀ (Q : Set (ℝ × ℝ)),
      MeasurableSet (∅ : Set (ℝ × ℝ)) ∧ (∅ : Set (ℝ × ℝ)) ⊆ U ∧ (∅ : Set (ℝ × ℝ)) ⊆ Q ∧
      Disjoint K ∅ ∧ (0 : ℝ) ≤ area ∅ := fun Q =>
    ⟨MeasurableSet.empty, empty_subset _, empty_subset _, disjoint_empty _, by simp [area]⟩
  -- Exhaustive 7-case split on 0 ≤ dL ≤ dR
  by_cases hsum135 : 135/100 < dL + dR
  · -- Case 3b: dL + dR > 1.35
    rcases mk_EL_univ with ⟨EL, hmL, hLU, hLQ, hKL, haL⟩
    rcases right_univ_forbidden C hSL hSR hSLx hSRx with ⟨ER, hmR, hRU, hRQ, hKR, haR⟩
    have ⟨hmB, hBU, hBQ, hKB, haB⟩ := hE_empty zoneB
    have ⟨hmT, hTU, hTQ, hKT, haT⟩ := hE_empty zoneT
    have hpoly := poly_case3b xL xR eL eR C.ha₁0 C.ha₁1 C.ha₂0 C.ha₂1 C.hW2 heL0 heL1 heR0 heR1
    refine hclose EL ER ∅ ∅ (235/100) (FUniv W) (FUniv W) 0 0
      hmL hmR hmB hmT hLU hRU hBU hTU hLQ hRQ hBQ hTQ hKL hKR hKB hKT
      haL haR haB haT (by norm_num) (by linarith) (by linarith) (by linarith) ?_
    dsimp only at hpoly; rw [hxlL, hxrR] at hpoly; linarith
  · push Not at hsum135
    by_cases hdL45 : dL ≤ 45/100
    · by_cases hdR45 : dR ≤ 45/100
      · -- Case 1: dL ≤ 0.45, dR ≤ 0.45
        rcases mk_EL_stair hdL45 with ⟨EL, hmL, hLU, hLQ, hKL, haL⟩
        rcases right_staircase_forbidden C hSL hSR hSLx hSRx hdR45 with ⟨ER, hmR, hRU, hRQ, hKR, haR⟩
        rcases bottom_staircase_forbidden C hSL hSLx
            (span := lL - dL) (by rw [max_eq_left (by linarith)]; linarith) (by linarith) with
          ⟨EB, hmB, hBU, hBQ, hKB, haB⟩
        rcases top_staircase_forbidden C (SL := SL) hSR hSRx (by linarith) (by linarith) with
          ⟨ET, hmT, hTU, hTQ, hKT, haT⟩
        have hpoly := poly_case1 xL xR eL eR dL dR C.ha₁0 C.ha₁1 C.ha₂0 C.ha₂1 C.hW2
          heL0 heL1 heR0 heR1 hdL0 hdL45 hdR0 hdR45
        refine hclose EL ER EB ET (1 + dL + dR)
          (FStrip W xL lL dL) (FStrip W xR lR dR) (FStrip W (lL - dL) lL eL) (FStrip W (lR - dR) lR eR)
          hmL hmR hmB hmT hLU hRU hBU hTU hLQ hRQ hBQ hTQ hKL hKR hKB hKT
          haL haR haB haT (by linarith) (by linarith) (by linarith) le_rfl ?_
        dsimp only at hpoly; rw [hxlL, hxrR] at hpoly; linarith
      · push Not at hdR45
        by_cases hdR68 : dR ≤ 68/100
        · -- Case 2a: dL ≤ 0.45, 0.45 < dR ≤ 0.68
          rcases mk_EL_stair hdL45 with ⟨EL, hmL, hLU, hLQ, hKL, haL⟩
          rcases right_univ_forbidden C hSL hSR hSLx hSRx with ⟨ER, hmR, hRU, hRQ, hKR, haR⟩
          rcases bottom_staircase_forbidden C hSL hSLx
              (span := lL - dL) (by rw [max_eq_left (by linarith)]; linarith) (by linarith) with
            ⟨EB, hmB, hBU, hBQ, hKB, haB⟩
          rcases top_staircase_forbidden C (SL := SL) hSR hSRx (by linarith) (by linarith) with
            ⟨ET, hmT, hTU, hTQ, hKT, haT⟩
          have hpoly := poly_case2a xL xR eL eR dL dR C.ha₁0 C.ha₁1 C.ha₂0 C.ha₂1 C.hW2
            heL0 heL1 heR0 heR1 hdL0 hdL45 (le_of_lt hdR45) hdR68
          refine hclose EL ER EB ET (1 + dL + dR)
            (FStrip W xL lL dL) (FUniv W) (FStrip W (lL - dL) lL eL) (FStrip W (lR - dR) lR eR)
            hmL hmR hmB hmT hLU hRU hBU hTU hLQ hRQ hBQ hTQ hKL hKR hKB hKT
            haL haR haB haT (by linarith) (by linarith) (by linarith) le_rfl ?_
          dsimp only at hpoly; rw [hxlL, hxrR] at hpoly; linarith
        · push Not at hdR68
          by_cases hdR1 : dR ≤ 1
          · -- Case 2b: dL ≤ 0.45, 0.68 < dR ≤ 1
            rcases mk_EL_stair hdL45 with ⟨EL, hmL, hLU, hLQ, hKL, haL⟩
            rcases right_univ_forbidden C hSL hSR hSLx hSRx with ⟨ER, hmR, hRU, hRQ, hKR, haR⟩
            rcases bottom_staircase_forbidden C hSL hSLx
                (span := lL - dL) (by rw [max_eq_left hdR1]; linarith) (by linarith) with
              ⟨EB, hmB, hBU, hBQ, hKB, haB⟩
            have ⟨hmT, hTU, hTQ, hKT, haT⟩ := hE_empty zoneT
            have hpoly := poly_case2b xL xR eL eR dL dR C.ha₁0 C.ha₁1 C.ha₂0 C.ha₂1 C.hW2
              heL0 heL1 heR0 heR1 hdL0 hdL45 (le_of_lt hdR68) hdR1
            refine hclose EL ER EB ∅ (1 + dL + dR)
              (FStrip W xL lL dL) (FUniv W) (FStrip W (lL - dL) lL eL) 0
              hmL hmR hmB hmT hLU hRU hBU hTU hLQ hRQ hBQ hTQ hKL hKR hKB hKT
              haL haR haB haT (by linarith) (by linarith) (by linarith) le_rfl ?_
            dsimp only at hpoly; rw [hxlL, hxrR] at hpoly; linarith
          · push Not at hdR1
            -- Case 3a: dL ≤ 0.45, dR > 1, dL + dR ≤ 1.35
            rcases mk_EL_stair hdL45 with ⟨EL, hmL, hLU, hLQ, hKL, haL⟩
            rcases right_univ_forbidden C hSL hSR hSLx hSRx with ⟨ER, hmR, hRU, hRQ, hKR, haR⟩
            rcases bottom_staircase_forbidden C hSL hSLx
                (span := 1 + lL - dL - dR) (by rw [max_eq_right (le_of_lt hdR1)]; linarith)
                (by linarith) with ⟨EB, hmB, hBU, hBQ, hKB, haB⟩
            have ⟨hmT, hTU, hTQ, hKT, haT⟩ := hE_empty zoneT
            have hpoly := poly_case3a xL xR eL eR dL dR C.ha₁0 C.ha₁1 C.ha₂0 C.ha₂1 C.hW2
              heL0 heL1 heR0 heR1 hdL0 hdL45 (le_of_lt hdR1) hsum135
            refine hclose EL ER EB ∅ (1 + dL + dR)
              (FStrip W xL lL dL) (FUniv W) (FStrip W (1 + lL - dL - dR) lL eL) 0
              hmL hmR hmB hmT hLU hRU hBU hTU hLQ hRQ hBQ hTQ hKL hKR hKB hKT
              haL haR haB haT (by linarith) (by linarith) (by linarith) le_rfl ?_
            dsimp only at hpoly; rw [hxlL, hxrR] at hpoly; linarith
    · push Not at hdL45
      by_cases hdR68 : dR ≤ 68/100
      · -- Case 4a: 0.45 < dL ≤ dR ≤ 0.68
        rcases mk_EL_univ with ⟨EL, hmL, hLU, hLQ, hKL, haL⟩
        rcases right_univ_forbidden C hSL hSR hSLx hSRx with ⟨ER, hmR, hRU, hRQ, hKR, haR⟩
        rcases bottom_staircase_forbidden C hSL hSLx
            (span := lL - dL) (by rw [max_eq_left (by linarith)]; linarith) (by linarith) with
          ⟨EB, hmB, hBU, hBQ, hKB, haB⟩
        rcases top_staircase_forbidden C (SL := SL) hSR hSRx (by linarith) (by linarith) with
          ⟨ET, hmT, hTU, hTQ, hKT, haT⟩
        have hpoly := poly_case4a xL xR eL eR dL dR C.ha₁0 C.ha₁1 C.ha₂0 C.ha₂1 C.hW2
          heL0 heL1 heR0 heR1 (le_of_lt hdL45) hdLR hdR68
        refine hclose EL ER EB ET (1 + dL + dR)
          (FUniv W) (FUniv W) (FStrip W (lL - dL) lL eL) (FStrip W (lR - dR) lR eR)
          hmL hmR hmB hmT hLU hRU hBU hTU hLQ hRQ hBQ hTQ hKL hKR hKB hKT
          haL haR haB haT (by linarith) (by linarith) (by linarith) le_rfl ?_
        dsimp only at hpoly; rw [hxlL, hxrR] at hpoly; linarith
      · push Not at hdR68
        -- Case 4b: 0.45 < dL, 0.68 < dR, dL + dR ≤ 1.35
        rcases mk_EL_univ with ⟨EL, hmL, hLU, hLQ, hKL, haL⟩
        rcases right_univ_forbidden C hSL hSR hSLx hSRx with ⟨ER, hmR, hRU, hRQ, hKR, haR⟩
        rcases bottom_staircase_forbidden C hSL hSLx
            (span := lL - dL) (by rw [max_eq_left (by linarith)]; linarith) (by linarith) with
          ⟨EB, hmB, hBU, hBQ, hKB, haB⟩
        have ⟨hmT, hTU, hTQ, hKT, haT⟩ := hE_empty zoneT
        have hpoly := poly_case4b xL xR eL eR dL dR C.ha₁0 C.ha₁1 C.ha₂0 C.ha₂1 C.hW2
          heL0 heL1 heR0 heR1 (le_of_lt hdL45) (le_of_lt hdR68) hsum135
        refine hclose EL ER EB ∅ (1 + dL + dR)
          (FUniv W) (FUniv W) (FStrip W (lL - dL) lL eL) 0
          hmL hmR hmB hmT hLU hRU hBU hTU hLQ hRQ hBQ hTQ hKL hKR hKB hKT
          haL haR haB haT (by linarith) (by linarith) (by linarith) le_rfl ?_
        dsimp only at hpoly; rw [hxlL, hxrR] at hpoly; linarith

/-- Symmetry wrapper removing the vertical/180° orientation assumptions on `SL, SR`. -/
lemma normalized_contradiction (C : NormalizedConfig) {SL SR : Square}
    (hSL : SL ∈ interNeigh C.F {unitSquare}) (hSR : SR ∈ interNeigh C.F {unitSquare})
    (hSLx : SL.x = -C.a₁) (hSRx : SR.x + SR.s = 1 + C.a₂) : False := by
  have h_orient : ∀ (D : NormalizedConfig) (A B : Square),
      A ∈ interNeigh D.F {unitSquare} → B ∈ interNeigh D.F {unitSquare} →
      A.x = -D.a₁ → B.x + B.s = 1 + D.a₂ →
      2 * A.y + A.s ≤ 2 * B.y + B.s → False := by
    intro D A B hA hB hAx hBx hsum
    by_cases hd : A.y + A.s ≤ 1 - B.y
    · exact normalized_extremes_contradiction D hA hB hAx hBx hd hsum
    · push Not at hd
      have hsing : ({unitSquare} : Finset Square) = ({unitSquare} : Finset Square).image rot180Sq := by
        ext V; simp [unitSquare, rot180Sq]
      have hA' : rot180Sq B ∈ interNeigh D.rot180.F {unitSquare} := by
        change rot180Sq B ∈ interNeigh (D.F.image rot180Transform.sqMap) {unitSquare}
        rw [hsing]
        change rot180Sq B ∈ interNeigh (D.F.image rot180Transform.sqMap)
          (({unitSquare} : Finset Square).image rot180Transform.sqMap)
        rw [rot180Transform.interNeigh_image]
        exact Finset.mem_image.mpr ⟨B, hB, rfl⟩
      have hB' : rot180Sq A ∈ interNeigh D.rot180.F {unitSquare} := by
        change rot180Sq A ∈ interNeigh (D.F.image rot180Transform.sqMap) {unitSquare}
        rw [hsing]
        change rot180Sq A ∈ interNeigh (D.F.image rot180Transform.sqMap)
          (({unitSquare} : Finset Square).image rot180Transform.sqMap)
        rw [rot180Transform.interNeigh_image]
        exact Finset.mem_image.mpr ⟨A, hA, rfl⟩
      refine normalized_extremes_contradiction D.rot180 hA' hB' ?_ ?_ ?_ ?_
      · simp only [rot180Sq, NormalizedConfig.rot180]; linarith
      · simp only [rot180Sq, NormalizedConfig.rot180]; linarith
      · simp only [rot180Sq]; linarith
      · simp only [rot180Sq]; linarith
  by_cases hsum : 2 * SL.y + SL.s ≤ 2 * SR.y + SR.s
  · exact h_orient C SL SR hSL hSR hSLx hSRx hsum
  · push Not at hsum
    have hsing : ({unitSquare} : Finset Square) = ({unitSquare} : Finset Square).image reflYSq := by
      ext V; simp [unitSquare, reflYSq]
    have hSL' : reflYSq SL ∈ interNeigh C.reflY.F {unitSquare} := by
      change reflYSq SL ∈ interNeigh (C.F.image reflYTransform.sqMap) {unitSquare}
      rw [hsing]
      change reflYSq SL ∈ interNeigh (C.F.image reflYTransform.sqMap)
        (({unitSquare} : Finset Square).image reflYTransform.sqMap)
      rw [reflYTransform.interNeigh_image]
      exact Finset.mem_image.mpr ⟨SL, hSL, rfl⟩
    have hSR' : reflYSq SR ∈ interNeigh C.reflY.F {unitSquare} := by
      change reflYSq SR ∈ interNeigh (C.F.image reflYTransform.sqMap) {unitSquare}
      rw [hsing]
      change reflYSq SR ∈ interNeigh (C.F.image reflYTransform.sqMap)
        (({unitSquare} : Finset Square).image reflYTransform.sqMap)
      rw [reflYTransform.interNeigh_image]
      exact Finset.mem_image.mpr ⟨SR, hSR, rfl⟩
    refine h_orient C.reflY (reflYSq SL) (reflYSq SR) hSL' hSR' ?_ ?_ ?_
    · simp only [reflYSq, NormalizedConfig.reflY]; exact hSLx
    · simp only [reflYSq, NormalizedConfig.reflY]; exact hSRx
    · simp only [reflYSq]; linarith

/-- **Local Selection Lemma**: Every nonempty finite family `F` of axis-parallel squares
admits a nonempty pairwise disjoint subfamily `J ⊆ F` whose neighborhood union has area
at most `(25 / 3) * area (unionClosed J)`. -/
theorem local_selection_lemma (F : Finset Square) (hFne : F.Nonempty) :
    ∃ J ⊆ F, J.Nonempty ∧
      (J : Set Square).Pairwise (fun S T => Disjoint S.closedSet T.closedSet) ∧
      area (unionClosed (interNeigh F J)) ≤ (25 / 3 : ℝ) * area (unionClosed J) := by
  by_contra h
  push Not at h
  have hfail : LocalSelectionFails F := h
  rcases Finset.exists_max_image F Square.s hFne with ⟨S₀, hS₀F, hS₀max⟩
  let Φ := scaleTransTransform S₀.x S₀.y S₀.s S₀.hs
  let F₁ := F.image Φ.sqMap
  have hfail₁ : LocalSelectionFails F₁ := Φ.preserves_localSelectionFails hfail
  have hunit₁ : unitSquare ∈ F₁ := by
    refine Finset.mem_image.mpr ⟨S₀, hS₀F, ?_⟩
    have hsne : S₀.s ≠ 0 := ne_of_gt S₀.hs
    simp only [Φ, scaleTransTransform, scaleTransSq, unitSquare]
    congr 1
    · simp
    · simp
    · exact div_self hsne
  have hle₁ : ∀ S ∈ F₁, S.s ≤ 1 := by
    intro S hS
    rcases Finset.mem_image.mp hS with ⟨U, hUF, rfl⟩
    exact (div_le_one S₀.hs).mpr (hS₀max U hUF)
  have h_from_WH : ∀ (G : Finset Square),
      unitSquare ∈ G → (∀ S ∈ G, S.s ≤ 1) → LocalSelectionFails G →
      ∀ (a₁ a₂ b₁ b₂ : ℝ) (SL SR : Square),
      0 ≤ a₁ → a₁ ≤ 1 → 0 ≤ a₂ → a₂ ≤ 1 → 0 ≤ b₁ → b₁ ≤ 1 → 0 ≤ b₂ → b₂ ≤ 1 →
      1 + b₁ + b₂ ≤ 1 + a₁ + a₂ →
      unionClosed (interNeigh G {unitSquare}) ⊆ rect (-a₁) (1 + a₂) (-b₁) (1 + b₂) →
      SL ∈ interNeigh G {unitSquare} → SR ∈ interNeigh G {unitSquare} →
      SL.x = -a₁ → SR.x + SR.s = 1 + a₂ → False := by
    intro G hUG hleG hfailG a₁ a₂ b₁ b₂ SL SR ha10 ha11 ha20 ha21 hb10 hb11 hb20 hb21 hWH hbox
      hSL hSR hSLx hSRx
    have hsing_fail := hfailG {unitSquare} (Finset.singleton_subset_iff.mpr hUG)
      (Finset.singleton_nonempty _) (by simp)
    rw [area_unionClosed_singleton, show unitSquare.s ^ 2 = 1 by simp [unitSquare], mul_one] at hsing_fail
    have harea_box : area (unionClosed (interNeigh G {unitSquare})) ≤
        (1 + a₁ + a₂) * (1 + b₁ + b₂) := by
      calc area (unionClosed (interNeigh G {unitSquare}))
          ≤ area (rect (-a₁) (1 + a₂) (-b₁) (1 + b₂)) := area_mono hbox (volume_rect_ne_top _ _ _ _)
        _ = (1 + a₂ - -a₁) * (1 + b₂ - -b₁) := area_rect _ _ _ _ (by linarith) (by linarith)
        _ = (1 + a₁ + a₂) * (1 + b₁ + b₂) := by ring
    have hW2 : 3 * (1 + a₁ + a₂)^2 ≥ 25 := by nlinarith
    set c₁ := min 1 (b₁ + (a₁ + a₂ - b₁ - b₂))
    set c₂ := a₁ + a₂ - c₁
    have hc₁_ge : b₁ ≤ c₁ := le_min hb11 (by linarith)
    have hc₂_ge : b₂ ≤ c₂ := by
      rcases le_total 1 (b₁ + (a₁ + a₂ - b₁ - b₂)) with h1 | h1
      · have hc : c₁ = 1 := min_eq_left h1; linarith
      · have hc : c₁ = b₁ + (a₁ + a₂ - b₁ - b₂) := min_eq_right h1; linarith
    have hc₁0 : 0 ≤ c₁ := by linarith
    have hc₁1 : c₁ ≤ 1 := min_le_left _ _
    have hc₂0 : 0 ≤ c₂ := by linarith
    have hc₂1 : c₂ ≤ 1 := by
      rcases le_total 1 (b₁ + (a₁ + a₂ - b₁ - b₂)) with h1 | h1
      · have hc : c₁ = 1 := min_eq_left h1; linarith
      · have hc : c₁ = b₁ + (a₁ + a₂ - b₁ - b₂) := min_eq_right h1; linarith
    have hR0 : unionClosed (interNeigh G {unitSquare}) ⊆ rect (-a₁) (1 + a₂) (-c₁) (1 + c₂) :=
      fun p hp => let ⟨hx, hy⟩ := hbox hp; ⟨hx, ⟨by linarith [hy.1], by linarith [hy.2]⟩⟩
    let C : NormalizedConfig :=
      { F := G, hS0 := hUG, hle1 := hleG, hfail := hfailG
        a₁ := a₁, a₂ := a₂, c₁ := c₁, c₂ := c₂
        ha₁0 := ha10, ha₁1 := ha11, ha₂0 := ha20, ha₂1 := ha21
        hc₁0 := hc₁0, hc₁1 := hc₁1, hc₂0 := hc₂0, hc₂1 := hc₂1
        hsq := by linarith, hW2 := hW2, hR0 := hR0 }
    exact normalized_contradiction C hSL hSR hSLx hSRx
  let N₁ := interNeigh F₁ {unitSquare}
  have hunit_N₁ : unitSquare ∈ N₁ := by
    rw [mem_interNeigh_singleton]
    refine ⟨hunit₁, ⟨(0, 0), ?_, ?_⟩⟩ <;> simp [unitSquare, Square.closedSet, rect]
  have hN₁_ne : N₁.Nonempty := ⟨unitSquare, hunit_N₁⟩
  rcases Finset.exists_min_image N₁ Square.x hN₁_ne with ⟨SL, hSL, hSLmin⟩
  rcases Finset.exists_max_image N₁ (fun S => S.x + S.s) hN₁_ne with ⟨SR, hSR, hSRmax⟩
  rcases Finset.exists_min_image N₁ Square.y hN₁_ne with ⟨SB, hSB, hSBmin⟩
  rcases Finset.exists_max_image N₁ (fun S => S.y + S.s) hN₁_ne with ⟨ST, hST, hSTmax⟩
  set xL := -SL.x
  set xR := SR.x + SR.s - 1
  set yB := -SB.y
  set yT := ST.y + ST.s - 1
  have hreach_bounds : ∀ S ∈ N₁, -1 ≤ S.x ∧ S.x + S.s ≤ 2 ∧ -1 ≤ S.y ∧ S.y + S.s ≤ 2 := by
    intro S hS
    have ⟨hSF, hinter⟩ := mem_interNeigh_singleton.mp hS
    have hs1 := hle₁ S hSF
    rw [closedSet_inter_nonempty_iff] at hinter
    simp only [unitSquare] at hinter
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  have hxL0 : 0 ≤ xL := by have := hSLmin unitSquare hunit_N₁; simp [unitSquare] at this; linarith
  have hxL1 : xL ≤ 1 := by linarith [(hreach_bounds SL hSL).1]
  have hxR0 : 0 ≤ xR := by have := hSRmax unitSquare hunit_N₁; simp [unitSquare] at this; linarith
  have hxR1 : xR ≤ 1 := by linarith [(hreach_bounds SR hSR).2.1]
  have hyB0 : 0 ≤ yB := by have := hSBmin unitSquare hunit_N₁; simp [unitSquare] at this; linarith
  have hyB1 : yB ≤ 1 := by linarith [(hreach_bounds SB hSB).2.2.1]
  have hyT0 : 0 ≤ yT := by have := hSTmax unitSquare hunit_N₁; simp [unitSquare] at this; linarith
  have hyT1 : yT ≤ 1 := by linarith [(hreach_bounds ST hST).2.2.2]
  have hbox₁ : unionClosed N₁ ⊆ rect (-xL) (1 + xR) (-yB) (1 + yT) := by
    intro ⟨px, py⟩ hp
    simp only [unionClosed, mem_iUnion] at hp
    rcases hp with ⟨S, hSN, ⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩⟩
    exact ⟨⟨by linarith [hSLmin S hSN], by linarith [hSRmax S hSN]⟩,
           ⟨by linarith [hSBmin S hSN], by linarith [hSTmax S hSN]⟩⟩
  by_cases hWH : 1 + yB + yT ≤ 1 + xL + xR
  · exact h_from_WH F₁ hunit₁ hle₁ hfail₁ xL xR yB yT SL SR
      hxL0 hxL1 hxR0 hxR1 hyB0 hyB1 hyT0 hyT1 hWH hbox₁ hSL hSR (by linarith) (by linarith)
  · push Not at hWH
    -- Swap axes so W ≥ H
    have hsing : ({unitSquare} : Finset Square) = ({unitSquare} : Finset Square).image swapSq := by
      ext V; simp [unitSquare, swapSq]
    have hSB' : swapSq SB ∈ interNeigh (F₁.image swapSq) {unitSquare} := by
      change swapSq SB ∈ interNeigh (F₁.image swapTransform.sqMap) {unitSquare}
      rw [hsing]
      change swapSq SB ∈ interNeigh (F₁.image swapTransform.sqMap)
        (({unitSquare} : Finset Square).image swapTransform.sqMap)
      rw [swapTransform.interNeigh_image]
      exact Finset.mem_image.mpr ⟨SB, hSB, rfl⟩
    have hST' : swapSq ST ∈ interNeigh (F₁.image swapSq) {unitSquare} := by
      change swapSq ST ∈ interNeigh (F₁.image swapTransform.sqMap) {unitSquare}
      rw [hsing]
      change swapSq ST ∈ interNeigh (F₁.image swapTransform.sqMap)
        (({unitSquare} : Finset Square).image swapTransform.sqMap)
      rw [swapTransform.interNeigh_image]
      exact Finset.mem_image.mpr ⟨ST, hST, rfl⟩
    have hbox_swap : unionClosed (interNeigh (F₁.image swapSq) {unitSquare}) ⊆
        rect (-yB) (1 + yT) (-xL) (1 + xR) := by
      intro ⟨px, py⟩ hp
      change (px, py) ∈ unionClosed (interNeigh (F₁.image swapTransform.sqMap) {unitSquare}) at hp
      rw [hsing] at hp
      change (px, py) ∈ unionClosed (interNeigh (F₁.image swapTransform.sqMap)
        (({unitSquare} : Finset Square).image swapTransform.sqMap)) at hp
      rw [swapTransform.interNeigh_image, swapTransform.unionClosed_image] at hp
      rcases hp with ⟨⟨u, v⟩, huv, heq⟩
      simp only [swapTransform, Prod.swap_prod_mk, Prod.mk.injEq] at heq
      rcases heq with ⟨rfl, rfl⟩
      have ⟨hx, hy⟩ := hbox₁ huv
      exact ⟨hy, hx⟩
    exact h_from_WH (F₁.image swapSq)
      (Finset.mem_image.mpr ⟨unitSquare, hunit₁, rfl⟩)
      (fun S hS => by rcases Finset.mem_image.mp hS with ⟨U, hU, rfl⟩; exact hle₁ U hU)
      (swapTransform.preserves_localSelectionFails hfail₁)
      yB yT xL xR (swapSq SB) (swapSq ST)
      hyB0 hyB1 hyT0 hyT1 hxL0 hxL1 hxR0 hxR1 (le_of_lt hWH) hbox_swap
      hSB' hST' (by simp [swapSq]; linarith) (by simp [swapSq]; linarith)

/-! ## Section 6: Main Theorems (Closed Squares, Open Squares, and Sum-of-Squares Form) -/

/-- **Main Theorem (Closed Axis-Parallel Squares — New World Record `F(square) ≥ 3/25`)**:
For every finite family `F` of closed axis-parallel squares in `ℝ²`, there exists a
pairwise disjoint subfamily `I ⊆ F` whose union has 2D Lebesgue measure at least `3 / 25`
of the union of `F`. -/
theorem rado_covering_closed_squares (F : Finset Square) :
    ∃ I ⊆ F,
      (I : Set Square).Pairwise (fun S T => Disjoint S.closedSet T.closedSet) ∧
      (3 / 25 : ℝ) * (volume (⋃ S ∈ F, S.closedSet)).toReal ≤
        (volume (⋃ S ∈ I, S.closedSet)).toReal := by
  classical
  -- Strong induction on F.card
  suffices ∀ n (F : Finset Square), F.card ≤ n →
      ∃ I ⊆ F,
        (I : Set Square).Pairwise (fun S T => Disjoint S.closedSet T.closedSet) ∧
        (3 / 25 : ℝ) * area (unionClosed F) ≤ area (unionClosed I) by
    exact this F.card F le_rfl
  intro n
  induction n with
  | zero =>
    intro F hF
    have hF0 : F = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hF)
    subst hF0
    exact ⟨∅, Subset.rfl, by simp, by simp [area, unionClosed]⟩
  | succ n ih =>
    intro F hF
    by_cases hne : F.Nonempty
    · rcases local_selection_lemma F hne with ⟨J, hJF, hJne, hJdisj, hJarea⟩
      let K := interNeigh F J
      let F' := F \ K
      have hJK : J ⊆ K := by
        intro T hTJ
        rw [mem_interNeigh]
        refine ⟨hJF hTJ, T, hTJ, ⟨(T.x, T.y), ?_, ?_⟩⟩ <;>
          simp [Square.closedSet, rect, le_of_lt T.hs]
      have hF'card : F'.card ≤ n := by
        rcases hJne with ⟨T, hTJ⟩
        have hTK : T ∈ K := hJK hTJ
        have hTF : T ∈ F := hJF hTJ
        have hlt : F'.card < F.card := by
          refine Finset.card_lt_card ⟨Finset.sdiff_subset, ?_⟩
          intro hsub
          exact (Finset.mem_sdiff.mp (hsub hTF)).2 hTK
        omega
      rcases ih F' hF'card with ⟨I', hI'F', hI'disj, hI'area⟩
      have hI'F : I' ⊆ F := hI'F'.trans Finset.sdiff_subset
      have hcross : ∀ S ∈ I', ∀ T ∈ J, Disjoint S.closedSet T.closedSet := by
        intro S hSI' T hTJ
        have hSnotK : S ∉ K := (Finset.mem_sdiff.mp (hI'F' hSI')).2
        rw [Set.disjoint_iff_inter_eq_empty]
        by_contra hne_inter
        have hne' : (S.closedSet ∩ T.closedSet).Nonempty :=
          Set.nonempty_iff_ne_empty.mpr hne_inter
        exact hSnotK (mem_interNeigh.mpr ⟨hI'F hSI', T, hTJ, hne'⟩)
      refine ⟨J ∪ I', Finset.union_subset hJF hI'F, ?_, ?_⟩
      · intro A hA B hB hAB
        simp only [Finset.coe_union, mem_union, Finset.mem_coe] at hA hB
        rcases hA with hAJ | hAI' <;> rcases hB with hBJ | hBI'
        · exact hJdisj hAJ hBJ hAB
        · exact (hcross B hBI' A hAJ).symm
        · exact hcross A hAI' B hBJ
        · exact hI'disj hAI' hBI' hAB
      · have hdisj_unions : Disjoint (unionClosed J) (unionClosed I') := by
          rw [Set.disjoint_left]
          intro p hpJ hpI'
          simp only [unionClosed, mem_iUnion] at hpJ hpI'
          rcases hpJ with ⟨T, hTJ, hpT⟩
          rcases hpI' with ⟨S, hSI', hpS⟩
          exact Set.disjoint_left.mp (hcross S hSI' T hTJ) hpS hpT
        have hI_eq : area (unionClosed (J ∪ I')) = area (unionClosed J) + area (unionClosed I') := by
          rw [unionClosed_union]
          exact area_union_disjoint hdisj_unions (measurableSet_unionClosed I')
            (volume_unionClosed_ne_top J) (volume_unionClosed_ne_top I')
        have hF_sub : unionClosed F ⊆ unionClosed K ∪ unionClosed F' := by
          intro p hp
          simp only [unionClosed, mem_iUnion] at hp
          rcases hp with ⟨S, hSF, hpS⟩
          by_cases hSK : S ∈ K
          · exact Or.inl (mem_iUnion₂.mpr ⟨S, hSK, hpS⟩)
          · exact Or.inr (mem_iUnion₂.mpr ⟨S, Finset.mem_sdiff.mpr ⟨hSF, hSK⟩, hpS⟩)
        have hF_area : area (unionClosed F) ≤ area (unionClosed K) + area (unionClosed F') := by
          have hfin : volume (unionClosed K ∪ unionClosed F') ≠ ⊤ :=
            ne_top_of_le_ne_top
              (ENNReal.add_ne_top.mpr ⟨volume_unionClosed_ne_top K, volume_unionClosed_ne_top F'⟩)
              (measure_union_le _ _)
          exact (area_mono hF_sub hfin).trans
            (area_union_le (volume_unionClosed_ne_top K) (volume_unionClosed_ne_top F'))
        rw [hI_eq]
        linarith
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      subst hne
      exact ⟨∅, Subset.rfl, by simp, by simp [area, unionClosed]⟩

/-- **Main Theorem (Open Axis-Parallel Squares — New World Record `F(square) ≥ 3/25`)**:
The exact same `3 / 25` covering theorem holds for every finite family of open axis-parallel
squares in `ℝ²`. -/
theorem rado_covering_open_squares (F : Finset Square) :
    ∃ I ⊆ F,
      (I : Set Square).Pairwise (fun S T => Disjoint S.openSet T.openSet) ∧
      (3 / 25 : ℝ) * (volume (⋃ S ∈ F, S.openSet)).toReal ≤
        (volume (⋃ S ∈ I, S.openSet)).toReal := by
  rcases rado_covering_closed_squares F with ⟨I, hIF, hIdisj, hIarea⟩
  refine ⟨I, hIF, ?_, ?_⟩
  · intro S hS T hT hST
    exact (hIdisj hS hT hST).mono (openSet_subset_closedSet S) (openSet_subset_closedSet T)
  · change (3 / 25 : ℝ) * (volume (unionOpen F)).toReal ≤ (volume (unionOpen I)).toReal
    rw [← volume_unionClosed_eq_unionOpen F, ← volume_unionClosed_eq_unionOpen I]
    exact hIarea

/-- **Sum-of-Squares Form**:
For every finite family `F` of axis-parallel squares in `ℝ²`, there exists a pairwise
disjoint subfamily `I ⊆ F` whose total area `∑ S ∈ I, S.s ^ 2` is at least `3 / 25`
of the area of `⋃ S ∈ F, S`. -/
theorem rado_covering_sum_sq (F : Finset Square) :
    ∃ I ⊆ F,
      (I : Set Square).Pairwise (fun S T => Disjoint S.closedSet T.closedSet) ∧
      (3 / 25 : ℝ) * (volume (⋃ S ∈ F, S.closedSet)).toReal ≤ ∑ S ∈ I, S.s ^ 2 := by
  rcases rado_covering_closed_squares F with ⟨I, hIF, hIdisj, hIarea⟩
  refine ⟨I, hIF, hIdisj, ?_⟩
  rw [← area_unionClosed_pairwise_disjoint I hIdisj]
  exact hIarea

end RadoCovering325

end

namespace RadoCovering325Bridge

open OMA.S_wp_covering_problem_of_rado
open MeasureTheory Set

private def toRadoSquare (s : OMA.S_wp_covering_problem_of_rado.Square) : RadoCovering325.Square :=
  ⟨s.corner.1, s.corner.2, s.side, s.side_pos⟩

private def ofRadoSquare (s : RadoCovering325.Square) : OMA.S_wp_covering_problem_of_rado.Square :=
  ⟨(s.x, s.y), s.s, s.hs⟩

private lemma of_toRadoSquare (s : OMA.S_wp_covering_problem_of_rado.Square) :
    ofRadoSquare (toRadoSquare s) = s := by
  cases s with
  | mk corner side side_pos =>
    cases corner
    rfl

private lemma to_ofRadoSquare (s : RadoCovering325.Square) :
    toRadoSquare (ofRadoSquare s) = s := by
  cases s
  rfl

private lemma points_eq_closedSet (s : OMA.S_wp_covering_problem_of_rado.Square) :
    s.points = (toRadoSquare s).closedSet := rfl

private lemma unionArea_eq_area (F : Finset OMA.S_wp_covering_problem_of_rado.Square) :
    unionArea F = (volume (⋃ s ∈ F.image toRadoSquare, s.closedSet)).toReal := by
  classical
  unfold unionArea
  congr 2
  ext p
  simp only [mem_iUnion, Finset.mem_image, exists_prop]
  constructor
  · rintro ⟨s, hs, hp⟩
    exact ⟨toRadoSquare s, ⟨s, hs, rfl⟩, hp⟩
  · rintro ⟨t, ⟨s, hs, rfl⟩, hp⟩
    exact ⟨s, hs, hp⟩

/-- **World-record constructive lower bound (`3 / 25 = 0.12`):**
For every finite family of closed axis-parallel squares of unit union area, there exists a
pairwise disjoint subfamily of union area at least `3 / 25`, strictly beating Radó (1928, `1/9`),
Rado (1949, `1/8.75`), Zalgaller (1960, `1/8.6`), and Bereg–Dumitrescu–Jiang (2008, `1/8.4797`). -/
theorem guaranteedArea_three_twentyfifths : GuaranteedArea (3 / 25 : ℝ) := by
  classical
  intro family hfamily
  obtain ⟨I, hIsub, hIdisj, hIarea⟩ :=
    RadoCovering325.rado_covering_closed_squares (family.image toRadoSquare)
  refine ⟨I.image ofRadoSquare, ?_, ?_, ?_⟩
  · intro s hs
    rcases Finset.mem_image.mp hs with ⟨t, htI, rfl⟩
    have htF := hIsub htI
    rcases Finset.mem_image.mp htF with ⟨u, huF, rfl⟩
    simpa [of_toRadoSquare] using huF
  · intro s₁ hs₁ s₂ hs₂ hne
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hs₁) with ⟨t₁, ht₁, rfl⟩
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hs₂) with ⟨t₂, ht₂, rfl⟩
    have htne : t₁ ≠ t₂ := fun h => hne (congrArg ofRadoSquare h)
    have hdisj := hIdisj (Finset.mem_coe.mpr ht₁) (Finset.mem_coe.mpr ht₂) htne
    simpa [points_eq_closedSet, to_ofRadoSquare] using hdisj
  · have himg : (I.image ofRadoSquare).image toRadoSquare = I := by
      ext t
      simp only [Finset.mem_image]
      constructor
      · rintro ⟨s, ⟨u, huI, rfl⟩, rfl⟩
        simpa [to_ofRadoSquare] using huI
      · intro htI
        exact ⟨ofRadoSquare t, ⟨t, htI, rfl⟩, to_ofRadoSquare t⟩
    rw [unionArea_eq_area, himg]
    have hF1 : (volume (⋃ s ∈ family.image toRadoSquare, s.closedSet)).toReal = 1 := by
      rw [← unionArea_eq_area, hfamily]
    rw [hF1, mul_one] at hIarea
    exact hIarea

private noncomputable def bestDisjointArea
    (family : Finset OMA.S_wp_covering_problem_of_rado.Square) : ℝ :=
  open Classical in
  (family.powerset.filter (fun s : Finset OMA.S_wp_covering_problem_of_rado.Square =>
    (s : Set OMA.S_wp_covering_problem_of_rado.Square).Pairwise fun a b =>
      Disjoint a.points b.points)).sup' ⟨∅, by simp⟩ unionArea

private lemma guaranteedArea_iff (c : ℝ) :
    GuaranteedArea c ↔
      ∀ family : Finset OMA.S_wp_covering_problem_of_rado.Square,
        unionArea family = 1 → c ≤ bestDisjointArea family := by
  classical
  constructor
  · intro h F hF
    obtain ⟨sel, hs, hp, hc⟩ := h F hF
    exact hc.trans (Finset.le_sup' unionArea
      (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hs, hp⟩))
  · intro h F hF
    obtain ⟨sel, hmem, heq⟩ := Finset.exists_mem_eq_sup'
      (s := F.powerset.filter (fun s : Finset OMA.S_wp_covering_problem_of_rado.Square =>
        (s : Set OMA.S_wp_covering_problem_of_rado.Square).Pairwise fun a b =>
          Disjoint a.points b.points))
      ⟨∅, by simp⟩ unionArea
    rw [Finset.mem_filter] at hmem
    refine ⟨sel, Finset.mem_powerset.mp hmem.1, hmem.2, ?_⟩
    have h1 := h F hF
    unfold bestDisjointArea at h1
    rw [heq] at h1
    exact h1

private def unitSquare : OMA.S_wp_covering_problem_of_rado.Square :=
  ⟨(0, 0), 1, one_pos⟩

private lemma unionArea_unitSquare : unionArea {unitSquare} = 1 := by
  have hvol : MeasureTheory.volume ((Set.Icc (0 : ℝ) 1) ×ˢ (Set.Icc (0 : ℝ) 1)) = 1 := by
    rw [MeasureTheory.Measure.volume_eq_prod, MeasureTheory.Measure.prod_prod, Real.volume_Icc]
    simp
  have hU : (⋃ s ∈ ({unitSquare} : Finset OMA.S_wp_covering_problem_of_rado.Square), s.points) =
      (Set.Icc (0 : ℝ) 1) ×ˢ (Set.Icc (0 : ℝ) 1) := by
    rw [Finset.set_biUnion_singleton]
    show Set.prod (Set.Icc (0 : ℝ) (0 + 1)) (Set.Icc (0 : ℝ) (0 + 1)) =
      Set.prod (Set.Icc (0 : ℝ) 1) (Set.Icc (0 : ℝ) 1)
    rw [zero_add]
  unfold unionArea
  rw [hU, hvol]
  simp

/-- Existence of the greatest guaranteed area together with the proved lower bound `3 / 25 ≤ area`. -/
theorem exists_greatest_ge_three_twentyfifths :
    ∃ area : ℝ, IsGreatest {c : ℝ | GuaranteedArea c} area ∧ (3 / 25 : ℝ) ≤ area := by
  let S : Set ℝ := bestDisjointArea '' {F | unionArea F = 1}
  have hbdd : BddBelow S := by
    refine ⟨3 / 25, ?_⟩
    rintro _ ⟨F, hF, rfl⟩
    exact (guaranteedArea_iff (3 / 25)).mp guaranteedArea_three_twentyfifths F hF
  have hne : S.Nonempty := ⟨bestDisjointArea {unitSquare}, {unitSquare}, unionArea_unitSquare, rfl⟩
  refine ⟨sInf S, ⟨?_, ?_⟩, ?_⟩
  · show GuaranteedArea (sInf S)
    rw [guaranteedArea_iff]
    intro F hF
    exact csInf_le hbdd ⟨F, hF, rfl⟩
  · intro c hc
    have hc' : GuaranteedArea c := hc
    rw [guaranteedArea_iff] at hc'
    exact le_csInf hne (by rintro _ ⟨F, hF, rfl⟩; exact hc' F hF)
  · exact le_csInf hne (by
      rintro _ ⟨F, hF, rfl⟩
      exact (guaranteedArea_iff (3 / 25)).mp guaranteedArea_three_twentyfifths F hF)

end RadoCovering325Bridge

theorem OMA.solution : type_of% @OMA.S_wp_covering_problem_of_rado.main :=
  let ⟨area, hgreat, _⟩ := RadoCovering325Bridge.exists_greatest_ge_three_twentyfifths
  ⟨area, hgreat⟩
