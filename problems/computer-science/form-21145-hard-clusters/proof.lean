/-
  Unsolved Science · FORM-21145
  Complete resolution of the main open problems in:
    Bernhard C. Geiger & Rana Ali Amjad,
    "Hard Clusters Maximize Mutual Information – Some Results and an Open Problem"
    (arXiv:1608.04872, 2016).

  Proves (zero sorry, standard axioms `propext, Classical.choice, Quot.sound` only):
    1. Theorem 1 (2-Cluster Convexity):
       For every symmetric, entrywise-nonnegative, positive semidefinite (PSD) joint probability
       matrix `P ∈ ℝ^{N × N}`, every row-stochastic `W ∈ M_{N × M}`, distinct clusters `a ≠ b`,
       and transfer vector `δ ∈ ℝ^N`, `t ↦ I((W + t Δ)^T P (W + t Δ))` is convex on the feasible
       interval `J = {t | W + t Δ ∈ M_{N × M}}` (uniformly for all `M ≥ 2`).
    2. Theorem 2 (Master Theorem — Hard-Cluster Optimality for All Symmetric PSD `P`):
       For every symmetric PSD joint probability matrix `P` and every soft clustering `W ∈ M_{N × M}`,
       there exists a deterministic (hard) clustering `V ∈ {0, 1}^{N × M} ∩ M_{N × M}` with
       `I(V^T P V) ≥ I(W^T P W)`.
    3. Corollary A (Open Problem A, Section 6.4 — Gramian / Cosine Similarity Model):
       Hard clusters maximize pairwise mutual information for every normalized Gramian probability
       matrix `P ∝ A A^T` (`A ∈ ℝ_{≥ 0}^{N × L}`, in particular `A_{il} > 0`).
    4. Corollary B (Open Problem B, Section 6.3 / Example 1 — Euclidean Boltzmann Distance Model):
       Hard clusters maximize pairwise mutual information for every Euclidean Boltzmann probability
       matrix `P_{ij} ∝ exp(-σ ‖a_i - a_j‖₂)` (`a_1, ..., a_N ∈ ℝ^k`, `σ > 0`), proved via the
       elementary Gaussian kernel power series + 1D subordination integral (`integral_gaussian`).
    5. Bonus Proposition (Exact 3×2 Integer Separation Witness for Gramian Co-Clustering):
       Explicit strictly positive `3 × 2` feature matrix `A` where co-clustering strictly exceeds
       the global pairwise optimum (`I(V₁^T P V₂) > max_W I(W^T P W)`), certified with zero log
       approximations via the exact integer chain `2^120 < 5^5 * 7^14 * 17^17 < 3^54 * 5^15`.
-/
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic

open scoped BigOperators

namespace FORM21145

/-! ### 1. Core Definitions -/

/-- Row-stochastic clustering matrix `W ∈ M_{N × M}`. -/
def IsRowStochastic {N M : ℕ} (W : Fin N → Fin M → ℝ) : Prop :=
  (∀ i c, 0 ≤ W i c) ∧ (∀ i, ∑ c : Fin M, W i c = 1)

/-- Deterministic (hard) clustering matrix: row-stochastic with entries in `{0, 1}`. -/
def IsDeterministic {N M : ℕ} (V : Fin N → Fin M → ℝ) : Prop :=
  IsRowStochastic V ∧ ∀ i c, V i c = 0 ∨ V i c = 1

/-- Symmetric, entrywise-nonnegative, positive semidefinite (PSD) joint probability matrix. -/
structure IsSymmPSDProb {N : ℕ} (P : Fin N → Fin N → ℝ) : Prop where
  symm : ∀ i j, P i j = P j i
  nonneg : ∀ i j, 0 ≤ P i j
  sum_eq_one : ∑ i : Fin N, ∑ j : Fin N, P i j = 1
  psd : ∀ v : Fin N → ℝ, 0 ≤ ∑ i : Fin N, ∑ j : Fin N, v i * P i j * v j

/-- Induced joint distribution `Q = W₁^T P W₂` (pairwise when `W₁ = W₂`). -/
def inducedJoint {N M₁ M₂ : ℕ} (P : Fin N → Fin N → ℝ)
    (W₁ : Fin N → Fin M₁ → ℝ) (W₂ : Fin N → Fin M₂ → ℝ) : Fin M₁ → Fin M₂ → ℝ :=
  fun a b => ∑ i : Fin N, ∑ j : Fin N, W₁ i a * P i j * W₂ j b

/-- Row marginals of a joint distribution `Q`. -/
def rowMarg {M₁ M₂ : ℕ} (Q : Fin M₁ → Fin M₂ → ℝ) (a : Fin M₁) : ℝ :=
  ∑ b : Fin M₂, Q a b

/-- Column marginals of a joint distribution `Q`. -/
def colMarg {M₁ M₂ : ℕ} (Q : Fin M₁ → Fin M₂ → ℝ) (b : Fin M₂) : ℝ :=
  ∑ a : Fin M₁, Q a b

/-- Mutual information `I(Q) = ∑_{a,b} Q_{ab} log Q_{ab} - ∑_a q₁(a) log q₁(a) - ∑_b q₂(b) log q₂(b)`
    (natural logarithm, with `0 * log 0 = 0`). -/
noncomputable def mutualInfo {M₁ M₂ : ℕ} (Q : Fin M₁ → Fin M₂ → ℝ) : ℝ :=
  (∑ a : Fin M₁, ∑ b : Fin M₂, Q a b * Real.log (Q a b)) -
  (∑ a : Fin M₁, rowMarg Q a * Real.log (rowMarg Q a)) -
  (∑ b : Fin M₂, colMarg Q b * Real.log (colMarg Q b))

/-- Exact equivalence with the standard KL-divergence formula
    `∑_{a,b} Q_{ab} log (Q_{ab} / (q₁(a) q₂(b)))` on any nonnegative joint matrix `Q`. -/
lemma mutualInfo_eq_sum_log_div {M₁ M₂ : ℕ} (Q : Fin M₁ → Fin M₂ → ℝ)
    (hQ : ∀ a b, 0 ≤ Q a b) :
    mutualInfo Q =
      ∑ a : Fin M₁, ∑ b : Fin M₂, Q a b * Real.log (Q a b / (rowMarg Q a * colMarg Q b)) := by
  have hterm : ∀ a b, Q a b * Real.log (Q a b / (rowMarg Q a * colMarg Q b)) =
      Q a b * Real.log (Q a b) - Q a b * Real.log (rowMarg Q a) - Q a b * Real.log (colMarg Q b) := by
    intro a b
    by_cases h0 : Q a b = 0
    · simp [h0]
    · have hpos : 0 < Q a b := lt_of_le_of_ne (hQ a b) (Ne.symm h0)
      have hr : 0 < rowMarg Q a :=
        lt_of_lt_of_le hpos (Finset.single_le_sum (fun b' _ => hQ a b') (Finset.mem_univ b))
      have hc : 0 < colMarg Q b :=
        lt_of_lt_of_le hpos (Finset.single_le_sum (fun a' _ => hQ a' b) (Finset.mem_univ a))
      rw [Real.log_div hpos.ne' (mul_pos hr hc).ne', Real.log_mul hr.ne' hc.ne']
      ring
  simp_rw [hterm, Finset.sum_sub_distrib]
  unfold mutualInfo
  congr 1
  · congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_mul, rowMarg]
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← Finset.sum_mul, colMarg]

/-- Pairwise mutual information `I(W^T P W)`. -/
noncomputable def pairwiseMI {N M : ℕ} (P : Fin N → Fin N → ℝ) (W : Fin N → Fin M → ℝ) : ℝ :=
  mutualInfo (inducedJoint P W W)

/-- 2-cluster transfer matrix `Δ = δ (e_a - e_b)^T`. -/
def transferMatrix {N M : ℕ} (a b : Fin M) (δ : Fin N → ℝ) : Fin N → Fin M → ℝ :=
  fun i c => if c = a then δ i else if c = b then -δ i else 0

/-- Perturbed matrix `W + t Δ`. -/
def perturbMatrix {N M : ℕ} (W : Fin N → Fin M → ℝ) (a b : Fin M) (δ : Fin N → ℝ) (t : ℝ) :
    Fin N → Fin M → ℝ :=
  fun i c => W i c + t * transferMatrix a b δ i c

/-! ### 2. Elementary Analytic & Algebraic Core Lemmas -/

/-- **Elementary Logarithm Bound**: For all `r ≥ 1`, `2 (r - 1) / (r + 1) ≤ log r`. -/
lemma log_ge_rational {r : ℝ} (hr : 1 ≤ r) :
    2 * (r - 1) / (r + 1) ≤ Real.log r := by
  set h : ℝ → ℝ := fun x => Real.log x - 2 * (x - 1) / (x + 1)
  have hderiv : ∀ x ∈ Set.Ici (1 : ℝ), HasDerivAt h ((x - 1) ^ 2 / (x * (x + 1) ^ 2)) x := by
    intro x hx
    have hx0 : (0 : ℝ) < x := lt_of_lt_of_le zero_lt_one hx
    have hx1 : (0 : ℝ) < x + 1 := by linarith
    have h1 : HasDerivAt Real.log x⁻¹ x := Real.hasDerivAt_log hx0.ne'
    have h2 : HasDerivAt (fun t => 2 * (t - 1)) 2 x := by
      have := (hasDerivAt_id x).sub_const (1 : ℝ)
      simpa using this.const_mul (2 : ℝ)
    have h3 : HasDerivAt (fun t => t + 1) 1 x := (hasDerivAt_id x).add_const (1 : ℝ)
    have hq := h2.div h3 hx1.ne'
    have hsub := h1.sub hq
    convert hsub using 1
    field_simp [hx0.ne', hx1.ne']
    ring
  have hmono : MonotoneOn h (Set.Ici 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 1) ?_ ?_ ?_
    · exact fun x hx => (hderiv x hx).continuousAt.continuousWithinAt
    · exact fun x hx => (hderiv x (interior_subset hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      have hx' : (1 : ℝ) ≤ x := interior_subset hx
      rw [(hderiv x hx').deriv]
      have hx0 : 0 < x := by linarith
      positivity
  have h0 : h 1 ≤ h r := hmono (by simp) hr hr
  dsimp [h] at h0
  simp only [Real.log_one, sub_self, mul_zero, zero_div, sub_zero] at h0
  linarith

/-- **Titu's Lemma (Cauchy-Schwarz / Engel form)** over any `Finset`. -/
lemma titu_finset {ι : Type*} (s : Finset ι) (u v : ι → ℝ) (hv : ∀ i ∈ s, 0 < v i)
    (hs : s.Nonempty) :
    (∑ i ∈ s, u i) ^ 2 / (∑ i ∈ s, v i) ≤ ∑ i ∈ s, u i ^ 2 / v i := by
  have hsum_pos : 0 < ∑ i ∈ s, v i := Finset.sum_pos hv hs
  rw [div_le_iff₀ hsum_pos]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq s (fun i => u i / Real.sqrt (v i))
    (fun i => Real.sqrt (v i))
  have hlhs : ∑ i ∈ s, (u i / Real.sqrt (v i)) * Real.sqrt (v i) = ∑ i ∈ s, u i := by
    refine Finset.sum_congr rfl fun i hi => ?_
    have hpos : 0 < Real.sqrt (v i) := Real.sqrt_pos.mpr (hv i hi)
    exact div_mul_cancel₀ (u i) hpos.ne'
  have hrhs1 : ∑ i ∈ s, (u i / Real.sqrt (v i)) ^ 2 = ∑ i ∈ s, u i ^ 2 / v i := by
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [div_pow, Real.sq_sqrt (hv i hi).le]
  have hrhs2 : ∑ i ∈ s, Real.sqrt (v i) ^ 2 = ∑ i ∈ s, v i := by
    refine Finset.sum_congr rfl fun i hi => Real.sq_sqrt (hv i hi).le
  rw [hlhs, hrhs1, hrhs2] at hcs
  exact hcs

/-- **Step 5 Exact Rational Completing-the-Square Lemma**:
    For all `α, β, γ > 0` with `β^2 < α * γ` and all `x, y ∈ ℝ`, `Φ(α, β, γ, x, y) ≥ 0`. -/
lemma quad_form_nonneg {α β γ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (x y : ℝ) :
    0 ≤ 4 * (γ * x ^ 2 - 2 * β * x * y + α * y ^ 2) / (α * γ + β ^ 2) +
        4 * x ^ 2 / α + 2 * (y - x) ^ 2 / β + 4 * y ^ 2 / γ -
        2 * (x + y) ^ 2 * (1 / (α + β) + 1 / (β + γ)) := by
  set M11 : ℝ := 4 * γ / (α * γ + β ^ 2) + 4 / α + 2 / β - 2 * (1 / (α + β) + 1 / (β + γ))
  set M22 : ℝ := 4 * α / (α * γ + β ^ 2) + 4 / γ + 2 / β - 2 * (1 / (α + β) + 1 / (β + γ))
  set M12 : ℝ := -(4 * β / (α * γ + β ^ 2)) - 2 / β - 2 * (1 / (α + β) + 1 / (β + γ))
  have hαγβ : 0 < α * γ + β ^ 2 := by positivity
  have hαβ : 0 < α + β := by positivity
  have hβγ : 0 < β + γ := by positivity
  have hM11_eq : M11 =
      (4 * β ^ 5 + 4 * β ^ 4 * γ + 2 * α * β ^ 4 + 12 * α * β ^ 3 * γ +
       8 * α * β ^ 2 * γ ^ 2 + 8 * α ^ 2 * β ^ 2 * γ + 8 * α ^ 2 * β * γ ^ 2 +
       2 * α ^ 3 * γ ^ 2) /
      (α * β * (α * γ + β ^ 2) * (α + β) * (β + γ)) := by
    dsimp [M11]
    field_simp [hα.ne', hβ.ne', hαγβ.ne', hαβ.ne', hβγ.ne']
    ring
  have hM11_pos : 0 < M11 := by
    rw [hM11_eq]
    positivity
  have hdet_eq : M11 * M22 - M12 ^ 2 =
      8 * (α * γ - β ^ 2) ^ 2 * (2 * α * γ + α * β + β * γ + 2 * β ^ 2) /
      (α * γ * (α * γ + β ^ 2) ^ 2 * (α + β) * (β + γ)) := by
    dsimp [M11, M22, M12]
    field_simp [hα.ne', hβ.ne', hγ.ne', hαγβ.ne', hαβ.ne', hβγ.ne']
    ring
  have hdet_nonneg : 0 ≤ M11 * M22 - M12 ^ 2 := by
    rw [hdet_eq]
    positivity
  have hphi_eq :
      4 * (γ * x ^ 2 - 2 * β * x * y + α * y ^ 2) / (α * γ + β ^ 2) +
        4 * x ^ 2 / α + 2 * (y - x) ^ 2 / β + 4 * y ^ 2 / γ -
        2 * (x + y) ^ 2 * (1 / (α + β) + 1 / (β + γ)) =
      ((M11 * x + M12 * y) ^ 2 + (M11 * M22 - M12 ^ 2) * y ^ 2) / M11 := by
    have h1 : 4 * (γ * x ^ 2 - 2 * β * x * y + α * y ^ 2) / (α * γ + β ^ 2) +
        4 * x ^ 2 / α + 2 * (y - x) ^ 2 / β + 4 * y ^ 2 / γ -
        2 * (x + y) ^ 2 * (1 / (α + β) + 1 / (β + γ)) =
        M11 * x ^ 2 + 2 * M12 * x * y + M22 * y ^ 2 := by
      dsimp [M11, M22, M12]
      ring
    rw [h1]
    field_simp [hM11_pos.ne']
    ring
  rw [hphi_eq]
  positivity

/-! ### 3. Theorem 1: 2-Cluster Convexity for All Symmetric PSD Probability Matrices -/

/-- Bilinear form `⟪u, v⟫_P = ∑_{i,j} u_i P_{ij} v_j`. -/
def pInner {N : ℕ} (P : Fin N → Fin N → ℝ) (u v : Fin N → ℝ) : ℝ :=
  ∑ i : Fin N, ∑ j : Fin N, u i * P i j * v j

lemma pInner_symm {N : ℕ} {P : Fin N → Fin N → ℝ} (hS : ∀ i j, P i j = P j i)
    (u v : Fin N → ℝ) : pInner P u v = pInner P v u := by
  unfold pInner
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [hS j i]; ring

lemma pInner_add_left {N : ℕ} (P : Fin N → Fin N → ℝ) (u₁ u₂ v : Fin N → ℝ) :
    pInner P (fun i => u₁ i + u₂ i) v = pInner P u₁ v + pInner P u₂ v := by
  unfold pInner
  simp_rw [add_mul, Finset.sum_add_distrib]

lemma pInner_add_right {N : ℕ} (P : Fin N → Fin N → ℝ) (u v₁ v₂ : Fin N → ℝ) :
    pInner P u (fun i => v₁ i + v₂ i) = pInner P u v₁ + pInner P u v₂ := by
  unfold pInner
  simp_rw [mul_add, Finset.sum_add_distrib]

lemma pInner_smul_left {N : ℕ} (P : Fin N → Fin N → ℝ) (c : ℝ) (u v : Fin N → ℝ) :
    pInner P (fun i => c * u i) v = c * pInner P u v := by
  unfold pInner
  simp_rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

lemma pInner_smul_right {N : ℕ} (P : Fin N → Fin N → ℝ) (c : ℝ) (u v : Fin N → ℝ) :
    pInner P u (fun i => c * v i) = c * pInner P u v := by
  unfold pInner
  simp_rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

lemma pInner_sub_left {N : ℕ} (P : Fin N → Fin N → ℝ) (u₁ u₂ v : Fin N → ℝ) :
    pInner P (fun i => u₁ i - u₂ i) v = pInner P u₁ v - pInner P u₂ v := by
  unfold pInner
  simp_rw [sub_mul, Finset.sum_sub_distrib]

lemma pInner_sub_right {N : ℕ} (P : Fin N → Fin N → ℝ) (u v₁ v₂ : Fin N → ℝ) :
    pInner P u (fun i => v₁ i - v₂ i) = pInner P u v₁ - pInner P u v₂ := by
  unfold pInner
  simp_rw [mul_sub, Finset.sum_sub_distrib]

/-- Second derivative of `f(t) * log (f(t))` when `f(t) > 0` and `f` is quadratic
    `f(t) = c₀ + c₁ t + c₂ t^2`. -/
private lemma hasDerivAt_quad_mul_log {c₀ c₁ c₂ t : ℝ} (hpos : 0 < c₀ + c₁ * t + c₂ * t ^ 2) :
    HasDerivAt (fun s => (c₀ + c₁ * s + c₂ * s ^ 2) * Real.log (c₀ + c₁ * s + c₂ * s ^ 2))
      ((c₁ + 2 * c₂ * t) * (Real.log (c₀ + c₁ * t + c₂ * t ^ 2) + 1)) t := by
  set f : ℝ → ℝ := fun s => c₀ + c₁ * s + c₂ * s ^ 2
  have hf : HasDerivAt f (c₁ + 2 * c₂ * t) t := by
    have h1 : HasDerivAt (fun s => c₀ + c₁ * s) c₁ t := by
      simpa using ((hasDerivAt_id t).const_mul c₁).const_add c₀
    have h2 : HasDerivAt (fun s => c₂ * s ^ 2) (2 * c₂ * t) t := by
      have hsq : HasDerivAt (fun s : ℝ => s ^ 2) (2 * t) t := by
        simpa using hasDerivAt_pow 2 t
      convert hsq.const_mul c₂ using 1; ring
    exact h1.add h2
  have hlog : HasDerivAt (fun s => Real.log (f s)) ((c₁ + 2 * c₂ * t) / f t) t :=
    hf.log hpos.ne'
  have hmul := hf.mul hlog
  convert hmul using 1
  have hne : f t ≠ 0 := hpos.ne'
  field_simp [hne]
  ring

private lemma hasDerivAt_quad_deriv_mul_log {c₀ c₁ c₂ t : ℝ}
    (hpos : 0 < c₀ + c₁ * t + c₂ * t ^ 2) :
    HasDerivAt
      (fun s => (c₁ + 2 * c₂ * s) * (Real.log (c₀ + c₁ * s + c₂ * s ^ 2) + 1))
      (2 * c₂ * (Real.log (c₀ + c₁ * t + c₂ * t ^ 2) + 1) +
        (c₁ + 2 * c₂ * t) ^ 2 / (c₀ + c₁ * t + c₂ * t ^ 2)) t := by
  set f : ℝ → ℝ := fun s => c₀ + c₁ * s + c₂ * s ^ 2
  have hf : HasDerivAt f (c₁ + 2 * c₂ * t) t := by
    have h1 : HasDerivAt (fun s => c₀ + c₁ * s) c₁ t := by
      simpa using ((hasDerivAt_id t).const_mul c₁).const_add c₀
    have h2 : HasDerivAt (fun s => c₂ * s ^ 2) (2 * c₂ * t) t := by
      have hsq : HasDerivAt (fun s : ℝ => s ^ 2) (2 * t) t := by
        simpa using hasDerivAt_pow 2 t
      convert hsq.const_mul c₂ using 1; ring
    exact h1.add h2
  have hf' : HasDerivAt (fun s => c₁ + 2 * c₂ * s) (2 * c₂) t := by
    simpa using ((hasDerivAt_id t).const_mul (2 * c₂)).const_add c₁
  have hlog : HasDerivAt (fun s => Real.log (f s) + 1) ((c₁ + 2 * c₂ * t) / f t) t :=
    (hf.log hpos.ne').add_const 1
  have hmul := hf'.mul hlog
  convert hmul using 1
  ring

/-- Core nonnegativity of the exact second derivative `g''(0) ≥ 0` in the strictly positive-definite,
    strictly positive interior case (Steps 2–5). -/
lemma second_deriv_nonneg_strict {N M : ℕ}
    (P : Fin N → Fin N → ℝ) (W : Fin N → Fin M → ℝ)
    (a b : Fin M) (hab : a ≠ b) (δ : Fin N → ℝ)
    (hPsymm : ∀ i j, P i j = P j i)
    (hPpd : ∀ v : Fin N → ℝ, (∃ i, v i ≠ 0) → 0 < pInner P v v)
    (hPpos : ∀ i j, 0 < P i j)
    (hW : IsRowStochastic W)
    (hWpos : ∀ i c, 0 < W i c)
    (hN : 0 < N) :
    let w : Fin M → Fin N → ℝ := fun c i => W i c
    let α := pInner P (w a) (w a)
    let β := pInner P (w a) (w b)
    let γ := pInner P (w b) (w b)
    let d := pInner P δ δ
    let x := pInner P (w a) δ
    let y := pInner P (w b) δ
    let S : Finset (Fin M) := Finset.univ.filter (fun k => k ≠ a ∧ k ≠ b)
    let z := ∑ k ∈ S, pInner P (w k) δ
    let qa := rowMarg (inducedJoint P W W) a
    let qb := rowMarg (inducedJoint P W W) b
    0 ≤ 2 * d * Real.log (α * γ / β ^ 2) +
        4 * x ^ 2 / α + 2 * (y - x) ^ 2 / β + 4 * y ^ 2 / γ +
        2 * (∑ k ∈ S, (pInner P (w k) δ ^ 2 / pInner P (w a) (w k) +
                       pInner P (w k) δ ^ 2 / pInner P (w b) (w k))) -
        2 * (x + y + z) ^ 2 * (1 / qa + 1 / qb) := by
  intro w α β γ d x y S z qa qb
  haveI : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  have hp_pos : ∀ c₁ c₂ : Fin M, 0 < pInner P (w c₁) (w c₂) := by
    intro c₁ c₂
    unfold pInner
    refine Finset.sum_pos (fun i _ => Finset.sum_pos (fun j _ => ?_) Finset.univ_nonempty)
      Finset.univ_nonempty
    exact mul_pos (mul_pos (hWpos i c₁) (hPpos i j)) (hWpos j c₂)
  have hα : 0 < α := hp_pos a a
  have hβ : 0 < β := hp_pos a b
  have hγ : 0 < γ := hp_pos b b
  -- Step 3: Titu's Lemma reducing all M ≥ 2 to M = 2
  have hqa_eq : qa = (α + β) + ∑ k ∈ S, pInner P (w a) (w k) := by
    have h1 : qa = ∑ c : Fin M, pInner P (w a) (w c) := rfl
    rw [h1]
    have hsplit : (Finset.univ : Finset (Fin M)) = insert a (insert b S) := by
      ext k; simp [S]; tauto
    rw [hsplit, Finset.sum_insert, Finset.sum_insert]
    · ring
    · simp [S]
    · simp [S, hab]
  have hqb_eq : qb = (β + γ) + ∑ k ∈ S, pInner P (w b) (w k) := by
    have h1 : qb = ∑ c : Fin M, pInner P (w b) (w c) := rfl
    rw [h1]
    have hsplit : (Finset.univ : Finset (Fin M)) = insert a (insert b S) := by
      ext k; simp [S]; tauto
    rw [hsplit, Finset.sum_insert, Finset.sum_insert, pInner_symm hPsymm (w b) (w a)]
    · ring
    · simp [S]
    · simp [S, hab]
  have htitu_a : (x + y + z) ^ 2 / qa ≤
      (x + y) ^ 2 / (α + β) + ∑ k ∈ S, pInner P (w k) δ ^ 2 / pInner P (w a) (w k) := by
    set T : Finset (Option (Fin M)) := insert none (S.image some)
    set u : Option (Fin M) → ℝ := fun o => match o with
      | none => x + y
      | some k => pInner P (w k) δ
    set v : Option (Fin M) → ℝ := fun o => match o with
      | none => α + β
      | some k => pInner P (w a) (w k)
    have hnone : none ∉ S.image some := by simp
    have hv_pos : ∀ o ∈ T, 0 < v o := by
      intro o ho
      simp only [T, Finset.mem_insert, Finset.mem_image] at ho
      rcases ho with rfl | ⟨k, _, rfl⟩
      · exact add_pos hα hβ
      · exact hp_pos a k
    have hcs := titu_finset T u v hv_pos ⟨none, Finset.mem_insert_self _ _⟩
    have hsu : ∑ o ∈ T, u o = x + y + z := by
      rw [show T = insert none (S.image some) from rfl, Finset.sum_insert hnone,
          Finset.sum_image (fun _ _ _ _ h => Option.some.inj h)]
    have hsv : ∑ o ∈ T, v o = qa := by
      rw [show T = insert none (S.image some) from rfl, Finset.sum_insert hnone,
          Finset.sum_image (fun _ _ _ _ h => Option.some.inj h), hqa_eq]
    have hsq : ∑ o ∈ T, u o ^ 2 / v o =
        (x + y) ^ 2 / (α + β) + ∑ k ∈ S, pInner P (w k) δ ^ 2 / pInner P (w a) (w k) := by
      rw [show T = insert none (S.image some) from rfl, Finset.sum_insert hnone,
          Finset.sum_image (fun _ _ _ _ h => Option.some.inj h)]
    rw [hsu, hsv, hsq] at hcs
    exact hcs
  have htitu_b : (x + y + z) ^ 2 / qb ≤
      (x + y) ^ 2 / (β + γ) + ∑ k ∈ S, pInner P (w k) δ ^ 2 / pInner P (w b) (w k) := by
    set T : Finset (Option (Fin M)) := insert none (S.image some)
    set u : Option (Fin M) → ℝ := fun o => match o with
      | none => x + y
      | some k => pInner P (w k) δ
    set v : Option (Fin M) → ℝ := fun o => match o with
      | none => β + γ
      | some k => pInner P (w b) (w k)
    have hnone : none ∉ S.image some := by simp
    have hv_pos : ∀ o ∈ T, 0 < v o := by
      intro o ho
      simp only [T, Finset.mem_insert, Finset.mem_image] at ho
      rcases ho with rfl | ⟨k, _, rfl⟩
      · exact add_pos hβ hγ
      · exact hp_pos b k
    have hcs := titu_finset T u v hv_pos ⟨none, Finset.mem_insert_self _ _⟩
    have hsu : ∑ o ∈ T, u o = x + y + z := by
      rw [show T = insert none (S.image some) from rfl, Finset.sum_insert hnone,
          Finset.sum_image (fun _ _ _ _ h => Option.some.inj h)]
    have hsv : ∑ o ∈ T, v o = qb := by
      rw [show T = insert none (S.image some) from rfl, Finset.sum_insert hnone,
          Finset.sum_image (fun _ _ _ _ h => Option.some.inj h), hqb_eq]
    have hsq : ∑ o ∈ T, u o ^ 2 / v o =
        (x + y) ^ 2 / (β + γ) + ∑ k ∈ S, pInner P (w k) δ ^ 2 / pInner P (w b) (w k) := by
      rw [show T = insert none (S.image some) from rfl, Finset.sum_insert hnone,
          Finset.sum_image (fun _ _ _ _ h => Option.some.inj h)]
    rw [hsu, hsv, hsq] at hcs
    exact hcs
  have hM2_reduce :
      2 * d * Real.log (α * γ / β ^ 2) +
        4 * x ^ 2 / α + 2 * (y - x) ^ 2 / β + 4 * y ^ 2 / γ -
        2 * (x + y) ^ 2 * (1 / (α + β) + 1 / (β + γ)) ≤
      2 * d * Real.log (α * γ / β ^ 2) +
        4 * x ^ 2 / α + 2 * (y - x) ^ 2 / β + 4 * y ^ 2 / γ +
        2 * (∑ k ∈ S, (pInner P (w k) δ ^ 2 / pInner P (w a) (w k) +
                       pInner P (w k) δ ^ 2 / pInner P (w b) (w k))) -
        2 * (x + y + z) ^ 2 * (1 / qa + 1 / qb) := by
    rw [Finset.sum_add_distrib]
    have ha' : (x + y + z) ^ 2 * (1 / qa) = (x + y + z) ^ 2 / qa := by ring
    have hb' : (x + y + z) ^ 2 * (1 / qb) = (x + y + z) ^ 2 / qb := by ring
    have hxa : (x + y) ^ 2 * (1 / (α + β)) = (x + y) ^ 2 / (α + β) := by ring
    have hxb : (x + y) ^ 2 * (1 / (β + γ)) = (x + y) ^ 2 / (β + γ) := by ring
    linarith
  refine le_trans ?_ hM2_reduce
  -- Step 4: Cauchy-Schwarz on (w a, w b) under P-inner product
  have hPnonneg : ∀ v : Fin N → ℝ, 0 ≤ pInner P v v := by
    intro v
    by_cases hv : ∃ i, v i ≠ 0
    · exact (hPpd v hv).le
    · push Not at hv
      have h0 : pInner P v v = 0 := by
        unfold pInner
        refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
        simp [hv i]
      rw [h0]
  have hcomb : ∀ s t : ℝ,
      pInner P (fun i => s * w a i + t * w b i) (fun i => s * w a i + t * w b i) =
      s ^ 2 * α + 2 * s * t * β + t ^ 2 * γ := by
    intro s t
    rw [pInner_add_left, pInner_add_right, pInner_add_right,
        pInner_smul_left, pInner_smul_right, pInner_smul_left, pInner_smul_right,
        pInner_smul_left, pInner_smul_right, pInner_smul_left, pInner_smul_right,
        pInner_symm hPsymm (w b) (w a)]
    dsimp [α, β, γ]
    ring
  have hdet_ge : 0 ≤ α * γ - β ^ 2 := by
    have h0 := hPnonneg (fun i => γ * w a i + (-β) * w b i)
    rw [hcomb] at h0
    have hfac : γ ^ 2 * α + 2 * γ * (-β) * β + (-β) ^ 2 * γ = γ * (α * γ - β ^ 2) := by ring
    rw [hfac] at h0
    nlinarith
  rcases eq_or_lt_of_le hdet_ge with hdet0 | hdet_pos
  · -- Case 4a: α * γ = β ^ 2 => γ * w a = β * w b
    have hdiff_zero : ∀ i, γ * w a i + (-β) * w b i = 0 := by
      by_contra hne
      push Not at hne
      have hpos := hPpd (fun i => γ * w a i + (-β) * w b i) hne
      rw [hcomb] at hpos
      have hfac : γ ^ 2 * α + 2 * γ * (-β) * β + (-β) ^ 2 * γ = γ * (α * γ - β ^ 2) := by ring
      rw [hfac, ← hdet0, mul_zero] at hpos
      exact lt_irrefl 0 hpos
    have hwa_eq : ∀ i, w a i = (β / γ) * w b i := by
      intro i
      have hi := hdiff_zero i
      field_simp [hγ.ne']
      linarith
    have hx_eq : x = (β / γ) * y := by
      dsimp [x, y]
      have : w a = fun i => (β / γ) * w b i := funext hwa_eq
      rw [this, pInner_smul_left]
    have hα_eq : α = β ^ 2 / γ := by
      field_simp [hγ.ne']
      linarith
    have hlog1 : Real.log (α * γ / β ^ 2) = 0 := by
      have : α * γ / β ^ 2 = 1 := by
        rw [hα_eq]
        field_simp [hγ.ne', hβ.ne']
      rw [this, Real.log_one]
    rw [hlog1, mul_zero, zero_add, hx_eq, hα_eq]
    have hβγ : 0 < β + γ := by positivity
    have hαβ' : 0 < β ^ 2 / γ + β := by positivity
    have hzero : 4 * (β / γ * y) ^ 2 / (β ^ 2 / γ) +
        2 * (y - β / γ * y) ^ 2 / β + 4 * y ^ 2 / γ -
        2 * (β / γ * y + y) ^ 2 * (1 / (β ^ 2 / γ + β) + 1 / (β + γ)) = 0 := by
      field_simp [hβ.ne', hγ.ne', hβγ.ne', hαβ'.ne']
      ring
    linarith
  · -- Case 4b: α * γ > β ^ 2 => projection inequality + log r ≥ 2(r-1)/(r+1) + Step 5
    set Δ0 := α * γ - β ^ 2
    set s := (γ * x - β * y) / Δ0
    set t := (α * y - β * x) / Δ0
    have hproj0 := hPnonneg (fun i => δ i - (s * w a i + t * w b i))
    have hproj_exp : pInner P (fun i => δ i - (s * w a i + t * w b i))
        (fun i => δ i - (s * w a i + t * w b i)) =
        d - 2 * (s * x + t * y) + (s ^ 2 * α + 2 * s * t * β + t ^ 2 * γ) := by
      rw [pInner_sub_left, pInner_sub_right, pInner_sub_right, hcomb,
          pInner_add_right, pInner_smul_right, pInner_smul_right,
          pInner_add_left, pInner_smul_left, pInner_smul_left,
          pInner_symm hPsymm δ (w a), pInner_symm hPsymm δ (w b)]
      dsimp [d, x, y]
      ring
    rw [hproj_exp] at hproj0
    have hd_lb : (γ * x ^ 2 - 2 * β * x * y + α * y ^ 2) / Δ0 ≤ d := by
      have hid : -2 * (s * x + t * y) + (s ^ 2 * α + 2 * s * t * β + t ^ 2 * γ) =
          -((γ * x ^ 2 - 2 * β * x * y + α * y ^ 2) / Δ0) := by
        dsimp [s, t]
        have hΔ0_ne : Δ0 ≠ 0 := hdet_pos.ne'
        field_simp [hΔ0_ne]
        dsimp [Δ0]
        ring
      linarith
    have hquad_nonneg : 0 ≤ (γ * x ^ 2 - 2 * β * x * y + α * y ^ 2) / Δ0 := by
      have hnum : γ * (γ * x ^ 2 - 2 * β * x * y + α * y ^ 2) =
          (γ * x - β * y) ^ 2 + Δ0 * y ^ 2 := by dsimp [Δ0]; ring
      have hnum_nonneg : 0 ≤ γ * x ^ 2 - 2 * β * x * y + α * y ^ 2 := by
        have h1 : 0 ≤ (γ * x - β * y) ^ 2 + Δ0 * y ^ 2 := by positivity
        nlinarith
      exact div_nonneg hnum_nonneg hdet_pos.le
    have hr1 : 1 ≤ α * γ / β ^ 2 := by
      rw [one_le_div (sq_pos_of_pos hβ)]
      linarith
    have hlog_lb : 2 * Δ0 / (α * γ + β ^ 2) ≤ Real.log (α * γ / β ^ 2) := by
      have h := log_ge_rational hr1
      have heq : 2 * (α * γ / β ^ 2 - 1) / (α * γ / β ^ 2 + 1) = 2 * Δ0 / (α * γ + β ^ 2) := by
        dsimp [Δ0]
        have hden : 0 < α * γ + β ^ 2 := by positivity
        field_simp [hβ.ne', hden.ne']
      rwa [heq] at h
    have hlog_nonneg : 0 ≤ 2 * Δ0 / (α * γ + β ^ 2) := by positivity
    have hprod : 4 * (γ * x ^ 2 - 2 * β * x * y + α * y ^ 2) / (α * γ + β ^ 2) ≤
        2 * d * Real.log (α * γ / β ^ 2) := by
      have hm := mul_le_mul hd_lb hlog_lb hlog_nonneg (le_trans hquad_nonneg hd_lb)
      have hlhs : (γ * x ^ 2 - 2 * β * x * y + α * y ^ 2) / Δ0 * (2 * Δ0 / (α * γ + β ^ 2)) =
          2 * (γ * x ^ 2 - 2 * β * x * y + α * y ^ 2) / (α * γ + β ^ 2) := by
        have hden : 0 < α * γ + β ^ 2 := by positivity
        field_simp [hdet_pos.ne', hden.ne']
      have h4 : 4 * (γ * x ^ 2 - 2 * β * x * y + α * y ^ 2) / (α * γ + β ^ 2) =
          2 * (2 * (γ * x ^ 2 - 2 * β * x * y + α * y ^ 2) / (α * γ + β ^ 2)) := by ring
      linarith
    have hstep5 := quad_form_nonneg hα hβ hγ x y
    linarith

/-- **Theorem 1 (Interior Strict Case)**: For strictly PD & entrywise-positive `P` and
    strictly positive `W + t Δ` on a convex set `J`, `t ↦ I((W + t Δ)^T P (W + t Δ))` is convex. -/
lemma two_cluster_convex_strict {N M : ℕ}
    (P : Fin N → Fin N → ℝ) (W : Fin N → Fin M → ℝ)
    (a b : Fin M) (hab : a ≠ b) (δ : Fin N → ℝ)
    (hPsymm : ∀ i j, P i j = P j i)
    (hPpd : ∀ v : Fin N → ℝ, (∃ i, v i ≠ 0) → 0 < pInner P v v)
    (hPpos : ∀ i j, 0 < P i j)
    (hW : IsRowStochastic W)
    (hN : 0 < N)
    {J : Set ℝ} (hJ : Convex ℝ J)
    (hJpos : ∀ t ∈ J, ∀ i c, 0 < perturbMatrix W a b δ t i c) :
    ConvexOn ℝ J (fun t => pairwiseMI P (perturbMatrix W a b δ t)) := by
  haveI : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  set g : ℝ → ℝ := fun t => pairwiseMI P (perturbMatrix W a b δ t)
  -- Express every entry Q_{cd}(t) and marginal q_c(t) as a quadratic in t
  set w : Fin M → Fin N → ℝ := fun c i => W i c
  set dvec : Fin M → Fin N → ℝ := fun c i => transferMatrix a b δ i c
  have hQ_eq : ∀ c d t,
      inducedJoint P (perturbMatrix W a b δ t) (perturbMatrix W a b δ t) c d =
      pInner P (w c) (w d) +
        (pInner P (w c) (dvec d) + pInner P (dvec c) (w d)) * t +
        pInner P (dvec c) (dvec d) * t ^ 2 := by
    intro c d t
    unfold inducedJoint perturbMatrix pInner
    have : ∀ i j, (W i c + t * transferMatrix a b δ i c) * P i j *
        (W j d + t * transferMatrix a b δ j d) =
        W i c * P i j * W j d +
        (W i c * P i j * transferMatrix a b δ j d + transferMatrix a b δ i c * P i j * W j d) * t +
        (transferMatrix a b δ i c * P i j * transferMatrix a b δ j d) * t ^ 2 := by
      intro i j; ring
    simp_rw [this, Finset.sum_add_distrib, ← Finset.sum_mul]
    simp only [Finset.sum_add_distrib]
    rfl
  have hQ_pos : ∀ t ∈ J, ∀ c d,
      0 < inducedJoint P (perturbMatrix W a b δ t) (perturbMatrix W a b δ t) c d := by
    intro t ht c d
    unfold inducedJoint
    refine Finset.sum_pos (fun i _ => Finset.sum_pos (fun j _ => ?_) Finset.univ_nonempty)
      Finset.univ_nonempty
    exact mul_pos (mul_pos (hJpos t ht i c) (hPpos i j)) (hJpos t ht j d)
  have hrow_eq_col : ∀ t c,
      colMarg (inducedJoint P (perturbMatrix W a b δ t) (perturbMatrix W a b δ t)) c =
      rowMarg (inducedJoint P (perturbMatrix W a b δ t) (perturbMatrix W a b δ t)) c := by
    intro t c
    unfold colMarg rowMarg inducedJoint
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hPsymm j i]; ring
  have hsum_dvec : ∀ i, ∑ c : Fin M, dvec c i = 0 := by
    intro i
    set S : Finset (Fin M) := Finset.univ.filter (fun k => k ≠ a ∧ k ≠ b)
    have hsplit : (Finset.univ : Finset (Fin M)) = insert a (insert b S) := by
      ext k; simp [S]; tauto
    rw [hsplit, Finset.sum_insert, Finset.sum_insert]
    · have hS0 : ∑ k ∈ S, dvec k i = 0 := by
        refine Finset.sum_eq_zero fun k hk => ?_
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hk
        simp [dvec, transferMatrix, hk.1, hk.2]
      rw [hS0]
      simp [dvec, transferMatrix, hab.symm]
    · simp [S]
    · simp [S, hab]
  have hsum_w : ∀ i, ∑ c : Fin M, w c i = 1 := fun i => hW.2 i
  have hmarg_eq : ∀ c t,
      rowMarg (inducedJoint P (perturbMatrix W a b δ t) (perturbMatrix W a b δ t)) c =
      pInner P (w c) (fun _ => 1) + pInner P (dvec c) (fun _ => 1) * t + 0 * t ^ 2 := by
    intro c t
    unfold rowMarg
    simp_rw [hQ_eq c _ t]
    simp only [Finset.sum_add_distrib, ← Finset.sum_mul, zero_mul, add_zero]
    have h1 : ∑ d : Fin M, pInner P (w c) (w d) = pInner P (w c) (fun _ => 1) := by
      unfold pInner
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.mul_sum, hsum_w j, mul_one]
    have h2 : ∑ d : Fin M, pInner P (w c) (dvec d) = 0 := by
      unfold pInner
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [← Finset.mul_sum, hsum_dvec j, mul_zero]
    have h3 : ∑ d : Fin M, pInner P (dvec c) (w d) = pInner P (dvec c) (fun _ => 1) := by
      unfold pInner
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.mul_sum, hsum_w j, mul_one]
    have h4 : ∑ d : Fin M, pInner P (dvec c) (dvec d) = 0 := by
      unfold pInner
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [← Finset.mul_sum, hsum_dvec j, mul_zero]
    rw [h1, h2, zero_add, h3, h4, zero_mul, add_zero]
  have hmarg_pos : ∀ t ∈ J, ∀ c,
      0 < rowMarg (inducedJoint P (perturbMatrix W a b δ t) (perturbMatrix W a b δ t)) c := by
    intro t ht c
    unfold rowMarg
    haveI : Nonempty (Fin M) := ⟨a⟩
    exact Finset.sum_pos (fun d _ => hQ_pos t ht c d) Finset.univ_nonempty
  -- First and second derivative functions on J
  set g1 : ℝ → ℝ := fun t =>
    (∑ c : Fin M, ∑ d : Fin M,
      ((pInner P (w c) (dvec d) + pInner P (dvec c) (w d)) + 2 * pInner P (dvec c) (dvec d) * t) *
      (Real.log (inducedJoint P (perturbMatrix W a b δ t) (perturbMatrix W a b δ t) c d) + 1)) -
    2 * ∑ c : Fin M,
      pInner P (dvec c) (fun _ => 1) *
      (Real.log (rowMarg (inducedJoint P (perturbMatrix W a b δ t) (perturbMatrix W a b δ t)) c) + 1)
  have hg_hasDeriv : ∀ t ∈ J, HasDerivAt g (g1 t) t := by
    intro t ht
    have hg_eq : g = fun s =>
        (∑ c : Fin M, ∑ d : Fin M,
          inducedJoint P (perturbMatrix W a b δ s) (perturbMatrix W a b δ s) c d *
            Real.log (inducedJoint P (perturbMatrix W a b δ s) (perturbMatrix W a b δ s) c d)) -
        2 * ∑ c : Fin M,
          rowMarg (inducedJoint P (perturbMatrix W a b δ s) (perturbMatrix W a b δ s)) c *
            Real.log (rowMarg (inducedJoint P (perturbMatrix W a b δ s) (perturbMatrix W a b δ s)) c) := by
      funext s
      simp only [g, pairwiseMI, mutualInfo, hrow_eq_col s]
      ring
    rw [hg_eq]
    have h1 : HasDerivAt
        (fun s => ∑ c : Fin M, ∑ d : Fin M,
          inducedJoint P (perturbMatrix W a b δ s) (perturbMatrix W a b δ s) c d *
            Real.log (inducedJoint P (perturbMatrix W a b δ s) (perturbMatrix W a b δ s) c d))
        (∑ c : Fin M, ∑ d : Fin M,
          ((pInner P (w c) (dvec d) + pInner P (dvec c) (w d)) + 2 * pInner P (dvec c) (dvec d) * t) *
          (Real.log (inducedJoint P (perturbMatrix W a b δ t) (perturbMatrix W a b δ t) c d) + 1)) t := by
      refine HasDerivAt.fun_sum fun c _ => HasDerivAt.fun_sum fun d _ => ?_
      have hpos := hQ_pos t ht c d
      rw [hQ_eq c d t] at hpos
      have hd := hasDerivAt_quad_mul_log hpos
      simpa only [← hQ_eq c d] using hd
    have h2 : HasDerivAt
        (fun s => ∑ c : Fin M,
          rowMarg (inducedJoint P (perturbMatrix W a b δ s) (perturbMatrix W a b δ s)) c *
            Real.log (rowMarg (inducedJoint P (perturbMatrix W a b δ s) (perturbMatrix W a b δ s)) c))
        (∑ c : Fin M,
          pInner P (dvec c) (fun _ => 1) *
          (Real.log (rowMarg (inducedJoint P (perturbMatrix W a b δ t) (perturbMatrix W a b δ t)) c) + 1)) t := by
      refine HasDerivAt.fun_sum fun c _ => ?_
      have hpos := hmarg_pos t ht c
      rw [hmarg_eq c t] at hpos
      have hd := hasDerivAt_quad_mul_log hpos
      convert hd using 1
      · funext s; rw [hmarg_eq c s]
      · rw [hmarg_eq c t]; ring
    exact h1.sub (h2.const_mul 2)
  set g2 : ℝ → ℝ := fun t =>
    (∑ c : Fin M, ∑ d : Fin M,
      (2 * pInner P (dvec c) (dvec d) *
        (Real.log (inducedJoint P (perturbMatrix W a b δ t) (perturbMatrix W a b δ t) c d) + 1) +
      ((pInner P (w c) (dvec d) + pInner P (dvec c) (w d)) + 2 * pInner P (dvec c) (dvec d) * t) ^ 2 /
        inducedJoint P (perturbMatrix W a b δ t) (perturbMatrix W a b δ t) c d)) -
    2 * ∑ c : Fin M,
      pInner P (dvec c) (fun _ => 1) ^ 2 /
        rowMarg (inducedJoint P (perturbMatrix W a b δ t) (perturbMatrix W a b δ t)) c
  have hg1_hasDeriv : ∀ t ∈ J, HasDerivAt g1 (g2 t) t := by
    intro t ht
    have h1 : HasDerivAt
        (fun s => ∑ c : Fin M, ∑ d : Fin M,
          ((pInner P (w c) (dvec d) + pInner P (dvec c) (w d)) + 2 * pInner P (dvec c) (dvec d) * s) *
          (Real.log (inducedJoint P (perturbMatrix W a b δ s) (perturbMatrix W a b δ s) c d) + 1))
        (∑ c : Fin M, ∑ d : Fin M,
          (2 * pInner P (dvec c) (dvec d) *
            (Real.log (inducedJoint P (perturbMatrix W a b δ t) (perturbMatrix W a b δ t) c d) + 1) +
          ((pInner P (w c) (dvec d) + pInner P (dvec c) (w d)) + 2 * pInner P (dvec c) (dvec d) * t) ^ 2 /
            inducedJoint P (perturbMatrix W a b δ t) (perturbMatrix W a b δ t) c d)) t := by
      refine HasDerivAt.fun_sum fun c _ => HasDerivAt.fun_sum fun d _ => ?_
      have hpos := hQ_pos t ht c d
      rw [hQ_eq c d t] at hpos
      have hd := hasDerivAt_quad_deriv_mul_log hpos
      simpa only [← hQ_eq c d] using hd
    have h2 : HasDerivAt
        (fun s => ∑ c : Fin M,
          pInner P (dvec c) (fun _ => 1) *
          (Real.log (rowMarg (inducedJoint P (perturbMatrix W a b δ s) (perturbMatrix W a b δ s)) c) + 1))
        (∑ c : Fin M,
          pInner P (dvec c) (fun _ => 1) ^ 2 /
            rowMarg (inducedJoint P (perturbMatrix W a b δ t) (perturbMatrix W a b δ t)) c) t := by
      refine HasDerivAt.fun_sum fun c _ => ?_
      have hpos := hmarg_pos t ht c
      rw [hmarg_eq c t] at hpos
      have hd := hasDerivAt_quad_deriv_mul_log hpos
      convert hd using 1
      · funext s; rw [hmarg_eq c s]; ring
      · rw [hmarg_eq c t]; ring
    exact h1.sub (h2.const_mul 2)
  -- Show g2 t ≥ 0 for every t ∈ J by shifting W ↦ W_t := perturbMatrix W a b δ t
  have hg2_nonneg : ∀ t ∈ J, 0 ≤ g2 t := by
    intro t ht
    set Wt := perturbMatrix W a b δ t
    have hWt_stoch : IsRowStochastic Wt := by
      refine ⟨fun i c => (hJpos t ht i c).le, fun i => ?_⟩
      simp only [Wt, perturbMatrix, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [hW.2 i, hsum_dvec i, mul_zero, add_zero]
    have hcore := second_deriv_nonneg_strict P Wt a b hab δ hPsymm hPpd hPpos hWt_stoch
      (hJpos t ht) hN
    -- Identify g2 t with the exact expression in second_deriv_nonneg_strict
    set wt : Fin M → Fin N → ℝ := fun c i => Wt i c
    set S : Finset (Fin M) := Finset.univ.filter (fun k => k ≠ a ∧ k ≠ b)
    have hwt_eq : ∀ c i, wt c i = w c i + t * dvec c i := fun _ _ => rfl
    have hderiv_at_t : ∀ c d,
        (pInner P (w c) (dvec d) + pInner P (dvec c) (w d)) + 2 * pInner P (dvec c) (dvec d) * t =
        pInner P (wt c) (dvec d) + pInner P (dvec c) (wt d) := by
      intro c d
      have h1 : pInner P (wt c) (dvec d) = pInner P (w c) (dvec d) + t * pInner P (dvec c) (dvec d) := by
        show pInner P (fun i => w c i + t * dvec c i) (dvec d) = _
        rw [pInner_add_left, pInner_smul_left]
      have h2 : pInner P (dvec c) (wt d) = pInner P (dvec c) (w d) + t * pInner P (dvec c) (dvec d) := by
        show pInner P (dvec c) (fun i => w d i + t * dvec d i) = _
        rw [pInner_add_right, pInner_smul_right]
      linarith
    have hsplit : (Finset.univ : Finset (Fin M)) = insert a (insert b S) := by
      ext k; simp [S]; tauto
    have haS : a ∉ insert b S := by simp [S, hab]
    have hbS : b ∉ S := by simp [S]
    have hdvec_a : dvec a = δ := by funext i; simp [dvec, transferMatrix]
    have hdvec_b : dvec b = fun i => -δ i := by funext i; simp [dvec, transferMatrix, hab.symm]
    have hdvec_S : ∀ k ∈ S, dvec k = fun _ => 0 := by
      intro k hk
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hk
      funext i; simp [dvec, transferMatrix, hk.1, hk.2]
    have hp_zero_l : ∀ v, pInner P (fun _ => 0) v = 0 := by
      intro v; unfold pInner; simp
    have hp_zero_r : ∀ u, pInner P u (fun _ => 0) = 0 := by
      intro u; unfold pInner; simp
    have hp_neg_l : ∀ u v, pInner P (fun i => -u i) v = -pInner P u v := by
      intro u v
      have := pInner_smul_left P (-1) u v
      simpa using this
    have hp_neg_r : ∀ u v, pInner P u (fun i => -v i) = -pInner P u v := by
      intro u v
      have := pInner_smul_right P (-1) u v
      simpa using this
    have hQ_wt : ∀ c d, inducedJoint P Wt Wt c d = pInner P (wt c) (wt d) := fun _ _ => rfl
    -- Rewrite g2 t cleanly by expanding both sums over insert a (insert b S)
    have hsum1 :
        (∑ c : Fin M, ∑ d : Fin M,
          (2 * pInner P (dvec c) (dvec d) *
            (Real.log (inducedJoint P Wt Wt c d) + 1) +
          (pInner P (wt c) (dvec d) + pInner P (dvec c) (wt d)) ^ 2 /
            inducedJoint P Wt Wt c d)) =
        2 * pInner P δ δ * Real.log (pInner P (wt a) (wt a) * pInner P (wt b) (wt b) /
          pInner P (wt a) (wt b) ^ 2) +
        4 * pInner P (wt a) δ ^ 2 / pInner P (wt a) (wt a) +
        2 * (pInner P (wt b) δ - pInner P (wt a) δ) ^ 2 / pInner P (wt a) (wt b) +
        4 * pInner P (wt b) δ ^ 2 / pInner P (wt b) (wt b) +
        2 * (∑ k ∈ S, (pInner P (wt k) δ ^ 2 / pInner P (wt a) (wt k) +
                       pInner P (wt k) δ ^ 2 / pInner P (wt b) (wt k))) := by
      have hαp : 0 < pInner P (wt a) (wt a) := hQ_pos t ht a a
      have hβp : 0 < pInner P (wt a) (wt b) := hQ_pos t ht a b
      have hγp : 0 < pInner P (wt b) (wt b) := hQ_pos t ht b b
      have hlog_comb :
          2 * pInner P δ δ * (Real.log (pInner P (wt a) (wt a)) + 1) +
          2 * pInner P δ δ * (Real.log (pInner P (wt b) (wt b)) + 1) +
          2 * (-pInner P δ δ) * (Real.log (pInner P (wt a) (wt b)) + 1) +
          2 * (-pInner P δ δ) * (Real.log (pInner P (wt a) (wt b)) + 1) =
          2 * pInner P δ δ * Real.log (pInner P (wt a) (wt a) * pInner P (wt b) (wt b) /
            pInner P (wt a) (wt b) ^ 2) := by
        rw [Real.log_div (mul_pos hαp hγp).ne' (sq_pos_of_pos hβp).ne',
            Real.log_mul hαp.ne' hγp.ne', Real.log_pow]
        push_cast; ring
      -- Split outer and inner sums over {a, b} ∪ S
      have hrow_a : ∑ d : Fin M,
          (2 * pInner P (dvec a) (dvec d) * (Real.log (pInner P (wt a) (wt d)) + 1) +
           (pInner P (wt a) (dvec d) + pInner P (dvec a) (wt d)) ^ 2 / pInner P (wt a) (wt d)) =
          (2 * pInner P δ δ * (Real.log (pInner P (wt a) (wt a)) + 1) +
           4 * pInner P (wt a) δ ^ 2 / pInner P (wt a) (wt a)) +
          (2 * (-pInner P δ δ) * (Real.log (pInner P (wt a) (wt b)) + 1) +
           (pInner P (wt b) δ - pInner P (wt a) δ) ^ 2 / pInner P (wt a) (wt b)) +
          ∑ k ∈ S, pInner P (wt k) δ ^ 2 / pInner P (wt a) (wt k) := by
        rw [hsplit, Finset.sum_insert haS, Finset.sum_insert hbS]
        have hS_a : ∑ k ∈ S,
            (2 * pInner P (dvec a) (dvec k) * (Real.log (pInner P (wt a) (wt k)) + 1) +
             (pInner P (wt a) (dvec k) + pInner P (dvec a) (wt k)) ^ 2 / pInner P (wt a) (wt k)) =
            ∑ k ∈ S, pInner P (wt k) δ ^ 2 / pInner P (wt a) (wt k) := by
          refine Finset.sum_congr rfl fun k hk => ?_
          rw [hdvec_a, hdvec_S k hk, hp_zero_r, hp_zero_r, pInner_symm hPsymm δ (wt k)]
          ring
        rw [hS_a, hdvec_a, hdvec_b, hp_neg_r, hp_neg_r,
            pInner_symm hPsymm δ (wt a), pInner_symm hPsymm δ (wt b)]
        ring
      have hrow_b : ∑ d : Fin M,
          (2 * pInner P (dvec b) (dvec d) * (Real.log (pInner P (wt b) (wt d)) + 1) +
           (pInner P (wt b) (dvec d) + pInner P (dvec b) (wt d)) ^ 2 / pInner P (wt b) (wt d)) =
          (2 * (-pInner P δ δ) * (Real.log (pInner P (wt a) (wt b)) + 1) +
           (pInner P (wt b) δ - pInner P (wt a) δ) ^ 2 / pInner P (wt a) (wt b)) +
          (2 * pInner P δ δ * (Real.log (pInner P (wt b) (wt b)) + 1) +
           4 * pInner P (wt b) δ ^ 2 / pInner P (wt b) (wt b)) +
          ∑ k ∈ S, pInner P (wt k) δ ^ 2 / pInner P (wt b) (wt k) := by
        rw [hsplit, Finset.sum_insert haS, Finset.sum_insert hbS]
        have hS_b : ∑ k ∈ S,
            (2 * pInner P (dvec b) (dvec k) * (Real.log (pInner P (wt b) (wt k)) + 1) +
             (pInner P (wt b) (dvec k) + pInner P (dvec b) (wt k)) ^ 2 / pInner P (wt b) (wt k)) =
            ∑ k ∈ S, pInner P (wt k) δ ^ 2 / pInner P (wt b) (wt k) := by
          refine Finset.sum_congr rfl fun k hk => ?_
          rw [hdvec_b, hdvec_S k hk, hp_zero_r, hp_zero_r, hp_neg_l, pInner_symm hPsymm δ (wt k)]
          ring
        rw [hS_b]
        simp only [hdvec_a, hdvec_b, hp_neg_l, hp_neg_r,
            pInner_symm hPsymm (wt b) (wt a), pInner_symm hPsymm δ (wt a),
            pInner_symm hPsymm δ (wt b)]
        ring
      have hrow_S : ∀ k ∈ S, ∑ d : Fin M,
          (2 * pInner P (dvec k) (dvec d) * (Real.log (pInner P (wt k) (wt d)) + 1) +
           (pInner P (wt k) (dvec d) + pInner P (dvec k) (wt d)) ^ 2 / pInner P (wt k) (wt d)) =
          pInner P (wt k) δ ^ 2 / pInner P (wt a) (wt k) +
          pInner P (wt k) δ ^ 2 / pInner P (wt b) (wt k) := by
        intro k hk
        rw [hsplit, Finset.sum_insert haS, Finset.sum_insert hbS]
        have hS_k : ∑ l ∈ S,
            (2 * pInner P (dvec k) (dvec l) * (Real.log (pInner P (wt k) (wt l)) + 1) +
             (pInner P (wt k) (dvec l) + pInner P (dvec k) (wt l)) ^ 2 / pInner P (wt k) (wt l)) = 0 := by
          refine Finset.sum_eq_zero fun l hl => ?_
          simp only [hdvec_S k hk, hdvec_S l hl, hp_zero_l, hp_zero_r]
          ring
        rw [hS_k]
        simp only [hdvec_S k hk, hdvec_a, hdvec_b, hp_zero_l, hp_neg_r,
            pInner_symm hPsymm (wt k) (wt a), pInner_symm hPsymm (wt k) (wt b)]
        ring
      simp_rw [hQ_wt]
      have houter : ∀ f : Fin M → ℝ, ∑ c : Fin M, f c = f a + (f b + ∑ k ∈ S, f k) := fun f => by
        rw [hsplit, Finset.sum_insert haS, Finset.sum_insert hbS]
      rw [houter, hrow_a, hrow_b]
      have hS_tot : ∑ k ∈ S, ∑ d : Fin M,
          (2 * pInner P (dvec k) (dvec d) * (Real.log (pInner P (wt k) (wt d)) + 1) +
           (pInner P (wt k) (dvec d) + pInner P (dvec k) (wt d)) ^ 2 / pInner P (wt k) (wt d)) =
          ∑ k ∈ S, (pInner P (wt k) δ ^ 2 / pInner P (wt a) (wt k) +
                    pInner P (wt k) δ ^ 2 / pInner P (wt b) (wt k)) :=
        Finset.sum_congr rfl hrow_S
      rw [hS_tot, ← hlog_comb]
      simp only [Finset.sum_add_distrib]
      ring
    have hmarg_deriv : pInner P δ (fun _ => 1) =
        pInner P (wt a) δ + pInner P (wt b) δ + ∑ k ∈ S, pInner P (wt k) δ := by
      have h1 : (fun _ : Fin N => (1 : ℝ)) = fun i => ∑ c : Fin M, wt c i := by
        funext i; exact (hWt_stoch.2 i).symm
      rw [pInner_symm hPsymm δ (fun _ => 1), h1]
      have hlin : pInner P (fun i => ∑ c : Fin M, wt c i) δ =
          ∑ c : Fin M, pInner P (wt c) δ := by
        unfold pInner
        calc
          ∑ i : Fin N, ∑ j : Fin N, (∑ c : Fin M, wt c i) * P i j * δ j
              = ∑ i : Fin N, ∑ j : Fin N, ∑ c : Fin M, wt c i * P i j * δ j := by
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.sum_mul, Finset.sum_mul]
          _ = ∑ i : Fin N, ∑ c : Fin M, ∑ j : Fin N, wt c i * P i j * δ j := by
            refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
          _ = ∑ c : Fin M, ∑ i : Fin N, ∑ j : Fin N, wt c i * P i j * δ j := Finset.sum_comm
      rw [hlin, hsplit, Finset.sum_insert haS, Finset.sum_insert hbS]
      ring
    have hsum2 :
        2 * ∑ c : Fin M, pInner P (dvec c) (fun _ => 1) ^ 2 / rowMarg (inducedJoint P Wt Wt) c =
        2 * (pInner P (wt a) δ + pInner P (wt b) δ + ∑ k ∈ S, pInner P (wt k) δ) ^ 2 *
          (1 / rowMarg (inducedJoint P Wt Wt) a + 1 / rowMarg (inducedJoint P Wt Wt) b) := by
      rw [hsplit, Finset.sum_insert haS, Finset.sum_insert hbS]
      have hS0 : ∑ k ∈ S, pInner P (dvec k) (fun _ => 1) ^ 2 / rowMarg (inducedJoint P Wt Wt) k = 0 := by
        refine Finset.sum_eq_zero fun k hk => ?_
        rw [hdvec_S k hk, hp_zero_l]; ring
      rw [hS0, hdvec_a, hdvec_b, hp_neg_l, hmarg_deriv]
      ring
    have hg2_eq : g2 t =
        2 * pInner P δ δ * Real.log (pInner P (wt a) (wt a) * pInner P (wt b) (wt b) /
          pInner P (wt a) (wt b) ^ 2) +
        4 * pInner P (wt a) δ ^ 2 / pInner P (wt a) (wt a) +
        2 * (pInner P (wt b) δ - pInner P (wt a) δ) ^ 2 / pInner P (wt a) (wt b) +
        4 * pInner P (wt b) δ ^ 2 / pInner P (wt b) (wt b) +
        2 * (∑ k ∈ S, (pInner P (wt k) δ ^ 2 / pInner P (wt a) (wt k) +
                       pInner P (wt k) δ ^ 2 / pInner P (wt b) (wt k))) -
        2 * (pInner P (wt a) δ + pInner P (wt b) δ + ∑ k ∈ S, pInner P (wt k) δ) ^ 2 *
          (1 / rowMarg (inducedJoint P Wt Wt) a + 1 / rowMarg (inducedJoint P Wt Wt) b) := by
      dsimp [g2]
      simp_rw [hderiv_at_t]
      rw [hsum1, hsum2]
    rw [hg2_eq]
    exact hcore
  -- Apply Mathlib's convexOn_of_deriv2_nonneg
  refine convexOn_of_deriv2_nonneg hJ ?_ ?_ ?_ ?_
  · exact fun t ht => (hg_hasDeriv t ht).continuousAt.continuousWithinAt
  · exact fun t ht => (hg_hasDeriv t (interior_subset ht)).differentiableAt.differentiableWithinAt
  · intro t ht
    have htJ : t ∈ J := interior_subset ht
    have heq : deriv g =ᶠ[nhds t] g1 := by
      have hnhds : J ∈ nhds t := mem_interior_iff_mem_nhds.mp ht
      filter_upwards [hnhds] with s hs
      exact (hg_hasDeriv s hs).deriv
    exact ((hg1_hasDeriv t htJ).congr_of_eventuallyEq heq).differentiableAt.differentiableWithinAt
  · intro t ht
    have htJ : t ∈ J := interior_subset ht
    have heq : deriv g =ᶠ[nhds t] g1 := by
      have hnhds : J ∈ nhds t := mem_interior_iff_mem_nhds.mp ht
      filter_upwards [hnhds] with s hs
      exact (hg_hasDeriv s hs).deriv
    have hd2 : HasDerivAt (deriv g) (g2 t) t :=
      (hg1_hasDeriv t htJ).congr_of_eventuallyEq heq
    rw [Function.iterate_succ_apply', Function.iterate_one, hd2.deriv]
    exact hg2_nonneg t htJ

private lemma tendsto_sum_fin {ι : Type*} (s : Finset ι) (f : ι → ℕ → ℝ) (l : ι → ℝ)
    (hf : ∀ i ∈ s, Filter.Tendsto (f i) Filter.atTop (nhds (l i))) :
    Filter.Tendsto (fun n => ∑ i ∈ s, f i n) Filter.atTop (nhds (∑ i ∈ s, l i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

/-- **Theorem 1 (General 2-Cluster Convexity for All Symmetric PSD Probability Matrices)**:
    Obtained from the strict interior case by regularization `P_ε, W_ε` and pointwise limit
    as `ε → 0⁺` via `Real.continuous_mul_log`. -/
theorem two_cluster_convex {N M : ℕ} (hN : 0 < N) (hM : 0 < M)
    (P : Fin N → Fin N → ℝ) (hP : IsSymmPSDProb P)
    (W : Fin N → Fin M → ℝ) (hW : IsRowStochastic W)
    (a b : Fin M) (hab : a ≠ b) (δ : Fin N → ℝ) :
    ConvexOn ℝ {t : ℝ | IsRowStochastic (perturbMatrix W a b δ t)}
      (fun t => pairwiseMI P (perturbMatrix W a b δ t)) := by
  set J : Set ℝ := {t : ℝ | IsRowStochastic (perturbMatrix W a b δ t)}
  have hJ : Convex ℝ J := by
    intro t₁ ht₁ t₂ ht₂ α β hα hβ hαβ
    simp only [smul_eq_mul]
    refine ⟨fun i c => ?_, fun i => ?_⟩
    · have h1 := ht₁.1 i c
      have h2 := ht₂.1 i c
      have heq : perturbMatrix W a b δ (α * t₁ + β * t₂) i c =
          α * perturbMatrix W a b δ t₁ i c + β * perturbMatrix W a b δ t₂ i c := by
        simp only [perturbMatrix]
        calc
          W i c + (α * t₁ + β * t₂) * transferMatrix a b δ i c
              = (α + β) * W i c + (α * t₁ + β * t₂) * transferMatrix a b δ i c := by rw [hαβ, one_mul]
          _ = α * (W i c + t₁ * transferMatrix a b δ i c) +
              β * (W i c + t₂ * transferMatrix a b δ i c) := by ring
      rw [heq]
      exact add_nonneg (mul_nonneg hα h1) (mul_nonneg hβ h2)
    · have h1 := ht₁.2 i
      have h2 := ht₂.2 i
      have heq : ∑ c : Fin M, perturbMatrix W a b δ (α * t₁ + β * t₂) i c =
          α * ∑ c : Fin M, perturbMatrix W a b δ t₁ i c +
          β * ∑ c : Fin M, perturbMatrix W a b δ t₂ i c := by
        simp only [Finset.mul_sum, ← Finset.sum_add_distrib, perturbMatrix]
        refine Finset.sum_congr rfl fun c _ => ?_
        calc
          W i c + (α * t₁ + β * t₂) * transferMatrix a b δ i c
              = (α + β) * W i c + (α * t₁ + β * t₂) * transferMatrix a b δ i c := by rw [hαβ, one_mul]
          _ = α * (W i c + t₁ * transferMatrix a b δ i c) +
              β * (W i c + t₂ * transferMatrix a b δ i c) := by ring
      rw [heq, h1, h2, mul_one, mul_one, hαβ]
  refine ⟨hJ, ?_⟩
  intro t₁ ht₁ t₂ ht₂ α β hα hβ hαβ
  -- Regularized family indexed by n : ℕ with ε = 1 / (4 * (n + 1)) ∈ (0, 1/4]
  set eps : ℕ → ℝ := fun n => 1 / (4 * ((n : ℝ) + 1))
  set Peps : ℕ → Fin N → Fin N → ℝ := fun n i j =>
    (1 - 2 * eps n) * P i j + eps n / (N : ℝ) ^ 2 + if i = j then eps n / (N : ℝ) else 0
  set Weps : ℕ → Fin N → Fin M → ℝ := fun n i c =>
    (1 - eps n) * W i c + eps n / (M : ℝ)
  set δeps : ℕ → Fin N → ℝ := fun n i => (1 - eps n) * δ i
  have hconv_n : ∀ n : ℕ,
      pairwiseMI (Peps n) (perturbMatrix (Weps n) a b (δeps n) (α * t₁ + β * t₂)) ≤
      α * pairwiseMI (Peps n) (perturbMatrix (Weps n) a b (δeps n) t₁) +
      β * pairwiseMI (Peps n) (perturbMatrix (Weps n) a b (δeps n) t₂) := by
    intro n
    have he0 : 0 < eps n := by dsimp [eps]; positivity
    have he1 : eps n ≤ 1 / 4 := by
      dsimp [eps]
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      linarith
    have h12e : 0 < 1 - 2 * eps n := by linarith
    have h1e : 0 < 1 - eps n := by linarith
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
    have hPsymm : ∀ i j, Peps n i j = Peps n j i := by
      intro i j; dsimp [Peps]; rw [hP.symm i j]; by_cases hij : i = j <;> simp [hij, eq_comm]
    have hPpos : ∀ i j, 0 < Peps n i j := by
      intro i j; dsimp [Peps]
      have h1 : 0 ≤ (1 - 2 * eps n) * P i j := mul_nonneg h12e.le (hP.nonneg i j)
      have h2 : 0 < eps n / (N : ℝ) ^ 2 := by positivity
      have h3 : 0 ≤ if i = j then eps n / (N : ℝ) else 0 := by split_ifs <;> positivity
      linarith
    have hPpd : ∀ v : Fin N → ℝ, (∃ i, v i ≠ 0) → 0 < pInner (Peps n) v v := by
      intro v ⟨i₀, hi₀⟩
      have hexp : pInner (Peps n) v v =
          (1 - 2 * eps n) * (∑ i : Fin N, ∑ j : Fin N, v i * P i j * v j) +
          (eps n / (N : ℝ) ^ 2) * (∑ i : Fin N, v i) ^ 2 +
          (eps n / (N : ℝ)) * (∑ i : Fin N, v i ^ 2) := by
        unfold pInner
        dsimp [Peps]
        have hsum_sq : (∑ i : Fin N, v i) ^ 2 = ∑ i : Fin N, ∑ j : Fin N, v i * v j := by
          rw [sq, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
        have hdiag : ∑ i : Fin N, ∑ j : Fin N, v i * (if i = j then eps n / (N : ℝ) else 0) * v j =
            (eps n / (N : ℝ)) * ∑ i : Fin N, v i ^ 2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          simp only [mul_ite, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
            ↓reduceIte]
          ring
        have hstep : ∀ i j, v i * ((1 - 2 * eps n) * P i j + eps n / (N : ℝ) ^ 2 +
            if i = j then eps n / (N : ℝ) else 0) * v j =
            (1 - 2 * eps n) * (v i * P i j * v j) +
            (eps n / (N : ℝ) ^ 2) * (v i * v j) +
            v i * (if i = j then eps n / (N : ℝ) else 0) * v j := by
          intro i j; ring
        simp_rw [hstep, Finset.sum_add_distrib, ← Finset.mul_sum, hdiag, ← Finset.sum_mul]
        ring
      rw [hexp]
      have h1 : 0 ≤ (1 - 2 * eps n) * (∑ i : Fin N, ∑ j : Fin N, v i * P i j * v j) :=
        mul_nonneg h12e.le (hP.psd v)
      have h2 : 0 ≤ (eps n / (N : ℝ) ^ 2) * (∑ i : Fin N, v i) ^ 2 := by positivity
      have h3 : 0 < (eps n / (N : ℝ)) * (∑ i : Fin N, v i ^ 2) := by
        refine mul_pos (by positivity) ?_
        refine Finset.sum_pos' (fun i _ => sq_nonneg (v i)) ⟨i₀, Finset.mem_univ _, sq_pos_of_ne_zero hi₀⟩
      linarith
    have hWstoch : IsRowStochastic (Weps n) := by
      refine ⟨fun i c => by dsimp [Weps]; have := hW.1 i c; positivity, fun i => ?_⟩
      dsimp [Weps]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, hW.2 i, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]
      field_simp [hMpos.ne']
      ring
    have hJpos : ∀ t ∈ J, ∀ i c, 0 < perturbMatrix (Weps n) a b (δeps n) t i c := by
      intro t ht i c
      have heq : perturbMatrix (Weps n) a b (δeps n) t i c =
          (1 - eps n) * perturbMatrix W a b δ t i c + eps n / (M : ℝ) := by
        simp only [perturbMatrix, Weps, δeps, transferMatrix]
        split_ifs <;> ring
      rw [heq]
      have := ht.1 i c
      positivity
    have hc := two_cluster_convex_strict (Peps n) (Weps n) a b hab (δeps n)
      hPsymm hPpd hPpos hWstoch hN hJ hJpos
    exact hc.2 ht₁ ht₂ hα hβ hαβ
  -- Pointwise limit as n → ∞ using Real.continuous_mul_log
  have hlim : ∀ t : ℝ,
      Filter.Tendsto (fun n => pairwiseMI (Peps n) (perturbMatrix (Weps n) a b (δeps n) t))
        Filter.atTop (nhds (pairwiseMI P (perturbMatrix W a b δ t))) := by
    intro t
    have heps_tendsto : Filter.Tendsto eps Filter.atTop (nhds 0) := by
      have h1 : Filter.Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) Filter.atTop (nhds 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      have h2 := h1.const_mul (1 / 4 : ℝ)
      simp only [mul_zero] at h2
      refine h2.congr fun n => ?_
      dsimp [eps]
      have hn : ((n : ℝ) + 1) ≠ 0 := by positivity
      field_simp [hn]
    have hP_tendsto : ∀ i j, Filter.Tendsto (fun n => Peps n i j) Filter.atTop (nhds (P i j)) := by
      intro i j
      dsimp [Peps]
      have h1 : Filter.Tendsto (fun n => (1 - 2 * eps n) * P i j) Filter.atTop (nhds ((1 - 2 * 0) * P i j)) :=
        ((tendsto_const_nhds.sub (heps_tendsto.const_mul 2)).mul_const (P i j))
      have h2 : Filter.Tendsto (fun n => eps n / (N : ℝ) ^ 2) Filter.atTop (nhds (0 / (N : ℝ) ^ 2)) :=
        heps_tendsto.div_const _
      have h3 : Filter.Tendsto (fun n => if i = j then eps n / (N : ℝ) else 0) Filter.atTop
          (nhds (if i = j then 0 / (N : ℝ) else 0)) := by
        split_ifs
        · exact heps_tendsto.div_const _
        · exact tendsto_const_nhds
      simpa using (h1.add h2).add h3
    have hW_tendsto : ∀ i c,
        Filter.Tendsto (fun n => perturbMatrix (Weps n) a b (δeps n) t i c)
          Filter.atTop (nhds (perturbMatrix W a b δ t i c)) := by
      intro i c
      have heq : ∀ n, perturbMatrix (Weps n) a b (δeps n) t i c =
          (1 - eps n) * perturbMatrix W a b δ t i c + eps n / (M : ℝ) := by
        intro n; simp only [perturbMatrix, Weps, δeps, transferMatrix]; split_ifs <;> ring
      simp_rw [heq]
      have h1 : Filter.Tendsto (fun n => (1 - eps n) * perturbMatrix W a b δ t i c)
          Filter.atTop (nhds ((1 - 0) * perturbMatrix W a b δ t i c)) :=
        ((tendsto_const_nhds.sub heps_tendsto).mul_const (perturbMatrix W a b δ t i c))
      have h2 := heps_tendsto.div_const (M : ℝ)
      simpa using h1.add h2
    have hQ_tendsto : ∀ c d,
        Filter.Tendsto
          (fun n => inducedJoint (Peps n) (perturbMatrix (Weps n) a b (δeps n) t)
            (perturbMatrix (Weps n) a b (δeps n) t) c d)
          Filter.atTop
          (nhds (inducedJoint P (perturbMatrix W a b δ t) (perturbMatrix W a b δ t) c d)) := by
      intro c d
      unfold inducedJoint
      refine tendsto_sum_fin _ _ _ fun i _ => tendsto_sum_fin _ _ _ fun j _ => ?_
      exact ((hW_tendsto i c).mul (hP_tendsto i j)).mul (hW_tendsto j d)
    have hrm_tendsto : ∀ c,
        Filter.Tendsto
          (fun n => rowMarg (inducedJoint (Peps n) (perturbMatrix (Weps n) a b (δeps n) t)
            (perturbMatrix (Weps n) a b (δeps n) t)) c)
          Filter.atTop
          (nhds (rowMarg (inducedJoint P (perturbMatrix W a b δ t) (perturbMatrix W a b δ t)) c)) :=
      fun c => tendsto_sum_fin _ _ _ fun d _ => hQ_tendsto c d
    have hcm_tendsto : ∀ d,
        Filter.Tendsto
          (fun n => colMarg (inducedJoint (Peps n) (perturbMatrix (Weps n) a b (δeps n) t)
            (perturbMatrix (Weps n) a b (δeps n) t)) d)
          Filter.atTop
          (nhds (colMarg (inducedJoint P (perturbMatrix W a b δ t) (perturbMatrix W a b δ t)) d)) :=
      fun d => tendsto_sum_fin _ _ _ fun c _ => hQ_tendsto c d
    unfold pairwiseMI mutualInfo
    refine ((tendsto_sum_fin _ _ _ fun c _ => tendsto_sum_fin _ _ _ fun d _ =>
      Real.continuous_mul_log.continuousAt.tendsto.comp (hQ_tendsto c d)).sub
      (tendsto_sum_fin _ _ _ fun c _ =>
        Real.continuous_mul_log.continuousAt.tendsto.comp (hrm_tendsto c))).sub
      (tendsto_sum_fin _ _ _ fun d _ =>
        Real.continuous_mul_log.continuousAt.tendsto.comp (hcm_tendsto d))
  simp only [smul_eq_mul]
  have hlhs := hlim (α * t₁ + β * t₂)
  have hrhs := ((hlim t₁).const_mul α).add ((hlim t₂).const_mul β)
  exact le_of_tendsto_of_tendsto hlhs hrhs (Filter.Eventually.of_forall hconv_n)

/-! ### 4. Theorem 2: Master Theorem (Hard-Cluster Optimality via Support-Count Induction) -/

/-- Number of nonzero entries of `W` (strictly decreases at each vertex-rounding step). -/
noncomputable def supportCount {N M : ℕ} (W : Fin N → Fin M → ℝ) : ℕ := by
  classical
  exact (Finset.univ.filter (fun p : Fin N × Fin M => W p.1 p.2 ≠ 0)).card

/-- **Theorem 2 (Master Theorem — Hard Pairwise Clusters Maximize Mutual Information)**:
    For EVERY symmetric, entrywise-nonnegative, positive semidefinite joint probability matrix `P`
    and EVERY soft clustering `W ∈ M_{N × M}`, there exists a deterministic (hard) clustering
    `V ∈ {0, 1}^{N × M} ∩ M_{N × M}` with `I(V^T P V) ≥ I(W^T P W)`. -/
theorem hard_clusters_maximize_pairwise_MI {N M : ℕ} (hN : 0 < N) (hM : 0 < M)
    (P : Fin N → Fin N → ℝ) (hP : IsSymmPSDProb P) :
    ∀ W : Fin N → Fin M → ℝ, IsRowStochastic W →
      ∃ V : Fin N → Fin M → ℝ, IsDeterministic V ∧ pairwiseMI P W ≤ pairwiseMI P V := by
  -- Strong induction on k = supportCount W
  suffices h : ∀ k : ℕ, ∀ W : Fin N → Fin M → ℝ,
      IsRowStochastic W → supportCount W = k →
      ∃ V : Fin N → Fin M → ℝ, IsDeterministic V ∧ pairwiseMI P W ≤ pairwiseMI P V from
    fun W hW => h (supportCount W) W hW rfl
  intro k
  refine Nat.strongRecOn k ?_
  intro k ih W hW hk
  by_cases hsplit : ∃ (r : Fin N) (a b : Fin M), a ≠ b ∧ 0 < W r a ∧ 0 < W r b
  · -- Case 2: Row `r` has two strictly positive entries at `a ≠ b`. Round along `e_r (e_a - e_b)^T`.
    obtain ⟨r, a, b, hab, hWa, hWb⟩ := hsplit
    set δ : Fin N → ℝ := fun i => if i = r then 1 else 0
    set t_neg : ℝ := -W r a
    set t_pos : ℝ := W r b
    have hstoch_t : ∀ t : ℝ, t_neg ≤ t → t ≤ t_pos →
        IsRowStochastic (perturbMatrix W a b δ t) := by
      intro t ht1 ht2
      refine ⟨fun i c => ?_, fun i => ?_⟩
      · simp only [perturbMatrix, transferMatrix, δ]
        by_cases hir : i = r
        · subst hir
          by_cases hca : c = a
          · subst hca; simp only [↓reduceIte, mul_one]; dsimp [t_neg] at ht1; linarith
          · by_cases hcb : c = b
            · subst hcb; simp only [hca, ↓reduceIte, mul_neg, mul_one]; dsimp [t_pos] at ht2; linarith
            · simp only [hca, hcb, ↓reduceIte, mul_zero, add_zero]; exact hW.1 i c
        · simp only [hir, ↓reduceIte, neg_zero, ite_self, mul_zero, add_zero]
          exact hW.1 i c
      · simp only [perturbMatrix, Finset.sum_add_distrib, ← Finset.mul_sum]
        have hzero : ∑ c : Fin M, transferMatrix a b δ i c = 0 := by
          set S : Finset (Fin M) := Finset.univ.filter (fun k => k ≠ a ∧ k ≠ b)
          have hsp : (Finset.univ : Finset (Fin M)) = insert a (insert b S) := by
            ext c; simp [S]; tauto
          rw [hsp, Finset.sum_insert (by simp [S, hab]), Finset.sum_insert (by simp [S])]
          have hS0 : ∑ c ∈ S, transferMatrix a b δ i c = 0 := by
            refine Finset.sum_eq_zero fun c hc => ?_
            simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hc
            simp [transferMatrix, hc.1, hc.2]
          rw [hS0]
          simp [transferMatrix, hab.symm]
        rw [hW.2 i, hzero, mul_zero, add_zero]
    have hconv := two_cluster_convex hN hM P hP W hW a b hab δ
    have ht1_mem : t_neg ∈ {t : ℝ | IsRowStochastic (perturbMatrix W a b δ t)} :=
      hstoch_t t_neg le_rfl (by dsimp [t_neg, t_pos]; linarith)
    have ht2_mem : t_pos ∈ {t : ℝ | IsRowStochastic (perturbMatrix W a b δ t)} :=
      hstoch_t t_pos (by dsimp [t_neg, t_pos]; linarith) le_rfl
    set denom : ℝ := W r a + W r b
    have hden : 0 < denom := add_pos hWa hWb
    set lam1 : ℝ := W r b / denom
    set lam2 : ℝ := W r a / denom
    have hlam1 : 0 ≤ lam1 := div_nonneg hWb.le hden.le
    have hlam2 : 0 ≤ lam2 := div_nonneg hWa.le hden.le
    have hlam_sum : lam1 + lam2 = 1 := by
      have hden_ne : denom ≠ 0 := hden.ne'
      dsimp [lam1, lam2]
      rw [← add_div, add_comm]
      exact div_self hden_ne
    have hzero_comb : lam1 * t_neg + lam2 * t_pos = 0 := by
      have hden_ne : denom ≠ 0 := hden.ne'
      dsimp [lam1, lam2, t_neg, t_pos]
      field_simp [hden_ne]
      ring
    have hle := hconv.2 ht1_mem ht2_mem hlam1 hlam2 hlam_sum
    simp only [smul_eq_mul] at hle
    rw [hzero_comb] at hle
    have hW0 : perturbMatrix W a b δ 0 = W := by
      funext i c; simp [perturbMatrix]
    rw [hW0] at hle
    have hsup_lt : ∀ t : ℝ, (t = t_neg ∨ t = t_pos) →
        supportCount (perturbMatrix W a b δ t) < k := by
      intro t ht
      rw [← hk]
      classical
      unfold supportCount
      refine Finset.card_lt_card ?_
      rw [Finset.ssubset_iff_subset_ne]
      constructor
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        intro hWp
        apply hp
        simp only [perturbMatrix, transferMatrix, δ]
        by_cases hpr : p.1 = r
        · by_cases hpa : p.2 = a
          · exfalso; rw [hpr, hpa] at hWp; linarith
          · by_cases hpb : p.2 = b
            · exfalso; rw [hpr, hpb] at hWp; linarith
            · simp [hWp, hpa, hpb]
        · simp [hWp, hpr]
      · intro heq
        rcases ht with rfl | rfl
        · have hmem : (r, a) ∈ Finset.univ.filter (fun p : Fin N × Fin M => W p.1 p.2 ≠ 0) := by
            simp [hWa.ne']
          rw [← heq] at hmem
          simp [perturbMatrix, transferMatrix, δ, t_neg] at hmem
        · have hmem : (r, b) ∈ Finset.univ.filter (fun p : Fin N × Fin M => W p.1 p.2 ≠ 0) := by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            exact hWb.ne'
          rw [← heq] at hmem
          simp [perturbMatrix, transferMatrix, δ, t_pos, hab.symm] at hmem
    -- Pick whichever endpoint achieves ≥ pairwiseMI P W
    by_cases hcmp : pairwiseMI P (perturbMatrix W a b δ t_neg) ≤
        pairwiseMI P (perturbMatrix W a b δ t_pos)
    · have hge : pairwiseMI P W ≤ pairwiseMI P (perturbMatrix W a b δ t_pos) := by
        calc
          pairwiseMI P W ≤ lam1 * pairwiseMI P (perturbMatrix W a b δ t_neg) +
              lam2 * pairwiseMI P (perturbMatrix W a b δ t_pos) := hle
          _ ≤ lam1 * pairwiseMI P (perturbMatrix W a b δ t_pos) +
              lam2 * pairwiseMI P (perturbMatrix W a b δ t_pos) := by gcongr
          _ = pairwiseMI P (perturbMatrix W a b δ t_pos) := by
            rw [← add_mul, hlam_sum, one_mul]
      obtain ⟨V, hVdet, hVge⟩ := ih _ (hsup_lt t_pos (Or.inr rfl)) _ ht2_mem rfl
      exact ⟨V, hVdet, le_trans hge hVge⟩
    · have hge : pairwiseMI P W ≤ pairwiseMI P (perturbMatrix W a b δ t_neg) := by
        have hlt : pairwiseMI P (perturbMatrix W a b δ t_pos) ≤
            pairwiseMI P (perturbMatrix W a b δ t_neg) := le_of_not_ge hcmp
        calc
          pairwiseMI P W ≤ lam1 * pairwiseMI P (perturbMatrix W a b δ t_neg) +
              lam2 * pairwiseMI P (perturbMatrix W a b δ t_pos) := hle
          _ ≤ lam1 * pairwiseMI P (perturbMatrix W a b δ t_neg) +
              lam2 * pairwiseMI P (perturbMatrix W a b δ t_neg) := by gcongr
          _ = pairwiseMI P (perturbMatrix W a b δ t_neg) := by
            rw [← add_mul, hlam_sum, one_mul]
      obtain ⟨V, hVdet, hVge⟩ := ih _ (hsup_lt t_neg (Or.inl rfl)) _ ht1_mem rfl
      exact ⟨V, hVdet, le_trans hge hVge⟩
  · -- Case 1: Every row has at most one strictly positive entry, so W is already deterministic!
    push Not at hsplit
    refine ⟨W, ⟨hW, ?_⟩, le_rfl⟩
    intro i c
    by_cases h0 : W i c = 0
    · exact Or.inl h0
    · right
      have hpos : 0 < W i c := lt_of_le_of_ne (hW.1 i c) (Ne.symm h0)
      have hothers : ∀ c' : Fin M, c' ≠ c → W i c' = 0 := by
        intro c' hc'
        have hle := hsplit i c c' hc'.symm hpos
        exact le_antisymm hle (hW.1 i c')
      have hsum := hW.2 i
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ c)] at hsum
      have herase : ∑ x ∈ Finset.univ.erase c, W i x = 0 :=
        Finset.sum_eq_zero fun x hx => hothers x (Finset.ne_of_mem_erase hx)
      linarith

/-! ### 5. Corollary A: Open Problem A (Section 6.4 — Gramian / Cosine Similarity Model) -/

/-- Normalized Gramian probability matrix `P = (1 / S) A A^T`. -/
noncomputable def gramianProb {N L : ℕ} (A : Fin N → Fin L → ℝ) : Fin N → Fin N → ℝ :=
  let G : Fin N → Fin N → ℝ := fun i j => ∑ l : Fin L, A i l * A j l
  let S : ℝ := ∑ i : Fin N, ∑ j : Fin N, G i j
  fun i j => G i j / S

/-- **Corollary A (Resolution of Open Problem A — Section 6.4, Gramian / Cosine Similarity Model)**:
    For ANY `N, L, M ≥ 1` and ANY nonnegative (in particular strictly positive) feature matrix
    `A ∈ ℝ_{≥ 0}^{N × L}` with nonzero total weight, hard pairwise clusters globally maximize
    mutual information for `P ∝ A A^T`. -/
theorem gramian_hard_clusters_optimal {N L M : ℕ} (hN : 0 < N) (hM : 0 < M)
    (A : Fin N → Fin L → ℝ) (hA : ∀ i l, 0 ≤ A i l)
    (hS : 0 < ∑ i : Fin N, ∑ j : Fin N, ∑ l : Fin L, A i l * A j l) :
    ∀ W : Fin N → Fin M → ℝ, IsRowStochastic W →
      ∃ V : Fin N → Fin M → ℝ, IsDeterministic V ∧
        pairwiseMI (gramianProb A) W ≤ pairwiseMI (gramianProb A) V := by
  have hP : IsSymmPSDProb (gramianProb A) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro i j
      unfold gramianProb
      dsimp only
      congr 1
      exact Finset.sum_congr rfl fun l _ => mul_comm _ _
    · intro i j
      unfold gramianProb
      dsimp only
      exact div_nonneg (Finset.sum_nonneg fun l _ => mul_nonneg (hA i l) (hA j l)) hS.le
    · unfold gramianProb
      dsimp only
      simp_rw [← Finset.sum_div]
      exact div_self hS.ne'
    · intro v
      unfold gramianProb
      dsimp only
      have hfactor :
          (∑ i : Fin N, ∑ j : Fin N, v i * ((∑ l : Fin L, A i l * A j l) /
            (∑ i' : Fin N, ∑ j' : Fin N, ∑ l : Fin L, A i' l * A j' l)) * v j) =
          (∑ l : Fin L, (∑ i : Fin N, v i * A i l) ^ 2) /
            (∑ i' : Fin N, ∑ j' : Fin N, ∑ l : Fin L, A i' l * A j' l) := by
        set S := ∑ i' : Fin N, ∑ j' : Fin N, ∑ l : Fin L, A i' l * A j' l
        have hstep : ∀ i j, v i * ((∑ l : Fin L, A i l * A j l) / S) * v j =
            (∑ l : Fin L, (v i * A i l) * (v j * A j l)) / S := by
          intro i j
          rw [mul_div_assoc', div_mul_eq_mul_div, Finset.mul_sum, Finset.sum_mul]
          congr 1
          exact Finset.sum_congr rfl fun l _ => by ring
        simp_rw [hstep, ← Finset.sum_div]
        congr 1
        trans ∑ l : Fin L, ∑ i : Fin N, ∑ j : Fin N, (v i * A i l) * (v j * A j l)
        · calc
            ∑ i : Fin N, ∑ j : Fin N, ∑ l : Fin L, (v i * A i l) * (v j * A j l)
                = ∑ i : Fin N, ∑ l : Fin L, ∑ j : Fin N, (v i * A i l) * (v j * A j l) :=
              Finset.sum_congr rfl fun i _ => Finset.sum_comm
            _ = ∑ l : Fin L, ∑ i : Fin N, ∑ j : Fin N, (v i * A i l) * (v j * A j l) :=
              Finset.sum_comm
        · refine Finset.sum_congr rfl fun l _ => ?_
          rw [sq, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
      rw [hfactor]
      exact div_nonneg (Finset.sum_nonneg fun l _ => sq_nonneg _) hS.le
  exact hard_clusters_maximize_pairwise_MI hN hM (gramianProb A) hP

/-! ### 6. Bonus Proposition: Exact 3×2 Integer Separation Witness for Gramian Co-Clustering -/

/-- Strictly positive `3 × 2` feature matrix `A = [[3, 1], [1, 3], [2, 2]]`. -/
def witnessA : Fin 3 → Fin 2 → ℝ
  | 0, 0 => 3 | 0, 1 => 1
  | 1, 0 => 1 | 1, 1 => 3
  | 2, 0 => 2 | 2, 1 => 2

/-- Deterministic clustering matrix from a cluster assignment `f : Fin 3 → Fin 2`. -/
def hardMatrix (f : Fin 3 → Fin 2) : Fin 3 → Fin 2 → ℝ :=
  fun i c => if f i = c then 1 else 0

lemma hardMatrix_isDeterministic (f : Fin 3 → Fin 2) : IsDeterministic (hardMatrix f) := by
  refine ⟨⟨fun i c => by unfold hardMatrix; split_ifs <;> norm_num, fun i => ?_⟩,
          fun i c => by unfold hardMatrix; split_ifs <;> simp⟩
  simp [hardMatrix]

/-- **Bonus Proposition (Exact Co-Clustering Separation for Gramian Matrices)**:
    For `witnessA ∈ ℝ_{> 0}^{3 × 2}` (`P = gramianProb witnessA`), the deterministic co-clustering
    `V₁ = (0, 1, 1)`, `V₂ = (0, 1, 0)` achieves strictly higher mutual information than EVERY
    (soft or hard) pairwise clustering `W ∈ M_{3 × 2}`, certified via the exact integer chain
    `2^120 < 5^5 * 7^14 * 17^17 < 3^54 * 5^15` (zero log approximations!). -/
theorem gramian_coclustering_strictly_beats_pairwise :
    (∀ i l, 0 < witnessA i l) ∧
    let P := gramianProb witnessA
    let V₁ := hardMatrix ![0, 1, 1]
    let V₂ := hardMatrix ![0, 1, 0]
    IsDeterministic V₁ ∧ IsDeterministic V₂ ∧
    ∀ W : Fin 3 → Fin 2 → ℝ, IsRowStochastic W →
      pairwiseMI P W < mutualInfo (inducedJoint P V₁ V₂) := by
  have hApos : ∀ i l, 0 < witnessA i l := by
    intro i l; fin_cases i <;> fin_cases l <;> norm_num [witnessA]
  have hSpos : 0 < ∑ i : Fin 3, ∑ j : Fin 3, ∑ l : Fin 2, witnessA i l * witnessA j l := by
    simp only [Fin.sum_univ_three, Fin.sum_univ_two, witnessA]
    norm_num
  refine ⟨hApos, hardMatrix_isDeterministic _, hardMatrix_isDeterministic _, ?_⟩
  intro W hW
  set P := gramianProb witnessA
  set V₁ := hardMatrix ![0, 1, 1]
  set V₂ := hardMatrix ![0, 1, 0]
  -- By Corollary A, it suffices to beat every deterministic V ∈ M_{3 × 2}
  obtain ⟨V, hVdet, hWV⟩ := gramian_hard_clusters_optimal (by norm_num) (by norm_num)
    witnessA (fun i l => (hApos i l).le) hSpos W hW
  refine lt_of_le_of_lt hWV ?_
  -- Every deterministic 3×2 matrix has the form `hardMatrix f` for some `f : Fin 3 → Fin 2`
  have hexists_f : ∃ f : Fin 3 → Fin 2, V = hardMatrix f := by
    have hrow : ∀ i : Fin 3, ∃ c : Fin 2, ∀ c' : Fin 2, V i c' = if c = c' then 1 else 0 := by
      intro i
      have hsum := hVdet.1.2 i
      rw [Fin.sum_univ_two] at hsum
      rcases hVdet.2 i 0 with h0 | h0 <;> rcases hVdet.2 i 1 with h1 | h1
      · linarith
      · exact ⟨1, fun c' => by fin_cases c' <;> simp [h0, h1]⟩
      · exact ⟨0, fun c' => by fin_cases c' <;> simp [h0, h1]⟩
      · linarith
    choose f hf using hrow
    exact ⟨f, funext fun i => funext fun c => hf i c⟩
  obtain ⟨f, rfl⟩ := hexists_f
  have hPval : ∀ i j : Fin 3, gramianProb witnessA i j =
      match i, j with
      | 0, 0 => 5 / 36 | 0, 1 => 3 / 36 | 0, 2 => 4 / 36
      | 1, 0 => 3 / 36 | 1, 1 => 5 / 36 | 1, 2 => 4 / 36
      | 2, 0 => 4 / 36 | 2, 1 => 4 / 36 | 2, 2 => 4 / 36 := by
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [gramianProb, witnessA, Fin.sum_univ_three, Fin.sum_univ_two] <;> norm_num
  have hlog9 : Real.log (9 / 36 : ℝ) = -2 * Real.log 2 := by
    rw [show (9 / 36 : ℝ) = (2 ^ 2)⁻¹ by norm_num, Real.log_inv, Real.log_pow]; push_cast; ring
  have hlog3 : Real.log (3 / 36 : ℝ) = -2 * Real.log 2 - Real.log 3 := by
    rw [show (3 / 36 : ℝ) = (2 ^ 2 * 3)⁻¹ by norm_num, Real.log_inv,
        Real.log_mul (by positivity) (by positivity), Real.log_pow]; push_cast; ring
  have hlog15 : Real.log (15 / 36 : ℝ) = Real.log 5 - 2 * Real.log 2 - Real.log 3 := by
    rw [show (15 / 36 : ℝ) = 5 / (2 ^ 2 * 3) by norm_num, Real.log_div (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity), Real.log_pow]; push_cast; ring
  have hlog12 : Real.log (12 / 36 : ℝ) = -Real.log 3 := by
    rw [show (12 / 36 : ℝ) = 3⁻¹ by norm_num, Real.log_inv]
  have hlog24 : Real.log (24 / 36 : ℝ) = Real.log 2 - Real.log 3 := by
    rw [show (24 / 36 : ℝ) = 2 / 3 by norm_num, Real.log_div (by positivity) (by positivity)]
  have hlog5 : Real.log (5 / 36 : ℝ) = Real.log 5 - 2 * Real.log 2 - 2 * Real.log 3 := by
    rw [show (5 / 36 : ℝ) = 5 / (2 ^ 2 * 3 ^ 2) by norm_num,
        Real.log_div (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]; push_cast; ring
  have hlog7 : Real.log (7 / 36 : ℝ) = Real.log 7 - 2 * Real.log 2 - 2 * Real.log 3 := by
    rw [show (7 / 36 : ℝ) = 7 / (2 ^ 2 * 3 ^ 2) by norm_num,
        Real.log_div (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]; push_cast; ring
  have hlog17 : Real.log (17 / 36 : ℝ) = Real.log 17 - 2 * Real.log 2 - 2 * Real.log 3 := by
    rw [show (17 / 36 : ℝ) = 17 / (2 ^ 2 * 3 ^ 2) by norm_num,
        Real.log_div (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]; push_cast; ring
  have hlog16 : Real.log (16 / 36 : ℝ) = 2 * Real.log 2 - 2 * Real.log 3 := by
    rw [show (16 / 36 : ℝ) = 2 ^ 2 / 3 ^ 2 by norm_num,
        Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow]; push_cast; ring
  have hlog8 : Real.log (8 / 36 : ℝ) = Real.log 2 - 2 * Real.log 3 := by
    rw [show (8 / 36 : ℝ) = 2 / 3 ^ 2 by norm_num,
        Real.log_div (by positivity) (by positivity), Real.log_pow]; push_cast; ring
  have hlog4 : Real.log (4 / 36 : ℝ) = -2 * Real.log 3 := by
    rw [show (4 / 36 : ℝ) = (3 ^ 2)⁻¹ by norm_num, Real.log_inv, Real.log_pow]; push_cast; ring
  have hlog_cc : Real.log ((3 : ℝ) ^ 54 * 5 ^ 15 / 2 ^ 120) =
      54 * Real.log 3 + 15 * Real.log 5 - 120 * Real.log 2 := by
    rw [Real.log_div (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity),
        Real.log_pow, Real.log_pow, Real.log_pow]; push_cast; ring
  have hlog_pw : Real.log ((5 : ℝ) ^ 5 * 7 ^ 14 * 17 ^ 17 / 2 ^ 120) =
      5 * Real.log 5 + 14 * Real.log 7 + 17 * Real.log 17 - 120 * Real.log 2 := by
    rw [Real.log_div (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity),
        Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow]; push_cast; ring
  have hQcc : mutualInfo (inducedJoint P V₁ V₂) =
      (1 / 36 : ℝ) * Real.log ((3 : ℝ) ^ 54 * 5 ^ 15 / 2 ^ 120) := by
    have hcalc : mutualInfo (inducedJoint P V₁ V₂) =
        (9 / 36 : ℝ) * Real.log (9 / 36) + (3 / 36 : ℝ) * Real.log (3 / 36) +
        (15 / 36 : ℝ) * Real.log (15 / 36) + (9 / 36 : ℝ) * Real.log (9 / 36) -
        ((12 / 36 : ℝ) * Real.log (12 / 36) + (24 / 36 : ℝ) * Real.log (24 / 36)) -
        ((24 / 36 : ℝ) * Real.log (24 / 36) + (12 / 36 : ℝ) * Real.log (12 / 36)) := by
      simp only [mutualInfo, rowMarg, colMarg, inducedJoint, Fin.sum_univ_two, Fin.sum_univ_three,
        P, hPval, V₁, V₂, hardMatrix, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons]
      norm_num; ring
    rw [hcalc, hlog9, hlog3, hlog15, hlog12, hlog24, hlog_cc]
    ring
  have hQpw : (5 / 36 : ℝ) * Real.log (5 / 36) + (7 / 36 : ℝ) * Real.log (7 / 36) +
      (7 / 36 : ℝ) * Real.log (7 / 36) + (17 / 36 : ℝ) * Real.log (17 / 36) -
      ((12 / 36 : ℝ) * Real.log (12 / 36) + (24 / 36 : ℝ) * Real.log (24 / 36)) -
      ((12 / 36 : ℝ) * Real.log (12 / 36) + (24 / 36 : ℝ) * Real.log (24 / 36)) =
      (1 / 36 : ℝ) * Real.log ((5 : ℝ) ^ 5 * 7 ^ 14 * 17 ^ 17 / 2 ^ 120) := by
    rw [hlog5, hlog7, hlog17, hlog12, hlog24, hlog_pw]
    ring
  have hzero_case : (16 / 36 : ℝ) * Real.log (16 / 36) + (8 / 36 : ℝ) * Real.log (8 / 36) +
      (8 / 36 : ℝ) * Real.log (8 / 36) + (4 / 36 : ℝ) * Real.log (4 / 36) -
      ((24 / 36 : ℝ) * Real.log (24 / 36) + (12 / 36 : ℝ) * Real.log (12 / 36)) -
      ((24 / 36 : ℝ) * Real.log (24 / 36) + (12 / 36 : ℝ) * Real.log (12 / 36)) = 0 := by
    rw [hlog16, hlog8, hlog4, hlog12, hlog24]
    ring
  have hchain1 : (0 : ℝ) < (1 / 36 : ℝ) * Real.log ((3 : ℝ) ^ 54 * 5 ^ 15 / 2 ^ 120) := by
    refine mul_pos (by norm_num) (Real.log_pos ?_)
    rw [one_lt_div (by positivity)]
    norm_num
  have hchain2 : (1 / 36 : ℝ) * Real.log ((5 : ℝ) ^ 5 * 7 ^ 14 * 17 ^ 17 / 2 ^ 120) <
      (1 / 36 : ℝ) * Real.log ((3 : ℝ) ^ 54 * 5 ^ 15 / 2 ^ 120) := by
    refine mul_lt_mul_of_pos_left (Real.log_lt_log (by positivity) ?_) (by norm_num)
    rw [div_lt_div_iff_of_pos_right (by positivity)]
    norm_num
  have hval_le : pairwiseMI P (hardMatrix f) ≤
      (1 / 36 : ℝ) * Real.log ((5 : ℝ) ^ 5 * 7 ^ 14 * 17 ^ 17 / 2 ^ 120) ∨
      pairwiseMI P (hardMatrix f) = 0 := by
    have hf0 : f 0 = 0 ∨ f 0 = 1 := by omega
    have hf1 : f 1 = 0 ∨ f 1 = 1 := by omega
    have hf2 : f 2 = 0 ∨ f 2 = 1 := by omega
    rcases hf0 with h0 | h0 <;> rcases hf1 with h1 | h1 <;> rcases hf2 with h2 | h2
    · right
      simp only [pairwiseMI, mutualInfo, rowMarg, colMarg, inducedJoint, Fin.sum_univ_two,
        Fin.sum_univ_three, P, hPval, hardMatrix, h0, h1, h2]
      norm_num
    · right
      have h : pairwiseMI P (hardMatrix f) =
          (16 / 36 : ℝ) * Real.log (16 / 36) + (8 / 36 : ℝ) * Real.log (8 / 36) +
          (8 / 36 : ℝ) * Real.log (8 / 36) + (4 / 36 : ℝ) * Real.log (4 / 36) -
          ((24 / 36 : ℝ) * Real.log (24 / 36) + (12 / 36 : ℝ) * Real.log (12 / 36)) -
          ((24 / 36 : ℝ) * Real.log (24 / 36) + (12 / 36 : ℝ) * Real.log (12 / 36)) := by
        simp only [pairwiseMI, mutualInfo, rowMarg, colMarg, inducedJoint, Fin.sum_univ_two,
          Fin.sum_univ_three, P, hPval, hardMatrix, h0, h1, h2]
        norm_num; ring
      rw [h, hzero_case]
    · left
      have h : pairwiseMI P (hardMatrix f) =
          (5 / 36 : ℝ) * Real.log (5 / 36) + (7 / 36 : ℝ) * Real.log (7 / 36) +
          (7 / 36 : ℝ) * Real.log (7 / 36) + (17 / 36 : ℝ) * Real.log (17 / 36) -
          ((12 / 36 : ℝ) * Real.log (12 / 36) + (24 / 36 : ℝ) * Real.log (24 / 36)) -
          ((12 / 36 : ℝ) * Real.log (12 / 36) + (24 / 36 : ℝ) * Real.log (24 / 36)) := by
        simp only [pairwiseMI, mutualInfo, rowMarg, colMarg, inducedJoint, Fin.sum_univ_two,
          Fin.sum_univ_three, P, hPval, hardMatrix, h0, h1, h2]
        norm_num; ring
      rw [h, hQpw]
    · left
      have h : pairwiseMI P (hardMatrix f) =
          (5 / 36 : ℝ) * Real.log (5 / 36) + (7 / 36 : ℝ) * Real.log (7 / 36) +
          (7 / 36 : ℝ) * Real.log (7 / 36) + (17 / 36 : ℝ) * Real.log (17 / 36) -
          ((12 / 36 : ℝ) * Real.log (12 / 36) + (24 / 36 : ℝ) * Real.log (24 / 36)) -
          ((12 / 36 : ℝ) * Real.log (12 / 36) + (24 / 36 : ℝ) * Real.log (24 / 36)) := by
        simp only [pairwiseMI, mutualInfo, rowMarg, colMarg, inducedJoint, Fin.sum_univ_two,
          Fin.sum_univ_three, P, hPval, hardMatrix, h0, h1, h2]
        norm_num; ring
      rw [h, hQpw]
    · left
      have h : pairwiseMI P (hardMatrix f) =
          (5 / 36 : ℝ) * Real.log (5 / 36) + (7 / 36 : ℝ) * Real.log (7 / 36) +
          (7 / 36 : ℝ) * Real.log (7 / 36) + (17 / 36 : ℝ) * Real.log (17 / 36) -
          ((12 / 36 : ℝ) * Real.log (12 / 36) + (24 / 36 : ℝ) * Real.log (24 / 36)) -
          ((12 / 36 : ℝ) * Real.log (12 / 36) + (24 / 36 : ℝ) * Real.log (24 / 36)) := by
        simp only [pairwiseMI, mutualInfo, rowMarg, colMarg, inducedJoint, Fin.sum_univ_two,
          Fin.sum_univ_three, P, hPval, hardMatrix, h0, h1, h2]
        norm_num; ring
      rw [h, hQpw]
    · left
      have h : pairwiseMI P (hardMatrix f) =
          (5 / 36 : ℝ) * Real.log (5 / 36) + (7 / 36 : ℝ) * Real.log (7 / 36) +
          (7 / 36 : ℝ) * Real.log (7 / 36) + (17 / 36 : ℝ) * Real.log (17 / 36) -
          ((12 / 36 : ℝ) * Real.log (12 / 36) + (24 / 36 : ℝ) * Real.log (24 / 36)) -
          ((12 / 36 : ℝ) * Real.log (12 / 36) + (24 / 36 : ℝ) * Real.log (24 / 36)) := by
        simp only [pairwiseMI, mutualInfo, rowMarg, colMarg, inducedJoint, Fin.sum_univ_two,
          Fin.sum_univ_three, P, hPval, hardMatrix, h0, h1, h2]
        norm_num; ring
      rw [h, hQpw]
    · right
      have h : pairwiseMI P (hardMatrix f) =
          (16 / 36 : ℝ) * Real.log (16 / 36) + (8 / 36 : ℝ) * Real.log (8 / 36) +
          (8 / 36 : ℝ) * Real.log (8 / 36) + (4 / 36 : ℝ) * Real.log (4 / 36) -
          ((24 / 36 : ℝ) * Real.log (24 / 36) + (12 / 36 : ℝ) * Real.log (12 / 36)) -
          ((24 / 36 : ℝ) * Real.log (24 / 36) + (12 / 36 : ℝ) * Real.log (12 / 36)) := by
        simp only [pairwiseMI, mutualInfo, rowMarg, colMarg, inducedJoint, Fin.sum_univ_two,
          Fin.sum_univ_three, P, hPval, hardMatrix, h0, h1, h2]
        norm_num; ring
      rw [h, hzero_case]
    · right
      simp only [pairwiseMI, mutualInfo, rowMarg, colMarg, inducedJoint, Fin.sum_univ_two,
        Fin.sum_univ_three, P, hPval, hardMatrix, h0, h1, h2]
      norm_num
  rw [hQcc]
  rcases hval_le with hle | h0
  · exact lt_of_le_of_lt hle hchain2
  · rw [h0]; exact hchain1

/-! ### 7. Corollary B: Open Problem B (Section 6.3 / Example 1 — Euclidean Boltzmann Distance Model) -/

/-- Normalized Euclidean Boltzmann probability matrix `P_{ij} ∝ exp(-σ ‖a_i - a_j‖₂)`. -/
noncomputable def boltzmannProb {N k : ℕ} (a : Fin N → Fin k → ℝ) (σ : ℝ) : Fin N → Fin N → ℝ :=
  let d : Fin N → Fin N → ℝ := fun i j => Real.sqrt (∑ r : Fin k, (a i r - a j r) ^ 2)
  let K : Fin N → Fin N → ℝ := fun i j => Real.exp (-σ * d i j)
  let S : ℝ := ∑ i : Fin N, ∑ j : Fin N, K i j
  fun i j => K i j / S

/-- **Step B1 (Gaussian Kernel PSD — Elementary Power Series, Zero Spectral Theory)**:
    For any points `a_1, ..., a_N ∈ ℝ^k` and any `u ≥ 0`, the Gaussian kernel matrix
    `G_{ij} = exp(-u ‖a_i - a_j‖₂^2)` is positive semidefinite. -/
lemma gaussian_kernel_psd {N k : ℕ} (a : Fin N → Fin k → ℝ) {u : ℝ} (hu : 0 ≤ u)
    (v : Fin N → ℝ) :
    0 ≤ ∑ i : Fin N, ∑ j : Fin N, v i * Real.exp (-u * ∑ r : Fin k, (a i r - a j r) ^ 2) * v j := by
  set c : Fin N → ℝ := fun i => v i * Real.exp (-u * ∑ r : Fin k, a i r ^ 2)
  set dot : Fin N → Fin N → ℝ := fun i j => ∑ r : Fin k, a i r * a j r
  have hfactor : ∀ i j : Fin N,
      v i * Real.exp (-u * ∑ r : Fin k, (a i r - a j r) ^ 2) * v j =
      c i * c j * Real.exp (2 * u * dot i j) := by
    intro i j
    dsimp only [c, dot]
    have hexp_eq :
        -u * ∑ r : Fin k, (a i r - a j r) ^ 2 =
        (-u * ∑ r : Fin k, a i r ^ 2) + (-u * ∑ r : Fin k, a j r ^ 2) +
          (2 * u * ∑ r : Fin k, a i r * a j r) := by
      have hsq : ∑ r : Fin k, (a i r - a j r) ^ 2 =
          (∑ r : Fin k, a i r ^ 2) + (∑ r : Fin k, a j r ^ 2) -
            2 * ∑ r : Fin k, a i r * a j r := by
        have hpt : ∀ r : Fin k, (a i r - a j r) ^ 2 =
            a i r ^ 2 + a j r ^ 2 - 2 * (a i r * a j r) := fun r => by ring
        simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [hsq]; ring
    rw [hexp_eq, Real.exp_add, Real.exp_add]
    ring
  simp_rw [hfactor]
  -- Expand exp(2 u dot(i, j)) as a convergent power series for each (i, j)
  have hhasSum_ij : ∀ i j : Fin N,
      HasSum (fun m : ℕ => c i * c j * ((2 * u * dot i j) ^ m / (m.factorial : ℝ)))
        (c i * c j * Real.exp (2 * u * dot i j)) := by
    intro i j
    have h0 := NormedSpace.expSeries_div_hasSum_exp (2 * u * dot i j)
    rw [Real.exp_eq_exp_ℝ]
    exact h0.mul_left (c i * c j)
  have hhasSum_tot :
      HasSum (fun m : ℕ => ∑ i : Fin N, ∑ j : Fin N,
          c i * c j * ((2 * u * dot i j) ^ m / (m.factorial : ℝ)))
        (∑ i : Fin N, ∑ j : Fin N, c i * c j * Real.exp (2 * u * dot i j)) :=
    hasSum_sum fun i _ => hasSum_sum fun j _ => hhasSum_ij i j
  rw [← hhasSum_tot.tsum_eq]
  refine tsum_nonneg fun m => ?_
  -- Show each degree-m term is a sum of squares over α : Fin m → Fin k
  have hterm_eq :
      (∑ i : Fin N, ∑ j : Fin N, c i * c j * ((2 * u * dot i j) ^ m / (m.factorial : ℝ))) =
      ((2 * u) ^ m / (m.factorial : ℝ)) *
        ∑ α : Fin m → Fin k, (∑ i : Fin N, c i * ∏ p : Fin m, a i (α p)) ^ 2 := by
    have hdot_pow : ∀ i j : Fin N,
        (dot i j) ^ m = ∑ α : Fin m → Fin k, (∏ p : Fin m, a i (α p)) * (∏ p : Fin m, a j (α p)) := by
      intro i j
      dsimp only [dot]
      rw [Finset.sum_pow']
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [Finset.prod_mul_distrib]
    have hinner : ∀ i j : Fin N,
        c i * c j * ((2 * u * dot i j) ^ m / (m.factorial : ℝ)) =
        ((2 * u) ^ m / (m.factorial : ℝ)) *
          ∑ α : Fin m → Fin k, (c i * ∏ p : Fin m, a i (α p)) * (c j * ∏ p : Fin m, a j (α p)) := by
      intro i j
      rw [mul_pow, hdot_pow i j]
      have : ((2 * u) ^ m * ∑ α : Fin m → Fin k, (∏ p, a i (α p)) * (∏ p, a j (α p))) / (m.factorial : ℝ) =
          ((2 * u) ^ m / (m.factorial : ℝ)) * ∑ α : Fin m → Fin k, (∏ p, a i (α p)) * (∏ p, a j (α p)) := by
        ring
      rw [this, ← mul_assoc, mul_comm (c i * c j), mul_assoc, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun α _ => by ring
    simp_rw [hinner, ← Finset.mul_sum]
    congr 1
    calc
      ∑ i : Fin N, ∑ j : Fin N, ∑ α : Fin m → Fin k,
          (c i * ∏ p : Fin m, a i (α p)) * (c j * ∏ p : Fin m, a j (α p))
          = ∑ i : Fin N, ∑ α : Fin m → Fin k, ∑ j : Fin N,
              (c i * ∏ p : Fin m, a i (α p)) * (c j * ∏ p : Fin m, a j (α p)) :=
        Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = ∑ α : Fin m → Fin k, ∑ i : Fin N, ∑ j : Fin N,
            (c i * ∏ p : Fin m, a i (α p)) * (c j * ∏ p : Fin m, a j (α p)) := Finset.sum_comm
      _ = ∑ α : Fin m → Fin k, (∑ i : Fin N, c i * ∏ p : Fin m, a i (α p)) ^ 2 := by
        refine Finset.sum_congr rfl fun α _ => ?_
        rw [sq, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => by rw [Finset.mul_sum]
  rw [hterm_eq]
  have hfac : 0 ≤ (2 * u) ^ m / (m.factorial : ℝ) := by positivity
  exact mul_nonneg hfac (Finset.sum_nonneg fun α _ => sq_nonneg _)

/-- **Step B2a (Glasser / Gaussian Subordination Integral)**:
    For every `γ ≥ 0`, `∫ t in Ioi 0, exp(-(t - γ / t)^2) = √π / 2`. -/
lemma integral_exp_sub_inv_sq {γ : ℝ} (hγ : 0 ≤ γ) :
    ∫ t in Set.Ioi (0 : ℝ), Real.exp (-(t - γ / t) ^ 2) = Real.sqrt Real.pi / 2 := by
  -- First prove the base half-Gaussian integral ∫_{0}^∞ exp(-t^2) dt = √π / 2
  have hbase : ∫ t in Set.Ioi (0 : ℝ), Real.exp (-t ^ 2) = Real.sqrt Real.pi / 2 := by
    have hfull : ∫ x : ℝ, Real.exp (-x ^ 2) = Real.sqrt Real.pi := by
      have h := integral_gaussian (1 : ℝ)
      simpa using h
    have hint : MeasureTheory.Integrable (fun x : ℝ => Real.exp (-x ^ 2)) := by
      simpa using integrable_exp_neg_mul_sq (show (0 : ℝ) < 1 by norm_num)
    have hsplit : ∫ x : ℝ, Real.exp (-x ^ 2) =
        (∫ x in Set.Iic (0 : ℝ), Real.exp (-x ^ 2)) +
        (∫ x in Set.Ioi (0 : ℝ), Real.exp (-x ^ 2)) := by
      have h1 := MeasureTheory.integral_add_compl (s := Set.Iic (0 : ℝ)) measurableSet_Iic hint
      have hcompl : (Set.Iic (0 : ℝ))ᶜ = Set.Ioi (0 : ℝ) := Set.compl_Iic
      rw [hcompl] at h1
      exact h1.symm
    have hsym : ∫ x in Set.Iic (0 : ℝ), Real.exp (-x ^ 2) =
        ∫ x in Set.Ioi (0 : ℝ), Real.exp (-x ^ 2) := by
      have himg : (fun x : ℝ => -x) '' Set.Ioi (0 : ℝ) = Set.Iio (0 : ℝ) := by
        ext y; simp only [Set.mem_image, Set.mem_Ioi, Set.mem_Iio]
        constructor
        · rintro ⟨x, hx, rfl⟩; linarith
        · intro hy; exact ⟨-y, by linarith, by ring⟩
      have hchg := MeasureTheory.integral_image_eq_integral_abs_deriv_smul
        (s := Set.Ioi (0 : ℝ)) measurableSet_Ioi (f := fun x : ℝ => -x) (f' := fun _ => (-1 : ℝ))
        (fun x _ => (hasDerivAt_neg x).hasDerivWithinAt)
        (fun x _ y _ h => neg_inj.mp h) (fun x => Real.exp (-x ^ 2))
      rw [himg] at hchg
      have hIio : ∫ x in Set.Iic (0 : ℝ), Real.exp (-x ^ 2) =
          ∫ x in Set.Iio (0 : ℝ), Real.exp (-x ^ 2) :=
        MeasureTheory.integral_Iic_eq_integral_Iio
      rw [hIio, hchg]
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
      simp
    linarith
  rcases eq_or_lt_of_le hγ with rfl | hγpos
  · simpa using hbase
  · -- Case γ > 0:
    -- (1) Change of variables u(t) = t - γ/t : Ioi 0 → univ gives
    --     ∫_{Ioi 0} (1 + γ/t^2) exp(-(t - γ/t)^2) dt = ∫_ℝ exp(-u^2) du = √π
    set u : ℝ → ℝ := fun t => t - γ / t
    set u' : ℝ → ℝ := fun t => 1 + γ / t ^ 2
    have hu_deriv : ∀ t ∈ Set.Ioi (0 : ℝ), HasDerivWithinAt u (u' t) (Set.Ioi 0) t := by
      intro t ht
      have htne : t ≠ 0 := ne_of_gt ht
      have h1 : HasDerivAt (fun s => γ / s) (-γ / t ^ 2) t := by
        have hinv := hasDerivAt_inv htne
        convert hinv.const_mul γ using 1
        · funext s; rw [div_eq_mul_inv]
        · ring
      have hd := (hasDerivAt_id t).sub h1
      convert hd.hasDerivWithinAt using 1
      · funext s; simp [u]
      · dsimp [u']; ring
    have hu_inj : Set.InjOn u (Set.Ioi (0 : ℝ)) := by
      intro x hx y hy hxy
      have hx0 : 0 < x := hx
      have hy0 : 0 < y := hy
      have hdiff : (x - y) * (1 + γ / (x * y)) = 0 := by
        have h1 : x - γ / x = y - γ / y := hxy
        have h2 : (x - y) + (γ / y - γ / x) = 0 := by linarith
        have h3 : (x - y) * (1 + γ / (x * y)) = (x - y) + (γ / y - γ / x) := by
          field_simp [hx0.ne', hy0.ne']
        linarith
      have hpos : 0 < 1 + γ / (x * y) := by positivity
      rcases mul_eq_zero.mp hdiff with h0 | h0
      · linarith
      · linarith
    have hu_img : u '' Set.Ioi (0 : ℝ) = Set.univ := by
      ext y
      simp only [Set.mem_image, Set.mem_Ioi, Set.mem_univ, iff_true]
      set t : ℝ := (y + Real.sqrt (y ^ 2 + 4 * γ)) / 2
      have hdisc : y ^ 2 < y ^ 2 + 4 * γ := by linarith
      have hsqrt_gt : |y| < Real.sqrt (y ^ 2 + 4 * γ) := by
        rw [← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_lt_sqrt (sq_nonneg y) hdisc
      have ht_pos : 0 < t := by
        dsimp [t]
        have : -y ≤ |y| := neg_le_abs y
        linarith
      refine ⟨t, ht_pos, ?_⟩
      dsimp [u, t]
      have hsq : Real.sqrt (y ^ 2 + 4 * γ) ^ 2 = y ^ 2 + 4 * γ :=
        Real.sq_sqrt (by positivity)
      have hnum_ne : y + Real.sqrt (y ^ 2 + 4 * γ) ≠ 0 := by dsimp [t] at ht_pos; linarith
      field_simp [hnum_ne]
      nlinarith
    have hsum_int :
        ∫ t in Set.Ioi (0 : ℝ), (1 + γ / t ^ 2) * Real.exp (-(t - γ / t) ^ 2) = Real.sqrt Real.pi := by
      have hchg := MeasureTheory.integral_image_eq_integral_abs_deriv_smul
        measurableSet_Ioi hu_deriv hu_inj (fun y : ℝ => Real.exp (-y ^ 2))
      rw [hu_img, MeasureTheory.setIntegral_univ] at hchg
      have hfull : ∫ y : ℝ, Real.exp (-y ^ 2) = Real.sqrt Real.pi := by
        simpa using integral_gaussian (1 : ℝ)
      rw [hfull] at hchg
      rw [hchg]
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
      have hpos : 0 < 1 + γ / t ^ 2 := by positivity
      simp [u, u', abs_of_pos hpos]
    -- (2) Change of variables φ(t) = γ / t : Ioi 0 → Ioi 0 gives
    --     ∫_{Ioi 0} (γ / t^2) exp(-(t - γ/t)^2) dt = ∫_{Ioi 0} exp(-(t - γ/t)^2) dt
    have hsym_int :
        ∫ t in Set.Ioi (0 : ℝ), (γ / t ^ 2) * Real.exp (-(t - γ / t) ^ 2) =
        ∫ t in Set.Ioi (0 : ℝ), Real.exp (-(t - γ / t) ^ 2) := by
      set φ : ℝ → ℝ := fun t => γ / t
      set φ' : ℝ → ℝ := fun t => -γ / t ^ 2
      have hφ_deriv : ∀ t ∈ Set.Ioi (0 : ℝ), HasDerivWithinAt φ (φ' t) (Set.Ioi 0) t := by
        intro t ht
        have hinv := hasDerivAt_inv (ne_of_gt (Set.mem_Ioi.mp ht))
        have hd : HasDerivAt φ (φ' t) t := by
          convert hinv.const_mul γ using 1
          · funext s; simp [φ, div_eq_mul_inv]
          · dsimp [φ']; ring
        exact hd.hasDerivWithinAt
      have hφ_inj : Set.InjOn φ (Set.Ioi (0 : ℝ)) := by
        intro x hx y hy hxy
        have hx0 : 0 < x := hx
        have hy0 : 0 < y := hy
        have h1 : γ / x = γ / y := hxy
        have h2 : γ * y = γ * x := by
          have := (div_eq_div_iff hx0.ne' hy0.ne').mp h1
          linarith
        nlinarith
      have hφ_img : φ '' Set.Ioi (0 : ℝ) = Set.Ioi (0 : ℝ) := by
        ext y
        simp only [Set.mem_image, Set.mem_Ioi, φ]
        constructor
        · rintro ⟨x, hx, rfl⟩; exact div_pos hγpos hx
        · intro hy; exact ⟨γ / y, div_pos hγpos hy, by field_simp [hy.ne']⟩
      have hchg := MeasureTheory.integral_image_eq_integral_abs_deriv_smul
        measurableSet_Ioi hφ_deriv hφ_inj (fun s : ℝ => Real.exp (-(s - γ / s) ^ 2))
      rw [hφ_img] at hchg
      rw [hchg]
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
      have ht0 : 0 < t := ht
      have habs : |φ' t| = γ / t ^ 2 := by
        dsimp [φ']
        rw [neg_div, abs_neg, abs_of_pos (by positivity)]
      have harg : (γ / t - γ / (γ / t)) ^ 2 = (t - γ / t) ^ 2 := by
        have h1 : γ / (γ / t) = t := by field_simp [hγpos.ne', ht0.ne']
        rw [h1]; ring
      simp only [smul_eq_mul, habs, φ, harg]
    -- (3) Integrability of both pieces on Ioi 0 (dominated by (1 + γ/t^2) * exp(-(t - γ/t)^2))
    have hint_sum : MeasureTheory.IntegrableOn
        (fun t => (1 + γ / t ^ 2) * Real.exp (-(t - γ / t) ^ 2)) (Set.Ioi 0) := by
      have hgauss : MeasureTheory.IntegrableOn (fun y : ℝ => Real.exp (-y ^ 2)) (u '' Set.Ioi 0) := by
        rw [hu_img, MeasureTheory.integrableOn_univ]
        simpa using integrable_exp_neg_mul_sq (show (0 : ℝ) < 1 by norm_num)
      have hback := (MeasureTheory.integrableOn_image_iff_integrableOn_abs_deriv_smul
        measurableSet_Ioi hu_deriv hu_inj (g := fun y : ℝ => Real.exp (-y ^ 2))).mp hgauss
      refine hback.congr_fun (fun t ht => ?_) measurableSet_Ioi
      have hpos : 0 < 1 + γ / t ^ 2 := by positivity
      simp [u, u', abs_of_pos hpos]
    have hcont1 : ContinuousOn (fun t : ℝ => Real.exp (-(t - γ / t) ^ 2)) (Set.Ioi 0) := by
      refine Real.continuous_exp.comp_continuousOn (ContinuousOn.neg (ContinuousOn.pow ?_ 2))
      exact continuousOn_id.sub (continuousOn_const.div continuousOn_id fun t ht => ne_of_gt (Set.mem_Ioi.mp ht))
    have hcont2 : ContinuousOn (fun t : ℝ => (γ / t ^ 2) * Real.exp (-(t - γ / t) ^ 2)) (Set.Ioi 0) := by
      refine ContinuousOn.mul ?_ hcont1
      exact continuousOn_const.div (continuousOn_id.pow 2) fun t ht => pow_ne_zero 2 (ne_of_gt ht)
    have hint1 : MeasureTheory.IntegrableOn (fun t => Real.exp (-(t - γ / t) ^ 2)) (Set.Ioi 0) := by
      refine hint_sum.mono' (hcont1.aestronglyMeasurable measurableSet_Ioi) ?_
      filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with t ht
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      have hge : 1 ≤ 1 + γ / t ^ 2 := by
        have : 0 ≤ γ / t ^ 2 := by positivity
        linarith
      nlinarith [Real.exp_pos (-(t - γ / t) ^ 2)]
    have hint2 : MeasureTheory.IntegrableOn
        (fun t => (γ / t ^ 2) * Real.exp (-(t - γ / t) ^ 2)) (Set.Ioi 0) := by
      refine hint_sum.mono' (hcont2.aestronglyMeasurable measurableSet_Ioi) ?_
      filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with t ht
      have hnn : 0 ≤ (γ / t ^ 2) * Real.exp (-(t - γ / t) ^ 2) := by positivity
      rw [Real.norm_of_nonneg hnn]
      nlinarith [Real.exp_pos (-(t - γ / t) ^ 2)]
    have hadd :
        ∫ t in Set.Ioi (0 : ℝ), (1 + γ / t ^ 2) * Real.exp (-(t - γ / t) ^ 2) =
        (∫ t in Set.Ioi (0 : ℝ), Real.exp (-(t - γ / t) ^ 2)) +
        (∫ t in Set.Ioi (0 : ℝ), (γ / t ^ 2) * Real.exp (-(t - γ / t) ^ 2)) := by
      rw [← MeasureTheory.integral_add hint1 hint2]
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun t _ => by ring
    linarith

/-- **Step B2b (Subordination Integral Identity)**:
    For every `σ > 0` and `d ≥ 0`:
    `exp(-σ d) = (σ / √π) * ∫ s in Ioi 0, s^(-2) * exp(-σ^2 / (4 s^2)) * exp(-s^2 d^2)`. -/
lemma subordination_exp_neg {σ d : ℝ} (hσ : 0 < σ) (hd : 0 ≤ d) :
    Real.exp (-σ * d) =
      (σ / Real.sqrt Real.pi) *
        ∫ s in Set.Ioi (0 : ℝ), (1 / s ^ 2) * Real.exp (-σ ^ 2 / (4 * s ^ 2)) * Real.exp (-s ^ 2 * d ^ 2) := by
  set ψ : ℝ → ℝ := fun s => σ / (2 * s)
  set ψ' : ℝ → ℝ := fun s => -σ / (2 * s ^ 2)
  have hψ_deriv : ∀ s ∈ Set.Ioi (0 : ℝ), HasDerivWithinAt ψ (ψ' s) (Set.Ioi 0) s := by
    intro s hs
    have hinv := hasDerivAt_inv (ne_of_gt (Set.mem_Ioi.mp hs))
    have hd1 : HasDerivAt ψ (ψ' s) s := by
      convert hinv.const_mul (σ / 2) using 1
      · funext x; simp [ψ]; ring
      · dsimp [ψ']; ring
    exact hd1.hasDerivWithinAt
  have hψ_inj : Set.InjOn ψ (Set.Ioi (0 : ℝ)) := by
    intro x hx y hy hxy
    have hx0 : 0 < x := hx
    have hy0 : 0 < y := hy
    have h1 : σ / (2 * x) = σ / (2 * y) := hxy
    have h2 : σ * (2 * y) = σ * (2 * x) :=
      (div_eq_div_iff (by positivity) (by positivity)).mp h1
    nlinarith
  have hψ_img : ψ '' Set.Ioi (0 : ℝ) = Set.Ioi (0 : ℝ) := by
    ext t
    simp only [Set.mem_image, Set.mem_Ioi, ψ]
    constructor
    · rintro ⟨s, hs, rfl⟩; positivity
    · intro ht; exact ⟨σ / (2 * t), by positivity, by field_simp [ht.ne']⟩
  have hchg := MeasureTheory.integral_image_eq_integral_abs_deriv_smul
    measurableSet_Ioi hψ_deriv hψ_inj (fun t : ℝ => Real.exp (-(t - (σ * d / 2) / t) ^ 2))
  rw [hψ_img, integral_exp_sub_inv_sq (by positivity)] at hchg
  have hrew :
      ∫ s in Set.Ioi (0 : ℝ), |ψ' s| • Real.exp (-(ψ s - (σ * d / 2) / ψ s) ^ 2) =
      (σ / 2) * Real.exp (σ * d) *
        ∫ s in Set.Ioi (0 : ℝ), (1 / s ^ 2) * Real.exp (-σ ^ 2 / (4 * s ^ 2)) * Real.exp (-s ^ 2 * d ^ 2) := by
    rw [← MeasureTheory.integral_const_mul]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
    have hs0 : 0 < s := hs
    have habs : |ψ' s| = σ / (2 * s ^ 2) := by
      dsimp [ψ']
      rw [neg_div, abs_neg, abs_of_pos (by positivity)]
    have hexp : -(ψ s - (σ * d / 2) / ψ s) ^ 2 = σ * d + (-σ ^ 2 / (4 * s ^ 2) + -s ^ 2 * d ^ 2) := by
      dsimp [ψ]
      field_simp [hσ.ne', hs0.ne']
      ring
    simp only [smul_eq_mul, habs, hexp, Real.exp_add]
    ring
  rw [hrew] at hchg
  have hsqrt_pos : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hexp_inv : Real.exp (-σ * d) * Real.exp (σ * d) = 1 := by
    rw [← Real.exp_add]; simp
  calc
    Real.exp (-σ * d)
        = Real.exp (-σ * d) * ((2 / Real.sqrt Real.pi) * (Real.sqrt Real.pi / 2)) := by
      field_simp [hsqrt_pos.ne']
    _ = Real.exp (-σ * d) * ((2 / Real.sqrt Real.pi) *
          ((σ / 2) * Real.exp (σ * d) *
            ∫ s in Set.Ioi (0 : ℝ), (1 / s ^ 2) * Real.exp (-σ ^ 2 / (4 * s ^ 2)) * Real.exp (-s ^ 2 * d ^ 2))) := by
      rw [hchg]
    _ = (Real.exp (-σ * d) * Real.exp (σ * d)) * (σ / Real.sqrt Real.pi) *
          ∫ s in Set.Ioi (0 : ℝ), (1 / s ^ 2) * Real.exp (-σ ^ 2 / (4 * s ^ 2)) * Real.exp (-s ^ 2 * d ^ 2) := by
      ring
    _ = (σ / Real.sqrt Real.pi) *
          ∫ s in Set.Ioi (0 : ℝ), (1 / s ^ 2) * Real.exp (-σ ^ 2 / (4 * s ^ 2)) * Real.exp (-s ^ 2 * d ^ 2) := by
      rw [hexp_inv, one_mul]

/-- **Corollary B (Resolution of Open Problem B — Section 6.3 / Example 1, Euclidean Boltzmann Model)**:
    For ANY `N, M ≥ 1`, ANY Euclidean dimension `k`, ANY points `a_1, ..., a_N ∈ ℝ^k`, and ANY
    `σ > 0`, the Boltzmann distance probability matrix `P_{ij} ∝ exp(-σ ‖a_i - a_j‖₂)` is symmetric,
    positive, and positive semidefinite — hence hard (deterministic) pairwise clusters ALWAYS
    globally maximize mutual information! -/
theorem boltzmann_euclidean_hard_clusters_optimal {N k M : ℕ} (hN : 0 < N) (hM : 0 < M)
    (a : Fin N → Fin k → ℝ) {σ : ℝ} (hσ : 0 < σ) :
    ∀ W : Fin N → Fin M → ℝ, IsRowStochastic W →
      ∃ V : Fin N → Fin M → ℝ, IsDeterministic V ∧
        pairwiseMI (boltzmannProb a σ) W ≤ pairwiseMI (boltzmannProb a σ) V := by
  haveI : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  set d : Fin N → Fin N → ℝ := fun i j => Real.sqrt (∑ r : Fin k, (a i r - a j r) ^ 2)
  set K : Fin N → Fin N → ℝ := fun i j => Real.exp (-σ * d i j)
  set S : ℝ := ∑ i : Fin N, ∑ j : Fin N, K i j
  have hS_pos : 0 < S :=
    Finset.sum_pos (fun i _ => Finset.sum_pos (fun j _ => Real.exp_pos _) Finset.univ_nonempty)
      Finset.univ_nonempty
  have hd_symm : ∀ i j, d i j = d j i := by
    intro i j
    dsimp [d]
    congr 1
    refine Finset.sum_congr rfl fun r _ => by ring
  have hP : IsSymmPSDProb (boltzmannProb a σ) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro i j
      change K i j / S = K j i / S
      rw [show K i j = K j i by dsimp [K]; rw [hd_symm i j]]
    · intro i j
      change 0 ≤ K i j / S
      exact div_nonneg (Real.exp_pos _).le hS_pos.le
    · change ∑ i : Fin N, ∑ j : Fin N, K i j / S = 1
      simp_rw [← Finset.sum_div]
      exact div_self hS_pos.ne'
    · intro v
      change 0 ≤ ∑ i : Fin N, ∑ j : Fin N, v i * (K i j / S) * v j
      have hfactor : ∑ i : Fin N, ∑ j : Fin N, v i * (K i j / S) * v j =
          (∑ i : Fin N, ∑ j : Fin N, v i * K i j * v j) / S := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [hfactor]
      refine div_nonneg ?_ hS_pos.le
      -- Integrability of the dominating weight w(s) = (1/s^2) exp(-σ^2 / (4 s^2)) on Ioi 0
      have hint_w : MeasureTheory.IntegrableOn
          (fun s : ℝ => (1 / s ^ 2) * Real.exp (-σ ^ 2 / (4 * s ^ 2))) (Set.Ioi 0) := by
        set ψ : ℝ → ℝ := fun s => σ / (2 * s)
        set ψ' : ℝ → ℝ := fun s => -σ / (2 * s ^ 2)
        have hψ_deriv : ∀ s ∈ Set.Ioi (0 : ℝ), HasDerivWithinAt ψ (ψ' s) (Set.Ioi 0) s := by
          intro s hs
          have hinv := hasDerivAt_inv (ne_of_gt (Set.mem_Ioi.mp hs))
          have hd1 : HasDerivAt ψ (ψ' s) s := by
            convert hinv.const_mul (σ / 2) using 1
            · funext x; simp [ψ]; ring
            · dsimp [ψ']; ring
          exact hd1.hasDerivWithinAt
        have hψ_inj : Set.InjOn ψ (Set.Ioi (0 : ℝ)) := by
          intro x hx y hy hxy
          have hx0 : 0 < x := hx
          have hy0 : 0 < y := hy
          have h2 : σ * (2 * y) = σ * (2 * x) :=
            (div_eq_div_iff (by positivity) (by positivity)).mp hxy
          nlinarith
        have hψ_img : ψ '' Set.Ioi (0 : ℝ) = Set.Ioi (0 : ℝ) := by
          ext t; simp only [Set.mem_image, Set.mem_Ioi, ψ]
          constructor
          · rintro ⟨s, hs, rfl⟩; positivity
          · intro ht; exact ⟨σ / (2 * t), by positivity, by field_simp [ht.ne']⟩
        have hgauss : MeasureTheory.IntegrableOn (fun t : ℝ => Real.exp (-t ^ 2)) (ψ '' Set.Ioi 0) := by
          rw [hψ_img]
          exact (by simpa using integrable_exp_neg_mul_sq (show (0 : ℝ) < 1 by norm_num) :
            MeasureTheory.Integrable (fun t : ℝ => Real.exp (-t ^ 2))).integrableOn
        have hback := (MeasureTheory.integrableOn_image_iff_integrableOn_abs_deriv_smul
          measurableSet_Ioi hψ_deriv hψ_inj (g := fun t : ℝ => Real.exp (-t ^ 2))).mp hgauss
        have hscaled : MeasureTheory.IntegrableOn
            (fun x => 2 / σ * (|ψ' x| • Real.exp (-ψ x ^ 2))) (Set.Ioi 0) :=
          hback.const_mul (2 / σ)
        refine MeasureTheory.IntegrableOn.congr_fun hscaled (fun s hs => ?_) measurableSet_Ioi
        have hs0 : 0 < s := hs
        have habs : |ψ' s| = σ / (2 * s ^ 2) := by
          dsimp [ψ']; rw [neg_div, abs_neg, abs_of_pos (by positivity)]
        have hexp : -(ψ s) ^ 2 = -σ ^ 2 / (4 * s ^ 2) := by
          dsimp [ψ]; field_simp [hs0.ne']; ring
        simp only [smul_eq_mul, habs, hexp]
        field_simp [hσ.ne', hs0.ne']
      have hint_term : ∀ i j : Fin N, MeasureTheory.IntegrableOn
          (fun s : ℝ => v i * ((1 / s ^ 2) * Real.exp (-σ ^ 2 / (4 * s ^ 2)) *
            Real.exp (-s ^ 2 * d i j ^ 2)) * v j) (Set.Ioi 0) := by
        intro i j
        have hcont : ContinuousOn
            (fun s : ℝ => v i * ((1 / s ^ 2) * Real.exp (-σ ^ 2 / (4 * s ^ 2)) *
              Real.exp (-s ^ 2 * d i j ^ 2)) * v j) (Set.Ioi 0) := by
          refine ContinuousOn.mul (ContinuousOn.mul continuousOn_const ?_) continuousOn_const
          refine ContinuousOn.mul (ContinuousOn.mul ?_ ?_) ?_
          · exact continuousOn_const.div (continuousOn_id.pow 2)
              fun s hs => pow_ne_zero 2 (ne_of_gt (Set.mem_Ioi.mp hs))
          · refine Real.continuous_exp.comp_continuousOn ?_
            exact continuousOn_const.div (continuousOn_const.mul (continuousOn_id.pow 2))
              fun s hs => mul_ne_zero (show (4 : ℝ) ≠ 0 by norm_num)
                (pow_ne_zero 2 (ne_of_gt (Set.mem_Ioi.mp hs)))
          · exact Real.continuous_exp.comp_continuousOn
              ((continuousOn_id.pow 2).neg.mul continuousOn_const)
        refine (hint_w.const_mul (|v i| * |v j|)).mono' (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
        filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with s hs
        have hnn : 0 ≤ (1 / s ^ 2) * Real.exp (-σ ^ 2 / (4 * s ^ 2)) := by positivity
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul,
            abs_of_nonneg hnn, abs_of_pos (Real.exp_pos _)]
        have hexp_le : Real.exp (-s ^ 2 * d i j ^ 2) ≤ 1 := by
          rw [Real.exp_le_one_iff]; nlinarith [sq_nonneg s, sq_nonneg (d i j)]
        have hvv : 0 ≤ |v i| * |v j| := by positivity
        calc
          |v i| * ((1 / s ^ 2) * Real.exp (-σ ^ 2 / (4 * s ^ 2)) * Real.exp (-s ^ 2 * d i j ^ 2)) * |v j|
              = (|v i| * |v j|) * ((1 / s ^ 2) * Real.exp (-σ ^ 2 / (4 * s ^ 2))) *
                  Real.exp (-s ^ 2 * d i j ^ 2) := by ring
          _ ≤ (|v i| * |v j|) * ((1 / s ^ 2) * Real.exp (-σ ^ 2 / (4 * s ^ 2))) * 1 := by
            gcongr
          _ = (|v i| * |v j|) * ((1 / s ^ 2) * Real.exp (-σ ^ 2 / (4 * s ^ 2))) := mul_one _
      -- Apply subordination_exp_neg to every (i, j) and pull the finite double sum inside the integral
      have hsub_tot :
          ∑ i : Fin N, ∑ j : Fin N, v i * K i j * v j =
          (σ / Real.sqrt Real.pi) *
            ∫ s in Set.Ioi (0 : ℝ),
              ((1 / s ^ 2) * Real.exp (-σ ^ 2 / (4 * s ^ 2))) *
                (∑ i : Fin N, ∑ j : Fin N, v i * Real.exp (-s ^ 2 * ∑ r : Fin k, (a i r - a j r) ^ 2) * v j) := by
        have hpt : ∀ i j : Fin N,
            v i * K i j * v j = (σ / Real.sqrt Real.pi) *
              ∫ s in Set.Ioi (0 : ℝ),
                v i * ((1 / s ^ 2) * Real.exp (-σ ^ 2 / (4 * s ^ 2)) *
                  Real.exp (-s ^ 2 * d i j ^ 2)) * v j := by
          intro i j
          have hs := subordination_exp_neg hσ (Real.sqrt_nonneg (∑ r : Fin k, (a i r - a j r) ^ 2))
          change v i * Real.exp (-σ * d i j) * v j = _
          rw [hs]
          have hpull :
              ∫ s in Set.Ioi (0 : ℝ),
                v i * ((1 / s ^ 2) * Real.exp (-σ ^ 2 / (4 * s ^ 2)) *
                  Real.exp (-s ^ 2 * d i j ^ 2)) * v j =
              (v i * v j) *
                ∫ s in Set.Ioi (0 : ℝ),
                  (1 / s ^ 2) * Real.exp (-σ ^ 2 / (4 * s ^ 2)) * Real.exp (-s ^ 2 * d i j ^ 2) := by
            rw [← MeasureTheory.integral_const_mul]
            refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun s _ => by ring
          rw [hpull]; ring
        simp_rw [hpt, ← Finset.mul_sum]
        congr 1
        have hinner : ∀ i : Fin N,
            (∑ j : Fin N, ∫ s in Set.Ioi (0 : ℝ),
              v i * ((1 / s ^ 2) * Real.exp (-σ ^ 2 / (4 * s ^ 2)) *
                Real.exp (-s ^ 2 * d i j ^ 2)) * v j) =
            ∫ s in Set.Ioi (0 : ℝ), ∑ j : Fin N,
              v i * ((1 / s ^ 2) * Real.exp (-σ ^ 2 / (4 * s ^ 2)) *
                Real.exp (-s ^ 2 * d i j ^ 2)) * v j := fun i =>
          (MeasureTheory.integral_finsetSum _ fun j _ => hint_term i j).symm
        simp_rw [hinner]
        rw [← MeasureTheory.integral_finsetSum _ fun i _ =>
              MeasureTheory.integrable_finsetSum _ fun j _ => hint_term i j]
        refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun s _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hdsq : d i j ^ 2 = ∑ r : Fin k, (a i r - a j r) ^ 2 :=
          Real.sq_sqrt (Finset.sum_nonneg fun r _ => sq_nonneg _)
        rw [hdsq]
        ring
      rw [hsub_tot]
      refine mul_nonneg (div_nonneg hσ.le (Real.sqrt_nonneg _)) ?_
      refine MeasureTheory.setIntegral_nonneg measurableSet_Ioi fun s _ => ?_
      exact mul_nonneg (by positivity) (gaussian_kernel_psd a (sq_nonneg s) v)
  exact hard_clusters_maximize_pairwise_MI hN hM (boltzmannProb a σ) hP

end FORM21145
