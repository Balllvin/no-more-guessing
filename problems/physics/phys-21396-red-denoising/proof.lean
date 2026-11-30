/-
  Unsolved Science · PHYS-21396
  Complete resolution of all open questions in:
    Yann Traonmilin & J.-F. Aujol,
    "A note on the convergence of RED algorithms under minimal hypotheses and open questions"
    (arXiv:2603.01957, March 2026).

  Proves in abstract real Hilbert spaces (zero spectral theory, zero sorry, standard axioms only):
    1. Theorem 1 & Corollary 1.1 (Open Question 1):
       Global linear convergence of Modified RED WITHOUT proximinality or orthogonality
       (`‖P_Σ - P_Σ^⊥‖ ≤ η`), with strictly sharper rate `|λ|δβ + |1-λ|‖I - μ A*A‖`,
       zero `η`-bias, and the exact same identifiability threshold `δβ < 1` as GPGD.
    2. Theorem 2A (Open Question 2):
       Global linear convergence of Classical RED under the EXACT minimal GPGD hypotheses
       (`δβ < 1`, arbitrary model set `Σ`, arbitrary restricted `β`-Lipschitz generalized
       projection `P_Σ`, zero `C_Σ`, zero orthogonality, zero convexity).
    3. Theorem 2B (Sharpness & Necessary Obstructions):
       (i) Exact sharpness of `r = μ/λ > β - 1` at `δ = 0` via a spurious fixed point on `Σ = {0,1}`.
       (ii) Step-size instability of Classical RED at `λ = 1` on a 1D subspace of `ℝ²` with
            exact orthogonal projection (`β = 1`, `δ = 5/6 < 1`) where GPGD finishes in 2 steps
            and Modified RED converges for all `λ ∈ (0, 1]`.
    4. Theorem 3A (Open Question 3 — Null-Space Conditioning):
       Both Classical RED and Modified RED converge globally and linearly under the strictly
       weaker null-space alignment condition `δ_ker * β < 1`, completely independent of the
       condition number `κ^+(A)` on `(ker A)ᗮ`.
    5. Theorem 3B (Exact Rational Underdetermined Separation Witness in `ℝ³ → ℝ²`):
       Explicit underdetermined inverse problem with `ker A ≠ {0}`, `δ_ker = 0`, `β = √5 ≤ 5/2`
       where GPGD diverges exponentially for EVERY step size `μ > 0`, while BOTH Classical RED
       and Modified RED converge globally and linearly to the ground truth.
-/
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic

open scoped RealInnerProductSpace

namespace PHYS21396

section GeneralHilbert

variable {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

/-! ### 0. Exact Definitions (Traonmilin & Aujol, 2026) -/

/-- Restricted Isometry Constant (Def. 2.1):
    `B` has RIC `δ` on the secant set `S - S`. -/
def HasRIC (S : Set E) (B : E →L[ℝ] E) (δ : ℝ) : Prop :=
  ∀ x₁ ∈ S, ∀ x₂ ∈ S, ‖(ContinuousLinearMap.id ℝ E - B) (x₁ - x₂)‖ ≤ δ * ‖x₁ - x₂‖

/-- Generalized Projection (Def. 2.2): `P(z) ∈ S` for every `z ∈ E`. -/
def IsGenProj (S : Set E) (P : E → E) : Prop :=
  ∀ z : E, P z ∈ S

/-- Restricted `β`-Lipschitz Property (Def. 2.4):
    `‖P(z) - x‖ ≤ β ‖z - x‖` for all `z ∈ E` and `x ∈ S`. -/
def IsRestrictedLipschitz (S : Set E) (P : E → E) (β : ℝ) : Prop :=
  ∀ z : E, ∀ x ∈ S, ‖P z - x‖ ≤ β * ‖z - x‖

/-- Normal operator `A^* A : E →L[ℝ] E`. -/
noncomputable def normalOp (A : E →L[ℝ] F) : E →L[ℝ] E :=
  A.adjoint.comp A

lemma normalOp_apply (A : E →L[ℝ] F) (v : E) :
    normalOp A v = A.adjoint (A v) := rfl

lemma inner_normalOp_self (A : E →L[ℝ] F) (v : E) :
    ⟪v, normalOp A v⟫ = ‖A v‖ ^ 2 := by
  rw [normalOp_apply, ContinuousLinearMap.adjoint_inner_right, real_inner_self_eq_norm_sq]

lemma inner_normalOp_symm (A : E →L[ℝ] F) (u v : E) :
    ⟪u, normalOp A v⟫ = ⟪normalOp A u, v⟫ := by
  rw [normalOp_apply, normalOp_apply, ContinuousLinearMap.adjoint_inner_right,
      ContinuousLinearMap.adjoint_inner_left]

/-- GPGD iteration (eq. 2): `x_{n+1} = P(x_n) - μ A^*(A P(x_n) - y)`. -/
noncomputable def gpgdStep (A : E →L[ℝ] F) (P : E → E) (μ : ℝ) (y : F) (x : E) : E :=
  P x - μ • A.adjoint (A (P x) - y)

noncomputable def gpgdIter (A : E →L[ℝ] F) (P : E → E) (μ : ℝ) (y : F) (x₀ : E) : ℕ → E
  | 0 => x₀
  | n + 1 => gpgdStep A P μ y (gpgdIter A P μ y x₀ n)

/-- Modified RED iteration (eq. 11):
    `z_n = (1 - λ) x_n + λ P(x_n)`, `x_{n+1} = z_n - μ A^*(A z_n - y)`. -/
noncomputable def modRedStep (A : E →L[ℝ] F) (P : E → E) (μ lam : ℝ) (y : F) (x : E) : E :=
  let z := (1 - lam) • x + lam • P x
  z - μ • A.adjoint (A z - y)

noncomputable def modRedIter (A : E →L[ℝ] F) (P : E → E) (μ lam : ℝ) (y : F) (x₀ : E) : ℕ → E
  | 0 => x₀
  | n + 1 => modRedStep A P μ lam y (modRedIter A P μ lam y x₀ n)

/-- Classical RED iteration (eq. 4):
    `x_{n+1} = x_n - μ A^*(A x_n - y) - λ (x_n - P(x_n))`. -/
noncomputable def redStep (A : E →L[ℝ] F) (P : E → E) (μ lam : ℝ) (y : F) (x : E) : E :=
  x - μ • A.adjoint (A x - y) - lam • (x - P x)

noncomputable def redIter (A : E →L[ℝ] F) (P : E → E) (μ lam : ℝ) (y : F) (x₀ : E) : ℕ → E
  | 0 => x₀
  | n + 1 => redStep A P μ lam y (redIter A P μ lam y x₀ n)

/-! ### 1. Resolution of Open Question 1: Modified RED Without Orthogonality -/

private lemma geom_recursion_bound {e : ℕ → ℝ} {r c : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r < 1) (hc : 0 ≤ c)
    (hstep : ∀ n, e (n + 1) ≤ r * e n + c) :
    ∀ n, e n ≤ r ^ n * e 0 + ((1 - r ^ n) / (1 - r)) * c := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    have h1r : 0 < 1 - r := sub_pos.mpr hr1
    calc
      e (n + 1) ≤ r * e n + c := hstep n
      _ ≤ r * (r ^ n * e 0 + ((1 - r ^ n) / (1 - r)) * c) + c := by
        gcongr
      _ = r ^ (n + 1) * e 0 + ((1 - r ^ (n + 1)) / (1 - r)) * c := by
        field_simp [h1r.ne']
        ring

/-- **Theorem 1 (Modified RED Convergence Without Orthogonality)**:
    For ANY model set `Σ` and ANY restricted `β`-Lipschitz generalized projection `P`
    (no proximinality, no orthogonal projection `P_Σ^⊥`, no `η`-bias), if
    `r = |lam| * δ * β + |1 - lam| * ‖I - μ A^* A‖ < 1`, Modified RED converges linearly. -/
theorem modRed_convergence_no_orthogonality
    (S : Set E) (A : E →L[ℝ] F) (P : E → E)
    (xhat x₀ : E) (e : F) (μ lam δ β : ℝ)
    (hxhat : xhat ∈ S)
    (hP_proj : IsGenProj S P)
    (hP_lip : IsRestrictedLipschitz S P β)
    (hRIC : HasRIC S (μ • normalOp A) δ)
    (hδ : 0 ≤ δ) (hβ : 0 ≤ β)
    (hr : |lam| * δ * β + |1 - lam| * ‖ContinuousLinearMap.id ℝ E - μ • normalOp A‖ < 1) :
    let r := |lam| * δ * β + |1 - lam| * ‖ContinuousLinearMap.id ℝ E - μ • normalOp A‖
    let y := A xhat + e
    ∀ n : ℕ,
      ‖modRedIter A P μ lam y x₀ n - xhat‖ ≤
        r ^ n * ‖x₀ - xhat‖ + (1 / (1 - r)) * ‖μ • A.adjoint e‖ := by
  intro r y
  set M : E →L[ℝ] E := ContinuousLinearMap.id ℝ E - μ • normalOp A
  have hr0 : 0 ≤ r := by positivity
  have hstep : ∀ n, ‖modRedIter A P μ lam y x₀ (n + 1) - xhat‖ ≤
      r * ‖modRedIter A P μ lam y x₀ n - xhat‖ + ‖μ • A.adjoint e‖ := by
    intro n
    set x := modRedIter A P μ lam y x₀ n
    set z := (1 - lam) • x + lam • P x
    have hz : z - xhat = (1 - lam) • (x - xhat) + lam • (P x - xhat) := by
      simp only [z, smul_sub, sub_smul, one_smul]
      abel
    have herr : modRedStep A P μ lam y x - xhat = M (z - xhat) + μ • A.adjoint e := by
      simp only [modRedStep, z, y, M, ContinuousLinearMap.sub_apply, ContinuousLinearMap.id_apply,
        ContinuousLinearMap.smul_apply, normalOp_apply]
      have hAy : A z - (A xhat + e) = A (z - xhat) - e := by
        rw [map_sub]; abel
      rw [hAy, map_sub, smul_sub]
      abel
    have hM_split : M (z - xhat) =
        (1 - lam) • M (x - xhat) + lam • M (P x - xhat) := by
      rw [hz, map_add, map_smul, map_smul]
    have h1 : ‖(1 - lam) • M (x - xhat)‖ ≤ |1 - lam| * ‖M‖ * ‖x - xhat‖ := by
      rw [norm_smul, Real.norm_eq_abs, mul_assoc]
      gcongr
      exact M.le_opNorm (x - xhat)
    have h2 : ‖lam • M (P x - xhat)‖ ≤ |lam| * δ * β * ‖x - xhat‖ := by
      rw [norm_smul, Real.norm_eq_abs]
      have hric := hRIC (P x) (hP_proj x) xhat hxhat
      have hlip := hP_lip x xhat hxhat
      calc
        |lam| * ‖M (P x - xhat)‖ ≤ |lam| * (δ * ‖P x - xhat‖) := by gcongr
        _ ≤ |lam| * (δ * (β * ‖x - xhat‖)) := by gcongr
        _ = |lam| * δ * β * ‖x - xhat‖ := by ring
    change ‖modRedStep A P μ lam y x - xhat‖ ≤ r * ‖x - xhat‖ + ‖μ • A.adjoint e‖
    rw [herr, hM_split]
    calc
      ‖(1 - lam) • M (x - xhat) + lam • M (P x - xhat) + μ • A.adjoint e‖
          ≤ ‖(1 - lam) • M (x - xhat) + lam • M (P x - xhat)‖ + ‖μ • A.adjoint e‖ :=
        norm_add_le _ _
      _ ≤ (‖(1 - lam) • M (x - xhat)‖ + ‖lam • M (P x - xhat)‖) + ‖μ • A.adjoint e‖ := by
        gcongr; exact norm_add_le _ _
      _ ≤ (|1 - lam| * ‖M‖ * ‖x - xhat‖ + |lam| * δ * β * ‖x - xhat‖) + ‖μ • A.adjoint e‖ := by
        gcongr
      _ = r * ‖x - xhat‖ + ‖μ • A.adjoint e‖ := by
        dsimp [r, M]; ring
  intro n
  have hb := geom_recursion_bound (e := fun k => ‖modRedIter A P μ lam y x₀ k - xhat‖)
    hr0 hr (norm_nonneg _) hstep n
  have h1r : 0 < 1 - r := sub_pos.mpr hr
  have hrn : 0 ≤ r ^ n := pow_nonneg hr0 n
  have hfrac : (1 - r ^ n) / (1 - r) ≤ 1 / (1 - r) := by
    gcongr
    linarith
  calc
    ‖modRedIter A P μ lam y x₀ n - xhat‖
        ≤ r ^ n * ‖x₀ - xhat‖ + ((1 - r ^ n) / (1 - r)) * ‖μ • A.adjoint e‖ := hb
    _ ≤ r ^ n * ‖x₀ - xhat‖ + (1 / (1 - r)) * ‖μ • A.adjoint e‖ := by gcongr

/-! ### 2. Core Spectral-Free Operator Lemmas (A.1 – A.4) -/

/-- **Lemma A.1 (Spectral-Free Operator Norm Bound)**:
    If `‖A v‖^2 ≤ L ‖v‖^2` and `μ L ≤ 2 q₀` (`q₀ > 0`, `μ ≥ 0`), then
    `‖(q₀ I - μ A^* A) v‖ ≤ q₀ ‖v‖` for every `v ∈ E` (no spectral theorem!). -/
lemma norm_sub_normalOp_le (A : E →L[ℝ] F) {q₀ μ L : ℝ}
    (hq₀ : 0 ≤ q₀) (hμ : 0 ≤ μ) (hL : 0 ≤ L)
    (hA : ∀ v : E, ‖A v‖ ^ 2 ≤ L * ‖v‖ ^ 2)
    (hstep : μ * L ≤ 2 * q₀) (v : E) :
    ‖(q₀ • ContinuousLinearMap.id ℝ E - μ • normalOp A) v‖ ≤ q₀ * ‖v‖ := by
  have hAdj : ∀ w : F, ‖A.adjoint w‖ ^ 2 ≤ L * ‖w‖ ^ 2 := by
    intro w
    by_cases hw : A.adjoint w = 0
    · rw [hw, norm_zero, zero_pow (by norm_num)]; positivity
    · have hpos : 0 < ‖A.adjoint w‖ := norm_pos_iff.mpr hw
      have h1 : ‖A.adjoint w‖ ^ 2 = ⟪A.adjoint w, A.adjoint w⟫ :=
        (real_inner_self_eq_norm_sq _).symm
      have h2 : ⟪A.adjoint w, A.adjoint w⟫ = ⟪w, A (A.adjoint w)⟫ :=
        ContinuousLinearMap.adjoint_inner_left A (A.adjoint w) w
      have h3 : ⟪w, A (A.adjoint w)⟫ ≤ ‖w‖ * ‖A (A.adjoint w)‖ := real_inner_le_norm _ _
      have h4 : ‖A (A.adjoint w)‖ ≤ Real.sqrt L * ‖A.adjoint w‖ := by
        have hsq : ‖A (A.adjoint w)‖ ^ 2 ≤ (Real.sqrt L * ‖A.adjoint w‖) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt hL]
          exact hA (A.adjoint w)
        exact le_of_sq_le_sq hsq (by positivity)
      have h5 : ‖A.adjoint w‖ ^ 2 ≤ ‖w‖ * (Real.sqrt L * ‖A.adjoint w‖) := by
        calc
          ‖A.adjoint w‖ ^ 2 = ⟪w, A (A.adjoint w)⟫ := by rw [h1, h2]
          _ ≤ ‖w‖ * ‖A (A.adjoint w)‖ := h3
          _ ≤ ‖w‖ * (Real.sqrt L * ‖A.adjoint w‖) := by gcongr
      have h6 : ‖A.adjoint w‖ ≤ Real.sqrt L * ‖w‖ := by nlinarith
      have h7 : ‖A.adjoint w‖ ^ 2 ≤ (Real.sqrt L * ‖w‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h6 2
      simpa [mul_pow, Real.sq_sqrt hL] using h7
  have hQsq : ‖(q₀ • ContinuousLinearMap.id ℝ E - μ • normalOp A) v‖ ^ 2 ≤ (q₀ * ‖v‖) ^ 2 := by
    simp only [sub_apply, smul_apply, ContinuousLinearMap.id_apply]
    rw [norm_sub_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg hq₀, Real.norm_of_nonneg hμ,
        inner_smul_left, inner_smul_right]
    simp only [conj_trivial]
    rw [inner_normalOp_self]
    have hNA : ‖normalOp A v‖ ^ 2 ≤ L * ‖A v‖ ^ 2 := hAdj (A v)
    have hmul : μ ^ 2 * ‖normalOp A v‖ ^ 2 ≤ μ ^ 2 * (L * ‖A v‖ ^ 2) := by gcongr
    have hneg : μ * (μ * L - 2 * q₀) * ‖A v‖ ^ 2 ≤ 0 := by
      have : μ * L - 2 * q₀ ≤ 0 := by linarith
      have : 0 ≤ μ * ‖A v‖ ^ 2 := by positivity
      nlinarith
    nlinarith [mul_pow q₀ ‖v‖, mul_pow μ ‖normalOp A v‖]
  exact le_of_sq_le_sq hQsq (by positivity)

lemma opNorm_sub_normalOp_le (A : E →L[ℝ] F) {q₀ μ L : ℝ}
    (hq₀ : 0 ≤ q₀) (hμ : 0 ≤ μ) (hL : 0 ≤ L)
    (hA : ∀ v : E, ‖A v‖ ^ 2 ≤ L * ‖v‖ ^ 2)
    (hstep : μ * L ≤ 2 * q₀) :
    ‖q₀ • ContinuousLinearMap.id ℝ E - μ • normalOp A‖ ≤ q₀ :=
  ContinuousLinearMap.opNorm_le_bound _ hq₀ (norm_sub_normalOp_le A hq₀ hμ hL hA hstep)

/-- **Corollary 1.1 (Same Identifiability as GPGD for Modified RED)**:
    Whenever `0 < μ`, `μ L ≤ 2`, and `δ β < 1`, for EVERY `λ ∈ (0, 1]` the contraction factor
    satisfies `r ≤ 1 - λ (1 - δ β) < 1`. -/
theorem modRed_same_identifiability_as_gpgd
    (A : E →L[ℝ] F) {μ lam δ β L : ℝ}
    (hμ : 0 ≤ μ) (hL : 0 ≤ L)
    (hA : ∀ v : E, ‖A v‖ ^ 2 ≤ L * ‖v‖ ^ 2)
    (hμL : μ * L ≤ 2)
    (hlam0 : 0 < lam) (hlam1 : lam ≤ 1)
    (hδ : 0 ≤ δ) (hβ : 0 ≤ β) (hδβ : δ * β < 1) :
    |lam| * δ * β + |1 - lam| * ‖ContinuousLinearMap.id ℝ E - μ • normalOp A‖ ≤
      1 - lam * (1 - δ * β) ∧ 1 - lam * (1 - δ * β) < 1 := by
  have hop : ‖ContinuousLinearMap.id ℝ E - μ • normalOp A‖ ≤ 1 := by
    have h := opNorm_sub_normalOp_le A (q₀ := 1) (by norm_num) hμ hL hA (by linarith)
    simpa [one_smul] using h
  rw [abs_of_pos hlam0, abs_of_nonneg (by linarith)]
  constructor
  · nlinarith
  · nlinarith

/-- **Lemma A.2 (Reid's Inequality / Spectral-Free Subspace Norm Bound)**:
    If `T` is symmetric and leaves subspace `K` invariant, with
    `0 ≤ ⟪u, T u⟫ ≤ s ‖u‖^2` for all `u ∈ K` (`s ≥ 0`), then `‖T w‖ ≤ s ‖w‖` for all `w ∈ K`. -/
lemma reid_subspace_norm_bound (K : Submodule ℝ E) (T : E →L[ℝ] E) {s : ℝ}
    (hs : 0 ≤ s)
    (hsymm : ∀ u ∈ K, ∀ v ∈ K, ⟪u, T v⟫ = ⟪T u, v⟫)
    (hinv : ∀ u ∈ K, T u ∈ K)
    (hpos : ∀ u ∈ K, 0 ≤ ⟪u, T u⟫)
    (hub : ∀ u ∈ K, ⟪u, T u⟫ ≤ s * ‖u‖ ^ 2) :
    ∀ w ∈ K, ‖T w‖ ≤ s * ‖w‖ := by
  -- Generalized Cauchy-Schwarz for the PSD symmetric bilinear form B(u, v) = ⟪u, T v⟫
  have hCS : ∀ u ∈ K, ∀ v ∈ K, ⟪u, T v⟫ ^ 2 ≤ ⟪u, T u⟫ * ⟪v, T v⟫ := by
    intro u hu v hv
    have hquad : ∀ t : ℝ, 0 ≤ ⟪u, T u⟫ + 2 * t * ⟪u, T v⟫ + t ^ 2 * ⟪v, T v⟫ := by
      intro t
      have hmem : u + t • v ∈ K := K.add_mem hu (K.smul_mem t hv)
      have h0 := hpos (u + t • v) hmem
      have hexp : ⟪u + t • v, T (u + t • v)⟫ =
          ⟪u, T u⟫ + 2 * t * ⟪u, T v⟫ + t ^ 2 * ⟪v, T v⟫ := by
        rw [map_add, map_smul, inner_add_left, inner_add_right, inner_add_right,
            inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right]
        simp only [conj_trivial]
        have hvu : ⟪v, T u⟫ = ⟪u, T v⟫ := by
          rw [hsymm v hv u hu, real_inner_comm]
        rw [hvu]
        ring
      linarith
    by_cases hvv : ⟪v, T v⟫ = 0
    · by_cases huv : ⟪u, T v⟫ = 0
      · rw [huv, hvv]; norm_num
      · exfalso
        have hq := hquad (-(⟪u, T u⟫ + 1) / (2 * ⟪u, T v⟫))
        rw [hvv, mul_zero, add_zero] at hq
        have h2 : 2 * ⟪u, T v⟫ ≠ 0 := mul_ne_zero (by norm_num) huv
        have hcalc : 2 * (-(⟪u, T u⟫ + 1) / (2 * ⟪u, T v⟫)) * ⟪u, T v⟫ = -(⟪u, T u⟫ + 1) := by
          field_simp [h2]
        linarith
    · have hvv_pos : 0 < ⟪v, T v⟫ := lt_of_le_of_ne (hpos v hv) (Ne.symm hvv)
      have hq := hquad (-(⟪u, T v⟫ / ⟪v, T v⟫))
      have hcalc : ⟪u, T u⟫ + 2 * (-(⟪u, T v⟫ / ⟪v, T v⟫)) * ⟪u, T v⟫ +
          (-(⟪u, T v⟫ / ⟪v, T v⟫)) ^ 2 * ⟪v, T v⟫ =
          ⟪u, T u⟫ - ⟪u, T v⟫ ^ 2 / ⟪v, T v⟫ := by
        field_simp [hvv_pos.ne']
        ring
      have hge : 0 ≤ ⟪u, T u⟫ - ⟪u, T v⟫ ^ 2 / ⟪v, T v⟫ := by linarith
      have hmul : 0 ≤ (⟪u, T u⟫ - ⟪u, T v⟫ ^ 2 / ⟪v, T v⟫) * ⟪v, T v⟫ :=
        mul_nonneg hge hvv_pos.le
      have hsimp : (⟪u, T u⟫ - ⟪u, T v⟫ ^ 2 / ⟪v, T v⟫) * ⟪v, T v⟫ =
          ⟪u, T u⟫ * ⟪v, T v⟫ - ⟪u, T v⟫ ^ 2 := by
        field_simp [hvv_pos.ne']
      linarith
  intro w hw
  have hTw : T w ∈ K := hinv w hw
  have hnorm4 : ‖T w‖ ^ 4 ≤ (s * ‖w‖ ^ 2) * (s * ‖T w‖ ^ 2) := by
    have h1 : ‖T w‖ ^ 2 = ⟪w, T (T w)⟫ := by
      rw [← real_inner_self_eq_norm_sq, ← hsymm w hw (T w) hTw]
    have h2 : ‖T w‖ ^ 4 = ⟪w, T (T w)⟫ ^ 2 := by
      calc
        ‖T w‖ ^ 4 = (‖T w‖ ^ 2) ^ 2 := by ring
        _ = ⟪w, T (T w)⟫ ^ 2 := by rw [h1]
    rw [h2]
    calc
      ⟪w, T (T w)⟫ ^ 2 ≤ ⟪w, T w⟫ * ⟪T w, T (T w)⟫ := hCS w hw (T w) hTw
      _ ≤ (s * ‖w‖ ^ 2) * (s * ‖T w‖ ^ 2) := by
        exact mul_le_mul (hub w hw) (hub (T w) hTw) (hpos (T w) hTw) (by positivity)
  by_cases h0 : ‖T w‖ = 0
  · rw [h0]; positivity
  · have hposTw : 0 < ‖T w‖ ^ 2 := sq_pos_of_ne_zero h0
    have hsq : ‖T w‖ ^ 2 ≤ (s * ‖w‖) ^ 2 := by nlinarith
    exact le_of_sq_le_sq hsq (by positivity)

/-- **Lemma A.3 (3-Line Inductive Power Bound Under RIC — Zero Finite Sums!)**:
    For `Q = q₀ I - μ A^* A`, `q₁ = q₀ - μ / μ₀`, `0 ≤ q₁ < q₀`, `‖Q‖ ≤ q₀`, and
    `HasRIC S (μ₀ • normalOp A) δ`, we have
    `‖(Q ^ m) p‖ ≤ (δ * q₀ ^ m + (1 - δ) * q₁ ^ m) * ‖p‖` for all `p = x₁ - x₂ ∈ S - S`. -/
lemma power_bound_under_RIC
    (S : Set E) (A : E →L[ℝ] F) {q₀ μ μ₀ δ : ℝ}
    (hq₀ : 0 ≤ q₀) (hμ : 0 < μ) (hμ₀ : 0 < μ₀)
    (hq₁0 : 0 ≤ q₀ - μ / μ₀)
    (hQ_norm : ‖q₀ • ContinuousLinearMap.id ℝ E - μ • normalOp A‖ ≤ q₀)
    (hRIC : HasRIC S (μ₀ • normalOp A) δ)
    (hδ : 0 ≤ δ)
    {x₁ x₂ : E} (hx₁ : x₁ ∈ S) (hx₂ : x₂ ∈ S) :
    let Q : E →L[ℝ] E := q₀ • ContinuousLinearMap.id ℝ E - μ • normalOp A
    let q₁ : ℝ := q₀ - μ / μ₀
    ∀ m : ℕ, ‖(Q ^ m) (x₁ - x₂)‖ ≤ (δ * q₀ ^ m + (1 - δ) * q₁ ^ m) * ‖x₁ - x₂‖ := by
  intro Q q₁
  set p := x₁ - x₂
  have hQdiff : (Q - q₁ • ContinuousLinearMap.id ℝ E) p =
      (μ / μ₀) • (ContinuousLinearMap.id ℝ E - μ₀ • normalOp A) p := by
    simp only [Q, q₁, ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.id_apply, smul_sub, sub_smul, smul_smul]
    have hμ₀_ne : μ₀ ≠ 0 := hμ₀.ne'
    have hsimp : (μ / μ₀) * μ₀ = μ := div_mul_cancel₀ μ hμ₀_ne
    rw [hsimp]
    abel
  have hdiff_bound : ∀ m : ℕ, ‖(Q ^ m) p - q₁ ^ m • p‖ ≤ δ * (q₀ ^ m - q₁ ^ m) * ‖p‖ := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have hid : (Q ^ (m + 1)) p - q₁ ^ (m + 1) • p =
          Q ((Q ^ m) p - q₁ ^ m • p) + q₁ ^ m • ((Q - q₁ • ContinuousLinearMap.id ℝ E) p) := by
        rw [pow_succ', mul_apply_eq_comp, map_sub Q, map_smul Q]
        simp only [sub_apply, smul_apply, ContinuousLinearMap.id_apply, smul_sub, smul_smul, pow_succ']
        module
      rw [hid]
      have h1 : ‖Q ((Q ^ m) p - q₁ ^ m • p)‖ ≤ q₀ * (δ * (q₀ ^ m - q₁ ^ m) * ‖p‖) := by
        calc
          ‖Q ((Q ^ m) p - q₁ ^ m • p)‖ ≤ ‖Q‖ * ‖(Q ^ m) p - q₁ ^ m • p‖ := Q.le_opNorm _
          _ ≤ q₀ * (δ * (q₀ ^ m - q₁ ^ m) * ‖p‖) :=
            mul_le_mul hQ_norm ih (norm_nonneg _) hq₀
      have h2 : ‖q₁ ^ m • ((Q - q₁ • ContinuousLinearMap.id ℝ E) p)‖ ≤
          q₁ ^ m * ((μ / μ₀) * (δ * ‖p‖)) := by
        rw [hQdiff, norm_smul, norm_smul, Real.norm_of_nonneg (pow_nonneg hq₁0 m),
            Real.norm_of_nonneg (div_pos hμ hμ₀).le]
        have hric := hRIC x₁ hx₁ x₂ hx₂
        gcongr
      calc
        ‖Q ((Q ^ m) p - q₁ ^ m • p) + q₁ ^ m • ((Q - q₁ • ContinuousLinearMap.id ℝ E) p)‖
            ≤ ‖Q ((Q ^ m) p - q₁ ^ m • p)‖ +
              ‖q₁ ^ m • ((Q - q₁ • ContinuousLinearMap.id ℝ E) p)‖ := norm_add_le _ _
        _ ≤ q₀ * (δ * (q₀ ^ m - q₁ ^ m) * ‖p‖) + q₁ ^ m * ((μ / μ₀) * (δ * ‖p‖)) := by gcongr
        _ = δ * (q₀ ^ (m + 1) - q₁ ^ (m + 1)) * ‖p‖ := by
          have hq1_eq : μ / μ₀ = q₀ - q₁ := by dsimp [q₁]; ring
          rw [hq1_eq, pow_succ', pow_succ']
          ring
  intro m
  have htri : ‖(Q ^ m) p‖ ≤ ‖q₁ ^ m • p‖ + ‖(Q ^ m) p - q₁ ^ m • p‖ := by
    have h := norm_add_le (q₁ ^ m • p) ((Q ^ m) p - q₁ ^ m • p)
    simpa [add_sub_cancel] using h
  have hq1_norm : ‖q₁ ^ m • p‖ = q₁ ^ m * ‖p‖ := by
    rw [norm_smul, Real.norm_of_nonneg (pow_nonneg hq₁0 m)]
  calc
    ‖(Q ^ m) p‖ ≤ q₁ ^ m * ‖p‖ + δ * (q₀ ^ m - q₁ ^ m) * ‖p‖ := by
      linarith [hdiff_bound m]
    _ = (δ * q₀ ^ m + (1 - δ) * q₁ ^ m) * ‖p‖ := by ring

/-- Helper geometric-convolution bound: for `0 ≤ q < ρ`,
    `∑_{j < n} q^{n-1-j} ρ^j ≤ ρ^n / (ρ - q)`. -/
private lemma sum_pow_mul_pow_le {q ρ : ℝ} (hq : 0 ≤ q) (hqρ : q < ρ) :
    ∀ n : ℕ, ∑ j ∈ Finset.range n, q ^ (n - 1 - j) * ρ ^ j ≤ ρ ^ n / (ρ - q) := by
  intro n
  have hpos : 0 < ρ - q := sub_pos.mpr hqρ
  rw [le_div_iff₀ hpos]
  have hid : (∑ j ∈ Finset.range n, q ^ (n - 1 - j) * ρ ^ j) * (ρ - q) = ρ ^ n - q ^ n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ]
      have hrewrite :
          ∑ x ∈ Finset.range n, q ^ (n - x) * ρ ^ x =
            q * ∑ x ∈ Finset.range n, q ^ (n - 1 - x) * ρ ^ x := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl ?_
        intro x hx
        have hxn : x < n := Finset.mem_range.mp hx
        have hexp : n - x = (n - 1 - x) + 1 := by omega
        rw [hexp, pow_succ']
        ring
      simp only [Nat.add_sub_cancel, Nat.sub_self, pow_zero, one_mul]
      rw [hrewrite]
      calc
        (q * ∑ x ∈ Finset.range n, q ^ (n - 1 - x) * ρ ^ x + ρ ^ n) * (ρ - q)
            = q * ((∑ x ∈ Finset.range n, q ^ (n - 1 - x) * ρ ^ x) * (ρ - q)) + ρ ^ n * (ρ - q) := by
          ring
        _ = q * (ρ ^ n - q ^ n) + ρ ^ n * (ρ - q) := by rw [ih]
        _ = ρ ^ (n + 1) - q ^ (n + 1) := by rw [pow_succ', pow_succ']; ring
  rw [hid]
  have hqn : 0 ≤ q ^ n := pow_nonneg hq n
  linarith

private lemma sum_pow_le_inv {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (n : ℕ) :
    ∑ j ∈ Finset.range n, q ^ (n - 1 - j) ≤ 1 / (1 - q) := by
  have h := sum_pow_mul_pow_le hq0 hq1 n
  simpa using h

/-- **Lemma A.4 (Unified Strong-Induction Convergence Engine)**:
    Shared by Theorem 2A (Classical RED under RIC), Theorem 3A(i) (Classical RED under `δ_ker`),
    and Theorem 3A(ii) (Modified RED under `δ_ker`). -/
lemma unified_strong_induction_bound
    {e : ℕ → ℝ} {lam q₁ β a b η : ℝ}
    (hlam0 : 0 < lam) (hlam1 : lam < 1)
    (hq₁0 : 0 ≤ q₁) (hq₁lt : q₁ < 1 - lam)
    (hβ : 0 ≤ β) (ha : 0 ≤ a) (hb : 0 ≤ b) (hη : 0 ≤ η)
    (he0 : 0 ≤ e 0)
    (hΓ : β * (a + b * (lam / (1 - q₁))) < 1)
    (hrec : ∀ n : ℕ,
      e n ≤ (1 - lam) ^ n * e 0 +
        lam * β * (∑ j ∈ Finset.range n,
          (a * (1 - lam) ^ (n - 1 - j) + b * q₁ ^ (n - 1 - j)) * e j) + η) :
    let Γ := β * (a + b * (lam / (1 - q₁)))
    let ρ := 1 - ((1 - Γ) / 2) * lam
    ∀ n : ℕ, e n ≤ ((1 + Γ) / (1 - Γ)) * ρ ^ n * e 0 + η / (1 - Γ) := by
  intro Γ ρ
  set q₀ : ℝ := 1 - lam
  set α : ℝ := (1 - Γ) / 2
  have h1q₁_pos : 0 < 1 - q₁ := by linarith
  have hΓ0 : 0 ≤ Γ := by
    dsimp [Γ]
    positivity
  have h1Γ_pos : 0 < 1 - Γ := sub_pos.mpr hΓ
  have hα0 : 0 < α := by dsimp [α]; linarith
  have hα_le : α ≤ 1 / 2 := by dsimp [α]; linarith
  have h1α_pos : 0 < 1 - α := by linarith
  have h1α_eq : 1 - α = (1 + Γ) / 2 := by dsimp [α]; ring
  have hq₀0 : 0 < q₀ := by dsimp [q₀]; linarith
  have hq₀ρ : q₀ < ρ := by dsimp [q₀, ρ, α]; nlinarith
  have hq₁ρ : q₁ < ρ := lt_trans hq₁lt hq₀ρ
  have hρq₀ : ρ - q₀ = (1 - α) * lam := by dsimp [ρ, q₀]; ring
  have hlam_div_ρq₀ : lam / (ρ - q₀) = 1 / (1 - α) := by
    rw [hρq₀]
    field_simp [h1α_pos.ne', hlam0.ne']
  have hρq₁_ge : (1 - α) * (1 - q₁) ≤ ρ - q₁ := by
    have : (ρ - q₁) - (1 - α) * (1 - q₁) = α * (q₀ - q₁) := by
      dsimp [ρ, q₀]; ring
    have : 0 < α * (q₀ - q₁) := mul_pos hα0 (by dsimp [q₀]; linarith)
    linarith
  have hρq₁_pos : 0 < ρ - q₁ := sub_pos.mpr hq₁ρ
  have hlam_div_ρq₁ : lam / (ρ - q₁) ≤ (1 / (1 - α)) * (lam / (1 - q₁)) := by
    have h1 : 1 / (ρ - q₁) ≤ 1 / ((1 - α) * (1 - q₁)) :=
      one_div_le_one_div_of_le (mul_pos h1α_pos h1q₁_pos) hρq₁_ge
    calc
      lam / (ρ - q₁) = lam * (1 / (ρ - q₁)) := by ring
      _ ≤ lam * (1 / ((1 - α) * (1 - q₁))) := by gcongr
      _ = (1 / (1 - α)) * (lam / (1 - q₁)) := by
        field_simp [h1α_pos.ne', h1q₁_pos.ne']
  set M : ℝ := ((1 + Γ) / (1 - Γ)) * e 0
  set E : ℝ := η / (1 - Γ)
  have hM0 : 0 ≤ M := by positivity
  have hE0 : 0 ≤ E := by positivity
  intro n
  refine Nat.strongRecOn n ?_
  intro n ih
  have hsum_bound :
      ∑ j ∈ Finset.range n, (a * q₀ ^ (n - 1 - j) + b * q₁ ^ (n - 1 - j)) * e j ≤
      ∑ j ∈ Finset.range n,
        (a * q₀ ^ (n - 1 - j) + b * q₁ ^ (n - 1 - j)) * (M * ρ ^ j + E) := by
    refine Finset.sum_le_sum ?_
    intro j hj
    have hjn : j < n := Finset.mem_range.mp hj
    have hcoeff : 0 ≤ a * q₀ ^ (n - 1 - j) + b * q₁ ^ (n - 1 - j) := by positivity
    have hih : e j ≤ M * ρ ^ j + E := by
      calc
        e j ≤ ((1 + Γ) / (1 - Γ)) * ρ ^ j * e 0 + η / (1 - Γ) := ih j hjn
        _ = M * ρ ^ j + E := by dsimp [M, E]; ring
    exact mul_le_mul_of_nonneg_left hih hcoeff
  have hsplit :
      ∑ j ∈ Finset.range n, (a * q₀ ^ (n - 1 - j) + b * q₁ ^ (n - 1 - j)) * (M * ρ ^ j + E) =
      M * (a * ∑ j ∈ Finset.range n, q₀ ^ (n - 1 - j) * ρ ^ j +
           b * ∑ j ∈ Finset.range n, q₁ ^ (n - 1 - j) * ρ ^ j) +
      E * (a * ∑ j ∈ Finset.range n, q₀ ^ (n - 1 - j) +
           b * ∑ j ∈ Finset.range n, q₁ ^ (n - 1 - j)) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl ?_
    intro j _
    ring
  have hS0 : ∑ j ∈ Finset.range n, q₀ ^ (n - 1 - j) * ρ ^ j ≤ ρ ^ n / (ρ - q₀) :=
    sum_pow_mul_pow_le hq₀0.le hq₀ρ n
  have hS1 : ∑ j ∈ Finset.range n, q₁ ^ (n - 1 - j) * ρ ^ j ≤ ρ ^ n / (ρ - q₁) :=
    sum_pow_mul_pow_le hq₁0 hq₁ρ n
  have hT0 : ∑ j ∈ Finset.range n, q₀ ^ (n - 1 - j) ≤ 1 / (1 - q₀) :=
    sum_pow_le_inv hq₀0.le (by dsimp [q₀]; linarith) n
  have hT1 : ∑ j ∈ Finset.range n, q₁ ^ (n - 1 - j) ≤ 1 / (1 - q₁) :=
    sum_pow_le_inv hq₁0 (by linarith) n
  have hρn0 : 0 ≤ ρ ^ n := pow_nonneg (by linarith) n
  have hMpart :
      lam * β * (M * (a * (ρ ^ n / (ρ - q₀)) + b * (ρ ^ n / (ρ - q₁)))) ≤
        (2 * Γ / (1 - Γ)) * ρ ^ n * e 0 := by
    have hinner :
        lam * (a * (ρ ^ n / (ρ - q₀)) + b * (ρ ^ n / (ρ - q₁))) ≤
          (1 / (1 - α)) * (a + b * (lam / (1 - q₁))) * ρ ^ n := by
      have hl : lam * (a * (ρ ^ n / (ρ - q₀)) + b * (ρ ^ n / (ρ - q₁))) =
          (a * (lam / (ρ - q₀)) + b * (lam / (ρ - q₁))) * ρ ^ n := by ring
      rw [hl, hlam_div_ρq₀]
      have hcomb : a * (1 / (1 - α)) + b * (lam / (ρ - q₁)) ≤
          (1 / (1 - α)) * (a + b * (lam / (1 - q₁))) := by
        have := mul_le_mul_of_nonneg_left hlam_div_ρq₁ hb
        linarith
      exact mul_le_mul_of_nonneg_right hcomb hρn0
    have h1 : lam * β * (M * (a * (ρ ^ n / (ρ - q₀)) + b * (ρ ^ n / (ρ - q₁)))) =
        β * M * (lam * (a * (ρ ^ n / (ρ - q₀)) + b * (ρ ^ n / (ρ - q₁)))) := by ring
    rw [h1]
    calc
      β * M * (lam * (a * (ρ ^ n / (ρ - q₀)) + b * (ρ ^ n / (ρ - q₁))))
          ≤ β * M * ((1 / (1 - α)) * (a + b * (lam / (1 - q₁))) * ρ ^ n) := by gcongr
      _ = (Γ / (1 - α)) * M * ρ ^ n := by dsimp [Γ]; ring
      _ = (2 * Γ / (1 - Γ)) * ρ ^ n * e 0 := by
        rw [h1α_eq]
        dsimp [M]
        have h1pΓ : 1 + Γ ≠ 0 := by linarith
        field_simp [h1pΓ, h1Γ_pos.ne']
  have hEpart :
      lam * β * (E * (a * (1 / (1 - q₀)) + b * (1 / (1 - q₁)))) = Γ * E := by
    have h1q0 : 1 - q₀ = lam := by dsimp [q₀]; ring
    rw [h1q0]
    dsimp [Γ]
    field_simp [hlam0.ne', h1q₁_pos.ne']
  have hq₀n : q₀ ^ n * e 0 ≤ ρ ^ n * e 0 := by
    have : q₀ ^ n ≤ ρ ^ n := pow_le_pow_left₀ hq₀0.le hq₀ρ.le n
    gcongr
  have htotal :
      e n ≤ ρ ^ n * e 0 + (2 * Γ / (1 - Γ)) * ρ ^ n * e 0 + (Γ * E + η) := by
    have h0 := hrec n
    have h1 : lam * β * (∑ j ∈ Finset.range n,
        (a * q₀ ^ (n - 1 - j) + b * q₁ ^ (n - 1 - j)) * e j) ≤
        lam * β * (M * (a * (ρ ^ n / (ρ - q₀)) + b * (ρ ^ n / (ρ - q₁)))) +
        lam * β * (E * (a * (1 / (1 - q₀)) + b * (1 / (1 - q₁)))) := by
      calc
        lam * β * (∑ j ∈ Finset.range n,
            (a * q₀ ^ (n - 1 - j) + b * q₁ ^ (n - 1 - j)) * e j)
            ≤ lam * β * (M * (a * ∑ j ∈ Finset.range n, q₀ ^ (n - 1 - j) * ρ ^ j +
                              b * ∑ j ∈ Finset.range n, q₁ ^ (n - 1 - j) * ρ ^ j) +
                         E * (a * ∑ j ∈ Finset.range n, q₀ ^ (n - 1 - j) +
                              b * ∑ j ∈ Finset.range n, q₁ ^ (n - 1 - j))) := by
          rw [← hsplit]; gcongr
        _ ≤ lam * β * (M * (a * (ρ ^ n / (ρ - q₀)) + b * (ρ ^ n / (ρ - q₁))) +
                       E * (a * (1 / (1 - q₀)) + b * (1 / (1 - q₁)))) := by gcongr
        _ = _ := by ring
    linarith
  have hfinal_eq :
      ρ ^ n * e 0 + (2 * Γ / (1 - Γ)) * ρ ^ n * e 0 + (Γ * E + η) =
      ((1 + Γ) / (1 - Γ)) * ρ ^ n * e 0 + η / (1 - Γ) := by
    dsimp [E]
    field_simp [h1Γ_pos.ne']
    ring
  linarith

/-! ### 3. Resolution of Open Question 2: Classical RED Under Minimal Hypotheses -/

/-- Unrolling lemma for linear affine recurrences `e_{n+1} = Q e_n + u_n + c`. -/
private lemma linear_recurrence_unroll (Q : E →L[ℝ] E) (u : ℕ → E) (c : E) (e : ℕ → E)
    (hstep : ∀ n, e (n + 1) = Q (e n) + u n + c) :
    ∀ n : ℕ, e n = (Q ^ n) (e 0) +
      (∑ j ∈ Finset.range n, (Q ^ (n - 1 - j)) (u j)) +
      (∑ j ∈ Finset.range n, (Q ^ j) c) := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [hstep n, ih, map_add, map_add, map_sum, map_sum]
    have hQ0 : Q ((Q ^ n) (e 0)) = (Q ^ (n + 1)) (e 0) := by
      rw [pow_succ', ContinuousLinearMap.mul_apply]
    have hu : ∑ x ∈ Finset.range (n + 1), (Q ^ (n + 1 - 1 - x)) (u x) =
        (∑ x ∈ Finset.range n, Q ((Q ^ (n - 1 - x)) (u x))) + u n := by
      rw [Finset.sum_range_succ]
      simp only [Nat.add_sub_cancel, Nat.sub_self, pow_zero, ContinuousLinearMap.one_apply]
      congr 1
      refine Finset.sum_congr rfl ?_
      intro x hx
      have hxn : x < n := Finset.mem_range.mp hx
      have hexp : n - x = (n - 1 - x) + 1 := by omega
      rw [hexp, pow_succ', ContinuousLinearMap.mul_apply]
    have hc : ∑ x ∈ Finset.range (n + 1), (Q ^ x) c =
        c + ∑ x ∈ Finset.range n, Q ((Q ^ x) c) := by
      rw [Finset.sum_range_succ']
      simp only [pow_zero, ContinuousLinearMap.one_apply, pow_succ', ContinuousLinearMap.mul_apply]
      abel
    rw [hQ0, hu, hc]
    abel

/-- **Theorem 2A (Global Linear Convergence of Classical RED Under Minimal Hypotheses)**:
    For ANY model set `Σ`, ANY restricted `β`-Lipschitz generalized projection `P`, and
    `HasRIC Σ (μ₀ • A^* A) δ` with `δ β < 1` (NO `C_Σ`, NO orthogonality, NO convexity),
    Classical RED converges globally and linearly whenever:
    1. `λ + (1/2) μ L ≤ 1`,
    2. `λ + μ / μ₀ ≤ 1`,
    3. `Γ = β (δ + (1 - δ) / (1 + μ / (λ μ₀))) < 1`. -/
theorem classical_red_convergence_minimal
    (S : Set E) (A : E →L[ℝ] F) (P : E → E)
    (xhat x₀ : E) (e : F) (μ μ₀ lam δ β L : ℝ)
    (hxhat : xhat ∈ S)
    (hP_proj : IsGenProj S P)
    (hP_lip : IsRestrictedLipschitz S P β)
    (hRIC : HasRIC S (μ₀ • normalOp A) δ)
    (hA : ∀ v : E, ‖A v‖ ^ 2 ≤ L * ‖v‖ ^ 2)
    (hL : 0 ≤ L) (hμ : 0 < μ) (hμ₀ : 0 < μ₀)
    (hlam0 : 0 < lam) (hlam1 : lam < 1)
    (hδ : 0 ≤ δ) (hδ1 : δ < 1) (hβ : 0 ≤ β)
    (hstep1 : lam + (1 / 2) * μ * L ≤ 1)
    (hstep2 : lam + μ / μ₀ ≤ 1)
    (hΓ : β * (δ + (1 - δ) / (1 + μ / (lam * μ₀))) < 1) :
    let Γ := β * (δ + (1 - δ) / (1 + μ / (lam * μ₀)))
    let y := A xhat + e
    ∀ n : ℕ,
      ‖redIter A P μ lam y x₀ n - xhat‖ ≤
        ((1 + Γ) / (1 - Γ)) * (1 - ((1 - Γ) / 2) * lam) ^ n * ‖x₀ - xhat‖ +
        (1 / (1 - Γ)) * (μ / lam) * ‖A.adjoint e‖ := by
  intro Γ y
  set q₀ : ℝ := 1 - lam
  set q₁ : ℝ := q₀ - μ / μ₀
  set Q : E →L[ℝ] E := q₀ • ContinuousLinearMap.id ℝ E - μ • normalOp A
  have hq₀0 : 0 < q₀ := by dsimp [q₀]; linarith
  have hq₁0 : 0 ≤ q₁ := by dsimp [q₁, q₀]; linarith
  have hq₁lt : q₁ < q₀ := by
    have : 0 < μ / μ₀ := div_pos hμ hμ₀
    dsimp [q₁]; linarith
  have hQ_norm : ‖Q‖ ≤ q₀ :=
    opNorm_sub_normalOp_le A hq₀0.le hμ.le hL hA (by dsimp [q₀]; linarith)
  set err : ℕ → E := fun n => redIter A P μ lam y x₀ n - xhat
  set p : ℕ → E := fun n => P (redIter A P μ lam y x₀ n) - xhat
  have herr_step : ∀ n, err (n + 1) = Q (err n) + lam • p n + μ • A.adjoint e := by
    intro n
    simp only [err, p, redIter, redStep, Q, q₀, sub_apply,
      smul_apply, ContinuousLinearMap.id_apply, normalOp_apply]
    have hAy : A (redIter A P μ lam y x₀ n) - y =
        A (redIter A P μ lam y x₀ n - xhat) - e := by
      dsimp [y]; rw [map_sub]; abel
    rw [hAy, map_sub, smul_sub, sub_smul, one_smul, smul_sub, smul_sub]
    module
  have hQpow : ∀ k : ℕ, ∀ v : E, ‖(Q ^ k) v‖ ≤ q₀ ^ k * ‖v‖ := by
    intro k
    induction k with
    | zero => intro v; simp
    | succ k ih =>
      intro v
      rw [pow_succ', ContinuousLinearMap.mul_apply, pow_succ']
      calc
        ‖Q ((Q ^ k) v)‖ ≤ ‖Q‖ * ‖(Q ^ k) v‖ := Q.le_opNorm _
        _ ≤ q₀ * (q₀ ^ k * ‖v‖) := mul_le_mul hQ_norm (ih v) (norm_nonneg _) hq₀0.le
        _ = q₀ * q₀ ^ k * ‖v‖ := by ring
  have hunroll := linear_recurrence_unroll Q (fun n => lam • p n) (μ • A.adjoint e) err herr_step
  have hrec : ∀ n : ℕ,
      ‖err n‖ ≤ q₀ ^ n * ‖err 0‖ +
        lam * β * (∑ j ∈ Finset.range n,
          (δ * q₀ ^ (n - 1 - j) + (1 - δ) * q₁ ^ (n - 1 - j)) * ‖err j‖) +
        (μ / lam) * ‖A.adjoint e‖ := by
    intro n
    rw [hunroll n]
    have h1 : ‖(Q ^ n) (err 0)‖ ≤ q₀ ^ n * ‖err 0‖ := hQpow n (err 0)
    have h2 : ‖∑ j ∈ Finset.range n, (Q ^ (n - 1 - j)) (lam • p j)‖ ≤
        lam * β * ∑ j ∈ Finset.range n,
          (δ * q₀ ^ (n - 1 - j) + (1 - δ) * q₁ ^ (n - 1 - j)) * ‖err j‖ := by
      calc
        ‖∑ j ∈ Finset.range n, (Q ^ (n - 1 - j)) (lam • p j)‖
            ≤ ∑ j ∈ Finset.range n, ‖(Q ^ (n - 1 - j)) (lam • p j)‖ := norm_sum_le _ _
        _ ≤ ∑ j ∈ Finset.range n,
              lam * β * ((δ * q₀ ^ (n - 1 - j) + (1 - δ) * q₁ ^ (n - 1 - j)) * ‖err j‖) := by
          refine Finset.sum_le_sum ?_
          intro j _
          rw [map_smul, norm_smul, Real.norm_of_nonneg hlam0.le]
          have hpow := power_bound_under_RIC S A hq₀0.le hμ hμ₀ hq₁0 hQ_norm hRIC hδ
            (hP_proj (redIter A P μ lam y x₀ j)) hxhat (n - 1 - j)
          have hlip := hP_lip (redIter A P μ lam y x₀ j) xhat hxhat
          have hc0 : 0 ≤ δ * q₀ ^ (n - 1 - j) + (1 - δ) * q₁ ^ (n - 1 - j) := by
            have : 0 ≤ 1 - δ := by linarith
            positivity
          calc
            lam * ‖(Q ^ (n - 1 - j)) (p j)‖
                ≤ lam * ((δ * q₀ ^ (n - 1 - j) + (1 - δ) * q₁ ^ (n - 1 - j)) * ‖p j‖) := by
              gcongr
            _ ≤ lam * ((δ * q₀ ^ (n - 1 - j) + (1 - δ) * q₁ ^ (n - 1 - j)) * (β * ‖err j‖)) := by
              gcongr
            _ = lam * β * ((δ * q₀ ^ (n - 1 - j) + (1 - δ) * q₁ ^ (n - 1 - j)) * ‖err j‖) := by
              ring
        _ = _ := by rw [← Finset.mul_sum]
    have h3 : ‖∑ j ∈ Finset.range n, (Q ^ j) (μ • A.adjoint e)‖ ≤
        (μ / lam) * ‖A.adjoint e‖ := by
      calc
        ‖∑ j ∈ Finset.range n, (Q ^ j) (μ • A.adjoint e)‖
            ≤ ∑ j ∈ Finset.range n, ‖(Q ^ j) (μ • A.adjoint e)‖ := norm_sum_le _ _
        _ ≤ ∑ j ∈ Finset.range n, q₀ ^ j * (μ * ‖A.adjoint e‖) := by
          refine Finset.sum_le_sum ?_
          intro j _
          calc
            ‖(Q ^ j) (μ • A.adjoint e)‖ ≤ q₀ ^ j * ‖μ • A.adjoint e‖ := hQpow j _
            _ = q₀ ^ j * (μ * ‖A.adjoint e‖) := by rw [norm_smul, Real.norm_of_nonneg hμ.le]
        _ = (∑ j ∈ Finset.range n, q₀ ^ j) * (μ * ‖A.adjoint e‖) := by rw [Finset.sum_mul]
        _ ≤ (1 / lam) * (μ * ‖A.adjoint e‖) := by
          have hsum : ∑ j ∈ Finset.range n, q₀ ^ j ≤ 1 / (1 - q₀) := by
            have hrev := sum_pow_le_inv hq₀0.le (by dsimp [q₀]; linarith) n
            have heq : ∑ j ∈ Finset.range n, q₀ ^ (n - 1 - j) = ∑ j ∈ Finset.range n, q₀ ^ j := by
              exact Finset.sum_range_reflect (fun j => q₀ ^ j) n
            linarith
          have h1q0 : 1 - q₀ = lam := by dsimp [q₀]; ring
          rw [h1q0] at hsum
          gcongr
        _ = (μ / lam) * ‖A.adjoint e‖ := by ring
    calc
      ‖(Q ^ n) (err 0) + (∑ j ∈ Finset.range n, (Q ^ (n - 1 - j)) (lam • p j)) +
          ∑ j ∈ Finset.range n, (Q ^ j) (μ • A.adjoint e)‖
          ≤ ‖(Q ^ n) (err 0) + ∑ j ∈ Finset.range n, (Q ^ (n - 1 - j)) (lam • p j)‖ +
            ‖∑ j ∈ Finset.range n, (Q ^ j) (μ • A.adjoint e)‖ := norm_add_le _ _
      _ ≤ (‖(Q ^ n) (err 0)‖ + ‖∑ j ∈ Finset.range n, (Q ^ (n - 1 - j)) (lam • p j)‖) +
            ‖∑ j ∈ Finset.range n, (Q ^ j) (μ • A.adjoint e)‖ := by gcongr; exact norm_add_le _ _
      _ ≤ q₀ ^ n * ‖err 0‖ +
            lam * β * (∑ j ∈ Finset.range n,
              (δ * q₀ ^ (n - 1 - j) + (1 - δ) * q₁ ^ (n - 1 - j)) * ‖err j‖) +
            (μ / lam) * ‖A.adjoint e‖ := by linarith
  have hratio : lam / (1 - q₁) = 1 / (1 + μ / (lam * μ₀)) := by
    have h1q1 : 1 - q₁ = lam + μ / μ₀ := by dsimp [q₁, q₀]; ring
    rw [h1q1]
    have hden1 : lam + μ / μ₀ ≠ 0 := by positivity
    have hden2 : 1 + μ / (lam * μ₀) ≠ 0 := by positivity
    field_simp [hlam0.ne', hμ₀.ne', hden1, hden2]
  have hΓ_eq : β * (δ + (1 - δ) * (lam / (1 - q₁))) = Γ := by
    rw [hratio]
    dsimp [Γ]
    ring
  intro n
  have hbound := unified_strong_induction_bound
    (e := fun k => ‖err k‖) (lam := lam) (q₁ := q₁) (β := β) (a := δ) (b := 1 - δ)
    (η := (μ / lam) * ‖A.adjoint e‖)
    hlam0 hlam1 hq₁0 hq₁lt hβ hδ (by linarith) (by positivity) (norm_nonneg _)
    (by rw [hΓ_eq]; exact hΓ) hrec n
  rw [hΓ_eq] at hbound
  have hnoise : ((μ / lam) * ‖A.adjoint e‖) / (1 - Γ) =
      (1 / (1 - Γ)) * (μ / lam) * ‖A.adjoint e‖ := by ring
  simpa [err, redIter, hnoise] using hbound

/-! ### 4. Resolution of Open Question 3: Null-Space Convergence Beyond GPGD's RIP Regime -/

/-- Null-space alignment constant `δ_ker` on `S - S`:
    `‖Π_{ker A}(x₁ - x₂)‖ ≤ δ_ker ‖x₁ - x₂‖` for all `x₁, x₂ ∈ S`. -/
def HasNullSpaceAlignment (S : Set E) (A : E →L[ℝ] F) (δ_ker : ℝ) : Prop :=
  haveI : (LinearMap.ker A.toLinearMap).HasOrthogonalProjection :=
    Submodule.HasOrthogonalProjection.ofCompleteSpace _
  ∀ x₁ ∈ S, ∀ x₂ ∈ S,
    ‖(LinearMap.ker A.toLinearMap).starProjection (x₁ - x₂)‖ ≤ δ_ker * ‖x₁ - x₂‖

/-- Coercivity of `A` on `(ker A)ᗮ`: `σ_min ^ 2 * ‖w‖ ^ 2 ≤ ‖A w‖ ^ 2`. -/
def HasRangeCoercivity (A : E →L[ℝ] F) (σ_min : ℝ) : Prop :=
  ∀ w ∈ (LinearMap.ker A.toLinearMap)ᗮ, σ_min ^ 2 * ‖w‖ ^ 2 ≤ ‖A w‖ ^ 2

/-- Remark: `δ_ker` is ALWAYS bounded above by the RIC `δ` of `μ₀ A^* A` for EVERY `μ₀ > 0`
    (strictly weaker than RIC under ill-conditioning!). -/
theorem nullSpaceAlignment_le_RIC
    (S : Set E) (A : E →L[ℝ] F) {μ₀ δ : ℝ}
    (hRIC : HasRIC S (μ₀ • normalOp A) δ) :
    HasNullSpaceAlignment S A δ := by
  haveI : (LinearMap.ker A.toLinearMap).HasOrthogonalProjection :=
    Submodule.HasOrthogonalProjection.ofCompleteSpace _
  set K₀ := LinearMap.ker A.toLinearMap
  intro x₁ hx₁ x₂ hx₂
  set v := x₁ - x₂
  set v₀ := K₀.starProjection v
  set v₁ := K₀ᗮ.starProjection v
  have hv_split : v₀ + v₁ = v := K₀.starProjection_add_starProjection_orthogonal v
  have hv₀_mem : v₀ ∈ K₀ := Submodule.starProjection_apply_mem K₀ v
  have hv₁_mem : v₁ ∈ K₀ᗮ := Submodule.starProjection_apply_mem K₀ᗮ v
  have hAv₀ : A v₀ = 0 := hv₀_mem
  have hNv₀ : normalOp A v₀ = 0 := by rw [normalOp_apply, hAv₀, map_zero]
  have hNv₁_mem : normalOp A v₁ ∈ K₀ᗮ := by
    rw [Submodule.mem_orthogonal]
    intro u hu
    rw [normalOp_apply, ContinuousLinearMap.adjoint_inner_right]
    have hAu : A u = 0 := hu
    rw [hAu, inner_zero_left]
  set w₁ := v₁ - μ₀ • normalOp A v₁
  have hw₁_mem : w₁ ∈ K₀ᗮ := K₀ᗮ.sub_mem hv₁_mem (K₀ᗮ.smul_mem μ₀ hNv₁_mem)
  have horth : ⟪v₀, w₁⟫ = 0 := (Submodule.mem_orthogonal K₀ w₁).mp hw₁_mem v₀ hv₀_mem
  have hBv : (ContinuousLinearMap.id ℝ E - μ₀ • normalOp A) v = v₀ + w₁ := by
    rw [← hv_split]
    simp only [sub_apply, ContinuousLinearMap.id_apply, smul_apply, map_add, hNv₀, w₁]
    module
  have hnorm_sq : ‖v₀‖ ^ 2 ≤ ‖(ContinuousLinearMap.id ℝ E - μ₀ • normalOp A) v‖ ^ 2 := by
    rw [hBv, norm_add_sq_real, horth]
    nlinarith [sq_nonneg ‖w₁‖]
  have hle : ‖v₀‖ ≤ ‖(ContinuousLinearMap.id ℝ E - μ₀ • normalOp A) v‖ :=
    le_of_sq_le_sq hnorm_sq (norm_nonneg _)
  exact le_trans hle (hRIC x₁ hx₁ x₂ hx₂)

/-- Helper: `normalOp A` maps `(ker A)ᗮ` into `(ker A)ᗮ` and vanishes on `ker A`. -/
private lemma normalOp_mem_ker_orthogonal (A : E →L[ℝ] F) {w : E}
    (hw : w ∈ (LinearMap.ker A.toLinearMap)ᗮ) :
    normalOp A w ∈ (LinearMap.ker A.toLinearMap)ᗮ := by
  rw [Submodule.mem_orthogonal]
  intro u hu
  rw [normalOp_apply, ContinuousLinearMap.adjoint_inner_right]
  have hAu : A u = 0 := hu
  rw [hAu, inner_zero_left]

/-- **Theorem 3A(i) (Null-Space Convergence of Classical RED Beyond GPGD's RIP Regime)**:
    Converges globally and linearly whenever `δ_ker * β < 1`, `λ + μ L ≤ 1`, and
    `Γ_null = β * (δ_ker + 1 / (1 + (μ / λ) * σ_min^2)) < 1` — completely independent
    of the condition number `κ^+(A)`! -/
theorem classical_red_nullspace_convergence
    (S : Set E) (A : E →L[ℝ] F) (P : E → E)
    (xhat x₀ : E) (e : F) (μ lam δ_ker β L σ_min : ℝ)
    (hxhat : xhat ∈ S)
    (hP_proj : IsGenProj S P)
    (hP_lip : IsRestrictedLipschitz S P β)
    (hNull : HasNullSpaceAlignment S A δ_ker)
    (hCoerc : HasRangeCoercivity A σ_min)
    (hA : ∀ v : E, ‖A v‖ ^ 2 ≤ L * ‖v‖ ^ 2)
    (hL : 0 ≤ L) (hσ : 0 < σ_min) (hμ : 0 < μ)
    (hlam0 : 0 < lam) (hlam1 : lam < 1)
    (hδ : 0 ≤ δ_ker) (hβ : 0 ≤ β)
    (hstep : lam + μ * L ≤ 1)
    (hΓ : β * (δ_ker + 1 / (1 + (μ / lam) * σ_min ^ 2)) < 1) :
    let Γ := β * (δ_ker + 1 / (1 + (μ / lam) * σ_min ^ 2))
    let y := A xhat + e
    ∀ n : ℕ,
      ‖redIter A P μ lam y x₀ n - xhat‖ ≤
        ((1 + Γ) / (1 - Γ)) * (1 - ((1 - Γ) / 2) * lam) ^ n * ‖x₀ - xhat‖ +
        (1 / (1 - Γ)) * (μ / lam) * ‖A.adjoint e‖ := by
  intro Γ y
  haveI : (LinearMap.ker A.toLinearMap).HasOrthogonalProjection :=
    Submodule.HasOrthogonalProjection.ofCompleteSpace _
  set K₀ := LinearMap.ker A.toLinearMap
  set q₀ : ℝ := 1 - lam
  set Q : E →L[ℝ] E := q₀ • ContinuousLinearMap.id ℝ E - μ • normalOp A
  have hq₀0 : 0 < q₀ := by dsimp [q₀]; linarith
  have hQ_norm : ‖Q‖ ≤ q₀ :=
    opNorm_sub_normalOp_le A hq₀0.le hμ.le hL hA (by dsimp [q₀]; nlinarith)
  set q₁_raw : ℝ := 1 - lam - μ * σ_min ^ 2
  set q₁ : ℝ := max 0 q₁_raw
  have hq₁0 : 0 ≤ q₁ := le_max_left 0 q₁_raw
  have hq₁_lt : q₁ < q₀ := by
    refine max_lt hq₀0 ?_
    dsimp [q₁_raw, q₀]
    nlinarith [sq_pos_of_pos hσ]
  have hq₁_pow_bound : ∀ w ∈ K₀ᗮ, ∀ m : ℕ, ‖(Q ^ m) w‖ ≤ q₁ ^ m * ‖w‖ := by
    have hQ_step : ∀ w ∈ K₀ᗮ, ‖Q w‖ ≤ q₁ * ‖w‖ := by
      intro w hw
      by_cases hw0 : w = 0
      · rw [hw0, map_zero, norm_zero, mul_zero]
      · have hσL : σ_min ^ 2 ≤ L := by
          have h1 := hCoerc w hw
          have h2 := hA w
          have hpos : 0 < ‖w‖ ^ 2 := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hw0)
          nlinarith
        have hq₁_raw_nonneg : 0 ≤ q₁_raw := by dsimp [q₁_raw]; nlinarith
        have hQ_symm : ∀ u ∈ K₀ᗮ, ∀ v ∈ K₀ᗮ, ⟪u, Q v⟫ = ⟪Q u, v⟫ := by
          intro u _ v _
          simp only [Q, sub_apply, smul_apply, ContinuousLinearMap.id_apply,
            inner_sub_right, inner_sub_left, inner_smul_right, inner_smul_left, conj_trivial]
          rw [inner_normalOp_symm]
        have hQ_inv : ∀ u ∈ K₀ᗮ, Q u ∈ K₀ᗮ := by
          intro u hu
          exact K₀ᗮ.sub_mem (K₀ᗮ.smul_mem q₀ hu) (K₀ᗮ.smul_mem μ (normalOp_mem_ker_orthogonal A hu))
        have hQ_pos : ∀ u ∈ K₀ᗮ, 0 ≤ ⟪u, Q u⟫ := by
          intro u _
          simp only [Q, sub_apply, smul_apply, ContinuousLinearMap.id_apply,
            inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, inner_normalOp_self]
          have := hA u
          dsimp [q₀]
          nlinarith
        have hQ_ub : ∀ u ∈ K₀ᗮ, ⟪u, Q u⟫ ≤ q₁_raw * ‖u‖ ^ 2 := by
          intro u hu
          simp only [Q, sub_apply, smul_apply, ContinuousLinearMap.id_apply,
            inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, inner_normalOp_self]
          have := hCoerc u hu
          dsimp [q₀, q₁_raw]
          nlinarith
        have hreid := reid_subspace_norm_bound K₀ᗮ Q hq₁_raw_nonneg hQ_symm hQ_inv hQ_pos hQ_ub w hw
        exact le_trans hreid (mul_le_mul_of_nonneg_right (le_max_right 0 q₁_raw) (norm_nonneg w))
    have hQ_inv : ∀ u ∈ K₀ᗮ, Q u ∈ K₀ᗮ := by
      intro u hu
      exact K₀ᗮ.sub_mem (K₀ᗮ.smul_mem q₀ hu) (K₀ᗮ.smul_mem μ (normalOp_mem_ker_orthogonal A hu))
    intro w hw m
    induction m with
    | zero => simp
    | succ m ih =>
      have hQm_mem : (Q ^ m) w ∈ K₀ᗮ := by
        clear ih
        induction m with
        | zero => simpa using hw
        | succ k ihk =>
          rw [pow_succ', mul_apply_eq_comp]
          exact hQ_inv _ ihk
      rw [pow_succ', mul_apply_eq_comp, pow_succ']
      calc
        ‖Q ((Q ^ m) w)‖ ≤ q₁ * ‖(Q ^ m) w‖ := hQ_step _ hQm_mem
        _ ≤ q₁ * (q₁ ^ m * ‖w‖) := mul_le_mul_of_nonneg_left ih hq₁0
        _ = q₁ * q₁ ^ m * ‖w‖ := by ring
  have hQ_ker : ∀ u ∈ K₀, ∀ m : ℕ, (Q ^ m) u = q₀ ^ m • u := by
    intro u hu m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', mul_apply_eq_comp, ih, map_smul]
      have hQu : Q u = q₀ • u := by
        simp only [Q, sub_apply, smul_apply, ContinuousLinearMap.id_apply, normalOp_apply]
        have hAu : A u = 0 := hu
        rw [hAu, map_zero, smul_zero, sub_zero]
      rw [hQu, smul_smul, pow_succ', mul_comm]
  have hQ_secant : ∀ x₁ ∈ S, ∀ x₂ ∈ S, ∀ m : ℕ,
      ‖(Q ^ m) (x₁ - x₂)‖ ≤ (δ_ker * q₀ ^ m + 1 * q₁ ^ m) * ‖x₁ - x₂‖ := by
    intro x₁ hx₁ x₂ hx₂ m
    set v := x₁ - x₂
    set v₀ := K₀.starProjection v
    set v₁ := K₀ᗮ.starProjection v
    have hv : v₀ + v₁ = v := K₀.starProjection_add_starProjection_orthogonal v
    have hv₀_mem : v₀ ∈ K₀ := Submodule.starProjection_apply_mem K₀ v
    have hv₁_mem : v₁ ∈ K₀ᗮ := Submodule.starProjection_apply_mem K₀ᗮ v
    have hv₁_le : ‖v₁‖ ≤ ‖v‖ := by
      have h := K₀ᗮ.norm_starProjection_apply_le v
      exact h
    have hv₀_le : ‖v₀‖ ≤ δ_ker * ‖v‖ := hNull x₁ hx₁ x₂ hx₂
    calc
      ‖(Q ^ m) v‖ = ‖(Q ^ m) v₀ + (Q ^ m) v₁‖ := by rw [← hv, map_add]
      _ ≤ ‖(Q ^ m) v₀‖ + ‖(Q ^ m) v₁‖ := norm_add_le _ _
      _ = q₀ ^ m * ‖v₀‖ + ‖(Q ^ m) v₁‖ := by
        rw [hQ_ker v₀ hv₀_mem m, norm_smul, Real.norm_of_nonneg (pow_nonneg hq₀0.le m)]
      _ ≤ q₀ ^ m * (δ_ker * ‖v‖) + q₁ ^ m * ‖v₁‖ := by
        gcongr
        exact hq₁_pow_bound v₁ hv₁_mem m
      _ ≤ q₀ ^ m * (δ_ker * ‖v‖) + q₁ ^ m * ‖v‖ := by gcongr
      _ = (δ_ker * q₀ ^ m + 1 * q₁ ^ m) * ‖v‖ := by ring
  have hQpow : ∀ k : ℕ, ∀ v : E, ‖(Q ^ k) v‖ ≤ q₀ ^ k * ‖v‖ := by
    intro k
    induction k with
    | zero => intro v; simp
    | succ k ih =>
      intro v
      rw [pow_succ', mul_apply_eq_comp, pow_succ']
      calc
        ‖Q ((Q ^ k) v)‖ ≤ ‖Q‖ * ‖(Q ^ k) v‖ := Q.le_opNorm _
        _ ≤ q₀ * (q₀ ^ k * ‖v‖) := mul_le_mul hQ_norm (ih v) (norm_nonneg _) hq₀0.le
        _ = q₀ * q₀ ^ k * ‖v‖ := by ring
  set err : ℕ → E := fun n => redIter A P μ lam y x₀ n - xhat
  set p : ℕ → E := fun n => P (redIter A P μ lam y x₀ n) - xhat
  have herr_step : ∀ n, err (n + 1) = Q (err n) + lam • p n + μ • A.adjoint e := by
    intro n
    simp only [err, p, redIter, redStep, Q, q₀, sub_apply,
      smul_apply, ContinuousLinearMap.id_apply, normalOp_apply]
    have hAy : A (redIter A P μ lam y x₀ n) - y =
        A (redIter A P μ lam y x₀ n - xhat) - e := by
      dsimp [y]; rw [map_sub]; abel
    rw [hAy, map_sub, smul_sub, sub_smul, one_smul, smul_sub, smul_sub]
    module
  have hunroll := linear_recurrence_unroll Q (fun n => lam • p n) (μ • A.adjoint e) err herr_step
  have hrec : ∀ n : ℕ,
      ‖err n‖ ≤ q₀ ^ n * ‖err 0‖ +
        lam * β * (∑ j ∈ Finset.range n,
          (δ_ker * q₀ ^ (n - 1 - j) + 1 * q₁ ^ (n - 1 - j)) * ‖err j‖) +
        (μ / lam) * ‖A.adjoint e‖ := by
    intro n
    rw [hunroll n]
    have h1 : ‖(Q ^ n) (err 0)‖ ≤ q₀ ^ n * ‖err 0‖ := hQpow n (err 0)
    have h2 : ‖∑ j ∈ Finset.range n, (Q ^ (n - 1 - j)) (lam • p j)‖ ≤
        lam * β * ∑ j ∈ Finset.range n,
          (δ_ker * q₀ ^ (n - 1 - j) + 1 * q₁ ^ (n - 1 - j)) * ‖err j‖ := by
      calc
        ‖∑ j ∈ Finset.range n, (Q ^ (n - 1 - j)) (lam • p j)‖
            ≤ ∑ j ∈ Finset.range n, ‖(Q ^ (n - 1 - j)) (lam • p j)‖ := norm_sum_le _ _
        _ ≤ ∑ j ∈ Finset.range n,
              lam * β * ((δ_ker * q₀ ^ (n - 1 - j) + 1 * q₁ ^ (n - 1 - j)) * ‖err j‖) := by
          refine Finset.sum_le_sum ?_
          intro j _
          rw [map_smul, norm_smul, Real.norm_of_nonneg hlam0.le]
          have hpow := hQ_secant (P (redIter A P μ lam y x₀ j))
            (hP_proj _) xhat hxhat (n - 1 - j)
          have hlip := hP_lip (redIter A P μ lam y x₀ j) xhat hxhat
          have hc0 : 0 ≤ δ_ker * q₀ ^ (n - 1 - j) + 1 * q₁ ^ (n - 1 - j) := by positivity
          calc
            lam * ‖(Q ^ (n - 1 - j)) (p j)‖
                ≤ lam * ((δ_ker * q₀ ^ (n - 1 - j) + 1 * q₁ ^ (n - 1 - j)) * ‖p j‖) := by gcongr
            _ ≤ lam * ((δ_ker * q₀ ^ (n - 1 - j) + 1 * q₁ ^ (n - 1 - j)) * (β * ‖err j‖)) := by gcongr
            _ = lam * β * ((δ_ker * q₀ ^ (n - 1 - j) + 1 * q₁ ^ (n - 1 - j)) * ‖err j‖) := by ring
        _ = _ := by rw [← Finset.mul_sum]
    have h3 : ‖∑ j ∈ Finset.range n, (Q ^ j) (μ • A.adjoint e)‖ ≤
        (μ / lam) * ‖A.adjoint e‖ := by
      calc
        ‖∑ j ∈ Finset.range n, (Q ^ j) (μ • A.adjoint e)‖
            ≤ ∑ j ∈ Finset.range n, ‖(Q ^ j) (μ • A.adjoint e)‖ := norm_sum_le _ _
        _ ≤ ∑ j ∈ Finset.range n, q₀ ^ j * (μ * ‖A.adjoint e‖) := by
          refine Finset.sum_le_sum ?_
          intro j _
          calc
            ‖(Q ^ j) (μ • A.adjoint e)‖ ≤ q₀ ^ j * ‖μ • A.adjoint e‖ := hQpow j _
            _ = q₀ ^ j * (μ * ‖A.adjoint e‖) := by rw [norm_smul, Real.norm_of_nonneg hμ.le]
        _ = (∑ j ∈ Finset.range n, q₀ ^ j) * (μ * ‖A.adjoint e‖) := by rw [Finset.sum_mul]
        _ ≤ (1 / lam) * (μ * ‖A.adjoint e‖) := by
          have hsum : ∑ j ∈ Finset.range n, q₀ ^ j ≤ 1 / (1 - q₀) := by
            have hrev := sum_pow_le_inv hq₀0.le (by dsimp [q₀]; linarith) n
            have heq := Finset.sum_range_reflect (fun j => q₀ ^ j) n
            linarith
          have h1q0 : 1 - q₀ = lam := by dsimp [q₀]; ring
          rw [h1q0] at hsum
          gcongr
        _ = (μ / lam) * ‖A.adjoint e‖ := by ring
    calc
      ‖(Q ^ n) (err 0) + (∑ j ∈ Finset.range n, (Q ^ (n - 1 - j)) (lam • p j)) +
          ∑ j ∈ Finset.range n, (Q ^ j) (μ • A.adjoint e)‖
          ≤ ‖(Q ^ n) (err 0) + ∑ j ∈ Finset.range n, (Q ^ (n - 1 - j)) (lam • p j)‖ +
            ‖∑ j ∈ Finset.range n, (Q ^ j) (μ • A.adjoint e)‖ := norm_add_le _ _
      _ ≤ (‖(Q ^ n) (err 0)‖ + ‖∑ j ∈ Finset.range n, (Q ^ (n - 1 - j)) (lam • p j)‖) +
            ‖∑ j ∈ Finset.range n, (Q ^ j) (μ • A.adjoint e)‖ := by gcongr; exact norm_add_le _ _
      _ ≤ _ := by linarith
  -- Compare Γ_eff (with q₁ = max 0 q₁_raw) to Γ (with q₁_raw):
  -- If q₁_raw ≥ 0, they are equal; if q₁_raw < 0, K₀ᗮ must be {0}, so in fact q₁_raw ≤ 0
  -- implies 1 - q₁ = 1 < 1 - q₁_raw,Wait: handle K₀ᗮ = {0} cleanly!
  by_cases hK : ∃ w ∈ K₀ᗮ, w ≠ 0
  · obtain ⟨w, hw, hw0⟩ := hK
    have hσL : σ_min ^ 2 ≤ L := by
      have h1 := hCoerc w hw
      have h2 := hA w
      have hpos : 0 < ‖w‖ ^ 2 := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hw0)
      nlinarith
    have hq₁_eq : q₁ = q₁_raw := max_eq_right (by dsimp [q₁_raw]; nlinarith)
    have hratio : lam / (1 - q₁) = 1 / (1 + (μ / lam) * σ_min ^ 2) := by
      rw [hq₁_eq]
      have h1q : 1 - q₁_raw = lam + μ * σ_min ^ 2 := by dsimp [q₁_raw]; ring
      rw [h1q]
      have hd1 : lam + μ * σ_min ^ 2 ≠ 0 := by positivity
      have hd2 : 1 + (μ / lam) * σ_min ^ 2 ≠ 0 := by positivity
      field_simp [hlam0.ne', hd1, hd2]
    have hΓ_eq : β * (δ_ker + 1 * (lam / (1 - q₁))) = Γ := by
      rw [one_mul, hratio]
    intro n
    have hbound := unified_strong_induction_bound
      (e := fun k => ‖err k‖) (lam := lam) (q₁ := q₁) (β := β) (a := δ_ker) (b := 1)
      (η := (μ / lam) * ‖A.adjoint e‖)
      hlam0 hlam1 hq₁0 hq₁_lt hβ hδ (by norm_num) (by positivity) (norm_nonneg _)
      (by rw [hΓ_eq]; exact hΓ) hrec n
    rw [hΓ_eq] at hbound
    have hnoise : ((μ / lam) * ‖A.adjoint e‖) / (1 - Γ) =
        (1 / (1 - Γ)) * (μ / lam) * ‖A.adjoint e‖ := by ring
    simpa [err, redIter, hnoise] using hbound
  · -- Degenerate case K₀ᗮ = {0}: every vector is in K₀, so b = 0 suffices and Γ₀ = β * δ_ker ≤ Γ!
    push_neg at hK
    have hQ_secant0 : ∀ x₁ ∈ S, ∀ x₂ ∈ S, ∀ m : ℕ,
        ‖(Q ^ m) (x₁ - x₂)‖ ≤ (δ_ker * q₀ ^ m + 0 * (0 : ℝ) ^ m) * ‖x₁ - x₂‖ := by
      intro x₁ hx₁ x₂ hx₂ m
      set v := x₁ - x₂
      have hv₁ : K₀ᗮ.starProjection v = 0 := hK _ (Submodule.starProjection_apply_mem K₀ᗮ v)
      have hv : K₀.starProjection v = v := by
        have h := K₀.starProjection_add_starProjection_orthogonal v
        rw [hv₁, add_zero] at h; exact h
      have hv_mem : v ∈ K₀ := hv ▸ Submodule.starProjection_apply_mem K₀ v
      rw [hQ_ker v hv_mem m, norm_smul, Real.norm_of_nonneg (pow_nonneg hq₀0.le m)]
      have hv₀_le : ‖v‖ ≤ δ_ker * ‖v‖ := by
        have := hNull x₁ hx₁ x₂ hx₂; rwa [hv] at this
      calc
        q₀ ^ m * ‖v‖ ≤ q₀ ^ m * (δ_ker * ‖v‖) := by gcongr
        _ = (δ_ker * q₀ ^ m + 0 * (0 : ℝ) ^ m) * ‖v‖ := by ring
    have hrec0 : ∀ n : ℕ,
        ‖err n‖ ≤ q₀ ^ n * ‖err 0‖ +
          lam * β * (∑ j ∈ Finset.range n,
            (δ_ker * q₀ ^ (n - 1 - j) + 0 * (0 : ℝ) ^ (n - 1 - j)) * ‖err j‖) +
          (μ / lam) * ‖A.adjoint e‖ := by
      intro n
      rw [hunroll n]
      have h1 : ‖(Q ^ n) (err 0)‖ ≤ q₀ ^ n * ‖err 0‖ := hQpow n (err 0)
      have h2 : ‖∑ j ∈ Finset.range n, (Q ^ (n - 1 - j)) (lam • p j)‖ ≤
          lam * β * ∑ j ∈ Finset.range n,
            (δ_ker * q₀ ^ (n - 1 - j) + 0 * (0 : ℝ) ^ (n - 1 - j)) * ‖err j‖ := by
        calc
          ‖∑ j ∈ Finset.range n, (Q ^ (n - 1 - j)) (lam • p j)‖
              ≤ ∑ j ∈ Finset.range n, ‖(Q ^ (n - 1 - j)) (lam • p j)‖ := norm_sum_le _ _
          _ ≤ ∑ j ∈ Finset.range n,
                lam * β * ((δ_ker * q₀ ^ (n - 1 - j) + 0 * (0 : ℝ) ^ (n - 1 - j)) * ‖err j‖) := by
            refine Finset.sum_le_sum ?_
            intro j _
            rw [map_smul, norm_smul, Real.norm_of_nonneg hlam0.le]
            have hpow := hQ_secant0 (P (redIter A P μ lam y x₀ j)) (hP_proj _) xhat hxhat (n - 1 - j)
            have hlip := hP_lip (redIter A P μ lam y x₀ j) xhat hxhat
            have hc0 : 0 ≤ δ_ker * q₀ ^ (n - 1 - j) + 0 * (0 : ℝ) ^ (n - 1 - j) := by positivity
            calc
              lam * ‖(Q ^ (n - 1 - j)) (p j)‖
                  ≤ lam * ((δ_ker * q₀ ^ (n - 1 - j) + 0 * (0 : ℝ) ^ (n - 1 - j)) * ‖p j‖) := by gcongr
              _ ≤ lam * ((δ_ker * q₀ ^ (n - 1 - j) + 0 * (0 : ℝ) ^ (n - 1 - j)) * (β * ‖err j‖)) := by gcongr
              _ = lam * β * ((δ_ker * q₀ ^ (n - 1 - j) + 0 * (0 : ℝ) ^ (n - 1 - j)) * ‖err j‖) := by ring
          _ = _ := by rw [← Finset.mul_sum]
      have h3 : ‖∑ j ∈ Finset.range n, (Q ^ j) (μ • A.adjoint e)‖ ≤
          (μ / lam) * ‖A.adjoint e‖ := by
        calc
          ‖∑ j ∈ Finset.range n, (Q ^ j) (μ • A.adjoint e)‖
              ≤ ∑ j ∈ Finset.range n, ‖(Q ^ j) (μ • A.adjoint e)‖ := norm_sum_le _ _
          _ ≤ ∑ j ∈ Finset.range n, q₀ ^ j * (μ * ‖A.adjoint e‖) := by
            refine Finset.sum_le_sum ?_
            intro j _
            calc
              ‖(Q ^ j) (μ • A.adjoint e)‖ ≤ q₀ ^ j * ‖μ • A.adjoint e‖ := hQpow j _
              _ = q₀ ^ j * (μ * ‖A.adjoint e‖) := by rw [norm_smul, Real.norm_of_nonneg hμ.le]
          _ = (∑ j ∈ Finset.range n, q₀ ^ j) * (μ * ‖A.adjoint e‖) := by rw [Finset.sum_mul]
          _ ≤ (1 / lam) * (μ * ‖A.adjoint e‖) := by
            have hsum : ∑ j ∈ Finset.range n, q₀ ^ j ≤ 1 / (1 - q₀) := by
              have hrev := sum_pow_le_inv hq₀0.le (by dsimp [q₀]; linarith) n
              have heq := Finset.sum_range_reflect (fun j => q₀ ^ j) n
              linarith
            have h1q0 : 1 - q₀ = lam := by dsimp [q₀]; ring
            rw [h1q0] at hsum
            gcongr
          _ = (μ / lam) * ‖A.adjoint e‖ := by ring
      calc
        ‖(Q ^ n) (err 0) + (∑ j ∈ Finset.range n, (Q ^ (n - 1 - j)) (lam • p j)) +
            ∑ j ∈ Finset.range n, (Q ^ j) (μ • A.adjoint e)‖
            ≤ ‖(Q ^ n) (err 0) + ∑ j ∈ Finset.range n, (Q ^ (n - 1 - j)) (lam • p j)‖ +
              ‖∑ j ∈ Finset.range n, (Q ^ j) (μ • A.adjoint e)‖ := norm_add_le _ _
        _ ≤ (‖(Q ^ n) (err 0)‖ + ‖∑ j ∈ Finset.range n, (Q ^ (n - 1 - j)) (lam • p j)‖) +
              ‖∑ j ∈ Finset.range n, (Q ^ j) (μ • A.adjoint e)‖ := by gcongr; exact norm_add_le _ _
        _ ≤ _ := by linarith
    set Γ₀ : ℝ := β * (δ_ker + 0 * (lam / (1 - 0)))
    have hΓ₀_le : Γ₀ ≤ Γ := by
      dsimp [Γ₀, Γ]
      have : 0 ≤ 1 / (1 + (μ / lam) * σ_min ^ 2) := by positivity
      nlinarith
    have hΓ₀_lt : Γ₀ < 1 := lt_of_le_of_lt hΓ₀_le hΓ
    have hΓ₀_nonneg : 0 ≤ Γ₀ := by dsimp [Γ₀]; positivity
    intro n
    have hbound := unified_strong_induction_bound
      (e := fun k => ‖err k‖) (lam := lam) (q₁ := 0) (β := β) (a := δ_ker) (b := 0)
      (η := (μ / lam) * ‖A.adjoint e‖)
      hlam0 hlam1 le_rfl hq₀0 hβ hδ le_rfl (by positivity) (norm_nonneg _)
      hΓ₀_lt hrec0 n
    have h1Γ_pos : 0 < 1 - Γ := sub_pos.mpr hΓ
    have h1Γ₀_pos : 0 < 1 - Γ₀ := sub_pos.mpr hΓ₀_lt
    have hC_le : (1 + Γ₀) / (1 - Γ₀) ≤ (1 + Γ) / (1 - Γ) := by
      rw [div_le_div_iff₀ h1Γ₀_pos h1Γ_pos]
      nlinarith
    have hρ_le : 1 - ((1 - Γ₀) / 2) * lam ≤ 1 - ((1 - Γ) / 2) * lam := by nlinarith
    have hρ₀_nonneg : 0 ≤ 1 - ((1 - Γ₀) / 2) * lam := by nlinarith
    have hpow_le : (1 - ((1 - Γ₀) / 2) * lam) ^ n ≤ (1 - ((1 - Γ) / 2) * lam) ^ n :=
      pow_le_pow_left₀ hρ₀_nonneg hρ_le n
    have hnoise_le : ((μ / lam) * ‖A.adjoint e‖) / (1 - Γ₀) ≤
        (1 / (1 - Γ)) * (μ / lam) * ‖A.adjoint e‖ := by
      have hdiv : 1 / (1 - Γ₀) ≤ 1 / (1 - Γ) :=
        one_div_le_one_div_of_le h1Γ_pos (by linarith)
      have hnonneg : 0 ≤ (μ / lam) * ‖A.adjoint e‖ := by positivity
      calc
        ((μ / lam) * ‖A.adjoint e‖) / (1 - Γ₀)
            = (1 / (1 - Γ₀)) * ((μ / lam) * ‖A.adjoint e‖) := by ring
        _ ≤ (1 / (1 - Γ)) * ((μ / lam) * ‖A.adjoint e‖) := by gcongr
        _ = (1 / (1 - Γ)) * (μ / lam) * ‖A.adjoint e‖ := by ring
    have hmul1 : ((1 + Γ₀) / (1 - Γ₀)) * (1 - ((1 - Γ₀) / 2) * lam) ^ n ≤
        ((1 + Γ) / (1 - Γ)) * (1 - ((1 - Γ) / 2) * lam) ^ n :=
      mul_le_mul hC_le hpow_le (pow_nonneg hρ₀_nonneg n) (by positivity)
    have hmul2 := mul_le_mul_of_nonneg_right hmul1 (norm_nonneg (x₀ - xhat))
    have herr0 : err 0 = x₀ - xhat := rfl
    have hbound' : ‖err n‖ ≤
        ((1 + Γ₀) / (1 - Γ₀)) * (1 - ((1 - Γ₀) / 2) * lam) ^ n * ‖x₀ - xhat‖ +
          ((μ / lam) * ‖A.adjoint e‖) / (1 - Γ₀) := by
      rw [← herr0]
      exact hbound
    exact le_trans hbound' (add_le_add hmul2 hnoise_le)

/-- **Theorem 3A(ii) (Null-Space Convergence of Modified RED Beyond GPGD's RIP Regime)**:
    Converges globally and linearly whenever `δ_ker * β < 1`, `μ L ≤ 1`, `s = 1 - μ σ_min^2`,
    and `Γ_mod = β * (δ_ker + (lam * s) / (1 - (1 - lam) * s)) < 1` (holds for all
    sufficiently small `lam > 0`). -/
theorem modRed_nullspace_convergence
    (S : Set E) (A : E →L[ℝ] F) (P : E → E)
    (xhat x₀ : E) (e : F) (μ lam δ_ker β L σ_min : ℝ)
    (hxhat : xhat ∈ S)
    (hP_proj : IsGenProj S P)
    (hP_lip : IsRestrictedLipschitz S P β)
    (hNull : HasNullSpaceAlignment S A δ_ker)
    (hCoerc : HasRangeCoercivity A σ_min)
    (hA : ∀ v : E, ‖A v‖ ^ 2 ≤ L * ‖v‖ ^ 2)
    (hL : 0 ≤ L) (hσ : 0 < σ_min) (hμ : 0 < μ)
    (hlam0 : 0 < lam) (hlam1 : lam < 1)
    (hδ : 0 ≤ δ_ker) (hβ : 0 ≤ β)
    (hμL : μ * L ≤ 1)
    (hs0 : 0 ≤ 1 - μ * σ_min ^ 2)
    (hΓ : β * (δ_ker + (lam * (1 - μ * σ_min ^ 2)) / (1 - (1 - lam) * (1 - μ * σ_min ^ 2))) < 1) :
    let s := 1 - μ * σ_min ^ 2
    let Γ := β * (δ_ker + (lam * s) / (1 - (1 - lam) * s))
    let y := A xhat + e
    ∀ n : ℕ,
      ‖modRedIter A P μ lam y x₀ n - xhat‖ ≤
        ((1 + Γ) / (1 - Γ)) * (1 - ((1 - Γ) / 2) * lam) ^ n * ‖x₀ - xhat‖ +
        (1 / (1 - Γ)) * (μ / lam) * ‖A.adjoint e‖ := by
  intro s Γ y
  haveI : (LinearMap.ker A.toLinearMap).HasOrthogonalProjection :=
    Submodule.HasOrthogonalProjection.ofCompleteSpace _
  set K₀ := LinearMap.ker A.toLinearMap
  set M : E →L[ℝ] E := ContinuousLinearMap.id ℝ E - μ • normalOp A
  set q₀ : ℝ := 1 - lam
  set Q : E →L[ℝ] E := q₀ • M
  set q₁ : ℝ := q₀ * s
  have hq₀0 : 0 < q₀ := by dsimp [q₀]; linarith
  have hs1 : s < 1 := by dsimp [s]; nlinarith [sq_pos_of_pos hσ]
  have hq₁0 : 0 ≤ q₁ := mul_nonneg hq₀0.le hs0
  have hq₁_lt : q₁ < q₀ := by dsimp [q₁]; nlinarith
  have hM_norm : ‖M‖ ≤ 1 := by
    have h := opNorm_sub_normalOp_le A (q₀ := 1) (by norm_num) hμ.le hL hA (by linarith)
    simpa [M, one_smul] using h
  have hQ_norm : ‖Q‖ ≤ q₀ := by
    rw [show Q = q₀ • M from rfl, norm_smul, Real.norm_of_nonneg hq₀0.le]
    nlinarith
  have hM_symm : ∀ u ∈ K₀ᗮ, ∀ v ∈ K₀ᗮ, ⟪u, M v⟫ = ⟪M u, v⟫ := by
    intro u _ v _
    simp only [M, sub_apply, ContinuousLinearMap.id_apply, smul_apply,
      inner_sub_right, inner_sub_left, inner_smul_right, inner_smul_left, conj_trivial]
    rw [inner_normalOp_symm]
  have hM_inv : ∀ u ∈ K₀ᗮ, M u ∈ K₀ᗮ := by
    intro u hu
    exact K₀ᗮ.sub_mem hu (K₀ᗮ.smul_mem μ (normalOp_mem_ker_orthogonal A hu))
  have hM_pos : ∀ u ∈ K₀ᗮ, 0 ≤ ⟪u, M u⟫ := by
    intro u _
    simp only [M, sub_apply, ContinuousLinearMap.id_apply, smul_apply,
      inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, inner_normalOp_self]
    have := hA u
    nlinarith
  have hM_ub : ∀ u ∈ K₀ᗮ, ⟪u, M u⟫ ≤ s * ‖u‖ ^ 2 := by
    intro u hu
    simp only [M, sub_apply, ContinuousLinearMap.id_apply, smul_apply,
      inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, inner_normalOp_self]
    have := hCoerc u hu
    dsimp [s]
    nlinarith
  have hM_step : ∀ w ∈ K₀ᗮ, ‖M w‖ ≤ s * ‖w‖ :=
    reid_subspace_norm_bound K₀ᗮ M hs0 hM_symm hM_inv hM_pos hM_ub
  have hQM_pow : ∀ w ∈ K₀ᗮ, ∀ m : ℕ, ‖(Q ^ m) (M w)‖ ≤ s * q₁ ^ m * ‖w‖ := by
    intro w hw m
    have hQ_step : ∀ u ∈ K₀ᗮ, ‖Q u‖ ≤ q₁ * ‖u‖ := by
      intro u hu
      simp only [Q, smul_apply, norm_smul, Real.norm_of_nonneg hq₀0.le]
      calc
        q₀ * ‖M u‖ ≤ q₀ * (s * ‖u‖) := mul_le_mul_of_nonneg_left (hM_step u hu) hq₀0.le
        _ = q₁ * ‖u‖ := by dsimp [q₁]; ring
    have hQ_inv : ∀ u ∈ K₀ᗮ, Q u ∈ K₀ᗮ := fun u hu => K₀ᗮ.smul_mem q₀ (hM_inv u hu)
    induction m with
    | zero =>
      simp only [pow_zero, one_apply_eq_self, mul_one]
      exact hM_step w hw
    | succ m ih =>
      have hQm_mem : (Q ^ m) (M w) ∈ K₀ᗮ := by
        clear ih
        have hMw : M w ∈ K₀ᗮ := hM_inv w hw
        induction m with
        | zero => simpa using hMw
        | succ k ihk =>
          rw [pow_succ', mul_apply_eq_comp]
          exact hQ_inv _ ihk
      rw [pow_succ', mul_apply_eq_comp, pow_succ']
      calc
        ‖Q ((Q ^ m) (M w))‖ ≤ q₁ * ‖(Q ^ m) (M w)‖ := hQ_step _ hQm_mem
        _ ≤ q₁ * (s * q₁ ^ m * ‖w‖) := mul_le_mul_of_nonneg_left ih hq₁0
        _ = s * (q₁ * q₁ ^ m) * ‖w‖ := by ring
  have hM_ker : ∀ u ∈ K₀, M u = u := by
    intro u hu
    simp only [M, sub_apply, ContinuousLinearMap.id_apply, smul_apply, normalOp_apply]
    have hAu : A u = 0 := hu
    rw [hAu, map_zero, smul_zero, sub_zero]
  have hQ_ker : ∀ u ∈ K₀, ∀ m : ℕ, (Q ^ m) u = q₀ ^ m • u := by
    intro u hu m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', mul_apply_eq_comp, ih, map_smul]
      have hQu : Q u = q₀ • u := by simp [Q, hM_ker u hu]
      rw [hQu, smul_smul, pow_succ', mul_comm]
  have hQM_secant : ∀ x₁ ∈ S, ∀ x₂ ∈ S, ∀ m : ℕ,
      ‖(Q ^ m) (M (x₁ - x₂))‖ ≤ (δ_ker * q₀ ^ m + s * q₁ ^ m) * ‖x₁ - x₂‖ := by
    intro x₁ hx₁ x₂ hx₂ m
    set v := x₁ - x₂
    set v₀ := K₀.starProjection v
    set v₁ := K₀ᗮ.starProjection v
    have hv : v₀ + v₁ = v := K₀.starProjection_add_starProjection_orthogonal v
    have hv₀_mem : v₀ ∈ K₀ := Submodule.starProjection_apply_mem K₀ v
    have hv₁_mem : v₁ ∈ K₀ᗮ := Submodule.starProjection_apply_mem K₀ᗮ v
    have hv₁_le : ‖v₁‖ ≤ ‖v‖ := K₀ᗮ.norm_starProjection_apply_le v
    have hv₀_le : ‖v₀‖ ≤ δ_ker * ‖v‖ := hNull x₁ hx₁ x₂ hx₂
    calc
      ‖(Q ^ m) (M v)‖ = ‖(Q ^ m) v₀ + (Q ^ m) (M v₁)‖ := by
        rw [← hv, map_add, map_add, hM_ker v₀ hv₀_mem]
      _ ≤ ‖(Q ^ m) v₀‖ + ‖(Q ^ m) (M v₁)‖ := norm_add_le _ _
      _ = q₀ ^ m * ‖v₀‖ + ‖(Q ^ m) (M v₁)‖ := by
        rw [hQ_ker v₀ hv₀_mem m, norm_smul, Real.norm_of_nonneg (pow_nonneg hq₀0.le m)]
      _ ≤ q₀ ^ m * (δ_ker * ‖v‖) + s * q₁ ^ m * ‖v₁‖ := by
        gcongr
        exact hQM_pow v₁ hv₁_mem m
      _ ≤ q₀ ^ m * (δ_ker * ‖v‖) + s * q₁ ^ m * ‖v‖ := by gcongr
      _ = (δ_ker * q₀ ^ m + s * q₁ ^ m) * ‖v‖ := by ring
  have hQpow : ∀ k : ℕ, ∀ v : E, ‖(Q ^ k) v‖ ≤ q₀ ^ k * ‖v‖ := by
    intro k
    induction k with
    | zero => intro v; simp
    | succ k ih =>
      intro v
      rw [pow_succ', mul_apply_eq_comp, pow_succ']
      calc
        ‖Q ((Q ^ k) v)‖ ≤ ‖Q‖ * ‖(Q ^ k) v‖ := Q.le_opNorm _
        _ ≤ q₀ * (q₀ ^ k * ‖v‖) := mul_le_mul hQ_norm (ih v) (norm_nonneg _) hq₀0.le
        _ = q₀ * q₀ ^ k * ‖v‖ := by ring
  set err : ℕ → E := fun n => modRedIter A P μ lam y x₀ n - xhat
  set p : ℕ → E := fun n => P (modRedIter A P μ lam y x₀ n) - xhat
  have herr_step : ∀ n, err (n + 1) = Q (err n) + lam • M (p n) + μ • A.adjoint e := by
    intro n
    set x := modRedIter A P μ lam y x₀ n
    set z := (1 - lam) • x + lam • P x
    have hz : z - xhat = q₀ • err n + lam • p n := by
      simp only [z, q₀, err, p, x, smul_sub, sub_smul, one_smul]
      abel
    have herr_M : modRedStep A P μ lam y x - xhat = M (z - xhat) + μ • A.adjoint e := by
      simp only [modRedStep, z, y, M, sub_apply, ContinuousLinearMap.id_apply, smul_apply,
        normalOp_apply]
      have hAy : A z - (A xhat + e) = A (z - xhat) - e := by rw [map_sub]; abel
      rw [hAy, map_sub, smul_sub]
      abel
    change modRedStep A P μ lam y x - xhat = Q (err n) + lam • M (p n) + μ • A.adjoint e
    rw [herr_M, hz, map_add, map_smul, map_smul]
    simp [Q]
  have hunroll := linear_recurrence_unroll Q (fun n => lam • M (p n)) (μ • A.adjoint e) err herr_step
  have hrec : ∀ n : ℕ,
      ‖err n‖ ≤ q₀ ^ n * ‖err 0‖ +
        lam * β * (∑ j ∈ Finset.range n,
          (δ_ker * q₀ ^ (n - 1 - j) + s * q₁ ^ (n - 1 - j)) * ‖err j‖) +
        (μ / lam) * ‖A.adjoint e‖ := by
    intro n
    rw [hunroll n]
    have h1 : ‖(Q ^ n) (err 0)‖ ≤ q₀ ^ n * ‖err 0‖ := hQpow n (err 0)
    have h2 : ‖∑ j ∈ Finset.range n, (Q ^ (n - 1 - j)) (lam • M (p j))‖ ≤
        lam * β * ∑ j ∈ Finset.range n,
          (δ_ker * q₀ ^ (n - 1 - j) + s * q₁ ^ (n - 1 - j)) * ‖err j‖ := by
      calc
        ‖∑ j ∈ Finset.range n, (Q ^ (n - 1 - j)) (lam • M (p j))‖
            ≤ ∑ j ∈ Finset.range n, ‖(Q ^ (n - 1 - j)) (lam • M (p j))‖ := norm_sum_le _ _
        _ ≤ ∑ j ∈ Finset.range n,
              lam * β * ((δ_ker * q₀ ^ (n - 1 - j) + s * q₁ ^ (n - 1 - j)) * ‖err j‖) := by
          refine Finset.sum_le_sum ?_
          intro j _
          rw [map_smul, norm_smul, Real.norm_of_nonneg hlam0.le]
          have hpow := hQM_secant (P (modRedIter A P μ lam y x₀ j)) (hP_proj _) xhat hxhat (n - 1 - j)
          have hlip := hP_lip (modRedIter A P μ lam y x₀ j) xhat hxhat
          have hc0 : 0 ≤ δ_ker * q₀ ^ (n - 1 - j) + s * q₁ ^ (n - 1 - j) := by positivity
          calc
            lam * ‖(Q ^ (n - 1 - j)) (M (p j))‖
                ≤ lam * ((δ_ker * q₀ ^ (n - 1 - j) + s * q₁ ^ (n - 1 - j)) * ‖p j‖) := by gcongr
            _ ≤ lam * ((δ_ker * q₀ ^ (n - 1 - j) + s * q₁ ^ (n - 1 - j)) * (β * ‖err j‖)) := by gcongr
            _ = lam * β * ((δ_ker * q₀ ^ (n - 1 - j) + s * q₁ ^ (n - 1 - j)) * ‖err j‖) := by ring
        _ = _ := by rw [← Finset.mul_sum]
    have h3 : ‖∑ j ∈ Finset.range n, (Q ^ j) (μ • A.adjoint e)‖ ≤
        (μ / lam) * ‖A.adjoint e‖ := by
      calc
        ‖∑ j ∈ Finset.range n, (Q ^ j) (μ • A.adjoint e)‖
            ≤ ∑ j ∈ Finset.range n, ‖(Q ^ j) (μ • A.adjoint e)‖ := norm_sum_le _ _
        _ ≤ ∑ j ∈ Finset.range n, q₀ ^ j * (μ * ‖A.adjoint e‖) := by
          refine Finset.sum_le_sum ?_
          intro j _
          calc
            ‖(Q ^ j) (μ • A.adjoint e)‖ ≤ q₀ ^ j * ‖μ • A.adjoint e‖ := hQpow j _
            _ = q₀ ^ j * (μ * ‖A.adjoint e‖) := by rw [norm_smul, Real.norm_of_nonneg hμ.le]
        _ = (∑ j ∈ Finset.range n, q₀ ^ j) * (μ * ‖A.adjoint e‖) := by rw [Finset.sum_mul]
        _ ≤ (1 / lam) * (μ * ‖A.adjoint e‖) := by
          have hsum : ∑ j ∈ Finset.range n, q₀ ^ j ≤ 1 / (1 - q₀) := by
            have hrev := sum_pow_le_inv hq₀0.le (by dsimp [q₀]; linarith) n
            have heq := Finset.sum_range_reflect (fun j => q₀ ^ j) n
            linarith
          have h1q0 : 1 - q₀ = lam := by dsimp [q₀]; ring
          rw [h1q0] at hsum
          gcongr
        _ = (μ / lam) * ‖A.adjoint e‖ := by ring
    calc
      ‖(Q ^ n) (err 0) + (∑ j ∈ Finset.range n, (Q ^ (n - 1 - j)) (lam • M (p j))) +
          ∑ j ∈ Finset.range n, (Q ^ j) (μ • A.adjoint e)‖
          ≤ ‖(Q ^ n) (err 0) + ∑ j ∈ Finset.range n, (Q ^ (n - 1 - j)) (lam • M (p j))‖ +
            ‖∑ j ∈ Finset.range n, (Q ^ j) (μ • A.adjoint e)‖ := norm_add_le _ _
      _ ≤ (‖(Q ^ n) (err 0)‖ + ‖∑ j ∈ Finset.range n, (Q ^ (n - 1 - j)) (lam • M (p j))‖) +
            ‖∑ j ∈ Finset.range n, (Q ^ j) (μ • A.adjoint e)‖ := by gcongr; exact norm_add_le _ _
      _ ≤ _ := by linarith
  have hΓ_eq : β * (δ_ker + s * (lam / (1 - q₁))) = Γ := by
    dsimp [Γ, q₁, q₀]
    ring
  intro n
  have hbound := unified_strong_induction_bound
    (e := fun k => ‖err k‖) (lam := lam) (q₁ := q₁) (β := β) (a := δ_ker) (b := s)
    (η := (μ / lam) * ‖A.adjoint e‖)
    hlam0 hlam1 hq₁0 hq₁_lt hβ hδ hs0 (by positivity) (norm_nonneg _)
    (by rw [hΓ_eq]; exact hΓ) hrec n
  rw [hΓ_eq] at hbound
  have hnoise : ((μ / lam) * ‖A.adjoint e‖) / (1 - Γ) =
      (1 / (1 - Γ)) * (μ / lam) * ‖A.adjoint e‖ := by ring
  simpa [err, modRedIter, hnoise] using hbound

end GeneralHilbert

/-! ### 5. Exact Rational Sharpness & Separation Witnesses (Theorems 2B & 3B) -/

section Witnesses

/-! #### Theorem 2B(i): Exact Sharpness of `r = μ / λ > β - 1` at `δ = 0` -/

/-- Orthogonal projection onto `S = {0, 1} ⊂ ℝ`. -/
noncomputable def proj01 (z : ℝ) : ℝ :=
  if (1 / 2 : ℝ) ≤ z then 1 else 0

lemma proj01_isGenProj : IsGenProj ({0, 1} : Set ℝ) proj01 := by
  intro z
  unfold proj01
  split_ifs <;> simp

lemma proj01_isRestrictedLipschitz : IsRestrictedLipschitz ({0, 1} : Set ℝ) proj01 2 := by
  intro z x hx
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
  unfold proj01
  rcases hx with rfl | rfl
  · split_ifs with h
    · rw [Real.norm_eq_abs, Real.norm_eq_abs, sub_zero, sub_zero, abs_of_pos (by norm_num),
          abs_of_pos (by linarith)]
      linarith
    · simp
  · split_ifs with h
    · simp
    · rw [Real.norm_eq_abs, Real.norm_eq_abs]
      have h1 : |0 - (1 : ℝ)| = 1 := by norm_num
      have h2 : |z - 1| = 1 - z := by rw [abs_of_neg (by linarith)]; ring
      rw [h1, h2]
      linarith

/-- **Theorem 2B(i) (Exact Sharpness of `μ / λ > β - 1`)**:
    On `S = {0, 1} ⊂ ℝ` with `A = id` (`δ = 0`), `P = proj01` (`β = 2`, exact orthogonal
    projection), `xhat = 0`, `e = 0`:
    - GPGD (`μ = 1`) and Modified RED (`μ = 1`, any `λ`) reach `0` in 1 step from any `x₀`.
    - Classical RED has a nonzero fixed point `x* = λ / (λ + μ) ≥ 1/2` for EVERY `μ ≤ λ`. -/
theorem classical_red_spurious_fixed_point
    {μ lam : ℝ} (hμ : 0 < μ) (hlam : 0 < lam) (hr : μ ≤ lam) :
    let A : ℝ →L[ℝ] ℝ := ContinuousLinearMap.id ℝ ℝ
    let xstar : ℝ := lam / (lam + μ)
    HasRIC ({0, 1} : Set ℝ) ((1 : ℝ) • normalOp A) 0 ∧
    (∀ x₀ : ℝ, gpgdIter A proj01 1 0 x₀ 1 = 0) ∧
    (∀ (x₀ : ℝ), modRedIter A proj01 1 lam 0 x₀ 1 = 0) ∧
    (0 < xstar ∧ ∀ n : ℕ, redIter A proj01 μ lam 0 xstar n = xstar) := by
  intro A xstar
  have hadj : A.adjoint = ContinuousLinearMap.id ℝ ℝ := by
    ext
    have h := ContinuousLinearMap.adjoint_inner_left A 1 1
    simp [A] at h
    exact h
  have hnorm : normalOp A = ContinuousLinearMap.id ℝ ℝ := by
    ext x; simp [normalOp, A, hadj]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x₁ _ x₂ _
    simp [hnorm]
  · intro x₀
    simp [gpgdIter, gpgdStep, A, hadj]
  · intro x₀
    simp [modRedIter, modRedStep, A, hadj]
  · have hden : 0 < lam + μ := by linarith
    refine ⟨div_pos hlam hden, ?_⟩
    have hge : (1 / 2 : ℝ) ≤ xstar := by
      dsimp [xstar]
      rw [div_le_div_iff₀ (by norm_num) hden]
      linarith
    have hPx : proj01 xstar = 1 := if_pos hge
    have hfix : redStep A proj01 μ lam 0 xstar = xstar := by
      simp only [redStep, A, hadj, ContinuousLinearMap.id_apply, sub_zero, hPx, smul_eq_mul]
      dsimp [xstar]
      field_simp [hden.ne']
      ring
    intro n
    induction n with
    | zero => rfl
    | succ n ih => simp only [redIter, ih, hfix]

/-! #### Theorem 2B(ii): Step-Size Instability of Classical RED at `λ = 1` on `ℝ²` -/

abbrev E2 := EuclideanSpace ℝ (Fin 2)
abbrev E3 := EuclideanSpace ℝ (Fin 3)

noncomputable def mk2 (a b : ℝ) : E2 := WithLp.toLp 2 ![a, b]
noncomputable def mk3 (a b c : ℝ) : E3 := WithLp.toLp 2 ![a, b, c]

@[simp] lemma mk2_0 (a b : ℝ) : (mk2 a b) 0 = a := rfl
@[simp] lemma mk2_1 (a b : ℝ) : (mk2 a b) 1 = b := rfl
@[simp] lemma mk3_0 (a b c : ℝ) : (mk3 a b c) 0 = a := rfl
@[simp] lemma mk3_1 (a b c : ℝ) : (mk3 a b c) 1 = b := rfl
@[simp] lemma mk3_2 (a b c : ℝ) : (mk3 a b c) 2 = c := rfl

/-- `A₂(z₁, z₂) = z₁ + (5/6) z₂`. -/
noncomputable def A2 : E2 →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => v 0 + (5 / 6 : ℝ) * v 1
      map_add' := fun u v => by simp; ring
      map_smul' := fun c v => by simp; ring }

lemma A2_apply (v : E2) : A2 v = v 0 + (5 / 6 : ℝ) * v 1 := rfl

lemma A2_adjoint_apply (t : ℝ) : A2.adjoint t = mk2 t ((5 / 6 : ℝ) * t) := by
  refine ext_inner_right ℝ ?_
  intro v
  rw [ContinuousLinearMap.adjoint_inner_left, A2_apply]
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_two,
    mk2_0, mk2_1, real_inner_eq_re_inner, RCLike.inner_apply, conj_trivial, RCLike.re_to_real]
  ring

/-- Orthogonal projection onto `ℝ e₁ ⊂ ℝ²`. -/
noncomputable def P2 (v : E2) : E2 := mk2 (v 0) 0

def S2 : Set E2 := {v | v 1 = 0}

/-- **Theorem 2B(ii) (Step-Size Instability at `λ = 1` with `β = 1`, `δ = 5/6 < 1`)**:
    On `S2 = ℝ e₁ ⊂ ℝ²` with `P2 = P_{S2}^⊥` (`β = 1`) and `A2 = [1, 5/6]`:
    - `HasRIC S2 (normalOp A2) (5/6)` and `‖A2 v‖^2 ≤ 2 ‖v‖^2`,
    - GPGD (`μ = 1`) reaches `0` in 2 steps from every `x₀`,
    - Classical RED (`μ = 1, λ = 1`) from `x₀ = (2, 3)` satisfies `x_n = (-5/4)^n • (2, 3)`,
      diverging exponentially (`‖x_n‖ = (5/4)^n * √13 → ∞`). -/
theorem classical_red_stepsize_instability_R2 :
    IsGenProj S2 P2 ∧
    IsRestrictedLipschitz S2 P2 1 ∧
    HasRIC S2 ((1 : ℝ) • normalOp A2) (5 / 6) ∧
    (∀ v : E2, ‖A2 v‖ ^ 2 ≤ 2 * ‖v‖ ^ 2) ∧
    (∀ x₀ : E2, gpgdIter A2 P2 1 0 x₀ 2 = 0) ∧
    (let x₀ : E2 := mk2 2 3
     ∀ n : ℕ, redIter A2 P2 1 1 0 x₀ n = (-5 / 4 : ℝ) ^ n • x₀) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro v; simp [S2, P2]
  · intro z x hx
    simp only [S2, Set.mem_setOf_eq] at hx
    rw [one_mul]
    have hsq : ‖P2 z - x‖ ^ 2 ≤ ‖z - x‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      simp [Fin.sum_univ_two, P2, hx]
      positivity
    exact le_of_sq_le_sq hsq (norm_nonneg _)
  · intro x₁ hx₁ x₂ hx₂
    simp only [S2, Set.mem_setOf_eq] at hx₁ hx₂
    have hsq : ‖(ContinuousLinearMap.id ℝ E2 - (1 : ℝ) • normalOp A2) (x₁ - x₂)‖ ^ 2 ≤
        ((5 / 6 : ℝ) * ‖x₁ - x₂‖) ^ 2 := by
      rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      simp only [sub_apply, ContinuousLinearMap.id_apply, one_smul, normalOp_apply,
        A2_apply, A2_adjoint_apply, PiLp.sub_apply, mk2_0, mk2_1,
        Fin.sum_univ_two, hx₁, hx₂, sub_zero, mul_zero, add_zero, Real.norm_eq_abs, sq_abs]
      linarith [le_of_eq (show (x₁ 0 - x₂ 0 - (x₁ 0 - x₂ 0)) ^ 2 +
          (-(5 / 6 * (x₁ 0 - x₂ 0))) ^ 2 = (5 / 6) ^ 2 * ((x₁ 0 - x₂ 0) ^ 2 + 0 ^ 2) by ring)]
    exact le_of_sq_le_sq hsq (by positivity)
  · intro v
    rw [A2_apply, Real.norm_eq_abs, sq_abs, EuclideanSpace.norm_sq_eq]
    simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
    nlinarith [sq_nonneg (6 * v 0 - 5 * v 1)]
  · intro x₀
    ext i
    fin_cases i <;>
      simp [gpgdIter, gpgdStep, P2, A2_apply, A2_adjoint_apply]
  · intro x₀ n
    induction n with
    | zero => simp [redIter]
    | succ n ih =>
      rw [redIter, ih]
      ext i
      fin_cases i <;>
        simp [redStep, P2, A2_apply, A2_adjoint_apply, x₀, pow_succ'] <;> ring

/-! #### Theorem 3B: Exact Rational Underdetermined Separation Witness in `ℝ³ → ℝ²` -/

/-- Underdetermined operator `A₃ : ℝ³ → ℝ²`, `A₃(z₁, z₂, z₃) = (z₁ + z₂, z₂)`. -/
noncomputable def A3 : E3 →L[ℝ] E2 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => mk2 (v 0 + v 1) (v 1)
      map_add' := fun u v => by
        ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun c v => by
        ext i; fin_cases i <;> simp <;> ring }

lemma A3_apply_0 (v : E3) : (A3 v) 0 = v 0 + v 1 := rfl
lemma A3_apply_1 (v : E3) : (A3 v) 1 = v 1 := rfl

lemma A3_adjoint_apply (w : E2) : A3.adjoint w = mk3 (w 0) (w 0 + w 1) 0 := by
  refine ext_inner_right ℝ ?_
  intro v
  rw [ContinuousLinearMap.adjoint_inner_left]
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
    Fin.sum_univ_three, Fin.sum_univ_two, A3_apply_0, A3_apply_1, mk3_0, mk3_1, mk3_2]
  ring

def S3 : Set E3 := {v | v 1 = 0 ∧ v 2 = 0}

/-- Non-orthogonal generalized projection `P₃(z₁, z₂, z₃) = (z₁ - 2 z₂, 0, 0)` onto `S₃ = ℝ e₁`. -/
noncomputable def P3 (v : E3) : E3 := mk3 (v 0 - 2 * v 1) 0 0

lemma P3_isGenProj : IsGenProj S3 P3 := by
  intro v; simp [S3, P3]

lemma P3_isRestrictedLipschitz : IsRestrictedLipschitz S3 P3 (5 / 2) := by
  intro z x hx
  rcases hx with ⟨hx1, hx2⟩
  have hsq : ‖P3 z - x‖ ^ 2 ≤ ((5 / 2 : ℝ) * ‖z - x‖) ^ 2 := by
    rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    simp only [Fin.sum_univ_three, PiLp.sub_apply, P3, mk3_0, mk3_1, mk3_2,
      hx1, hx2, sub_zero, Real.norm_eq_abs, sq_abs]
    nlinarith [sq_nonneg (2 * (z 0 - x 0) + z 1), sq_nonneg (z 0 - x 0), sq_nonneg (z 1),
               sq_nonneg (z 2)]
  exact le_of_sq_le_sq hsq (by positivity)

lemma A3_norm_sq_le (v : E3) : ‖A3 v‖ ^ 2 ≤ 3 * ‖v‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  simp only [Fin.sum_univ_two, Fin.sum_univ_three, A3_apply_0, A3_apply_1,
    Real.norm_eq_abs, sq_abs]
  nlinarith [sq_nonneg (v 0 - v 1), sq_nonneg (v 0), sq_nonneg (v 2)]

lemma mem_ker_A3_iff (v : E3) : v ∈ LinearMap.ker A3.toLinearMap ↔ v 0 = 0 ∧ v 1 = 0 := by
  constructor
  · intro hv
    have h0 : (A3 v) 0 = 0 := by rw [show A3 v = 0 from hv]; rfl
    have h1 : (A3 v) 1 = 0 := by rw [show A3 v = 0 from hv]; rfl
    rw [A3_apply_0] at h0
    rw [A3_apply_1] at h1
    constructor <;> linarith
  · rintro ⟨h0, h1⟩
    change A3 v = 0
    ext i
    fin_cases i
    · simp [A3_apply_0, h0, h1]
    · simp [A3_apply_1, h1]

lemma mem_ker_A3_orth_iff (w : E3) : w ∈ (LinearMap.ker A3.toLinearMap)ᗮ ↔ w 2 = 0 := by
  rw [Submodule.mem_orthogonal]
  constructor
  · intro hw
    set e3 : E3 := mk3 0 0 1
    have he3 : e3 ∈ LinearMap.ker A3.toLinearMap := by
      rw [mem_ker_A3_iff]; simp [e3]
    have h := hw e3 he3
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
      Fin.sum_univ_three, e3, mk3_0, mk3_1, mk3_2, mul_zero, zero_mul, zero_add, mul_one] at h
    exact h
  · intro hw2 u hu
    rw [mem_ker_A3_iff] at hu
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
      Fin.sum_univ_three, hu.1, hu.2, hw2, mul_zero, zero_mul, add_zero]

lemma A3_range_coercivity : HasRangeCoercivity A3 (1 / 2) := by
  intro w hw
  rw [mem_ker_A3_orth_iff] at hw
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  simp only [Fin.sum_univ_two, Fin.sum_univ_three, A3_apply_0, A3_apply_1, hw,
    Real.norm_eq_abs, sq_abs]
  nlinarith [sq_nonneg (3 * w 0 + 4 * w 1), sq_nonneg (w 1)]

lemma A3_nullSpace_alignment_zero : HasNullSpaceAlignment S3 A3 0 := by
  have : (LinearMap.ker A3.toLinearMap).HasOrthogonalProjection :=
    Submodule.HasOrthogonalProjection.ofCompleteSpace _
  intro x₁ hx₁ x₂ hx₂
  set K₀ := LinearMap.ker A3.toLinearMap
  have horth : x₁ - x₂ ∈ K₀ᗮ := by
    rw [mem_ker_A3_orth_iff]
    simp [PiLp.sub_apply, hx₁.2, hx₂.2]
  have hzero : K₀.starProjection (x₁ - x₂) = 0 := by
    set p := K₀.starProjection (x₁ - x₂)
    have hp_mem : p ∈ K₀ := Submodule.starProjection_apply_mem K₀ (x₁ - x₂)
    have h1 : ⟪x₁ - x₂ - p, p⟫ = 0 := Submodule.starProjection_inner_eq_zero (x₁ - x₂) p hp_mem
    have h2 : ⟪x₁ - x₂, p⟫ = 0 := by
      rw [real_inner_comm]
      exact (Submodule.mem_orthogonal K₀ (x₁ - x₂)).mp horth p hp_mem
    have h3 : ⟪p, p⟫ = 0 := by
      rw [inner_sub_left] at h1
      linarith
    exact inner_self_eq_zero.mp h3
  rw [hzero, norm_zero, zero_mul]

/-- **Theorem 3B (Exact Rational Underdetermined Separation Witness in `ℝ³ → ℝ²`)**:
    On the underdetermined inverse problem `A3 : ℝ³ → ℝ²` (`ker A3 = span e₃ ≠ 0`, `δ_ker = 0`)
    with `S3 = ℝ e₁` and `P3(z₁, z₂, z₃) = (z₁ - 2 z₂, 0, 0)` (`β = 5/2`):
    1. **GPGD diverges exponentially for EVERY `μ > 0`**: starting from `x₀ = e₁`,
       `‖gpgdIter A3 P3 μ 0 x₀ n‖^2 ≥ (1/2) * (1 + μ)^(2*(n-1))` for all `n ≥ 1`.
    2. **Classical RED converges globally & linearly** for EVERY `x₀ ∈ ℝ³` at
       `λ = 1/25, μ = 7/25`: `‖x_n‖ ≤ 21 * (549/550)^n * ‖x₀‖`.
    3. **Modified RED converges globally & linearly** for EVERY `x₀ ∈ ℝ³` at
       `λ = 1/20, μ = 1/3`: `‖x_n‖ ≤ (117/7) * (2473/2480)^n * ‖x₀‖`. -/
theorem underdetermined_red_beats_gpgd_R3 :
    (∀ μ : ℝ, 0 < μ →
      let e1 : E3 := mk3 1 0 0
      ∀ n : ℕ, 1 ≤ n →
        (1 / 2 : ℝ) * (1 + μ) ^ (2 * (n - 1)) ≤ ‖gpgdIter A3 P3 μ 0 e1 n‖ ^ 2) ∧
    (∀ x₀ : E3, ∀ n : ℕ,
      ‖redIter A3 P3 (7 / 25) (1 / 25) 0 x₀ n‖ ≤ 21 * (549 / 550 : ℝ) ^ n * ‖x₀‖) ∧
    (∀ x₀ : E3, ∀ n : ℕ,
      ‖modRedIter A3 P3 (1 / 3) (1 / 20) 0 x₀ n‖ ≤ (117 / 7 : ℝ) * (2473 / 2480 : ℝ) ^ n * ‖x₀‖) := by
  refine ⟨?_, ?_, ?_⟩
  · -- Part 1: GPGD exact closed form x_n = (1 + μ)^(n-1) * (1 - μ, -μ, 0) for all n ≥ 1
    intro μ hμ e1
    have hclosed : ∀ k : ℕ,
        gpgdIter A3 P3 μ 0 e1 (k + 1) =
          mk3 ((1 + μ) ^ k * (1 - μ)) ((1 + μ) ^ k * (-μ)) 0 := by
      intro k
      induction k with
      | zero =>
        ext i
        fin_cases i <;>
          simp [gpgdIter, gpgdStep, P3, A3_apply_0, A3_apply_1, A3_adjoint_apply, e1] <;> ring
      | succ k ih =>
        rw [gpgdIter, ih]
        ext i
        fin_cases i <;>
          simp [gpgdStep, P3, A3_apply_0, A3_apply_1, A3_adjoint_apply, pow_succ'] <;> ring
    intro n hn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
    rw [hclosed k, EuclideanSpace.norm_sq_eq]
    simp only [Nat.add_sub_cancel, Fin.sum_univ_three, mk3_0, mk3_1, mk3_2,
      Real.norm_eq_abs, sq_abs]
    have hpow : ((1 + μ) ^ k) ^ 2 = (1 + μ) ^ (2 * k) := by rw [← pow_mul, mul_comm]
    nlinarith [sq_nonneg (μ - 1 / 2), pow_nonneg (show 0 ≤ 1 + μ by linarith) (2 * k)]
  · -- Part 2: Classical RED direct instantiation of Theorem 3A(i)
    intro x₀ n
    have h0 : (0 : E3) ∈ S3 := by simp [S3]
    have hth := classical_red_nullspace_convergence
      S3 A3 P3 0 x₀ 0 (7 / 25) (1 / 25) 0 (5 / 2) 3 (1 / 2)
      h0 P3_isGenProj P3_isRestrictedLipschitz A3_nullSpace_alignment_zero
      A3_range_coercivity A3_norm_sq_le
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) n
    simp only [map_zero, add_zero, sub_zero, norm_zero, mul_zero] at hth
    have hnum1 : (1 + (5 / 2 : ℝ) * (0 + 1 / (1 + 7 / 25 / (1 / 25) * (1 / 2) ^ 2))) /
        (1 - (5 / 2 : ℝ) * (0 + 1 / (1 + 7 / 25 / (1 / 25) * (1 / 2) ^ 2))) = 21 := by norm_num
    have hnum2 : 1 - (1 - (5 / 2 : ℝ) * (0 + 1 / (1 + 7 / 25 / (1 / 25) * (1 / 2) ^ 2))) / 2 *
        (1 / 25) = 549 / 550 := by norm_num
    rw [hnum1, hnum2] at hth
    exact hth
  · -- Part 3: Modified RED direct instantiation of Theorem 3A(ii)
    intro x₀ n
    have h0 : (0 : E3) ∈ S3 := by simp [S3]
    have hth := modRed_nullspace_convergence
      S3 A3 P3 0 x₀ 0 (1 / 3) (1 / 20) 0 (5 / 2) 3 (1 / 2)
      h0 P3_isGenProj P3_isRestrictedLipschitz A3_nullSpace_alignment_zero
      A3_range_coercivity A3_norm_sq_le
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n
    simp only [map_zero, add_zero, sub_zero, norm_zero, mul_zero] at hth
    have hnum1 : (1 + (5 / 2 : ℝ) * (0 + 1 / 20 * (1 - 1 / 3 * (1 / 2) ^ 2) /
        (1 - (1 - 1 / 20) * (1 - 1 / 3 * (1 / 2) ^ 2)))) /
        (1 - (5 / 2 : ℝ) * (0 + 1 / 20 * (1 - 1 / 3 * (1 / 2) ^ 2) /
        (1 - (1 - 1 / 20) * (1 - 1 / 3 * (1 / 2) ^ 2)))) = 117 / 7 := by norm_num
    have hnum2 : 1 - (1 - (5 / 2 : ℝ) * (0 + 1 / 20 * (1 - 1 / 3 * (1 / 2) ^ 2) /
        (1 - (1 - 1 / 20) * (1 - 1 / 3 * (1 / 2) ^ 2)))) / 2 * (1 / 20) = 2473 / 2480 := by
      norm_num
    rw [hnum1, hnum2] at hth
    exact hth

end Witnesses

end PHYS21396
