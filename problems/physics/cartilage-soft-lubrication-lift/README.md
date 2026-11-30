# Rigorous 21-Digit Global Certification of the Maximum Elastohydrodynamic Lift Constant $L_{\max}$ in Skotheim–Mahadevan Soft Lubrication

## 1. Certified Global Result

For the canonical steady one-dimensional Skotheim–Mahadevan soft-lubrication boundary-value problem modeling a rigid cylindrical condyle sliding over a thin viscous synovial film on a compliant Winkler articular cartilage layer (Skotheim & Mahadevan 2004, 2005; Essink et al. 2021),

$$P'(X) = \frac{6\bigl(H(X) - H_*\bigr)}{H(X)^3}, \qquad H(X) = 1 + X^2 + \eta P(X) > 0, \qquad \lim_{X \to \pm\infty} P(X) = 0,$$

we rigorously prove and machine-certify across the entire non-compact compliance domain $\eta \in (0, \infty)$ that the universal parameter-free maximum dimensionless lift force $L_{\max} := \sup_{\eta > 0} \int_{-\infty}^{\infty} P_\eta(X)\,dX$ satisfies

$$L_{\max} \in \bigl[\,0.518866379011974773860,\; 0.518866379011974773861\,\bigr],$$

an exact rational enclosure of width $10^{-21}$. Along the way, the proof also certifies:

- **Unique global maximizer (optimal joint compliance):**
  $$\eta_{\mathrm{opt}} \in \bigl[\,2.05373782583,\; 2.05373782603\,\bigr],$$
  refining the classic uncertified numerical estimate $\eta_{\mathrm{opt}} \approx 2.06$ (Skotheim & Mahadevan 2004, 2005) by more than eight orders of magnitude.
- **Global elimination outside $[61/32, 70/32] = [1.90625, 2.1875]$:**
  $L(\eta) \le 0.518834$ on $(0, 61/32]$, $L(\eta) \le 0.518854$ on $[70/32, 13/4]$, and $L(\eta) \le 0.517839$ on $[13/4, \infty)$ (all strictly below $L(\eta_0) > 0.518866379$).
- **Strict concavity around the peak:**
  $L''(\eta) \in [-0.060353,\; -0.000458] < 0$ for every $\eta \in [61/32, 70/32]$.

---

## 2. Physical Model, Exact Energy Identity, and Elementary Analytic Bounds

### 2.1 Coupled Synovial-Film / Winkler-Cartilage Equations

Consider a rigid cylinder of radius $R$ sliding at steady speed $U$ over a thin Newtonian synovial fluid film of viscosity $\mu$ and minimum undeformed gap $h_0$ resting on a thin compressible articular cartilage layer of thickness $d$ and aggregate modulus $H_A$ bonded to rigid subchondral bone. When $d \ll \ell := \sqrt{2 R h_0}$, local elastic indentation obeys Winkler's law $w(x) = (d/H_A)\,p(x)$, giving $h(x) = h_0 + x^2/(2R) + (d/H_A)\,p(x)$ and the steady 1D Reynolds equation $\frac{d}{dx}(h^3 \frac{dp}{dx}) = 6\mu U \frac{dh}{dx}$ with $p(\pm\infty) = 0$. Setting $X = x/\ell$, $H(X) = h(x)/h_0$, $P(X) = h_0^2 p(x)/(\mu U \ell)$, and $\eta = \mu U \ell d / (H_A h_0^3) > 0$ yields the canonical two-point BVP

$$P'(X) = \frac{6\bigl(H(X) - H_*\bigr)}{H(X)^3}, \qquad H(X) = 1 + X^2 + \eta P(X) > 0, \qquad \lim_{X \to \pm\infty} P(X) = 0,$$

with dimensional normal lift force per unit cylinder length $F_L = (2\mu U R / h_0)\,L(\eta)$ where $L(\eta) = \int_{-\infty}^\infty P_\eta(X)\,dX$.

### 2.2 Theorem 1 (Exact Positive-Definite Lift Identity)

For every $\eta > 0$ and every smooth solution $(P_\eta, H_*)$ with $H_\eta(X) > 0$ and $P_\eta(\pm\infty) = 0$,

$$L(\eta) = \int_{-\infty}^{\infty} P_\eta(X)\,dX = \frac{\eta}{2}\int_{-\infty}^{\infty} \bigl(P_\eta'(X)\bigr)^2\,dX = 18\,\eta \int_{-\infty}^{\infty} \frac{\bigl(H_\eta(X) - H_*\bigr)^2}{H_\eta(X)^6}\,dX > 0.$$

*Proof.* From $P_\eta(X) = O(|X|^{-3})$ as $|X| \to \infty$ (proved in Section 3.1), $X P_\eta(X) \to 0$ as $|X| \to \infty$, so integration by parts gives $L(\eta) = -\int_{-\infty}^\infty X P_\eta'(X)\,dX$. Differentiating $H_\eta(X) = 1 + X^2 + \eta P_\eta(X)$ gives $X = \frac{1}{2}(H_\eta'(X) - \eta P_\eta'(X))$, hence

$$L(\eta) = -\frac{1}{2}\int_{-\infty}^{\infty} H_\eta'(X)\,\frac{6(H_\eta - H_*)}{H_\eta^3}\,dX + \frac{\eta}{2}\int_{-\infty}^{\infty} (P_\eta')^2\,dX = \left[\frac{3}{H_\eta} - \frac{3 H_*}{2 H_\eta^2}\right]_{-\infty}^{+\infty} + \frac{\eta}{2}\int_{-\infty}^{\infty} (P_\eta')^2\,dX.$$

Since $H_\eta(\pm\infty) = +\infty$, the boundary term vanishes identically. Because $H_\eta$ is non-constant, $P_\eta' \not\equiv 0$ and therefore $L(\eta) > 0$ strictly for every $\eta > 0$. $\square$

In addition to proving strict positivity of soft-lubrication lift for all $\eta > 0$, this identity replaces the sign-changing $O(|X|^{-3})$ integrand $P_\eta(X)$ with a strictly positive integrand decaying as $O(|X|^{-8})$.

### 2.3 Qualitative Structure and Elementary Analytic Upper Bound

Whenever $H(X) = H_*$, we have $P'(X) = 0$ and $H'(X) = 2 X$. Hence $H$ crosses $H_*$ downward at a unique $X_- < 0$ (unique global maximum of $P$) and upward at a unique $X_+ > 0$ (unique global minimum of $P$). Consequently $P$ is strictly positive on $(-\infty, X_-]$, strictly decreasing from $P(X_-) > 0$ to $P(X_+) < 0$ on $[X_-, X_+]$, and strictly negative on $[X_+, \infty)$, vanishing at a unique $X_0 \in (X_-, X_+)$. At $X_0$, $1 + X_0^2 = H(X_0) < H_*$, proving $H_* > 1$ and $X_0 < a := \sqrt{H_* - 1}$.

Integrating by parts on $(-\infty, X_0]$ and dropping the negative contributions on $(X_0, \infty)$ and $(X_-, X_0)$ gives

$$L(\eta) < \int_{-\infty}^{X_0} P(X)\,dX = \int_{-\infty}^{X_0} (X_0 - X)\,P'(X)\,dX < 6\int_{-\infty}^{X_-} (a - X)\,\frac{H(X) - H_*}{H(X)^3}\,dX.$$

On $(-\infty, X_-]$, $H(X) \ge \max(1 + X^2, H_*)$. Since $h \mapsto (h - H_*)/h^3$ has global maximum $4/(27 H_*^2)$ at $h = \frac{3}{2}H_*$ and is strictly decreasing for $h \ge \frac{3}{2}H_*$, splitting at $x_c := \sqrt{\frac{3}{2}H_* - 1}$ and using $a \le (a/x_c)|X|$ on $(-\infty, -x_c]$ yields the elementary closed-form bound

$$0 < L(\eta) \le \frac{8}{9 H_*^2}\!\left(\sqrt{(H_* - 1)\!\left(\tfrac{3}{2}H_* - 1\right)} + \frac{\tfrac{3}{2}H_* - 1}{2}\right) + \frac{4}{3 H_*}\!\left(1 + \sqrt{\frac{H_* - 1}{\tfrac{3}{2}H_* - 1}}\right) < 2.161 \qquad (\forall \eta > 0).$$

---

## 3. Complete Mathematical Proof of the Global Certification

### 3.1 Unified Two-Chart Compactification of $\eta \in (0, \infty)$

Consider the unified two-parameter BVP for $(\alpha, \beta) \in [0, \infty)^2 \setminus \{(0,0)\}$:

$$p'(x) = \frac{6\bigl(h(x) - \lambda\bigr)}{h(x)^3}, \qquad h(x) = \beta + x^2 + \alpha p(x) > 0, \qquad \lim_{x \to \pm\infty} p(x) = 0,$$

with functional $J(\alpha, \beta) := 18\int_{-\infty}^\infty (h(x) - \lambda)^2 h(x)^{-6}\,dx$.

- **Chart 1 ($\beta = 1$, $\alpha = \eta \in [0, 13/4]$):** $L(\eta) = \eta\,J(\eta, 1)$ is smooth up to $\eta = 0$ (where $\lambda = 4/3$, $J(0, 1) = 3\pi/8$).
- **Chart 2 ($\alpha = 1$, $\beta = s := \eta^{-2/5} \in [0, 5/8]$):** Rescaling $\tilde{X} = \eta^{-1/5} X$, $\tilde{H}(\tilde{X}) = \eta^{-2/5} H(X)$, $\tilde{P}(\tilde{X}) = \eta^{3/5} P(X)$, and $\tilde{H}_* = \eta^{-2/5} H_*$ yields $\tilde{H} = s + \tilde{X}^2 + \tilde{P}$, $\tilde{P}' = 6(\tilde{H} - \tilde{H}_*)/\tilde{H}^3$, and $L(s^{-5/2}) = s\,J(1, s)$, smooth all the way to $s = 0$ ($\eta = \infty$, where $\tilde{H}_*(0) \approx 1.115305$ and $C_\infty = J(1, 0) \approx 1.606284$).

Exact integer verification of the chart overlap: $s \le 5/8 \iff \eta = s^{-5/2} \ge (8/5)^{5/2}$, and

$$8^5 \cdot 4^2 = 524{,}288 < 528{,}125 = 5^5 \cdot 13^2 \implies \left(\frac{8}{5}\right)^{5/2} < \frac{13}{4}.$$

Hence $(0, \infty) = (0, 13/4] \cup \{s^{-5/2} : s \in (0, 5/8]\}$ with zero gap.

### 3.2 Theorem 2 (Banach Fixed-Point Tail Certification on $|x| \ge R$)

Setting $t = 1/x \in [-T, T]$ ($T = 1/R$) and $q(t) := t^{-3} p(1/t)$, we have $h(1/t) = t^{-2}\hat{h}(t)$ with $\hat{h}(t) := 1 + \beta t^2 + \alpha t^5 q(t)$, and the ODE transforms into the regular integral fixed-point equation

$$q(t) = (\mathcal{F} q)(t) := -6\int_0^1 u^2\,\frac{\hat{h}(ut) - \lambda u^2 t^2}{\hat{h}(ut)^3}\,du, \qquad t \in [-T, T].$$

Given an explicit polynomial $Q_N(t) = \sum_{k=0}^N q_k t^k$ and approximate quotient $C_N(t) = \sum_{k=0}^N c_k t^k$, let $\hat{h}_N(t) := 1 + \beta t^2 + \alpha t^5 Q_N(t)$ and $E(t) := (\hat{h}_N(t) - \lambda t^2) - \hat{h}_N(t)^3 C_N(t)$. If $\hat{h}_N(t) \ge \underline{h}_N > 0$ on $[-T, T]$, then

$$\|\mathcal{F}(Q_N) - Q_N\|_\infty \le \frac{6}{\underline{h}_N^3}\sum_{k=0}^{4N+15} \frac{|e_k| T^k}{k + 3} + \sum_{k=0}^N \left|q_k + \frac{6 c_k}{k + 3}\right| T^k =: \delta_N.$$

On any ball $B(Q_N, \varepsilon) \subset C([-T, T])$ where $\hat{h}(t) \in H_{\mathrm{ball}}$ with $\underline{H}_{\mathrm{ball}} > 0$, letting $M_{\mathrm{lip}} := \sup |(3\lambda [0, T^2] - 2 H_{\mathrm{ball}})/H_{\mathrm{ball}}^4|$, the Lipschitz constant of $\mathcal{F}$ is at most $\kappa := \frac{3}{4}\overline{\alpha} T^5 M_{\mathrm{lip}}$. Whenever $\kappa < 1$ and $\delta_N/(1 - \kappa) \le \varepsilon$, the Banach fixed-point theorem guarantees a unique solution $q \in B(Q_N, \varepsilon)$ satisfying $|q(t) - Q_N(t)| \le \varepsilon$ uniformly on $[-T, T]$, enclosing both $p(\pm R) = \pm T^3 q(\pm T)$ and the tail integral $\int_{|x|\ge R} c(x)^2\,dx = \int_{-T}^T t^6 c_{\mathrm{hat}}(t)^2\,dt$. Any solution with $p(\pm\infty) = 0$ satisfies $|p(x)| \le 2/|x|^3$ for sufficiently large $|x|$ and thus agrees globally with this unique fixed point by Picard–Lindelöf uniqueness.

### 3.3 Theorem 3 (Strict Monotonicity of Two-Sided Shooting and Uniqueness of $\lambda_*$)

For any fixed $\alpha \ge 0, \beta \ge 0$ ($(\alpha,\beta) \neq (0,0)$), differentiate the left branch $p_\lambda^-(x)$ ($x \le 0$) and right branch $p_\lambda^+(x)$ ($x \ge 0$) with respect to $\lambda$. Setting $v^\pm(x) := \partial_\lambda p_\lambda^\pm(x)$ and $g_h(h, \lambda) = 6(3\lambda - 2h)/h^4$:

$$(v^\pm)'(x) = \alpha g_h\bigl(h^\pm(x), \lambda\bigr)\,v^\pm(x) - \frac{6}{(h^\pm(x))^3}, \qquad \lim_{x \to \pm\infty} v^\pm(x) = 0.$$

Solving this linear first-order scalar ODE with its strictly positive integrating factor gives

$$v^-(0) = -\int_{-\infty}^0 \frac{6}{(h^-(t))^3}\exp\!\left(\alpha\int_t^0 g_h(h^-(s), \lambda)\,ds\right) dt < 0 < \int_0^\infty \frac{6}{(h^+(t))^3}\exp\!\left(-\alpha\int_0^t g_h(h^+(s), \lambda)\,ds\right) dt = v^+(0).$$

Therefore the matching residual $\Delta(\lambda) := p_\lambda^-(0) - p_\lambda^+(0)$ is strictly decreasing in $\lambda$: $\Delta'(\lambda) = v^-(0) - v^+(0) < 0$. Consequently $\lambda_*(\alpha, \beta)$ is unique, and certifying $\Delta(\lambda_{\mathrm{lo}}) > 0$ and $\Delta(\lambda_{\mathrm{hi}}) < 0$ rigorously proves $\lambda_* \in (\lambda_{\mathrm{lo}}, \lambda_{\mathrm{hi}})$.

### 3.4 1D Comparison Endpoint Splitting, Outward-Rounded Interval Arithmetic, and 3-Point Global Concavity

1. **Zero-wrapping 1D comparison principle:** For any scalar ODE $y'(x) = F(x, y)$ (applied to $p$, $v$, $u$, and $w$), distinct trajectories for fixed parameters cannot cross. Propagating the lower endpoint $y_{\mathrm{lo}}$ and upper endpoint $y_{\mathrm{hi}}$ separately by high-order interval Taylor steps (with Picard–Lindelöf rough enclosures and Lagrange remainder) strictly encloses the solution bundle $[y_{\mathrm{lo}}, y_{\mathrm{hi}}]$ without wrapping amplification.
2. **Outward-rounded vectorized IEEE-754 interval arithmetic (`FIV`) for Parts A & B:** Every elementary binary64 operation $+, -, \times, \div$ is rounded outward by $\pm (2^{-48}|r| + 10^{-290})$ (strictly containing both the IEEE-754 rounding error $\le 2^{-52}|r| + 2^{-1074}$ under any rounding mode and the outward-adjustment rounding itself), with finite-value assertions on every operation. All parameter box boundaries and ODE grid nodes are exact dyadic rationals $k/2^m$, eliminating grid-representation gaps between adjacent boxes.
3. **Part A (Global elimination outside $[61/32, 70/32]$):** Using $9{,}184$ exact dyadic boxes in `FIV` (order-8 Taylor, $R = 6$, $N = 18$ tail), `run.py` certifies $L(\eta) \le 0.518834$ on $[0, 61/32]$, $L(\eta) \le 0.518854$ on $[70/32, 13/4]$, and $L(s^{-5/2}) \le 0.517839$ on $s \in [0, 5/8]$, all strictly below $L(\eta_0) > 0.518866379$.
4. **Part B (Strict concavity on $[61/32, 70/32]$):** Differentiating $p'(x) = 6 c(h, \lambda)$ twice with respect to $\eta$ gives $p_1 = u + \lambda_1 v$ and $p_2 = w + \lambda_2 v$ with $\lambda_1 = -(u^-(0)-u^+(0))/(v^-(0)-v^+(0))$, $\lambda_2 = -(w^-(0)-w^+(0))/(v^-(0)-v^+(0))$, and $L''(\eta) = 72\int c c_1\,dx + 36\eta\int (c_1^2 + c c_2)\,dx$. Across $4{,}608$ exact dyadic boxes of width $2^{-14}$ covering $[61/32, 70/32]$, order-6 variational Taylor integration with Banach tail bounds certifies $-M_2 \le L''(\eta) \le -0.000458 < 0$ with $M_2 = 0.060353$ (rounded upward to the exact rational $M_2^{\mathrm{frac}} = 6037/100000$).
5. **Part C (3-point strict concavity in 44-digit `mpmath.iv`):** At exact rationals $\eta_0 = 2053737825933412/10^{15}$ and $\eta_{a,b} = \eta_0 \mp \delta$ ($\delta = 10^{-10}$, all inside $[61/32, 70/32]$), order-26 Taylor integration with $N = 54$ Banach tails certifies $L(\eta_0)$ to width $4.16 \times 10^{-23}$ and proves $L(\eta_0) - L(\eta_a) \ge 9.18 \times 10^{-23} > 0$ and $L(\eta_0) - L(\eta_b) \ge 9.18 \times 10^{-23} > 0$. By strict concavity ($L'' < 0$ on $[61/32, 70/32]$), the unique global maximizer satisfies $\eta_{\mathrm{opt}} \in (\eta_a, \eta_b)$, so $|\eta_{\mathrm{opt}} - \eta_0| < \delta$. By Taylor's theorem around $\eta_{\mathrm{opt}}$ (where $L'(\eta_{\mathrm{opt}}) = 0$),
   $$L_{\mathrm{lo}}(\eta_0) \le L(\eta_0) \le L_{\max} = L(\eta_{\mathrm{opt}}) \le L_{\mathrm{hi}}(\eta_0) + \frac{M_2^{\mathrm{frac}}}{2}\delta^2.$$
   Converting the `mpmath.iv` binary endpoints exactly to `fractions.Fraction` and rounding outward in integer arithmetic to 21 decimal places yields the certified interval in `claim.json`.

---

## 4. Biomechanics Implications for Knee Cartilage & Synovial Joint Lubrication

Evaluating the exact nonlinear soft-lubrication solution across five decades of compliance $\eta = \mu U d \sqrt{2 R} / (H_A h_0^{5/2})$ quantifies how cartilage compliance protects sliding joints and how osteoarthritis shifts joint tribology:

| Compliance $\eta$ | Flux gap $H_*(\eta)$ | Min film $H_{\min}(\eta)$ | Peak pressure $P_{\max}(\eta)$ | Exact lift $L(\eta)$ | Small-$\eta$ $\frac{3\pi}{8}\eta$ | Large-$\eta$ $C_\infty \eta^{-2/5}$ |
|---:|---:|---:|---:|---:|---:|---:|
| `0.0000` | `1.333333` | `1.000000` | `0.649519` | `0.000000` | `0.000000` | $\infty$ |
| `0.1000` | `1.342959` | `1.007727` | `0.660646` | `0.114490` | `0.117810` | `4.034803` |
| `0.2500` | `1.385141` | `1.041551` | `0.652046` | `0.253252` | `0.294524` | `2.796703` |
| `0.5000` | `1.482995` | `1.119876` | `0.609346` | `0.387600` | `0.589049` | `2.119504` |
| `1.0000` | `1.673979` | `1.272285` | `0.525466` | `0.485946` | `1.178097` | `1.606284` |
| **`2.0537`** | **`1.990610`** | **`1.523941`** | **`0.416916`** | **`0.518866`** | **`2.419503`** | **`1.204493`** |
| `5.0000` | `2.582477` | `1.992623` | `0.289575` | `0.482832` | `5.890486` | `0.843790` |
| `10.0000` | `3.238284` | `2.510698` | `0.209286` | `0.424200` | `11.780972` | `0.639473` |
| `25.0000` | `4.458327` | `3.473157` | `0.131395` | `0.336149` | `29.452431` | `0.443248` |
| `100.0000` | `7.435542` | `5.819462` | `0.061835` | `0.218073` | `117.809725` | `0.254579` |

1. **Failure of asymptotic approximations at physiological optimum:** At $\eta_{\mathrm{opt}} \approx 2.0537$, small-compliance perturbation theory ($\frac{3\pi}{8}\eta \approx 2.4195$) overestimates lift by **$4.66\times$**, while large-compliance Essink–Snoeijer scaling ($C_\infty \eta^{-2/5} \approx 1.2045$) overestimates lift by **$2.32\times$**.
2. **Self-protective synovial cushion and pressure offloading:** At optimal compliance $\eta_{\mathrm{opt}}$, cartilage deformation increases the minimum fluid-film clearance by **$+52.39\%$** ($H_{\min} = 1.5239$) while cutting peak contact pressure by **$-35.81\%$** ($P_{\max} = 0.4169$ vs $0.6495$ for a rigid bearing).
3. **Osteoarthritis / cartilage-thinning penalty:** Because $\eta \propto \mu U d / (H_A h_0^{5/2})$, combined cartilage thinning ($d\downarrow$) and inflammatory synovial viscosity loss ($\mu\downarrow$) in post-traumatic knee osteoarthritis that reduce $\eta$ fourfold from $2.05$ to $0.50$ cut elastohydrodynamic lift by **$-25.3\%$** ($0.5189 \to 0.3876$), collapse the minimum fluid-film cushion from $1.524\,h_0$ to $1.120\,h_0$, and raise peak fluid stress by **$+46.2\%$** ($0.417 \to 0.609$).

---

## 5. Reproduction and Verification

Single-core execution time is approximately **151 seconds** with peak RSS of approximately **630 MB** (well within the 600 s and 2 GB sandbox limits) using only Python 3.12 stdlib, `numpy==2.2.6`, and `mpmath==1.3.0`:

```bash
OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1 \
  python3 -I evidence/physics/cartilage-soft-lubrication-lift/Balllvin-1/run.py > output.txt

python3 -I tools/physics_claim.py \
  evidence/physics/cartilage-soft-lubrication-lift/Balllvin-1/claim.json output.txt
```
