# Rigorous 60-Digit Certified Enclosure of the Complex $\ell_1$ Phase-Transition Sparsity Threshold $\rho_{\mathbb{C}}^*(1/4)$ for $4\times$ Accelerated Compressed-Sensing MRI

## Result

For $4\times$ accelerated complex-valued compressed-sensing MRI ($\delta = m/n = 1/4$), the exact complex $\ell_1$ phase-transition sparsity threshold $\rho_{\mathbb{C}}^*(1/4) = s/n$ — the unique root in $(0, 1/4)$ of $\psi_{\mathbb{C}}(\rho) = 1/4$ — is certified in pure exact rational arithmetic (`fractions.Fraction`, zero trusted floating-point evaluations) and independently cross-checked in 100-digit outward-rounded `mpmath.iv` interval arithmetic to lie in:

$$\rho_{\mathbb{C}}^*(1/4) \in \bigl[0.086408233594682890766890259374779947719536447888313878393959,\; 0.086408233594682890766890259374779947719536447888313878393960\bigr],$$

an exact rational enclosure of width $10^{-60}$. Equivalently, the critical sparsity-to-measurement ratio $s/m = 4\,\rho_{\mathbb{C}}^*(1/4)$ satisfies

$$\frac{s}{m}\bigg|_{\mathrm{crit}} = 4\,\rho_{\mathbb{C}}^*(1/4) \in \bigl[0.34563293437873156306,\; 0.34563293437873156307\bigr].$$

---

## 1. Mathematical Formulation & Conic Geometry

In $R$-fold accelerated compressed-sensing MRI ($R = 1/\delta$; Lustig, Donoho & Pauly 2007), the underlying spin-density or sparsifying-transform image $x_0 \in \mathbb{C}^n$ is complex-valued with $s$ nonzero complex entries ($\rho = s/n \in (0, 1)$). One acquires $m$ complex $k$-space linear measurements $y = A x_0 \in \mathbb{C}^m$ and reconstructs $x_0$ via complex $\ell_1$ minimization:

$$\min_{x \in \mathbb{C}^n} \|x\|_1 := \sum_{j=1}^n |x_j| = \sum_{j=1}^n \sqrt{(\operatorname{Re} x_j)^2 + (\operatorname{Im} x_j)^2} \qquad \text{subject to} \qquad A x = y.$$

Identifying $\mathbb{C}^n \cong \mathbb{R}^{2n}$ via $x_j \leftrightarrow (\operatorname{Re} x_j, \operatorname{Im} x_j)$, the complex $\ell_1$ norm is the real block-sparse $\ell_{2,1}$ norm with block size $B = 2$. At any $s$-sparse $x_0 \in \mathbb{C}^n$ with support $S = \{j : x_{0,j} \ne 0\}$, the subdifferential is

$$\partial \|x_0\|_1 = \bigl\{ u \in \mathbb{C}^n : u_j = x_{0,j}/|x_{0,j}| \text{ for } j \in S,\; |u_j| \le 1 \text{ for } j \notin S \bigr\}.$$

By coordinate-permutation and per-coordinate $U(1)$ phase invariance, the descent cone $\mathcal{D}_{\mathbb{C}}(s, n) := \operatorname{cone}\{h \in \mathbb{C}^n : \|x_0 + h\|_1 \le \|x_0\|_1\} \subset \mathbb{R}^{2n}$ depends only on $(s, n)$. Its statistical dimension is

$$\delta_{\mathrm{stat}}\bigl(\mathcal{D}_{\mathbb{C}}(s, n)\bigr) := \mathbb{E}_{g \sim \mathcal{N}(0, I_{2n})}\!\left[\bigl\|\Pi_{\mathcal{D}_{\mathbb{C}}(s, n)}(g)\bigr\|_2^2\right] = \mathbb{E}_{g \sim \mathcal{N}(0, I_{2n})}\!\left[\operatorname{dist}^2\bigl(g, \mathcal{D}_{\mathbb{C}}(s, n)^\circ\bigr)\right].$$

### Theorem 1 (Finite-$n$ Descent-Cone Bound and Thermodynamic Limit)

For every $1 \le s < n$, let $\alpha \ge 0$ and define

$$F_{\mathbb{C}}(\rho, \alpha) := \rho(1 + \alpha^2) + (1 - \rho)\,g(\alpha), \qquad g(\alpha) := e^{-\alpha^2} - \sqrt{\pi}\,\alpha\operatorname{erfc}(\alpha),$$

$$\psi_{\mathbb{C}}(\rho) := \inf_{\alpha \ge 0} F_{\mathbb{C}}(\rho, \alpha).$$

Then:

$$0 \le \psi_{\mathbb{C}}\!\left(\frac{s}{n}\right) - \frac{\delta_{\mathrm{stat}}(\mathcal{D}_{\mathbb{C}}(s, n))}{2n} \le \frac{1}{\sqrt{s n}}.$$

In particular, $\lim_{n \to \infty,\, s/n \to \rho} \delta_{\mathrm{stat}}(\mathcal{D}_{\mathbb{C}}(s, n)) / (2n) = \psi_{\mathbb{C}}(\rho)$.

**Proof.** Write $g = (g_1, \dots, g_n)$ with $g_j \stackrel{\text{i.i.d.}}{\sim} \mathcal{N}(0, I_2)$ and set $Z_j = g_j / \sqrt{2} \sim \mathcal{CN}(0, 1)$, so $|Z_j|$ has Rayleigh density $f_R(r) = 2 r e^{-r^2}$ on $[0, \infty)$. For any $\tau = \sqrt{2}\,\alpha \ge 0$:
- For $j \in S$, $u_j = \tau e^{i\theta_j}$ is fixed, so $\mathbb{E}[|g_j - \tau e^{i\theta_j}|^2] = 2 + \tau^2 = 2(1 + \alpha^2)$.
- For $j \notin S$, $u_j$ ranges over the closed disk $\tau\mathbb{D}$, so $\operatorname{dist}(g_j, \tau\mathbb{D}) = (|g_j| - \tau)_+ = \sqrt{2}\,(|Z_j| - \alpha)_+$.

Integrating by parts once with $u = (r - \alpha)^2$ and $dv = 2r e^{-r^2}\,dr$ ($v = -e^{-r^2}$) yields

$$\mathbb{E}\bigl[(|Z| - \alpha)_+^2\bigr] = \int_\alpha^\infty (r - \alpha)^2\,2r e^{-r^2}\,dr = \bigl[-(r - \alpha)^2 e^{-r^2}\bigr]_\alpha^\infty + 2\int_\alpha^\infty (r - \alpha) e^{-r^2}\,dr$$

$$= \int_\alpha^\infty 2r e^{-r^2}\,dr - 2\alpha\int_\alpha^\infty e^{-r^2}\,dr = e^{-\alpha^2} - \sqrt{\pi}\,\alpha\operatorname{erfc}(\alpha) = g(\alpha).$$

Summing over all $n$ coordinates and dividing by $2n$ gives

$$\frac{1}{2n}\,\mathbb{E}\bigl[\operatorname{dist}^2(g, \tau\,\partial\|x_0\|_1)\bigr] = F_{\mathbb{C}}\!\left(\frac{s}{n}, \alpha\right).$$

Since $\mathcal{D}_{\mathbb{C}}(s, n)$ is invariant under positive rescaling of the nonzero entries of $x_0$, we may choose $x_{0,j} = 1$ for $j \in S$ and $0$ for $j \notin S$, giving $\|x_0\|_2 = \sqrt{s}$ and $\|x_0/\|x_0\|_2\|_1 = \sqrt{s}$. Every $u \in \partial\|x_0\|_1$ satisfies $|u_j| \le 1$, so $\sup_{u \in \partial\|x_0\|_1} \|u\|_2 = \sqrt{n}$. Applying Amelunxen, Lotz, McCoy & Tropp (2014, Theorem 4.3),

$$0 \le \inf_{\tau \ge 0} \mathbb{E}\bigl[\operatorname{dist}^2(g, \tau\,\partial\|x_0\|_1)\bigr] - \delta_{\mathrm{stat}}\bigl(\mathcal{D}_{\mathbb{C}}(s, n)\bigr) \le \frac{2\sup_{u \in \partial\|x_0\|_1}\|u\|_2}{\|x_0/\|x_0\|_2\|_1} = \frac{2\sqrt{n}}{\sqrt{s}}.$$

Dividing by $2n$ yields the bound $1/\sqrt{s n}$. $\square$

By the approximate conic kinematic formula (Amelunxen et al. 2014, Theorem II), the Complex Approximate Message Passing (CAMP) state-evolution analysis (Maleki, Anitori, Yang & Baraniuk 2013), and phase-transition universality (Donoho & Tanner 2009; Yang, Zhang & Xie 2012; Oymak & Tropp 2018), the exact phase-transition boundary is $\psi_{\mathbb{C}}(\rho) = \delta$, which simultaneously marks the pole where the worst-case noise-amplification factor $M_{\mathbb{C}}^*(\rho, \delta) = \psi_{\mathbb{C}}(\rho)/(\delta - \psi_{\mathbb{C}}(\rho))$ of noisy complex LASSO diverges (Donoho, Maleki & Montanari 2011).

---

## 2. Strict Convexity, Uniqueness, and Strict Monotonicity

### Theorem 2 (Convexity, Parametric Curve, and Monotonicity)

1. **Strict convexity of $F_{\mathbb{C}}(\rho, \cdot)$:** For all $\alpha \ge 0$, using $\frac{d}{d\alpha}\operatorname{erfc}(\alpha) = -\frac{2}{\sqrt{\pi}}e^{-\alpha^2}$:
   $$g'(\alpha) = -\sqrt{\pi}\operatorname{erfc}(\alpha) < 0, \qquad g''(\alpha) = 2 e^{-\alpha^2} > 0.$$
   Hence for every fixed $\rho \in (0, 1)$,
   $$\frac{\partial F_{\mathbb{C}}}{\partial \alpha}(\rho, \alpha) = 2\rho\alpha - (1 - \rho)\sqrt{\pi}\operatorname{erfc}(\alpha), \qquad \frac{\partial^2 F_{\mathbb{C}}}{\partial \alpha^2}(\rho, \alpha) = 2\rho + 2(1 - \rho)e^{-\alpha^2} > 0.$$
   Since $\partial_\alpha F_{\mathbb{C}}(\rho, 0) = -(1-\rho)\sqrt{\pi} < 0$ and $\lim_{\alpha \to \infty}\partial_\alpha F_{\mathbb{C}}(\rho, \alpha) = +\infty$, $F_{\mathbb{C}}(\rho, \cdot)$ attains its unique global minimum at the unique root $\alpha_*(\rho) \in (0, \infty)$ solving
   $$\rho = \rho_{\mathbb{C}}(\alpha) := \frac{\sqrt{\pi}\operatorname{erfc}(\alpha)}{2\alpha + \sqrt{\pi}\operatorname{erfc}(\alpha)} = \frac{1}{1 + \dfrac{2\alpha}{\sqrt{\pi}\operatorname{erfc}(\alpha)}}.$$

2. **Strict increase of $\psi_{\mathbb{C}}(\rho)$:** By the implicit function theorem ($\partial_{\alpha\alpha}^2 F_{\mathbb{C}} > 0$), $\alpha_*(\rho)$ is $C^\infty$ on $(0, 1)$. By the envelope theorem,
   $$\psi_{\mathbb{C}}'(\rho) = \frac{\partial F_{\mathbb{C}}}{\partial \rho}\bigl(\rho, \alpha_*(\rho)\bigr) = 1 - g\bigl(\alpha_*(\rho)\bigr) + \alpha_*(\rho)^2 > 0,$$
   since $g(0) = 1$ and $g'(\alpha) < 0$ imply $0 < g(\alpha) < 1$ for all $\alpha > 0$. Moreover $\rho \le \psi_{\mathbb{C}}(\rho) \le 1$ gives $\lim_{\rho \uparrow 1}\psi_{\mathbb{C}}(\rho) = 1$, while choosing $\alpha = \sqrt{\ln(1/\rho)}$ gives $\psi_{\mathbb{C}}(\rho) \le \rho(1 + \ln(1/\rho)) + \rho \to 0$ as $\rho \downarrow 0$. Thus $\psi_{\mathbb{C}} : [0, 1] \to [0, 1]$ is a strictly increasing homeomorphism, and $\psi_{\mathbb{C}}(\rho) = \delta$ has a unique solution $\rho_{\mathbb{C}}^*(\delta) \in (0, \delta)$ for every $\delta \in (0, 1)$.

3. **Strict decrease of $\rho_{\mathbb{C}}(\alpha)$ and $\delta_{\mathbb{C}}(\alpha)$:** On $(0, \infty)$, $2\alpha$ is strictly increasing and $\sqrt{\pi}\operatorname{erfc}(\alpha)$ is strictly decreasing, so $2\alpha / (\sqrt{\pi}\operatorname{erfc}(\alpha))$ increases strictly from $0$ to $+\infty$. Therefore $\rho_{\mathbb{C}} : (0, \infty) \to (0, 1)$ is strictly decreasing. Consequently, the composition $\delta_{\mathbb{C}}(\alpha) := \psi_{\mathbb{C}}(\rho_{\mathbb{C}}(\alpha))$ is strictly decreasing from $(0, \infty)$ onto $(0, 1)$. Using $(1 - \rho_{\mathbb{C}}(\alpha))\sqrt{\pi}\operatorname{erfc}(\alpha) = 2\rho_{\mathbb{C}}(\alpha)\alpha$,
   $$\delta_{\mathbb{C}}(\alpha) = \frac{\sqrt{\pi}(1 - \alpha^2)\operatorname{erfc}(\alpha) + 2\alpha e^{-\alpha^2}}{2\alpha + \sqrt{\pi}\operatorname{erfc}(\alpha)} = (1 - \alpha^2) + \frac{2\alpha\bigl(e^{-\alpha^2} - (1 - \alpha^2)\bigr)}{2\alpha + \sqrt{\pi}\operatorname{erfc}(\alpha)}.$$

---

## 3. Elementary Analytic Bounds and Breakdown of Small-$\delta$ Asymptotics

Before running any high-precision computation, simple elementary bounds frame $\rho_{\mathbb{C}}^*(1/4)$:

- **Lower bound (no special functions):** Dropping $-\sqrt{\pi}\alpha\operatorname{erfc}(\alpha) \le 0$ at $\alpha = \sqrt{2}$ gives $\psi_{\mathbb{C}}(\rho) \le F_{\mathbb{C}}(\rho, \sqrt{2}) \le 3\rho + (1 - \rho)e^{-2}$, so $\rho_{\mathbb{C}}^*(1/4) \ge (1/4 - e^{-2})/(3 - e^{-2}) = 0.040027\ldots$
- **Upper bound (convexity tangent at $\alpha = 1$):** Since $g'' > 0$, the tangent at $\alpha = 1$ satisfies $g(\alpha) \ge g(1) + g'(1)(\alpha - 1) = e^{-1} - \sqrt{\pi}\operatorname{erfc}(1)\,\alpha$ for all $\alpha \ge 0$ (the $\operatorname{erfc}(1)$ terms cancel in $g(1) - g'(1) = e^{-1}$). Since $\sqrt{\pi}\operatorname{erfc}(1) = 2\int_1^\infty e^{-t^2}\,dt \le 2\int_1^\infty t e^{-t^2}\,dt = e^{-1}$, we get $F_{\mathbb{C}}(\rho, \alpha) \ge \rho(1 + \alpha^2) + (1 - \rho)e^{-1}(1 - \alpha)$. Minimizing this quadratic over $\alpha$ yields $\psi_{\mathbb{C}}(\rho) \ge \rho + (1-\rho)e^{-1} - (1-\rho)^2 e^{-2}/(4\rho)$, whose unique root at $1/4$ is $\rho_{\mathbb{C}}^*(1/4) \le 0.128830\ldots$
- **Sharper Komatsu Mills-ratio bounds:** Applying $\frac{2}{\alpha + \sqrt{\alpha^2+2}} \le \sqrt{\pi} e^{\alpha^2}\operatorname{erfc}(\alpha) \le \frac{2}{\alpha + \sqrt{\alpha^2+4/\pi}}$ at $\alpha = 1$ sharpens the closed-form bracket to $0.079638\ldots \le \rho_{\mathbb{C}}^*(1/4) \le 0.097594\ldots$
- **Failure of the small-$\delta$ asymptotic at $\delta = 1/4$:** As $\delta \to 0$, $\delta(\alpha) \sim \frac{1}{2}e^{-\alpha^2}$ and $\rho/\delta \sim 1/\ln(1/(2\delta))$ (Maleki et al. 2013, Theorem III.6). At clinical $4\times$ acceleration ($\delta = 1/4$), $\delta/\ln(1/(2\delta)) = 1/(4\ln 2) = 0.360674\ldots$, which exceeds the exact threshold by $+317\%$ and even violates the trivial upper bound $\rho < \delta = 0.25$.

---

## 4. Rigorous Error Analysis of `run.py`

All proof steps in `run.py` use **pure exact rational interval arithmetic** (`RInterval` over `fractions.Fraction`) with outward rounding to integer multiples of $1/D$ ($D = 10^{95}$) verified via exact Euclidean integer division (`out.lo <= self.lo` and `self.hi <= out.hi`). No floating-point value is ever trusted in the proof; `mpmath` at 100 dps is used only as an untrusted oracle to choose two rational trial endpoints $\alpha_{\mathrm{lo}} < \alpha_{\mathrm{hi}}$ (width $3 \times 10^{-65}$), and separately as a third independent cross-check.

1. **Exact enclosure of $\pi$:** Using Machin's identity $\pi = 16\arctan(1/5) - 4\arctan(1/239)$ and Leibniz's alternating-series theorem on $\arctan(1/m) = \sum_{k \ge 0} (-1)^k / ((2k+1)m^{2k+1})$ ($72$ terms for $m=5$, $22$ terms for $m=239$), even and odd partial sums strictly bracket each $\arctan(1/m)$ to $< 10^{-100}$.
2. **Exact enclosure of $\sqrt{\pi}$:** Candidate rationals $s_{\mathrm{lo}}, s_{\mathrm{hi}}$ on the $10^{-95}$ grid are checked directly in exact rational arithmetic via `assert s_lo > 0 and s_lo * s_lo <= pi_iv.lo` and `assert s_hi * s_hi >= pi_iv.hi` (zero reliance on `math.isqrt`).
3. **Exact enclosure of $e^{-\alpha^2}$:** For exact rational $\alpha > 0$ and $x = \alpha^2$, we assert $M + 1 > x$ ($M = 85$) and evaluate $e^x = \sum_{k=0}^{M-1} x^k/k! + R_M(x)$ with proved geometric remainder bound
   $$0 < R_M(x) \le \frac{x^M / M!}{1 - x/(M + 1)},$$
   then invert the positive interval $[e^x_{\mathrm{lo}}, e^x_{\mathrm{hi}}]$ to obtain $[1/e^x_{\mathrm{hi}}, 1/e^x_{\mathrm{lo}}] \ni e^{-\alpha^2}$.
4. **Exact enclosure of $\sqrt{\pi}\operatorname{erfc}(\alpha)$ (zero cancellation in $\operatorname{erf}$):** Define $h(\alpha) := e^{-\alpha^2} \sum_{k=0}^\infty \frac{2^k \alpha^{2k+1}}{(2k+1)!!}$. Differentiating term by term gives $h'(\alpha) = e^{-\alpha^2}$ with $h(0) = 0$, hence the strictly positive-term Kummer/Dawson identity:
   $$\sqrt{\pi}\operatorname{erf}(\alpha) = 2 e^{-\alpha^2} \sum_{k=0}^\infty t_k(\alpha), \qquad t_k(\alpha) = \frac{2^k \alpha^{2k+1}}{(2k+1)!!} > 0.$$
   For $2N + 3 > 2\alpha^2$ ($N = 85$), successive term ratios satisfy $t_{k+1}/t_k = \frac{2\alpha^2}{2k+3} \le \frac{2\alpha^2}{2N+3} =: q_N < 1$ for all $k \ge N$, yielding the exact remainder bound
   $$0 < \sum_{k=N}^\infty t_k(\alpha) \le \frac{t_N(\alpha)}{1 - q_N}.$$
   Subtracting the resulting enclosure of $\sqrt{\pi}\operatorname{erf}(\alpha)$ from $\sqrt{\pi}$ gives an exact rational enclosure of $\sqrt{\pi}\operatorname{erfc}(\alpha)$ of width $< 10^{-90}$.
5. **Three independent certifications inside `run.py`:**
   - **Primary proof (exact `Fraction` parametric IVT):** Certifies $\delta_{\mathbb{C}}^{\mathrm{lo}}(\alpha_{\mathrm{lo}}) > 1/4$ (margin $> +1.1 \times 10^{-65}$) and $\delta_{\mathbb{C}}^{\mathrm{hi}}(\alpha_{\mathrm{hi}}) < 1/4$ (margin $< -7.4 \times 10^{-66}$). By Theorem 2, $\alpha_* \in (\alpha_{\mathrm{lo}}, \alpha_{\mathrm{hi}})$ and $\rho_{\mathbb{C}}^*(1/4) \in [\rho_{\mathbb{C}}^{\mathrm{lo}}(\alpha_{\mathrm{hi}}), \rho_{\mathbb{C}}^{\mathrm{hi}}(\alpha_{\mathrm{lo}})]$ (width $8.8 \times 10^{-66}$), which is outward-rounded and asserted to lie inside the 60-digit claimed interval `[lo_str, hi_str]`.
   - **Second independent proof (exact `Fraction` direct variational check on `lo_claim`, `hi_claim`):** Without using the reduced formula $\delta_{\mathbb{C}}(\alpha)$, certifies directly from $\psi_{\mathbb{C}}(\rho) = \inf_{\alpha \ge 0} F_{\mathbb{C}}(\rho, \alpha)$ that:
     - $\psi_{\mathbb{C}}(\text{lo\_claim}) \le F_{\mathbb{C}}(\text{lo\_claim}, \alpha_{\mathrm{hi}}) < 1/4$ (margin $> 2.0 \times 10^{-60}$), proving $\text{lo\_claim} < \rho_{\mathbb{C}}^*(1/4)$;
     - $\partial_\alpha F_{\mathbb{C}}(\text{hi\_claim}, a_1) < 0 < \partial_\alpha F_{\mathbb{C}}(\text{hi\_claim}, a_2)$ for $a_1 < a_2$, so by strict convexity $\alpha_*(\text{hi\_claim}) \in (a_1, a_2)$ and $\psi_{\mathbb{C}}(\text{hi\_claim}) \ge F_{\mathbb{C}}(\text{hi\_claim}, a_1) + \partial_\alpha F_{\mathbb{C}}(\text{hi\_claim}, a_1)(a_2 - a_1) > 1/4$ (margin $> 8.0 \times 10^{-62}$), proving $\rho_{\mathbb{C}}^*(1/4) < \text{hi\_claim}$.
   - **Third independent cross-check (`mpmath.iv` at 100 dps):** Independently re-verifies $\delta_{\mathbb{C}}(\alpha_{\mathrm{lo}}) > 1/4 > \delta_{\mathbb{C}}(\alpha_{\mathrm{hi}})$ and confirms strict containment inside `[lo_str, hi_str]`.

---

## 5. Physical Implications for $4\times$ Accelerated Clinical Knee MRI

1. **Complex vs. Real $\ell_1$ Sparsity Ceiling ($+29.26\%$ Gain from Complex Phase Coupling):**
   `run.py` simultaneously certifies the classical real-valued Donoho–Tanner $\ell_1$ threshold at $\delta = 1/4$:
   $$\rho_{\mathbb{R}}^*(1/4) \in \bigl[0.06684588810193927183,\; 0.06684588810193927184\bigr] \qquad (s/m \approx 0.267384).$$
   Exploiting the joint real/imaginary sparsity of complex $k$-space MRI raises the recoverable sparsity ceiling by a certified factor $\rho_{\mathbb{C}}^*(1/4)/\rho_{\mathbb{R}}^*(1/4) \in [1.2926484493, 1.2926484494]$ ($+29.26\%$), from $6.685\%$ to $8.641\%$ nonzero transform coefficients.

2. **Certified Noise-Amplification Stability Margin at $4\times$ Acceleration:**
   For noisy complex LASSO, the worst-case asymptotic MSE amplification factor $M_{\mathbb{C}}^*(\rho, 1/4) = \psi_{\mathbb{C}}(\rho) / (1/4 - \psi_{\mathbb{C}}(\rho))$ certified by `run.py` exhibits sharp critical slowing-down as $\rho \uparrow \rho_{\mathbb{C}}^*(1/4) \approx 0.086408$:

   | Relative sparsity $\rho = s/n$ | $\psi_{\mathbb{C}}(\rho)$ (certified) | MSE factor $M_{\mathbb{C}}^*(\rho, 1/4)$ | RMS noise factor $\sqrt{M_{\mathbb{C}}^*}$ | Clinical regime at $4\times$ MRI |
   |---:|---:|---:|---:|:---|
   | `0.02` ($2\%$) | `0.07997540` | `0.470375` | `0.69x` | High stability margin |
   | `0.04` ($4\%$) | `0.13868264` | `1.245831` | `1.12x` | Safe clinical operating point |
   | `0.06` ($6\%$) | `0.18977413` | `3.151040` | `1.78x` | Moderate noise amplification |
   | `0.07` ($7\%$) | `0.21339569` | `5.829798` | `2.41x` | Real $\ell_1$ already failed ($\rho > \rho_{\mathbb{R}}^*$); complex $\ell_1$ still stable |
   | `0.08` ($8\%$) | `0.23599432` | `16.849901` | `4.10x` | Near critical edge; fine cartilage tears lose SNR |
   | `0.08640823...` | `0.25000000` | $\infty$ | $\infty$ | Exact phase transition; recovery fails above this ceiling |

---

## 6. Reproduction and Verification

Single-core execution time is approximately **0.08 seconds** with peak memory under **25 MB** (Python 3.12 stdlib + `mpmath==1.3.0`, zero network or forbidden imports):

```bash
OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1 \
  python3 -I evidence/physics/compressed-sensing-mri-stability/Balllvin-1/run.py > output.txt

python3 -I tools/physics_claim.py \
  evidence/physics/compressed-sensing-mri-stability/Balllvin-1/claim.json output.txt
```
