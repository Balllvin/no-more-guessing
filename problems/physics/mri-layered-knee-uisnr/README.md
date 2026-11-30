# Certified Ultimate Intrinsic SNR for a Three-Layer Cylindrical Knee MRI Phantom at 3 T

## Certified Result

For the canonical axisymmetric three-layer concentric knee cylinder at the clinical 3 T proton Larmor frequency $f_0 = 128\times 10^6\,\mathrm{Hz}$ ($\omega = 2\pi f_0$, $\mu_0 = 4\pi\times 10^{-7}\,\mathrm{H/m}$, $c_0 = 299\,792\,458\,\mathrm{m/s}$, $\varepsilon_0 = 1/(\mu_0 c_0^2)$):

- **Layer 1 (subchondral bone core):** $0 \le \rho < R_1 = 0.030\,\mathrm{m}$, $\varepsilon_{r,1} = 20$, $\sigma_1 = 0.10\,\mathrm{S/m}$
- **Layer 2 (articular cartilage annulus):** $R_1 \le \rho < R_2 = 0.034\,\mathrm{m}$, $\varepsilon_{r,2} = 45$, $\sigma_2 = 0.45\,\mathrm{S/m}$
- **Layer 3 (outer periarticular muscle sleeve):** $R_2 \le \rho < R_3 = 0.060\,\mathrm{m}$, $\varepsilon_{r,3} = 64$, $\sigma_3 = 0.72\,\mathrm{S/m}$

evaluated at the articular cartilage midpoint $\mathbf{r}_0 = (r_0, 0, 0)$ with $r_0 = 0.032\,\mathrm{m}$ ($\tilde{R}_1 = 1/2$, $\tilde{R}_2 = 17/30$, $\tilde{r}_0 = 8/15$, $\tilde{R}_3 = 1$), `run.py` proves the machine-certified rational enclosure

$$\Upsilon(r_0) \in [2.596984093027,\; 2.596984093033] \subset [2.596984093026,\; 2.596984093034]$$

with certified width $6.0\times 10^{-12}$ (claimed interval width $8.0\times 10^{-12}$), corresponding to $\Upsilon^2(r_0) \in [6.74432637943662,\; 6.74432637946180]$. All computations run deterministically on a single CPU core in $\approx 88\,\mathrm{s}$ using only Python 3.12 stdlib, `numpy==2.2.6`, and `mpmath==1.3.0`.

---

## 1. Exact Cylindrical Full-Wave Maxwell Formulation

### 1.1 Dimensionless Reduction and Variational Problem

Rescale coordinates by the outer knee radius $R_3$: $r = \rho/R_3 \in [0, 1]$, $\tilde{z} = z/R_3 \in \mathbb{R}$, dimensionless axial wavenumber $q = k_z R_3 \in \mathbb{R}$, and rescaled magnetic field $\mathbf{b} = \omega R_3 \mathbf{B}$. With $e^{-i\omega t}$ time dependence and non-magnetic tissue ($\mu = \mu_0$), Maxwell's equations inside homogeneous layer $j \in \{1, 2, 3\}$ read

$$\tilde{\nabla}\times\mathbf{E} = i\mathbf{b}, \qquad \tilde{\nabla}\times\mathbf{b} = -i\kappa_j^2 \mathbf{E}, \qquad \kappa_j^2 = \alpha_j + i\beta_j,$$

where

$$\alpha_j = \left(\frac{\omega R_3}{c_0}\right)^2 \varepsilon_{r,j} > 0, \qquad \beta_j = \omega \mu_0 \sigma_j R_3^2 > 0.$$

Numerically at $f_0 = 128\,\mathrm{MHz}$, $(\alpha_1,\alpha_2,\alpha_3) \approx (0.51817,\,1.16588,\,1.65814)$ and $(\beta_1,\beta_2,\beta_3) \approx (0.36383,\,1.63725,\,2.61960)$, so $|\kappa_3| \approx 1.761$ lies squarely in the full-wave regime.

The normalized dimensionless ultimate intrinsic SNR functional is

$$\Upsilon^2(r_0) = \sup_{\substack{(\mathbf{E},\mathbf{b})\text{ Maxwell in }\tilde{\Omega} \\ 0 < \int_{\tilde{\Omega}} (\beta/\beta_3)|\mathbf{E}|^2 d\tilde{V} < \infty}} \frac{|b_1^-(\tilde{\mathbf{r}}_0)|^2}{\int_{\tilde{\Omega}} \frac{\sigma(r R_3)}{\sigma_3}\,|\mathbf{E}(\tilde{\mathbf{r}})|^2\,d\tilde{V}}, \qquad b_1^- = \frac{1}{2}(b_x - i b_y).$$

Expanding in cylindrical Fourier modes $\mathbf{E}(r,\phi,\tilde{z}) = \sum_{m\in\mathbb{Z}}\int_{-\infty}^{\infty}\mathbf{e}_{m,q}(r)e^{i(m\phi+q\tilde{z})}\frac{dq}{2\pi}$ and applying Plancherel's theorem yields exact orthogonality across distinct $(m,q)$:

$$\int_{\tilde{\Omega}} \frac{\sigma(r R_3)}{\sigma_3}\,|\mathbf{E}|^2\,d\tilde{V} = \sum_{m=-\infty}^{\infty}\int_{-\infty}^{\infty} 2\pi \left(\int_0^1 \frac{\beta(r)}{\beta_3}\,|\mathbf{e}_{m,q}(r)|^2\,r\,dr\right)\frac{dq}{2\pi}.$$

In each $(m, q)$ sector, regularity at $r=0$ leaves a two-dimensional solution space $\mathcal{V}_{m,q}$ spanned by two basis modes $\alpha \in \{0, 1\}$. Writing $\mathbf{e}_{m,q} = \sum_\alpha c_\alpha \mathbf{e}_{m,q}^{(\alpha)}$, the $2\times 2$ Hermitian positive-definite resistance matrix

$$(\mathbf{G}_{m,q})_{\alpha\beta} = \int_0^1 \frac{\beta(r)}{\beta_3}\,\mathbf{e}_{m,q}^{(\alpha)}(r)^\dagger \mathbf{e}_{m,q}^{(\beta)}(r)\,r\,dr$$

and sensitivity vector $(s_{m,q})_\alpha = [\frac{1}{2}(b_{r,m,q}^{(\alpha)}(\tilde{r}_0) - i b_{\phi,m,q}^{(\alpha)}(\tilde{r}_0))]^*$ give, by Cauchy–Schwarz on the Hilbert space $\bigoplus_m L^2(\mathbb{R}, \mathbf{G}_{m,q}\,dq)$ and reflection invariance $z \mapsto -z$ (which maps $q \mapsto -q$ and leaves $F_m(q) = \mathbf{s}_{m,q}^\dagger \mathbf{G}_{m,q}^{-1}\mathbf{s}_{m,q}$ even in $q$),

$$\Upsilon^2(r_0) = \frac{1}{2\pi^2} \sum_{m=-\infty}^{\infty} \int_0^{\infty} F_m(q)\,dq, \qquad F_m(q) = \mathbf{s}_{m,q}^\dagger\,\mathbf{G}_{m,q}^{-1}\,\mathbf{s}_{m,q}.$$

Note that $F_m(q)$ is invariant under any invertible $2\times 2$ change of basis of $\mathcal{V}_{m,q}$, and under mirror reflection $y\mapsto -y$ the sum over all $m\in\mathbb{Z}$ is identical for $b_1^+$ and $b_1^-$.

### 1.2 Radial Field Equations and Exact Wronskian Interface Transfer

Define the transverse radial wavenumber squared $\lambda_j^2 = q^2 - \kappa_j^2 = (q^2 - \alpha_j) - i\beta_j$. Because $\beta_j > 0$, $\lambda_j^2$ never vanishes for $q \in \mathbb{R}$, and its principal square root $\lambda_j$ stays strictly in the fourth quadrant ($\operatorname{Re}\lambda_j > 0$, $\operatorname{Im}\lambda_j < 0$). Solving Maxwell's curl equations in layer $j$ expresses all transverse components in terms of longitudinal $(e_z, b_z)$:

$$e_r = \frac{1}{\lambda_j^2}\left(-iq e_z' + \frac{m}{r}b_z\right), \qquad e_\phi = \frac{1}{\lambda_j^2}\left(\frac{qm}{r}e_z + i b_z'\right),$$

$$b_r = \frac{1}{\lambda_j^2}\left(-\frac{m\kappa_j^2}{r}e_z - iq b_z'\right), \qquad b_\phi = \frac{1}{\lambda_j^2}\left(-i\kappa_j^2 e_z' + \frac{qm}{r}b_z\right),$$

and hence the receive component at $\tilde{r}_0 \in (\tilde{R}_1, \tilde{R}_2)$ is

$$b_1^-(\tilde{r}_0) = \frac{1}{2}(b_r - i b_\phi) = \frac{1}{2\lambda_2^2}\left[-\kappa_2^2\left(e_z' + \frac{m}{\tilde{r}_0}e_z\right) - iq\left(b_z' + \frac{m}{\tilde{r}_0}b_z\right)\right].$$

Both $e_z$ and $b_z$ satisfy the modified Bessel ODE $(r f')' = (\lambda_j^2 r + m^2/r)f$, with general solution $e_z(r) = A_j I_m(\lambda_j r) + B_j K_m(\lambda_j r)$ and $b_z(r) = C_j I_m(\lambda_j r) + D_j K_m(\lambda_j r)$ ($B_1 = D_1 = 0$ in the bone core by regularity at $r=0$). Continuity of $(e_z, e_\phi, b_z, b_\phi)$ across an interface $r = a$ ($a \in \{\tilde{R}_1, \tilde{R}_2\}$) gives the exact derivative jumps

$$e_z^+ = e_z^-, \qquad b_z^+ = b_z^-,$$

$$(b_z')^+ = \frac{\lambda_{j+1}^2}{\lambda_j^2}(b_z')^- - \frac{iqm}{a}\left(\frac{\lambda_{j+1}^2}{\lambda_j^2} - 1\right)e_z^-, \qquad (e_z')^+ = \frac{\kappa_j^2\lambda_{j+1}^2}{\kappa_{j+1}^2\lambda_j^2}(e_z')^- + \frac{iqm}{\kappa_{j+1}^2 a}\left(\frac{\lambda_{j+1}^2}{\lambda_j^2} - 1\right)b_z^-.$$

Using the exact modified Bessel Wronskian $I_m(z)K_m'(z) - I_m'(z)K_m(z) = -1/z$, the outer-layer coefficients follow in closed form without matrix inversion:

$$A_{j+1} = a\big[K_m(\lambda_{j+1}a)(e_z')^+ - \lambda_{j+1}K_m'(\lambda_{j+1}a)e_z^+\big], \qquad B_{j+1} = a\big[\lambda_{j+1}I_m'(\lambda_{j+1}a)e_z^+ - I_m(\lambda_{j+1}a)(e_z')^+\big],$$

and analogously for $(C_{j+1}, D_{j+1})$ from $(b_z^+, (b_z')^+)$.

### 1.3 Exact Poynting Sesquilinear Resistance Identity and Lommel Cross-Check

For any two source-free Maxwell solutions $(\mathbf{E}^{(\alpha)}, \mathbf{b}^{(\alpha)})$ and $(\mathbf{E}^{(\beta)}, \mathbf{b}^{(\beta)})$ in $\tilde{\Omega}$, expanding the divergence of $\mathbf{E}^{(\alpha)*}\times\mathbf{b}^{(\beta)} + \mathbf{E}^{(\beta)}\times\mathbf{b}^{(\alpha)*}$ via Maxwell's equations gives

$$\tilde{\nabla}\cdot\big(\mathbf{E}^{(\alpha)*}\times\mathbf{b}^{(\beta)} + \mathbf{E}^{(\beta)}\times\mathbf{b}^{(\alpha)*}\big) = -2\beta(r)\,\mathbf{E}^{(\alpha)*}\cdot\mathbf{E}^{(\beta)}.$$

Because $(e_z, e_\phi, b_z, b_\phi)$ are continuous across $\tilde{R}_1$ and $\tilde{R}_2$, the radial flux telescopes across both internal interfaces and vanishes at $r = 0$, giving the exact outer-surface closed form for the resistance matrix:

$$(\mathbf{G}_{m,q})_{\alpha\beta} = \frac{1}{2\beta_3}\Big(e_z^{(\alpha)*}b_\phi^{(\beta)} - e_\phi^{(\alpha)*}b_z^{(\beta)} + e_z^{(\beta)}b_\phi^{(\alpha)*} - e_\phi^{(\beta)}b_z^{(\alpha)*}\Big)\Big|_{r=1}.$$

Independently, each layer integral $\int_a^b \mathbf{e}^{(\alpha)\dagger}\mathbf{e}^{(\beta)}r\,dr$ evaluates in closed form via Lommel's identity $\int_a^b f^* g\,r\,dr = \frac{i}{2\beta_j}[r(f^* g' - f'^* g)]_a^b$ and integration by parts of the transverse gradient terms. `run.py` explicitly verifies in interval arithmetic that both formulas agree (containing $0$ within $< 10^{-14}$ relative width) during execution.

---

## 2. Rigorous Certification Proof Architecture

Fix truncation box $M = 40$ and $Q = 48$, splitting

$$\Upsilon^2(r_0) = \underbrace{\frac{1}{2\pi^2}\int_0^Q S_M(q)\,dq}_{\text{Stages 1--3}} + \underbrace{\frac{1}{2\pi^2}\left(\sum_{|m|\le M}\int_Q^\infty F_m(q)\,dq + \sum_{|m|>M}\int_0^\infty F_m(q)\,dq\right)}_{\text{Stage 4: infinite tail } \mathcal{T}(M,Q)},$$

where $S_M(q) = \sum_{m=-M}^{M} F_m(q) \ge 0$.

### 2.1 Stage 1 & 2: Certified Real-Axis Gauss–Legendre Quadrature (`mpmath.iv`)

1. **Euler–Mascheroni constant $\gamma$:** Enclosed in `mpmath.iv` via Euler–Maclaurin with $N=80$, $m=20$, exact rational Bernoulli numbers $B_{2k}$, and exact alternating remainder bound $|R_m| \le |B_{2m+2}|/((2m+2)N^{2m+2})$.
2. **Gauss–Legendre rules:** For each $N \in \{24, 26, 30, 36\}$, `certify_gauss_legendre` constructs $N$ disjoint intervals $[x_j^-, x_j^+] \subset (-1, 1)$ proved to contain all $N$ roots of $P_N(x)$ via IVT sign change $P_N(x_j^-)P_N(x_j^+) < 0$, and encloses every weight $w_j = 2/((1-x_j^2)P_N'(x_j)^2)$ in `mpmath.iv`.
3. **Modified Bessel evaluation in `mpmath.iv` (`dps=38`):** $I_{M+1}(z), I_M(z)$ are summed via convergent power series with geometric tail bound $|R_{n,K}| \le |t_K|/(1 - |z|^2/(4K(n+K)))$, followed by exact downward recurrence $I_{n-1} = I_{n+1} + (2n/z)I_n$. For $|z| < 18$, $K_0(z), K_1(z)$ use convergent Frobenius series with exact geometric tail bounds; for $|z| \ge 18$ ($\operatorname{Re}z > 0$), $K_\nu(z)$ ($\nu \in \{0, 1\}$) uses the Hankel expansion derived from $K_\nu(z) = \sqrt{\frac{\pi}{2z}}e^{-z}\frac{1}{\Gamma(\nu+1/2)}\int_0^\infty e^{-t}t^{\nu-1/2}(1+\frac{t}{2z})^{\nu-1/2}\,dt$. Since $\operatorname{Re}(t/(2z)) > 0 \implies |1 + \theta t/(2z)| \ge 1$ for all $\theta \in [0, 1]$, Taylor's integral remainder for $(1+w)^{\nu-1/2}$ ($\nu-1/2 - N < 0$) yields the exact non-asymptotic remainder bound $|R_N(\nu, z)| \le |a_N(\nu)|/|z|^N$. Upward recurrence $K_{n+1} = K_{n-1} + (2n/z)K_n$ then generates all orders $n \le M+1$.

### 2.2 Stage 3: Certified Bernstein-Ellipse Quadrature Error Bounds

For each of the 10 panels $[a, b] \subset [0, 48]$ (half-width $h = (b-a)/2$, midpoint $m_0 = (a+b)/2$) and semi-minor axis $b_{\mathrm{ell}} > 0$, let $E_\rho([a,b]) = \{m_0 + \frac{h}{2}(w + w^{-1}) : |w| \le \rho\}$ where $\rho = (b_{\mathrm{ell}}/h) + \sqrt{1 + (b_{\mathrm{ell}}/h)^2}$ and $a_{\mathrm{ell}} = \frac{h}{2}(\rho + \rho^{-1})$.

**Theorem (Gauss–Legendre Analytic Error Bound).** *If $f$ is holomorphic on and inside $E_\rho([a,b])$ with $|f(z)| \le M_{\mathrm{ell}}$ on $\partial E_\rho([a,b])$, then the $N$-point Gauss–Legendre rule $Q_N$ satisfies*

$$\left|\int_a^b f(q)\,dq - Q_N(f)\right| \le \frac{4 h M_{\mathrm{ell}}\big(1 + \frac{1}{4N^2 - 1}\big)}{\rho^{2N}(1 - \rho^{-2})}.$$

*Proof.* Rescaling to $[-1,1]$, expand $f(x) = \sum_{k=0}^\infty a_k T_k(x)$. By Cauchy's formula on $|w|=\rho$, $|a_k| \le 2 M_{\mathrm{ell}} \rho^{-k}$ ($k \ge 1$). Since $Q_N$ integrates polynomials of degree $\le 2N-1$ exactly and annihilates all odd $T_k$ by symmetry, only even $k = 2N + 2r$ ($r \ge 0$) remain. Positivity of Gauss–Legendre weights ($\sum w_j = 2$) gives $|Q_N(T_k)| \le 2$ and $|\int_{-1}^1 T_k\,dx| = 2/(k^2 - 1)$, so summing over $r \ge 0$ yields the stated bound. $\square$

To apply this theorem to the holomorphic extension $S_M^{\mathrm{hol}}(z) = \sum_{m=-M}^M F_m^{\mathrm{hol}}(z)$ (formed using the Schwarz-reflected companion branch $g^\#(z) = \overline{g(\bar{z})}$, where $i \mapsto -i$, $\kappa_j^2 \mapsto \overline{\kappa_j^2}$, and $\tilde{\lambda}_j(z) = \sqrt{z^2 - \overline{\kappa_j^2}}$), `run.py` certifies four conditions on every panel:

1. **Branch-point exclusion (`mpmath.iv`):** All 12 branch points $\pm\sqrt{\alpha_j \pm i\beta_j}$ satisfy $((x - m_0)/a_{\mathrm{ell}})^2 + (y/b_{\mathrm{ell}})^2 > 1$, so $\lambda_j(z), \tilde{\lambda}_j(z)$ extend holomorphically to the simply connected interior of $E_\rho$.
2. **Harmonic Minimum Principle:** On a disk cover of the upper half-ellipse $\partial E_\rho^+$ (radii rigorously certified in `mpmath.iv`; lower half follows by conjugate symmetry $S_M^{\mathrm{hol}}(\bar{z}) = \overline{S_M^{\mathrm{hol}}(z)}$), every disk satisfies $\operatorname{Re}\lambda_j(z) > 0$ and $\operatorname{Re}\tilde{\lambda}_j(z) > 0$. By the minimum principle for harmonic functions, $\operatorname{Re}\lambda_j, \operatorname{Re}\tilde{\lambda}_j > 0$ throughout $E_\rho$, ensuring holomorphy of $I_m, K_m$ everywhere inside $E_\rho$.
3. **Zero-pole exclusion (Argument Principle):** Using vectorized IEEE-754 outward-rounded degree-2 complex Taylor models (`TM2V`, built exclusively from IEEE-754 `+,-,*,/,sqrt` with strict outward expansion $\varepsilon = 2^{-51}$, $\eta = 2^{-1020}$ and pure Taylor transcendentals—zero `libm` calls—plus zero-rotation scaled recurrences $\hat{I}_n = (2/z)^n I_n$, $\hat{K}_n = (z/2)^n K_n$ and exact unimodular preconditioning preserving $\det \mathbf{G}_m^{\mathrm{hol}}$ identically), `run.py` certifies on every disk that $\operatorname{Re}(\det \mathbf{G}_m^{\mathrm{hol}}(z)/\det \mathbf{G}_m^{\mathrm{hol}}(z_0)) > 0$ and chains the exact argument change along $\partial E_\rho^+$. By conjugate symmetry and positivity of $\det \mathbf{G}_m^{\mathrm{hol}}$ on $\mathbb{R}$, the total winding number $W_m = \frac{1}{\pi}\Delta_{\partial E_\rho^+}\arg\det\mathbf{G}_m^{\mathrm{hol}} \in \mathbb{Z}_{\ge 0}$ is certified to lie strictly inside $(-0.9, 0.9)$ (in fact $|W_m| \le 2.3\times 10^{-3}$ across all 10 panels and all 81 modes), proving $W_m = 0$ (zero poles inside $E_\rho$).
4. **Upper bound $M_{\mathrm{ell}}$:** Summing $|F_m^{\mathrm{hol}}|$ across all $2M+1$ modes on the disk cover bounds $|S_M^{\mathrm{hol}}| \le M_{\mathrm{ell}}$, yielding total certified quadrature error $\varepsilon_{\mathrm{quad}}/(2\pi^2) \le 4.724\times 10^{-12}$.

### 2.3 Stage 4: Non-Asymptotic Analytic Infinite-Tail Proof

We prove explicit non-asymptotic upper bounds on $F_m(q)$ across three disjoint tail regions covering all $(m, q) \notin [-M, M] \times [0, Q]$:
- **Region A:** $|m| \le M$, $q \ge Q = 48$;
- **Region B:** $|m| \ge M+1 = 41$, $q \ge q_0 = 2$;
- **Region C:** $|m| \ge M+1 = 41$, $0 \le q \le 2$.

**Lemma 1 (Complex Bessel Growth, Decay, and Logarithmic Derivatives for $q^2 > \alpha$).**
Let $f(r)$ solve $(r f')' = (\lambda^2 r + n^2/r)f$ with $\lambda^2 = \mu^2 - i\beta$ ($\mu = \sqrt{q^2 - \alpha} > 0$, $\beta > 0$) and set $y(r) = |f(r)|$. Then $y'' + \frac{1}{r}y' \ge (\mu^2 + n^2/r^2)y$ (since $|f'|^2|f|^2 - (\operatorname{Re}(f^* f'))^2 = (\operatorname{Im}(f^* f'))^2 \ge 0$). Comparing the Wronskian $W = r(y' h - y h')$ against $h(r) = I_n(\mu r)$ (where $W(0^+) = 0, W' \ge 0$) and against $h(r) = K_n(\mu r)$ (where $W(\infty) = 0, W' \ge 0$) proves that for all $0 < r_1 < r_2$ and $n \ge 0$:

$$\frac{|I_n(\lambda r_1)|}{|I_n(\lambda r_2)|} \le \frac{I_n(\mu r_1)}{I_n(\mu r_2)}, \qquad \frac{|K_n(\lambda r_2)|}{|K_n(\lambda r_1)|} \le \frac{K_n(\mu r_2)}{K_n(\mu r_1)}.$$

For the real log-derivatives $u(x) = x I_n'(x)/I_n(x)$ and $v(x) = -x K_n'(x)/K_n(x)$, the Riccati ODEs $x u' + u^2 = x^2 + n^2$ and $-x v' + v^2 = x^2 + n^2$ yield $u(x) \ge \max(n, \sqrt{x^2 + n^2} - 1)$ and $v(x) > \sqrt{x^2 + n^2}$, giving

$$\frac{|I_n(\lambda r_1)|}{|I_n(\lambda r_2)|} \le \frac{r_2}{r_1}\exp\!\left(-\int_{r_1}^{r_2}\sqrt{\mu^2 + \frac{n^2}{s^2}}\,ds\right), \qquad \frac{|K_n(\lambda r_2)|}{|K_n(\lambda r_1)|} \le \exp\!\left(-\int_{r_1}^{r_2}\sqrt{\mu^2 + \frac{n^2}{s^2}}\,ds\right),$$

and $\operatorname{Re} p_n(\lambda r) \ge \max(n, S-1)$, $\operatorname{Re} q_n(\lambda r) > S$ with $S = \sqrt{\mu^2 r^2 + n^2}$. From the Lommel identity $\operatorname{Im}(r f^* f') = -\beta \int_0^r |f(s)|^2 s\,ds$ (for $I_n$) and $+\beta\int_r^\infty |g(s)|^2 s\,ds$ (for $K_n$), together with the energy identity $\frac{d}{dr}(r^2|f'|^2 - (\mu^2 r^2 + n^2)|f|^2) = -2\mu^2 r|f|^2 + 2\beta^2 r\int_0^r |f|^2 s\,ds$ (for $I_n$) and the Schrödinger energy identity for $h = \sqrt{r}K_n(\lambda r)$ integrated on $[r, \infty)$, we obtain the explicit bounds

$$-\beta J_{\sup}(r) \le \operatorname{Im} p_n(\lambda r) < 0, \qquad |p_n(\lambda r)| \le \sqrt{S^2 + 2\beta^2 J_{\sup}(r)^2},$$

$$-\beta\left(\frac{r}{2\mu} + \frac{1}{4\mu^2}\right) \le \operatorname{Im} q_n(\lambda r) < 0, \qquad \left|q_n(\lambda r) - \frac{1}{2}\right| \le \sqrt{S^2 + \frac{\delta_{n,0}}{4} + \frac{\beta^2 r^2}{2\mu^2}\left(1 + \frac{\delta_{n,0}}{\mu r}\right)},$$

where $J_{\sup}(r) = \min\!\big(\frac{r^2}{2n+2},\, \frac{r}{\mu} + \frac{2}{\mu^2 e^2}\big)$.

**Lemma 2 (Low-$q$, Large-$n$ Contour Bounds for Region C: $0 \le q \le 2$, $n \ge M+1$).**
The convergent series of $I_n(z)$ gives $I_n(z) = \frac{(z/2)^n}{n!}(1 + \epsilon_n^I)$ with $|\epsilon_n^I| \le \exp(|z|^2/(4(n+1))) - 1$. For $K_n(z) = \frac{1}{2}(2/z)^n \int_0^\infty t^{n-1}e^{-t}\exp(-z^2/(4t))\,dt$, we deform $[0, t_0]$ ($t_0 = |z|^2/2$) onto the ray $t = s e^{i\theta}$ ($0 \le s \le t_0$) followed by the circular arc $|t| = t_0$ from $\theta$ to $0$, choosing $\theta = -5\pi/12$. `run.py` explicitly verifies in `mpmath.iv` that $\cos\theta > 0$ and $\operatorname{Re}(\lambda_j^2 e^{-i\theta}) > 0$ for all $q \in [0, 2]$ and $j \in \{1, 2, 3\}$. Thus $|\exp(-z^2/(4t))| \le 1$ on the ray and $|z^2/(4t)| \le 1/2$ on $[t_0, \infty)$, yielding $K_n(z) = \frac{(n-1)!}{2}(2/z)^n(1 + \epsilon_n^K)$ with

$$|\epsilon_n^K| \le \frac{2(e^{1/2}-1)|z|^2}{4(n-1)} + \frac{(|z|^2/2)^n}{(n-1)!}\left(\frac{2}{n} + \frac{\pi}{2}e^{1/2}\right).$$

**Lemma 3 (Layer-Interface Transfer Conditioning).**
Writing growing/decaying mode vectors $\mathbf{u}_j^+(r) = (A_j I_m(\lambda_j r), C_j I_m(\lambda_j r))^T$ and $\mathbf{u}_j^-(r) = (B_j K_m(\lambda_j r), D_j K_m(\lambda_j r))^T$, the $4\times 4$ interface transfer across $r = a$ splits into $2\times 2$ blocks $(\mathbf{T}, \mathbf{R}, \mathbf{S}, \mathbf{Q})$ expressed purely in terms of $p_j/S$, $q_j/S$, $\eta = \lambda_{j+1}^2/\lambda_j^2 = 1 + (\kappa_j^2 - \kappa_{j+1}^2)/(q^2 - \kappa_j^2)$, $\zeta = \kappa_j^2/\kappa_{j+1}^2$, and $t = m/S$. Crucially, the leading transmission block $\mathbf{T}_0$ has the exact cancellation-free determinant identity

$$\det(\mathbf{T}_0) = t^2\left(\frac{1+\zeta}{2}\eta\right) + (1 - t^2)\frac{(1+\zeta\eta)(1+\eta)}{4}.$$

Covering the compactified parameter domain $(q, t)$ in `mpmath.iv` certifies uniform bounds $\sigma_{\min}(\mathbf{T}_{1\to 2}) \ge 0.25$, $\sigma_{\min}(\mathbf{T}_{2\to 3}) \ge 0.29$, and $O(1)$ bounds on $\|\mathbf{R}\|, \|\mathbf{S}\|, \|\mathbf{Q}\|$ across all three infinite tail regions in $0.34\,\mathrm{s}$.

**Lemma 4 (Outer-Layer Electric Field Coercivity).**
In Layer 3 ($r \in [r_*, 1]$ with $r_* = 9/10$), writing $\mathbf{e}(r) = \mathbf{A}_+(r)\mathbf{u}_3^+(r) + \mathbf{A}_-(r)\mathbf{u}_3^-(r)$, the $2\times 2$ Gram matrix $\mathbf{A}_+^\dagger \mathbf{A}_+$ satisfies

$$\det(\mathbf{A}_+^\dagger \mathbf{A}_+) = \frac{|p_3|^2 + m^2}{|\lambda_3|^4 r^2} + \frac{q^2}{|\lambda_3|^8 r^4}\big((|p_3|^2 + m^2)^2 - 4 m^2(\operatorname{Re}p_3)^2\big) \ge \frac{|p_3|^2 + m^2}{|\lambda_3|^4 r^2},$$

so $\sigma_{\min}^2(\mathbf{A}_+(r)) \ge \det/\operatorname{tr} \ge \big(\frac{|\lambda_3|^4 r^2}{|p_3|^2 + m^2} + 1 + q^2\big)^{-1} > 0$ uniformly with zero TE–TM cancellation. Combining Lemmas 1–4 bounds the numerator at $\tilde{r}_0$ against the Layer-3 dissipation integral $\int_{r_*}^1 |\mathbf{e}|^2 r\,dr$, capturing the full exponential decay $e^{-2(1-\tilde{r}_0)\sqrt{q^2-\alpha_3}}$ (Region A), $\tilde{r}_0^{2 c_2 n} e^{-2 c_1(1-\tilde{r}_0)\mu_3}$ with $(c_1, c_2) = (1/4, \sqrt{15}/4)$ (Region B), and $\tilde{r}_0^{2n} = (8/15)^{2n}$ (Region C). Exact closed-form integration of $\int q^k e^{-cq} dq$ and summation of $\sum n^k r^n$ in `mpmath.iv` proves:

$$\mathcal{T}_A \le 1.340\times 10^{-11}, \qquad \mathcal{T}_B \le 2.328\times 10^{-12}, \qquad \mathcal{T}_C \le 1.269\times 10^{-15}, \qquad \mathcal{T}_{\mathrm{total}} \le 1.573\times 10^{-11}.$$

---

## 3. Error Budget Summary

| Component | Bound in $\Upsilon^2(r_0)$ | Contribution to $\Upsilon(r_0)$ width |
|---|---|---|
| Real GL quadrature interval width ($284$ nodes, `iv.dps=38`) | $< 2\times 10^{-16}$ | $< 4\times 10^{-17}$ |
| Bernstein-ellipse quadrature error (10 panels, `TM2V`) | $\pm 4.724\times 10^{-12}$ | $\pm 9.10\times 10^{-13}$ |
| Infinite tail $\mathcal{T}_A$ ($|m|\le 40, q \ge 48$) | $[0,\; 1.340\times 10^{-11}]$ | $+2.58\times 10^{-12}$ |
| Infinite tail $\mathcal{T}_B$ ($|m|\ge 41, q \ge 2$) | $[0,\; 2.328\times 10^{-12}]$ | $+4.48\times 10^{-13}$ |
| Infinite tail $\mathcal{T}_C$ ($|m|\ge 41, 0 \le q \le 2$) | $[0,\; 1.269\times 10^{-15}]$ | $+2.44\times 10^{-16}$ |
| **Total certified enclosure (`run.py`)** | $[6.74432637943662,\; 6.74432637946180]$ | $[2.596984093027,\; 2.596984093033]$ |

An independent uncertified `mpmath` evaluation (`mp.besseli`/`mp.besselk`, 30-digit precision) gives $\Upsilon(r_0) = 2.5969840930276$, lying cleanly inside the certified interval.

---

## 4. Physical Interpretation for 3 T and 7 T Knee MRI Coil Design

| Configuration ($R_3 = 60\,\mathrm{mm}$, $r_0 = 32\,\mathrm{mm}$) | $\Upsilon^2(r_0)$ | $\Upsilon(r_0)$ | $m>0$ share | $|m|\le 1$ (Birdcage) | $|m|\le 4$ (8-ch) | $|m|\le 8$ (16-ch) |
|---|---|---|---|---|---|---|
| **3 T Layered Knee (this certified benchmark)** | **6.744326** | **2.596984** | 92.85% | 51.5% | 92.9% | 99.8% |
| 3 T Uniform Muscle ($\varepsilon_r=64, \sigma=0.72$) | 6.699288 | 2.588298 | 92.09% | 51.2% | 92.9% | 99.8% |
| 7 T Layered Knee ($298\,\mathrm{MHz}$, $\varepsilon_r=(20,45,58)$) | 9.849817 | 3.138442 | 90.88% | 54.5% | 93.8% | 99.8% |
| 7 T Uniform Muscle ($298\,\mathrm{MHz}$, $\varepsilon_r=58, \sigma=0.77$) | 10.399675 | 3.224853 | 84.12% | 56.9% | 94.1% | 99.8% |

Three practical implications for musculoskeletal MRI receive coil engineering follow directly:

1. **Azimuthal array count at cartilage depth:** Because $r_0 = 32\,\mathrm{mm}$ sits $28\,\mathrm{mm}$ beneath the skin surface, a quadrature volume birdcage coil ($|m| \le 1$) is intrinsically limited to $51.5\%$ of the electrodynamic SNR ceiling. Moving to an 8-channel circumferential array ($|m|\le 4$) unlocks $92.9\%$ of uISNR, and a 16-channel circumferential array ($|m|\le 8$) captures $99.8\%$ of the theoretical ceiling at cartilage depth (remaining hardware gains come from reducing coil resistance, optimizing axial $z$-coverage, and lowering parallel-imaging $g$-factors).
2. **Co-rotating polarization dominance:** $92.85\%$ of $\Upsilon^2$ originates in co-rotating azimuthal modes ($m > 0$) whose transverse magnetic field rotates in the same sense as nuclear Larmor precession ($B_1^-$).
3. **Field-strength sign reversal of anatomical layering:** At clinical 3 T ($128\,\mathrm{MHz}$), the low-conductivity bone core reduces sample ohmic losses and raises uISNR slightly above the uniform-muscle approximation ($+0.34\%$). At ultra-high-field 7 T ($298\,\mathrm{MHz}$), however, constructive RF wave focusing in high-permittivity muscle dominates; replacing the core with low-permittivity bone suppresses dielectric focusing and drops the true layered uISNR $2.68\%$ below the uniform-cylinder estimate ($-5.3\%$ in $\Upsilon^2$).

---

## 5. Reproduction and Verification

```bash
OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1 \
  python3 -I run.py > output.txt
python3 -I tools/physics_claim.py claim.json output.txt
```

## References

- O. Ocali and E. Atalar, *Ultimate intrinsic signal-to-noise ratio in MRI*, Magn. Reson. Med. **39**(3), 462–473 (1998), https://doi.org/10.1002/mrm.1910390317
- F. Wiesinger, P. Boesiger, and K. P. Pruessmann, *Electrodynamics and ultimate SNR in parallel MR imaging*, Magn. Reson. Med. **52**(2), 376–390 (2004), https://doi.org/10.1002/mrm.20183
- R. Lattanzi et al., *Performance evaluation of a 32-element head array with respect to the ultimate intrinsic SNR*, NMR Biomed. **23**(2), 142–151 (2010), https://doi.org/10.1002/nbm.1435
- R. Lattanzi and D. K. Sodickson, *Ideal current patterns yielding optimal signal-to-noise ratio and specific absorption rate in magnetic resonance imaging*, Magn. Reson. Med. **68**(1), 286–304 (2012), https://doi.org/10.1002/mrm.23198
- B. Guerin et al., *The ultimate signal-to-noise ratio in realistic body models*, Magn. Reson. Med. **78**(5), 1969–1980 (2017), https://doi.org/10.1002/mrm.26564
- H.-H. Lee, D. K. Sodickson, and R. Lattanzi, *An analytic expression for the ultimate intrinsic SNR in a uniform sphere*, Magn. Reson. Med. **80**(5), 2256–2266 (2018), https://doi.org/10.1002/mrm.27207
- M. V. Vaidya et al., *Disentangling the effects of high permittivity materials on signal optimization and sample noise reduction via ideal current patterns*, Magn. Reson. Med. **81**(4), 2746–2758 (2019), https://doi.org/10.1002/mrm.27599
- S. Gabriel, R. W. Lau, and C. Gabriel, *The dielectric properties of biological tissues: III. Parametric models for the dielectric spectrum of tissues*, Phys. Med. Biol. **41**(11), 2271–2293 (1996), https://doi.org/10.1088/0031-9155/41/11/003
