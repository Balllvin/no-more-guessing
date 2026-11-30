# Certified Enclosure for the 3D Coulomb Lieb–Oxford Constant $c_{\mathrm{LO}}$

## 1. Certified Result

`run.py` proves and machine-certifies the rigorous enclosure
$$1.44423075152697 \le c_{\mathrm{LO}} \le 1.536500110618$$
for the optimal constant $c_{\mathrm{LO}}$ in the three-dimensional Coulomb indirect energy inequality
$$E_{\mathrm{ind}}[\rho] \ge -c_{\mathrm{LO}} \int_{\mathbb{R}^3} \rho(x)^{4/3}\,dx.$$

Comparison with prior bounds in the literature:

| Bound | Type | Reference |
| --- | --- | --- |
| $c_{\mathrm{LO}} \le 8.52$ | Proved | Lieb (1979) |
| $c_{\mathrm{LO}} \le 1.68$ | Proved | Lieb–Oxford, *Int. J. Quantum Chem.* 19 (1980) 427 |
| $c_{\mathrm{LO}} \le 1.64$ | Numerical | Chan–Handy, *Phys. Rev. A* 59 (1999) 3075 |
| $c_{\mathrm{LO}} \le 1.5765$ | Numerical (discretized, unproved tail) | Lewin–Lieb–Seiringer, *Lett. Math. Phys.* 112 (2022) 92 |
| $c_{\mathrm{LO}} \le 1.5342$ | Computer-assisted (588 CPU-h) | Ye Li, *Phys. Rev. A* (2026) |
| $c_{\mathrm{LO}} \ge -\zeta_{\mathrm{BCC}}(1) \approx 1.44423$ | Proved | Lewin–Lieb–Seiringer (2018, 2019); Cotar–Petrache (2019) |
| **$1.44423075152697 \le c_{\mathrm{LO}} \le 1.536500110618$** | **Machine-certified (~100 s, 1 CPU)** | **This contribution** |

Both endpoints are certified from scratch by `run.py` in ~100 seconds on a single CPU core with zero unproved tail assumptions and zero floating-point trust.

---

## 2. Mathematical Proof of the Upper Bound

### 2.1. Multi-Channel Signed-$\nu$ Lieb–Oxford Inequality

Let $D(\alpha, \beta) := \frac{1}{2} \iint_{\mathbb{R}^3 \times \mathbb{R}^3} |x - y|^{-1}\,d\alpha(x)\,d\beta(y)$ denote the Coulomb bilinear form. Fix radii $0 = r_0 < r_1 < \dots < r_{K-1}$ and let $\sigma_r$ be the uniform probability measure on the sphere of radius $r > 0$ centered at the origin, with $\sigma_0 := \delta_0$.

**Theorem 1.** *Let $\mu = \sum_{j=1}^{K-1} \mu_j \sigma_{r_j}$ be a non-negative radial probability measure ($\mu_j \ge 0$, $\sum_{j=1}^{K-1} \mu_j = 1$), let $\nu = \sum_{j=0}^{K-1} \nu_j \sigma_{r_j}$ be a radial signed measure with unit total mass ($\sum_{j=0}^{K-1} \nu_j = 1$), and let $\omega^{(c)} = \sum_{j=0}^{K-1} \omega^{(c)}_j \sigma_{r_j}$ ($c = 1, \dots, m$) be radial signed measures with zero total mass ($\sum_{j=0}^{K-1} \omega^{(c)}_j = 0$). Define the symmetric $K \times K$ matrix*
$$C_{pq} := \mu_p \nu_q + \nu_p \mu_q - \nu_p \nu_q - \sum_{c=1}^{m} \omega^{(c)}_p \omega^{(c)}_q,$$
*the sphere-sphere interaction kernel ($x, y \ge 0$)*
$$K(x, y) := 1 - 2D(\sigma_{0, x}, \sigma_{e_1, y}) = \begin{cases} 0, & x + y \le 1, \\ 1 - \dfrac{1}{\max(x, y)}, & |x - y| \ge 1, \\ \dfrac{(x + y - 1)^2}{4xy}, & |x - y| < 1 < x + y, \end{cases}$$
*where $e_1 = (1, 0, 0)$ and $\sigma_{v, r}$ is $\sigma_r$ translated to $v$, and set*
$$\widetilde{W}(u, v) := \sum_{p, q = 0}^{K-1} C_{pq}\, K(r_p u, r_q v), \qquad \widetilde{\Psi}(a, b) := a^3 b^3 \widetilde{W}\!\left(\frac{1}{a}, \frac{1}{b}\right) \quad (a, b > 0),$$
*extended continuously by $\widetilde{\Psi}(a, 0) = \widetilde{\Psi}(0, b) = 0$. If $f \in C^0([0, \infty), [0, \infty))$ satisfies*
$$\widetilde{\Psi}(a, b) \le f(a) + f(b) \qquad \text{for all } a, b \ge 0,$$
*and $I_{\mathrm{cert}} := \int_{\mathbb{R}^3} |z|^{-7} f(|z|)\,dz < \infty$, then*
$$c_{\mathrm{LO}} \le \frac{3}{2}\Big(2\, I_{\mathrm{cert}}\, D(\mu, \mu)^2\Big)^{1/3}, \qquad D(\mu, \mu) = \frac{1}{2} \sum_{p, q = 1}^{K-1} \frac{\mu_p \mu_q}{\max(r_p, r_q)}.$$

*Proof.* Let $\rho \ge 0$ satisfy $\int_{\mathbb{R}^3} \rho = N \in \mathbb{N}$, $\rho \in L^{4/3}(\mathbb{R}^3)$, and $D(\rho, \rho) < \infty$. For any measure $\tau$, write $\tau_x(y) := \rho(x)\tau(\rho(x)^{1/3}(y - x))$.

1. **Newton smearing.** Since $\mu \ge 0$, $\int \mu = 1$, and $D(\mu, \mu) < \infty$, Newton's shell theorem yields for all $x_1, \dots, x_N \in \mathbb{R}^3$:
   $$\sum_{1 \le j < k \le N} \frac{1}{|x_j - x_k|} \ge 2 \sum_{1 \le j < k \le N} D(\mu_{x_j}, \mu_{x_k}) = D(F, F) - D(\mu, \mu)\sum_{j=1}^N \rho(x_j)^{1/3},$$
   where $F := \sum_{j=1}^N \mu_{x_j}$.

2. **Onsager positivity for signed $\nu$ and zero-mass channels.** Define the signed measures
   $$\eta_0(y) := \int_{\mathbb{R}^3} \rho(x)\nu_x(y)\,dx, \qquad \eta_c(y) := \int_{\mathbb{R}^3} \rho(x)\omega^{(c)}_x(y)\,dx \quad (c = 1, \dots, m).$$
   For each $j \in \{0, \dots, K-1\}$, $(\sigma_{r_j})_x$ is a radial probability measure centered at $x$, so $2D((\sigma_{r_j})_x, (\sigma_{r_k})_y) \le |x - y|^{-1}$ by Newton's theorem (with equality when $j = k = 0$). Hence
   $$D(|\eta_0|, |\eta_0|) \le \left(\sum_{j=0}^{K-1} |\nu_j|\right)^2 D(\rho, \rho) < \infty, \qquad D(|\eta_c|, |\eta_c|) \le \left(\sum_{j=0}^{K-1} |\omega^{(c)}_j|\right)^2 D(\rho, \rho) < \infty.$$
   Because $\widehat{|x|^{-1}}(k) = 4\pi/|k|^2 > 0$, the Coulomb form $D(g, g) = 2\pi \int_{\mathbb{R}^3} |\hat{g}(k)|^2 |k|^{-2}\,dk \ge 0$ is positive semi-definite on all finite-Coulomb-energy real signed measures. Therefore $D(F - \eta_0, F - \eta_0) \ge 0$ and $D(\eta_c, \eta_c) \ge 0$ ($c = 1, \dots, m$), giving
   $$D(F, F) \ge 2D(F, \eta_0) - D(\eta_0, \eta_0) - \sum_{c=1}^{m} D(\eta_c, \eta_c).$$

3. **Reduction to $\widetilde{\Psi}$.** Integrating against any symmetric $N$-particle probability measure $\mathbb{P}$ with one-particle density $\rho$ and subtracting $D(\rho, \rho)$ yields
   $$E_{\mathrm{ind}}[\rho] \ge -\left[D(\rho, \rho) + D(\eta_0, \eta_0) - 2\int_{\mathbb{R}^3}\rho(x)D(\mu_x, \eta_0)\,dx + \sum_{c=1}^m D(\eta_c, \eta_c)\right] - D(\mu, \mu)\int_{\mathbb{R}^3}\rho^{4/3}.$$
   With $a = |x - y|\rho(x)^{1/3}$, $b = |x - y|\rho(y)^{1/3}$, $u = 1/a$, $v = 1/b$, scaling and radial symmetry give $2D(\tau_x, \tilde{\tau}_y) = |x - y|^{-1} \cdot 2D(\tau_{0, u}, \tilde{\tau}_{e_1, v})$, where $\tau_{v, s}$ denotes $\tau$ dilated by $s$ and centered at $v$. Substituting $2D(\sigma_{0, r_p u}, \sigma_{e_1, r_q v}) = 1 - K(r_p u, r_q v)$ and using $\sum \mu_p = 1$, $\sum \nu_p = 1$, $\sum \omega^{(c)}_p = 0$:
   $$1 + 2D(\nu_{0, u}, \nu_{e_1, v}) - 2D(\mu_{0, u}, \nu_{e_1, v}) - 2D(\nu_{0, u}, \mu_{e_1, v}) + \sum_{c=1}^m 2D(\omega^{(c)}_{0, u}, \omega^{(c)}_{e_1, v}) = \sum_{p, q = 0}^{K-1} C_{pq}\,K(r_p u, r_q v) = \widetilde{W}(u, v).$$
   Since $\rho(x)\rho(y)|x - y|^{-1} = a^3 b^3 |x - y|^{-7}$, the bracketed error term equals $\frac{1}{2}\iint |x - y|^{-7} \widetilde{\Psi}(a, b)\,dx\,dy$.

4. **Separable bound and scaling optimization.** Inserting $\widetilde{\Psi}(a, b) \le f(a) + f(b)$ and substituting $z = (y - x)\rho(x)^{1/3}$ gives
   $$E_{\mathrm{ind}}[\rho] \ge -\bigl(I_{\mathrm{cert}} + D(\mu, \mu)\bigr)\int_{\mathbb{R}^3}\rho(x)^{4/3}\,dx.$$
   Rescaling $(\mu, \nu, \omega^{(c)}) \mapsto (\mu_t, \nu_t, \omega^{(c)}_t)$ sends $D(\mu, \mu) \mapsto t D(\mu, \mu)$ and $I_{\mathrm{cert}} \mapsto t^{-2} I_{\mathrm{cert}}$; minimizing $t^{-2} I_{\mathrm{cert}} + t D(\mu, \mu)$ over $t > 0$ at $t^* = (2 I_{\mathrm{cert}} / D(\mu, \mu))^{1/3}$ yields the stated bound. $\square$

### 2.2. Exact Properties of the Sphere Kernel $K(x, y)$

Direct radial integration of the shell potential $V_{\sigma_x}(r) = \min(1/x, 1/r)$ over $\sigma_{e_1, y}$ verifies the piecewise formula for $K(x, y)$ in Theorem 1 (and its continuous extension $K(x, 0) = (1 - 1/x)_+$, $K(0, 0) = 0$). Differentiating piecewise shows that $K$ is globally $C^1$ on $(0, \infty)^2$ and monotone non-decreasing in both variables, with the exact global identity (for all $x > 0, y > 0$):
$$\partial_x K(x, y) = \max\!\left(0,\; \min\!\left(\frac{1}{x^2},\; \frac{1}{4y}\left(1 - \frac{(y - 1)^2}{x^2}\right)\right)\right) \ge 0,$$
and $\partial_y K(x, y) = \partial_x K(y, x) \ge 0$. For $y = 0$, $\partial_x K(x, 0) = 0$ on $(0, 1)$, $\partial_x K(x, 0) = 1/x^2$ on $(1, \infty)$, and its Clarke subdifferential at $x = 1$ is $[0, 1]$.

---

## 3. Projective Compactification and Zero-Tail Verification

Our certificate specifies $K = 40$ exact rational radii $0 = r_0 < r_1 < \dots < r_{39}$ (with $r_1 = 0.01031$, $r_{39} = 5.99993$), exact rational weights $\mu, \nu, \omega^{(1)}, \dots, \omega^{(8)}$ (denominator $10^5$), and an explicit continuous function $f: [0, \infty) \to [0, \infty)$ defined piecewise by
$$f(a) = \begin{cases} a^6 p(a), & a \in [0, 1], \\ a^3 h(1/a), & a \in [1, \infty), \end{cases}$$
where $p: [0, 1] \to [0, \infty)$ and $h: [0, 1] \to [0, \infty)$ are continuous piecewise-linear functions on uniform grids of $N_1 = 320$ and $N_2 = 320$ subintervals with exact rational knot values (denominator $10^6$) satisfying $p(1) = h(1)$.

Substituting $u = 1/a$ on $[1, \infty)$ gives the exact rational formula
$$\frac{I_{\mathrm{cert}}}{4\pi} = \int_0^1 \frac{f(a)}{a^5}\,da + \int_1^\infty \frac{f(a)}{a^5}\,da = \int_0^1 a\,p(a)\,da + \int_0^1 h(u)\,du \in \mathbb{Q}.$$
Because $\widetilde{\Psi}(a, b) = \widetilde{\Psi}(b, a)$ and $\widetilde{\Psi}(a, 0) = 0 \le f(a) + f(0)$, proving $\widetilde{\Psi}(a, b) \le f(a) + f(b)$ for all $(a, b) \in [0, \infty)^2$ reduces with zero unbounded tails to five compact regions covering $\{0 < b \le a < \infty\}$:

1. **Region A0 ($0 < b \le a \le a_{\mathrm{cut}} = 1/200000$): exact analytic proof.**
   Since $a_{\mathrm{cut}} < r_1 = \min_{p \ge 1} r_p$, every pair $(p, q) \neq (0, 0)$ satisfies $\max(r_p/a, r_q/b) \ge r_1 / a_{\mathrm{cut}} > 1$. By monotonicity of $K$,
   $$1 - \frac{a_{\mathrm{cut}}}{r_1} \le K\!\left(\frac{r_p}{a}, \frac{r_q}{b}\right) \le 1 \qquad \forall\, (p, q) \neq (0, 0),$$
   while $K(0, 0) = 0$. Splitting $C_{pq} = C^+_{pq} - C^-_{pq}$ and using $\sum_{p,q} C_{pq} = 1$,
   $$\widetilde{W}\!\left(\frac{1}{a}, \frac{1}{b}\right) \le \sum_{(p,q)\neq(0,0)} C^+_{pq} - \left(1 - \frac{a_{\mathrm{cut}}}{r_1}\right)\sum_{(p,q)\neq(0,0)} C^-_{pq} = (1 - C_{00}) + \frac{a_{\mathrm{cut}}}{r_1}\sum_{(p,q)\neq(0,0)} C^-_{pq} =: W_{A0}.$$
   Writing $b = ta$ with $t \in (0, 1]$ and using $2 t^3 \le 1 + t^6$, the inequality $t^3 \widetilde{W}(1/a, 1/(ta)) \le p(a) + t^6 p(ta)$ follows on all of Region A0 from the single exact rational inequality $W_{A0} \le 2 \min_{s \in [0, a_{\mathrm{cut}}]} p(s)$, verified in `fractions.Fraction`.

2. **Region A1 ($a_{\mathrm{cut}} \le a \le 1$, $t = b/a \in [0, 1]$):**
   Verify $G_A(a, t) := t^3 \widetilde{W}(1/a, 1/(ta)) - p(a) - t^6 p(ta) \le 0$ on $[a_{\mathrm{cut,lo}}, 1] \times [0, 1]$, where $a_{\mathrm{cut,lo}} \le a_{\mathrm{cut}}$ is the downward-rounded float64 endpoint of $a_{\mathrm{cut}}$ so $(0, a_{\mathrm{cut}}] \cup [a_{\mathrm{cut,lo}}, 1] = (0, 1]$ overlaps cleanly.

3. **Region B0 ($1 \le b \le a$, $r_{K-1}(1/a + 1/b) \le 1$):**
   For all $p, q$, $r_p/a + r_q/b \le r_{K-1}(1/a + 1/b) \le 1$, so $K(r_p/a, r_q/b) = 0$ identically, hence $\widetilde{\Psi}(a, b) = 0 \le f(a) + f(b)$.

4. **Region B1 ($0 \le v \le u \le 1$, $r_{K-1}(u + v) \ge 1$ with $u = 1/a, v = 1/b$):**
   Verify $G_B(u, v) := \widetilde{W}(u, v) - v^3 h(u) - u^3 h(v) \le 0$.

5. **Region C ($a \ge 1, b \in [0, 1]$, with $u = 1/a \in [0, 1]$):**
   Verify $G_C(u, b) := b^3 \widetilde{W}(u, 1/b) - h(u) - u^3 b^6 p(b) \le 0$ on $[0, 1]^2$.

### 3.1. Outward-Rounded Interval Arithmetic and Baumann Centered Form

- **Exact rational verification:** All measure constraints ($\mu \ge 0$, $\mu_0 = 0$, $\sum \mu = 1$, $\sum \nu = 1$, $\sum \omega^{(c)} = 0$), strict ordering of $r$, continuity $p(1) = h(1)$, $D(\mu, \mu)$, $I_{\mathrm{cert}}/(4\pi)$, and Region A0 are checked in exact Python `fractions.Fraction` arithmetic.
- **IEEE-754 1-ulp outward rounding:** Every rational constant $q$ is enclosed in float64 `[lo, hi]` with `Fraction(lo) <= q <= Fraction(hi)` (`frac_to_iv`). Every elementary binary64 operation ($+, -, \times, /$) is rounded strictly outward by 1 ulp via `np.nextafter(..., ±np.inf)`. Sums over $(p, q)$ use explicit pairwise tree summation (`tree_sum_lo/hi`) with `np.nextafter` at every node (no reliance on BLAS summation order). Every box evaluation asserts `not np.any(np.isnan(...))`.
- **0th-order monotonicity + 1st-order Baumann centered form:** Each box $[x_0, x_1] \times [y_0, y_1]$ is first tested by exact monotonicity of $K$ ($\widetilde{W} \le \widetilde{W}^+(u_1, v_1) - \widetilde{W}^-(u_0, v_0)$). Boxes not eliminated are tested using rigorous interval enclosures of the Clarke generalized gradients $[\underline{g}_x, \overline{g}_x]$ and $[\underline{g}_y, \overline{g}_y]$ (using the global identity for $\partial_x K$ and bin-slope intervals of $p, h$). Choosing the Baumann anchor point $(x^*, y^*) \in [x_0, x_1] \times [y_0, y_1]$ gives the rigorous upper bound
  $$\max_{[x_0, x_1]\times[y_0, y_1]} G \le G(x^*, y^*) + \max\!\big((x_1 - x^*)\overline{g}_x, (x^* - x_0)(-\underline{g}_x), 0\big) + \max\!\big((y_1 - y^*)\overline{g}_y, (y^* - y_0)(-\underline{g}_y), 0\big),$$
  which converges quadratically $O(\delta^2)$ as boxes bisect. Adaptive 1-axis/2-axis splitting bisects at the exact float64 midpoint $m = \frac{1}{2}(x_0 + x_1) \in [x_0, x_1]$, preserving exact domain covering.
- **Final upper bound:** $I_{\mathrm{cert}}$ and $\frac{3}{2}(2 I_{\mathrm{cert}} D(\mu, \mu)^2)^{1/3}$ are evaluated in 50-digit outward-rounded `mpmath.iv` arithmetic and rounded strictly upward to `"1.536500110618"`.

---

## 4. Proof of the Lower Bound

By Lewin–Lieb–Seiringer (*J. Éc. polytech.* 5 (2018) 419), the local-density limit implies $c_{\mathrm{LO}} \ge -e_{\mathrm{UEG}}$, and by Cotar–Petrache (`arXiv:1707.07664`, 2019) and Lewin–Lieb–Seiringer (*Phys. Rev. B* 100 (2019) 035127), $-e_{\mathrm{UEG}} \ge -\zeta_{\mathrm{BCC}}(1)$, where $\zeta_{\mathrm{BCC}}(1)$ is the analytic continuation to $s = 1$ of $\frac{1}{2}\sum_{x \in \mathcal{L}_{\mathrm{BCC}} \setminus \{0\}} |x|^{-s}$ for the unit-covolume BCC lattice
$$\mathcal{L}_{\mathrm{BCC}} = \bigl\{2^{-2/3} m : m \in \mathbb{Z}^3,\; m_1 \equiv m_2 \equiv m_3 \pmod{2}\bigr\},$$
whose unit-covolume dual is the FCC lattice $\mathcal{L}^*_{\mathrm{BCC}} = \{2^{-1/3} h : h \in \mathbb{Z}^3,\; h_1 + h_2 + h_3 \text{ even}\}$.

By Jacobi's theta identity and the Ewald split at $\alpha = 1$,
$$\zeta_{\mathrm{BCC}}(1) = \frac{1}{2}\left[\sum_{x \in \mathcal{L}_{\mathrm{BCC}}\setminus\{0\}} \frac{\mathrm{erfc}(\sqrt{\pi}|x|)}{|x|} + \sum_{k \in \mathcal{L}^*_{\mathrm{BCC}}\setminus\{0\}} \frac{e^{-\pi|k|^2}}{\pi |k|^2} - 3\right].$$
Truncating both sums to $\|m\|_\infty \le M = 8$ and $\|h\|_\infty \le M = 8$, every omitted shell $\|m\|_\infty = k \ge M + 1$ contains at most $(2k + 1)^3 - (2k - 1)^3 = 24k^2 + 2 \le 26k^2$ lattice vectors, each with $|m|^2 \ge k^2$. Using $\mathrm{erfc}(t) \le e^{-t^2}$ ($t \ge 0$), the omitted positive real-space tail is bounded above by
$$T_{\mathrm{real}} \le \frac{26}{2^{-2/3}} \sum_{k = M+1}^{\infty} k\, e^{-\beta_1 k^2} \le \frac{26}{2^{-2/3}} \int_M^\infty t\, e^{-\beta_1 t^2}\,dt = \frac{13}{2^{-2/3}\beta_1} e^{-\beta_1 M^2} < 10^{-33}, \qquad \beta_1 = \pi 2^{-4/3},$$
and the omitted positive reciprocal-space tail is bounded above by
$$T_{\mathrm{recip}} \le \frac{26}{\beta_2}\sum_{k = M+1}^\infty e^{-\beta_2 k^2} \le \frac{26}{\beta_2}\frac{e^{-\beta_2 (M+1)^2}}{1 - e^{-\beta_2(M+1)}} < 10^{-68}, \qquad \beta_2 = \pi 2^{-2/3}.$$
Evaluating both finite sums (with outward-padded 65-digit `erfc` enclosures) and both tail enclosures in 50-digit `mpmath.iv` arithmetic certifies
$$-\zeta_{\mathrm{BCC}}(1) \in [1.4442307515269700636\dots,\; 1.4442307515269700637\dots],$$
which rounds strictly downward to `"1.44423075152697"`.

---

## 5. Verification & Reproduction

Run on a single CPU core in isolated Python mode:

```bash
OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1 python3 -I run.py
```

- **Dependencies:** Python 3.12 standard library, `numpy==2.2.6`, `mpmath==1.3.0`.
- **Single-core wall time:** ~100 s (Region A0 exact; Region B: 36,942 boxes, ~9.5 s; Region C: 102,832 boxes, ~33.7 s; Region A1: 187,190 boxes, ~56.8 s; Ewald lower bound: ~0.02 s).
- **Peak memory:** < 100 MB.
- **Output (`stdout`):** `{"interval": ["1.44423075152697", "1.536500110618"]}`.
