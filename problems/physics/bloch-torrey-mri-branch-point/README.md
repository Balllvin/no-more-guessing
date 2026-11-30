# Rigorous Certified Enclosure of the First Spectral Branch Point and Perturbation Convergence Radius of the 3D Spherical Bloch–Torrey Operator

## Main Result

Let $B_3 = \{x = (x_1, x_2, x_3) \in \mathbb{R}^3 : |x| < 1\}$ be the open unit ball in $\mathbb{R}^3$, and consider the non-Hermitian Neumann Bloch–Torrey operator on $L^2(B_3)$,
$$\mathcal{B}_g = -\Delta + i g x_3, \qquad \operatorname{Dom}(\mathcal{B}_g) = \left\{ u \in H^2(B_3) : \left.\frac{\partial u}{\partial r}\right|_{\partial B_3} = 0 \right\}, \qquad g \in \mathbb{C}.$$
Let $\lambda_0(g) = \sum_{n=1}^\infty c_{2n} g^{2n}$ be the analytic continuation from $g = 0$ of the simple ground-state eigenvalue $\lambda_0(0) = 0$ (which governs the long-time diffusion MRI signal decay $-\lim_{t\to\infty} t^{-1}\ln S(t; g) = \lambda_0(g)$ in an impermeable spherical pore), and let $R_c^{\mathrm{s}} > 0$ denote the exact radius of convergence of this perturbation/cumulant series.

**Theorem.** *The perturbation series $\lambda_0(g) = \sum_{n=1}^\infty c_{2n} g^{2n}$ has exact radius of convergence $R_c^{\mathrm{s}} = g_1^{\mathrm{s}}$, equal to the unique real square-root branch point $g_1^{\mathrm{s}} > 0$ (and symmetrically $-g_1^{\mathrm{s}}$) where the two lowest axisymmetric real eigenvalues of $\mathcal{B}_g$ coalesce into a complex-conjugate pair, and*
$$R_c^{\mathrm{s}} = g_1^{\mathrm{s}} \in [5.62262233,\ 5.62262245].$$

This enclosure has width $1.2 \times 10^{-7}$ (8 significant digits) and provides both the first rigorous proof of existence of the spherical branch point $g_1^{\mathrm{s}} \approx 5.622$ (numerically estimated by finite truncation in Grebenkov, *J. Phys. A* 57 (2024) 125201, arXiv:2312.04200) and the first proof that no closer complex singularity exists in $|g| < g_1^{\mathrm{s}}$.

All rigorous bounds in `run.py` are evaluated in outward-rounded interval arithmetic (`mpmath.iv`). Floating-point `numpy` linear algebra is used solely to generate untrusted numerical witnesses (approximate eigenvectors, inverses, and linear-system solutions) whose exact residuals and defects are verified in `mpmath.iv`.

---

## Proof Architecture

### 0. Symmetry Reduction to the Axisymmetric Sector $\mathcal{H}_0$

Because $\mathcal{B}_g$ commutes with rotations around the $x_3$-axis, $L^2(B_3) = \bigoplus_{m \in \mathbb{Z}} \mathcal{H}_m$ decomposes into orthogonal invariant subspaces of azimuthal order $m$. Since $x_3 = r \cos\theta$ is bounded ($\|x_3\|_{L^\infty(B_3)} = 1$) and $-\Delta_N$ has compact resolvent, $\{\mathcal{B}_g|_{\mathcal{H}_m}\}_{g \in \mathbb{C}}$ is a Kato holomorphic family of type (A) on each sector $\mathcal{H}_m$ separately. The constant ground state $u_{0,0} = (4\pi/3)^{-1/2}$ lies in $\mathcal{H}_0$, so $\lambda_0(g)$ and the macroscopic diffusion MRI signal $S(t; g) = |B_3|^{-1}\langle 1, e^{-t\mathcal{B}_g} 1\rangle$ are determined solely by $\mathcal{B}_g|_{\mathcal{H}_0}$; eigenvalues in $\mathcal{H}_m$ ($m \neq 0$) cannot interact or branch with $\lambda_0(g)$.

Furthermore, reflection $P: x_3 \mapsto -x_3$ and complex conjugation $C: u \mapsto \bar{u}$ satisfy
$$P \mathcal{B}_g P = \mathcal{B}_{-g}, \qquad (PC) \mathcal{B}_g (PC) = \mathcal{B}_{\bar{g}},$$
so the spectrum of $\mathcal{B}_g|_{\mathcal{H}_0}$ is invariant under $g \mapsto -g$ and satisfies $\sigma(\mathcal{B}_{\bar{g}}|_{\mathcal{H}_0}) = \overline{\sigma(\mathcal{B}_g|_{\mathcal{H}_0})}$.

---

### Pillar 1: Complete Certified Eigenbasis and Exact Matrix Elements

The complete orthonormal eigenbasis of $-\Delta_N|_{\mathcal{H}_0}$ is
$$u_{\ell, k}(r, \theta) = \sqrt{\frac{2\ell+1}{4\pi N_{\ell, k}}}\, \frac{j_\ell(\alpha_{\ell, k} r)}{j_\ell(\alpha_{\ell, k})}\, P_\ell(\cos\theta), \qquad -\Delta u_{\ell, k} = \mu_{\ell, k} u_{\ell, k}, \qquad \mu_{\ell, k} = \alpha_{\ell, k}^2,$$
where $0 \le \alpha_{\ell, 0} < \alpha_{\ell, 1} < \dots$ are all nonnegative zeros of $j_\ell'(x) = 0$ (with $\alpha_{0,0} = 0$, $u_{0,0} = (4\pi/3)^{-1/2}$).

#### 1.1 Completeness of Zeros in $[0, A_{\max}]$ ($A_{\max} = 74$)

Define $w_\ell(x) = x j_\ell(x)$ and $h_\ell(x) = x^2 j_\ell'(x) = x w_\ell'(x) - w_\ell(x)$. From the spherical Bessel ODE,
$$w_\ell''(x) + q_\ell(x) w_\ell(x) = 0, \qquad q_\ell(x) = 1 - \frac{\ell(\ell+1)}{x^2}, \qquad h_\ell'(x) = (\ell(\ell+1) - x^2) j_\ell(x) = -x q_\ell(x) w_\ell(x).$$

1. **Case $\ell = 0$:** $h_0(x) = x\cos x - \sin x$, $h_0'(x) = -x\sin x$. Thus $h_0(0) = 0$, $h_0(x) < 0$ on $(0, \pi]$, and $h_0$ is strictly monotone with opposite signs at the endpoints of every interval $(k\pi, (k+1)\pi)$ ($k \ge 1$), giving exactly one root per interval.
2. **Rayleigh quotient bound ($\ell \ge 1$):** If $x_0 > 0$ is a zero of $j_\ell$ or $j_\ell'$, then $v(r) = j_\ell(x_0 r)$ satisfies $-(r^2 v')' + \ell(\ell+1) v = x_0^2 r^2 v$ with $v(1) v'(1) = 0$. Integrating against $v$ on $[0, 1]$ gives
   $$x_0^2 \int_0^1 r^2 v(r)^2\,dr = \int_0^1 \big(r^2 v'(r)^2 + \ell(\ell+1) v(r)^2\big)\,dr > \ell(\ell+1) \int_0^1 r^2 v(r)^2\,dr,$$
   since $v \not\equiv 0$ and $r^2 < 1$ on $(0,1)$. Hence every positive zero of $j_\ell$ and $j_\ell'$ satisfies $x_0 > x_1(\ell) := \sqrt{\ell(\ell+1)}$, so no $\ell$ with $\ell(\ell+1) \ge A_{\max}^2$ contributes to $[0, A_{\max}]$, and $w_\ell(x_1) > 0$, $w_\ell'(x_1) > 0$.
3. **Sturm comparison on $[x_1, x_1 + \pi/2]$:** Let $y(x) = \cos(x - x_1)$ on $[x_1, x_1 + \pi/2]$, satisfying $y'' + y = 0$, $y(x_1) = 1$, $y'(x_1) = 0$, $y > 0$ on $[x_1, x_1 + \pi/2)$. If $w_\ell$ had a first zero $z \in (x_1, x_1 + \pi/2]$, then $w_\ell'(z) < 0$ and
   $$0 < \int_{x_1}^z \frac{\ell(\ell+1)}{x^2} w_\ell(x) y(x)\,dx = \int_{x_1}^z (w_\ell'' y - w_\ell y'')\,dx = w_\ell'(z) y(z) - w_\ell'(x_1) < 0,$$
   a contradiction. Therefore $w_\ell > 0$ and $h_\ell' < 0$ on $(x_1, x_1 + \pi/2]$, so $h_\ell$ is strictly decreasing on $[x_1, x_0]$ for any $x_0 \in (x_1, x_1 + 1.5]$ (chosen as an exact dyadic rational). Thus $[x_1, x_0]$ contains 0 roots if $h_\ell(x_0) > 0$ and 1 root if $h_\ell(x_0) < 0$.
4. **Sonin–Pólya energy bound on $[x_0, A_{\max}]$:** On $x \ge x_0 > x_1$, $q_\ell(x) > 0$ and $q_\ell'(x) = 2\ell(\ell+1)/x^3 > 0$, so the energy $\mathcal{E}_\ell(x) = w_\ell(x)^2 + w_\ell'(x)^2 / q_\ell(x)$ satisfies
   $$\mathcal{E}_\ell'(x) = -\frac{q_\ell'(x)}{q_\ell(x)^2} w_\ell'(x)^2 \le 0.$$
   Hence $|w_\ell(x)| \le E_0 := \sqrt{\mathcal{E}_\ell(x_0)}$ and $|w_\ell'(x)| \le E_0$ for all $x \ge x_0$, which yields
   $$|h_\ell'(x)| = |x q_\ell(x) w_\ell(x)| \le x E_0, \qquad |h_\ell''(x)| = \left|\left(1 + \frac{\ell(\ell+1)}{x^2}\right) w_\ell(x) + x q_\ell(x) w_\ell'(x)\right| \le (2 + x) E_0.$$
   Evaluating $w_\ell, w_\ell', h_\ell, h_\ell'$ strictly at point intervals using only elementary `mpmath.iv` operations (`sin`, `cos`, `+`, `-`, `*`, `/` at `dps = 70` via the exact recurrence from $j_0, j_1$), we partition $[x_0, A_{\max}]$ into subintervals $[a, b]$ (midpoint $m$, half-width $\delta$) and certify on each subinterval either $|h_\ell(m)| > b E_0 \delta$ (zero roots) or $|h_\ell'(m)| > (2 + b) E_0 \delta$ (strict monotonicity: 0 or 1 root determined by endpoint signs), bisecting otherwise. Every root is refined to width $< 10^{-30}$.

This certifies all $N = 705$ axisymmetric Neumann modes with $\alpha_{\ell, k} \le 74$ and proves every omitted mode has $\mu_j > 74^2 = 5476$.

#### 1.2 Exact Closed-Form Matrix Elements and Tail Norms

Let $Z$ denote multiplication by $x_3 = r\cos\theta$. For $w(r) = r j_\ell(a r)$ with $j_\ell'(a) = 0$ ($a > 0$), $w'(1) = w(1) = j_\ell(a)$ and $w'' + (a^2 - L/r^2)w = 0$ ($L = \ell(\ell+1)$):

1. **Normalization ($a > 0$):** Integrating $\frac{d}{dr}[r(w')^2 - w w' + (a^2 r - L/r)w^2] = 2 a^2 w^2$ over $[0, 1]$ gives
   $$N_{\ell, k} := \frac{\int_0^1 r^2 j_\ell(a r)^2\,dr}{j_\ell(a)^2} = \frac{1}{2}\left(1 - \frac{\ell(\ell+1)}{a^2}\right), \qquad N_{0,0} = \frac{1}{3}.$$
2. **Off-diagonal $Z$ elements ($|\ell - \ell'| = 1$):** Applying Green's second identity on $B_3$ first to $u = j_\ell(a r) P_\ell(\cos\theta)$ and $z v$ ($v = j_{\ell+1}(b r) P_{\ell+1}(\cos\theta)$, $a \neq b$), and then to $u$ and $\partial_z v$ (using $-\Delta(z v) = b^2 z v - 2\partial_z v$, $-\Delta(\partial_z v) = b^2 \partial_z v$, and $\partial_r u = \partial_r v = 0$ on $\partial B_3$), eliminates the interior integral $\int_{B_3} u \partial_z v\,dV$ in terms of boundary integrals on $S^2$, yielding
   $$\frac{\int_0^1 r^3 j_\ell(a r) j_{\ell+1}(b r)\,dr}{j_\ell(a) j_{\ell+1}(b)} = \frac{a^2 + b^2 - 2\ell(\ell+2)}{(a^2 - b^2)^2},$$
   and hence
   $$Z_{(\ell, k), (\ell+1, k')} = \frac{\ell+1}{\sqrt{(2\ell+1)(2\ell+3)}} \cdot \frac{1}{\sqrt{N_{\ell, k} N_{\ell+1, k'}}} \cdot \frac{a^2 + b^2 - 2\ell(\ell+2)}{(a^2 - b^2)^2}.$$
3. **Exact tail norms $\|Q_N Z u_j\|_2$:** Integrating $\frac{d}{dr}[r^3(w')^2 - 3 r^2 w w' + (a^2 r^3 - L r + 3 r)w^2] = 6 a^2 r^2 w^2 + (3 - 4L) w^2$ over $[0, 1]$ gives, for $a > 0$,
   $$\frac{\int_0^1 r^4 j_\ell(a r)^2\,dr}{\int_0^1 r^2 j_\ell(a r)^2\,dr} = \frac{1}{3} + \frac{1}{3(a^2 - L)} + \frac{4L - 3}{6 a^2},$$
   and $\langle u_{\ell, k}, Z^2 u_{\ell, k} \rangle = \frac{2\ell^2 + 2\ell - 1}{(2\ell - 1)(2\ell + 3)} \cdot \frac{\int_0^1 r^4 j_\ell(a r)^2\,dr}{\int_0^1 r^2 j_\ell(a r)^2\,dr}$ (with $\langle u_{0,0}, Z^2 u_{0,0}\rangle = 1/5$). By Parseval's identity,
   $$\|Q_N Z u_j\|_2^2 = \langle u_j, Z^2 u_j \rangle - \sum_{i=0}^{N-1} Z_{i, j}^2,$$
   computed directly in `mpmath.iv` with no quadrature error.

---

### Pillars 2 & 3: Global Complex Exclusion and Argument Principle on $D(g_0, R_0)$

Fix $g_0 = 5.62262239$, $R_0 = 0.08$, $R_{\mathrm{out}} = 5.65$, and coarse truncation $M = 16$ ($\Lambda_{16} \ge 112.65$). Split $\mathcal{H}_0 = P_M \mathcal{H}_0 \oplus Q_M \mathcal{H}_0$.

#### Right-Preconditioned Linear-Pencil Homotopy Criterion

For any $g \in \mathbb{C}$ with $|g - g_c| \le \delta_g$, $|g| \le g_{\max}$, $|\operatorname{Im} g| \le y_{\max}$ and any circle $\Gamma = \{\lambda : |\lambda - \lambda_c| = \rho\}$ with $\Lambda_M - (\operatorname{Re}\lambda_c + \rho) - y_{\max} > 0$, the tail block $D_M(\lambda, g) = Q_M(-\Delta + i g Z - \lambda) Q_M$ satisfies $\operatorname{Re}\langle v, D_M v\rangle \ge \Lambda_M - \operatorname{Re}\lambda - |\operatorname{Im} g| \ge \delta_{\mathrm{tail}} > 0$ for all unit $v \in Q_M \mathcal{H}_0$ (since $\|Z\| = 1$), so $D_M(\lambda, g)$ is invertible throughout $\overline{\operatorname{int}(\Gamma)}$ with $\|D_M^{-1}\|_2 \le \delta_{\mathrm{tail}}^{-1}$.

Given untrusted matrices $V, W \in \mathbb{C}^{M \times M}$ and a block-diagonal reference matrix $B_{\mathrm{approx}}$ (diagonal in Pillar 2 and Pillar 3b; $2 \times 2$ plus diagonal in Pillar 3a), define exact interval defects $E_0 = W A_M(0, g_c) V - B_{\mathrm{approx}}$ and $E_I = W V - I_M$. If $\|E_I\|_F < 1$, both $V$ and $W$ are invertible. Define the norm-continuous linear operator homotopy for $t \in [0, 1]$:
$$\mathcal{L}_t = \begin{pmatrix} (1-t) V B_{\mathrm{approx}} V^{-1} + t A_M(0, g) & \sqrt{t}\, B_M(g) \\ \sqrt{t}\, B_M(g)^T & Q_M(-\Delta + i g Z) Q_M \end{pmatrix}.$$
Its Schur complement $M_t(\lambda)$ onto $P_M \mathcal{H}_0$ satisfies the exact identity
$$\big(W M_t(\lambda) V\big)(B_{\mathrm{approx}} - \lambda I_M)^{-1} = I_M + (1-t) E_I + t\, \Delta M(\lambda, g)(B_{\mathrm{approx}} - \lambda I_M)^{-1},$$
where $\Delta M(\lambda, g) = E_0 - \lambda E_I + i(g - g_c) W Z_M V - W S_M(\lambda, g) V$ and $S_M = -g^2 (P_M Z Q_M) D_M^{-1} (Q_M Z P_M)$. Using the rank-1 majorant $|(W S_M V)_{ij}| \le g_{\max}^2 \delta_{\mathrm{tail}}^{-1} a_i b_j$ with $a_i = \sum_m |W_{im}| qz_m$ and $b_j = \sum_m |V_{mj}| qz_m$, if $\|\Delta M(\lambda, g)(B_{\mathrm{approx}} - \lambda I_M)^{-1}\|_2 \le \theta < 1$ on $\Gamma$, then $\mathcal{L}_t - \lambda I$ is invertible on $\Gamma$ for all $t \in [0, 1]$. By continuity of the Riesz projection rank, $\mathcal{B}_g|_{\mathcal{H}_0} = \mathcal{L}_1$ has the exact same total algebraic multiplicity inside $\Gamma$ as $B_{\mathrm{approx}}$.

#### Pillar 2: Simplicity and Analytic Continuation on $\Omega_1$

We cover the simply-connected first-quadrant region
$$\Omega_1 = \{g = x + i y : x \ge 0,\ y \ge 0,\ |g| \le 5.65,\ |g - g_0| \ge 0.90 R_0\}$$
with 21 certified dyadic boxes in `mpmath.iv`. On each box we certify exact rank-1 isolation inside both an inner disk $D(\tilde{\lambda}_0, \rho_{\mathrm{in}})$ and an outer disk $D(\tilde{\lambda}_0, \rho_{\mathrm{out}})$ ($\max \theta = 0.908 < 1$). A breadth-first search from the root box containing $g = 0$ (where $0 \in D(\tilde{\lambda}_0, \rho_{\mathrm{in}})$) certifies that every box is connected by verified overlap edges $|\tilde{\lambda}_0^{(a)} - \tilde{\lambda}_0^{(b)}| + \rho_{\mathrm{in}}^{(a)} < \rho_{\mathrm{out}}^{(b)}$, proving the unique eigenvalue in every box is the analytic continuation of $\lambda_0(g)$. At the handoff point $g_{\mathrm{hand}} = 5.548 \in \Omega_1 \cap D(g_0, R_0)$, $D(\tilde{\lambda}_0, \rho_{\mathrm{in}})$ lies strictly inside $\Gamma_2 = \{|\lambda - 2.60| = 1.50\}$.

#### Pillar 3: Rank-2 Isolation and Winding Number $+1$ on $D(g_0, R_0)$

1. **Step 3a:** Using a single $2 \times 2$ plus diagonal block-diagonalization at $g_0$ (bounding $\|(J_2 - \lambda I_2)^{-1}\|_2$ on $\Gamma_2$ purely from $\operatorname{tr}$ and $\det$ of $J_2 - 2.60 I_2$ via Rouché's theorem), we certify $\theta = 0.410 < 1$ on all of $D(g_0, R_0)$. Thus $\mathcal{B}_g|_{\mathcal{H}_0}$ has exactly two eigenvalues $\lambda_0(g), \lambda_1(g)$ (counted with multiplicity) inside $\Gamma_2$ for all $g \in D(g_0, R_0)$, so both $s_1(g) = \lambda_0(g) + \lambda_1(g)$ and the discriminant $\Delta(g) = (\lambda_0(g) - \lambda_1(g))^2 = 2\operatorname{Tr}(\mathcal{B}_g^2 P_2(g)) - s_1(g)^2$ are holomorphic on $D(g_0, R_0)$ and satisfy $\Delta(\bar{g}) = \overline{\Delta(g)}$.
2. **Step 3b:** Partitioning the upper semicircle $\{g_0 + R_0 e^{i\phi} : \phi \in [0, \pi]\}$ into 36 arcs of width $\pi/36$, we certify two strictly disjoint rank-1 disks inside $\Gamma_2$ enclosing $\lambda_0(g)$ and $\lambda_1(g)$ on each arc ($\max \theta = 0.334 < 1$), yielding rigorous disk enclosures of $\Delta(g)$ satisfying:
   - $\operatorname{Re}\Delta(g) < 0$ on $\phi \in [0, \pi/6]$ (in particular $\Delta(g_0 + R_0) < 0$),
   - $\operatorname{Im}\Delta(g) < 0$ on $\phi \in [\pi/6, 5\pi/6]$,
   - $\operatorname{Re}\Delta(g) > 0$ on $\phi \in [5\pi/6, \pi]$ (in particular $\Delta(g_0 - R_0) > 0$).
   Thus any continuous branch of $\arg\Delta(g)$ starting at $-\pi$ at $\phi = 0$ stays in $(-\frac{3\pi}{2}, -\frac{\pi}{2})$ on $[0, \pi/6]$, crosses into $(-\pi, -\frac{\pi}{2})$ at $\pi/6$, stays in $(-\pi, 0)$ on $[\pi/6, 5\pi/6]$, crosses into $(-\frac{\pi}{2}, 0)$ at $5\pi/6$, stays in $(-\frac{\pi}{2}, \frac{\pi}{2})$ on $[5\pi/6, \pi]$, and therefore ends at $\arg\Delta(g_0 - R_0) = 0$ (exact change $+\pi$). By conjugate symmetry $\Delta(\bar{g}) = \overline{\Delta(g)}$, the lower semicircle contributes another $+\pi$, giving winding number $+1$ around $\partial D(g_0, R_0)$.

By the Argument Principle, $\Delta(g)$ has a **unique simple zero** $g_1^{\mathrm{s}} \in D(g_0, R_0)$, which must be strictly real ($g_1^{\mathrm{s}} \in (g_0 - R_0, g_0 + R_0)$) by $\Delta(\bar{g}) = \overline{\Delta(g)}$. Because $D(0, g_1^{\mathrm{s}})$ is simply connected and covered by the symmetric reflections of $\Omega_1$ together with the convex lenses $D(0, g_1^{\mathrm{s}}) \cap D(\pm g_0, R_0)$ (where $\Delta(g) \neq 0$), $\lambda_0(g)$ extends holomorphically to all of $|g| < g_1^{\mathrm{s}}$, proving $R_c^{\mathrm{s}} \ge g_1^{\mathrm{s}}$. Conversely, $\lambda_0(g) = \frac{1}{2}s_1(g) - \frac{1}{2}\sqrt{\Delta(g)}$ has a square-root singularity at the simple zero $g_1^{\mathrm{s}}$ of $\Delta$, proving $R_c^{\mathrm{s}} \le g_1^{\mathrm{s}}$. Hence $R_c^{\mathrm{s}} = g_1^{\mathrm{s}}$, with $\Delta(g) > 0$ on $(g_0 - R_0, g_1^{\mathrm{s}})$ and $\Delta(g) < 0$ on $(g_1^{\mathrm{s}}, g_0 + R_0)$.

---

### Pillar 4: Infinite-Dimensional Primal–Dual $2 \times 2$ Schur Complement

For real $g, \lambda \in \mathbb{R}$, apply the diagonal unitary $U = \operatorname{diag}(i^{\ell_j \bmod 2})$ on $\mathcal{H}_0$. Since $Z$ only couples opposite parities,
$$\tilde{\mathcal{B}}_g - \lambda := U^*(\mathcal{B}_g - \lambda)U = (-\Delta - \lambda) + g K$$
is a **purely real** operator with real skew-symmetric $K$ ($K^T = -K$, $K_{jk} = \mp Z_{jk}$). Split $\mathcal{H}_0 = V_2 \oplus W$, where $V_2 = \operatorname{span}\{u_{0,0}, u_{1,0}\}$ and every mode in $W = V_2^\perp$ has Laplacian eigenvalue $\mu_j \ge \mu_2 = \alpha_{2,0}^2 > 11.16 > \lambda$ for all $\lambda \in \Gamma_2 \cap \mathbb{R} = [1.10, 4.10]$. Write
$$\tilde{\mathcal{B}}_g - \lambda = \begin{pmatrix} A_2(\lambda) & B_\infty \\ C_\infty & D_\infty(\lambda) \end{pmatrix}.$$
Let $S_\infty(\lambda) = (-\Delta - \lambda)|_W^{-1/2}$. Then $T(\lambda) := S_\infty(\lambda) D_\infty(\lambda) S_\infty(\lambda) = I_W + g S_\infty K_{WW} S_\infty$ has symmetric part identically $I_W$, so $\|T(\lambda)^{-1}\|_2 \le 1$ **exactly** on the infinite-dimensional Hilbert space $W$.

For any untrusted finite witnesses $\hat{X}, \hat{Y} \in P_{N-2} W$ (computed once at $\lambda_0$ for $N = 705$) and any $\lambda = \lambda_0 + \tau$ with $|\tau| \le \tau_{\max}$ ($\lambda_0 + \tau_{\max} < \mu_2$), define the infinite-dimensional residuals $R_X(\lambda) = C_\infty - D_\infty(\lambda)\hat{X} = R_X(\lambda_0) + \tau \hat{X}$ and $R_Y(\lambda) = B_\infty^T - D_\infty(\lambda)^T \hat{Y} = R_Y(\lambda_0) + \tau \hat{Y}$. Algebraic expansion yields the exact **quadratic primal–dual identity**:
$$\tilde{H}_{\mathrm{eff}}^{(\infty)}(\lambda) := A_2(\lambda) - B_\infty D_\infty(\lambda)^{-1} C_\infty = (\tilde{H}_0 - \tau G_0) - (S_\infty(\lambda) R_Y(\lambda))^T T(\lambda)^{-1} (S_\infty(\lambda) R_X(\lambda)),$$
where $\tilde{H}_0 = A_2(\lambda_0) - B_2 \hat{X} - \hat{Y}^T P_{N-2} R_X(\lambda_0)$ and $G_0 = I_2 + \hat{Y}^T \hat{X}$. Because $\|T(\lambda)^{-1}\|_2 \le 1$, each entry of the error matrix $E(\tau)$ is rigorously bounded by
$$|E_{ij}(\tau)| \le \|S_\infty(\lambda_{\max}) R_{Y,i}(\lambda)\|_2 \cdot \|S_\infty(\lambda_{\max}) R_{X,j}(\lambda)\|_2 \le (\alpha_{Y,i} + \beta_{Y,i}|\tau|)(\alpha_{X,j} + \beta_{X,j}|\tau|),$$
where $\alpha_{X,j}^2 \le \|S_{N-2}(\lambda_{\max}) P_{N-2} R_{X,j}(\lambda_0)\|_2^2 + \frac{g^2}{\Lambda_N - \lambda_{\max}}\big(qz_j + \sum_{m=2}^{N-1} |\hat{x}_{m,j}| qz_m\big)^2$ and $\beta_{X,j} = \|S_{N-2}(\lambda_{\max}) \hat{x}_j\|_2$ (and analogously for $Y$).

Since $\lambda \in [1.10, 4.10]$ is an eigenvalue of $\mathcal{B}_g|_{\mathcal{H}_0}$ if and only if $f(\lambda, g) := \det \tilde{H}_{\mathrm{eff}}^{(\infty)}(\lambda, g) = 0$:
- **Lower bound ($g_{\mathrm{lo}} = 5.62262233 < g_1^{\mathrm{s}}$):** We certify $f(2.50, g_{\mathrm{lo}}) > 0$, $f(\lambda_{\mathrm{mid}}, g_{\mathrm{lo}}) < 0$, and $f(2.70, g_{\mathrm{lo}}) > 0$ ($\lambda_{\mathrm{mid}} \approx 2.595802147$). By the Intermediate Value Theorem, $\mathcal{B}_{g_{\mathrm{lo}}}|_{\mathcal{H}_0}$ has two distinct real eigenvalues inside $\Gamma_2$, so $\Delta(g_{\mathrm{lo}}) > 0$ and $g_{\mathrm{lo}} < g_1^{\mathrm{s}}$.
- **Upper bound ($g_1^{\mathrm{s}} < g_{\mathrm{hi}} = 5.62262245$):** Completing the square on the quadratic lower bound for $f(\lambda_0 + \tau, g_{\mathrm{hi}})$ with a single $N = 705$ solve certifies $f(\lambda, g_{\mathrm{hi}}) \ge 2.78 \times 10^{-8} > 0$ for all $\lambda \in [\lambda_{\mathrm{mid}} - 0.05, \lambda_{\mathrm{mid}} + 0.05]$, and 12 adaptive subintervals at $N = 40$ certify $f(\lambda, g_{\mathrm{hi}}) \ge 1.11 \times 10^{-3} > 0$ on $[1.10, \lambda_{\mathrm{mid}} - 0.05] \cup [\lambda_{\mathrm{mid}} + 0.05, 4.10]$. Thus $\mathcal{B}_{g_{\mathrm{hi}}}|_{\mathcal{H}_0}$ has no real eigenvalue in $\Gamma_2$, so its two eigenvalues in $\Gamma_2$ form a non-real complex-conjugate pair, giving $\Delta(g_{\mathrm{hi}}) < 0$ and $g_1^{\mathrm{s}} < g_{\mathrm{hi}}$.

---

## Verification & Performance

- Dependencies: Python 3.12 stdlib, `numpy==2.2.6`, `mpmath==1.3.0`.
- Single-core execution (`OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1 python3 -I run.py`): ~19.5 seconds, < 100 MB RAM, deterministic bit-for-bit identical output `{"interval": ["5.62262233", "5.62262245"]}`.
