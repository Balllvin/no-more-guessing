# Certified Minimax Stability Constant of the Continuous Limited-Angle X-Ray Radon Transform

## 1. Main Result

For the continuous $120^\circ$ limited-angle X-ray Radon operator $\mathcal{R}_{\pi/3} : L^2(B_2; \mathbb{R}) \to L^2_{\pi/3}$ on the unit disk $B_2 = \{x \in \mathbb{R}^2 : |x| < 1\}$ (angular half-aperture $\Phi = \pi/3$, leaving a $60^\circ$ missing wedge) with first-order Zernike–Beltrami Sobolev smoothness constraint $\|f\|_{H_Z^1(B_2)} \le 1$ and sinogram noise bound $\delta = 10^{-3}$, the exact infinite-dimensional modulus of continuity / minimax reconstruction error

$$\omega(\pi/3, 10^{-3}) = \sup\Bigl\{\|f\|_{L^2(B_2)} : f \in H_Z^1(B_2),\, \|f\|_{H_Z^1(B_2)} \le 1,\, \|\mathcal{R}_{\pi/3} f\|_{L^2_{\pi/3}} \le 10^{-3}\Bigr\}$$

is rigorously enclosed to $50$ decimal digits (interval width $10^{-50}$):

$$\omega(\pi/3, 10^{-3}) \in \bigl[0.09483457534594664694462563527722835627116980407835,\; 0.09483457534594664694462563527722835627116980407836\bigr].$$

By the Hilbert-space optimal recovery theorem (Section 3), no reconstruction algorithm (linear or nonlinear) can achieve worst-case $L^2(B_2)$ error below this value, and the exact minimax bound is achieved by the linear Tikhonov estimator $(\mathcal{R}_{\pi/3}^* \mathcal{R}_{\pi/3} + \alpha_* (I + \mathcal{L}_Z))^{-1} \mathcal{R}_{\pi/3}^*$ with optimal regularization parameter $\alpha_* = \lambda_1^* / \lambda_2^* \approx 5.6239099552 \times 10^{-6}$.

---

## 2. Exact Block Diagonalization of the Continuous Operators

### 2.1 Zernike–Beltrami Sobolev Space $H_Z^1(B_2)$

For integers $m \ge 0$ and $\ell \in \{-m, -m+2, \dots, m\}$, let $p = |\ell|$ and $k = (m - p)/2 \in \mathbb{Z}_{\ge 0}$, and define the Zernike radial polynomial normalized by $R_m^p(1) = 1$:

$$R_m^p(r) = r^p P_k^{(0, p)}(2r^2 - 1) = \sum_{j=0}^{k} (-1)^j \frac{(m - j)!}{j!\,(k + p - j)!\,(k - j)!} r^{m - 2j}.$$

The functions

$$Z_{m,\ell}(r, \varphi) = \sqrt{\frac{m + 1}{\pi}} R_m^{|\ell|}(r) e^{i\ell\varphi}, \qquad m \ge 0,\; \ell \in \{-m, -m+2, \dots, m\},$$

form a complete orthonormal basis of $L^2(B_2; \mathbb{C})$ (orthogonality follows from $\int_0^1 r^{2p+1} P_k^{(0,p)}(2r^2-1) P_{k'}^{(0,p)}(2r^2-1)\,dr = \frac{1}{2(2k+p+1)}\delta_{k,k'}$).

Consider the self-adjoint Zernike disk operator

$$\mathcal{L}_Z u = -\sum_{i,j=1}^2 \frac{\partial}{\partial x_i}\left((\delta_{ij} - x_i x_j)\frac{\partial u}{\partial x_j}\right) = -\frac{1}{r}\partial_r\bigl(r(1 - r^2)\partial_r u\bigr) - \frac{1}{r^2}\partial_{\varphi\varphi} u$$

and its quadratic form

$$\|f\|_{H_Z^1(B_2)}^2 = \int_{B_2}\Bigl(|f(x)|^2 + |\nabla f(x)|^2 - |x \cdot \nabla f(x)|^2\Bigr)\,dx = \int_0^{2\pi}\!\!\int_0^1 \left(|f|^2 + (1 - r^2)|\partial_r f|^2 + \frac{1}{r^2}|\partial_\varphi f|^2\right) r\,dr\,d\varphi.$$

**Lemma 1.** *Each $Z_{m,\ell}$ satisfies $(I + \mathcal{L}_Z) Z_{m,\ell} = (m + 1)^2 Z_{m,\ell}$, and for every $f \in H_Z^1(B_2) = \{f \in L^2(B_2) : \|f\|_{H_Z^1(B_2)} < \infty\}$,*

$$\|f\|_{H_Z^1(B_2)}^2 = \sum_{m=0}^\infty (m + 1)^2 \sum_{j=0}^m |c_{m, m-2j}|^2, \qquad c_{m,\ell} = \langle Z_{m,\ell}, f\rangle_{L^2(B_2)}.$$

*Proof.* Substituting $t = 2r^2 - 1$ into the Jacobi differential equation $(1 - t^2) y'' + [p - (p + 2)t] y' + k(k + p + 1) y = 0$ for $y(t) = P_k^{(0, p)}(t)$ yields directly $\mathcal{L}_Z Z_{m,\ell} = m(m + 2) Z_{m,\ell}$, hence $(I + \mathcal{L}_Z) Z_{m,\ell} = (1 + m(m+2)) Z_{m,\ell} = (m+1)^2 Z_{m,\ell}$.

To verify that no boundary terms arise in integration by parts on the full form domain $H_Z^1(B_2)$, expand $f(r, \varphi) = \sum_{\ell \in \mathbb{Z}} f_\ell(r) e^{i\ell\varphi}$. By Parseval, $\int_0^1 \bigl(|f_\ell|^2 + (1 - r^2)|f_\ell'|^2 + \frac{\ell^2}{r^2}|f_\ell|^2\bigr) r\,dr < \infty$. For any $r \in [1/2, 1)$, Cauchy–Schwarz gives

$$|f_\ell(r) - f_\ell(1/2)| \le \left(\int_{1/2}^r \frac{d\rho}{\rho(1 - \rho^2)}\right)^{1/2} \left(\int_{1/2}^1 (1 - \rho^2)|f_\ell'(\rho)|^2 \rho\,d\rho\right)^{1/2} = O\bigl(\sqrt{|\ln(1 - r)|}\bigr),$$

so for any polynomial $P(r)$, $\lim_{r \to 1^-} r(1 - r^2) P'(r) f_\ell(r) = 0$. Near $r = 0$, the same Cauchy–Schwarz argument gives $r P'(r) f_\ell(r) \to 0$ (using $P'(r) = O(r)$ for $\ell = 0$ and $\int_0^1 r^{-1}|f_\ell|^2\,dr < \infty$ for $|\ell| \ge 1$). Integrating by parts against $Z_{m,\ell}$ therefore yields $\langle Z_{m,\ell}, f \rangle_{H_Z^1} = \langle (I + \mathcal{L}_Z) Z_{m,\ell}, f \rangle_{L^2} = (m+1)^2 c_{m,\ell}$. In particular, any $f \in H_Z^1(B_2)$ orthogonal to all $Z_{m,\ell}$ in $H_Z^1(B_2)$ has $c_{m,\ell} = 0$ for all $m, \ell$, hence $f = 0$. Thus $\{Z_{m,\ell}/(m+1)\}$ is a complete orthonormal basis of $H_Z^1(B_2)$, giving the Parseval identity. $\square$

### 2.2 Davison–Louis Zernike–Chebyshev Diagonalization of $\mathcal{R}_\Phi^* \mathcal{R}_\Phi$

**Lemma 2 (Davison 1983, Louis 1986).** *For every $m \ge 0$ and $\ell \in \{-m, -m+2, \dots, m\}$,*

$$(\mathcal{R} Z_{m,\ell})(\theta, s) = \frac{2}{\sqrt{\pi(m + 1)}} \sqrt{1 - s^2}\, U_m(s)\, e^{i\ell\theta},$$

*where $U_m(\cos\alpha) = \frac{\sin((m+1)\alpha)}{\sin\alpha}$ is the Chebyshev polynomial of the second kind. Consequently, in $L^2_\Phi = L^2([-\Phi, \Phi] \times (-1, 1), (1 - s^2)^{-1/2}\,ds\,d\theta)$,*

$$\langle \mathcal{R}_\Phi Z_{m, m-2j},\, \mathcal{R}_\Phi Z_{m', m'-2k} \rangle_{L^2_\Phi} = \delta_{m, m'} \bigl(A_m(\Phi)\bigr)_{j,k}, \qquad j, k \in \{0, \dots, m\},$$

*where $A_m(\Phi) = \frac{2\pi}{m+1} S_m(\Phi)$ and $S_m(\Phi)$ is the $(m+1) \times (m+1)$ symmetric Toeplitz prolate matrix*

$$\bigl(S_m(\Phi)\bigr)_{j,k} = \begin{cases} \dfrac{2\Phi}{\pi}, & j = k, \\[6pt] \dfrac{\sin(2(j - k)\Phi)}{\pi(j - k)}, & j \ne k. \end{cases}$$

*Proof.* By the 2D Fourier slice theorem, $\widehat{g}(\xi\omega(\theta)) = \int_{-1}^1 (\mathcal{R} g)(\theta, s) e^{-i\xi s}\,ds$. For $g(r, \varphi) = R_m^p(r) e^{i\ell\varphi}$ ($p = |\ell|$, $k = (m-p)/2$), integrating in polar coordinates gives

$$\widehat{g}(\xi\omega(\theta)) = 2\pi (-i)^p e^{i\ell\theta} \int_0^1 r R_m^p(r) J_p(\xi r)\,dr.$$

Using Rodrigues' formula $P_k^{(0, p)}(2u - 1) = \frac{(-1)^k}{k!\,u^p} \frac{d^k}{du^k}(u^{p+k}(1-u)^k)$ with $u = r^2$, integrating by parts $k$ times (all boundary terms vanish since $u^{p+k}(1-u)^k$ vanishes to order $\ge k$ at $u = 0, 1$), applying $\frac{d}{du}(u^{-\nu/2} J_\nu(\xi\sqrt{u})) = -\frac{\xi}{2} u^{-(\nu+1)/2} J_{\nu+1}(\xi\sqrt{u})$ $k$ times, and evaluating the resulting Sonine integral $\int_0^1 r^{p+k+1}(1 - r^2)^k J_{p+k}(\xi r)\,dr = \frac{2^k k!}{\xi^{k+1}} J_{m+1}(\xi)$ gives

$$\int_0^1 r R_m^p(r) J_p(\xi r)\,dr = (-1)^k \frac{J_{m+1}(\xi)}{\xi}.$$

Since $(-i)^p (-1)^k = (-i)^{p+2k} = (-i)^m$, we obtain $\widehat{g}(\xi\omega(\theta)) = 2\pi (-i)^m \frac{J_{m+1}(\xi)}{\xi} e^{i\ell\theta}$. On the other hand, substituting $s = \cos\alpha$,

$$\int_{-1}^1 \frac{2}{m+1} \sqrt{1 - s^2}\, U_m(s)\, e^{-i\xi s}\,ds = \frac{1}{m+1} \int_0^\pi \bigl[\cos(m\alpha) - \cos((m+2)\alpha)\bigr] e^{-i\xi\cos\alpha}\,d\alpha = \frac{\pi (-i)^m}{m+1}\bigl(J_m(\xi) + J_{m+2}(\xi)\bigr) = 2\pi (-i)^m \frac{J_{m+1}(\xi)}{\xi}$$

by $J_m(\xi) + J_{m+2}(\xi) = \frac{2(m+1)}{\xi} J_{m+1}(\xi)$. Fourier inversion in $s$ and multiplying by $\sqrt{(m+1)/\pi}$ proves the Radon formula for $Z_{m,\ell}$.

Taking inner products in $L^2_\Phi$:

$$\langle \mathcal{R}_\Phi Z_{m, m-2j},\, \mathcal{R}_\Phi Z_{m', m'-2k}\rangle_{L^2_\Phi} = \frac{4}{\pi\sqrt{(m+1)(m'+1)}} \left(\int_{-1}^1 U_m(s) U_{m'}(s)\sqrt{1 - s^2}\,ds\right) \left(\int_{-\Phi}^{\Phi} e^{2i(j-k)\theta}\,d\theta\right).$$

The radial integral equals $\frac{\pi}{2}\delta_{m,m'}$, and the angular integral equals $2\Phi$ for $j = k$ and $\frac{\sin(2(j-k)\Phi)}{j-k}$ for $j \ne k$, yielding $\delta_{m,m'} \frac{2\pi}{m+1}(S_m(\Phi))_{j,k}$. $\square$

**Corollaries.**
1. For full-angle CT ($\Phi = \pi/2$), $S_m(\pi/2) = I_{m+1}$, so $\mathcal{R}_{\pi/2}^* \mathcal{R}_{\pi/2} Z_{m,\ell} = \frac{2\pi}{m+1} Z_{m,\ell} = 2\pi (I + \mathcal{L}_Z)^{-1/2} Z_{m,\ell}$, proving $\|f\|_{H_Z^1(B_2)} = 2\pi \|(\mathcal{R}_{\pi/2}^* \mathcal{R}_{\pi/2})^{-1} f\|_{L^2(B_2)}$.
2. For $\Phi = \pi/3$ ($120^\circ$ scan), $\sin(2d\pi/3) = \frac{\sqrt{3}}{2}\chi(d)$ where $\chi(d) \in \{0, +1, -1\}$ for $d \equiv 0, 1, 2 \pmod 3$, so every entry of $A_m(\pi/3)$ is an exact $\mathbb{Q}$-linear combination of $\pi$ and $\sqrt{3}$:

$$\bigl(A_m(\pi/3)\bigr)_{j,k} = \begin{cases} \dfrac{4\pi}{3(m+1)}, & j = k, \\[8pt] 0, & j \ne k,\; 3 \mid (j - k), \\[8pt] \dfrac{\chi(|j-k|)\sqrt{3}}{(m+1)|j-k|}, & 3 \nmid (j - k). \end{cases}$$

---

## 3. Minimax Optimality Over All Reconstruction Algorithms

**Proposition 3 (Melkman & Micchelli 1979).** *Let $T = (I + \mathcal{L}_Z)^{1/2}$ and $A = \mathcal{R}_\Phi$. Then*

$$\inf_{\Psi : L^2_\Phi \to L^2(B_2)} \sup_{\substack{\|f\|_{H_Z^1} \le 1 \\ \|\eta\|_{L^2_\Phi} \le \delta}} \|\Psi(Af + \eta) - f\|_{L^2(B_2)} = \omega(\Phi, \delta).$$

*Proof.*
- **Lower bound ($\ge$):** For any map $\Psi$ and any $f \in H_Z^1(B_2)$ with $\|f\|_{H_Z^1} \le 1$ and $\|Af\|_{L^2_\Phi} \le \delta$, both $(+f, -Af)$ and $(-f, +Af)$ produce zero data $g = 0$ with $\|\pm Af\|_{L^2_\Phi} \le \delta$. By the triangle inequality, $2\|f\|_{L^2} \le \|\Psi(0) - f\|_{L^2} + \|\Psi(0) + f\|_{L^2} \le 2\max(\|\Psi(0) - f\|_{L^2}, \|\Psi(0) + f\|_{L^2})$. Taking the supremum over admissible $f$ gives $\ge \omega(\Phi, \delta)$.
- **Upper bound ($\le$):** Let $\lambda_1, \lambda_2 > 0$ satisfy the operator inequality $Q := \lambda_1 T^* T + \lambda_2 A^* A \succeq I$ in the quadratic-form sense on $H_Z^1(B_2)$. Define the linear Tikhonov estimator $L_* g := Q^{-1}(\lambda_2 A^* g) \in H_Z^1(B_2)$ (uniquely defined by the Riesz theorem on $H_Z^1(B_2)$ equipped with the coercive form $\langle u, Q v\rangle = \lambda_1\langle Tu, Tv\rangle + \lambda_2\langle Au, Av\rangle$). For $g = Af + \eta$, the error $e = L_* g - f \in H_Z^1(B_2)$ satisfies $\langle u, Q e\rangle = \lambda_2\langle Au, \eta\rangle - \lambda_1\langle Tu, Tf\rangle$ for all $u \in H_Z^1(B_2)$. Setting $u = e$ and applying Cauchy–Schwarz in $L^2(B_2) \oplus L^2_\Phi$:

$$\lambda_1\|Te\|^2 + \lambda_2\|Ae\|^2 = \bigl|\lambda_2\langle Ae, \eta\rangle - \lambda_1\langle Te, Tf\rangle\bigr| \le \bigl(\lambda_1\|Te\|^2 + \lambda_2\|Ae\|^2\bigr)^{1/2} \bigl(\lambda_1\|Tf\|^2 + \lambda_2\|\eta\|^2\bigr)^{1/2}.$$

Since $Q \succeq I$, $\|e\|_{L^2}^2 \le \lambda_1\|Te\|^2 + \lambda_2\|Ae\|^2 \le \lambda_1\|Tf\|^2 + \lambda_2\|\eta\|^2 \le \lambda_1 + \lambda_2\delta^2$. Taking the infimum over admissible $(\lambda_1, \lambda_2)$ (which equals $\omega(\Phi, \delta)^2$ by Section 4) completes the proof. $\square$

---

## 4. Rigorous Infinite-Dimensional Certification Method

By Lemmas 1 and 2, writing $f = \sum_{m=0}^\infty \sum_{j=0}^m c_{m,j} Z_{m, m-2j}$ with $c_m \in \mathbb{C}^{m+1}$,

$$\|f\|_{L^2(B_2)}^2 = \sum_{m=0}^\infty \|c_m\|_2^2, \qquad \|f\|_{H_Z^1(B_2)}^2 = \sum_{m=0}^\infty (m+1)^2 \|c_m\|_2^2, \qquad \|\mathcal{R}_\Phi f\|_{L^2_\Phi}^2 = \sum_{m=0}^\infty c_m^* A_m(\Phi) c_m.$$

### 4.1 Certified Upper Bound (Zero Truncation Error)

**Theorem 4.** *Let $\lambda_1, \lambda_2 \in \mathbb{Q}_{>0}$ and let $M_0 \in \mathbb{Z}_{\ge 1}$ satisfy $\lambda_1 (M_0 + 1)^2 \ge 1$. Suppose that for every $m \in \{0, 1, \dots, M_0 - 1\}$, the $(m+1) \times (m+1)$ real symmetric matrix*

$$B_m(\lambda_1, \lambda_2) := \frac{\lambda_2}{(m+1)^2} A_m(\Phi) - \left(\frac{1}{(m+1)^2} - \lambda_1\right) I_{m+1}$$

*is positive definite. Then $\omega(\Phi, \delta)^2 \le \lambda_1 + \lambda_2 \delta^2$.*

*Proof.* Multiplying $B_m(\lambda_1, \lambda_2) \succ 0$ by $(m+1)^2$ shows that for every $0 \le m < M_0$ and every $c_m \in \mathbb{C}^{m+1}$,

$$\|c_m\|_2^2 \le \lambda_1 (m+1)^2 \|c_m\|_2^2 + \lambda_2 c_m^* A_m(\Phi) c_m.$$

For every $m \ge M_0$ (the infinite tail), $A_m(\Phi) \succeq 0$ and $\lambda_1 (m+1)^2 \ge \lambda_1 (M_0 + 1)^2 \ge 1$, so the exact same inequality holds automatically:

$$\|c_m\|_2^2 \le \lambda_1 (m+1)^2 \|c_m\|_2^2 \le \lambda_1 (m+1)^2 \|c_m\|_2^2 + \lambda_2 c_m^* A_m(\Phi) c_m.$$

Summing over all $m = 0, 1, 2, \dots$ yields, for every feasible $f \in H_Z^1(B_2)$ (real or complex),

$$\|f\|_{L^2(B_2)}^2 \le \lambda_1 \|f\|_{H_Z^1(B_2)}^2 + \lambda_2 \|\mathcal{R}_\Phi f\|_{L^2_\Phi}^2 \le \lambda_1 + \lambda_2 \delta^2. \qquad \square$$

To certify $B_m(\lambda_1, \lambda_2) \succ 0$ for each $0 \le m < M_0$, `run.py` executes root-free outward-rounded interval $LDL^T$ factorization in `mpmath.iv` using only the four field operations $+, -, \times, \div$:

$$D_j = B_{jj} - \sum_{k=0}^{j-1} D_k L_{jk}^2, \qquad L_{ij} = \frac{1}{D_j}\left(B_{ij} - \sum_{k=0}^{j-1} D_k L_{ik} L_{jk}\right) \quad (i > j), \qquad L_{jj} = 1.$$

By induction on $j = 0, \dots, m$, if $\inf(\mathbf{D}_j) > 0$ for every $j$, then every real symmetric matrix $B$ in the interval enclosure admits an exact real factorization $B = L D L^T$ with unit lower-triangular $L$ (hence invertible) and strictly positive diagonal $D$, proving $x^* B x = \sum_{j=0}^m D_j |(L^T x)_j|^2 > 0$ for every nonzero $x \in \mathbb{C}^{m+1}$.

### 4.2 Certified Lower Bound (Explicit Real-Valued Polynomial Witness)

Because $Z_{m, -\ell} = \overline{Z_{m, \ell}}$, a degree-$m$ Zernike linear combination $f_m = \sum_{j=0}^m c_j Z_{m, m-2j}$ is strictly real-valued on $B_2$ whenever $c_{m-j} = \overline{c_j}$. Given exact integer vectors $w_{m_1} \in \mathbb{Z}^{m_1+1}$ (odd $m_1 = 9$, enforced antisymmetry $w_{m_1, m_1-j} = -w_{m_1, j}$) and $w_{m_2} \in \mathbb{Z}^{m_2+1}$ (even $m_2 = 10$, enforced symmetry $w_{m_2, m_2-j} = +w_{m_2, j}$), the two functions

$$f_{m_1} = \frac{i}{\|w_{m_1}\|_2} \sum_{j=0}^{m_1} w_{m_1, j} Z_{m_1, m_1-2j}, \qquad f_{m_2} = \frac{1}{\|w_{m_2}\|_2} \sum_{j=0}^{m_2} w_{m_2, j} Z_{m_2, m_2-2j}$$

are strictly real-valued polynomials on $B_2$ with $\|f_{m_r}\|_{L^2} = 1$ and $\|f_{m_r}\|_{H_Z^1} = m_r + 1$. Their normalized Radon energies $\tilde{\beta}_{m_r} = \frac{1}{(m_r+1)^2}\|\mathcal{R}_{\pi/3} f_{m_r}\|_{L^2_{\pi/3}}^2$ take the exact form

$$\tilde{\beta}_m = r_m \pi + s_m \sqrt{3}, \qquad r_m = \frac{4}{3(m+1)^3} \in \mathbb{Q}, \qquad s_m = \frac{2}{(m+1)^3 \|w_m\|_2^2} \sum_{0 \le j < k \le m} \frac{\chi(k-j)}{k-j} w_{m,j} w_{m,k} \in \mathbb{Q}.$$

Using exact rational enclosures $\pi_{\text{lo}} < \pi < \pi_{\text{hi}}$ and $s_{3,\text{lo}} < \sqrt{3} < s_{3,\text{hi}}$, `run.py` computes exact rational upper bounds $\bar{\beta}_{m_1}, \bar{\beta}_{m_2} \in \mathbb{Q}$ in pure `fractions.Fraction` arithmetic, checks $\bar{\beta}_{m_2} \le \delta^2 \le \bar{\beta}_{m_1}$, sets exact convex weights

$$z_1 = \frac{\delta^2 - \bar{\beta}_{m_2}}{\bar{\beta}_{m_1} - \bar{\beta}_{m_2}} \in [0, 1] \cap \mathbb{Q}, \qquad z_2 = 1 - z_1,$$

and forms the real-valued test function $f_* = \frac{\sqrt{z_1}}{m_1+1} f_{m_1} + \frac{\sqrt{z_2}}{m_2+1} f_{m_2} \in H_Z^1(B_2; \mathbb{R})$. This satisfies $\|f_*\|_{H_Z^1}^2 = z_1 + z_2 = 1$ and $\|\mathcal{R}_{\pi/3} f_*\|_{L^2_{\pi/3}}^2 = z_1 \tilde{\beta}_{m_1} + z_2 \tilde{\beta}_{m_2} \le z_1 \bar{\beta}_{m_1} + z_2 \bar{\beta}_{m_2} = \delta^2$, proving

$$\omega(\pi/3, \delta)^2 \ge \|f_*\|_{L^2(B_2)}^2 = \frac{z_1}{(m_1+1)^2} + \frac{z_2}{(m_2+1)^2} =: L^2 \in \mathbb{Q}.$$

---

## 5. Arithmetic and Error-Budget Audit

Every non-exact quantity in `run.py` is rigorously enclosed and cross-checked:

1. **Fundamental constants in pure `Fraction` arithmetic:**
   - $\pi = 16\arctan(1/5) - 4\arctan(1/239)$ is enclosed via Machin's alternating series ($100$ terms for $\arctan(1/5)$, $32$ terms for $\arctan(1/239)$), giving $\pi_{\text{hi}} - \pi_{\text{lo}} < 2.6 \times 10^{-142}$.
   - $\sqrt{3}$ is enclosed at $135$ digits via `math.isqrt` and verified by exact integer squaring $s_{3,\text{lo}}^2 < 3 < s_{3,\text{hi}}^2$.
2. **Upper bound ($m \ge 0$):**
   - Exact dual certificate $(\lambda_1, \lambda_2) \in \mathbb{Q}_{>0}^2$ (cushion $\varepsilon = 10^{-62}$ above the optimal dual intercept $\lambda_1^*$) gives exact analytic tail cutoff $M_0 = 11$, verified by the exact integer check $\lambda_1 \cdot 12^2 \ge 1$.
   - Root-free interval $LDL^T$ at `iv.dps = 130` verifies all $11$ finite blocks $m = 0, \dots, 10$, with smallest certified pivot lower bound $\ge 3.49 \times 10^{-60} > 0$ (nearly $70$ orders of magnitude above interval rounding noise).
3. **Lower bound:** Computed entirely in exact `fractions.Fraction` arithmetic from exact integer vectors $w_9 \in \mathbb{Z}^{10}$ and $w_{10} \in \mathbb{Z}^{11}$ quantized at $10^{45}$ with exact enforced parity.
4. **Final square-root conversion:** Exact $50$-decimal-digit endpoints `lo_str`, `hi_str` are computed via `math.isqrt` and verified in pure exact `Fraction` arithmetic: $\text{Fraction}(\text{lo})^2 \le L^2 \le U^2 \le \text{Fraction}(\text{hi})^2$.

---

## 6. Physical Context: Angular Arc vs. Minimax CT Error

To illustrate the sharp phase transition from algebraic to logarithmic ill-posedness in clinical CT (e.g., weight-bearing knee CT and C-arm orthopedic fluoroscopy), the table below compares $\omega(\Phi, 10^{-3})$ across angular scan arcs $2\Phi$ at fixed sinogram noise $\delta = 10^{-3}$:

| Total scan arc $2\Phi$ | Missing wedge $\pi - 2\Phi$ | Active degrees $(m_1, m_2)$ | Minimax $L^2$ error $\omega(\Phi, 10^{-3})$ | Degradation vs. $180^\circ$ | Optimal $\alpha_* = \lambda_1^*/\lambda_2^*$ |
|---:|---:|---:|---:|---:|---:|
| $180^\circ$ ($\Phi = \pi/2$, full) | $0^\circ$ | $(183, 184)$ | $0.00541924$ | $1.00\times$ | $5.002 \times 10^{-7}$ |
| $150^\circ$ ($\Phi = 5\pi/12$) | $30^\circ$ | $(17, 18)$ | $0.05502903$ | $10.15\times$ | $4.057 \times 10^{-6}$ |
| **$120^\circ$ ($\Phi = \pi/3$, certified)** | **$60^\circ$** | **$(9, 10)$** | **$0.09483458$** | **$17.50\times$** | **$5.624 \times 10^{-6}$** |
| $90^\circ$ ($\Phi = \pi/4$) | $90^\circ$ | $(6, 7)$ | $0.13561140$ | $25.02\times$ | $4.332 \times 10^{-6}$ |
| $60^\circ$ ($\Phi = \pi/6$) | $120^\circ$ | $(4, 5)$ | $0.18011367$ | $33.24\times$ | $5.164 \times 10^{-6}$ |

Removing just $60^\circ$ of projection angles (a one-third reduction in angular coverage) collapses the resolvable Zernike degree from $m \approx 184$ to $m \approx 10$ and increases the information-theoretic minimum worst-case reconstruction error by $17.50\times$.

---

## 7. Verification and Runtime

Run with Python 3.12 stdlib + `mpmath==1.3.0` on a single CPU core:

```bash
OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1 \
  python3 -I evidence/physics/limited-angle-xray-ct-stability/Balllvin-1/run.py > output.txt
python3 -I tools/physics_claim.py \
  evidence/physics/limited-angle-xray-ct-stability/Balllvin-1/claim.json output.txt
```

Total single-core runtime is approximately $0.07\text{ s}$ with negligible memory footprint ($< 50\text{ MB}$), and the output is bit-for-bit deterministic.
