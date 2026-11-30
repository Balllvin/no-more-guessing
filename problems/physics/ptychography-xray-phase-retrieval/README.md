# Rigorous 22-Digit Certified Enclosure of the Infinite-Dimensional Local Stability Constant $C_{\mathrm{loc}}(f_1)$ for Continuous Gaussian-Windowed STFT / X-Ray Ptychography Phase Retrieval

## Result

For continuous Gaussian-windowed STFT / coherent X-ray ptychographic phase retrieval with normalized probe $\varphi(t) = 2^{1/4} e^{-\pi t^2}$ at the canonical bi-modal separated specimen $f_1(t) = \varphi(t - 1) + \varphi(t + 1)$ (Alaifari & Grohs 2021; Grohs & Rathmair 2019, 2022), the exact infinite-dimensional local (directional / Cramér–Rao) stability constant $C_{\mathrm{loc}}(f_1)$ is rigorously certified in 100-digit outward-rounded interval arithmetic (`mpmath.iv`, with exact `fractions.Fraction` outward decimal rounding and zero trusted floating-point steps) to lie in:

$$C_{\mathrm{loc}}(f_1) \in \bigl[9.818775929200304875366,\; 9.818775929200304875367\bigr],$$

an exact rational enclosure of width $10^{-21}$. Equivalently:
- The dominant nontrivial singular value of the infinite-dimensional Bargmann–Fock phase-conjugation operator $\mathcal{J}_1$ is certified to lie in
  $$\sigma_1(\mathcal{J}_1) \in \bigl[0.9792549112495438761334153942,\; 0.9792549112495438761334176684\bigr].$$
- The exact shot-noise X-ray radiation dose penalty $C_{\mathrm{loc}}(f_1)^2 / C_{\mathrm{loc}}(\varphi)^2 = (1 - \sigma_1(\mathcal{J}_1))^{-1}$ relative to a single connected scatterer ($C_{\mathrm{loc}}(\varphi) = \sqrt{2}$) is certified to lie in
  $$\frac{C_{\mathrm{loc}}(f_1)^2}{2} \in \bigl[48.2041803739216,\; 48.2041803739218\bigr].$$
- The true infinite-dimensional optimal instability mode strictly exceeds the rigid relative-phase perturbation $h_{\mathrm{rel}}(t) = i(\varphi(t - 1) - \varphi(t + 1))$ of Alaifari & Grohs ($C_{\sinh}(f_1) \in [9.157544637729409, 9.157544637729411]$) by **$+7.22\%$** (raising the worst-case variance / X-ray dose penalty from $41.93\times$ to $48.20\times$).

---

## 1. Mathematical Formulation & Bargmann–Fock Operator Reduction

Let $\varphi(t) := 2^{1/4} e^{-\pi t^2}$ ($\|\varphi\|_{L^2(\mathbb{R})} = 1$) and define the continuous STFT (ptychographic diffraction wavefield)
$$(V_\varphi f)(x, \omega) := \int_{\mathbb{R}} f(t)\,\overline{\varphi(t - x)}\,e^{-2\pi i \omega t}\,dt, \qquad \|V_\varphi f\|_{L^2(\mathbb{R}^2)} = \|f\|_{L^2(\mathbb{R})}.$$

Let $\mathcal{A}_\varphi(f) := |V_\varphi f| \in L^2(\mathbb{R}^2)$. Under Poisson photon counting $Y(x, \omega) \sim \operatorname{Poisson}(N_0 |V_\varphi f(x, \omega)|^2)$ (Thibault & Guizar-Sicairos 2012), the exact Fisher information quadratic form at $f \neq 0$ is
$$\mathcal{I}_{\mathrm{Fisher}}(f)[h, h] = N_0 \iint_{\mathbb{R}^2} \frac{\bigl(D|V_\varphi f|^2[h]\bigr)^2}{|V_\varphi f|^2}\,dx\,d\omega = 4 N_0\,\bigl\|D\mathcal{A}_\varphi(f)[h]\bigr\|_{L^2(\mathbb{R}^2)}^2,$$
where $D\mathcal{A}_\varphi(f)[h](x, \omega) = \operatorname{Re}\bigl(\frac{\overline{V_\varphi f(x,\omega)}}{|V_\varphi f(x,\omega)|} V_\varphi h(x, \omega)\bigr)$ a.e.

### Proposition 1 (Equivalence of Directional Limit and Derivative Norm)
For every $f \in L^2(\mathbb{R}) \setminus \{0\}$ and every $h \in L^2(\mathbb{R}) \setminus \{0\}$ satisfying $\operatorname{Re}\langle h, i f \rangle_{L^2} = 0$,
$$\lim_{\varepsilon \to 0^+} \frac{\inf_{\theta \in \mathbb{R}} \|f - e^{i\theta}(f + \varepsilon h)\|_{L^2(\mathbb{R})}}{\bigl\||V_\varphi f| - |V_\varphi(f + \varepsilon h)|\bigr\|_{L^2(\mathbb{R}^2)}} = \frac{\|h\|_{L^2(\mathbb{R})}}{\bigl\|D\mathcal{A}_\varphi(f)[h]\bigr\|_{L^2(\mathbb{R}^2)}}.$$

**Proof.** Since $\operatorname{Im}\langle f, h\rangle = -\operatorname{Re}\langle h, i f\rangle = 0$, the inner product $\langle f, f + \varepsilon h\rangle = \|f\|^2 + \varepsilon \operatorname{Re}\langle f, h\rangle$ is real and positive for all sufficiently small $\varepsilon > 0$. Hence the minimum over $\theta \in \mathbb{R}$ of $\|f - e^{i\theta}(f + \varepsilon h)\|^2 = \|f\|^2 + \|f + \varepsilon h\|^2 - 2\operatorname{Re}(e^{i\theta}\langle f, f + \varepsilon h\rangle)$ is attained at $\theta = 0$, giving $d(f, f + \varepsilon h) = \varepsilon \|h\|$ identically for small $\varepsilon > 0$. By the reverse triangle inequality, $|\varepsilon^{-1}(|V_\varphi(f + \varepsilon h)| - |V_\varphi f|)| \le |V_\varphi h| \in L^2(\mathbb{R}^2)$; because $V_\varphi f$ is real-analytic and nonzero a.e., pointwise convergence holds a.e. and Lebesgue's dominated convergence theorem yields $\varepsilon^{-1}\||V_\varphi(f + \varepsilon h)| - |V_\varphi f|\|_{L^2} \to \|D\mathcal{A}_\varphi(f)[h]\|_{L^2}$. $\square$

### Theorem 1 (Bargmann–Fock Parity Decomposition)
Let $\mathcal{F}^2(\mathbb{C})$ be the Bargmann–Fock space of entire functions with inner product $\langle F, G\rangle_{\mathcal{F}^2} = \iint_{\mathbb{C}} \overline{F(z)} G(z) e^{-\pi|z|^2}\,dA(z)$ and orthonormal monomial basis $e_n(z) = \pi^{n/2} z^n / \sqrt{n!}$ ($n \ge 0$). Under the unitary Bargmann transform $(\mathcal{B} f)(z) = 2^{1/4}\int_{\mathbb{R}} f(t) e^{-\pi t^2 + 2\pi t z - \frac{\pi}{2} z^2}\,dt$ with $z = x - i\omega$:
1. $V_\varphi f(x, \omega) = e^{-\pi i x\omega} e^{-\frac{\pi}{2}|z|^2} (\mathcal{B} f)(z)$ and $(\mathcal{B} f_a)(z) = 2 e^{-\frac{\pi}{2} a^2} \cosh(\pi a z)$.
2. Writing $H = \mathcal{B} h = \sum_{n=0}^\infty (x_n + i y_n) e_n$ with $x, y \in \ell^2(\mathbb{R})$ and $u_a(z) := \cosh(\pi a z)/\overline{\cosh(\pi a z)}$,
   $$\|D\mathcal{A}_\varphi(f_a)[h]\|_{L^2(\mathbb{R}^2)}^2 = \frac{1}{2}\langle x, (I + J_a) x\rangle + \frac{1}{2}\langle y, (I - J_a) y\rangle,$$
   where $J_a$ is the infinite real symmetric Hankel-type matrix
   $$(J_a)_{m,n} = \frac{\pi^{(m+n)/2}}{\sqrt{m!\,n!}}\,c_{m+n}(a), \qquad c_N(a) := \iint_{\mathbb{C}} u_a(z)\,\bar{z}^N\,e^{-\pi|z|^2}\,dA(z).$$
3. By $u_a(-z) = u_a(z)$ and $\overline{u_a(\bar{z})} = u_a(z)$, $c_N(a) = 0$ for odd $N$ and $c_{2k}(a) \in \mathbb{R}$. Hence $J_a = J_a^{\mathrm{even}} \oplus J_a^{\mathrm{odd}}$ decouples into even-mode ($m, n$ even) and odd-mode ($m, n$ odd) real symmetric blocks.
4. The global phase mode $F_a = \mathcal{B} f_a$ has purely real even coefficients $\gamma_{2k} \propto \pi^k a^{2k}/\sqrt{(2k)!}$, satisfies $J_a^{\mathrm{even}} \gamma = \gamma$ (eigenvalue $+1$), and $\operatorname{Re}\langle h, i f_a\rangle = 0 \iff y_{\mathrm{even}} \perp \gamma$. Therefore,
   $$C_{\mathrm{loc}}(f_a) = \sqrt{\frac{2}{\mu_{\min}(a)}}, \qquad \mu_{\min}(a) := \min\Bigl\{1 + \lambda_{\min}(J_a^{\mathrm{even}}),\; 1 + \lambda_{\min}(J_a^{\mathrm{odd}}),\; 1 - \lambda_2(J_a^{\mathrm{even}}),\; 1 - \lambda_1(J_a^{\mathrm{odd}})\Bigr\}.$$

**Proof.** In $\frac{\overline{V_\varphi f_a}}{|V_\varphi f_a|} V_\varphi h$, the phase $e^{-\pi i x\omega}$ cancels identically, leaving $e^{-\frac{\pi}{2}|z|^2}\frac{\overline{F_a(z)}}{|F_a(z)|} H(z)$. Expanding $(\operatorname{Re}\zeta)^2 = \frac{1}{2}|\zeta|^2 + \frac{1}{2}\operatorname{Re}(\zeta^2)$ yields $\|D\mathcal{A}_\varphi(f_a)[h]\|^2 = \frac{1}{2}\|H\|^2 + \frac{1}{2}\operatorname{Re}\iint_{\mathbb{C}} u_a(z) \overline{H(z)}^2 e^{-\pi|z|^2}\,dA(z)$. Since $J_a$ is real symmetric, $\operatorname{Re}((x - iy)^T J_a (x - iy)) = x^T J_a x - y^T J_a y$. Finally, $\mathcal{J}_a F_a = P_{\mathcal{F}^2}(\frac{F_a}{\overline{F_a}}\overline{F_a}) = F_a$ gives $J_a^{\mathrm{even}} \gamma = \gamma$, and $\operatorname{Re}\langle H, i F_a\rangle = \langle y_{\mathrm{even}}, \gamma\rangle$. $\square$

---

## 2. Exact Blaschke–$\operatorname{erfc}$ Series and Exact Infinite-Dimensional Hilbert–Schmidt Norm

### Theorem 2 (Exact Blaschke–$\operatorname{erfc}$ Generating Function for $c_{2k}$)
For $x = \operatorname{Re} z > 0$, setting $w = e^{2\pi i a y}$ ($|w| = 1$) and $r = e^{-2\pi a x} \in (0, 1)$, the phase symbol is a single Blaschke factor:
$$u_a(x + i y) = \frac{\cosh(\pi a(x + i y))}{\cosh(\pi a(x - i y))} = \frac{w + r}{1 + r w} = e^{-2\pi a x} + \sum_{m=1}^{\infty} (-1)^{m-1}\bigl(e^{-2\pi(m-1)a x} - e^{-2\pi(m+1)a x}\bigr) e^{2\pi i m a y}.$$
Integrating $y \in \mathbb{R}$ and $x > 0$ term by term yields the exact exponential generating function $G_a(w) := \sum_{k=0}^\infty \frac{c_{2k}(a)}{(2k)!} w^{2k} = H_a(w) + H_a(-w)$, where
$$H_a(w) = \frac{1}{2} e^{-\pi a^2 + a w}\operatorname{erfc}\!\left(-\frac{w}{2\sqrt{\pi}}\right) + \frac{1}{2}\sum_{p=1}^{\infty} (-1)^p\Bigl(e^{-\pi(2p+1)a^2 + a w} - e^{\pi(2p-1)a^2 - a w}\Bigr)\operatorname{erfc}\!\left(\sqrt{\pi} p a - \frac{w}{2\sqrt{\pi}}\right).$$
Consequently $c_{2k}(a) = 2 H_a^{(2k)}(0)$, and for each term $F(w) = e^{\alpha w}\operatorname{erfc}(b - \frac{w}{2\sqrt{\pi}})$ ($b \ge 0$), shifting the Fourier-Gaussian integral $e^{-u^2} = \pi^{-1/2}\int_{\mathbb{R}} e^{-s^2 + 2isu}\,ds$ by $s \mapsto s + i b$ gives the exact integral identity
$$F^{(N)}(0) = \alpha^N \operatorname{erfc}(b) + \frac{N e^{-b^2}}{\pi^{3/2}} \int_0^1 \int_{\mathbb{R}} \left(\alpha + \tau\frac{b - i s}{\sqrt{\pi}}\right)^{N-1} e^{-s^2}\,ds\,d\tau \qquad (N \ge 1).$$

From this identity, at $a = 1$, every term $p \ge P + 1$ ($P = 23$) satisfies (after verifying $((P+2)/P)^{N_{\max}-1} \le e^{4\pi(P+1)}$ in interval arithmetic)
$$|A_p^{(2k)}(0)| + |B_p^{(2k)}(0)| \le e^{-\pi(p-1)^2}\left[1 + \frac{2k \cdot 2^{2k-2}}{\pi}\left((p-1)^{2k-1} + \frac{(k-1)!}{\pi^k}\right)\right] =: U_p(2k).$$
With $r_P := e^{-\pi(2P+1)}((P+1)/P)^{2 K_{\max} - 1} < 1/2$, the full infinite tail $p \ge P + 1$ is bounded by $2 U_{P+1}(2k)/(1 - r_P) < 4.71 \times 10^{-190}$ for all $0 \le k \le 160$.

### Theorem 3 (Exact Closed-Form Infinite-Dimensional Hilbert–Schmidt Norm)
Summing the Bargmann reproducing kernel $\sum_{m=0}^\infty \overline{e_m(z)} e_m(w) = e^{\pi \bar{z} w}$ twice gives
$$\|\mathcal{J}_a\|_{\mathrm{HS}}^2 = \sum_{m, n = 0}^\infty (J_a)_{m,n}^2 = \iint_{\mathbb{C}}\iint_{\mathbb{C}} u_a(z)\,\overline{u_a(w)}\,e^{2\pi \bar{z} w - \pi|z|^2 - \pi|w|^2}\,dA(z)\,dA(w).$$
Inserting the Blaschke Fourier series $u_a(x + i y) = \sum_{m \in \mathbb{Z}} \hat{u}_m(x) e^{2\pi i m a y}$ and changing to $s = (y_1 + y_2)/2$, $d = y_1 - y_2$, the $s$-integral yields $\delta(x_1 - x_2 + (m - \ell)a)$ and the $d$-integral evaluates to $e^{-\pi(x_1 - \ell a)^2}$, leaving the exact 1D piecewise-Gaussian sum
$$\|\mathcal{J}_a\|_{\mathrm{HS}}^2 = \sum_{m, \ell \in \mathbb{Z}} T_{m, \ell}, \qquad T_{m, \ell} := e^{-\pi(m - \ell)^2 a^2}\int_{\mathbb{R}} \hat{u}_m(x)\,\hat{u}_\ell\bigl(x + (m - \ell) a\bigr)\,e^{-\pi(x - \ell a)^2}\,dx.$$
Because $\operatorname{supp}(\hat{u}_m) \subseteq (0, \infty)$ for $m \ge 1$ and $\subseteq (-\infty, 0)$ for $m \le -1$, $T_{m, \ell} = 0$ identically whenever $m\ell < 0$. By symmetry $T_{m,\ell} = T_{\ell, m} = T_{-m, -\ell}$, every pair in shell $M_0 = \max(|m|, |\ell|) \ge 2$ satisfies $|T_{m, \ell}| \le \frac{1}{2} e^{-\pi a^2 (M_0 - 1)^2}$, and each shell has exactly $4 M_0 + 2$ nonzero pairs, giving the rigorous tail bound
$$\sum_{\max(|m|, |\ell|) > K_{\mathrm{HS}}} |T_{m, \ell}| \le \sum_{M_0 = K_{\mathrm{HS}} + 1}^{\infty} (2 M_0 + 1) e^{-\pi a^2 (M_0 - 1)^2} \le \frac{(2 K_{\mathrm{HS}} + 3) e^{-\pi a^2 K_{\mathrm{HS}}^2}}{1 - \frac{2K_{\mathrm{HS}}+5}{2K_{\mathrm{HS}}+3} e^{-\pi a^2 (2K_{\mathrm{HS}}+1)}}.$$
At $a = 1$ and $K_{\mathrm{HS}} = 6$, this tail bound is $< 1.15 \times 10^{-48}$, certifying $\|\mathcal{J}_1\|_{\mathrm{HS}}^2 = 2.1182702414982133410\ldots$ to 48+ digits.

---

## 3. Rigorous Infinite-Dimensional Spectral Certification in `run.py`

All proof steps execute in 100-digit outward-rounded `mpmath.iv` interval arithmetic. Floating-point `mpmath.mp` is used strictly as an untrusted oracle to suggest trial eigenvectors; every bound is independently certified in `mpmath.iv`:

1. **Custom outward-rounded `iv_erfc(x)`:** Uses only `iv.exp`, `iv.sqrt`, `iv.pi`, and interval arithmetic: positive-term Kummer/Dawson series with proved geometric remainder for $0 < x \le 5$, and Laplace's Stieltjes continued fraction (where even and odd convergents $C_{2m}(x) < \sqrt{\pi} e^{x^2}\operatorname{erfc}(x) < C_{2m+1}(x)$ strictly bracket the exact value) for $x > 5$.
2. **Global sector dominance & spectral gap ($\lambda_2(J_1^{\mathrm{odd}}) < \beta$):** Subtracting the finite 30-mode squared Hilbert–Schmidt norm $\|\mathcal{J}_1^{(30)}\|_{\mathrm{HS}}^2$ ($N_0 = 15$ even + $15$ odd modes) from $\|\mathcal{J}_1\|_{\mathrm{HS}}^2$ certifies the full infinite-dimensional operator tail norm $\|\mathcal{E}_{30}\|_{\mathrm{op}} \le \|\mathcal{E}_{30}\|_{\mathrm{HS}} \le 0.04962915$. Four interval Cholesky SPD factorizations on the $15 \times 15$ blocks (using rank-1 deflation $\mu I - A + u u^T \succ 0 \implies \lambda_2(A) < \mu$ by Courant–Fischer, where zero-padding adds only zero eigenvalues inside $(-0.05, 0.05)$) together with Weyl's inequality certify globally on $L^2(\mathbb{R})$:
   - $\lambda_{\min}(J_1^{\mathrm{odd}}) > -0.29963$, $\lambda_2(J_1^{\mathrm{odd}}) < \beta := 0.09963$,
   - $\lambda_{\min}(J_1^{\mathrm{even}}) > -0.09963$, $\lambda_2(J_1^{\mathrm{even}}) < 0.39963$.
   Since $1 - \rho_{\mathrm{lo}} < 0.02075 < 0.60037$, this proves $\mu_{\min}(1) = 1 - \lambda_1(J_1^{\mathrm{odd}})$ globally on all of $L^2(\mathbb{R})$.
3. **22-digit enclosure via Rayleigh–Ritz + Temple's inequality + one-line off-diagonal tail bound:** For an explicit $M = 50$ odd-mode test vector $\tilde{v}$, Rayleigh–Ritz certifies $\lambda_1(J_1^{\mathrm{odd}}) \ge \rho = \tilde{v}^T J_1^{\mathrm{odd}} \tilde{v} / \|\tilde{v}\|^2$. For the residual $r^2 = \|\mathcal{J}_1^{\mathrm{odd}} \tilde{v} - \rho \tilde{v}\|^2 / \|\tilde{v}\|^2$, rows $i < K = 110$ are summed directly in `mpmath.iv` ($r_{\mathrm{fin}}^2 \le 2.01 \times 10^{-24}$), while rows $i \ge K$ are bounded analytically via the one-line $|u_1(z)| = 1$ estimate
   $$|c_{2k}(1)| \le \iint_{\mathbb{C}} |z|^{2k} e^{-\pi|z|^2}\,dA(z) = \frac{k!}{\pi^k} \implies |(J_1)_{2i+1, 2j+1}| \le b_{i,j} := \frac{(i+j+1)!}{\sqrt{(2i+1)!\,(2j+1)!}},$$
   whose ratio $b_{i+1,j}/b_{i,j} \le (K + j + 2)/(2K + 2) =: q_j < 1$ yields $r_{\mathrm{tail}}^2 \le 1.57 \times 10^{-32}$ by Minkowski's inequality. Temple's inequality $\lambda_1(J_1^{\mathrm{odd}}) \le \rho + r^2/(\rho - \beta)$ certifies $\sigma_1(\mathcal{J}_1)$ to width $2.3 \times 10^{-24}$ and $C_{\mathrm{loc}}(f_1) = \sqrt{2/(1 - \sigma_1(\mathcal{J}_1))}$ to width $5.4 \times 10^{-22}$, outward-rounded in exact `Fraction` arithmetic to the claimed 21-decimal interval.

---

## 4. Physical Implications for Coherent X-Ray Ptychography of Cartilage & Bone

In synchrotron X-ray ptychographic nanotomography of articular cartilage and subchondral bone (Dierolf et al. 2010), micro-cracks, tidemark clefts, and marrow-trabecular interfaces create separated scattering structures of gap $2a$ relative to the X-ray probe width. Evaluating the exact infinite-dimensional operator across half-separations $a \in [0.25, 1.50]$ reveals two quantitative design rules:

| Half-separation $a$ | Gap $2a$ (probe widths) | $\sigma_1(\mathcal{J}_a)$ | Rigid-twist $C_{\sinh}(f_a)$ | Exact $C_{\mathrm{loc}}(f_a)$ | Phase-warping excess | Shot-noise X-ray dose penalty $(1-\sigma_1)^{-1}$ |
|---:|---:|---:|---:|---:|---:|---:|
| `0.00` | `0.00` | `0.000000` | `1.414214` | `1.414214` | `0.00%` | `1.00x` |
| `0.25` | `0.50` | `0.193863` | `1.575108` | `1.575108` | `0.00%` | `1.24x` |
| `0.50` | `1.00` | `0.637153` | `2.326394` | `2.347758` | `+0.92%` | `2.76x` |
| `0.75` | `1.50` | `0.899880` | `4.230035` | `4.469448` | `+5.66%` | `9.99x` |
| **`1.00`** | **`2.00`** | **`0.979255`** | **`9.157545`** | **`9.818776`** | **`+7.22%`** | **`48.20x`** |
| `1.25` | `2.50` | `0.996865` | `24.098600` | `25.258275` | `+4.81%` | `318.99x` |
| `1.50` | `3.00` | `0.999675` | `76.724266` | `78.496179` | `+2.31%` | `3080.83x` |

1. **Exponential dose cliff & beam-width selection:** Widening the coherent X-ray probe by $2\times$ across a gap from $a = 1.0$ to $a = 0.5$ cuts the shot-noise radiation dose required for equal phase-reconstruction precision from **$48.20\times$** to **$2.76\times$** (a **$17.5\times$ dose reduction**), whereas focusing the probe $33\%$ tighter ($a = 1.0 \to 1.5$) explodes the dose penalty from $48.2\times$ to **$3{,}081\times$**.
2. **Peak non-rigid phase-warping instability at $a = 1$:** The excess of $C_{\mathrm{loc}}(f_a)$ over the rigid relative-phase mode $C_{\sinh}(f_a)$ peaks around $a = 1$ ($+7.22\%$), showing that worst-case reconstruction errors in coherent X-ray ptychography do not merely shift relative phase rigidly between disconnected structures, but deform the phase smoothly across the low-intensity interference trough to minimize diffraction-amplitude contrast.

---

## 5. Reproduction and Verification

Single-core execution time is approximately **6.1 seconds** with peak RSS under **60 MB** (Python 3.12 stdlib + `mpmath==1.3.0`, zero network or forbidden imports):

```bash
OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1 \
  python3 -I evidence/physics/ptychography-xray-phase-retrieval/Balllvin-1/run.py > output.txt

python3 -I tools/physics_claim.py \
  evidence/physics/ptychography-xray-phase-retrieval/Balllvin-1/claim.json output.txt
```
