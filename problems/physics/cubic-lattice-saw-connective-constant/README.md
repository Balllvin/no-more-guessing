# Certified Two-Sided Bounds on the Connective Constant of Self-Avoiding Walks on $\mathbb{Z}^3$

## Summary of Results

Let $c_n$ be the number of $n$-step directed self-avoiding walks (SAWs) on the simple cubic lattice $\mathbb{Z}^3$ starting at the origin ($c_1 = 6, c_2 = 30, c_3 = 150, c_4 = 726, \dots$), and let $\mu_3 = \lim_{n \to \infty} c_n^{1/n} = \inf_{n \ge 1} c_n^{1/n}$ be the connective constant.

The self-contained program `run.py` computes and rigorously certifies the two-sided rational enclosure:

$$\mu_3 \in \left[\frac{1250000000}{272665777},\; \frac{236821229}{50000000}\right] \approx [4.58436704,\; 4.73642458],$$

which lies strictly inside the claimed interval `["4.58436", "4.73643"]` in `claim.json`. Both endpoints strictly improve the best previously proved bounds:

| Bound | Previous Record | This Work (`claim.json`) | Exact Certified Output (`run.py`) | Improvement |
| :--- | :--- | :--- | :--- | :--- |
| Lower bound | $4.572140$ (Hara, Slade & Sokal, 1993/1995) | $4.58436$ | $1250000000/272665777 \approx 4.58436704$ | $+0.012227$ |
| Upper bound | $4.7387$ (Pönitz & Tittmann, 2000) | $4.73643$ | $236821229/50000000 = 4.73642458$ | $-0.002275$ |

For reference, the best non-rigorous numerical estimate is $\mu_3 \approx 4.684039931(27)$ (Clisby, 2013).

No floating-point result is trusted in the certification of either endpoint. Floating-point arithmetic is used only to propose candidate numerical certificates (approximate matrix inverses, potential vectors, and Perron eigenvectors); every inequality required by the theorems is verified independently in outward-rounded interval arithmetic (`mpmath.iv`), exact `int64` arithmetic with explicit runtime overflow guards, or arbitrary-precision Python `int` arithmetic.

---

## Part 1: Rigorous Proof of the Lower Bound

### 1.1 Chronological Loop Erasure on Non-Reversing Walks

Let $\mathcal{W}_{\mathrm{NRW}}$ be the set of all non-reversing walks (NRWs) $\omega = (\omega_0, \omega_1, \dots, \omega_N)$ on $\mathbb{Z}^3$ with $\omega_0 = 0$, $\|\omega_{t+1} - \omega_t\|_1 = 1$, and $\omega_{t+1} \ne \omega_{t-1}$ for all $1 \le t < N$. Its generating function is

$$W_{\mathrm{NRW}}(z) = \sum_{\omega \in \mathcal{W}_{\mathrm{NRW}}} z^{|\omega|} = 1 + \frac{6z}{1 - 5z}, \qquad 0 < z < \frac{1}{5},$$

which diverges as $z \uparrow \frac{1}{5}$.

For any $\omega \in \mathcal{W}_{\mathrm{NRW}}$, chronological loop erasure produces a self-avoiding walk $\eta = \mathrm{LE}(\omega) = (\eta_0, \eta_1, \dots, \eta_m)$ with $\eta_0 = 0$ and $\eta_m = \omega_N$. Let $0 \le t_0 < t_1 < \dots < t_m \le N$ be the last visit times along $\omega$ to $\eta_0, \eta_1, \dots, \eta_m$ respectively (specifically, $t_0$ is the last visit to $\eta_0$; for $i \ge 1$, the step immediately following $t_{i-1}$ must be $\eta_{i-1} \to \eta_i$ because it is never erased, and $t_i \ge t_{i-1}+1$ is the last visit to $\eta_i$). This decomposes $\omega$ uniquely and length-preservingly as

$$\omega = \gamma^{(0)} \circ e_1 \circ \gamma^{(1)} \circ e_2 \circ \dots \circ e_m \circ \gamma^{(m)}, \qquad e_i = (\eta_{i-1} \to \eta_i),$$

where for each $i \in \{1, \dots, m-1\}$, the subwalk $\gamma^{(i)}$ is an NRW loop from $\eta_i$ to $\eta_i$ (possibly of length $0$) such that:
1. $\gamma^{(i)}$ never visits $\{\eta_0, \dots, \eta_{i-1}\}$ (which in particular forbids its first step from reversing $e_i$);
2. if $|\gamma^{(i)}| \ge 1$, its last step is not $-e_{i+1}$ (so concatenating $e_{i+1}$ preserves non-reversal).

Similarly, $\gamma^{(0)}$ is an unrestricted NRW loop at $0$, and $\gamma^{(m)}$ is an NRW loop at $\eta_m$ avoiding $\{\eta_0, \dots, \eta_{m-1}\}$.

### 1.2 Finite-History Relaxation and Telescoping Potential

Fix $k = 9$. For any $m$-step SAW $\eta = (\eta_0, \dots, \eta_m)$ with $m \ge k + 1$ and any $i \in \{k, \dots, m-1\}$, let $A_i = \{\eta_{i-1}, \dots, \eta_{i-k}\} \subseteq \{\eta_0, \dots, \eta_{i-1}\}$. Dropping the avoidance of $\{\eta_0, \dots, \eta_{i-k-1}\}$ only enlarges the set of valid loops $\gamma^{(i)}$ and therefore only increases the sum of nonnegative weights $z^{|\gamma^{(i)}|}$. By translation and octahedral ($O_h$) invariance, the resulting generating function of NRW loops at $\eta_i$ avoiding $A_i$ and compatible with outgoing step $e_{i+1}$ depends only on the $O_h$-equivalence class $u_i$ of the $k$-step trailing segment $(\eta_i, \eta_{i-1}, \dots, \eta_{i-k})$ and the valid extension $e_{i+1}$, which transitions $u_i$ to the next equivalence class $u_{i+1}$ of $(\eta_{i+1}, \eta_i, \dots, \eta_{i-k+1})$. Denote this exact loop generating function by $L_k(u_i \to u_{i+1}; z)$.

Let $G_k = (V_k, E_k)$ be the finite directed graph whose vertices $V_k$ are the $O_h$-equivalence classes of $k$-step SAWs ($|V_9| = 39{,}640$) and whose directed edges $E_k$ are all valid 1-step self-avoiding extensions $u \to v$ ($|E_9| = 188{,}332$). Every coefficient of $L_k(u \to v; z)$ is a nonnegative integer, so $L_k(u \to v; z) \le L_k(u \to v; 1/5)$ for all $z \in (0, 1/5)$. Likewise, for $i < k$ and $i = m$, the loop factor is bounded by the unrestricted NRW return generating function $G_{\mathrm{NRW}}(0, 0; 1/5) < \infty$.

**Theorem 1 (Telescoping Potential Lower Bound).** *Suppose there exist positive real numbers $\phi(u) > 0$ ($u \in V_k$) and $\Lambda > 0$ such that for every directed edge $(u \to v) \in E_k$,*

$$L_k(u \to v; 1/5) \frac{\phi(v)}{\phi(u)} \le \Lambda.$$

*Then $\mu_3 \ge 5 / \Lambda$.*

*Proof.* For any $m$-step SAW $\eta$ with $m \ge k + 1$ and any $z \in (0, 1/5)$,

$$\prod_{i=k}^{m-1} L_k(u_i \to u_{i+1}; z) \le \frac{\phi(u_k)}{\phi(u_m)} \prod_{i=k}^{m-1} \left(L_k(u_i \to u_{i+1}; 1/5)\frac{\phi(u_{i+1})}{\phi(u_i)}\right) \le \frac{\phi_{\max}}{\phi_{\min}}\,\Lambda^{m-k}.$$

Summing over all SAWs $\eta$ yields

$$W_{\mathrm{NRW}}(z) \le C_0 + C_1 \sum_{m=k+1}^{\infty} c_m (z\Lambda)^m$$

for finite constants $C_0, C_1$ depending only on $k$, $G_{\mathrm{NRW}}(0, 0; 1/5)$, and $\phi_{\max}/\phi_{\min}$. Since $W_{\mathrm{NRW}}(z) \to \infty$ as $z \uparrow 1/5$, the radius of convergence $1/\mu_3$ of $\sum c_m x^m$ cannot exceed $\Lambda / 5$. Hence $\mu_3 \ge 5/\Lambda$. $\square$

### 1.3 Exact 4-Term Identity for the NRW Green's Function

Index the six unit lattice steps $e_0, \dots, e_5 \in \{\pm \hat{x}, \pm \hat{y}, \pm \hat{z}\}$ with opposite direction $-a$. Let $M \in \{0, 1\}^{6 \times 6}$ be the non-reversal matrix $M_{a,b} = 1 - \delta_{b,-a} = (\mathbf{1}\mathbf{1}^T - P_{\mathrm{opp}})_{a,b}$. For $0 < z < 1/5$ and $x \in \mathbb{Z}^3$, define the $6 \times 6$ NRW Green's function matrix $H(x; z)$ whose $(a, b)$ entry is the generating function of NRWs of length $r \ge 0$ from $0$ to $x$ whose first step (if $r \ge 1$) is not $-a$, and whose last step is $b$ (with $r = 0$ contributing $\delta_{x,0}\delta_{a,b}$). In Fourier space, with $D(k) = \mathrm{diag}(e^{ik\cdot e_a})_{a=0}^5$,

$$\widehat{H}(k; z) = (I - z M D(k))^{-1} = \big(B(k; z) - z\mathbf{1}(\mathbf{1}^T D(k))\big)^{-1},$$

where $B(k; z) = I + z P_{\mathrm{opp}} D(k)$ is $2 \times 2$ block-diagonal on the three coordinate pairs $(+e_j, -e_j)$ with constant block determinant $1 - z^2$ and inverse $B(k; z)^{-1} = \frac{1}{1-z^2}(I - z P_{\mathrm{opp}} D(k))$. Applying the Sherman–Morrison formula gives

$$\widehat{H}(k; z) = B(k; z)^{-1} + \frac{z\, B(k; z)^{-1} \mathbf{1}\,\mathbf{1}^T D(k) B(k; z)^{-1}}{1 - z\,\mathbf{1}^T D(k) B(k; z)^{-1} \mathbf{1}}.$$

Direct evaluation of the scalar denominator gives

$$1 - z\,\mathbf{1}^T D(k) B(k; z)^{-1} \mathbf{1} = \frac{1 + 5z^2 - 2z(\cos k_1 + \cos k_2 + \cos k_3)}{1 - z^2}.$$

Let $w(z) = z / (1 + 5z^2) \in (0, 1/6)$ and let $G_{\mathrm{SRW}}(y; w) = \frac{1}{(2\pi)^3} \int_{[-\pi,\pi]^3} \frac{e^{-ik\cdot y}}{1 - 2w(\cos k_1 + \cos k_2 + \cos k_3)}\,dk$ be the simple random walk Green's function on $\mathbb{Z}^3$. Inverse Fourier transformation and letting $z \uparrow 1/5$ (so $w(z) \uparrow 1/6$) by Monotone Convergence yields the exact identity at $z = 1/5$:

$$H(x; 1/5)_{a,b} = \frac{25}{24}\delta_{x,0}\delta_{a,b} - \frac{5}{24}\delta_{x,e_b}\delta_{a,-b} + \frac{25}{144}\Big[G(x - e_b) - \tfrac{1}{5}G(x) - \tfrac{1}{5}G(x + e_a - e_b) + \tfrac{1}{25}G(x + e_a)\Big],$$

where $G(y) := G_{\mathrm{SRW}}(y; 1/6)$.

### 1.4 Self-Contained Interval Enclosure of $G_{\mathrm{SRW}}(l, m, n; 1/6)$

For $0 < w < 1/6$, writing $(1 - 2w\sum_{j=1}^3 \cos k_j)^{-1} = \frac{1}{2w}\int_0^\infty e^{-u/(2w) + u\sum \cos k_j}\,du$, applying Fubini's theorem with the modified Bessel function $I_m(u) = \frac{1}{2\pi}\int_{-\pi}^\pi e^{u\cos\theta - im\theta}\,d\theta \ge 0$, and letting $w \uparrow 1/6$ by Monotone Convergence yields

$$G(l, m, n) = 3 \int_0^\infty e^{-3u} I_{|l|}(u) I_{|m|}(u) I_{|n|}(u)\,du = 3 \int_0^\infty g_{|l|}(u) g_{|m|}(u) g_{|n|}(u)\,du,$$

where $g_m(u) := e^{-u} I_m(u) = \frac{1}{\pi}\int_0^\pi e^{-u(1-\cos\theta)}\cos(m\theta)\,d\theta$. By $O_h$ symmetry we may take $l \ge m \ge n \ge 0$; for $k = 9$, all needed shifts have $l + m + n \le 11$ ($83$ orbits). We split the integral at $U = 64$:

1. **Finite part $[0, 64]$ via composite Simpson's rule.** Each point value $g_m(u)$ is enclosed in `mpmath.iv` (`dps = 25`) using the all-positive power series $I_m(u) = \sum_{r=0}^{R-1} \frac{(u/2)^{m+2r}}{r!(m+r)!}$ plus its explicit geometric tail bound. On any subinterval $[a, b]$ with half-width $h = (b-a)/2$ (exact dyadic endpoints), Simpson's error is bounded by $\frac{h^5}{90} \sup_{u \in [a,b]} |f^{(4)}(u)|$ where $f(u) = 3 g_l g_m g_n$. Differentiating $g_m(u) = \frac{1}{\pi}\int_0^\pi e^{-u(1-\cos\theta)}\cos(m\theta)\,d\theta$ under the integral sign gives:
   - $|g_m(u)| \le g_0(u) \le g_0(a)$ for $u \ge a$ (since $g_0'(u) = g_1(u) - g_0(u) < 0$);
   - for $r \ge 1$ and $u \ge a > 0$, using $x^r e^{-ux/2} \le (2r/(eu))^r$ on $x = 1 - \cos\theta \in [0, 2]$,
     $$|g_m^{(r)}(u)| \le \min\!\left(2^r,\; \left(\frac{2r}{eu}\right)^r\right) g_0(u/2) \le \min\!\left(2^r,\; \left(\frac{2r}{ea}\right)^r\right) g_0(a/2).$$
   Leibniz's rule over $r_1 + r_2 + r_3 = 4$ gives an explicit rigorous bound on $|f^{(4)}(u)|$ on each subinterval.

2. **Tail $[64, \infty)$ via the Poisson–Hankel expansion.** From the elementary Poisson integral $I_m(u) = \frac{(u/2)^m}{\sqrt{\pi}\,\Gamma(m+1/2)} \int_{-1}^1 e^{ut}(1-t^2)^{m-1/2}\,dt$ (verified term by term via the Beta integral), substituting $t = 1 - s/u$ yields

   $$g_m(u) = \frac{1}{\sqrt{2\pi u}\,\Gamma(m+1/2)} \int_0^{2u} e^{-s} s^{m-1/2}\left(1 - \frac{s}{2u}\right)^{m-1/2} ds.$$

   Splitting $[0, 2u] = [0, u] \cup [u, 2u]$ and applying Taylor's theorem with Lagrange remainder of order $K \ge \max(l, m, n, 11)$ to $(1 - x)^{m-1/2}$ on $x = s/(2u) \in [0, 1/2]$ (where $(1-\xi)^{m-K-3/2} \le 2^{K+3/2-m}$) yields

   $$g_m(u) = \frac{1}{\sqrt{2\pi u}}\left(\sum_{j=0}^{K} \frac{c_j(m)}{u^j} + R_{m,K}(u)\right), \qquad c_j(m) = (-1)^j \frac{\prod_{r=1}^j (4m^2 - (2r-1)^2)}{8^j j!},$$

   with explicit remainder bound $|R_{m,K}(u)| \le C_{m,K} u^{-(K+1)}$ for all $u \ge U \ge 2(m + K + 1)$, combining:
   - the Lagrange remainder $|c_{K+1}(m)| 2^{K+3/2-m} u^{-(K+1)}$ on $[0, u]$,
   - the $[u, 2u]$ tail $\le \frac{e^{-u} (2u)^{m+1/2}}{(m+1/2)\Gamma(m+1/2)}$ (valid for both $m = 0$ via $s^{-1/2} \le u^{-1/2}$ and $m \ge 1$ via $s^{m-1/2} \le (2u)^{m-1/2}$), and
   - the subtracted $[u, \infty)$ tails of each polynomial term, bounded using $\int_u^\infty e^{-s} s^p\,ds \le 2 u^p e^{-u}$ for $u \ge 2p$.

   Multiplying the three series and integrating $\int_U^\infty u^{-3/2-d}\,du = U^{-1/2-d}/(d+1/2)$ termwise in `mpmath.iv` gives enclosures of width $\approx 6.8 \times 10^{-9}$ for all $83$ Green's function orbits. Runtime assertions also confirm the discrete Laplace identities at $(0,0,0)$, $(1,0,0)$, and $(1,1,0)$.

### 1.5 Exact Block Schur Complement and Integer Verification

For a set $A = \{x_1, \dots, x_k\}$ of $k$ excluded past vertices ($0 \notin A$), decomposing every NRW from $0$ to $x_j \in A$ at its first visit to $A$ gives $B_{0A}(z) = F_{0A}(z) B_{AA}(z)$, where $B_{0A} \in \mathbb{R}^{6 \times 6k}$, $B_{A0} \in \mathbb{R}^{6k \times 6}$, and $B_{AA} = [H(x_j - x_i)]_{i,j=1}^k \in \mathbb{R}^{6k \times 6k}$. Hence the taboo Green's function avoiding $A$ is $H_{\mathrm{excl}\,A}(0; z) = H(0; z) - B_{0A}(z) B_{AA}(z)^{-1} B_{A0}(z)$ whenever $B_{AA}(z)$ is invertible, and for incoming step $0$ ($+\hat{x}$) and outgoing step $d \in \{0, 2, 3, 4, 5\}$,

$$L_k(A, d; 1/5) = \big(H_{\mathrm{excl}\,A}(0; 1/5)\,M\big)_{0, d} = (H(0)M)_{0, d} - u^T B_{AA}^{-1} v_d,$$

where $u^T = (B_{0A})_{0,:}$ and $v_d = (B_{A0} M)_{:, d}$.

To certify $L_k(A, d; 1/5)$ without floating-point trust:
1. Each `mpmath.iv` entry of $H(x; 1/5)$ is enclosed by an exact integer midpoint and radius at scale $S = 2^{25}$, so $B_{AA} \in \frac{1}{S}[B_{\mathrm{mid}} - B_{\mathrm{rad}}, B_{\mathrm{mid}} + B_{\mathrm{rad}}]$.
2. A floating-point approximate inverse $R$ is rounded to an exact integer matrix $R_{\mathrm{int}} \in \mathbb{Z}^{6k \times 6k}$ (at scale $S$).
3. Using exact `int64` arithmetic (with explicit runtime overflow assertions verifying that every product sum is strictly below $2^{62}$), we compute the exact upper bound on the residual matrix norm:
   $$\eta := \|I - R B_{AA}\|_\infty \le \frac{1}{S^2} \max_i \sum_j \Big(|S^2 \delta_{ij} - (R_{\mathrm{int}} B_{\mathrm{mid}})_{ij}| + (|R_{\mathrm{int}}| B_{\mathrm{rad}})_{ij}\Big).$$
   Across all $39{,}640$ nodes we obtain $\eta \le 3.71 \times 10^{-6} < 1$, which rigorously proves by the Neumann series that $B_{AA}(1/5)$ (and by continuity $B_{AA}(z)$ for $z$ near $1/5$) is invertible and $\|B_{AA}^{-1} - R\|_\infty \le \frac{\eta}{1-\eta}\|R\|_\infty$.
4. The quadratic form $u^T R v_d$ and its interval error bound are evaluated in exact Python `int` arithmetic, yielding an exact integer upper bound $L_{\mathrm{hi}}(u \to v) / 10^9 \ge L_k(u \to v; 1/5)$ on every edge.
5. Howard's policy iteration computes a candidate potential, which is rounded to strictly positive integers $\phi_{\mathrm{int}}(u) \ge 1$. Finally, `run.py` asserts in exact arbitrary-precision Python `int` arithmetic that
   $$L_{\mathrm{hi}}(u \to v)\,\phi_{\mathrm{int}}(v)\,Q_L \le P_L \cdot 10^9 \cdot \phi_{\mathrm{int}}(u)$$
   for all $188{,}332$ edges ($Q_L = 10^9$), certifying $\mu_3 \ge \frac{5 Q_L}{P_L} = \frac{1250000000}{272665777} \approx 4.58436704$.

---

## Part 2: Rigorous Proof of the Upper Bound

### 2.1 Generalized Subset-Memory Walk Automaton

Let $\mathcal{D} = \{\pm \hat{x}, \pm \hat{y}, \pm \hat{z}\}$. A finite-memory walk automaton maintains a finite set $S_t \subset \mathbb{Z}^3 \setminus \{0\}$ of remembered relative offsets of previously visited vertices (shifted so the current tip is at $0$), together with optional metadata (here, ages). Starting from $S_1 = \{(-1, 0, 0)\}$ after the first step $(0, 0, 0) \to (1, 0, 0)$:
- On a candidate step $e \in \mathcal{D}$, if $e \in S_t$, the transition is forbidden.
- Otherwise, the shifted history $((S_t \cup \{0\}) - e)$ is pruned by a deterministic rule that retains a subset $S_{t+1} \subseteq (S_t \cup \{0\}) - e$.

**Lemma (Soundness of Arbitrary Subset Pruning).** *For any $n$-step SAW $\omega = (\omega_0, \dots, \omega_n)$ with $\omega_1 - \omega_0 = (1, 0, 0)$, the automaton accepts $\omega$, and at every step $t \ge 1$ we have $S_t \subseteq \{\omega_0 - \omega_t, \dots, \omega_{t-1} - \omega_t\}$.*

*Proof.* By induction on $t$. At $t = 1$, $S_1 = \{(-1, 0, 0)\} = \{\omega_0 - \omega_1\}$. Assuming the inclusion at step $t$, because $\omega$ is self-avoiding, $e = \omega_{t+1} - \omega_t \notin \{\omega_0 - \omega_t, \dots, \omega_{t-1} - \omega_t\} \supseteq S_t$, so step $e$ is allowed and $S_{t+1} \subseteq (S_t \cup \{0\}) - e \subseteq \{\omega_0 - \omega_{t+1}, \dots, \omega_t - \omega_{t+1}\}$. $\square$

### 2.2 Selective-Shell Automaton ($L = 14$ + $d_1 \le 3$ on Shell $16$) and $O_h$ Reduction

Each remembered vertex carries its integer age $a \ge 1$ since last visit (always distinct because the walk never revisits a remembered vertex). After shifting by $-e$ and incrementing ages ($a \mapsto a + 1$), the newly vacated origin $-e$ is recorded with age $1$, and any older vertex $(u, a)$ ($a \ge 2$) is retained if and only if:
- $a + \|u\|_1 \le 14$ (which forbids all loops of length $\le 14$, matching Pönitz & Tittmann's $L = 14$ automaton), **or**
- $a + \|u\|_1 = 16$, $\|u\|_1 \le 3$, and $u \ne -\|u\|_1 e$ (retaining vertices on the length-$16$ loop boundary within $L_1$-distance $3$ that are not colinear behind the blocked previous vertex $-e$).

Because $a + \|u\|_1$ is always even and every retained vertex satisfies $\|u\|_1 \le 7$ and $2 \le a \le 15$, each vertex-age pair packs injectively into 16 bits. At every transition, the unique age-$1$ vertex $-e$ is mapped to $(-1, 0, 0)$ (stored implicitly) and the remaining vertices are canonicalized under the $8$-element subgroup of $O_h$ stabilizing $(-1, 0, 0)$. Breadth-first exploration from the initial state yields $n = 3{,}240{,}584$ canonical states and a transition matrix $M \in \mathbb{Z}_{\ge 0}^{n \times n}$ with at most $5$ nonzero entries per row (each state has out-degree $\le 5$ because reversing to $(-1, 0, 0)$ is always forbidden). By $6$-fold symmetry of the first step, the number of $m$-step SAWs satisfies

$$c_m \le 6 \cdot (M^{m-1} \mathbf{1})_0 \qquad \text{for all } m \ge 1.$$

Because all loops of length $\le 14$ are forbidden and $\mathbb{Z}^3$ is bipartite (no odd-length loops), this bound must hold with exact equality for $1 \le m \le 15$. As a runtime integrity check, `run.py` computes $6 \cdot (M^{m-1} \mathbf{1})_0$ in exact `int64` arithmetic for $m = 1, \dots, 15$ and asserts exact equality with the published $\mathbb{Z}^3$ SAW counts (OEIS A001412), up to $c_{15} = 21{,}175{,}146{,}054$.

### 2.3 Exact Integer Collatz–Wielandt Certification

Power iteration on the $3{,}238{,}009$ live states yields an approximate Perron eigenvector, which is scaled and rounded to positive integers $V_i \in [1, 10^9]$. The $2{,}575$ dead states (states from which all paths terminate in finitely many steps) are assigned strictly positive integers $V_i \ge 1$ bottom-up so that $(M V)_i \le 4 V_i$. We then verify in exact `int64` arithmetic with $Q = 10^8$ and $P = 473{,}642{,}458$ (first asserting $V_{\min} \ge 1$, $\max_i (MV)_i \cdot Q < 2^{62}$, and $P \cdot \max_i V_i < 2^{62}$ to rule out overflow) that

$$(M V)_i \cdot Q \le P \cdot V_i \qquad \text{for all } 0 \le i < n.$$

Since $V_i \ge 1$ for every state $i$ (including dead states), $M$ is nonnegative, and $M V \le (P/Q) V$ componentwise, induction gives $M^{m-1} \mathbf{1} \le M^{m-1} V \le (P/Q)^{m-1} V$ for all $m \ge 1$. Evaluating at the initial state $0$ yields

$$c_m \le 6 \cdot (M^{m-1} \mathbf{1})_0 \le 6\,V_0 \left(\frac{P}{Q}\right)^{m-1} \implies \mu_3 = \lim_{m \to \infty} c_m^{1/m} \le \frac{P}{Q} = 4.73642458.$$

---

## Error Analysis, Safety Margin, and Reproducibility

- **Exactness of `run.py`:** Every interval endpoint printed by `run.py` is backed exclusively by outward-rounded `mpmath.iv` arithmetic, overflow-checked `int64` arithmetic, and exact Python `int` arithmetic.
- **Cross-platform cushion in `claim.json`:** Because floating-point BLAS/LAPACK rounding in `np.linalg.inv` and power iteration can vary by a few ULPs across CPU architectures (e.g. ARM64 vs x86_64), the *candidate* certificates $(R_{\mathrm{int}}, \phi_{\mathrm{int}}, V)$ can shift the exact output rationals by $\sim 10^{-8}$. The claimed interval `["4.58436", "4.73643"]` rounds outward with a cushion exceeding $5 \times 10^{-6}$ on each side (more than two orders of magnitude larger than any ULP variation) while keeping every run strictly certified inside `claim.json`.
- **Resource usage:** Single-threaded execution (`OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1 python3 -I run.py`) completes in roughly 123 seconds with ~721 MB peak memory footprint (~732 MB max RSS), well inside the 600 s and 2 GB sandbox limits.

## References

- T. Hara, G. Slade, and A. D. Sokal, *New lower bounds on the self-avoiding-walk connective constant*, J. Stat. Phys. **72** (1993), 479–517 (erratum: **78** (1995), 1187–1188).
- A. Pönitz and P. Tittmann, *Improved upper bounds for self-avoiding walks in $\mathbb{Z}^d$*, Electron. J. Combin. **7** (2000), R21.
- N. Clisby, *Calculation of the connective constant for self-avoiding walks via the pivot algorithm*, J. Phys. A **46** (2013), 245001.
- J. M. Hammersley and K. W. Morton, *Poor man's Monte Carlo*, J. R. Stat. Soc. B **16** (1954), 23–38.
