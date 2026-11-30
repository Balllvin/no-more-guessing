# FORM-21145 Solution Specification

**Paper:** Bernhard C. Geiger & Rana Ali Amjad, *"Hard Clusters Maximize Mutual Information – Some Results and an Open Problem"* (2016, arXiv:1608.04872).  
**Status:** Complete, elementary, watertight proof resolving **both** main open problems of Section 6 — **Open Problem A (Section 6.4, Gramian / Cosine Similarity Model)** and **Open Problem B (Section 6.3 / Example 1, Euclidean Boltzmann Distance Model)** — as immediate corollaries of a general **Master Theorem** for all symmetric, entrywise-nonnegative, positive semidefinite (PSD) joint probability matrices, plus a sharp **Structural Separation Proposition** with a tiny exact integer witness.

---

## 1. Exact Definitions & Notation

Fix $N, M \in \mathbb{N}$ with $N \ge 1, M \ge 1$ (indexed by `Fin N` and `Fin M`).

1. **Row-stochastic and deterministic (hard) clustering matrices:**
   - $\mathcal{M}_{N \times M} := \{ W \in \mathbb{R}^{N \times M} \mid (\forall i, c,\; 0 \le W_{ic}) \land (\forall i,\; \sum_{c} W_{ic} = 1) \}$.
   - A matrix $V \in \mathcal{M}_{N \times M}$ is **deterministic (hard)** if $\forall i, c,\; V_{ic} \in \{0, 1\}$ (equivalently, $\forall i,\; \exists! c,\; V_{ic} = 1$ and $V_{ic'} = 0$ for $c' \ne c$).

2. **Joint probability matrix (symmetric, PSD, entrywise-nonnegative):**
   A matrix $P \in \mathbb{R}^{N \times N}$ is a **symmetric PSD joint probability matrix** if:
   - $\forall i, j,\; P_{ij} = P_{ji}$ (symmetric),
   - $\forall i, j,\; 0 \le P_{ij}$ (entrywise nonnegative),
   - $\sum_{i, j} P_{ij} = 1$ (normalized),
   - $\forall v \in \mathbb{R}^N,\; \sum_{i, j} v_i P_{ij} v_j \ge 0$ (positive semidefinite).

3. **Pairwise and Co-Clustering Mutual Information:**
   For any joint distribution $Q \in \mathbb{R}_{\ge 0}^{M_1 \times M_2}$ with $\sum_{a, b} Q_{ab} = 1$, row marginals $q^{(1)}_a := \sum_b Q_{ab}$, and column marginals $q^{(2)}_b := \sum_a Q_{ab}$:
   $$I(Q) := \sum_{a, b} Q_{ab} \log \frac{Q_{ab}}{q^{(1)}_a q^{(2)}_b}, \qquad (0 \log 0 := 0, \text{ using natural } \log).$$
   Using `Real.log 0 = 0` in Lean 4, we have the exact identity on all joint distributions $Q \ge 0$ with $\sum Q = 1$:
   $$I(Q) = \sum_{a, b} Q_{ab} \log Q_{ab} - \sum_a q^{(1)}_a \log q^{(1)}_a - \sum_b q^{(2)}_b \log q^{(2)}_b.$$
   *Verification of edge cases:*
   - If $q^{(1)}_a = 0$, then since $Q_{ab} \ge 0$ and $\sum_b Q_{ab} = 0$, we have $Q_{ab} = 0$ for all $b$, so both forms contribute $0$ for row $a$. Similarly if $q^{(2)}_b = 0$.
   - If $Q_{ab} = 0$, both forms contribute $0$ for $(a, b)$.
   - If $Q_{ab} > 0$, then $q^{(1)}_a \ge Q_{ab} > 0$ and $q^{(2)}_b \ge Q_{ab} > 0$, so $\log(Q_{ab} / (q^{(1)}_a q^{(2)}_b)) = \log Q_{ab} - \log q^{(1)}_a - \log q^{(2)}_b$.
   - For symmetric $Q$ (in particular $Q = W^T P W$ with symmetric $P$), $q^{(1)} = q^{(2)} =: q$, giving
     $$I(Q) = \sum_{a, b} Q_{ab} \log Q_{ab} - 2 \sum_a q_a \log q_a.$$
   Since `x ↦ x * Real.log x` is continuous on $\mathbb{R}$ (`Real.continuous_mul_log`), $Q \mapsto I(Q)$ is continuous on the entire space of joint distributions.

---

## 2. Main Theorems & Corollaries

### Theorem 1 (2-Cluster Convexity for Symmetric PSD Joint Probability Matrices)
Let $P \in \mathbb{R}^{N \times N}$ be a symmetric PSD joint probability matrix. Let $W \in \mathcal{M}_{N \times M}$, let $a, b \in \mathrm{Fin}\, M$ with $a \ne b$, and let $\delta \in \mathbb{R}^N$. Define the 2-cluster transfer matrix $\Delta \in \mathbb{R}^{N \times M}$ by
$$\Delta_{i, a} = \delta_i, \qquad \Delta_{i, b} = -\delta_i, \qquad \Delta_{i, c} = 0 \quad (c \notin \{a, b\}).$$
Let $J := \{ t \in \mathbb{R} \mid W + t\Delta \in \mathcal{M}_{N \times M} \}$. Then the function
$$g(t) := I\big((W + t\Delta)^T P (W + t\Delta)\big)$$
is **convex** on $J$.

*Remark:* When $M = 2$, every direction $\Delta \in \mathbb{R}^{N \times 2}$ with $\Delta \mathbf{1} = \mathbf{0}$ has the form $\delta (e_0 - e_1)^T$, so Theorem 1 implies $W \mapsto I(W^T P W)$ is **globally convex** on $\mathcal{M}_{N \times 2}$. By contrast, for $M \ge 3$, $W \mapsto I(W^T P W)$ is *not* jointly convex and *not* even convex in a single row $w_k \in \Delta_M$ (even for $P = \operatorname{diag}(\mu)$, Gramian $P \propto A A^T$, or Euclidean Boltzmann $P \propto e^{-\sigma \|a_i - a_j\|_2}$). Thus 2-cluster convexity is the exact sharp structural property.

---

### Theorem 2 (Master Theorem: Hard Pairwise Clusters Maximize Mutual Information for All PSD $P$)
Let $P \in \mathbb{R}^{N \times N}$ be a symmetric PSD joint probability matrix, and let $M \ge 1$. For **every** soft clustering matrix $W \in \mathcal{M}_{N \times M}$, there exists a **deterministic (hard)** clustering matrix $V \in \mathcal{M}_{N \times M}$ (with $V_{ic} \in \{0, 1\}$) such that
$$I(V^T P V) \ge I(W^T P W).$$
In particular, $\max_{V \in \{0,1\}^{N \times M} \cap \mathcal{M}_{N \times M}} I(V^T P V) = \sup_{W \in \mathcal{M}_{N \times M}} I(W^T P W)$.

---

### Corollary A (Resolution of Open Problem A — Section 6.4, Gramian / Cosine Similarity Model)
Let $L \ge 1$ and let $A \in \mathbb{R}^{N \times L}$ have nonnegative entries $A_{il} \ge 0$ (in particular, strictly positive entries $A_{il} > 0$ as in Section 6.4) with $\sum_{i,j} (A A^T)_{ij} > 0$. Define the normalized Gramian probability matrix
$$P := \frac{1}{\sum_{i,j} (A A^T)_{ij}} A A^T.$$
Then $P$ is a symmetric PSD joint probability matrix, so by Theorem 2, for every $W \in \mathcal{M}_{N \times M}$ there exists a deterministic clustering matrix $V \in \mathcal{M}_{N \times M}$ with $I(V^T P V) \ge I(W^T P W)$.

---

### Corollary B (Resolution of Open Problem B — Section 6.3 / Example 1, Euclidean Boltzmann Distance Model)
Let $k \ge 1$, let $a_1, \dots, a_N \in \mathbb{R}^k$ be any $N$ points in Euclidean space (`EuclideanSpace ℝ (Fin k)` or `Fin k → ℝ` with $\ell_2$ norm $d_{ij} = \sqrt{\sum_{r=1}^k (a_{i,r} - a_{j,r})^2}$), and let $\sigma > 0$. Define the Boltzmann probability matrix (Example 1, eq. (1) of the paper):
$$P_{ij} := \frac{e^{-\sigma d_{ij}}}{\sum_{u,v} e^{-\sigma d_{uv}}}.$$
Then $P$ is a symmetric PSD joint probability matrix, so by Theorem 2, for every $W \in \mathcal{M}_{N \times M}$ there exists a deterministic clustering matrix $V \in \mathcal{M}_{N \times M}$ with $I(V^T P V) \ge I(W^T P W)$.

---

### Bonus Proposition (Strict Co-Clustering Separation for Gramian Matrices)
There exists a strictly positive $3 \times 2$ feature matrix $A \in \mathbb{R}_{>0}^{3 \times 2}$, namely
$$A = \begin{bmatrix} 3 & 1 \\ 1 & 3 \\ 2 & 2 \end{bmatrix}, \qquad P = \frac{1}{72} A A^T = \frac{1}{36}\begin{bmatrix} 5 & 3 & 4 \\ 3 & 5 & 4 \\ 4 & 4 & 4 \end{bmatrix},$$
and deterministic matrices $V^{(1)}, V^{(2)} \in \mathcal{M}_{3 \times 2}$ such that for **every** $W \in \mathcal{M}_{3 \times 2}$,
$$I\big(V^{(1)T} P V^{(2)}\big) > I\big(W^T P W\big).$$
In particular, $\max_{W^{(1)}, W^{(2)} \in \mathcal{M}_{3 \times 2}} I(W^{(1)T} P W^{(2)}) > \max_{W \in \mathcal{M}_{3 \times 2}} I(W^T P W)$.  
This formally explains why the co-clustering relaxation of Section 6.4 cannot prove Open Problem A and why our 2-cluster convexity proof is essential.

---

## 3. Complete Step-by-Step Proofs

### Proof of Theorem 1 (2-Cluster Convexity)

Fix $P, W, a \ne b, \delta, \Delta, J$. If $J$ is a singleton (or empty), convexity is vacuous. Note $J$ is a closed interval (convex subset of $\mathbb{R}$) since $W + t\Delta \in \mathcal{M}_{N \times M} \iff \forall i,\; 0 \le W_{ia} + t\delta_i \text{ and } 0 \le W_{ib} - t\delta_i$.

#### Step 1: Strict Positive-Definite & Interior Regularization
For $\varepsilon \in (0, 1/4)$ and $\eta \in (0, 1/2)$, define:
$$P_\varepsilon := (1 - 2\varepsilon) P + \frac{\varepsilon}{N^2} \mathbf{1}_N \mathbf{1}_N^T + \frac{\varepsilon}{N} I_N, \qquad W_\eta(t) := (1 - \eta)(W + t\Delta) + \frac{\eta}{M} \mathbf{1}_N \mathbf{1}_M^T.$$
Verify immediately:
1. $P_\varepsilon$ is symmetric, $\sum_{i,j} (P_\varepsilon)_{ij} = (1-2\varepsilon)\cdot 1 + \frac{\varepsilon}{N^2}\cdot N^2 + \frac{\varepsilon}{N}\cdot N = 1$, and every entry satisfies $(P_\varepsilon)_{ij} \ge \frac{\varepsilon}{N^2} > 0$.
2. $P_\varepsilon$ is **strictly positive definite**: for every $v \in \mathbb{R}^N \setminus \{0\}$,
   $$v^T P_\varepsilon v = (1-2\varepsilon) v^T P v + \frac{\varepsilon}{N^2}\left(\sum_i v_i\right)^2 + \frac{\varepsilon}{N} \sum_i v_i^2 \ge \frac{\varepsilon}{N} \|v\|_2^2 > 0.$$
3. For every $t \in J$, $W_\eta(t) \in \mathcal{M}_{N \times M}$ has every entry $\ge \frac{\eta}{M} > 0$, and $W_\eta(t) = W_\eta(0) + t \Delta_\eta$ where $\Delta_\eta := (1-\eta)\Delta$ is again a 2-cluster transfer matrix for the same pair $(a, b)$.
4. For every $t \in J$, every entry of $Q_{\varepsilon, \eta}(t) := W_\eta(t)^T P_\varepsilon W_\eta(t)$ satisfies $(Q_{\varepsilon, \eta}(t))_{cd} > 0$, and every marginal satisfies $(q_{\varepsilon, \eta}(t))_c > 0$.
5. For each fixed $t \in J$, as $\varepsilon \to 0^+$ (taking e.g. $\eta = \varepsilon$), $Q_{\varepsilon, \varepsilon}(t) \to Q(t)$ entrywise, so by continuity of $I(\cdot)$ on the probability simplex (`Real.continuous_mul_log`), $g_{\varepsilon, \varepsilon}(t) \to g(t)$. Since a pointwise limit of convex functions on $J$ is convex on $J$, it suffices to prove that $g(t)$ is convex on $J$ under the additional hypotheses:
   - $P$ is **strictly positive definite** and **entrywise strictly positive** ($P_{ij} > 0$),
   - $W(t) := W + t\Delta$ is **entrywise strictly positive** for all $t \in J$ (so $Q(t)_{cd} > 0$ and $q(t)_c > 0$ for all $t \in J$, hence in an open neighborhood of $J$ by continuity).

Because $g$ is $C^\infty$ on an open neighborhood of $J$, by `convexOn_of_deriv2_nonneg` it suffices to show $g''(t_0) \ge 0$ for every $t_0 \in J$. Shifting $W \leftarrow W(t_0)$ and relabeling clusters so that WLOG $a = 0, b = 1$ (or keeping general $a \ne b$ with $S := \mathrm{Fin}\, M \setminus \{a, b\}$), it suffices to show $g''(0) \ge 0$.

#### Step 2: Exact First and Second Derivatives of $g(t)$
Define the inner product $\langle u, v \rangle_P := u^T P v$ on $\mathbb{R}^N$ (positive definite since $P \succ 0$) and $\|u\|_P^2 := \langle u, u \rangle_P$. Let $w_c \in \mathbb{R}^N$ denote column $c$ of $W$, so $\sum_{c} w_c = \mathbf{1}_N$.
Then $Q_{cd}(t) = \langle w_c(t), w_d(t) \rangle_P$ where $w_a(t) = w_a + t\delta$, $w_b(t) = w_b - t\delta$, and $w_k(t) = w_k$ for $k \notin \{a, b\}$.
Write:
$$\alpha := Q_{aa}(0) = \|w_a\|_P^2 > 0, \qquad \beta := Q_{ab}(0) = \langle w_a, w_b \rangle_P > 0, \qquad \gamma := Q_{bb}(0) = \|w_b\|_P^2 > 0,$$
$$x := \langle w_a, \delta \rangle_P, \qquad y := \langle w_b, \delta \rangle_P, \qquad z := \sum_{k \notin \{a, b\}} \langle w_k, \delta \rangle_P.$$
(In Lean, denote these `a_val, b_val, c_val` to avoid clashing with cluster indices `a, b`.)
The exact derivatives at $t = 0$ of every entry $Q_{cd}(t)$ and marginal $q_c(t) = \langle w_c(t), \mathbf{1}_N \rangle_P$ are:
- $Q_{aa}'(0) = 2x$, $\quad Q_{aa}''(0) = 2 \|\delta\|_P^2$.
- $Q_{ab}'(0) = Q_{ba}'(0) = y - x$, $\quad Q_{ab}''(0) = Q_{ba}''(0) = -2 \|\delta\|_P^2$.
- $Q_{bb}'(0) = -2y$, $\quad Q_{bb}''(0) = 2 \|\delta\|_P^2$.
- For $k \notin \{a, b\}$:
  - $Q_{ak}'(0) = Q_{ka}'(0) = \langle w_k, \delta \rangle_P =: d_k$, $\quad Q_{ak}''(0) = 0$.
  - $Q_{bk}'(0) = Q_{kb}'(0) = -\langle w_k, \delta \rangle_P = -d_k$, $\quad Q_{bk}''(0) = 0$.
- For $k, l \notin \{a, b\}$: $Q_{kl}'(0) = Q_{kl}''(0) = 0$.
- Marginals (affine in $t$, so $q_c''(0) = 0$ for all $c$):
  - $q_a'(0) = \langle \delta, \mathbf{1}_N \rangle_P = \langle \delta, w_a + w_b + \sum_{k \notin \{a,b\}} w_k \rangle_P = x + y + z$,
  - $q_b'(0) = -(x + y + z)$,
  - $q_k'(0) = 0$ for $k \notin \{a, b\}$.

Differentiating $g(t) = \sum_{c, d} Q_{cd}(t) \log Q_{cd}(t) - 2 \sum_c q_c(t) \log q_c(t)$:
- Since $\frac{d}{dt}(u(t)\log u(t)) = u'(t)\log u(t) + u'(t)$ and $\sum_{c,d} Q_{cd}'(t) = 0$, $\sum_c q_c'(t) = 0$, we get
  $$g'(t) = \sum_{c, d} Q_{cd}'(t) \log Q_{cd}(t) - 2 \sum_c q_c'(t) \log q_c(t).$$
- Differentiating once more and using $q_c''(0) = 0$:
  $$g''(0) = \sum_{c, d} Q_{cd}''(0) \log Q_{cd}(0) + \sum_{c, d} \frac{Q_{cd}'(0)^2}{Q_{cd}(0)} - 2 \sum_c \frac{q_c'(0)^2}{q_c(0)}.$$
Substituting the exact entries above yields:
$$g''(0) = 2 \|\delta\|_P^2 \log \frac{\alpha \gamma}{\beta^2} + \frac{4x^2}{\alpha} + \frac{2(y - x)^2}{\beta} + \frac{4y^2}{\gamma} + 2 \sum_{k \notin \{a,b\}} \left(\frac{d_k^2}{Q_{ak}} + \frac{d_k^2}{Q_{bk}}\right) - 2(x + y + z)^2 \left(\frac{1}{q_a} + \frac{1}{q_b}\right).$$

#### Step 3: Uniform Reduction from All $M \ge 2$ to $M = 2$ (Cauchy-Schwarz / Titu's Lemma)
Recall Cauchy-Schwarz (Titu's form): for any finite index set $I$, reals $u_i$, and positive reals $v_i > 0$,
$$\left(\sum_{i \in I} u_i\right)^2 = \left(\sum_{i \in I} \frac{u_i}{\sqrt{v_i}} \sqrt{v_i}\right)^2 \le \left(\sum_{i \in I} \frac{u_i^2}{v_i}\right) \left(\sum_{i \in I} v_i\right) \implies \sum_{i \in I} \frac{u_i^2}{v_i} \ge \frac{(\sum_{i \in I} u_i)^2}{\sum_{i \in I} v_i}.$$
Notice $q_a = (\alpha + \beta) + \sum_{k \notin \{a,b\}} Q_{ak}$ and $q_b = (\beta + \gamma) + \sum_{k \notin \{a,b\}} Q_{bk}$, while $x + y + z = (x + y) + \sum_{k \notin \{a,b\}} d_k$.
Applying Titu's Lemma to the pairs $\{(x + y, \alpha + \beta)\} \cup \{(d_k, Q_{ak}) : k \notin \{a, b\}\}$ and to $\{(x + y, \beta + \gamma)\} \cup \{(d_k, Q_{bk}) : k \notin \{a, b\}\}$ gives:
$$\frac{(x+y)^2}{\alpha + \beta} + \sum_{k \notin \{a,b\}} \frac{d_k^2}{Q_{ak}} \ge \frac{(x+y+z)^2}{q_a}, \qquad \frac{(x+y)^2}{\beta + \gamma} + \sum_{k \notin \{a,b\}} \frac{d_k^2}{Q_{bk}} \ge \frac{(x+y+z)^2}{q_b}.$$
Rearranging, multiplying by $2$, and adding gives:
$$2 \sum_{k \notin \{a,b\}} \left(\frac{d_k^2}{Q_{ak}} + \frac{d_k^2}{Q_{bk}}\right) - 2(x+y+z)^2 \left(\frac{1}{q_a} + \frac{1}{q_b}\right) \ge -2(x+y)^2 \left(\frac{1}{\alpha+\beta} + \frac{1}{\beta+\gamma}\right).$$
Therefore, for **all** $M \ge 2$:
$$g''(0) \ge 2 \|\delta\|_P^2 \log \frac{\alpha \gamma}{\beta^2} + \frac{4x^2}{\alpha} + \frac{2(y-x)^2}{\beta} + \frac{4y^2}{\gamma} - 2(x+y)^2 \left(\frac{1}{\alpha+\beta} + \frac{1}{\beta+\gamma}\right). \tag{$\star$}$$

#### Step 4: Projection Inequality & Elementary Logarithm Bound
By Cauchy-Schwarz for the inner product $\langle \cdot, \cdot \rangle_P$, $\alpha \gamma - \beta^2 = \|w_a\|_P^2 \|w_b\|_P^2 - \langle w_a, w_b \rangle_P^2 \ge 0$.

- **Case 4a: $\alpha \gamma = \beta^2$.**
  Since $\langle \cdot, \cdot \rangle_P$ is positive definite ($P \succ 0$), equality in Cauchy-Schwarz implies $\|\gamma w_a - \beta w_b\|_P^2 = \gamma^2 \alpha - 2\gamma \beta^2 + \beta^2 \gamma = \gamma(\alpha \gamma - \beta^2) = 0$, hence $\gamma w_a = \beta w_b$ (i.e., $w_a = \lambda w_b$ with $\lambda = \beta / \gamma > 0$).
  Then $\alpha = \lambda^2 \gamma$, $\beta = \lambda \gamma$, and $x = \langle w_a, \delta \rangle_P = \lambda \langle w_b, \delta \rangle_P = \lambda y$.
  Also $\log(\alpha \gamma / \beta^2) = \log 1 = 0$, and the remaining terms of $(\star)$ equal:
  $$\frac{4\lambda^2 y^2}{\lambda^2 \gamma} + \frac{2(1-\lambda)^2 y^2}{\lambda \gamma} + \frac{4y^2}{\gamma} - 2(1+\lambda)^2 y^2 \left(\frac{1}{\lambda(\lambda+1)\gamma} + \frac{1}{(\lambda+1)\gamma}\right) = 0$$
  (pure `field_simp; ring`). Thus $g''(0) \ge 0$.

- **Case 4b: $\alpha \gamma > \beta^2$.**
  Set $s := \frac{\gamma x - \beta y}{\alpha \gamma - \beta^2}$ and $t := \frac{\alpha y - \beta x}{\alpha \gamma - \beta^2}$. Note $\alpha s + \beta t = x$ and $\beta s + \gamma t = y$. Expanding $0 \le \|\delta - s w_a - t w_b\|_P^2$ gives:
  $$0 \le \|\delta\|_P^2 - 2(sx + ty) + (\alpha s^2 + 2\beta st + \gamma t^2) = \|\delta\|_P^2 - (sx + ty),$$
  hence
  $$\|\delta\|_P^2 \ge \frac{\gamma x^2 - 2\beta x y + \alpha y^2}{\alpha \gamma - \beta^2} = \frac{(\gamma x - \beta y)^2 + (\alpha \gamma - \beta^2) y^2}{\gamma(\alpha \gamma - \beta^2)} \ge 0.$$
  Next, for every $r \ge 1$, we have the elementary logarithm inequality
  $$\log r \ge \frac{2(r - 1)}{r + 1}.$$
  *Proof:* Define $h(r) := \log r - \frac{2(r-1)}{r+1}$ on $[1, \infty)$. Then $h(1) = 0$ and for all $r > 0$,
  $$h'(r) = \frac{1}{r} - \frac{4}{(r+1)^2} = \frac{(r-1)^2}{r(r+1)^2} \ge 0,$$
  so $h$ is monotone increasing on $[1, \infty)$, hence $h(r) \ge h(1) = 0$.

  Applying this to $r = \frac{\alpha \gamma}{\beta^2} > 1$ yields
  $$\log \frac{\alpha \gamma}{\beta^2} \ge \frac{2(\alpha \gamma - \beta^2)}{\alpha \gamma + \beta^2}.$$
  Multiplying the two nonnegative inequalities cancels $(\alpha \gamma - \beta^2)$ cleanly:
  $$2 \|\delta\|_P^2 \log \frac{\alpha \gamma}{\beta^2} \ge \frac{4(\gamma x^2 - 2\beta x y + \alpha y^2)}{\alpha \gamma + \beta^2}.$$
  Plugging into $(\star)$ gives $g''(0) \ge \Phi(x, y)$, where:
  $$\Phi(x, y) := \frac{4(\gamma x^2 - 2\beta x y + \alpha y^2)}{\alpha \gamma + \beta^2} + \frac{4x^2}{\alpha} + \frac{2(y - x)^2}{\beta} + \frac{4y^2}{\gamma} - 2(x + y)^2 \left(\frac{1}{\alpha + \beta} + \frac{1}{\beta + \gamma}\right).$$

#### Step 5: Exact Rational Completing-the-Square Factorization
Write $\Phi(x, y) = M_{11} x^2 + 2 M_{12} x y + M_{22} y^2$, where:
$$\begin{aligned}
M_{11} &:= \frac{4\gamma}{\alpha \gamma + \beta^2} + \frac{4}{\alpha} + \frac{2}{\beta} - 2\left(\frac{1}{\alpha + \beta} + \frac{1}{\beta + \gamma}\right), \\
M_{22} &:= \frac{4\alpha}{\alpha \gamma + \beta^2} + \frac{4}{\gamma} + \frac{2}{\beta} - 2\left(\frac{1}{\alpha + \beta} + \frac{1}{\beta + \gamma}\right), \\
M_{12} &:= -\frac{4\beta}{\alpha \gamma + \beta^2} - \frac{2}{\beta} - 2\left(\frac{1}{\alpha + \beta} + \frac{1}{\beta + \gamma}\right).
\end{aligned}$$
We have the **exact algebraic identities** (verifiable by `field_simp; ring` in Lean 4, and verified across 500 exact rational tests in Python):
$$M_{11} = \frac{4\beta^5 + 4\beta^4 \gamma + 2\alpha\beta^4 + 12\alpha\beta^3 \gamma + 8\alpha\beta^2 \gamma^2 + 8\alpha^2\beta^2 \gamma + 8\alpha^2\beta \gamma^2 + 2\alpha^3 \gamma^2}{\alpha \beta (\alpha \gamma + \beta^2)(\alpha + \beta)(\beta + \gamma)} > 0,$$
$$M_{22} = \frac{4\beta^5 + 4\beta^4 \alpha + 2\gamma\beta^4 + 12\gamma\beta^3 \alpha + 8\gamma\beta^2 \alpha^2 + 8\gamma^2\beta^2 \alpha + 8\gamma^2\beta \alpha^2 + 2\gamma^3 \alpha^2}{\gamma \beta (\alpha \gamma + \beta^2)(\alpha + \beta)(\beta + \gamma)} > 0,$$
$$M_{12} = -\frac{2\big(2\beta^2(\alpha+\beta)(\beta+\gamma) + (\alpha\gamma+\beta^2)(\alpha+\beta)(\beta+\gamma) + \beta(\alpha\gamma+\beta^2)(\alpha+2\beta+\gamma)\big)}{\beta (\alpha \gamma + \beta^2)(\alpha + \beta)(\beta + \gamma)},$$
$$M_{11} M_{22} - M_{12}^2 = \frac{8 (\alpha \gamma - \beta^2)^2 (2\alpha\gamma + \alpha\beta + \beta\gamma + 2\beta^2)}{\alpha \gamma (\alpha \gamma + \beta^2)^2 (\alpha + \beta)(\beta + \gamma)} \ge 0.$$
Since $M_{11} > 0$ and $M_{11} M_{22} - M_{12}^2 \ge 0$, completing the square yields
$$\Phi(x, y) = \frac{(M_{11} x + M_{12} y)^2 + (M_{11} M_{22} - M_{12}^2) y^2}{M_{11}} \ge 0.$$
Hence $g''(0) \ge 0$, completing the proof of Theorem 1. $\square$

---

### Proof of Theorem 2 (Master Theorem via Finite Support-Count Induction — Zero Compactness Needed!)

For any $W \in \mathcal{M}_{N \times M}$, define its **support count**
$$s(W) := \left|\{(i, c) \in \mathrm{Fin}\, N \times \mathrm{Fin}\, M \mid W_{ic} \ne 0\}\right| \in \mathbb{N}.$$
We prove by strong induction on $s(W)$ that $\exists V \in \mathcal{M}_{N \times M}$ deterministic with $I(V^T P V) \ge I(W^T P W)$:

- **Case 1:** Every row $i$ of $W$ has at most one nonzero entry. Since $\sum_c W_{ic} = 1$ and $W_{ic} \ge 0$, each row $i$ has a unique index $c_i$ with $W_{i, c_i} = 1$ and $W_{ic} = 0$ for $c \ne c_i$. Hence $W$ is already deterministic; take $V = W$.
- **Case 2:** Some row $k \in \mathrm{Fin}\, N$ has two distinct indices $a \ne b \in \mathrm{Fin}\, M$ with $W_{ka} > 0$ and $W_{kb} > 0$.
  Take $\delta = e_k$ (the $k$-th standard basis vector), so $\Delta = e_k (e_a - e_b)^T$.
  Let $t_- := -W_{ka} < 0$ and $t_+ := W_{kb} > 0$.
  Observe that for all $t \in [t_-, t_+]$, $W + t\Delta \in \mathcal{M}_{N \times M}$:
  - Only entries $(k, a)$ and $(k, b)$ change: $(W + t\Delta)_{ka} = W_{ka} + t \ge 0$ and $(W + t\Delta)_{kb} = W_{kb} - t \ge 0$, and their sum is unchanged.
  By Theorem 1, $g(t) = I((W + t\Delta)^T P (W + t\Delta))$ is convex on $[t_-, t_+]$.
  Since $0 = \lambda t_- + (1 - \lambda) t_+$ with $\lambda = \frac{t_+}{t_+ - t_-} \in (0, 1)$, convexity gives
  $$g(0) \le \lambda g(t_-) + (1 - \lambda) g(t_+) \le \max\big(g(t_-), g(t_+)\big).$$
  Let $W' \in \{W + t_-\Delta, W + t_+\Delta\}$ be whichever endpoint achieves $\ge g(0) = I(W^T P W)$.
  Check the support count of $W'$:
  - Every entry that was $0$ in $W$ remains $0$ in $W'$ (only $(k, a)$ and $(k, b)$ change, and both were strictly positive in $W$).
  - At $t_- = -W_{ka}$, $(W + t_-\Delta)_{ka} = 0$; at $t_+ = W_{kb}$, $(W + t_+\Delta)_{kb} = 0$.
  - Therefore $s(W') \le s(W) - 1 < s(W)$!
  By the strong induction hypothesis applied to $W'$, there exists a deterministic $V \in \mathcal{M}_{N \times M}$ with $I(V^T P V) \ge I(W'^T P W') \ge I(W^T P W)$. $\square$

---

### Proof of Corollary A (Gramian / Cosine Similarity Model)

Let $G := A A^T$, so $G_{ij} = \sum_{l=1}^L A_{il} A_{jl} \ge 0$, $G_{ij} = G_{ji}$, and $S := \sum_{i, j} G_{ij} > 0$. For $P = S^{-1} G$:
- Symmetry, entrywise nonnegativity, and $\sum_{i,j} P_{ij} = 1$ are immediate.
- PSD: for any $v \in \mathbb{R}^N$,
  $$\sum_{i, j} v_i P_{ij} v_j = \frac{1}{S} \sum_{l=1}^L \left(\sum_{i=1}^N v_i A_{il}\right)^2 \ge 0.$$
Apply Theorem 2 directly. $\square$

---

### Proof of Corollary B (Euclidean Boltzmann Distance Model)

Let $a_1, \dots, a_N \in \mathbb{R}^k$, $d_{ij} := \|a_i - a_j\|_2 = \sqrt{\sum_{r=1}^k (a_{i,r} - a_{j,r})^2}$, $\sigma > 0$, $K_{ij} := e^{-\sigma d_{ij}}$, $S := \sum_{i,j} K_{ij} > 0$, and $P_{ij} = S^{-1} K_{ij}$.
Symmetry, strict entrywise positivity ($K_{ij} > 0$), and $\sum_{i,j} P_{ij} = 1$ are immediate. It remains to show $K$ is PSD, i.e., $\sum_{i,j} c_i c_j e^{-\sigma d_{ij}} \ge 0$ for all $c \in \mathbb{R}^N$.

#### Step B1: Gaussian Kernel $G_{ij}(u) := e^{-u \|a_i - a_j\|_2^2}$ is PSD for every $u > 0$
Expand:
$$e^{-u \|a_i - a_j\|_2^2} = e^{-u \|a_i\|_2^2} e^{-u \|a_j\|_2^2} \exp\left(2u \sum_{r=1}^k a_{i,r} a_{j,r}\right) = e^{-u \|a_i\|_2^2} e^{-u \|a_j\|_2^2} \prod_{r=1}^k \sum_{m=0}^\infty \frac{(2u)^m}{m!} a_{i,r}^m a_{j,r}^m.$$
Equivalently, using `Real.exp_eq_exp_ℝ` / `NormedSpace.exp` power series in one variable (or inductively over $r = 1, \dots, k$ via the Schur product theorem):
- **1D Gaussian PSD:** For any $x_1, \dots, x_N \in \mathbb{R}$ and $u > 0$,
  $$\sum_{i, j} c_i c_j e^{-u(x_i - x_j)^2} = \sum_{m=0}^\infty \frac{(2u)^m}{m!} \left(\sum_{i=1}^N (c_i e^{-u x_i^2}) x_i^m\right)^2 \ge 0.$$
  *(Every partial sum is nonnegative, and the series converges absolutely to $\sum_{i,j} c_i c_j e^{-u(x_i-x_j)^2}$!)*
- **Schur product closure of PSD matrices (elementary!):** Even simpler — we don't even need spectral decomposition for Schur product! Just write the $k$-fold product directly:
  $$\sum_{i, j} c_i c_j e^{-u \|a_i - a_j\|_2^2} = \sum_{m=0}^\infty \frac{(2u)^m}{m!} \sum_{i, j} \tilde{c}_i \tilde{c}_j \langle a_i, a_j \rangle^m, \qquad \tilde{c}_i := c_i e^{-u \|a_i\|_2^2}.$$
  And for every $m \in \mathbb{N}$:
  $$\langle a_i, a_j \rangle^m = \left(\sum_{r=1}^k a_{i,r} a_{j,r}\right)^m = \sum_{\alpha : \mathrm{Fin}\, m \to \mathrm{Fin}\, k} \left(\prod_{p=1}^m a_{i, \alpha(p)}\right) \left(\prod_{p=1}^m a_{j, \alpha(p)}\right),$$
  so
  $$\sum_{i, j} \tilde{c}_i \tilde{c}_j \langle a_i, a_j \rangle^m = \sum_{\alpha : \mathrm{Fin}\, m \to \mathrm{Fin}\, k} \left(\sum_{i=1}^N \tilde{c}_i \prod_{p=1}^m a_{i, \alpha(p)}\right)^2 \ge 0!!$$
  *Lean 4 note:* This completely avoids spectral decomposition AND Schur product theorem — it's literally `Finset.sum_pow'` + `tsum_nonneg`!

#### Step B2: Subordination Integral Identity (Elementary 1D Change of Variables + `integral_gaussian`)
For every $\sigma > 0$ and $d \ge 0$, we prove:
$$e^{-\sigma d} = \frac{\sigma}{\sqrt{\pi}} \int_0^\infty s^{-2} e^{-\sigma^2/(4s^2)} e^{-s^2 d^2} \, ds.$$
*Proof:*
1. Complete the square in the exponent:
   $$\frac{\sigma^2}{4s^2} + s^2 d^2 = \left(\frac{\sigma}{2s} - s d\right)^2 + \sigma d.$$
2. Factor out $e^{-\sigma d}$ and substitute $t = \frac{\sigma}{2s}$ (i.e. $s = \frac{\sigma}{2t}$, $s^{-2} ds = -\frac{2}{\sigma} dt$, orientation reversed on $(0, \infty)$):
   $$\frac{\sigma}{\sqrt{\pi}} \int_0^\infty s^{-2} e^{-(\sigma/(2s) - sd)^2} \, ds = \frac{2}{\sqrt{\pi}} \int_0^\infty e^{-(t - \gamma/t)^2} \, dt, \qquad \gamma := \frac{\sigma d}{2} \ge 0.$$
3. Evaluate $I(\gamma) := \int_0^\infty e^{-(t - \gamma/t)^2} \, dt = \frac{\sqrt{\pi}}{2}$ for all $\gamma \ge 0$:
   - **If $\gamma = 0$:** $I(0) = \int_0^\infty e^{-t^2} \, dt = \frac{1}{2} \int_{-\infty}^\infty e^{-t^2} \, dt = \frac{\sqrt{\pi}}{2}$ (by symmetry and Mathlib's `integral_gaussian 1`).
   - **If $\gamma > 0$:**
     - Substitution $t = \gamma / w$ ($w \in (0, \infty)$, $dt = -\frac{\gamma}{w^2} dw$) gives:
       $$I(\gamma) = \int_0^\infty \frac{\gamma}{w^2} e^{-(\gamma/w - w)^2} \, dw = \int_0^\infty \frac{\gamma}{t^2} e^{-(t - \gamma/t)^2} \, dt.$$
     - Adding the two expressions for $I(\gamma)$ gives:
       $$2 I(\gamma) = \int_0^\infty \left(1 + \frac{\gamma}{t^2}\right) e^{-(t - \gamma/t)^2} \, dt.$$
     - Now $u(t) := t - \gamma/t$ is a smooth strictly increasing bijection from $(0, \infty)$ onto $\mathbb{R}$ with $u'(t) = 1 + \frac{\gamma}{t^2} > 0$, so by change of variables (`MeasureTheory.integral_comp_mul_deriv` / `integral_image_eq_integral_abs_deriv_smul`):
       $$2 I(\gamma) = \int_{-\infty}^\infty e^{-u^2} \, du = \sqrt{\pi} \implies I(\gamma) = \frac{\sqrt{\pi}}{2}!$$
4. **Conclusion:** For any $c \in \mathbb{R}^N$, by linearity of the Bochner integral (each integrand $s \mapsto s^{-2} e^{-\sigma^2/(4s^2)} e^{-s^2 d_{ij}^2}$ is integrable on $(0, \infty)$, dominated by $s^{-2} e^{-\sigma^2/(4s^2)}$ which integrates to $\frac{\sqrt{\pi}}{\sigma}$!):
   $$\sum_{i, j} c_i c_j e^{-\sigma d_{ij}} = \frac{\sigma}{\sqrt{\pi}} \int_0^\infty s^{-2} e^{-\sigma^2/(4s^2)} \underbrace{\left(\sum_{i, j} c_i c_j e^{-s^2 d_{ij}^2}\right)}_{\ge 0 \text{ by Step B1}} \, ds \ge 0.$$
Hence $P$ is PSD, and Theorem 2 completes Corollary B. $\square$

---

### Proof of Bonus Proposition (Exact Co-Clustering Separation Witness)

Take $N = 3, L = 2, M = 2$ and
$$A = \begin{bmatrix} 3 & 1 \\ 1 & 3 \\ 2 & 2 \end{bmatrix} \in \mathbb{R}_{>0}^{3 \times 2}.$$
Then $G = A A^T = \begin{bmatrix} 10 & 6 & 8 \\ 6 & 10 & 8 \\ 8 & 8 & 8 \end{bmatrix}$, $\sum_{i,j} G_{ij} = 72$, so
$$P = \frac{1}{36} \begin{bmatrix} 5 & 3 & 4 \\ 3 & 5 & 4 \\ 4 & 4 & 4 \end{bmatrix}.$$
By Corollary A, $\max_{W \in \mathcal{M}_{3 \times 2}} I(W^T P W)$ is attained among the $2^3 = 8$ deterministic matrices $V \in \{0,1\}^{3 \times 2} \cap \mathcal{M}_{3 \times 2}$. By cluster-swap symmetry ($V \mapsto V \begin{pmatrix}0&1\\1&0\end{pmatrix}$ preserves $I$), we evaluate the 4 representatives with row 0 in cluster 0:
1. Assignment $(0, 0, 0)$: $Q = \begin{pmatrix} 1 & 0 \\ 0 & 0 \end{pmatrix} \implies I(Q) = 0$.
2. Assignment $(0, 0, 1)$: $Q = \frac{1}{36}\begin{pmatrix} 16 & 8 \\ 8 & 4 \end{pmatrix} = \begin{pmatrix} (2/3)^2 & (2/3)(1/3) \\ (1/3)(2/3) & (1/3)^2 \end{pmatrix} \implies I(Q) = 0$.
3. Assignments $(0, 1, 1)$ and $(1, 0, 1)$ (symmetric under swapping rows $0 \leftrightarrow 1$):
   $$Q_{\mathrm{pw}} = \frac{1}{36}\begin{pmatrix} 5 & 7 \\ 7 & 17 \end{pmatrix}, \qquad q^{(1)} = q^{(2)} = \left(\frac{1}{3}, \frac{2}{3}\right), \qquad I(Q_{\mathrm{pw}}) \approx 0.0076915786.$$

Now take the deterministic co-clustering pair $V^{(1)}$ with assignment $(0, 1, 1)$ and $V^{(2)}$ with assignment $(0, 1, 0)$:
$$Q_{\mathrm{cc}} := V^{(1)T} P V^{(2)} = \frac{1}{36}\begin{pmatrix} 9 & 3 \\ 15 & 9 \end{pmatrix}, \qquad q^{(1)} = \left(\frac{1}{3}, \frac{2}{3}\right), \qquad q^{(2)} = \left(\frac{2}{3}, \frac{1}{3}\right), \qquad I(Q_{\mathrm{cc}}) \approx 0.0080269613.$$
Because $Q_{\mathrm{cc}}$ and $Q_{\mathrm{pw}}$ have the **exact same marginal entropy sum** $2\left(\frac{1}{3}\log\frac{1}{3} + \frac{2}{3}\log\frac{2}{3}\right)$ and the same denominator $36$, subtracting cancels all marginals and denominators:
$$\begin{aligned}
36 \big(I(Q_{\mathrm{cc}}) - I(Q_{\mathrm{pw}})\big)
&= (9\log 9 + 3\log 3 + 15\log 15 + 9\log 9) - (5\log 5 + 7\log 7 + 7\log 7 + 17\log 17) \\
&= \log\frac{9^{18} \cdot 3^3 \cdot 15^{15}}{5^5 \cdot 7^{14} \cdot 17^{17}}
= \log\frac{3^{54} \cdot 5^{10}}{7^{14} \cdot 17^{17}}
= \log\frac{567868525420313082913966494140625}{561053432400962817368164404530273} > 0,
\end{aligned}$$
where the pure integer inequality $3^{54} \cdot 5^{10} > 7^{14} \cdot 17^{17}$ is verified in one line by `norm_num`!
Hence $I(Q_{\mathrm{cc}}) > I(Q_{\mathrm{pw}}) > 0$ via the single exact integer chain:
$$36\, I(Q_{\mathrm{cc}}) = \log\frac{3^{54} \cdot 5^{15}}{2^{120}}, \qquad 36\, I(Q_{\mathrm{pw}}) = \log\frac{5^5 \cdot 7^{14} \cdot 17^{17}}{2^{120}},$$
$$3^{54} \cdot 5^{15} > 5^5 \cdot 7^{14} \cdot 17^{17} > 2^{120}$$
(verified by `norm_num` in Lean 4; dividing the first inequality by $5^5$ gives $3^{54} \cdot 5^{10} > 7^{14} \cdot 17^{17}$). Since the other two hard pairwise clusterings have $I = 0$, $I(Q_{\mathrm{cc}}) > I(Q_{\mathrm{pw}}) = \max_{W \in \mathcal{M}_{3 \times 2}} I(W^T P W)$. $\square$

---

## 4. Exact Lean 4 Formalization Notes (Mathlib v4.36.0)

1. **Key Mathlib lemmas (verified present via `lean-fast search`):**
   - `Real.continuous_mul_log` (`Mathlib/Analysis/SpecialFunctions/Log/NegMulLog.lean`): continuity of `x ↦ x * Real.log x` on `ℝ`, giving immediate continuity of `I(Q)` and pointwise-limit preservation of convexity.
   - `convexOn_of_deriv2_nonneg` (`Mathlib/Analysis/Calculus/Deriv/MeanValue.lean`): reduces convexity of $g_{\varepsilon,\eta}$ on $J$ to $g_{\varepsilon,\eta}''(t) \ge 0$ on $\operatorname{interior}(J)$.
   - `integral_gaussian` (`Mathlib/Analysis/SpecialFunctions/Gaussian/GaussianIntegral.lean`): $\int_{-\infty}^\infty e^{-x^2}\,dx = \sqrt{\pi}$ for the subordination integral in Corollary B.
   - `monotoneOn_of_deriv_nonneg` for $\log r \ge \frac{2(r-1)}{r+1}$ on $[1, \infty)$.
   - `Finset.sum_mul_sq_le_sq_mul_sq` (Cauchy-Schwarz on `Finset`) for Step 3 (Titu's Lemma).
2. **Avoids ALL heavy dependencies:**
   - **Theorem 2** uses strong induction on `supportCount W := (Finset.univ.filter (fun p : Fin N × Fin M => W p.1 p.2 ≠ 0)).card` — zero compactness (`IsCompact.exists_isMaxOn`) needed.
   - **Corollary B** avoids $k$-dimensional Fourier inversion and spectral theory completely — using only 1D `integral_gaussian`, `Finset.sum_pow'`, and `tsum_nonneg`.
   - **Step 5** is pure `field_simp; ring` + `positivity`.
   - **Bonus Proposition** uses zero floating-point or log approximations — just `Real.log_lt_log` + `norm_num` on the exact integer chain $2^{120} < 5^5 \cdot 7^{14} \cdot 17^{17} < 3^{54} \cdot 5^{15}$.
