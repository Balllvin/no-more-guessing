# SOLUTION_SPEC.md — PHYS-21396
**Paper:** Yann Traonmilin & J.-F. Aujol, *"A note on the convergence of RED algorithms under minimal hypotheses and open questions"*, arXiv:2603.01957 (March 2026).

This document gives a complete, self-contained, watertight mathematical resolution of **all three open questions** posed in Sections 3 and 4 of Traonmilin & Aujol (2026), together with exact rational witnesses and a spectral-free Lean 4 formalization blueprint.

---

## 0. Exact Definitions & Notation

Let $\mathcal{H}, \mathcal{Y}$ be real Hilbert spaces (in the paper, $\mathcal{H} = \mathbb{R}^N$, $\mathcal{Y} = \mathbb{R}^m$ with the Euclidean $\ell^2$ norm $\|\cdot\|$). Let $A : \mathcal{H} \to \mathcal{Y}$ be a bounded linear operator with adjoint $A^* : \mathcal{Y} \to \mathcal{H}$ ($A^T$ in $\mathbb{R}^{m\times N}$). Let $\Sigma \subset \mathcal{H}$ be an arbitrary (not necessarily convex, closed, homogeneous, or proximinal) model set.

We consider the observation model
$$y = A\hat{x} + e, \qquad \hat{x} \in \Sigma,\quad e \in \mathcal{Y}.$$

1. **Restricted Isometry Constant (RIC) [Def. 2.1]**: A bounded linear operator $B : \mathcal{H} \to \mathcal{H}$ has RIC $\delta \in [0, 1)$ on the secant set $\Sigma - \Sigma = \{x_1 - x_2 : x_1, x_2 \in \Sigma\}$ if
   $$\forall\, x_1, x_2 \in \Sigma,\qquad \|(I - B)(x_1 - x_2)\| \le \delta \|x_1 - x_2\|.$$
   We apply this to $B = \mu_0 A^* A$ with $\mu_0 > 0$ (and $\mu_0 = \mu$ in Theorem 1).

2. **Generalized Projection [Def. 2.2]**: A map $P_\Sigma : \mathcal{H} \to \mathcal{H}$ (or set-valued $P_\Sigma : \mathcal{H} \to \mathcal{P}(\Sigma)$) such that $P_\Sigma(z) \in \Sigma$ for all $z \in \mathcal{H}$ (respectively $u \in P_\Sigma(z) \implies u \in \Sigma$). All proofs below work identically for any selection $u_n \in P_\Sigma(x_n) \subset \Sigma$.

3. **Restricted $\beta$-Lipschitz Property [Def. 2.4]**: $P_\Sigma$ is restricted $\beta$-Lipschitz with respect to $\Sigma$ ($\beta \ge 0$) if
   $$\forall\, z \in \mathcal{H},\ \forall\, x \in \Sigma,\qquad \|P_\Sigma(z) - x\| \le \beta \|z - x\|.$$
   *(Equivalently, $\forall u \in P_\Sigma(z)$, $\|u - x\| \le \beta \|z - x\|$.)*

4. **Orthogonal Projection [Def. 2.3]**: When $\Sigma$ is proximinal, $P_\Sigma^\perp(z) := \arg\min_{x \in \Sigma} \|x - z\|$. Note that for any $u \in P_\Sigma^\perp(z)$ and $x \in \Sigma$, $\|u - x\| \le \|u - z\| + \|z - x\| \le 2\|z - x\|$, so $\beta_\Sigma(P_\Sigma^\perp) \le 2$.

5. **The Three Iterative Algorithms**:
   - **GPGD** [eq. (2)]:
     $$x_{n+1} = P_\Sigma(x_n) - \mu A^*(A P_\Sigma(x_n) - y).$$
   - **Modified RED** [eq. (11)]:
     $$z_n = (1-\lambda) x_n + \lambda P_\Sigma(x_n), \qquad x_{n+1} = z_n - \mu A^*(A z_n - y).$$
   - **Classical RED** [eq. (4)]:
     $$x_{n+1} = x_n - \mu A^*(A x_n - y) - \lambda\big(x_n - P_\Sigma(x_n)\big).$$

6. **Null-Space Alignment Constant** (for Open Question 3):
   Let $\Pi_{\ker(A)} : \mathcal{H} \to \ker(A)$ denote the orthogonal projection onto the closed subspace $\ker(A)$. We say $A$ has null-space alignment constant $\delta_{\ker} \in [0, 1]$ on $\Sigma - \Sigma$ if
   $$\forall\, x_1, x_2 \in \Sigma,\qquad \|\Pi_{\ker(A)}(x_1 - x_2)\| \le \delta_{\ker} \|x_1 - x_2\|.$$
   **Remark (Comparison with RIC)**: For every $\mu_0 > 0$ and every $v \in \Sigma - \Sigma$, write $v = v_0 + v_1$ with $v_0 = \Pi_{\ker(A)} v \in \ker(A)$ and $v_1 \in \ker(A)^\perp$. Since $A^* A v_0 = 0$ and $A^* A v_1 \in \ker(A)^\perp$ (as $\langle u, A^* A v_1 \rangle = \langle A u, A v_1 \rangle = 0$ for all $u \in \ker(A)$), we have $(I - \mu_0 A^* A) v = v_0 + (I - \mu_0 A^* A) v_1$ with $v_0 \perp (I - \mu_0 A^* A) v_1$. Thus
   $$\|v_0\|^2 \le \|v_0\|^2 + \|(I - \mu_0 A^* A) v_1\|^2 = \|(I - \mu_0 A^* A) v\|^2 \le \delta_\Sigma(\mu_0 A^* A)^2 \|v\|^2,$$
   so **$\delta_{\ker} \le \delta_\Sigma(\mu_0 A^* A)$ for every $\mu_0 > 0$**, with strict inequality (potentially $\delta_{\ker} = 0$ while $\delta_\Sigma(\mu_0 A^* A) \to 1$) whenever $A$ is ill-conditioned on $\ker(A)^\perp$.

---

## 1. Resolution of Open Question 1 (Section 3): Modified RED Without Orthogonality

**Open Question 1**: *Does modified RED converge to a stable solution with a generic restricted $\beta$-Lipschitz projection $P_\Sigma$ without the orthogonality approximation assumption $\|P_\Sigma - P_\Sigma^\perp\|_2 \le \eta$?*

**Answer**: **YES**, with a **strictly sharper** contraction rate, **zero** $\eta$-bias, and **identical** identifiability condition $\delta\beta < 1$ to GPGD for all $\lambda \in (0, 1]$ whenever $0 < \mu \le 2/\|A\|_{\mathrm{op}}^2$.

### Theorem 1 (Modified RED Convergence Without Orthogonality)
Let $\Sigma \subset \mathcal{H}$ be arbitrary, $\hat{x} \in \Sigma$, $y = A\hat{x} + e$, and let $P_\Sigma$ be any restricted $\beta$-Lipschitz generalized projection onto $\Sigma$ ($\beta \ge 0$). Suppose $\mu A^* A$ has RIC $\delta \in [0, 1)$ on $\Sigma - \Sigma$, and let $\lambda \in \mathbb{R}$ satisfy
$$r := |\lambda|\delta\beta + |1-\lambda|\|I - \mu A^* A\|_{\mathrm{op}} < 1.$$
Then the modified RED iterates $z_n = (1-\lambda)x_n + \lambda P_\Sigma(x_n)$, $x_{n+1} = z_n - \mu A^*(Az_n - y)$ satisfy, for every $n \ge 0$:
$$\|x_n - \hat{x}\| \le r^n \|x_0 - \hat{x}\| + \frac{1 - r^n}{1 - r} \|\mu A^* e\| \le r^n \|x_0 - \hat{x}\| + \frac{|\mu|}{1 - r} \|A^* e\|.$$

### Proof of Theorem 1
Since $y = A\hat{x} + e$, we have for every $n \ge 0$:
$$x_{n+1} - \hat{x} = z_n - \hat{x} - \mu A^*(A(z_n - \hat{x}) - e) = (I - \mu A^* A)(z_n - \hat{x}) + \mu A^* e.$$
Directly decompose $z_n - \hat{x}$ as an affine combination of $x_n - \hat{x}$ and $P_\Sigma(x_n) - \hat{x}$ (instead of splitting via $x_n - P_\Sigma(x_n)$ as in Paper Theorem 3.1):
$$z_n - \hat{x} = (1-\lambda) x_n + \lambda P_\Sigma(x_n) - \big((1-\lambda)\hat{x} + \lambda\hat{x}\big) = (1-\lambda)(x_n - \hat{x}) + \lambda\big(P_\Sigma(x_n) - \hat{x}\big).$$
By linearity of $I - \mu A^* A$ and the triangle inequality:
$$\|x_{n+1} - \hat{x}\| \le |1-\lambda| \|(I - \mu A^* A)(x_n - \hat{x})\| + |\lambda| \|(I - \mu A^* A)(P_\Sigma(x_n) - \hat{x})\| + \|\mu A^* e\|.$$
Bound the first two terms:
- $\|(I - \mu A^* A)(x_n - \hat{x})\| \le \|I - \mu A^* A\|_{\mathrm{op}} \|x_n - \hat{x}\|$.
- Since $P_\Sigma(x_n) \in \Sigma$ and $\hat{x} \in \Sigma$, we have $P_\Sigma(x_n) - \hat{x} \in \Sigma - \Sigma$. By the RIC of $\mu A^* A$ and the restricted $\beta$-Lipschitz property of $P_\Sigma$:
  $$\|(I - \mu A^* A)(P_\Sigma(x_n) - \hat{x})\| \le \delta \|P_\Sigma(x_n) - \hat{x}\| \le \delta\beta \|x_n - \hat{x}\|.$$
Combining yields the one-step recursion
$$\|x_{n+1} - \hat{x}\| \le r \|x_n - \hat{x}\| + \|\mu A^* e\|.$$
Since $0 \le r < 1$, straightforward induction on $n$ gives
$$\|x_n - \hat{x}\| \le r^n \|x_0 - \hat{x}\| + \left(\sum_{j=0}^{n-1} r^j\right)\|\mu A^* e\| = r^n \|x_0 - \hat{x}\| + \frac{1-r^n}{1-r}\|\mu A^* e\| \le r^n \|x_0 - \hat{x}\| + \frac{|\mu|}{1-r}\|A^* e\|. \qquad \square$$

### Corollary 1.1 (Same Identifiability Condition as GPGD for All $\lambda \in (0, 1]$)
If $0 < \mu$ and $\mu \|A\|_{\mathrm{op}}^2 \le 2$, then $\|I - \mu A^* A\|_{\mathrm{op}} \le 1$ (proved by Lemma A.1 below with $q_0 = 1$). Consequently, for **every** $\lambda \in (0, 1]$:
$$r = \lambda\delta\beta + (1-\lambda)\|I - \mu A^* A\|_{\mathrm{op}} \le \lambda\delta\beta + (1-\lambda) = 1 - \lambda(1 - \delta\beta).$$
Hence $r < 1$ holds **whenever $\delta\beta < 1$** — strictly improving Paper Theorem 3.1 (which required $\delta\beta < \lambda$ when $\|I - \mu A^* A\|_{\mathrm{op}} = 1$, plus proximinality and $\|P_\Sigma - P_\Sigma^\perp\| \le \eta$) and refuting the paper's remark that $\lambda < 1$ degrades identifiability.

### Remark 1.2 (Necessity of $\|I - \mu A^* A\|_{\mathrm{op}}$)
The factor $\|I - \mu A^* A\|_{\mathrm{op}}$ cannot be eliminated: in $\mathbb{R}^2$ with $\Sigma = \mathbb{R} e_1$, $P_\Sigma = P_\Sigma^\perp$, $A = \mathrm{diag}(1, M)$ ($M > 0$), $\mu = 1$, $\hat{x} = 0$, $e = 0$, we have $\delta = 0$ (GPGD reaches $0$ in 1 step), yet for $x_0 = e_2$, modified RED satisfies $x_n = \big((1-\lambda)(1 - M^2)\big)^n e_2$, which diverges whenever $|1-\lambda|(M^2 - 1) > 1$.

---

## 2. Core Spectral-Free Operator Lemmas (For Theorems 2A & 3A)

These two elementary lemmas work in **any** real Hilbert space $\mathcal{H}$ and completely avoid the spectral theorem.

### Lemma A.1 (Spectral-Free Operator Norm Bound for $Q = q_0 I - \mu A^* A$)
Let $q_0 > 0$, $\mu \ge 0$, and $L \ge 0$ satisfy $\|A v\| \le \sqrt{L}\|v\|$ for all $v \in \mathcal{H}$ (e.g., $L = \|A\|_{\mathrm{op}}^2$) and $\mu L \le 2 q_0$. Set $Q := q_0 I - \mu A^* A$. Then for every $v \in \mathcal{H}$:
$$\|Q v\| \le q_0 \|v\|, \qquad \text{hence } \|Q\|_{\mathrm{op}} \le q_0.$$

**Proof**:
First note $\|A^* w\| \le \sqrt{L}\|w\|$ for all $w \in \mathcal{Y}$ (since $\|A^* w\|^2 = \langle A^* w, A^* w \rangle = \langle w, A A^* w \rangle \le \|w\| \|A A^* w\| \le \|w\| \sqrt{L} \|A^* w\|$, dividing by $\|A^* w\|$ when nonzero). Expanding the squared norm:
$$\|Q v\|^2 = \|q_0 v - \mu A^* A v\|^2 = q_0^2 \|v\|^2 - 2 q_0 \mu \langle v, A^* A v \rangle + \mu^2 \|A^* A v\|^2.$$
Since $\langle v, A^* A v \rangle = \|A v\|^2$ and $\|A^* A v\|^2 \le L \|A v\|^2$:
$$\|Q v\|^2 \le q_0^2 \|v\|^2 - 2 q_0 \mu \|A v\|^2 + \mu^2 L \|A v\|^2 = q_0^2 \|v\|^2 + \mu(\mu L - 2 q_0)\|A v\|^2 \le q_0^2 \|v\|^2,$$
since $\mu \ge 0$ and $\mu L - 2 q_0 \le 0$. Taking square roots gives $\|Q v\| \le q_0 \|v\|$. $\square$

### Lemma A.2 (Reid's Inequality / Subspace Norm Bound for Symmetric Positive Operators)
Let $K \subset \mathcal{H}$ be a linear subspace, $T : \mathcal{H} \to \mathcal{H}$ a linear operator such that:
1. $T$ is symmetric on $K$: $\forall u, v \in K,\ \langle u, T v \rangle = \langle T u, v \rangle$,
2. $T$ leaves $K$ invariant: $\forall u \in K,\ T u \in K$,
3. $0 \le \langle u, T u \rangle \le s \|u\|^2$ for all $u \in K$, where $s \ge 0$.

Then for every $w \in K$:
$$\|T w\| \le s \|w\|.$$

**Proof**:
Define the symmetric bilinear form $B(u, v) := \langle u, T v \rangle$ on $K \times K$, with $B(u, u) \ge 0$ for all $u \in K$.
- *Generalized Cauchy–Schwarz*: For any $u, v \in K$, $B(u, v)^2 \le B(u, u) B(v, v)$. Indeed, for all $t \in \mathbb{R}$,
  $$0 \le B(u + t v, u + t v) = B(u, u) + 2 t B(u, v) + t^2 B(v, v).$$
  - If $B(v, v) = 0$: if $B(u, v) \neq 0$, setting $t = -\frac{B(u,u)+1}{2 B(u,v)}$ gives $-1 \ge 0$, contradiction; hence $B(u, v) = 0$ and $0 \le 0$.
  - If $B(v, v) > 0$: setting $t = -\frac{B(u, v)}{B(v, v)}$ gives $0 \le B(u, u) - \frac{B(u, v)^2}{B(v, v)}$, so $B(u, v)^2 \le B(u, u) B(v, v)$.
- *Applying to $u = w \in K$ and $v = T w \in K$*: Since $T$ is symmetric on $K$,
  $$\|T w\|^4 = \langle T w, T w \rangle^2 = \langle w, T(T w) \rangle^2 = B(w, T w)^2 \le B(w, w) \cdot B(T w, T w).$$
  Using hypothesis (3) for both $w \in K$ and $T w \in K$:
  $$\|T w\|^4 \le (s \|w\|^2)(s \|T w\|^2) = s^2 \|w\|^2 \|T w\|^2.$$
  If $\|T w\| = 0$, trivially $\|T w\| = 0 \le s \|w\|$. If $\|T w\| > 0$, dividing by $\|T w\|^2 > 0$ gives $\|T w\|^2 \le s^2 \|w\|^2$, hence $\|T w\| \le s \|w\|$. $\square$

### Lemma A.3 (Telescoping Power Bound Under RIC)
Let $Q = q_0 I - \mu A^* A$ with $q_0 > 0$, $\mu > 0$, $\mu_0 > 0$, and $q_1 := q_0 - \frac{\mu}{\mu_0}$. Assume $0 \le q_1 < q_0$ and $\|Q\|_{\mathrm{op}} \le q_0$. Suppose $\mu_0 A^* A$ has RIC $\delta \in [0, 1)$ on $\Sigma - \Sigma$. Then for every $m \ge 0$ and every $p \in \Sigma - \Sigma$:
$$\|Q^m p\| \le \big(\delta q_0^m + (1 - \delta) q_1^m\big) \|p\|.$$

**Proof**:
First observe the exact identity
$$Q - q_1 I = (q_0 - q_1) I - \mu A^* A = \frac{\mu}{\mu_0}(I - \mu_0 A^* A) = (q_0 - q_1)(I - \mu_0 A^* A).$$
For $m = 0$, $\|Q^0 p\| = \|p\| = (\delta \cdot 1 + (1-\delta)\cdot 1)\|p\|$.
For $m \ge 1$, since $Q$ and $q_1 I$ commute, telescoping gives
$$Q^m - q_1^m I = \left(\sum_{k=0}^{m-1} Q^k q_1^{m-1-k}\right)(Q - q_1 I) = \left(\sum_{k=0}^{m-1} Q^k q_1^{m-1-k}\right)(q_0 - q_1)(I - \mu_0 A^* A).$$
Applying to $p \in \Sigma - \Sigma$ and taking norms (using $\|Q^k\|_{\mathrm{op}} \le q_0^k$, $q_1 \ge 0$, $q_0 - q_1 > 0$, and $\|(I - \mu_0 A^* A)p\| \le \delta \|p\|$):
$$\|(Q^m - q_1^m I) p\| \le \left(\sum_{k=0}^{m-1} q_0^k q_1^{m-1-k}\right)(q_0 - q_1) \|(I - \mu_0 A^* A) p\| = (q_0^m - q_1^m) \|(I - \mu_0 A^* A) p\| \le \delta(q_0^m - q_1^m)\|p\|.$$
Finally, by the triangle inequality,
$$\|Q^m p\| \le q_1^m \|p\| + \|(Q^m - q_1^m I) p\| \le \big(q_1^m + \delta(q_0^m - q_1^m)\big)\|p\| = \big(\delta q_0^m + (1-\delta)q_1^m\big)\|p\|. \qquad \square$$

### Lemma A.4 (Unified Strong-Induction Convergence Engine)
Let $(e_n)_{n \ge 0}$ be a sequence of non-negative reals satisfying, for all $n \ge 0$:
$$e_n \le q_0^n e_0 + \lambda \beta \sum_{j=0}^{n-1} \big(a q_0^{n-1-j} + b q_1^{n-1-j}\big) e_j + \eta_{\mathrm{noise}},$$
where $\lambda \in (0, 1)$, $q_0 = 1 - \lambda$, $0 \le q_1 < q_0$, $\beta \ge 0$, $a \ge 0$, $b \ge 0$, $\eta_{\mathrm{noise}} \ge 0$. Set
$$\Gamma := \beta \left(a + b \frac{\lambda}{1 - q_1}\right), \qquad \text{and assume } \Gamma < 1.$$
Define $\alpha := \frac{1 - \Gamma}{2} \in \left(0, \frac{1}{2}\right]$ and $\rho := 1 - \alpha \lambda \in (q_0, 1)$. Then for **all** $n \ge 0$:
$$e_n \le \frac{1 + \Gamma}{1 - \Gamma} \rho^n e_0 + \frac{\eta_{\mathrm{noise}}}{1 - \Gamma}.$$

**Proof**:
First establish the key scalar inequalities:
1. Since $0 \le \Gamma < 1$, we have $\alpha = \frac{1-\Gamma}{2} \in (0, \frac{1}{2}]$, so $1 - \alpha = \frac{1+\Gamma}{2} \in [\frac{1}{2}, 1)$ and $\frac{\Gamma}{1-\alpha} = \frac{2\Gamma}{1+\Gamma} < 1$.
2. Since $\lambda \in (0, 1)$ and $0 < \alpha \le \frac{1}{2} < 1$, we have $0 \le q_1 < q_0 = 1 - \lambda < 1 - \alpha\lambda = \rho < 1$.
3. $\rho - q_0 = (1 - \alpha)\lambda$, so $\frac{\lambda}{\rho - q_0} = \frac{1}{1-\alpha}$.
4. $\rho - q_1 = (1 - q_1) - \alpha\lambda \ge (1 - \alpha)(1 - q_1)$, because
   $$\big((1 - q_1) - \alpha\lambda\big) - (1 - \alpha)(1 - q_1) = \alpha\big((1 - q_1) - \lambda\big) = \alpha(q_0 - q_1) > 0.$$
   Hence $\frac{\lambda}{\rho - q_1} \le \frac{1}{1-\alpha} \cdot \frac{\lambda}{1 - q_1}$.
5. For any $q \in [0, \rho)$ and any $n \ge 0$:
   $$\sum_{j=0}^{n-1} q^{n-1-j} \rho^j = \frac{\rho^n - q^n}{\rho - q} \le \frac{\rho^n}{\rho - q}, \qquad \sum_{j=0}^{n-1} q^{n-1-j} = \frac{1 - q^n}{1 - q} \le \frac{1}{1 - q}.$$
   *(Verified directly by multiplying by $\rho - q > 0$ or $1 - q > 0$ and telescoping, using $q^n \ge 0$.)*

Now set $M := \frac{1+\Gamma}{1-\Gamma} e_0$ and $E := \frac{\eta_{\mathrm{noise}}}{1-\Gamma}$, and prove $e_n \le M \rho^n + E$ by strong induction on $n$:
- **Base case $n = 0$**: Since $\Gamma \in [0, 1)$, $\frac{1+\Gamma}{1-\Gamma} \ge 1$ and $E \ge 0$, so $e_0 \le M \rho^0 + E$.
- **Inductive step**: Assume $e_j \le M \rho^j + E$ for all $0 \le j < n$. Substituting into the hypothesis:
  - $q_0^n e_0 \le \rho^n e_0$ (as $0 < q_0 < \rho$).
  - The $M \rho^j$ contribution is at most
    $$\lambda\beta M \left(a \frac{\rho^n}{\rho - q_0} + b \frac{\rho^n}{\rho - q_1}\right) \le \frac{\beta}{1-\alpha}\left(a + b \frac{\lambda}{1 - q_1}\right) M \rho^n = \frac{\Gamma}{1-\alpha} M \rho^n = \frac{2\Gamma}{1+\Gamma} \cdot \frac{1+\Gamma}{1-\Gamma} e_0 \rho^n = \frac{2\Gamma}{1-\Gamma} e_0 \rho^n.$$
  - The $E$ contribution is at most
    $$\lambda\beta E \left(\frac{a}{1 - q_0} + \frac{b}{1 - q_1}\right) = \beta\left(a + b \frac{\lambda}{1 - q_1}\right) E = \Gamma E.$$
  Summing all terms:
  $$e_n \le \left(1 + \frac{2\Gamma}{1-\Gamma}\right) e_0 \rho^n + \big(\Gamma E + \eta_{\mathrm{noise}}\big) = \frac{1+\Gamma}{1-\Gamma} e_0 \rho^n + \frac{\eta_{\mathrm{noise}}}{1-\Gamma} = M \rho^n + E. \qquad \square$$

---

## 3. Resolution of Open Question 2 (Section 4): Classical RED Convergence & Exact Sharpness

**Open Question 2**: *Can we prove convergence of classical RED iterations under RIC and restricted $\beta$-Lipschitz conditions with less restrictive hypotheses (without the atomic-norm equivalence constant $C_\Sigma$, without orthogonality $P_\Sigma = P_\Sigma^\perp$, without homogeneity/convexity of $\Sigma$)?*

**Answer**: **YES!** Under the **exact same** minimal identifiability hypothesis $\delta\beta < 1$ as GPGD (with zero orthogonality, zero convexity, zero $C_\Sigma$), classical RED converges globally and linearly whenever $\mu / (\lambda \mu_0) > \frac{\beta - 1}{1 - \delta\beta}$ and step sizes are small enough. Moreover, both the ratio condition and step-size condition are **sharply necessary** (Theorem 2B).

### Theorem 2A (Global Linear Convergence of Classical RED Under Minimal Hypotheses)
Let $\Sigma \subset \mathcal{H}$ be arbitrary, $\hat{x} \in \Sigma$, $y = A\hat{x} + e$, $P_\Sigma$ any restricted $\beta$-Lipschitz generalized projection onto $\Sigma$ ($\beta \ge 0$), and $L \ge 0$ with $\|A v\| \le \sqrt{L}\|v\|$ for all $v \in \mathcal{H}$. Suppose $\mu_0 > 0$ and $\mu_0 A^* A$ has RIC $\delta \in [0, 1)$ on $\Sigma - \Sigma$ with **$\delta \beta < 1$**.

Choose $\lambda \in (0, 1)$ and $\mu > 0$, setting $r := \frac{\mu}{\lambda\mu_0}$, such that:
1. $\lambda + \frac{1}{2}\mu L \le 1$,
2. $\lambda + \frac{\mu}{\mu_0} \le 1$,
3. $r > \frac{\beta - 1}{1 - \delta\beta}$, equivalently $\Gamma := \beta\left(\delta + \frac{1 - \delta}{1 + r}\right) < 1$.

*(Admissible $(\mu, \lambda)$ exist whenever $\delta\beta < 1$: pick any $r > \max\!\left(0, \frac{\beta - 1}{1 - \delta\beta}\right)$, any $\lambda \in \left(0, \frac{1}{1 + r\max(\frac{1}{2}\mu_0 L,\, 1)}\right]$, and $\mu := r\mu_0\lambda$.)*

Then the Classical RED iterates $x_{n+1} = x_n - \mu A^*(A x_n - y) - \lambda(x_n - P_\Sigma(x_n))$ satisfy, for all $n \ge 0$:
$$\|x_n - \hat{x}\| \le \frac{1 + \Gamma}{1 - \Gamma}\!\left(1 - \frac{1 - \Gamma}{2}\lambda\right)^n \|x_0 - \hat{x}\| + \frac{1}{1 - \Gamma} \frac{\mu}{\lambda} \|A^* e\|.$$

### Proof of Theorem 2A
Set $e_n := x_n - \hat{x}$, $p_n := P_\Sigma(x_n) - \hat{x} \in \Sigma - \Sigma$, $q_0 := 1 - \lambda \in (0, 1)$, $q_1 := 1 - \lambda - \frac{\mu}{\mu_0} \in [0, q_0)$, and $Q := q_0 I - \mu A^* A$.
1. **Unrolling the recursion**: From Classical RED with $y = A\hat{x} + e$,
   $$e_{n+1} = Q e_n + \lambda p_n + \mu A^* e.$$
   By induction on $n$, for every $n \ge 0$:
   $$e_n = Q^n e_0 + \lambda \sum_{j=0}^{n-1} Q^{n-1-j} p_j + \sum_{j=0}^{n-1} Q^j(\mu A^* e).$$
2. **Norm bounds**: Condition (1) gives $\mu L \le 2(1-\lambda) = 2 q_0$, so Lemma A.1 gives $\|Q\|_{\mathrm{op}} \le q_0$.
   - $\|Q^n e_0\| \le q_0^n \|e_0\|$.
   - $\left\|\sum_{j=0}^{n-1} Q^j (\mu A^* e)\right\| \le \sum_{j=0}^{n-1} q_0^j \mu \|A^* e\| \le \frac{\mu}{1 - q_0}\|A^* e\| = \frac{\mu}{\lambda}\|A^* e\| =: \eta_{\mathrm{noise}}$.
   - Since $p_j \in \Sigma - \Sigma$ and $\|p_j\| \le \beta \|e_j\|$, Lemma A.3 gives for each $0 \le j < n$:
     $$\|Q^{n-1-j} p_j\| \le \big(\delta q_0^{n-1-j} + (1-\delta) q_1^{n-1-j}\big)\beta \|e_j\|.$$
3. **Apply Lemma A.4**: Taking norms in the unrolled identity yields
   $$\|e_n\| \le q_0^n \|e_0\| + \lambda\beta \sum_{j=0}^{n-1}\big(\delta q_0^{n-1-j} + (1-\delta) q_1^{n-1-j}\big)\|e_j\| + \eta_{\mathrm{noise}}.$$
   Notice $1 - q_1 = \lambda + \frac{\mu}{\mu_0} = \lambda(1 + r)$, so $\frac{\lambda}{1 - q_1} = \frac{1}{1+r}$. Thus with $a = \delta$, $b = 1 - \delta$, Lemma A.4's constant is precisely $\Gamma = \beta\left(\delta + \frac{1-\delta}{1+r}\right) < 1$, yielding the stated bound for all $n \ge 0$. $\square$

---

### Theorem 2B (Exact Sharpness & Necessary Obstructions for Classical RED)

#### Part (i): Exact Sharpness of the Ratio Threshold $r > \beta - 1$ at $\delta = 0$ (Spurious Fixed Point)
Take $\mathcal{H} = \mathcal{Y} = \mathbb{R}$, $\Sigma = \{0, 1\}$, $A = I$ ($\mu_0 = 1$, $\delta = 0$), $\hat{x} = 0$, $e = 0$, and the exact orthogonal projection $P_\Sigma(z) := 1$ if $z \ge \frac{1}{2}$ and $0$ if $z < \frac{1}{2}$ (so $P_\Sigma(z) \in P_\Sigma^\perp(z)$ for all $z$, with exact restricted Lipschitz constant $\beta = 2$, and $\delta\beta = 0 < 1$).
- **GPGD** ($\mu = 1$) and **Modified RED** ($\mu = 1$, any $\lambda \in \mathbb{R}$) reach $x_1 = 0 = \hat{x}$ in **one step** from every $x_0 \in \mathbb{R}$.
- **Classical RED**: For **every** $\lambda > 0$ and $\mu > 0$ with $r = \mu / \lambda \le 1 = \beta - 1$, the point
  $$x^* := \frac{\lambda}{\lambda + \mu} \in \left[\frac{1}{2}, 1\right)$$
  is a **nonzero fixed point** of Classical RED ($x_n = x^* \neq 0$ for all $n \ge 0$ when $x_0 = x^*$). Indeed, $x^* \ge \frac{1}{2}$ (as $\mu \le \lambda$) implies $P_\Sigma(x^*) = 1$, and
  $$x^* - \mu x^* - \lambda(x^* - 1) = (1 - \mu - \lambda)\frac{\lambda}{\lambda + \mu} + \lambda = \frac{\lambda}{\lambda + \mu} = x^*.$$
  *(Moreover, when $\mu < \lambda$ and $\lambda + \mu \le 1$, every $x_0 \ge \frac{1}{2}$ remains in $[\frac{1}{2}, \infty)$ and converges exponentially to $x^* \neq \hat{x}$!)*

#### Part (ii): Step-Size Instability at $\lambda = 1$ Even on a 1D Linear Subspace with Exact Orthogonal Projection ($\beta = 1$)
Take $\mathcal{H} = \mathbb{R}^2$, $\mathcal{Y} = \mathbb{R}$, $\Sigma = \mathbb{R} e_1 = \{(t, 0) : t \in \mathbb{R}\}$, $P_\Sigma(z_1, z_2) = (z_1, 0) = P_\Sigma^\perp(z)$ ($\beta = 1$, $\eta = 0$), $\hat{x} = (0, 0)$, $e = 0$, and
$$A = \begin{pmatrix} 1 & \frac{5}{6} \end{pmatrix}, \qquad \mu = 1.$$
Then:
1. **RIC & operator norm**: For $v = (t, 0) \in \Sigma - \Sigma$, $(I - A^T A)v = (0, -\frac{5}{6} t)$, so $\delta = \frac{5}{6} < 1$ and $\delta\beta = \frac{5}{6} < 1$. Also $\|A\|_{\mathrm{op}}^2 = 1 + \frac{25}{36} = \frac{61}{36} < 2$, so $\|I - A^T A\|_{\mathrm{op}} = 1$.
2. **GPGD** ($\mu = 1$): $x_{n+1} = (0, -\frac{5}{6} x_n^{(1)})$, so $x_n = (0, 0)$ for all $n \ge 2$ from any $x_0 \in \mathbb{R}^2$.
3. **Modified RED** ($\mu = 1$, any $\lambda \in (0, 1]$): Converges linearly by Theorem 1 with rate $r = 1 - \frac{\lambda}{6} < 1$.
4. **Classical RED** ($\mu = 1, \lambda = 1$): Iteration matrix is $M_{\mathrm{RED}} = \begin{pmatrix} 0 & -5/6 \\ -5/6 & -25/36 \end{pmatrix}$. Starting from $x_0 = (2, 3)$, exact induction gives
   $$x_n = \left(-\frac{5}{4}\right)^n (2, 3) \qquad \forall\, n \ge 0,$$
   so $\|x_n\|_2 = \left(\frac{5}{4}\right)^n \sqrt{13} \to +\infty$ exponentially!
   *(Verification: $M_{\mathrm{RED}}(2, 3) = (-5/2,\, -5/3 - 25/12) = (-5/2,\, -15/4) = -\frac{5}{4}(2, 3)$.)*

---

## 4. Resolution of Open Question 3 (Section 4): Theoretical Set-up Warranting RED Over GPGD

**Open Question 3**: *What theoretical set-up would warrant the use of a (classical or modified) RED scheme instead of GPGD as convergence rates and identifiability properties appear worse than GPGD?*

**Answer**: **Ill-conditioned inverse problems** (deblurring, deconvolution, super-resolution, non-Cartesian MRI) with $\kappa^+(A) = \sigma_{\max}(A)/\sigma_{\min}^+(A) \gg 1$ and non-orthogonal / large-$\beta$ denoisers!
- GPGD applies the full projection $P_\Sigma$ at every step, coupling $\beta$ with the **full RIC** $\delta_\Sigma(\mu A^* A) \ge \frac{\kappa_\Sigma^2 - 1}{\kappa_\Sigma^2 + 1}$, which approaches $1$ under ill-conditioning even when $\ker(A) = \{0\}$ (and GPGD can diverge for **every** $\mu > 0$, Theorem 3B).
- **Both Classical RED and Modified RED** dampen the denoiser update relative to the data-fidelity gradient, **completely decoupling conditioning on $\ker(A)^\perp$ from null-space identifiability**: both converge globally and linearly under the **strictly weaker null-space condition $\delta_{\ker} \beta < 1$**, completely independent of $\kappa^+(A)$!

### Theorem 3A (Null-Space Convergence Beyond GPGD's RIP Regime — Both Classical & Modified RED)
Let $\Sigma \subset \mathcal{H}$ be arbitrary, $\hat{x} \in \Sigma$, $y = A\hat{x} + e$, $P_\Sigma$ any restricted $\beta$-Lipschitz generalized projection onto $\Sigma$ ($\beta \ge 0$), and $L \ge 0$ with $\|A v\| \le \sqrt{L}\|v\|$ for all $v \in \mathcal{H}$. Assume:
- **Coercivity on $\ker(A)^\perp$**: There exists $\sigma_{\min} > 0$ such that
  $$\forall\, w \in (\ker A)^\perp,\qquad \sigma_{\min}^2 \|w\|^2 \le \|A w\|^2.$$
- **Null-space alignment**: $\delta_{\ker} \in [0, 1)$ satisfies $\|\Pi_{\ker(A)}(x_1 - x_2)\| \le \delta_{\ker}\|x_1 - x_2\|$ for all $x_1, x_2 \in \Sigma$, with
  $$\delta_{\ker} \beta < 1.$$

#### Part (i): Classical RED under $\delta_{\ker}\beta < 1$
Let $\lambda \in (0, 1)$ and $\mu > 0$ satisfy:
1. $\lambda + \mu L \le 1$,
2. $\Gamma_{\mathrm{null}} := \beta\left(\delta_{\ker} + \frac{1}{1 + \frac{\mu}{\lambda}\sigma_{\min}^2}\right) < 1$ *(equivalently $\frac{\mu}{\lambda}\sigma_{\min}^2 > \frac{\beta}{1 - \delta_{\ker}\beta} - 1$)*.

Then for all $n \ge 0$, the Classical RED iterates satisfy:
$$\|x_n - \hat{x}\| \le \frac{1 + \Gamma_{\mathrm{null}}}{1 - \Gamma_{\mathrm{null}}}\!\left(1 - \frac{1 - \Gamma_{\mathrm{null}}}{2}\lambda\right)^n \|x_0 - \hat{x}\| + \frac{1}{1 - \Gamma_{\mathrm{null}}}\frac{\mu}{\lambda}\|A^* e\|.$$

#### Part (ii): Modified RED under $\delta_{\ker}\beta < 1$
Let $\mu > 0$ satisfy $\mu L \le 1$, set $s := 1 - \mu \sigma_{\min}^2 \in [0, 1)$, and let $\lambda \in (0, 1)$ satisfy
$$\Gamma_{\mathrm{mod}} := \beta\left(\delta_{\ker} + \frac{\lambda s}{1 - (1-\lambda)s}\right) < 1.$$
*(Since $\frac{\lambda s}{1 - (1-\lambda)s} \to 0$ as $\lambda \to 0^+$ and $\delta_{\ker}\beta < 1$, this holds for all sufficiently small $\lambda \in (0, 1)$.)*

Then for all $n \ge 0$, the Modified RED iterates satisfy:
$$\|x_n - \hat{x}\| \le \frac{1 + \Gamma_{\mathrm{mod}}}{1 - \Gamma_{\mathrm{mod}}}\!\left(1 - \frac{1 - \Gamma_{\mathrm{mod}}}{2}\lambda\right)^n \|x_0 - \hat{x}\| + \frac{1}{1 - \Gamma_{\mathrm{mod}}}\frac{\mu}{\lambda}\|A^* e\|.$$

### Proof of Theorem 3A

**Common Subspace Setup**: Let $K_0 := \ker(A)$ (closed linear subspace of $\mathcal{H}$) and $K_1 := (\ker A)^\perp$. Every $p \in \mathcal{H}$ decomposes orthogonally as $p = p_0 + p_1$ with $p_0 = \Pi_{K_0}(p) \in K_0$, $p_1 = p - p_0 \in K_1$, $\|p_1\| \le \|p\|$.
Note that $A^* A$ is symmetric, vanishes on $K_0$, and maps $K_1 \to K_1$ (for $u \in K_0, w \in K_1$, $\langle u, A^* A w \rangle = \langle A u, A w \rangle = 0$).

**Proof of Part (i) (Classical RED)**:
Set $q_0 := 1 - \lambda \in (0, 1)$, $Q := q_0 I - \mu A^* A$, and $q_1 := 1 - \lambda - \mu \sigma_{\min}^2$.
- Since $\sigma_{\min}^2 \le L$ (if $K_1 \neq \{0\}$; if $K_1 = \{0\}$ then $p_1 = 0$ and the $p_1$ term vanishes trivially; to keep $q_1 \ge 0$ unconditionally, note that if $K_1 = \{0\}$ then $p = p_0$ so $\|Q^m p\| = q_0^m \|p_0\| \le \delta_{\ker} q_0^m \|p\| \le (\delta_{\ker} q_0^m + \max(0, q_1)^m)\|p\|$, and if $K_1 \neq \{0\}$ then taking any unit $w \in K_1$ gives $\sigma_{\min}^2 \le \|Aw\|^2 \le L$, so $q_1 = 1 - \lambda - \mu\sigma_{\min}^2 \ge 1 - \lambda - \mu L \ge 0$!).
- For any $u \in K_1$:
  $$\langle u, Q u \rangle = (1 - \lambda)\|u\|^2 - \mu \|A u\|^2.$$
  By $\mu \|A u\|^2 \le \mu L \|u\|^2 \le (1-\lambda)\|u\|^2$ and $\mu \|A u\|^2 \ge \mu \sigma_{\min}^2 \|u\|^2$, we have
  $$0 \le \langle u, Q u \rangle \le q_1 \|u\|^2 \qquad \forall\, u \in K_1.$$
  Since $Q$ is symmetric and leaves $K_1$ invariant, **Lemma A.2 (Reid's inequality)** yields $\|Q w\| \le q_1 \|w\|$ for all $w \in K_1$, and by induction $\|Q^m w\| \le q_1^m \|w\|$ for all $m \ge 0$ and $w \in K_1$.
- For $p \in \Sigma - \Sigma$ with $p = p_0 + p_1$: $Q^m p_0 = q_0^m p_0$, so
  $$\|Q^m p\| \le \|Q^m p_0\| + \|Q^m p_1\| \le \delta_{\ker} q_0^m \|p\| + q_1^m \|p_1\| \le \big(\delta_{\ker} q_0^m + q_1^m\big)\|p\|.$$
- Also by Lemma A.1 ($\mu L \le 1 - \lambda \le 2 q_0$), $\|Q\|_{\mathrm{op}} \le q_0$, so $\|Q^n e_0\| \le q_0^n \|e_0\|$ and $\|\sum_{j=0}^{n-1} Q^j (\mu A^* e)\| \le \frac{\mu}{\lambda}\|A^* e\|$.
- Unrolling $e_n = Q^n e_0 + \lambda \sum_{j=0}^{n-1} Q^{n-1-j} p_j + \sum_{j=0}^{n-1} Q^j(\mu A^* e)$ and applying **Lemma A.4** with $a = \delta_{\ker}$, $b = 1$, and $\frac{\lambda}{1 - q_1} = \frac{\lambda}{\lambda + \mu\sigma_{\min}^2} = \frac{1}{1 + (\mu/\lambda)\sigma_{\min}^2}$ immediately yields Part (i)! $\square$

**Proof of Part (ii) (Modified RED)**:
Set $M := I - \mu A^* A$, $q_0 := 1 - \lambda$, $\widetilde{Q} := q_0 M$, and $q_1 := (1-\lambda) s = q_0 s \in [0, q_0)$ (where $s = 1 - \mu\sigma_{\min}^2 \in [0, 1)$, noting $s \ge 1 - \mu L \ge 0$ when $K_1 \neq \{0\}$).
- Unrolling Modified RED $e_{n+1} = \widetilde{Q} e_n + \lambda M p_n + \mu A^* e$ gives, for all $n \ge 0$:
  $$e_n = \widetilde{Q}^n e_0 + \lambda \sum_{j=0}^{n-1} \widetilde{Q}^{n-1-j} M p_j + \sum_{j=0}^{n-1} \widetilde{Q}^j (\mu A^* e).$$
- By Lemma A.1 ($\mu L \le 1 \le 2$), $\|M\|_{\mathrm{op}} \le 1$, hence $\|\widetilde{Q}\|_{\mathrm{op}} \le q_0$. Thus $\|\widetilde{Q}^n e_0\| \le q_0^n \|e_0\|$ and $\|\sum_{j=0}^{n-1} \widetilde{Q}^j(\mu A^* e)\| \le \frac{\mu}{\lambda}\|A^* e\|$.
- For any $u \in K_1$: $\langle u, M u \rangle = \|u\|^2 - \mu \|A u\|^2 \in [0, s \|u\|^2]$. Since $M$ is symmetric and leaves $K_1$ invariant, **Lemma A.2 (Reid's inequality)** gives $\|M w\| \le s \|w\|$ for all $w \in K_1$, hence $\|\widetilde{Q}^m M w\| = q_0^m \|M^{m+1} w\| \le q_0^m s^{m+1} \|w\| = s q_1^m \|w\|$ for all $m \ge 0$.
- For $p = p_0 + p_1 \in \Sigma - \Sigma$: since $M p_0 = p_0$, $\widetilde{Q}^m M p_0 = q_0^m p_0$, so
  $$\|\widetilde{Q}^m M p\| \le \|\widetilde{Q}^m M p_0\| + \|\widetilde{Q}^m M p_1\| \le \big(\delta_{\ker} q_0^m + s q_1^m\big)\|p\|.$$
- Applying **Lemma A.4** with $a = \delta_{\ker}$, $b = s$, $q_1 = (1-\lambda)s$, so $\Gamma = \beta\left(\delta_{\ker} + \frac{\lambda s}{1 - (1-\lambda)s}\right) = \Gamma_{\mathrm{mod}} < 1$, immediately yields Part (ii)! $\square$

---

### Theorem 3B (Exact Rational Underdetermined Separation Witness in $\mathbb{R}^3$)
Take $\mathcal{H} = \mathbb{R}^3$, $\mathcal{Y} = \mathbb{R}^2$ (underdetermined: $m = 2 < 3 = N$), model subspace $\Sigma = \mathbb{R} e_1 = \{(t, 0, 0) : t \in \mathbb{R}\}$, ground truth $\hat{x} = (0, 0, 0) \in \Sigma$, noiseless $e = 0$, and
$$A := \begin{pmatrix} 1 & 1 & 0 \\ 0 & 1 & 0 \end{pmatrix}, \qquad P_\Sigma(z_1, z_2, z_3) := (z_1 - 2 z_2,\ 0,\ 0).$$

Then:
1. **Verified model properties** (pure rational algebraic identities):
   - $\ker(A) = \operatorname{span}(e_3) = \{(0, 0, t) : t \in \mathbb{R}\} \neq \{0\}$ and $(\ker A)^\perp = \{(w_1, w_2, 0) : w_1, w_2 \in \mathbb{R}\}$.
   - **Null-space alignment**: $\delta_{\ker} = 0$ (since $\Sigma \perp \ker(A)$, so $\Pi_{\ker(A)}(v) = 0$ for all $v \in \Sigma - \Sigma$).
   - **Restricted Lipschitz constant**: For all $z \in \mathbb{R}^3$ and $x = (x_1, 0, 0) \in \Sigma$,
     $$5\|z - x\|^2 - \|P_\Sigma(z) - x\|^2 = 5\big((z_1 - x_1)^2 + z_2^2 + z_3^2\big) - \big((z_1 - x_1) - 2 z_2\big)^2 = \big(2(z_1 - x_1) + z_2\big)^2 + 5 z_3^2 \ge 0,$$
     so $P_\Sigma$ is restricted $\beta$-Lipschitz with exact $\beta = \sqrt{5} \le \frac{5}{2}$ (we can pass rational $\beta = \frac{5}{2}$ directly to Theorem 3A!).
   - **Coercivity & norm bounds on $A$** (pure rational SOS identities):
     - For $w = (w_1, w_2, 0) \in (\ker A)^\perp$:
       $$\|A w\|^2 - \frac{1}{4}\|w\|^2 = (w_1 + w_2)^2 + w_2^2 - \frac{1}{4}(w_1^2 + w_2^2) = \frac{1}{12}\big((3 w_1 + 4 w_2)^2 + 5 w_2^2\big) \ge 0,$$
       so $\sigma_{\min} = \frac{1}{2}$ satisfies $\sigma_{\min}^2 \|w\|^2 \le \|A w\|^2$ on $(\ker A)^\perp$.
     - For all $v = (v_1, v_2, v_3) \in \mathbb{R}^3$:
       $$3\|v\|^2 - \|A v\|^2 = 3(v_1^2 + v_2^2 + v_3^2) - \big((v_1 + v_2)^2 + v_2^2\big) = (v_1 - v_2)^2 + v_1^2 + 3 v_3^2 \ge 0,$$
       so $L = 3$ satisfies $\|A v\|^2 \le L \|v\|^2$.

2. **GPGD diverges exponentially for EVERY step size $\mu > 0$**:
   Starting from $x_0 = (1, 0, 0) \in \Sigma$, exact induction proves that for every $\mu > 0$ and every $n \ge 1$:
   $$x_n^{\mathrm{GPGD}} = (1 + \mu)^{n-1}(1 - \mu,\ -\mu,\ 0).$$
   - *Base $n = 1$*: $P_\Sigma(1, 0, 0) = (1, 0, 0)$, $A^T A(1, 0, 0) = (1, 1, 0)$, so $x_1 = (1, 0, 0) - \mu(1, 1, 0) = (1 - \mu, -\mu, 0)$.
   - *Step $n \to n+1$*: $P_\Sigma(x_n) = (1+\mu)^{n-1}\big((1-\mu) - 2(-\mu), 0, 0\big) = (1+\mu)^n (1, 0, 0)$, so $x_{n+1} = (1+\mu)^n(I - \mu A^T A)(1, 0, 0) = (1+\mu)^n(1-\mu, -\mu, 0)$.
   Since $(1-\mu)^2 + \mu^2 = \frac{1}{2} + 2(\mu - \frac{1}{2})^2 \ge \frac{1}{2}$, we get
   $$\|x_n^{\mathrm{GPGD}} - \hat{x}\|_2 \ge \frac{1}{\sqrt{2}}(1 + \mu)^{n-1} \longrightarrow +\infty \qquad \forall\, \mu > 0.$$

3. **Classical RED converges globally and linearly** (direct rational instantiation of Theorem 3A(i)!):
   Take $\lambda = \frac{1}{25}, \mu = \frac{7}{25}$ with $\beta = \frac{5}{2}, \delta_{\ker} = 0, \sigma_{\min} = \frac{1}{2}, L = 3$:
   - $\lambda + \mu L = \frac{1}{25} + \frac{21}{25} = \frac{22}{25} \le 1$,
   - $\Gamma_{\mathrm{null}} = \frac{5}{2} \cdot \frac{1}{1 + 7 \cdot \frac{1}{4}} = \frac{5}{2} \cdot \frac{4}{11} = \frac{10}{11} < 1$,
   - Rate $\rho = 1 - \frac{1 - 10/11}{2} \cdot \frac{1}{25} = \frac{549}{550} < 1$, so for **every** $x_0 \in \mathbb{R}^3$ and $n \ge 0$:
     $$\|x_n^{\mathrm{RED}}\|_2 \le 21 \left(\frac{549}{550}\right)^n \|x_0\|_2 \longrightarrow 0.$$
   *(Bonus explicit diagonalization at $\lambda = \frac{1}{15}, \mu = \frac{4}{15}$: $M_{\mathrm{RED}}$ has exact rational eigenbasis $u_1 = (2,-1,0), u_2 = (3,4,0), u_3 = (0,0,1)$ with eigenvalues $\frac{14}{15}, \frac{1}{5}, \frac{14}{15}$.)*

4. **Modified RED converges globally and linearly** (direct rational instantiation of Theorem 3A(ii)!):
   Take $\mu = \frac{1}{3}, \lambda = \frac{1}{20}$ with $\beta = \frac{5}{2}, \delta_{\ker} = 0, \sigma_{\min} = \frac{1}{2}, L = 3$:
   - $\mu L = 1 \le 1$, $s = 1 - \frac{1}{3}\cdot\frac{1}{4} = \frac{11}{12}$,
   - $\Gamma_{\mathrm{mod}} = \frac{5}{2} \cdot \frac{\frac{1}{20}\cdot\frac{11}{12}}{1 - \frac{19}{20}\cdot\frac{11}{12}} = \frac{55}{62} < 1$,
   - Rate $\rho = 1 - \frac{1 - 55/62}{2}\cdot\frac{1}{20} = \frac{2473}{2480} < 1$, so for **every** $x_0 \in \mathbb{R}^3$ and $n \ge 0$:
     $$\|x_n^{\mathrm{modRED}}\|_2 \le \frac{117}{7}\left(\frac{2473}{2480}\right)^n \|x_0\|_2 \longrightarrow 0.$$

---

## 5. Lean 4 Formalization Blueprint (Mathlib v4.36.0)

1. **General Hilbert-space setting** (Theorems 1, 2A, 3A):
   - Work over `{E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]` and `A : E →L[ℝ] F` with `A.adjoint : F →L[ℝ] E` (`ContinuousLinearMap.adjoint_inner_left`).
   - Using `L : ℝ` with `hA : ∀ v, ‖A v‖ ^ 2 ≤ L * ‖v‖ ^ 2` (or `‖A v‖ ≤ √L * ‖v‖`) avoids awkward operator-norm conversions when instantiating concrete witnesses like Theorem 3B!
   - **Zero spectral theorem** anywhere:
     - Lemma A.1 uses only `inner_sub_left`/`inner_sub_right`, `ContinuousLinearMap.adjoint_inner_left`, and `nlinarith`.
     - Lemma A.2 (Reid's inequality) is ~20 lines of pure `inner` algebra + `nlinarith` on `t = -(B u v) / (B v v)`.
     - Lemma A.3 (telescoping) uses `Finset.sum_range_sub` (or direct induction on `m` for `Q^m - q_1^m • I` — induction on `m` might be even shorter than `Finset.sum`!).
       *Pro-tip for Lemma A.3*: Prove directly by induction on `m : ℕ` that `‖(Q ^ m) p - q_1 ^ m • p‖ ≤ δ * (q_0 ^ m - q_1 ^ m) * ‖p‖`!
       Check the 2-line induction step:
       $$Q^{m+1} p - q_1^{m+1} p = Q(Q^m p - q_1^m p) + q_1^m (Q - q_1 I) p$$
       $$\implies \|Q^{m+1} p - q_1^{m+1} p\| \le q_0 \cdot \delta(q_0^m - q_1^m)\|p\| + q_1^m \cdot (q_0 - q_1)\delta\|p\| = \delta(q_0^{m+1} - q_1^{m+1})\|p\|!!$$
       **NO FINITE SUM AT ALL!! LITERALLY A 3-LINE INDUCTION ON `m`!!**
     - Lemma A.4 (strong induction engine) uses `Nat.strongRecOn` and `Finset.sum_range_le` / geometric sum `geom_sum_eq`.
   - For Theorem 3A: `K0 := LinearMap.ker A.toLinearMap` is closed (`A.ker.isClosed` / `IsClosed.completeSpace_coe`), so `K0.HasOrthogonalProjection` holds automatically (`Submodule.HasOrthogonalProjection.ofCompleteSpace`), giving `p = p0 + p1` via `Submodule.starProjection_add_starProjection_orthogonal` (or `orthogonalProjection` + `mem_orthogonal`).
2. **Concrete witnesses** (Theorems 2B and 3B):
   - Theorem 2B(i): Directly over `ℝ` (`E = F = ℝ`, `A = ContinuousLinearMap.id ℝ ℝ`).
   - Theorem 2B(ii): `EuclideanSpace ℝ (Fin 2)` and `ℝ` — exact eigenvector `(2, 3)` with `x_n = (-5/4)^n • (2, 3)`.
   - Theorem 3B: `EuclideanSpace ℝ (Fin 3)` and `EuclideanSpace ℝ (Fin 2)` — every bound (`σ_min = 1/2`, `L = 3`, `β = 5/2`, `δ_ker = 0`) is a one-line `nlinarith` sum-of-squares identity, and Classical/Modified RED convergence follows immediately by applying Theorem 3A(i) and Theorem 3A(ii) with exact rational parameters (`λ = 1/25, μ = 7/25` and `λ = 1/20, μ = 1/3`)!
