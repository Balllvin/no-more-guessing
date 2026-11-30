# Rigorous Enclosure for the Cubic-Lattice Dimer Constant $\ell_3$

## Summary of Result

We prove and machine-certify that the close-packed dimer constant (residual entropy per lattice site, natural logarithm) of the simple cubic lattice $\mathbb{Z}^3$ satisfies
$$0.4466724497 \le \ell_3 \le 0.4520097346,$$
which lies strictly inside the claimed rational interval
$$\ell_3 \in [0.446672,\; 0.452010].$$

This improves both endpoints over previously reported rigorous bounds:

| Bound | Value | Reference / Method |
| --- | --- | --- |
| Previous lower (refereed) | $0.4400758\ldots$ | Minc (1983) / Schrijver (1998), $\tfrac{1}{2}\log(5^5/6^4)$ |
| Previous lower (refereed) | $0.4410758\ldots$ | Csikvári (2016), $\tfrac{1}{2}\log(5^5/6^4) + 0.001$ |
| **This work (lower)** | **$0.4466724497$** | **4-cycle + 36 six-cycle Heilmann–Lieb system (`mpmath.iv`)** |
| **This work (upper)** | **$0.4520097346$** | **$5\times 5$ diagonal transfer matrix, exact `int64` Collatz–Wielandt** |
| Previous upper (preprint) | $0.452130$ | He (2026), $5\times 5$ diagonal transfer matrix, $p=2$ (16.5 h) |
| Previous upper (refereed) | $0.457547$ | Lundow (2001), $4\times 6$ rectangular transfer matrix |

Both bounds are computed and certified from scratch in `run.py` using only Python 3.12 stdlib, `numpy`, and `mpmath` (`mpmath.iv`), running in ~95 seconds on 1 CPU core and ~1.7 GiB peak RAM.

---

## Part 1: Proof of the Lower Bound ($\ell_3 \ge 0.4466724497$)

### 1.1 Periodic vs. Free Boundary Conditions

For any integer $N \ge 3$, let $B_{2N} = \{0, \dots, 2N-1\}^3 \subset \mathbb{Z}^3$ be the open box and let $T_N = (\mathbb{Z}/2N\mathbb{Z})^3$ be the $2N \times 2N \times 2N$ cubic torus. Then $T_N$ is a finite, simple, $6$-regular, bipartite, vertex- and edge-transitive graph on $8N^3$ vertices. Let $\operatorname{pm}(T_N)$ be the number of perfect matchings of $T_N$, and $m_s(B_{2N})$ the number of $s$-matchings of $B_{2N}$.

1. Since $B_{2N}$ is a spanning subgraph of $T_N$, $f(2N, 2N, 2N) \le \operatorname{pm}(T_N)$.
2. Conversely, $T_N$ has $12N^2$ wrap-around edges $E_{\mathrm{wrap}}$ not present in $B_{2N}$. Removing $W = M \cap E_{\mathrm{wrap}}$ from a perfect matching $M$ of $T_N$ yields a matching of $B_{2N}$ of size $s = 4N^3 - |W| \in [4N^3 - 12N^2, 4N^3]$. Summing over all $2^{12N^2}$ subsets $W \subseteq E_{\mathrm{wrap}}$,
   $$\operatorname{pm}(T_N) \le 2^{12N^2} (12N^2 + 1) \max_{s \in [4N^3 - 12N^2,\, 4N^3]} m_s(B_{2N}).$$
   By Hammersley (1966) (see also Friedland–Peled 2005, Theorem 4.1), the monomer-dimer entropy $\lambda_3(p) = \lim_{N\to\infty} \frac{1}{8N^3} \log m_{s_N}(B_{2N})$ exists for every sequence $2s_N/(8N^3) \to p \in [0, 1]$, is continuous on $[0, 1]$, and satisfies $\lambda_3(1) = \ell_3$. Taking $\frac{1}{8N^3}\log(\cdot)$ as $N \to \infty$ gives
   $$\ell_3 = \lim_{N\to\infty} \frac{1}{8N^3} \log \operatorname{pm}(T_N).$$

Thus any lower bound on $\frac{1}{8N^3}\log \operatorname{pm}(T_N)$ that holds uniformly for all $N \ge 3$ immediately holds for $\ell_3$.

### 1.2 Csikvári's Entropy-Gap Formula

Fix $N \ge 3$ and write $G = T_N$ ($d = 6$, $v(G) = 2n = 8N^3$). Let $M(H, t) = \sum_{k \ge 0} m_k(H) t^k$ be the matching generating function of a graph $H$ at activity $t > 0$. Define the dimer density $p = p(G, t) = \frac{t M'(G, t)}{n M(G, t)} \in (0, 1)$, its inverse $t = t(G, p)$, and the entropy function $\lambda_G(p) = \frac{\log M(G, t)}{2n} - \frac{1}{2} p \log t$. By Csikvári (2016, Proposition 2.1), $\lambda_G(0) = 0$, $\lambda_G(1) = \frac{\log \operatorname{pm}(G)}{2n}$, and $\frac{d}{dp}\lambda_G(p) = -\frac{1}{2}\log t(G, p)$.

Let $\mathbb{G}_6(p) = \frac{1}{2}\bigl(p\log\frac{6}{p} + (6-p)\log(1 - \frac{p}{6}) - 2(1-p)\log(1-p)\bigr)$ be the Bethe entropy of the $6$-regular tree, so $\mathbb{G}_6(1) = \frac{1}{2}\log(5^5/6^4)$. Define the gap function $g_G(p) = \lambda_G(p) - \mathbb{G}_6(p)$ and write $q = p/6 \in (0, 1/6)$. Differentiating gives (Csikvári 2016, Section 4):
$$g'_G(p) = \frac{1}{2} \log\left(\frac{q(1-q)}{t(1-6q)^2}\right) = \frac{1}{2}\log\left(\frac{1}{1 - \frac{r}{q(1-q)}}\right),$$
where $r := q(1-q) - t(1-6q)^2$.

Since $G = T_N$ is vertex- and edge-transitive, for any vertex $u$ and any edge $(u, v) \in E(G)$,
$$\frac{M(G - u, t)}{M(G, t)} = 1 - p = 1 - 6q, \qquad \frac{M(G - \{u, v\}, t)}{M(G, t)} = \frac{q}{t}.$$
By the Heilmann–Lieb path-sum identity (Heilmann–Lieb 1972; Godsil 1993; Csikvári 2016, Lemma 2.5(c)), for any bipartite graph $H$ and any two vertices $a, b \in V(H)$,
$$M(H, t) M(H - \{a, b\}, t) - M(H - a, t) M(H - b, t) = -\sum_{P \in \mathcal{P}_{a, b}(H)} (-t)^{|P|-1} M(H \setminus P, t)^2, \tag{HL}$$
where $\mathcal{P}_{a, b}(H)$ is the set of simple paths in $H$ connecting $a$ and $b$, and $|P|$ is the number of vertices of $P$. Note the sign:
- If $a, b$ lie in **opposite** bipartition classes, every $P \in \mathcal{P}_{a,b}(H)$ has $|P|$ even, so every term on the right-hand side of (HL) is $+t^{|P|-1} M(H\setminus P, t)^2 \ge 0$.
- If $a, b$ lie in the **same** bipartition class, every $P \in \mathcal{P}_{a,b}(H)$ has $|P|$ odd, so every term on the right-hand side of (HL) is $-t^{|P|-1} M(H\setminus P, t)^2 \le 0$.

Applying (HL) to $H = G$ and an edge $(u, v) \in E(G)$, separating the 1-edge path $P = (u, v)$ (which contributes $+t M(G-\{u,v\},t)^2$), dividing by $M(G, t)^2$, and multiplying by $t$ yields Csikvári's exact identity:
$$r = q(1-q) - t(1-6q)^2 = \sum_{\substack{P \in \mathcal{P}_{u,v}(G) \\ P \neq (u,v)}} t^{|P|} \left(\frac{M(G \setminus P, t)}{M(G, t)}\right)^2. \tag{1}$$

### 1.3 Local Matching Identities Around $(u, v)$

Fix $u = (0,0,0)$ and $v = (1,0,0)$ in $G = T_N$ ($N \ge 3$). Let $x = (0,1,0)$, $y = (1,1,0)$, $w_{\mathrm{opp}} = (-1,0,0)$, and $C_4 = \{u, v, x, y\}$. Write $M(H) := M(H, t)$.

**Step 1 (Vertex expansion at $u$ in $G - v$).**
In $G - v$, the vertex $u$ has five neighbors: four perpendicular neighbors $(0, \pm 1, 0), (0, 0, \pm 1)$ (all equivalent to $x$ by cubic automorphisms of $T_N$ fixing $(u, v)$) and the opposite neighbor $w_{\mathrm{opp}}$. Expanding matchings of $G - v$ according to whether $u$ is matched gives
$$M(G - v) = M(G - \{u, v\}) + t \bigl(4 M(G - \{u, v, x\}) + M(G - \{u, v, w_{\mathrm{opp}}\})\bigr).$$
Dividing by $M(G)$ and defining $A_4 := M(G-\{u,v,x\})/M(G)$ and $A_{\mathrm{opp}} := M(G-\{u,v,w_{\mathrm{opp}}\})/M(G)$ gives $1 - 6q = q/t + t(4 A_4 + A_{\mathrm{opp}})$. Multiplying by $t(1 - 6q)$ and substituting $t(1 - 6q)^2 = q(1-q) - r$:
$$t^2(1 - 6q)(4 A_4 + A_{\mathrm{opp}}) = q(1 - q) - r - q(1 - 6q) = 5q^2 - r. \tag{2}$$

**Step 2 (Same-color (HL) on $G - u$).**
In the bipartite graph $G - u$, $v$ and $w_{\mathrm{opp}}$ lie in the same bipartition class. By (HL),
$$M(G - u) M(G - \{u, v, w_{\mathrm{opp}}\}) \le M(G - \{u, v\}) M(G - \{u, w_{\mathrm{opp}}\}).$$
Dividing by $M(G)^2$ and multiplying by $t^2$ gives $t^2(1 - 6q) A_{\mathrm{opp}} \le q^2$. Subtracting from (2) gives
$$t^2(1 - 6q) A_4 \ge q^2 - \frac{r}{4}. \tag{3}$$

**Step 3 (Opposite-color (HL) on $G' := G - \{u, v\}$).**
Define $\alpha := M(G' - x)/M(G') = t A_4 / q$ and $u_4 := t M(G - C_4)/M(G')$. By reflection across the bisector $x_1 \mapsto 1 - x_1 \pmod{2N}$, $G' - x \cong G' - y$, so $M(G' - y)/M(G') = \alpha$. Using (3) and $t(1 - 6q)^2 = q(1-q) - r$, whenever $r < q(1-q)$ and $r \le 4q^2$:
$$\sqrt{t}\,\alpha = \frac{t^2(1-6q) A_4}{q \sqrt{t(1-6q)^2}} \ge \frac{q^2 - r/4}{q \sqrt{q(1-q) - r}} =: \Phi(q, r). \tag{4}$$

In $G'$, $x$ and $y$ lie in opposite bipartition classes and are connected by the edge $(x, y)$ as well as three intact 4-cycle paths $P'_1, P'_2, P'_3$ of length $3$ ($|P'_j| = 4$):
- $P'_1 = (x, (0,2,0), (1,2,0), y)$, so $G' \setminus P'_1 = G \setminus P_1$ where $P_1 = C_4 \cup \{(0,2,0), (1,2,0)\}$ (a planar $1\times 2$ rectangle);
- $P'_2 = (x, (0,1,1), (1,1,1), y)$ and $P'_3 = (x, (0,1,-1), (1,1,-1), y)$, so $G' \setminus P'_2 = G \setminus P_2$ and $G' \setminus P'_3 = G \setminus P_3$ (two congruent bent two-square L-shapes).

Define $u_{6, 1} := t M(G \setminus P_1)/M(G - C_4)$ and $u_{6, 2} := t M(G \setminus P_2)/M(G - C_4) = t M(G \setminus P_3)/M(G - C_4)$. Applying (HL) to $(x, y)$ in $G'$, keeping $(x, y)$ and $P'_1, P'_2, P'_3$, dividing by $M(G')^2$, and multiplying by $t$:
$$u_4 - u_4^2 \ge t \alpha^2 + u_4^2\bigl(u_{6,1}^2 + 2 u_{6,2}^2\bigr). \tag{5}$$

**Step 4 (Vertex expansion at $x$ in $G' - y$ and (HL) on $H := G - C_4$).**
In $G' - y = G - \{u, v, y\}$, vertex $x = (0,1,0)$ has four remaining neighbors:
$$w_1 = (0,2,0), \quad w_2 = (0,1,1), \quad w_3 = (0,1,-1), \quad w_4 = (-1,1,0).$$
Expanding $M(G' - y)$ at $x$ and dividing by $M(G - C_4)$ yields
$$\frac{t\alpha}{u_4} = \frac{M(G' - y)}{M(G - C_4)} = 1 + t(B_1 + B_2 + B_3 + B_4), \qquad B_j := \frac{M(H - w_j)}{M(H)}.$$
Two automorphisms of $T_N$ preserve $C_4$:
- Reflection $(x_1, x_2, x_3) \mapsto (x_1, x_2, -x_3)$ fixes $C_4$ and maps $w_2 \leftrightarrow w_3$, so $B_2 = B_3$.
- Reflection $(x_1, x_2, x_3) \mapsto (1 - x_2, 1 - x_1, x_3)$ maps $(0,0,0)\leftrightarrow (1,1,0)$, fixes $(1,0,0)$ and $(0,1,0)$, hence preserves $C_4$, and maps $w_1 = (0,2,0) \leftrightarrow (-1,1,0) = w_4$, so $B_1 = B_4$.

Setting $x_1 := \sqrt{t} B_1 \ge 0$ and $x_2 := \sqrt{t} B_2 \ge 0$, we obtain
$$2(x_1 + x_2) = \frac{\sqrt{t}\,\alpha}{u_4} - \frac{1}{\sqrt{t}}. \tag{6}$$
Next, pair $w_1$ with $w'_1 = (1,2,0)$ and $w_2$ with $w'_2 = (1,1,1)$. Reflection $x_1 \mapsto 1 - x_1 \pmod{2N}$ preserves $C_4$ and swaps $w_1 \leftrightarrow w'_1$ and $w_2 \leftrightarrow w'_2$, so $M(H - w'_j)/M(H) = B_j$ ($j = 1, 2$). Since $(w_j, w'_j) \in E(H)$ connects opposite bipartition classes, applying (HL) on $H$ and keeping the single edge $(w_j, w'_j)$ yields
$$u_{6, j} - u_{6, j}^2 \ge t B_j^2 = x_j^2 \qquad (j = 1, 2). \tag{7}$$
Since $u(1-u) \le 1/4$ for all $u \in \mathbb{R}$, (7) implies $x_j \in [0, 1/2]$ and $u_{6, j} \ge \psi(x_j)$, where
$$\psi(x) := \frac{1 - \sqrt{1 - 4x^2}}{2}, \qquad \varphi(x) := \psi(x)^2 \quad \text{on } [0, 1/2].$$

**Step 5 (Exact count of 4-cycles and 36 congruent 6-cycles through $(u, v)$).**
In $\mathbb{Z}^3$ (and identically in $T_N$ for all $N \ge 3$, since all vertices lie in $[-1, 2] \times [-2, 2] \times [-2, 2]$ of diameter $\le 4 < 2N$), the set $\mathcal{P}_{u,v}(T_N) \setminus \{(u,v)\}$ contains:
- $4$ paths of 4 vertices (one for each 4-cycle through $(u, v)$), each congruent to $C_4$ with $t^4 (M(G - C_4)/M(G))^2 = q^2 u_4^2$;
- $12$ distinct simple paths of 6 vertices whose vertex sets are planar $1\times 2$ rectangles congruent to $P_1$ ($4$ where $(u, v)$ is a short side and $8$ where $(u, v)$ is half of a long side), each contributing $t^6 (M(G - P_1)/M(G))^2 = q^2 u_4^2 u_{6,1}^2$;
- $24$ distinct simple paths of 6 vertices whose vertex sets are bent two-square L-shapes congruent to $P_2$ ($8$ where $(u, v)$ is parallel to the shared edge and $16$ where $(u, v)$ is perpendicular to the shared edge), each contributing $t^6 (M(G - P_2)/M(G))^2 = q^2 u_4^2 u_{6,2}^2$.

Substituting these 40 distinct paths into (1) gives
$$r \ge 4 q^2 u_4^2 \bigl(1 + 3 u_{6,1}^2 + 6 u_{6,2}^2\bigr). \tag{8}$$

### 1.4 Analytic Elimination and `mpmath.iv` Interval Certification

Observe that $u_{6,1}^2 + 2 u_{6,2}^2$ appears in (5) and $3(u_{6,1}^2 + 2 u_{6,2}^2)$ appears in (8), with $u_{6,1}^2 + 2 u_{6,2}^2 \ge \varphi(x_1) + 2\varphi(x_2)$.

**Lemma (Monotonicity of $\Phi$).**
*For $q \in [q_a, q_b] \subset (0, 1/6]$ and $0 \le r \le r_0 \le q_a^2 < q_a(1-q_a)$, we have $\Phi(q, r) \ge \Phi(q_a, r_0)$.*
*Proof.* First, $\partial_r \Phi(q, r) = \frac{6q^2 - 2q + r}{8q(q(1-q)-r)^{3/2}} \le \frac{q(7q - 2)}{8q(q(1-q)-r)^{3/2}} < 0$ since $7q \le 7/6 < 2$. Hence $\Phi(q, r) \ge \Phi(q, r_0)$. Next, write $\Phi(q, r_0) = f(q)/\sqrt{h(q)}$ with $f(q) = \sqrt{q} - \frac{r_0}{4 q^{3/2}}$ and $h(q) = 1 - q - \frac{r_0}{q}$. On $[q_a, q_b]$, $f(q) > 0$, $f'(q) = \frac{1}{2\sqrt{q}} + \frac{3r_0}{8q^{5/2}} > 0$, $h(q) > 0$, and $h'(q) = -1 + \frac{r_0}{q^2} \le -1 + \frac{r_0}{q_a^2} \le 0$. Thus $\Phi(q, r_0)$ is strictly increasing in $q$, so $\Phi(q, r_0) \ge \Phi(q_a, r_0)$. $\square$

**Lemma (Convexity lower bound on $\varphi(x_1) + 2\varphi(x_2)$).**
*On $[0, 1/2)$, $\psi'(x) = \frac{2x}{\sqrt{1-4x^2}} \ge 0$ and $\psi''(x) = \frac{2}{(1-4x^2)^{3/2}} > 0$, so $\varphi'(x) = 2\psi(x)\psi'(x) = \frac{4x\psi(x)}{\sqrt{1-4x^2}} \ge 0$ and $\varphi''(x) = 2(\psi')^2 + 2\psi\psi'' > 0$. By continuity on $[0, 1/2]$, for any $s \in (0, 1]$, any interior point $x_1^* \in (0, 1/2)$ with $x_2^* = s - x_1^* \in (0, 1/2)$, and all $x_1, x_2 \in [0, 1/2]$ with $x_1 + x_2 \ge s$,*
$$\varphi(x_1) + 2\varphi(x_2) \ge \varphi(x_1^*) + 2\varphi(x_2^*) + \bigl(\varphi'(x_1^*) - 2\varphi'(x_2^*)\bigr)(x_1 - x_1^*).$$
Choosing $x_1^*$ near the root of $\varphi'(x_1^*) = 2\varphi'(s - x_1^*)$ and enclosing $x_1 - x_1^* \in [-x_1^*, \frac{1}{2} - x_1^*]$ in `mpmath.iv` produces a strictly certified lower bound $W_{\mathrm{lb}}(s)$ on $\varphi(x_1) + 2\varphi(x_2)$ without any 2D subdivision. (If $s > 1$, no $x_1, x_2 \in [0, 1/2]$ satisfy $x_1 + x_2 \ge s$, giving an immediate contradiction.)

On each exact rational subinterval $[p_a, p_b] = [6 q_a, 6 q_b] \subset [1/100, 1]$ (800 abutting bins) and candidate exact rational $r_0 \le q_a^2$, `run.py` proves $r(q) > r_0$ for all $q \in [q_a, q_b]$ by refuting $r \in [0, r_0]$:
- From $t = (q(1-q)-r)/(1-6q)^2$, we have $1/\sqrt{t} \le (1 - 6q_a)/\sqrt{q_a(1-q_a)-r_0}$ for all $q \in [q_a, q_b)$ and $r \in [0, r_0]$.
- From (8) and $r \le r_0$, $u_4 \le u_{4,\max} := \sqrt{r_0}/(2q_a)$ (verified $< 1/2$). From (5), $u_4 \ge u_{4,\min} := \psi(\Phi(q_a, r_0))$.
- Recursively bisecting $[u_{4,\min}, u_{4,\max}]$ into subintervals $[u_a, u_b]$ (at most depth 14), $u_4 - u_4^2 \le u_b - u_b^2$ (as $u_b < 1/2$), $x_1 + x_2 \ge s_{\mathrm{lb}} := \frac{1}{2}(\Phi(q_a, r_0)/u_b - 1/\sqrt{t_{\min}})$, and $[u_a, u_b]$ is refuted in outward-rounded `mpmath.iv` arithmetic if $s_{\mathrm{lb}} > 1$, or $u_b - u_b^2 < \Phi(q_a, r_0)^2 + u_a^2 W_{\mathrm{lb}}(s_{\mathrm{lb}})$ (contradicting (5)), or $r_0 < 4 q_a^2 u_a^2 (1 + 3 W_{\mathrm{lb}}(s_{\mathrm{lb}}))$ (contradicting (8)).

Once all leaves are refuted, $r(q) > r_0$ on $[q_a, q_b]$, so $g'_G(p) > \frac{1}{2}\log\frac{1}{1 - r_0/(q_b(1-q_b))}$ for all $p \in [p_a, p_b]$. Summing $(p_b - p_a)\cdot \frac{1}{2}\log\frac{1}{1 - r_0/(q_b(1-q_b))}$ over all 800 bins (and using $g'_G(p) \ge 0$ on $[0, 1/100]$) in `mpmath.iv` certifies
$$\ell_3 \ge \frac{1}{2}\log\frac{5^5}{6^4} + 0.006596607148\ldots \ge 0.4466724497.$$

---

## Part 2: Proof of the Upper Bound ($\ell_3 \le 0.4520097346$)

### 2.1 Diagonal-Layer Transfer Matrix and 2-Lift Inequality

Following He (2026, Theorem 2.1), for integers $m, n \ge 2$ let $V_{m,n} = \mathbb{Z}/m\mathbb{Z} \times \mathbb{Z}/n\mathbb{Z}$ and $D = \{(0,0), (1,0), (0,1)\} \subset V_{m,n}$. Define the $mn \times mn$ biadjacency matrix $A_{m,n}$ by $\langle \vec{u} | A_{m,n} | \vec{v} \rangle = \mathbf{1}_D(\vec{v} - \vec{u})$ and the $2^{mn} \times 2^{mn}$ transfer matrix $T_{m,n}$ indexed by subsets $U, V \subseteq V_{m,n}$ by
$$\langle U | T_{m,n} | V \rangle = \begin{cases} \operatorname{per} A_{m,n}[U, V_{m,n}\setminus V] & \text{if } |U| + |V| = mn, \\ 0 & \text{otherwise.} \end{cases}$$

For even $l \ge 4$, the quotient graph $\mathbb{T}_{m,n,l} = \mathbb{Z}^3 / \langle m(\vec{e}_1-\vec{e}_3),\, n(\vec{e}_2-\vec{e}_3),\, l\vec{e}_3\rangle$ is simple, $6$-regular, and bipartite; its vertices partition into $l$ diagonal layers $x_1 + x_2 + x_3 \equiv k \pmod l$ isomorphic to $V_{m,n}$, with biadjacency matrix $A_{m,n}$ between consecutive layers, so $\operatorname{pm}(\mathbb{T}_{m,n,l}) = \operatorname{tr}(T_{m,n}^l)$ (He 2026, Lemma 2.2).

For any bipartite graph $G$ and any 2-lift $H$ of $G$, Csikvári's 2-lift inequality (Csikvári 2017, Lemma 4.2) gives $M(H, t) \le M(G, t)^2$ for all $t \ge 0$, whence $\operatorname{pm}(H) \le \operatorname{pm}(G)^2$ by taking the leading coefficient as $t \to \infty$. Since $\mathbb{T}_{2m,n,l}$ and $\mathbb{T}_{m,2n,l}$ are 2-lifts of $\mathbb{T}_{m,n,l}$, iterating $p$ times in each of the first two coordinates and using that $\Lambda_{2^p m, 2^p n, 2^p} = \langle 2^p m \vec{e}_1, 2^p n \vec{e}_2, 2^p \vec{e}_3 \rangle$ is rectangular yields
$$f(2^p m, 2^p n, 2^p) \le \operatorname{pm}(\mathbb{T}_{2^p m, 2^p n, 2^p}) \le \operatorname{pm}(\mathbb{T}_{m,n,2^p})^{2^{2p}} = \bigl(\operatorname{tr}(T_{m,n}^{2^p})\bigr)^{2^{2p}} \le \bigl(2^{mn} \rho(T_{m,n})^{2^p}\bigr)^{2^{2p}}.$$
Taking $\frac{1}{2^{3p} mn} \log(\cdot)$ and letting $p \to \infty$ gives
$$\ell_3 \le \frac{1}{mn} \log \rho(T_{m,n}). \tag{9}$$

### 2.2 Site-by-Site Factorization and Exact Collatz–Wielandt Certification at $(m, n) = (5, 5)$

By the Collatz–Wielandt theorem (Horn–Johnson 2012, Theorem 8.1.26), since $T_{5,5}$ is entrywise nonnegative, for **any** strictly positive vector $v \in \mathbb{Z}_{>0}^{2^{25}}$:
$$\rho(T_{5,5}) \le \max_{U \subseteq V_{5,5}} \frac{(T_{5,5} v)_U}{v_U}. \tag{10}$$
Note that how $v$ is found has no bearing on rigor; only the positivity of $v$ and the exact evaluation of $T_{5,5} v$ and the ratio bound matter.

To evaluate $T_{m,n} v$ in $O(m n \cdot 2^{mn})$ operations instead of enumerating $3^{|U|}$ matchings per state, we decompose $T_{m,n} = \sum_{R \subseteq \{0,\dots,n-1\}} T^{(R)}$, where $R$ fixes the subset of sites $(m-1, y)$ in the bottom row matched vertically across the wrap-around to $(0, y)$ in row $0$. For each $R$, starting from $F_0[W] = v[V_{m,n} \setminus W]$, we consume $w_{(0, y)}$ for $y \in R$ and sweep sites $(x, y)$ in raster order: at $y = 0$, $w_{(x, 0)}$ is copied into one temporary extra bit (size $2^{mn+1}$); for $1 \le y \le n-2$, each site updates the buffer strictly in-place (reading from $w_{(x,y)} = 0$ and adding to $w_{(x,y)} = 1$); at $y = n-1$, the extra bit is consumed and dropped back to size $2^{mn}$.

Let $S$ denote the horizontal cyclic shift $(S v)[U] = v[\text{shift}_y(U)]$. Since $S$ commutes with $T_{m,n}$ and $S^{-s} T^{(R)} S^s = T^{(\text{shift}_s(R))}$, for any strictly $S$-invariant vector $v$ ($S v = v$) we have the exact integer identity
$$n \cdot (T_{m,n} v) = \sum_{s=0}^{n-1} S^{-s} \left(\sum_{[R]} |[R]|\, T^{(R)} v\right), \tag{11}$$
where $[R]$ ranges over the cyclic-shift orbits of $2^{\{0,\dots,n-1\}}$ (only $8$ orbits for $n = 5$). At startup, `run.py` explicitly verifies `_matvec_T_inplace` bit-for-bit against direct permanent enumeration of $n(T_{m,n} v)$ on $(2, 2)$ and $(3, 3)$.

**Phase 1 (Heuristic vector construction, `float32`).**
Using zero-copy `float32` views inside the preallocated `int64` buffers (keeping total peak RAM around ~1.7 GiB, well under the 2 GiB limit), `run.py` runs 5 iterations of $T_{5,5}^2$ with sector-by-sector normalization (by popcount $|U| \in \{0, \dots, 25\}$), balances each dual sector pair $(i, 25-i)$ using one additional matvec, rounds to positive `int32` entries, and symmetrizes over all 5 horizontal cyclic shifts to form $v \in \mathbb{Z}_{>0}^{2^{25}}$. It then explicitly asserts $1 \le v_U \le 1.5 \times 10^7$ and exact $S$-invariance $S v = v$ for all $2^{25}$ states.

**Phase 2 (Exact `int64` certification).**
Using a single exact `int64` pass of (11), `run.py` computes $w = 5 (T_{5,5} v) \in \mathbb{Z}^{2^{25}}$.
- **Overflow proof:** Within any row of $n = 5$ sites, each site update adds at most two shifted nonnegative slices to an existing nonnegative slice, multiplying the maximum entry by at most $3$ per site and $3^5 = 243 < 2^8$ per row. Asserting $0 \le \min(A_{\mathrm{base}})$ and $\max(A_{\mathrm{base}}) < 2^{52}$ before and after every row guarantees every intermediate entry stays strictly below $243 \cdot 2^{52} < 2^{60} \ll 2^{63} - 1$. Accumulating `out += flat_A` asserts $\max(\text{out}) < 2^{58}$, and summing the 5 cyclic shifts asserts $\max < 2^{61} \ll 2^{63} - 1$. Hence signed 64-bit overflow is mathematically impossible at every instruction.
- **Exact ratio certification:** Let $P = w_{U^*}$ and $Q = v_{U^*}$ achieve the maximum ratio. Writing $P = q_0 Q + r_0$ with $0 \le r_0 < Q$, we assert $q_0 \max(v) < 2^{61}$ and $r_0 \max(v) < 2^{61}$ (zero overflow) and verify in exact `int64` arithmetic across all $2^{25}$ states that
  $$w_U \le q_0 v_U + \lfloor (r_0 v_U) / Q \rfloor = \lfloor P v_U / Q \rfloor \iff \frac{w_U}{v_U} \le \frac{P}{Q}.$$
  For our run, $P = 2{,}324{,}862{,}656{,}975$ and $Q = 5{,}751{,}670$, proving
  $$\rho(T_{5,5}) \le \frac{P}{5Q} = \frac{2{,}324{,}862{,}656{,}975}{28{,}758{,}350}.$$
  Evaluating $\frac{1}{25}\log(P/(5Q))$ in 30-digit outward-rounded `mpmath.iv` interval arithmetic and rounding outward to 10 decimal places certifies $\ell_3 \le 0.4520097346$.

---

## Error Analysis and Verification

- **No floating-point trust:** All floating-point computations (`_propose_r0_1d` and Phase 1 `float32` power iteration) serve solely to propose witnesses ($r_0$ values and the positive integer vector $v$). Every inequality entering the final interval is certified exclusively via exact integer arithmetic (`int64` with explicit nonnegativity and overflow bounds) and outward-rounded interval arithmetic (`mpmath.iv`).
- **Outward decimal rounding:** The final 10-digit decimal strings `lo_str` and `hi_str` are verified in `mpmath.iv` to satisfy `Fraction(lo_str) <= lo_iv.a` and `Fraction(hi_str) >= hi_iv.b`, and `claim.json` states the clean 6-decimal-place outer enclosure `["0.446672", "0.452010"]`.

## References

- P. Csikvári, *Matchings in vertex-transitive bipartite graphs*, Israel J. Math. **215** (2016), 99–134 (arXiv:1407.5409).
- P. Csikvári, *Lower matching conjecture, and a new proof of Schrijver's and Gurvits's theorems*, J. Eur. Math. Soc. **19** (2017), 1811–1835 (arXiv:1406.0766).
- S. Friedland and U. N. Peled, *Theory of computation of multidimensional entropy with an application to the monomer-dimer problem*, Adv. Appl. Math. **34** (2005), 486–522 (arXiv:math/0402009).
- C. D. Godsil, *Algebraic Combinatorics*, Chapman & Hall, 1993.
- J. M. Hammersley, *Existence theorems and Monte Carlo methods for the monomer-dimer problem*, in Research Papers in Statistics (ed. F. N. David), Wiley (1966), 125–146.
- Q. He, *A new upper bound on the dimer constant of $\mathbb{Z}^3$*, arXiv:2607.28810 (2026).
- O. J. Heilmann and E. H. Lieb, *Theory of monomer-dimer systems*, Commun. Math. Phys. **25** (1972), 190–232.
- R. A. Horn and C. R. Johnson, *Matrix Analysis* (2nd ed.), Cambridge University Press, 2012.
- P. H. Lundow, *Compression of transfer matrices*, Discrete Math. **231** (2001), 321–329.
- A. Schrijver, *Counting 1-factors in regular bipartite graphs*, J. Combin. Theory Ser. B **72** (1998), 122–135.
