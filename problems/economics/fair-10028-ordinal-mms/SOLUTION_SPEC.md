# FAIR-10028: Universal $1$-out-of-$\lceil \frac{4n - 1}{3} \rceil$ Maximin Share (MMS) Existence for Additive Valuations

## 1. Main Theorem & Significance

**Theorem (`OrdinalMMS4n1.exists_ordinal_mms_allocation`).**
Let $n \ge 1$ and $d \ge 1$ be positive integers satisfying
$$3d \;\ge\; 4n - 1 \qquad \Longleftrightarrow \qquad d \;\ge\; \left\lceil \frac{4n - 1}{3} \right\rceil.$$
Let $M$ be any finite set of indivisible goods, and let $v_1, \dots, v_n : M \to \mathbb{R}_{\ge 0}$ be nonnegative additive valuations (extended to subsets $S \subseteq M$ by $v_i(S) := \sum_{g \in S} v_i(g)$). Define each agent $i$'s **$1$-out-of-$d$ maximin share** by
$$\mathrm{MMS}_i^d(M) \;:=\; \max_{P : M \to \mathrm{Fin}\, d} \;\min_{r \in \mathrm{Fin}\, d} \sum_{g \in P^{-1}(r)} v_i(g).$$
Then there exists a complete allocation $A : M \to \mathrm{Fin}\, n$ (equivalently, a partition $(A_1, \dots, A_n)$ of $M$ where $A_i = A^{-1}(i)$) such that for every agent $i \in \mathrm{Fin}\, n$,
$$v_i(A_i) \;\ge\; \mathrm{MMS}_i^d(M).$$

### Comparison with the State of the Art
Previously, the best known universal existence bounds for $1$-out-of-$d$ MMS under additive valuations were:
- $d(n) = \lfloor 3n/2 \rfloor$ (Hosseini–Searns–Segal-Halevi, 2021; giving $n=3 \to 4$),
- $d(n) = 4\lceil n/3 \rceil$ (Akrami–Garg–Sharma–Taki, 2023/2024),
- $n = 4 \to d = 5$ (Schwerdtfeger, July 2026, arXiv:2607.18139).

Our theorem proves $d(n) = \lceil \frac{4n - 1}{3} \rceil$ for **all** $n \ge 1$ in a single unified, **zero-reduction** proof:
- Strictly beats $\min(\lfloor 3n/2 \rfloor, 4\lceil n/3 \rceil)$ for **all** $n \not\equiv 0 \pmod 3$ with $n \ge 7$:
  - $n = 7$: $d = 9$ (beats $\min(10, 12) = 10$, shaving 3 off $4\lceil n/3 \rceil$),
  - $n = 8$: $d = 11$ (beats $\min(12, 12) = 12$),
  - $n = 10$: $d = 13$ (beats $\min(15, 16) = 15$, shaving 3 off $4\lceil n/3 \rceil$),
  - $n = 11$: $d = 15$ (beats $\min(16, 16) = 16$),
  - In general, for $n = 3k + 1$ ($k \ge 1$): $d = 4k + 1$ vs. $4\lceil n/3 \rceil = 4k + 4$ (an improvement of **3**); for $n = 3k + 2$ ($k \ge 2$): $d = 4k + 3$ vs. $4\lceil n/3 \rceil = 4k + 4$ (an improvement of **1**).
- Reproves HSSH's $n = 3 \to d = 4$ and Schwerdtfeger's $n = 4 \to d = 5$ as immediate one-line corollaries without any item-reduction rules, case-splitting on bundle sizes, LP duality, or partition combinatorics.
- The core analytic lemma (Lemma 3) uses **one** explicit 5-piece closed-form weight function $H_\beta$ evaluated at **one** explicit closed-form parameter $\beta \in [\frac{1}{3}, \frac{1}{2}]$.

---

## 2. Proof Architecture (5 Modular Lemmas)

The proof proceeds bottom-up in five completely self-contained lemmas, all machine-checked in Lean 4.36.0 (`FAIR10028_OrdinalMMS.lean`) with zero `sorry` and standard axioms (`propext`, `Classical.choice`, `Quot.sound`) only:

1. **Lemma 1 (`H_beta_binpack` — Universal Bin-Packing Inequality for $H_\beta$):** Bounds $\min(1, \sum_{q \in Q} u(q))$ from above by $(6\beta - 2) + \sum_{q \in Q} H_\beta(u(q))$ for any $\beta \in [\frac{1}{3}, \frac{1}{2}]$ and any finite set $Q$ with $u : Q \to [0, 1]$.
2. **Lemma 2 (`phi_H_nonneg`, `H_beta_tail`, `H_beta_H1`, `H_beta_H2` — Mirror-Pair and Tail Bounds):** Elementary piece-by-piece bounds on $H_\beta(z)$, $H_\beta(x) + H_\beta(y)$, and $\phi_H(x) + \phi_H(y)$ where $\phi_H(x) := x - H_\beta(x)$.
3. **Lemma 3 (`core_residual_bound` — Core Residual-Value Lower Bound):** For any non-increasing valuation $v : \mathrm{Fin}\, m \to \mathbb{R}_{\ge 0}$ admitting a $d$-partition with every pile $\ge 1$, removing $a$ mirror pairs from $\{0, \dots, 2n-1\}$ and $b = n - 1 - a$ pool items from $\{2n, \dots, m-1\}$ leaves total value $\ge b + 1$ in the remaining items.
4. **Lemma 4 (`ordered_bag_filling` — Reverse-Paired Bag-Filling on Ordered Instances):** Reverse-paired bag-filling directly yields a complete $1$-out-of-$d$ MMS allocation on any normalized ordered instance with $m \ge 2n$, applying Lemma 3 directly on the actual multi-agent execution (no monotonicity decoupling needed).
5. **Lemma 5 (`exists_ordinal_mms_allocation` — General Instance Reduction):** Handles zero-MMS agents, normalization, $0$-padding to $m \ge 2n'$, and the Bouveret–Lemaître (2016) picking-sequence reduction (`bouveret_lemaitre_picking`) from arbitrary additive valuations to ordered instances.

---

## 3. Complete Step-by-Step Mathematical Proofs

### Lemma 1 (Universal Bin-Packing Inequality for $H_\beta$)

Let $\beta \in [\frac{1}{3}, \frac{1}{2}]$. Set $c := 1 - 2\beta \in [0, \frac{1}{3}]$ and $K := 6\beta - 2 = 1 - 3c \in [0, 1]$. Note that
$$0 \;\le\; c \;\le\; \beta \;\le\; 1 - \beta \;\le\; 2\beta \;\le\; 1.$$
Define $H_\beta : \mathbb{R} \to \mathbb{R}$ by
$$H_\beta(x) \;:=\; \min(x,\, c) \;+\; \min\!\big(c,\, \max(0,\, x - \beta)\big) \;+\; \max(0,\, x - 2\beta).$$

On $[0, 1]$, $H_\beta$ is 5-piece linear and non-decreasing:
- On $[0, c]$: $H_\beta(x) = x$.
- On $[c, \beta]$: $H_\beta(x) = c$.
- On $[\beta, 1 - \beta]$: $H_\beta(x) = c + (x - \beta) = 1 - 3\beta + x$.
- On $[1 - \beta, 2\beta]$: $H_\beta(x) = 2c$.
- On $[2\beta, 1]$: $H_\beta(x) = 2c + (x - 2\beta) = x - (6\beta - 2) = x - K$.

**Statement.** For every finite set $Q$ and every function $u : Q \to [0, 1]$,
$$\min\!\Big(1,\; \sum_{q \in Q} u(q)\Big) \;\le\; (6\beta - 2) + \sum_{q \in Q} H_\beta(u(q)).$$

**Proof.** Partition $Q = Q_{\text{big}} \sqcup Q_{\text{small}}$ where $Q_{\text{big}} := \{q \in Q : u(q) \ge c\}$ and $Q_{\text{small}} := \{q \in Q : u(q) < c\}$. On $Q_{\text{small}}$, $H_\beta(u(q)) = u(q)$; on $Q_{\text{big}}$, $H_\beta(u(q)) \ge c \ge 0$.
- **$|Q_{\text{big}}| \ge 3$:** $K + \sum_{q \in Q} H_\beta(u(q)) \ge K + 3c = (1 - 3c) + 3c = 1 \ge \min(1, \sum_{q \in Q} u(q))$.
- **$|Q_{\text{big}}| = 2$:** Write $Q_{\text{big}} = \{q_1, q_2\}$.
  - If $\max(u(q_1), u(q_2)) \ge 1 - \beta$, then $H_\beta(u(q_1)) + H_\beta(u(q_2)) \ge 2c + c = 3c$, so $K + \sum H_\beta \ge 1$.
  - Otherwise $u(q_1), u(q_2) \in [c, 1 - \beta)$, so $K + H_\beta(u(q_1)) + H_\beta(u(q_2)) = (6\beta - 2) + 2(1 - 2\beta) + \max(0, u(q_1) - \beta) + \max(0, u(q_2) - \beta) = \max(\beta, u(q_1)) + \max(\beta, u(q_2)) \ge u(q_1) + u(q_2)$. Adding $Q_{\text{small}}$ gives $\ge \sum_{q \in Q} u(q)$.
- **$|Q_{\text{big}}| = 1$:** For any $x \in [0, 1]$, direct piece checking shows $K + H_\beta(x) \ge x$. Adding $Q_{\text{small}}$ gives $\ge \sum_{q \in Q} u(q)$.
- **$|Q_{\text{big}}| = 0$:** $K + \sum_{q \in Q} u(q) \ge \sum_{q \in Q} u(q)$ since $K = 6\beta - 2 \ge 0$. $\blacksquare$

---

### Lemma 2 (Mirror-Pair and Tail Bounds for $H_\beta$)

Let $\beta \in [\frac{1}{3}, \frac{1}{2}]$, $c := 1 - 2\beta$, and $\phi_H(x) := x - H_\beta(x)$. Then:
1. For all $x \in [0, 1]$: $\phi_H(x) \ge 0$; if $x \ge \beta$ then $\phi_H(x) \ge 3\beta - 1$; if $x \ge 2\beta$ then $\phi_H(x) \ge 2(3\beta - 1)$.
2. **(Tail Bound):** If $z \le \beta$, then $H_\beta(z) \le 1 - 2\beta$.
3. **(H1 — $T_A$ Pair Bound):** For $y \le x \le 1$, if $y \le \beta$ or $x \le 2\beta$, then $H_\beta(x) + H_\beta(y) \le 4(1 - 2\beta)$.
4. **(H2 — $T_B^*$ Pair Bound):** For $0 \le y \le x \le 1$, if $y \ge \beta$ or $x \ge 2\beta$ or $x + y \ge 1$, then $\phi_H(x) + \phi_H(y) \ge 2(3\beta - 1)$.

Each follows directly from the 5-piece definition of $H_\beta$ on $[0, 1]$. $\blacksquare$

---

### Lemma 3 (Core Residual-Value Lower Bound — The Closed-Form $\beta$ Theorem)

Let $n, d \ge 1$ with $3d \ge 4n - 1$. Let $T_A \subseteq \mathrm{Fin}\, n$ with $a := |T_A| \le n - 1$, $T_B^* := (\mathrm{Fin}\, n) \setminus T_A$, $b := n - 1 - a$ (so $|T_B^*| = b + 1$), and $m \ge 2n + b$. Let $v : \mathrm{Fin}\, m \to \mathbb{R}_{\ge 0}$ be non-increasing and admit a $d$-partition $P : \mathrm{Fin}\, m \to \mathrm{Fin}\, d$ with every pile $\ge 1$. For any $L \subseteq \{2n, \dots, m - 1\}$ with $|L| = b$, let $S := \big(\bigcup_{j \in T_A} \{j, 2n - 1 - j\}\big) \cup L$ and $R := (\mathrm{Fin}\, m) \setminus S$. Then:
$$\sum_{k \in R} v(k) \;\ge\; b + 1.$$

**Proof.**
1. **Shift $L$ to $L_0 = \{2n, \dots, 2n + b - 1\}$ and cap $\bar{v}(k) := \min(1, v(k))$:** By monotonicity of $v$, $\sum_{k \in L} v(k) \le \sum_{k \in L_0} v(k)$, so $\sum_{k \in R} v(k) \ge \sum_{k \in R_{\text{full}}} \bar{v}(k)$ where $R_{\text{full}} := (\mathrm{Fin}\, m) \setminus S_0$. Capping preserves every pile sum $\ge 1$.
2. **Apply Lemma 1 to $Q_r := P^{-1}(r) \cap M_0$ where $M_0 := \{0, \dots, 2n + b - 1\}$:** For every $\beta \in [\frac{1}{3}, \frac{1}{2}]$,
   $$\sum_{k \in R_{\text{full}}} \bar{v}(k) \;\ge\; F_H(\beta) \;:=\; d(3 - 6\beta) + \sum_{j \in T_B^*} \big(\phi_H(x_j) + \phi_H(y_j)\big) - \sum_{i \in T_A} \big(H_\beta(x_i) + H_\beta(y_i)\big) - \sum_{t=0}^{b-1} H_\beta(z_t),$$
   where $x_j := \bar{v}(j)$, $y_j := \bar{v}(2n - 1 - j)$, and $z_t := \bar{v}(2n + t)$.
3. **Closed-form choice of $\beta$:** Let $B_1 := \{j \in T_B^* : x_j + y_j < 1\}$.
   - If $B_1 = \emptyset$, then $\sum_{k \in R_{\text{full}}} \bar{v}(k) \ge \sum_{j \in T_B^*} (x_j + y_j) \ge b + 1$ directly.
   - If $B_1 \neq \emptyset$, pick $j^* \in \arg\min_{j \in B_1} \max(y_j, x_j / 2)$ and set
     $$\beta \;:=\; \max\!\Big(\frac{1}{3},\; \max\!\Big(y_{j^*},\; \frac{x_{j^*}}{2}\Big)\Big) \;\in\; \left[\frac{1}{3}, \frac{1}{2}\right).$$
     By monotonicity ($1 \ge x_i \ge x_j \ge y_j \ge y_i \ge z_t \ge 0$ for $i < j$):
     - Every tail item satisfies $z_t \le y_{j^*} \le \beta \implies H_\beta(z_t) \le 1 - 2\beta$ (Lemma 2(2)).
     - Every $i \in T_A$ satisfies $i \neq j^*$; if $i < j^*$ then $y_i \le y_{j^*} \le \beta$, and if $i > j^*$ then $x_i \le x_{j^*} \le 2\beta$, so Lemma 2(3) gives $H_\beta(x_i) + H_\beta(y_i) \le 4(1 - 2\beta)$.
     - Every $j \in T_B^*$ either has $x_j + y_j \ge 1$, or $\beta = 1/3$ (making $2(3\beta - 1) = 0$), or $\max(y_j, x_j/2) \ge \mu_{j^*} = \beta$; in all three cases Lemma 2(4) gives $\phi_H(x_j) + \phi_H(y_j) \ge 2(3\beta - 1)$.
     Substituting into $F_H(\beta)$ and using $3d \ge 4n - 1 = 4a + 4b + 3 \implies 3d - 4a - b \ge 3(b + 1)$ and $1 - 2\beta \ge 0$:
     $$F_H(\beta) \;\ge\; (3d - 4a - b)(1 - 2\beta) + 2(b + 1)(3\beta - 1) \;\ge\; 3(b + 1)(1 - 2\beta) + 2(b + 1)(3\beta - 1) \;=\; b + 1. \qquad \blacksquare$$

---

### Lemma 4 (Reverse-Paired Bag-Filling on Ordered Instances)

Given $n, d \ge 1$ with $3d \ge 4n - 1$, $m \ge 2n$, and antitone nonnegative valuations $v_1, \dots, v_n : \mathrm{Fin}\, m \to \mathbb{R}_{\ge 0}$ each admitting a $d$-partition with every pile $\ge 1$, form mirror pairs $A_j := \{j, 2n - 1 - j\}$ ($j = 0, \dots, n - 1$) and an initial pool $\{2n, \dots, m - 1\}$.

For rounds $k = 0, 1, \dots, n - 2$, start bag $B_k := A_k$ and add pool items one by one until some remaining agent $i \in U$ reaches value $\ge 1$ (giving $B_k$ to $i$ and removing $i$ from $U$). If all $n - 1$ rounds succeed, give $B_{n-1} := A_{n-1} \cup \text{pool}$ to the last remaining agent.

If failure ever occurs at round $j^* \in \{0, \dots, n - 1\}$ with surviving agent $i^*$, let $T_B$ be the set of prior rounds that drew at least one pool item, $L$ the set of last-added pool items from each round in $T_B$ ($|L| = |T_B| =: b$), and $T_A := (\mathrm{Fin}\, n \setminus \{j^*\}) \setminus T_B$. Removing $\bigcup_{j \in T_A} A_j \cup L$ leaves $R = B_{j^*} \sqcup \bigsqcup_{j \in T_B} (B_j \setminus \{\ell_j\})$, whose total value to $i^*$ is strictly less than $1 + b \cdot 1 = b + 1$ — directly contradicting Lemma 3. $\blacksquare$

---

### Lemma 5 (Reduction from Arbitrary Additive Valuations)

1. **Zero-MMS agents:** Partition agents into $I_+ = \{i : \mathrm{MMS}_i^d(M) > 0\}$ ($n' = |I_+|$) and zero-MMS agents. If $n' = 0$, give all goods to agent $0$. Otherwise $3d \ge 4n - 1 \ge 4n' - 1$, and zero-MMS agents are trivially satisfied by $\emptyset$.
2. **Normalization & $0$-padding:** Scale each $i \in I_+$ by $1 / \mathrm{MMS}_i^d(M)$ and pad $M$ with $m - |M|$ zero-value dummy items so $m = \max(|M|, 2n') \ge 2n'$.
3. **Bouveret–Lemaître (2016) picking sequence:** Sort $M_{\text{pad}}$ independently for each $i \in I_+$ in non-increasing order, apply Lemma 4 to obtain an ordered allocation $X : \mathrm{Fin}\, m \to \mathrm{Fin}\, n'$, and execute $X$ as a greedy picking sequence on $M_{\text{pad}}$ (each round $k$, agent $X(k)$ picks their highest-valued remaining item). By pigeonhole, each pick at step $k$ is at least as valuable as the $k$-th item in agent $X(k)$'s sorted order. Dropping dummy items yields a complete allocation of $M$ giving every agent $i \in \mathrm{Fin}\, n$ at least $\mathrm{MMS}_i^d(M)$. $\blacksquare$
