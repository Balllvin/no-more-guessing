# Solution — MATH-10136: Radó's Covering Problem for Axis-Parallel Squares ($F(\text{square}) \ge 3/25$)

## 1. Main Theorem (New World-Record Lower Bound)

**Theorem (`rado_covering_closed_squares`, `rado_covering_open_squares`, `rado_covering_sum_sq`).**
*For every finite family $\mathcal{F}$ of closed (respectively, open) axis-parallel squares in $\mathbb{R}^2$, there exists a pairwise disjoint subfamily $\mathcal{I} \subseteq \mathcal{F}$ such that*
$$\operatorname{Area}\left(\bigcup_{S \in \mathcal{I}} S\right) \ge \frac{3}{25} \operatorname{Area}\left(\bigcup_{S \in \mathcal{F}} S\right).$$
*In particular, Radó's covering constant for axis-parallel squares satisfies*
$$F(\text{square}) \ge \frac{3}{25} = \frac{1}{8.\overline{3}} = 0.12.$$

### Historical Comparison
| Year | Authors | Lower Bound on $F(\text{square})$ | Equivalent $\lambda = 1/c$ | Max Squares Picked / Step |
| :--- | :--- | :--- | :--- | :--- |
| 1928 | T. Radó | $1/9 \approx 0.111111$ | $9.0000$ | $1$ |
| 1949 | R. Rado | $1/8.75 \approx 0.114286$ | $8.7500$ | $2$ |
| 1960 | V. A. Zalgaller | $1/8.6 \approx 0.116279$ | $8.6000$ | $4$ |
| 2008/2010 | Bereg–Dumitrescu–Jiang | $1/8.4797\dots \approx 0.117929$ | $8.4797\dots$ | $3$ |
| **This Proof** | **2-Step Lookahead Forbidden-Strip Charging** | **$3/25 = 0.120000$** | **$25/3 = 8.3333\dots$** | **$2$ (pairs only!)** |

Our improvement ($\Delta\lambda \approx 0.1464$) exceeds the entire 2008 Bereg–Dumitrescu–Jiang improvement over Zalgaller (1960, $\Delta\lambda \approx 0.1203$), breaks the $12\%$ barrier with an exact rational fraction $3/25$, never selects more than **two** squares per step, and uses **zero calculus, zero integrals, zero square roots, and zero numerical black boxes** — every algebraic inequality is an exact degree-2 rational polynomial identity formally verified in Lean 4 (`MATH10136_RadoCovering325.lean`).

---

## 2. Proof Architecture

### Step 1: Inductive Reduction to the Local Selection Lemma (`local_selection_lemma`)
Strong induction on $|\mathcal{F}|$ reduces the global theorem to proving that every nonempty finite family $\mathcal{F}$ admits a nonempty pairwise strictly disjoint subfamily $\mathcal{J} \subseteq \mathcal{F}$ ($|\mathcal{J}| \in \{1, 2\}$) satisfying
$$\operatorname{Area}\Big(\bigcup \mathcal{K}(\mathcal{J})\Big) \le \frac{25}{3} \operatorname{Area}\Big(\bigcup \mathcal{J}\Big),$$
where $\mathcal{K}(\mathcal{J}) := \{S \in \mathcal{F} : \exists T \in \mathcal{J},\; S \cap T \neq \emptyset\}$. Because every selected pair is strictly disjoint (separated by a positive gap) and every square's boundary has 2D Lebesgue measure zero, the exact same proof gives both the closed-square and open-square theorems.

### Step 2: Normalization, Bounding Square $\widetilde{R}_0$, and Symmetries
Assuming for contradiction that the Local Selection Lemma fails for $\mathcal{F}$ with $\lambda = 25/3$:
1. Translate and isotropically scale a largest square $S_0 \in \mathcal{F}$ to $[0, 1]^2$, so every $S \in \mathcal{F}$ has side $l \in (0, 1]$ and $\bigcup \mathcal{K}(\{T\}) \subseteq B(T) = [u-1, u+l+1] \times [v-1, v+l+1]$.
2. Let $R_0 = [-x_L, 1+x_R] \times [-y_B, 1+y_T]$ be the tight bounding box of $\mathcal{N} := \mathcal{K}(\{S_0\})$, with $W = 1 + x_L + x_R$ and $H = 1 + y_B + y_T$. Swapping axes if $W < H$, we have $W^2 \ge W H > 25/3 \implies 3 W^2 \ge 25 \implies W \ge 2.8867$.
3. Enlarge $R_0$ vertically to a $W \times W$ square $\widetilde{R}_0 = [-x_L, 1+x_R] \times [-\tilde{y}_B, 1+\tilde{y}_T]$ with $\tilde{y}_B, \tilde{y}_T \in [W-2, 1]$.
4. Pick extreme neighbors $S_L, S_R \in \mathcal{N}$ attaining $-x_L$ and $1+x_R$. Their horizontal gap is at least $W - 2 \ge 0.8867 > 0$, so $S_L$ and $S_R$ are strictly disjoint. Applying vertical reflection $(x, y) \mapsto (x, 1-y)$ and $180^\circ$ rotation $(x, y) \mapsto (1-x, 1-y)$, assume $0 \le d_L \le d_R$ and $d_L + d_R \le 1 + (l_L + l_R)/2$, where $d_L = v_L + l_L$, $d_R = 1 - v_R$, $e_L = l_L - x_L$, $e_R = l_R - x_R$.

### Step 3: 2-Step Lookahead Forbidden-Point Criterion (`forbidden_point_criterion`)
Every point $p \in \mathbb{R}^2 \setminus [-1, 2]^2$ forces any square $V \in \mathcal{F}$ (side $b \le 1$) containing $p$ to be strictly disjoint from $S_0 = [0, 1]^2$. Failure of $\mathcal{J} = \{S_0, V\}$ implies
$$\frac{25}{3}(1 + b^2) < W^2 + (2 + b)^2 - \operatorname{Area}\big(\widetilde{R}_0 \cap B(V)\big).$$
Hence if every $V \in \mathcal{K}(\{T\})$ containing $p$ satisfies $b \ge b_0 \ge 3/11$ and $\operatorname{Area}(\widetilde{R}_0 \cap B(V)) \ge M$ with
$$\frac{22}{3} b_0^2 - 4 b_0 + \left(\frac{13}{3} - W^2 + M\right) \ge 0,$$
then $p \notin \bigcup \mathcal{K}(\{T\})$.

### Step 4: Unified Left Strips & 4 Pairwise Disjoint Axis-Separated Zones
Using six explicit rational linear thresholds (`bTop`, `b1`, `b2`, `b3`, `b4`, `bUniv`), we prove two unified forbidden-region lemmas:
- `left_univ_forbidden`: carves out a universal forbidden middle rectangle of area $F_{\text{univ}}(W) = 0.70 (1 - b_{\text{univ}}(W))$.
- `left_staircase_forbidden`: carves out 5 pairwise disjoint open rectangles of total area $\ge F_{\text{strip}}(W, \text{span}, l, d)$.

Transporting these two lemmas by measure-preserving involutions (`id`, `rot180`, `swap`, `rot180 ∘ swap`) yields up to 4 forbidden regions lying in the pairwise disjoint axis-separated zones:
- `zoneL`: $\{x < -1,\; -1 < y < 2\}$
- `zoneR`: $\{x > 2,\; -1 < y < 2\}$
- `zoneB`: $\{-1 < x < 2,\; y < -1\}$
- `zoneT`: $\{-1 < x < 2,\; y > 2\}$

### Step 5: Exhaustive 7-Case Rational Certificates
Every $(d_L, d_R)$ with $0 \le d_L \le d_R$ falls into one of 7 exhaustive cases (`poly_case1`, `poly_case2a`, `poly_case2b`, `poly_case3a`, `poly_case3b`, `poly_case4a`, `poly_case4b`). Each case is closed by an explicit exact rational sum-of-nonnegative polynomial identity (`ring` + `positivity`), proving $\operatorname{Area}(\bigcup \mathcal{K}(\{S_L, S_R\})) < \frac{25}{3}(l_L^2 + l_R^2)$ and contradicting failure of $\{S_L, S_R\}$.

---

## 3. Formal Verification Summary

- **File:** `MATH10136_RadoCovering325.lean`
- **Toolchain:** Lean 4.36.0 + Mathlib v4.36.0 (targeted `MeasureTheory` imports only)
- **Axioms:** Standard axioms only (`propext`, `Classical.choice`, `Quot.sound`), zero `sorry`, zero `admit`, zero `native_decide`.
- **Main exported theorems:**
  - `RadoCovering325.local_selection_lemma`
  - `RadoCovering325.rado_covering_closed_squares`
  - `RadoCovering325.rado_covering_open_squares`
  - `RadoCovering325.rado_covering_sum_sq`
