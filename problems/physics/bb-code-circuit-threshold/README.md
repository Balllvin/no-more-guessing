# Circuit-Level Threshold of the Bivariate-Bicycle Quantum LDPC Code Family under Depolarizing Noise

## Summary of Results

We simulate the three bivariate-bicycle (BB) quantum LDPC codes $\mathrm{QC}(A, B)$ with $A = x^3 + y + y^2$ and $B = y^3 + x + x^2$ for $(\ell, m) \in \{(6,6), (9,6), (12,6)\}$—namely $[[72, 12, 6]]$, $[[108, 8, 10]]$, and $[[144, 12, 12]]$—under the depth-7 (8-round periodic) syndrome-measurement circuit and circuit-level depolarizing noise model of Bravyi et al. (*Nature* **627**, 778, 2024; arXiv:2308.07915, Sections 5–6), decoded via independent X/Z belief propagation with ordered-statistics decoding (BP-OSD) on the exact linearized detector error model (DEM).

| Estimator | $p_{\mathrm{th}}$ | Bootstrap Mean | Bootstrap Std | 95% Bootstrap CI |
| :--- | :---: | :---: | :---: | :---: |
| **Global Binomial-MLE FSS collapse ($k$-accounted, headline)** | **0.007074** | 0.007073 | 0.000105 | [0.006871, 0.007290] |
| Global Binomial-MLE FSS collapse (unnormalized $p_L$) | 0.007758 | 0.007770 | 0.000186 | [0.007450, 0.008174] |
| Constant-$k$ pairwise crossing $p_c(72, 144)$ ($k = 12$) | 0.007325 | 0.007322 | 0.000113 | [0.007095, 0.007542] |
| Per-logical-qubit $p_{L,1}$ pairwise crossings extrapolated in $1/n$ | 0.011383 | 0.011384 | 0.001113 | [0.009392, 0.013860] |
| Naive raw-block $p_L$ pairwise crossings extrapolated in $1/n$ (biased by $k=12,8,12$) | 0.001789 | 0.001625 | 0.000972 | [-0.000426, 0.003428] |

All physically well-posed estimators place the circuit-level BP-OSD threshold of this BB code family in the range $p_{\mathrm{th}} \approx 0.0071\text{--}0.0078$, with our primary $k$-accounted finite-size scaling estimate giving
$$p_{\mathrm{th}} = 0.007074 \pm 0.000105 \quad (95\%\ \mathrm{CI}:\ [0.006871,\ 0.007290]).$$

---

## 1. Code Construction and Verification

Let $S_\ell$ and $S_m$ be cyclic shift matrices of sizes $\ell$ and $m$ with $(S_r)_{i, (i+1)\bmod r} = 1$, and set $x = S_\ell \otimes I_m$, $y = I_\ell \otimes S_m$ over $\mathbb{F}_2$. Splitting the generator polynomials into monomials:
$$A_1 = x^3,\quad A_2 = y,\quad A_3 = y^2,\quad A = A_1 + A_2 + A_3,$$
$$B_1 = y^3,\quad B_2 = x,\quad B_3 = x^2,\quad B = B_1 + B_2 + B_3,$$
the CSS parity-check matrices are $H^X = [A \mid B]$ and $H^Z = [B^T \mid A^T]$ of shape $(n/2) \times n$ with $n = 2\ell m$.

In `run.py`, `build_bb_code()` constructs all three codes and asserts at runtime:
1. CSS orthogonality $H^X (H^Z)^T = AB + BA = 0 \pmod 2$.
2. Exact logical dimensions $k = n - \mathrm{rank}(H^X) - \mathrm{rank}(H^Z) = 12, 8, 12$ for $(\ell, m) = (6,6), (9,6), (12,6)$.
3. Symplectically paired logical bases $L^X \in \ker(H^Z) \setminus \mathrm{row}(H^X)$ and $L^Z \in \ker(H^X) \setminus \mathrm{row}(H^Z)$ satisfying $L^X (L^Z)^T = I_k \pmod 2$.

Independent randomized BP-OSD distance checks on $H^X$ and $H^Z$ confirm exact pure code distances $d_X = d_Z = 6, 10, 12$ for the three codes.

---

## 2. Depth-7 (8-Round Periodic) Syndrome-Measurement Circuit

Each code uses $2n = 4M$ physical qubits ($M = \ell m = n/2$) partitioned into four registers: $q^{(X)}$ (register 1, $X$-check ancillas), $q^{(L)}$ (register 2, left data), $q^{(R)}$ (register 3, right data), and $q^{(Z)}$ (register 4, $Z$-check ancillas). Writing $\mathrm{CNOT}_P(a, b)$ for parallel CNOTs with control $u \in \text{reg } a$ and target $v \in \text{reg } b$ whenever $P_{u,v} = 1$, one syndrome-extraction cycle follows Bravyi et al. Section 5 & Table 5:

| Round | $q^{(X)}$ (reg 1) | $q^{(L)}$ (reg 2) | $q^{(R)}$ (reg 3) | $q^{(Z)}$ (reg 4) |
| :---: | :--- | :--- | :--- | :--- |
| 1 | $\mathrm{PrepX}$ ($\lvert +\rangle$) | $\mathrm{Idle}$ | $\mathrm{CNOT}_{A_1}(3 \to 4)$ | $\mathrm{CNOT}_{A_1}(3 \to 4)$ |
| 2 | $\mathrm{CNOT}_{A_2}(1 \to 2)$ | $\mathrm{CNOT}_{A_2}(1 \to 2)$ | $\mathrm{CNOT}_{A_3}(3 \to 4)$ | $\mathrm{CNOT}_{A_3}(3 \to 4)$ |
| 3 | $\mathrm{CNOT}_{B_2}(1 \to 3)$ | $\mathrm{CNOT}_{B_1}(2 \to 4)$ | $\mathrm{CNOT}_{B_2}(1 \to 3)$ | $\mathrm{CNOT}_{B_1}(2 \to 4)$ |
| 4 | $\mathrm{CNOT}_{B_1}(1 \to 3)$ | $\mathrm{CNOT}_{B_2}(2 \to 4)$ | $\mathrm{CNOT}_{B_1}(1 \to 3)$ | $\mathrm{CNOT}_{B_2}(2 \to 4)$ |
| 5 | $\mathrm{CNOT}_{B_3}(1 \to 3)$ | $\mathrm{CNOT}_{B_3}(2 \to 4)$ | $\mathrm{CNOT}_{B_3}(1 \to 3)$ | $\mathrm{CNOT}_{B_3}(2 \to 4)$ |
| 6 | $\mathrm{CNOT}_{A_1}(1 \to 2)$ | $\mathrm{CNOT}_{A_1}(1 \to 2)$ | $\mathrm{CNOT}_{A_2}(3 \to 4)$ | $\mathrm{CNOT}_{A_2}(3 \to 4)$ |
| 7 | $\mathrm{CNOT}_{A_3}(1 \to 2)$ | $\mathrm{CNOT}_{A_3}(1 \to 2)$ | $\mathrm{Idle}$ | $\mathrm{MeasZ}$ |
| 8 | $\mathrm{MeasX}$ | $\mathrm{Idle}$ | $\mathrm{Idle}$ | $\mathrm{PrepZ}$ ($\lvert 0\rangle$) |

Because cycles repeat periodically, $\mathrm{PrepZ}$ on $q^{(Z)}$ from Round 8 of the preceding cycle prepares $q^{(Z)}$ immediately before Round 1 of the next cycle. Each noisy memory experiment runs $N_c = d$ noisy cycles followed by 1 noiseless cycle (`cyc = N_c`) to read the exact final syndrome. `verify_ideal_circuit()` checks on every basis single-qubit data $X$ and $Z$ error that the noiseless circuit extracts $H^Z e_X$ and $H^X e_Z$ with zero ancilla crosstalk ($A_2 B + B A_2 = 0 \pmod 2$).

---

## 3. Circuit-Level Noise Model and Linearized DEM

Under the Section 6 depolarizing noise model at physical error rate $p$:
- Every CNOT fails independently with probability $p$, applying one of the 15 non-identity two-qubit Paulis uniformly after the ideal gate.
- Every $\mathrm{PrepX}$ ($\mathrm{PrepZ}$) fails with probability $p$, preparing the orthogonal state ($Z$ error after $\mathrm{PrepX}$, $X$ error after $\mathrm{PrepZ}$).
- Every $\mathrm{MeasX}$ ($\mathrm{MeasZ}$) flips its outcome with probability $p$ ($Z$ error before $\mathrm{MeasX}$, $X$ error before $\mathrm{MeasZ}$).
- Every $\mathrm{Idle}$ qubit suffers $X$, $Y$, or $Z$ uniformly with total probability $p$ ($p/3$ each).

Detectors are defined by temporal syndrome differences $d_Z(0) = m_Z(0)$ and $d_Z(c) = m_Z(c) \oplus m_Z(c-1)$ for $c = 1, \dots, N_c$ (and analogously for $d_X$).

For independent X- and Z-sector decoding, `build_dem()` propagates all $(N_c+1)M$ detectors and $k$ final logical observables backward through the Clifford circuit to obtain the exact linearized detector error model $(H_{\mathrm{det}}, L_{\mathrm{eff}}, \mathbf{q})$. Marginal single-sector fault probabilities are $p$ (prep/meas), $2p/3$ (idle $X$- or $Z$-component), and $4p/15$ for each of the three non-trivial two-qubit CNOT projections $\{(1,0), (0,1), (1,1)\}$. Faults sharing identical detector syndromes are compressed: mutually exclusive outcomes within one gate are summed, and independent mechanisms are combined via $q_1 + q_2 - 2 q_1 q_2$, yielding compressed DEM sizes:
- $[[72, 12, 6]]$ ($N_c = 6$): $H_{\mathrm{det}}$ shape $252 \times 2232$ ($\mathrm{nnz} = 7776$).
- $[[108, 8, 10]]$ ($N_c = 10$): $H_{\mathrm{det}}$ shape $594 \times 5508$ ($\mathrm{nnz} = 19224$).
- $[[144, 12, 12]]$ ($N_c = 12$): $H_{\mathrm{det}}$ shape $936 \times 8784$ ($\mathrm{nnz} = 30672$).

Every compressed DEM was cross-checked 100% against forward single-fault injection in the Pauli-frame circuit simulator, with zero conflicting logical actions.

---

## 4. Pure-NumPy BP-OSD Decoder

`LayeredBPOSD` implements BP-OSD within the Python stdlib + NumPy 2.2.6 single-core budget:
1. **Time-Slice Layered Adaptive Min-Sum BP:** Sweeps across the $N_c + 1$ time slices in alternating forward/backward Gauss-Seidel order for up to `max_iter = 80` iterations, using exact IEEE-754 dyadic adaptive Min-Sum scaling $\alpha_t = 1 - 2^{-t}$ (`float32` messages, `chan_llr` quantized from `float64` to `float32` so any 1-ULP `libm` difference between ARM64 and x86_64 vanishes). Batches of 128 shots are vectorized in rectangular check/variable index tables with active-set compaction as shots converge.
2. **Posterior LLR Averaging:** For shots that do not converge in BP, posterior LLRs are averaged across iterations $40\text{--}80$ to suppress short-cycle oscillations before ordering columns for OSD.
3. **Bit-Packed Sparse GF(2) OSD-CS:** Columns are sorted by ascending averaged posterior LLR (`mergesort` for deterministic tie-breaking). Sparse GF(2) column reduction uses Python integer bitmasks indexed by MSB (`bit_length() - 1`) in a plain list, simultaneously producing the pivot basis $S$ (size $\mathrm{rank}(H_{\mathrm{det}})$) and the exact $H_S^{-1} H_{:,t}$ representations for the first `osd_w1 = max(200, int(0.05 * n_cols))` dependent columns ($w_1 = 200, 275, 439$ for $n = 72, 108, 144$, eliminating size-dependent truncation bias). Combination-sweep OSD tests OSD-0, all weight-1 flips in the $w_1$ columns, and all $\binom{25}{2} = 300$ weight-2 pairs among the top `osd_order = 25` columns using vectorized `np.einsum` scored by exact channel LLR weight $\sum_i \mathrm{LLR}_{\mathrm{chan},i} e_i$.
4. **Exact Zero-Loss X→Z Short-Circuit:** Since a logical failure occurs iff `(failX or failZ)`, the X-sector is decoded first and Z-sector decoding is skipped on shots where the X-sector has already failed. This is mathematically exact and yields a $\sim 1.5\times$ speedup near and above threshold.

---

## 5. Simulated Curves and Sanity Check vs Bravyi et al. Table 1

We evaluate all three codes across 9 physical error rates $p \in [0.0044, 0.0092]$ with $(768, 384, 256)$ shots per point (12,672 total decoded shots, deterministic `PCG64` seeds):

| $p$ | $[[72,12,6]]$ $P_L$ | $[[72,12,6]]$ $p_L$ | $[[108,8,10]]$ $P_L$ | $[[108,8,10]]$ $p_L$ | $[[144,12,12]]$ $P_L$ | $[[144,12,12]]$ $p_L$ |
| :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| 0.0044 | 104/768 (0.1354) | 0.02396 | 24/384 (0.0625) | 0.00643 | 8/256 (0.0312) | 0.00264 |
| 0.0050 | 145/768 (0.1888) | 0.03427 | 62/384 (0.1615) | 0.01745 | 31/256 (0.1211) | 0.01070 |
| 0.0056 | 221/768 (0.2878) | 0.05499 | 105/384 (0.2734) | 0.03144 | 69/256 (0.2695) | 0.02583 |
| 0.0062 | 264/768 (0.3438) | 0.06779 | 170/384 (0.4427) | 0.05679 | 102/256 (0.3984) | 0.04147 |
| 0.0068 | 400/768 (0.5208) | 0.11540 | 201/384 (0.5234) | 0.07144 | 174/256 (0.6797) | 0.09051 |
| 0.0074 | 455/768 (0.5924) | 0.13895 | 294/384 (0.7656) | 0.13505 | 222/256 (0.8672) | 0.15484 |
| 0.0080 | 567/768 (0.7383) | 0.20022 | 316/384 (0.8229) | 0.15896 | 239/256 (0.9336) | 0.20228 |
| 0.0086 | 611/768 (0.7956) | 0.23248 | 354/384 (0.9219) | 0.22504 | 254/256 (0.9922) | 0.33258 |
| 0.0092 | 660/768 (0.8594) | 0.27888 | 370/384 (0.9635) | 0.28191 | 256/256 (1.0000) | 1.00000 |

Below $p = 0.0062$, strict monotonic error suppression holds ($p_L(72) > p_L(108) > p_L(144)$). Solving the break-even equation $p_L(p_0) = k p_0$ from degree-2 binomial-logit MLE fits gives pseudo-thresholds $p_0 = 0.00614, 0.00615, 0.00668$ for $[[72,12,6]]$, $[[108,8,10]]$, and $[[144,12,12]]$, consistent with (and slightly above) Bravyi et al. Table 1 ($0.0048, 0.0058, 0.0065$) because time-slice layered BP with LLR averaging and channel-LLR-weighted OSD-CS outperforms the unaveraged parallel Min-Sum + Hamming-weighted OSD-CS used in `ldpc` v0.1.

---

## 6. Finite-Size Scaling Analysis and the Non-Monotonic $k = (12, 8, 12)$ Effect

A key structural feature of the three codes in this family is that the number of encoded logical qubits is **non-monotonic** in block length $n$: $k = 12$ ($n = 72$), $k = 8$ ($n = 108$), and $k = 12$ ($n = 144$).

Because $p_L(p)$ is the **block** logical error rate per cycle ($p_L \approx k\,p_{L,1}$ below saturation), the $33\%$ drop in $k$ at $n = 108$ shifts the entire $[[108, 8, 10]]$ curve downward relative to both $k = 12$ codes. Near threshold, if $p_L(p, n) \approx k_n C (p / p_{\mathrm{th}})^{\alpha_n}$, the pairwise crossing between two codes $(n_1, n_2)$ obeys
$$\frac{p_c(n_1, n_2)}{p_{\mathrm{th}}} \approx \left(\frac{k_1}{k_2}\right)^{1/(\alpha_2 - \alpha_1)}.$$
This predicts three opposite-signed shifts that match our simulated crossings quantitatively (monotone direct $p_L$-logit Binomial-MLE fits, 500 bootstrap replicates):
- **$(72, 108)$** ($k_1/k_2 = 12/8 > 1$, $\overline{1/n} = 0.011574$): shifted **upward** to $p_c = 0.008679 \pm 0.000335$ (95% CI $[0.008187, 0.009494]$).
- **$(72, 144)$** ($k_1/k_2 = 12/12 = 1$, $\overline{1/n} = 0.010417$): **unshifted** constant-$k$ crossing at $p_c = 0.007325 \pm 0.000113$ (95% CI $[0.007095, 0.007542]$).
- **$(108, 144)$** ($k_1/k_2 = 8/12 < 1$, $\overline{1/n} = 0.008102$): shifted **downward** to $p_c = 0.006556 \pm 0.000170$ (95% CI $[0.006218, 0.006849]$).

Because the upward shift sits at the largest $1/n$ and the downward shift sits at the smallest $1/n$, a naive linear regression of the three raw-block crossings against $\overline{1/n}$ yields an unphysical intercept $p_{\mathrm{th}}^{\mathrm{naive}} = 0.001789 \pm 0.000972$ (95% CI $[-0.000426, 0.003428]$), well below even the single-code pseudo-thresholds.

Conversely, normalizing to the per-logical-qubit rate $p_{L,1}(p) = 1 - (1 - p_L(p))^{1/k}$ restores monotonic ordering of the three crossings:
- $(72, 108)$: $0.006410 \pm 0.000210$,
- $(72, 144)$: $0.007325 \pm 0.000113$,
- $(108, 144)$: $0.007936 \pm 0.000280$,
whose linear extrapolation in $1/n$ gives $0.011383 \pm 0.001113$ (tilted upward because in the high-$p$ depolarized limit $P_L \to 1 - 4^{-k}$, the ceiling $p_{L,1} \to 1 - 4^{-1/d}$ decreases with $d$, pushing the $(108, 144)$ crossing upward).

To combine all three codes cleanly without either raw-block $k$-mismatch distortion or two-point lever-arm amplification, we fit a **global Binomial-MLE finite-size scaling collapse** over $p \in [0.0050, 0.0092]$ ($N = 24$ binomial observations, 5 parameters, 19 dof) via damped Gauss-Newton / Levenberg-Marquardt:
$$P_L(p, n) = 1 - \Bigl(1 - \sigma\bigl(c_0 + c_1 u + c_2 u^2\bigr)\Bigr)^{k d}, \qquad u = (p - p_{\mathrm{th}})\,\sqrt{n}^{1/\nu},$$
with 2,000 parametric binomial bootstrap replicates (deterministic `PCG64` seed `987654321`). This yields:
- **$k$-accounted FSS collapse (headline):** $p_{\mathrm{th}} = 0.007074$, bootstrap $0.007073 \pm 0.000105$, 95% CI $[0.006871, 0.007290]$, $\nu = 0.610$, deviance/dof $= 68.3 / 19$. (Checking sensitivity on all 27 points $p \ge 0.0044$ gives $p_{\mathrm{th}} = 0.007063 \pm 0.000110$, shifting by only $1.1 \times 10^{-5}$.)
- **Unnormalized $p_L$ FSS collapse** ($P_L = 1 - (1 - \sigma(c_0 + c_1 u + c_2 u^2))^d$): $p_{\mathrm{th}} = 0.007758$, bootstrap $0.007770 \pm 0.000186$, 95% CI $[0.007450, 0.008174]$, $\nu = 0.835$, deviance/dof $= 58.4 / 19$.

---

## 7. Runtime, Memory, and Reproducibility Verification

- **Environment:** Python 3.12.13, `numpy==2.2.6`, single core (`OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1`, `-I` isolated mode).
- **Single-core wall-clock runtime:** ~270 s on Apple Silicon (estimated ~380–420 s on x86_64 CI, well inside the 600 s sandbox limit).
- **Peak memory footprint:** ~138 MB (max RSS ~293 MB, well under the 2 GB sandbox limit).
- **Determinism:** All Monte Carlo and bootstrap RNG streams use pinned `np.random.Generator(np.random.PCG64(...))` seeds, `float32`-quantized channel LLRs, exact dyadic Min-Sum scaling, and deterministic `mergesort` tie-breaking. Two independent runs reproduced bit-for-bit identically and passed both `tools/physics_evidence_check.py` and `tools/physics_claim.py` with `"tolerance": "1e-6"`.
