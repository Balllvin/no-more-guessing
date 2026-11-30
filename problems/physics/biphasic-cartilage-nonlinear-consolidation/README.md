# Rigorous 50-Digit Certification of the Mow–Lai Biphasic Articular Cartilage Nonlinear Creep Constant $S(1)$

## 1. Certified Result

For the canonical one-dimensional Mow–Lai nonlinear biphasic articular cartilage consolidation similarity problem at unit physiological compaction strength $\alpha = M|e_0| = 1$,

$$\frac{d}{d\eta}\!\left(e^{-f(\eta)} f'(\eta)\right) + 2\eta f'(\eta) = 0, \qquad f(0) = 1, \qquad \lim_{\eta\to\infty} f(\eta) = 0,$$

we rigorously prove and machine-certify that the dimensionless nonlinear creep-rate constant $S(1) = 2\int_0^\infty f(\eta)\,d\eta = -e^{-1}f'(0)$ satisfies

$$S(1) \in \bigl[\,0.83194206601911989040484565449191569175849333071533,\; 0.83194206601911989040484565449191569175849333071534\,\bigr],$$

an exact rational interval of width $10^{-50}$.

**Biomechanics interpretation.** Relative to Mow's linear biphasic creep constant $S(0) = 2/\sqrt{\pi} \approx 1.1283791671$, this certifies the compaction-induced creep-suppression ratio

$$R(1) = \frac{S(1)}{S(0)} = \frac{\sqrt{\pi}}{2}\,S(1) \in \bigl[\,0.73728945932294004896,\; 0.73728945932294004897\,\bigr].$$

When compressive strain collapses articular-surface permeability by $e^{-1} \approx 36.79\%$ ($\alpha = M|e_0| = 1$, matching physiological human knee cartilage with $M \approx 4\text{--}5$ under $20\text{--}25\%$ compression), the low-permeability surface boundary layer acts as a self-sealing hydraulic choke that cuts early-time creep displacement and interstitial fluid exudation by **$26.271\%$** relative to linear theory. For comparison, the elementary concavity bounds proved in Section 2 give $S(1) \in [0.7269708, 1.1243847]$, while Parlange's integral-balance formula $\sqrt{2 - 3/e} \approx 0.94676$ overestimates $S(1)$ by $13.8\%$.

---

## 2. Physical Derivation and Elementary Analytic Bounds

### 2.1 Confined-Compression Biphasic Consolidation PDE

Consider a laterally confined layer of articular cartilage occupying $z \in (0, h)$, loaded at the free-draining articular surface $z = 0$ by a constant compressive stress $\sigma_0 > 0$ and bonded to impermeable rigid subchondral bone at $z = h$ (Mow, Kuei, Lai & Armstrong 1980; Lai & Mow 1980; Lai, Mow & Roth 1981; Holmes & Mow 1990; Bociu, Muha & Webster 2020–2021). Let $u(z, t)$ be the axial solid displacement, $e(z, t) = \partial_z u(z, t) \le 0$ the axial compressive strain, $p(z, t)$ the interstitial fluid pressure, and $q(z, t)$ the relative fluid filtration flux:

1. Quasistatic mixture momentum balance: $\partial_z(H_A e - p) = 0 \implies \partial_z p = H_A \partial_z e$.
2. Darcy's law with Lai–Mow strain-dependent permeability $k(e) = k_0 e^{Me}$ ($M > 0$): $q = -k(e)\,\partial_z p = -H_A k_0 e^{Me}\,\partial_z e$.
3. Mixture incompressibility with impermeable bone ($u(h, t) = 0$, $q(h, t) = 0$): $\partial_t u + q = 0 \implies \partial_t u = H_A k_0 e^{Me}\,\partial_z e$.

Differentiating with respect to $z$ yields the nonlinear consolidation equation

$$\frac{\partial e}{\partial t} = \frac{\partial}{\partial z}\!\left(H_A k_0 e^{Me}\,\frac{\partial e}{\partial z}\right), \qquad e(0, t) = e_0 = -\frac{\sigma_0}{H_A} < 0, \qquad e(z, 0) = 0.$$

For human knee cartilage ($h \approx 2\text{--}3\,\text{mm}$, $H_A \approx 0.7\,\text{MPa}$, $k_0 \approx 10^{-15}\,\text{m}^4/(\text{N}\cdot\text{s})$), the characteristic consolidation time $\tau_0 = h^2/(H_A k_0) \sim 10^3\text{--}10^4\,\text{s}$ vastly exceeds walking, running, and standing timescales, so physiological loading lies in the semi-infinite self-similar regime $z \in (0, \infty)$.

Setting $w(z, t) = e(z, t)/e_0 \in [0, 1]$, $\alpha = M|e_0| > 0$, and $\eta = z / (2\sqrt{H_A k_0 t})$, the similarity profile $w(z, t) = f_\alpha(\eta)$ obeys

$$\frac{d}{d\eta}\!\left(e^{-\alpha f(\eta)} f'(\eta)\right) + 2\eta f'(\eta) = 0, \qquad f(0) = 1, \qquad \lim_{\eta\to\infty} f(\eta) = 0.$$

Integrating from $\eta = 0$ to $\infty$ and integrating $\int_0^\infty 2\eta f'(\eta)\,d\eta = -2\int_0^\infty f(\eta)\,d\eta$ by parts (justified by the super-exponential decay proved in Section 3) gives

$$S(\alpha) := 2\int_0^\infty f_\alpha(\eta)\,d\eta = -e^{-\alpha} f_\alpha'(0), \qquad u(0, t) = -\int_0^\infty e(z, t)\,dz = S(\alpha)\,|e_0|\sqrt{H_A k_0 t}.$$

### 2.2 Kirchhoff Flux Formulation and Elementary Concavity Bounds

Since $f'(\eta) < 0$ on $[0, \infty)$, $\eta = \eta(f)$ is well-defined on $f \in (0, 1]$. Defining the flux $q(\eta) = -e^{-\alpha f(\eta)} f'(\eta) > 0$, we have $\frac{dq}{df} = \frac{q'(\eta)}{f'(\eta)} = 2\eta(f)$ and $\frac{d\eta}{df} = -\frac{e^{-\alpha f}}{q(f)}$, so $q$ solves

$$q(f)\,q''(f) = -2e^{-\alpha f}, \qquad f \in (0, 1], \qquad q(0) = 0, \qquad q'(1) = 0, \qquad q(1) = S(\alpha).$$

Because $q''(f) < 0$ on $(0, 1]$, $q$ is strictly concave on $[0, 1]$ with $q(0) = 0$ and maximum $q(1) = S(\alpha)$. Therefore $f\,S(\alpha) \le q(f) \le S(\alpha)$ for all $f \in [0, 1]$. Substituting into $-q''(f) = 2e^{-\alpha f}/q(f)$ and integrating twice from $1$ to $0$ gives

$$S(\alpha) \ge \sqrt{2\int_0^1 u e^{-\alpha u}\,du}, \qquad S(\alpha) \le \sqrt{2\int_0^1 e^{-\alpha u}\,du}.$$

At $\alpha = 1$:

$$\sqrt{2 - 4/e} = 0.7269708\ldots \le S(1) \le \sqrt{2 - 2/e} = 1.1243847\ldots.$$

---

## 3. Complete Mathematical Proof of the Rigorous Shooting Criterion

For any fixed $\alpha > 0$ and trial shooting parameter $s > 0$, consider the first-order initial-value problem

$$f_s'(\eta) = -e^{\alpha f_s(\eta)} q_s(\eta), \qquad q_s'(\eta) = -2\eta e^{\alpha f_s(\eta)} q_s(\eta), \qquad f_s(0) = 1, \quad q_s(0) = s.$$

### Lemma 1 (Global Existence and Strict Monotonicity in $\eta$)

For every $s > 0$, the unique maximal solution $(f_s, q_s)$ exists globally on $[0, \infty)$ and satisfies $0 < q_s(\eta) \le s$, $f_s'(\eta) < 0$, and $f_s(\eta) \le 1$ for all $\eta \ge 0$.

*Proof.* On the maximal interval $[0, \eta_{\max})$, $q_s(\eta) = s\exp\!\left(-2\int_0^\eta \xi e^{\alpha f_s(\xi)}\,d\xi\right) > 0$. Hence $f_s'(\eta) = -e^{\alpha f_s(\eta)} q_s(\eta) < 0$, so $f_s(\eta) \le f_s(0) = 1$ and $e^{\alpha f_s(\eta)} \le e^\alpha$. It follows that $0 < q_s(\eta) \le s$ and $-s e^\alpha \le f_s'(\eta) < 0$, ruling out finite-time blow-up. Thus $\eta_{\max} = \infty$. $\square$

### Theorem 1 (Strict Monotonicity in the Shooting Parameter $s$)

For all $\alpha > 0$, $s > 0$, and $\eta > 0$, the smooth sensitivity $u(\eta) := \partial_s f_s(\eta)$ satisfies $u(\eta) < 0$. Consequently, for every fixed $R > 0$, the map $s \mapsto f_s(R)$ is strictly decreasing on $(0, \infty)$.

*Proof.* Let $u = \partial_s f_s$ and $v = \partial_s q_s$. Differentiating the IVP with respect to $s$ yields $u(0) = 0$, $v(0) = 1$, and

$$u' = -e^{\alpha f}(\alpha q u + v), \qquad v' = 2\eta u' = -2\eta e^{\alpha f}(\alpha q u + v).$$

Define $w(\eta) := \alpha q(\eta) u(\eta) + v(\eta)$. Then $w(0) = 1 > 0$, $u' = -e^{\alpha f} w$, $v' = -2\eta e^{\alpha f} w$, and

$$w' = \alpha q' u + \alpha q u' + v' = -2\eta\alpha e^{\alpha f} q u - (\alpha q + 2\eta) e^{\alpha f} w.$$

Suppose for contradiction that $w$ vanishes on $(0, \infty)$, and let $\eta_1 = \inf\{\eta > 0 : w(\eta) = 0\} > 0$. Then $w(\eta) > 0$ on $[0, \eta_1)$, so $u'(\eta) = -e^{\alpha f(\eta)} w(\eta) < 0$ on $[0, \eta_1)$, which implies $u(\eta_1) < u(0) = 0$. Evaluating $w'$ at $\eta_1$ (where $w(\eta_1) = 0$) gives

$$w'(\eta_1) = -2\eta_1 \alpha e^{\alpha f(\eta_1)} q(\eta_1) u(\eta_1) > 0,$$

contradicting $w(\eta) > 0 = w(\eta_1)$ for $\eta < \eta_1$ (which requires $w'(\eta_1) \le 0$). Thus $w(\eta) > 0$ for all $\eta \ge 0$, hence $u'(\eta) < 0$ for all $\eta \ge 0$, and $u(\eta) < u(0) = 0$ for all $\eta > 0$. $\square$

### Theorem 2 (Asymptotic Tail Lemma and Certified Bracketing Criterion)

Let $f_*$ be any solution of the similarity BVP with $s_* = -e^{-\alpha} f_*'(0) = S(\alpha) > 0$, and let $R > 0$.

1. **Certified Upper Bound:** If a trial parameter $s_{\mathrm{hi}} > 0$ satisfies $f_{s_{\mathrm{hi}}}(R) < 0$, then $S(\alpha) < s_{\mathrm{hi}}$.
2. **Certified Lower Bound:** If a trial parameter $s_{\mathrm{lo}} > 0$ satisfies $0 < \underline{f}_R \le f_{s_{\mathrm{lo}}}(R) \le \overline{f}_R$, $0 < q_{s_{\mathrm{lo}}}(R) \le \overline{q}_R$, and
   $$\delta := \underline{f}_R - \frac{e^{\alpha \overline{f}_R}\,\overline{q}_R}{2R} > 0,$$
   then $f_{s_{\mathrm{lo}}}(\eta) \ge \delta > 0$ for all $\eta \ge R$, and therefore $s_{\mathrm{lo}} < S(\alpha)$.

*Proof.*
(1) By Lemma 1, $f_*$ is strictly decreasing with $\lim_{\eta\to\infty} f_*(\eta) = 0$, so $f_{s_*}(R) = f_*(R) > 0 > f_{s_{\mathrm{hi}}}(R)$. By Theorem 1, $s_* < s_{\mathrm{hi}}$.

(2) Write $(f, q) = (f_{s_{\mathrm{lo}}}, q_{s_{\mathrm{lo}}})$. Suppose for contradiction that $f(\eta) \le \delta/2$ for some $\eta > R$, and let $\eta^* = \inf\{\eta > R : f(\eta) \le \delta/2\} > R$. For all $\eta \in [R, \eta^*]$, $0 < \delta/2 \le f(\eta) \le f(R) \le \overline{f}_R$, hence $1 < e^{\alpha f(\eta)} \le e^{\alpha \overline{f}_R}$. From $q'/q = -2\eta e^{\alpha f} \le -2\eta$ on $[R, \eta^*]$, we get $q(\eta) \le q(R) e^{-(\eta^2 - R^2)} \le \overline{q}_R e^{-(\eta^2 - R^2)}$. Therefore

$$0 < -f'(\eta) = e^{\alpha f(\eta)} q(\eta) \le e^{\alpha \overline{f}_R} \overline{q}_R e^{-(\eta^2 - R^2)} \qquad \forall \eta \in [R, \eta^*].$$

Integrating over $[R, \eta^*]$ and using the Mills'-ratio inequality $\int_R^\infty e^{-(\eta^2 - R^2)}\,d\eta \le \frac{1}{2R}\int_R^\infty 2\eta e^{-(\eta^2 - R^2)}\,d\eta = \frac{1}{2R}$ yields

$$f(R) - f(\eta^*) < \frac{e^{\alpha \overline{f}_R}\,\overline{q}_R}{2R} \implies f(\eta^*) > \underline{f}_R - \frac{e^{\alpha \overline{f}_R}\,\overline{q}_R}{2R} = \delta > \frac{\delta}{2} = f(\eta^*),$$

a contradiction. Hence $f(\eta) > \delta/2 > 0$ on $[R, \infty)$, and repeating the integral estimate over $[R, \infty)$ gives $\lim_{\eta\to\infty} f_{s_{\mathrm{lo}}}(\eta) \ge \delta > 0$. Choosing $R' > R$ with $f_{s_*}(R') < \delta/2 < f_{s_{\mathrm{lo}}}(R')$, Theorem 1 yields $s_{\mathrm{lo}} < s_*$. $\square$

### Theorem 3 (Existence and Uniqueness of $S(\alpha)$)

Define $s_* := \sup\{s > 0 : f_s(\eta) > 0\ \forall \eta \ge 0\}$. For small $s < e^{-\alpha}/\sqrt{\pi}$, $q_s(\eta) \le s e^{-\eta^2}$ implies $f_s(\eta) > 1/2$ everywhere; for $s > (2/\sqrt{\pi}) e^{\alpha/2}$, $q_s(\eta) \ge s e^{-e^\alpha \eta^2}$ forces $f_s$ negative. Thus $s_* \in (0, \infty)$ is well-defined. By continuous dependence of $f_s(\eta)$ on $s$, $f_{s_*}(\eta) > 0$ for all $\eta \ge 0$, so $L := \lim_{\eta\to\infty} f_{s_*}(\eta) \ge 0$ exists. If $L > 0$, choosing $R$ large enough that $\frac{e^{\alpha f_{s_*}(R)} q_{s_*}(R)}{2R} < L/4$ and perturbing $s$ slightly above $s_*$ preserves the hypothesis of Theorem 2(2), contradicting the supremum. Hence $L = 0$, proving existence; uniqueness follows directly from Theorem 1. $\square$

---

## 4. Detrended Polynomial Reformulation and Verified Interval Taylor Method

### 4.1 Exact Integrating-Factor Detrending (Eliminating $e^{+\eta^2}$ Wrapping)

In the raw $(f, q)$ variables, naive interval propagation of $q' = -2\eta e^{\alpha f} q$ inflates interval widths by $\exp(+\eta^2)$ due to interval dependency. Introducing the exact integrating factor $W(\eta) := e^{-\eta^2}$ and setting

$$g(\eta) := e^{\eta^2} q(\eta), \qquad D(\eta) := e^{\alpha f(\eta)} - 1, \qquad E(\eta) := 1 + D(\eta),$$

yields the purely polynomial non-autonomous ODE system

$$f' = -E W g, \qquad g' = -2\eta D g, \qquad D' = -\alpha E^2 W g, \qquad W' = -2\eta W,$$

with initial data $f(0) = 1$, $g(0) = s$, $D(0) = e^\alpha - 1$, $W(0) = 1$. Since $\frac{d}{d\eta}\!\left((1 + D)e^{-\alpha f}\right) = (D' - \alpha(1+D)f')e^{-\alpha f} \equiv 0$, any exact solution starting with $D(\eta_n) = e^{\alpha f(\eta_n)} - 1$ satisfies $1 + D(\eta) \equiv e^{\alpha f(\eta)}$ identically. Because $W(\eta) = e^{-\eta^2}$ and $D(\eta) \sim \alpha f(\eta)$ decay super-exponentially as $\eta$ grows, $g(\eta)$ converges to a finite positive limit $g_\infty \approx 0.574744$ and the total wrapping factor across $[0, 11]$ stays $O(1)$.

### 4.2 Verified Step Propagation (Picard–Lindelöf + High-Order Lagrange Remainder)

At each exact dyadic step node $\eta_n$ with step size $h_n = 2^{-m_n}$ and time interval $T = [\eta_n, \eta_n + h_n]$:

1. **Exact node and Gaussian range enclosures.** Given $f(\eta_n) \in F_0$ and $g(\eta_n) \in G_0$, we evaluate $E_0 = \exp_{\mathrm{iv}}(\alpha F_0)$, $D_0 = E_0 - 1$, $W_0 = \exp_{\mathrm{iv}}(-\eta_n^2)$, and $W_{\mathrm{box}} = \exp_{\mathrm{iv}}(-T^2)$ in outward-rounded `mpmath.iv` arithmetic.
2. **Stage 1 — Picard–Lindelöf / Schauder a priori rough enclosure.** We construct a closed box $(\tilde{F}, \tilde{G}, \tilde{D})$ and verify strictly in interval arithmetic that the Picard operator maps it into itself:
   $$\Phi_f := F_0 + [0, h_n](-(1+\tilde{D}) W_{\mathrm{box}} \tilde{G}) \subseteq \tilde{F}, \qquad \Phi_g := G_0 + [0, h_n](-2 T \tilde{D} \tilde{G}) \subseteq \tilde{G},$$
   $$\Phi_D := D_0 + [0, h_n](-\alpha(1+\tilde{D})^2 W_{\mathrm{box}} \tilde{G}) \subseteq \tilde{D}.$$
   Since the vector field is smooth (hence locally Lipschitz) and bounded on $T \times \tilde{F} \times \tilde{G} \times \tilde{D}$, the Picard operator is compact on $C(T, \mathbb{R}^3)$ by Arzelà–Ascoli; Schauder's fixed-point theorem plus Picard–Lindelöf uniqueness proves that the exact solution satisfies $(f(\tau), g(\tau), D(\tau)) \in (\tilde{F}, \tilde{G}, \tilde{D})$ for all $\tau \in T$. Two intersected Picard applications monotonically tighten this valid enclosure.
3. **Stage 2 — Order-$p$ Taylor series with exact Lagrange remainder.** By Leibniz's rule, the normalized derivatives $f_{[k]} = f^{(k)}/k!$, $g_{[k]} = g^{(k)}/k!$, $D_{[k]} = D^{(k)}/k!$, $W_{[k]} = W^{(k)}/k!$ obey the exact polynomial recurrence (with $W_{[-1]} = (Dg)_{[-1]} = 0$, $E_{[0]} = 1 + D_{[0]}$, $E_{[j]} = D_{[j]}$ for $j \ge 1$):
   $$W_{[k+1]} = -\frac{2}{k+1}(\eta W_{[k]} + W_{[k-1]}), \qquad (Wg)_{[k]} = \sum_{j=0}^k W_{[j]} g_{[k-j]}, \qquad (Dg)_{[k]} = \sum_{j=0}^k D_{[j]} g_{[k-j]},$$
   $$(EWg)_{[k]} = \sum_{j=0}^k E_{[j]}(Wg)_{[k-j]}, \qquad f_{[k+1]} = -\frac{(EWg)_{[k]}}{k+1},$$
   $$g_{[k+1]} = -\frac{2}{k+1}\bigl(\eta (Dg)_{[k]} + (Dg)_{[k-1]}\bigr), \qquad D_{[k+1]} = -\frac{\alpha}{k+1}\sum_{j=0}^k E_{[j]}(EWg)_{[k-j]}.$$
   Evaluating this recurrence in `mpmath.iv` at $(\eta_n, F_0, G_0, D_0, W_0)$ yields intervals $(F_k, G_k) \ni (f_{[k]}(\eta_n), g_{[k]}(\eta_n))$ for $0 \le k \le p$; evaluating the same recurrence over $(T, \tilde{F}, \tilde{G}, \tilde{D}, W_{\mathrm{box}})$ yields $(\tilde{F}_{p+1}, \tilde{G}_{p+1})$ enclosing $(f_{[p+1]}(\xi), g_{[p+1]}(\xi))$ for every $\xi \in T$. By Taylor's theorem with Lagrange remainder and inclusion monotonicity of Horner's scheme,
   $$f(\eta_n + h_n) \in \sum_{k=0}^p F_k h_n^k + \tilde{F}_{p+1} h_n^{p+1}, \qquad g(\eta_n + h_n) \in \sum_{k=0}^p G_k h_n^k + \tilde{G}_{p+1} h_n^{p+1}.$$

---

## 5. Error Analysis, Verification Margins, and Reproducibility

- **Separation of discovery and proof.** Phase 1 (`discover_candidate`) starts from the proved analytic bracket $[0.72, 1.13]$ and locates a candidate root $s_{\mathrm{est}}$ via unverified `mpmath.mp` shooting. None of Phase 1 is trusted by the proof. Phase 2 independently constructs exact rational endpoints $s_{\mathrm{lo}} = p_{\mathrm{lo}}/10^{50}$ and $s_{\mathrm{hi}} = p_{\mathrm{hi}}/10^{50}$ (verifying exact binary integer representability `ip.a == ip.b` and `iq.a == iq.b` at `iv.dps = 100`, ~336 bits > 167 bits) and certifies both trajectories from $\eta = 0$ to exact terminal node $R = 11$ (912 adaptive dyadic steps; local Taylor order $p = 40$ on $[0, 3.5)$, $32$ on $[3.5, 6.5)$, $24$ on $[6.5, 9.0)$, and $16$ on $[9.0, 11]$).
- **Rigorous certification margins at $R = 11$:**
  - Enclosure width of both $f_{s_{\mathrm{lo}}}(11)$ and $f_{s_{\mathrm{hi}}}(11)$: $2.52 \times 10^{-59}$.
  - Lower endpoint $s_{\mathrm{lo}}$: $f_{s_{\mathrm{lo}}}(11) \ge +5.9444 \times 10^{-51} > 0$, $g_{s_{\mathrm{lo}}}(11) > 0$, and the certified Mills'-ratio tail drop satisfies $\frac{e^{\overline{f}_{11}} \overline{q}_{11}}{22} \le 7.3692 \times 10^{-55}$ (more than $8{,}000\times$ smaller than $\underline{f}_{11}$), proving $\lim_{\eta\to\infty} f_{s_{\mathrm{lo}}}(\eta) \ge +5.9436 \times 10^{-51} > 0$ and hence $s_{\mathrm{lo}} < S(1)$.
  - Upper endpoint $s_{\mathrm{hi}}$: $f_{s_{\mathrm{hi}}}(11) \le -3.9969 \times 10^{-51} < 0$ (more than $1.5 \times 10^8$ enclosure widths below zero), proving $S(1) < s_{\mathrm{hi}}$.
- **Independent cross-check.** During validation, the certified value was cross-checked against independent `mp.odefun` integrations of both the Kirchhoff/Emden–Fowler BVP $q(f) q''(f) = -2e^{-f}$ and the expanded second-order ODE $f'' = (f')^2 - 2\eta e^f f'$, agreeing to the solver tolerance ($< 10^{-38}$).
- **Runtime and environment.** Deterministic, zero RNG, pure Python 3.12 + `mpmath==1.3.0`. On 1 CPU core (`OMP_NUM_THREADS=1 python3 -I run.py`), total runtime is ~35 s with < 50 MB RAM (well within the 600 s, 1-core, 2 GB sandbox limits).

### Reproduction

```bash
OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1 \
  python3 -I run.py > output.txt
python3 -I tools/physics_claim.py claim.json output.txt
```

## References

1. V. C. Mow, S. C. Kuei, W. M. Lai, and C. G. Armstrong, *Biphasic creep and stress relaxation of articular cartilage in compression: Theory and experiments*, J. Biomech. Eng. **102** (1980), 73–84.
2. W. M. Lai and V. C. Mow, *Drag-induced compression of articular cartilage during a permeation experiment*, Biorheology **17** (1980), 111–123.
3. W. M. Lai, V. C. Mow, and V. Roth, *Effects of nonlinear strain-dependent permeability and rate of compression on the stress behavior of articular cartilage*, J. Biomech. Eng. **103** (1981), 61–66.
4. M. H. Holmes and V. C. Mow, *The nonlinear characteristics of soft gels and hydrated connective tissues in ultrafiltration*, J. Biomech. **23** (1990), 1145–1156.
5. L. Bociu and J. T. Webster, *Nonlinear quasi-static poroelasticity*, arXiv:2011.12356 (2020); L. Bociu, B. Muha, and J. T. Webster, *Weak solutions in nonlinear poroelasticity with incompressible constituents*, arXiv:2108.10977 (2021).
6. L. F. Shampine, *Concentration-dependent diffusion*, Quart. Appl. Math. **30** (1973), 441–452; J. Crank, *The Mathematics of Diffusion*, 2nd ed., Oxford Univ. Press (1975); C. J. Budd and J. M. Stockie, *Multi-layer asymptotic solution for wetting fronts in porous media with exponential moisture diffusivity*, Stud. Appl. Math. **136** (2016), 424–458 (arXiv:1505.07197).
7. W. Tucker, *Validated Numerics: A Short Introduction to Rigorous Computations*, Princeton Univ. Press (2011).
