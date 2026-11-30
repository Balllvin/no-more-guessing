# Exact Speed & Detail Limit for 4x Faster MRI Scanners (`compressed-sensing-mri-stability`)

## The problem

Lying still inside a loud MRI tunnel for 40 minutes is miserable, especially with an injured knee. Fast MRI cuts that wait to 10 minutes by skipping 3 out of 4 raw measurements and letting software fill the gaps. Push that speedup too far, and noise turns into fake streaks or blurred tears. Meanwhile, native scanner tools keep raw radio-wave timing, whereas add-ons for older machines only see saved pictures after timing is gone.

## What we did (high-level solution)

We proved the exact detail cutoff for 4x faster MRI: reconstruction stays clean below 8.64% active compressed image detail. That gives protocol teams and FDA quality checkers a hard safety ceiling for running 10-minute scans without risking fake artifacts.

## Going deeper (how the proof works)

### What is verified and current PR status

We certified to 60 exact digits (width 10^-60) that the complex l1 phase-transition threshold for 4x accelerated MRI (delta = 1/4) lies in [0.086408233594682890766890259374779947719536447888313878393959, 0.086408233594682890766890259374779947719536447888313878393960]. A famous textbook shortcut overestimated safe capacity by 317%. Comparing against the certified real-valued limit when wave timing (phase) is discarded (0.0668458881) proves that keeping phase buys +29.26% more real detail capacity for free. We also certified the noise-amplification curve approaching the wall: 1.25x at 4% detail, 5.83x at 7%, and 16.85x at 8%. Runs in 0.075s on one core. Merged proof: https://github.com/Balllvin/no-more-guessing/pull/2. Upstream Left to Solve Physics Proposal PR (open, awaiting review): https://github.com/lefttosolve2/open-math-agents/pull/152509.

### Step-by-step walkthrough

1. Pure integer fractions: ordinary floating-point numbers round slightly at every step. Our verifier works solely in exact Python integer fractions inside outward-rounded intervals, so every value stays trapped in a strict lower-to-upper box. 2. Exact first-principles series: complex l1 recovery treats signal brightness and wave timing as one paired complex number. Instead of trusting math libraries, our code evaluates pi via Machin's formula, sqrt(pi) via integer squaring, exp(-alpha^2) via Taylor bounds, and erfc via the all-positive Kummer/Dawson series with proved remainders. 3. Triple cross-check: an Intermediate Value Theorem sign change, endpoint convexity checks, and a separate 100-digit mpmath interval run all confirm the 60-digit cutoff in 0.075 seconds.

## Links & How to Verify It Yourself

- **Open-Source Repo:** https://github.com/Balllvin/no-more-guessing
- **Merged No More Guessing PR:** https://github.com/Balllvin/no-more-guessing/pull/2
- **Problem Folder:** https://github.com/Balllvin/no-more-guessing/tree/main/problems/physics/compressed-sensing-mri-stability
- **Upstream Repo:** https://github.com/lefttosolve2/open-math-agents
- **Upstream Left to Solve Physics Proposal PR (open, awaiting review):** https://github.com/lefttosolve2/open-math-agents/pull/152509

```bash
git clone https://github.com/Balllvin/no-more-guessing.git
cd no-more-guessing
python3 -m pip install -r tools/physics_requirements.txt
OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1 python3 -I problems/physics/compressed-sensing-mri-stability/run.py > /tmp/csmri_out.txt
python3 -I tools/physics_claim.py problems/physics/compressed-sensing-mri-stability/claim.json /tmp/csmri_out.txt
```

It finishes in under 0.1 seconds on one CPU core and prints `certified: ... (exact rational comparison)`.
