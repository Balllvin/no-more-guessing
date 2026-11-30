# Exact Smoothing & Error Limit for Partial-Angle X-Ray CT Scans (`limited-angle-xray-ct-stability`)

## The problem

During knee-fracture surgery, mobile 3D X-ray C-arms try to swing nearly a full half-circle around the leg. Surgical tables, clamps, or thick metal plates often block part of that sweep, leaving a 60-degree blind spot. Software cleans up the resulting streaks using a smoothing dial. Turn it too weak and grain noise looks like a crack; turn it too strong and real fractures blur away. Until now, nobody had proved the exact error floor for that blocked 120-degree scan.

## What we did (high-level solution)

We proved that losing a 60-degree wedge makes the lowest possible CT error 17.50x worse than a full 180-degree scan. No software or AI filter can erase that penalty. That gives surgical C-arm teams a hard line for deciding when to clean up a blocked scan versus when to reposition the scanner.

## Going deeper (how the proof works)

### What is verified and current PR status

We certified to 50 exact digits (width 10^-50) that for continuous 120-degree limited-angle X-ray CT at 0.1% raw noise, the best worst-case error achievable by any linear or nonlinear algorithm lies in [0.09483457534594664694462563527722835627116980407835, 0.09483457534594664694462563527722835627116980407836]. Losing that 60-degree wedge raises error by 17.50x over a full 180-degree scan and shrinks resolvable detail from 184 levels down to about 9 or 10. We also proved the unique optimal smoothing dial sits at alpha* = 5.6239099552e-6. Runs in 0.103s on one core. Merged proof: https://github.com/Balllvin/no-more-guessing/pull/6. Upstream Left to Solve Physics Proposal PR (open, awaiting review): https://github.com/lefttosolve2/open-math-agents/pull/152485.

### Step-by-step walkthrough

1. Splitting the scan into clean detail blocks: we model the scanner with the continuous Radon transform (summing tissue density along every X-ray ray). Using Davison (1983) and Louis (1986) identities, Zernike and Chebyshev polynomials split the infinite-dimensional scan into separate finite blocks for each detail level m = 0, 1, 2, and up. 2. Clearing the infinite tail: one exact integer inequality proves no high-detail block with m >= 11 can beat the worst-case error. 3. Certifying the remaining 11 blocks: for m = 0 through 10, our verifier builds exact rational combinations of pi and sqrt(3) and runs a square-root-free interval LDL^T positivity check in 130-digit arithmetic. It then constructs one explicit worst-case test image in blocks 9 and 10 using pure Python fractions, proving no algorithm can beat that 50-digit floor.

## Links & How to Verify It Yourself

- **Open-Source Repo:** https://github.com/Balllvin/no-more-guessing
- **Merged No More Guessing PR:** https://github.com/Balllvin/no-more-guessing/pull/6
- **Problem Folder:** https://github.com/Balllvin/no-more-guessing/tree/main/problems/physics/limited-angle-xray-ct-stability
- **Upstream Repo:** https://github.com/lefttosolve2/open-math-agents
- **Upstream Left to Solve Physics Proposal PR (open, awaiting review):** https://github.com/lefttosolve2/open-math-agents/pull/152485

```bash
git clone https://github.com/Balllvin/no-more-guessing.git
cd no-more-guessing
python3 -m pip install -r tools/physics_requirements.txt
OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1 python3 -I problems/physics/limited-angle-xray-ct-stability/run.py > /tmp/ct_out.txt
python3 -I tools/physics_claim.py problems/physics/limited-angle-xray-ct-stability/claim.json /tmp/ct_out.txt
```

It finishes in about 0.1 seconds on a single CPU core and confirms the 50-digit exact rational interval.
