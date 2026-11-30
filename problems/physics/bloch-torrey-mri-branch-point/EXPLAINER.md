# Exact Safe Power Limit for MRI Cell-Size Software (`bloch-torrey-mri-branch-point`)

## The problem

To measure microscopic cell sizes in brain tissue, tumors, or cartilage without a biopsy, diffusion MRI tracks water bouncing inside cells. Software then uses a fast math shortcut to turn those signals into cell-size maps. Everyday hospital scanners stay safely below the shortcut's breakdown wall. Brand-new FDA-cleared ultra-strong gradient scanners hit that wall head-on, making the shortcut silently output bogus cell sizes past an unproved limit.

## What we did (high-level solution)

We proved the exact safe magnetic power limit on a continuous 3D spherical cell: the fast shortcut stays guaranteed valid up to 5.62262233. Zero hidden failure points exist anywhere below that line. Teams building software for scanners like Siemens Cima.X and GE MAGNUS can bake in this exact cutoff and switch solvers before readings drift.

## Going deeper (how the proof works)

### What is verified and current PR status

We certified to 8 exact digits that the true infinite-dimensional convergence radius (first spectral branch point) of the 3D spherical Bloch-Torrey diffusion MRI operator lies strictly in [5.62262233, 5.62262245]. Earlier work (Moutal and Grebenkov 2022; Grebenkov 2024) gave only an uncertified finite-matrix estimate near 5.622. Our proof confirms the branch point exists on the continuous 3D PDE and rules out every earlier complex singularity inside radius 5.62262233. Runs in 17.89s (54.4 MB RAM) on one core. Merged proof: https://github.com/Balllvin/no-more-guessing/pull/5. Upstream Left to Solve Physics Proposal PR (open, awaiting review): https://github.com/lefttosolve2/open-math-agents/pull/152446.

### Step-by-step walkthrough

1. Keeping the infinite 3D sphere intact: we track every number in outward-rounded mpmath.iv interval arithmetic. Water diffusion inside the sphere expands into 705 exact standing-wave modes (spherical Bessel Neumann eigenmodes, certified with Sturm comparison), while Parseval energy-conservation bounds wrap all infinitely many higher modes into the interval matrix. 2. Ruling out hidden complex breakdowns: a power series fails at whichever complex singularity sits closest to zero. Covering the first quadrant inside radius 5.62262233 with 21 certified boxes and running a homotopy check proves the slowest-decaying mode never collides outside a tiny disk around 5.62262239. 3. Trapping the collision: walking 36 certified arcs around that disk yields winding number +1. An infinite-dimensional 2x2 Schur complement then proves two real decay rates exist at 5.62262233 and zero at 5.62262245.

## Links & How to Verify It Yourself

- **Open-Source Repo:** https://github.com/Balllvin/no-more-guessing
- **Merged No More Guessing PR:** https://github.com/Balllvin/no-more-guessing/pull/5
- **Problem Folder:** https://github.com/Balllvin/no-more-guessing/tree/main/problems/physics/bloch-torrey-mri-branch-point
- **Upstream Repo:** https://github.com/lefttosolve2/open-math-agents
- **Upstream Left to Solve Physics Proposal PR (open, awaiting review):** https://github.com/lefttosolve2/open-math-agents/pull/152446

```bash
git clone https://github.com/Balllvin/no-more-guessing.git
cd no-more-guessing
python3 -m pip install -r tools/physics_requirements.txt
OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1 python3 -I problems/physics/bloch-torrey-mri-branch-point/run.py > /tmp/bloch_out.txt
python3 -I tools/physics_claim.py problems/physics/bloch-torrey-mri-branch-point/claim.json /tmp/bloch_out.txt
```

It finishes in under 20 seconds on one CPU core and verifies the 8-digit certified interval.
