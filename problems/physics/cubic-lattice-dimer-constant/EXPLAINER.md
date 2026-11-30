# New 3D Packing Limit for Paired Molecules in Batteries & Filters (`cubic-lattice-dimer-constant`)

## The problem

Picture packing a giant 3D grid completely with tiny dominoes, leaving zero gaps and zero overlaps. That puzzle is a core benchmark for how paired molecules store heat in battery electrodes, dialysis filters, and water ice. The flat 2D version was solved exactly in 1961, yet 65 years later the 3D version still has no formula. Even modern supercomputer estimates disagree from 0.446 to 0.44988, leaving teams unable to tell which simulator is drifting.

## What we did (high-level solution)

We beat both proved world records in 90 seconds on one CPU core, squeezing the true 3D packing constant strictly inside [0.4466724497, 0.4520097346]. That tight window immediately refutes John Nagle's widely cited 0.446 estimate as too low. Materials scientists building 3D battery and filter simulators now have a fast, reproducible ground-truth check.

## Going deeper (how the proof works)

### What is verified and current PR status

We certified a double-sided record enclosure for the 3D simple cubic lattice dimer constant: 0.4466724497 <= l_3 <= 0.4520097346 (width 0.005337). The lower bound beats Csikvari's 2016 refereed record (0.4410758) by over 0.00559 (a 6.6x larger gain over Minc's baseline) and beats Lavi (2026). The upper bound beats both Lundow (2001, 0.457547) and He's 16.5-hour Java bound (2026, 0.452130) in just 83 seconds. Full verifier finishes in 90.2s on one core. Merged proof: https://github.com/Balllvin/no-more-guessing/pull/23. Upstream Left to Solve Physics Proposal PR (open, awaiting review): https://github.com/lefttosolve2/open-math-agents/pull/145875.

### Step-by-step walkthrough

1. New lower record (0.4466724497 in 7.3 seconds): building on Csikvari's entropy-gap integral on a 3D cubic torus, we use the Heilmann-Lieb path-sum identity around one edge. Keeping all 40 short closed loops through that edge (4 flat 4-step squares, 12 flat 1x2 six-step loops, and 24 bent six-step loops) yields a convex inequality by cube symmetry, certified across 800 rational density bins in outward-rounded mpmath.iv intervals. 2. New upper record (0.4520097346 in 83 seconds): we analyze a 5x5 diagonal transfer matrix across all 2^25 = 33,554,432 cut patterns. Factoring one site at a time across 8 cyclic-shift orbits lets us certify the growth rate in a single exact 64-bit integer Collatz-Wielandt pass (ratio <= 2,324,862,656,975 / 28,758,350) instead of spending 16.5 hours multiplying giant matrices.

## Links & How to Verify It Yourself

- **Open-Source Repo:** https://github.com/Balllvin/no-more-guessing
- **Merged No More Guessing PR:** https://github.com/Balllvin/no-more-guessing/pull/23
- **Problem Folder:** https://github.com/Balllvin/no-more-guessing/tree/main/problems/physics/cubic-lattice-dimer-constant
- **Upstream Repo:** https://github.com/lefttosolve2/open-math-agents
- **Upstream Left to Solve Physics Proposal PR (open, awaiting review):** https://github.com/lefttosolve2/open-math-agents/pull/145875

```bash
git clone https://github.com/Balllvin/no-more-guessing.git
cd no-more-guessing
python3 -m pip install -r tools/physics_requirements.txt
OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1 python3 -I problems/physics/cubic-lattice-dimer-constant/run.py > /tmp/dimer_out.txt
python3 -I tools/physics_claim.py problems/physics/cubic-lattice-dimer-constant/claim.json /tmp/dimer_out.txt
```

It completes in about 90 seconds on one CPU core and verifies both certified bounds.
