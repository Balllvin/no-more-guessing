# New 3D Folding Bounds for Proteins, Plastics & Drug Gels (`cubic-lattice-saw-connective-constant`)

## The problem

Proteins, plastics, and slow-release drug gels are long 3D molecular chains that twist without crossing themselves. How many valid shapes a chain can form controls whether a medical gel swells cleanly or clumps under stress. Counting non-crossing 3D paths blows up fast. Proved bounds on that growth rate had stayed frozen for 33 years below and 26 years above, leaving simulators reliant on unproved guesses.

## What we did (high-level solution)

We broke both world records at once in two minutes on one core, trapping the 3D folding constant strictly inside [4.58436704, 4.73642458]. Chemists and engineers testing polymer and drug-gel simulators now have sharper verified guardrails on both ends instead of bounds frozen in the 1990s.

## Going deeper (how the proof works)

### What is verified and current PR status

We certified an exact rational double-record enclosure for the 3D simple cubic self-avoiding walk connective constant: mu_3 lies strictly in [1250000000/272665777, 236821229/50000000], or about [4.58436704, 4.73642458]. That lifts the 33-year lower record (Hara, Slade, and Sokal 1993/1995, 4.572140) by +0.012227, closing nearly 11% of the gap to the best simulation estimate (4.68404). It also lowers the 26-year upper record (Ponitz and Tittmann 2000, 4.7387) by -0.002275. Runs deterministically in 122.7s (721 MB RAM) on one core. Merged proof: https://github.com/Balllvin/no-more-guessing/pull/26. Upstream Left to Solve Physics Proposal PR (open, awaiting review): https://github.com/lefttosolve2/open-math-agents/pull/147725.

### Step-by-step walkthrough

1. New lower record (mu_3 >= 4.58436704): we trace non-reversing 3D walks that erase every closed loop immediately while remembering the last k = 9 steps. All 48 cube symmetries (the octahedral group O_h) compress that table to 39,640 states and 188,332 transitions. A 4-term Sherman-Morrison identity reduces all required 3D lattice Green's functions to 83 symmetry classes, certified in mpmath.iv via quadrature on [0, 64] and a Poisson-Hankel tail on [64, infinity), followed by exact integer checks on all 188,332 transitions. 2. New upper record (mu_3 <= 4.73642458): a finite-memory automaton bans every self-crossing loop up to length 14 plus nearby length-16 shells, compressed by symmetry to 3,240,584 states. After self-checking against all 15 exact published walk counts up to c_15 = 21,175,146,054, an exact 64-bit integer Collatz-Wielandt check locks down the upper bound.

## Links & How to Verify It Yourself

- **Open-Source Repo:** https://github.com/Balllvin/no-more-guessing
- **Merged No More Guessing PR:** https://github.com/Balllvin/no-more-guessing/pull/26
- **Problem Folder:** https://github.com/Balllvin/no-more-guessing/tree/main/problems/physics/cubic-lattice-saw-connective-constant
- **Upstream Repo:** https://github.com/lefttosolve2/open-math-agents
- **Upstream Left to Solve Physics Proposal PR (open, awaiting review):** https://github.com/lefttosolve2/open-math-agents/pull/147725

```bash
git clone https://github.com/Balllvin/no-more-guessing.git
cd no-more-guessing
python3 -m pip install -r tools/physics_requirements.txt
OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1 python3 -I problems/physics/cubic-lattice-saw-connective-constant/run.py > /tmp/saw_out.txt
python3 -I tools/physics_claim.py problems/physics/cubic-lattice-saw-connective-constant/claim.json /tmp/saw_out.txt
```

It finishes in about two minutes on one CPU core and confirms the double-record rational enclosure.
