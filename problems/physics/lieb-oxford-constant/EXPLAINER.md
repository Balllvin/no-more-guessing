# Tighter Physics Guardrail for Drug & Battery Chemistry Software (1.5365) (`lieb-oxford-constant`)

## The problem

Before drug labs synthesize a medicine or battery teams build a cathode, they screen thousands of molecules on computers. Exact quantum equations are far too slow for large molecules. Instead, chemistry software uses fast approximations fenced in by one universal energy limit to stay physically realistic. For 46 years, the strictly proved ceiling on that limit stayed stuck at 1.68, forcing chemistry formulas to stay looser than real physics allows.

## What we did (high-level solution)

We cut the strictly proved ceiling down from 1.68 to 1.5365 in under two minutes on one CPU core. That closes more than 60% of the gap that had stood since 1980 with zero unproved shortcuts. Tools like PBE, SCAN, and r2SCAN bake this ceiling straight into their equations. Tightening it hands chemists a sharper law of nature to build around.

## Going deeper (how the proof works)

### What is verified and current PR status

We certified both sides of the universal 3D Coulomb Lieb-Oxford constant from scratch: 1.44423075152697 <= c_LO <= 1.536500110618. That shaves 0.1435 off Lieb and Oxford's 1980 bound (1.68) and beats Chan and Handy (1999, 1.64). It also beats Lewin, Lieb, and Seiringer's 40-GPU estimate (2022, 1.5765) by 0.0400 with zero unproved tail or grid assumptions. Runs in 111s (under 100 MB RAM) on one core. Merged proof: https://github.com/Balllvin/no-more-guessing/pull/25. Upstream Left to Solve Physics Proposal PR (open, awaiting review): https://github.com/lefttosolve2/open-math-agents/pull/146978.

### Step-by-step walkthrough

1. Signed charge clouds around each electron: classical proofs surround each electron with a purely positive charge shell (Onsager's inequality). Electrostatic self-energy stays nonnegative even when a shell mixes positive and negative charges. We combine one positive shell, one unit-mass signed shell, and 8 zero-net-charge signed channels across 40 exact rational radii, compressing the interaction into one exact 40x40 rational matrix. 2. Checking every distance to infinity: we fold the infinite 2D distance plane [0, infinity)^2 onto five compact patches. Newton's shell theorem makes the far outer patch vanish, exact Python fractions handle the near-zero region, and 1-ulp outward-rounded IEEE-754 intervals check 326,964 middle boxes exhaustively. 3. Matching lower bound: 50-digit outward-rounded intervals certify the body-centered cubic (BCC) electron crystal energy via an Ewald split, pinning down the floor 1.44423075152697.

## Links & How to Verify It Yourself

- **Open-Source Repo:** https://github.com/Balllvin/no-more-guessing
- **Merged No More Guessing PR:** https://github.com/Balllvin/no-more-guessing/pull/25
- **Problem Folder:** https://github.com/Balllvin/no-more-guessing/tree/main/problems/physics/lieb-oxford-constant
- **Upstream Repo:** https://github.com/lefttosolve2/open-math-agents
- **Upstream Left to Solve Physics Proposal PR (open, awaiting review):** https://github.com/lefttosolve2/open-math-agents/pull/146978

```bash
git clone https://github.com/Balllvin/no-more-guessing.git
cd no-more-guessing
python3 -m pip install -r tools/physics_requirements.txt
OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1 python3 -I problems/physics/lieb-oxford-constant/run.py > /tmp/lo_out.txt
python3 -I tools/physics_claim.py problems/physics/lieb-oxford-constant/claim.json /tmp/lo_out.txt
```

It runs in under two minutes on a single CPU core and confirms the certified interval.
