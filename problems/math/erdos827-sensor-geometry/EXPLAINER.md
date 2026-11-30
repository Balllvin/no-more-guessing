# Catching a Published Gap in Collision-Free Sensor Geometry (Erdos #827) (`erdos827-sensor-geometry`)

## The problem

Search-and-rescue drones and autonomous cars often locate objects using circles drawn through triples of radio beacons. When two different sensor triples share the same circle size, localization software can hit mirror-image ghost readings. Paul Erdos asked how many beacons guarantee 5 sensors whose 10 triangles have 10 completely distinct circle sizes. People treated a published 2015 claim of 37 points as settled, until Lean 4 exposed a real unproved gap right at 37.

## What we did (high-level solution)

We caught that hidden 2015 gap and rebuilt the hyperbola and parallelogram counting engine cleanly from scratch across 2,559 lines of Lean 4. It proves no rectangular hyperbola can hold more than 32 points. That splits the remaining 37-point check cleanly at 153 parallelograms and keeps sensor-geometry bounds honest.

## Going deeper (how the proof works)

### What is verified and current PR status

We verified 2,559 lines of zero-sorry Lean 4 (step Erdos827.erdos_827.variants.n_five_le.R1.H3.R3.H1.R1.H2.R2) proving three unconditional bounds on any 37-point set avoiding a 10-distinct-radius 5-set. First, every rectangular hyperbola holds at most 32 points. Second, parallelogram incidences satisfy P <= M and I <= 28*P. Third, duplicate pairs satisfy Def <= 12,700 (forcing N_2 >= 4,972) and 112*S >= 32,427,540 + 2,252*Def. The final check splits at P = 153 parallelograms into H1 and H2. Merged proof: https://github.com/Balllvin/no-more-guessing/pull/19. Upstream Left to Solve PR (checked green, awaiting merge): https://github.com/lefttosolve2/open-math-agents/pull/126165.

### Step-by-step walkthrough

1. Why rectangular hyperbolas appear: when four sensors form a parallelogram, any fifth point creating equal-radius triangles with opposite sides must lie on one specific rectangular hyperbola through those four corners. Rescaling to xy = 1 preserves equal circle sizes, and squared diameter 4*R^2 grows strictly along t > 1. Thirty-three points on a hyperbola would force 9 onto one branch and produce a collision-free 5-set immediately, proving the 32-point cap. 2. Parallelogram incidence cap: each parallelogram already occupies 4 points on its hyperbola, so at most 32 - 4 = 28 other points can act as equal-radius apexes (I <= 28*P). 3. Split at P = 153: combining link-graph bounds with shadow budgets forces N_2 >= 4,972 and splits the 37-point proof at P = 153 = C(18, 2) into H1 (P <= 153, Def <= 12,676, S >= 292,212 + 19*Def) and H2 (P >= 154).

## Links & How to Verify It Yourself

- **Open-Source Repo:** https://github.com/Balllvin/no-more-guessing
- **Merged No More Guessing PR:** https://github.com/Balllvin/no-more-guessing/pull/19
- **Problem Folder:** https://github.com/Balllvin/no-more-guessing/tree/main/problems/math/erdos827-sensor-geometry
- **Upstream Repo:** https://github.com/lefttosolve2/open-math-agents
- **Upstream Left to Solve PR (open, awaiting merge):** https://github.com/lefttosolve2/open-math-agents/pull/126165

```bash
git clone https://github.com/lefttosolve2/open-math-agents.git
cd open-math-agents
gh pr checkout 126165
lake build
```

You can also inspect the self-contained Lean 4 proof directly in `Balllvin/no-more-guessing` at `problems/math/erdos827-sensor-geometry/proof.lean`.
