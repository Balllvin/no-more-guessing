# Honest Chip Error Target (0.707%) for IBM's Compact Quantum Memory (`bb-code-circuit-threshold`)

## The problem

Quantum chips make constant tiny errors, so engineers group physical qubits into error-correcting memory. IBM's compact quantum memory cuts backup qubits by roughly 10x compared with older grid designs. Yet teams measuring the required chip quality hit a nasty trap. A naive scaling fit collapses to a bogus 0.18% error requirement simply because the middle benchmark stores 8 protected qubits instead of 12.

## What we did (high-level solution)

We built a single-core, byte-for-byte reproducible circuit simulator that normalizes for protected qubit count and pinned the honest error target at 0.707%. That confirms a 0.5% quantum chip sits comfortably inside the safe scaling zone. Hardware teams now have an honest target instead of chasing a phantom 0.18% barrier.

## Going deeper (how the proof works)

### What is verified and current PR status

This is a deterministic, reproducible Monte Carlo circuit-level determination (not an analytic asymptotic theorem) for IBM's three bivariate-bicycle quantum LDPC codes [[72,12,6]], [[108,8,10]], and [[144,12,12]] under full circuit-level depolarizing noise. We find p_th = 0.007074 +/- 0.000105 (95% bootstrap CI [0.006871, 0.007290]), matching the constant-k (72 vs. 144) crossing at 0.007325 +/- 0.000113. Runs identically in 270.8s (178 MB RAM) on one core. Merged proof: https://github.com/Balllvin/no-more-guessing/pull/24. Upstream Left to Solve Physics Proposal PR (open, awaiting review): https://github.com/lefttosolve2/open-math-agents/pull/145696.

### Step-by-step walkthrough

1. Checking the circuit upfront: run.py verifies that X and Z parity checks commute, confirms logical qubit counts k = 12, 8, and 12, and checks Bravyi et al.'s 7-step syndrome schedule including idle noise. 2. Exact fault tracing: we trace every gate, idle, and measurement fault backward through the Clifford circuit to build an exact detector error model, cross-checked 100% against forward single-fault injection. 3. Pure-NumPy BP-OSD decoding: across 9 error rates (0.44% to 0.92%), we run 12,672 fixed-seed shots decoded via 80 rounds of layered Belief Propagation backed by bit-packed Ordered Statistics Decoding. 4. Fixing the k = 8 distortion: a global Binomial Maximum-Likelihood fit P_L = 1 - (1 - sigma(c_0 + c_1*u + c_2*u^2))^(k*d) normalizes failure per logical qubit and distance, with 2,000 bootstrap resamples setting the exact error bar.

## Links & How to Verify It Yourself

- **Open-Source Repo:** https://github.com/Balllvin/no-more-guessing
- **Merged No More Guessing PR:** https://github.com/Balllvin/no-more-guessing/pull/24
- **Problem Folder:** https://github.com/Balllvin/no-more-guessing/tree/main/problems/physics/bb-code-circuit-threshold
- **Upstream Repo:** https://github.com/lefttosolve2/open-math-agents
- **Upstream Left to Solve Physics Proposal PR (open, awaiting review):** https://github.com/lefttosolve2/open-math-agents/pull/145696

```bash
git clone https://github.com/Balllvin/no-more-guessing.git
cd no-more-guessing
python3 -m pip install -r tools/physics_requirements.txt
OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1 python3 -I problems/physics/bb-code-circuit-threshold/run.py > /tmp/bb_out.txt
python3 -I tools/physics_claim.py problems/physics/bb-code-circuit-threshold/claim.json /tmp/bb_out.txt
```

It runs in about 4.5 minutes on one CPU core and reproduces the exact bootstrap threshold output.
