# Universal Limit for Mistake-Proof Signaling (Shannon's 1956 Wall) (`shannon-zero-error`)

## The problem

Normal internet apps just resend a garbled packet. Safety-critical links like wireless pacemakers, surgical robots, or deep-space probes need mistake-proof signaling on the very first try. In 1956, Claude Shannon asked how many zero-error messages fit on a noisy dial where neighboring symbols can blur together. Nearly 70 years later, odd dials of 7, 9, or more symbols stay unsolved. Nobody had one verified theorem covering infinitely many dials at once.

## What we did (high-level solution)

We proved one unified Lean 4 theorem that covers every odd dial from 9 symbols to infinity in a single stroke. Any code built to survive even 1-in-200 blanked-out slots falls exponentially short of Laszlo Lovasz's speed ceiling. That permanently rules out an entire family of candidate designs and narrows Shannon's open frontier down to two crisp targets.

## Going deeper (how the proof works)

### What is verified and current PR status

We verified an 878-line Lean 4 theorem and reduction (itp-shannon-capacity-c7.R2.H2.R1, zero sorry, standard axioms only) covering every odd-cycle confusion channel C_{2k+1} for all k >= 4 with zero numerical case splits. While the exact zero-error capacity of C_7, C_9, and larger odd cycles stays open, our proof rules out all (n/200)-erasure-tolerant codes for every k >= 4 and isolates two remaining hypotheses (H1 and H2). Merged proof: https://github.com/Balllvin/no-more-guessing/pull/12. Upstream Left to Solve PR (checked green, awaiting merge): https://github.com/lefttosolve2/open-math-agents/pull/124392.

### Step-by-step walkthrough

1. Erasure-tolerant distance: two length-n codewords over a (2k+1)-symbol dial stay unmistakable after t erasures only when they stay safely separated in more than 2t positions. 2. Fourier dual packing: explicit Fourier weights from Lovasz's 1979 spectral theta bound yield one universal inequality: |C| * sum_{j=0}^{t} C(n, j) * (theta - 1)^j <= theta^n. 3. Uniform gap to infinity: because Lovasz's theta(C_{2k+1}) is at least 4 for every k >= 4, grouping positions into blocks of 400 forces a uniform exponential gap below theta^n across infinitely many dials at once. 4. Clean isolation: combining that decay with greedy packing and the odd-ring checksum identity narrows the open core to adaptive packing at radius n/3 (H1) and balanced checksum-zero codes on tiny erasure sets (H2).

## Links & How to Verify It Yourself

- **Open-Source Repo:** https://github.com/Balllvin/no-more-guessing
- **Merged No More Guessing PR:** https://github.com/Balllvin/no-more-guessing/pull/12
- **Problem Folder:** https://github.com/Balllvin/no-more-guessing/tree/main/problems/computer-science/shannon-zero-error
- **Upstream Repo:** https://github.com/lefttosolve2/open-math-agents
- **Upstream Left to Solve PR (open, awaiting merge):** https://github.com/lefttosolve2/open-math-agents/pull/124392

```bash
git clone https://github.com/lefttosolve2/open-math-agents.git
cd open-math-agents
gh pr checkout 124392
lake build
```

You can also inspect the self-contained Lean 4 proof directly in `Balllvin/no-more-guessing` at `problems/computer-science/shannon-zero-error/proof.lean`.
