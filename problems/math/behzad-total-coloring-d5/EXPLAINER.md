# Scheduling 5-Link Server Networks Without Clashes (7 Time Slots) (`behzad-total-coloring-d5`)

## The problem

Inside GPU clusters and telecom hubs with up to five links per server, schedulers assign server jobs and cable transfers together. Nothing touching the same machine can clash in the same time slot. Falling back to an 8-slot rotation instead of a tight 7-slot cycle wastes about 14% of cluster throughput. Formal verification of Mehdi Behzad's 7-slot rule stalled at 4 links because Lean 4 lacked Brooks's 5-coloring theorem and a clean regularization step.

## What we did (high-level solution)

We verified 1,435 lines of Lean 4 from scratch, including Brooks's 5-coloring theorem and a rule upgrading irregular networks. Assembling those pillars compresses Kostochka's 1996 degree-5 proof down to two crisp lemmas. That pushes conflict-free 7-slot server scheduling almost all the way to full verification.

## Going deeper (how the proof works)

### What is verified and current PR status

We wrote 1,435 lines of zero-sorry Lean 4 (step opg-behzads-conjecture.R2.H1.R1.H3.R1) proving three pillars of the degree-5 Total Colouring Conjecture. It covers an explicit 7-slot schedule for every 6-node graph, connectedness-preserving deficit doubling into a 5-regular graph on >= 7 nodes, and Brooks's 5-coloring theorem from scratch. Assembling them leaves only two lemmas (H1 and H2). Merged proof: https://github.com/Balllvin/no-more-guessing/pull/20. Upstream Left to Solve PR (checked green, awaiting merge): https://github.com/lefttosolve2/open-math-agents/pull/127301.

### Step-by-step walkthrough

1. Explicit 6-node schedule: every 6-server network (including K_6) gets a clash-free 7-slot schedule by giving server v slot 2v mod 7 and cable (u, v) slot (u + v) mod 7. 2. Deficit doubling: cloning an irregular network onto Fin (2*n) and linking under-connected twin servers up to twice builds a uniform connected 5-regular graph on m >= 7 nodes whose 7-slot schedule projects cleanly back. 3. From-scratch Brooks's 5-coloring: block-cut tree gluing splits at bottleneck nodes, Lovasz's minimal-cut-component lemma finds a 'cherry' (two unlinked neighbors of one hub) in each 2-connected block, and greedy inward coloring finishes in 5 slots. 4. Final reduction: only H1 (two matchings M_5, M_6 leaving uncolored nodes independent) and H2 (a proper 5-edge coloring avoiding one forbidden server slot) remain.

## Links & How to Verify It Yourself

- **Open-Source Repo:** https://github.com/Balllvin/no-more-guessing
- **Merged No More Guessing PR:** https://github.com/Balllvin/no-more-guessing/pull/20
- **Problem Folder:** https://github.com/Balllvin/no-more-guessing/tree/main/problems/math/behzad-total-coloring-d5
- **Upstream Repo:** https://github.com/lefttosolve2/open-math-agents
- **Upstream Left to Solve PR (open, awaiting merge):** https://github.com/lefttosolve2/open-math-agents/pull/127301

```bash
git clone https://github.com/lefttosolve2/open-math-agents.git
cd open-math-agents
gh pr checkout 127301
lake build
```

You can also inspect the self-contained Lean 4 proof directly in `Balllvin/no-more-guessing` at `problems/math/behzad-total-coloring-d5/proof.lean`.
