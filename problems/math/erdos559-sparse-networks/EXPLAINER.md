# Verifying Sparse Fiber Networks That Survive Half-Outage Cuts (`erdos559-sparse-networks`)

## The problem

Hospital records, payment rails, and cloud data centers need fiber networks that stay connected even if storms cut half the cables. Wiring every server directly to every other server would cost a fortune. To keep costs low, architects study sparse backbones tied to Paul Erdos's Problem #559. Its proofs rely on heavy Sparse Regularity machinery that had never been machine-checked, letting subtle bugs slip past human reviewers.

## What we did (high-level solution)

We disproved a real bug in an earlier draft with a 150-line Lean 4 counterexample. We then built the full verified replacement engine across 3,732 lines. Machine-checking this machinery strips hidden errors from fault-tolerant network theory. It also reduces the remaining open step to just two concrete host-graph blocks.

## Going deeper (how the proof works)

### What is verified and current PR status

After disproving a flawed draft in 150 lines of Lean 4, we formalized 3,732 lines from scratch (zero sorry, standard axioms only) for the Draganic-Petrova variant of Erdos Problem #559 (R2.H2.R1). It verifies the Kohayakawa-Rodl 2-color Sparse Regularity Lemma, a 3-color Ramsey theorem on almost-complete graphs, and a simultaneous 20-cluster trimming engine, reducing R2.H2 to two host-graph targets (H1 and H2). Merged proof: https://github.com/Balllvin/no-more-guessing/pull/18. Upstream Left to Solve PR (checked green, awaiting merge): https://github.com/lefttosolve2/open-math-agents/pull/124814.

### Step-by-step walkthrough

1. Kohayakawa-Rodl 2-color Sparse Regularity: we start from a sparse upper-uniform network with at most N^(3/2 + 2*delta) cables and no dense clumps. A bounded energy-increment potential splits servers into equal clusters so almost every pair behaves like a smooth random link set in both red and blue outages. 2. 3-color Ramsey extraction: each cluster becomes a super-node and each super-edge is colored by whether red, blue, or sparse links dominate. A 3-color Ramsey theorem on almost-complete graphs pulls out a large single-color cluster group. 3. Simultaneous 20-cluster trimming: our balancing engine prunes outlier nodes across 20 clusters at once so surviving nodes keep clean density, leaving only H1 (partition-universal tree-blowup hosts) and H2 (sparse pseudorandom cycle-embedding hosts).

## Links & How to Verify It Yourself

- **Open-Source Repo:** https://github.com/Balllvin/no-more-guessing
- **Merged No More Guessing PR:** https://github.com/Balllvin/no-more-guessing/pull/18
- **Problem Folder:** https://github.com/Balllvin/no-more-guessing/tree/main/problems/math/erdos559-sparse-networks
- **Upstream Repo:** https://github.com/lefttosolve2/open-math-agents
- **Upstream Left to Solve PR (open, awaiting merge):** https://github.com/lefttosolve2/open-math-agents/pull/124814

```bash
git clone https://github.com/lefttosolve2/open-math-agents.git
cd open-math-agents
gh pr checkout 124814
lake build
```

You can also inspect the self-contained Lean 4 proof directly in `Balllvin/no-more-guessing` at `problems/math/erdos559-sparse-networks/proof.lean`.
