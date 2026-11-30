# Isolating Feedback Loops to Untangle One-Way Deadlocks (`hoang-reed-directed-cycles`)

## The problem

When Bank A owes Bank B, Bank B owes Bank C, and Bank C owes Bank A, circular holds freeze liquidity. Clearing software breaks the logjam by isolating clean feedback loops and netting them out. In 1987, Chinh Hoang and Bruce Reed guessed a rule for one-way networks where every hub has k outgoing links. You should always find k feedback loops where each new loop touches earlier ones at most once. Nearly 40 years later, k >= 4 stays open.

## What we did (high-level solution)

We verified a 492-line Lean 4 reduction that strips away surplus links, 2-way ping-pong pairs, and single-hub bottlenecks. Our 200 million C++ deadlock checks up to 44 nodes also found zero counterexamples. That leaves clearing-theory researchers with only the irreducible core cleanly split into k = 2, k = 3, and k >= 4.

## Going deeper (how the proof works)

### What is verified and current PR status

We ran custom C++ searches across 10 billion simulated-annealing steps and 200 million exact checks up to 44 nodes with zero counterexamples. We then verified 492 lines of zero-sorry Lean 4 (step opg-hoand-reed-conjecture.R1). It proves base cases k = 0 and k = 1, k-outregular pruning, strong connectivity, 2-cycle elimination, and k-flower elimination. That cleanly separates k = 2 (H1), k = 3 (H2), and k >= 4 (H3). Merged proof: https://github.com/Balllvin/no-more-guessing/pull/21. Upstream Left to Solve PR (checked green, awaiting merge): https://github.com/lefttosolve2/open-math-agents/pull/128822.

### Step-by-step walkthrough

1. Base cases and pruning extra links: pigeonhole cycle extraction settles k = 0 and k = 1 immediately. Deleting extra outgoing arrows trims every hub down to exact outdegree k without creating fake cycles. 2. Criticality and strong connectivity: strong induction on the number of hubs lets us assume no smaller sub-network keeps minimum outdegree k, forcing every hub to reach every other hub. 3. Clearing ping-pong pairs and k-flowers: strong induction on k removes every 2-way cycle {u, v}. We delete u, extract k - 1 nested loops on the rest, and append {u, v}, which touches earlier loops only at v. Ruling out any hub hosting k loops meeting only at that single hub cleanly isolates H1 (k = 2), H2 (k = 3), and H3 (k >= 4).

## Links & How to Verify It Yourself

- **Open-Source Repo:** https://github.com/Balllvin/no-more-guessing
- **Merged No More Guessing PR:** https://github.com/Balllvin/no-more-guessing/pull/21
- **Problem Folder:** https://github.com/Balllvin/no-more-guessing/tree/main/problems/math/hoang-reed-directed-cycles
- **Upstream Repo:** https://github.com/lefttosolve2/open-math-agents
- **Upstream Left to Solve PR (open, awaiting merge):** https://github.com/lefttosolve2/open-math-agents/pull/128822

```bash
git clone https://github.com/lefttosolve2/open-math-agents.git
cd open-math-agents
gh pr checkout 128822
lake build
```

You can also inspect the self-contained Lean 4 proof directly in `Balllvin/no-more-guessing` at `problems/math/hoang-reed-directed-cycles/proof.lean`.
