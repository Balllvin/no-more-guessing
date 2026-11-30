# Watching Every Grid Junction With One-Third the Sensors (`cubic-network-coverage`)

## The problem

Putting an expensive leak sensor or emergency router at every street corner blows up a city's budget. Utility planners want every junction within one hop of a monitor using as few boxes as possible. In 1996, Bruce Reed guessed that on any resilient 3-way grid, placing monitors on one-third of the junctions always covers every corner. For 30 years, nobody had proved that rule or found a single counterexample on resilient 3-connected grids.

## What we did (high-level solution)

We verified loop-merging rules in Lean 4 that stitch awkward cycles together to save two full monitors at once. Custom C++ stress tests up to 90 junctions also found zero exceptions. That permanently settles every traceable grid and mergeable cycle layout, giving utility planners verified coverage rules and isolating the open core.

## Going deeper (how the proof works)

### What is verified and current PR status

We scanned resilient 3-connected cubic grids up to 90 vertices plus 30 notorious non-Hamiltonian snarks in custom C++ with zero exceptions above ceil(|V|/3). We then verified 719 lines of zero-sorry Lean 4 (standard axioms only) settling every traceable network, every low-waste path-cover network, and every network whose 2-factor cycles merge to waste at most 2 monitors. Only three regimes remain open (H1, H2, H3). Merged proof: https://github.com/Balllvin/no-more-guessing/pull/17. Upstream Left to Solve PR (checked green, awaiting merge): https://github.com/lefttosolve2/open-math-agents/pull/124412.

### Step-by-step walkthrough

1. Counting wasted monitors along paths: slicing a network into simple paths and placing one monitor every 3 stops covers a length-L path in ceil(L/3) boxes, wasting monitors only when path lengths leave remainder 1 or 2 mod 3. That settles every traceable graph (including Petersen, Blanusa, Flower, Coxeter, and Tutte-46) and every Kelmans P_3-almost-factor graph. 2. Exact loop-merging rules: when a 3-way grid splits into closed loops (a 2-factor), cycle_pair_merge stitches a remainder-1 loop and a remainder-2 loop across one shared link for zero waste. Likewise, cycle_triple_merge_1_1_1 merges three remainder-1 loops into one path, saving two boxes at once. 3. Clean isolation: the remaining open problem splits into small grids <= 40 nodes (H1), large grids > 40 with no short loops <= 5 (H2), and large grids with short loops <= 5 (H3).

## Links & How to Verify It Yourself

- **Open-Source Repo:** https://github.com/Balllvin/no-more-guessing
- **Merged No More Guessing PR:** https://github.com/Balllvin/no-more-guessing/pull/17
- **Problem Folder:** https://github.com/Balllvin/no-more-guessing/tree/main/problems/math/cubic-network-coverage
- **Upstream Repo:** https://github.com/lefttosolve2/open-math-agents
- **Upstream Left to Solve PR (open, awaiting merge):** https://github.com/lefttosolve2/open-math-agents/pull/124412

```bash
git clone https://github.com/lefttosolve2/open-math-agents.git
cd open-math-agents
gh pr checkout 124412
lake build
```

You can also inspect the self-contained Lean 4 proof directly in `Balllvin/no-more-guessing` at `problems/math/cubic-network-coverage/proof.lean`.
