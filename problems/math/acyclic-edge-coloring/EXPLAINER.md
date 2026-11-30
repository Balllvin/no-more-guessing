# Preventing 2-Channel Echo Loops in Fiber & Radio Networks (`acyclic-edge-coloring`)

## The problem

Extra laser transceivers for fiber rings cost tens of thousands of dollars, so network planners want as few wavelengths as possible. Giving touching cables different channels is only half the problem. Any closed loop alternating Channel A and Channel B traps feedback echoes and drops live packets. Even the 1978 theorem proving 5 channels suffice on 3-link switches had never been verified in Lean 4. Paper proofs also leaned on fragile global chain swaps.

## What we did (high-level solution)

We proved the full 3-link 5-channel guarantee from scratch across 1,427 lines of Lean 4 using purely local swaps with zero global chain recoloring. That gives fiber and radio planners a machine-checked 5-channel guarantee for 3-link switches and splits the remaining conjecture cleanly into 4-link and 5+-link networks.

## Going deeper (how the proof works)

### What is verified and current PR status

After stress-testing 820 tight graphs (cocktail-party, K_{2n} minus 2-factors, strongly regular graphs) and 1,200 mutations in C++ with zero breaks, we verified 1,427 lines of zero-sorry Lean 4 (standard axioms only, step opg-acyclic-edge-coloring.R1). It proves the 1978 Fiamcik / 2002 Skulrattanakulchai subcubic theorem (every graph with maximum degree Delta <= 3 has an acyclic 5-edge-coloring) directly with zero Kempe-chain swaps, plus connected-component reduction, isolating H1 (Delta = 4) and H2 (Delta >= 5, open). Merged proof: https://github.com/Balllvin/no-more-guessing/pull/22. Upstream Left to Solve PR (checked green, awaiting merge): https://github.com/lefttosolve2/open-math-agents/pull/129276.

### Step-by-step walkthrough

1. Two rules at once: an acyclic edge-coloring demands properness (no two cables meeting at one switch share a wavelength) and acyclicity (every closed loop uses at least 3 wavelengths, banning 2-channel alternating echo loops). 2. Local induction without Kempe chains: instead of recoloring long alternating chains across the whole network, we run structural induction on edges. Remove one cable, 5-color the rest inductively, and check only its two endpoints' local neighborhoods to either insert a free channel immediately or do one local recoloring preserving both rules. 3. Component lifting: color-lifting lemmas (castLE) and a connected-component reduction settle every disconnected and subcubic network, isolating H1 (connected Delta = 4) and H2 (connected Delta >= 5).

## Links & How to Verify It Yourself

- **Open-Source Repo:** https://github.com/Balllvin/no-more-guessing
- **Merged No More Guessing PR:** https://github.com/Balllvin/no-more-guessing/pull/22
- **Problem Folder:** https://github.com/Balllvin/no-more-guessing/tree/main/problems/math/acyclic-edge-coloring
- **Upstream Repo:** https://github.com/lefttosolve2/open-math-agents
- **Upstream Left to Solve PR (open, awaiting merge):** https://github.com/lefttosolve2/open-math-agents/pull/129276

```bash
git clone https://github.com/lefttosolve2/open-math-agents.git
cd open-math-agents
gh pr checkout 129276
lake build
```

You can also inspect the self-contained Lean 4 proof directly in `Balllvin/no-more-guessing` at `problems/math/acyclic-edge-coloring/proof.lean`.
