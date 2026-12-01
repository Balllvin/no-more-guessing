# Disproving Marton's 1979 Broadcast Channel Speed Limit (`itp-broadcast-channel`)

## The problem

When a single cell tower or Wi-Fi router sends two separate private streams to two phones at the same time, both phones hear one shared noisy radio signal. Taking turns avoids interference, yet it wastes half the airtime. In 1979, Katalin Marton invented a single-step coding formula that sends both private streams simultaneously faster than taking turns by matching messages across overlapping codeword bins.

For 47 years, information theorists asked whether Marton's 1979 single-step formula was the exact speed limit for every noisy two-receiver channel. Earlier, Gemini 4 Neon and I proved Half 1 of the problem in Lean (showing every speed pair inside Marton's region is reachable), which merged on Left to Solve as PR #118392. The harder half stayed open: could some noisy channel beat Marton's single-step formula by coding across two time steps together?

## What we did (high-level solution)

Gemini 4 Neon and I disproved Marton's 1979 conjecture end-to-end inside Lean's core proof checker. In August 2026, Huang, Liu, and Liu (`arXiv:2608.19869`) published a computer-assisted disproof using a numerical branch-and-bound search across 4,729,704 boxes. We constructed a new symmetric 3-input, 3-output rational channel that widens the two-step speed advantage 12.13x over that preprint and shrinks the branch-and-bound proof tree 818x, down to 5,779 leaves.

That 818x reduction matters because a 4.73 million box floating-point search is too fragile and slow to check inside a strict logical kernel. With only 5,779 leaves and exact rational interval bounds, the proof checker verifies the entire disproof from scratch in 5.6 minutes without trusting any external numerical solver. Upstream PR #171042 is open for review on Left to Solve (not yet merged). Everything is machine-verified in Lean, not yet journal peer-reviewed, so the code and preprint are open for anyone to inspect and test.

## Going deeper (how the proof works)

### Exact results vs. August 2026 literature (`arXiv:2608.19869`)

Our counterexample channel `M6` has 3 inputs (`0, 1, 2`) and 3 outputs per receiver, with exact rational transition probabilities over denominator 300:

- Receiver 1 transition matrix `KY = [[100, 100, 100], [225, 12, 63], [15, 165, 120]] / 300`.
- Receiver 2 transition matrix `KZ = [[100, 100, 100], [15, 165, 120], [225, 12, 63]] / 300`, obtained from `KY` by swapping inputs 1 and 2.

On this channel, coding across two consecutive channel uses beats Marton's single-step bound by `3.431 x 10^-5` nats (natural-log information units per channel use). That gap is 12.13x wider than the `2.828 x 10^-6` nats gap reported by Huang, Liu, and Liu (`arXiv:2608.19869`). Because the separation margin is over twelve times larger and the two receivers are exact mirror images under the input swap, our global upper-bound certificate needs only 5,779 leaves across the support check and five symmetry orbits, an 818x reduction from the 4,729,704 boxes in `arXiv:2608.19869`.

### Step-by-step walkthrough

1. **Two-step blocking (`bcCapacityRegion_prod_half`):** We prove that pairing two consecutive uses of a discrete memoryless broadcast channel (a channel whose noise is independent from one step to the next) yields a valid rate pair in the channel's capacity region after dividing the two-step rates by two. Any explicit two-step Marton coding distribution therefore produces an achievable rate pair.
2. **Alphabet-size reduction (`|U| + |V| <= 4`):** Marton's single-step bound maximizes over arbitrary auxiliary random variables `U` and `V` representing the two receivers' private codebooks. Using a Fenchel-Eggleston / Caratheodory convexity argument on the 3-symbol input simplex, we show the single-step optimum is already attained with at most 4 combined auxiliary symbols, making the global upper-bound problem finite-dimensional.
3. **Symmetry and 5-orbit collapse:** Swapping inputs 1 and 2 swaps Receiver 1 and Receiver 2 while leaving the channel problem unchanged. We use this symmetry to collapse all candidate distributions onto one support region plus five symmetry orbits (`sup + orb0..orb4`), cutting out redundant regions before branching starts.
4. **Dual shaping bridge and exact rational interval math:** Rather than calling a floating-point optimizer, we build integer-scaled rational lower and upper bounds for `log` and `-x log x` directly inside Lean. A dual shaping inequality bounds Marton's single-step value across all 5,779 leaves, while eight exact integer sums certify the two-step witness strictly above that upper bound.
5. **Self-contained kernel theorem:** The final theorem `OMA.disproof` runs purely inside Lean's kernel under standard axioms only (`propext`, `Classical.choice`, `Quot.sound`), with no external solver or `native_decide` in the trust base, and does not depend on our earlier Half 1 (`R1.H1`) proof. Full verification from scratch takes 5.6 minutes.

## Links & How to Verify It Yourself

- **Upstream Left to Solve Disproof PR (open for review, not yet merged):** https://github.com/lefttosolve2/open-math-agents/pull/171042
- **Earlier Half 1 Achievability PR (merged):** https://github.com/lefttosolve2/open-math-agents/pull/118392
- **Open-Source Repo (preprint, explainer, and code):** https://github.com/Balllvin/no-more-guessing

This proof is machine-verified in Lean and has not gone through human journal peer review yet. Anyone can reproduce the check locally:

```bash
git clone https://github.com/lefttosolve2/open-math-agents.git
cd open-math-agents
gh pr checkout 171042
tools/oma.sh check
```
