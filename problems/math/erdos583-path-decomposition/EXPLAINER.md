# Tracing Any Blueprint With Minimal Pen Lifts (Erdos #583) (`erdos583-path-decomposition`)

## The problem

Every time a laser cutter or CNC mill lifts its head to start a new stroke, it wastes cycle time and leaves plunge marks. In 1966, Paul Erdos and Tibor Gallai guessed any connected blueprint can be traced in at most half as many strokes as dots. Sixty years later, the full rule is still open. Worse, formal reductions stalled at bottleneck joints where strokes from two halves of a blueprint fail to line up.

## What we did (high-level solution)

We built an 8,603-line Lean 4 proof that completely solves bottleneck-joint gluing, backed by 28 million C++ and SAT blueprint checks with zero counterexamples. Sturdy 2-connected lobes now stitch together cleanly across arbitrary bridge dots. That clears away every reducible blueprint so researchers can focus purely on the hardest blocks.

## Going deeper (how the proof works)

### What is verified and current PR status

We tested over 28 million connected graphs and 129 million block profiles in custom C++ and SAT solvers (700k graphs/sec) with zero exceptions. We then verified 8,603 lines of zero-sorry Lean 4 (step Erdos583.erdos_583.R2). It proves full block-cut tree closure, Lovasz's 1968 all-odd theorem plus 1- and 2-even blocks, all trees, all cacti, blocks up to 4 vertices, and odd-order series contractions. Only 2-connected blocks remain, split into Delta <= 5 (H1) and Delta >= 6 (H2). Merged proof: https://github.com/Balllvin/no-more-guessing/pull/15. Upstream Left to Solve PR (passed CI in 2m 51s, awaiting merge): https://github.com/lefttosolve2/open-math-agents/pull/134240.

### Step-by-step walkthrough

1. Solving bottleneck-joint gluing: when two lobes meet at one cut vertex, tracing each lobe separately can leave mismatched stroke endpoints. We formalize a demand-matching invariant (PTree) across the block-cut tree tracking exact endpoint budgets at every cut vertex, proving valid covers of 2-connected lobes always stitch together cleanly. 2. Pivot-chain engine: from-scratch path concatenation, splitting, cycle opening, and edge switching prove Lovasz's 1968 all-odd theorem plus both 1-even and 2-even junction extensions. 3. Isolating irreducible blocks: we clear odd-order degree-2 contractions, base cases up to 4 dots, trees, and cacti. Any hypothetical counterexample must now be a sturdy 2-connected block on >= 5 dots with >= 3 even junctions, split into H1 (Delta <= 5) and H2 (Delta >= 6).

## Tier 1 Update: Full `Δ <= 5` (`Bonamy-Perrett 2019` & `R2.H1`) Now 100% Kernel-Verified

Beyond `R2` (PR #134240, green CI awaiting merge), all of Tier 1 (`Δ <= 5`) is now kernel-verified in Lean 4 with zero `sorry`, zero warnings, and strictly `[propext, Classical.choice, Quot.sound]`: both unconditional Bonamy-Perrett (2019) (`erdos_583_of_max_deg_le_five`) and the exact child goal `R2.H1` (`exact_H1_guard`), formally reducing all of Erdos #583 solely to `H2` (`Δ >= 6`). See [`TIER1_R2_H1_SUMMARY.md`](TIER1_R2_H1_SUMMARY.md) for the audited theorem inventory.

## Links & How to Verify It Yourself

- **Open-Source Repo:** https://github.com/Balllvin/no-more-guessing
- **Merged No More Guessing PR:** https://github.com/Balllvin/no-more-guessing/pull/15
- **Problem Folder:** https://github.com/Balllvin/no-more-guessing/tree/main/problems/math/erdos583-path-decomposition
- **Upstream Repo:** https://github.com/lefttosolve2/open-math-agents
- **Upstream Left to Solve PR (open, awaiting merge):** https://github.com/lefttosolve2/open-math-agents/pull/134240

```bash
git clone https://github.com/lefttosolve2/open-math-agents.git
cd open-math-agents
gh pr checkout 134240
lake build
```

You can also inspect the self-contained Lean 4 proof directly in `Balllvin/no-more-guessing` at `problems/math/erdos583-path-decomposition/proof.lean`.
