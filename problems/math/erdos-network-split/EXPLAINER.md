# Narrowing a 50-Year Rule for Splitting Circuit Boards & Radio Links (`erdos-network-split`)

## The problem

When engineers lay out a two-layer circuit board or split wireless links across two channels, every crossing conflict forces you to snip a wire. Fifty years ago, Paul Erdos guessed a clean limit for networks with no 3-way conflict triangles. Snipping at most 4% of possible node pairs should always split them into two layers. The middle density range stays open, and formal provers lacked exact finite-size proofs sealing off the outer regimes.

## What we did (high-level solution)

We proved five exact finite-size theorems in Lean 4, lifting the proved sparse network cutoff from 8.0% up to 8.6%. Clearing every dense, sparse, and low-connection boundary leaves zero big-N fudge factors. That traps the 50-year open problem inside two narrow middle windows (8.6% to 20%), giving researchers a sharp target.

## Going deeper (how the proof works)

### What is verified and current PR status

We verified 641 lines of zero-sorry Lean 4 (standard axioms only) proving five exact finite-size theorems: Mantel's theorem, the 1974 Andrasfai-Erdos-Sos theorem, every dense network above 20% edge density, a sharpened sparse cutoff up to 8.6% (43*n^2/500, up from 8.0%), and an exact low-degree peeling induction. That traps the open conjecture inside two narrow middle bands: H1 (8.6% to 13%) and H2 (13% to 20%). Merged proof: https://github.com/Balllvin/no-more-guessing/pull/16. Upstream Left to Solve PR (checked green, awaiting merge): https://github.com/lefttosolve2/open-math-agents/pull/121643.

### Step-by-step walkthrough

1. Large conflict-free groups and dense hubs: we prove Mantel's theorem from scratch (triangle-free networks have at most n^2 / 4 links), clearing any network with an independent set of size >= 3n/5, plus the 1974 Andrasfai-Erdos-Sos theorem (minimum degree > 2n/5 already splits with zero snipped links). 2. Dense networks (>= 20%): placing one node's neighbors N(v) on Layer 1 and all other nodes on Layer 2, then averaging over v via Cauchy-Schwarz, guarantees at most n^2 / 25 cut links. 3. Sparse boost to 8.6% and node peeling: counting 4-step closed walks via tr(A^4) lifts the sparse threshold from 8.0% to 43*n^2 / 500 (8.6%), while strong induction peels off any node with degree <= (4n - 2)/25.

## Links & How to Verify It Yourself

- **Open-Source Repo:** https://github.com/Balllvin/no-more-guessing
- **Merged No More Guessing PR:** https://github.com/Balllvin/no-more-guessing/pull/16
- **Problem Folder:** https://github.com/Balllvin/no-more-guessing/tree/main/problems/math/erdos-network-split
- **Upstream Repo:** https://github.com/lefttosolve2/open-math-agents
- **Upstream Left to Solve PR (open, awaiting merge):** https://github.com/lefttosolve2/open-math-agents/pull/121643

```bash
git clone https://github.com/lefttosolve2/open-math-agents.git
cd open-math-agents
gh pr checkout 121643
lake build
```

You can also inspect the self-contained Lean 4 proof directly in `Balllvin/no-more-guessing` at `problems/math/erdos-network-split/proof.lean`.
