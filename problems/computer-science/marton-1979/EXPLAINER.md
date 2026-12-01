# Machine-Checking How One Antenna Sends Two Private Signals at Once (`marton-1979`)

## The problem

When two phones on opposite sides of a room connect to the same Wi-Fi router or 5G tower, the antenna broadcasts one physical radio wave in every direction at once. Taking turns cuts each phone's airtime in half. In 1979, Katalin Marton invented a codeword-binning scheme that sends two private messages in the same radio wave at the exact same instant, faster than taking turns. For 47 years, paper proofs skipped finite-size counting steps and nobody had formally verified her inner bound in software.

## What we did (high-level solution)

The open two-user broadcast capacity problem (`itp-broadcast-channel`) splits cleanly into two halves:
- **Half 1 (Achievability, `R1.H1`):** Proving every speed pair inside Marton's inner region is guaranteed achievable. **We proved Half 1 completely in Lean 4 from scratch, and it is merged upstream on Left to Solve as PR `#118392` (`2026-12-01 00:37 UTC`).**
- **Half 2 (Converse, `R1.H2`):** Deciding whether any cleverer coding scheme can beat Marton's inner bound. We are actively working on Half 2 now.

This formalization has not yet undergone human journal peer review; everything is open source for inspection, re-verification, and feedback.

## Going deeper (how the proof works)

### What is verified and current PR status

We formalized Katalin Marton's 1979 broadcast-channel coding theorem from scratch in Lean 4 (standard axioms `[propext, Classical.choice, Quot.sound]` only), proving every rate pair in Marton's inner region is achievable on every discrete memoryless 2-receiver broadcast channel (`OMA.R_itp_broadcast_channel_R1.H1`).
- **No More Guessing PR:** https://github.com/Balllvin/no-more-guessing/pull/10
- **Upstream Left to Solve PR (MERGED `2026-12-01 00:37 UTC`):** https://github.com/lefttosolve2/open-math-agents/pull/118392

### Step-by-step walkthrough

1. **Finite information theory from scratch:** Defines finite distributions, noisy channels, Shannon entropy, and mutual information through exact finite counting instead of heavy measure theory.
2. **Constant-composition binning:** Every candidate codeword uses exact target letter frequencies, avoiding empirical rounding drift.
3. **Covering and packing lemmas:** Explicit finite counting and a variance bound prove the covering lemma (guaranteeing a compatible pair whenever codeword buckets beat mutual information `I(U; V)`), and the packing lemma proves each receiver decodes with vanishing error when `R_1 <= I(U; Y_1)` and `R_2 <= I(V; Y_2)`.
4. **Rate-region closure:** A final closure step reaches every boundary point of `R_1 + R_2 <= I(U; Y_1) + I(V; Y_2) - I(U; V)`.

## Links & How to Verify It Yourself

- **Open-Source Repo:** https://github.com/Balllvin/no-more-guessing
- **Merged No More Guessing PR:** https://github.com/Balllvin/no-more-guessing/pull/10
- **Problem Folder:** https://github.com/Balllvin/no-more-guessing/tree/main/problems/computer-science/marton-1979
- **Upstream Repo:** https://github.com/lefttosolve2/open-math-agents
- **Upstream Left to Solve PR (MERGED):** https://github.com/lefttosolve2/open-math-agents/pull/118392

```bash
git clone https://github.com/lefttosolve2/open-math-agents.git
cd open-math-agents
lake build
```

You can also inspect the complete self-contained Lean 4 proof directly in `Balllvin/no-more-guessing` at `problems/computer-science/marton-1979/proof.lean`.
