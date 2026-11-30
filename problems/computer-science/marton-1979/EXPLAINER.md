# Machine-Checking How One Antenna Sends Two Private Signals at Once (`marton-1979`)

## The problem

In a packed airport or stadium, dozens of phones share one Wi-Fi router or 5G antenna. That antenna broadcasts one combined radio wave at a time, and taking turns makes every stream crawl. In 1979, Katalin Marton invented a codeword-binning trick that sends two private messages at the exact same instant faster than taking turns. Even 47 years later, nobody had ever machine-checked her proof because paper versions skip hundreds of finite-size counting steps.

## What we did (high-level solution)

We built the first complete, machine-checked Lean 4 proof of Marton's 1979 broadcast-channel theorem across 5,395 lines with zero skipped steps. The ultimate speed limit for general two-user broadcast channels still stays open worldwide. Turning its 1979 foundation into verified code gives wireless theorists and AI provers a bug-free base to build on.

## Going deeper (how the proof works)

### What is verified and current PR status

We formalized Katalin Marton's 1979 broadcast-channel coding theorem from scratch in Lean 4 (5,395 lines, zero sorry, standard axioms only), proving every rate pair in Marton's inner region is achievable on every discrete memoryless 2-receiver broadcast channel (OMA.R_itp_broadcast_channel_R1.H1). Merged proof: https://github.com/Balllvin/no-more-guessing/pull/10. Upstream Left to Solve PR (passed Lean 4 CI in 3 minutes, awaiting merge): https://github.com/lefttosolve2/open-math-agents/pull/118392.

### Step-by-step walkthrough

1. Finite information theory from scratch: we define finite distributions, noisy channels, Shannon entropy, and mutual information through exact finite counting instead of heavy measure theory. 2. Constant-composition binning: every candidate codeword uses exact target letter frequencies, avoiding messy empirical rounding errors. 3. Covering and packing lemmas: explicit finite counting and a variance bound prove the covering lemma, guaranteeing a jointly matching pair whenever codeword buckets beat I(U; V). The packing lemma then proves each receiver decodes with vanishing error when R_1 <= I(U; Y_1) and R_2 <= I(V; Y_2). 4. Rate closure: a final closure step reaches every boundary point of R_1 + R_2 <= I(U; Y_1) + I(V; Y_2) - I(U; V).

## Links & How to Verify It Yourself

- **Open-Source Repo:** https://github.com/Balllvin/no-more-guessing
- **Merged No More Guessing PR:** https://github.com/Balllvin/no-more-guessing/pull/10
- **Problem Folder:** https://github.com/Balllvin/no-more-guessing/tree/main/problems/computer-science/marton-1979
- **Upstream Repo:** https://github.com/lefttosolve2/open-math-agents
- **Upstream Left to Solve PR (open, awaiting merge):** https://github.com/lefttosolve2/open-math-agents/pull/118392

```bash
git clone https://github.com/lefttosolve2/open-math-agents.git
cd open-math-agents
gh pr checkout 118392
lake build
```

You can also inspect the complete self-contained Lean 4 proof directly in `Balllvin/no-more-guessing` at `problems/computer-science/marton-1979/proof.lean`.
