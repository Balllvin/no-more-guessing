# Why Crisp Lookup Tables Always Beat Fuzzy Compression (`form-21145-hard-clusters`)

## The problem

Hearing aids, earbuds, and on-device AI apps compress signals into a few buckets so tiny batteries last all day. Engineers wondered if fuzzy compression, which splits inputs randomly across overlapping buckets, saves more meaning than a crisp lookup table. Two open problems from 2016 left that unanswered for cosine angle similarity in AI search and straight-line distance in audio sensors. Firmware teams did not know if simple lookup tables were quietly losing quality.

## What we did (high-level solution)

We proved one unifying theorem in Lean 4 that settles both 2016 open problems at once. For cosine similarity and straight-line distance alike, fuzzy mixing never saves even a fraction of a bit over crisp buckets. Chip engineers can skip power-hungry random mixing code and stick with fast crisp lookup tables, knowing zero information is lost.

## Going deeper (how the proof works)

### What is verified and current PR status

We proved a unifying Positive Semidefinite (PSD) Master Theorem in Lean 4: for any symmetric, entrywise-nonnegative, PSD joint probability matrix P, deterministic hard clusters always maximize pairwise mutual information I(W^T P W). That solves Geiger and Amjad's 2016 Section 6.4 (cosine/Gramian similarity) and Section 6.3 (Euclidean Boltzmann kernels exp(-sigma*||x - y||_2)) together. We also verified an exact 3x2 integer counterexample (2^120 < 5^5 * 7^14 * 17^17 < 3^54 * 5^15) proving that dropping symmetry lets asymmetric co-clustering beat symmetric buckets. All 2,143 lines and 139 declarations compile in Lean 4.36.0 with zero sorry. Merged proof: https://github.com/Balllvin/no-more-guessing/pull/11. Upstream Unsolved Science PR (3/3 checks green, awaiting merge): https://github.com/Okidoki9903/unsolved-science/pull/1882.

### Step-by-step walkthrough

1. Positive semidefinite geometry: a similarity table P is PSD whenever its entries behave like genuine dot products (v^T P v >= 0 for every vector v). Both cosine similarity and Euclidean distance kernels satisfy this. 2. Bowl-shaped convexity: Theorem 1 proves that sliding a fuzzy weight linearly between two clusters bends mutual information upward like a bowl, so the peak always sits at crisp 0-or-1 corners. We add tiny smoothing so logarithms stay differentiable, collapse M clusters to 2 via Titu's Lemma, apply log(r) >= 2(r - 1)/(r + 1), and finish by completing the square. 3. Closing both applications: Theorem 2 uses strong induction on fuzzy entries to snap every weight to 0 or 1 without compactness or Fourier inversion. Corollary A gives cosine similarity immediately, while Corollary B proves Euclidean Boltzmann kernels are PSD using a Gaussian series factorization and Glasser's integral identity inside Mathlib.

## Links & How to Verify It Yourself

- **Open-Source Repo:** https://github.com/Balllvin/no-more-guessing
- **Merged No More Guessing PR:** https://github.com/Balllvin/no-more-guessing/pull/11
- **Problem Folder:** https://github.com/Balllvin/no-more-guessing/tree/main/problems/computer-science/form-21145-hard-clusters
- **Upstream Repo:** https://github.com/Okidoki9903/unsolved-science
- **Upstream Unsolved Science PR (open, awaiting merge):** https://github.com/Okidoki9903/unsolved-science/pull/1882

```bash
git clone https://github.com/Okidoki9903/unsolved-science.git
cd unsolved-science
git fetch origin pull/1882/head:pr-1882
git checkout pr-1882
lake build
```

You can also inspect the self-contained Lean 4 proof directly in `Balllvin/no-more-guessing` at `problems/computer-science/form-21145-hard-clusters/proof.lean`.
