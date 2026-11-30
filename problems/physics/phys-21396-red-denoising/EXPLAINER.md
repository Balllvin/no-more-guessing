# Exact Safety Rule for AI Image-Cleanup Loops in Fast MRI & Low-Dose CT (`phys-21396-red-denoising`)

## The problem

To make MRIs faster and cut X-ray dose on CTs, hospital scanners collect fewer measurements and run photo-cleaning AI in a repeated loop. If that feedback loop goes unstable, it can blur a real ligament tear or invent fake lines. Older safety proofs relied on an idealized math rule that real neural networks break, forcing engineers to over-smooth scans out of caution.

## What we did (high-level solution)

We removed that unrealistic assumption in Lean 4 and proved the exact safety line for repeated AI cleanup loops. Keep denoiser error times scanner sensitivity strictly below 1, and the loop is guaranteed to settle cleanly. MRI and CT software teams now have a realistic, machine-checked boundary for tuning real neural networks without blurring injuries.

## Going deeper (how the proof works)

### What is verified and current PR status

We resolved all three open questions from Traonmilin and Aujol (arXiv:2603.01957, March 2026) in infinite-dimensional Hilbert spaces, checked in Lean 4.36.0 (1,790 lines, 152 declarations, zero sorry). First, Modified Regularization by Denoising (RED) converges linearly with zero orthogonality assumption. Second, Classical RED converges under the exact cutoff delta*beta < 1, with explicit 1D and 2D counterexamples at delta*beta = 1. Third, our Null-Space Conditioning Theorem shows under-sampled scans only need delta_ker*beta < 1 along missing directions, backed by a 3D-to-2D example where projected gradient descent diverges for every step size while RED converges. Merged proof: https://github.com/Balllvin/no-more-guessing/pull/4. Upstream Unsolved Science PR (3/3 checks green, awaiting merge): https://github.com/Okidoki9903/unsolved-science/pull/1880.

### Step-by-step walkthrough

1. Continuous Hilbert spaces: every theorem holds in an abstract real Hilbert space rather than a fixed pixel grid. 2. Removing the perpendicular-error rule: for Modified RED, each step rewrites as a weighted blend of current error and its projection onto clean images, proving fixed-rate shrinkage with zero orthogonality requirement. 3. Exact Classical RED cutoff (delta*beta < 1): unrolling powers of one contraction operator Q = (1 - lambda)I - mu*A*A gives a 3-line telescoping inequality. That proves convergence whenever denoiser error delta times scanner sensitivity beta stays below 1, while explicit 1D and 2D counterexamples at delta*beta = 1 prove crossing 1 breaks convergence. 4. Fast under-sampled scans: splitting image space into measured and missing directions (ker A) via Reid's operator inequality shows only denoiser accuracy along unmeasured directions governs stability.

## Links & How to Verify It Yourself

- **Open-Source Repo:** https://github.com/Balllvin/no-more-guessing
- **Merged No More Guessing PR:** https://github.com/Balllvin/no-more-guessing/pull/4
- **Problem Folder:** https://github.com/Balllvin/no-more-guessing/tree/main/problems/physics/phys-21396-red-denoising
- **Upstream Repo:** https://github.com/Okidoki9903/unsolved-science
- **Upstream Unsolved Science PR (open, awaiting merge):** https://github.com/Okidoki9903/unsolved-science/pull/1880

```bash
git clone https://github.com/Okidoki9903/unsolved-science.git
cd unsolved-science
git fetch origin pull/1880/head:pr-1880
git checkout pr-1880
lake build
```

You can also inspect the exact self-contained Lean 4 proof directly in `Balllvin/no-more-guessing` at `problems/physics/phys-21396-red-denoising/proof.lean`.
