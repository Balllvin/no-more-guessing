# Exact Clarity Ceiling for Knee MRI Antennas (16 Antennas Hit 99.8%) (`mri-layered-knee-uisnr`)

## The problem

When you get a knee MRI, the scanner wraps a sleeve of radio antennas around your leg to pick up the signal. Major MRI makers all landed on 15 to 18 antennas for standard hospital sleeves through years of prototypes. Yet factory tests still grade those sleeves on plain jugs of salty water with no bone inside. Nobody had proved where the laws of physics actually cap out for a real knee with bone, cartilage, and muscle together.

## What we did (high-level solution)

We proved the sharpest knee-cartilage picture physics allows inside a real layered knee. Upgrading from 1 antenna to 16 nearly doubles clarity, jumping from 51.5% to 99.8% of the physical limit. That leaves just 0.2% headroom for pricier 32- or 64-antenna sleeves on standard hospital scanners. It explains why the market stopped around 16 and gives engineers an open real-knee benchmark.

## Going deeper (how the proof works)

### What is verified and current PR status

We certified to 11+ exact digits (width 8e-12) the full-wave ultimate intrinsic signal-to-noise ratio (uISNR, the physical clarity ceiling) at the cartilage midpoint (r_0 = 32 mm) of a 3-layer knee on a standard 3 Tesla scanner (128 MHz): [2.596984093026, 2.596984093034]. Eight antennas already reach 92.9%, and 92.85% of the signal sits in co-rotating (m > 0) magnetic wave modes. We also proved that real bone flips from slightly helping clarity at 3 Tesla (+0.34%) to hurting it on ultra-strong 7 Tesla research scanners (-2.68%), helping explain why 7 Tesla knee sleeves jump to 28 antennas. Runs identically in 88.4s (318 MB RAM) on one core. Merged proof: https://github.com/Balllvin/no-more-guessing/pull/3. Upstream Left to Solve Physics Proposal PR (open, awaiting review): https://github.com/lefttosolve2/open-math-agents/pull/154031.

### Step-by-step walkthrough

1. Solving 3D electromagnetism across real layers: we solve Maxwell's equations exactly across the bone core, thin cartilage ring, and outer muscle sleeve for every cylindrical radio-wave mode. The tissue noise matrix matches exact closed-form Lommel integrals to better than 1e-14. 2. Trapping rounding errors: we evaluate 284 Gauss-Legendre integration nodes across wave modes |m| <= 40 in 38-digit outward-rounded interval arithmetic, so no rounding step can escape its bracket. 3. Ruling out hidden spikes and bounding the tail: we cover the integration strip with 10 Bernstein ellipses built from zero-libm complex Taylor models. Applying the Argument Principle gives winding number 0 on all 81 modes, proving zero poles hide nearby. A rotated-Hankel contour bound then certifies the infinite tail of higher modes under 1.573e-11.

## Links & How to Verify It Yourself

- **Open-Source Repo:** https://github.com/Balllvin/no-more-guessing
- **Merged No More Guessing PR:** https://github.com/Balllvin/no-more-guessing/pull/3
- **Problem Folder:** https://github.com/Balllvin/no-more-guessing/tree/main/problems/physics/mri-layered-knee-uisnr
- **Upstream Repo:** https://github.com/lefttosolve2/open-math-agents
- **Upstream Left to Solve Physics Proposal PR (open, awaiting review):** https://github.com/lefttosolve2/open-math-agents/pull/154031

```bash
python3 -m pip install -r tools/physics_requirements.txt
OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1 python3 -I problems/physics/mri-layered-knee-uisnr/run.py > /tmp/knee_uisnr_out.txt
python3 -I tools/physics_claim.py problems/physics/mri-layered-knee-uisnr/claim.json /tmp/knee_uisnr_out.txt
```

It finishes in about 90 seconds on a single CPU core (318 MB RAM, bit-for-bit deterministic) and prints `certified: ... (exact rational comparison)`.
