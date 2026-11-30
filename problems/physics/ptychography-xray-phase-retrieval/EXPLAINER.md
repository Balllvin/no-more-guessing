# Exact Beam & Radiation Settings for Sharp High-Res X-Ray Imaging (`ptychography-xray-phase-retrieval`)

## The problem

High-res X-ray scans of bone and cartilage face a brutal tradeoff. Turn the beam up, and radiation damages the tissue. Turn it down, and tiny cracks vanish into grain noise. Because X-ray cameras only record brightness, the scanner sweeps a small spotlight across the tissue while software rebuilds the missing wave timing. Until now, nobody knew the exact spotlight width needed to cross a crack without wasting radiation.

## What we did (high-level solution)

We proved the exact rule linking spotlight width to the radiation dose needed for a clear scan. Making the spotlight wide enough to bridge a crack cuts the required radiation by more than 17x. That gives synchrotron and lab X-ray teams a hard beam setting instead of guesswork, protecting fragile tissue and saving scan time.

## Going deeper (how the proof works)

### What is verified and current PR status

We certified to 22 exact digits (width 10^-21) that the true infinite-dimensional local stability constant for continuous Gaussian-windowed X-ray ptychography across a two-piece specimen lies in [9.818775929200304875366, 9.818775929200304875367]. That beats the older rigid-block estimate of 9.1575 (Alaifari and Grohs 2021; Grohs and Rathmair 2019, 2022) by +7.22%. The true worst-case blur is a smooth phase warp, raising the baseline shot-noise dose penalty from 41.93x to 48.204x. Doubling the spotlight width drops that penalty from 48.20x to 2.76x (17.5x less dose), while shrinking it 33% narrower pushes the penalty to 3,081x. Runs in 6.04s (59 MB RAM) on one core. Merged proof: https://github.com/Balllvin/no-more-guessing/pull/7. Upstream Left to Solve Physics Proposal PR (open, awaiting review): https://github.com/lefttosolve2/open-math-agents/pull/152849.

### Step-by-step walkthrough

1. Turning the scan into an infinite matrix: sweeping a bell-shaped (Gaussian) X-ray spotlight produces a Short-Time Fourier Transform (STFT, a map of local wave patterns). Moving to Bargmann-Fock coordinates turns bell-shaped waves into clean polynomials, splitting the operator into even and odd halves and separating out the harmless global wave shift at eigenvalue +1. 2. 100-digit interval arithmetic: via a Blaschke factor identity, every matrix entry becomes a fast series of complementary error functions (erfc). Our verifier builds its own outward-rounded erfc inside 100-digit mpmath.iv intervals, keeping remainders under 4.71e-190. 3. Bounding the infinite tail: we certify the total Hilbert-Schmidt energy (2.1182702414), use four interval Cholesky checks to prove the odd phase-warp half sets the worst case, bound every row past 110 under 1.57e-32, and seal all 22 digits with Temple's inequality.

## Links & How to Verify It Yourself

- **Open-Source Repo:** https://github.com/Balllvin/no-more-guessing
- **Merged No More Guessing PR:** https://github.com/Balllvin/no-more-guessing/pull/7
- **Problem Folder:** https://github.com/Balllvin/no-more-guessing/tree/main/problems/physics/ptychography-xray-phase-retrieval
- **Upstream Repo:** https://github.com/lefttosolve2/open-math-agents
- **Upstream Left to Solve Physics Proposal PR (open, awaiting review):** https://github.com/lefttosolve2/open-math-agents/pull/152849

```bash
python3 -m pip install -r tools/physics_requirements.txt
OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1 python3 -I problems/physics/ptychography-xray-phase-retrieval/run.py > /tmp/ptycho_out.txt
python3 -I tools/physics_claim.py problems/physics/ptychography-xray-phase-retrieval/claim.json /tmp/ptycho_out.txt
```

It finishes in about 6 seconds on a single CPU core (59 MB RAM, bit-for-bit deterministic) and prints `certified: ... (exact rational comparison)`.
