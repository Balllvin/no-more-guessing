# No More Guessing

25 verified proofs and computational physics bounds across medical imaging, knee cartilage mechanics, mathematics, computer science, and economics.

Every proof and bound in this repository passed computer verification: either a Lean 4 check (zero `sorry`, standard axioms only), outward-rounded interval arithmetic and exact integer/rational certification in Python, or a reproducible single-core simulation. None of these results have gone through human journal peer review yet. Everything is open source, one pull request per problem, so any mathematician, physicist, engineer, or reviewer can inspect the code, re-run the checks, and give feedback.

## Upstream Repositories

Every problem here was submitted upstream to one (or both) of these open problem repositories, where review is ongoing:

- **Left to Solve (`lefttosolve2/open-math-agents`):** https://github.com/lefttosolve2/open-math-agents (problem site: https://lefttosolve.com)
- **Unsolved Science (`Okidoki9903/unsolved-science`):** https://github.com/Okidoki9903/unsolved-science

For market comparisons of commercial MRI, CT, and knee-cartilage products against the 8 medical imaging and biomechanics proofs, see [docs/medical-imaging-market-research.md](docs/medical-imaging-market-research.md).

---

## All 25 Problems

### 1. Medical Imaging & Knee Cartilage (8)

| PR | Problem | Plain-English Result & Verification | Files | Upstream PR | Status |
| --- | --- | --- | --- | --- | --- |
| [#2](https://github.com/Balllvin/no-more-guessing/pull/2) | **4x Faster MRI Speed & Detail Limit** | Certifies the 60-digit compressed-sensing MRI detail limit (`0.086408...`) and proves keeping complex signal phase buys +29.26% more detail (exact `Fraction`, 0.075s). | [Folder](problems/physics/compressed-sensing-mri-stability) / [EXPLAINER.md](problems/physics/compressed-sensing-mri-stability/EXPLAINER.md) | [Left to Solve #152509](https://github.com/lefttosolve2/open-math-agents/pull/152509) | Open upstream PR |
| [#3](https://github.com/Balllvin/no-more-guessing/pull/3) | **3-Layer Knee MRI Antenna Clarity Ceiling** | Certifies the 11-digit physical clarity ceiling for a real bone-cartilage-muscle knee at 3 Tesla: 16 antennas hit 99.8% vs 51.5% for 1 antenna (full-wave Maxwell, 88.4s). | [Folder](problems/physics/mri-layered-knee-uisnr) / [EXPLAINER.md](problems/physics/mri-layered-knee-uisnr/EXPLAINER.md) | [Left to Solve #154031](https://github.com/lefttosolve2/open-math-agents/pull/154031) | Open upstream PR |
| [#4](https://github.com/Balllvin/no-more-guessing/pull/4) | **RED Denoising for Faster MRI & Low-Dose CT** | Proves when iterative image-cleanup loops stay safe instead of blurring tears or inventing edges (Lean 4, 1,790 lines, 152 decls, 0 `sorry`). | [Folder](problems/physics/phys-21396-red-denoising) / [EXPLAINER.md](problems/physics/phys-21396-red-denoising/EXPLAINER.md) | [Unsolved Science #1880](https://github.com/Okidoki9903/unsolved-science/pull/1880) | Open upstream PR (CI green) |
| [#5](https://github.com/Balllvin/no-more-guessing/pull/5) | **3D Diffusion MRI Cell-Tracking Limit (Bloch-Torrey)** | Certifies the 3D gradient cutoff `R_c in [5.62262233, 5.62262245]` where water-motion fitting breaks down in cartilage and brain tissue (17.9s). | [Folder](problems/physics/bloch-torrey-mri-branch-point) / [EXPLAINER.md](problems/physics/bloch-torrey-mri-branch-point/EXPLAINER.md) | [Left to Solve #152446](https://github.com/lefttosolve2/open-math-agents/pull/152446) | Open upstream PR |
| [#6](https://github.com/Balllvin/no-more-guessing/pull/6) | **Limited-Angle X-Ray CT Stability** | Certifies to 50 digits the 17.50x error jump and optimal smoothing knob (`alpha*`) when a surgical C-arm CT misses a 60-degree wedge (0.103s). | [Folder](problems/physics/limited-angle-xray-ct-stability) / [EXPLAINER.md](problems/physics/limited-angle-xray-ct-stability/EXPLAINER.md) | [Left to Solve #152485](https://github.com/lefttosolve2/open-math-agents/pull/152485) | Open upstream PR |
| [#7](https://github.com/Balllvin/no-more-guessing/pull/7) | **High-Res X-Ray Ptychography Dose Law** | Certifies to 22 digits that bridging a crack with a wider overlapping X-ray beam cuts needed radiation dose by 17.5x and proves a +7.22% smooth phase-warp drift (6.04s). | [Folder](problems/physics/ptychography-xray-phase-retrieval) / [EXPLAINER.md](problems/physics/ptychography-xray-phase-retrieval/EXPLAINER.md) | [Left to Solve #152849](https://github.com/lefttosolve2/open-math-agents/pull/152849) | Open upstream PR |
| [#8](https://github.com/Balllvin/no-more-guessing/pull/8) | **Knee Cartilage Water-Trapping Compression** | Certifies to 50 digits how squeezed knee cartilage traps fluid (`S(1) = 0.831942...`), proving a 26.271% compaction drop over linear models (31.7s). | [Folder](problems/physics/biphasic-cartilage-nonlinear-consolidation) / [EXPLAINER.md](problems/physics/biphasic-cartilage-nonlinear-consolidation/EXPLAINER.md) | [Left to Solve #152464](https://github.com/lefttosolve2/open-math-agents/pull/152464) | Open upstream PR |
| [#9](https://github.com/Balllvin/no-more-guessing/pull/9) | **Soft Knee Cartilage Joint-Fluid Lift** | Certifies to 21 digits the global maximum lift (`L_max = 0.518866...`), showing flexing cartilage widens the fluid gap by +52.4% and cuts peak stress by -35.8% (148s). | [Folder](problems/physics/cartilage-soft-lubrication-lift) / [EXPLAINER.md](problems/physics/cartilage-soft-lubrication-lift/EXPLAINER.md) | [Left to Solve #156623](https://github.com/lefttosolve2/open-math-agents/pull/156623) | Open upstream PR |

### 2. Math, Computer Science, Economics & Physics (17)

| PR | Problem | Plain-English Result & Verification | Files | Upstream PR | Status |
| --- | --- | --- | --- | --- | --- |
| [#10](https://github.com/Balllvin/no-more-guessing/pull/10) | **Marton 1979 Broadcast Channel** | Proves Half 1 (achievability) of the wireless coding theorem letting one 5G or Wi-Fi tower send two private streams at once (Lean 4; actively working on Half 2). | [Folder](problems/computer-science/marton-1979) / [EXPLAINER.md](problems/computer-science/marton-1979/EXPLAINER.md) | [Left to Solve #118392](https://github.com/lefttosolve2/open-math-agents/pull/118392) | **Merged upstream** (`2026-12-01`) |
| [#11](https://github.com/Balllvin/no-more-guessing/pull/11) | **FORM-21145: Hard vs Fuzzy Clustering** | Proves fast deterministic lookup tables in wearables and on-device AI keep 100% of mutual information, closing both 2016 open problems (Lean 4, 2,143 lines, 139 decls). | [Folder](problems/computer-science/form-21145-hard-clusters) / [EXPLAINER.md](problems/computer-science/form-21145-hard-clusters/EXPLAINER.md) | [Unsolved Science #1882](https://github.com/Okidoki9903/unsolved-science/pull/1882) | Open upstream PR (CI green) |
| [#12](https://github.com/Balllvin/no-more-guessing/pull/12) | **Shannon 1956 Zero-Error Ring Channels** | Maps the hard reliability limit for mistake-proof links across all odd rings `>= 9` to infinity (Lean 4, 878 lines, 0 `sorry`). | [Folder](problems/computer-science/shannon-zero-error) / [EXPLAINER.md](problems/computer-science/shannon-zero-error/EXPLAINER.md) | [Left to Solve #124392](https://github.com/lefttosolve2/open-math-agents/pull/124392) | Open upstream PR (CI green) |
| [#13](https://github.com/Balllvin/no-more-guessing/pull/13) | **FAIR-10028: Universal Ordinal MMS Fairness** | Gives groups splitting indivisible items without cash a strictly fairer worst-case guarantee for all `n >= 7`, `3 ∤ n` (Lean 4, 1,652 lines, 195 decls). | [Folder](problems/economics/fair-10028-ordinal-mms) / [EXPLAINER.md](problems/economics/fair-10028-ordinal-mms/EXPLAINER.md) | [Unsolved Science #1969](https://github.com/Okidoki9903/unsolved-science/pull/1969) | Open upstream PR (CI green) |
| [#14](https://github.com/Balllvin/no-more-guessing/pull/14) | **MATH-10136: Rado 1928 Square Covering (`3/25 = 12%`)** | Beats an 18-year `11.79%` record for non-overlapping square placement on maps and dashboards using pairwise rules only (Lean 4, 2,424 / 2,574 lines). | [Folder](problems/math/math-10136-rado-325) / [EXPLAINER.md](problems/math/math-10136-rado-325/EXPLAINER.md) | [Unsolved Science #1940](https://github.com/Okidoki9903/unsolved-science/pull/1940) & [Left to Solve #148069](https://github.com/lefttosolve2/open-math-agents/pull/148069) | Open upstream PRs (CI green) |
| [#15](https://github.com/Balllvin/no-more-guessing/pull/15) / [#29](https://github.com/Balllvin/no-more-guessing/pull/29) | **Erdos #583: Path Decomposition** | Formally reduces Gallai's 1966 conjecture to 2-connected blocks with `|V| >= 10, Delta >= 6, |V_E| >= 5`, closing all `Delta <= 5`, all `|V| <= 9`, all `|V_E| <= 4`, `154/156` of `|V_E| = 6`, and `Delta = 6` hub families (Lean 4, 192 files, 238,513 lines, 0 `sorry`; actively working on full conjecture). | [Folder](problems/math/erdos583-path-decomposition) / [EXPLAINER.md](problems/math/erdos583-path-decomposition/EXPLAINER.md) | [Left to Solve #134240](https://github.com/lefttosolve2/open-math-agents/pull/134240) | Open upstream PR (CI green) |
| [#16](https://github.com/Balllvin/no-more-guessing/pull/16) | **Erdos Two-Layer Network Split** | Proves 5 exact finite-size bounds on wire or radio links lost when splitting circuits into two layers (Lean 4, 1,490 lines, 0 `sorry`). | [Folder](problems/math/erdos-network-split) / [EXPLAINER.md](problems/math/erdos-network-split/EXPLAINER.md) | [Left to Solve #121643](https://github.com/lefttosolve2/open-math-agents/pull/121643) | Open upstream PR (CI green) |
| [#17](https://github.com/Balllvin/no-more-guessing/pull/17) | **Reed 1996 One-Third Router Coverage** | Verifies path-cover and triple-cycle merging toward the `1/3` monitor ceiling on resilient 3-link grids (Lean 4, 719 lines, 0 `sorry`). | [Folder](problems/math/cubic-network-coverage) / [EXPLAINER.md](problems/math/cubic-network-coverage/EXPLAINER.md) | [Left to Solve #124412](https://github.com/lefttosolve2/open-math-agents/pull/124412) | Open upstream PR (CI green) |
| [#18](https://github.com/Balllvin/no-more-guessing/pull/18) | **Erdos #559: Sparse Fault-Tolerant Networks** | Formalizes 2-color Sparse Regularity and 3-color Ramsey machinery for networks surviving half-outage cuts (Lean 4, 3,732 lines, 0 `sorry`). | [Folder](problems/math/erdos559-sparse-networks) / [EXPLAINER.md](problems/math/erdos559-sparse-networks/EXPLAINER.md) | [Left to Solve #124814](https://github.com/lefttosolve2/open-math-agents/pull/124814) | Open upstream PR (CI green) |
| [#19](https://github.com/Balllvin/no-more-guessing/pull/19) | **Erdos #827: Collision-Free Sensor Geometry** | Catches a published 37-point geometry gap and sharpens duplicate-pair bounds past `4,972` (Lean 4, 2,559 lines, 0 `sorry`). | [Folder](problems/math/erdos827-sensor-geometry) / [EXPLAINER.md](problems/math/erdos827-sensor-geometry/EXPLAINER.md) | [Left to Solve #126165](https://github.com/lefttosolve2/open-math-agents/pull/126165) | Open upstream PR (CI green) |
| [#20](https://github.com/Balllvin/no-more-guessing/pull/20) | **Behzad Degree-5 Total Coloring** | Verifies Brooks's 5-coloring theorem and regularization for scheduling 5-link clusters in 7 time slots (Lean 4, 1,435 lines, 0 `sorry`). | [Folder](problems/math/behzad-total-coloring-d5) / [EXPLAINER.md](problems/math/behzad-total-coloring-d5/EXPLAINER.md) | [Left to Solve #127301](https://github.com/lefttosolve2/open-math-agents/pull/127301) | Open upstream PR (CI green) |
| [#21](https://github.com/Balllvin/no-more-guessing/pull/21) | **Hoang-Reed Directed Feedback Loops** | Isolates circular deadlocks in one-way traffic and clearing networks (Lean 4, 492 lines + 200M+ C++ checks). | [Folder](problems/math/hoang-reed-directed-cycles) / [EXPLAINER.md](problems/math/hoang-reed-directed-cycles/EXPLAINER.md) | [Left to Solve #128822](https://github.com/lefttosolve2/open-math-agents/pull/128822) | Open upstream PR (CI green) |
| [#22](https://github.com/Balllvin/no-more-guessing/pull/22) | **Fiamcik 1978 Acyclic Edge Coloring** | Proves 5 wavelengths prevent local clashes and 2-channel echo loops on any subcubic network (Lean 4, 1,427 lines, 0 `sorry`). | [Folder](problems/math/acyclic-edge-coloring) / [EXPLAINER.md](problems/math/acyclic-edge-coloring/EXPLAINER.md) | [Left to Solve #129276](https://github.com/lefttosolve2/open-math-agents/pull/129276) | Open upstream PR (CI green) |
| [#23](https://github.com/Balllvin/no-more-guessing/pull/23) | **3D Cubic Lattice Dimer Constant** | Certifies 3D molecular packing entropy in `[0.4466724497, 0.4520097346]`, beating both prior records (90.2s on 1 core). | [Folder](problems/physics/cubic-lattice-dimer-constant) / [EXPLAINER.md](problems/physics/cubic-lattice-dimer-constant/EXPLAINER.md) | [Left to Solve #145875](https://github.com/lefttosolve2/open-math-agents/pull/145875) | Open upstream PR |
| [#24](https://github.com/Balllvin/no-more-guessing/pull/24) | **IBM Quantum LDPC Memory Threshold** | Measures an honest circuit-level threshold `p_th = 0.007074 +/- 0.000105` for bivariate bicycle quantum memory (12,672 shots, 270.8s, 1 core). | [Folder](problems/physics/bb-code-circuit-threshold) / [EXPLAINER.md](problems/physics/bb-code-circuit-threshold/EXPLAINER.md) | [Left to Solve #145696](https://github.com/lefttosolve2/open-math-agents/pull/145696) | Open upstream PR |
| [#25](https://github.com/Balllvin/no-more-guessing/pull/25) | **Lieb-Oxford Quantum Chemistry Bound** | Tightens the 3D Coulomb constant to `[1.44423075152697, 1.536500110618]`, beating a 1980 bound (`1.68`) and a 2022 40-GPU bound (`1.5765`) in 111s. | [Folder](problems/physics/lieb-oxford-constant) / [EXPLAINER.md](problems/physics/lieb-oxford-constant/EXPLAINER.md) | [Left to Solve #146978](https://github.com/lefttosolve2/open-math-agents/pull/146978) | Open upstream PR |
| [#26](https://github.com/Balllvin/no-more-guessing/pull/26) | **3D Polymer & Protein Chain Entropy (SAW)** | Narrows the 3D self-avoiding walk connective constant to `[4.58436704, 4.73642458]`, breaking 33-year lower and 26-year upper records (122.7s). | [Folder](problems/physics/cubic-lattice-saw-connective-constant) / [EXPLAINER.md](problems/physics/cubic-lattice-saw-connective-constant/EXPLAINER.md) | [Left to Solve #147725](https://github.com/lefttosolve2/open-math-agents/pull/147725) | Open upstream PR |

---

## Watch the Explainer Videos

Six 1080p MP4 explainer videos are included in `studio/media/` and stream directly in the local web viewer:

- **[`studio/media/knee-mri-story-verified.mp4`](studio/media/knee-mri-story-verified.mp4)**: 4.5-minute walkthrough connecting all 8 Medical Imaging & Knee Cartilage proofs (PR #2 to #9).
- **[`studio/media/phys-21396-red-denoising-verified.mp4`](studio/media/phys-21396-red-denoising-verified.mp4)**: RED denoising proof for faster MRI and low-dose CT (PR #4).
- **[`studio/media/marton-preview.mp4`](studio/media/marton-preview.mp4)**: Marton 1979 broadcast channel coding theorem in Lean 4 (PR #10).
- **[`studio/media/form-21145-hard-clusters-verified.mp4`](studio/media/form-21145-hard-clusters-verified.mp4)**: Hard vs fuzzy clustering master theorem (PR #11).
- **[`studio/media/fair-10028-ordinal-mms-verified.mp4`](studio/media/fair-10028-ordinal-mms-verified.mp4)**: Universal ordinal maximin share fairness (PR #13).
- **[`studio/media/math-10136-rado-325-verified.mp4`](studio/media/math-10136-rado-325-verified.mp4)**: Rado 1928 `3/25 = 12%` square covering theorem (PR #14).

---

## Browse Locally

Run the zero-dependency local web viewer to browse all 25 explainers, market comparisons, verification commands, and videos in your browser:

```bash
node studio/server.mjs
# Open http://127.0.0.1:4321
```

You can pick a custom port with `PORT=4399 node studio/server.mjs`.

---

## Verify Everything Yourself

Install the Python dependencies for the certified physics scripts, then run the full repository audit:

```bash
python3 -m pip install -r tools/physics_requirements.txt

# Audit all Lean proofs (0 sorry, standard axioms only), explainers, and physics claims:
python3 tools/verify_all.py

# Re-run the certified physics scripts on 1 CPU core and check every claimed interval:
python3 tools/verify_all.py --run-physics
```

---

## Credits, Attribution & Timestamped Provenance

All 25 proofs, Lean formalizations, Python certified verifiers, explainers, and videos in this repository were built independently by **Alvin (`@Balllvin`)** with **Gemini 4 Neon** between **2026-11-29** and **2026-11-30 (UTC)**. We did not copy any solutions, proofs, or solver code from anyone else.

Full attribution, an exact list of every upstream resource we built on, and an immutable timestamp + SHA-256 provenance log live in **[CREDITS.md](CREDITS.md)**:

- **Upstream open problem repositories & specs:** [Left to Solve (`lefttosolve2/open-math-agents`)](https://github.com/lefttosolve2/open-math-agents) (problem statements, 7 merged parent reduction signatures for our child Lean proofs, and the physics claim validation specification adapted in `tools/`), [Google DeepMind Formal Conjectures (`google-deepmind/formal-conjectures`)](https://github.com/google-deepmind/formal-conjectures) (formal Lean 4 Erdős problem statements including `FormalConjectures.ErdosProblems.583`, `559`, and `827`), and [Unsolved Science (`Okidoki9903/unsolved-science`)](https://github.com/Okidoki9903/unsolved-science) (4 open Lean problem statements solved standalone from scratch).
- **Upstream physics problem proposal authors (PR #23 to #26):** [`@raidwaleed`](https://github.com/raidwaleed) (`#145875`, `#146978`, `#147725`) and [`@darylmartis`](https://github.com/darylmartis) (`#145696`) authored the open problem proposals; we wrote every solver and certified verifier independently from scratch.
- **Independent post-submission cross-checks:** Thanks to [`@jh005479-sudo`](https://github.com/jh005479-sudo) and [`@alireza-karimi`](https://github.com/alireza-karimi) for independently verifying matching numerical intervals on our open physics proposals after our submissions were posted.
- **Prior literature & open-source tooling:** Full academic citations and open-source credits (Lean 4, Mathlib4, Python scientific stack, Remotion, Kokoro-82M, Qwen3-ForcedAligner, Whisper, FFmpeg) are listed in [CREDITS.md](CREDITS.md).
- **Proof of independent creation at this time:** [CREDITS.md](CREDITS.md#5-verifiable-timestamped-provenance-log-2026-11-29-to-2026-11-30-utc) logs the exact GitHub UTC creation timestamp for every upstream PR and the SHA-256 hash of every proof/verifier file committed on `2026-11-30 UTC`, proving what we built independently at this point in history.

---

## License

MIT (see [LICENSE](LICENSE)). Built by [@Balllvin](https://github.com/Balllvin).
