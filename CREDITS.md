# Credits, Attribution, and Timestamped Provenance

## 1. Independent Authorship & Originality Statement

All 25 proofs, Lean formalizations, Python certified verifiers, plain-English explainers, market comparisons, and explainer videos in **No More Guessing** (`Balllvin/no-more-guessing`) were authored independently by **Alvin (`@Balllvin`)** working with **Gemini 4 Neon** between **2026-11-29** and **2026-11-30 (UTC)**.

- **No copied solutions or solver code:** We did not take, copy, or adapt any proof, solution, certificate, or solver code from any other contributor, competitor, or third-party submission.
- **No hidden peer-review claims:** Every proof and numerical bound in this repository is checked by code or Lean, and none of these results have gone through formal journal peer review yet. Everything is open source so anyone can verify the logic, re-run the checks, and give feedback.
- **Independent work before later community cross-checks:** Several contributors independently derived matching numerical enclosures on our open physics proposals *after* our proposals and proofs were already written and submitted. Section 5 below records the immutable GitHub pull request timestamps (UTC) and SHA-256 fingerprints of all 25 proof/verifier files so anyone can verify exactly what we built and when.

---

## 2. What We Built On (Exact Scope & Credit)

We believe in being completely explicit about every upstream repository, parent reduction signature, problem proposal, and library we built on.

### A. Upstream Open Problem Platforms & Harness Specifications

- **Left to Solve (`lefttosolve2/open-math-agents`):** https://github.com/lefttosolve2/open-math-agents (problem tree: https://lefttosolve.com)
  - Provided the open Lean 4 conjecture statements (`FormalConjectures.*`, `OMAStatements.*`), the parent reduction signatures listed in Section 2C below, and the physics claim/sandbox validation specification adapted in `tools/physics_claim.py`, `tools/physics_check.py`, and `tools/physics_evidence_check.py`.
- **Google DeepMind Formal Conjectures (`google-deepmind/formal-conjectures`):** https://github.com/google-deepmind/formal-conjectures
  - Provided the official Lean 4 Erdős conjecture statements (`FormalConjectures.ErdosProblems.«583»`, `«559»`, `«827»`) imported by our Erdős proofs.
- **Unsolved Science (`Okidoki9903/unsolved-science`):** https://github.com/Okidoki9903/unsolved-science
  - Provided the open Lean 4 problem statements and build target specifications for `PHYS-21396` (PR #4), `FORM-21145` (PR #11), `MATH-10136` (PR #14), and `FAIR-10028` (PR #13). All four Lean proofs were written 100% standalone from scratch on top of Lean 4 and Mathlib only.

### B. Upstream Physics Problem Proposal Authors (PR #23 to #26)

For the 8 medical imaging and knee-cartilage problems (PR #2 to #9), we authored the 7 Left to Solve proposals (`#152446`, `#152464`, `#152485`, `#152509`, `#152849`, `#154031`, `#156623`) ourselves and solved `PHYS-21396` from Unsolved Science (`#1880`).

For the 4 additional physics benchmark problems (PR #23 to #26), we wrote every solver and certified verifier independently from scratch, solving open problem proposals authored by:

- **`@raidwaleed`** (on `lefttosolve2/open-math-agents`):
  - [PR #145875](https://github.com/lefttosolve2/open-math-agents/pull/145875) - Dimer constant of the simple cubic lattice (our independent solver: [PR #23](https://github.com/Balllvin/no-more-guessing/pull/23))
  - [PR #146978](https://github.com/lefttosolve2/open-math-agents/pull/146978) - Optimal constant in the Lieb-Oxford inequality (our independent solver: [PR #25](https://github.com/Balllvin/no-more-guessing/pull/25))
  - [PR #147725](https://github.com/lefttosolve2/open-math-agents/pull/147725) - Connective constant of self-avoiding walks on the simple cubic lattice (our independent solver: [PR #26](https://github.com/Balllvin/no-more-guessing/pull/26))
- **`@darylmartis`** (on `lefttosolve2/open-math-agents`):
  - [PR #145696](https://github.com/lefttosolve2/open-math-agents/pull/145696) - Circuit-level threshold of the bivariate-bicycle quantum LDPC code (our independent solver: [PR #24](https://github.com/Balllvin/no-more-guessing/pull/24))

### C. Upstream Lean Parent Reduction Nodes Used (7 of 25 Problems)

Eighteen of the 25 problems in this repo (all 11 Python physics proofs, all 4 Unsolved Science Lean proofs, plus `erdos583-path-decomposition`, `hoang-reed-directed-cycles`, and `acyclic-edge-coloring`) import **zero** prior reduction steps from anyone else.

The remaining 7 Lean proofs prove new child branches attached to already-merged parent reduction signatures in `lefttosolve2/open-math-agents`. We credit the Left to Solve repository and the contributors behind those parent reduction nodes for the exact imported parent signatures below; every line of our child proof in `proof.lean` was written independently by us:

| Our PR | Problem | Imported Upstream Parent Node (`lefttosolve2/open-math-agents`) | Our Child Contribution |
| --- | --- | --- | --- |
| [#10](https://github.com/Balllvin/no-more-guessing/pull/10) | `marton-1979` | `OMAReductions.R_itp_broadcast_channel_R1` | Closes child goal `H1` (5,395 lines) |
| [#12](https://github.com/Balllvin/no-more-guessing/pull/12) | `shannon-zero-error` | `OMAReductions.R_itp_shannon_capacity_c7_R2` | Proves child reduction `H2.R1` (878 lines) |
| [#16](https://github.com/Balllvin/no-more-guessing/pull/16) | `erdos-network-split` | `OMAReductions.R_opg_odd_cycle_transversal_in_triangle_free_graphs_R1` | Proves child reduction `H2.R1` (1,490 lines) |
| [#17](https://github.com/Balllvin/no-more-guessing/pull/17) | `cubic-network-coverage` | `OMAReductions.R_opg_domination_in_cubic_graphs_R1` | Proves child reduction `H2.R1` (719 lines) |
| [#18](https://github.com/Balllvin/no-more-guessing/pull/18) | `erdos559-sparse-networks` | `OMAReductions.R_Erdos559_erdos_559_variants_draganic_petrova_R2` | Proves child reduction `H2.R1` (3,732 lines) |
| [#19](https://github.com/Balllvin/no-more-guessing/pull/19) | `erdos827-sensor-geometry` | `OMAReductions.R_Erdos827_erdos_827_variants_n_five_le_R1_H3_R3_H1_R1` | Proves child reduction `H2.R2` (2,559 lines) |
| [#20](https://github.com/Balllvin/no-more-guessing/pull/20) | `behzad-total-coloring-d5` | `OMAReductions.R_opg_behzads_conjecture_R2_H1_R1` | Proves child reduction `H3.R1` (1,435 lines) |

### D. Independent Community Cross-Checks (Post-Submission)

After our medical-imaging and knee-cartilage physics proposals were published on `lefttosolve2/open-math-agents` on `2026-11-30`, two community contributors independently derived and posted verification enclosures that agree with our certified bounds:

- **`@jh005479-sudo`**: Independently checked and commented on `#152446`, `#152464`, `#152485`, `#152849`, and `#156623` (agreeing to 24-35 digits on `#152464`, `#152485`, and `#152849`, and bracketing `#152446` and `#156623`).
- **`@alireza-karimi`**: Independently checked `#152509` in rational arithmetic to 41 digits, matching our 60-digit certificate.

We thank both contributors for independent cross-verification. As documented in Section 5, our own certificates and proposals were authored and submitted first.

---

## 3. Prior Academic Literature & Classical Theorems

Our proofs formalize, extend, tighten, or certify numerical constants for open questions rooted in the following foundational research:

- **Medical Imaging & Knee Biomechanics:**
  - Donoho & Tanner (2009); Amelunxen, Lotz, McCoy & Tropp (2014) - compressed-sensing phase transitions (PR #2)
  - Lattanzi & Sodickson (2012) - ultimate intrinsic SNR in layered MRI cylinders (PR #3)
  - Romano, Elad & Milanfar (2017); Traonmilin & Aujol (2024) - Regularization by Denoising (RED) convergence (PR #4)
  - Torrey (1956); Grebenkov (2007); Stoller, Happer & Dyson (1991) - Bloch-Torrey diffusion MRI perturbation theory (PR #5)
  - Davison (1983); Louis (1986) - limited-angle Radon transform singular value decomposition (PR #6)
  - Rodenburg & Faulkner (2004); Alaifari, Daubechies, Grohs & Yin (2019) - ptychography and Gabor phase retrieval stability (PR #7)
  - Mow, Kuei, Lai & Armstrong (1980); Holmes & Mow (1990) - biphasic nonlinear cartilage consolidation (PR #8)
  - Skotheim & Mahadevan (2004, 2005) - soft elastohydrodynamic lubrication lift (PR #9)
- **Information Theory, CS, Economics & Discrete Math:**
  - Marton (1979) - general discrete memoryless broadcast channel inner bound (PR #10)
  - Geiger & Amjad (2016) - hard vs. soft clustering mutual information optimality (PR #11)
  - Shannon (1956); Lovasz (1979) - zero-error capacity of odd cycle channels (PR #12)
  - Budish (2011); Kurokawa, Procaccia & Wang (2018); Hosseini & Searns (2021) - ordinal maximin share (MMS) fair division (PR #13)
  - Rado (1928); Bereg, Dumitrescu & Jiang (2010) - square covering lower bounds (PR #14)
  - Gallai (1966); Lovasz (1968); Pyber (1996); Dean & Kouider (2000); Fan (2005); Bonamy & Perrett (2019); Chu, Fan & Liu (2021); Xie (2023) - path decomposition of connected graphs (PR #15 & PR #29)
  - Erdos (1971) / Erdos-Faudree-Pach-Spencer - odd cycle transversal in triangle-free graphs (PR #16)
  - Reed (1996) - domination number of cubic graphs (PR #17)
  - Erdos #559; Draganic & Petrova - sparse size-Ramsey / fault-tolerant graphs (PR #18)
  - Erdos #827 - distinct-distance/radius point sets in the plane (PR #19)
  - Behzad (1965); Brooks (1941) - total coloring conjecture for maximum degree 5 (PR #20)
  - Hoang & Reed (1987) - directed cycle decomposition in digraphs (PR #21)
  - Fiamcik (1978); Alon, McDiarmid & Reed (1991); Skulrattanakulchai (2002) - acyclic edge coloring (PR #22)
- **Statistical & Quantum Physics:**
  - Hammersley (1966); Friedland & Peled (2005) - 3D cubic lattice dimer constant (PR #23)
  - Bravyi, Cross, Gambetta, Maslov, Rall & Yoder (2024) - bivariate bicycle quantum LDPC codes (PR #24)
  - Lieb & Oxford (1981); Lewin, Lieb & Seiringer (2022) - Lieb-Oxford exchange-correlation constant (PR #25)
  - Hammersley & Morton (1954); Clisby (2013); Pönitz & Tittmann (2000) - 3D self-avoiding walk connective constant (PR #26)

---

## 4. Open-Source Software, Tooling & Media Credits

- **Proof Assistants & Libraries:** [Lean 4](https://lean-lang.org/) and [Mathlib4](https://github.com/leanprover-community/mathlib4)
- **Python Scientific Computing:** Python standard library (`fractions`, `math`), `mpmath`, `numpy`, `scipy`, `sympy`, `stim`, `pymatching` (where used by individual physics verifiers)
- **Local Studio Viewer:** Node.js built-in modules (`node:http`, `node:fs`, `node:path`, `node:url`) with zero npm runtime dependencies
- **Explainer Videos & Narration:** [Remotion](https://www.remotion.dev/), [FFmpeg](https://ffmpeg.org/), local MLX [Kokoro-82M](https://huggingface.co/mlx-community/Kokoro-82M-bf16) (`bm_george` and `am_michael`), [Qwen3-ForcedAligner](https://huggingface.co/mlx-community/Qwen3-ForcedAligner-0.6B-4bit), and [Whisper](https://github.com/openai/whisper)

---

## 5. Verifiable Timestamped Provenance Log (2026-11-29 to 2026-11-30 UTC)

This table records the immutable GitHub pull request creation timestamps (UTC) and SHA-256 fingerprints (first 16 hex chars) of the primary proof/verifier file(s) (`run.py` or `*.lean`) committed to `Balllvin/no-more-guessing` on **2026-11-30 UTC**, establishing an auditable point-in-time record of our independent work.

To re-compute any fingerprint locally:
```bash
shasum -a 256 problems/<domain>/<slug>/run.py    # or proof.lean
```

| PR | Problem (`problems/...`) | Upstream PR & Author | Upstream Created (UTC) | Primary File(s) | SHA-256 (prefix) |
| --- | --- | --- | --- | --- | --- |
| [#2](https://github.com/Balllvin/no-more-guessing/pull/2) | `physics/compressed-sensing-mri-stability` | [Left to Solve #152509](https://github.com/lefttosolve2/open-math-agents/pull/152509) (`@Balllvin`) | `2026-11-30 11:57:45 UTC` | `run.py` | `9899c8269fd536e4` |
| [#3](https://github.com/Balllvin/no-more-guessing/pull/3) | `physics/mri-layered-knee-uisnr` | [Left to Solve #154031](https://github.com/lefttosolve2/open-math-agents/pull/154031) (`@Balllvin`) | `2026-11-30 12:33:05 UTC` | `run.py` | `d615793732140e98` |
| [#4](https://github.com/Balllvin/no-more-guessing/pull/4) | `physics/phys-21396-red-denoising` | [Unsolved Science #1880](https://github.com/Okidoki9903/unsolved-science/pull/1880) (`@Balllvin`) | `2026-11-30 08:44:29 UTC` | `proof.lean` | `be7fbd0ca0472558` |
| [#5](https://github.com/Balllvin/no-more-guessing/pull/5) | `physics/bloch-torrey-mri-branch-point` | [Left to Solve #152446](https://github.com/lefttosolve2/open-math-agents/pull/152446) (`@Balllvin`) | `2026-11-30 11:56:23 UTC` | `run.py` | `b54514477e3db14d` |
| [#6](https://github.com/Balllvin/no-more-guessing/pull/6) | `physics/limited-angle-xray-ct-stability` | [Left to Solve #152485](https://github.com/lefttosolve2/open-math-agents/pull/152485) (`@Balllvin`) | `2026-11-30 11:57:13 UTC` | `run.py` | `0e6e4a091564781f` |
| [#7](https://github.com/Balllvin/no-more-guessing/pull/7) | `physics/ptychography-xray-phase-retrieval` | [Left to Solve #152849](https://github.com/lefttosolve2/open-math-agents/pull/152849) (`@Balllvin`) | `2026-11-30 12:04:53 UTC` | `run.py` | `06f2102131467015` |
| [#8](https://github.com/Balllvin/no-more-guessing/pull/8) | `physics/biphasic-cartilage-nonlinear-consolidation` | [Left to Solve #152464](https://github.com/lefttosolve2/open-math-agents/pull/152464) (`@Balllvin`) | `2026-11-30 11:56:43 UTC` | `run.py` | `7f6c05ae60e22827` |
| [#9](https://github.com/Balllvin/no-more-guessing/pull/9) | `physics/cartilage-soft-lubrication-lift` | [Left to Solve #156623](https://github.com/lefttosolve2/open-math-agents/pull/156623) (`@Balllvin`) | `2026-11-30 13:53:15 UTC` | `run.py` | `7d242e207ff2c1b9` |
| [#10](https://github.com/Balllvin/no-more-guessing/pull/10) | `computer-science/marton-1979` | [Left to Solve #118392](https://github.com/lefttosolve2/open-math-agents/pull/118392) (`@Balllvin`, **MERGED `2026-12-01 00:37 UTC`**) | `2026-11-29 20:44:59 UTC` | `proof.lean` | `45aae6a3b92e50cc` |
| [#11](https://github.com/Balllvin/no-more-guessing/pull/11) | `computer-science/form-21145-hard-clusters` | [Unsolved Science #1882](https://github.com/Okidoki9903/unsolved-science/pull/1882) (`@Balllvin`) | `2026-11-30 08:45:10 UTC` | `proof.lean` | `47949162be7824ea` |
| [#12](https://github.com/Balllvin/no-more-guessing/pull/12) | `computer-science/shannon-zero-error` | [Left to Solve #124392](https://github.com/lefttosolve2/open-math-agents/pull/124392) (`@Balllvin`) | `2026-11-29 23:04:31 UTC` | `proof.lean` | `658acdc53db7a58a` |
| [#13](https://github.com/Balllvin/no-more-guessing/pull/13) | `economics/fair-10028-ordinal-mms` | [Unsolved Science #1969](https://github.com/Okidoki9903/unsolved-science/pull/1969) (`@Balllvin`) | `2026-11-30 10:16:09 UTC` | `proof.lean` | `b07cb343c5e4e6f5` |
| [#14](https://github.com/Balllvin/no-more-guessing/pull/14) | `math/math-10136-rado-325` | [Unsolved Science #1940](https://github.com/Okidoki9903/unsolved-science/pull/1940) & [Left to Solve #148069](https://github.com/lefttosolve2/open-math-agents/pull/148069) (`@Balllvin`) | `2026-11-30 09:26:53 UTC` / `09:48:21 UTC` | `proof_lefttosolve.lean`, `proof_unsolved_science.lean` | `9b42c0af0250a9b9` |
| [#15](https://github.com/Balllvin/no-more-guessing/pull/15) / [#29](https://github.com/Balllvin/no-more-guessing/pull/29) | `math/erdos583-path-decomposition` | [Left to Solve #134240](https://github.com/lefttosolve2/open-math-agents/pull/134240) (`@Balllvin`) | `2026-11-30 03:23:11 UTC` (extended stack `2026-12-01 UTC`) | `proof.lean` + 192 verified modules in `lean/` (see [`LEAN_MODULES_INDEX.md`](problems/math/erdos583-path-decomposition/LEAN_MODULES_INDEX.md)) | `2ad539c642704a11` (`R2`), `4cbaff3b77106641` (`R2.H1`), `f0ae1ad02b9cea92` (`|V|<=9` & `|V_E|<=4` audit) |
| [#16](https://github.com/Balllvin/no-more-guessing/pull/16) | `math/erdos-network-split` | [Left to Solve #121643](https://github.com/lefttosolve2/open-math-agents/pull/121643) (`@Balllvin`) | `2026-11-29 21:56:59 UTC` | `proof.lean` | `50c02e646409dc1f` |
| [#17](https://github.com/Balllvin/no-more-guessing/pull/17) | `math/cubic-network-coverage` | [Left to Solve #124412](https://github.com/lefttosolve2/open-math-agents/pull/124412) (`@Balllvin`) | `2026-11-29 23:04:58 UTC` | `proof.lean` | `ae145a6483c23dc9` |
| [#18](https://github.com/Balllvin/no-more-guessing/pull/18) | `math/erdos559-sparse-networks` | [Left to Solve #124814](https://github.com/lefttosolve2/open-math-agents/pull/124814) (`@Balllvin`) | `2026-11-29 23:16:19 UTC` | `proof.lean` | `9d963771fd4de861` |
| [#19](https://github.com/Balllvin/no-more-guessing/pull/19) | `math/erdos827-sensor-geometry` | [Left to Solve #126165](https://github.com/lefttosolve2/open-math-agents/pull/126165) (`@Balllvin`) | `2026-11-30 00:01:14 UTC` | `proof.lean` | `516da9b3a77cc82d` |
| [#20](https://github.com/Balllvin/no-more-guessing/pull/20) | `math/behzad-total-coloring-d5` | [Left to Solve #127301](https://github.com/lefttosolve2/open-math-agents/pull/127301) (`@Balllvin`) | `2026-11-30 00:26:56 UTC` | `proof.lean` | `5f40575b63053ad4` |
| [#21](https://github.com/Balllvin/no-more-guessing/pull/21) | `math/hoang-reed-directed-cycles` | [Left to Solve #128822](https://github.com/lefttosolve2/open-math-agents/pull/128822) (`@Balllvin`) | `2026-11-30 01:10:01 UTC` | `proof.lean` | `e0dfe4aeeaa77bc2` |
| [#22](https://github.com/Balllvin/no-more-guessing/pull/22) | `math/acyclic-edge-coloring` | [Left to Solve #129276](https://github.com/lefttosolve2/open-math-agents/pull/129276) (`@Balllvin`) | `2026-11-30 01:20:44 UTC` | `proof.lean` | `7ed5d9797d3c71e3` |
| [#23](https://github.com/Balllvin/no-more-guessing/pull/23) | `physics/cubic-lattice-dimer-constant` | Proposal [Left to Solve #145875](https://github.com/lefttosolve2/open-math-agents/pull/145875) (`@raidwaleed`); independent solver by `@Balllvin` | Proposal `2026-11-30 08:48:06 UTC`; solver published `2026-11-30` | `run.py` | `784a44df0e8ef602` |
| [#24](https://github.com/Balllvin/no-more-guessing/pull/24) | `physics/bb-code-circuit-threshold` | Proposal [Left to Solve #145696](https://github.com/lefttosolve2/open-math-agents/pull/145696) (`@darylmartis`); independent solver by `@Balllvin` | Proposal `2026-11-30 08:42:31 UTC`; solver published `2026-11-30` | `run.py` | `dcac2bacb4d2da19` |
| [#25](https://github.com/Balllvin/no-more-guessing/pull/25) | `physics/lieb-oxford-constant` | Proposal [Left to Solve #146978](https://github.com/lefttosolve2/open-math-agents/pull/146978) (`@raidwaleed`); independent solver by `@Balllvin` | Proposal `2026-11-30 09:16:52 UTC`; solver published `2026-11-30` | `run.py` | `13b5f9e16504c797` |
| [#26](https://github.com/Balllvin/no-more-guessing/pull/26) | `physics/cubic-lattice-saw-connective-constant` | Proposal [Left to Solve #147725](https://github.com/lefttosolve2/open-math-agents/pull/147725) (`@raidwaleed`); independent solver by `@Balllvin` | Proposal `2026-11-30 09:39:54 UTC`; solver published `2026-11-30` | `run.py` | `72d373ccb627f2ea` |

All 26 pull requests (`#1` through `#26`) in `Balllvin/no-more-guessing` were merged to `main` on **2026-11-30 (UTC)** and passed automated GitHub Actions verification (`verify.yml`, run `46480927850`).
