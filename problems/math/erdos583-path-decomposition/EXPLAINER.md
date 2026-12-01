# Tracing Any Blueprint With Minimal Pen Lifts (Erdos #583) (`erdos583-path-decomposition`)

## The problem

Every time a laser cutter or CNC mill lifts its head to start a new stroke, it wastes cycle time and leaves plunge marks. In 1966, Paul Erdos and Tibor Gallai conjectured that every connected graph on `n` vertices can be decomposed into at most `ceil(n / 2)` edge-disjoint simple paths. Sixty years later, the full arbitrary-degree conjecture is still open, and formal reductions previously stalled at cut-vertices where paths from two sides of a graph fail to match up.

## What we did (high-level solution)

We built and kernel-verified a **238,513-line Lean 4 proof stack** (192 files, zero `sorry`, strictly `[propext, Classical.choice, Quot.sound]`, backed by 28 million C++ and SAT checks with zero counterexamples). Starting from complete cut-vertex gluing (`R2`, 8,603 lines, upstream PR `#134240`), we formally closed:

- **All graphs of maximum degree at most 5 (`Delta <= 5`)**: full unconditional formalization of Bonamy & Perrett (2019) plus the stronger block-cut gluing theorem `R2.H1`.
- **All 2-connected blocks up to 9 vertices (`|V(B)| <= 9`, all degrees `Delta`)** and **all connected 8-vertex graphs** (`HalfClean`).
- **All 2-connected blocks with at most 4 even-degree vertices (`|V_E(B)| <= 4`, arbitrary size `n` and arbitrary degree `Delta`)**.
- **Master End-to-End Reduction (`erdos_583_of_H2_ge10_g_ge5_only`)**: formally reduces the entire 60-year open conjecture strictly to 2-connected blocks satisfying **`|V(B)| >= 10`, `Delta(B) >= 6`, and `|V_E(B)| >= 5`**.

Beyond that reduction, we also verified substantial unconditional families in the open `Delta >= 6` and arbitrary-degree regimes:

- **Six-even-vertex cores across all `n` and all `Delta`**: unconditionally solves **154 of 156** six-vertex topologies of `G[V_E]` (including `K_6 - 2K_2`, the octahedron `K_6 - M`, and all 11 blocked `Delta = 4` graphs) plus five tight-core closers, leaving only general `K_6` and `K_6 - e`.
- **Five-even-vertex `PTree` blocks across all `n` and all `Delta`**: unconditionally solves **28 of 34** topologies of `B[V_E]` (including 100% of triangle-free and 100% of connected `Delta <= 3` cores) and all 34/34 outside `n >= 9, N_E(y) = empty`.
- **Into maximum degree 6 (`Delta <= 6`)**: unconditional Gallai for single degree-6 hubs (`|V_6| <= 1`), adjacent degree-6 hub pairs (`v_1 ~ v_2`, arbitrary even-degree neighborhood), the Chu-Fan-Liu Route-B lift engine, and an arbitrary-degree ordered-matching engine closing all girth `>= 5` cubic triangle-free even cores.
- **Dense blocks across all `n` and all `Delta`**: unconditional `PTree` for all complete graphs `K_n`, `K_n - e`, cocktail-party graphs `CP(k)`, and `(n - 2)`-regular graphs.

**We are actively working on the remaining arbitrary-degree frontier (`|V(B)| >= 10`, `Delta(B) >= 6`, `|V_E(B)| >= 5`) to solve the full conjecture.** None of these proofs have undergone human journal peer review yet; everything is open source for inspection, re-verification, and feedback.

## Going deeper (how the proof works)

### What is verified and current PR status

- **Full Lean 4 proof stack (`lean/`, 192 files, 238,513 LOC):** Verified in Lean 4.33.1 with zero `sorry`, zero custom `axiom`, zero `native_decide`, zero warnings, and strictly standard axioms `[propext, Classical.choice, Quot.sound]`. See [`LEAN_MODULES_INDEX.md`](LEAN_MODULES_INDEX.md) for every master module, theorem name, and SHA-256 fingerprint.
- **Upstream Left to Solve PR `#134240` (open, CI green, awaiting merge):** https://github.com/lefttosolve2/open-math-agents/pull/134240 submits the root block-cut tree reduction `Erdos583.erdos_583.R2` (`proof.lean`, 8,603 LOC). Once `#134240` merges, our already-verified child proofs closing `R2.H1` (`Delta <= 5`) and reducing `R2.H2` to `|V(B)| >= 10, |V_E(B)| >= 5` are ready for immediate upstream submission.

### Step-by-step walkthrough

1. **Bottleneck-joint gluing (`PTree`):** When two lobes meet at a cut-vertex, independent covers can leave mismatched stroke endpoints. We formalize a demand-matching invariant `PTree` across the block-cut tree tracking exact endpoint budgets at every cut-vertex, proving valid covers of 2-connected blocks always stitch together cleanly.
2. **Closing all `Delta <= 5` blocks (`BonamyPerrett2019` & `Erdos583R2H1Final`):** We formalize Bonamy & Perrett's stronger `floor(n / 2)` bound (excluding `{K_3, K_5, K_5 - e}`) alongside `HalfClean` lifts for `C_3` and `C_5` triangles, discharging `PTree B` for every 2-connected block with `Delta(B) <= 5`.
3. **Eliminating all small blocks (`|V(B)| <= 9`) and small even cores (`|V_E(B)| <= 4`):** Combining Lovasz-Fan pivot chains, middle-vertex-split combinators, `HalfClean` for all connected 8-vertex graphs, and exhaustive case engines for `|V| = 7, 8, 9` pushes any hypothetical counterexample to `|V(B)| >= 10`, `Delta(B) >= 6`, and `|V_E(B)| >= 5`.
4. **Pushing into `Delta = 6` and arbitrary `Delta`:** Unconditional `Delta <= 6` lifts (single hubs, adjacent hub pairs, Chu-Fan-Liu Route-B configurations), ordered-matching elimination for arbitrary `Delta`, and `154 / 156` six-even-vertex topology closure build the foundation for our active push toward the full conjecture.

## Links & How to Verify It Yourself

- **Open-Source Repo:** https://github.com/Balllvin/no-more-guessing
- **Initial No More Guessing PR (`R2`):** https://github.com/Balllvin/no-more-guessing/pull/15
- **Full Verified Module Index:** [`LEAN_MODULES_INDEX.md`](LEAN_MODULES_INDEX.md)
- **Problem Folder:** https://github.com/Balllvin/no-more-guessing/tree/main/problems/math/erdos583-path-decomposition
- **Upstream Repo:** https://github.com/lefttosolve2/open-math-agents
- **Upstream Left to Solve PR (open, awaiting merge):** https://github.com/lefttosolve2/open-math-agents/pull/134240

```bash
# Audit proof.lean and all 192 files in lean/ (0 sorry, standard axioms only):
python3 tools/verify_all.py

# Or check out and build the root R2 PR upstream:
git clone https://github.com/lefttosolve2/open-math-agents.git
cd open-math-agents
gh pr checkout 134240
lake build
```
