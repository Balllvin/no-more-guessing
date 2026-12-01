# Verified Lean 4 Proof Modules for Erdos #583 (Gallai's Conjecture)

This directory contains **192 Lean 4.33.1 source files (238,513 lines)** formally verifying our cut-vertex reduction, the full maximum-degree-5 theorem (Bonamy & Perrett 2019 + block-cut gluing invariant `PTree`), all 2-connected blocks up to 9 vertices (all degrees), all 2-connected blocks with at most 4 even vertices (all sizes and all degrees), and substantial unconditional families at maximum degree 6 and arbitrary degree.

Every file in `lean/` compiles in Lean 4.33.1 with **zero `sorry`**, **zero custom `axiom`**, **zero `native_decide`**, and **zero warnings**, using strictly the three standard Lean axioms `[propext, Classical.choice, Quot.sound]`.

These proofs are computer-verified in Lean and have **not yet undergone human journal peer review**. Everything is open source so mathematicians and reviewers can inspect every theorem, audit every axiom, and verify every step. We are actively working on the remaining arbitrary-degree frontier (`|V(B)| >= 10`, `Delta(B) >= 6`, `|V_E(B)| >= 5`) toward solving the full 60-year open conjecture.

## Top-Level Audited Master Modules

| Result Family | Entrypoint Module (`lean/...`) | LOC | SHA-256 (prefix) | Key Verified Theorem(s) |
| --- | --- | ---: | --- | --- |
| Root block-cut tree reduction (`R2`) | [`proof.lean`](proof.lean) / [`lean/Erdos583.erdos_583.R2.lean`](lean/Erdos583.erdos_583.R2.lean) | 8,603 | `2ad539c642704a11` | Reduces `Erdos583.erdos_583` to 2-connected `PTree` blocks split into `H1` (`Delta <= 5`) and `H2` (`Delta >= 6`) (upstream PR `#134240`, CI green, awaiting merge). |
| Full `Delta <= 5` (Bonamy & Perrett 2019) | [`lean/c2_bonamy_perrett_2019.lean`](lean/c2_bonamy_perrett_2019.lean) | 2,583 | `68e62bd177f97475` | `erdos_583_of_max_deg_le_five` (unconditional `StrongBP` & Gallai for all connected graphs with `Delta <= 5`). |
| Full `R2.H1` (`Delta <= 5` `PTree`) | [`lean/erdos_583_r2_h1_final.lean`](lean/erdos_583_r2_h1_final.lean) | 135 | `4cbaff3b77106641` | `exact_H1_guard`, `erdos_583_of_H2_only` (formally closes child goal `R2.H1`, reducing all of Erdos #583 to `Delta >= 6`). |
| End-to-end master reduction audit | [`lean/t2a_audit_card9_ptree.lean`](lean/t2a_audit_card9_ptree.lean) | 119 | `f0ae1ad02b9cea92` | `erdos_583_of_H2_ge10_g_ge5_only` (formally reduces all of `Erdos583.erdos_583` solely to 2-connected blocks with `|V(B)| >= 10`, `Delta(B) >= 6`, and `|V_E(B)| >= 5`). |
| All 2-connected blocks `|V(B)| <= 9` (all `Delta`) | [`lean/t2_card9_ptree.lean`](lean/t2_card9_ptree.lean) | 133 | `e38c6bf88228a429` | `pTree_of_card_le_nine` (unconditional `PTree B` for every 2-connected graph on up to 9 vertices across all degrees, assembling `t2_card7_ptree`, `t2_card8_ptree`, `t2_card9_g5`, `t2_card9_g7`, and `t2_card9_alleven`). |
| All connected 8-vertex graphs (`HalfClean`, all `Delta`) | [`lean/t2_card8_halfclean.lean`](lean/t2_card8_halfclean.lean) | 4,901 | `f51c4a51f72588d1` | `halfClean_of_connected_card_eight` (unconditional `HalfClean` for every connected 8-vertex graph including cut-vertices and pendants). |
| All `|V_E(B)| <= 4` blocks (all `n`, all `Delta`) | [`lean/t2_all_g4_ptree.lean`](lean/t2_all_g4_ptree.lean) | 1,312 | `bcf2393a132aa2ce` | `pTree_of_evenVerts_card_le_four` (unconditional `PTree B` for every 2-connected block of any size and any maximum degree with at most 4 even-degree vertices). |
| All dense near-complete & cocktail-party blocks (all `n`, all `Delta`) | [`lean/c2_h2_dense_base.lean`](lean/c2_h2_dense_base.lean) | 2,474 | `0097b8f6d2fca06a` | Unconditional `PTree B` for all `K_n`, `K_n - e`, Cocktail Party graphs `CP(k) = K_{2k} - k K_2`, and `(n - 2)`-regular graphs. |
| Single degree-6 hub (`Delta <= 6`, `|V_6| <= 1`) | [`lean/t2_single_v6_complete.lean`](lean/t2_single_v6_complete.lean) | 172 | `404055a592ee6d34` | Unconditional Gallai for all connected graphs with `Delta <= 6` and at most one degree-6 vertex. |
| Adjacent degree-6 hub pair (`Delta <= 6`, `v_1 ~ v_2`) | [`lean/t2d_adj_v6_pair.lean`](lean/t2d_adj_v6_pair.lean) | 745 | `fc6d16d1cd6883b2` | Unconditional Gallai for all `Delta <= 6` graphs with an adjacent pair of degree-6 vertices (`|V_6| = 2`, arbitrary even-degree neighborhood). |
| `|V_E(B)| = 5` blocks (all `n`, all `Delta`, 28/34 topologies) | [`lean/t2d_all_g5_odd_ptree.lean`](lean/t2d_all_g5_odd_ptree.lean) | 930 | `ee56d6aa8f69b154` | Unconditional `PTree B` for 28/34 topologies of `B[V_E]` (including 100% of triangle-free and 100% of connected `Delta(B[V_E]) <= 3`), plus all 34/34 outside `n >= 9, N_E(y) = empty`. |
| `|V_E(G)| <= 6` coverage (all `n`, all `Delta`, 154/156 topologies + tight core) | [`lean/t2_extremal_lovasz_and_g6.lean`](lean/t2_extremal_lovasz_and_g6.lean) & [`lean/t2c_all_g6_tight_core.lean`](lean/t2c_all_g6_tight_core.lean) | 3,257 + 2,045 | `19a18c7776a28f7c` / `db19031591d3f9d7` | Unconditionally solves 154 of 156 six-vertex even-subgraph topologies (`G[V_E]`), closing `K_6 - 2K_2`, octahedron `K_6 - M`, and all 11 `Delta = 4` graphs, plus 5 unconditional closers for `K_6` / `K_6 - e`. |
| `Delta <= 6` Route-B lifts & all-`Delta` ordered matching | [`lean/t2_chu_fan_liu_2021.lean`](lean/t2_chu_fan_liu_2021.lean) & [`lean/t2_cfl_uncond.lean`](lean/t2_cfl_uncond.lean) | 6,193 + 5,396 | `a95c635c78b1272b` / `ba2a9734e55133b3` | Complete Chu-Fan-Liu Route-B lift engine (`C3_K23`, `C4_4w4`, `(4,6)`-biregular elimination, `del_4w4_tri_edge`) plus all-`Delta` `IsOrderMatchReducible` & `shortest_cycle_deg3_matching_or_K23` closing all girth `>= 5` cubic triangle-free even cores (Heawood, Petersen, `Q_3`). |

## Automated Integrity Audit

Run from the repository root:

```bash
python3 tools/verify_all.py
```

This checks `proof.lean` and all 192 files inside `lean/` to verify zero `sorry`, zero custom `axiom`, zero `native_decide`, and zero `implemented_by`/`extern` tokens.
