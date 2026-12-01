import C1OrderedEvenMatching
import C5PyberClean

/-!
# Unconditional Erdős #583 / Clean Gallai for All `IsDeg2Reducible` & Triangle-Free Cactus `G[V_E]` Graphs (`C1TriFreeUncond`)

Snaps Coworker 5's unconditional `C5PyberClean.pyber_1996_clean_indep` directly into Coworker 1's
`C1OrderedEvenMatching.clean_gallai_of_reducible_GE` and `clean_gallai_of_triangleFreeCactus_GE`!

Exports 100% UNCONDITIONAL theorems (zero extra hypotheses, arbitrary maximum degree `Δ` — both `H1` and `H2`!):
1. `uncond_clean_gallai_of_reducible_GE`: `IsDeg2Reducible (evenSubgraph G) → ∃ L, IsCleanDecomp G L ∧ L.length ≤ Fintype.card V / 2`
2. `uncond_clean_gallai_of_triangleFreeCactus_GE`: `IsCactus (evenSubgraph G) → IsTriangleFree (evenSubgraph G) → ∃ L, IsCleanDecomp G L ∧ L.length ≤ Fintype.card V / 2`
3. `uncond_erdos_583_of_reducible_GE`: `IsDeg2Reducible (evenSubgraph G) → ∃ D, (∀ H ∈ D, IsPathSubgraph H) ∧ IsDecomposition G D ∧ D.card ≤ ⌈(Fintype.card V : ℚ) / 2⌉₊`
4. `uncond_erdos_583_of_triangleFreeCactus_GE`: direct unconditional Erdős #583 bound for ALL graphs whose even-degree subgraph `G[V_E]` is a triangle-free cactus!
-/

namespace Erdos583.C1TriFreeUncond

open SimpleGraph
open Erdos583.C5BlockReduction
open Erdos583.C6AllOdd
open Erdos583.C5CleanPair
open Erdos583.C1LocalPivot
open Erdos583.C1SemiMatching
open Erdos583.C1OrderedEvenMatching
open Erdos583.C5PyberClean

/-- **Unconditional Clean Gallai for All `IsDeg2Reducible` `G[V_E]` Graphs:**
For ANY finite simple graph `G` (connected or disconnected, arbitrary `Δ`!) whose even-degree
subgraph `evenSubgraph G` is `IsDeg2Reducible`, there exists a clean pure path decomposition `L`
with `L.length ≤ Fintype.card V / 2`! -/
theorem uncond_clean_gallai_of_reducible_GE {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hred : IsDeg2Reducible (evenSubgraph G)) :
    ∃ L : List (PathPiece G), IsCleanDecomp G L ∧ L.length ≤ Fintype.card V / 2 :=
  clean_gallai_of_reducible_GE
    (fun H _ hind => pyber_1996_clean_indep H hind)
    G hred

/-- **Unconditional Clean Gallai for All Triangle-Free Cactus `G[V_E]` Graphs:**
For ANY finite simple graph `G` (connected or disconnected, arbitrary `Δ`!) whose even-degree
subgraph `evenSubgraph G` is a triangle-free cactus (`IsCactus` + `IsTriangleFree`), there exists
a clean pure path decomposition `L` with `L.length ≤ Fintype.card V / 2`! -/
theorem uncond_clean_gallai_of_triangleFreeCactus_GE {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hcac : IsCactus (evenSubgraph G)) (htf : IsTriangleFree (evenSubgraph G)) :
    ∃ L : List (PathPiece G), IsCleanDecomp G L ∧ L.length ≤ Fintype.card V / 2 :=
  clean_gallai_of_triangleFreeCactus_GE
    (fun H _ hind => pyber_1996_clean_indep H hind)
    G hcac htf

/-- **Unconditional Erdős #583 for All `IsDeg2Reducible` `G[V_E]` Graphs:**
Every finite simple graph `G` (arbitrary `Δ`!) with `IsDeg2Reducible (evenSubgraph G)` decomposes
into at most `⌈(Fintype.card V : ℚ) / 2⌉₊` edge-disjoint paths! -/
theorem uncond_erdos_583_of_reducible_GE {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hred : IsDeg2Reducible (evenSubgraph G)) :
    ∃ D : Finset G.Subgraph,
      (∀ H ∈ D, Erdos583.IsPathSubgraph H) ∧
      IsDecomposition G D ∧
      D.card ≤ ⌈(Fintype.card V : ℚ) / 2⌉₊ := by
  obtain ⟨L, hclean, hlen⟩ := uncond_clean_gallai_of_reducible_GE G hred
  obtain ⟨D, hP, hDec, hCard⟩ := hclean.1.toFinset_decomp
  refine ⟨D, hP, hDec, ?_⟩
  rw [Erdos583.C6Api.ceil_div_two_eq]
  omega

/-- **Unconditional Erdős #583 for All Triangle-Free Cactus `G[V_E]` Graphs:**
Every finite simple graph `G` (arbitrary `Δ`!) whose even-degree vertices induce a triangle-free
cactus decomposes into at most `⌈(Fintype.card V : ℚ) / 2⌉₊` edge-disjoint paths! -/
theorem uncond_erdos_583_of_triangleFreeCactus_GE {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hcac : IsCactus (evenSubgraph G)) (htf : IsTriangleFree (evenSubgraph G)) :
    ∃ D : Finset G.Subgraph,
      (∀ H ∈ D, Erdos583.IsPathSubgraph H) ∧
      IsDecomposition G D ∧
      D.card ≤ ⌈(Fintype.card V : ℚ) / 2⌉₊ :=
  uncond_erdos_583_of_reducible_GE G
    (isDeg2Reducible_of_triangleFreeCactus (evenSubgraph G) hcac htf)

end Erdos583.C1TriFreeUncond
