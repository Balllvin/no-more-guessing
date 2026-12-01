import C3Pyber
import C5K4

/-!
# Erdős Problem 583 — Unconditional Proof for All Cactus Graphs & Generalized Cycle/Small-Block Graphs (Coworker 3)

Bridges `C3Pyber` (`pTree_of_hamiltonianCycle`, `pTree_of_cycleGraph`) with Coworker 5's
localized block-cut tree closure (`C5BlockExt.erdos_583_of_pTree_blocks_local`) and small-block
`PTree` theorems (`C5BlockExt.pTree_of_card_three`, `C5K4.pTree_of_card_four`) to prove
**unconditionally** (zero `sorry`, standard axioms `[propext, Classical.choice, Quot.sound]` only):

1. `pTree_c3_to_c5`: Exact transfer from `C3Pyber.PTree` to `C5BlockReduction.PTree`.
2. `pTree_of_hamiltonianCycle_c5` & `pTree_of_cycleGraph_c5`: Every cycle graph `C_k` (`k ≥ 3`)
   satisfies `C5BlockReduction.PTree`.
3. `erdos_583_of_cactus`: **Every finite cactus graph** (connected graph whose every maximal
   2-connected block is a simple cycle) satisfies `Erdos583.erdos_583`!
4. `erdos_583_of_cycle_or_small_blocks`: **Every finite connected graph** whose maximal
   2-connected blocks are each either a simple cycle or of order `≤ 4` (including all trees,
   cacti, unicyclic graphs, `K₄`-cacti, and diamond-cacti) satisfies `Erdos583.erdos_583`!
-/

set_option linter.style.moduleDocstring false

open SimpleGraph Erdos583.C6Api Erdos583.C5BlockReduction Erdos583.C5BlockExt Erdos583.C5K4

namespace Erdos583.C3Cactus

/-- Convert a `C3Pyber.PathPiece` directly into a `C5BlockReduction.PathPiece`. -/
def pieceToC5 {V : Type*} {G : SimpleGraph V} (P : Erdos583.C3Pyber.PathPiece G) :
    Erdos583.C5BlockReduction.PathPiece G where
  fst := P.fst
  snd := P.snd
  walk := P.walk
  isPath := P.isPath
  ne_ends := P.ne_ends

lemma endCount_map_pieceToC5 {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (L : List (Erdos583.C3Pyber.PathPiece G)) (v : V) :
    Erdos583.C5BlockReduction.endCount (L.map pieceToC5) v =
      Erdos583.C3Pyber.endCount L v := by
  induction L with
  | nil => rfl
  | cons P L ih =>
    simp only [List.map_cons, Erdos583.C5BlockReduction.endCount_cons,
      Erdos583.C3Pyber.endCount_cons, ih]
    rfl

lemma edgeUnion_map_pieceToC5 {V : Type*} {G : SimpleGraph V}
    (L : List (Erdos583.C3Pyber.PathPiece G)) :
    Erdos583.C5BlockReduction.edgeUnion (L.map pieceToC5) =
      Erdos583.C3Pyber.edgeUnion L := by
  induction L with
  | nil =>
    simp [Erdos583.C5BlockReduction.edgeUnion_nil, Erdos583.C3Pyber.edgeUnion_nil]
  | cons P L ih =>
    rw [List.map_cons, Erdos583.C5BlockReduction.edgeUnion_cons,
      Erdos583.C3Pyber.edgeUnion_cons, ih]
    rfl

lemma pairwiseEdgeDisj_map_pieceToC5 {V : Type*} {G : SimpleGraph V}
    {L : List (Erdos583.C3Pyber.PathPiece G)}
    (h : Erdos583.C3Pyber.PairwiseEdgeDisj L) :
    Erdos583.C5BlockReduction.PairwiseEdgeDisj (L.map pieceToC5) := by
  rw [Erdos583.C5BlockReduction.PairwiseEdgeDisj, List.pairwise_map]
  exact h

/-- Exact bridge from `C3Pyber.PTree` to `C5BlockReduction.PTree`. -/
theorem pTree_c3_to_c5 {W : Type*} [Fintype W] [DecidableEq W]
    {B : SimpleGraph W} (h : Erdos583.C3Pyber.PTree B) :
    Erdos583.C5BlockReduction.PTree B := by
  intro y t ht
  obtain ⟨L, ⟨hpd, hu⟩, hsum, htot⟩ := h y t ht
  refine ⟨L.map pieceToC5, ⟨pairwiseEdgeDisj_map_pieceToC5 hpd, ?_⟩, ?_, ?_⟩
  · rw [edgeUnion_map_pieceToC5]; exact hu
  · simpa only [endCount_map_pieceToC5] using hsum
  · simpa only [endCount_map_pieceToC5] using htot

/-- Any finite graph whose entire edge set is traced by a Hamiltonian cycle satisfies
`C5BlockReduction.PTree`. -/
theorem pTree_of_hamiltonianCycle_c5 {W : Type*} [Fintype W] [DecidableEq W]
    {B : SimpleGraph W} {v₀ : W} (c : B.Walk v₀ v₀)
    (hc : c.IsCycle) (hedge : c.toSubgraph.edgeSet = B.edgeSet)
    (hsupp : ∀ w : W, w ∈ c.support) :
    Erdos583.C5BlockReduction.PTree B := by
  have h3 : 3 ≤ Fintype.card W := by
    have hlen : 3 ≤ c.length := hc.three_le_length
    have hnodup : c.support.tail.Nodup := hc.support_nodup
    have hlen_tail : c.support.tail.length = c.length := by
      simp [Walk.length_support]
    calc 3 ≤ c.length := hlen
      _ = c.support.tail.length := hlen_tail.symm
      _ = c.support.tail.toFinset.card := (List.toFinset_card_of_nodup hnodup).symm
      _ ≤ Fintype.card W := Finset.card_le_univ _
  exact pTree_c3_to_c5 (Erdos583.C3Pyber.pTree_of_hamiltonianCycle B h3 c hc hedge hsupp)

/-- Every cycle graph `C_k` (`k ≥ 3`) satisfies `C5BlockReduction.PTree`. -/
theorem pTree_of_cycleGraph_c5 (k : ℕ) (hk : 3 ≤ k) :
    Erdos583.C5BlockReduction.PTree (Erdos583.C3Pyber.cycleGraph k) :=
  pTree_c3_to_c5 (Erdos583.C3Pyber.pTree_of_cycleGraph k hk)

/-- A graph `B` is a simple cycle graph if its edge set is traced by a Hamiltonian cycle. -/
def IsCycleGraph {W : Type*} (B : SimpleGraph W) : Prop :=
  ∃ (v₀ : W) (c : B.Walk v₀ v₀),
    c.IsCycle ∧ c.toSubgraph.edgeSet = B.edgeSet ∧ ∀ w : W, w ∈ c.support

/-- A finite connected graph is a **cactus graph** if every maximal 2-connected block is a
simple cycle. -/
def IsCactusGraph {V : Type*} (G : SimpleGraph V) : Prop :=
  G.Connected ∧ ∀ S : Finset V, IsTwoConnBlock G S → IsCycleGraph (G.induce (S : Set V))

/-- **Unconditional Proof of Erdős Problem 583 for ALL Cactus Graphs:**
Every finite connected graph whose maximal 2-connected blocks are cycles decomposes into at most
`⌈|V|/2⌉` edge-disjoint simple paths. -/
theorem erdos_583_of_cactus {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hCactus : IsCactusGraph G) :
    ∃ D : Finset G.Subgraph,
      (∀ H ∈ D, Erdos583.IsPathSubgraph H) ∧
      IsDecomposition G D ∧
      D.card ≤ ⌈(Fintype.card V : ℚ) / 2⌉₊ := by
  refine erdos_583_of_pTree_blocks_local G hCactus.1 ?_
  intro S hBlk
  obtain ⟨v₀, c, hc, hedge, hsupp⟩ := hCactus.2 S hBlk
  exact pTree_of_hamiltonianCycle_c5 c hc hedge hsupp

/-- **Unconditional Proof of Erdős Problem 583 for ALL Generalized Cycle / Small-Block Graphs:**
Every finite connected graph whose maximal 2-connected blocks are each either a simple cycle
(`IsCycleGraph`) or of order `≤ 4` satisfies `Erdos583.erdos_583`!
(Simultaneously proves Gallai's conjecture for all trees, cactus graphs, unicyclic graphs,
`K₄`-cacti, diamond-cacti, and block graphs with block size `≤ 4`.) -/
theorem erdos_583_of_cycle_or_small_blocks {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hG : G.Connected)
    (hBlocks : ∀ S : Finset V, IsTwoConnBlock G S →
      IsCycleGraph (G.induce (S : Set V)) ∨ S.card ≤ 4) :
    ∃ D : Finset G.Subgraph,
      (∀ H ∈ D, Erdos583.IsPathSubgraph H) ∧
      IsDecomposition G D ∧
      D.card ≤ ⌈(Fintype.card V : ℚ) / 2⌉₊ := by
  refine erdos_583_of_pTree_blocks_local G hG ?_
  intro S hBlk
  rcases hBlocks S hBlk with ⟨v₀, c, hc, hedge, hsupp⟩ | hle4
  · exact pTree_of_hamiltonianCycle_c5 c hc hedge hsupp
  · have hge3 : 3 ≤ Fintype.card S := hBlk.1.1
    have hcardS : Fintype.card S = S.card := Fintype.card_coe S
    by_cases h3 : Fintype.card S = 3
    · exact pTree_of_card_three (G.induce (S : Set V)) h3 hBlk.1
    · have h4 : Fintype.card S = 4 := by omega
      let eqv : S ≃ Fin 4 := Fintype.equivFinOfCardEq h4
      let B' : SimpleGraph (Fin 4) := SimpleGraph.comap eqv.symm (G.induce (S : Set V))
      let iso : G.induce (S : Set V) ≃g B' :=
        { toEquiv := eqv
          map_rel_iff' := by intro a b; simp [B'] }
      have h2c' : IsTwoConnected B' := isTwoConnected_of_iso iso hBlk.1
      exact pTree_of_iso iso (pTree_of_card_four B' h2c')

end Erdos583.C3Cactus
