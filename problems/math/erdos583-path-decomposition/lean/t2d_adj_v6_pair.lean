import T2DHallAdjBase
import T2DExcAttachBase
import T2SingleV6Complete

/-!
# Erdős Problem 583 — First Non-Independent `Δ ≤ 6` Frontier: Unconditional Adjacent Degree-6 Pair (`T2DAdjV6Pair`)

**100% UNCONDITIONAL, ZERO-HYPOTHESIS, ZERO-`sorry`, ZERO-`maxHeartbeats` PROOF** of Gallai's
Conjecture (plus the even-`n` floor `n / 2` bound!) for EVERY connected finite simple graph `G`
with maximum degree `Δ(G) ≤ 6` and TWO ADJACENT degree-6 vertices `v₁ ~ v₂` (`V₆(G) = {v₁, v₂}`):

1. **Full `HalfClean` on `H = G - s(v₁, v₂)` (`halfClean_del_adj_v6_edge`):**
   Deleting `s(v₁, v₂)` drops BOTH `v₁` and `v₂` to degree `5`, so `Δ(H) ≤ 5`. Since `G` is
   connected, every connected component of `H` contains `v₁` or `v₂`, hence has `≥ 6` vertices,
   hence is NOT a Bonamy–Perrett exception `{K₃, K₅, K₅ - e}`. Snapping onto Delta<=5 stage
   (`T2SingleV6Complete.h1HalfCleanExcHyp_proved`) yields FULL zero-exception `HalfClean H`!
2. **All Odd-Order Graphs (`singleV6Goal_adj_v6_pair_odd`):**
   `HalfClean H` on `V_E(H)` produces `L_H` with `L_H.length ≤ (|V| - 1) / 2`. Prepending the
   1-edge path `s(v₁, v₂)` immediately gives `L.length ≤ (|V| + 1) / 2`!
3. **All Even-Order Graphs with `k(v₁) ≤ 2` (`singleV6Goal_adj_v6_pair_even_k_le2`):**
   In `H = G - s(v₁, v₂)`, `v₁` has at most ONE even neighbor `u₁` (`|E₁| ≤ 1`).
   - If `E₁ = ∅`: apply `HalfClean H` to `V_E(H)` and absorb `s(v₁, v₂)` via
     `C1LocalPivot.local_absorb_uncovered_edge_of_sub` with `+0` paths (`L.length ≤ |V| / 2`).
   - If `E₁ = {u₁}`: `|V_E(H)| = 2m` is even, so `B₀ = (V_E(H)).erase u₁` has ODD size `2m - 1`!
     Applying `HalfClean H` to `B₀` gives `|B₀ ∩ evenSupport H L_H| ≤ m - 1`:
     - If `u₁ ∉ evenSupport H L_H`: `L_H.length ≤ |V| / 2 - 1`, so prepending `[s(v₁, v₂)]` gives `≤ |V| / 2`!
     - If `u₁ ∈ evenSupport H L_H`: `L_H.length ≤ |V| / 2` AND `endCount L_H u₁ = 2 ≥ 1`, so
       `local_absorb_uncovered_edge_of_sub` absorbs `s(v₁, v₂)` with `+0` paths (`L.length ≤ |V| / 2`)!
4. **All Even-Order Graphs with `k(v₁) ≥ 3` (`singleV6Goal_adj_v6_pair_even_k_ge3`):**
   In `H₁ = deleteVertexEdges G v₁`, `deg_{H₁}(v₂) = 5` so `Δ(H₁) ≤ 5`!
   - Any `exc_full` component of `H₁` is closed unconditionally via `T2DExcAttachBase.adjV6_of_exc_attach`
     (which reduces to an odd-order `|V₆| ≤ 1` graph sealed by `T2SingleV6Complete.singleV6Goal_uncond`!).
   - Otherwise `T2DHallAdjBase.hall_lift_deg6_one_deg6_even_nbr` forces `v₂ ∈ E ⊆ ext_v` (since `1 ≤ need`
     in all 4 branches!), keeping every vertex of `rest` at degree `≤ 5` and lifting `L_H` cleanly!

Exports:
- `Erdos583.T2DAdjV6Pair.halfClean_del_adj_v6_edge`
- `Erdos583.T2DAdjV6Pair.singleV6Goal_of_adj_v6_pair`
- `Erdos583.T2DAdjV6Pair.erdos_583_of_maxDeg6_adj_v6_pair_pathList`
- `Erdos583.T2DAdjV6Pair.erdos_583_of_maxDeg6_adj_v6_pair`
- `Erdos583.T2DAdjV6Pair.singleV6Goal_of_maxDeg6_card_v6_le_two_of_indep`
-/

namespace Erdos583.T2DAdjV6Pair

open SimpleGraph
open Erdos583.C6Api
open Erdos583.C5BlockReduction
open Erdos583.C5BlockExt
open Erdos583.C6AllOdd
open Erdos583.C5CleanPair
open Erdos583.C1LocalPivot
open Erdos583.C3BPReductions
open Erdos583.C3BPComponentAssembly
open Erdos583.C5TriFreeCactusPTree
open Erdos583.C3HalfCleanMasterSkeleton
open Erdos583.C3H2BookProofs7And8
open Erdos583.C3H2Deg6Lifts
open Erdos583.C3H2SingleV6Complete
open Erdos583.C3SingleV6C1C3
open Erdos583.T2SingleV6Complete
open Erdos583.T2DHallAdjBase
open Erdos583.T2DExcAttachBase

/- ## Section 1: Single-Edge Deletion `H = G - s(v₁, v₂)` and Full `HalfClean H` -/

/-- Exact degree identities after deleting a single edge `s(v₁, v₂)`. -/
private lemma degree_delSingleEdge {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {v₁ v₂ : V} (hadj : G.Adj v₁ v₂)
    [DecidableRel (delEdges G {s(v₁, v₂)}).Adj] :
    (delEdges G {s(v₁, v₂)}).degree v₁ + 1 = G.degree v₁ ∧
    (delEdges G {s(v₁, v₂)}).degree v₂ + 1 = G.degree v₂ ∧
    ∀ z : V, z ≠ v₁ → z ≠ v₂ → (delEdges G {s(v₁, v₂)}).degree z = G.degree z := by
  let H := delEdges G {s(v₁, v₂)}
  have hN1 : H.neighborFinset v₁ = (G.neighborFinset v₁).erase v₂ := by
    ext x; rw [mem_neighborFinset, Finset.mem_erase, mem_neighborFinset]
    simp only [H, delEdges, Set.mem_singleton_iff]
    constructor
    · rintro ⟨h1x, hne⟩; exact ⟨fun hx2 => hne (by subst hx2; rfl), h1x⟩
    · rintro ⟨hx2, h1x⟩
      refine ⟨h1x, fun heq => ?_⟩
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨_, rfl⟩ | ⟨h1, _⟩
      · exact hx2 rfl
      · exact hadj.ne h1
  have hN2 : H.neighborFinset v₂ = (G.neighborFinset v₂).erase v₁ := by
    ext x; rw [mem_neighborFinset, Finset.mem_erase, mem_neighborFinset]
    simp only [H, delEdges, Set.mem_singleton_iff]
    constructor
    · rintro ⟨h2x, hne⟩; exact ⟨fun hx1 => hne (by subst hx1; exact Sym2.eq_swap), h2x⟩
    · rintro ⟨hx1, h2x⟩
      refine ⟨h2x, fun heq => ?_⟩
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨h1, _⟩ | ⟨_, rfl⟩
      · exact hadj.ne h1.symm
      · exact hx1 rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [← H.card_neighborFinset_eq_degree, ← G.card_neighborFinset_eq_degree, hN1]
    exact Finset.card_erase_add_one ((mem_neighborFinset G v₁ v₂).mpr hadj)
  · rw [← H.card_neighborFinset_eq_degree, ← G.card_neighborFinset_eq_degree, hN2]
    exact Finset.card_erase_add_one ((mem_neighborFinset G v₂ v₁).mpr hadj.symm)
  · intro z hz1 hz2
    rw [← H.card_neighborFinset_eq_degree, ← G.card_neighborFinset_eq_degree]
    congr 1; ext x; rw [mem_neighborFinset, mem_neighborFinset]
    simp only [H, delEdges, Set.mem_singleton_iff]
    refine ⟨fun h => h.1, fun h => ⟨h, fun heq => ?_⟩⟩
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨rfl, _⟩ | ⟨rfl, _⟩
    · exact hz1 rfl
    · exact hz2 rfl

/-- Deleting one edge `s(v₁, v₂)` from a connected graph leaves every vertex reachable in
`H = delEdges G {s(v₁, v₂)}` from EITHER `v₁` OR `v₂`. -/
private lemma reachable_v1_or_v2_delSingleEdge {V : Type*} {G : SimpleGraph V}
    (hconn : G.Connected) {v₁ v₂ : V} (x : V) :
    (delEdges G {s(v₁, v₂)}).Reachable x v₁ ∨ (delEdges G {s(v₁, v₂)}).Reachable x v₂ := by
  obtain ⟨p⟩ := hconn x v₁
  have hrec : ∀ {a b : V} (w : G.Walk a b), b = v₁ →
      (delEdges G {s(v₁, v₂)}).Reachable a v₁ ∨ (delEdges G {s(v₁, v₂)}).Reachable a v₂ := by
    intro a b w
    induction w with
    | @nil u =>
      intro huv; subst huv; exact Or.inl (SimpleGraph.Reachable.refl _)
    | @cons u y _ huy rest ih =>
      intro hbv
      by_cases he : s(u, y) = s(v₁, v₂)
      · rw [Sym2.eq_iff] at he
        rcases he with ⟨rfl, _⟩ | ⟨rfl, _⟩
        · exact Or.inl (SimpleGraph.Reachable.refl _)
        · exact Or.inr (SimpleGraph.Reachable.refl _)
      · have huyH : (delEdges G {s(v₁, v₂)}).Adj u y := ⟨huy, he⟩
        rcases ih hbv with h1 | h2
        · exact Or.inl (huyH.reachable.trans h1)
        · exact Or.inr (huyH.reachable.trans h2)
  exact hrec p rfl

/-- **Full Zero-Exception `HalfClean` on `H = delEdges G {s(v₁, v₂)}`:**
When `G` is connected with `V₆(G) = {v₁, v₂}` and `G.Adj v₁ v₂`, every component of `H`
contains `v₁` or `v₂` (degree `5` in `H`, hence `≥ 6` vertices!), so NO component of `H` is a
Bonamy–Perrett exception and `HalfClean H` holds unconditionally! -/
theorem halfClean_del_adj_v6_edge {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {v₁ v₂ : V} (hconn : G.Connected)
    (hd1 : G.degree v₁ = 6) (hd2 : G.degree v₂ = 6) (hadj : G.Adj v₁ v₂)
    (hother : ∀ w : V, w ≠ v₁ → w ≠ v₂ → G.degree w ≤ 5)
    [DecidableRel (delEdges G {s(v₁, v₂)}).Adj] :
    HalfClean (delEdges G {s(v₁, v₂)}) := by
  classical
  let H := delEdges G {s(v₁, v₂)}
  obtain ⟨hdH1, hdH2, hdHother⟩ := degree_delSingleEdge G hadj
  change H.degree v₁ + 1 = G.degree v₁ at hdH1
  change H.degree v₂ + 1 = G.degree v₂ at hdH2
  have hHΔ : ∀ w : V, H.degree w ≤ 5 := fun w => by
    by_cases hw1 : w = v₁
    · subst hw1; omega
    · by_cases hw2 : w = v₂
      · subst hw2; omega
      · rw [hdHother w hw1 hw2]; exact hother w hw1 hw2
  have hcomp_H1 : ∀ c : H.ConnectedComponent,
      HalfCleanExc (H.induce {x : V | H.connectedComponentMk x = c}) := fun c =>
    halfCleanExc_of_H1 h1HalfCleanExcHyp_proved _ (connected_induce_component c)
      (fun x => by rw [degree_induce_component c x]; exact hHΔ x.1)
  have hcomp_not_exc : ∀ c : H.ConnectedComponent,
      ¬ IsBPException (H.induce {x : V | H.connectedComponentMk x = c}) := by
    intro c hexc
    let S_c : Set V := {x : V | H.connectedComponentMk x = c}
    let H_c := H.induce S_c
    have hcard_ge6 : 6 ≤ Fintype.card S_c := by
      obtain ⟨x₀, hx₀⟩ := c.exists_rep
      have hdeg5_mem : ∃ z : S_c, H_c.degree z = 5 := by
        rcases reachable_v1_or_v2_delSingleEdge hconn x₀ with hr1 | hr2
        · have hv1_c : H.connectedComponentMk v₁ = c := (ConnectedComponent.sound hr1).symm.trans hx₀
          refine ⟨⟨v₁, hv1_c⟩, ?_⟩
          rw [degree_induce_component c ⟨v₁, hv1_c⟩]; dsimp only; omega
        · have hv2_c : H.connectedComponentMk v₂ = c := (ConnectedComponent.sound hr2).symm.trans hx₀
          refine ⟨⟨v₂, hv2_c⟩, ?_⟩
          rw [degree_induce_component c ⟨v₂, hv2_c⟩]; dsimp only; omega
      obtain ⟨z, hz5⟩ := hdeg5_mem
      have hsub : insert z (H_c.neighborFinset z) ⊆ Finset.univ := Finset.subset_univ _
      have hle := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem (H_c.notMem_neighborFinset_self z),
        H_c.card_neighborFinset_eq_degree, hz5, Finset.card_univ] at hle
      exact hle
    rcases card_of_isBPException hexc with h3 | h5 <;> (dsimp only [S_c] at hcard_ge6; omega)
  intro B₀ hB₀
  obtain ⟨L, _, hclean, _, _, hbound⟩ := halfCleanExc_of_components H B₀ hB₀ hcomp_H1
  have hzero : (Finset.univ.filter (fun c : H.ConnectedComponent =>
      IsExcFull (H.induce {x : V | H.connectedComponentMk x = c})
        (Finset.univ.filter (fun x : {x : V | H.connectedComponentMk x = c} => x.1 ∈ B₀)))).card = 0 :=
    Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr (fun c _ h => hcomp_not_exc c h.1))
  dsimp only at hbound
  rw [hzero, Nat.add_zero] at hbound
  exact ⟨L, hclean, hbound⟩

/-- Helper: prepend the single-edge path `s(v₁, v₂)` to a mapped decomposition of
`H = delEdges G {s(v₁, v₂)}`, yielding a decomposition of `G` with length `L_H.length + 1`. -/
private lemma prepend_single_edge_decomp {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {v₁ v₂ : V} (hadj : G.Adj v₁ v₂)
    {L_H : List (PathPiece (delEdges G {s(v₁, v₂)}))}
    (hdec_H : IsPathListDecomp (delEdges G {s(v₁, v₂)}) L_H) :
    ∃ L : List (PathPiece G), IsPathListDecomp G L ∧ L.length = L_H.length + 1 := by
  let H := delEdges G {s(v₁, v₂)}
  have hle : H ≤ G := delEdges_le G _
  let L_map : List (PathPiece G) := L_H.map (PathPiece.map (homLe hle) (homLe_injective hle))
  have hpd : PairwiseEdgeDisj L_map := hdec_H.1.map _ _
  have hu : edgeUnion L_map = G.edgeSet \ {s(v₁, v₂)} := by
    rw [edgeUnion_map, hdec_H.2, delEdges_edgeSet]
    ext e; simp only [Set.mem_image]
    constructor
    · rintro ⟨e₀, he₀, rfl⟩
      have heq : Sym2.map (homLe hle) e₀ = e₀ := by induction e₀ using Sym2.ind with | _ a b => rfl
      rwa [heq]
    · intro he; exact ⟨e, he, by induction e using Sym2.ind with | _ a b => rfl⟩
  let P_e : PathPiece G :=
    ⟨v₁, v₂, Walk.cons hadj Walk.nil, Walk.IsPath.cons Walk.IsPath.nil (by simp [hadj.ne]), hadj.ne⟩
  have hPe_edge : P_e.walk.toSubgraph.edgeSet = {s(v₁, v₂)} := by
    ext e; simp [P_e]
  refine ⟨P_e :: L_map, ⟨?_, ?_⟩, by simp [L_map]⟩
  · rw [PairwiseEdgeDisj, List.pairwise_cons]
    refine ⟨fun Q hQ => ?_, hpd⟩
    rw [Set.disjoint_left, hPe_edge]
    intro e he1 heQ
    rw [Set.mem_singleton_iff] at he1
    have hmem : e ∈ edgeUnion L_map := Set.mem_iUnion₂.mpr ⟨Q, hQ, heQ⟩
    rw [hu, Set.mem_sdiff, Set.mem_singleton_iff] at hmem
    exact hmem.2 he1
  · rw [edgeUnion_cons, hPe_edge, hu]
    ext e; simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_sdiff]
    constructor
    · rintro (rfl | ⟨he, _⟩); exact hadj; exact he
    · intro he; by_cases h : e = s(v₁, v₂); exact Or.inl h; exact Or.inr ⟨he, h⟩

/-- Helper: map a clean decomposition `L_H` of `H = delEdges G {s(v₁, v₂)}` into `G` and absorb
`s(v₁, v₂)` via `local_absorb_uncovered_edge_of_sub` with ZERO new paths (`L.length = L_H.length`). -/
private lemma absorb_adj_v6_edge_zero_cost {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {v₁ v₂ : V} (hadj : G.Adj v₁ v₂)
    {L_H : List (PathPiece (delEdges G {s(v₁, v₂)}))}
    (hdec_H : IsPathListDecomp (delEdges G {s(v₁, v₂)}) L_H)
    (hv2_pos : 1 ≤ endCount L_H v₂)
    (hnb_pos : ∀ w : V, (delEdges G {s(v₁, v₂)}).Adj v₁ w → 1 ≤ endCount L_H w) :
    ∃ L : List (PathPiece G), IsPathListDecomp G L ∧ L.length = L_H.length := by
  let H := delEdges G {s(v₁, v₂)}
  have hle : H ≤ G := delEdges_le G _
  let L_map : List (PathPiece G) := L_H.map (PathPiece.map (homLe hle) (homLe_injective hle))
  have hpd : PairwiseEdgeDisj L_map := hdec_H.1.map _ _
  have hend : ∀ z : V, endCount L_map z = endCount L_H z :=
    fun z => endCount_map_apply (homLe hle) (homLe_injective hle) L_H z
  have hu : edgeUnion L_map = H.edgeSet := by
    rw [edgeUnion_map, hdec_H.2]
    ext e; simp only [Set.mem_image]
    constructor
    · rintro ⟨e₀, he₀, rfl⟩
      have heq : Sym2.map (homLe hle) e₀ = e₀ := by induction e₀ using Sym2.ind with | _ a b => rfl
      rwa [heq]
    · intro he; exact ⟨e, he, by induction e using Sym2.ind with | _ a b => rfl⟩
  have hnotH : ¬ H.Adj v₁ v₂ := fun h => h.2 rfl
  obtain ⟨L, hlen, hpdL, huL, _, _, _⟩ :=
    local_absorb_uncovered_edge_of_sub L_map hpd hu v₁ v₂ hadj hnotH
      (by rw [hend]; exact hv2_pos) (fun w hw => by rw [hend]; exact hnb_pos w hw)
  refine ⟨L, ⟨hpdL, ?_⟩, by rw [hlen]; simp [L_map]⟩
  rw [huL, delEdges_edgeSet]
  ext e; simp only [Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff]
  constructor
  · rintro (rfl | ⟨he, _⟩); exact hadj; exact he
  · intro he; by_cases h : e = s(v₁, v₂); exact Or.inl h; exact Or.inr ⟨he, h⟩

/- ## Section 2: Case 1 (`Odd |V|`) and Case 2 (`Even |V| ∧ k(v₁) ≤ 2`) -/

/-- **Case 1 (All Odd-Order Adjacent-`V₆` Graphs):**
When `|V|` is odd, `HalfClean H` gives `L_H.length ≤ (|V| - 1) / 2`, so prepending the single
1-edge path `s(v₁, v₂)` immediately gives `L.length ≤ (|V| + 1) / 2`! -/
private theorem singleV6Goal_adj_v6_pair_odd {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {v₁ v₂ : V} (hconn : G.Connected) (hodd : Odd (Fintype.card V))
    (hd1 : G.degree v₁ = 6) (hd2 : G.degree v₂ = 6) (hadj : G.Adj v₁ v₂)
    (hother : ∀ w : V, w ≠ v₁ → w ≠ v₂ → G.degree w ≤ 5) :
    SingleV6Goal G := by
  classical
  let H := delEdges G {s(v₁, v₂)}
  have hHC : HalfClean H := halfClean_del_adj_v6_edge hconn hd1 hd2 hadj hother
  let evenH := Finset.univ.filter (fun w : V => Even (H.degree w))
  obtain ⟨L_H, hclean_H, hhalf_H⟩ := hHC evenH (fun w hw => (Finset.mem_filter.mp hw).2)
  have hsub_es : evenSupport H L_H ⊆ evenH ∩ evenSupport H L_H := fun w hw =>
    Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ w, (mem_evenSupport.mp hw).1⟩, hw⟩
  have hS_le : 2 * (evenSupport H L_H).card ≤ evenH.card := by
    have := Finset.card_le_card hsub_es; omega
  have hlen_H := two_mul_length_of_clean hclean_H
  have hpart : (Finset.univ.filter (fun w : V => Odd (H.degree w))).card + evenH.card = Fintype.card V := by
    have hdisj : Disjoint (Finset.univ.filter (fun w : V => Odd (H.degree w))) evenH := by
      rw [Finset.disjoint_filter]; intro w _ ho he; exact (Nat.not_even_iff_odd.mpr ho) he
    have hunion : Finset.univ.filter (fun w : V => Odd (H.degree w)) ∪ evenH = Finset.univ := by
      ext w; simp only [evenH, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact (Nat.even_or_odd (H.degree w)).symm
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ]
  obtain ⟨L, hdecL, hlenL⟩ := prepend_single_edge_decomp hadj hclean_H.1
  rcases hodd with ⟨m, hm⟩
  refine ⟨L, hdecL, by omega, fun hev => absurd hev (Nat.not_even_iff_odd.mpr ⟨m, hm⟩)⟩

/-- **Case 2 (All Even-Order Adjacent-`V₆` Graphs with `k(v₁) ≤ 2`):**
Uses the exact parity-flip trick on `B₀ = (V_E(H)).erase u₁` combined with zero-cost absorption
`C1LocalPivot.local_absorb_uncovered_edge_of_sub`! -/
private theorem singleV6Goal_adj_v6_pair_even_k_le2 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {v₁ v₂ : V} (hconn : G.Connected) (heven : Even (Fintype.card V))
    (hd1 : G.degree v₁ = 6) (hd2 : G.degree v₂ = 6) (hadj : G.Adj v₁ v₂)
    (hother : ∀ w : V, w ≠ v₁ → w ≠ v₂ → G.degree w ≤ 5)
    (hk2 : ((G.neighborFinset v₁).filter (fun w => Even (G.degree w))).card ≤ 2) :
    SingleV6Goal G := by
  classical
  let H := delEdges G {s(v₁, v₂)}
  have hHC : HalfClean H := halfClean_del_adj_v6_edge hconn hd1 hd2 hadj hother
  obtain ⟨hdH1, hdH2, hdHother⟩ := degree_delSingleEdge G hadj
  change H.degree v₁ + 1 = G.degree v₁ at hdH1
  change H.degree v₂ + 1 = G.degree v₂ at hdH2
  have hv2_oddH : Odd (H.degree v₂) := ⟨2, by omega⟩
  let evenH := Finset.univ.filter (fun w : V => Even (H.degree w))
  let oddH := Finset.univ.filter (fun w : V => Odd (H.degree w))
  have hpart : oddH.card + evenH.card = Fintype.card V := by
    have hdisj : Disjoint oddH evenH := by
      rw [Finset.disjoint_filter]; intro w _ ho he; exact (Nat.not_even_iff_odd.mpr ho) he
    have hunion : oddH ∪ evenH = Finset.univ := by
      ext w; simp only [oddH, evenH, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact (Nat.even_or_odd (H.degree w)).symm
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ]
  have hoddH_ev : Even oddH.card := even_card_oddVerts H
  -- `E₁ := N_H(v₁) ∩ V_E(H)` has size `≤ 1` (since `v₂` is already counted in `k(v₁) ≤ 2`!)
  let E₁ := (H.neighborFinset v₁).filter (fun w => Even (H.degree w))
  have hE1_card_le1 : E₁.card ≤ 1 := by
    let EG := (G.neighborFinset v₁).filter (fun w => Even (G.degree w))
    have hv2_EG : v₂ ∈ EG := Finset.mem_filter.mpr
      ⟨(mem_neighborFinset G v₁ v₂).mpr hadj, by rw [hd2]; exact ⟨3, rfl⟩⟩
    have hsub : E₁ ⊆ EG.erase v₂ := by
      intro w hw
      simp only [E₁, EG, Finset.mem_filter, Finset.mem_erase, mem_neighborFinset] at hw ⊢
      have hwv1 : w ≠ v₁ := hw.1.1.ne.symm
      have hwv2 : w ≠ v₂ := fun h => by subst h; exact hw.1.2 rfl
      refine ⟨hwv2, hw.1.1, ?_⟩
      rw [← hdHother w hwv1 hwv2]; exact hw.2
    have h1 := Finset.card_le_card hsub
    have h2 := Finset.card_erase_add_one hv2_EG
    dsimp only [EG] at h1 h2; omega
  by_cases hE1_empty : E₁ = ∅
  · -- Subcase 2a: All 5 neighbors of `v₁` in `H` are ODD!
    obtain ⟨L_H, hclean_H, hhalf_H⟩ := hHC evenH (fun w hw => (Finset.mem_filter.mp hw).2)
    have hsub_es : evenSupport H L_H ⊆ evenH ∩ evenSupport H L_H := fun w hw =>
      Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ w, (mem_evenSupport.mp hw).1⟩, hw⟩
    have hS_le : 2 * (evenSupport H L_H).card ≤ evenH.card := by
      have := Finset.card_le_card hsub_es; omega
    have hlen_H := two_mul_length_of_clean hclean_H
    have hnb_pos : ∀ w : V, H.Adj v₁ w → 1 ≤ endCount L_H w := by
      intro w hw
      have hodd_w : Odd (H.degree w) := by
        by_contra hno
        have hev_w : Even (H.degree w) := Nat.not_odd_iff_even.mp hno
        have hm : w ∈ E₁ := Finset.mem_filter.mpr ⟨(mem_neighborFinset H v₁ w).mpr hw, hev_w⟩
        rw [hE1_empty] at hm; exact Finset.notMem_empty w hm
      rw [hclean_H.2.1 w hodd_w]
    obtain ⟨L, hdecL, hlenL⟩ := absorb_adj_v6_edge_zero_cost hadj hclean_H.1
      (by rw [hclean_H.2.1 v₂ hv2_oddH]) hnb_pos
    have hle : L.length ≤ Fintype.card V / 2 := by
      change 2 * L_H.length = oddH.card + 2 * (evenSupport H L_H).card at hlen_H; omega
    exact ⟨L, hdecL, hle.trans (by omega), fun _ => hle⟩
  · -- Subcase 2b: `E₁ = {u₁}`! Parity-flip on `B₀ = evenH.erase u₁` (`B₀.card = 2m - 1`, ODD!)
    have hE1_card1 : E₁.card = 1 := by
      have hpos : 0 < E₁.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hE1_empty)
      omega
    obtain ⟨u₁, hu₁_eq⟩ := Finset.card_eq_one.mp hE1_card1
    have hu₁_mem : u₁ ∈ E₁ := by rw [hu₁_eq]; simp
    have hu₁_evH : u₁ ∈ evenH := Finset.mem_filter.mpr ⟨Finset.mem_univ u₁, (Finset.mem_filter.mp hu₁_mem).2⟩
    let B₀ := evenH.erase u₁
    have hB0_card : B₀.card + 1 = evenH.card := Finset.card_erase_add_one hu₁_evH
    have hevenH_ev : Even evenH.card := by
      rcases heven with ⟨a, ha⟩; rcases hoddH_ev with ⟨b, hb⟩; exact ⟨a - b, by omega⟩
    obtain ⟨L_H, hclean_H, hhalf_H⟩ := hHC B₀ (fun w hw => (Finset.mem_filter.mp (Finset.mem_of_mem_erase hw)).2)
    have hhalf_tight : 2 * (B₀ ∩ evenSupport H L_H).card + 2 ≤ evenH.card := by
      rcases hevenH_ev with ⟨m, hm⟩; omega
    have hlen_H := two_mul_length_of_clean hclean_H
    change 2 * L_H.length = oddH.card + 2 * (evenSupport H L_H).card at hlen_H
    by_cases hu₁_es : u₁ ∈ evenSupport H L_H
    · -- `endCount L_H u₁ = 2 ≥ 1`, AND `|evenSupport H L_H| ≤ evenH.card / 2` → absorb with +0 paths!
      have hsub : evenSupport H L_H ⊆ insert u₁ (B₀ ∩ evenSupport H L_H) := by
        intro w hw
        by_cases hwu : w = u₁
        · subst hwu; exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (Finset.mem_inter.mpr
            ⟨Finset.mem_erase.mpr ⟨hwu, Finset.mem_filter.mpr ⟨Finset.mem_univ w, (mem_evenSupport.mp hw).1⟩⟩, hw⟩)
      have hc1 := Finset.card_le_card hsub
      have hc2 := Finset.card_insert_le u₁ (B₀ ∩ evenSupport H L_H)
      have hnb_pos : ∀ w : V, H.Adj v₁ w → 1 ≤ endCount L_H w := by
        intro w hw
        by_cases hwu : w = u₁
        · subst hwu; have h2 := (mem_evenSupport.mp hu₁_es).2; omega
        · have hodd_w : Odd (H.degree w) := by
            by_contra hno
            have hev_w : Even (H.degree w) := Nat.not_odd_iff_even.mp hno
            have hm : w ∈ ({u₁} : Finset V) :=
              hu₁_eq ▸ Finset.mem_filter.mpr ⟨(mem_neighborFinset H v₁ w).mpr hw, hev_w⟩
            exact hwu (Finset.mem_singleton.mp hm)
          rw [hclean_H.2.1 w hodd_w]
      obtain ⟨L, hdecL, hlenL⟩ := absorb_adj_v6_edge_zero_cost hadj hclean_H.1
        (by rw [hclean_H.2.1 v₂ hv2_oddH]) hnb_pos
      have hle : L.length ≤ Fintype.card V / 2 := by omega
      exact ⟨L, hdecL, hle.trans (by omega), fun _ => hle⟩
    · -- `u₁ ∉ evenSupport H L_H`, so `L_H.length ≤ |V| / 2 - 1` → prepend `[s(v₁, v₂)]`!
      have hsub : evenSupport H L_H ⊆ B₀ ∩ evenSupport H L_H := by
        intro w hw
        have hwu : w ≠ u₁ := fun h => hu₁_es (h ▸ hw)
        exact Finset.mem_inter.mpr
          ⟨Finset.mem_erase.mpr ⟨hwu, Finset.mem_filter.mpr ⟨Finset.mem_univ w, (mem_evenSupport.mp hw).1⟩⟩, hw⟩
      have hc1 := Finset.card_le_card hsub
      obtain ⟨L, hdecL, hlenL⟩ := prepend_single_edge_decomp hadj hclean_H.1
      have hle : L.length ≤ Fintype.card V / 2 := by omega
      exact ⟨L, hdecL, hle.trans (by omega), fun _ => hle⟩

/- ## Section 3: Case 3 (`Even |V| ∧ 3 ≤ k(v₁)`) via `deleteVertexEdges G v₁` + Forced-`v₂` Hall Lift -/

/-- **Case 3 (All Even-Order Adjacent-`V₆` Graphs with `3 ≤ k(v₁)`):**
Mirrors `C3H2SingleV6Complete.singleV6Goal_of_k_ge_three` at `v = v₁`, using:
- `T2DExcAttachBase.adjV6_of_exc_attach` for any `exc_full` component of `H₁ = deleteVertexEdges G v₁`,
- `T2DHallAdjBase.hall_lift_deg6_one_deg6_even_nbr` (forcing `v₂ ∈ E ⊆ ext_v` in all 4 branches!). -/
private theorem singleV6Goal_adj_v6_pair_even_k_ge3 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {v₁ v₂ : V} (hconn : G.Connected) (heven : Even (Fintype.card V))
    (hd1 : G.degree v₁ = 6) (hd2 : G.degree v₂ = 6) (hadj : G.Adj v₁ v₂)
    (hother : ∀ w : V, w ≠ v₁ → w ≠ v₂ → G.degree w ≤ 5)
    (hk3 : 3 ≤ ((G.neighborFinset v₁).filter (fun w => Even (G.degree w))).card) :
    SingleV6Goal G := by
  classical
  set H := deleteVertexEdges G v₁
  set N := G.neighborFinset v₁
  set E_nbrs := N.filter (fun w => Even (G.degree w))
  set O_nbrs := N.filter (fun w => Odd (G.degree w))
  have hEO_sum : E_nbrs.card + O_nbrs.card = 6 := by
    have hdisj : Disjoint E_nbrs O_nbrs := by
      rw [Finset.disjoint_left]; intro w h1 h2
      exact (Nat.not_even_iff_odd.mpr (Finset.mem_filter.mp h2).2) (Finset.mem_filter.mp h1).2
    have hunion : E_nbrs ∪ O_nbrs = N := by
      ext w; simp only [E_nbrs, O_nbrs, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro h; rcases Nat.even_or_odd (G.degree w) with he | ho; exact Or.inl ⟨h, he⟩; exact Or.inr ⟨h, ho⟩
    rw [← Finset.card_union_of_disjoint hdisj, hunion, G.card_neighborFinset_eq_degree, hd1]
  have hHΔ : ∀ w : V, H.degree w ≤ 5 := fun w => by
    by_cases hw1 : w = v₁
    · subst hw1; rw [deleteVertexEdges_degree_self]; omega
    · by_cases hw2 : w = v₂
      · rw [hw2]
        have hd := deleteVertexEdges_degree_adj G hadj
        change H.degree v₂ + 1 = G.degree v₂ at hd; omega
      · by_cases ha : G.Adj v₁ w
        · have hd := deleteVertexEdges_degree_adj G ha
          change H.degree w + 1 = G.degree w at hd
          have := hother w hw1 hw2; omega
        · have hd := deleteVertexEdges_degree_not_adj G hw1 ha
          change H.degree w = G.degree w at hd
          rw [hd]; exact hother w hw1 hw2
  have hcomp_H1 : ∀ c : H.ConnectedComponent,
      HalfCleanExc (H.induce {x : V | H.connectedComponentMk x = c}) := fun c =>
    halfCleanExc_of_H1 h1HalfCleanExcHyp_proved _ (connected_induce_component c)
      (fun x => by rw [degree_induce_component c x]; exact hHΔ x.1)
  have hnbr_le5 : ∀ w : V, G.Adj v₁ w → w ≠ v₂ → G.degree w ≤ 5 :=
    fun w ha hw2 => hother w ha.ne.symm hw2
  let evenG := C3H2Deg6Lifts.evenVerts G
  have hv1_in : v₁ ∈ evenG := Finset.mem_filter.mpr ⟨Finset.mem_univ v₁, by rw [hd1]; exact ⟨3, rfl⟩⟩
  let B₀ := evenG.erase v₁
  have hB0 : B₀ ⊆ C3H2Deg6Lifts.evenVerts G := Finset.erase_subset v₁ evenG
  have hv1_notB0 : v₁ ∉ B₀ := Finset.notMem_erase v₁ evenG
  let B₀' := B₀ \ insert v₁ N
  let R := B₀ ∩ E_nbrs
  have hv2_R : v₂ ∈ R := by
    refine Finset.mem_inter.mpr ⟨Finset.mem_erase.mpr ⟨hadj.ne.symm,
      Finset.mem_filter.mpr ⟨Finset.mem_univ v₂, by rw [hd2]; exact ⟨3, rfl⟩⟩⟩,
      Finset.mem_filter.mpr ⟨(mem_neighborFinset G v₁ v₂).mpr hadj, by rw [hd2]; exact ⟨3, rfl⟩⟩⟩
  have hB0'_sub : B₀' ⊆ C3H2Deg6Lifts.evenVerts H := by
    intro w hw
    have hwB := (Finset.mem_sdiff.mp hw).1
    have hnot := (Finset.mem_sdiff.mp hw).2
    simp only [Finset.mem_insert, not_or] at hnot
    have hw_ev := (Finset.mem_filter.mp (hB0 hwB)).2
    have hdeg := deleteVertexEdges_degree_not_adj G hnot.1 (fun ha => hnot.2 ((mem_neighborFinset G v₁ w).mpr ha))
    change H.degree w = G.degree w at hdeg
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ w, hdeg ▸ hw_ev⟩
  have hB0_part : B₀.card = B₀'.card + R.card := by
    have hdisj : Disjoint B₀' R := by
      rw [Finset.disjoint_left]; intro w h1 h2
      exact (Finset.mem_sdiff.mp h1).2 (Finset.mem_insert_of_mem (Finset.mem_filter.mp (Finset.mem_inter.mp h2).2).1)
    have hunion : B₀' ∪ R = B₀ := by
      ext w; simp only [B₀', R, E_nbrs, Finset.mem_union, Finset.mem_sdiff, Finset.mem_insert,
        Finset.mem_inter, Finset.mem_filter]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro hwB
        have hwv : w ≠ v₁ := fun h => hv1_notB0 (h ▸ hwB)
        by_cases hwN : w ∈ N
        · exact Or.inr ⟨hwB, hwN, (Finset.mem_filter.mp (hB0 hwB)).2⟩
        · exact Or.inl ⟨hwB, fun h => h.elim hwv hwN⟩
    rw [← hunion, Finset.card_union_of_disjoint hdisj]
  have hR_eq : R = E_nbrs := by
    ext w; simp only [R, B₀, evenG, C3H2Deg6Lifts.evenVerts, E_nbrs, Finset.mem_inter, Finset.mem_erase, Finset.mem_filter]
    constructor
    · rintro ⟨_, hw⟩; exact hw
    · rintro ⟨hwN, hw_ev⟩
      exact ⟨⟨((mem_neighborFinset G v₁ w).mp hwN).ne.symm, Finset.mem_univ _, hw_ev⟩, hwN, hw_ev⟩
  have hR_card : R.card = E_nbrs.card := congrArg Finset.card hR_eq
  have hfinish : ∀ L : List (PathPiece G), IsCleanDecomp G L →
      2 * (B₀ ∩ evenSupport G L).card ≤ B₀.card → SingleV6Goal G := by
    intro L hclean hhalf
    have hsub : evenSupport G L ⊆ insert v₁ (B₀ ∩ evenSupport G L) := by
      intro w hw
      by_cases h : w = v₁
      · subst h; exact Finset.mem_insert_self w _
      · exact Finset.mem_insert_of_mem (Finset.mem_inter.mpr
          ⟨Finset.mem_erase.mpr ⟨h, Finset.mem_filter.mpr ⟨Finset.mem_univ w, (Finset.mem_filter.mp hw).2.1⟩⟩, hw⟩)
    have hc1 := Finset.card_le_card hsub
    have hc2 := Finset.card_insert_le v₁ (B₀ ∩ evenSupport G L)
    have hc3 := Finset.card_erase_add_one hv1_in
    have hS_bound : 2 * (evenSupport G L).card ≤ evenG.card + 1 := by
      dsimp only [B₀, evenG] at hhalf hc1 hc2 hc3 ⊢; omega
    obtain ⟨hb1, hb2⟩ := length_bounds_of_evenSupport_le hclean hS_bound
    exact ⟨L, hclean.1, hb1, hb2⟩
  have hHC_or_win : ∀ B₀_H : Finset V, B₀_H ⊆ C3H2Deg6Lifts.evenVerts H →
      (B₀_H ∩ O_nbrs).card ≤ 1 →
      SingleV6Goal G ∨ ∃ L_H : List (PathPiece H),
        IsCleanDecomp H L_H ∧ 2 * (B₀_H ∩ evenSupport H L_H).card ≤ B₀_H.card := by
    intro B₀_H hB0H_sub hO_le1
    let S_of (c : H.ConnectedComponent) : Set V := {x | H.connectedComponentMk x = c}
    let H_of (c : H.ConnectedComponent) := H.induce (S_of c)
    let B₀_of (c : H.ConnectedComponent) : Finset (S_of c) :=
      Finset.univ.filter (fun x : S_of c => x.1 ∈ B₀_H)
    by_cases hex_exc : ∃ c : H.ConnectedComponent, IsExcFull (H_of c) (B₀_of c)
    · obtain ⟨c, hexc_c, hB_eq_c⟩ := hex_exc
      left
      refine adjV6_of_exc_attach hconn heven hd1 hd2 hother c hexc_c ?_
      have hsub : (G.neighborFinset v₁).filter (fun w => H.connectedComponentMk w = c ∧ Odd (G.degree w)) ⊆
          B₀_H ∩ O_nbrs := by
        intro w hw; simp only [Finset.mem_filter] at hw
        have hwO : w ∈ O_nbrs := Finset.mem_filter.mpr ⟨hw.1, hw.2.2⟩
        have hw_evH : Even ((H_of c).degree ⟨w, hw.2.1⟩) := by
          rw [degree_induce_component c ⟨w, hw.2.1⟩]
          have hd := deleteVertexEdges_degree_adj G ((mem_neighborFinset G v₁ w).mp hw.1)
          change H.degree (⟨w, hw.2.1⟩ : S_of c).1 + 1 = G.degree w at hd
          rcases hw.2.2 with ⟨m, hm⟩; exact ⟨m, by omega⟩
        have hw_inB : (⟨w, hw.2.1⟩ : S_of c) ∈ B₀_of c := by
          rw [hB_eq_c]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw_evH⟩
        exact Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp hw_inB).2, hwO⟩
      exact (Finset.card_le_card hsub).trans hO_le1
    · right
      push Not at hex_exc
      obtain ⟨L_H, _, hclean_H, _, _, hbound_H⟩ := halfCleanExc_of_components H B₀_H
        (fun w hw => (Finset.mem_filter.mp (hB0H_sub hw)).2) hcomp_H1
      have hzero : (Finset.univ.filter (fun c : H.ConnectedComponent => IsExcFull (H_of c) (B₀_of c))).card = 0 :=
        Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr (fun c _ => hex_exc c))
      change 2 * (B₀_H ∩ evenSupport H L_H).card ≤
        B₀_H.card + (Finset.univ.filter (fun c : H.ConnectedComponent => IsExcFull (H_of c) (B₀_of c))).card at hbound_H
      rw [hzero, Nat.add_zero] at hbound_H
      exact ⟨L_H, hclean_H, hbound_H⟩
  have hB0'_disj_O : (B₀' ∩ O_nbrs).card ≤ 1 := by
    have hempty : B₀' ∩ O_nbrs = ∅ := by
      ext w; simp only [B₀', O_nbrs, Finset.mem_inter, Finset.mem_sdiff, Finset.mem_insert,
        Finset.mem_filter, Finset.notMem_empty, iff_false]
      rintro ⟨⟨_, hnot⟩, hwN, _⟩; exact hnot (Or.inr hwN)
    rw [hempty, Finset.card_empty]; omega
  by_cases h4_or_odd : 4 ≤ E_nbrs.card ∨ Odd B₀'.card
  · rcases hHC_or_win B₀' hB0'_sub hB0'_disj_O with hwin | ⟨L_H, hclean_H, hhalf_H⟩
    · exact hwin
    · set O₂ := N.filter (fun w => Odd (G.degree w) ∧ endCount L_H w = 2)
      have hO2_le : O₂.card ≤ O_nbrs.card := Finset.card_le_card (fun w hw => by
        simp only [O₂, O_nbrs, Finset.mem_filter] at hw ⊢; exact ⟨hw.1, hw.2.1⟩)
      rcases h4_or_odd with hk4 | hodd
      · have hneed0 : 1 ≤ (R.card + 1) / 2 := by omega
        have hneed1 : 2 * ((R.card + 1) / 2) ≤ R.card + 1 := by omega
        have hneed2 : O₂.card + (R.card + 1) / 2 ≤ 4 := by omega
        obtain ⟨L, hclean, hbound⟩ := hall_lift_deg6_one_deg6_even_nbr hd1 hnbr_le5 hB0 hv2_R hclean_H
          (need := (R.card + 1) / 2) hneed0 hneed1 hneed2
        change (B₀ ∩ evenSupport G L).card ≤
          (B₀' ∩ evenSupport H L_H).card + (if v₁ ∈ B₀ then 1 else 0) + (R.card - (R.card + 1) / 2) at hbound
        rw [if_neg hv1_notB0] at hbound
        exact hfinish L hclean (by omega)
      · have hhalf_tight : 2 * (B₀' ∩ evenSupport H L_H).card + 1 ≤ B₀'.card := by
          rcases hodd with ⟨m, hm⟩; omega
        have hneed0 : 1 ≤ R.card / 2 := by omega
        have hneed1 : 2 * (R.card / 2) ≤ R.card + 1 := by omega
        have hneed2 : O₂.card + R.card / 2 ≤ 4 := by omega
        obtain ⟨L, hclean, hbound⟩ := hall_lift_deg6_one_deg6_even_nbr hd1 hnbr_le5 hB0 hv2_R hclean_H
          (need := R.card / 2) hneed0 hneed1 hneed2
        change (B₀ ∩ evenSupport G L).card ≤
          (B₀' ∩ evenSupport H L_H).card + (if v₁ ∈ B₀ then 1 else 0) + (R.card - R.card / 2) at hbound
        rw [if_neg hv1_notB0] at hbound
        exact hfinish L hclean (by omega)
  · push Not at h4_or_odd
    have hk3_eq : E_nbrs.card = 3 := by omega
    have hB0'_ev : Even B₀'.card := Nat.not_odd_iff_even.mp h4_or_odd.2
    have hO_ne : O_nbrs.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨o₁, ho₁O⟩ := hO_ne
    have ho₁N : o₁ ∈ N := (Finset.mem_filter.mp ho₁O).1
    have ho₁_odd : Odd (G.degree o₁) := (Finset.mem_filter.mp ho₁O).2
    have ho₁_notB0' : o₁ ∉ B₀' := fun hm => (Finset.mem_sdiff.mp hm).2 (Finset.mem_insert_of_mem ho₁N)
    have ho₁_evH : o₁ ∈ C3H2Deg6Lifts.evenVerts H := by
      have hd := deleteVertexEdges_degree_adj G ((mem_neighborFinset G v₁ o₁).mp ho₁N)
      change H.degree o₁ + 1 = G.degree o₁ at hd
      have hev : Even (H.degree o₁) := by rcases ho₁_odd with ⟨m, hm⟩; exact ⟨m, by omega⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ o₁, hev⟩
    let B₀_H := insert o₁ B₀'
    have hB0H_O : (B₀_H ∩ O_nbrs).card ≤ 1 := by
      have hsub : B₀_H ∩ O_nbrs ⊆ {o₁} := by
        intro w hw; simp only [B₀_H, B₀', O_nbrs, Finset.mem_inter, Finset.mem_insert, Finset.mem_sdiff,
          Finset.mem_filter, Finset.mem_singleton] at hw ⊢
        rcases hw.1 with rfl | ⟨_, hnot⟩; · rfl
        · exact absurd (Or.inr hw.2.1) hnot
      exact (Finset.card_le_card hsub).trans (by simp)
    rcases hHC_or_win B₀_H (Finset.insert_subset ho₁_evH hB0'_sub) hB0H_O with hwin | ⟨L_H, hclean_H, hhalf_H⟩
    · exact hwin
    · have hB0H_card : B₀_H.card = B₀'.card + 1 := Finset.card_insert_of_notMem ho₁_notB0'
      have hhalf_tight : 2 * (B₀_H ∩ evenSupport H L_H).card ≤ B₀'.card := by
        rcases hB0'_ev with ⟨m, hm⟩; omega
      set O₂ := N.filter (fun w => Odd (G.degree w) ∧ endCount L_H w = 2)
      have hO2_sub_O : O₂ ⊆ O_nbrs := fun w hw => by
        simp only [O₂, O_nbrs, Finset.mem_filter] at hw ⊢; exact ⟨hw.1, hw.2.1⟩
      by_cases ho₁_in : o₁ ∈ O₂
      · have ho₁_es : o₁ ∈ evenSupport H L_H := by
          simp only [evenSupport, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨(Finset.mem_filter.mp ho₁_evH).2, (Finset.mem_filter.mp ho₁_in).2.2⟩
        have hpart_es : B₀_H ∩ evenSupport H L_H = insert o₁ (B₀' ∩ evenSupport H L_H) := by
          ext z; simp only [B₀_H, Finset.mem_inter, Finset.mem_insert]
          constructor
          · rintro ⟨rfl | hzB, hzS⟩; exact Or.inl rfl; exact Or.inr ⟨hzB, hzS⟩
          · rintro (rfl | ⟨hzB, hzS⟩); exact ⟨Or.inl rfl, ho₁_es⟩; exact ⟨Or.inr hzB, hzS⟩
        have hs_plus : (B₀_H ∩ evenSupport H L_H).card = (B₀' ∩ evenSupport H L_H).card + 1 := by
          rw [hpart_es, Finset.card_insert_of_notMem (fun hm => ho₁_notB0' (Finset.mem_inter.mp hm).1)]
        have hO2_le : O₂.card ≤ O_nbrs.card := Finset.card_le_card hO2_sub_O
        have hneed0 : 1 ≤ (R.card - 1) / 2 := by omega
        have hneed1 : 2 * ((R.card - 1) / 2) ≤ R.card + 1 := by omega
        have hneed2 : O₂.card + (R.card - 1) / 2 ≤ 4 := by omega
        obtain ⟨L, hclean, hbound⟩ := hall_lift_deg6_one_deg6_even_nbr hd1 hnbr_le5 hB0 hv2_R hclean_H
          (need := (R.card - 1) / 2) hneed0 hneed1 hneed2
        change (B₀ ∩ evenSupport G L).card ≤
          (B₀' ∩ evenSupport H L_H).card + (if v₁ ∈ B₀ then 1 else 0) + (R.card - (R.card - 1) / 2) at hbound
        rw [if_neg hv1_notB0] at hbound
        exact hfinish L hclean (by omega)
      · have hO2_le : O₂.card + 1 ≤ O_nbrs.card := by
          have h1 := Finset.card_le_card (show O₂ ⊆ O_nbrs.erase o₁ from fun w hw =>
            Finset.mem_erase.mpr ⟨fun h => ho₁_in (h ▸ hw), hO2_sub_O hw⟩)
          have h2 := Finset.card_erase_add_one ho₁O; omega
        have hs_le : (B₀' ∩ evenSupport H L_H).card ≤ (B₀_H ∩ evenSupport H L_H).card :=
          Finset.card_le_card (fun z hz =>
            Finset.mem_inter.mpr ⟨Finset.mem_insert_of_mem (Finset.mem_inter.mp hz).1, (Finset.mem_inter.mp hz).2⟩)
        have hneed0 : 1 ≤ (R.card + 1) / 2 := by omega
        have hneed1 : 2 * ((R.card + 1) / 2) ≤ R.card + 1 := by omega
        have hneed2 : O₂.card + (R.card + 1) / 2 ≤ 4 := by omega
        obtain ⟨L, hclean, hbound⟩ := hall_lift_deg6_one_deg6_even_nbr hd1 hnbr_le5 hB0 hv2_R hclean_H
          (need := (R.card + 1) / 2) hneed0 hneed1 hneed2
        change (B₀ ∩ evenSupport G L).card ≤
          (B₀' ∩ evenSupport H L_H).card + (if v₁ ∈ B₀ then 1 else 0) + (R.card - (R.card + 1) / 2) at hbound
        rw [if_neg hv1_notB0] at hbound
        exact hfinish L hclean (by omega)

/- ## Section 4: Master Unconditional Landmarks (`Δ ≤ 6`, Adjacent Degree-6 Pair & `|V₆| ≤ 2` Snap) -/

/-- **Unconditional Adjacent Degree-6 Pair Theorem (`singleV6Goal_of_adj_v6_pair`):**
Every connected finite simple graph `G` with `Δ(G) ≤ 6` whose degree-6 vertices form an adjacent
pair `{v₁, v₂}` (`G.Adj v₁ v₂`) decomposes into `≤ (|V| + 1) / 2` edge-disjoint pure simple paths,
AND `≤ |V| / 2` when `|V|` is even! ZERO hypotheses, ZERO `sorry`, strictly standard axioms! -/
theorem singleV6Goal_of_adj_v6_pair {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hconn : G.Connected)
    {v₁ v₂ : V} (hd1 : G.degree v₁ = 6) (hd2 : G.degree v₂ = 6) (hadj : G.Adj v₁ v₂)
    (hother : ∀ w : V, w ≠ v₁ → w ≠ v₂ → G.degree w ≤ 5) :
    SingleV6Goal G := by
  rcases Nat.even_or_odd (Fintype.card V) with heven | hodd
  · by_cases hk3 : 3 ≤ ((G.neighborFinset v₁).filter (fun w => Even (G.degree w))).card
    · exact singleV6Goal_adj_v6_pair_even_k_ge3 hconn heven hd1 hd2 hadj hother hk3
    · exact singleV6Goal_adj_v6_pair_even_k_le2 hconn heven hd1 hd2 hadj hother (by omega)
  · exact singleV6Goal_adj_v6_pair_odd hconn hodd hd1 hd2 hadj hother

/-- **Unconditional `Δ ≤ 6`, Adjacent-`V₆` Pair Path-List Theorem (`erdos_583_of_maxDeg6_adj_v6_pair_pathList`):**
Every connected finite simple graph `G` with `Δ(G) ≤ 6`, `(V₆(G)).card ≤ 2`, and NOT `V₆`-independent
(i.e. `V₆(G) = {v₁, v₂}` with `G.Adj v₁ v₂`) decomposes into `≤ (|V| + 1) / 2` pure simple paths
(and `≤ |V| / 2` when `Even |V|`)! -/
theorem erdos_583_of_maxDeg6_adj_v6_pair_pathList {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hconn : G.Connected)
    (hΔ : ∀ v : V, G.degree v ≤ 6)
    (hv6_le2 : (Finset.univ.filter (fun v : V => G.degree v = 6)).card ≤ 2)
    (hadj_v6 : ∃ u v : V, G.Adj u v ∧ G.degree u = 6 ∧ G.degree v = 6) :
    ∃ L : List (PathPiece G),
      IsPathListDecomp G L ∧
      L.length ≤ (Fintype.card V + 1) / 2 ∧
      (Even (Fintype.card V) → L.length ≤ Fintype.card V / 2) := by
  obtain ⟨v₁, v₂, hadj, hd1, hd2⟩ := hadj_v6
  let V6 := Finset.univ.filter (fun v : V => G.degree v = 6)
  have hsub : ({v₁, v₂} : Finset V) ⊆ V6 := by
    intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd1⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd2⟩
  have hcard2 : ({v₁, v₂} : Finset V).card = 2 := Finset.card_pair hadj.ne
  have hV6_eq : V6 = {v₁, v₂} :=
    (Finset.eq_of_subset_of_card_le hsub (by dsimp only [V6] at hv6_le2 ⊢; omega)).symm
  have hother : ∀ w : V, w ≠ v₁ → w ≠ v₂ → G.degree w ≤ 5 := by
    intro w hw1 hw2
    have hle := hΔ w
    have hne6 : G.degree w ≠ 6 := fun h6 => by
      have hm : w ∈ ({v₁, v₂} : Finset V) := hV6_eq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ w, h6⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      exact hm.elim hw1 hw2
    omega
  exact singleV6Goal_of_adj_v6_pair G hconn hd1 hd2 hadj hother

/-- **Unconditional `Δ ≤ 6`, Adjacent-`V₆` Pair Gallai Conjecture (`erdos_583_of_maxDeg6_adj_v6_pair`):**
Every connected finite simple graph `G` with `Δ(G) ≤ 6`, `|V₆(G)| ≤ 2`, and an edge between
degree-6 vertices satisfies the exact Erdős #583 / Gallai Conjecture statement (`D.card ≤ ⌈|V|/2⌉₊`)!
ZERO hypotheses, ZERO `sorry`, ZERO `maxHeartbeats`, strictly `[propext, Classical.choice, Quot.sound]`! -/
theorem erdos_583_of_maxDeg6_adj_v6_pair {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hconn : G.Connected)
    (hΔ : ∀ v : V, G.degree v ≤ 6)
    (hv6_le2 : (Finset.univ.filter (fun v : V => G.degree v = 6)).card ≤ 2)
    (hadj_v6 : ∃ u v : V, G.Adj u v ∧ G.degree u = 6 ∧ G.degree v = 6) :
    ∃ D : Finset G.Subgraph,
      (∀ H ∈ D, Erdos583.IsPathSubgraph H) ∧
      IsDecomposition G D ∧
      D.card ≤ ⌈(Fintype.card V : ℚ) / 2⌉₊ := by
  obtain ⟨L, hL, hlen, _⟩ := erdos_583_of_maxDeg6_adj_v6_pair_pathList G hconn hΔ hv6_le2 hadj_v6
  obtain ⟨D, hP, hDec, hCard⟩ := hL.toFinset_decomp
  exact ⟨D, hP, hDec, by rw [ceil_div_two_eq]; exact hCard.trans hlen⟩

/-- **Complete `|V₆(G)| ≤ 2` Snap Theorem (`singleV6Goal_of_maxDeg6_card_v6_le_two_of_indep`):**
Given any proof of `SingleV6Goal` for `V₆`-independent graphs (Chu–Fan–Liu 2021), EVERY connected
graph `G` with `Δ(G) ≤ 6` and `|V₆(G)| ≤ 2` (whether `V₆` is empty, a singleton, a non-adjacent
pair, OR an adjacent pair!) satisfies `SingleV6Goal G`! -/
theorem singleV6Goal_of_maxDeg6_card_v6_le_two_of_indep {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hconn : G.Connected)
    (hΔ : ∀ v : V, G.degree v ≤ 6)
    (hv6_le2 : (Finset.univ.filter (fun v : V => G.degree v = 6)).card ≤ 2)
    (hIndep : ((∀ u v : V, G.Adj u v → G.degree u = 6 → G.degree v ≠ 6)) → SingleV6Goal G) :
    SingleV6Goal G := by
  by_cases hadj : ∃ u v : V, G.Adj u v ∧ G.degree u = 6 ∧ G.degree v = 6
  · exact erdos_583_of_maxDeg6_adj_v6_pair_pathList G hconn hΔ hv6_le2 hadj
  · push Not at hadj
    exact hIndep (fun u v huv hu => hadj u v huv hu)

end Erdos583.T2DAdjV6Pair
