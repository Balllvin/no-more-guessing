import C6LovaszExtremal
import C3CycleKillExt

/-!
# Erdős Problem 583 — Unconditional Odd `g ≤ 5`, `C₃`/`C₄` Path-Disjointness, Pigeonhole & Arc-Swap (Coworker 6)

Builds on `C6LovaszExtremal` + `C3CycleKillExt` (zero `sorry`, zero warnings, strictly
`[propext, Classical.choice, Quot.sound]`):

1. **UNCONDITIONAL Odd-Order `g ≤ 5` (ZERO Exceptions, ALL `Δ`!):**
   - `clean_odd_g_le_five_uncond`: EVERY odd-order graph `G` with `(evenVerts G).card ≤ 5`
     (including `G[V_E] = K_5`!) admits a **clean** pure path decomposition of size
     `≤ (Fintype.card V + 1) / 2`.
   - `erdos_583_odd_g_le_five_uncond` & `erdos_583_odd_card_le_five`: immediate Erdős #583
     corollaries.
2. **Bridges & Short-Cycle Disjointness on `IsMinCycleDecomp`:**
   - `minimal_no_S4_master`: bridges `C3CycleKillExt.cycle_path_first_hit_posa` onto `IsMinCycleDecomp`.
   - `minimal_no_S1b`: bridges `C3CycleKillExt.cycle_path_last_hit_chord_split` onto `IsMinCycleDecomp`.
   - **`no_path_touches_C3`**: in ANY `IsMinCycleDecomp G B D`, NO path `P ∈ D` can share a vertex
     with a 3-cycle `C ∈ D`!
   - **`no_path_touches_C4`**: in ANY `IsMinCycleDecomp G B D`, NO path `P ∈ D` can share a vertex
     with a 4-cycle `C ∈ D`!
3. **1-Line Pigeonhole Law (`exists_non_spanning_piece_of_pos_cycleCount`):**
   - For ANY `IsPieceDecomp G D` with `Fintype.card V ≤ 2 * D.length` and `0 < cycleCount D`
     (and hence for EVERY `IsMinCycleDecomp G B D` with `Fintype.card V ≤ 2 * B` and
     `0 < cycleCount D`), there MUST exist `q ∈ D` with `q.support.card < Fintype.card V`!
4. **Arc–Edge Swap Forbiddance (`minimal_no_S_arc_edge_swap`):**
   - In ANY `IsMinCycleDecomp G B D`, swapping an edge `s(u, v) ∈ P.edges` with an internally
     `P`-disjoint arc `arcA` of length `≥ 2` on a cycle `C` (whose complementary arc `arcB` has
     length `≥ 2`) preserves `cycleCount` and strictly decreases `cycleEdgeSum`, contradiction!
-/

set_option linter.style.moduleDocstring false

open SimpleGraph
open Erdos583.C6Api
open Erdos583.C6Lovasz
open Erdos583.C5BlockReduction
open Erdos583.C5CleanPair
open Erdos583.C6AllOdd
open Erdos583.C6LovaszFull
open Erdos583.C3CycleKill
open Erdos583.C3CycleKillExt
open Erdos583.C1LocalPivot
open Erdos583.C5PyberClean
open Erdos583.C6LovaszExtremal

namespace Erdos583.C6ExtremalExt

/-! ## 1. Unconditional Odd-Order `g ≤ 5` (Killing the Final `G[V_E] = K_5` Case!) -/

/-- Deleting ANY simple path `P : PathPiece G` whose endpoints both lie in `evenVerts G`
gives `evenVerts (delEdges G P.walk.toSubgraph.edgeSet) = ((evenVerts G).erase P.fst).erase P.snd`. -/
lemma evenVerts_delPath {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (P : PathPiece G)
    (ha : P.fst ∈ evenVerts G) (hb : P.snd ∈ evenVerts G)
    [DecidableRel (delEdges G P.walk.toSubgraph.edgeSet).Adj] :
    evenVerts (delEdges G P.walk.toSubgraph.edgeSet) = ((evenVerts G).erase P.fst).erase P.snd := by
  classical
  have hdeg : ∀ v : V,
      (delEdges G P.walk.toSubgraph.edgeSet).degree v + (incEdges P.walk.toSubgraph v).card =
        G.degree v := by
    intro v
    have hsub := degree_delEdges_subgraph G P.walk.toSubgraph v
    convert hsub using 2
  ext v
  simp only [evenVerts, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
  have ha_ev : Even (G.degree P.fst) := (Finset.mem_filter.mp ha).2
  have hb_ev : Even (G.degree P.snd) := (Finset.mem_filter.mp hb).2
  by_cases hva : v = P.fst
  · subst hva
    have h1 : (incEdges P.walk.toSubgraph P.fst).card = 1 :=
      card_incEdges_startpoint_of_isPath P.isPath P.ne_ends
    have hd := hdeg P.fst; rw [h1] at hd
    rcases ha_ev with ⟨k, hk⟩
    have hodd : ¬Even ((delEdges G P.walk.toSubgraph.edgeSet).degree P.fst) := by
      rintro ⟨m, hm⟩; omega
    simp [hodd]
  · by_cases hvb : v = P.snd
    · subst hvb
      have h1 : (incEdges P.walk.toSubgraph P.snd).card = 1 :=
        card_incEdges_endpoint_of_isPath P.isPath P.ne_ends
      have hd := hdeg P.snd; rw [h1] at hd
      rcases hb_ev with ⟨k, hk⟩
      have hodd : ¬Even ((delEdges G P.walk.toSubgraph.edgeSet).degree P.snd) := by
        rintro ⟨m, hm⟩; omega
      simp [hodd]
    · have h0 : Even (incEdges P.walk.toSubgraph v).card :=
        even_incEdges_of_isPath_of_ne_endpoints P.isPath hva hvb
      have hd := hdeg v
      simp only [hva, hvb, ne_eq, not_false_eq_true, true_and]
      rcases h0 with ⟨m, hm⟩
      constructor <;> rintro ⟨k, hk⟩
      · exact ⟨k + m, by omega⟩
      · exact ⟨k - m, by omega⟩

/-- Extract 5 distinct elements from a `Finset` of cardinality 5. -/
private lemma exists_five_elems {V : Type*} [DecidableEq V] {S : Finset V} (hS : S.card = 5) :
    ∃ v₀ v₁ v₂ v₃ v₄ : V,
      v₀ ≠ v₁ ∧ v₀ ≠ v₂ ∧ v₀ ≠ v₃ ∧ v₀ ≠ v₄ ∧
      v₁ ≠ v₂ ∧ v₁ ≠ v₃ ∧ v₁ ≠ v₄ ∧
      v₂ ≠ v₃ ∧ v₂ ≠ v₄ ∧ v₃ ≠ v₄ ∧
      S = {v₀, v₁, v₂, v₃, v₄} := by
  have h0 : S.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨v₀, hv₀⟩ := h0
  let S₁ := S.erase v₀
  have hS₁ : S₁.card = 4 := by rw [Finset.card_erase_of_mem hv₀]; omega
  obtain ⟨v₁, hv₁⟩ := Finset.card_pos.mp (show 0 < S₁.card by omega)
  let S₂ := S₁.erase v₁
  have hS₂ : S₂.card = 3 := by rw [Finset.card_erase_of_mem hv₁]; omega
  obtain ⟨v₂, hv₂⟩ := Finset.card_pos.mp (show 0 < S₂.card by omega)
  let S₃ := S₂.erase v₂
  have hS₃ : S₃.card = 2 := by rw [Finset.card_erase_of_mem hv₂]; omega
  obtain ⟨v₃, hv₃⟩ := Finset.card_pos.mp (show 0 < S₃.card by omega)
  let S₄ := S₃.erase v₃
  have hS₄ : S₄.card = 1 := by rw [Finset.card_erase_of_mem hv₃]; omega
  obtain ⟨v₄, hv₄_eq⟩ := Finset.card_eq_one.mp hS₄
  have hv₄ : v₄ ∈ S₄ := by rw [hv₄_eq]; exact Finset.mem_singleton_self v₄
  have hmem3 : v₄ ∈ S₃ ∧ v₄ ≠ v₃ := by
    have := Finset.mem_erase.mp hv₄; exact ⟨this.2, this.1⟩
  have hmem2 : v₄ ∈ S₂ ∧ v₄ ≠ v₂ := by
    have := Finset.mem_erase.mp hmem3.1; exact ⟨this.2, this.1⟩
  have hmem1 : v₄ ∈ S₁ ∧ v₄ ≠ v₁ := by
    have := Finset.mem_erase.mp hmem2.1; exact ⟨this.2, this.1⟩
  have hmem0 : v₄ ∈ S ∧ v₄ ≠ v₀ := by
    have := Finset.mem_erase.mp hmem1.1; exact ⟨this.2, this.1⟩
  have h3_2 : v₃ ∈ S₂ ∧ v₃ ≠ v₂ := by
    have := Finset.mem_erase.mp hv₃; exact ⟨this.2, this.1⟩
  have h3_1 : v₃ ∈ S₁ ∧ v₃ ≠ v₁ := by
    have := Finset.mem_erase.mp h3_2.1; exact ⟨this.2, this.1⟩
  have h3_0 : v₃ ∈ S ∧ v₃ ≠ v₀ := by
    have := Finset.mem_erase.mp h3_1.1; exact ⟨this.2, this.1⟩
  have h2_1 : v₂ ∈ S₁ ∧ v₂ ≠ v₁ := by
    have := Finset.mem_erase.mp hv₂; exact ⟨this.2, this.1⟩
  have h2_0 : v₂ ∈ S ∧ v₂ ≠ v₀ := by
    have := Finset.mem_erase.mp h2_1.1; exact ⟨this.2, this.1⟩
  have h1_0 : v₁ ∈ S ∧ v₁ ≠ v₀ := by
    have := Finset.mem_erase.mp hv₁; exact ⟨this.2, this.1⟩
  refine ⟨v₀, v₁, v₂, v₃, v₄, h1_0.2.symm, h2_0.2.symm, h3_0.2.symm, hmem0.2.symm,
    h2_1.2.symm, h3_1.2.symm, hmem1.2.symm, h3_2.2.symm, hmem2.2.symm, hmem3.2.symm, ?_⟩
  ext x
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro hx
    by_cases hx0 : x = v₀; · exact Or.inl hx0
    have hx1 : x ∈ S₁ := Finset.mem_erase.mpr ⟨hx0, hx⟩
    by_cases hx1' : x = v₁; · exact Or.inr (Or.inl hx1')
    have hx2 : x ∈ S₂ := Finset.mem_erase.mpr ⟨hx1', hx1⟩
    by_cases hx2' : x = v₂; · exact Or.inr (Or.inr (Or.inl hx2'))
    have hx3 : x ∈ S₃ := Finset.mem_erase.mpr ⟨hx2', hx2⟩
    by_cases hx3' : x = v₃; · exact Or.inr (Or.inr (Or.inr (Or.inl hx3')))
    have hx4 : x ∈ S₄ := Finset.mem_erase.mpr ⟨hx3', hx3⟩
    rw [hv₄_eq, Finset.mem_singleton] at hx4
    exact Or.inr (Or.inr (Or.inr (Or.inr hx4)))
  · rintro (rfl | rfl | rfl | rfl | rfl)
    · exact hv₀
    · exact h1_0.1
    · exact h2_0.1
    · exact h3_0.1
    · exact hmem0.1

/-- **UNCONDITIONAL Book Proof #4 — ALL Odd-Order Graphs with `g ≤ 5` (ZERO Exceptions, ALL `Δ`!):**
Every finite simple graph `G` on odd order `n` with `(evenVerts G).card ≤ 5` admits a **clean**
pure path decomposition of size `≤ (Fintype.card V + 1) / 2`! -/
theorem clean_odd_g_le_five_uncond {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hodd : Odd (Fintype.card V))
    (hg5 : (evenVerts G).card ≤ 5) :
    ∃ L : List (PathPiece G), IsCleanDecomp G L ∧ L.length ≤ (Fintype.card V + 1) / 2 := by
  classical
  by_cases hK5 : (evenVerts G).card = 5 ∧
      ∀ u ∈ evenVerts G, ∀ v ∈ evenVerts G, u ≠ v → G.Adj u v
  · rcases hK5 with ⟨hcard5, hclique⟩
    obtain ⟨v₀, v₁, v₂, v₃, v₄, h01, h02, h03, h04, h12, h13, h14, h23, h24, h34, hEq⟩ :=
      exists_five_elems hcard5
    have hv₀ : v₀ ∈ evenVerts G := by rw [hEq]; simp
    have hv₁ : v₁ ∈ evenVerts G := by rw [hEq]; simp
    have hv₂ : v₂ ∈ evenVerts G := by rw [hEq]; simp
    have hv₃ : v₃ ∈ evenVerts G := by rw [hEq]; simp
    have hv₄ : v₄ ∈ evenVerts G := by rw [hEq]; simp
    have e01 : G.Adj v₀ v₁ := hclique v₀ hv₀ v₁ hv₁ h01
    have e12 : G.Adj v₁ v₂ := hclique v₁ hv₁ v₂ hv₂ h12
    have e23 : G.Adj v₂ v₃ := hclique v₂ hv₂ v₃ hv₃ h23
    have e34 : G.Adj v₃ v₄ := hclique v₃ hv₃ v₄ hv₄ h34
    -- Delete the 4-edge simple path `P = (v₀ - v₁ - v₂ - v₃ - v₄)`!
    let w : G.Walk v₀ v₄ :=
      Walk.cons e01 (Walk.cons e12 (Walk.cons e23 (Walk.cons e34 Walk.nil)))
    have hw_path : w.IsPath := by
      refine Walk.IsPath.mk' ?_
      simp [w, Walk.support_cons, h01, h02, h03, h04, h12, h13, h14, h23, h24, h34]
    let P : PathPiece G := ⟨v₀, v₄, w, hw_path, h04⟩
    have hv₀_ev : Even (G.degree v₀) := (Finset.mem_filter.mp hv₀).2
    have hv₄_ev : Even (G.degree v₄) := (Finset.mem_filter.mp hv₄).2
    have hfor :
        let _ : DecidableRel (delEdges G P.walk.toSubgraph.edgeSet).Adj := Classical.decRel _
        IsEvenForest (delEdges G P.walk.toSubgraph.edgeSet) := by
      let _ : DecidableRel (delEdges G P.walk.toSubgraph.edgeSet).Adj := Classical.decRel _
      let H := delEdges G P.walk.toSubgraph.edgeSet
      have hevH : evenVerts H = {v₁, v₂, v₃} := by
        rw [evenVerts_delPath G P hv₀ hv₄, hEq]
        ext x
        simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨hx4, hx0, hx⟩
          rcases hx with rfl | rfl | rfl | rfl | rfl
          · exact (hx0 rfl).elim
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr rfl)
          · exact (hx4 rfl).elim
        · rintro (rfl | rfl | rfl)
          · exact ⟨h14, h01.symm, Or.inr (Or.inl rfl)⟩
          · exact ⟨h24, h02.symm, Or.inr (Or.inr (Or.inl rfl))⟩
          · exact ⟨h34, h03.symm, Or.inr (Or.inr (Or.inr (Or.inl rfl)))⟩
      have hcardH : (evenVerts H).card ≤ 3 := by
        rw [hevH]
        exact le_trans (Finset.card_insert_le _ _)
          (Nat.succ_le_succ (le_trans (Finset.card_insert_le _ _) (by simp)))
      have hnot_adj12 : ¬H.Adj v₁ v₂ := by
        intro hadj
        have hmem : s(v₁, v₂) ∈ P.walk.toSubgraph.edgeSet := by
          rw [Walk.mem_edges_toSubgraph]; simp [P, w]
        exact hadj.2 hmem
      refine isEvenForest_of_card_le_three_no_triangle H hcardH ?_
      intro x y z hx hy hz hxy hyz hxz htri
      rw [hevH] at hx hy hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy hz
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
        rcases hz with rfl | rfl | rfl
      all_goals try exact hxy rfl
      all_goals try exact hyz rfl
      all_goals try exact hxz rfl
      · exact hnot_adj12 htri.1
      · exact hnot_adj12 htri.2.2.symm
      · exact hnot_adj12 htri.1.symm
      · exact hnot_adj12 htri.2.2
      · exact hnot_adj12 htri.2.1
      · exact hnot_adj12 htri.2.1.symm
    obtain ⟨L, hL_clean, hlen⟩ :=
      clean_odd_by_even_path G (fun H _ hf => pyber_1996_clean H hf) P hv₀_ev hv₄_ev hfor
    refine ⟨L, hL_clean, ?_⟩
    rcases hodd with ⟨m, hm⟩
    omega
  · push Not at hK5
    exact clean_odd_g_le_five_ne_K5_uncond G hodd hg5 (fun h5 => hK5 h5)

/-- **UNCONDITIONAL Erdős #583 for ALL Odd-Order Graphs with `g ≤ 5` (ZERO Exceptions, ALL `Δ`!):** -/
theorem erdos_583_odd_g_le_five_uncond {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hodd : Odd (Fintype.card V))
    (hg5 : (evenVerts G).card ≤ 5) :
    ∃ D : Finset G.Subgraph,
      (∀ H ∈ D, Erdos583.IsPathSubgraph H) ∧
      IsDecomposition G D ∧
      D.card ≤ ⌈(Fintype.card V : ℚ) / 2⌉₊ := by
  obtain ⟨L, hclean, hlen⟩ := clean_odd_g_le_five_uncond G hodd hg5
  obtain ⟨D, hP, hDec, hCard⟩ := hclean.1.toFinset_decomp
  refine ⟨D, hP, hDec, ?_⟩
  rw [ceil_div_two_eq]
  exact le_trans hCard hlen

/-- Immediate corollary: ALL graphs on odd order `n ≤ 5` satisfy Erdős #583 unconditionally! -/
theorem erdos_583_odd_card_le_five {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hodd : Odd (Fintype.card V))
    (hn5 : Fintype.card V ≤ 5) :
    ∃ D : Finset G.Subgraph,
      (∀ H ∈ D, Erdos583.IsPathSubgraph H) ∧
      IsDecomposition G D ∧
      D.card ≤ ⌈(Fintype.card V : ℚ) / 2⌉₊ :=
  erdos_583_odd_g_le_five_uncond G hodd
    (le_trans (Finset.card_le_univ (evenVerts G)) hn5)

/-! ## 2. `S4_master`, `S1b`, and Complete `C₃`/`C₄` Path-Disjointness on `IsMinCycleDecomp` -/

/-- **Master Switch `S4_master` Forbidden in Minimal-Cycle Decompositions:**
Bridges `C3CycleKillExt.cycle_path_first_hit_posa` directly onto `IsMinCycleDecomp`! -/
theorem minimal_no_S4_master {V : Type*} [DecidableEq V] {G : SimpleGraph V} {B : ℕ}
    {D : List (Piece G)} (hmin : IsMinCycleDecomp G B D)
    {i j : Fin D.length} (hij : i ≠ j) {P : PathPiece G} {C : CyclePiece G}
    (hi : D[i.val] = Piece.path P) (hj : D[j.val] = Piece.cycle C)
    {u₁ w v₁ : V} (pA : G.Walk P.fst u₁) (pH : G.Walk u₁ w) (h_wv₁ : G.Adj w v₁)
    (pB : G.Walk v₁ P.snd)
    (hP_eq : P.walk = pA.append (pH.append (Walk.cons h_wv₁ pB)))
    (hA_first : ∀ z ∈ pA.support, z ∈ C.walk.support → z = u₁)
    (he : s(u₁, v₁) ∈ C.walk.edges) (hw_not : w ∉ C.walk.support) :
    False := by
  have hdisj : Disjoint P.walk.toSubgraph.edgeSet C.walk.toSubgraph.edgeSet := by
    have := piecePairwiseDisj_getElem_disjoint hmin.decomp.1 hij
    rwa [hi, hj] at this
  obtain ⟨P₁, P₂, h12, hcov, _⟩ :=
    cycle_path_first_hit_posa P C.walk C.isCycle pA pH h_wv₁ pB hP_eq hdisj hA_first he hw_not
  obtain ⟨D', hD', hlen', hcyc'⟩ :=
    replace_two_with_two hmin.decomp hij (Piece.path P₁) (Piece.path P₂) h12
      (by rw [hi, hj]; exact hcov)
  rw [hi, hj] at hcyc'
  simp only [cycleCount_cons_path, cycleCount_cons_cycle, cycleCount_nil] at hcyc'
  have hle := hmin.min_cycles D' hD' (hlen'.symm ▸ hmin.len_le)
  omega

/-- **Switch `S1b` Forbidden in Minimal-Cycle Decompositions:**
Bridges `C3CycleKillExt.cycle_path_last_hit_chord_split` directly onto `IsMinCycleDecomp`! -/
theorem minimal_no_S1b {V : Type*} [DecidableEq V] {G : SimpleGraph V} {B : ℕ}
    {D : List (Piece G)} (hmin : IsMinCycleDecomp G B D)
    {i j : Fin D.length} (hij : i ≠ j) {P : PathPiece G} {C : CyclePiece G}
    (hi : D[i.val] = Piece.path P) (hj : D[j.val] = Piece.cycle C)
    {u w v : V} (pA : G.Walk P.fst u) (pML : G.Walk u w) (h_wv : G.Adj w v)
    (pB : G.Walk v P.snd)
    (hP_eq : P.walk = pA.append (pML.append (Walk.cons h_wv pB)))
    (hML_disj : ∀ z ∈ pML.support, z ∈ C.walk.support → z = u)
    (hB_last : ∀ z ∈ pB.support, z ∈ C.walk.support → z = v)
    (he : s(u, v) ∈ C.walk.edges) (hw_not : w ∉ C.walk.support) :
    False := by
  have hdisj : Disjoint P.walk.toSubgraph.edgeSet C.walk.toSubgraph.edgeSet := by
    have := piecePairwiseDisj_getElem_disjoint hmin.decomp.1 hij
    rwa [hi, hj] at this
  obtain ⟨Q₁, Q₂, h12, hcov, _⟩ :=
    cycle_path_last_hit_chord_split P C.walk C.isCycle pA pML h_wv pB hP_eq hdisj hML_disj
      hB_last he hw_not
  obtain ⟨D', hD', hlen', hcyc'⟩ :=
    replace_two_with_two hmin.decomp hij (Piece.path Q₁) (Piece.path Q₂) h12
      (by rw [hi, hj]; exact hcov)
  rw [hi, hj] at hcyc'
  simp only [cycleCount_cons_path, cycleCount_cons_cycle, cycleCount_nil] at hcyc'
  have hle := hmin.min_cycles D' hD' (hlen'.symm ▸ hmin.len_le)
  omega

/-- Split a walk `p : G.Walk u v` at the FIRST vertex satisfying predicate `S : V → Prop`. -/
lemma walk_split_at_first_pred {V : Type*} {G : SimpleGraph V}
    (S : V → Prop) [DecidablePred S] {u v : V} (p : G.Walk u v)
    (hhit : ∃ z ∈ p.support, S z) :
    ∃ (x : V) (p₁ : G.Walk u x) (p₂ : G.Walk x v),
      S x ∧ p = p₁.append p₂ ∧ ∀ z ∈ p₁.support, S z → z = x := by
  induction p with
  | nil =>
    rcases hhit with ⟨z, hz, hSz⟩
    simp only [Walk.support_nil, List.mem_singleton] at hz
    subst hz
    exact ⟨z, Walk.nil, Walk.nil, hSz, rfl, fun w hw _ => by simpa using hw⟩
  | @cons a b c hab q ih =>
    by_cases hSa : S a
    · exact ⟨a, Walk.nil, Walk.cons hab q, hSa, rfl, fun w hw _ => by simpa using hw⟩
    · have hhit_q : ∃ z ∈ q.support, S z := by
        rcases hhit with ⟨z, hz, hSz⟩
        rw [Walk.support_cons, List.mem_cons] at hz
        rcases hz with rfl | hz
        · exact (hSa hSz).elim
        · exact ⟨z, hz, hSz⟩
      obtain ⟨x, q₁, q₂, hSx, hq_eq, hfirst⟩ := ih hhit_q
      refine ⟨x, Walk.cons hab q₁, q₂, hSx, by rw [Walk.cons_append, ← hq_eq], ?_⟩
      intro z hz hSz
      rw [Walk.support_cons, List.mem_cons] at hz
      rcases hz with rfl | hz
      · exact (hSa hSz).elim
      · exact hfirst z hz hSz

/-- Split any walk `p : G.Walk u v` with `u ≠ v` at its final edge `w → v`. -/
lemma walk_split_last_edge {V : Type*} {G : SimpleGraph V} {u v : V}
    (p : G.Walk u v) (hne : u ≠ v) :
    ∃ (w : V) (pH : G.Walk u w) (h_wv : G.Adj w v),
      p = pH.append (Walk.cons h_wv Walk.nil) := by
  cases hrev : p.reverse with
  | nil =>
    exact (hne rfl).elim
  | @cons _ w _ hvw q =>
    refine ⟨w, q.reverse, hvw.symm, ?_⟩
    have h1 := congrArg Walk.reverse hrev
    rw [Walk.reverse_reverse, Walk.reverse_cons] at h1
    exact h1

/-- In any 3-cycle `c`, EVERY pair of distinct vertices `u ≠ v` on `c` is joined by an edge of `c`. -/
private lemma cycle_length_three_edge {V : Type*} {G : SimpleGraph V} {v₀ : V}
    (c : G.Walk v₀ v₀) (hlen : c.length = 3) {u v : V}
    (hu : u ∈ c.support) (hv : v ∈ c.support) (huv : u ≠ v) :
    s(u, v) ∈ c.edges := by
  cases c with
  | nil => simp at hlen
  | @cons _ v₁ _ h01 c1 =>
    cases c1 with
    | nil => simp at hlen
    | @cons _ v₂ _ h12 c2 =>
      cases c2 with
      | nil => simp at hlen
      | @cons _ v₃ _ h23 c3 =>
        cases c3 with
        | cons _ _ => simp at hlen
        | nil =>
          simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
            or_false] at hu hv
          simp only [Walk.edges_cons, Walk.edges_nil, List.mem_cons, List.not_mem_nil, or_false]
          rcases hu with rfl | rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl | rfl
          all_goals try exact (huv rfl).elim
          all_goals simp [Sym2.eq_swap]

/-- Left-cancellation for `Walk.append`. -/
private lemma walk_append_left_cancel {V : Type*} {G : SimpleGraph V} :
    ∀ {a b c : V} (p : G.Walk a b) {q₁ q₂ : G.Walk b c}, p.append q₁ = p.append q₂ → q₁ = q₂
  | _, _, _, Walk.nil, _, _, h => h
  | _, _, _, Walk.cons _ p, _, _, h => by
    simp only [Walk.cons_append, Walk.cons.injEq, heq_eq_eq, true_and] at h
    exact walk_append_left_cancel p h

/-- For a simple path `p = pA.append pRest`, `takeUntil` and `dropUntil` at the join vertex `u`
recover `pA` and `pRest` exactly! -/
private lemma takeUntil_dropUntil_append_of_isPath {V : Type*} [DecidableEq V] {G : SimpleGraph V} :
    ∀ {a u b : V} (pA : G.Walk a u) (pRest : G.Walk u b),
      (pA.append pRest).IsPath → ∀ (hu : u ∈ (pA.append pRest).support),
      (pA.append pRest).takeUntil u hu = pA ∧ (pA.append pRest).dropUntil u hu = pRest
  | _, _, _, Walk.nil, pRest, _, _ => by
    simp only [Walk.nil_append, Walk.takeUntil_first, Walk.dropUntil_first, and_self]
  | x, u, b, Walk.cons hxy q, pRest, hpath, hu => by
    have hcons : (Walk.cons hxy (q.append pRest)).IsPath := by
      simpa only [Walk.cons_append] using hpath
    have hne : x ≠ u := by
      have hnot := ((Walk.cons_isPath_iff hxy (q.append pRest)).mp hcons).2
      intro hxu; subst hxu
      exact hnot ((Walk.mem_support_append_iff q pRest).mpr (Or.inr (Walk.start_mem_support pRest)))
    have hu' : u ∈ (q.append pRest).support :=
      (Walk.mem_support_append_iff q pRest).mpr (Or.inr (Walk.start_mem_support pRest))
    have ⟨ht, _⟩ := takeUntil_dropUntil_append_of_isPath q pRest hcons.of_cons hu'
    constructor
    · simp only [Walk.cons_append]
      rw [Walk.takeUntil_cons (h := hne) (hwp := hu'), ht]
    · simp only [Walk.cons_append]
      have hspec := Walk.take_spec (Walk.cons hxy (q.append pRest)) hu
      rw [Walk.takeUntil_cons (h := hne) (hwp := hu'), ht] at hspec
      exact walk_append_left_cancel (Walk.cons hxy q) (by simpa only [Walk.cons_append] using hspec)

/-- Corollary for `p = pA.append pRest` where `p` is an arbitrary walk expression (e.g. `P.walk`). -/
private lemma takeUntil_dropUntil_eq_of_split {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {a u b : V} {p : G.Walk a b} {pA : G.Walk a u} {pRest : G.Walk u b}
    (hp_eq : p = pA.append pRest) (hpath : p.IsPath) (hu : u ∈ p.support) :
    p.takeUntil u hu = pA ∧ p.dropUntil u hu = pRest := by
  subst hp_eq
  exact takeUntil_dropUntil_append_of_isPath pA pRest hpath hu

/-- **NO Path Touches a 3-Cycle in a Minimal-Cycle Decomposition (`no_path_touches_C3`):**
In ANY `IsMinCycleDecomp G B D`, if `D[i] = Piece.path P`, `D[j] = Piece.cycle C` (`i ≠ j`),
and `C.walk.length = 3`, then `P` and `C` are **100% VERTEX-DISJOINT**! -/
theorem no_path_touches_C3 {V : Type*} [DecidableEq V] {G : SimpleGraph V} {B : ℕ}
    {D : List (Piece G)} (hmin : IsMinCycleDecomp G B D)
    {i j : Fin D.length} (hij : i ≠ j) {P : PathPiece G} {C : CyclePiece G}
    (hi : D[i.val] = Piece.path P) (hj : D[j.val] = Piece.cycle C)
    (hlen3 : C.walk.length = 3) :
    ∀ x : V, x ∈ P.walk.support → x ∉ C.walk.support := by
  intro x hxP hxC
  have hdisj : Disjoint P.walk.toSubgraph.edgeSet C.walk.toSubgraph.edgeSet := by
    have := piecePairwiseDisj_getElem_disjoint hmin.decomp.1 hij
    rwa [hi, hj] at this
  obtain ⟨u₁, pA, pRest, hu₁C, hP_split, hA_first⟩ :=
    walk_split_at_first_pred (fun z => z ∈ C.walk.support) P.walk ⟨x, hxP, hxC⟩
  by_cases hsecond : ∃ z ∈ pRest.support, z ∈ C.walk.support ∧ z ≠ u₁
  · obtain ⟨v₁, pMid, pB, ⟨hv₁C, hv₁_ne⟩, hRest_split, hMid_first⟩ :=
      walk_split_at_first_pred (fun z => z ∈ C.walk.support ∧ z ≠ u₁) pRest hsecond
    obtain ⟨w, pH, h_wv₁, hMid_eq⟩ := walk_split_last_edge pMid hv₁_ne.symm
    have hP_full : P.walk = pA.append (pH.append (Walk.cons h_wv₁ pB)) := by
      rw [hP_split, hRest_split, hMid_eq, ← Walk.append_assoc, Walk.cons_append, Walk.nil_append]
    have he_u₁v₁ : s(u₁, v₁) ∈ C.walk.edges :=
      cycle_length_three_edge C.walk hlen3 hu₁C hv₁C hv₁_ne.symm
    have hw_not_C : w ∉ C.walk.support := by
      intro hwC
      by_cases hwu : w = u₁
      · subst hwu
        have heP : s(w, v₁) ∈ P.walk.toSubgraph.edgeSet := by
          rw [hP_full, Walk.mem_edges_toSubgraph, Walk.edges_append, Walk.edges_append,
            Walk.edges_cons]
          simp
        have heC : s(w, v₁) ∈ C.walk.toSubgraph.edgeSet :=
          (Walk.mem_edges_toSubgraph C.walk).mpr he_u₁v₁
        exact Set.disjoint_left.mp hdisj heP heC
      · have hw_mid : w ∈ pMid.support := by
          rw [hMid_eq, Walk.mem_support_append_iff]; exact Or.inl (Walk.end_mem_support pH)
        have hweq : w = v₁ := hMid_first w hw_mid ⟨hwC, hwu⟩
        exact h_wv₁.ne hweq
    exact minimal_no_S4_master hmin hij hi hj pA pH h_wv₁ pB hP_full hA_first he_u₁v₁ hw_not_C
  · push Not at hsecond
    -- Pick a neighbor `x₁` of `u₁` on the 3-cycle `C`!
    obtain ⟨x₁, he_u₁x₁⟩ : ∃ x₁ : V, s(u₁, x₁) ∈ C.walk.edges := by
      cases hc : C.walk with
      | nil => simp [hc] at hlen3
      | @cons _ y _ hadj q =>
        by_cases huy : u₁ = C.base
        · subst huy; exact ⟨y, by simp⟩
        · refine ⟨C.base, ?_⟩
          rw [← hc]
          exact cycle_length_three_edge C.walk hlen3 hu₁C (Walk.start_mem_support C.walk) huy
    have hx₁_C : x₁ ∈ C.walk.support := Walk.snd_mem_support_of_mem_edges C.walk he_u₁x₁
    have hx₁_ne : x₁ ≠ u₁ := ((C.walk.adj_of_mem_edges he_u₁x₁).ne).symm
    have hu₁P : u₁ ∈ P.walk.support := by
      rw [hP_split, Walk.mem_support_append_iff]; exact Or.inl (Walk.end_mem_support pA)
    have ⟨htake, hdrop⟩ := takeUntil_dropUntil_eq_of_split hP_split P.isPath hu₁P
    have hfirst_tu : ∀ u ∈ (P.walk.takeUntil u₁ hu₁P).support, u ∈ C.walk.support → u = u₁ := by
      rw [htake]; exact hA_first
    have hx₁_not_drop : x₁ ∉ (P.walk.dropUntil u₁ hu₁P).support := by
      rw [hdrop]; intro hmem; exact hx₁_ne (hsecond x₁ hmem hx₁_C)
    exact minimal_no_S1 hmin hij hi hj hu₁P hfirst_tu he_u₁x₁ hx₁_not_drop

/-- Cyclic coordinates `(a, b, c, d)` of a 4-cycle starting at any vertex `a ∈ cyc.support`. -/
private lemma cycle_length_four_coords {V : Type*} {G : SimpleGraph V} {v₀ : V}
    (cyc : G.Walk v₀ v₀) (hcyc : cyc.IsCycle) (hlen : cyc.length = 4)
    {a : V} (ha : a ∈ cyc.support) :
    ∃ b c d : V,
      a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a ∧
      (∀ z : V, z ∈ cyc.support ↔ z = a ∨ z = b ∨ z = c ∨ z = d) ∧
      cyc.toSubgraph.edgeSet = {s(a, b), s(b, c), s(c, d), s(d, a)} ∧
      s(a, b) ∈ cyc.edges ∧ s(b, c) ∈ cyc.edges ∧ s(c, d) ∈ cyc.edges ∧ s(d, a) ∈ cyc.edges := by
  cases cyc with
  | nil => simp at hlen
  | @cons _ v₁ _ h01 c1 =>
    cases c1 with
    | nil => simp at hlen
    | @cons _ v₂ _ h12 c2 =>
      cases c2 with
      | nil => simp at hlen
      | @cons _ v₃ _ h23 c3 =>
        cases c3 with
        | nil => simp at hlen
        | @cons _ v₄ _ h34 c4 =>
          cases c4 with
          | cons _ _ => simp at hlen
          | nil =>
            have hnd : [v₁, v₂, v₃, v₀].Nodup := by
              have := hcyc.support_nodup
              simpa [Walk.support_cons, Walk.support_nil] using this
            simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
              List.nodup_nil, and_true] at hnd
            rcases hnd with ⟨⟨h12n, h13n, h10n⟩, ⟨h23n, h20n⟩, ⟨h30n, _⟩⟩
            have h01n : v₀ ≠ v₁ := Ne.symm h10n
            have h02n : v₀ ≠ v₂ := Ne.symm h20n
            have h03n : v₀ ≠ v₃ := Ne.symm h30n
            have h12' : v₁ ≠ v₂ := h12n
            have h13' : v₁ ≠ v₃ := h13n
            have h23' : v₂ ≠ v₃ := h23n
            have h10' : v₁ ≠ v₀ := h10n
            have h20' : v₂ ≠ v₀ := h20n
            have h30' : v₃ ≠ v₀ := h30n
            have hsupp : ∀ z : V, z ∈ (Walk.cons h01 (Walk.cons h12 (Walk.cons h23
                (Walk.cons h34 Walk.nil)))).support ↔ z = v₀ ∨ z = v₁ ∨ z = v₂ ∨ z = v₃ := by
              intro z; simp only [Walk.support_cons, Walk.support_nil, List.mem_cons,
                List.not_mem_nil, or_false]; tauto
            have hedges : (Walk.cons h01 (Walk.cons h12 (Walk.cons h23
                (Walk.cons h34 Walk.nil)))).toSubgraph.edgeSet =
                {s(v₀, v₁), s(v₁, v₂), s(v₂, v₃), s(v₃, v₀)} := by
              ext e
              simp only [Walk.mem_edges_toSubgraph, Walk.edges_cons, Walk.edges_nil, List.mem_cons,
                List.not_mem_nil, or_false, Set.mem_insert_iff, Set.mem_singleton_iff]
            rw [hsupp] at ha
            rcases ha with rfl | rfl | rfl | rfl
            · refine ⟨v₁, v₂, v₃, h01n, h02n, h03n, h12', h13', h23', h01, h12, h23, h34,
                hsupp, hedges, ?_, ?_, ?_, ?_⟩ <;> simp [Walk.edges_cons]
            · refine ⟨v₂, v₃, v₀, h12', h13', h10', h23', h20', h30', h12, h23, h34, h01,
                ?_, ?_, ?_, ?_, ?_, ?_⟩
              · intro z; rw [hsupp]; tauto
              · rw [hedges]; ext e; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
              all_goals simp [Walk.edges_cons]
            · refine ⟨v₃, v₀, v₁, h23', h20', h12'.symm, h30', h13'.symm, h01n, h23, h34, h01, h12,
                ?_, ?_, ?_, ?_, ?_, ?_⟩
              · intro z; rw [hsupp]; tauto
              · rw [hedges]; ext e; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
              all_goals simp [Walk.edges_cons]
            · refine ⟨v₀, v₁, v₂, h30', h13'.symm, h23'.symm, h01n, h02n, h12', h34, h01, h12, h23,
                ?_, ?_, ?_, ?_, ?_, ?_⟩
              · intro z; rw [hsupp]; tauto
              · rw [hedges]; ext e; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
              all_goals simp [Walk.edges_cons]

/-- Helper: `IsPath` for `p.append q` from `p.IsPath`, `q.IsPath`, and `p.support.Disjoint q.support.tail`. -/
private lemma isPath_append_of_disj_tail {V : Type*} {G : SimpleGraph V} {u v w : V}
    {p : G.Walk u v} {q : G.Walk v w} (hp : p.IsPath) (hq : q.IsPath)
    (hdisj : p.support.Disjoint q.support.tail) :
    (p.append q).IsPath := by
  refine Walk.IsPath.mk' ?_
  rw [Walk.support_append, List.nodup_append]
  refine ⟨hp.support_nodup, hq.support_nodup.tail, fun x hx y hy hxy => ?_⟩
  subst hxy
  exact hdisj hx hy

/-- Helper for `no_path_touches_C4` Subcase B2a: path `P = pA ++ (a — c) ++ pB` crossing a 4-cycle
`(a - b - c - d - a)` via the diagonal chord `a — c`, with `b, d ∉ P.support`. -/
private lemma c4_opposite_chord_split {V : Type*} {G : SimpleGraph V}
    {P : PathPiece G} {C : CyclePiece G} {a b c d : V}
    (hab_ne : a ≠ b) (hac_ne : a ≠ c) (had_ne : a ≠ d)
    (hbc_ne : b ≠ c) (hbd_ne : b ≠ d) (hcd_ne : c ≠ d)
    (hab : G.Adj a b) (hbc : G.Adj b c) (hcd : G.Adj c d) (hda : G.Adj d a)
    (hC_edges : C.walk.toSubgraph.edgeSet = {s(a, b), s(b, c), s(c, d), s(d, a)})
    (hdisj : Disjoint P.walk.toSubgraph.edgeSet C.walk.toSubgraph.edgeSet)
    (pA : G.Walk P.fst a) (h_ac : G.Adj a c) (pB : G.Walk c P.snd)
    (hP_eq : P.walk = pA.append ((Walk.cons h_ac Walk.nil).append pB))
    (hA_not_b : b ∉ pA.support) (hA_not_c : c ∉ pA.support) (hA_not_d : d ∉ pA.support)
    (hB_not_a : a ∉ pB.support) (hB_not_b : b ∉ pB.support) :
    ∃ P₁ P₂ : PathPiece G,
      Disjoint P₁.walk.toSubgraph.edgeSet P₂.walk.toSubgraph.edgeSet ∧
      P₁.walk.toSubgraph.edgeSet ∪ P₂.walk.toSubgraph.edgeSet =
        P.walk.toSubgraph.edgeSet ∪ C.walk.toSubgraph.edgeSet := by
  have hP_path : (pA.append ((Walk.cons h_ac Walk.nil).append pB)).IsPath := hP_eq ▸ P.isPath
  have hpA_path : pA.IsPath := hP_path.of_append_left
  have hpB_path : pB.IsPath := hP_path.of_append_right.of_append_right
  have hP_edges_nd := hP_path.isTrail.edges_nodup
  let w1 : G.Walk P.fst b :=
    pA.append (Walk.cons hda.symm (Walk.cons hcd.symm (Walk.cons hbc.symm Walk.nil)))
  let w2 : G.Walk b P.snd :=
    (Walk.cons hab.symm (Walk.cons h_ac Walk.nil)).append pB
  have hw1_path : w1.IsPath := by
    refine isPath_append_of_disj_tail hpA_path ?_ ?_
    · refine Walk.IsPath.mk' ?_
      simp [Walk.support_cons, had_ne, hac_ne, hab_ne, hcd_ne.symm, hbd_ne.symm, hbc_ne.symm]
    · intro z hzA hzT
      simp only [Walk.support_cons, Walk.support_nil, List.tail_cons, List.mem_cons,
        List.not_mem_nil, or_false] at hzT
      rcases hzT with rfl | rfl | rfl
      · exact hA_not_d hzA
      · exact hA_not_c hzA
      · exact hA_not_b hzA
  have hw2_path : w2.IsPath := by
    have hleft : (Walk.cons hab.symm (Walk.cons h_ac Walk.nil)).IsPath := by
      refine Walk.IsPath.mk' ?_
      simp [Walk.support_cons, hab_ne.symm, hbc_ne, hac_ne]
    refine isPath_append_of_disj_tail hleft hpB_path ?_
    intro z hzL hzT
    have hzB : z ∈ pB.support ∧ z ≠ c := by
      have hcons : pB.support = c :: pB.support.tail := (Walk.cons_tail_support pB).symm
      have hnd := hpB_path.support_nodup
      rw [hcons, List.nodup_cons] at hnd
      exact ⟨by rw [hcons]; exact List.mem_cons_of_mem _ hzT, fun h => hnd.1 (h ▸ hzT)⟩
    simp only [Walk.support_cons, Walk.support_nil, List.mem_cons,
      List.not_mem_nil, or_false] at hzL
    rcases hzL with rfl | rfl | rfl
    · exact hB_not_b hzB.1
    · exact hB_not_a hzB.1
    · exact hzB.2 rfl
  have hw1_ne : P.fst ≠ b := fun h => hA_not_b (h ▸ Walk.start_mem_support pA)
  have hw2_ne : b ≠ P.snd := fun h => hB_not_b (h ▸ Walk.end_mem_support pB)
  let P₁ : PathPiece G := ⟨P.fst, b, w1, hw1_path, hw1_ne⟩
  let P₂ : PathPiece G := ⟨b, P.snd, w2, hw2_path, hw2_ne⟩
  have hP_e : P.walk.toSubgraph.edgeSet =
      pA.toSubgraph.edgeSet ∪ ({s(a, c)} ∪ pB.toSubgraph.edgeSet) := by
    rw [hP_eq]; ext e; simp
  have hw1_e : P₁.walk.toSubgraph.edgeSet =
      pA.toSubgraph.edgeSet ∪ {s(a, d), s(d, c), s(c, b)} := by
    ext e; simp [P₁, w1]; tauto
  have hw2_e : P₂.walk.toSubgraph.edgeSet =
      {s(b, a), s(a, c)} ∪ pB.toSubgraph.edgeSet := by
    ext e; simp [P₂, w2]; tauto
  have h_edge_disj_AB : Disjoint pA.toSubgraph.edgeSet
      ({s(a, c)} ∪ pB.toSubgraph.edgeSet) := by
    rw [Walk.edges_append, Walk.cons_append, Walk.nil_append, Walk.edges_cons,
      List.nodup_append] at hP_edges_nd
    rw [Set.disjoint_left]
    intro e heA heR
    have heA' := (Walk.mem_edges_toSubgraph pA).mp heA
    have heR' : e ∈ s(a, c) :: pB.edges := by
      simp only [Set.mem_union, Set.mem_singleton_iff, Walk.mem_edges_toSubgraph] at heR
      simpa [List.mem_cons] using heR
    exact hP_edges_nd.2.2 e heA' e heR' rfl
  have h_pA_not_C : Disjoint pA.toSubgraph.edgeSet C.walk.toSubgraph.edgeSet :=
    hdisj.mono_left (by rw [hP_e]; exact Set.subset_union_left)
  have h_pB_not_C : Disjoint pB.toSubgraph.edgeSet C.walk.toSubgraph.edgeSet :=
    hdisj.mono_left (by
      rw [hP_e]; exact Set.Subset.trans Set.subset_union_right Set.subset_union_right)
  have h_ac_not_C : s(a, c) ∉ C.walk.toSubgraph.edgeSet :=
    Set.disjoint_left.mp hdisj (by rw [hP_e]; simp)
  have h12 : Disjoint P₁.walk.toSubgraph.edgeSet P₂.walk.toSubgraph.edgeSet := by
    rw [hw1_e, hw2_e, Set.disjoint_left]
    intro e he1 he2
    rcases he1 with heA | heC1
    · rcases he2 with heC2 | heB
      · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at heC2
        rcases heC2 with rfl | rfl
        · exact Set.disjoint_left.mp h_pA_not_C heA (by rw [hC_edges]; simp [Sym2.eq_swap])
        · exact Set.disjoint_left.mp h_edge_disj_AB heA (Or.inl rfl)
      · exact Set.disjoint_left.mp h_edge_disj_AB heA (Or.inr heB)
    · have heC : e ∈ C.walk.toSubgraph.edgeSet := by
        rw [hC_edges]
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at heC1 ⊢
        rcases heC1 with rfl | rfl | rfl <;> simp [Sym2.eq_swap]
      rcases he2 with heC2 | heB
      · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at heC1 heC2
        rcases heC2 with rfl | rfl
        · rcases heC1 with h | h | h
          · rw [Sym2.eq_iff] at h
            rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
            · exact hab_ne.symm h1
            · exact hbd_ne h1
          · rw [Sym2.eq_iff] at h
            rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
            · exact hbd_ne h1
            · exact hbc_ne h1
          · rw [Sym2.eq_iff] at h
            rcases h with ⟨h1, _⟩ | ⟨_, h2⟩
            · exact hbc_ne h1
            · exact hac_ne h2
        · exact h_ac_not_C heC
      · exact Set.disjoint_left.mp h_pB_not_C heB heC
  have hcov : P₁.walk.toSubgraph.edgeSet ∪ P₂.walk.toSubgraph.edgeSet =
      P.walk.toSubgraph.edgeSet ∪ C.walk.toSubgraph.edgeSet := by
    rw [hw1_e, hw2_e, hP_e, hC_edges]
    ext e
    simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
    have s1 : s(b, a) = s(a, b) := Sym2.eq_swap
    have s2 : s(c, b) = s(b, c) := Sym2.eq_swap
    have s3 : s(d, c) = s(c, d) := Sym2.eq_swap
    have s4 : s(a, d) = s(d, a) := Sym2.eq_swap
    rw [s1, s2, s3, s4]; tauto
  exact ⟨P₁, P₂, h12, hcov⟩

/-- Helper for `no_path_touches_C4` Subcase B2b: path `P = pA ++ (a → u) ++ pHRest ++ pB`
crossing a 4-cycle `(a - b - c - d - a)` at `{a, c}` with `pHRest : u ⇝ c` non-nil and
`b, d ∉ P.support`. -/
private lemma c4_opposite_arc_split {V : Type*} {G : SimpleGraph V}
    {P : PathPiece G} {C : CyclePiece G} {a b c d u w₁ : V}
    (hab_ne : a ≠ b) (hac_ne : a ≠ c) (had_ne : a ≠ d)
    (hbc_ne : b ≠ c) (hbd_ne : b ≠ d) (hcd_ne : c ≠ d)
    (hab : G.Adj a b) (hbc : G.Adj b c) (hcd : G.Adj c d) (hda : G.Adj d a)
    (hC_edges : C.walk.toSubgraph.edgeSet = {s(a, b), s(b, c), s(c, d), s(d, a)})
    (hdisj : Disjoint P.walk.toSubgraph.edgeSet C.walk.toSubgraph.edgeSet)
    (pA : G.Walk P.fst a) (h_au : G.Adj a u) (h_uw₁ : G.Adj u w₁)
    (pH'' : G.Walk w₁ c) (pB : G.Walk c P.snd)
    (hP_eq : P.walk = pA.append ((Walk.cons h_au (Walk.cons h_uw₁ pH'')).append pB))
    (hb_not_P : b ∉ P.walk.support) (hd_not_P : d ∉ P.walk.support)
    (hA_not_c : c ∉ pA.support) :
    ∃ P₁ P₂ : PathPiece G,
      Disjoint P₁.walk.toSubgraph.edgeSet P₂.walk.toSubgraph.edgeSet ∧
      P₁.walk.toSubgraph.edgeSet ∪ P₂.walk.toSubgraph.edgeSet =
        P.walk.toSubgraph.edgeSet ∪ C.walk.toSubgraph.edgeSet := by
  let pHRest : G.Walk u c := Walk.cons h_uw₁ pH''
  have hP_path : (pA.append ((Walk.cons h_au pHRest).append pB)).IsPath := hP_eq ▸ P.isPath
  have hpA_path : pA.IsPath := hP_path.of_append_left
  have hpHB_path : ((Walk.cons h_au pHRest).append pB).IsPath := hP_path.of_append_right
  have hpH_path : (Walk.cons h_au pHRest).IsPath := hpHB_path.of_append_left
  have hpHRest_path : pHRest.IsPath := hpH_path.of_cons
  have hpB_path : pB.IsPath := hpHB_path.of_append_right
  have hA_disj_H'B : pA.support.Disjoint (pHRest.append pB).support := by
    have hnd := hP_path.support_nodup
    rw [Walk.support_append, Walk.cons_append, Walk.support_cons, List.tail_cons,
      List.nodup_append] at hnd
    exact fun z hzL hzR => hnd.2.2 z hzL z hzR rfl
  have hA_not_b : b ∉ pA.support := fun h =>
    hb_not_P (hP_eq ▸ (Walk.mem_support_append_iff _ _).mpr (Or.inl h))
  have hB_not_a : a ∉ pB.support := fun haB =>
    hA_disj_H'B (Walk.end_mem_support pA)
      ((Walk.mem_support_append_iff _ _).mpr (Or.inr haB))
  have hB_not_d : d ∉ pB.support := fun h =>
    hd_not_P (hP_eq ▸ (Walk.mem_support_append_iff _ _).mpr
      (Or.inr ((Walk.mem_support_append_iff _ _).mpr (Or.inr h))))
  have hu_ne_a : u ≠ a := h_au.ne.symm
  have hHRest_not_a : a ∉ pHRest.support :=
    ((Walk.cons_isPath_iff h_au pHRest).mp hpH_path).2
  have hHRest_not_b : b ∉ pHRest.support := fun h =>
    hb_not_P (hP_eq ▸ (Walk.mem_support_append_iff _ _).mpr
      (Or.inr ((Walk.mem_support_append_iff _ _).mpr
        (Or.inl (List.mem_cons_of_mem _ h)))))
  have hHRest_not_d : d ∉ pHRest.support := fun h =>
    hd_not_P (hP_eq ▸ (Walk.mem_support_append_iff _ _).mpr
      (Or.inr ((Walk.mem_support_append_iff _ _).mpr
        (Or.inl (List.mem_cons_of_mem _ h)))))
  have hu_ne_c : u ≠ c := by
    intro huc
    have hndR := hpHRest_path.support_nodup
    rw [Walk.support_cons, List.nodup_cons] at hndR
    exact hndR.1 (huc ▸ Walk.end_mem_support pH'')
  have hu_not_B : u ∉ pB.support := by
    intro huB
    have huB_tail : u ∈ pB.support.tail := by
      rw [← Walk.cons_tail_support pB, List.mem_cons] at huB
      exact huB.resolve_left hu_ne_c
    have hnd2 := hpHB_path.support_nodup
    rw [Walk.support_append, List.nodup_append] at hnd2
    exact hnd2.2.2 u (by simp [pHRest, Walk.support_cons]) u huB_tail rfl
  have hu_ne_d : u ≠ d := fun h => hHRest_not_d (h ▸ Walk.start_mem_support pHRest)
  let w1 : G.Walk P.fst u :=
    pA.append ((Walk.cons hab (Walk.cons hbc Walk.nil)).append pHRest.reverse)
  let w2 : G.Walk u P.snd :=
    (Walk.cons h_au.symm (Walk.cons hda.symm (Walk.cons hcd.symm Walk.nil))).append pB
  have habc_path : (Walk.cons hab (Walk.cons hbc Walk.nil)).IsPath := by
    refine Walk.IsPath.mk' ?_
    simp [Walk.support_cons, hab_ne, hac_ne, hbc_ne]
  have hmid1_path : ((Walk.cons hab (Walk.cons hbc Walk.nil)).append pHRest.reverse).IsPath := by
    refine isPath_append_of_disj_tail habc_path hpHRest_path.reverse ?_
    intro z hzL hzT
    have hzR : z ∈ pHRest.support ∧ z ≠ c := by
      have hcons : pHRest.reverse.support = c :: pHRest.reverse.support.tail :=
        (Walk.cons_tail_support pHRest.reverse).symm
      have hnd := hpHRest_path.reverse.support_nodup
      rw [hcons, List.nodup_cons] at hnd
      have hmem : z ∈ pHRest.reverse.support := by
        rw [hcons]; exact List.mem_cons_of_mem _ hzT
      rw [Walk.support_reverse, List.mem_reverse] at hmem
      exact ⟨hmem, fun h => hnd.1 (h ▸ hzT)⟩
    simp only [Walk.support_cons, Walk.support_nil, List.mem_cons,
      List.not_mem_nil, or_false] at hzL
    rcases hzL with rfl | rfl | rfl
    · exact hHRest_not_a hzR.1
    · exact hHRest_not_b hzR.1
    · exact hzR.2 rfl
  have hw1_path : w1.IsPath := by
    refine isPath_append_of_disj_tail hpA_path hmid1_path ?_
    intro z hzA hzT
    rw [Walk.support_append, Walk.support_cons, List.cons_append, List.tail_cons,
      List.mem_append] at hzT
    rcases hzT with hzBC | hzR
    · simp only [Walk.support_cons, Walk.support_nil, List.mem_cons,
        List.not_mem_nil, or_false] at hzBC
      rcases hzBC with rfl | rfl
      · exact hA_not_b hzA
      · exact hA_not_c hzA
    · have hzR' : z ∈ pHRest.support := by
        have hmem : z ∈ pHRest.reverse.support := List.mem_of_mem_tail hzR
        rwa [Walk.support_reverse, List.mem_reverse] at hmem
      exact hA_disj_H'B hzA ((Walk.mem_support_append_iff _ _).mpr (Or.inl hzR'))
  have huadc_path :
      (Walk.cons h_au.symm (Walk.cons hda.symm (Walk.cons hcd.symm Walk.nil))).IsPath := by
    refine Walk.IsPath.mk' ?_
    simp [Walk.support_cons, hu_ne_a, hu_ne_d, hu_ne_c, had_ne, hac_ne, hcd_ne.symm]
  have hw2_path : w2.IsPath := by
    refine isPath_append_of_disj_tail huadc_path hpB_path ?_
    intro z hzL hzT
    have hzB : z ∈ pB.support ∧ z ≠ c := by
      have hcons : pB.support = c :: pB.support.tail := (Walk.cons_tail_support pB).symm
      have hnd := hpB_path.support_nodup
      rw [hcons, List.nodup_cons] at hnd
      exact ⟨by rw [hcons]; exact List.mem_cons_of_mem _ hzT, fun h => hnd.1 (h ▸ hzT)⟩
    simp only [Walk.support_cons, Walk.support_nil, List.mem_cons,
      List.not_mem_nil, or_false] at hzL
    rcases hzL with rfl | rfl | rfl | rfl
    · exact hu_not_B hzB.1
    · exact hB_not_a hzB.1
    · exact hB_not_d hzB.1
    · exact hzB.2 rfl
  have hw1_ne : P.fst ≠ u := fun h =>
    hA_disj_H'B (h ▸ Walk.start_mem_support pA)
      ((Walk.mem_support_append_iff _ _).mpr (Or.inl (Walk.start_mem_support pHRest)))
  have hw2_ne : u ≠ P.snd := fun h => hu_not_B (h ▸ Walk.end_mem_support pB)
  let P₁ : PathPiece G := ⟨P.fst, u, w1, hw1_path, hw1_ne⟩
  let P₂ : PathPiece G := ⟨u, P.snd, w2, hw2_path, hw2_ne⟩
  have hP_e : P.walk.toSubgraph.edgeSet =
      pA.toSubgraph.edgeSet ∪
        ({s(a, u)} ∪ (pHRest.toSubgraph.edgeSet ∪ pB.toSubgraph.edgeSet)) := by
    have hEq' : P.walk = pA.append ((Walk.cons h_au pHRest).append pB) := hP_eq
    rw [hEq']
    ext e
    simp only [Walk.mem_edges_toSubgraph, Walk.edges_append, Walk.edges_cons, List.mem_append,
      List.mem_cons, Set.mem_union, Set.mem_singleton_iff]
    tauto
  have hw1_e : P₁.walk.toSubgraph.edgeSet =
      pA.toSubgraph.edgeSet ∪ ({s(a, b), s(b, c)} ∪ pHRest.toSubgraph.edgeSet) := by
    ext e
    change e ∈ w1.toSubgraph.edgeSet ↔ _
    simp only [w1, Walk.mem_edges_toSubgraph, Walk.edges_append, Walk.edges_cons, Walk.edges_nil,
      Walk.edges_reverse, List.mem_append, List.mem_cons, List.not_mem_nil, List.mem_reverse,
      Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, or_false]
  have hw2_e : P₂.walk.toSubgraph.edgeSet =
      {s(u, a), s(a, d), s(d, c)} ∪ pB.toSubgraph.edgeSet := by
    ext e
    change e ∈ w2.toSubgraph.edgeSet ↔ _
    simp only [w2, Walk.mem_edges_toSubgraph, Walk.edges_append, Walk.edges_cons, Walk.edges_nil,
      List.mem_append, List.mem_cons, List.not_mem_nil, Set.mem_union, Set.mem_insert_iff,
      Set.mem_singleton_iff, or_false]
  have hP_edges_nd := hP_path.isTrail.edges_nodup
  have hP_nd : (pA.edges ++ (s(a, u) :: (pHRest.edges ++ pB.edges))).Nodup := by
    simpa [pHRest, Walk.edges_append, Walk.edges_cons, List.cons_append] using hP_edges_nd
  have h_disj_A_rest : Disjoint pA.toSubgraph.edgeSet
      ({s(a, u)} ∪ (pHRest.toSubgraph.edgeSet ∪ pB.toSubgraph.edgeSet)) := by
    rw [List.nodup_append] at hP_nd
    rw [Set.disjoint_left]
    intro e heA heR
    have heA' := (Walk.mem_edges_toSubgraph pA).mp heA
    have heR' : e ∈ s(a, u) :: (pHRest.edges ++ pB.edges) := by
      simp only [Set.mem_union, Set.mem_singleton_iff, Walk.mem_edges_toSubgraph] at heR
      simpa [List.mem_cons, List.mem_append] using heR
    exact hP_nd.2.2 e heA' e heR' rfl
  have h_disj_au_HRestB : s(a, u) ∉ pHRest.toSubgraph.edgeSet ∧
      s(a, u) ∉ pB.toSubgraph.edgeSet := by
    rw [List.nodup_append, List.nodup_cons] at hP_nd
    have hnot := hP_nd.2.1.1
    rw [List.mem_append, not_or] at hnot
    exact ⟨fun h => hnot.1 ((Walk.mem_edges_toSubgraph pHRest).mp h),
      fun h => hnot.2 ((Walk.mem_edges_toSubgraph pB).mp h)⟩
  have h_disj_HRest_B : Disjoint pHRest.toSubgraph.edgeSet pB.toSubgraph.edgeSet := by
    rw [List.nodup_append, List.nodup_cons, List.nodup_append] at hP_nd
    rw [Set.disjoint_left]
    intro e h1 h2
    exact hP_nd.2.1.2.2.2 e ((Walk.mem_edges_toSubgraph pHRest).mp h1)
      e ((Walk.mem_edges_toSubgraph pB).mp h2) rfl
  have h_pA_not_C : Disjoint pA.toSubgraph.edgeSet C.walk.toSubgraph.edgeSet :=
    hdisj.mono_left (by rw [hP_e]; exact Set.subset_union_left)
  have h_pHRest_not_C : Disjoint pHRest.toSubgraph.edgeSet C.walk.toSubgraph.edgeSet :=
    hdisj.mono_left (by
      rw [hP_e]; intro e he; exact Or.inr (Or.inr (Or.inl he)))
  have h_pB_not_C : Disjoint pB.toSubgraph.edgeSet C.walk.toSubgraph.edgeSet :=
    hdisj.mono_left (by
      rw [hP_e]; intro e he; exact Or.inr (Or.inr (Or.inr he)))
  have h_au_not_C : s(a, u) ∉ C.walk.toSubgraph.edgeSet :=
    Set.disjoint_left.mp hdisj (by rw [hP_e]; simp)
  have h12 : Disjoint P₁.walk.toSubgraph.edgeSet P₂.walk.toSubgraph.edgeSet := by
    rw [hw1_e, hw2_e, Set.disjoint_left]
    intro e he1 he2
    rcases he1 with heA | (heC1 | heH)
    · rcases he2 with heC2 | heB
      · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at heC2
        rcases heC2 with rfl | rfl | rfl
        · rw [Sym2.eq_swap] at heA
          exact Set.disjoint_left.mp h_disj_A_rest heA (Or.inl rfl)
        · exact Set.disjoint_left.mp h_pA_not_C heA (by rw [hC_edges]; simp [Sym2.eq_swap])
        · exact Set.disjoint_left.mp h_pA_not_C heA (by rw [hC_edges]; simp [Sym2.eq_swap])
      · exact Set.disjoint_left.mp h_disj_A_rest heA (Or.inr (Or.inr heB))
    · have heC : e ∈ C.walk.toSubgraph.edgeSet := by
        rw [hC_edges]
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at heC1 ⊢
        rcases heC1 with rfl | rfl <;> simp
      rcases he2 with heC2 | heB
      · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at heC1 heC2
        rcases heC2 with rfl | rfl | rfl
        · rw [Sym2.eq_swap] at heC; exact h_au_not_C heC
        · rcases heC1 with h | h
          · rw [Sym2.eq_iff] at h
            rcases h with ⟨_, h2⟩ | ⟨h1, _⟩
            · exact hbd_ne.symm h2
            · exact hab_ne h1
          · rw [Sym2.eq_iff] at h
            rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
            · exact hab_ne h1
            · exact hac_ne h1
        · rcases heC1 with h | h
          · rw [Sym2.eq_iff] at h
            rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
            · exact had_ne.symm h1
            · exact hbd_ne.symm h1
          · rw [Sym2.eq_iff] at h
            rcases h with ⟨h1, _⟩ | ⟨_, h2⟩
            · exact hbd_ne.symm h1
            · exact hbc_ne.symm h2
      · exact Set.disjoint_left.mp h_pB_not_C heB heC
    · rcases he2 with heC2 | heB
      · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at heC2
        rcases heC2 with rfl | rfl | rfl
        · rw [Sym2.eq_swap] at heH; exact h_disj_au_HRestB.1 heH
        · exact Set.disjoint_left.mp h_pHRest_not_C heH
            (by rw [hC_edges]; simp [Sym2.eq_swap])
        · exact Set.disjoint_left.mp h_pHRest_not_C heH
            (by rw [hC_edges]; simp [Sym2.eq_swap])
      · exact Set.disjoint_left.mp h_disj_HRest_B heH heB
  have hcov : P₁.walk.toSubgraph.edgeSet ∪ P₂.walk.toSubgraph.edgeSet =
      P.walk.toSubgraph.edgeSet ∪ C.walk.toSubgraph.edgeSet := by
    rw [hw1_e, hw2_e, hP_e, hC_edges]
    ext e
    simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
    have s1 : s(u, a) = s(a, u) := Sym2.eq_swap
    have s2 : s(a, d) = s(d, a) := Sym2.eq_swap
    have s3 : s(d, c) = s(c, d) := Sym2.eq_swap
    rw [s1, s2, s3]
    constructor
    · rintro ((hA | ((rfl | rfl) | hH)) | ((rfl | rfl | rfl) | hB))
      · exact Or.inl (Or.inl hA)
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inl (Or.inr (Or.inr (Or.inl hH)))
      · exact Or.inl (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inl (Or.inr (Or.inr (Or.inr hB)))
    · rintro ((hA | (rfl | (hH | hB))) | (rfl | rfl | rfl | rfl))
      · exact Or.inl (Or.inl hA)
      · exact Or.inr (Or.inl (Or.inl rfl))
      · exact Or.inl (Or.inr (Or.inr hH))
      · exact Or.inr (Or.inr hB)
      · exact Or.inl (Or.inr (Or.inl (Or.inl rfl)))
      · exact Or.inl (Or.inr (Or.inl (Or.inr rfl)))
      · exact Or.inr (Or.inl (Or.inr (Or.inr rfl)))
      · exact Or.inr (Or.inl (Or.inr (Or.inl rfl)))
  exact ⟨P₁, P₂, h12, hcov⟩

/-- **NO Path Touches a 4-Cycle in a Minimal-Cycle Decomposition (`no_path_touches_C4`):**
In ANY `IsMinCycleDecomp G B D`, if `D[i] = Piece.path P`, `D[j] = Piece.cycle C` (`i ≠ j`),
and `C.walk.length = 4`, then `P` and `C` are **100% VERTEX-DISJOINT**! -/
theorem no_path_touches_C4 {V : Type*} [DecidableEq V] {G : SimpleGraph V} {B : ℕ}
    {D : List (Piece G)} (hmin : IsMinCycleDecomp G B D)
    {i j : Fin D.length} (hij : i ≠ j) {P : PathPiece G} {C : CyclePiece G}
    (hi : D[i.val] = Piece.path P) (hj : D[j.val] = Piece.cycle C)
    (hlen4 : C.walk.length = 4) :
    ∀ x : V, x ∈ P.walk.support → x ∉ C.walk.support := by
  intro x hxP hxC
  have hdisj : Disjoint P.walk.toSubgraph.edgeSet C.walk.toSubgraph.edgeSet := by
    have := piecePairwiseDisj_getElem_disjoint hmin.decomp.1 hij
    rwa [hi, hj] at this
  obtain ⟨a, pA, pRest, haC, hP_split, hA_first⟩ :=
    walk_split_at_first_pred (fun z => z ∈ C.walk.support) P.walk ⟨x, hxP, hxC⟩
  obtain ⟨b, c, d, hab_ne, hac_ne, had_ne, hbc_ne, hbd_ne, hcd_ne,
    hab, hbc, hcd, hda, hC_supp, hC_edges, he_ab, he_bc, he_cd, he_da⟩ :=
    cycle_length_four_coords C.walk C.isCycle hlen4 haC
  -- Case A: `pRest` visits `b` or `d` -> `S4_master` kills `{P, C}`!
  by_cases hbd_hit : ∃ z ∈ pRest.support, z = b ∨ z = d
  · obtain ⟨v₁, pMid, pB, hv₁_bd, hRest_split, hMid_first⟩ :=
      walk_split_at_first_pred (fun z => z = b ∨ z = d) pRest hbd_hit
    have hv₁_ne_a : v₁ ≠ a := by
      rcases hv₁_bd with rfl | rfl
      · exact hab_ne.symm
      · exact had_ne.symm
    obtain ⟨w, pH, h_wv₁, hMid_eq⟩ := walk_split_last_edge pMid hv₁_ne_a.symm
    have hP_full : P.walk = pA.append (pH.append (Walk.cons h_wv₁ pB)) := by
      rw [hP_split, hRest_split, hMid_eq, ← Walk.append_assoc, Walk.cons_append, Walk.nil_append]
    have he_av₁ : s(a, v₁) ∈ C.walk.edges := by
      rcases hv₁_bd with rfl | rfl
      · exact he_ab
      · rwa [Sym2.eq_swap]
    have he_cv₁ : s(c, v₁) ∈ C.walk.edges := by
      rcases hv₁_bd with rfl | rfl
      · rwa [Sym2.eq_swap]
      · exact he_cd
    have hw_not_C : w ∉ C.walk.support := by
      intro hwC
      rw [hC_supp] at hwC
      have heP : s(w, v₁) ∈ P.walk.toSubgraph.edgeSet := by
        rw [hP_full, Walk.mem_edges_toSubgraph, Walk.edges_append, Walk.edges_append,
          Walk.edges_cons]
        simp
      have hw_mid : w ∈ pMid.support := by
        rw [hMid_eq, Walk.mem_support_append_iff]; exact Or.inl (Walk.end_mem_support pH)
      rcases hwC with hwa | hwb | hwc | hwd
      · rw [hwa] at heP
        exact Set.disjoint_left.mp hdisj heP ((Walk.mem_edges_toSubgraph C.walk).mpr he_av₁)
      · exact h_wv₁.ne (hMid_first w hw_mid (Or.inl hwb))
      · rw [hwc] at heP
        exact Set.disjoint_left.mp hdisj heP ((Walk.mem_edges_toSubgraph C.walk).mpr he_cv₁)
      · exact h_wv₁.ne (hMid_first w hw_mid (Or.inr hwd))
    exact minimal_no_S4_master hmin hij hi hj pA pH h_wv₁ pB hP_full hA_first he_av₁ hw_not_C
  · -- Case B: neither `b` nor `d` appears in `pRest` (hence neither appears anywhere in `P`!)
    push Not at hbd_hit
    have hb_not_P : b ∉ P.walk.support := by
      rw [hP_split, Walk.mem_support_append_iff]
      rintro (hbA | hbR)
      · exact hab_ne.symm (hA_first b hbA ((hC_supp b).mpr (Or.inr (Or.inl rfl))))
      · exact (hbd_hit b hbR).1 rfl
    have hd_not_P : d ∉ P.walk.support := by
      rw [hP_split, Walk.mem_support_append_iff]
      rintro (hdA | hdR)
      · exact had_ne.symm (hA_first d hdA ((hC_supp d).mpr (Or.inr (Or.inr (Or.inr rfl)))))
      · exact (hbd_hit d hdR).2 rfl
    by_cases hc_hit : c ∈ pRest.support
    · -- Subcase B2: `P` hits `C` at `{a, c}` (never `b` or `d`)!
      obtain ⟨c', pH, pB, hc'_eq, hRest_split, _⟩ :=
        walk_split_at_first_pred (fun z => z = c) pRest ⟨c, hc_hit, rfl⟩
      subst c'
      have hP_full : P.walk = pA.append (pH.append pB) := by rw [hP_split, hRest_split]
      have hA_not_b : b ∉ pA.support := fun h =>
        hb_not_P (hP_full ▸ (Walk.mem_support_append_iff _ _).mpr (Or.inl h))
      have hA_not_d : d ∉ pA.support := fun h =>
        hd_not_P (hP_full ▸ (Walk.mem_support_append_iff _ _).mpr (Or.inl h))
      have hA_not_c : c ∉ pA.support := fun h =>
        hac_ne.symm (hA_first c h ((hC_supp c).mpr (Or.inr (Or.inr (Or.inl rfl)))))
      have hB_not_b : b ∉ pB.support := fun h =>
        hb_not_P (hP_full ▸ (Walk.mem_support_append_iff _ _).mpr
          (Or.inr ((Walk.mem_support_append_iff _ _).mpr (Or.inr h))))
      cases pH with
      | nil => exact (hac_ne rfl).elim
      | @cons _ u _ h_au pH' =>
        have hP_path' : (pA.append ((Walk.cons h_au pH').append pB)).IsPath := hP_full ▸ P.isPath
        have hB_not_a : a ∉ pB.support := by
          have hnd := hP_path'.support_nodup
          rw [Walk.support_append, Walk.cons_append, Walk.support_cons, List.tail_cons,
            List.nodup_append] at hnd
          intro haB
          exact hnd.2.2 a (Walk.end_mem_support pA) a
            ((Walk.mem_support_append_iff _ _).mpr (Or.inr haB)) rfl
        have hsplit : ∃ P₁ P₂ : PathPiece G,
            Disjoint P₁.walk.toSubgraph.edgeSet P₂.walk.toSubgraph.edgeSet ∧
            P₁.walk.toSubgraph.edgeSet ∪ P₂.walk.toSubgraph.edgeSet =
              P.walk.toSubgraph.edgeSet ∪ C.walk.toSubgraph.edgeSet := by
          cases pH' with
          | nil =>
            exact c4_opposite_chord_split hab_ne hac_ne had_ne hbc_ne hbd_ne hcd_ne
              hab hbc hcd hda hC_edges hdisj pA h_au pB hP_full
              hA_not_b hA_not_c hA_not_d hB_not_a hB_not_b
          | @cons _ w₁ _ h_uw₁ pH'' =>
            exact c4_opposite_arc_split hab_ne hac_ne had_ne hbc_ne hbd_ne hcd_ne
              hab hbc hcd hda hC_edges hdisj pA h_au h_uw₁ pH'' pB hP_full
              hb_not_P hd_not_P hA_not_c
        obtain ⟨P₁, P₂, h12, hcov⟩ := hsplit
        obtain ⟨D', hD', hlen', hcyc'⟩ :=
          replace_two_with_two hmin.decomp hij (Piece.path P₁) (Piece.path P₂) h12
            (by rw [hi, hj]; exact hcov)
        rw [hi, hj] at hcyc'
        simp only [cycleCount_cons_path, cycleCount_cons_cycle, cycleCount_nil] at hcyc'
        have hle := hmin.min_cycles D' hD' (hlen'.symm ▸ hmin.len_le)
        omega
    · -- Subcase B1: `P` hits `C` ONLY at `a` -> `minimal_no_S1`!
      have haP : a ∈ P.walk.support := by
        rw [hP_split, Walk.mem_support_append_iff]; exact Or.inl (Walk.end_mem_support pA)
      have ⟨htake, hdrop⟩ := takeUntil_dropUntil_eq_of_split hP_split P.isPath haP
      have hfirst_tu : ∀ u ∈ (P.walk.takeUntil a haP).support, u ∈ C.walk.support → u = a := by
        rw [htake]; exact hA_first
      have hb_not_drop : b ∉ (P.walk.dropUntil a haP).support := by
        rw [hdrop]; intro hmem; exact (hbd_hit b hmem).1 rfl
      exact minimal_no_S1 hmin hij hi hj haP hfirst_tu he_ab hb_not_drop

/-! ## 3. 1-Line Pigeonhole Law (`exists_non_spanning_piece_of_pos_cycleCount`) -/

/-- Vertex support `Finset V` of a `Piece G`. -/
def pieceSupport {V : Type*} [DecidableEq V] {G : SimpleGraph V} : Piece G → Finset V
  | Piece.path P => P.walk.support.toFinset
  | Piece.cycle C => C.walk.support.toFinset

/-- Edge finset of a `Piece G`. -/
def pieceEdgeFinset {V : Type*} [DecidableEq V] {G : SimpleGraph V} : Piece G → Finset (Sym2 V)
  | Piece.path P => P.walk.edges.toFinset
  | Piece.cycle C => C.walk.edges.toFinset

/-- Walk length (number of edges) of a `Piece G`. -/
def pieceLength {V : Type*} {G : SimpleGraph V} : Piece G → ℕ
  | Piece.path P => P.walk.length
  | Piece.cycle C => C.walk.length

lemma mem_pieceEdgeFinset {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (q : Piece G) (e : Sym2 V) :
    e ∈ pieceEdgeFinset q ↔ e ∈ q.edgeSet := by
  cases q with
  | path P =>
    simp only [pieceEdgeFinset, Piece.edgeSet, Piece.toSubgraph, List.mem_toFinset,
      Walk.mem_edges_toSubgraph]
  | cycle C =>
    simp only [pieceEdgeFinset, Piece.edgeSet, Piece.toSubgraph, List.mem_toFinset,
      Walk.mem_edges_toSubgraph]

lemma card_pieceEdgeFinset {V : Type*} [DecidableEq V] {G : SimpleGraph V} (q : Piece G) :
    (pieceEdgeFinset q).card = pieceLength q := by
  cases q with
  | path P =>
    simp only [pieceEdgeFinset, pieceLength]
    rw [List.toFinset_card_of_nodup P.isPath.isTrail.edges_nodup, Walk.length_edges]
  | cycle C =>
    simp only [pieceEdgeFinset, pieceLength]
    rw [List.toFinset_card_of_nodup C.isCycle.isTrail.edges_nodup, Walk.length_edges]

lemma card_pieceSupport_path {V : Type*} [DecidableEq V] {G : SimpleGraph V} (P : PathPiece G) :
    (pieceSupport (Piece.path P)).card = P.walk.length + 1 := by
  simp only [pieceSupport]
  rw [List.toFinset_card_of_nodup P.isPath.support_nodup, Walk.length_support]

lemma card_pieceSupport_cycle {V : Type*} [DecidableEq V] {G : SimpleGraph V} (C : CyclePiece G) :
    (pieceSupport (Piece.cycle C)).card = C.walk.length := by
  simp only [pieceSupport]
  have hcons : C.walk.support = C.base :: C.walk.support.tail :=
    (Walk.cons_tail_support C.walk).symm
  have hbase_in_tail : C.base ∈ C.walk.support.tail := by
    cases h : C.walk with
    | nil => exact (C.isCycle.ne_nil h).elim
    | @cons _ w _ hadj p =>
      rw [Walk.support_cons, List.tail_cons]
      exact Walk.end_mem_support p
  have htf : C.walk.support.toFinset = C.walk.support.tail.toFinset := by
    ext z
    simp only [List.mem_toFinset]
    constructor
    · intro hz
      rw [hcons, List.mem_cons] at hz
      rcases hz with rfl | hz
      · exact hbase_in_tail
      · exact hz
    · exact List.mem_of_mem_tail
  rw [htf, List.toFinset_card_of_nodup C.isCycle.support_nodup, List.length_tail,
    Walk.length_support, Nat.add_sub_cancel]

/-- For ANY valid `Piece G` decomposition `D`, `G.edgeFinset.card` equals the sum of piece lengths! -/
lemma card_edgeFinset_eq_sum_pieceLength {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (D : List (Piece G)) (hD : IsPieceDecomp G D) :
    G.edgeFinset.card = (D.map pieceLength).sum := by
  -- Induction on any `PiecePairwiseDisj` list `L` giving `(L.foldr (· ∪ ·) ∅).card = (L.map pieceLength).sum`
  have hfold : ∀ L : List (Piece G), PiecePairwiseDisj L →
      (L.foldr (fun q acc => pieceEdgeFinset q ∪ acc) ∅).card = (L.map pieceLength).sum := by
    intro L hL
    induction L with
    | nil => simp
    | cons q t ih =>
      rw [PiecePairwiseDisj, List.pairwise_cons] at hL
      simp only [List.foldr_cons, List.map_cons, List.sum_cons]
      have hdisj_ft : Disjoint (pieceEdgeFinset q)
          (t.foldr (fun r acc => pieceEdgeFinset r ∪ acc) ∅) := by
        rw [Finset.disjoint_left]
        intro e heq het
        have hmem_fold : ∀ M : List (Piece G),
            e ∈ M.foldr (fun r acc => pieceEdgeFinset r ∪ acc) ∅ →
            ∃ r ∈ M, e ∈ pieceEdgeFinset r := by
          intro M hM
          induction M with
          | nil => simp at hM
          | cons r ms ihm =>
            simp only [List.foldr_cons, Finset.mem_union] at hM
            rcases hM with hr | hms
            · exact ⟨r, List.mem_cons_self, hr⟩
            · obtain ⟨r', hr', he'⟩ := ihm hms
              exact ⟨r', List.mem_cons_of_mem _ hr', he'⟩
        obtain ⟨r, hr, her⟩ := hmem_fold t het
        exact Set.disjoint_left.mp (hL.1 r hr)
          ((mem_pieceEdgeFinset q e).mp heq) ((mem_pieceEdgeFinset r e).mp her)
      rw [Finset.card_union_of_disjoint hdisj_ft, card_pieceEdgeFinset, ih hL.2]
  have hmem_fold_iff : ∀ (L : List (Piece G)) (e : Sym2 V),
      (∃ q ∈ L, e ∈ q.edgeSet) ↔ e ∈ L.foldr (fun q acc => pieceEdgeFinset q ∪ acc) ∅ := by
    intro L e
    induction L with
    | nil => simp
    | cons q t ih =>
      simp only [List.foldr_cons, Finset.mem_union, List.mem_cons, mem_pieceEdgeFinset]
      constructor
      · rintro ⟨r, rfl | hr, he⟩
        · exact Or.inl he
        · exact Or.inr (ih.mp ⟨r, hr, he⟩)
      · rintro (he | ht)
        · exact ⟨q, Or.inl rfl, he⟩
        · obtain ⟨r, hr, he⟩ := ih.mpr ht
          exact ⟨r, Or.inr hr, he⟩
  have heq_set : G.edgeFinset = D.foldr (fun q acc => pieceEdgeFinset q ∪ acc) ∅ := by
    ext e
    rw [SimpleGraph.mem_edgeFinset, ← hD.2, pieceEdgeUnion, Set.mem_iUnion₂]
    simpa [exists_prop] using hmem_fold_iff D e
  rw [heq_set, hfold D hD.1]

/-- Elementary simple-graph edge bound: `2 * G.edgeFinset.card ≤ n * (n - 1)`. -/
lemma twice_card_edgeFinset_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    2 * G.edgeFinset.card ≤ Fintype.card V * (Fintype.card V - 1) := by
  have hhs := G.sum_degrees_eq_twice_card_edges
  rw [← hhs]
  have hle : ∀ v : V, G.degree v ≤ Fintype.card V - 1 := by
    intro v
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have hsub : G.neighborFinset v ⊆ Finset.univ.erase v := by
      intro w hw
      rw [SimpleGraph.mem_neighborFinset] at hw
      exact Finset.mem_erase.mpr ⟨hw.ne.symm, Finset.mem_univ w⟩
    have hcard := Finset.card_le_card hsub
    rwa [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ] at hcard
  calc ∑ v : V, G.degree v
      ≤ ∑ _v : V, (Fintype.card V - 1) := Finset.sum_le_sum (fun v _ => hle v)
    _ = Fintype.card V * (Fintype.card V - 1) := by simp

/-- **1-Line Pigeonhole Law (General `IsPieceDecomp` Form):**
For ANY valid `Piece G` decomposition `D` with `Fintype.card V ≤ 2 * D.length` and `0 < cycleCount D`,
there MUST exist a non-spanning piece `q ∈ D` (`(pieceSupport q).card < Fintype.card V`)! -/
theorem exists_non_spanning_piece_of_pos_cycleCount_decomp {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {D : List (Piece G)}
    (hD : IsPieceDecomp G D) (h2len : Fintype.card V ≤ 2 * D.length) (hcyc : 0 < cycleCount D) :
    ∃ q ∈ D, (pieceSupport q).card < Fintype.card V := by
  by_contra hall
  push Not at hall
  have hsum_ge : ∀ L : List (Piece G),
      (∀ q ∈ L, Fintype.card V ≤ (pieceSupport q).card) →
      (Fintype.card V - 1) * L.length + cycleCount L ≤ (L.map pieceLength).sum := by
    intro L hL
    induction L with
    | nil => simp [cycleCount_nil]
    | cons q t ih =>
      have hq := hL q List.mem_cons_self
      have iht := ih (fun r hr => hL r (List.mem_cons_of_mem _ hr))
      cases q with
      | path P =>
        have hlenP : Fintype.card V - 1 ≤ P.walk.length := by
          have := card_pieceSupport_path P; omega
        simp only [List.length_cons, cycleCount_cons_path, List.map_cons, List.sum_cons,
          pieceLength]
        have : (Fintype.card V - 1) * (t.length + 1) =
            (Fintype.card V - 1) * t.length + (Fintype.card V - 1) := by ring
        omega
      | cycle C =>
        have hlenC : Fintype.card V ≤ C.walk.length := by
          have := card_pieceSupport_cycle C; omega
        have hn1 : 1 ≤ Fintype.card V := by
          have := C.isCycle.three_le_length; have := card_pieceSupport_cycle C
          have : (pieceSupport (Piece.cycle C)).card ≤ Fintype.card V := Finset.card_le_univ _
          omega
        simp only [List.length_cons, cycleCount_cons_cycle, List.map_cons, List.sum_cons,
          pieceLength]
        have : (Fintype.card V - 1) * (t.length + 1) =
            (Fintype.card V - 1) * t.length + (Fintype.card V - 1) := by ring
        omega
  have hge := hsum_ge D hall
  rw [← card_edgeFinset_eq_sum_pieceLength G D hD] at hge
  have hle := twice_card_edgeFinset_le G
  have hmul : (Fintype.card V - 1) * Fintype.card V ≤ (Fintype.card V - 1) * (2 * D.length) :=
    Nat.mul_le_mul_left _ h2len
  nlinarith

/-- **1-Line Pigeonhole Law (Minimal-Cycle Lovász Form — Covers BOTH Even `B = n/2` AND Odd `B = ⌈n/2⌉`!):**
For ANY `IsMinCycleDecomp G B D` with `Fintype.card V ≤ 2 * B` and `0 < cycleCount D`,
there MUST exist a non-spanning piece `q ∈ D` (`(pieceSupport q).card < Fintype.card V`)! -/
theorem exists_non_spanning_piece_of_pos_cycleCount {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {B : ℕ} {D : List (Piece G)}
    (hmin : IsMinCycleDecomp G B D) (h2B : Fintype.card V ≤ 2 * B) (hcyc : 0 < cycleCount D) :
    ∃ q ∈ D, (pieceSupport q).card < Fintype.card V := by
  have hlenB : D.length = B := minimal_no_spare_slot hmin hcyc
  exact exists_non_spanning_piece_of_pos_cycleCount_decomp G hmin.decomp (hlenB ▸ h2B) hcyc

/-! ## 4. Arc–Edge Swap Forbiddance (`minimal_no_S_arc_edge_swap`) -/

/-- `cycleEdgeSum` update law for `List.set`. -/
lemma cycleEdgeSum_set {V : Type*} {G : SimpleGraph V}
    (D : List (Piece G)) (i : Fin D.length) (a' : Piece G) :
    cycleEdgeSum (D.set i.val a') + cycleEdgeSum [D[i.val]] =
      cycleEdgeSum [a'] + cycleEdgeSum D := by
  induction D with
  | nil => exact Fin.elim0 i
  | cons a t ih =>
    rcases i with ⟨idx, hidx⟩
    cases idx with
    | zero =>
      simp only [List.set_cons_zero, List.getElem_cons_zero, cycleEdgeSum, List.map_cons,
        List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      omega
    | succ k =>
      have hk : k < t.length := by simpa using hidx
      have h := ih ⟨k, hk⟩
      simp only [List.set_cons_succ, List.getElem_cons_succ, cycleEdgeSum, List.map_cons,
        List.map_nil, List.sum_cons, List.sum_nil, add_zero] at h ⊢
      omega

/-- Exact `replace_two_with_two` that tracks BOTH `cycleCount` AND `cycleEdgeSum`! -/
lemma replace_two_with_two_edgeSum {V : Type*} {G : SimpleGraph V}
    {D : List (Piece G)} (hD : IsPieceDecomp G D) {i j : Fin D.length} (hij : i ≠ j)
    (a₁ a₂ : Piece G) (hdisj12 : Disjoint a₁.edgeSet a₂.edgeSet)
    (hcov : a₁.edgeSet ∪ a₂.edgeSet = (D[i.val]).edgeSet ∪ (D[j.val]).edgeSet) :
    ∃ D' : List (Piece G),
      IsPieceDecomp G D' ∧
      D'.length = D.length ∧
      cycleCount D' + cycleCount [D[i.val], D[j.val]] = cycleCount [a₁, a₂] + cycleCount D ∧
      cycleEdgeSum D' + cycleEdgeSum [D[i.val], D[j.val]] =
        cycleEdgeSum [a₁, a₂] + cycleEdgeSum D := by
  let D₁ := D.set i.val a₁
  let D' := D₁.set j.val a₂
  have hij_val : i.val ≠ j.val := fun h => hij (Fin.ext h)
  have hD'_len : D'.length = D.length := by simp [D', D₁]
  have hget : ∀ (k : ℕ) (hk : k < D.length),
      D'[k]'(by omega) = if k = j.val then a₂ else if k = i.val then a₁ else D[k] := by
    intro k hk
    by_cases hkj : k = j.val
    · subst hkj; simp [D', D₁]
    · dsimp only [D']
      rw [List.getElem_set_ne (Ne.symm hkj) _, if_neg hkj]
      by_cases hki : k = i.val
      · subst hki; simp [D₁]
      · dsimp only [D₁]
        rw [List.getElem_set_ne (Ne.symm hki) _, if_neg hki]
  have hsub_disj : ∀ (k : Fin D.length), k ≠ i → k ≠ j →
      Disjoint a₁.edgeSet (D[k.val]).edgeSet ∧ Disjoint a₂.edgeSet (D[k.val]).edgeSet := by
    intro k hki hkj
    have hki_disj := piecePairwiseDisj_getElem_disjoint hD.1 hki.symm
    have hkj_disj := piecePairwiseDisj_getElem_disjoint hD.1 hkj.symm
    have hunion : Disjoint ((D[i.val]).edgeSet ∪ (D[j.val]).edgeSet) (D[k.val]).edgeSet :=
      Disjoint.union_left hki_disj hkj_disj
    rw [← hcov] at hunion
    exact ⟨hunion.mono_left Set.subset_union_left, hunion.mono_left Set.subset_union_right⟩
  have hD'_disj : PiecePairwiseDisj D' := by
    rw [PiecePairwiseDisj, List.pairwise_iff_getElem]
    intro p q hp hq hpq
    have hpD : p < D.length := by omega
    have hqD : q < D.length := by omega
    rw [hget p hpD, hget q hqD]
    by_cases hpj : p = j.val
    · rw [if_pos hpj, if_neg (by omega : q ≠ j.val)]
      by_cases hqi : q = i.val
      · rw [if_pos hqi]; exact hdisj12.symm
      · rw [if_neg hqi]
        exact (hsub_disj ⟨q, hqD⟩ (fun h => hqi (congrArg Fin.val h))
          (fun h => (by omega : q ≠ j.val) (congrArg Fin.val h))).2
    · rw [if_neg hpj]
      by_cases hpi : p = i.val
      · rw [if_pos hpi]
        by_cases hqj : q = j.val
        · rw [if_pos hqj]; exact hdisj12
        · rw [if_neg hqj, if_neg (by omega : q ≠ i.val)]
          exact (hsub_disj ⟨q, hqD⟩ (fun h => (by omega : q ≠ i.val) (congrArg Fin.val h))
            (fun h => hqj (congrArg Fin.val h))).1
      · rw [if_neg hpi]
        by_cases hqj : q = j.val
        · rw [if_pos hqj]
          exact (hsub_disj ⟨p, hpD⟩ (fun h => hpi (congrArg Fin.val h))
            (fun h => hpj (congrArg Fin.val h))).2.symm
        · rw [if_neg hqj]
          by_cases hqi : q = i.val
          · rw [if_pos hqi]
            exact (hsub_disj ⟨p, hpD⟩ (fun h => hpi (congrArg Fin.val h))
              (fun h => hpj (congrArg Fin.val h))).1.symm
          · rw [if_neg hqi]
            exact List.pairwise_iff_getElem.mp hD.1 p q hpD hqD hpq
  have hD'_union : pieceEdgeUnion D' = G.edgeSet := by
    rw [← hD.2]
    ext e
    simp only [pieceEdgeUnion, Set.mem_iUnion, exists_prop]
    constructor
    · rintro ⟨x, hx, he⟩
      rw [List.mem_iff_getElem] at hx
      rcases hx with ⟨k, hk, rfl⟩
      have hkD : k < D.length := by omega
      rw [hget k hkD] at he
      by_cases hkj : k = j.val
      · rw [if_pos hkj] at he
        have hmem : e ∈ (D[i.val]).edgeSet ∪ (D[j.val]).edgeSet := hcov ▸ Or.inr he
        rcases hmem with h1 | h2
        · exact ⟨D[i.val], List.getElem_mem i.isLt, h1⟩
        · exact ⟨D[j.val], List.getElem_mem j.isLt, h2⟩
      · rw [if_neg hkj] at he
        by_cases hki : k = i.val
        · rw [if_pos hki] at he
          have hmem : e ∈ (D[i.val]).edgeSet ∪ (D[j.val]).edgeSet := hcov ▸ Or.inl he
          rcases hmem with h1 | h2
          · exact ⟨D[i.val], List.getElem_mem i.isLt, h1⟩
          · exact ⟨D[j.val], List.getElem_mem j.isLt, h2⟩
        · rw [if_neg hki] at he
          exact ⟨D[k], List.getElem_mem hkD, he⟩
    · rintro ⟨x, hx, he⟩
      rw [List.mem_iff_getElem] at hx
      rcases hx with ⟨k, hk, rfl⟩
      by_cases hki : k = i.val
      · subst hki
        have hmem : e ∈ a₁.edgeSet ∪ a₂.edgeSet := hcov.symm ▸ Or.inl he
        rcases hmem with h1 | h2
        · refine ⟨D'[i.val]'(by omega), List.getElem_mem (by omega), ?_⟩
          rw [hget i.val i.isLt, if_neg hij_val, if_pos rfl]; exact h1
        · refine ⟨D'[j.val]'(by omega), List.getElem_mem (by omega), ?_⟩
          rw [hget j.val j.isLt, if_pos rfl]; exact h2
      · by_cases hkj : k = j.val
        · subst hkj
          have hmem : e ∈ a₁.edgeSet ∪ a₂.edgeSet := hcov.symm ▸ Or.inr he
          rcases hmem with h1 | h2
          · refine ⟨D'[i.val]'(by omega), List.getElem_mem (by omega), ?_⟩
            rw [hget i.val i.isLt, if_neg hij_val, if_pos rfl]; exact h1
          · refine ⟨D'[j.val]'(by omega), List.getElem_mem (by omega), ?_⟩
            rw [hget j.val j.isLt, if_pos rfl]; exact h2
        · refine ⟨D'[k]'(by omega), List.getElem_mem (by omega), ?_⟩
          rw [hget k hk, if_neg hkj, if_neg hki]; exact he
  have hD₁j : D₁[j.val]'(by simp [D₁]) = D[j.val] := List.getElem_set_ne hij_val _
  refine ⟨D', ⟨hD'_disj, hD'_union⟩, hD'_len, ?_, ?_⟩
  · have h1 := cycleCount_set D i a₁
    have h2 := cycleCount_set D₁ ⟨j.val, by simp [D₁]⟩ a₂
    rw [hD₁j] at h2
    change cycleCount D₁ + cycleCount [D[i.val]] = cycleCount [a₁] + cycleCount D at h1
    change cycleCount D' + cycleCount [D[j.val]] = cycleCount [a₂] + cycleCount D₁ at h2
    simp only [cycleCount_cons, cycleCount_nil] at h1 h2 ⊢
    omega
  · have h1 := cycleEdgeSum_set D i a₁
    have h2 := cycleEdgeSum_set D₁ ⟨j.val, by simp [D₁]⟩ a₂
    rw [hD₁j] at h2
    change cycleEdgeSum D₁ + cycleEdgeSum [D[i.val]] = cycleEdgeSum [a₁] + cycleEdgeSum D at h1
    change cycleEdgeSum D' + cycleEdgeSum [D[j.val]] = cycleEdgeSum [a₂] + cycleEdgeSum D₁ at h2
    simp only [cycleEdgeSum, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      add_zero] at h1 h2 ⊢
    omega

/-- **Arc–Edge Swap Forbiddance (`minimal_no_S_arc_edge_swap`):**
In ANY `IsMinCycleDecomp G B D`, if `D[i] = Piece.path P`, `D[j] = Piece.cycle C` (`i ≠ j`),
`P` contains an edge `s(u, v)` (`P.walk = pA ++ (u → v) ++ pB`), and `C` splits at `{u, v}` into
two edge-disjoint simple arcs `arcA : u ⇝ v` and `arcB : v ⇝ u` with `2 ≤ arcA.length`,
`2 ≤ arcB.length`, and all internal vertices of `arcA` outside `P.walk.support`, then swapping
`arcA ↔ s(u, v)` yields a valid path `P'` and strictly shorter cycle `C'` (`C'.length < C.length`),
contradicting minimality of `cycleEdgeSum D`! -/
theorem minimal_no_S_arc_edge_swap {V : Type*} [DecidableEq V] {G : SimpleGraph V} {B : ℕ}
    {D : List (Piece G)} (hmin : IsMinCycleDecomp G B D)
    {i j : Fin D.length} (hij : i ≠ j) {P : PathPiece G} {C : CyclePiece G}
    (hi : D[i.val] = Piece.path P) (hj : D[j.val] = Piece.cycle C)
    {u v : V} (pA : G.Walk P.fst u) (h_uv : G.Adj u v) (pB : G.Walk v P.snd)
    (hP_eq : P.walk = pA.append (Walk.cons h_uv pB))
    (arcA : G.Walk u v) (arcB : G.Walk v u)
    (hA_path : arcA.IsPath) (hB_path : arcB.IsPath)
    (hAB_disj : Disjoint arcA.toSubgraph.edgeSet arcB.toSubgraph.edgeSet)
    (hAB_cov : arcA.toSubgraph.edgeSet ∪ arcB.toSubgraph.edgeSet = C.walk.toSubgraph.edgeSet)
    (hA_len : 2 ≤ arcA.length) (hB_len : 2 ≤ arcB.length)
    (hA_int_disj : ∀ z ∈ arcA.support, z ≠ u → z ≠ v → z ∉ P.walk.support) :
    False := by
  have hdisj : Disjoint P.walk.toSubgraph.edgeSet C.walk.toSubgraph.edgeSet := by
    have := piecePairwiseDisj_getElem_disjoint hmin.decomp.1 hij
    rwa [hi, hj] at this
  have hP_path : (pA.append (Walk.cons h_uv pB)).IsPath := hP_eq ▸ P.isPath
  have hpA_path : pA.IsPath := hP_path.of_append_left
  have hpB_path : pB.IsPath := hP_path.of_append_right.of_cons
  have hAB_supp_disj : pA.support.Disjoint pB.support := by
    have hnd := hP_path.support_nodup
    rw [Walk.support_append, Walk.support_cons, List.tail_cons, List.nodup_append] at hnd
    exact fun x hx hy => hnd.2.2 x hx x hy rfl
  -- 1. Build `P' = pA ++ arcA ++ pB : G.Walk P.fst P.snd` and prove `P'.IsPath`:
  have harcA_pB_path : (arcA.append pB).IsPath := by
    refine isPath_append_of_disj_tail hA_path hpB_path ?_
    intro z hzA hzB_tail
    have hzB : z ∈ pB.support ∧ z ≠ v := by
      have hcons : pB.support = v :: pB.support.tail := (Walk.cons_tail_support pB).symm
      have hnd := hpB_path.support_nodup
      rw [hcons, List.nodup_cons] at hnd
      exact ⟨by rw [hcons]; exact List.mem_cons_of_mem _ hzB_tail, fun h => hnd.1 (h ▸ hzB_tail)⟩
    have hzP : z ∈ P.walk.support := by
      rw [hP_eq, Walk.mem_support_append_iff]
      exact Or.inr (List.mem_cons_of_mem _ hzB.1)
    have hzu : z ≠ u := fun h => hAB_supp_disj (h ▸ Walk.end_mem_support pA) hzB.1
    exact hA_int_disj z hzA hzu hzB.2 hzP
  have hwP'_path : (pA.append (arcA.append pB)).IsPath := by
    refine isPath_append_of_disj_tail hpA_path harcA_pB_path ?_
    intro z hzA hzT
    have hcons_arc : (arcA.append pB).support = u :: (arcA.support.tail ++ pB.support.tail) := by
      rw [Walk.support_append, ← Walk.cons_tail_support arcA, List.cons_append, List.tail_cons]
    rw [hcons_arc, List.tail_cons, List.mem_append] at hzT
    rcases hzT with hzArc | hzBT
    · have hzArc_mem : z ∈ arcA.support ∧ z ≠ u := by
        have hcons : arcA.support = u :: arcA.support.tail := (Walk.cons_tail_support arcA).symm
        have hnd := hA_path.support_nodup
        rw [hcons, List.nodup_cons] at hnd
        exact ⟨by rw [hcons]; exact List.mem_cons_of_mem _ hzArc, fun h => hnd.1 (h ▸ hzArc)⟩
      by_cases hzv : z = v
      · exact hAB_supp_disj hzA (hzv ▸ Walk.start_mem_support pB)
      · have hzP : z ∈ P.walk.support := by
          rw [hP_eq, Walk.mem_support_append_iff]; exact Or.inl hzA
        exact hA_int_disj z hzArc_mem.1 hzArc_mem.2 hzv hzP
    · exact hAB_supp_disj hzA (List.mem_of_mem_tail hzBT)
  let P' : PathPiece G := ⟨P.fst, P.snd, pA.append (arcA.append pB), hwP'_path, P.ne_ends⟩
  -- 2. Build `C' = Walk.cons h_uv arcB : G.Walk u u` and prove `C'.IsCycle`:
  have huv_not_arcB : s(u, v) ∉ arcB.edges := by
    intro hmem
    have heP : s(u, v) ∈ P.walk.toSubgraph.edgeSet := by
      rw [hP_eq, Walk.mem_edges_toSubgraph, Walk.edges_append, Walk.edges_cons]; simp
    have heC : s(u, v) ∈ C.walk.toSubgraph.edgeSet :=
      hAB_cov ▸ Or.inr ((Walk.mem_edges_toSubgraph arcB).mpr hmem)
    exact Set.disjoint_left.mp hdisj heP heC
  have hwC'_cycle : (Walk.cons h_uv arcB).IsCycle :=
    (Walk.cons_isCycle_iff arcB h_uv).mpr ⟨hB_path, huv_not_arcB⟩
  let C' : CyclePiece G := ⟨u, Walk.cons h_uv arcB, hwC'_cycle⟩
  -- 3. Edge-disjointness & union of `{P', C'}`:
  have hP_e : P.walk.toSubgraph.edgeSet =
      pA.toSubgraph.edgeSet ∪ ({s(u, v)} ∪ pB.toSubgraph.edgeSet) := by
    rw [hP_eq]
    ext e; simp
  have hP'_e : P'.walk.toSubgraph.edgeSet =
      pA.toSubgraph.edgeSet ∪ (arcA.toSubgraph.edgeSet ∪ pB.toSubgraph.edgeSet) := by
    ext e; simp [P']
  have hC'_e : C'.walk.toSubgraph.edgeSet = {s(u, v)} ∪ arcB.toSubgraph.edgeSet := by
    ext e; simp [C']
  have hP_edges_nd := hP_path.isTrail.edges_nodup
  rw [Walk.edges_append, Walk.edges_cons, List.nodup_append, List.nodup_cons] at hP_edges_nd
  have huv_not_pA : s(u, v) ∉ pA.toSubgraph.edgeSet := fun h =>
    hP_edges_nd.2.2 s(u, v) ((Walk.mem_edges_toSubgraph pA).mp h) s(u, v) List.mem_cons_self rfl
  have huv_not_pB : s(u, v) ∉ pB.toSubgraph.edgeSet := fun h =>
    hP_edges_nd.2.1.1 ((Walk.mem_edges_toSubgraph pB).mp h)
  have huv_not_arcA : s(u, v) ∉ arcA.toSubgraph.edgeSet := by
    intro h
    have heP : s(u, v) ∈ P.walk.toSubgraph.edgeSet := by rw [hP_e]; simp
    exact Set.disjoint_left.mp hdisj heP (hAB_cov ▸ Or.inl h)
  have h12 : Disjoint P'.walk.toSubgraph.edgeSet C'.walk.toSubgraph.edgeSet := by
    rw [hP'_e, hC'_e, Set.disjoint_left]
    intro e he1 he2
    rcases he2 with rfl | heB
    · rcases he1 with heA | heArcA | hePB
      · exact huv_not_pA heA
      · exact huv_not_arcA heArcA
      · exact huv_not_pB hePB
    · have heBC : e ∈ C.walk.toSubgraph.edgeSet := by rw [← hAB_cov]; exact Or.inr heB
      rcases he1 with heA | heArcA | hePB
      · exact Set.disjoint_left.mp hdisj (by rw [hP_e]; exact Or.inl heA) heBC
      · exact Set.disjoint_left.mp hAB_disj heArcA heB
      · exact Set.disjoint_left.mp hdisj (by rw [hP_e]; exact Or.inr (Or.inr hePB)) heBC
  have hcov : P'.walk.toSubgraph.edgeSet ∪ C'.walk.toSubgraph.edgeSet =
      P.walk.toSubgraph.edgeSet ∪ C.walk.toSubgraph.edgeSet := by
    rw [hP'_e, hC'_e, hP_e, ← hAB_cov]
    ext e; simp only [Set.mem_union]; tauto
  -- 4. Compare lengths: `C.walk.length = arcA.length + arcB.length`, while `C'.walk.length = arcB.length + 1`!
  have hC_len : C.walk.length = arcA.length + arcB.length := by
    have hfin : C.walk.edges.toFinset = arcA.edges.toFinset ∪ arcB.edges.toFinset := by
      ext e
      simp only [List.mem_toFinset, Finset.mem_union, ← Walk.mem_edges_toSubgraph, ← hAB_cov,
        Set.mem_union]
    have hdisj_fin : Disjoint arcA.edges.toFinset arcB.edges.toFinset := by
      rw [Finset.disjoint_left]
      intro e h1 h2
      rw [List.mem_toFinset, ← Walk.mem_edges_toSubgraph] at h1 h2
      exact Set.disjoint_left.mp hAB_disj h1 h2
    have hcard := congrArg Finset.card hfin
    rw [Finset.card_union_of_disjoint hdisj_fin,
      List.toFinset_card_of_nodup C.isCycle.isTrail.edges_nodup,
      List.toFinset_card_of_nodup hA_path.isTrail.edges_nodup,
      List.toFinset_card_of_nodup hB_path.isTrail.edges_nodup,
      Walk.length_edges, Walk.length_edges, Walk.length_edges] at hcard
    exact hcard
  have hC'_len : C'.walk.length = arcB.length + 1 := rfl
  -- 5. Apply `replace_two_with_two_edgeSum` and contradict `hmin.min_edgeSum`!
  obtain ⟨D', hD', hlen', hcyc', hsum'⟩ :=
    replace_two_with_two_edgeSum hmin.decomp hij (Piece.path P') (Piece.cycle C') h12
      (by rw [hi, hj]; exact hcov)
  rw [hi, hj] at hcyc' hsum'
  simp only [cycleCount_cons_path, cycleCount_cons_cycle, cycleCount_nil] at hcyc'
  have hcyc_eq : cycleCount D' = cycleCount D := by omega
  have hsum_le := hmin.min_edgeSum D' hD' (hlen'.symm ▸ hmin.len_le) hcyc_eq
  have hsum_eq : cycleEdgeSum D' + C.walk.length = C'.walk.length + cycleEdgeSum D := by
    simpa [cycleEdgeSum] using hsum'
  omega

end Erdos583.C6ExtremalExt
