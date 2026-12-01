import C6FanTriangles
import C6ExtremalExt

/-!
# `C6FanGeneral`: ALL-`Δ` Choose-Two Pyber Engine, Triangle-Plus-Reducible `G[V_E]`,
# Two-Disjoint-Triangles Shortest-Path Absorption, and `K₄` `g ≤ 4` Closers

All results hold for **ARBITRARY maximum degree `Δ`** (both `H1` `Δ ≤ 5` and `H2` `Δ ≥ 6`),
with **0 `sorry`, 0 warnings, and strictly `[propext, Classical.choice, Quot.sound]`**.

## Contents
1. **Universal Even-Order Choose-Two Pyber Engine:**
   - `HasCleanAtTwo H z`: either `H.degree z = 0` with a spare-slot clean decomposition
     (`L.length + 1 ≤ n / 2`), or `0 < H.degree z` with a clean decomposition `L` of length
     `≤ n / 2` and `endCount L z = 2`.
   - `pyber_1996_clean_indep_choose_two`: `HasCleanAtTwo H z` holds for EVERY even-order graph
     `H` (connected or disconnected, ALL `Δ`!) with `IsEvenIndepSet H` and EVERY `z ∈ V_E(H)`.
   - `clean_star_plus_indep_choose_two`: `HasCleanAtTwo H z` holds for EVERY even-order graph
     `H` whose `evenSubgraph H` is a star centered at `z` plus an arbitrary independent set.
2. **Universal Triangle-Collapse & ALL-`Δ` `K₃ ⊔ DiamondDeg2Reducible` Theorem:**
   - `clean_absorb_isolated_triangle_via_odd`: Any isolated triangle component `{a, b, c}` of
     `G[V_E]` with ANY odd neighbor `z` of `c` collapses to `HasCleanAtTwo (G \ {ab, cz}) z`.
   - `clean_even_K3_plus_indep`, `clean_even_K3_plus_diamondDeg2Reducible`,
     `erdos_583_of_K3_plus_triFreeCactus`: ALL-`Δ` unconditional Erdős #583 for connected
     graphs (BOTH even and odd order!) whose `G[V_E]` is `K₃` plus any triangle-free cactus
     (and for even order, `K₃` plus any `IsDiamondDeg2Reducible` graph!).
3. **ALL-`Δ` Two-Disjoint-Triangles Shortest-Path Absorption (`clean_absorb_path_avoiding_zeros`,
   `clean_even_two_disjoint_triangles_of_non_univ`, `erdos_583_two_disjoint_triangles_K4free`).**
4. **ALL-`Δ` `K₄` Even `g = 4` Closers (`clean_even_g_four_K4_of_pendant_K5`,
   `clean_even_g_four_K4_of_deg3_odd_nb`, `erdos_583_g_le_four_except_dense_K4`).**
-/

set_option linter.style.moduleDocstring false

namespace Erdos583.C6FanGeneral

open SimpleGraph
open Erdos583.C6Api
open Erdos583.C6Lovasz
open Erdos583.C5BlockReduction
open Erdos583.C5CleanPair
open Erdos583.C6AllOdd
open Erdos583.C1LocalPivot
open Erdos583.C1SemiMatching
open Erdos583.C1OrderedEvenMatching
open Erdos583.C5PyberClean
open Erdos583.C1TriFreeUncond
open Erdos583.C6FanTriangles
open Erdos583.C6ExtremalExt

/-! ## 1. Universal Even-Order Choose-Two Pyber Engine -/

/-- The "choose-two" clean decomposition predicate at a specified even-degree vertex `z`:
either `z` is isolated in `H` and `H` admits a clean decomposition with one spare slot
(`L.length + 1 ≤ Fintype.card V / 2`), or `0 < H.degree z` and `H` admits a clean decomposition
`L` of length `≤ Fintype.card V / 2` with `endCount L z = 2`. -/
def HasCleanAtTwo {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (z : V) : Prop :=
  ∃ L : List (PathPiece H), IsCleanDecomp H L ∧
    ((H.degree z = 0 ∧ endCount L z = 0 ∧ L.length + 1 ≤ Fintype.card V / 2) ∨
     (0 < H.degree z ∧ endCount L z = 2 ∧ L.length ≤ Fintype.card V / 2))

private lemma deg_pos_of_adj_gen {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {u v : V} (h : G.Adj u v) : 1 ≤ G.degree u := by
  rw [← G.card_neighborFinset_eq_degree]
  exact Finset.card_pos.mpr ⟨v, (mem_neighborFinset G u v).mpr h⟩

/-- Degree formulas when deleting a star `{s(p, w) | w ∈ B}` at `p`. -/
private lemma degree_delStar_gen {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (p : V) (B : Finset V) (hadj : ∀ w ∈ B, G.Adj p w)
    [DecidableRel (delEdges G {e | ∃ w ∈ B, e = s(p, w)}).Adj] :
    (delEdges G {e | ∃ w ∈ B, e = s(p, w)}).degree p + B.card = G.degree p ∧
    (∀ w ∈ B, (delEdges G {e | ∃ w ∈ B, e = s(p, w)}).degree w + 1 = G.degree w) ∧
    (∀ v : V, v ≠ p → v ∉ B → (delEdges G {e | ∃ w ∈ B, e = s(p, w)}).degree v = G.degree v) := by
  let S : Set (Sym2 V) := {e | ∃ w ∈ B, e = s(p, w)}
  let H := delEdges G S
  have hB_sub : B ⊆ G.neighborFinset p := fun w hw => (mem_neighborFinset G p w).mpr (hadj w hw)
  have hHp : H.neighborFinset p = G.neighborFinset p \ B := by
    ext z
    rw [mem_neighborFinset, Finset.mem_sdiff, mem_neighborFinset]
    change (G.Adj p z ∧ s(p, z) ∉ S) ↔ G.Adj p z ∧ z ∉ B
    constructor
    · rintro ⟨hpz, hnot⟩; exact ⟨hpz, fun hzB => hnot ⟨z, hzB, rfl⟩⟩
    · rintro ⟨hpz, hzB⟩
      refine ⟨hpz, ?_⟩
      rintro ⟨w, hwB, heq⟩
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨_, rfl⟩ | ⟨h1, _⟩
      · exact hzB hwB
      · exact (hadj w hwB).ne h1
  refine ⟨?_, ?_, ?_⟩
  · change H.degree p + B.card = G.degree p
    rw [← H.card_neighborFinset_eq_degree, ← G.card_neighborFinset_eq_degree, hHp,
      Finset.card_sdiff_add_card_eq_card hB_sub]
  · intro w hwB
    change H.degree w + 1 = G.degree w
    have hHw : H.neighborFinset w = (G.neighborFinset w).erase p := by
      ext z
      rw [mem_neighborFinset, Finset.mem_erase, mem_neighborFinset]
      change (G.Adj w z ∧ s(w, z) ∉ S) ↔ z ≠ p ∧ G.Adj w z
      constructor
      · rintro ⟨hwz, hnot⟩
        refine ⟨?_, hwz⟩
        rintro rfl
        exact hnot ⟨w, hwB, Sym2.eq_swap⟩
      · rintro ⟨hzp, hwz⟩
        refine ⟨hwz, ?_⟩
        rintro ⟨w', hw'B, heq⟩
        rw [Sym2.eq_iff] at heq
        rcases heq with ⟨hwp, _⟩ | ⟨_, hzp'⟩
        · exact (hadj w hwB).ne hwp.symm
        · exact hzp hzp'
    have hp_in : p ∈ G.neighborFinset w := (mem_neighborFinset G w p).mpr (hadj w hwB).symm
    rw [← H.card_neighborFinset_eq_degree, ← G.card_neighborFinset_eq_degree, hHw,
      Finset.card_erase_of_mem hp_in]
    have hpos : 0 < (G.neighborFinset w).card := Finset.card_pos.mpr ⟨p, hp_in⟩
    omega
  · intro v hvp hvB
    change H.degree v = G.degree v
    have hHv : H.neighborFinset v = G.neighborFinset v := by
      ext z
      rw [mem_neighborFinset, mem_neighborFinset]
      change (G.Adj v z ∧ s(v, z) ∉ S) ↔ G.Adj v z
      constructor
      · exact fun h => h.1
      · intro hvz
        refine ⟨hvz, ?_⟩
        rintro ⟨w, hwB, heq⟩
        rw [Sym2.eq_iff] at heq
        rcases heq with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact hvp h1
        · exact hvB (h1 ▸ hwB)
    rw [← H.card_neighborFinset_eq_degree, ← G.card_neighborFinset_eq_degree, hHv]

/-- Generalized Phase-2 star absorption: absorbs `{s(p, w) | w ∈ D}` one by one pivoting at
`w ∈ D` (with `y = p`), reducing `endCount p` from `D.card + c₀` down to `c₀` (for any `1 ≤ c₀`)
and raising each `w ∈ D` from `1` to `2`! -/
private lemma phase2_absorb_star {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (p : V) (c₀ : ℕ) (hc₀ : 1 ≤ c₀)
    (D : Finset V) (hD_adj : ∀ w ∈ D, G.Adj p w)
    (L : List (PathPiece G)) (hL : PairwiseEdgeDisj L)
    (hD_not : ∀ w ∈ D, s(p, w) ∉ edgeUnion L)
    (hL_p : endCount L p = D.card + c₀)
    (hL_D : ∀ w ∈ D, endCount L w = 1)
    (hnb_pos : ∀ w ∈ D, ∀ u : V, G.Adj w u → u ≠ p → 1 ≤ endCount L u) :
    ∃ L' : List (PathPiece G),
      L'.length = L.length ∧
      PairwiseEdgeDisj L' ∧
      edgeUnion L' = edgeUnion L ∪ {e | ∃ w ∈ D, e = s(p, w)} ∧
      endCount L' p = c₀ ∧
      (∀ w ∈ D, endCount L' w = 2) ∧
      (∀ v : V, v ≠ p → v ∉ D → endCount L' v = endCount L v) := by
  induction D using Finset.induction_on generalizing L with
  | empty =>
    refine ⟨L, rfl, hL, by ext e; simp, by simpa using hL_p, by simp, fun _ _ _ => rfl⟩
  | @insert w₀ s hw₀_not ih =>
    have hw₀_adj : G.Adj p w₀ := hD_adj w₀ (Finset.mem_insert_self w₀ s)
    have hw₀_notL : s(w₀, p) ∉ edgeUnion L := by
      rw [Sym2.eq_swap]; exact hD_not w₀ (Finset.mem_insert_self w₀ s)
    have hp_pos : 1 ≤ endCount L p := by
      rw [hL_p, Finset.card_insert_of_notMem hw₀_not]; omega
    have hnb_w₀ : ∀ u : V, s(w₀, u) ∈ edgeUnion L → 1 ≤ endCount L u := by
      intro u hu
      have hadj : G.Adj w₀ u := by
        rcases Set.mem_iUnion₂.mp hu with ⟨P, _, heP⟩
        exact Walk.adj_of_mem_edges _ ((Walk.mem_edges_toSubgraph _).mp heP)
      by_cases hup : u = p
      · subst hup; exact hp_pos
      · exact hnb_pos w₀ (Finset.mem_insert_self w₀ s) u hadj hup
    obtain ⟨L₁, hL₁_len, hL₁_disj, hL₁_u, hL₁_w₀, hL₁_p, hL₁_o⟩ :=
      local_absorb_uncovered_edge L hL w₀ p hw₀_adj.symm hw₀_notL hp_pos hnb_w₀
    have hL₁_w₀_eq : endCount L₁ w₀ = 2 := by
      rw [hL₁_w₀, hL_D w₀ (Finset.mem_insert_self w₀ s)]
    have hL₁_p_eq : endCount L₁ p = s.card + c₀ := by
      rw [Finset.card_insert_of_notMem hw₀_not] at hL_p; omega
    have hs_not : ∀ w ∈ s, s(p, w) ∉ edgeUnion L₁ := by
      intro w hws hm
      rw [hL₁_u, Set.mem_insert_iff] at hm
      rcases hm with heq | hmL
      · rw [Sym2.eq_iff] at heq
        rcases heq with ⟨hpw, _⟩ | ⟨_, hww₀⟩
        · exact hw₀_adj.ne hpw
        · exact hw₀_not (hww₀ ▸ hws)
      · exact hD_not w (Finset.mem_insert_of_mem hws) hmL
    have hs_ec : ∀ w ∈ s, endCount L₁ w = 1 := by
      intro w hws
      have hne_w₀ : w ≠ w₀ := fun h => hw₀_not (h ▸ hws)
      have hne_p : w ≠ p := (hD_adj w (Finset.mem_insert_of_mem hws)).ne.symm
      rw [hL₁_o w hne_w₀ hne_p]
      exact hL_D w (Finset.mem_insert_of_mem hws)
    have hnb_s : ∀ w ∈ s, ∀ u : V, G.Adj w u → u ≠ p → 1 ≤ endCount L₁ u := by
      intro w hws u hwu hup
      by_cases huw₀ : u = w₀
      · subst huw₀; rw [hL₁_w₀_eq]; omega
      · rw [hL₁_o u huw₀ hup]
        exact hnb_pos w (Finset.mem_insert_of_mem hws) u hwu hup
    obtain ⟨L', hL'_len, hL'_disj, hL'_u, hL'_p, hL'_s, hL'_o⟩ :=
      ih (fun w hw => hD_adj w (Finset.mem_insert_of_mem hw))
        L₁ hL₁_disj hs_not hL₁_p_eq hs_ec hnb_s
    refine ⟨L', by rw [hL'_len, hL₁_len], hL'_disj, ?_, hL'_p, ?_, ?_⟩
    · rw [hL'_u, hL₁_u]
      ext e
      simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_ofPred_eq, Finset.mem_insert]
      constructor
      · rintro ((rfl | heL) | ⟨w, hws, rfl⟩)
        · exact Or.inr ⟨w₀, Or.inl rfl, Sym2.eq_swap⟩
        · exact Or.inl heL
        · exact Or.inr ⟨w, Or.inr hws, rfl⟩
      · rintro (heL | ⟨w, rfl | hws, rfl⟩)
        · exact Or.inl (Or.inr heL)
        · exact Or.inl (Or.inl Sym2.eq_swap)
        · exact Or.inr ⟨w, hws, rfl⟩
    · intro w hw
      rw [Finset.mem_insert] at hw
      rcases hw with rfl | hws
      · rw [hL'_o w hw₀_adj.ne.symm hw₀_not, hL₁_w₀_eq]
      · exact hL'_s w hws
    · intro v hvp hvnot
      have hvw₀ : v ≠ w₀ := fun h => hvnot (h ▸ Finset.mem_insert_self w₀ s)
      have hvs : v ∉ s := fun h => hvnot (Finset.mem_insert_of_mem h)
      rw [hL'_o v hvp hvs, hL₁_o v hvw₀ hvp]

/-- **Universal Even-Order Choose-Two Pyber Theorem (`pyber_1996_clean_indep_choose_two`):**
For EVERY finite simple graph `H` (connected or disconnected, arbitrary `Δ`!) on EVEN order
with `IsEvenIndepSet H` and EVERY even-degree vertex `z` of `H`, `HasCleanAtTwo H z` holds! -/
theorem pyber_1996_clean_indep_choose_two {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj]
    (heven : Even (Fintype.card V))
    (hind : IsEvenIndepSet H)
    {z : V} (hz_ev : Even (H.degree z)) :
    HasCleanAtTwo H z := by
  classical
  suffices ∀ (m : ℕ) (H : SimpleGraph V) [DecidableRel H.Adj],
      H.edgeFinset.card = m → IsEvenIndepSet H →
      ∀ z : V, Even (H.degree z) → HasCleanAtTwo H z from
    this H.edgeFinset.card H rfl hind z hz_ev
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro H _ hm hind z hz_ev
    by_cases hz0 : H.degree z = 0
    · -- Isolated vertex `z`: apply `pyber_1996_clean_indep` to `H - z` (`n - 1` odd vertices)!
      let W : Set V := {x : V | x ≠ z}
      let H₀ := H.induce W
      have hcard_W : Fintype.card W = Fintype.card V - 1 := by
        have h := Fintype.card_subtype_compl (fun x : V => x = z)
        have h1 : Fintype.card {x : V // x = z} = 1 := Fintype.card_unique
        change Fintype.card {x : V // ¬x = z} = Fintype.card V - 1
        rw [h, h1]
      have hdeg_W : ∀ x : W, H₀.degree x = H.degree x.val := by
        intro x
        rw [← H₀.card_neighborFinset_eq_degree, ← H.card_neighborFinset_eq_degree]
        refine Finset.card_bij (fun y _ => y.val) ?_ ?_ ?_
        · intro y hy
          rw [mem_neighborFinset] at hy ⊢; exact hy
        · intro y₁ _ y₂ _ h; exact Subtype.ext h
        · intro w hw
          rw [mem_neighborFinset] at hw
          have hwz : w ≠ z := by
            intro h; subst h
            have hpos := deg_pos_of_adj_gen hw.symm; omega
          exact ⟨⟨w, hwz⟩, (mem_neighborFinset H₀ x ⟨w, hwz⟩).mpr hw, rfl⟩
      have hH₀_ind : IsEvenIndepSet H₀ := by
        intro u v huv hu_ev
        rw [hdeg_W u] at hu_ev
        rw [hdeg_W v]
        exact hind u.val v.val huv hu_ev
      obtain ⟨L₀, hclean₀, hlen₀⟩ := pyber_1996_clean_indep H₀ hH₀_ind
      let emb : H₀ →g H := (SimpleGraph.Embedding.induce (G := H) W).toHom
      have hinj : Function.Injective emb := (SimpleGraph.Embedding.induce (G := H) W).injective
      let L := L₀.map (PathPiece.map emb hinj)
      have hL_len : L.length = L₀.length := by simp [L]
      have hL_disj : PairwiseEdgeDisj L := hclean₀.1.1.map _ _
      have hL_u : edgeUnion L = H.edgeSet := by
        rw [edgeUnion_map, hclean₀.1.2]
        ext e; simp only [Set.mem_image]
        constructor
        · rintro ⟨e', he', rfl⟩
          induction e' using Sym2.ind with | _ a b => exact he'
        · intro he
          induction e using Sym2.ind with
          | _ a b =>
            have haz : a ≠ z := by intro h; have h1 : 1 ≤ H.degree z := h ▸ deg_pos_of_adj_gen he; omega
            have hbz : b ≠ z := by intro h; have h1 : 1 ≤ H.degree z := h ▸ deg_pos_of_adj_gen he.symm; omega
            exact ⟨s(⟨a, haz⟩, ⟨b, hbz⟩), he, rfl⟩
      have hL_ec_W : ∀ x : W, endCount L x.val = endCount L₀ x := fun x =>
        endCount_map_apply emb hinj L₀ x
      have hL_ec_z : endCount L z = 0 := by
        unfold endCount; rw [List.countP_eq_zero]
        intro P hP; rcases List.mem_map.mp hP with ⟨Q, _, rfl⟩
        intro hdec; rw [decide_eq_true_iff] at hdec; dsimp only [PathPiece.map] at hdec
        rcases hdec with h | h
        · exact Q.fst.property h.symm
        · exact Q.snd.property h.symm
      have hlen_spare : L.length + 1 ≤ Fintype.card V / 2 := by
        rw [hL_len]
        have hposV : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨z⟩
        rcases heven with ⟨k, hk⟩
        rw [hcard_W] at hlen₀
        omega
      refine ⟨L, ⟨⟨hL_disj, hL_u⟩, ?_, ?_⟩, Or.inl ⟨hz0, hL_ec_z, hlen_spare⟩⟩
      · intro v hv_odd
        have hvz : v ≠ z := fun h => by subst h; rw [hz0] at hv_odd; exact (Nat.not_odd_iff_even.mpr ⟨0, rfl⟩) hv_odd
        rw [hL_ec_W ⟨v, hvz⟩]
        exact hclean₀.2.1 ⟨v, hvz⟩ (by rw [hdeg_W ⟨v, hvz⟩]; exact hv_odd)
      · intro v hv_ev
        by_cases hvz : v = z
        · subst hvz; exact Or.inl hL_ec_z
        · rw [hL_ec_W ⟨v, hvz⟩]
          exact hclean₀.2.2 ⟨v, hvz⟩ (by rw [hdeg_W ⟨v, hvz⟩]; exact hv_ev)
    · -- `0 < H.degree z`: pick an odd neighbor `p` of `z` and delete the even-star `Ep` at `p`!
      have hz_pos : 0 < H.degree z := Nat.pos_of_ne_zero hz0
      have hnb_pos_z : 0 < (H.neighborFinset z).card := by rwa [H.card_neighborFinset_eq_degree]
      obtain ⟨p, hp_mem⟩ := Finset.card_pos.mp hnb_pos_z
      have hpz : H.Adj p z := ((mem_neighborFinset H z p).mp hp_mem).symm
      have hp_odd : Odd (H.degree p) := hind z p hpz.symm hz_ev
      let Ep : Finset V := Finset.univ.filter (fun w : V => H.Adj p w ∧ Even (H.degree w))
      have hz_Ep : z ∈ Ep := Finset.mem_filter.mpr ⟨Finset.mem_univ z, hpz, hz_ev⟩
      have hEp_adj : ∀ w ∈ Ep, H.Adj p w := fun w hw => (Finset.mem_filter.mp hw).2.1
      have hEp_ev : ∀ w ∈ Ep, Even (H.degree w) := fun w hw => (Finset.mem_filter.mp hw).2.2
      let t := Ep.card
      have ht_pos : 1 ≤ t := Finset.card_pos.mpr ⟨z, hz_Ep⟩
      let S : Set (Sym2 V) := {e | ∃ w ∈ Ep, e = s(p, w)}
      let H' := delEdges H S
      have hH'_le : H' ≤ H := delEdges_le H S
      have hH'_lt : H'.edgeFinset.card < m := by
        rw [← hm]
        exact card_edgeFinset_delEdges_lt H S (e := s(p, z)) hpz ⟨z, hz_Ep, rfl⟩
      obtain ⟨hdeg_p, hdeg_Ep, hdeg_other⟩ := degree_delStar_gen H p Ep hEp_adj
      change H'.degree p + t = H.degree p at hdeg_p
      change ∀ w ∈ Ep, H'.degree w + 1 = H.degree w at hdeg_Ep
      change ∀ v : V, v ≠ p → v ∉ Ep → H'.degree v = H.degree v at hdeg_other
      have hH'_odd_Ep : ∀ w ∈ Ep, Odd (H'.degree w) := by
        intro w hw
        have hdw := hdeg_Ep w hw
        rcases hEp_ev w hw with ⟨r, hr⟩
        have hpos := deg_pos_of_adj_gen (hEp_adj w hw).symm
        exact ⟨r - 1, by omega⟩
      have hH'_ind : IsEvenIndepSet H' := by
        intro u v huv hev_u
        have huv_H : H.Adj u v := hH'_le huv
        have huv_notS : s(u, v) ∉ S := huv.2
        have hu_notEp : u ∉ Ep := fun huEp =>
          (Nat.not_even_iff_odd.mpr (hH'_odd_Ep u huEp)) hev_u
        have hv_notEp : v ∉ Ep := by
          intro hvEp
          by_cases hup : u = p
          · subst hup; exact huv_notS ⟨v, hvEp, rfl⟩
          · have hu_ev_H : Even (H.degree u) := by rwa [← hdeg_other u hup hu_notEp]
            exact (Nat.not_even_iff_odd.mpr (hind u v huv_H hu_ev_H)) (hEp_ev v hvEp)
        by_cases hup : u = p
        · subst hup
          have hv_odd_H : Odd (H.degree v) := by
            rw [← Nat.not_even_iff_odd]; intro hv_ev
            exact hv_notEp (Finset.mem_filter.mpr ⟨Finset.mem_univ v, huv_H, hv_ev⟩)
          rwa [hdeg_other v huv_H.ne.symm hv_notEp]
        · have hu_ev_H : Even (H.degree u) := by rwa [← hdeg_other u hup hu_notEp]
          have hv_odd_H : Odd (H.degree v) := hind u v huv_H hu_ev_H
          by_cases hvp : v = p
          · subst hvp
            exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ u, huv_H.symm, hu_ev_H⟩) hu_notEp
          · rwa [hdeg_other v hvp hv_notEp]
      -- Helper to lift a clean decomp `L'` of `H'` into `H` via `homLe`:
      let liftL := fun (L' : List (PathPiece H')) =>
        L'.map (PathPiece.map (homLe hH'_le) (homLe_injective hH'_le))
      have hlift_props : ∀ (L' : List (PathPiece H')), IsCleanDecomp H' L' →
          (liftL L').length = L'.length ∧
          PairwiseEdgeDisj (liftL L') ∧
          edgeUnion (liftL L') = H'.edgeSet ∧
          (∀ v : V, endCount (liftL L') v = endCount L' v) ∧
          (∀ w ∈ Ep, s(p, w) ∉ edgeUnion (liftL L')) ∧
          (∀ v : V, H.Adj p v → 1 ≤ endCount (liftL L') v) := by
        intro L' hclean'
        have hlen' : (liftL L').length = L'.length := by simp [liftL]
        have hdisj' : PairwiseEdgeDisj (liftL L') := hclean'.1.1.map _ _
        have hu' : edgeUnion (liftL L') = H'.edgeSet := by
          rw [edgeUnion_map, hclean'.1.2]
          ext e; simp only [Set.mem_image]
          constructor
          · rintro ⟨e', he', rfl⟩; induction e' using Sym2.ind with | _ a b => exact he'
          · intro he; induction e using Sym2.ind with | _ a b => exact ⟨s(a, b), he, by simp [homLe]⟩
        have hec' : ∀ v : V, endCount (liftL L') v = endCount L' v := fun v =>
          endCount_map_apply (homLe hH'_le) (homLe_injective hH'_le) L' v
        have hnot' : ∀ w ∈ Ep, s(p, w) ∉ edgeUnion (liftL L') := by
          intro w hw hm; rw [hu'] at hm; exact hm.2 ⟨w, hw, rfl⟩
        have hnb' : ∀ v : V, H.Adj p v → 1 ≤ endCount (liftL L') v := by
          intro v hpv
          rw [hec' v]
          by_cases hvEp : v ∈ Ep
          · rw [hclean'.2.1 v (hH'_odd_Ep v hvEp)]
          · have hv_odd_H : Odd (H.degree v) := by
              rw [← Nat.not_even_iff_odd]; intro hv_ev
              exact hvEp (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hpv, hv_ev⟩)
            rw [hclean'.2.1 v (by rwa [hdeg_other v hpv.ne.symm hvEp])]
        exact ⟨hlen', hdisj', hu', hec', hnot', hnb'⟩
      -- Helper to finish once we have `L₀` covering `H'` (or `H' ∪ {s(p, z)}`), `B ⊆ Ep.erase z`,
      -- `D`, `A` via `phase1_absorb_subset` + `phase2_absorb_star`:
      let B : Finset V := Ep.erase z
      have hB_card : B.card = t - 1 := Finset.card_erase_of_mem hz_Ep
      have hB_adj : ∀ w ∈ B, H.Adj p w := fun w hw => hEp_adj w (Finset.mem_erase.mp hw).2
      -- Split on parity of `t = Ep.card`!
      by_cases hevt : Even t
      · -- Subcase 2a: `t = 2m'` (`m' ≥ 1`) -> `p` is ODD in `H'`, `k = t / 2` on `B = Ep.erase z`!
        obtain ⟨L', hclean', hlen'⟩ := pyber_1996_clean_indep H' hH'_ind
        obtain ⟨hL_len, hL_disj, hL_u, hL_ec, hEp_not, hnb_pos⟩ := hlift_props L' hclean'
        let L := liftL L'
        have hp_odd_H' : Odd (H'.degree p) := by
          rcases hp_odd with ⟨r, hr⟩; rcases hevt with ⟨s, hs⟩; exact ⟨r - s, by omega⟩
        have hL_p1 : endCount L p = 1 := by rw [hL_ec p]; exact hclean'.2.1 p hp_odd_H'
        let k := t / 2
        have hk_le : k ≤ B.card - B.card / 2 := by
          rcases hevt with ⟨s, hs⟩; omega
        obtain ⟨A, L₁, hA_sub, hA_card, hL₁_len, hL₁_disj, hL₁_u, hL₁_ecp, hL₁_ecA, hL₁_ecO⟩ :=
          phase1_absorb_subset L hL_disj p B hB_adj
            (fun w hw => hEp_not w (Finset.mem_erase.mp hw).2) hnb_pos k hk_le
        have hA_sub_Ep : A ⊆ Ep := Finset.Subset.trans hA_sub (Finset.erase_subset z Ep)
        have hz_not_A : z ∉ A := fun hzA => (Finset.mem_erase.mp (hA_sub hzA)).1 rfl
        let D := Ep \ A
        have hz_D : z ∈ D := Finset.mem_sdiff.mpr ⟨hz_Ep, hz_not_A⟩
        have hD_card : D.card + k = t := by
          dsimp only [D, t]; rw [← hA_card]; exact Finset.card_sdiff_add_card_eq_card hA_sub_Ep
        have hL₁_p_eq : endCount L₁ p = D.card + 1 := by
          rw [hL₁_ecp, hL_p1]; rcases hevt with ⟨s, hs⟩; omega
        have hD_not_L₁ : ∀ w ∈ D, s(p, w) ∉ edgeUnion L₁ := by
          intro w hwD hm
          have hwEp : w ∈ Ep := (Finset.mem_sdiff.mp hwD).1
          have hwA : w ∉ A := (Finset.mem_sdiff.mp hwD).2
          rw [hL₁_u] at hm
          rcases hm with hmL | ⟨a, haA, heq⟩
          · exact hEp_not w hwEp hmL
          · rw [Sym2.eq_iff] at heq
            rcases heq with ⟨_, hwa⟩ | ⟨hpa, _⟩
            · exact hwA (hwa ▸ haA)
            · exact (hEp_adj a (hA_sub_Ep haA)).ne hpa
        have hL₁_D : ∀ w ∈ D, endCount L₁ w = 1 := by
          intro w hwD
          have hwEp : w ∈ Ep := (Finset.mem_sdiff.mp hwD).1
          have hwA : w ∉ A := (Finset.mem_sdiff.mp hwD).2
          rw [hL₁_ecO w (hEp_adj w hwEp).ne.symm hwA, hL_ec w]
          exact hclean'.2.1 w (hH'_odd_Ep w hwEp)
        have hL₁_odd : ∀ u : V, u ≠ p → Odd (H.degree u) → endCount L₁ u = 1 := by
          intro u hup hu_odd
          have huEp : u ∉ Ep := fun hu => (Nat.not_even_iff_odd.mpr hu_odd) (hEp_ev u hu)
          have huA : u ∉ A := fun hu => huEp (hA_sub_Ep hu)
          rw [hL₁_ecO u hup huA, hL_ec u]
          exact hclean'.2.1 u (by rwa [hdeg_other u hup huEp])
        obtain ⟨L₂, hL₂_len, hL₂_disj, hL₂_u, hL₂_p, hL₂_D, hL₂_o⟩ :=
          phase2_absorb_star H p 1 (by omega) D
            (fun w hw => hEp_adj w (Finset.mem_sdiff.mp hw).1) L₁ hL₁_disj hD_not_L₁ hL₁_p_eq hL₁_D
            (fun w hw u hwu hup => by
              have hu_odd := hind w u hwu (hEp_ev w (Finset.mem_sdiff.mp hw).1)
              rw [hL₁_odd u hup hu_odd])
        have hL₂_edge : edgeUnion L₂ = H.edgeSet := by
          rw [hL₂_u, hL₁_u, hL_u]
          ext e
          simp only [Set.mem_union, Set.mem_ofPred_eq, H', delEdges_edgeSet, Set.mem_sdiff, S]
          constructor
          · rintro ((⟨heH, _⟩ | ⟨a, haA, rfl⟩) | ⟨w, hwD, rfl⟩)
            · exact heH
            · exact hEp_adj a (hA_sub_Ep haA)
            · exact hEp_adj w (Finset.mem_sdiff.mp hwD).1
          · intro heH
            by_cases heS : ∃ w ∈ Ep, e = s(p, w)
            · rcases heS with ⟨w, hwEp, rfl⟩
              by_cases hwA : w ∈ A
              · exact Or.inl (Or.inr ⟨w, hwA, rfl⟩)
              · exact Or.inr ⟨w, Finset.mem_sdiff.mpr ⟨hwEp, hwA⟩, rfl⟩
            · exact Or.inl (Or.inl ⟨heH, heS⟩)
        refine ⟨L₂, ⟨⟨hL₂_disj, hL₂_edge⟩, ?_, ?_⟩, Or.inr ⟨hz_pos, hL₂_D z hz_D, by rw [hL₂_len, hL₁_len]; exact hL_len ▸ hlen'⟩⟩
        · intro v hv_odd
          by_cases hvp : v = p
          · subst hvp; exact hL₂_p
          · have hvEp : v ∉ Ep := fun hv => (Nat.not_even_iff_odd.mpr hv_odd) (hEp_ev v hv)
            have hvD : v ∉ D := fun hv => hvEp (Finset.mem_sdiff.mp hv).1
            rw [hL₂_o v hvp hvD]
            exact hL₁_odd v hvp hv_odd
        · intro v hv_ev
          have hvp : v ≠ p := fun h => (Nat.not_even_iff_odd.mpr hp_odd) (h ▸ hv_ev)
          by_cases hvEp : v ∈ Ep
          · by_cases hvA : v ∈ A
            · left
              have hvD : v ∉ D := fun hv => (Finset.mem_sdiff.mp hv).2 hvA
              rw [hL₂_o v hvp hvD]
              have h1 := hL₁_ecA v hvA
              have h2 : endCount L v = 1 := by rw [hL_ec v]; exact hclean'.2.1 v (hH'_odd_Ep v hvEp)
              omega
            · right; exact hL₂_D v (Finset.mem_sdiff.mpr ⟨hvEp, hvA⟩)
          · have hvD : v ∉ D := fun hv => hvEp (Finset.mem_sdiff.mp hv).1
            have hvA : v ∉ A := fun hv => hvEp (hA_sub_Ep hv)
            rw [hL₂_o v hvp hvD, hL₁_ecO v hvp hvA, hL_ec v]
            exact hclean'.2.2 v (by rwa [hdeg_other v hvp hvEp])
      · -- Subcase 2b: `t = 2m' + 1` (odd) -> `p` is EVEN in `H'` -> apply IH to `(H', p)`!
        have hoddt : Odd t := Nat.not_even_iff_odd.mp hevt
        have hp_ev_H' : Even (H'.degree p) := by
          rcases hp_odd with ⟨r, hr⟩; rcases hoddt with ⟨s, hs⟩; exact ⟨r - s, by omega⟩
        obtain ⟨L', hclean', hcase_p⟩ := ih H'.edgeFinset.card hH'_lt H' rfl hH'_ind p hp_ev_H'
        obtain ⟨hL_len, hL_disj, hL_u, hL_ec, hEp_not, hnb_pos⟩ := hlift_props L' hclean'
        let L := liftL L'
        rcases hcase_p with ⟨hp0_H', hL'_p0, hlen'_spare⟩ | ⟨_, hL'_p2, hlen'⟩
        · -- Sub-subcase 2b(ii): `H'.degree p = 0`, `L.length + 1 ≤ n/2` -> add `[p - z]` as path!
          let Ppz : PathPiece H :=
            ⟨p, z, Walk.cons hpz Walk.nil, Walk.IsPath.cons Walk.IsPath.nil (by simp [hpz.ne]), hpz.ne⟩
          have hPpz_e : Ppz.walk.toSubgraph.edgeSet = {s(p, z)} := by
            ext e; simp [Ppz]
          let L₀ := Ppz :: L
          have hL₀_len : L₀.length ≤ Fintype.card V / 2 := by
            change L.length + 1 ≤ Fintype.card V / 2; rw [show L.length = L'.length from hL_len]; omega
          have hL₀_disj : PairwiseEdgeDisj L₀ := by
            rw [PairwiseEdgeDisj, List.pairwise_cons]
            refine ⟨?_, hL_disj⟩
            intro R hR
            rw [hPpz_e, Set.disjoint_singleton_left]
            intro hm
            exact hEp_not z hz_Ep (Set.mem_iUnion₂.mpr ⟨R, hR, hm⟩)
          have hL₀_u : edgeUnion L₀ = insert s(p, z) H'.edgeSet := by
            rw [edgeUnion_cons, hPpz_e, hL_u, Set.singleton_union]
          have hL₀_p : endCount L₀ p = 1 := by
            simp only [L₀, endCount_cons, Ppz, true_or, ↓reduceIte]
            rw [show endCount L p = endCount L' p from hL_ec p, hL'_p0]
          have hL₀_z : endCount L₀ z = 2 := by
            have hz1 : endCount L z = 1 := by rw [hL_ec z]; exact hclean'.2.1 z (hH'_odd_Ep z hz_Ep)
            simp only [L₀, endCount_cons, Ppz, or_true, ↓reduceIte, hz1]
          have hL₀_o : ∀ v : V, v ≠ p → v ≠ z → endCount L₀ v = endCount L v := by
            intro v hvp hvz
            simp only [L₀, endCount_cons, Ppz, hvp, hvz, or_self, ↓reduceIte, zero_add]
          have hB_not_L₀ : ∀ w ∈ B, s(p, w) ∉ edgeUnion L₀ := by
            intro w hwB hm
            have hne_z : w ≠ z := (Finset.mem_erase.mp hwB).1
            have hwEp : w ∈ Ep := (Finset.mem_erase.mp hwB).2
            rw [hL₀_u, Set.mem_insert_iff] at hm
            rcases hm with heq | hm'
            · rw [Sym2.eq_iff] at heq
              rcases heq with ⟨_, hwz⟩ | ⟨hpz', _⟩
              · exact hne_z hwz
              · exact hpz.ne hpz'
            · exact hEp_not w hwEp (hL_u ▸ hm')
          have hnb_L₀ : ∀ v : V, H.Adj p v → 1 ≤ endCount L₀ v := by
            intro v hpv
            by_cases hvz : v = z
            · subst hvz; rw [hL₀_z]; omega
            · rw [hL₀_o v hpv.ne.symm hvz]; exact hnb_pos v hpv
          let k := t / 2
          have hk_le : k ≤ B.card - B.card / 2 := by
            rcases hoddt with ⟨s, hs⟩; omega
          obtain ⟨A, L₁, hA_sub, hA_card, hL₁_len, hL₁_disj, hL₁_u, hL₁_ecp, hL₁_ecA, hL₁_ecO⟩ :=
            phase1_absorb_subset L₀ hL₀_disj p B hB_adj hB_not_L₀ hnb_L₀ k hk_le
          have hA_sub_Ep : A ⊆ Ep := Finset.Subset.trans hA_sub (Finset.erase_subset z Ep)
          have hz_not_A : z ∉ A := fun hzA => (Finset.mem_erase.mp (hA_sub hzA)).1 rfl
          let D := B \ A
          have hz_not_D : z ∉ D := fun hzD => (Finset.mem_erase.mp (Finset.mem_sdiff.mp hzD).1).1 rfl
          have hD_card : D.card + k = t - 1 := by
            dsimp only [D]; rw [← hA_card, ← hB_card]; exact Finset.card_sdiff_add_card_eq_card hA_sub
          have hL₁_p_eq : endCount L₁ p = D.card + 1 := by
            rw [hL₁_ecp, hL₀_p]; rcases hoddt with ⟨s, hs⟩; omega
          have hD_not_L₁ : ∀ w ∈ D, s(p, w) ∉ edgeUnion L₁ := by
            intro w hwD hm
            have hwB : w ∈ B := (Finset.mem_sdiff.mp hwD).1
            have hwA : w ∉ A := (Finset.mem_sdiff.mp hwD).2
            rw [hL₁_u] at hm
            rcases hm with hmL₀ | ⟨a, haA, heq⟩
            · exact hB_not_L₀ w hwB hmL₀
            · rw [Sym2.eq_iff] at heq
              rcases heq with ⟨_, hwa⟩ | ⟨hpa, _⟩
              · exact hwA (hwa ▸ haA)
              · exact (hB_adj a (hA_sub haA)).ne hpa
          have hL₁_D : ∀ w ∈ D, endCount L₁ w = 1 := by
            intro w hwD
            have hwB : w ∈ B := (Finset.mem_sdiff.mp hwD).1
            have hwz : w ≠ z := (Finset.mem_erase.mp hwB).1
            have hwEp : w ∈ Ep := (Finset.mem_erase.mp hwB).2
            have hwA : w ∉ A := (Finset.mem_sdiff.mp hwD).2
            rw [hL₁_ecO w (hEp_adj w hwEp).ne.symm hwA, hL₀_o w (hEp_adj w hwEp).ne.symm hwz, hL_ec w]
            exact hclean'.2.1 w (hH'_odd_Ep w hwEp)
          have hL₁_odd : ∀ u : V, u ≠ p → Odd (H.degree u) → endCount L₁ u = 1 := by
            intro u hup hu_odd
            have huEp : u ∉ Ep := fun hu => (Nat.not_even_iff_odd.mpr hu_odd) (hEp_ev u hu)
            have huA : u ∉ A := fun hu => huEp (hA_sub_Ep hu)
            have huz : u ≠ z := fun h => huEp (h ▸ hz_Ep)
            rw [hL₁_ecO u hup huA, hL₀_o u hup huz, hL_ec u]
            exact hclean'.2.1 u (by rwa [hdeg_other u hup huEp])
          obtain ⟨L₂, hL₂_len, hL₂_disj, hL₂_u, hL₂_p, hL₂_D, hL₂_o⟩ :=
            phase2_absorb_star H p 1 (by omega) D
              (fun w hw => hB_adj w (Finset.mem_sdiff.mp hw).1) L₁ hL₁_disj hD_not_L₁ hL₁_p_eq hL₁_D
              (fun w hw u hwu hup => by
                have hu_odd := hind w u hwu (hEp_ev w (Finset.mem_erase.mp (Finset.mem_sdiff.mp hw).1).2)
                rw [hL₁_odd u hup hu_odd])
          have hL₂_edge : edgeUnion L₂ = H.edgeSet := by
            rw [hL₂_u, hL₁_u, hL₀_u]
            ext e
            simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_ofPred_eq, H', delEdges_edgeSet,
              Set.mem_sdiff, S]
            constructor
            · rintro (((rfl | ⟨heH, _⟩) | ⟨a, haA, rfl⟩) | ⟨w, hwD, rfl⟩)
              · exact hpz
              · exact heH
              · exact hB_adj a (hA_sub haA)
              · exact hB_adj w (Finset.mem_sdiff.mp hwD).1
            · intro heH
              by_cases heS : ∃ w ∈ Ep, e = s(p, w)
              · rcases heS with ⟨w, hwEp, rfl⟩
                by_cases hwz : w = z
                · subst hwz; exact Or.inl (Or.inl (Or.inl rfl))
                · have hwB : w ∈ B := Finset.mem_erase.mpr ⟨hwz, hwEp⟩
                  by_cases hwA : w ∈ A
                  · exact Or.inl (Or.inr ⟨w, hwA, rfl⟩)
                  · exact Or.inr ⟨w, Finset.mem_sdiff.mpr ⟨hwB, hwA⟩, rfl⟩
              · exact Or.inl (Or.inl (Or.inr ⟨heH, heS⟩))
          have hL₂_z : endCount L₂ z = 2 := by
            rw [hL₂_o z hpz.ne.symm hz_not_D, hL₁_ecO z hpz.ne.symm hz_not_A, hL₀_z]
          refine ⟨L₂, ⟨⟨hL₂_disj, hL₂_edge⟩, ?_, ?_⟩, Or.inr ⟨hz_pos, hL₂_z, by rw [hL₂_len, hL₁_len]; exact hL₀_len⟩⟩
          · intro v hv_odd
            by_cases hvp : v = p
            · subst hvp; exact hL₂_p
            · have hvEp : v ∉ Ep := fun hv => (Nat.not_even_iff_odd.mpr hv_odd) (hEp_ev v hv)
              have hvD : v ∉ D := fun hv => hvEp (Finset.mem_erase.mp (Finset.mem_sdiff.mp hv).1).2
              rw [hL₂_o v hvp hvD]
              exact hL₁_odd v hvp hv_odd
          · intro v hv_ev
            have hvp : v ≠ p := fun h => (Nat.not_even_iff_odd.mpr hp_odd) (h ▸ hv_ev)
            by_cases hvz : v = z
            · subst hvz; exact Or.inr hL₂_z
            · by_cases hvEp : v ∈ Ep
              · have hvB : v ∈ B := Finset.mem_erase.mpr ⟨hvz, hvEp⟩
                by_cases hvA : v ∈ A
                · left
                  have hvD : v ∉ D := fun hv => (Finset.mem_sdiff.mp hv).2 hvA
                  rw [hL₂_o v hvp hvD]
                  have h1 := hL₁_ecA v hvA
                  have h2 : endCount L₀ v = 1 := by
                    rw [hL₀_o v hvp hvz, hL_ec v]; exact hclean'.2.1 v (hH'_odd_Ep v hvEp)
                  omega
                · right; exact hL₂_D v (Finset.mem_sdiff.mpr ⟨hvB, hvA⟩)
              · have hvD : v ∉ D := fun hv => hvEp (Finset.mem_erase.mp (Finset.mem_sdiff.mp hv).1).2
                have hvA : v ∉ A := fun hv => hvEp (hA_sub_Ep hv)
                rw [hL₂_o v hvp hvD, hL₁_ecO v hvp hvA, hL₀_o v hvp hvz, hL_ec v]
                exact hclean'.2.2 v (by rwa [hdeg_other v hvp hvEp])
        · -- Sub-subcase 2b(i): `0 < H'.degree p`, `endCount L' p = 2`, `L'.length ≤ n/2`!
          have hL_p2 : endCount L p = 2 := by rw [hL_ec p]; exact hL'_p2
          let k := t / 2
          have hk_le : k ≤ B.card - B.card / 2 := by
            rcases hoddt with ⟨s, hs⟩; omega
          obtain ⟨A, L₁, hA_sub, hA_card, hL₁_len, hL₁_disj, hL₁_u, hL₁_ecp, hL₁_ecA, hL₁_ecO⟩ :=
            phase1_absorb_subset L hL_disj p B hB_adj
              (fun w hw => hEp_not w (Finset.mem_erase.mp hw).2) hnb_pos k hk_le
          have hA_sub_Ep : A ⊆ Ep := Finset.Subset.trans hA_sub (Finset.erase_subset z Ep)
          have hz_not_A : z ∉ A := fun hzA => (Finset.mem_erase.mp (hA_sub hzA)).1 rfl
          let D := Ep \ A
          have hz_D : z ∈ D := Finset.mem_sdiff.mpr ⟨hz_Ep, hz_not_A⟩
          have hD_card : D.card + k = t := by
            dsimp only [D, t]; rw [← hA_card]; exact Finset.card_sdiff_add_card_eq_card hA_sub_Ep
          have hL₁_p_eq : endCount L₁ p = D.card + 1 := by
            rw [hL₁_ecp, hL_p2]; rcases hoddt with ⟨s, hs⟩; omega
          have hD_not_L₁ : ∀ w ∈ D, s(p, w) ∉ edgeUnion L₁ := by
            intro w hwD hm
            have hwEp : w ∈ Ep := (Finset.mem_sdiff.mp hwD).1
            have hwA : w ∉ A := (Finset.mem_sdiff.mp hwD).2
            rw [hL₁_u] at hm
            rcases hm with hmL | ⟨a, haA, heq⟩
            · exact hEp_not w hwEp hmL
            · rw [Sym2.eq_iff] at heq
              rcases heq with ⟨_, hwa⟩ | ⟨hpa, _⟩
              · exact hwA (hwa ▸ haA)
              · exact (hEp_adj a (hA_sub_Ep haA)).ne hpa
          have hL₁_D : ∀ w ∈ D, endCount L₁ w = 1 := by
            intro w hwD
            have hwEp : w ∈ Ep := (Finset.mem_sdiff.mp hwD).1
            have hwA : w ∉ A := (Finset.mem_sdiff.mp hwD).2
            rw [hL₁_ecO w (hEp_adj w hwEp).ne.symm hwA, hL_ec w]
            exact hclean'.2.1 w (hH'_odd_Ep w hwEp)
          have hL₁_odd : ∀ u : V, u ≠ p → Odd (H.degree u) → endCount L₁ u = 1 := by
            intro u hup hu_odd
            have huEp : u ∉ Ep := fun hu => (Nat.not_even_iff_odd.mpr hu_odd) (hEp_ev u hu)
            have huA : u ∉ A := fun hu => huEp (hA_sub_Ep hu)
            rw [hL₁_ecO u hup huA, hL_ec u]
            exact hclean'.2.1 u (by rwa [hdeg_other u hup huEp])
          obtain ⟨L₂, hL₂_len, hL₂_disj, hL₂_u, hL₂_p, hL₂_D, hL₂_o⟩ :=
            phase2_absorb_star H p 1 (by omega) D
              (fun w hw => hEp_adj w (Finset.mem_sdiff.mp hw).1) L₁ hL₁_disj hD_not_L₁ hL₁_p_eq hL₁_D
              (fun w hw u hwu hup => by
                have hu_odd := hind w u hwu (hEp_ev w (Finset.mem_sdiff.mp hw).1)
                rw [hL₁_odd u hup hu_odd])
          have hL₂_edge : edgeUnion L₂ = H.edgeSet := by
            rw [hL₂_u, hL₁_u, hL_u]
            ext e
            simp only [Set.mem_union, Set.mem_ofPred_eq, H', delEdges_edgeSet, Set.mem_sdiff, S]
            constructor
            · rintro ((⟨heH, _⟩ | ⟨a, haA, rfl⟩) | ⟨w, hwD, rfl⟩)
              · exact heH
              · exact hEp_adj a (hA_sub_Ep haA)
              · exact hEp_adj w (Finset.mem_sdiff.mp hwD).1
            · intro heH
              by_cases heS : ∃ w ∈ Ep, e = s(p, w)
              · rcases heS with ⟨w, hwEp, rfl⟩
                by_cases hwA : w ∈ A
                · exact Or.inl (Or.inr ⟨w, hwA, rfl⟩)
                · exact Or.inr ⟨w, Finset.mem_sdiff.mpr ⟨hwEp, hwA⟩, rfl⟩
              · exact Or.inl (Or.inl ⟨heH, heS⟩)
          refine ⟨L₂, ⟨⟨hL₂_disj, hL₂_edge⟩, ?_, ?_⟩, Or.inr ⟨hz_pos, hL₂_D z hz_D, by rw [hL₂_len, hL₁_len]; exact hL_len ▸ hlen'⟩⟩
          · intro v hv_odd
            by_cases hvp : v = p
            · subst hvp; exact hL₂_p
            · have hvEp : v ∉ Ep := fun hv => (Nat.not_even_iff_odd.mpr hv_odd) (hEp_ev v hv)
              have hvD : v ∉ D := fun hv => hvEp (Finset.mem_sdiff.mp hv).1
              rw [hL₂_o v hvp hvD]
              exact hL₁_odd v hvp hv_odd
          · intro v hv_ev
            have hvp : v ≠ p := fun h => (Nat.not_even_iff_odd.mpr hp_odd) (h ▸ hv_ev)
            by_cases hvEp : v ∈ Ep
            · by_cases hvA : v ∈ A
              · left
                have hvD : v ∉ D := fun hv => (Finset.mem_sdiff.mp hv).2 hvA
                rw [hL₂_o v hvp hvD]
                have h1 := hL₁_ecA v hvA
                have h2 : endCount L v = 1 := by rw [hL_ec v]; exact hclean'.2.1 v (hH'_odd_Ep v hvEp)
                omega
              · right; exact hL₂_D v (Finset.mem_sdiff.mpr ⟨hvEp, hvA⟩)
            · have hvD : v ∉ D := fun hv => hvEp (Finset.mem_sdiff.mp hv).1
              have hvA : v ∉ A := fun hv => hvEp (hA_sub_Ep hv)
              rw [hL₂_o v hvp hvD, hL₁_ecO v hvp hvA, hL_ec v]
              exact hclean'.2.2 v (by rwa [hdeg_other v hvp hvEp])

/-- **Star-Plus-Independent-Set Choose-Two Theorem (`clean_star_plus_indep_choose_two`):**
For EVERY even-order graph `H` (ALL `Δ`!) and EVERY even vertex `z` of `H` such that EVERY
edge of `H[V_E]` is incident to `z` (i.e. `H[V_E]` is a star centered at `z` plus an arbitrary
independent set!), `HasCleanAtTwo H z` holds unconditionally! -/
theorem clean_star_plus_indep_choose_two {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj]
    (heven : Even (Fintype.card V))
    {z : V} (hz_ev : Even (H.degree z))
    (hstar : ∀ u v : V, H.Adj u v → Even (H.degree u) → Even (H.degree v) → u = z ∨ v = z) :
    HasCleanAtTwo H z := by
  classical
  let Ez : Finset V := Finset.univ.filter (fun w : V => H.Adj z w ∧ Even (H.degree w))
  have hEz_adj : ∀ w ∈ Ez, H.Adj z w := fun w hw => (Finset.mem_filter.mp hw).2.1
  have hEz_ev : ∀ w ∈ Ez, Even (H.degree w) := fun w hw => (Finset.mem_filter.mp hw).2.2
  by_cases hEz_empty : Ez = ∅
  · -- Zero edges in `H[V_E]` -> `IsEvenIndepSet H`!
    have hind : IsEvenIndepSet H := by
      intro u v huv hu_ev
      rw [← Nat.not_even_iff_odd]; intro hv_ev
      rcases hstar u v huv hu_ev hv_ev with rfl | rfl
      · have : v ∈ Ez := Finset.mem_filter.mpr ⟨Finset.mem_univ v, huv, hv_ev⟩
        rw [hEz_empty] at this; simp at this
      · have : u ∈ Ez := Finset.mem_filter.mpr ⟨Finset.mem_univ u, huv.symm, hu_ev⟩
        rw [hEz_empty] at this; simp at this
    exact pyber_1996_clean_indep_choose_two H heven hind hz_ev
  obtain ⟨w₀, hw₀_Ez⟩ := Finset.nonempty_iff_ne_empty.mpr hEz_empty
  have hz_pos : 0 < H.degree z := deg_pos_of_adj_gen (hEz_adj w₀ hw₀_Ez)
  let r := Ez.card
  have hr_pos : 1 ≤ r := Finset.card_pos.mpr ⟨w₀, hw₀_Ez⟩
  let S : Set (Sym2 V) := {e | ∃ w ∈ Ez, e = s(z, w)}
  let H' := delEdges H S
  have hH'_le : H' ≤ H := delEdges_le H S
  obtain ⟨hdeg_z, hdeg_Ez, hdeg_other⟩ := degree_delStar_gen H z Ez hEz_adj
  change H'.degree z + r = H.degree z at hdeg_z
  change ∀ w ∈ Ez, H'.degree w + 1 = H.degree w at hdeg_Ez
  change ∀ v : V, v ≠ z → v ∉ Ez → H'.degree v = H.degree v at hdeg_other
  have hH'_odd_Ez : ∀ w ∈ Ez, Odd (H'.degree w) := by
    intro w hw
    have hdw := hdeg_Ez w hw
    rcases hEz_ev w hw with ⟨q, hq⟩
    have hpos := deg_pos_of_adj_gen (hEz_adj w hw).symm
    exact ⟨q - 1, by omega⟩
  have hH'_ind : IsEvenIndepSet H' := by
    intro u v huv hu_ev
    have huv_H : H.Adj u v := hH'_le huv
    have huv_notS : s(u, v) ∉ S := huv.2
    have hu_notEz : u ∉ Ez := fun hm => (Nat.not_even_iff_odd.mpr (hH'_odd_Ez u hm)) hu_ev
    have hv_notEz : v ∉ Ez := by
      intro hvEz
      by_cases huz : u = z
      · subst huz; exact huv_notS ⟨v, hvEz, rfl⟩
      · have hu_ev_H : Even (H.degree u) := by rwa [← hdeg_other u huz hu_notEz]
        rcases hstar u v huv_H hu_ev_H (hEz_ev v hvEz) with h | h
        · exact huz h
        · exact (hEz_adj v hvEz).ne h.symm
    by_cases huz : u = z
    · subst huz
      have hv_odd_H : Odd (H.degree v) := by
        rw [← Nat.not_even_iff_odd]; intro hv_ev
        exact hv_notEz (Finset.mem_filter.mpr ⟨Finset.mem_univ v, huv_H, hv_ev⟩)
      rwa [hdeg_other v huv_H.ne.symm hv_notEz]
    · have hu_ev_H : Even (H.degree u) := by rwa [← hdeg_other u huz hu_notEz]
      by_cases hvz : v = z
      · subst hvz
        exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ u, huv_H.symm, hu_ev_H⟩) hu_notEz
      · have hv_odd_H : Odd (H.degree v) := by
          rw [← Nat.not_even_iff_odd]; intro hv_ev
          rcases hstar u v huv_H hu_ev_H hv_ev with h | h
          · exact huz h
          · exact hvz h
        rwa [hdeg_other v hvz hv_notEz]
  let liftL := fun (L' : List (PathPiece H')) =>
    L'.map (PathPiece.map (homLe hH'_le) (homLe_injective hH'_le))
  have hlift_props : ∀ (L' : List (PathPiece H')), IsCleanDecomp H' L' →
      (liftL L').length = L'.length ∧
      PairwiseEdgeDisj (liftL L') ∧
      edgeUnion (liftL L') = H'.edgeSet ∧
      (∀ v : V, endCount (liftL L') v = endCount L' v) ∧
      (∀ w ∈ Ez, s(z, w) ∉ edgeUnion (liftL L')) ∧
      (∀ v : V, H.Adj z v → 1 ≤ endCount (liftL L') v) := by
    intro L' hclean'
    have hlen' : (liftL L').length = L'.length := by simp [liftL]
    have hdisj' : PairwiseEdgeDisj (liftL L') := hclean'.1.1.map _ _
    have hu' : edgeUnion (liftL L') = H'.edgeSet := by
      rw [edgeUnion_map, hclean'.1.2]
      ext e; simp only [Set.mem_image]
      constructor
      · rintro ⟨e', he', rfl⟩; induction e' using Sym2.ind with | _ a b => exact he'
      · intro he; induction e using Sym2.ind with | _ a b => exact ⟨s(a, b), he, by simp [homLe]⟩
    have hec' : ∀ v : V, endCount (liftL L') v = endCount L' v := fun v =>
      endCount_map_apply (homLe hH'_le) (homLe_injective hH'_le) L' v
    have hnot' : ∀ w ∈ Ez, s(z, w) ∉ edgeUnion (liftL L') := by
      intro w hw hm; rw [hu'] at hm; exact hm.2 ⟨w, hw, rfl⟩
    have hnb' : ∀ v : V, H.Adj z v → 1 ≤ endCount (liftL L') v := by
      intro v hzv
      rw [hec' v]
      by_cases hvEz : v ∈ Ez
      · rw [hclean'.2.1 v (hH'_odd_Ez v hvEz)]
      · have hv_odd_H : Odd (H.degree v) := by
          rw [← Nat.not_even_iff_odd]; intro hv_ev
          exact hvEz (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hzv, hv_ev⟩)
        rw [hclean'.2.1 v (by rwa [hdeg_other v hzv.ne.symm hvEz])]
    exact ⟨hlen', hdisj', hu', hec', hnot', hnb'⟩
  -- Every neighbor `u ≠ z` of any `w ∈ Ez` is ODD in `H`!
  have hEz_nb_odd : ∀ w ∈ Ez, ∀ u : V, H.Adj w u → u ≠ z → Odd (H.degree u) := by
    intro w hw u hwu huz
    rw [← Nat.not_even_iff_odd]; intro hu_ev
    rcases hstar w u hwu (hEz_ev w hw) hu_ev with h | h
    · exact (hEz_adj w hw).ne h.symm
    · exact huz h
  by_cases hevr : Even r
  · -- `r = 2m` (even, `m ≥ 1`): `z` is EVEN in `H'` -> `pyber_1996_clean_indep_choose_two H' z`!
    have hz_ev_H' : Even (H'.degree z) := by
      rcases hz_ev with ⟨a, ha⟩; rcases hevr with ⟨b, hb⟩; exact ⟨a - b, by omega⟩
    obtain ⟨L', hclean', hcase_z⟩ := pyber_1996_clean_indep_choose_two H' heven hH'_ind hz_ev_H'
    obtain ⟨hL_len, hL_disj, hL_u, hL_ec, hEz_not, hnb_pos⟩ := hlift_props L' hclean'
    let L := liftL L'
    rcases hcase_z with ⟨_, hL'_z0, hlen'_spare⟩ | ⟨_, hL'_z2, hlen'⟩
    · -- `H'.degree z = 0`, `L.length + 1 ≤ n/2` -> add `[z - w₀]` as path!
      have hzw₀ : H.Adj z w₀ := hEz_adj w₀ hw₀_Ez
      let Pzw : PathPiece H :=
        ⟨z, w₀, Walk.cons hzw₀ Walk.nil, Walk.IsPath.cons Walk.IsPath.nil (by simp [hzw₀.ne]), hzw₀.ne⟩
      have hPzw_e : Pzw.walk.toSubgraph.edgeSet = {s(z, w₀)} := by
        ext e; simp [Pzw]
      let L₀ := Pzw :: L
      have hL₀_len : L₀.length ≤ Fintype.card V / 2 := by
        change L.length + 1 ≤ Fintype.card V / 2; rw [show L.length = L'.length from hL_len]; omega
      have hL₀_disj : PairwiseEdgeDisj L₀ := by
        rw [PairwiseEdgeDisj, List.pairwise_cons]
        refine ⟨?_, hL_disj⟩
        intro R hR; rw [hPzw_e, Set.disjoint_singleton_left]
        intro hm; exact hEz_not w₀ hw₀_Ez (Set.mem_iUnion₂.mpr ⟨R, hR, hm⟩)
      have hL₀_u : edgeUnion L₀ = insert s(z, w₀) H'.edgeSet := by
        rw [edgeUnion_cons, hPzw_e, hL_u, Set.singleton_union]
      have hL₀_z : endCount L₀ z = 1 := by
        simp only [L₀, endCount_cons, Pzw, true_or, ↓reduceIte]
        rw [show endCount L z = endCount L' z from hL_ec z, hL'_z0]
      have hL₀_w₀ : endCount L₀ w₀ = 2 := by
        have hw1 : endCount L w₀ = 1 := by rw [hL_ec w₀]; exact hclean'.2.1 w₀ (hH'_odd_Ez w₀ hw₀_Ez)
        simp only [L₀, endCount_cons, Pzw, or_true, ↓reduceIte, hw1]
      have hL₀_o : ∀ v : V, v ≠ z → v ≠ w₀ → endCount L₀ v = endCount L v := by
        intro v hvz hvw₀
        simp only [L₀, endCount_cons, Pzw, hvz, hvw₀, or_self, ↓reduceIte, zero_add]
      let B := Ez.erase w₀
      have hB_card : B.card = r - 1 := Finset.card_erase_of_mem hw₀_Ez
      have hB_adj : ∀ w ∈ B, H.Adj z w := fun w hw => hEz_adj w (Finset.mem_erase.mp hw).2
      have hB_not_L₀ : ∀ w ∈ B, s(z, w) ∉ edgeUnion L₀ := by
        intro w hwB hm
        have hne_w₀ : w ≠ w₀ := (Finset.mem_erase.mp hwB).1
        have hwEz : w ∈ Ez := (Finset.mem_erase.mp hwB).2
        rw [hL₀_u, Set.mem_insert_iff] at hm
        rcases hm with heq | hm'
        · rw [Sym2.eq_iff] at heq
          rcases heq with ⟨_, hww⟩ | ⟨hzw', _⟩
          · exact hne_w₀ hww
          · exact hzw₀.ne hzw'
        · exact hEz_not w hwEz (hL_u ▸ hm')
      have hnb_L₀ : ∀ v : V, H.Adj z v → 1 ≤ endCount L₀ v := by
        intro v hzv
        by_cases hvw₀ : v = w₀
        · subst hvw₀; rw [hL₀_w₀]; omega
        · rw [hL₀_o v hzv.ne.symm hvw₀]; exact hnb_pos v hzv
      let k := r / 2
      have hk_le : k ≤ B.card - B.card / 2 := by rcases hevr with ⟨s, hs⟩; omega
      obtain ⟨A, L₁, hA_sub, hA_card, hL₁_len, hL₁_disj, hL₁_u, hL₁_ecz, hL₁_ecA, hL₁_ecO⟩ :=
        phase1_absorb_subset L₀ hL₀_disj z B hB_adj hB_not_L₀ hnb_L₀ k hk_le
      have hA_sub_Ez : A ⊆ Ez := Finset.Subset.trans hA_sub (Finset.erase_subset w₀ Ez)
      have hw₀_not_A : w₀ ∉ A := fun h => (Finset.mem_erase.mp (hA_sub h)).1 rfl
      let D := B \ A
      have hw₀_not_D : w₀ ∉ D := fun h => (Finset.mem_erase.mp (Finset.mem_sdiff.mp h).1).1 rfl
      have hD_card : D.card + k = r - 1 := by
        dsimp only [D]; rw [← hA_card, ← hB_card]; exact Finset.card_sdiff_add_card_eq_card hA_sub
      have hL₁_z_eq : endCount L₁ z = D.card + 2 := by
        rw [hL₁_ecz, hL₀_z]; rcases hevr with ⟨s, hs⟩; omega
      have hD_not_L₁ : ∀ w ∈ D, s(z, w) ∉ edgeUnion L₁ := by
        intro w hwD hm
        have hwB : w ∈ B := (Finset.mem_sdiff.mp hwD).1
        have hwA : w ∉ A := (Finset.mem_sdiff.mp hwD).2
        rw [hL₁_u] at hm
        rcases hm with hmL₀ | ⟨a, haA, heq⟩
        · exact hB_not_L₀ w hwB hmL₀
        · rw [Sym2.eq_iff] at heq
          rcases heq with ⟨_, hwa⟩ | ⟨hza, _⟩
          · exact hwA (hwa ▸ haA)
          · exact (hB_adj a (hA_sub haA)).ne hza
      have hL₁_D : ∀ w ∈ D, endCount L₁ w = 1 := by
        intro w hwD
        have hwB : w ∈ B := (Finset.mem_sdiff.mp hwD).1
        have hne_w₀ : w ≠ w₀ := (Finset.mem_erase.mp hwB).1
        have hwEz : w ∈ Ez := (Finset.mem_erase.mp hwB).2
        have hwA : w ∉ A := (Finset.mem_sdiff.mp hwD).2
        rw [hL₁_ecO w (hEz_adj w hwEz).ne.symm hwA, hL₀_o w (hEz_adj w hwEz).ne.symm hne_w₀, hL_ec w]
        exact hclean'.2.1 w (hH'_odd_Ez w hwEz)
      have hL₁_odd : ∀ u : V, Odd (H.degree u) → endCount L₁ u = 1 := by
        intro u hu_odd
        have huz : u ≠ z := fun h => (Nat.not_even_iff_odd.mpr hu_odd) (h ▸ hz_ev)
        have huEz : u ∉ Ez := fun hu => (Nat.not_even_iff_odd.mpr hu_odd) (hEz_ev u hu)
        have huA : u ∉ A := fun hu => huEz (hA_sub_Ez hu)
        have huw₀ : u ≠ w₀ := fun h => huEz (h ▸ hw₀_Ez)
        rw [hL₁_ecO u huz huA, hL₀_o u huz huw₀, hL_ec u]
        exact hclean'.2.1 u (by rwa [hdeg_other u huz huEz])
      obtain ⟨L₂, hL₂_len, hL₂_disj, hL₂_u, hL₂_z, hL₂_D, hL₂_o⟩ :=
        phase2_absorb_star H z 2 (by omega) D
          (fun w hw => hB_adj w (Finset.mem_sdiff.mp hw).1) L₁ hL₁_disj hD_not_L₁ hL₁_z_eq hL₁_D
          (fun w hw u hwu huz => by
            rw [hL₁_odd u (hEz_nb_odd w (Finset.mem_erase.mp (Finset.mem_sdiff.mp hw).1).2 u hwu huz)])
      have hL₂_edge : edgeUnion L₂ = H.edgeSet := by
        rw [hL₂_u, hL₁_u, hL₀_u]
        ext e
        simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_ofPred_eq, H', delEdges_edgeSet,
          Set.mem_sdiff, S]
        constructor
        · rintro (((rfl | ⟨heH, _⟩) | ⟨a, haA, rfl⟩) | ⟨w, hwD, rfl⟩)
          · exact hzw₀
          · exact heH
          · exact hB_adj a (hA_sub haA)
          · exact hB_adj w (Finset.mem_sdiff.mp hwD).1
        · intro heH
          by_cases heS : ∃ w ∈ Ez, e = s(z, w)
          · rcases heS with ⟨w, hwEz, rfl⟩
            by_cases hww₀ : w = w₀
            · subst hww₀; exact Or.inl (Or.inl (Or.inl rfl))
            · have hwB : w ∈ B := Finset.mem_erase.mpr ⟨hww₀, hwEz⟩
              by_cases hwA : w ∈ A
              · exact Or.inl (Or.inr ⟨w, hwA, rfl⟩)
              · exact Or.inr ⟨w, Finset.mem_sdiff.mpr ⟨hwB, hwA⟩, rfl⟩
          · exact Or.inl (Or.inl (Or.inr ⟨heH, heS⟩))
      refine ⟨L₂, ⟨⟨hL₂_disj, hL₂_edge⟩, ?_, ?_⟩, Or.inr ⟨hz_pos, hL₂_z, by rw [hL₂_len, hL₁_len]; exact hL₀_len⟩⟩
      · intro v hv_odd
        have hvz : v ≠ z := fun h => (Nat.not_even_iff_odd.mpr hv_odd) (h ▸ hz_ev)
        have hvEz : v ∉ Ez := fun hv => (Nat.not_even_iff_odd.mpr hv_odd) (hEz_ev v hv)
        have hvD : v ∉ D := fun hv => hvEz (Finset.mem_erase.mp (Finset.mem_sdiff.mp hv).1).2
        rw [hL₂_o v hvz hvD]; exact hL₁_odd v hv_odd
      · intro v hv_ev
        by_cases hvz : v = z
        · subst hvz; exact Or.inr hL₂_z
        · by_cases hvw₀ : v = w₀
          · subst v; right; rw [hL₂_o w₀ hzw₀.ne.symm hw₀_not_D, hL₁_ecO w₀ hzw₀.ne.symm hw₀_not_A, hL₀_w₀]
          · by_cases hvEz : v ∈ Ez
            · have hvB : v ∈ B := Finset.mem_erase.mpr ⟨hvw₀, hvEz⟩
              by_cases hvA : v ∈ A
              · left
                have hvD : v ∉ D := fun hv => (Finset.mem_sdiff.mp hv).2 hvA
                rw [hL₂_o v hvz hvD]
                have h1 := hL₁_ecA v hvA
                have h2 : endCount L₀ v = 1 := by
                  rw [hL₀_o v hvz hvw₀, hL_ec v]; exact hclean'.2.1 v (hH'_odd_Ez v hvEz)
                omega
              · right; exact hL₂_D v (Finset.mem_sdiff.mpr ⟨hvB, hvA⟩)
            · have hvD : v ∉ D := fun hv => hvEz (Finset.mem_erase.mp (Finset.mem_sdiff.mp hv).1).2
              have hvA : v ∉ A := fun hv => hvEz (hA_sub_Ez hv)
              rw [hL₂_o v hvz hvD, hL₁_ecO v hvz hvA, hL₀_o v hvz hvw₀, hL_ec v]
              exact hclean'.2.2 v (by rwa [hdeg_other v hvz hvEz])
    · -- `0 < H'.degree z`, `endCount L' z = 2`, `L'.length ≤ n/2` -> `k = r / 2` on `Ez`!
      have hL_z2 : endCount L z = 2 := by rw [hL_ec z]; exact hL'_z2
      let k := r / 2
      have hk_le : k ≤ Ez.card - Ez.card / 2 := by rcases hevr with ⟨s, hs⟩; omega
      obtain ⟨A, L₁, hA_sub, hA_card, hL₁_len, hL₁_disj, hL₁_u, hL₁_ecz, hL₁_ecA, hL₁_ecO⟩ :=
        phase1_absorb_subset L hL_disj z Ez hEz_adj hEz_not hnb_pos k hk_le
      let D := Ez \ A
      have hD_card : D.card + k = r := by
        dsimp only [D, r]; rw [← hA_card]; exact Finset.card_sdiff_add_card_eq_card hA_sub
      have hL₁_z_eq : endCount L₁ z = D.card + 2 := by
        rw [hL₁_ecz, hL_z2]; rcases hevr with ⟨s, hs⟩; omega
      have hD_not_L₁ : ∀ w ∈ D, s(z, w) ∉ edgeUnion L₁ := by
        intro w hwD hm
        have hwEz : w ∈ Ez := (Finset.mem_sdiff.mp hwD).1
        have hwA : w ∉ A := (Finset.mem_sdiff.mp hwD).2
        rw [hL₁_u] at hm
        rcases hm with hmL | ⟨a, haA, heq⟩
        · exact hEz_not w hwEz hmL
        · rw [Sym2.eq_iff] at heq
          rcases heq with ⟨_, hwa⟩ | ⟨hza, _⟩
          · exact hwA (hwa ▸ haA)
          · exact (hEz_adj a (hA_sub haA)).ne hza
      have hL₁_D : ∀ w ∈ D, endCount L₁ w = 1 := by
        intro w hwD
        have hwEz : w ∈ Ez := (Finset.mem_sdiff.mp hwD).1
        have hwA : w ∉ A := (Finset.mem_sdiff.mp hwD).2
        rw [hL₁_ecO w (hEz_adj w hwEz).ne.symm hwA, hL_ec w]
        exact hclean'.2.1 w (hH'_odd_Ez w hwEz)
      have hL₁_odd : ∀ u : V, Odd (H.degree u) → endCount L₁ u = 1 := by
        intro u hu_odd
        have huz : u ≠ z := fun h => (Nat.not_even_iff_odd.mpr hu_odd) (h ▸ hz_ev)
        have huEz : u ∉ Ez := fun hu => (Nat.not_even_iff_odd.mpr hu_odd) (hEz_ev u hu)
        have huA : u ∉ A := fun hu => huEz (hA_sub hu)
        rw [hL₁_ecO u huz huA, hL_ec u]
        exact hclean'.2.1 u (by rwa [hdeg_other u huz huEz])
      obtain ⟨L₂, hL₂_len, hL₂_disj, hL₂_u, hL₂_z, hL₂_D, hL₂_o⟩ :=
        phase2_absorb_star H z 2 (by omega) D
          (fun w hw => hEz_adj w (Finset.mem_sdiff.mp hw).1) L₁ hL₁_disj hD_not_L₁ hL₁_z_eq hL₁_D
          (fun w hw u hwu huz => by
            rw [hL₁_odd u (hEz_nb_odd w (Finset.mem_sdiff.mp hw).1 u hwu huz)])
      have hL₂_edge : edgeUnion L₂ = H.edgeSet := by
        rw [hL₂_u, hL₁_u, hL_u]
        ext e
        simp only [Set.mem_union, Set.mem_ofPred_eq, H', delEdges_edgeSet, Set.mem_sdiff, S]
        constructor
        · rintro ((⟨heH, _⟩ | ⟨a, haA, rfl⟩) | ⟨w, hwD, rfl⟩)
          · exact heH
          · exact hEz_adj a (hA_sub haA)
          · exact hEz_adj w (Finset.mem_sdiff.mp hwD).1
        · intro heH
          by_cases heS : ∃ w ∈ Ez, e = s(z, w)
          · rcases heS with ⟨w, hwEz, rfl⟩
            by_cases hwA : w ∈ A
            · exact Or.inl (Or.inr ⟨w, hwA, rfl⟩)
            · exact Or.inr ⟨w, Finset.mem_sdiff.mpr ⟨hwEz, hwA⟩, rfl⟩
          · exact Or.inl (Or.inl ⟨heH, heS⟩)
      refine ⟨L₂, ⟨⟨hL₂_disj, hL₂_edge⟩, ?_, ?_⟩, Or.inr ⟨hz_pos, hL₂_z, by rw [hL₂_len, hL₁_len]; exact hL_len ▸ hlen'⟩⟩
      · intro v hv_odd
        have hvz : v ≠ z := fun h => (Nat.not_even_iff_odd.mpr hv_odd) (h ▸ hz_ev)
        have hvEz : v ∉ Ez := fun hv => (Nat.not_even_iff_odd.mpr hv_odd) (hEz_ev v hv)
        have hvD : v ∉ D := fun hv => hvEz (Finset.mem_sdiff.mp hv).1
        rw [hL₂_o v hvz hvD]; exact hL₁_odd v hv_odd
      · intro v hv_ev
        by_cases hvz : v = z
        · subst hvz; exact Or.inr hL₂_z
        · by_cases hvEz : v ∈ Ez
          · by_cases hvA : v ∈ A
            · left
              have hvD : v ∉ D := fun hv => (Finset.mem_sdiff.mp hv).2 hvA
              rw [hL₂_o v hvz hvD]
              have h1 := hL₁_ecA v hvA
              have h2 : endCount L v = 1 := by rw [hL_ec v]; exact hclean'.2.1 v (hH'_odd_Ez v hvEz)
              omega
            · right; exact hL₂_D v (Finset.mem_sdiff.mpr ⟨hvEz, hvA⟩)
          · have hvD : v ∉ D := fun hv => hvEz (Finset.mem_sdiff.mp hv).1
            have hvA : v ∉ A := fun hv => hvEz (hA_sub hv)
            rw [hL₂_o v hvz hvD, hL₁_ecO v hvz hvA, hL_ec v]
            exact hclean'.2.2 v (by rwa [hdeg_other v hvz hvEz])
  · -- `r = 2m + 1` (odd): `z` is ODD in `H'` -> `pyber_1996_clean_indep H'` gives `endCount z = 1`,
    -- then `phase1` with `k = r / 2 + 1` gives `endCount z = D.card + 2`, `phase2` lands at `2`!
    have hoddr : Odd r := Nat.not_even_iff_odd.mp hevr
    have hz_odd_H' : Odd (H'.degree z) := by
      rcases hz_ev with ⟨a, ha⟩; rcases hoddr with ⟨b, hb⟩; exact ⟨a - b - 1, by omega⟩
    obtain ⟨L', hclean', hlen'⟩ := pyber_1996_clean_indep H' hH'_ind
    obtain ⟨hL_len, hL_disj, hL_u, hL_ec, hEz_not, hnb_pos⟩ := hlift_props L' hclean'
    let L := liftL L'
    have hL_z1 : endCount L z = 1 := by rw [hL_ec z]; exact hclean'.2.1 z hz_odd_H'
    let k := r / 2 + 1
    have hk_le : k ≤ Ez.card - Ez.card / 2 := by rcases hoddr with ⟨s, hs⟩; omega
    obtain ⟨A, L₁, hA_sub, hA_card, hL₁_len, hL₁_disj, hL₁_u, hL₁_ecz, hL₁_ecA, hL₁_ecO⟩ :=
      phase1_absorb_subset L hL_disj z Ez hEz_adj hEz_not hnb_pos k hk_le
    let D := Ez \ A
    have hD_card : D.card + k = r := by
      dsimp only [D, r]; rw [← hA_card]; exact Finset.card_sdiff_add_card_eq_card hA_sub
    have hL₁_z_eq : endCount L₁ z = D.card + 2 := by
      rw [hL₁_ecz, hL_z1]; rcases hoddr with ⟨s, hs⟩; omega
    have hD_not_L₁ : ∀ w ∈ D, s(z, w) ∉ edgeUnion L₁ := by
      intro w hwD hm
      have hwEz : w ∈ Ez := (Finset.mem_sdiff.mp hwD).1
      have hwA : w ∉ A := (Finset.mem_sdiff.mp hwD).2
      rw [hL₁_u] at hm
      rcases hm with hmL | ⟨a, haA, heq⟩
      · exact hEz_not w hwEz hmL
      · rw [Sym2.eq_iff] at heq
        rcases heq with ⟨_, hwa⟩ | ⟨hza, _⟩
        · exact hwA (hwa ▸ haA)
        · exact (hEz_adj a (hA_sub haA)).ne hza
    have hL₁_D : ∀ w ∈ D, endCount L₁ w = 1 := by
      intro w hwD
      have hwEz : w ∈ Ez := (Finset.mem_sdiff.mp hwD).1
      have hwA : w ∉ A := (Finset.mem_sdiff.mp hwD).2
      rw [hL₁_ecO w (hEz_adj w hwEz).ne.symm hwA, hL_ec w]
      exact hclean'.2.1 w (hH'_odd_Ez w hwEz)
    have hL₁_odd : ∀ u : V, Odd (H.degree u) → endCount L₁ u = 1 := by
      intro u hu_odd
      have huz : u ≠ z := fun h => (Nat.not_even_iff_odd.mpr hu_odd) (h ▸ hz_ev)
      have huEz : u ∉ Ez := fun hu => (Nat.not_even_iff_odd.mpr hu_odd) (hEz_ev u hu)
      have huA : u ∉ A := fun hu => huEz (hA_sub hu)
      rw [hL₁_ecO u huz huA, hL_ec u]
      exact hclean'.2.1 u (by rwa [hdeg_other u huz huEz])
    obtain ⟨L₂, hL₂_len, hL₂_disj, hL₂_u, hL₂_z, hL₂_D, hL₂_o⟩ :=
      phase2_absorb_star H z 2 (by omega) D
        (fun w hw => hEz_adj w (Finset.mem_sdiff.mp hw).1) L₁ hL₁_disj hD_not_L₁ hL₁_z_eq hL₁_D
        (fun w hw u hwu huz => by
          rw [hL₁_odd u (hEz_nb_odd w (Finset.mem_sdiff.mp hw).1 u hwu huz)])
    have hL₂_edge : edgeUnion L₂ = H.edgeSet := by
      rw [hL₂_u, hL₁_u, hL_u]
      ext e
      simp only [Set.mem_union, Set.mem_ofPred_eq, H', delEdges_edgeSet, Set.mem_sdiff, S]
      constructor
      · rintro ((⟨heH, _⟩ | ⟨a, haA, rfl⟩) | ⟨w, hwD, rfl⟩)
        · exact heH
        · exact hEz_adj a (hA_sub haA)
        · exact hEz_adj w (Finset.mem_sdiff.mp hwD).1
      · intro heH
        by_cases heS : ∃ w ∈ Ez, e = s(z, w)
        · rcases heS with ⟨w, hwEz, rfl⟩
          by_cases hwA : w ∈ A
          · exact Or.inl (Or.inr ⟨w, hwA, rfl⟩)
          · exact Or.inr ⟨w, Finset.mem_sdiff.mpr ⟨hwEz, hwA⟩, rfl⟩
        · exact Or.inl (Or.inl ⟨heH, heS⟩)
    refine ⟨L₂, ⟨⟨hL₂_disj, hL₂_edge⟩, ?_, ?_⟩, Or.inr ⟨hz_pos, hL₂_z, by rw [hL₂_len, hL₁_len]; exact hL_len ▸ hlen'⟩⟩
    · intro v hv_odd
      have hvz : v ≠ z := fun h => (Nat.not_even_iff_odd.mpr hv_odd) (h ▸ hz_ev)
      have hvEz : v ∉ Ez := fun hv => (Nat.not_even_iff_odd.mpr hv_odd) (hEz_ev v hv)
      have hvD : v ∉ D := fun hv => hvEz (Finset.mem_sdiff.mp hv).1
      rw [hL₂_o v hvz hvD]; exact hL₁_odd v hv_odd
    · intro v hv_ev
      by_cases hvz : v = z
      · subst hvz; exact Or.inr hL₂_z
      · by_cases hvEz : v ∈ Ez
        · by_cases hvA : v ∈ A
          · left
            have hvD : v ∉ D := fun hv => (Finset.mem_sdiff.mp hv).2 hvA
            rw [hL₂_o v hvz hvD]
            have h1 := hL₁_ecA v hvA
            have h2 : endCount L v = 1 := by rw [hL_ec v]; exact hclean'.2.1 v (hH'_odd_Ez v hvEz)
            omega
          · right; exact hL₂_D v (Finset.mem_sdiff.mpr ⟨hvEz, hvA⟩)
        · have hvD : v ∉ D := fun hv => hvEz (Finset.mem_sdiff.mp hv).1
          have hvA : v ∉ A := fun hv => hvEz (hA_sub hv)
          rw [hL₂_o v hvz hvD, hL₁_ecO v hvz hvA, hL_ec v]
          exact hclean'.2.2 v (by rwa [hdeg_other v hvz hvEz])

/-! ## 2. Universal Triangle-Collapse & ALL-`Δ` `K₃ ⊔ DiamondDeg2Reducible` Theorem -/

/-- **Universal Triangle-Collapse Lemma (`clean_absorb_isolated_triangle_via_odd`):**
Let `T = {a, b, c}` be ANY isolated triangle component of `G[V_E]` (no edges to `V_E \ {a, b, c}`),
and let `z ∈ V_O(G)` be ANY odd neighbor of `c` (with ZERO restriction on `z`'s other edges!).
If `H := delEdges G (matchingEdgeSet [(a, b), (c, z)])` satisfies `HasCleanAtTwo H z`, then `G`
admits a clean pure path decomposition of length `≤ Fintype.card V / 2`! -/
theorem clean_absorb_isolated_triangle_via_odd {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {a b c z : V}
    (ha_ev : Even (G.degree a)) (hb_ev : Even (G.degree b)) (hc_ev : Even (G.degree c))
    (hz_odd : Odd (G.degree z))
    (_hab_ne : a ≠ b) (hac_ne : a ≠ c) (hbc_ne : b ≠ c)
    (h_ab : G.Adj a b) (h_cz : G.Adj c z)
    (hiso_a : ∀ w : V, G.Adj a w → Even (G.degree w) → w = b ∨ w = c)
    (hiso_c : ∀ w : V, G.Adj c w → Even (G.degree w) → w = a ∨ w = b)
    [DecidableRel (delEdges G (matchingEdgeSet [(a, b), (c, z)])).Adj]
    (hH_two : HasCleanAtTwo (delEdges G (matchingEdgeSet [(a, b), (c, z)])) z) :
    ∃ L : List (PathPiece G), IsCleanDecomp G L ∧ L.length ≤ Fintype.card V / 2 := by
  classical
  have hza : z ≠ a := fun h => (Nat.not_even_iff_odd.mpr hz_odd) (h ▸ ha_ev)
  have hzb : z ≠ b := fun h => (Nat.not_even_iff_odd.mpr hz_odd) (h ▸ hb_ev)
  have hzc : z ≠ c := fun h => (Nat.not_even_iff_odd.mpr hz_odd) (h ▸ hc_ev)
  let M : List (V × V) := [(a, b), (c, z)]
  have hM : IsDisjMatching G M := by
    refine ⟨?_, ?_⟩
    · intro q hq; simp only [M, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl; exact h_ab; exact h_cz
    · intro i j hi hj hij
      simp only [M, List.length_cons, List.length_nil] at hi hj
      interval_cases i <;> interval_cases j
      · exact absurd rfl hij
      · exact ⟨hac_ne, hza.symm, hbc_ne, hzb.symm⟩
      · exact ⟨hac_ne.symm, hbc_ne.symm, hza, hzb⟩
      · exact absurd rfl hij
  let H := delEdges G (matchingEdgeSet M)
  have hH_le : H ≤ G := delEdges_le G (matchingEdgeSet M)
  obtain ⟨hdeg_in, hdeg_out⟩ := degree_delEdges_matching G M hM
  have hda : H.degree a + 1 = G.degree a := (hdeg_in (a, b) (by simp [M])).1
  have hdb : H.degree b + 1 = G.degree b := (hdeg_in (a, b) (by simp [M])).2
  have hdc : H.degree c + 1 = G.degree c := (hdeg_in (c, z) (by simp [M])).1
  have hdz : H.degree z + 1 = G.degree z := (hdeg_in (c, z) (by simp [M])).2
  have ha_odd_H : Odd (H.degree a) := by
    have hp := deg_pos_of_adj_gen h_ab; rcases ha_ev with ⟨r, hr⟩; exact ⟨r - 1, by omega⟩
  have hb_odd_H : Odd (H.degree b) := by
    have hp := deg_pos_of_adj_gen h_ab.symm; rcases hb_ev with ⟨r, hr⟩; exact ⟨r - 1, by omega⟩
  have hc_odd_H : Odd (H.degree c) := by
    have hp := deg_pos_of_adj_gen h_cz; rcases hc_ev with ⟨r, hr⟩; exact ⟨r - 1, by omega⟩
  have hout : ∀ v : V, v ≠ a → v ≠ b → v ≠ c → v ≠ z → H.degree v = G.degree v := by
    intro v hva hvb hvc hvz
    exact hdeg_out v (fun q hq => by
      simp only [M, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl; exact ⟨hva, hvb⟩; exact ⟨hvc, hvz⟩)
  obtain ⟨L_H, hclean_H, hcase_z⟩ := hH_two
  let L₀ := L_H.map (PathPiece.map (homLe hH_le) (homLe_injective hH_le))
  have hL₀_len : L₀.length = L_H.length := by simp [L₀]
  have hL₀_disj : PairwiseEdgeDisj L₀ := hclean_H.1.1.map _ _
  have hL₀_u : edgeUnion L₀ = H.edgeSet := by
    rw [edgeUnion_map, hclean_H.1.2]
    ext e; simp only [Set.mem_image]
    constructor
    · rintro ⟨e', he', rfl⟩; induction e' using Sym2.ind with | _ u v => exact he'
    · intro he; induction e using Sym2.ind with | _ u v => exact ⟨s(u, v), he, by simp [homLe]⟩
  have hL₀_ec : ∀ v : V, endCount L₀ v = endCount L_H v := fun v =>
    endCount_map_apply (homLe hH_le) (homLe_injective hH_le) L_H v
  -- Step 1: Produce `L₁` covering `insert s(c, z) H.edgeSet` with `L₁.length ≤ n/2`,
  -- `endCount L₁ c = 2`, `endCount L₁ z = 1`, and all other vertices unchanged from `L₀`!
  have hstep1 : ∃ L₁ : List (PathPiece G),
      PairwiseEdgeDisj L₁ ∧ L₁.length ≤ Fintype.card V / 2 ∧
      edgeUnion L₁ = insert s(c, z) H.edgeSet ∧
      endCount L₁ c = 2 ∧ endCount L₁ z = 1 ∧
      (∀ v : V, v ≠ c → v ≠ z → endCount L₁ v = endCount L₀ v) := by
    rcases hcase_z with ⟨_, hz0, hlen_sp⟩ | ⟨_, hz2, hlen_le⟩
    · -- `H.degree z = 0` & spare slot -> add `[c - z]` directly!
      let Pcz : PathPiece G :=
        ⟨c, z, Walk.cons h_cz Walk.nil, Walk.IsPath.cons Walk.IsPath.nil (by simp [hzc.symm]), hzc.symm⟩
      have hPcz_e : Pcz.walk.toSubgraph.edgeSet = {s(c, z)} := by
        ext e; simp [Pcz]
      refine ⟨Pcz :: L₀, ?_, by simp only [List.length_cons, hL₀_len]; omega, ?_, ?_, ?_, ?_⟩
      · rw [PairwiseEdgeDisj, List.pairwise_cons]
        refine ⟨?_, hL₀_disj⟩
        intro R hR; rw [hPcz_e, Set.disjoint_singleton_left]
        intro hm; have hmem : s(c, z) ∈ H.edgeSet := hL₀_u ▸ Set.mem_iUnion₂.mpr ⟨R, hR, hm⟩
        exact hmem.2 ⟨(c, z), by simp [M], rfl⟩
      · rw [edgeUnion_cons, hPcz_e, hL₀_u, Set.singleton_union]
      · simp only [endCount_cons, Pcz, true_or, ↓reduceIte, hL₀_ec, hclean_H.2.1 c hc_odd_H]
      · simp only [endCount_cons, Pcz, or_true, ↓reduceIte, hL₀_ec, hz0]
      · intro v hvc hvz; simp only [endCount_cons, Pcz, hvc, hvz, or_self, ↓reduceIte, zero_add]
    · -- `endCount L_H z = 2` -> absorb `s(c, z)` at pivot `c`!
      have hcz_not : s(c, z) ∉ edgeUnion L₀ := by
        rw [hL₀_u]; exact fun hm => hm.2 ⟨(c, z), by simp [M], rfl⟩
      have hz_pos : 1 ≤ endCount L₀ z := by rw [hL₀_ec z, hz2]; omega
      have hnb_c : ∀ w : V, s(c, w) ∈ edgeUnion L₀ → 1 ≤ endCount L₀ w := by
        intro w hw
        rw [hL₀_u] at hw
        have hcw_G : G.Adj c w := hw.1
        have hwz : w ≠ z := fun h => hw.2 ⟨(c, z), by simp [M], by rw [h]⟩
        rw [hL₀_ec w]
        by_cases hwa : w = a
        · subst w; rw [hclean_H.2.1 a ha_odd_H]
        · by_cases hwb : w = b
          · subst w; rw [hclean_H.2.1 b hb_odd_H]
          · have hw_odd_G : Odd (G.degree w) := by
              rw [← Nat.not_even_iff_odd]; intro hw_ev
              rcases hiso_c w hcw_G hw_ev with h | h; exact hwa h; exact hwb h
            have hw_odd_H : Odd (H.degree w) := by rwa [hout w hwa hwb hcw_G.ne.symm hwz]
            rw [hclean_H.2.1 w hw_odd_H]
      obtain ⟨L₁, hL₁_len, hL₁_disj, hL₁_u, hL₁_c, hL₁_z, hL₁_o⟩ :=
        local_absorb_uncovered_edge L₀ hL₀_disj c z h_cz hcz_not hz_pos hnb_c
      refine ⟨L₁, hL₁_disj, by omega, by rwa [hL₀_u] at hL₁_u, ?_, ?_, hL₁_o⟩
      · rw [hL₁_c, hL₀_ec c, hclean_H.2.1 c hc_odd_H]
      · rw [hL₀_ec z, hz2] at hL₁_z; omega
  -- Step 2: Absorb `s(a, b)` at pivot `a` into `L₁`!
  obtain ⟨L₁, hL₁_disj, hL₁_len, hL₁_u, hL₁_c, hL₁_z, hL₁_o⟩ := hstep1
  have hab_not : s(a, b) ∉ edgeUnion L₁ := by
    rw [hL₁_u, Set.mem_insert_iff]
    rintro (heq | hm)
    · rw [Sym2.eq_iff] at heq
      rcases heq with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact hac_ne h1
      · exact hza.symm h1
    · exact hm.2 ⟨(a, b), by simp [M], rfl⟩
  have hb_pos : 1 ≤ endCount L₁ b := by
    rw [hL₁_o b hbc_ne hzb.symm, hL₀_ec b, hclean_H.2.1 b hb_odd_H]
  have hnb_a : ∀ w : V, s(a, w) ∈ edgeUnion L₁ → 1 ≤ endCount L₁ w := by
    intro w hw
    have haw_G : G.Adj a w := by
      rw [hL₁_u, Set.mem_insert_iff] at hw
      rcases hw with heq | hm
      · rw [Sym2.eq_iff] at heq
        rcases heq with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact (hac_ne h1).elim
        · exact (hza.symm h1).elim
      · exact hm.1
    by_cases hwc : w = c
    · subst hwc; rw [hL₁_c]; omega
    · by_cases hwz : w = z
      · subst hwz; rw [hL₁_z]
      · rw [hL₁_o w hwc hwz, hL₀_ec w]
        by_cases hwb : w = b
        · subst w; rw [hclean_H.2.1 b hb_odd_H]
        · have hw_odd_G : Odd (G.degree w) := by
            rw [← Nat.not_even_iff_odd]; intro hw_ev
            rcases hiso_a w haw_G hw_ev with h | h; exact hwb h; exact hwc h
          have hw_odd_H : Odd (H.degree w) := by rwa [hout w haw_G.ne.symm hwb hwc hwz]
          rw [hclean_H.2.1 w hw_odd_H]
  obtain ⟨L₂, hL₂_len, hL₂_disj, hL₂_u, hL₂_a, hL₂_b, hL₂_o⟩ :=
    local_absorb_uncovered_edge L₁ hL₁_disj a b h_ab hab_not hb_pos hnb_a
  have hL₂_edge : edgeUnion L₂ = G.edgeSet := by
    rw [hL₂_u, hL₁_u]
    ext e
    simp only [Set.mem_insert_iff, H, delEdges_edgeSet, Set.mem_sdiff, matchingEdgeSet,
      Set.mem_ofPred_eq, M, List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro (rfl | rfl | ⟨heG, _⟩)
      · exact h_ab
      · exact h_cz
      · exact heG
    · intro heG
      by_cases h1 : e = s(a, b); · exact Or.inl h1
      by_cases h2 : e = s(c, z); · exact Or.inr (Or.inl h2)
      refine Or.inr (Or.inr ⟨heG, ?_⟩)
      rintro ⟨r, rfl | rfl, rfl⟩
      · exact h1 rfl
      · exact h2 rfl
  refine ⟨L₂, ⟨⟨hL₂_disj, hL₂_edge⟩, ?_, ?_⟩, by omega⟩
  · intro v hv_odd
    have hva : v ≠ a := fun h => (Nat.not_even_iff_odd.mpr hv_odd) (h ▸ ha_ev)
    have hvb : v ≠ b := fun h => (Nat.not_even_iff_odd.mpr hv_odd) (h ▸ hb_ev)
    have hvc : v ≠ c := fun h => (Nat.not_even_iff_odd.mpr hv_odd) (h ▸ hc_ev)
    rw [hL₂_o v hva hvb]
    by_cases hvz : v = z
    · subst hvz; exact hL₁_z
    · rw [hL₁_o v hvc hvz, hL₀_ec v]
      exact hclean_H.2.1 v (by rwa [hout v hva hvb hvc hvz])
  · intro v hv_ev
    have hvz : v ≠ z := fun h => (Nat.not_even_iff_odd.mpr hz_odd) (h ▸ hv_ev)
    by_cases hva : v = a
    · subst v; right; rw [hL₂_a, hL₁_o a hac_ne hza.symm, hL₀_ec a, hclean_H.2.1 a ha_odd_H]
    · by_cases hvb : v = b
      · subst v; left
        rw [hL₁_o b hbc_ne hzb.symm, hL₀_ec b, hclean_H.2.1 b hb_odd_H] at hL₂_b; omega
      · by_cases hvc : v = c
        · subst v; right; rw [hL₂_o c hac_ne.symm hbc_ne.symm, hL₁_c]
        · rw [hL₂_o v hva hvb, hL₁_o v hvc hvz, hL₀_ec v]
          exact hclean_H.2.2 v (by rwa [hout v hva hvb hvc hvz])

/-- **ALL-`Δ` Even-Order Single Triangle + Arbitrary Independent Set (`clean_even_K3_plus_indep`):**
For EVERY connected even-order graph `G` (ALL `Δ`!) whose even-degree subgraph `evenSubgraph G`
is a single triangle `{a, b, c}` plus an arbitrary independent set `I`, `G` admits a clean pure
path decomposition of size `≤ Fintype.card V / 2`! -/
theorem clean_even_K3_plus_indep {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (heven : Even (Fintype.card V))
    {a b c : V}
    (ha_ev : Even (G.degree a)) (hb_ev : Even (G.degree b)) (hc_ev : Even (G.degree c))
    (hab_ne : a ≠ b) (hac_ne : a ≠ c) (hbc_ne : b ≠ c)
    (h_ab : G.Adj a b) (h_bc : G.Adj b c) (h_ca : G.Adj c a)
    (honly : ∀ u v : V, G.Adj u v → Even (G.degree u) → Even (G.degree v) →
      (u = a ∨ u = b ∨ u = c) ∧ (v = a ∨ v = b ∨ v = c))
    (hexit : ∃ u : V, (u = a ∨ u = b ∨ u = c) ∧ ∃ z : V, Odd (G.degree z) ∧ G.Adj u z) :
    ∃ L : List (PathPiece G), IsCleanDecomp G L ∧ L.length ≤ Fintype.card V / 2 := by
  classical
  -- Helper that handles the symmetric case where `c` has an odd neighbor `z`!
  have hrun : ∀ (x y w z : V),
      Even (G.degree x) → Even (G.degree y) → Even (G.degree w) → Odd (G.degree z) →
      x ≠ y → x ≠ w → y ≠ w → G.Adj x y → G.Adj w z →
      (∀ u v : V, G.Adj u v → Even (G.degree u) → Even (G.degree v) →
        (u = x ∨ u = y ∨ u = w) ∧ (v = x ∨ v = y ∨ v = w)) →
      ∃ L : List (PathPiece G), IsCleanDecomp G L ∧ L.length ≤ Fintype.card V / 2 := by
    intro x y w z hx_ev hy_ev hw_ev hz_odd hxy hxw hyw h_xy h_wz hall
    have hzx : z ≠ x := fun h => (Nat.not_even_iff_odd.mpr hz_odd) (h ▸ hx_ev)
    have hzy : z ≠ y := fun h => (Nat.not_even_iff_odd.mpr hz_odd) (h ▸ hy_ev)
    have hzw : z ≠ w := fun h => (Nat.not_even_iff_odd.mpr hz_odd) (h ▸ hw_ev)
    let M : List (V × V) := [(x, y), (w, z)]
    have hM : IsDisjMatching G M := by
      refine ⟨?_, ?_⟩
      · intro q hq; simp only [M, List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl; exact h_xy; exact h_wz
      · intro i j hi hj hij
        simp only [M, List.length_cons, List.length_nil] at hi hj
        interval_cases i <;> interval_cases j
        · exact absurd rfl hij
        · exact ⟨hxw, hzx.symm, hyw, hzy.symm⟩
        · exact ⟨hxw.symm, hyw.symm, hzx, hzy⟩
        · exact absurd rfl hij
    let H := delEdges G (matchingEdgeSet M)
    obtain ⟨hdeg_in, hdeg_out⟩ := degree_delEdges_matching G M hM
    have hdx : H.degree x + 1 = G.degree x := (hdeg_in (x, y) (by simp [M])).1
    have hdy : H.degree y + 1 = G.degree y := (hdeg_in (x, y) (by simp [M])).2
    have hdw : H.degree w + 1 = G.degree w := (hdeg_in (w, z) (by simp [M])).1
    have hdz : H.degree z + 1 = G.degree z := (hdeg_in (w, z) (by simp [M])).2
    have hx_odd_H : Odd (H.degree x) := by
      have hp := deg_pos_of_adj_gen h_xy; rcases hx_ev with ⟨r, hr⟩; exact ⟨r - 1, by omega⟩
    have hy_odd_H : Odd (H.degree y) := by
      have hp := deg_pos_of_adj_gen h_xy.symm; rcases hy_ev with ⟨r, hr⟩; exact ⟨r - 1, by omega⟩
    have hw_odd_H : Odd (H.degree w) := by
      have hp := deg_pos_of_adj_gen h_wz; rcases hw_ev with ⟨r, hr⟩; exact ⟨r - 1, by omega⟩
    have hz_ev_H : Even (H.degree z) := by
      have hp := deg_pos_of_adj_gen h_wz.symm; rcases hz_odd with ⟨r, hr⟩; exact ⟨r, by omega⟩
    have hout : ∀ v : V, v ≠ x → v ≠ y → v ≠ w → v ≠ z → H.degree v = G.degree v := by
      intro v hvx hvy hvw hvz
      exact hdeg_out v (fun q hq => by
        simp only [M, List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl; exact ⟨hvx, hvy⟩; exact ⟨hvw, hvz⟩)
    -- Every edge of `H[V_E]` is incident to `z`!
    have hstar_H : ∀ u v : V, H.Adj u v → Even (H.degree u) → Even (H.degree v) → u = z ∨ v = z := by
      intro u v huv hu_ev hv_ev
      by_cases huz : u = z; · exact Or.inl huz
      by_cases hvz : v = z; · exact Or.inr hvz
      have hux : u ≠ x := fun h => (Nat.not_even_iff_odd.mpr hx_odd_H) (h ▸ hu_ev)
      have huy : u ≠ y := fun h => (Nat.not_even_iff_odd.mpr hy_odd_H) (h ▸ hu_ev)
      have huw : u ≠ w := fun h => (Nat.not_even_iff_odd.mpr hw_odd_H) (h ▸ hu_ev)
      have hvx : v ≠ x := fun h => (Nat.not_even_iff_odd.mpr hx_odd_H) (h ▸ hv_ev)
      have hvy : v ≠ y := fun h => (Nat.not_even_iff_odd.mpr hy_odd_H) (h ▸ hv_ev)
      have hvw : v ≠ w := fun h => (Nat.not_even_iff_odd.mpr hw_odd_H) (h ▸ hv_ev)
      have hu_G : Even (G.degree u) := by rwa [← hout u hux huy huw huz]
      have hv_G : Even (G.degree v) := by rwa [← hout v hvx hvy hvw hvz]
      have htri := (hall u v huv.1 hu_G hv_G).1
      rcases htri with rfl | rfl | rfl
      · exact (hux rfl).elim
      · exact (huy rfl).elim
      · exact (huw rfl).elim
    have hH_two : HasCleanAtTwo H z :=
      clean_star_plus_indep_choose_two H heven hz_ev_H hstar_H
    exact clean_absorb_isolated_triangle_via_odd G hx_ev hy_ev hw_ev hz_odd hxy hxw hyw h_xy h_wz
      (fun u hxu hu_ev => by
        rcases (hall x u hxu hx_ev hu_ev).2 with rfl | rfl | rfl
        · exact (hxu.ne rfl).elim
        · exact Or.inl rfl
        · exact Or.inr rfl)
      (fun u hwu hu_ev => by
        rcases (hall w u hwu hw_ev hu_ev).2 with rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact (hwu.ne rfl).elim)
      hH_two
  rcases hexit with ⟨u, hu | hu | hu, z, hz_odd, huz⟩
  · subst u
    exact hrun b c a z hb_ev hc_ev ha_ev hz_odd hbc_ne hab_ne.symm hac_ne.symm h_bc huz
      (fun p q hpq hp hq => by have h := honly p q hpq hp hq; tauto)
  · subst u
    exact hrun a c b z ha_ev hc_ev hb_ev hz_odd hac_ne hab_ne hbc_ne.symm h_ca.symm huz
      (fun p q hpq hp hq => by have h := honly p q hpq hp hq; tauto)
  · subst u
    exact hrun a b c z ha_ev hb_ev hc_ev hz_odd hab_ne hac_ne hbc_ne h_ab huz honly

/-- **ALL-`Δ` Even-Order Single Triangle + Arbitrary `IsDiamondDeg2Reducible` Theorem
(`clean_even_K3_plus_diamondDeg2Reducible`):**
For EVERY even-order graph `G` (ALL `Δ`!) whose `G[V_E]` consists of an isolated triangle
`{a, b, c}` (having at least one odd neighbor in `G` — automatic when `G` is connected and
`Fintype.card V > 3`!) PLUS an arbitrary `IsDiamondDeg2Reducible` subgraph on `V_E \ {a, b, c}`
(covering arbitrary forests, arbitrary triangle-free cacti, AND arbitrary `K₄ - e` diamonds!),
`G` admits a **clean** pure path decomposition of size `≤ Fintype.card V / 2`! -/
theorem clean_even_K3_plus_diamondDeg2Reducible {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (heven : Even (Fintype.card V))
    {a b c : V}
    (ha_ev : Even (G.degree a)) (hb_ev : Even (G.degree b)) (hc_ev : Even (G.degree c))
    (hab_ne : a ≠ b) (hac_ne : a ≠ c) (hbc_ne : b ≠ c)
    (h_ab : G.Adj a b) (h_bc : G.Adj b c) (h_ca : G.Adj c a)
    (hiso : ∀ u ∈ ({a, b, c} : Finset V), ∀ v : V, G.Adj u v → Even (G.degree v) →
      v ∈ ({a, b, c} : Finset V))
    (hexit : ∃ u : V, (u = a ∨ u = b ∨ u = c) ∧ ∃ z : V, Odd (G.degree z) ∧ G.Adj u z)
    (hred_rest : ∀ S : Finset V,
      S ⊆ (C1OrderedEvenMatching.evenVerts G) \ {a, b, c} →
      (∃ u ∈ S, ∃ v ∈ S, G.Adj u v) →
      (∃ x ∈ S, ∃ y ∈ S, G.Adj x y ∧ ∀ z ∈ S, G.Adj x z → z = y) ∨
      (∃ x₁ ∈ S, ∃ x₂ ∈ S, ∃ u ∈ S, ∃ w ∈ S,
        G.Adj x₁ x₂ ∧ G.Adj x₁ u ∧ G.Adj x₂ w ∧
        u ≠ x₂ ∧ w ≠ x₁ ∧ u ≠ w ∧
        (∀ z ∈ S, G.Adj x₁ z → z = x₂ ∨ z = u) ∧
        (∀ z ∈ S, G.Adj x₂ z → z = x₁ ∨ z = w)) ∨
      (∃ x ∈ S, ∃ y ∈ S, ∃ w ∈ S, ∃ q ∈ S,
        x ≠ y ∧ x ≠ w ∧ x ≠ q ∧ y ≠ w ∧ y ≠ q ∧ w ≠ q ∧
        G.Adj y x ∧ G.Adj q w ∧ ¬G.Adj q x ∧
        (∀ z ∈ S, G.Adj y z → z = x ∨ z = w ∨ z = q) ∧
        (∀ z ∈ S, G.Adj q z → z = y ∨ z = w))) :
    ∃ L : List (PathPiece G), IsCleanDecomp G L ∧ L.length ≤ Fintype.card V / 2 := by
  classical
  -- Strong induction on the number of edges of `G` (peeling leaves, adj-deg2, diamonds in `V_E \ {a,b,c}`)!
  suffices ∀ (m : ℕ) (G : SimpleGraph V) [DecidableRel G.Adj],
      G.edgeFinset.card = m →
      Even (G.degree a) → Even (G.degree b) → Even (G.degree c) →
      G.Adj a b → G.Adj b c → G.Adj c a →
      (∀ u ∈ ({a, b, c} : Finset V), ∀ v : V, G.Adj u v → Even (G.degree v) → v ∈ ({a, b, c} : Finset V)) →
      (∃ u : V, (u = a ∨ u = b ∨ u = c) ∧ ∃ z : V, Odd (G.degree z) ∧ G.Adj u z) →
      (∀ S : Finset V, S ⊆ (C1OrderedEvenMatching.evenVerts G) \ {a, b, c} →
        (∃ u ∈ S, ∃ v ∈ S, G.Adj u v) →
        (∃ x ∈ S, ∃ y ∈ S, G.Adj x y ∧ ∀ z ∈ S, G.Adj x z → z = y) ∨
        (∃ x₁ ∈ S, ∃ x₂ ∈ S, ∃ u ∈ S, ∃ w ∈ S,
          G.Adj x₁ x₂ ∧ G.Adj x₁ u ∧ G.Adj x₂ w ∧
          u ≠ x₂ ∧ w ≠ x₁ ∧ u ≠ w ∧
          (∀ z ∈ S, G.Adj x₁ z → z = x₂ ∨ z = u) ∧
          (∀ z ∈ S, G.Adj x₂ z → z = x₁ ∨ z = w)) ∨
        (∃ x ∈ S, ∃ y ∈ S, ∃ w ∈ S, ∃ q ∈ S,
          x ≠ y ∧ x ≠ w ∧ x ≠ q ∧ y ≠ w ∧ y ≠ q ∧ w ≠ q ∧
          G.Adj y x ∧ G.Adj q w ∧ ¬G.Adj q x ∧
          (∀ z ∈ S, G.Adj y z → z = x ∨ z = w ∨ z = q) ∧
          (∀ z ∈ S, G.Adj q z → z = y ∨ z = w))) →
      ∃ L : List (PathPiece G), IsCleanDecomp G L ∧ L.length ≤ Fintype.card V / 2 from
    this G.edgeFinset.card G rfl ha_ev hb_ev hc_ev h_ab h_bc h_ca hiso hexit hred_rest
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro G _ hm ha_ev hb_ev hc_ev h_ab h_bc h_ca hiso hexit hred_rest
    let R : Finset V := (C1OrderedEvenMatching.evenVerts G) \ {a, b, c}
    by_cases hR_edge : ∃ u ∈ R, ∃ v ∈ R, G.Adj u v
    · -- Peel a leaf, adj-deg2 pair, or diamond strictly inside `R` (never touching `{a, b, c}` or `z`)!
      have hR_notT : ∀ v ∈ R, v ≠ a ∧ v ≠ b ∧ v ≠ c := by
        intro v hv
        have hnot := (Finset.mem_sdiff.mp hv).2
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
        exact hnot
      have hR_ev : ∀ v ∈ R, Even (G.degree v) := fun v hv =>
        (Finset.mem_filter.mp (Finset.mem_sdiff.mp hv).1).2
      have hR_closed : ∀ v ∈ R, ∀ w : V, G.Adj v w → Even (G.degree w) → w ∈ R := by
        intro v hvR w hvw hw_ev
        refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ w, hw_ev⟩, ?_⟩
        intro hwT
        have hvT := hiso w hwT v hvw.symm (hR_ev v hvR)
        exact (Finset.mem_sdiff.mp hvR).2 hvT
      -- Reusable helper: deleting a disjoint matching `M` whose endpoints ALL lie in `R` preserves
      -- all hypotheses and strictly decreases `edgeFinset.card`!
      have hstep_matching : ∀ (M : List (V × V)) (hM : IsDisjMatching G M),
          M ≠ [] → (∀ q ∈ M, q.1 ∈ R ∧ q.2 ∈ R) →
          ∃ L' : List (PathPiece (delEdges G (matchingEdgeSet M))),
            IsCleanDecomp (delEdges G (matchingEdgeSet M)) L' ∧ L'.length ≤ Fintype.card V / 2 := by
        intro M hM hM_ne hM_R
        let H' := delEdges G (matchingEdgeSet M)
        have hH'_le : H' ≤ G := delEdges_le G (matchingEdgeSet M)
        obtain ⟨q₀, hq₀_in⟩ : ∃ q₀, q₀ ∈ M := List.exists_mem_of_ne_nil M hM_ne
        have hH'_lt : H'.edgeFinset.card < m := by
          rw [← hm]
          exact card_edgeFinset_delEdges_lt G (matchingEdgeSet M) (e := s(q₀.1, q₀.2))
            (hM.1 q₀ hq₀_in) ⟨q₀, hq₀_in, rfl⟩
        obtain ⟨hdeg_in, hdeg_out⟩ := degree_delEdges_matching G M hM
        have hnot_in_M : ∀ v : V, v ∉ R → ∀ q ∈ M, v ≠ q.1 ∧ v ≠ q.2 := by
          intro v hv q hq
          exact ⟨fun h => hv (h ▸ (hM_R q hq).1), fun h => hv (h ▸ (hM_R q hq).2)⟩
        have ha_notR : a ∉ R := fun h => (hR_notT a h).1 rfl
        have hb_notR : b ∉ R := fun h => (hR_notT b h).2.1 rfl
        have hc_notR : c ∉ R := fun h => (hR_notT c h).2.2 rfl
        have ha_deg : H'.degree a = G.degree a := hdeg_out a (hnot_in_M a ha_notR)
        have hb_deg : H'.degree b = G.degree b := hdeg_out b (hnot_in_M b hb_notR)
        have hc_deg : H'.degree c = G.degree c := hdeg_out c (hnot_in_M c hc_notR)
        have hH'_ab : H'.Adj a b := by
          refine ⟨h_ab, ?_⟩
          rintro ⟨q, hq, heq⟩; rw [Sym2.eq_iff] at heq
          rcases heq with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact (hR_notT q.1 (hM_R q hq).1).1 h1.symm
          · exact (hR_notT q.2 (hM_R q hq).2).1 h1.symm
        have hH'_bc : H'.Adj b c := by
          refine ⟨h_bc, ?_⟩
          rintro ⟨q, hq, heq⟩; rw [Sym2.eq_iff] at heq
          rcases heq with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact (hR_notT q.1 (hM_R q hq).1).2.1 h1.symm
          · exact (hR_notT q.2 (hM_R q hq).2).2.1 h1.symm
        have hH'_ca : H'.Adj c a := by
          refine ⟨h_ca, ?_⟩
          rintro ⟨q, hq, heq⟩; rw [Sym2.eq_iff] at heq
          rcases heq with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact (hR_notT q.1 (hM_R q hq).1).2.2 h1.symm
          · exact (hR_notT q.2 (hM_R q hq).2).2.2 h1.symm
        have hodd_M : ∀ q ∈ M, Odd (H'.degree q.1) ∧ Odd (H'.degree q.2) := by
          intro q hq
          have hd := hdeg_in q hq
          change H'.degree q.1 + 1 = G.degree q.1 ∧ H'.degree q.2 + 1 = G.degree q.2 at hd
          have hp1 := deg_pos_of_adj_gen (hM.1 q hq)
          have hp2 := deg_pos_of_adj_gen (hM.1 q hq).symm
          rcases hR_ev q.1 (hM_R q hq).1 with ⟨r1, hr1⟩
          rcases hR_ev q.2 (hM_R q hq).2 with ⟨r2, hr2⟩
          exact ⟨⟨r1 - 1, by omega⟩, ⟨r2 - 1, by omega⟩⟩
        have hH'_ev_sub : ∀ v : V, Even (H'.degree v) → Even (G.degree v) ∧ ∀ q ∈ M, v ≠ q.1 ∧ v ≠ q.2 := by
          intro v hv_ev
          have hout_v : ∀ q ∈ M, v ≠ q.1 ∧ v ≠ q.2 := by
            intro q hq
            exact ⟨fun h => (Nat.not_even_iff_odd.mpr (hodd_M q hq).1) (h ▸ hv_ev),
                   fun h => (Nat.not_even_iff_odd.mpr (hodd_M q hq).2) (h ▸ hv_ev)⟩
          exact ⟨by rwa [← hdeg_out v hout_v], hout_v⟩
        have hH'_iso : ∀ u ∈ ({a, b, c} : Finset V), ∀ v : V,
            H'.Adj u v → Even (H'.degree v) → v ∈ ({a, b, c} : Finset V) := fun u hu v huv hv_ev =>
          hiso u hu v huv.1 (hH'_ev_sub v hv_ev).1
        have hH'_exit : ∃ u : V, (u = a ∨ u = b ∨ u = c) ∧ ∃ z : V, Odd (H'.degree z) ∧ H'.Adj u z := by
          rcases hexit with ⟨u, hu, z, hz_odd, huz⟩
          have hz_notR : z ∉ R := fun h => (Nat.not_even_iff_odd.mpr hz_odd) (hR_ev z h)
          have hdeg_z : H'.degree z = G.degree z := hdeg_out z (hnot_in_M z hz_notR)
          have hu_notR : u ∉ R := by rcases hu with rfl | rfl | rfl; exact ha_notR; exact hb_notR; exact hc_notR
          have huz_H' : H'.Adj u z := by
            refine ⟨huz, ?_⟩
            rintro ⟨q, hq, heq⟩; rw [Sym2.eq_iff] at heq
            rcases heq with ⟨h1, _⟩ | ⟨h1, _⟩
            · exact hu_notR (h1 ▸ (hM_R q hq).1)
            · exact hu_notR (h1 ▸ (hM_R q hq).2)
          exact ⟨u, hu, z, hdeg_z ▸ hz_odd, huz_H'⟩
        have hH'_ev_R : (C1OrderedEvenMatching.evenVerts H') \ {a, b, c} ⊆ R := by
          intro v hv
          have hv_ev := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hv).1).2
          exact Finset.mem_sdiff.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ v, (hH'_ev_sub v hv_ev).1⟩,
             (Finset.mem_sdiff.mp hv).2⟩
        have hS_adj_iff : ∀ (S : Finset V), S ⊆ (C1OrderedEvenMatching.evenVerts H') \ {a, b, c} →
            ∀ u ∈ S, ∀ v ∈ S, H'.Adj u v ↔ G.Adj u v := by
          intro S hS u hu v hv
          constructor
          · exact fun h => h.1
          · intro huv
            refine ⟨huv, ?_⟩
            have hu_out := (hH'_ev_sub u (Finset.mem_filter.mp (Finset.mem_sdiff.mp (hS hu)).1).2).2
            rintro ⟨q, hq, heq⟩; rw [Sym2.eq_iff] at heq
            rcases heq with ⟨h1, _⟩ | ⟨h1, _⟩
            · exact (hu_out q hq).1 h1
            · exact (hu_out q hq).2 h1
        exact ih H'.edgeFinset.card hH'_lt H' rfl (ha_deg ▸ ha_ev) (hb_deg ▸ hb_ev) (hc_deg ▸ hc_ev)
          hH'_ab hH'_bc hH'_ca hH'_iso hH'_exit (fun S hS hSe => by
            have hSR : S ⊆ R := Finset.Subset.trans hS hH'_ev_R
            have hGe : ∃ u ∈ S, ∃ v ∈ S, G.Adj u v := by
              rcases hSe with ⟨u, hu, v, hv, huv⟩; exact ⟨u, hu, v, hv, huv.1⟩
            rcases hred_rest S hSR hGe with h1 | h2 | h3
            · left
              rcases h1 with ⟨x, hx, y, hy, hxy, huniq⟩
              exact ⟨x, hx, y, hy, (hS_adj_iff S hS x hx y hy).mpr hxy,
                fun z hz hxz => huniq z hz hxz.1⟩
            · right; left
              rcases h2 with ⟨x₁, hx₁, x₂, hx₂, u, hu, w, hw, h12, h1u, h2w, hux₂, hwx₁, huw, hd1, hd2⟩
              exact ⟨x₁, hx₁, x₂, hx₂, u, hu, w, hw,
                (hS_adj_iff S hS x₁ hx₁ x₂ hx₂).mpr h12,
                (hS_adj_iff S hS x₁ hx₁ u hu).mpr h1u,
                (hS_adj_iff S hS x₂ hx₂ w hw).mpr h2w,
                hux₂, hwx₁, huw,
                fun z hz hxz => hd1 z hz hxz.1, fun z hz hxz => hd2 z hz hxz.1⟩
            · right; right
              rcases h3 with ⟨x, hx, y, hy, w, hw, q, hq, hxy, hxw, hxq, hyw, hyq, hwq,
                h_yx, h_qw, hnot_qx, hdy, hdq⟩
              exact ⟨x, hx, y, hy, w, hw, q, hq, hxy, hxw, hxq, hyw, hyq, hwq,
                (hS_adj_iff S hS y hy x hx).mpr h_yx,
                (hS_adj_iff S hS q hq w hw).mpr h_qw,
                fun h => hnot_qx h.1,
                fun z hz hyz => hdy z hz hyz.1, fun z hz hqz => hdq z hz hqz.1⟩)
      -- Now dispatch on the 3 reduction cases of `hred_rest R`!
      rcases hred_rest R (Finset.Subset.refl R) hR_edge with hleaf | hdeg2 | hdiam
      · rcases hleaf with ⟨x, hxR, y, hyR, hxy, huniq⟩
        let M : List (V × V) := [(x, y)]
        have hM : IsDisjMatching G M := by
          refine ⟨fun q hq => by simp [M] at hq; rw [hq]; exact hxy, ?_⟩
          intro i j hi hj hij; simp [M] at hi hj; omega
        obtain ⟨L', hclean', hlen'⟩ := hstep_matching M hM (by simp [M])
          (fun q hq => by simp [M] at hq; rw [hq]; exact ⟨hxR, hyR⟩)
        obtain ⟨L, hclean, hlen⟩ := clean_absorb_ordered_even_matching G M hM
          (fun q hq => by simp [M] at hq; rw [hq]; exact ⟨hR_ev x hxR, hR_ev y hyR⟩)
          (fun q hq w hqw hw_ev => by
            simp only [M, List.mem_cons, List.not_mem_nil, or_false] at hq
            subst hq
            have hwR := hR_closed x hxR w hqw hw_ev
            exact ⟨(x, y), by simp [M], Or.inr (huniq w hwR hqw)⟩)
          (fun j i hj hi hlt => by simp [M] at hj hi; omega)
          hclean'
        exact ⟨L, hclean, by omega⟩
      · rcases hdeg2 with ⟨x₁, hx₁R, x₂, hx₂R, u, huR, w, hwR, h12, h1u, h2w, hux₂, hwx₁, huw, hd1, hd2⟩
        let M : List (V × V) := [(x₁, u), (x₂, w)]
        have hM : IsDisjMatching G M := by
          refine ⟨?_, ?_⟩
          · intro q hq; simp only [M, List.mem_cons, List.not_mem_nil, or_false] at hq
            rcases hq with rfl | rfl; exact h1u; exact h2w
          · intro i j hi hj hij
            simp only [M, List.length_cons, List.length_nil] at hi hj
            interval_cases i <;> interval_cases j
            · exact absurd rfl hij
            · exact ⟨h12.ne, hwx₁.symm, hux₂, huw⟩
            · exact ⟨h12.ne.symm, hux₂.symm, hwx₁, huw.symm⟩
            · exact absurd rfl hij
        obtain ⟨L', hclean', hlen'⟩ := hstep_matching M hM (by simp [M])
          (fun q hq => by
            simp only [M, List.mem_cons, List.not_mem_nil, or_false] at hq
            rcases hq with rfl | rfl; exact ⟨hx₁R, huR⟩; exact ⟨hx₂R, hwR⟩)
        obtain ⟨L, hclean, hlen⟩ := clean_absorb_adj_deg2_in_even G
          (hR_ev x₁ hx₁R) (hR_ev x₂ hx₂R) (hR_ev u huR) (hR_ev w hwR)
          h12 h1u h2w hux₂ hwx₁ huw
          (fun z h1z hz_ev => hd1 z (hR_closed x₁ hx₁R z h1z hz_ev) h1z)
          (fun z h2z hz_ev => hd2 z (hR_closed x₂ hx₂R z h2z hz_ev) h2z)
          hclean'
        exact ⟨L, hclean, by omega⟩
      · rcases hdiam with ⟨x, hxR, y, hyR, w, hwR, q, hqR, hxy, hxw, hxq, hyw, hyq, hwq,
          h_yx, h_qw, hnot_qx, hdy, hdq⟩
        let M : List (V × V) := [(y, x), (q, w)]
        have hM : IsDisjMatching G M := by
          refine ⟨?_, ?_⟩
          · intro r hr; simp only [M, List.mem_cons, List.not_mem_nil, or_false] at hr
            rcases hr with rfl | rfl; exact h_yx; exact h_qw
          · intro i j hi hj hij
            simp only [M, List.length_cons, List.length_nil] at hi hj
            interval_cases i <;> interval_cases j
            · exact absurd rfl hij
            · exact ⟨hyq, hyw, hxq, hxw⟩
            · exact ⟨hyq.symm, hxq.symm, hyw.symm, hxw.symm⟩
            · exact absurd rfl hij
        obtain ⟨L', hclean', hlen'⟩ := hstep_matching M hM (by simp [M])
          (fun r hr => by
            simp only [M, List.mem_cons, List.not_mem_nil, or_false] at hr
            rcases hr with rfl | rfl; exact ⟨hyR, hxR⟩; exact ⟨hqR, hwR⟩)
        obtain ⟨L, hclean, hlen⟩ := clean_absorb_diamond_in_even G
          (hR_ev x hxR) (hR_ev y hyR) (hR_ev w hwR) (hR_ev q hqR)
          hxy hxw hxq hyw hyq hwq h_yx h_qw hnot_qx
          (fun z hyz hz_ev => hdy z (hR_closed y hyR z hyz hz_ev) hyz)
          (fun z hqz hz_ev => hdq z (hR_closed q hqR z hqz hz_ev) hqz)
          hclean'
        exact ⟨L, hclean, by omega⟩
    · -- Base case: `R` is an independent set -> `clean_even_K3_plus_indep`!
      push Not at hR_edge
      refine clean_even_K3_plus_indep G heven ha_ev hb_ev hc_ev hab_ne hac_ne hbc_ne
        h_ab h_bc h_ca ?_ hexit
      intro u v huv hu_ev hv_ev
      by_cases huT : u ∈ ({a, b, c} : Finset V)
      · have hvT := hiso u huT v huv hv_ev
        simp only [Finset.mem_insert, Finset.mem_singleton] at huT hvT
        exact ⟨huT, hvT⟩
      · have huR : u ∈ R := Finset.mem_sdiff.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu_ev⟩, huT⟩
        by_cases hvT : v ∈ ({a, b, c} : Finset V)
        · exact (huT (hiso v hvT u huv.symm hu_ev)).elim
        · have hvR : v ∈ R := Finset.mem_sdiff.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv_ev⟩, hvT⟩
          exact (hR_edge u huR v hvR huv).elim

/-- **ALL-`Δ`, ALL-`n` Single-Triangle + Arbitrary Triangle-Free Cactus Theorem
(`erdos_583_of_K3_plus_triFreeCactus`):**
For EVERY connected finite simple graph `G` (ARBITRARY `Δ`, BOTH even AND odd order!) whose
`G[V_E]` consists of an isolated triangle `{a, b, c}` plus an arbitrary triangle-free cactus
on `V_E \ {a, b, c}`, `G` decomposes into at most `⌈(Fintype.card V : ℚ) / 2⌉₊` edge-disjoint
paths! -/
theorem erdos_583_of_K3_plus_triFreeCactus {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hconn : G.Connected)
    {a b c : V}
    (ha_ev : Even (G.degree a)) (hb_ev : Even (G.degree b)) (hc_ev : Even (G.degree c))
    (hab_ne : a ≠ b) (hac_ne : a ≠ c) (hbc_ne : b ≠ c)
    (h_ab : G.Adj a b) (h_bc : G.Adj b c) (h_ca : G.Adj c a)
    (hiso : ∀ u ∈ ({a, b, c} : Finset V), ∀ v : V, G.Adj u v → Even (G.degree v) →
      v ∈ ({a, b, c} : Finset V))
    (hcac_rest : IsCactus
      (SimpleGraph.fromRel (fun x y : V =>
        (evenSubgraph G).Adj x y ∧ x ≠ a ∧ x ≠ b ∧ x ≠ c ∧ y ≠ a ∧ y ≠ b ∧ y ≠ c)))
    (htf_rest : IsTriangleFree
      (SimpleGraph.fromRel (fun x y : V =>
        (evenSubgraph G).Adj x y ∧ x ≠ a ∧ x ≠ b ∧ x ≠ c ∧ y ≠ a ∧ y ≠ b ∧ y ≠ c))) :
    ∃ D : Finset G.Subgraph,
      (∀ H ∈ D, Erdos583.IsPathSubgraph H) ∧
      IsDecomposition G D ∧
      D.card ≤ ⌈(Fintype.card V : ℚ) / 2⌉₊ := by
  classical
  let Frest := SimpleGraph.fromRel (fun x y : V =>
    (evenSubgraph G).Adj x y ∧ x ≠ a ∧ x ≠ b ∧ x ≠ c ∧ y ≠ a ∧ y ≠ b ∧ y ≠ c)
  have hFrest_adj : ∀ x y : V, Frest.Adj x y ↔
      (evenSubgraph G).Adj x y ∧ x ≠ a ∧ x ≠ b ∧ x ≠ c ∧ y ≠ a ∧ y ≠ b ∧ y ≠ c := by
    intro x y
    simp only [Frest, SimpleGraph.fromRel_adj]
    constructor
    · rintro ⟨_, h | h⟩
      · exact h
      · exact ⟨h.1.symm, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2, h.2.1, h.2.2.1, h.2.2.2.1⟩
    · intro h
      exact ⟨h.1.ne, Or.inl h⟩
  rcases Nat.even_or_odd (Fintype.card V) with heven | hodd
  · -- Even `n`: find an odd neighbor of `{a, b, c}`, transfer `IsDeg2Reducible` from `Frest`,
    -- and apply `clean_even_K3_plus_diamondDeg2Reducible`!
    have hnot_all_T : ∃ q : V, q ∉ ({a, b, c} : Finset V) := by
      by_contra hall; push Not at hall
      have hsub : (Finset.univ : Finset V) ⊆ {a, b, c} := fun v _ => hall v
      have hcard := Finset.card_le_card hsub
      have hcard3 : ({a, b, c} : Finset V).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [hab_ne, hac_ne]), Finset.card_pair hbc_ne]
      rw [Finset.card_univ, hcard3] at hcard
      have hge3 : 3 ≤ Fintype.card V := by
        have : ({a, b, c} : Finset V).card ≤ Fintype.card V := Finset.card_le_univ _
        omega
      rcases heven with ⟨k, hk⟩; omega
    rcases hnot_all_T with ⟨q, hq_notT⟩
    obtain ⟨walk⟩ := hconn a q
    have hexit_raw : ∃ u ∈ ({a, b, c} : Finset V), ∃ z : V, z ∉ ({a, b, c} : Finset V) ∧ G.Adj u z := by
      have hwalk_exit : ∀ {s t : V} (p : G.Walk s t),
          s ∈ ({a, b, c} : Finset V) → t ∉ ({a, b, c} : Finset V) →
          ∃ u ∈ ({a, b, c} : Finset V), ∃ z : V, z ∉ ({a, b, c} : Finset V) ∧ G.Adj u z := by
        intro s t p
        induction p with
        | nil => intro hs ht; exact (ht hs).elim
        | @cons u₁ u₂ _ h12 r ih =>
          intro hu₁ ht
          by_cases hu₂ : u₂ ∈ ({a, b, c} : Finset V)
          · exact ih hu₂ ht
          · exact ⟨u₁, hu₁, u₂, hu₂, h12⟩
      exact hwalk_exit walk (by simp) hq_notT
    rcases hexit_raw with ⟨u, huT, z, hz_notT, huz⟩
    have hz_odd : Odd (G.degree z) := by
      rw [← Nat.not_even_iff_odd]; intro hz_ev
      exact hz_notT (hiso u huT z huz hz_ev)
    have hexit : ∃ u : V, (u = a ∨ u = b ∨ u = c) ∧ ∃ z : V, Odd (G.degree z) ∧ G.Adj u z := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at huT
      exact ⟨u, huT, z, hz_odd, huz⟩
    have hred_rest : IsDeg2Reducible Frest :=
      isDeg2Reducible_of_triangleFreeCactus Frest hcac_rest htf_rest
    obtain ⟨L, hclean, hlen⟩ :=
      clean_even_K3_plus_diamondDeg2Reducible G heven ha_ev hb_ev hc_ev hab_ne hac_ne hbc_ne
        h_ab h_bc h_ca hiso hexit (fun S hS hSe => by
          have hS_notT : ∀ v ∈ S, v ≠ a ∧ v ≠ b ∧ v ≠ c := by
            intro v hv
            have hnot := (Finset.mem_sdiff.mp (hS hv)).2
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
            exact hnot
          have hS_ev : ∀ v ∈ S, Even (G.degree v) := fun v hv =>
            (Finset.mem_filter.mp (Finset.mem_sdiff.mp (hS hv)).1).2
          have hS_adj : ∀ u ∈ S, ∀ v ∈ S, Frest.Adj u v ↔ G.Adj u v := by
            intro u hu v hv
            rw [hFrest_adj]
            constructor
            · exact fun h => h.1.1
            · intro huv
              exact ⟨⟨huv, hS_ev u hu, hS_ev v hv⟩, (hS_notT u hu).1, (hS_notT u hu).2.1,
                (hS_notT u hu).2.2, (hS_notT v hv).1, (hS_notT v hv).2.1, (hS_notT v hv).2.2⟩
          have hSe_F : ∃ u ∈ S, ∃ v ∈ S, Frest.Adj u v := by
            rcases hSe with ⟨u, hu, v, hv, huv⟩
            exact ⟨u, hu, v, hv, (hS_adj u hu v hv).mpr huv⟩
          rcases hred_rest S hSe_F with hleaf | hdeg2
          · left
            rcases hleaf with ⟨x, hx, y, hy, hxy, huniq⟩
            exact ⟨x, hx, y, hy, (hS_adj x hx y hy).mp hxy,
              fun z hz hxz => huniq z hz ((hS_adj x hx z hz).mpr hxz)⟩
          · right; left
            rcases hdeg2 with ⟨x₁, hx₁, x₂, hx₂, u, hu, w, hw, h12, h1u, h2w, hux₂, hwx₁, huw, hd1, hd2⟩
            exact ⟨x₁, hx₁, x₂, hx₂, u, hu, w, hw,
              (hS_adj x₁ hx₁ x₂ hx₂).mp h12, (hS_adj x₁ hx₁ u hu).mp h1u, (hS_adj x₂ hx₂ w hw).mp h2w,
              hux₂, hwx₁, huw,
              fun z hz h1z => hd1 z hz ((hS_adj x₁ hx₁ z hz).mpr h1z),
              fun z hz h2z => hd2 z hz ((hS_adj x₂ hx₂ z hz).mpr h2z)⟩)
    obtain ⟨D, hP, hDec, hCard⟩ := hclean.1.toFinset_decomp
    refine ⟨D, hP, hDec, ?_⟩
    rw [ceil_div_two_eq]
    exact le_trans hCard (le_trans hlen (Nat.div_le_div_right (Nat.le_succ _)))
  · -- Odd `n`: deleting `{a, b}` makes `c` isolated in `evenSubgraph G`, so `F_ab = Frest`!
    let Fab := SimpleGraph.fromRel (fun x y : V =>
      (evenSubgraph G).Adj x y ∧ x ≠ a ∧ x ≠ b ∧ y ≠ a ∧ y ≠ b)
    have hFab_eq : Fab = Frest := by
      ext x y
      rw [hFrest_adj]
      simp only [Fab, SimpleGraph.fromRel_adj]
      have hnot_c : ∀ p q : V, (evenSubgraph G).Adj p q → p ≠ a → p ≠ b → q ≠ a → q ≠ b →
          p ≠ c ∧ q ≠ c := by
        intro p q hpq hpa hpb hqa hqb
        refine ⟨?_, ?_⟩
        · intro hpc
          have hqT := hiso c (by simp) q (hpc ▸ hpq.1) hpq.2.2
          simp only [Finset.mem_insert, Finset.mem_singleton] at hqT
          rcases hqT with h | h | h
          · exact hqa h
          · exact hqb h
          · exact hpq.ne (hpc.trans h.symm)
        · intro hqc
          have hpT := hiso c (by simp) p (hqc ▸ hpq.1.symm) hpq.2.1
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpT
          rcases hpT with h | h | h
          · exact hpa h
          · exact hpb h
          · exact hpq.ne (h.trans hqc.symm)
      constructor
      · rintro ⟨_, h | h⟩
        · obtain ⟨hxc, hyc⟩ := hnot_c x y h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2
          exact ⟨h.1, h.2.1, h.2.2.1, hxc, h.2.2.2.1, h.2.2.2.2, hyc⟩
        · obtain ⟨hyc, hxc⟩ := hnot_c y x h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2
          exact ⟨h.1.symm, h.2.2.2.1, h.2.2.2.2, hxc, h.2.1, h.2.2.1, hyc⟩
      · intro h
        exact ⟨h.1.ne, Or.inl ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1⟩⟩
    have hcac_ab : IsCactus Fab := hFab_eq ▸ hcac_rest
    have htf_ab : IsTriangleFree Fab := hFab_eq ▸ htf_rest
    exact erdos_583_odd_of_two_vertex_triFreeCactus_GE G hconn hodd hab_ne ha_ev hb_ev
      hcac_ab htf_ab

/-! ## 3. ALL-`Δ` Two-Disjoint-Triangles Shortest-Path Absorption -/

/-- **Chordless Path Absorption (`clean_absorb_path_avoiding_zeros`):**
Absorb all edges of ANY chordless simple path `p : G.Walk u v` (`u ≠ v`) in one shot via
`local_absorb_uncovered_edge`, keeping `L.length` constant, raising `endCount u` by `1`,
lowering `endCount v` by `1`, and leaving every other vertex's `endCount` unchanged! -/
theorem clean_absorb_path_avoiding_zeros {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {u v : V} (p : G.Walk u v) (hp : p.IsPath) (hne : u ≠ v)
    (L : List (PathPiece G)) (hL : PairwiseEdgeDisj L)
    (hdisj : Disjoint p.toSubgraph.edgeSet (edgeUnion L))
    (hchord : ∀ x ∈ p.support, ∀ y ∈ p.support, s(x, y) ∉ edgeUnion L)
    (hv_pos : 1 ≤ endCount L v)
    (hint_pos : ∀ x ∈ p.support, x ≠ u → x ≠ v → 1 ≤ endCount L x)
    (hnb : ∀ x ∈ p.support, x ≠ v → ∀ w : V, s(x, w) ∈ edgeUnion L → 1 ≤ endCount L w) :
    ∃ L' : List (PathPiece G),
      L'.length = L.length ∧
      PairwiseEdgeDisj L' ∧
      edgeUnion L' = edgeUnion L ∪ p.toSubgraph.edgeSet ∧
      endCount L' u = endCount L u + 1 ∧
      endCount L' v + 1 = endCount L v ∧
      (∀ w : V, w ≠ u → w ≠ v → endCount L' w = endCount L w) := by
  induction p generalizing L with
  | nil => exact (hne rfl).elim
  | @cons x y v hxy q ih =>
    have hnd := hp.support_nodup
    rw [Walk.support_cons, List.nodup_cons] at hnd
    have hx_not_q : x ∉ q.support := hnd.1
    have hq_path : q.IsPath := Walk.IsPath.mk' hnd.2
    have hxy_not_L : s(x, y) ∉ edgeUnion L :=
      Set.disjoint_left.mp hdisj (by simp)
    have hnb_x : ∀ w : V, s(x, w) ∈ edgeUnion L → 1 ≤ endCount L w :=
      hnb x (by simp) hne
    cases hq_eq : q with
    | nil =>
      -- Single edge `s(x, y)` (`y = v`):
      obtain ⟨L₁, hL₁_len, hL₁_disj, hL₁_u, hL₁_x, hL₁_y, hL₁_o⟩ :=
        local_absorb_uncovered_edge L hL x y hxy hxy_not_L hv_pos hnb_x
      refine ⟨L₁, hL₁_len, hL₁_disj, ?_, hL₁_x, hL₁_y, hL₁_o⟩
      rw [hL₁_u]; ext e; simp [or_comm]
    | @cons _ z _ hyz r =>
      have hyv : y ≠ v := by
        intro h; subst h
        have hqnd := hq_path.support_nodup
        rw [hq_eq, Walk.support_cons, List.nodup_cons] at hqnd
        exact hqnd.1 (Walk.end_mem_support _)
      have hy_pos : 1 ≤ endCount L y :=
        hint_pos y (by simp [hq_eq]) hxy.ne.symm hyv
      obtain ⟨L₁, hL₁_len, hL₁_disj, hL₁_u, hL₁_x, hL₁_y, hL₁_o⟩ :=
        local_absorb_uncovered_edge L hL x y hxy hxy_not_L hy_pos hnb_x
      have hq_disj : Disjoint q.toSubgraph.edgeSet (edgeUnion L₁) := by
        rw [hL₁_u, Set.disjoint_insert_right]
        refine ⟨?_, hdisj.mono_left ?_⟩
        · intro hm
          have hmem : s(x, y) ∈ q.edges := (Walk.mem_edges_toSubgraph q).mp hm
          exact hx_not_q (Walk.fst_mem_support_of_mem_edges q hmem)
        · intro e he
          simp only [Walk.mem_edges_toSubgraph, Walk.edges_cons, List.mem_cons] at he ⊢
          exact Or.inr he
      have hq_chord : ∀ a ∈ q.support, ∀ b ∈ q.support, s(a, b) ∉ edgeUnion L₁ := by
        intro a ha b hb hm
        rw [hL₁_u, Set.mem_insert_iff] at hm
        rcases hm with heq | hmL
        · rw [Sym2.eq_iff] at heq
          rcases heq with ⟨rfl, _⟩ | ⟨_, rfl⟩
          · exact hx_not_q ha
          · exact hx_not_q hb
        · exact hchord a (by simp [ha]) b (by simp [hb]) hmL
      have hv_pos₁ : 1 ≤ endCount L₁ v := by
        rw [hL₁_o v hne.symm hyv.symm]; exact hv_pos
      have hint_pos₁ : ∀ w ∈ q.support, w ≠ y → w ≠ v → 1 ≤ endCount L₁ w := by
        intro w hw hwy hwv
        have hwx : w ≠ x := fun h => hx_not_q (h ▸ hw)
        rw [hL₁_o w hwx hwy]
        exact hint_pos w (by simp [hw]) hwx hwv
      have hnb₁ : ∀ w ∈ q.support, w ≠ v → ∀ t : V, s(w, t) ∈ edgeUnion L₁ → 1 ≤ endCount L₁ t := by
        intro w hw hwv t ht
        rw [hL₁_u, Set.mem_insert_iff] at ht
        rcases ht with heq | htL
        · rw [Sym2.eq_iff] at heq
          rcases heq with ⟨rfl, _⟩ | ⟨_, rfl⟩
          · exact (hx_not_q hw).elim
          · rw [hL₁_x]; omega
        · have hty : t ≠ y := fun h => hchord w (by simp [hw]) y (by simp [hq_eq]) (h ▸ htL)
          by_cases htx : t = x
          · subst htx; rw [hL₁_x]; omega
          · rw [hL₁_o t htx hty]
            exact hnb w (by simp [hw]) hwv t htL
      obtain ⟨L', hL'_len, hL'_disj, hL'_u, hL'_y, hL'_v, hL'_o⟩ :=
        ih hq_path hyv L₁ hL₁_disj hq_disj hq_chord hv_pos₁ hint_pos₁ hnb₁
      refine ⟨L', by rw [hL'_len, hL₁_len], hL'_disj, ?_, ?_, ?_, ?_⟩
      · rw [hL'_u, hL₁_u, hq_eq]
        ext e; simp only [Set.mem_union, Set.mem_insert_iff, Walk.mem_edges_toSubgraph,
          Walk.edges_cons, List.mem_cons]; tauto
      · rw [hL'_o x hxy.ne hne, hL₁_x]
      · rw [hL'_v, hL₁_o v hne.symm hyv.symm]
      · intro w hwx hwv
        by_cases hwy : w = y
        · subst hwy; omega
        · rw [hL'_o w hwy hwv, hL₁_o w hwx hwy]

/-- Existence of a shortest (hence chordless and internally disjoint) walk between two disjoint
nonempty vertex subsets `A, B` of a connected graph `G`. -/
private lemma exists_shortest_walk_between {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (hconn : G.Connected)
    (A B : Finset V) (hdisj : Disjoint A B)
    (hA : A.Nonempty) (hB : B.Nonempty) :
    ∃ (a b : V) (p : G.Walk a b),
      a ∈ A ∧ b ∈ B ∧ p.IsPath ∧ a ≠ b ∧
      (∀ x ∈ p.support, x ∈ A → x = a) ∧
      (∀ x ∈ p.support, x ∈ B → x = b) ∧
      (∀ x ∈ p.support, ∀ y ∈ p.support, G.Adj x y → s(x, y) ∈ p.edges) ∧
      (∀ x ∈ p.support, x ≠ b → ∀ y ∈ B, G.Adj x y → s(x, b) ∈ p.edges) ∧
      (∀ x ∈ p.support, x ≠ a → ∀ y ∈ A, G.Adj x y → s(a, x) ∈ p.edges) := by
  classical
  have hex : ∃ n : ℕ, ∃ a ∈ A, ∃ b ∈ B, ∃ p : G.Walk a b, p.IsPath ∧ p.length = n := by
    rcases hA with ⟨a₀, ha₀⟩; rcases hB with ⟨b₀, hb₀⟩
    obtain ⟨w⟩ := hconn a₀ b₀
    exact ⟨w.bypass.length, a₀, ha₀, b₀, hb₀, w.bypass, w.bypass_isPath, rfl⟩
  let n₀ := Nat.find hex
  obtain ⟨a, haA, b, hbB, p, hp_path, hplen⟩ := Nat.find_spec hex
  have hmin : ∀ (a' b' : V), a' ∈ A → b' ∈ B → ∀ q : G.Walk a' b', p.length ≤ q.length := by
    intro a' b' ha' hb' q
    have h1 : p.length ≤ q.bypass.length := by
      rw [hplen]
      exact Nat.find_min' hex ⟨a', ha', b', hb', q.bypass, q.bypass_isPath, rfl⟩
    exact le_trans h1 (Walk.length_bypass_le_length q)
  have hab : a ≠ b := fun h => Finset.disjoint_left.mp hdisj haA (h ▸ hbB)
  have honly_A : ∀ x ∈ p.support, x ∈ A → x = a := by
    intro x hx hxA
    by_contra hxa
    let q := p.dropUntil x hx
    have hsplit : p.length = (p.takeUntil x hx).length + q.length := by
      have h := congrArg Walk.length (Walk.take_spec p hx)
      rw [Walk.length_append] at h; exact h.symm
    have hpos : 0 < (p.takeUntil x hx).length := by
      cases hEq : p.takeUntil x hx with
      | nil => exact (hxa rfl).elim
      | cons _ _ => simp
    have hge := hmin x b hxA hbB q
    omega
  have honly_B : ∀ x ∈ p.support, x ∈ B → x = b := by
    intro x hx hxB
    by_contra hxb
    let q := p.takeUntil x hx
    have hsplit : p.length = q.length + (p.dropUntil x hx).length := by
      have h := congrArg Walk.length (Walk.take_spec p hx)
      rw [Walk.length_append] at h; exact h.symm
    have hpos : 0 < (p.dropUntil x hx).length := by
      cases hEq : p.dropUntil x hx with
      | nil => exact (hxb rfl).elim
      | cons _ _ => simp
    have hge := hmin a x haA hxB q
    omega
  have hchord : ∀ x ∈ p.support, ∀ y ∈ p.support, G.Adj x y → s(x, y) ∈ p.edges := by
    intro x hx y hy hxy
    by_contra hnot_e
    -- Either `y ∈ (p.dropUntil x hx).support` or `x ∈ (p.dropUntil y hy).support`!
    have hord : y ∈ (p.dropUntil x hx).support ∨ x ∈ (p.dropUntil y hy).support := by
      have hsup : p.support = (p.takeUntil x hx).support ++ (p.dropUntil x hx).support.tail := by
        have h := congrArg Walk.support (Walk.take_spec p hx)
        rw [Walk.support_append] at h; exact h.symm
      rw [hsup, List.mem_append] at hy
      rcases hy with hy1 | hy2
      · right
        have htake_eq := Walk.take_spec (p.takeUntil x hx) hy1
        have h1 : x ∈ (p.takeUntil x hx).support := Walk.end_mem_support _
        -- `x` appears in `(p.takeUntil x hx).dropUntil y hy1`, which is a prefix of `p.dropUntil y hy`!
        have hmem_drop : x ∈ ((p.takeUntil x hx).dropUntil y hy1).support := Walk.end_mem_support _
        have heq_p : p = ((p.takeUntil x hx).takeUntil y hy1).append
            (((p.takeUntil x hx).dropUntil y hy1).append (p.dropUntil x hx)) := by
          rw [Walk.append_assoc, htake_eq, Walk.take_spec p hx]
        have hsub : ((p.takeUntil x hx).dropUntil y hy1).support ⊆ (p.dropUntil y hy).support := by
          intro z hz
          have hz_in_tail : z ∈ (((p.takeUntil x hx).dropUntil y hy1).append (p.dropUntil x hx)).support := by
            rw [Walk.support_append]; exact List.mem_append_left _ hz
          have hlen_pre : ((p.takeUntil x hx).takeUntil y hy1).length = (p.takeUntil y hy).length := by
            have hy_not_pre1 : y ∉ ((p.takeUntil x hx).takeUntil y hy1).support.dropLast := by
              have hnd1 : ((p.takeUntil x hx).takeUntil y hy1).support.Nodup :=
                (Walk.IsPath.takeUntil hp_path hx |>.takeUntil hy1).support_nodup
              have hlast : ((p.takeUntil x hx).takeUntil y hy1).support.getLast (Walk.support_ne_nil _) = y :=
                Walk.getLast_support _
              intro hm
              have hdl := List.dropLast_append_getLast (Walk.support_ne_nil ((p.takeUntil x hx).takeUntil y hy1))
              rw [hlast] at hdl
              rw [← hdl, List.nodup_append] at hnd1
              exact hnd1.2.2 y hm y (by simp) rfl
            have hy_not_pre2 : y ∉ (p.takeUntil y hy).support.dropLast := by
              have hnd2 := (Walk.IsPath.takeUntil hp_path hy).support_nodup
              have hlast : (p.takeUntil y hy).support.getLast (Walk.support_ne_nil _) = y :=
                Walk.getLast_support _
              intro hm
              have hdl := List.dropLast_append_getLast (Walk.support_ne_nil (p.takeUntil y hy))
              rw [hlast] at hdl
              rw [← hdl, List.nodup_append] at hnd2
              exact hnd2.2.2 y hm y (by simp) rfl
            have hidx : ∀ {v' : V} (q₁ : G.Walk a v') (q₂ : G.Walk v' b),
                p = q₁.append q₂ → v' ∉ q₁.support.dropLast →
                p.support.idxOf v' = q₁.length := by
              intro v' q₁ q₂ hpq hnv
              have hs := congrArg Walk.support hpq
              rw [Walk.support_append] at hs
              have hdl := List.dropLast_append_getLast (Walk.support_ne_nil q₁)
              rw [Walk.getLast_support] at hdl
              rw [hs, ← hdl, List.append_assoc, List.singleton_append]
              rw [List.idxOf_append_of_notMem hnv, List.idxOf_cons_self]
              simp [Walk.length_support]
            have h1 := hidx ((p.takeUntil x hx).takeUntil y hy1)
              (((p.takeUntil x hx).dropUntil y hy1).append (p.dropUntil x hx)) heq_p hy_not_pre1
            have h2 := hidx (p.takeUntil y hy) (p.dropUntil y hy) (Walk.take_spec p hy).symm hy_not_pre2
            omega
          -- Therefore `p.dropUntil y hy` has the same support as `((p.takeUntil x hx).dropUntil y hy1).append (p.dropUntil x hx)`!
          have hs_eq : (p.dropUntil y hy).support =
              (((p.takeUntil x hx).dropUntil y hy1).append (p.dropUntil x hx)).support := by
            have h1 := congrArg Walk.support heq_p
            have h2 := congrArg Walk.support (Walk.take_spec p hy)
            rw [Walk.support_append] at h1 h2
            have hdl1 := List.dropLast_append_getLast (Walk.support_ne_nil ((p.takeUntil x hx).takeUntil y hy1))
            have hdl2 := List.dropLast_append_getLast (Walk.support_ne_nil (p.takeUntil y hy))
            rw [Walk.getLast_support] at hdl1 hdl2
            have hdrop1 : p.support.drop ((p.takeUntil x hx).takeUntil y hy1).length =
                (((p.takeUntil x hx).dropUntil y hy1).append (p.dropUntil x hx)).support := by
              rw [h1, ← hdl1, List.append_assoc, List.singleton_append]
              have hlen_dl : ((p.takeUntil x hx).takeUntil y hy1).support.dropLast.length =
                  ((p.takeUntil x hx).takeUntil y hy1).length := by simp [Walk.length_support]
              rw [← hlen_dl, List.drop_left]
              rw [Walk.cons_tail_support]
            have hdrop2 : p.support.drop (p.takeUntil y hy).length = (p.dropUntil y hy).support := by
              rw [← h2, ← hdl2, List.append_assoc, List.singleton_append]
              have hlen_dl : (p.takeUntil y hy).support.dropLast.length = (p.takeUntil y hy).length := by
                simp [Walk.length_support]
              rw [← hlen_dl, List.drop_left]
              rw [Walk.cons_tail_support]
            rw [← hdrop2, ← hlen_pre, hdrop1]
          rw [hs_eq]; exact hz_in_tail
        exact hsub hmem_drop
      · left; exact List.mem_of_mem_tail hy2
    -- Now shortcut `p` along the chord `s(x, y)`!
    have hcut : ∀ {u₁ u₂ : V} (hu₁ : u₁ ∈ p.support) (hu₂ : u₂ ∈ (p.dropUntil u₁ hu₁).support)
        (h12 : G.Adj u₁ u₂) (hnot : s(u₁, u₂) ∉ p.edges), False := by
      intro u₁ u₂ hu₁ hu₂ h12 hnot
      let p₁ := p.takeUntil u₁ hu₁
      let p₂ := (p.dropUntil u₁ hu₁).takeUntil u₂ hu₂
      let p₃ := (p.dropUntil u₁ hu₁).dropUntil u₂ hu₂
      have hdecomp : p = p₁.append (p₂.append p₃) := by
        rw [Walk.take_spec (p.dropUntil u₁ hu₁) hu₂, Walk.take_spec p hu₁]
      have hlen_p : p.length = p₁.length + p₂.length + p₃.length := by
        have := congrArg Walk.length hdecomp
        simp only [Walk.length_append] at this; omega
      have hp₂_ge2 : 2 ≤ p₂.length := by
        cases hEq : p₂ with
        | nil => exact (h12.ne rfl).elim
        | @cons _ w _ h1w r =>
          cases hr : r with
          | nil =>
            exfalso; apply hnot
            have hm1 : s(u₁, u₂) ∈ p₂.edges := by rw [hEq, hr]; simp
            have hm2 : s(u₁, u₂) ∈ (p₂.append p₃).edges := by rw [Walk.edges_append]; exact List.mem_append_left _ hm1
            rw [hdecomp, Walk.edges_append]; exact List.mem_append_right _ hm2
          | cons _ _ => simp
      let q : G.Walk a b := p₁.append (Walk.cons h12 p₃)
      have hq_len : q.length = p₁.length + 1 + p₃.length := by simp [q]; omega
      have hge := hmin a b haA hbB q
      omega
    rcases hord with hy_after | hx_after
    · exact hcut hx hy_after hxy hnot_e
    · exact hcut hy hx_after hxy.symm (by rwa [Sym2.eq_swap])
  have hlast_B : ∀ x ∈ p.support, x ≠ b → ∀ y ∈ B, G.Adj x y → s(x, b) ∈ p.edges := by
    intro x hx hxb y hyB hxy
    let p₁ := p.takeUntil x hx
    let p₂ := p.dropUntil x hx
    have hsplit : p.length = p₁.length + p₂.length := by
      have h := congrArg Walk.length (Walk.take_spec p hx)
      rw [Walk.length_append] at h; exact h.symm
    let q : G.Walk a y := p₁.append (Walk.cons hxy Walk.nil)
    have hge := hmin a y haA hyB q
    have hqlen : q.length = p₁.length + 1 := by simp [q]
    have hp₂_le1 : p₂.length ≤ 1 := by omega
    cases hEq : p₂ with
    | nil => exact (hxb rfl).elim
    | @cons _ w _ hxw r =>
      cases hr : r with
      | nil =>
        have h1 : s(x, b) ∈ p₂.edges := by rw [hEq, hr]; simp
        rw [← Walk.take_spec p hx, Walk.edges_append]
        exact List.mem_append_right _ h1
      | cons _ _ => simp [hEq, hr] at hp₂_le1
  have hfirst_A : ∀ x ∈ p.support, x ≠ a → ∀ y ∈ A, G.Adj x y → s(a, x) ∈ p.edges := by
    intro x hx hxa y hyA hxy
    let p₁ := p.takeUntil x hx
    let p₂ := p.dropUntil x hx
    have hsplit : p.length = p₁.length + p₂.length := by
      have h := congrArg Walk.length (Walk.take_spec p hx)
      rw [Walk.length_append] at h; exact h.symm
    let q : G.Walk y b := Walk.cons hxy.symm p₂
    have hge := hmin y b hyA hbB q
    have hqlen : q.length = p₂.length + 1 := by simp [q]
    have hp₁_le1 : p₁.length ≤ 1 := by omega
    cases hEq : p₁ with
    | nil => exact (hxa rfl).elim
    | @cons _ w _ haw r =>
      cases hr : r with
      | nil =>
        have h1 : s(a, x) ∈ p₁.edges := by rw [hEq, hr]; simp
        rw [← Walk.take_spec p hx, Walk.edges_append]
        exact List.mem_append_left _ h1
      | cons _ _ => simp [hEq, hr] at hp₁_le1
  exact ⟨a, b, p, haA, hbB, hp_path, hab, honly_A, honly_B, hchord, hlast_B, hfirst_A⟩

/-- Helper: equal simple graphs have equal degrees regardless of `DecidableRel` instances. -/
private lemma degree_eq_of_eq {V : Type*} [Fintype V] [DecidableEq V]
    {G₁ G₂ : SimpleGraph V} [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (h : G₁ = G₂) (w : V) : G₁.degree w = G₂.degree w := by
  subst h; simp only [SimpleGraph.degree]; congr 1; ext v; simp [mem_neighborFinset]

/-- Degree formulas when deleting the edge set of a simple path `p : G.Walk u v` (`u ≠ v`). -/
private lemma degree_delEdges_walk {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {u v : V} (p : G.Walk u v) (hp : p.IsPath) (hne : u ≠ v) :
    letI := Classical.decRel (delEdges G p.toSubgraph.edgeSet).Adj
    (delEdges G p.toSubgraph.edgeSet).degree u + 1 = G.degree u ∧
    (delEdges G p.toSubgraph.edgeSet).degree v + 1 = G.degree v ∧
    (∀ w ∈ p.support, w ≠ u → w ≠ v → (delEdges G p.toSubgraph.edgeSet).degree w + 2 = G.degree w) ∧
    (∀ w : V, w ∉ p.support → (delEdges G p.toSubgraph.edgeSet).degree w = G.degree w) := by
  classical
  induction p with
  | nil => exact (hne rfl).elim
  | @cons x y v hxy q ih =>
    have hnd := hp.support_nodup
    rw [Walk.support_cons, List.nodup_cons] at hnd
    have hx_not_q : x ∉ q.support := hnd.1
    have hq_path : q.IsPath := Walk.IsPath.mk' hnd.2
    cases hq_eq : q with
    | nil =>
      have hset : (Walk.cons hxy Walk.nil).toSubgraph.edgeSet = {s(x, y)} := by
        ext e; simp
      have hG_eq : delEdges G (Walk.cons hxy Walk.nil).toSubgraph.edgeSet = delEdges G {s(x, y)} := by
        rw [hset]
      obtain ⟨hdx, hdy, hdo⟩ := degree_delEdge G hxy
      have hdeg_eq : ∀ w : V, (delEdges G (Walk.cons hxy Walk.nil).toSubgraph.edgeSet).degree w =
          (delEdges G {s(x, y)}).degree w := degree_eq_of_eq hG_eq
      refine ⟨by rw [hdeg_eq]; exact hdx, by rw [hdeg_eq]; exact hdy, ?_, ?_⟩
      · intro w hw hwx hwy; simp at hw; rcases hw with rfl | rfl; exact (hwx rfl).elim; exact (hwy rfl).elim
      · intro w hw
        have hwx : w ≠ x := fun h => hw (by simp [h])
        have hwy : w ≠ y := fun h => hw (by simp [h])
        rw [hdeg_eq]; exact hdo w hwx hwy
    | @cons _ z _ hyz r =>
      have hyv : y ≠ v := by
        intro h; subst h
        have hqnd := hq_path.support_nodup
        rw [hq_eq, Walk.support_cons, List.nodup_cons] at hqnd
        exact hqnd.1 (Walk.end_mem_support _)
      have hxy_not_q : s(x, y) ∉ q.toSubgraph.edgeSet := by
        intro hm; exact hx_not_q (Walk.fst_mem_support_of_mem_edges q ((Walk.mem_edges_toSubgraph q).mp hm))
      obtain ⟨hd₁_y, hd₁_v, hd₁_int, hd₁_out⟩ := ih hq_path hyv
      let Hq := delEdges G q.toSubgraph.edgeSet
      have hxy_Hq : Hq.Adj x y := ⟨hxy, hxy_not_q⟩
      have hH_eq2 : delEdges G (Walk.cons hxy q).toSubgraph.edgeSet = delEdges Hq {s(x, y)} := by
        ext a b
        change (G.Adj a b ∧ s(a, b) ∉ (Walk.cons hxy q).toSubgraph.edgeSet) ↔
          ((G.Adj a b ∧ s(a, b) ∉ q.toSubgraph.edgeSet) ∧ s(a, b) ∉ ({s(x, y)} : Set (Sym2 V)))
        simp only [Walk.mem_edges_toSubgraph, Walk.edges_cons, List.mem_cons,
          Set.mem_singleton_iff, not_or]
        tauto
      obtain ⟨h2x, h2y, h2o⟩ := degree_delEdge Hq hxy_Hq
      have hdeg_eq : ∀ w : V, (delEdges G (Walk.cons hxy q).toSubgraph.edgeSet).degree w =
          (delEdges Hq {s(x, y)}).degree w := degree_eq_of_eq hH_eq2
      have hdeg_eq_c : ∀ w : V, (delEdges G (Walk.cons hxy (Walk.cons hyz r)).toSubgraph.edgeSet).degree w =
          (delEdges Hq {s(x, y)}).degree w := fun w => by
        rw [← hq_eq]; exact hdeg_eq w
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hdeg_eq_c x]; have hqx := hd₁_out x hx_not_q; change Hq.degree x = G.degree x at hqx; omega
      · rw [hdeg_eq_c v, h2o v hne.symm hyv.symm]; exact hd₁_v
      · intro w hw hwx hwv
        rw [← hq_eq, Walk.support_cons, List.mem_cons] at hw
        have hwq : w ∈ q.support := hw.resolve_left hwx
        by_cases hwy : w = y
        · subst w; rw [hdeg_eq_c y]; change Hq.degree y + 1 = G.degree y at hd₁_y; omega
        · rw [hdeg_eq_c w, h2o w hwx hwy]; exact hd₁_int w hwq hwy hwv
      · intro w hw
        rw [← hq_eq] at hw
        have hwx : w ≠ x := fun h => hw (by simp [h])
        have hwq : w ∉ q.support := fun h => hw (by simp [h])
        have hwy : w ≠ y := fun h => hwq (h ▸ Walk.start_mem_support q)
        rw [hdeg_eq_c w, h2o w hwx hwy]; exact hd₁_out w hwq

/-- Helper for `clean_even_two_disjoint_triangles_of_non_univ`: given an induced shortest path
`p : G.Walk u₁ u₂` between two disjoint triangles `{x₁, y₁, u₁}` and `{x₂, y₂, u₂}` such that
no vertex of `p` before `u₂` is adjacent to `y₂`, produces a clean `n/2`-path decomposition. -/
private lemma clean_even_two_disjoint_triangles_aux {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (x₁ y₁ u₁ x₂ y₂ u₂ : V) (p : G.Walk u₁ u₂)
    (hxy₁ : x₁ ≠ y₁) (hxu₁ : x₁ ≠ u₁) (hyu₁ : y₁ ≠ u₁)
    (hxy₂ : x₂ ≠ y₂) (hxu₂ : x₂ ≠ u₂) (hyu₂ : y₂ ≠ u₂)
    (hd12 : Disjoint ({x₁, y₁, u₁} : Finset V) ({x₂, y₂, u₂} : Finset V))
    (heq6 : C1OrderedEvenMatching.evenVerts G = {x₁, y₁, u₁, x₂, y₂, u₂})
    (h_xy₁ : G.Adj x₁ y₁) (h_xy₂ : G.Adj x₂ y₂)
    (hnc : ∀ u ∈ ({x₁, y₁, u₁} : Finset V), ∀ v ∈ ({x₂, y₂, u₂} : Finset V), ¬G.Adj u v)
    (hp_path : p.IsPath) (hu12 : u₁ ≠ u₂)
    (honly1 : ∀ w ∈ p.support, w ∈ ({x₁, y₁, u₁} : Finset V) → w = u₁)
    (honly2 : ∀ w ∈ p.support, w ∈ ({x₂, y₂, u₂} : Finset V) → w = u₂)
    (hchord : ∀ w ∈ p.support, ∀ z ∈ p.support, G.Adj w z → s(w, z) ∈ p.edges)
    (hno_y₂ : ∀ w ∈ p.support, w ≠ u₂ → ¬G.Adj w y₂) :
    ∃ L : List (PathPiece G), IsCleanDecomp G L ∧ L.length ≤ Fintype.card V / 2 := by
  classical
  have hev_of : ∀ v ∈ ({x₁, y₁, u₁, x₂, y₂, u₂} : Finset V), Even (G.degree v) := by
    intro v hv; rw [← heq6] at hv; exact (Finset.mem_filter.mp hv).2
  have hx₁_ev : Even (G.degree x₁) := hev_of x₁ (by simp)
  have hy₁_ev : Even (G.degree y₁) := hev_of y₁ (by simp)
  have hu₁_ev : Even (G.degree u₁) := hev_of u₁ (by simp)
  have hx₂_ev : Even (G.degree x₂) := hev_of x₂ (by simp)
  have hy₂_ev : Even (G.degree y₂) := hev_of y₂ (by simp)
  have hu₂_ev : Even (G.degree u₂) := hev_of u₂ (by simp)
  have hdisj_ne : ∀ u ∈ ({x₁, y₁, u₁} : Finset V), ∀ v ∈ ({x₂, y₂, u₂} : Finset V), u ≠ v :=
    fun u hu v hv h => Finset.disjoint_left.mp hd12 hu (h ▸ hv)
  have hx₁_not_p : x₁ ∉ p.support := fun hm => hxu₁ (honly1 x₁ hm (by simp))
  have hy₁_not_p : y₁ ∉ p.support := fun hm => hyu₁ (honly1 y₁ hm (by simp))
  have hx₂_not_p : x₂ ∉ p.support := fun hm => hxu₂ (honly2 x₂ hm (by simp))
  have hy₂_not_p : y₂ ∉ p.support := fun hm => hyu₂ (honly2 y₂ hm (by simp))
  -- Delete `E(p)`, then `s(x₁, y₁)`, then `s(x₂, y₂)` -> `H` is 100% ALL-ODD!
  let H₁ := delEdges G p.toSubgraph.edgeSet
  obtain ⟨hdu₁, hdu₂, hdint, hdout⟩ := degree_delEdges_walk G p hp_path hu12
  change H₁.degree u₁ + 1 = G.degree u₁ at hdu₁
  change H₁.degree u₂ + 1 = G.degree u₂ at hdu₂
  change ∀ w ∈ p.support, w ≠ u₁ → w ≠ u₂ → H₁.degree w + 2 = G.degree w at hdint
  change ∀ w : V, w ∉ p.support → H₁.degree w = G.degree w at hdout
  have hxy₁_H₁ : H₁.Adj x₁ y₁ := ⟨h_xy₁, fun hm =>
    hx₁_not_p (Walk.fst_mem_support_of_mem_edges p ((Walk.mem_edges_toSubgraph p).mp hm))⟩
  have hxy₂_H₁ : H₁.Adj x₂ y₂ := ⟨h_xy₂, fun hm =>
    hx₂_not_p (Walk.fst_mem_support_of_mem_edges p ((Walk.mem_edges_toSubgraph p).mp hm))⟩
  let M : List (V × V) := [(x₁, y₁), (x₂, y₂)]
  have hM_H₁ : IsDisjMatching H₁ M := by
    refine ⟨?_, ?_⟩
    · intro q hq; simp only [M, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl; exact hxy₁_H₁; exact hxy₂_H₁
    · intro i j hi hj hij
      simp only [M, List.length_cons, List.length_nil] at hi hj
      interval_cases i <;> interval_cases j
      · exact absurd rfl hij
      · exact ⟨hdisj_ne x₁ (by simp) x₂ (by simp), hdisj_ne x₁ (by simp) y₂ (by simp),
               hdisj_ne y₁ (by simp) x₂ (by simp), hdisj_ne y₁ (by simp) y₂ (by simp)⟩
      · exact ⟨(hdisj_ne x₁ (by simp) x₂ (by simp)).symm, (hdisj_ne y₁ (by simp) x₂ (by simp)).symm,
               (hdisj_ne x₁ (by simp) y₂ (by simp)).symm, (hdisj_ne y₁ (by simp) y₂ (by simp)).symm⟩
      · exact absurd rfl hij
  let H := delEdges H₁ (matchingEdgeSet M)
  have hH_le : H ≤ G := le_trans (delEdges_le H₁ _) (delEdges_le G _)
  obtain ⟨hdeg_in, hdeg_out⟩ := degree_delEdges_matching H₁ M hM_H₁
  have hH_odd : ∀ v : V, Odd (H.degree v) := by
    intro v
    by_cases hv1 : v = x₁
    · subst v
      have h1 : H.degree x₁ + 1 = H₁.degree x₁ := (hdeg_in (x₁, y₁) (by simp [M])).1
      have h2 := hdout x₁ hx₁_not_p
      have hp := deg_pos_of_adj_gen h_xy₁
      rcases hx₁_ev with ⟨r, hr⟩; exact ⟨r - 1, by omega⟩
    · by_cases hv2 : v = y₁
      · subst v
        have h1 : H.degree y₁ + 1 = H₁.degree y₁ := (hdeg_in (x₁, y₁) (by simp [M])).2
        have h2 := hdout y₁ hy₁_not_p
        have hp := deg_pos_of_adj_gen h_xy₁.symm
        rcases hy₁_ev with ⟨r, hr⟩; exact ⟨r - 1, by omega⟩
      · by_cases hv3 : v = x₂
        · subst v
          have h1 : H.degree x₂ + 1 = H₁.degree x₂ := (hdeg_in (x₂, y₂) (by simp [M])).1
          have h2 := hdout x₂ hx₂_not_p
          have hp := deg_pos_of_adj_gen h_xy₂
          rcases hx₂_ev with ⟨r, hr⟩; exact ⟨r - 1, by omega⟩
        · by_cases hv4 : v = y₂
          · subst v
            have h1 : H.degree y₂ + 1 = H₁.degree y₂ := (hdeg_in (x₂, y₂) (by simp [M])).2
            have h2 := hdout y₂ hy₂_not_p
            have hp := deg_pos_of_adj_gen h_xy₂.symm
            rcases hy₂_ev with ⟨r, hr⟩; exact ⟨r - 1, by omega⟩
          · have hout_M : H.degree v = H₁.degree v := hdeg_out v (fun q hq => by
              simp only [M, List.mem_cons, List.not_mem_nil, or_false] at hq
              rcases hq with rfl | rfl; exact ⟨hv1, hv2⟩; exact ⟨hv3, hv4⟩)
            rw [hout_M]
            by_cases hvu₁ : v = u₁
            · subst v
              have hp : 1 ≤ G.degree u₁ := by omega
              rcases hu₁_ev with ⟨r, hr⟩; exact ⟨r - 1, by omega⟩
            · by_cases hvu₂ : v = u₂
              · subst v
                have hp : 1 ≤ G.degree u₂ := by omega
                rcases hu₂_ev with ⟨r, hr⟩; exact ⟨r - 1, by omega⟩
              · have hv_odd_G : Odd (G.degree v) := by
                  rw [← Nat.not_even_iff_odd]; intro hv_ev
                  have hm : v ∈ C1OrderedEvenMatching.evenVerts G :=
                    Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv_ev⟩
                  rw [heq6] at hm
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hm
                  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
                  · exact hv1 rfl
                  · exact hv2 rfl
                  · exact hvu₁ rfl
                  · exact hv3 rfl
                  · exact hv4 rfl
                  · exact hvu₂ rfl
                by_cases hvp : v ∈ p.support
                · have h2 := hdint v hvp hvu₁ hvu₂
                  rcases hv_odd_G with ⟨r, hr⟩; exact ⟨r - 1, by omega⟩
                · rwa [hdout v hvp]
  obtain ⟨L_H, hL_H_dec, hL_H_len, hL_H_ec⟩ := lovasz_all_odd_list H hH_odd
  let L₀ := L_H.map (PathPiece.map (homLe hH_le) (homLe_injective hH_le))
  have hL₀_len : L₀.length = Fintype.card V / 2 := by simp [L₀, hL_H_len]
  have hL₀_disj : PairwiseEdgeDisj L₀ := hL_H_dec.1.map _ _
  have hL₀_u : edgeUnion L₀ = H.edgeSet := by
    rw [edgeUnion_map, hL_H_dec.2]
    ext e; simp only [Set.mem_image]
    constructor
    · rintro ⟨e', he', rfl⟩; induction e' using Sym2.ind with | _ a b => exact he'
    · intro he; induction e using Sym2.ind with | _ a b => exact ⟨s(a, b), he, by simp [homLe]⟩
  have hL₀_ec : ∀ v : V, endCount L₀ v = 1 := fun v => by
    change endCount (L_H.map (PathPiece.map (homLe hH_le) (homLe_injective hH_le))) (homLe hH_le v) = 1
    rw [endCount_map_apply (homLe hH_le) (homLe_injective hH_le) L_H v, hL_H_ec v]
  -- STEP 1: Absorb `s(x₂, y₂)` at pivot `x₂`!
  have hxy₂_not : s(x₂, y₂) ∉ edgeUnion L₀ := by
    rw [hL₀_u]; exact fun hm => hm.2 ⟨(x₂, y₂), by simp [M], rfl⟩
  obtain ⟨L₁, hL₁_len, hL₁_disj, hL₁_u, hL₁_x₂, hL₁_y₂, hL₁_o⟩ :=
    local_absorb_uncovered_edge L₀ hL₀_disj x₂ y₂ h_xy₂ hxy₂_not
      (by rw [hL₀_ec y₂]) (fun w _ => by rw [hL₀_ec w])
  -- Now ONLY `y₂` has `endCount L₁ y₂ = 0`; `endCount L₁ x₂ = 2`; all others `= 1`!
  have hL₁_ec_y₂ : endCount L₁ y₂ = 0 := by rw [hL₀_ec y₂] at hL₁_y₂; omega
  have hL₁_ec_x₂ : endCount L₁ x₂ = 2 := by rw [hL₁_x₂, hL₀_ec x₂]
  -- STEP 2: Absorb `p` from `u₁` to `u₂` using `clean_absorb_path_avoiding_zeros`!
  have hp_disj_L₁ : Disjoint p.toSubgraph.edgeSet (edgeUnion L₁) := by
    rw [hL₁_u, Set.disjoint_insert_right]
    refine ⟨?_, ?_⟩
    · intro hm; exact hx₂_not_p (Walk.fst_mem_support_of_mem_edges p ((Walk.mem_edges_toSubgraph p).mp hm))
    · rw [Set.disjoint_left]; intro e hep heL₀; rw [hL₀_u] at heL₀
      simp only [H, H₁, delEdges_edgeSet, Set.mem_sdiff] at heL₀
      exact heL₀.1.2 hep
  have hp_chord_L₁ : ∀ w ∈ p.support, ∀ z ∈ p.support, s(w, z) ∉ edgeUnion L₁ := by
    intro w hw z hz hm
    rw [hL₁_u, Set.mem_insert_iff] at hm
    rcases hm with heq | hmL₀
    · rw [Sym2.eq_iff] at heq
      rcases heq with ⟨rfl, _⟩ | ⟨_, rfl⟩
      · exact hx₂_not_p hw
      · exact hx₂_not_p hz
    · rw [hL₀_u] at hmL₀
      simp only [H, H₁, delEdges_edgeSet, Set.mem_sdiff] at hmL₀
      exact hmL₀.1.2 ((Walk.mem_edges_toSubgraph p).mpr (hchord w hw z hz hmL₀.1.1))
  have hnb_p_L₁ : ∀ w ∈ p.support, w ≠ u₂ → ∀ t : V, s(w, t) ∈ edgeUnion L₁ → 1 ≤ endCount L₁ t := by
    intro w hw hwu₂ t ht
    have hwt : G.Adj w t := by
      rw [hL₁_u, Set.mem_insert_iff] at ht
      rcases ht with heq | hmL₀
      · rw [Sym2.eq_iff] at heq
        rcases heq with ⟨rfl, _⟩ | ⟨rfl, _⟩
        · exact (hx₂_not_p hw).elim
        · exact (hy₂_not_p hw).elim
      · rw [hL₀_u] at hmL₀
        simp only [H, H₁, delEdges_edgeSet, Set.mem_sdiff] at hmL₀
        exact hmL₀.1.1
    have hty₂ : t ≠ y₂ := fun h => hno_y₂ w hw hwu₂ (h ▸ hwt)
    by_cases htx₂ : t = x₂
    · subst htx₂; rw [hL₁_ec_x₂]; omega
    · rw [hL₁_o t htx₂ hty₂, hL₀_ec t]
  obtain ⟨L₂, hL₂_len, hL₂_disj, hL₂_u, hL₂_u₁, hL₂_u₂, hL₂_o⟩ :=
    clean_absorb_path_avoiding_zeros p hp_path hu12 L₁ hL₁_disj hp_disj_L₁ hp_chord_L₁
      (by rw [hL₁_o u₂ hxu₂.symm hyu₂.symm, hL₀_ec u₂])
      (fun w hw _ hwu₂ => by
        have hwx₂ : w ≠ x₂ := fun h => hx₂_not_p (h ▸ hw)
        have hwy₂ : w ≠ y₂ := fun h => hy₂_not_p (h ▸ hw)
        rw [hL₁_o w hwx₂ hwy₂, hL₀_ec w])
      hnb_p_L₁
  -- STEP 3: Absorb `s(x₁, y₁)` at pivot `x₁`! (ONLY `0`-vertices in `L₂` are `y₂` and `u₂` ∈ T₂!)
  have hxy₁_not : s(x₁, y₁) ∉ edgeUnion L₂ := by
    rw [hL₂_u, hL₁_u, Set.mem_union, Set.mem_insert_iff]
    rintro ((heq | hmL₀) | hmp)
    · rw [Sym2.eq_iff] at heq
      rcases heq with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact hdisj_ne x₁ (by simp) x₂ (by simp) h1
      · exact hdisj_ne x₁ (by simp) y₂ (by simp) h1
    · rw [hL₀_u] at hmL₀; exact hmL₀.2 ⟨(x₁, y₁), by simp [M], rfl⟩
    · exact hx₁_not_p (Walk.fst_mem_support_of_mem_edges p ((Walk.mem_edges_toSubgraph p).mp hmp))
  have hy₁_pos : 1 ≤ endCount L₂ y₁ := by
    rw [hL₂_o y₁ hyu₁ (hdisj_ne y₁ (by simp) u₂ (by simp)),
        hL₁_o y₁ (hdisj_ne y₁ (by simp) x₂ (by simp)) (hdisj_ne y₁ (by simp) y₂ (by simp)), hL₀_ec y₁]
  have hnb_x₁ : ∀ w : V, s(x₁, w) ∈ edgeUnion L₂ → 1 ≤ endCount L₂ w := by
    intro w hw
    have hx₁w : G.Adj x₁ w := by
      rw [hL₂_u, hL₁_u, Set.mem_union, Set.mem_insert_iff] at hw
      rcases hw with (heq | hmL₀) | hmp
      · rw [Sym2.eq_iff] at heq
        rcases heq with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact (hdisj_ne x₁ (by simp) x₂ (by simp) h1).elim
        · exact (hdisj_ne x₁ (by simp) y₂ (by simp) h1).elim
      · rw [hL₀_u] at hmL₀; exact hmL₀.1.1
      · exact (hx₁_not_p (Walk.fst_mem_support_of_mem_edges p ((Walk.mem_edges_toSubgraph p).mp hmp))).elim
    have hwu₂ : w ≠ u₂ := fun h => hnc x₁ (by simp) u₂ (by simp) (h ▸ hx₁w)
    have hwy₂ : w ≠ y₂ := fun h => hnc x₁ (by simp) y₂ (by simp) (h ▸ hx₁w)
    by_cases hwu₁ : w = u₁
    · subst hwu₁; rw [hL₂_u₁]; omega
    · rw [hL₂_o w hwu₁ hwu₂]
      by_cases hwx₂ : w = x₂
      · subst hwx₂; rw [hL₁_ec_x₂]; omega
      · rw [hL₁_o w hwx₂ hwy₂, hL₀_ec w]
  obtain ⟨L₃, hL₃_len, hL₃_disj, hL₃_u, hL₃_x₁, hL₃_y₁, hL₃_o⟩ :=
    local_absorb_uncovered_edge L₂ hL₂_disj x₁ y₁ h_xy₁ hxy₁_not hy₁_pos hnb_x₁
  have hL₃_edge : edgeUnion L₃ = G.edgeSet := by
    rw [hL₃_u, hL₂_u, hL₁_u, hL₀_u]
    ext e
    simp only [Set.mem_insert_iff, Set.mem_union, H, H₁, delEdges_edgeSet, Set.mem_sdiff,
      matchingEdgeSet, Set.mem_ofPred_eq, M, List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro (rfl | (rfl | ⟨⟨heG, _⟩, _⟩) | hep)
      · exact h_xy₁
      · exact h_xy₂
      · exact heG
      · exact Walk.edges_subset_edgeSet p ((Walk.mem_edges_toSubgraph p).mp hep)
    · intro heG
      by_cases h1 : e = s(x₁, y₁); · exact Or.inl h1
      by_cases h2 : e = s(x₂, y₂); · exact Or.inr (Or.inl (Or.inl h2))
      by_cases hp_e : e ∈ p.toSubgraph.edgeSet; · exact Or.inr (Or.inr hp_e)
      refine Or.inr (Or.inl (Or.inr ⟨⟨heG, hp_e⟩, ?_⟩))
      rintro ⟨r, rfl | rfl, rfl⟩
      · exact h1 rfl
      · exact h2 rfl
  refine ⟨L₃, ⟨⟨hL₃_disj, hL₃_edge⟩, ?_, ?_⟩, by omega⟩
  · intro v hv_odd
    have hnot_ev : v ∉ C1OrderedEvenMatching.evenVerts G := fun hm =>
      (Nat.not_even_iff_odd.mpr hv_odd) (Finset.mem_filter.mp hm).2
    rw [heq6] at hnot_ev
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot_ev
    rcases hnot_ev with ⟨hv1, hv2, hv3, hv4, hv5, hv6⟩
    rw [hL₃_o v hv1 hv2, hL₂_o v hv3 hv6, hL₁_o v hv4 hv5, hL₀_ec v]
  · intro v hv_ev
    have hm : v ∈ C1OrderedEvenMatching.evenVerts G := Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv_ev⟩
    rw [heq6] at hm
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with h | h | h | h | h | h
    · subst v; right; rw [hL₃_x₁, hL₂_o x₁ hxu₁ (hdisj_ne x₁ (by simp) u₂ (by simp)),
        hL₁_o x₁ (hdisj_ne x₁ (by simp) x₂ (by simp)) (hdisj_ne x₁ (by simp) y₂ (by simp)), hL₀_ec x₁]
    · subst v; left; rw [hL₂_o y₁ hyu₁ (hdisj_ne y₁ (by simp) u₂ (by simp)),
        hL₁_o y₁ (hdisj_ne y₁ (by simp) x₂ (by simp)) (hdisj_ne y₁ (by simp) y₂ (by simp)), hL₀_ec y₁] at hL₃_y₁
      omega
    · subst v; right; rw [hL₃_o u₁ hxu₁.symm hyu₁.symm, hL₂_u₁,
        hL₁_o u₁ (hdisj_ne u₁ (by simp) x₂ (by simp)) (hdisj_ne u₁ (by simp) y₂ (by simp)), hL₀_ec u₁]
    · subst v; right; rw [hL₃_o x₂ (hdisj_ne x₁ (by simp) x₂ (by simp)).symm (hdisj_ne y₁ (by simp) x₂ (by simp)).symm,
        hL₂_o x₂ (hdisj_ne u₁ (by simp) x₂ (by simp)).symm hxu₂, hL₁_ec_x₂]
    · subst v; left; rw [hL₃_o y₂ (hdisj_ne x₁ (by simp) y₂ (by simp)).symm (hdisj_ne y₁ (by simp) y₂ (by simp)).symm,
        hL₂_o y₂ (hdisj_ne u₁ (by simp) y₂ (by simp)).symm hyu₂, hL₁_ec_y₂]
    · subst v; left; rw [hL₃_o u₂ (hdisj_ne x₁ (by simp) u₂ (by simp)).symm (hdisj_ne y₁ (by simp) u₂ (by simp)).symm]
      rw [hL₁_o u₂ hxu₂.symm hyu₂.symm, hL₀_ec u₂] at hL₂_u₂; omega

/-- **ALL-`Δ` Even-Order Two-Disjoint-Triangles Theorem (`clean_even_two_disjoint_triangles_of_non_univ`):**
For EVERY connected even-order graph `G` (ALL `Δ`!) whose `G[V_E]` consists of TWO vertex-disjoint
triangles `T₁ = {a₁, b₁, c₁}` and `T₂ = {a₂, b₂, c₂}` (no other even vertices, no edges between
`T₁` and `T₂`), if no odd vertex is adjacent to all 3 vertices of `T₂` (in particular, true for
EVERY `K₄`-free graph `G`!), then `G` admits a **clean** pure path decomposition of size
`≤ Fintype.card V / 2`! -/
theorem clean_even_two_disjoint_triangles_of_non_univ {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hconn : G.Connected)
    {a₁ b₁ c₁ a₂ b₂ c₂ : V}
    (hT1_ne : a₁ ≠ b₁ ∧ a₁ ≠ c₁ ∧ b₁ ≠ c₁)
    (hT2_ne : a₂ ≠ b₂ ∧ a₂ ≠ c₂ ∧ b₂ ≠ c₂)
    (hdisj : Disjoint ({a₁, b₁, c₁} : Finset V) ({a₂, b₂, c₂} : Finset V))
    (heq : C1OrderedEvenMatching.evenVerts G = {a₁, b₁, c₁, a₂, b₂, c₂})
    (hT1_adj : G.Adj a₁ b₁ ∧ G.Adj b₁ c₁ ∧ G.Adj c₁ a₁)
    (hT2_adj : G.Adj a₂ b₂ ∧ G.Adj b₂ c₂ ∧ G.Adj c₂ a₂)
    (hno_cross : ∀ u ∈ ({a₁, b₁, c₁} : Finset V), ∀ v ∈ ({a₂, b₂, c₂} : Finset V), ¬G.Adj u v)
    (hnon_univ₂ : ∀ z : V, Odd (G.degree z) → ∃ v ∈ ({a₂, b₂, c₂} : Finset V), ¬G.Adj z v) :
    ∃ L : List (PathPiece G), IsCleanDecomp G L ∧ L.length ≤ Fintype.card V / 2 := by
  classical
  let T₁ : Finset V := {a₁, b₁, c₁}
  let T₂ : Finset V := {a₂, b₂, c₂}
  obtain ⟨u₁, u₂, p, hu₁T₁, hu₂T₂, hp_path, hu12, honly1, honly2, hchord, hlast2, _⟩ :=
    exists_shortest_walk_between G hconn T₁ T₂ hdisj ⟨a₁, by simp [T₁]⟩ ⟨a₂, by simp [T₂]⟩
  have hrev_ne : ¬p.reverse.Nil := by
    intro hn
    have h1 : p.length = 0 := by
      have h0 := Walk.length_eq_zero_iff.mpr hn
      rwa [Walk.length_reverse] at h0
    cases p with
    | nil => exact hu12 rfl
    | cons _ _ => simp at h1
  cases hrev : p.reverse with
  | nil => exact (hrev_ne (hrev ▸ Walk.Nil.nil)).elim
  | @cons _ z _ hu₂z qrev =>
    have hz_in_p : z ∈ p.support := by
      have hm : z ∈ p.reverse.support := by rw [hrev]; simp
      rwa [Walk.support_reverse, List.mem_reverse] at hm
    have hzu₂ : z ≠ u₂ := hu₂z.ne.symm
    have hz_not_T₂ : z ∉ T₂ := fun hm => hzu₂ (honly2 z hz_in_p hm)
    have hz_not_T₁ : z ∉ T₁ := fun hm => hno_cross z hm u₂ hu₂T₂ hu₂z.symm
    have hz_odd : Odd (G.degree z) := by
      rw [← Nat.not_even_iff_odd]; intro hz_ev
      have hm : z ∈ C1OrderedEvenMatching.evenVerts G := Finset.mem_filter.mpr ⟨Finset.mem_univ z, hz_ev⟩
      rw [heq] at hm
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
      · exact hz_not_T₁ (by simp [T₁])
      · exact hz_not_T₁ (by simp [T₁])
      · exact hz_not_T₁ (by simp [T₁])
      · exact hz_not_T₂ (by simp [T₂])
      · exact hz_not_T₂ (by simp [T₂])
      · exact hz_not_T₂ (by simp [T₂])
    obtain ⟨y₂, hy₂T₂, hnot_zy₂⟩ := hnon_univ₂ z hz_odd
    have hy₂u₂ : y₂ ≠ u₂ := fun h => hnot_zy₂ (h ▸ hu₂z.symm)
    have hno_y₂ : ∀ w ∈ p.support, w ≠ u₂ → ¬G.Adj w y₂ := by
      intro w hw hwu₂ hwy₂
      have hwu₂_e : s(w, u₂) ∈ p.edges := hlast2 w hw hwu₂ y₂ hy₂T₂ hwy₂
      have hwu₂_rev : s(u₂, w) ∈ p.reverse.edges := by
        rw [Walk.edges_reverse, List.mem_reverse, Sym2.eq_swap]; exact hwu₂_e
      rw [hrev, Walk.edges_cons, List.mem_cons] at hwu₂_rev
      rcases hwu₂_rev with heq_e | hmq
      · rw [Sym2.eq_iff] at heq_e
        rcases heq_e with ⟨_, rfl⟩ | ⟨h1, _⟩
        · exact hnot_zy₂ hwy₂
        · exact hzu₂ h1.symm
      · have hnd_rev := (hp_path.reverse).support_nodup
        rw [hrev, Walk.support_cons, List.nodup_cons] at hnd_rev
        exact hnd_rev.1 (Walk.fst_mem_support_of_mem_edges qrev hmq)
    have hT1_card : T₁.card = 3 := by
      dsimp only [T₁]; rw [Finset.card_insert_of_notMem (by simp [hT1_ne.1, hT1_ne.2.1]), Finset.card_pair hT1_ne.2.2]
    have hT2_card : T₂.card = 3 := by
      dsimp only [T₂]; rw [Finset.card_insert_of_notMem (by simp [hT2_ne.1, hT2_ne.2.1]), Finset.card_pair hT2_ne.2.2]
    have hT1_clq : ∀ u ∈ T₁, ∀ v ∈ T₁, u ≠ v → G.Adj u v := by
      intro u hu v hv huv
      simp only [T₁, Finset.mem_insert, Finset.mem_singleton] at hu hv
      rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
      all_goals try exact (huv rfl).elim
      · exact hT1_adj.1
      · exact hT1_adj.2.2.symm
      · exact hT1_adj.1.symm
      · exact hT1_adj.2.1
      · exact hT1_adj.2.2
      · exact hT1_adj.2.1.symm
    have hT2_clq : ∀ u ∈ T₂, ∀ v ∈ T₂, u ≠ v → G.Adj u v := by
      intro u hu v hv huv
      simp only [T₂, Finset.mem_insert, Finset.mem_singleton] at hu hv
      rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
      all_goals try exact (huv rfl).elim
      · exact hT2_adj.1
      · exact hT2_adj.2.2.symm
      · exact hT2_adj.1.symm
      · exact hT2_adj.2.1
      · exact hT2_adj.2.2
      · exact hT2_adj.2.1.symm
    have hR1_card : (T₁.erase u₁).card = 2 := by rw [Finset.card_erase_of_mem hu₁T₁, hT1_card]
    obtain ⟨x₁, hx₁R1⟩ := Finset.card_pos.mp (show 0 < (T₁.erase u₁).card by omega)
    have hR1'_card : ((T₁.erase u₁).erase x₁).card = 1 := by rw [Finset.card_erase_of_mem hx₁R1, hR1_card]
    obtain ⟨y₁, hy₁_eq⟩ := Finset.card_eq_one.mp hR1'_card
    have hy₁_in : y₁ ∈ (T₁.erase u₁).erase x₁ := by rw [hy₁_eq]; exact Finset.mem_singleton_self y₁
    have hxy₁ : x₁ ≠ y₁ := (Finset.mem_erase.mp hy₁_in).1.symm
    have hy₁R1 : y₁ ∈ T₁.erase u₁ := (Finset.mem_erase.mp hy₁_in).2
    have hxu₁ : x₁ ≠ u₁ := (Finset.mem_erase.mp hx₁R1).1
    have hx₁T₁ : x₁ ∈ T₁ := (Finset.mem_erase.mp hx₁R1).2
    have hyu₁ : y₁ ≠ u₁ := (Finset.mem_erase.mp hy₁R1).1
    have hy₁T₁ : y₁ ∈ T₁ := (Finset.mem_erase.mp hy₁R1).2
    have hT1_eq : ({x₁, y₁, u₁} : Finset V) = T₁ := by
      ext v; simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro (rfl | rfl | rfl); exact hx₁T₁; exact hy₁T₁; exact hu₁T₁
      · intro hv
        by_cases h1 : v = u₁; exact Or.inr (Or.inr h1)
        by_cases h2 : v = x₁; exact Or.inl h2
        have hm : v ∈ (T₁.erase u₁).erase x₁ := Finset.mem_erase.mpr ⟨h2, Finset.mem_erase.mpr ⟨h1, hv⟩⟩
        rw [hy₁_eq, Finset.mem_singleton] at hm; exact Or.inr (Or.inl hm)
    have hR2_card : ((T₂.erase u₂).erase y₂).card = 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hy₂u₂, hy₂T₂⟩), Finset.card_erase_of_mem hu₂T₂, hT2_card]
    obtain ⟨x₂, hx₂_eq⟩ := Finset.card_eq_one.mp hR2_card
    have hx₂_in : x₂ ∈ (T₂.erase u₂).erase y₂ := by rw [hx₂_eq]; exact Finset.mem_singleton_self x₂
    have hxy₂ : x₂ ≠ y₂ := (Finset.mem_erase.mp hx₂_in).1
    have hxu₂ : x₂ ≠ u₂ := (Finset.mem_erase.mp (Finset.mem_erase.mp hx₂_in).2).1
    have hx₂T₂ : x₂ ∈ T₂ := (Finset.mem_erase.mp (Finset.mem_erase.mp hx₂_in).2).2
    have hT2_eq : ({x₂, y₂, u₂} : Finset V) = T₂ := by
      ext v; simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro (rfl | rfl | rfl); exact hx₂T₂; exact hy₂T₂; exact hu₂T₂
      · intro hv
        by_cases h1 : v = u₂; exact Or.inr (Or.inr h1)
        by_cases h2 : v = y₂; exact Or.inr (Or.inl h2)
        have hm : v ∈ (T₂.erase u₂).erase y₂ := Finset.mem_erase.mpr ⟨h2, Finset.mem_erase.mpr ⟨h1, hv⟩⟩
        rw [hx₂_eq, Finset.mem_singleton] at hm; exact Or.inl hm
    have heq6 : C1OrderedEvenMatching.evenVerts G = {x₁, y₁, u₁, x₂, y₂, u₂} := by
      have h1 : ({x₁, y₁, u₁, x₂, y₂, u₂} : Finset V) = ({x₁, y₁, u₁} : Finset V) ∪ {x₂, y₂, u₂} := by
        ext v; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, or_assoc]
      have h2 : ({a₁, b₁, c₁, a₂, b₂, c₂} : Finset V) = T₁ ∪ T₂ := by
        ext v; simp only [T₁, T₂, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, or_assoc]
      rw [heq, h1, h2, hT1_eq, hT2_eq]
    exact clean_even_two_disjoint_triangles_aux G x₁ y₁ u₁ x₂ y₂ u₂ p
      hxy₁ hxu₁ hyu₁ hxy₂ hxu₂ hy₂u₂
      (hT1_eq.symm ▸ hT2_eq.symm ▸ hdisj) heq6
      (hT1_clq x₁ hx₁T₁ y₁ hy₁T₁ hxy₁) (hT2_clq x₂ hx₂T₂ y₂ hy₂T₂ hxy₂)
      (hT1_eq.symm ▸ hT2_eq.symm ▸ hno_cross) hp_path hu12
      (hT1_eq.symm ▸ honly1) (hT2_eq.symm ▸ honly2) hchord hno_y₂

/-- **ALL-`Δ`, ALL-`n` Two-Disjoint-Triangles Theorem for `K₄`-Free Graphs
(`erdos_583_two_disjoint_triangles_K4free`):**
For EVERY connected `K₄`-free graph `G` (ARBITRARY `Δ`, BOTH even AND odd order!) whose
`G[V_E]` consists of TWO vertex-disjoint triangles `T₁ ⊔ T₂`, `G` decomposes into at most
`⌈(Fintype.card V : ℚ) / 2⌉₊` edge-disjoint paths! -/
theorem erdos_583_two_disjoint_triangles_K4free {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hconn : G.Connected)
    {a₁ b₁ c₁ a₂ b₂ c₂ : V}
    (hT1_ne : a₁ ≠ b₁ ∧ a₁ ≠ c₁ ∧ b₁ ≠ c₁)
    (hT2_ne : a₂ ≠ b₂ ∧ a₂ ≠ c₂ ∧ b₂ ≠ c₂)
    (hdisj : Disjoint ({a₁, b₁, c₁} : Finset V) ({a₂, b₂, c₂} : Finset V))
    (heq : C1OrderedEvenMatching.evenVerts G = {a₁, b₁, c₁, a₂, b₂, c₂})
    (hT1_adj : G.Adj a₁ b₁ ∧ G.Adj b₁ c₁ ∧ G.Adj c₁ a₁)
    (hT2_adj : G.Adj a₂ b₂ ∧ G.Adj b₂ c₂ ∧ G.Adj c₂ a₂)
    (hno_cross : ∀ u ∈ ({a₁, b₁, c₁} : Finset V), ∀ v ∈ ({a₂, b₂, c₂} : Finset V), ¬G.Adj u v)
    (hnon_univ₂ : ∀ z : V, Odd (G.degree z) → ∃ v ∈ ({a₂, b₂, c₂} : Finset V), ¬G.Adj z v) :
    ∃ D : Finset G.Subgraph,
      (∀ H ∈ D, Erdos583.IsPathSubgraph H) ∧
      IsDecomposition G D ∧
      D.card ≤ ⌈(Fintype.card V : ℚ) / 2⌉₊ := by
  classical
  rcases Nat.even_or_odd (Fintype.card V) with _ | hodd
  · obtain ⟨L, hclean, hlen⟩ := clean_even_two_disjoint_triangles_of_non_univ G hconn
      hT1_ne hT2_ne hdisj heq hT1_adj hT2_adj hno_cross hnon_univ₂
    obtain ⟨D, hP, hDec, hCard⟩ := hclean.1.toFinset_decomp
    refine ⟨D, hP, hDec, ?_⟩
    rw [ceil_div_two_eq]
    exact le_trans hCard (le_trans hlen (Nat.div_le_div_right (Nat.le_succ _)))
  · -- Odd `n`: deleting `{a₁, a₂}` hits BOTH triangles, leaving ONLY 2 disjoint edges `{b₁-c₁, b₂-c₂}` (a forest)!
    have ha₁_ev : Even (G.degree a₁) := by
      have hm : a₁ ∈ C1OrderedEvenMatching.evenVerts G := by rw [heq]; simp
      exact (Finset.mem_filter.mp hm).2
    have ha₂_ev : Even (G.degree a₂) := by
      have hm : a₂ ∈ C1OrderedEvenMatching.evenVerts G := by rw [heq]; simp
      exact (Finset.mem_filter.mp hm).2
    have ha12 : a₁ ≠ a₂ := fun h => by
      subst h; exact Finset.disjoint_left.mp hdisj (Finset.mem_insert_self a₁ _) (Finset.mem_insert_self a₁ _)
    let F := SimpleGraph.fromRel (fun x y : V =>
      (evenSubgraph G).Adj x y ∧ x ≠ a₁ ∧ x ≠ a₂ ∧ y ≠ a₁ ∧ y ≠ a₂)
    have hF_edges : ∀ x y : V, F.Adj x y →
        (x = b₁ ∧ y = c₁) ∨ (x = c₁ ∧ y = b₁) ∨ (x = b₂ ∧ y = c₂) ∨ (x = c₂ ∧ y = b₂) := by
      intro x y hxy
      simp only [F, SimpleGraph.fromRel_adj] at hxy
      have hrel : (evenSubgraph G).Adj x y ∧ x ≠ a₁ ∧ x ≠ a₂ ∧ y ≠ a₁ ∧ y ≠ a₂ := by
        rcases hxy.2 with h | h
        · exact h
        · exact ⟨h.1.symm, h.2.2.2.1, h.2.2.2.2, h.2.1, h.2.2.1⟩
      have hx_mem : x ∈ ({a₁, b₁, c₁} : Finset V) ∪ {a₂, b₂, c₂} := by
        have hm : x ∈ ({a₁, b₁, c₁, a₂, b₂, c₂} : Finset V) := by
          rw [← heq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ x, hrel.1.2.1⟩
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, or_assoc] at hm ⊢; exact hm
      have hy_mem : y ∈ ({a₁, b₁, c₁} : Finset V) ∪ {a₂, b₂, c₂} := by
        have hm : y ∈ ({a₁, b₁, c₁, a₂, b₂, c₂} : Finset V) := by
          rw [← heq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ y, hrel.1.2.2⟩
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, or_assoc] at hm ⊢; exact hm
      rcases Finset.mem_union.mp hx_mem with hx1 | hx2 <;>
        rcases Finset.mem_union.mp hy_mem with hy1 | hy2
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hx1 hy1
        rcases hx1 with h1 | h1 | h1
        · exact (hrel.2.1 h1).elim
        · rcases hy1 with h2 | h2 | h2
          · exact (hrel.2.2.2.1 h2).elim
          · exact (hrel.1.ne (h1.trans h2.symm)).elim
          · exact Or.inl ⟨h1, h2⟩
        · rcases hy1 with h2 | h2 | h2
          · exact (hrel.2.2.2.1 h2).elim
          · exact Or.inr (Or.inl ⟨h1, h2⟩)
          · exact (hrel.1.ne (h1.trans h2.symm)).elim
      · exact (hno_cross x hx1 y hy2 hrel.1.1).elim
      · exact (hno_cross y hy1 x hx2 hrel.1.1.symm).elim
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hx2 hy2
        rcases hx2 with h1 | h1 | h1
        · exact (hrel.2.2.1 h1).elim
        · rcases hy2 with h2 | h2 | h2
          · exact (hrel.2.2.2.2 h2).elim
          · exact (hrel.1.ne (h1.trans h2.symm)).elim
          · exact Or.inr (Or.inr (Or.inl ⟨h1, h2⟩))
        · rcases hy2 with h2 | h2 | h2
          · exact (hrel.2.2.2.2 h2).elim
          · exact Or.inr (Or.inr (Or.inr ⟨h1, h2⟩))
          · exact (hrel.1.ne (h1.trans h2.symm)).elim
    -- `F` has max degree ≤ 1 (just two disjoint edges!), so `F` is a forest -> both `IsCactus` and `IsTriangleFree`!
    have hF_uniq : ∀ x y z : V, F.Adj x y → F.Adj x z → y = z := by
      intro x y z hxy hxz
      have hne_cross : ∀ u ∈ ({a₁, b₁, c₁} : Finset V), ∀ v ∈ ({a₂, b₂, c₂} : Finset V), u ≠ v :=
        fun u hu v hv h => Finset.disjoint_left.mp hdisj hu (h ▸ hv)
      rcases hF_edges x y hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        rcases hF_edges x z hxz with ⟨h1, rfl⟩ | ⟨h1, rfl⟩ | ⟨h1, rfl⟩ | ⟨h1, rfl⟩
      all_goals first
        | rfl
        | exact (hT1_ne.2.2 h1).elim
        | exact (hT1_ne.2.2 h1.symm).elim
        | exact (hT2_ne.2.2 h1).elim
        | exact (hT2_ne.2.2 h1.symm).elim
        | (refine (hne_cross _ ?_ _ ?_ h1).elim <;> (simp; done))
        | (refine (hne_cross _ ?_ _ ?_ h1.symm).elim <;> simp)
    have hF_no_cyc : ∀ {v : V} (c : F.Walk v v), ¬c.IsCycle := by
      intro v c hc
      cases hc_eq : c with
      | nil => exact hc.ne_nil hc_eq
      | @cons _ w _ hvw r =>
        cases hr_eq : r with
        | nil => exact hvw.ne rfl
        | @cons _ w₂ _ hww₂ r₂ =>
          have h1 : v = w₂ := hF_uniq w v w₂ hvw.symm hww₂
          have hnd := hc.edges_nodup
          rw [hc_eq, hr_eq, Walk.edges_cons, Walk.edges_cons, List.nodup_cons] at hnd
          have heq_e : s(v, w) = s(w, w₂) := by rw [h1, Sym2.eq_swap]
          exact hnd.1 (heq_e ▸ List.mem_cons_self)
    refine erdos_583_odd_of_two_vertex_triFreeCactus_GE G hconn hodd ha12 ha₁_ev ha₂_ev ?_ ?_
    · intro u₁ u₂ c₁ c₂ hc₁ _ _; exact (hF_no_cyc c₁ hc₁).elim
    · intro x y z hxy hyz hzx
      have : y = z := hF_uniq x y z hxy hzx.symm
      exact hyz.ne this

/-! ## 4. ALL-`Δ` `K₄` Even `g = 4` Closers (`Pendant K₅`, `Deg-3 Odd Neighbor`, & Unified `g ≤ 4`) -/

/-- Helper: extract a path `P ∈ L` ending at `z` from `L` with `endCount L z ≥ 1`, returning
the remaining list `L'` with `L'.length + 1 = L.length`, disjointness, and edge-union. -/
private lemma extract_path_ending_at {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (L : List (PathPiece G)) (hL : PairwiseEdgeDisj L) (z : V) (hpos : 1 ≤ endCount L z) :
    ∃ (P : PathPiece G) (L' : List (PathPiece G)),
      P ∈ L ∧ (∀ Q ∈ L', Q ∈ L) ∧
      (P.fst = z ∨ P.snd = z) ∧
      L'.length + 1 = L.length ∧
      PairwiseEdgeDisj (P :: L') ∧
      edgeUnion (P :: L') = edgeUnion L ∧
      (∀ v : V, endCount (P :: L') v = endCount L v) := by
  induction L with
  | nil => simp [endCount] at hpos
  | cons Q t ih =>
    rw [PairwiseEdgeDisj, List.pairwise_cons] at hL
    by_cases hQz : Q.fst = z ∨ Q.snd = z
    · exact ⟨Q, t, List.mem_cons_self, fun R hR => List.mem_cons_of_mem _ hR,
        hQz, by simp, List.pairwise_cons.mpr hL, rfl, fun _ => rfl⟩
    · have hpos_t : 1 ≤ endCount t z := by
        rw [endCount_cons] at hpos
        have hnz : ¬(z = Q.fst ∨ z = Q.snd) := by rintro (rfl | rfl); exact hQz (Or.inl rfl); exact hQz (Or.inr rfl)
        simp only [hnz, ↓reduceIte, zero_add] at hpos
        exact hpos
      obtain ⟨P, t', hPt, ht'_sub, hPz, hlen, hpd, hu, hec⟩ := ih hL.2 hpos_t
      rw [PairwiseEdgeDisj, List.pairwise_cons] at hpd
      refine ⟨P, Q :: t', List.mem_cons_of_mem _ hPt, ?_, hPz, by simp [← hlen], ?_, ?_, ?_⟩
      · intro R hR; rw [List.mem_cons] at hR
        rcases hR with rfl | hRt'; exact List.mem_cons_self; exact List.mem_cons_of_mem _ (ht'_sub R hRt')
      · rw [PairwiseEdgeDisj, List.pairwise_cons]
        refine ⟨?_, List.pairwise_cons.mpr ⟨?_, hpd.2⟩⟩
        · intro R hR
          rw [List.mem_cons] at hR
          rcases hR with rfl | hRt'
          · rw [Set.disjoint_left]; intro e heP heQ
            have hm : e ∈ edgeUnion t := hu ▸ Set.mem_iUnion₂.mpr ⟨P, List.mem_cons_self, heP⟩
            rcases Set.mem_iUnion₂.mp hm with ⟨S, hSt, heS⟩
            exact Set.disjoint_left.mp (hL.1 S hSt) heQ heS
          · exact hpd.1 R hRt'
        · intro R hRt'
          rw [Set.disjoint_left]; intro e heQ heR
          have hm : e ∈ edgeUnion t := hu ▸ Set.mem_iUnion₂.mpr ⟨R, List.mem_cons_of_mem _ hRt', heR⟩
          rcases Set.mem_iUnion₂.mp hm with ⟨S, hSt, heS⟩
          exact Set.disjoint_left.mp (hL.1 S hSt) heQ heS
      · rw [edgeUnion_cons, edgeUnion_cons, ← Set.union_assoc, Set.union_comm P.walk.toSubgraph.edgeSet,
          Set.union_assoc, ← edgeUnion_cons, hu, edgeUnion_cons]
      · intro v
        have hv := hec v
        simp only [endCount_cons] at hv ⊢
        omega

/-- Helper: pairwise edge-disjointness of the 3-path decomposition of `K₅` on `{a, b, c, d, z}`:
`E₁ = {az, ab, bc, cd}`, `E₂ = {ad, ac, cz, bz}`, `E₃ = {bd, dz}`. -/
private lemma k5_three_sets_disj {V : Type*} {a b c d z : V}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (hza : z ≠ a) (hzb : z ≠ b) (hzc : z ≠ c) (hzd : z ≠ d) :
    Disjoint ({s(a, z), s(a, b), s(b, c), s(c, d)} : Set (Sym2 V)) {s(a, d), s(a, c), s(c, z), s(b, z)} ∧
    Disjoint ({s(a, z), s(a, b), s(b, c), s(c, d)} : Set (Sym2 V)) {s(b, d), s(d, z)} ∧
    Disjoint ({s(a, d), s(a, c), s(c, z), s(b, z)} : Set (Sym2 V)) {s(b, d), s(d, z)} := by
  have hsym_ne : ∀ {u₁ v₁ u₂ v₂ : V}, (u₁ ≠ u₂ ∧ u₁ ≠ v₂) ∨ (v₁ ≠ u₂ ∧ v₁ ≠ v₂) → s(u₁, v₁) ≠ s(u₂, v₂) := by
    intro u₁ v₁ u₂ v₂ h heq; rw [Sym2.eq_iff] at heq
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact h1 rfl
    · exact h2 rfl
    · exact h2 rfl
    · exact h1 rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [Set.disjoint_left]; intro e he1 he2
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at he1 he2
    rcases he1 with rfl | rfl | rfl | rfl <;> rcases he2 with h | h | h | h
    · exact hsym_ne (Or.inr ⟨hza, hzd⟩) h
    · exact hsym_ne (Or.inr ⟨hza, hzc⟩) h
    · exact hsym_ne (Or.inl ⟨hac, hza.symm⟩) h
    · exact hsym_ne (Or.inl ⟨hab, hza.symm⟩) h
    · exact hsym_ne (Or.inr ⟨hab.symm, hbd⟩) h
    · exact hsym_ne (Or.inr ⟨hab.symm, hbc⟩) h
    · exact hsym_ne (Or.inl ⟨hac, hza.symm⟩) h
    · exact hsym_ne (Or.inl ⟨hab, hza.symm⟩) h
    · exact hsym_ne (Or.inl ⟨hab.symm, hbd⟩) h
    · exact hsym_ne (Or.inl ⟨hab.symm, hbc⟩) h
    · exact hsym_ne (Or.inl ⟨hbc, hzb.symm⟩) h
    · exact hsym_ne (Or.inr ⟨hbc.symm, hzc.symm⟩) h
    · exact hsym_ne (Or.inl ⟨hac.symm, hcd⟩) h
    · exact hsym_ne (Or.inr ⟨had.symm, hcd.symm⟩) h
    · exact hsym_ne (Or.inr ⟨hcd.symm, hzd.symm⟩) h
    · exact hsym_ne (Or.inl ⟨hbc.symm, hzc.symm⟩) h
  · rw [Set.disjoint_left]; intro e he1 he3
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at he1 he3
    rcases he1 with rfl | rfl | rfl | rfl <;> rcases he3 with h | h
    · exact hsym_ne (Or.inl ⟨hab, had⟩) h
    · exact hsym_ne (Or.inl ⟨had, hza.symm⟩) h
    · exact hsym_ne (Or.inl ⟨hab, had⟩) h
    · exact hsym_ne (Or.inl ⟨had, hza.symm⟩) h
    · exact hsym_ne (Or.inr ⟨hbc.symm, hcd⟩) h
    · exact hsym_ne (Or.inl ⟨hbd, hzb.symm⟩) h
    · exact hsym_ne (Or.inl ⟨hbc.symm, hcd⟩) h
    · exact hsym_ne (Or.inl ⟨hcd, hzc.symm⟩) h
  · rw [Set.disjoint_left]; intro e he2 he3
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at he2 he3
    rcases he2 with rfl | rfl | rfl | rfl <;> rcases he3 with h | h
    · exact hsym_ne (Or.inl ⟨hab, had⟩) h
    · exact hsym_ne (Or.inl ⟨had, hza.symm⟩) h
    · exact hsym_ne (Or.inl ⟨hab, had⟩) h
    · exact hsym_ne (Or.inl ⟨had, hza.symm⟩) h
    · exact hsym_ne (Or.inl ⟨hbc.symm, hcd⟩) h
    · exact hsym_ne (Or.inl ⟨hcd, hzc.symm⟩) h
    · exact hsym_ne (Or.inr ⟨hzb, hzd⟩) h
    · exact hsym_ne (Or.inl ⟨hbd, hzb.symm⟩) h

/-- **ALL-`Δ` Pendant-`K₅` Closer (`clean_even_g_four_K4_of_pendant_K5`):**
For EVERY connected even-order graph `G` (ALL `Δ`!, ALL `n ≥ 6`!) where `V_E(G) = {a, b, c, d}`
induces `K₄` and `K₄` has a UNIQUE odd neighbor `z` (so `K₄ ∪ {z}` is a pendant `K₅` attached at
`z`!), `G` admits a **clean** pure path decomposition of size `= Fintype.card V / 2`! -/
theorem clean_even_g_four_K4_of_pendant_K5 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (heven : Even (Fintype.card V))
    {a b c d z : V}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (heq : C1OrderedEvenMatching.evenVerts G = {a, b, c, d})
    (h_ab : G.Adj a b) (h_ac : G.Adj a c) (h_ad : G.Adj a d)
    (h_bc : G.Adj b c) (h_bd : G.Adj b d) (h_cd : G.Adj c d)
    (h_az : G.Adj a z) (h_bz : G.Adj b z) (h_cz : G.Adj c z) (h_dz : G.Adj d z)
    (huniq_nb : ∀ u ∈ ({a, b, c, d} : Finset V), ∀ w : V, G.Adj u w →
      w ∈ ({a, b, c, d, z} : Finset V)) :
    ∃ L : List (PathPiece G), IsCleanDecomp G L ∧ L.length ≤ Fintype.card V / 2 := by
  classical
  have hza : z ≠ a := h_az.ne.symm
  have hzb : z ≠ b := h_bz.ne.symm
  have hzc : z ≠ c := h_cz.ne.symm
  have hzd : z ≠ d := h_dz.ne.symm
  have hz_odd : Odd (G.degree z) := by
    rw [← Nat.not_even_iff_odd]; intro hz_ev
    have hm : z ∈ C1OrderedEvenMatching.evenVerts G := Finset.mem_filter.mpr ⟨Finset.mem_univ z, hz_ev⟩
    rw [heq] at hm; simp [hza, hzb, hzc, hzd] at hm
  -- Restrict to `W := {v : V | v ≠ a ∧ v ≠ b ∧ v ≠ c ∧ v ≠ d}` (`n - 4` vertices, ALL ODD!)!
  let W : Set V := {v : V | v ≠ a ∧ v ≠ b ∧ v ≠ c ∧ v ≠ d}
  let G₀ := G.induce W
  have hcard_W : Fintype.card W + 4 = Fintype.card V := by
    have hK4_card : ({a, b, c, d} : Finset V).card = 4 := by
      rw [Finset.card_insert_of_notMem (by simp [hab, hac, had]),
          Finset.card_insert_of_notMem (by simp [hbc, hbd]),
          Finset.card_pair hcd]
    have h1 := Fintype.card_subtype_compl (fun v : V => v ∈ ({a, b, c, d} : Finset V))
    have h2 : Fintype.card {v : V // v ∈ ({a, b, c, d} : Finset V)} = 4 := by
      rw [Fintype.card_coe, hK4_card]
    have h3 : Fintype.card W = Fintype.card {v : V // ¬v ∈ ({a, b, c, d} : Finset V)} := by
      refine Fintype.card_congr ⟨fun x => ⟨x.1, by simp [x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2]⟩,
        fun x => ⟨x.1, by have h := x.2; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h; exact h⟩,
        fun _ => rfl, fun _ => rfl⟩
    have hle4 : 4 ≤ Fintype.card V := by
      have : ({a, b, c, d} : Finset V).card ≤ Fintype.card V := Finset.card_le_univ _
      omega
    rw [h3, h1, h2]; omega
  have hzW : z ∈ W := ⟨hza, hzb, hzc, hzd⟩
  have hdeg_W : ∀ x : W, G₀.degree x + (if x.val = z then 4 else 0) = G.degree x.val := by
    intro x
    rw [← G₀.card_neighborFinset_eq_degree, ← G.card_neighborFinset_eq_degree]
    by_cases hxz : x.val = z
    · rw [if_pos hxz]
      have hK4_sub : ({a, b, c, d} : Finset V) ⊆ G.neighborFinset x.val := by
        intro v hv; rw [mem_neighborFinset, hxz]
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl | rfl | rfl
        · exact h_az.symm
        · exact h_bz.symm
        · exact h_cz.symm
        · exact h_dz.symm
      have hbij : (G₀.neighborFinset x).card = (G.neighborFinset x.val \ {a, b, c, d}).card := by
        refine Finset.card_bij (fun y _ => y.val) ?_ ?_ ?_
        · intro y hy; rw [mem_neighborFinset] at hy
          exact Finset.mem_sdiff.mpr ⟨(mem_neighborFinset G x.val y.val).mpr hy,
            by simp [y.2.1, y.2.2.1, y.2.2.2.1, y.2.2.2.2]⟩
        · intro y₁ _ y₂ _ h; exact Subtype.ext h
        · intro w hw
          rcases Finset.mem_sdiff.mp hw with ⟨hwG, hwNot⟩
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hwNot
          exact ⟨⟨w, hwNot⟩, (mem_neighborFinset G₀ x ⟨w, hwNot⟩).mpr ((mem_neighborFinset G x.val w).mp hwG), rfl⟩
      have hK4_card : ({a, b, c, d} : Finset V).card = 4 := by
        rw [Finset.card_insert_of_notMem (by simp [hab, hac, had]),
            Finset.card_insert_of_notMem (by simp [hbc, hbd]), Finset.card_pair hcd]
      rw [hbij, ← hK4_card, Finset.card_sdiff_add_card_eq_card hK4_sub]
    · rw [if_neg hxz, add_zero]
      refine Finset.card_bij (fun y _ => y.val) ?_ ?_ ?_
      · intro y hy; rw [mem_neighborFinset] at hy ⊢; exact hy
      · intro y₁ _ y₂ _ h; exact Subtype.ext h
      · intro w hw; rw [mem_neighborFinset] at hw
        have hwW : w ∈ W := by
          have hnot_in : w ∉ ({a, b, c, d} : Finset V) := by
            intro hw4
            have hm := huniq_nb w hw4 x.val hw.symm
            simp only [Finset.mem_insert, Finset.mem_singleton] at hm
            rcases hm with h1 | h1 | h1 | h1 | h1
            · exact x.2.1 h1
            · exact x.2.2.1 h1
            · exact x.2.2.2.1 h1
            · exact x.2.2.2.2 h1
            · exact hxz h1
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot_in
          exact hnot_in
        exact ⟨⟨w, hwW⟩, (mem_neighborFinset G₀ x ⟨w, hwW⟩).mpr hw, rfl⟩
  have hG₀_odd : ∀ x : W, Odd (G₀.degree x) := by
    intro x
    have hx_odd_G : Odd (G.degree x.val) := by
      rw [← Nat.not_even_iff_odd]; intro hx_ev
      have hm : x.val ∈ C1OrderedEvenMatching.evenVerts G := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx_ev⟩
      rw [heq] at hm; simp [x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2] at hm
    have hd := hdeg_W x
    split_ifs at hd with hxz
    · rcases hx_odd_G with ⟨r, hr⟩; exact ⟨r - 2, by omega⟩
    · rw [add_zero] at hd; rwa [hd]
  obtain ⟨L₀, hL₀_dec, hL₀_len, hL₀_ec⟩ := lovasz_all_odd_list G₀ hG₀_odd
  let emb : G₀ →g G := (SimpleGraph.Embedding.induce (G := G) W).toHom
  have hinj : Function.Injective emb := (SimpleGraph.Embedding.induce (G := G) W).injective
  let M := L₀.map (PathPiece.map emb hinj)
  have hM_len : M.length = Fintype.card W / 2 := by simp [M, hL₀_len]
  have hM_disj : PairwiseEdgeDisj M := hL₀_dec.1.map _ _
  have hM_ec_W : ∀ x : W, endCount M x.val = 1 := fun x => by
    change endCount (L₀.map (PathPiece.map emb hinj)) (emb x) = 1
    rw [endCount_map_apply emb hinj L₀ x, hL₀_ec x]
  have hM_supp_W : ∀ Q ∈ M, ∀ v ∈ Q.walk.support, v ∈ W := by
    intro Q hQ v hv
    rcases List.mem_map.mp hQ with ⟨Q₀, _, rfl⟩
    dsimp only [PathPiece.map] at hv
    rw [Walk.support_map, List.mem_map] at hv
    rcases hv with ⟨x, _, rfl⟩; exact x.property
  -- Extract the unique path `R ∈ M` ending at `z`!
  obtain ⟨R, M', hR_in_M, hM'_sub_M, hRz, hM'_len, hRM'_pd, hRM'_u, hRM'_ec⟩ :=
    extract_path_ending_at M hM_disj z (by rw [hM_ec_W ⟨z, hzW⟩])
  -- Orient `R` to end at `z`: `pR : G.Walk w z`, `pR.IsPath`, `w ≠ z`, `pR.support ⊆ W`!
  have horient : ∃ (w : V) (pR : G.Walk w z),
      pR.IsPath ∧ w ≠ z ∧ pR.toSubgraph.edgeSet = R.walk.toSubgraph.edgeSet ∧
      (∀ v ∈ pR.support, v ∈ W) ∧
      (∀ v : V, (v = R.fst ∨ v = R.snd) ↔ (v = w ∨ v = z)) := by
    have hR_supp := hM_supp_W R hR_in_M
    rcases R with ⟨rf, rs, rw_, rp, rne⟩
    dsimp only at hRz hR_supp ⊢
    rcases hRz with rfl | rfl
    · refine ⟨rs, rw_.reverse, rp.reverse, rne.symm, ?_, ?_, fun v => by tauto⟩
      · ext e; simp
      · intro v hv; rw [Walk.support_reverse, List.mem_reverse] at hv; exact hR_supp v hv
    · exact ⟨rf, rw_, rp, rne, rfl, hR_supp, fun _ => Iff.rfl⟩
  obtain ⟨w, pR, hpR_path, hwz, hpR_edge, hpR_W, hR_ends⟩ := horient
  have hwW : w ∈ W := hpR_W w (Walk.start_mem_support pR)
  let tail1 : G.Walk z d :=
    Walk.cons h_az.symm (Walk.cons h_ab (Walk.cons h_bc (Walk.cons h_cd Walk.nil)))
  let wA1 : G.Walk w d := pR.append tail1
  have hwA1_path : wA1.IsPath := by
    refine Walk.IsPath.mk' ?_
    rw [Walk.support_append]
    have hnd1 : pR.support.Nodup := hpR_path.support_nodup
    have hnd2 : tail1.support.tail.Nodup := by
      simp [tail1, hab, hac, had, hbc, hbd, hcd]
    rw [List.nodup_append]
    refine ⟨hnd1, hnd2, ?_⟩
    intro x hx y hy hxy
    subst hxy
    have hxW := hpR_W x hx
    simp only [tail1, Walk.support_cons, Walk.support_nil, List.tail_cons, List.mem_cons,
      List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl | rfl | rfl
    · exact hxW.1 rfl
    · exact hxW.2.1 rfl
    · exact hxW.2.2.1 rfl
    · exact hxW.2.2.2 rfl
  let A₁ : PathPiece G := ⟨w, d, wA1, hwA1_path, hwW.2.2.2⟩
  let wA2 : G.Walk d b :=
    Walk.cons h_ad.symm (Walk.cons h_ac (Walk.cons h_cz (Walk.cons h_bz.symm Walk.nil)))
  have hwA2_path : wA2.IsPath := by
    refine Walk.IsPath.mk' ?_
    simp [wA2, hab, hac, hzb, had.symm, hbc.symm, hbd.symm, hcd.symm, hza.symm, hzc.symm, hzd.symm]
  let A₂ : PathPiece G := ⟨d, b, wA2, hwA2_path, hbd.symm⟩
  let wA3 : G.Walk b z := Walk.cons h_bd (Walk.cons h_dz Walk.nil)
  have hwA3_path : wA3.IsPath := by
    refine Walk.IsPath.mk' ?_
    simp [wA3, hbd, hzb.symm, hzd.symm]
  let A₃ : PathPiece G := ⟨b, z, wA3, hwA3_path, hzb.symm⟩
  -- Edge sets of `K₅` pieces:
  let EK5 : Set (Sym2 V) :=
    {s(a, b), s(a, c), s(a, d), s(b, c), s(b, d), s(c, d), s(a, z), s(b, z), s(c, z), s(d, z)}
  have hM_edge : edgeUnion M = G.edgeSet \ EK5 := by
    rw [edgeUnion_map, hL₀_dec.2]
    ext e
    simp only [Set.mem_image, Set.mem_sdiff, EK5, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨e₀, he₀, rfl⟩
      induction e₀ using Sym2.ind with
      | _ x y =>
        refine ⟨he₀, ?_⟩
        simp only [Sym2.map_mk, not_or]
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        all_goals (intro h; rw [Sym2.eq_iff] at h; rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact x.2.1 h1
        · exact x.2.2.1 h1
        · exact x.2.1 h1
        · exact x.2.2.2.1 h1
        · exact x.2.1 h1
        · exact x.2.2.2.2 h1
        · exact x.2.2.1 h1
        · exact x.2.2.2.1 h1
        · exact x.2.2.1 h1
        · exact x.2.2.2.2 h1
        · exact x.2.2.2.1 h1
        · exact x.2.2.2.2 h1
        · exact x.2.1 h1
        · exact y.2.1 h2
        · exact x.2.2.1 h1
        · exact y.2.2.1 h2
        · exact x.2.2.2.1 h1
        · exact y.2.2.2.1 h2
        · exact x.2.2.2.2 h1
        · exact y.2.2.2.2 h2
    · rintro ⟨heG, hnotK⟩
      induction e using Sym2.ind with
      | _ x y =>
        simp only [not_or] at hnotK
        have hmem_W : ∀ u v : V, G.Adj u v →
            s(u, v) ≠ s(a, b) → s(u, v) ≠ s(a, c) → s(u, v) ≠ s(a, d) →
            s(u, v) ≠ s(b, c) → s(u, v) ≠ s(b, d) → s(u, v) ≠ s(c, d) →
            s(u, v) ≠ s(a, z) → s(u, v) ≠ s(b, z) → s(u, v) ≠ s(c, z) → s(u, v) ≠ s(d, z) →
            u ∈ W := by
          intro u v huv h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
          refine ⟨?_, ?_, ?_, ?_⟩
          · intro hu; subst u
            have hv := huniq_nb a (by simp) v huv
            simp only [Finset.mem_insert, Finset.mem_singleton] at hv
            rcases hv with rfl | rfl | rfl | rfl | rfl
            · exact huv.ne rfl
            · exact h1 rfl
            · exact h2 rfl
            · exact h3 rfl
            · exact h7 rfl
          · intro hu; subst u
            have hv := huniq_nb b (by simp) v huv
            simp only [Finset.mem_insert, Finset.mem_singleton] at hv
            rcases hv with rfl | rfl | rfl | rfl | rfl
            · exact h1 Sym2.eq_swap
            · exact huv.ne rfl
            · exact h4 rfl
            · exact h5 rfl
            · exact h8 rfl
          · intro hu; subst u
            have hv := huniq_nb c (by simp) v huv
            simp only [Finset.mem_insert, Finset.mem_singleton] at hv
            rcases hv with rfl | rfl | rfl | rfl | rfl
            · exact h2 Sym2.eq_swap
            · exact h4 Sym2.eq_swap
            · exact huv.ne rfl
            · exact h6 rfl
            · exact h9 rfl
          · intro hu; subst u
            have hv := huniq_nb d (by simp) v huv
            simp only [Finset.mem_insert, Finset.mem_singleton] at hv
            rcases hv with rfl | rfl | rfl | rfl | rfl
            · exact h3 Sym2.eq_swap
            · exact h5 Sym2.eq_swap
            · exact h6 Sym2.eq_swap
            · exact huv.ne rfl
            · exact h10 rfl
        have hxW := hmem_W x y heG hnotK.1 hnotK.2.1 hnotK.2.2.1 hnotK.2.2.2.1 hnotK.2.2.2.2.1
          hnotK.2.2.2.2.2.1 hnotK.2.2.2.2.2.2.1 hnotK.2.2.2.2.2.2.2.1 hnotK.2.2.2.2.2.2.2.2.1 hnotK.2.2.2.2.2.2.2.2.2
        have hyW := hmem_W y x heG.symm
          (fun h => hnotK.1 (Sym2.eq_swap.trans h)) (fun h => hnotK.2.1 (Sym2.eq_swap.trans h))
          (fun h => hnotK.2.2.1 (Sym2.eq_swap.trans h)) (fun h => hnotK.2.2.2.1 (Sym2.eq_swap.trans h))
          (fun h => hnotK.2.2.2.2.1 (Sym2.eq_swap.trans h)) (fun h => hnotK.2.2.2.2.2.1 (Sym2.eq_swap.trans h))
          (fun h => hnotK.2.2.2.2.2.2.1 (Sym2.eq_swap.trans h)) (fun h => hnotK.2.2.2.2.2.2.2.1 (Sym2.eq_swap.trans h))
          (fun h => hnotK.2.2.2.2.2.2.2.2.1 (Sym2.eq_swap.trans h)) (fun h => hnotK.2.2.2.2.2.2.2.2.2 (Sym2.eq_swap.trans h))
        exact ⟨s(⟨x, hxW⟩, ⟨y, hyW⟩), heG, rfl⟩
  have hA1_edge : A₁.walk.toSubgraph.edgeSet = R.walk.toSubgraph.edgeSet ∪ {s(a, z), s(a, b), s(b, c), s(c, d)} := by
    ext e
    rw [Walk.mem_edges_toSubgraph]
    dsimp only [A₁, wA1]
    rw [Walk.edges_append, List.mem_append]
    have h1 : e ∈ pR.edges ↔ e ∈ R.walk.toSubgraph.edgeSet := by rw [← hpR_edge, Walk.mem_edges_toSubgraph]
    rw [h1]
    simp only [tail1, Walk.edges_cons, Walk.edges_nil, List.mem_cons, List.not_mem_nil, or_false,
      Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
    rw [Sym2.eq_swap (a := z) (b := a)]
  have hA2_edge : A₂.walk.toSubgraph.edgeSet = {s(a, d), s(a, c), s(c, z), s(b, z)} := by
    ext e
    rw [Walk.mem_edges_toSubgraph]
    dsimp only [A₂]
    simp only [wA2, Walk.edges_cons, Walk.edges_nil, List.mem_cons, List.not_mem_nil, or_false,
      Set.mem_insert_iff, Set.mem_singleton_iff]
    rw [Sym2.eq_swap (a := d) (b := a), Sym2.eq_swap (a := z) (b := b)]
  have hA3_edge : A₃.walk.toSubgraph.edgeSet = {s(b, d), s(d, z)} := by
    ext e
    rw [Walk.mem_edges_toSubgraph]
    dsimp only [A₃]
    simp only [wA3, Walk.edges_cons, Walk.edges_nil, List.mem_cons, List.not_mem_nil, or_false,
      Set.mem_insert_iff, Set.mem_singleton_iff]
  have hM_disj_EK5 : ∀ Q ∈ M, Disjoint Q.walk.toSubgraph.edgeSet EK5 := by
    intro Q hQ; rw [Set.disjoint_left]; intro e heQ heK
    have hm : e ∈ G.edgeSet \ EK5 := hM_edge ▸ Set.mem_iUnion₂.mpr ⟨Q, hQ, heQ⟩
    exact hm.2 heK
  let L : List (PathPiece G) := A₁ :: A₂ :: A₃ :: M'
  rw [PairwiseEdgeDisj, List.pairwise_cons] at hRM'_pd
  obtain ⟨h12_disj, h13_disj, h23_disj_set⟩ := k5_three_sets_disj hab hac had hbc hbd hcd hza hzb hzc hzd
  have hS1_sub : ({s(a, z), s(a, b), s(b, c), s(c, d)} : Set (Sym2 V)) ⊆ EK5 := by
    intro e he; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at he
    simp only [EK5, Set.mem_insert_iff, Set.mem_singleton_iff]
    rcases he with rfl | rfl | rfl | rfl
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
    · exact Or.inl rfl
    · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
  have hS2_sub : ({s(a, d), s(a, c), s(c, z), s(b, z)} : Set (Sym2 V)) ⊆ EK5 := by
    intro e he; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at he
    simp only [EK5, Set.mem_insert_iff, Set.mem_singleton_iff]
    rcases he with rfl | rfl | rfl | rfl
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
  have hS3_sub : ({s(b, d), s(d, z)} : Set (Sym2 V)) ⊆ EK5 := by
    intro e he; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at he
    simp only [EK5, Set.mem_insert_iff, Set.mem_singleton_iff]
    rcases he with rfl | rfl
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))))
  have hEK5_sub_S : EK5 ⊆
      ({s(a, z), s(a, b), s(b, c), s(c, d)} : Set (Sym2 V)) ∪
      ({s(a, d), s(a, c), s(c, z), s(b, z)} : Set (Sym2 V)) ∪
      ({s(b, d), s(d, z)} : Set (Sym2 V)) := by
    intro e he; simp only [EK5, Set.mem_insert_iff, Set.mem_singleton_iff] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inl (Or.inl (by simp))
    · exact Or.inl (Or.inr (by simp))
    · exact Or.inl (Or.inr (by simp))
    · exact Or.inl (Or.inl (by simp))
    · exact Or.inr (by simp)
    · exact Or.inl (Or.inl (by simp))
    · exact Or.inl (Or.inl (by simp))
    · exact Or.inl (Or.inr (by simp))
    · exact Or.inl (Or.inr (by simp))
    · exact Or.inr (by simp)
  have hL_pd : PairwiseEdgeDisj L := by
    rw [PairwiseEdgeDisj, List.pairwise_cons]
    refine ⟨?_, List.pairwise_cons.mpr ⟨?_, List.pairwise_cons.mpr ⟨?_, hRM'_pd.2⟩⟩⟩
    · intro Q hQ; simp only [List.mem_cons] at hQ
      rcases hQ with rfl | rfl | hQM'
      · rw [hA1_edge, hA2_edge, Set.disjoint_union_left]
        exact ⟨(hM_disj_EK5 R hR_in_M).mono_right hS2_sub, h12_disj⟩
      · rw [hA1_edge, hA3_edge, Set.disjoint_union_left]
        exact ⟨(hM_disj_EK5 R hR_in_M).mono_right hS3_sub, h13_disj⟩
      · rw [hA1_edge, Set.disjoint_union_left]
        exact ⟨hRM'_pd.1 Q hQM', (hM_disj_EK5 Q (hM'_sub_M Q hQM')).symm.mono_left hS1_sub⟩
    · intro Q hQ; rw [List.mem_cons] at hQ
      rcases hQ with rfl | hQM'
      · rw [hA2_edge, hA3_edge]; exact h23_disj_set
      · exact (hM_disj_EK5 Q (hM'_sub_M Q hQM')).symm.mono_left (hA2_edge ▸ hS2_sub)
    · intro Q hQM'
      exact (hM_disj_EK5 Q (hM'_sub_M Q hQM')).symm.mono_left (hA3_edge ▸ hS3_sub)
  have hL_edge : edgeUnion L = G.edgeSet := by
    have hK5_sub : EK5 ⊆ G.edgeSet := by
      intro e he; simp only [EK5, Set.mem_insert_iff, Set.mem_singleton_iff] at he
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact h_ab
      · exact h_ac
      · exact h_ad
      · exact h_bc
      · exact h_bd
      · exact h_cd
      · exact h_az
      · exact h_bz
      · exact h_cz
      · exact h_dz
    have hL_u : edgeUnion L = edgeUnion M ∪ EK5 := by
      rw [← hRM'_u, edgeUnion_cons]
      simp only [edgeUnion_cons, hA1_edge, hA2_edge, hA3_edge]
      ext e
      simp only [Set.mem_union]
      constructor
      · rintro ((hR | h1) | h2 | h3 | hM')
        · exact Or.inl (Or.inl hR)
        · exact Or.inr (hS1_sub h1)
        · exact Or.inr (hS2_sub h2)
        · exact Or.inr (hS3_sub h3)
        · exact Or.inl (Or.inr hM')
      · rintro ((hR | hM') | hK)
        · exact Or.inl (Or.inl hR)
        · exact Or.inr (Or.inr (Or.inr hM'))
        · rcases hEK5_sub_S hK with (h1 | h2) | h3
          · exact Or.inl (Or.inr h1)
          · exact Or.inr (Or.inl h2)
          · exact Or.inr (Or.inr (Or.inl h3))
    rw [hL_u, hM_edge, Set.sdiff_union_of_subset hK5_sub]
  -- Exact `endCount` accounting on `L`!
  have hM'_ec_zero_K4 : ∀ v : V, v ∈ ({a, b, c, d} : Finset V) → endCount M v = 0 := by
    intro v hv
    unfold endCount; rw [List.countP_eq_zero]
    intro Q hQ hdec; rw [decide_eq_true_iff] at hdec
    have hvW : v ∈ W := by
      rcases hdec with rfl | rfl
      · exact hM_supp_W Q hQ Q.fst (Walk.start_mem_support Q.walk)
      · exact hM_supp_W Q hQ Q.snd (Walk.end_mem_support Q.walk)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl | rfl
    · exact hvW.1 rfl
    · exact hvW.2.1 rfl
    · exact hvW.2.2.1 rfl
    · exact hvW.2.2.2 rfl
  have hL_ec_formula : ∀ v : V, endCount L v = endCount M v +
      (if v = d then 2 else 0) + (if v = b then 2 else 0) := by
    intro v
    have hM_split : endCount M v = (if v = w ∨ v = z then 1 else 0) + endCount M' v := by
      rw [← hRM'_ec v, endCount_cons]
      have hiff := hR_ends v
      by_cases h : v = w ∨ v = z
      · rw [if_pos h, if_pos (hiff.mpr h)]
      · rw [if_neg h, if_neg (fun h' => h (hiff.mp h'))]
    simp only [L, endCount_cons, A₁, A₂, A₃]
    rw [hM_split]
    by_cases hvw : v = w
    · subst v; simp [hwz, hwW.2.1, hwW.2.2.2]
    · by_cases hvz : v = z
      · subst v; simp [hwz.symm, hzb, hzd]
      · by_cases hvd : v = d
        · subst v; simp [hwW.2.2.2.symm, hzd.symm, hbd.symm]; omega
        · by_cases hvb : v = b
          · subst v; simp [hwW.2.1.symm, hzb.symm, hbd]; omega
          · simp [hvw, hvz, hvd, hvb]
  have hL_len : L.length ≤ Fintype.card V / 2 := by
    simp only [L, List.length_cons]
    rcases heven with ⟨k, hk⟩
    omega
  refine ⟨L, ⟨⟨hL_pd, hL_edge⟩, ?_, ?_⟩, hL_len⟩
  · intro v hv_odd
    have hvW : v ∈ W := by
      have hnot : v ∉ C1OrderedEvenMatching.evenVerts G := fun hm =>
        (Nat.not_even_iff_odd.mpr hv_odd) (Finset.mem_filter.mp hm).2
      rw [heq] at hnot
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
      exact hnot
    rw [hL_ec_formula v, if_neg hvW.2.2.2, if_neg hvW.2.1, add_zero, add_zero]
    exact hM_ec_W ⟨v, hvW⟩
  · intro v hv_ev
    have hm : v ∈ ({a, b, c, d} : Finset V) := by
      rw [← heq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv_ev⟩
    rw [hL_ec_formula v, hM'_ec_zero_K4 v hm]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl | rfl | rfl
    · left; simp [had, hab]
    · right; simp [hbd]
    · left; simp [hcd, hbc.symm]
    · right; simp [hbd.symm]

/-- **ALL-`Δ` Degree-3 Odd Neighbor `K₄` Closer (`clean_even_g_four_K4_of_deg3_odd_nb`):**
For EVERY connected even-order graph `G` (ALL `Δ`!) where `V_E(G) = {a, b, c, d}` induces `K₄`
and there is a degree-3 odd vertex `z` whose 3 neighbors are `{a, b, c}` (e.g. `K₄` + degree-3
odd neighbors), `G` admits a **clean** pure path decomposition of size `≤ Fintype.card V / 2`! -/
theorem clean_even_g_four_K4_of_deg3_odd_nb {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (heven : Even (Fintype.card V))
    {a b c d z : V}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (heq : C1OrderedEvenMatching.evenVerts G = {a, b, c, d})
    (h_za : G.Adj z a) (h_zb : G.Adj z b) (h_zc : G.Adj z c)
    (hz_nb : ∀ w : V, G.Adj z w → w = a ∨ w = b ∨ w = c) :
    ∃ L : List (PathPiece G), IsCleanDecomp G L ∧ L.length ≤ Fintype.card V / 2 := by
  classical
  have hza : z ≠ a := h_za.ne
  have hzb : z ≠ b := h_zb.ne
  have hzc : z ≠ c := h_zc.ne
  have hzd : z ≠ d := fun h => by
    subst h
    have hm : z ∈ C1OrderedEvenMatching.evenVerts G := by rw [heq]; simp
    have hz_ev := (Finset.mem_filter.mp hm).2
    have hdeg3 : G.degree z = 3 := by
      rw [← G.card_neighborFinset_eq_degree]
      have hns : G.neighborFinset z = {a, b, c} := by
        ext w; simp only [mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
        exact ⟨hz_nb w, by rintro (rfl | rfl | rfl); exact h_za; exact h_zb; exact h_zc⟩
      rw [hns, Finset.card_insert_of_notMem (by simp [hab, hac]), Finset.card_pair hbc]
    rw [hdeg3] at hz_ev; exact (Nat.not_even_iff_odd.mpr ⟨1, rfl⟩) hz_ev
  -- `G - z` has ODD order `n - 1` and UNIQUE even-degree vertex `d`!
  let W : Set V := {v : V | v ≠ z}
  let G₀ := G.induce W
  have hcard_W : Fintype.card W + 1 = Fintype.card V := by
    have h1 := Fintype.card_subtype_compl (fun x : V => x = z)
    have h2 : Fintype.card {x : V // x = z} = 1 := Fintype.card_unique
    have hposV : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨z⟩
    change Fintype.card {x : V // ¬x = z} + 1 = Fintype.card V
    rw [h1, h2]; omega
  have hdW : d ∈ W := hzd.symm
  have haW : a ∈ W := hza.symm
  have hbW : b ∈ W := hzb.symm
  have hcW : c ∈ W := hzc.symm
  have hdeg_W : ∀ x : W, G₀.degree x + (if G.Adj z x.val then 1 else 0) = G.degree x.val := by
    intro x
    rw [← G₀.card_neighborFinset_eq_degree, ← G.card_neighborFinset_eq_degree]
    by_cases hzx : G.Adj z x.val
    · rw [if_pos hzx]
      have hz_in : z ∈ G.neighborFinset x.val := (mem_neighborFinset G x.val z).mpr hzx.symm
      have hbij : (G₀.neighborFinset x).card = ((G.neighborFinset x.val).erase z).card := by
        refine Finset.card_bij (fun y _ => y.val) ?_ ?_ ?_
        · intro y hy; rw [mem_neighborFinset] at hy
          exact Finset.mem_erase.mpr ⟨y.property, (mem_neighborFinset G x.val y.val).mpr hy⟩
        · intro y₁ _ y₂ _ h; exact Subtype.ext h
        · intro w hw; rcases Finset.mem_erase.mp hw with ⟨hwz, hwG⟩
          exact ⟨⟨w, hwz⟩, (mem_neighborFinset G₀ x ⟨w, hwz⟩).mpr ((mem_neighborFinset G x.val w).mp hwG), rfl⟩
      rw [hbij, Finset.card_erase_of_mem hz_in]
      have hpos : 0 < (G.neighborFinset x.val).card := Finset.card_pos.mpr ⟨z, hz_in⟩
      omega
    · rw [if_neg hzx, add_zero]
      refine Finset.card_bij (fun y _ => y.val) ?_ ?_ ?_
      · intro y hy; rw [mem_neighborFinset] at hy ⊢; exact hy
      · intro y₁ _ y₂ _ h; exact Subtype.ext h
      · intro w hw; rw [mem_neighborFinset] at hw
        have hwz : w ≠ z := fun h => hzx (h ▸ hw.symm)
        exact ⟨⟨w, hwz⟩, (mem_neighborFinset G₀ x ⟨w, hwz⟩).mpr hw, rfl⟩
  have hG₀_one_even : ∀ x : W, Even (G₀.degree x) ↔ x = ⟨d, hdW⟩ := by
    intro x
    have hd := hdeg_W x
    have hnot_zd : ¬G.Adj z d := fun h => by
      rcases hz_nb d h with h1 | h1 | h1
      · exact had h1.symm
      · exact hbd h1.symm
      · exact hcd h1.symm
    constructor
    · intro hx_ev
      by_cases hzx : G.Adj z x.val
      · exfalso
        rw [if_pos hzx] at hd
        rcases hz_nb x.val hzx with hx | hx | hx
        all_goals (
          have hm : x.val ∈ C1OrderedEvenMatching.evenVerts G := by rw [heq, hx]; simp
          rcases (Finset.mem_filter.mp hm).2 with ⟨r, hr⟩
          rcases hx_ev with ⟨s, hs⟩
          omega)
      · rw [if_neg hzx, add_zero] at hd
        have hm : x.val ∈ C1OrderedEvenMatching.evenVerts G :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd ▸ hx_ev⟩
        rw [heq] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with hx | hx | hx | hx
        · exact (hzx (hx ▸ h_za)).elim
        · exact (hzx (hx ▸ h_zb)).elim
        · exact (hzx (hx ▸ h_zc)).elim
        · exact Subtype.ext hx
    · rintro rfl
      rw [if_neg hnot_zd, add_zero] at hd
      have hm : d ∈ C1OrderedEvenMatching.evenVerts G := by rw [heq]; simp
      rw [hd]; exact (Finset.mem_filter.mp hm).2
  obtain ⟨L₀, hL₀_dec, hL₀_len, hL₀_d0, hL₀_o⟩ :=
    lovasz_one_even_list G₀ ⟨d, hdW⟩ ((hG₀_one_even ⟨d, hdW⟩).mpr rfl)
      (fun x hx => Nat.not_even_iff_odd.mp fun hev => hx ((hG₀_one_even x).mp hev))
  let emb : G₀ →g G := (SimpleGraph.Embedding.induce (G := G) W).toHom
  have hinj : Function.Injective emb := (SimpleGraph.Embedding.induce (G := G) W).injective
  let M := L₀.map (PathPiece.map emb hinj)
  have hM_len : M.length = Fintype.card W / 2 := by simp [M, hL₀_len]
  have hM_pd : PairwiseEdgeDisj M := hL₀_dec.1.map _ _
  have hM_u : edgeUnion M = G.edgeSet \ {s(z, a), s(z, b), s(z, c)} := by
    rw [edgeUnion_map, hL₀_dec.2]
    ext e
    simp only [Set.mem_image, Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨e₀, he₀, rfl⟩
      induction e₀ using Sym2.ind with
      | _ x y =>
        refine ⟨he₀, ?_⟩
        simp only [Sym2.map_mk, not_or]
        refine ⟨?_, ?_, ?_⟩
        all_goals (intro h; rw [Sym2.eq_iff] at h; rcases h with ⟨h1, _⟩ | ⟨_, h2⟩)
        · exact x.property h1
        · exact y.property h2
        · exact x.property h1
        · exact y.property h2
        · exact x.property h1
        · exact y.property h2
    · rintro ⟨heG, hnot⟩
      induction e using Sym2.ind with
      | _ x y =>
        simp only [not_or] at hnot
        have hxW : x ∈ W := by
          intro hxz; subst hxz
          rcases hz_nb y heG with rfl | rfl | rfl
          · exact hnot.1 rfl
          · exact hnot.2.1 rfl
          · exact hnot.2.2 rfl
        have hyW : y ∈ W := by
          intro hyz; subst hyz
          rcases hz_nb x heG.symm with rfl | rfl | rfl
          · exact hnot.1 Sym2.eq_swap
          · exact hnot.2.1 Sym2.eq_swap
          · exact hnot.2.2 Sym2.eq_swap
        exact ⟨s(⟨x, hxW⟩, ⟨y, hyW⟩), heG, rfl⟩
  have hM_ec_W : ∀ x : W, endCount M x.val = endCount L₀ x := fun x =>
    endCount_map_apply emb hinj L₀ x
  have hM_ec_z : endCount M z = 0 := by
    unfold endCount; rw [List.countP_eq_zero]
    intro Q hQ hdec; rw [decide_eq_true_iff] at hdec
    rcases List.mem_map.mp hQ with ⟨Q₀, _, rfl⟩
    dsimp only [PathPiece.map] at hdec
    rcases hdec with h | h
    · exact Q₀.fst.property h.symm
    · exact Q₀.snd.property h.symm
  -- Add the 2-edge path `Pazb := (a - z - b)`!
  let Pazb : PathPiece G :=
    ⟨a, b, Walk.cons h_za.symm (Walk.cons h_zb Walk.nil),
     Walk.IsPath.mk' (by simp [hab, hza.symm, hzb]), hab⟩
  have hPazb_e : Pazb.walk.toSubgraph.edgeSet = {s(z, a), s(z, b)} := by
    ext e; simp only [Pazb, Walk.mem_edges_toSubgraph, Walk.edges_cons, Walk.edges_nil,
      List.mem_cons, List.not_mem_nil, or_false, Set.mem_insert_iff, Set.mem_singleton_iff]
    rw [Sym2.eq_swap (a := a) (b := z)]
  let L₁ := Pazb :: M
  have hL₁_pd : PairwiseEdgeDisj L₁ := by
    rw [PairwiseEdgeDisj, List.pairwise_cons]
    refine ⟨?_, hM_pd⟩
    intro Q hQ; rw [hPazb_e, Set.disjoint_left]; intro e heP heQ
    have hm : e ∈ G.edgeSet \ {s(z, a), s(z, b), s(z, c)} :=
      hM_u ▸ Set.mem_iUnion₂.mpr ⟨Q, hQ, heQ⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at heP
    rcases heP with rfl | rfl
    · exact hm.2 (by simp)
    · exact hm.2 (by simp)
  have hL₁_u : edgeUnion L₁ = G.edgeSet \ {s(z, c)} := by
    rw [edgeUnion_cons, hPazb_e, hM_u]
    ext e
    simp only [Set.mem_union, Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ((rfl | rfl) | ⟨heG, hnot⟩)
      · refine ⟨h_za, fun h => ?_⟩
        rw [Sym2.eq_iff] at h; rcases h with ⟨_, h1⟩ | ⟨h1, _⟩; exact hac h1; exact hzc h1
      · refine ⟨h_zb, fun h => ?_⟩
        rw [Sym2.eq_iff] at h; rcases h with ⟨_, h1⟩ | ⟨h1, _⟩; exact hbc h1; exact hzc h1
      · exact ⟨heG, fun h => hnot (Or.inr (Or.inr h))⟩
    · rintro ⟨heG, hnot⟩
      by_cases h1 : e = s(z, a); · exact Or.inl (Or.inl h1)
      by_cases h2 : e = s(z, b); · exact Or.inl (Or.inr h2)
      exact Or.inr ⟨heG, by rintro (h | h | h); exact h1 h; exact h2 h; exact hnot h⟩
  have hL₁_ec_a : endCount L₁ a = 2 := by
    have h1 : endCount M a = 1 := by
      rw [hM_ec_W ⟨a, haW⟩]; exact hL₀_o ⟨a, haW⟩ (fun h => had (congrArg Subtype.val h))
    simp only [L₁, endCount_cons, Pazb, true_or, ↓reduceIte, h1]
  have hL₁_ec_b : endCount L₁ b = 2 := by
    have h1 : endCount M b = 1 := by
      rw [hM_ec_W ⟨b, hbW⟩]; exact hL₀_o ⟨b, hbW⟩ (fun h => hbd (congrArg Subtype.val h))
    simp only [L₁, endCount_cons, Pazb, or_true, ↓reduceIte, h1]
  have hL₁_ec_o : ∀ v : V, v ≠ a → v ≠ b → endCount L₁ v = endCount M v := by
    intro v hva hvb
    simp only [L₁, endCount_cons, Pazb, hva, hvb, or_self, ↓reduceIte, zero_add]
  -- Absorb `s(z, c)` at pivot `z`!
  have hzc_not : s(z, c) ∉ edgeUnion L₁ := by rw [hL₁_u]; simp
  have hc_pos : 1 ≤ endCount L₁ c := by
    rw [hL₁_ec_o c hac.symm hbc.symm, hM_ec_W ⟨c, hcW⟩, hL₀_o ⟨c, hcW⟩ (fun h => hcd (congrArg Subtype.val h))]
  have hnb_z : ∀ w : V, s(z, w) ∈ edgeUnion L₁ → 1 ≤ endCount L₁ w := by
    intro w hw
    rw [hL₁_u, Set.mem_sdiff, Set.mem_singleton_iff] at hw
    rcases hz_nb w hw.1 with rfl | rfl | rfl
    · rw [hL₁_ec_a]; omega
    · rw [hL₁_ec_b]; omega
    · exact (hw.2 rfl).elim
  obtain ⟨L₂, hL₂_len, hL₂_pd, hL₂_u, hL₂_z, hL₂_c, hL₂_o⟩ :=
    local_absorb_uncovered_edge L₁ hL₁_pd z c h_zc hzc_not hc_pos hnb_z
  have hL₂_edge : edgeUnion L₂ = G.edgeSet := by
    rw [hL₂_u, hL₁_u]
    ext e; simp only [Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff]
    constructor
    · rintro (rfl | ⟨heG, _⟩); exact h_zc; exact heG
    · intro heG; by_cases h : e = s(z, c); exact Or.inl h; exact Or.inr ⟨heG, h⟩
  have hL₂_len_le : L₂.length ≤ Fintype.card V / 2 := by
    rw [hL₂_len]; simp only [L₁, List.length_cons, hM_len]
    rcases heven with ⟨k, hk⟩
    omega
  refine ⟨L₂, ⟨⟨hL₂_pd, hL₂_edge⟩, ?_, ?_⟩, hL₂_len_le⟩
  · intro v hv_odd
    have hnot_ev : v ∉ C1OrderedEvenMatching.evenVerts G := fun hm =>
      (Nat.not_even_iff_odd.mpr hv_odd) (Finset.mem_filter.mp hm).2
    rw [heq] at hnot_ev
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot_ev
    rcases hnot_ev with ⟨hva, hvb, hvc, hvd⟩
    by_cases hvz : v = z
    · subst v; rw [hL₂_z, hL₁_ec_o z hza hzb, hM_ec_z]
    · rw [hL₂_o v hvz hvc, hL₁_ec_o v hva hvb, hM_ec_W ⟨v, hvz⟩]
      exact hL₀_o ⟨v, hvz⟩ (fun h => hvd (congrArg Subtype.val h))
  · intro v hv_ev
    have hm : v ∈ ({a, b, c, d} : Finset V) := by
      rw [← heq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv_ev⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with h | h | h | h
    · subst v; right; rw [hL₂_o a hza.symm hac, hL₁_ec_a]
    · subst v; right; rw [hL₂_o b hzb.symm hbc, hL₁_ec_b]
    · subst v; left
      rw [hL₁_ec_o c hac.symm hbc.symm, hM_ec_W ⟨c, hcW⟩,
          hL₀_o ⟨c, hcW⟩ (fun h => hcd (congrArg Subtype.val h))] at hL₂_c
      omega
    · subst v; left; rw [hL₂_o d hzd.symm hcd.symm, hL₁_ec_o d had.symm hbd.symm, hM_ec_W ⟨d, hdW⟩, hL₀_d0]

/-- Helper for `erdos_583_g_le_four_except_dense_K4`: closes the degree-3 odd neighbor subcase
without bloating the main theorem's elaboration heartbeats. -/
private lemma clean_even_K4_deg3_dispatch {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (heven : Even (Fintype.card V))
    {a b c d z : V}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (heq : C1OrderedEvenMatching.evenVerts G = {a, b, c, d})
    (hdz3 : G.degree z = 3)
    (hz_sub : ∀ w : V, G.Adj z w → w ∈ C1OrderedEvenMatching.evenVerts G) :
    ∃ L : List (PathPiece G), IsCleanDecomp G L ∧ L.length ≤ Fintype.card V / 2 := by
  classical
  have hnz_card : (G.neighborFinset z).card = 3 := by rw [G.card_neighborFinset_eq_degree, hdz3]
  have hnz_sub : G.neighborFinset z ⊆ {a, b, c, d} := fun w hw => by
    rw [← heq]; exact hz_sub w ((mem_neighborFinset G z w).mp hw)
  let Srem := ({a, b, c, d} : Finset V) \ G.neighborFinset z
  have hSrem_card : Srem.card = 1 := by
    have h4 : ({a, b, c, d} : Finset V).card = 4 := by
      rw [Finset.card_insert_of_notMem (by simp [hab, hac, had]),
          Finset.card_insert_of_notMem (by simp [hbc, hbd]), Finset.card_pair hcd]
    have hadd : Srem.card + (G.neighborFinset z).card = ({a, b, c, d} : Finset V).card :=
      Finset.card_sdiff_add_card_eq_card hnz_sub
    omega
  obtain ⟨d', hd'_eq⟩ := Finset.card_eq_one.mp hSrem_card
  have hd'_Srem : d' ∈ Srem := by rw [hd'_eq]; exact Finset.mem_singleton_self d'
  have hd'_mem : d' ∈ ({a, b, c, d} : Finset V) ∧ d' ∉ G.neighborFinset z :=
    Finset.mem_sdiff.mp hd'_Srem
  have hnz_eq : G.neighborFinset z = ({a, b, c, d} : Finset V).erase d' := by
    ext w; rw [Finset.mem_erase]
    constructor
    · intro hw; exact ⟨fun h => hd'_mem.2 (h ▸ hw), hnz_sub hw⟩
    · rintro ⟨hwd', hw4⟩
      by_contra hnot
      have hm : w ∈ Srem := Finset.mem_sdiff.mpr ⟨hw4, hnot⟩
      rw [hd'_eq, Finset.mem_singleton] at hm
      exact hwd' hm
  have hd'4 := hd'_mem.1
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd'4
  rcases hd'4 with rfl | rfl | rfl | rfl
  · refine clean_even_g_four_K4_of_deg3_odd_nb G heven (z := z) hbc hbd hab.symm hcd hac.symm had.symm ?_ ?_ ?_ ?_ ?_
    · rw [heq]; ext v; simp only [Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun h => by rcases h with rfl | rfl | rfl | rfl <;> simp, fun h => by rcases h with rfl | rfl | rfl | rfl <;> simp⟩
    · exact (mem_neighborFinset G z b).mp (by rw [hnz_eq]; simp [hab.symm])
    · exact (mem_neighborFinset G z c).mp (by rw [hnz_eq]; simp [hac.symm])
    · exact (mem_neighborFinset G z d).mp (by rw [hnz_eq]; simp [had.symm])
    · intro w hw; have hm := (mem_neighborFinset G z w).mpr hw
      rw [hnz_eq] at hm; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm.2 with rfl | rfl | rfl | rfl
      · exact (hm.1 rfl).elim
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
  · refine clean_even_g_four_K4_of_deg3_odd_nb G heven (z := z) hac had hab hcd hbc.symm hbd.symm ?_ ?_ ?_ ?_ ?_
    · rw [heq]; ext v; simp only [Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun h => by rcases h with rfl | rfl | rfl | rfl <;> simp, fun h => by rcases h with rfl | rfl | rfl | rfl <;> simp⟩
    · exact (mem_neighborFinset G z a).mp (by rw [hnz_eq]; simp [hab])
    · exact (mem_neighborFinset G z c).mp (by rw [hnz_eq]; simp [hbc.symm])
    · exact (mem_neighborFinset G z d).mp (by rw [hnz_eq]; simp [hbd.symm])
    · intro w hw; have hm := (mem_neighborFinset G z w).mpr hw
      rw [hnz_eq] at hm; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm.2 with rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · exact (hm.1 rfl).elim
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
  · refine clean_even_g_four_K4_of_deg3_odd_nb G heven (z := z) hab had hac hbd hbc hcd.symm ?_ ?_ ?_ ?_ ?_
    · rw [heq]; ext v; simp only [Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun h => by rcases h with rfl | rfl | rfl | rfl <;> simp, fun h => by rcases h with rfl | rfl | rfl | rfl <;> simp⟩
    · exact (mem_neighborFinset G z a).mp (by rw [hnz_eq]; simp [hac])
    · exact (mem_neighborFinset G z b).mp (by rw [hnz_eq]; simp [hbc])
    · exact (mem_neighborFinset G z d).mp (by rw [hnz_eq]; simp [hcd.symm])
    · intro w hw; have hm := (mem_neighborFinset G z w).mpr hw
      rw [hnz_eq] at hm; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm.2 with rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact (hm.1 rfl).elim
      · exact Or.inr (Or.inr rfl)
  · refine clean_even_g_four_K4_of_deg3_odd_nb G heven (z := z) hab hac had hbc hbd hcd heq ?_ ?_ ?_ ?_
    · exact (mem_neighborFinset G z a).mp (by rw [hnz_eq]; simp [had])
    · exact (mem_neighborFinset G z b).mp (by rw [hnz_eq]; simp [hbd])
    · exact (mem_neighborFinset G z c).mp (by rw [hnz_eq]; simp [hcd])
    · intro w hw; have hm := (mem_neighborFinset G z w).mpr hw
      rw [hnz_eq] at hm; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm.2 with rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
      · exact (hm.1 rfl).elim

/-- **Unified ALL-`Δ`, ALL-`n` `g ≤ 4` Theorem (`erdos_583_g_le_four_except_dense_K4`):**
For EVERY connected finite simple graph `G` (ARBITRARY `Δ`, BOTH even AND odd order!) with
`(evenVerts G).card ≤ 4`, Erdős #583 holds unconditionally UNLESS `G` is even-order with
`G[V_E] = K₄`, at least 2 odd neighbors of `K₄`, AND every odd neighbor `z` of `K₄` has
`≥ 3` neighbors in `K₄` and `deg_G(z) ≥ 5`! -/
theorem erdos_583_g_le_four_except_dense_K4 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hconn : G.Connected)
    (hg4 : (C1OrderedEvenMatching.evenVerts G).card ≤ 4)
    (hnot_dense : Even (Fintype.card V) →
      (C1OrderedEvenMatching.evenVerts G).card = 4 →
      (∀ u ∈ C1OrderedEvenMatching.evenVerts G, ∀ v ∈ C1OrderedEvenMatching.evenVerts G, u ≠ v → G.Adj u v) →
      (∃ z : V, Odd (G.degree z) ∧
        (∃ c ∈ C1OrderedEvenMatching.evenVerts G, G.Adj c z) ∧
        (∃ a ∈ C1OrderedEvenMatching.evenVerts G, ∃ b ∈ C1OrderedEvenMatching.evenVerts G,
          a ≠ b ∧ ¬G.Adj a z ∧ ¬G.Adj b z)) ∨
      (∃ z : V, ∀ u ∈ C1OrderedEvenMatching.evenVerts G, ∀ w : V, G.Adj u w →
        w ∈ C1OrderedEvenMatching.evenVerts G ∨ w = z) ∨
      (∃ z : V, Odd (G.degree z) ∧ G.degree z = 3 ∧
        ∀ w : V, G.Adj z w → w ∈ C1OrderedEvenMatching.evenVerts G)) :
    ∃ D : Finset G.Subgraph,
      (∀ H ∈ D, Erdos583.IsPathSubgraph H) ∧
      IsDecomposition G D ∧
      D.card ≤ ⌈(Fintype.card V : ℚ) / 2⌉₊ := by
  classical
  rcases Nat.even_or_odd (Fintype.card V) with heven | hodd
  · by_cases hK4 : (C1OrderedEvenMatching.evenVerts G).card = 4 ∧
        ∀ u ∈ C1OrderedEvenMatching.evenVerts G, ∀ v ∈ C1OrderedEvenMatching.evenVerts G, u ≠ v → G.Adj u v
    · rcases hK4 with ⟨hcard4, hclique⟩
      obtain ⟨a, ha⟩ := Finset.card_pos.mp (show 0 < (C1OrderedEvenMatching.evenVerts G).card by omega)
      let S₃ := (C1OrderedEvenMatching.evenVerts G).erase a
      have hS₃ : S₃.card = 3 := by rw [Finset.card_erase_of_mem ha]; omega
      obtain ⟨b, hb⟩ := Finset.card_pos.mp (show 0 < S₃.card by omega)
      let S₂ := S₃.erase b
      have hS₂ : S₂.card = 2 := by rw [Finset.card_erase_of_mem hb]; omega
      obtain ⟨c, hc⟩ := Finset.card_pos.mp (show 0 < S₂.card by omega)
      let S₁ := S₂.erase c
      have hS₁ : S₁.card = 1 := by rw [Finset.card_erase_of_mem hc]; omega
      obtain ⟨d, hd_eq⟩ := Finset.card_eq_one.mp hS₁
      have hd₁ : d ∈ S₁ := by rw [hd_eq]; exact Finset.mem_singleton_self d
      have hcd : c ≠ d := (Finset.mem_erase.mp hd₁).1.symm
      have hd₂ : d ∈ S₂ := (Finset.mem_erase.mp hd₁).2
      have hbd : b ≠ d := (Finset.mem_erase.mp hd₂).1.symm
      have hd₃ : d ∈ S₃ := (Finset.mem_erase.mp hd₂).2
      have had : a ≠ d := (Finset.mem_erase.mp hd₃).1.symm
      have hd_ev_m : d ∈ C1OrderedEvenMatching.evenVerts G := (Finset.mem_erase.mp hd₃).2
      have hbc : b ≠ c := (Finset.mem_erase.mp hc).1.symm
      have hc₃ : c ∈ S₃ := (Finset.mem_erase.mp hc).2
      have hac : a ≠ c := (Finset.mem_erase.mp hc₃).1.symm
      have hc_ev_m : c ∈ C1OrderedEvenMatching.evenVerts G := (Finset.mem_erase.mp hc₃).2
      have hab : a ≠ b := (Finset.mem_erase.mp hb).1.symm
      have hb_ev_m : b ∈ C1OrderedEvenMatching.evenVerts G := (Finset.mem_erase.mp hb).2
      have heq : C1OrderedEvenMatching.evenVerts G = {a, b, c, d} := by
        ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
        constructor
        · intro hx
          by_cases hxa : x = a; exact Or.inl hxa
          by_cases hxb : x = b; exact Or.inr (Or.inl hxb)
          by_cases hxc : x = c; exact Or.inr (Or.inr (Or.inl hxc))
          have hx1 : x ∈ S₁ := Finset.mem_erase.mpr ⟨hxc, Finset.mem_erase.mpr ⟨hxb, Finset.mem_erase.mpr ⟨hxa, hx⟩⟩⟩
          rw [hd_eq, Finset.mem_singleton] at hx1; exact Or.inr (Or.inr (Or.inr hx1))
        · rintro (rfl | rfl | rfl | rfl); exact ha; exact hb_ev_m; exact hc_ev_m; exact hd_ev_m
      have h_ab := hclique a ha b hb_ev_m hab
      have h_ac := hclique a ha c hc_ev_m hac
      have h_ad := hclique a ha d hd_ev_m had
      have h_bc := hclique b hb_ev_m c hc_ev_m hbc
      have h_bd := hclique b hb_ev_m d hd_ev_m hbd
      have h_cd := hclique c hc_ev_m d hd_ev_m hcd
      have hto_erdos : (∃ L : List (PathPiece G), IsCleanDecomp G L ∧ L.length ≤ Fintype.card V / 2) →
          ∃ D : Finset G.Subgraph, (∀ H ∈ D, Erdos583.IsPathSubgraph H) ∧
            IsDecomposition G D ∧ D.card ≤ ⌈(Fintype.card V : ℚ) / 2⌉₊ := by
        rintro ⟨L, hclean, hlen⟩
        obtain ⟨D, hP, hDec, hCard⟩ := hclean.1.toFinset_decomp
        refine ⟨D, hP, hDec, ?_⟩
        rw [ceil_div_two_eq]
        exact le_trans hCard (le_trans hlen (Nat.div_le_div_right (Nat.le_succ _)))
      rcases hnot_dense heven hcard4 hclique with hnonfull | hpendant | hdeg3
      · rcases hnonfull with ⟨z, hz_odd, ⟨c', hc', hc'z⟩, ⟨a', ha', b', hb', hab', hnaz, hnbz⟩⟩
        have hac' : a' ≠ c' := fun h => hnaz (h ▸ hc'z)
        have hbc' : b' ≠ c' := fun h => hnbz (h ▸ hc'z)
        let S' := (((C1OrderedEvenMatching.evenVerts G).erase a').erase b').erase c'
        have hS'_card : S'.card = 1 := by
          rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hbc'.symm, Finset.mem_erase.mpr ⟨hac'.symm, hc'⟩⟩),
              Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hab'.symm, hb'⟩),
              Finset.card_erase_of_mem ha']; omega
        obtain ⟨d', hd'_eq⟩ := Finset.card_eq_one.mp hS'_card
        have hd'_in : d' ∈ S' := by rw [hd'_eq]; exact Finset.mem_singleton_self d'
        have hcd' : c' ≠ d' := (Finset.mem_erase.mp hd'_in).1.symm
        have hbd' : b' ≠ d' := (Finset.mem_erase.mp (Finset.mem_erase.mp hd'_in).2).1.symm
        have had' : a' ≠ d' := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hd'_in).2).2).1.symm
        have hd'_ev : d' ∈ C1OrderedEvenMatching.evenVerts G :=
          (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hd'_in).2).2).2
        have heq' : C1OrderedEvenMatching.evenVerts G = {a', b', c', d'} := by
          ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
          constructor
          · intro hx
            by_cases h1 : x = a'; exact Or.inl h1
            by_cases h2 : x = b'; exact Or.inr (Or.inl h2)
            by_cases h3 : x = c'; exact Or.inr (Or.inr (Or.inl h3))
            have hx' : x ∈ S' := Finset.mem_erase.mpr ⟨h3, Finset.mem_erase.mpr ⟨h2, Finset.mem_erase.mpr ⟨h1, hx⟩⟩⟩
            rw [hd'_eq, Finset.mem_singleton] at hx'; exact Or.inr (Or.inr (Or.inr hx'))
          · rintro (rfl | rfl | rfl | rfl); exact ha'; exact hb'; exact hc'; exact hd'_ev
        exact hto_erdos (clean_even_g_four_K4_of_non_full_odd_nb G hab' hac' had' hbc' hbd' hcd'
          heq' (hclique a' ha' b' hb' hab') hc'z hz_odd hnaz hnbz
          (deg_pos_of_adj_gen (hclique d' hd'_ev a' ha' had'.symm)))
      · rcases hpendant with ⟨z, huniq_z⟩
        have hadj_z : ∀ u ∈ ({a, b, c, d} : Finset V), G.Adj u z := by
          intro u hu
          have hu_ev : Even (G.degree u) := by
            have hm : u ∈ C1OrderedEvenMatching.evenVerts G := by rw [heq]; exact hu
            exact (Finset.mem_filter.mp hm).2
          by_contra hnot
          have hns : G.neighborFinset u = ({a, b, c, d} : Finset V).erase u := by
            ext w; rw [mem_neighborFinset, Finset.mem_erase]
            constructor
            · intro huw
              have hw := huniq_z u (by rw [heq]; exact hu) w huw
              rw [heq] at hw
              rcases hw with hw4 | rfl
              · exact ⟨huw.ne.symm, hw4⟩
              · exact (hnot huw).elim
            · rintro ⟨hwu, hw4⟩
              exact hclique u (by rw [heq]; exact hu) w (by rw [heq]; exact hw4) hwu.symm
          have hcard3 : G.degree u = 3 := by
            rw [← G.card_neighborFinset_eq_degree, hns, Finset.card_erase_of_mem hu]
            have h4 : ({a, b, c, d} : Finset V).card = 4 := by
              rw [Finset.card_insert_of_notMem (by simp [hab, hac, had]),
                  Finset.card_insert_of_notMem (by simp [hbc, hbd]), Finset.card_pair hcd]
            omega
          rw [hcard3] at hu_ev; exact (Nat.not_even_iff_odd.mpr ⟨1, rfl⟩) hu_ev
        exact hto_erdos (clean_even_g_four_K4_of_pendant_K5 G heven hab hac had hbc hbd hcd heq
          h_ab h_ac h_ad h_bc h_bd h_cd
          (hadj_z a (by simp)) (hadj_z b (by simp)) (hadj_z c (by simp)) (hadj_z d (by simp))
          (fun u hu w huw => by
            have hw := huniq_z u (by rw [heq]; exact hu) w huw
            rw [heq] at hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw ⊢; tauto))
      · rcases hdeg3 with ⟨z, _, hdz3, hz_sub⟩
        exact hto_erdos (clean_even_K4_deg3_dispatch G heven hab hac had hbc hbd hcd heq hdz3 hz_sub)
    · refine erdos_583_even_g_le_four_ne_K4 G hconn heven hg4 ?_
      intro hcard4
      push Not at hK4
      exact hK4 hcard4
  · have hg5 : (Erdos583.C6LovaszExtremal.evenVerts G).card ≤ 5 := by
      change (C1OrderedEvenMatching.evenVerts G).card ≤ 5; omega
    exact erdos_583_odd_g_le_five_uncond G hodd hg5

end Erdos583.C6FanGeneral



