import C5G3AndCactus

/-!
# `HalfClean` Engine, All-`Δ` Odd & Even End-Cycle Lifts, and Eulerian / Cycle+Forest Cactus `PTree` (`C5TriFreeCactusPTree`)

Imports `C5G3AndCactus` (transitively `C5ForestCleanPair`, `C1OrderedEvenMatching`, `C5CleanPair`,
`C5BlockExt`, `C5BlockReduction`, `C6AllOdd`, `C6Api`).

Proves — **0 `sorry`, 0 warnings, 0 `maxHeartbeats`, strictly `[propext, Classical.choice, Quot.sound]`**,
across **ALL maximum degrees `Δ` (both `H1` and `H2`)**:

1. **`HalfClean` & `halfClean_implies_pTree` / `halfClean_implies_pTree_of_twoConnected`:**
   For ANY finite graph `B` (where every even-degree vertex has a neighbor; in particular any
   2-connected block `B`), if for every `B₀ ⊆ V_E(B)` there exists a clean decomposition `L` with
   `2 * (B₀ ∩ evenSupport B L).card ≤ B₀.card`, then **FULL `PTree B`** holds!
2. **`hasCleanPair_implies_halfClean` & `halfClean_of_evenForest`:**
   `HasCleanPair G → HalfClean G`, hence ALL `IsEvenForest` graphs satisfy `HalfClean` unconditionally.
3. **`halfClean_of_ordered_even_matching_lift` & `halfClean_of_leaf_even_edge`:**
   Master ordered semi-induced even-matching lift for `HalfClean` (with optional single external
   split vertex `ext_opt`), plus 1-step leaf peeling when `u ∉ B₀ ∨ v ∈ B₀`.
4. **`halfClean_of_odd_end_cycle_lift` (ALL `m ≥ 2`, ALL `Δ`):**
   Unconditional `HalfClean` lift for ANY odd end-cycle `C_{2m+1}` attached at ANY cut-vertex `v₀`
   of arbitrary degree in `G[V_E]` (via 4 zero-gap ordered matchings `M₁, M₂, M_B, M_C`).
5. **`halfClean_of_even_end_cycle_lift` (ALL `m ≥ 2`, ALL `Δ`):**
   Unconditional `HalfClean` lift for ANY even end-cycle `C_{2m}` attached at ANY cut-vertex `v₀`
   of arbitrary degree in `G[V_E]` (via 5 zero-gap ordered matchings `M_even, M_odd, M₁', M₁, M_split`).
6. **`halfClean_of_end_cycle_lift` (ALL `k ≥ 4`, ALL `Δ`):**
   Unified odd+even end-cycle `HalfClean` lift for ANY length `k ≥ 4`.
7. **`hasCleanPair_of_eulerian_triangleFreeCactus` & `pTree_of_eulerian_triangleFreeCactus`:**
   EVERY Eulerian (`∀ v, Even (G.degree v)`) triangle-free cactus satisfies BOTH `HasCleanPair`
   and (when 2-connected) FULL `PTree`!
8. **`halfClean_of_single_end_cycle_plus_forest` & `pTree_of_single_end_cycle_plus_forest`:**
   EVERY graph `G` (ALL `Δ`) whose `evenSubgraph G` consists of a single cycle `C_k` (`k ≥ 4`,
   even or odd!) with arbitrary trees attached at `v₀` (or any forest) satisfies `HalfClean G`
   and (when 2-connected) FULL `PTree G`!
-/

namespace Erdos583.C5TriFreeCactusPTree

open SimpleGraph
open Erdos583.C6Api
open Erdos583.C5BlockReduction
open Erdos583.C5BlockExt
open Erdos583.C6AllOdd
open Erdos583.C5CleanPair
open Erdos583.C1LocalPivot
open Erdos583.C1SemiMatching
open Erdos583.C1OrderedEvenMatching
open Erdos583.C5PyberClean
open Erdos583.C5ForestCleanPair
open Erdos583.C5G3AndCactus

/- ## Section 1: `HalfClean` Core Engine -/

/-- A graph `G` is **`HalfClean`** if for every subset `B₀ ⊆ V_E(G)` of even-degree vertices,
there exists a clean path decomposition `L` of `G` hitting at most half of `B₀`:
`2 * (B₀ ∩ evenSupport G L).card ≤ B₀.card`. -/
def HalfClean {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∀ B₀ : Finset V, (∀ v ∈ B₀, Even (G.degree v)) →
    ∃ L : List (PathPiece G), IsCleanDecomp G L ∧
      2 * (B₀ ∩ evenSupport G L).card ≤ B₀.card

/-- Every graph with a disjoint clean pair satisfies `HalfClean`. -/
theorem hasCleanPair_implies_halfClean {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hcp : HasCleanPair G) :
    HalfClean G := by
  obtain ⟨L₁, L₂, h1, h2, hdisj⟩ := hcp
  intro B₀ _
  have hdisj_B0 : Disjoint (B₀ ∩ evenSupport G L₁) (B₀ ∩ evenSupport G L₂) :=
    hdisj.mono Finset.inter_subset_right Finset.inter_subset_right
  have hsum_le : (B₀ ∩ evenSupport G L₁).card + (B₀ ∩ evenSupport G L₂).card ≤ B₀.card := by
    rw [← Finset.card_union_of_disjoint hdisj_B0]
    exact Finset.card_le_card (Finset.union_subset Finset.inter_subset_left Finset.inter_subset_left)
  by_cases hle : (B₀ ∩ evenSupport G L₁).card ≤ (B₀ ∩ evenSupport G L₂).card
  · exact ⟨L₁, h1, by omega⟩
  · exact ⟨L₂, h2, by omega⟩

/-- Every graph whose even-degree subgraph is a forest satisfies `HalfClean` (all `Δ`, zero exceptions!). -/
theorem halfClean_of_evenForest {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hfor : IsEvenForest G) :
    HalfClean G :=
  hasCleanPair_implies_halfClean (hasCleanPair_of_evenForest G hfor)

/-- Iterated internal-vertex splitting at a finset `A` of vertices with `endCount L w = 0`. -/
private lemma split_at_finset {W : Type*} [DecidableEq W] {B : SimpleGraph W}
    (A : Finset W) (hA_adj : ∀ w ∈ A, ∃ u : W, B.Adj w u)
    {L₀ : List (PathPiece B)} (hL₀ : IsPathListDecomp B L₀)
    (hA_zero : ∀ w ∈ A, endCount L₀ w = 0) :
    ∃ L : List (PathPiece B),
      IsPathListDecomp B L ∧
      (∀ w ∈ A, endCount L w = 2) ∧
      (∀ v : W, v ∉ A → endCount L v = endCount L₀ v) := by
  induction A using Finset.induction_on generalizing L₀ with
  | empty => exact ⟨L₀, hL₀, (fun _ h => nomatch h), fun _ _ => rfl⟩
  | @insert a s ha ih =>
    obtain ⟨u, hau⟩ := hA_adj a (Finset.mem_insert_self a s)
    obtain ⟨L₁, hL₁, hL₁a, hL₁ne⟩ :=
      exists_split_at_internal hL₀ hau (hA_zero a (Finset.mem_insert_self a s))
    have hs_adj : ∀ w ∈ s, ∃ u : W, B.Adj w u := fun w hw =>
      hA_adj w (Finset.mem_insert_of_mem hw)
    have hs_zero : ∀ w ∈ s, endCount L₁ w = 0 := by
      intro w hw
      have hwa : w ≠ a := fun h => ha (h ▸ hw)
      rw [hL₁ne w hwa]
      exact hA_zero w (Finset.mem_insert_of_mem hw)
    obtain ⟨L₂, hL₂, hL₂s, hL₂ne⟩ := ih hs_adj hL₁ hs_zero
    refine ⟨L₂, hL₂, ?_, ?_⟩
    · intro w hw
      rcases Finset.mem_insert.mp hw with rfl | hws
      · rw [hL₂ne w ha, hL₁a]
      · exact hL₂s w hws
    · intro v hv
      have hva : v ≠ a := fun h => hv (h ▸ Finset.mem_insert_self a s)
      have hvs : v ∉ s := fun h => hv (Finset.mem_insert_of_mem h)
      rw [hL₂ne v hvs, hL₁ne v hva]

/-- Clean split bound: splitting `L₀` internally at `{v ≠ y : Even (deg v) ∧ t v = 2 ∧ v ∉ S}`
yields `Φ + |B₀| ≤ (n - 1) + 2 * |B₀ ∩ S|` while preserving `endCount y`. -/
theorem clean_split_bound_pub {W : Type*} [Fintype W] [DecidableEq W]
    {B : SimpleGraph W} [DecidableRel B.Adj]
    (hpos_ev : ∀ v : W, Even (B.degree v) → ∃ u : W, B.Adj v u)
    {L₀ : List (PathPiece B)} (hclean : IsCleanDecomp B L₀)
    (y : W) (t : W → ℕ) (ht : ∀ v : W, v ≠ y → t v ≤ 2) :
    ∃ L : List (PathPiece B),
      IsPathListDecomp B L ∧
      endCount L y = endCount L₀ y ∧
      (∑ v ∈ Finset.univ.erase y, Nat.dist (endCount L v) (t v)) +
        ((Finset.univ.erase y).filter (fun v : W => Even (B.degree v) ∧ t v = 0)).card ≤
        (Finset.univ.erase y).card +
          2 * (((Finset.univ.erase y).filter (fun v : W => Even (B.degree v) ∧ t v = 0)) ∩
            evenSupport B L₀).card := by
  let B₀ := (Finset.univ.erase y).filter (fun v : W => Even (B.degree v) ∧ t v = 0)
  let S := evenSupport B L₀
  let A := (Finset.univ.erase y).filter (fun v : W => Even (B.degree v) ∧ t v = 2 ∧ v ∉ S)
  have hA_adj : ∀ w ∈ A, ∃ u : W, B.Adj w u := fun w hw =>
    hpos_ev w (Finset.mem_filter.mp hw).2.1
  have hA_zero : ∀ w ∈ A, endCount L₀ w = 0 := by
    intro w hw
    have hw' := (Finset.mem_filter.mp hw).2
    rcases hclean.2.2 w hw'.1 with h0 | h2
    · exact h0
    · exact absurd (mem_evenSupport.mpr ⟨hw'.1, h2⟩) hw'.2.2
  obtain ⟨L, hL, hLA, hLnotA⟩ := split_at_finset A hA_adj hclean.1 hA_zero
  have hy_notA : y ∉ A := fun h => (Finset.mem_erase.mp (Finset.mem_filter.mp h).1).1 rfl
  refine ⟨L, hL, hLnotA y hy_notA, ?_⟩
  have hpt : ∀ v ∈ Finset.univ.erase y,
      Nat.dist (endCount L v) (t v) + (if v ∈ B₀ then 1 else 0) ≤
        1 + (if v ∈ B₀ ∩ S then 2 else 0) := by
    intro v hv
    have hvy : v ≠ y := (Finset.mem_erase.mp hv).1
    have htv : t v ≤ 2 := ht v hvy
    by_cases hev : Even (B.degree v)
    · have ht_cases : t v = 0 ∨ t v = 1 ∨ t v = 2 := by omega
      rcases ht_cases with ht0 | ht1 | ht2
      · have hvB0 : v ∈ B₀ := Finset.mem_filter.mpr ⟨hv, hev, ht0⟩
        have hv_notA : v ∉ A := by simp [A, ht0]
        rw [hLnotA v hv_notA, ht0]
        by_cases hvS : v ∈ S
        · have hvBS : v ∈ B₀ ∩ S := Finset.mem_inter.mpr ⟨hvB0, hvS⟩
          have he2 : endCount L₀ v = 2 := (mem_evenSupport.mp hvS).2
          simp [hvB0, hvBS, he2, Nat.dist]
        · have hvBS : v ∉ B₀ ∩ S := fun h => hvS (Finset.mem_inter.mp h).2
          have he0 : endCount L₀ v = 0 := by
            rcases hclean.2.2 v hev with h0 | h2
            · exact h0
            · exact absurd (mem_evenSupport.mpr ⟨hev, h2⟩) hvS
          simp [hvB0, hvBS, he0, Nat.dist]
      · have hvB0 : v ∉ B₀ := by simp [B₀, ht1]
        have hvBS : v ∉ B₀ ∩ S := fun h => hvB0 (Finset.mem_inter.mp h).1
        have hv_notA : v ∉ A := by simp [A, ht1]
        rw [hLnotA v hv_notA, ht1]
        rcases hclean.2.2 v hev with h0 | h2
        · simp [hvB0, hvBS, h0, Nat.dist]
        · simp [hvB0, hvBS, h2, Nat.dist]
      · have hvB0 : v ∉ B₀ := by simp [B₀, ht2]
        have hvBS : v ∉ B₀ ∩ S := fun h => hvB0 (Finset.mem_inter.mp h).1
        have he2 : endCount L v = 2 := by
          by_cases hvS : v ∈ S
          · have hv_notA : v ∉ A := by simp [A, hvS]
            rw [hLnotA v hv_notA]
            exact (mem_evenSupport.mp hvS).2
          · exact hLA v (Finset.mem_filter.mpr ⟨hv, hev, ht2, hvS⟩)
        simp [hvB0, hvBS, he2, ht2, Nat.dist]
    · have hodd : Odd (B.degree v) := Nat.not_even_iff_odd.mp hev
      have hvB0 : v ∉ B₀ := by simp [B₀, hev]
      have hvBS : v ∉ B₀ ∩ S := fun h => hvB0 (Finset.mem_inter.mp h).1
      have hv_notA : v ∉ A := by simp [A, hev]
      rw [hLnotA v hv_notA, hclean.2.1 v hodd]
      simp only [hvB0, hvBS, ↓reduceIte, add_zero]
      unfold Nat.dist; omega
  have hsum := Finset.sum_le_sum hpt
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one] at hsum
  have hB0_sub : B₀ ⊆ Finset.univ.erase y := Finset.filter_subset _ _
  have hBS_sub : B₀ ∩ S ⊆ Finset.univ.erase y :=
    Finset.Subset.trans Finset.inter_subset_left hB0_sub
  have hsum_B0 : (∑ v ∈ Finset.univ.erase y, if v ∈ B₀ then (1 : ℕ) else 0) = B₀.card := by
    rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr hB0_sub, Finset.sum_const,
      smul_eq_mul, mul_one]
  have hsum_BS : (∑ v ∈ Finset.univ.erase y, if v ∈ B₀ ∩ S then (2 : ℕ) else 0) =
      2 * (B₀ ∩ S).card := by
    rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr hBS_sub, Finset.sum_const,
      smul_eq_mul, mul_comm]
  rw [hsum_B0, hsum_BS] at hsum
  exact hsum

/-- **Theorem 1 (`halfClean_implies_pTree` — ALL `Δ`!):**
Every graph `B` where every even-degree vertex has at least one neighbor and `HalfClean B` holds
satisfies **FULL `PTree B`**! -/
theorem halfClean_implies_pTree {W : Type*} [Fintype W] [DecidableEq W]
    {B : SimpleGraph W} [DecidableRel B.Adj]
    (hpos_ev : ∀ v : W, Even (B.degree v) → ∃ u : W, B.Adj v u)
    (hhc : HalfClean B) : PTree B := by
  intro y t ht
  set B₀ := (Finset.univ.erase y).filter (fun v : W => Even (B.degree v) ∧ t v = 0) with hB0_def
  have hB0_ev : ∀ v ∈ B₀, Even (B.degree v) := fun v hv => (Finset.mem_filter.mp hv).2.1
  obtain ⟨L₀, hclean, hhalf⟩ := hhc B₀ hB0_ev
  obtain ⟨L, hL, hLy, hbound⟩ := clean_split_bound_pub hpos_ev hclean y t ht
  rw [← hB0_def] at hbound
  have herase : (Finset.univ.erase y).card + 1 = Fintype.card W := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ y), Finset.card_univ]
    have hpos : 0 < Fintype.card W := Fintype.card_pos_iff.mpr ⟨y⟩
    omega
  have hey_le2 : endCount L₀ y ≤ 2 := by
    by_cases hev : Even (B.degree y)
    · rcases hclean.2.2 y hev with h0 | h2 <;> omega
    · rw [hclean.2.1 y (Nat.not_even_iff_odd.mp hev)]; omega
  refine ⟨L, hL, ?_, ?_⟩ <;> omega

/-- Corollary for 2-connected graphs: `HalfClean B → PTree B` (ALL `Δ`, both `H1` and `H2`!). -/
theorem halfClean_implies_pTree_of_twoConnected {W : Type*} [Fintype W] [DecidableEq W]
    {B : SimpleGraph W} [DecidableRel B.Adj]
    (h2c : IsTwoConnected B) (hhc : HalfClean B) : PTree B := by
  refine halfClean_implies_pTree (fun v _ => ?_) hhc
  have hcard : 2 ≤ Fintype.card W := by have := h2c.1; omega
  obtain ⟨u, huv⟩ := Fintype.exists_ne_of_one_lt_card hcard v
  obtain ⟨p⟩ := h2c.2.1 v u
  cases p with
  | nil => exact absurd rfl huv
  | @cons _ w _ hvw _ => exact ⟨w, hvw⟩

/-- Vertex set of a matching `M` as a finset. -/
def matchingVerts {V : Type*} [DecidableEq V] (M : List (V × V)) : Finset V :=
  (M.map Prod.fst).toFinset ∪ (M.map Prod.snd).toFinset

/-- Pivot set (first endpoints) of a matching `M` as a finset. -/
def matchingPivots {V : Type*} [DecidableEq V] (M : List (V × V)) : Finset V :=
  (M.map Prod.fst).toFinset

lemma mem_matchingVerts {V : Type*} [DecidableEq V] {M : List (V × V)} {v : V} :
    v ∈ matchingVerts M ↔ ∃ q ∈ M, v = q.1 ∨ v = q.2 := by
  simp only [matchingVerts, Finset.mem_union, List.mem_toFinset, List.mem_map]
  constructor
  · rintro (⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩)
    · exact ⟨q, hq, Or.inl rfl⟩
    · exact ⟨q, hq, Or.inr rfl⟩
  · rintro ⟨q, hq, rfl | rfl⟩
    · exact Or.inl ⟨q, hq, rfl⟩
    · exact Or.inr ⟨q, hq, rfl⟩

lemma mem_matchingPivots {V : Type*} [DecidableEq V] {M : List (V × V)} {v : V} :
    v ∈ matchingPivots M ↔ ∃ q ∈ M, v = q.1 := by
  simp only [matchingPivots, List.mem_toFinset, List.mem_map]
  constructor
  · rintro ⟨q, hq, rfl⟩; exact ⟨q, hq, rfl⟩
  · rintro ⟨q, hq, rfl⟩; exact ⟨q, hq, rfl⟩

/-- Deleting a disjoint matching `M` of even-even edges strictly reduces edge count (when `M ≠ []`),
makes all vertices of `M` odd, preserves all other degrees, and satisfies `evenSubgraph G' ≤ evenSubgraph G`. -/
lemma matching_delEdges_props {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (M : List (V × V)) (hM : IsDisjMatching G M) (hM_ne : M ≠ [])
    (heven_in : ∀ q ∈ M, Even (G.degree q.1) ∧ Even (G.degree q.2))
    [DecidableRel (delEdges G (matchingEdgeSet M)).Adj] :
    let G' := delEdges G (matchingEdgeSet M)
    G' ≤ G ∧
    G'.edgeFinset.card < G.edgeFinset.card ∧
    (∀ v ∈ matchingVerts M, Odd (G'.degree v)) ∧
    (∀ v ∉ matchingVerts M, G'.degree v = G.degree v) ∧
    evenSubgraph G' ≤ evenSubgraph G := by
  intro G'
  have hle : G' ≤ G := delEdges_le G _
  have hlt : G'.edgeFinset.card < G.edgeFinset.card := by
    cases M with
    | nil => exact absurd rfl hM_ne
    | cons q tl =>
      have hq_adj : G.Adj q.1 q.2 := hM.1 q (List.mem_cons_self ..)
      have hq_mem : s(q.1, q.2) ∈ matchingEdgeSet (q :: tl) :=
        ⟨q, List.mem_cons_self .., rfl⟩
      exact Finset.card_lt_card (Finset.ssubset_iff_of_subset
        (fun e he => by
          rw [mem_edgeFinset] at he ⊢
          exact SimpleGraph.edgeSet_mono hle he) |>.mpr
        ⟨s(q.1, q.2), mem_edgeFinset.mpr hq_adj, fun hm => by
          rw [mem_edgeFinset] at hm
          exact hm.2 hq_mem⟩)
  have hdeg_in : ∀ v ∈ matchingVerts M, G'.degree v + 1 = G.degree v := by
    intro v hv
    obtain ⟨q, hqM, hvq⟩ := mem_matchingVerts.mp hv
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hqM
    have hpair_adj : G.Adj M[i].1 M[i].2 := hM.1 M[i] (List.getElem_mem hi)
    -- Unique deleted incident edge at `v` is `s(M[i].1, M[i].2)`!
    let w : V := if v = M[i].1 then M[i].2 else M[i].1
    have hvw_adj : G.Adj v w := by
      rcases hvq with rfl | rfl
      · simpa [w] using hpair_adj
      · simp only [w, hpair_adj.ne.symm, ↓reduceIte]; exact hpair_adj.symm
    have hvw_del : s(v, w) ∈ matchingEdgeSet M := by
      refine ⟨M[i], List.getElem_mem hi, ?_⟩
      rcases hvq with rfl | rfl
      · simp [w]
      · simp only [w, hpair_adj.ne.symm, ↓reduceIte]; exact Sym2.eq_swap
    have hN_eq : G'.neighborFinset v = (G.neighborFinset v).erase w := by
      ext z
      simp only [mem_neighborFinset, Finset.mem_erase, G']
      change (G.Adj v z ∧ s(v, z) ∉ matchingEdgeSet M) ↔ z ≠ w ∧ G.Adj v z
      constructor
      · rintro ⟨hvz, hnot⟩
        refine ⟨fun hzw => hnot (hzw ▸ hvw_del), hvz⟩
      · rintro ⟨hzw, hvz⟩
        refine ⟨hvz, fun hmem => ?_⟩
        rcases hmem with ⟨r, hrM, heq⟩
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hrM
        have hij : i = j := by
          by_contra hne
          have hdisj := hM.2 i j hi hj hne
          simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at heq
          rcases hvq with rfl | rfl <;> rcases heq with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact hdisj.1 h1
          · exact hdisj.2.1 h1
          · exact hdisj.2.2.1 h1
          · exact hdisj.2.2.2 h1
        subst hij
        simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at heq
        rcases hvq with rfl | rfl <;> rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact hzw (by simp [w, h2])
        · exact hpair_adj.ne h1
        · exact hpair_adj.ne.symm h1
        · exact hzw (by simp [w, hpair_adj.ne.symm, h2])
    rw [← G'.card_neighborFinset_eq_degree, ← G.card_neighborFinset_eq_degree, hN_eq]
    have hw_mem : w ∈ G.neighborFinset v := (G.mem_neighborFinset v w).mpr hvw_adj
    have hcard := Finset.card_erase_add_one hw_mem
    exact hcard
  have hodd_in : ∀ v ∈ matchingVerts M, Odd (G'.degree v) := by
    intro v hv
    obtain ⟨q, hqM, hvq⟩ := mem_matchingVerts.mp hv
    have hev_v : Even (G.degree v) := by
      rcases hvq with rfl | rfl
      · exact (heven_in q hqM).1
      · exact (heven_in q hqM).2
    have h1 := hdeg_in v hv
    rcases hev_v with ⟨k, hk⟩
    exact ⟨k - 1, by omega⟩
  have hdeg_out : ∀ v ∉ matchingVerts M, G'.degree v = G.degree v := by
    intro v hv
    rw [← G'.card_neighborFinset_eq_degree, ← G.card_neighborFinset_eq_degree]
    congr 1; ext z
    simp only [mem_neighborFinset, G']
    change (G.Adj v z ∧ s(v, z) ∉ matchingEdgeSet M) ↔ G.Adj v z
    refine ⟨fun h => h.1, fun hvz => ⟨hvz, ?_⟩⟩
    rintro ⟨q, hqM, heq⟩
    simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at heq
    rcases heq with ⟨rfl, _⟩ | ⟨rfl, _⟩
    · exact hv (mem_matchingVerts.mpr ⟨q, hqM, Or.inl rfl⟩)
    · exact hv (mem_matchingVerts.mpr ⟨q, hqM, Or.inr rfl⟩)
  have hev_le : evenSubgraph G' ≤ evenSubgraph G := by
    intro u v ⟨huv', hu_ev', hv_ev'⟩
    have hu_out : u ∉ matchingVerts M := fun hu =>
      (Nat.not_even_iff_odd.mpr (hodd_in u hu)) hu_ev'
    have hv_out : v ∉ matchingVerts M := fun hv =>
      (Nat.not_even_iff_odd.mpr (hodd_in v hv)) hv_ev'
    exact ⟨hle huv', by rwa [← hdeg_out u hu_out], by rwa [← hdeg_out v hv_out]⟩
  exact ⟨hle, hlt, hodd_in, hdeg_out, hev_le⟩

/-- **Master `HalfClean` Ordered Even-Matching Lift (`halfClean_of_ordered_even_matching_lift`):**
Lifts a clean decomposition `L'` of `G' = G \ M` (satisfying the `HalfClean` bound on `B₀ \ V(M)`)
to a clean decomposition `L` of `G` satisfying `2 * (B₀ ∩ evenSupport G L).card ≤ B₀.card`,
allowing at most ONE optional external split vertex `ext_opt : Option V` (free if `e ∉ B₀`,
cost `+2` if `e ∈ B₀`)! -/
theorem halfClean_of_ordered_even_matching_lift {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (B₀ : Finset V) (hB₀_ev : ∀ v ∈ B₀, Even (G.degree v))
    (M : List (V × V)) (hM : IsDisjMatching G M) (hM_ne : M ≠ [])
    (heven_in : ∀ q ∈ M, Even (G.degree q.1) ∧ Even (G.degree q.2))
    (hSemi_py : ∀ (j i : ℕ) (hj : j < M.length) (hi : i < M.length),
      j < i → ¬G.Adj (M[i]).1 (M[j]).2)
    (ext_opt : Option V)
    (hext_spec : ∀ e, ext_opt = some e →
      e ∉ matchingVerts M ∧ Even (G.degree e) ∧
      ∃ u : V, (delEdges G (matchingEdgeSet M)).Adj e u)
    (hN_good : ∀ q ∈ M, ∀ w : V, G.Adj q.1 w → Even (G.degree w) →
      w ∈ matchingVerts M ∨ ext_opt = some w)
    [DecidableRel (delEdges G (matchingEdgeSet M)).Adj]
    (hhc' : HalfClean (delEdges G (matchingEdgeSet M)))
    (hcount : 2 * (B₀ ∩ matchingPivots M).card +
      (if ∃ e, ext_opt = some e ∧ e ∈ B₀ then 2 else 0) ≤ (B₀ ∩ matchingVerts M).card) :
    ∃ L : List (PathPiece G), IsCleanDecomp G L ∧
      2 * (B₀ ∩ evenSupport G L).card ≤ B₀.card := by
  classical
  let G' := delEdges G (matchingEdgeSet M)
  obtain ⟨_, _, hodd_in, hdeg_out, _⟩ := matching_delEdges_props G M hM hM_ne heven_in
  let B₀' := B₀ \ matchingVerts M
  have hB₀'_ev : ∀ v ∈ B₀', Even (G'.degree v) := by
    intro v hv
    have hvB := (Finset.mem_sdiff.mp hv).1
    have hvM := (Finset.mem_sdiff.mp hv).2
    rw [hdeg_out v hvM]
    exact hB₀_ev v hvB
  obtain ⟨L'₀, hcl'₀, hhalf'₀⟩ := hhc' B₀' hB₀'_ev
  change 2 * (B₀' ∩ evenSupport G' L'₀).card ≤ B₀'.card at hhalf'₀
  -- If `ext_opt = some e` and `endCount L'₀ e = 0`, split `L'₀` internally at `e`!
  have hex_L' : ∃ L' : List (PathPiece G'),
      IsCleanDecomp G' L' ∧
      (∀ e, ext_opt = some e → 1 ≤ endCount L' e) ∧
      2 * (B₀' ∩ evenSupport G' L').card ≤
        B₀'.card + (if ∃ e, ext_opt = some e ∧ e ∈ B₀ then 2 else 0) := by
    rcases Option.eq_none_or_eq_some ext_opt with hnone | ⟨e, hsome⟩
    · refine ⟨L'₀, hcl'₀, (fun e' h => by rw [hnone] at h; cases h), ?_⟩
      simp only [hnone, reduceCtorEq, false_and, exists_false, ↓reduceIte, add_zero]
      exact hhalf'₀
    · obtain ⟨he_notM, he_evG, u, heu⟩ := hext_spec e hsome
      have he_evG' : Even (G'.degree e) := by rw [hdeg_out e he_notM]; exact he_evG
      rcases hcl'₀.2.2 e he_evG' with he0 | he2
      · obtain ⟨L', hdec', he2', hoth'⟩ := exists_split_at_internal hcl'₀.1 heu he0
        have hcl' : IsCleanDecomp G' L' := by
          refine ⟨hdec', ?_, ?_⟩
          · intro v hv_odd
            have hve : v ≠ e := fun h => (Nat.not_even_iff_odd.mpr hv_odd) (h ▸ he_evG')
            rw [hoth' v hve]; exact hcl'₀.2.1 v hv_odd
          · intro v hv_ev
            by_cases hve : v = e
            · subst hve; exact Or.inr he2'
            · rw [hoth' v hve]; exact hcl'₀.2.2 v hv_ev
        refine ⟨L', hcl', fun e' he' => by
          rw [← Option.some.inj (hsome.symm.trans he')]; omega, ?_⟩
        have hsub : B₀' ∩ evenSupport G' L' ⊆ insert e (B₀' ∩ evenSupport G' L'₀) := by
          intro v hv
          by_cases hve : v = e
          · subst hve; exact Finset.mem_insert_self _ _
          · refine Finset.mem_insert_of_mem (Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hv).1, ?_⟩)
            have hvS := mem_evenSupport.mp (Finset.mem_inter.mp hv).2
            rw [hoth' v hve] at hvS
            exact mem_evenSupport.mpr hvS
        by_cases heB0 : e ∈ B₀
        · have hex_cond : ∃ e', ext_opt = some e' ∧ e' ∈ B₀ := ⟨e, hsome, heB0⟩
          rw [if_pos hex_cond]
          have hcard := Finset.card_le_card hsub
          have hcard2 := Finset.card_insert_le e (B₀' ∩ evenSupport G' L'₀)
          omega
        · have hnot_cond : ¬∃ e', ext_opt = some e' ∧ e' ∈ B₀ := by
            rintro ⟨e', he', he'B⟩
            rw [← Option.some.inj (hsome.symm.trans he')] at he'B
            exact heB0 he'B
          rw [if_neg hnot_cond, add_zero]
          have hsub2 : B₀' ∩ evenSupport G' L' ⊆ B₀' ∩ evenSupport G' L'₀ := by
            intro v hv
            have hvB' := (Finset.mem_inter.mp hv).1
            have hve : v ≠ e := fun h => heB0 (h ▸ (Finset.mem_sdiff.mp hvB').1)
            refine Finset.mem_inter.mpr ⟨hvB', ?_⟩
            have hvS := mem_evenSupport.mp (Finset.mem_inter.mp hv).2
            rw [hoth' v hve] at hvS
            exact mem_evenSupport.mpr hvS
          have hcard := Finset.card_le_card hsub2
          omega
      · refine ⟨L'₀, hcl'₀, fun e' he' => by
          rw [← Option.some.inj (hsome.symm.trans he')]; omega, ?_⟩
        omega
  obtain ⟨L', hcl', hext_pos, hhalf'⟩ := hex_L'
  -- Absorb `M` via `clean_absorb_ordered_even_matching_ext`!
  have hN_ext : ∀ q ∈ M, ∀ w : V, G.Adj q.1 w → Even (G.degree w) →
      (∃ r ∈ M, w = r.1 ∨ w = r.2) ∨ 1 ≤ endCount L' w := by
    intro q hq w hqw hw_ev
    rcases hN_good q hq w hqw hw_ev with hM_mem | hext
    · exact Or.inl (mem_matchingVerts.mp hM_mem)
    · exact Or.inr (hext_pos w hext)
  obtain ⟨L, hcl, _, hL_in, hL_out⟩ :=
    clean_absorb_ordered_even_matching_ext G M hM heven_in hSemi_py hcl' hN_ext
  refine ⟨L, hcl, ?_⟩
  -- Bound `(B₀ ∩ evenSupport G L).card ≤ (B₀' ∩ evenSupport G' L').card + (B₀ ∩ matchingPivots M).card`!
  have hsub_S : B₀ ∩ evenSupport G L ⊆ (B₀' ∩ evenSupport G' L') ∪ (B₀ ∩ matchingPivots M) := by
    intro v hv
    have hvB := (Finset.mem_inter.mp hv).1
    have hvS := mem_evenSupport.mp (Finset.mem_inter.mp hv).2
    by_cases hvM : v ∈ matchingVerts M
    · rw [Finset.mem_union]; right
      refine Finset.mem_inter.mpr ⟨hvB, ?_⟩
      obtain ⟨q, hqM, hvq⟩ := mem_matchingVerts.mp hvM
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hqM
      rcases hvq with rfl | rfl
      · exact mem_matchingPivots.mpr ⟨M[i], List.getElem_mem hi, rfl⟩
      · have h0 := (hL_in i hi).2
        have h2 := hvS.2
        omega
    · rw [Finset.mem_union]; left
      refine Finset.mem_inter.mpr ⟨Finset.mem_sdiff.mpr ⟨hvB, hvM⟩, ?_⟩
      have hv_all : ∀ q ∈ M, v ≠ q.1 ∧ v ≠ q.2 := by
        intro q hq
        exact ⟨fun h => hvM (mem_matchingVerts.mpr ⟨q, hq, Or.inl h⟩),
               fun h => hvM (mem_matchingVerts.mpr ⟨q, hq, Or.inr h⟩)⟩
      refine mem_evenSupport.mpr ⟨by rw [hdeg_out v hvM]; exact hvS.1, ?_⟩
      rw [← hL_out v hv_all]; exact hvS.2
  have hcard_S : (B₀ ∩ evenSupport G L).card ≤
      (B₀' ∩ evenSupport G' L').card + (B₀ ∩ matchingPivots M).card :=
    le_trans (Finset.card_le_card hsub_S) (Finset.card_union_le _ _)
  have hB0_split : B₀'.card + (B₀ ∩ matchingVerts M).card = B₀.card :=
    Finset.card_sdiff_add_card_inter B₀ (matchingVerts M)
  omega

/-- **Corollary (`halfClean_of_leaf_even_edge`):**
If `u` is a leaf of `evenSubgraph G` with unique even neighbor `v`, and `u ∉ B₀ ∨ v ∈ B₀`,
then `HalfClean (G \ {s(u, v)})` lifts immediately to `B₀`! -/
theorem halfClean_of_leaf_even_edge {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (B₀ : Finset V) (hB₀_ev : ∀ w ∈ B₀, Even (G.degree w))
    {u v : V} (huv : G.Adj u v) (hu_ev : Even (G.degree u)) (hv_ev : Even (G.degree v))
    (hleaf : ∀ w : V, G.Adj u w → Even (G.degree w) → w = v)
    (hcond : u ∉ B₀ ∨ v ∈ B₀)
    [DecidableRel (delEdges G (matchingEdgeSet [(u, v)])).Adj]
    (hhc' : HalfClean (delEdges G (matchingEdgeSet [(u, v)]))) :
    ∃ L : List (PathPiece G), IsCleanDecomp G L ∧
      2 * (B₀ ∩ evenSupport G L).card ≤ B₀.card := by
  have hM : IsDisjMatching G [(u, v)] := by
    refine ⟨fun q hq => by simp at hq; rwa [hq], ?_⟩
    intro i j hi hj hne
    simp at hi hj; omega
  refine halfClean_of_ordered_even_matching_lift G B₀ hB₀_ev [(u, v)] hM (by simp)
    (fun q hq => by simp at hq; rw [hq]; exact ⟨hu_ev, hv_ev⟩)
    (fun j i hj hi hlt => by simp at hj hi; omega)
    none (fun _ h => by cases h)
    (fun q hq w hqw hw_ev => by
      simp at hq; rw [hq] at hqw
      left; rw [hleaf w hqw hw_ev]
      exact mem_matchingVerts.mpr ⟨(u, v), List.mem_cons_self .., Or.inr rfl⟩)
    hhc' ?_
  simp only [reduceCtorEq, false_and, exists_false, ↓reduceIte, add_zero]
  have hP : matchingPivots [(u, v)] = {u} := by simp [matchingPivots]
  have hV : matchingVerts [(u, v)] = {u, v} := by simp [matchingVerts]
  rw [hP, hV]
  by_cases huB : u ∈ B₀
  · have hvB : v ∈ B₀ := hcond.resolve_left (not_not.mpr huB)
    have h1 : B₀ ∩ {u} = {u} := by ext x; simp [huB]
    have h2 : B₀ ∩ {u, v} = {u, v} := by
      ext x; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun h => h.2, fun h => ⟨h.elim (· ▸ huB) (· ▸ hvB), h⟩⟩
    rw [h1, h2, Finset.card_singleton, Finset.card_pair huv.ne]
  · have h1 : B₀ ∩ {u} = ∅ := by ext x; simp only [Finset.mem_inter, Finset.mem_singleton, Finset.notMem_empty, iff_false, not_and]; rintro hx rfl; exact huB hx
    rw [h1, Finset.card_empty]; omega

/- ## Section 2: Universal End-Cycle Lifts for `HalfClean` (ALL `k ≥ 4`, ALL `Δ`!) -/

/-- Convenience helper: arithmetic modulo `k` for `(i + 1) % k` and `(i + k - 1) % k`. -/
private lemma mod_sub_one_eq {k i : ℕ} (hi : 0 < i) (hik : i < k) :
    (i + k - 1) % k = i - 1 := by
  have h : i + k - 1 = (i - 1) + k := by omega
  rw [h, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

/-- Sum of `|B₀ ∩ S|` over a disjoint list of vertices mapped by an injection `v : Fin k → V`. -/
private lemma card_inter_image_finset {V : Type*} [DecidableEq V] {k : ℕ}
    (v : Fin k → V) (hv : Function.Injective v) (B₀ : Finset V) (I : Finset (Fin k)) :
    (B₀ ∩ I.image v).card = (I.filter (fun i => v i ∈ B₀)).card := by
  rw [← Finset.card_image_of_injective _ hv]
  congr 1; ext x
  simp only [Finset.mem_inter, Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨hxB, i, hiI, rfl⟩; exact ⟨i, ⟨hiI, hxB⟩, rfl⟩
  · rintro ⟨i, ⟨hiI, hiB⟩, rfl⟩; exact ⟨hiB, i, hiI, rfl⟩

/-- **Theorem 2A (`halfClean_of_odd_end_cycle_lift` — ALL `m ≥ 2`, ALL `Δ`!):**
For ANY odd end-cycle `v : Fin (2*m + 1) → V` (`m ≥ 2`) in `evenSubgraph G` with arbitrary
cut-vertex `v 0` (every `v i` for `i ≠ 0` has only `v (i-1)` and `v (i+1)` as even neighbors),
if every strict subgraph `H < G` with `evenSubgraph H ≤ evenSubgraph G` satisfies `HalfClean H`,
then **`HalfClean G`**! -/
theorem halfClean_of_odd_end_cycle_lift {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {m : ℕ} (hm : 2 ≤ m)
    (v : Fin (2 * m + 1) → V) (hv_inj : Function.Injective v)
    (hv_ev : ∀ i : Fin (2 * m + 1), Even (G.degree (v i)))
    (hv_adj : ∀ i : Fin (2 * m + 1),
      G.Adj (v i) (v ⟨(i.val + 1) % (2 * m + 1), Nat.mod_lt _ (by omega)⟩))
    (hv_deg2 : ∀ i : Fin (2 * m + 1), i.val ≠ 0 → ∀ w : V,
      G.Adj (v i) w → Even (G.degree w) →
      w = v ⟨i.val - 1, by omega⟩ ∨
      w = v ⟨(i.val + 1) % (2 * m + 1), Nat.mod_lt _ (by omega)⟩)
    (hIH : ∀ (H : SimpleGraph V) [DecidableRel H.Adj],
      H ≤ G → H.edgeFinset.card < G.edgeFinset.card →
      evenSubgraph H ≤ evenSubgraph G → HalfClean H) :
    HalfClean G := by
  classical
  let k := 2 * m + 1
  have hk_pos : 0 < k := by omega
  -- Helper: adjacency of `v ⟨a, _⟩` and `v ⟨b, _⟩` when `b = (a + 1) % k` or `a = (b + 1) % k`
  have hadj_succ : ∀ (a : ℕ) (ha : a < k),
      G.Adj (v ⟨a, ha⟩) (v ⟨(a + 1) % k, Nat.mod_lt _ hk_pos⟩) := fun a ha => hv_adj ⟨a, ha⟩
  have hadj_consec : ∀ (a : ℕ) (ha : a + 1 < k),
      G.Adj (v ⟨a, by omega⟩) (v ⟨a + 1, ha⟩) := by
    intro a ha
    have h := hadj_succ a (by omega)
    have hmod : (a + 1) % k = a + 1 := Nat.mod_eq_of_lt ha
    simpa [hmod] using h
  have hadj_wrap : G.Adj (v ⟨2 * m, by omega⟩) (v ⟨0, by omega⟩) := by
    have h := hadj_succ (2 * m) (by omega)
    have hmod : (2 * m + 1) % k = 0 := Nat.mod_self k
    simpa [hmod] using h
  -- Helper: non-adjacency of cycle vertices `i ≠ 0` to non-neighbors
  have hnot_adj_of_ne : ∀ (a b : ℕ) (ha : a < k) (hb : b < k),
      a ≠ 0 → b ≠ a - 1 → b ≠ (a + 1) % k → ¬G.Adj (v ⟨a, ha⟩) (v ⟨b, hb⟩) := by
    intro a b ha hb ha0 hb1 hb2 hadj
    rcases hv_deg2 ⟨a, ha⟩ ha0 (v ⟨b, hb⟩) hadj (hv_ev ⟨b, hb⟩) with heq | heq
    · exact hb1 (congrArg Fin.val (hv_inj heq))
    · exact hb2 (congrArg Fin.val (hv_inj heq))
  -- Helper: lift any index-pair matching `idxM : List (Fin k × Fin k)` with `a ≠ 0`!
  have lift_idxM : ∀ (B₀ : Finset V) (hB₀_ev : ∀ w ∈ B₀, Even (G.degree w))
      (idxM : List (Fin k × Fin k)) (hidxM_ne : idxM ≠ [])
      (hidxM_adj : ∀ q ∈ idxM, G.Adj (v q.1) (v q.2))
      (hidxM_disj : ∀ (i j : ℕ) (hi : i < idxM.length) (hj : j < idxM.length), i ≠ j →
        idxM[i].1 ≠ idxM[j].1 ∧ idxM[i].1 ≠ idxM[j].2 ∧
        idxM[i].2 ≠ idxM[j].1 ∧ idxM[i].2 ≠ idxM[j].2)
      (hidxM_no0 : ∀ q ∈ idxM, q.1.val ≠ 0)
      (hidxM_semi : ∀ (j i : ℕ) (hj : j < idxM.length) (hi : i < idxM.length), j < i →
        idxM[j].2.val ≠ idxM[i].1.val - 1 ∧
        idxM[j].2.val ≠ (idxM[i].1.val + 1) % k)
      (ext_idx : Option (Fin k))
      (hext_ok : ∀ e, ext_idx = some e →
        (∀ q ∈ idxM, e ≠ q.1 ∧ e ≠ q.2) ∧
        ∃ u : Fin k, G.Adj (v e) (v u) ∧
          (∀ q ∈ idxM, s(v e, v u) ≠ s(v q.1, v q.2)))
      (hN_ok : ∀ q ∈ idxM,
        ((∃ r ∈ idxM, (⟨q.1.val - 1, by omega⟩ : Fin k) = r.1 ∨ (⟨q.1.val - 1, by omega⟩ : Fin k) = r.2) ∨
          ext_idx = some ⟨q.1.val - 1, by omega⟩) ∧
        ((∃ r ∈ idxM, (⟨(q.1.val + 1) % k, Nat.mod_lt _ hk_pos⟩ : Fin k) = r.1 ∨
            (⟨(q.1.val + 1) % k, Nat.mod_lt _ hk_pos⟩ : Fin k) = r.2) ∨
          ext_idx = some ⟨(q.1.val + 1) % k, Nat.mod_lt _ hk_pos⟩))
      (hcnt : 2 * ((idxM.map Prod.fst).toFinset.filter (fun i => v i ∈ B₀)).card +
        (if ∃ e, ext_idx = some e ∧ v e ∈ B₀ then 2 else 0) ≤
        (((idxM.map Prod.fst).toFinset ∪ (idxM.map Prod.snd).toFinset).filter
          (fun i => v i ∈ B₀)).card),
      ∃ L : List (PathPiece G), IsCleanDecomp G L ∧
        2 * (B₀ ∩ evenSupport G L).card ≤ B₀.card := by
    intro B₀ hB₀_ev idxM hidxM_ne hidxM_adj hidxM_disj hidxM_no0 hidxM_semi
      ext_idx hext_ok hN_ok hcnt
    let M : List (V × V) := idxM.map (fun q => (v q.1, v q.2))
    have hM_ne : M ≠ [] := by simp [M, hidxM_ne]
    have hM_disj : IsDisjMatching G M := by
      refine ⟨?_, ?_⟩
      · intro q hq
        rcases List.mem_map.mp hq with ⟨p, hp, rfl⟩
        exact hidxM_adj p hp
      · intro i j hi hj hne
        simp only [M, List.length_map] at hi hj
        simp only [M, List.getElem_map]
        have hd := hidxM_disj i j hi hj hne
        exact ⟨fun h => hd.1 (hv_inj h), fun h => hd.2.1 (hv_inj h),
               fun h => hd.2.2.1 (hv_inj h), fun h => hd.2.2.2 (hv_inj h)⟩
    have hM_ev : ∀ q ∈ M, Even (G.degree q.1) ∧ Even (G.degree q.2) := by
      intro q hq
      rcases List.mem_map.mp hq with ⟨p, _, rfl⟩
      exact ⟨hv_ev p.1, hv_ev p.2⟩
    have hM_semi : ∀ (j i : ℕ) (hj : j < M.length) (hi : i < M.length),
        j < i → ¬G.Adj (M[i]).1 (M[j]).2 := by
      intro j i hj hi hlt
      simp only [M, List.length_map] at hj hi
      simp only [M, List.getElem_map]
      have hs := hidxM_semi j i hj hi hlt
      exact hnot_adj_of_ne (idxM[i]).1.val (idxM[j]).2.val (idxM[i]).1.isLt (idxM[j]).2.isLt
        (hidxM_no0 _ (List.getElem_mem hi)) hs.1 hs.2
    have hM_verts : matchingVerts M =
        ((idxM.map Prod.fst).toFinset ∪ (idxM.map Prod.snd).toFinset).image v := by
      ext x
      simp only [mem_matchingVerts, Finset.mem_image, Finset.mem_union,
        List.mem_toFinset, List.mem_map, M]
      constructor
      · rintro ⟨_, ⟨p, hp, rfl⟩, rfl | rfl⟩
        · exact ⟨p.1, Or.inl ⟨p, hp, rfl⟩, rfl⟩
        · exact ⟨p.2, Or.inr ⟨p, hp, rfl⟩, rfl⟩
      · rintro ⟨i, (⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩), rfl⟩
        · exact ⟨(v p.1, v p.2), ⟨p, hp, rfl⟩, Or.inl rfl⟩
        · exact ⟨(v p.1, v p.2), ⟨p, hp, rfl⟩, Or.inr rfl⟩
    have hM_pivs : matchingPivots M = (idxM.map Prod.fst).toFinset.image v := by
      ext x
      simp only [mem_matchingPivots, Finset.mem_image, List.mem_toFinset, List.mem_map, M]
      constructor
      · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩; exact ⟨p.1, ⟨p, hp, rfl⟩, rfl⟩
      · rintro ⟨i, ⟨p, hp, rfl⟩, rfl⟩; exact ⟨(v p.1, v p.2), ⟨p, hp, rfl⟩, rfl⟩
    let ext_opt : Option V := ext_idx.map v
    have hext_spec : ∀ e, ext_opt = some e →
        e ∉ matchingVerts M ∧ Even (G.degree e) ∧
        ∃ u : V, (delEdges G (matchingEdgeSet M)).Adj e u := by
      intro e he
      rcases Option.map_eq_some_iff.mp he with ⟨ei, hei, rfl⟩
      obtain ⟨hnot_ei, u, hu_adj, hu_not⟩ := hext_ok ei hei
      refine ⟨?_, hv_ev ei, v u, hu_adj, ?_⟩
      · intro hm
        obtain ⟨_, hqM, hve⟩ := mem_matchingVerts.mp hm
        rcases List.mem_map.mp hqM with ⟨p, hp, rfl⟩
        rcases hve with h1 | h2
        · exact (hnot_ei p hp).1 (hv_inj h1)
        · exact (hnot_ei p hp).2 (hv_inj h2)
      · rintro ⟨_, hqM, heq⟩
        rcases List.mem_map.mp hqM with ⟨p, hp, rfl⟩
        exact hu_not p hp heq
    have hN_good : ∀ q ∈ M, ∀ w : V, G.Adj q.1 w → Even (G.degree w) →
        w ∈ matchingVerts M ∨ ext_opt = some w := by
      intro q hq w hqw hw_ev
      rcases List.mem_map.mp hq with ⟨p, hp, rfl⟩
      rcases hv_deg2 p.1 (hidxM_no0 p hp) w hqw hw_ev with rfl | rfl
      · rcases (hN_ok p hp).1 with ⟨r, hr, hr_eq⟩ | hext
        · left
          rw [mem_matchingVerts]
          exact ⟨(v r.1, v r.2), List.mem_map.mpr ⟨r, hr, rfl⟩,
            hr_eq.elim (fun h => Or.inl (congrArg v h)) (fun h => Or.inr (congrArg v h))⟩
        · right; simp [ext_opt, hext]
      · rcases (hN_ok p hp).2 with ⟨r, hr, hr_eq⟩ | hext
        · left
          rw [mem_matchingVerts]
          exact ⟨(v r.1, v r.2), List.mem_map.mpr ⟨r, hr, rfl⟩,
            hr_eq.elim (fun h => Or.inl (congrArg v h)) (fun h => Or.inr (congrArg v h))⟩
        · right; simp [ext_opt, hext]; rfl
    obtain ⟨hle, hlt, _, _, hev_le⟩ := matching_delEdges_props G M hM_disj hM_ne hM_ev
    have hhc' : HalfClean (delEdges G (matchingEdgeSet M)) :=
      hIH (delEdges G (matchingEdgeSet M)) hle hlt hev_le
    have hcount_M : 2 * (B₀ ∩ matchingPivots M).card +
        (if ∃ e, ext_opt = some e ∧ e ∈ B₀ then 2 else 0) ≤ (B₀ ∩ matchingVerts M).card := by
      rw [hM_pivs, hM_verts, card_inter_image_finset v hv_inj, card_inter_image_finset v hv_inj]
      have hiff : (∃ e, ext_opt = some e ∧ e ∈ B₀) ↔ (∃ e, ext_idx = some e ∧ v e ∈ B₀) := by
        constructor
        · rintro ⟨e, he, heB⟩
          rcases Option.map_eq_some_iff.mp he with ⟨ei, hei, rfl⟩
          exact ⟨ei, hei, heB⟩
        · rintro ⟨ei, hei, heB⟩
          exact ⟨v ei, by simp [ext_opt, hei], heB⟩
      simp only [hiff]
      exact hcnt
    exact halfClean_of_ordered_even_matching_lift G B₀ hB₀_ev M hM_disj hM_ne hM_ev hM_semi
      ext_opt hext_spec hN_good hhc' hcount_M
  -- Now prove `HalfClean G` for arbitrary `B₀ ⊆ V_E(G)` using 4 matchings `M₁, M₂, M_B, M_C`!
  intro B₀ hB₀_ev
  -- Helper sets of indices in `Fin k`:
  let b : ℕ → ℕ := fun i => if h : i < k then (if v ⟨i, h⟩ ∈ B₀ then 1 else 0) else 0
  -- Build the 4 matchings:
  -- (1) `M₁`: `[(2i+2, 2i+1) for i < m-1] ++ [(2m-1, 2m)]` (no split, pivots `P₁`, non-pivots `Q₁`)
  let idxM₁ : List (Fin k × Fin k) :=
    (List.finRange (m - 1)).map (fun i =>
      (⟨2 * i.val + 2, by omega⟩, ⟨2 * i.val + 1, by omega⟩)) ++
    [(⟨2 * m - 1, by omega⟩, ⟨2 * m, by omega⟩)]
  -- (2) `M₂`: `[(2*(m-2-i)+1, 2*(m-2-i)+2) for i < m-1] ++ [(2m, 2m-1)]` (ext = `0`)
  let idxM₂ : List (Fin k × Fin k) :=
    (List.finRange (m - 1)).map (fun i =>
      (⟨2 * (m - 2 - i.val) + 1, by omega⟩, ⟨2 * (m - 2 - i.val) + 2, by omega⟩)) ++
    [(⟨2 * m, by omega⟩, ⟨2 * m - 1, by omega⟩)]
  -- (3) `M_B`: `[(2i+3, 2i+2) for i < m-1] ++ [(2m, 0)]` (no split, `1` outside)
  let idxMB : List (Fin k × Fin k) :=
    (List.finRange (m - 1)).map (fun i =>
      (⟨2 * i.val + 3, by omega⟩, ⟨2 * i.val + 2, by omega⟩)) ++
    [(⟨2 * m, by omega⟩, ⟨0, by omega⟩)]
  -- (4) `M_C`: mirror of `M_B`: `[(2*(m-1-i)-1? No: (k - (2i+3), k - (2i+2))) for i < m-1] ++ [(1, 0)]`
  -- Wait: `k - (2i+3) = 2m - 2 - 2i`, `k - (2i+2) = 2m - 1 - 2i`!
  let idxMC : List (Fin k × Fin k) :=
    (List.finRange (m - 1)).map (fun i =>
      (⟨2 * m - 2 - 2 * i.val, by omega⟩, ⟨2 * m - 1 - 2 * i.val, by omega⟩)) ++
    [(⟨1, by omega⟩, ⟨0, by omega⟩)]
  -- Define index finsets of pivots / non-pivots for counting!
  let EvIdx : Finset (Fin k) := Finset.univ.filter (fun i => 2 ≤ i.val ∧ i.val ≤ 2 * m - 2 ∧ i.val % 2 = 0)
  let OdIdx : Finset (Fin k) := Finset.univ.filter (fun i => 3 ≤ i.val ∧ i.val ≤ 2 * m - 1 ∧ i.val % 2 = 1)
  let cEv := (EvIdx.filter (fun i => v i ∈ B₀)).card
  let cOd := (OdIdx.filter (fun i => v i ∈ B₀)).card
  let b0 := if v ⟨0, by omega⟩ ∈ B₀ then 1 else 0
  let b1 := if v ⟨1, by omega⟩ ∈ B₀ then 1 else 0
  let blast := if v ⟨2 * m, by omega⟩ ∈ B₀ then 1 else 0
  -- Key finset-equality lemmas for `idxM₁`, `idxM₂`, `idxMB`, `idxMC`:
  have hM1_fst : (idxM₁.map Prod.fst).toFinset = insert ⟨2 * m - 1, by omega⟩ EvIdx := by
    ext x
    simp only [idxM₁, List.map_append, List.map_map, List.toFinset_append, Finset.mem_union,
      List.mem_toFinset, List.mem_map, List.mem_finRange, true_and, Function.comp_apply,
      List.map_cons, List.map_nil, List.toFinset_cons, List.toFinset_nil, Finset.mem_insert,
      Finset.notMem_empty, or_false, EvIdx, Finset.mem_filter, Finset.mem_univ]
    constructor
    · rintro (⟨i, hi⟩ | rfl)
      · right; rw [← hi]; dsimp; omega
      · left; rfl
    · rintro (rfl | ⟨h1, h2, h3⟩)
      · exact Or.inr rfl
      · left; refine ⟨⟨(x.val - 2) / 2, by omega⟩, Fin.ext (by dsimp; omega)⟩
  have hM1_snd : (idxM₁.map Prod.snd).toFinset =
      insert ⟨1, by omega⟩ (insert ⟨2 * m, by omega⟩ (OdIdx.erase ⟨2 * m - 1, by omega⟩)) := by
    ext x
    simp only [idxM₁, List.map_append, List.map_map, List.toFinset_append, Finset.mem_union,
      List.mem_toFinset, List.mem_map, List.mem_finRange, true_and, Function.comp_apply,
      List.map_cons, List.map_nil, List.toFinset_cons, List.toFinset_nil, Finset.mem_insert,
      Finset.notMem_empty, or_false, Finset.mem_erase, OdIdx, Finset.mem_filter, Finset.mem_univ]
    constructor
    · rintro (⟨i, hi⟩ | rfl)
      · by_cases hi0 : i.val = 0
        · left; rw [← hi]; exact Fin.ext (by dsimp; omega)
        · right; right; rw [← hi]
          refine ⟨fun h => by have := congrArg Fin.val h; dsimp at this; omega, by dsimp; omega⟩
      · right; left; rfl
    · rintro (rfl | rfl | ⟨hne, h1, h2, h3⟩)
      · left; exact ⟨⟨0, by omega⟩, Fin.ext (by dsimp)⟩
      · right; rfl
      · have hne_val : x.val ≠ 2 * m - 1 := fun h => hne (Fin.ext h)
        left; exact ⟨⟨(x.val - 1) / 2, by omega⟩, Fin.ext (by dsimp; omega)⟩
  have hM2_fst : (idxM₂.map Prod.fst).toFinset = (idxM₁.map Prod.snd).toFinset := by
    rw [hM1_snd]
    ext x
    simp only [idxM₂, List.map_append, List.map_map, List.toFinset_append, Finset.mem_union,
      List.mem_toFinset, List.mem_map, List.mem_finRange, true_and, Function.comp_apply,
      List.map_cons, List.map_nil, List.toFinset_cons, List.toFinset_nil, Finset.mem_insert,
      Finset.notMem_empty, or_false, Finset.mem_erase, OdIdx, Finset.mem_filter, Finset.mem_univ]
    constructor
    · rintro (⟨i, hi⟩ | rfl)
      · by_cases hi0 : m - 2 - i.val = 0
        · left; rw [← hi]; exact Fin.ext (by dsimp; omega)
        · right; right; rw [← hi]
          refine ⟨fun h => by have := congrArg Fin.val h; dsimp at this; omega, by dsimp; omega⟩
      · right; left; rfl
    · rintro (rfl | rfl | ⟨hne, h1, h2, h3⟩)
      · left; exact ⟨⟨m - 2, by omega⟩, Fin.ext (by dsimp; omega)⟩
      · right; rfl
      · have hne_val : x.val ≠ 2 * m - 1 := fun h => hne (Fin.ext h)
        left; exact ⟨⟨m - 2 - (x.val - 1) / 2, by omega⟩, Fin.ext (by dsimp; omega)⟩
  have hM2_snd : (idxM₂.map Prod.snd).toFinset = (idxM₁.map Prod.fst).toFinset := by
    rw [hM1_fst]
    ext x
    simp only [idxM₂, List.map_append, List.map_map, List.toFinset_append, Finset.mem_union,
      List.mem_toFinset, List.mem_map, List.mem_finRange, true_and, Function.comp_apply,
      List.map_cons, List.map_nil, List.toFinset_cons, List.toFinset_nil, Finset.mem_insert,
      Finset.notMem_empty, or_false, EvIdx, Finset.mem_filter, Finset.mem_univ]
    constructor
    · rintro (⟨i, hi⟩ | rfl)
      · right; rw [← hi]; dsimp; omega
      · left; rfl
    · rintro (rfl | ⟨h1, h2, h3⟩)
      · exact Or.inr rfl
      · left; exact ⟨⟨m - 2 - (x.val - 2) / 2, by omega⟩, Fin.ext (by dsimp; omega)⟩
  have hMB_fst : (idxMB.map Prod.fst).toFinset = insert ⟨2 * m, by omega⟩ OdIdx := by
    ext x
    simp only [idxMB, List.map_append, List.map_map, List.toFinset_append, Finset.mem_union,
      List.mem_toFinset, List.mem_map, List.mem_finRange, true_and, Function.comp_apply,
      List.map_cons, List.map_nil, List.toFinset_cons, List.toFinset_nil, Finset.mem_insert,
      Finset.notMem_empty, or_false, OdIdx, Finset.mem_filter, Finset.mem_univ]
    constructor
    · rintro (⟨i, hi⟩ | rfl)
      · right; rw [← hi]; dsimp; omega
      · left; rfl
    · rintro (rfl | ⟨h1, h2, h3⟩)
      · exact Or.inr rfl
      · left; exact ⟨⟨(x.val - 3) / 2, by omega⟩, Fin.ext (by dsimp; omega)⟩
  have hMB_snd : (idxMB.map Prod.snd).toFinset = insert ⟨0, by omega⟩ EvIdx := by
    ext x
    simp only [idxMB, List.map_append, List.map_map, List.toFinset_append, Finset.mem_union,
      List.mem_toFinset, List.mem_map, List.mem_finRange, true_and, Function.comp_apply,
      List.map_cons, List.map_nil, List.toFinset_cons, List.toFinset_nil, Finset.mem_insert,
      Finset.notMem_empty, or_false, EvIdx, Finset.mem_filter, Finset.mem_univ]
    constructor
    · rintro (⟨i, hi⟩ | rfl)
      · right; rw [← hi]; dsimp; omega
      · left; rfl
    · rintro (rfl | ⟨h1, h2, h3⟩)
      · exact Or.inr rfl
      · left; exact ⟨⟨(x.val - 2) / 2, by omega⟩, Fin.ext (by dsimp; omega)⟩
  have hMC_fst : (idxMC.map Prod.fst).toFinset = insert ⟨1, by omega⟩ EvIdx := by
    ext x
    simp only [idxMC, List.map_append, List.map_map, List.toFinset_append, Finset.mem_union,
      List.mem_toFinset, List.mem_map, List.mem_finRange, true_and, Function.comp_apply,
      List.map_cons, List.map_nil, List.toFinset_cons, List.toFinset_nil, Finset.mem_insert,
      Finset.notMem_empty, or_false, EvIdx, Finset.mem_filter, Finset.mem_univ]
    constructor
    · rintro (⟨i, hi⟩ | rfl)
      · right; rw [← hi]; dsimp; omega
      · left; rfl
    · rintro (rfl | ⟨h1, h2, h3⟩)
      · exact Or.inr rfl
      · left; exact ⟨⟨(2 * m - 2 - x.val) / 2, by omega⟩, Fin.ext (by dsimp; omega)⟩
  have hMC_snd : (idxMC.map Prod.snd).toFinset = insert ⟨0, by omega⟩ OdIdx := by
    ext x
    simp only [idxMC, List.map_append, List.map_map, List.toFinset_append, Finset.mem_union,
      List.mem_toFinset, List.mem_map, List.mem_finRange, true_and, Function.comp_apply,
      List.map_cons, List.map_nil, List.toFinset_cons, List.toFinset_nil, Finset.mem_insert,
      Finset.notMem_empty, or_false, OdIdx, Finset.mem_filter, Finset.mem_univ]
    constructor
    · rintro (⟨i, hi⟩ | rfl)
      · right; rw [← hi]; dsimp; omega
      · left; rfl
    · rintro (rfl | ⟨h1, h2, h3⟩)
      · exact Or.inr rfl
      · left; exact ⟨⟨(2 * m - 1 - x.val) / 2, by omega⟩, Fin.ext (by dsimp; omega)⟩
  -- Helper: cardinality of filter on disjoint union `A ∪ B`
  have card_filter_union : ∀ (A B : Finset (Fin k)), Disjoint A B →
      ((A ∪ B).filter (fun i => v i ∈ B₀)).card =
        (A.filter (fun i => v i ∈ B₀)).card + (B.filter (fun i => v i ∈ B₀)).card := by
    intro A B hAB
    rw [Finset.filter_union, Finset.card_union_of_disjoint
      (hAB.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
  have card_filter_insert : ∀ (a : Fin k) (A : Finset (Fin k)), a ∉ A →
      ((insert a A).filter (fun i => v i ∈ B₀)).card =
        (if v a ∈ B₀ then 1 else 0) + (A.filter (fun i => v i ∈ B₀)).card := by
    intro a A ha
    rw [Finset.filter_insert]
    split_ifs with h
    · rw [Finset.card_insert_of_notMem (fun hm => ha (Finset.mem_filter.mp hm).1)]; omega
    · omega
  -- Case split on `v 0 ∈ B₀`!
  by_cases h0B : v ⟨0, by omega⟩ ∈ B₀
  · -- `v 0 ∈ B₀` (`b0 = 1`): EITHER `M_B` OR `M_C` works with ZERO splits!
    have hMB_disj_sets : Disjoint (idxMB.map Prod.fst).toFinset (idxMB.map Prod.snd).toFinset := by
      rw [hMB_fst, hMB_snd, Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_insert, OdIdx, EvIdx, Finset.mem_filter, Finset.mem_univ, true_and] at hx1 hx2
      rcases hx1 with rfl | ⟨_, _, _⟩ <;> rcases hx2 with h2 | ⟨_, _, _⟩
      · have := congrArg Fin.val h2; dsimp at this; omega
      · dsimp at *; omega
      · subst h2; dsimp at *; omega
      · omega
    have hMC_disj_sets : Disjoint (idxMC.map Prod.fst).toFinset (idxMC.map Prod.snd).toFinset := by
      rw [hMC_fst, hMC_snd, Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_insert, OdIdx, EvIdx, Finset.mem_filter, Finset.mem_univ, true_and] at hx1 hx2
      rcases hx1 with rfl | ⟨_, _, _⟩ <;> rcases hx2 with h2 | ⟨_, _, _⟩
      · have := congrArg Fin.val h2; dsimp at this; omega
      · dsimp at *; omega
      · subst h2; dsimp at *; omega
      · omega
    have hMB_fst_c : ((idxMB.map Prod.fst).toFinset.filter (fun i => v i ∈ B₀)).card = blast + cOd := by
      rw [hMB_fst, card_filter_insert _ _ (by simp [OdIdx])]
    have hMB_snd_c : ((idxMB.map Prod.snd).toFinset.filter (fun i => v i ∈ B₀)).card = 1 + cEv := by
      rw [hMB_snd, card_filter_insert _ _ (by simp [EvIdx]), if_pos h0B]
    have hMC_fst_c : ((idxMC.map Prod.fst).toFinset.filter (fun i => v i ∈ B₀)).card = b1 + cEv := by
      rw [hMC_fst, card_filter_insert _ _ (by simp [EvIdx])]
    have hMC_snd_c : ((idxMC.map Prod.snd).toFinset.filter (fun i => v i ∈ B₀)).card = 1 + cOd := by
      rw [hMC_snd, card_filter_insert _ _ (by simp [OdIdx]), if_pos h0B]
    by_cases hMB_ok : blast + cOd ≤ 1 + cEv
    · -- Use `M_B`!
      have hMB_len : idxMB.length = m := by simp [idxMB]; omega
      have hMB_get : ∀ (i : ℕ) (hi : i < idxMB.length),
          idxMB[i] = if h : i < m - 1 then
            (⟨2 * i + 3, by omega⟩, ⟨2 * i + 2, by omega⟩)
          else (⟨2 * m, by omega⟩, ⟨0, by omega⟩) := by
        intro i hi
        dsimp only [idxMB]
        by_cases h : i < m - 1
        · rw [List.getElem_append_left (by simp; omega), List.getElem_map, List.getElem_finRange]
          simp [h]
        · rw [List.getElem_append_right (by simp; omega)]
          simp [h]
      refine lift_idxM B₀ hB₀_ev idxMB (by simp [idxMB]) ?_ ?_ ?_ ?_ none (fun _ h => by cases h) ?_ ?_
      · intro q hq
        simp only [idxMB, List.mem_append, List.mem_map, List.mem_finRange, true_and,
          List.mem_singleton] at hq
        rcases hq with ⟨i, rfl⟩ | rfl
        · exact (hadj_consec (2 * i.val + 2) (by omega)).symm
        · exact hadj_wrap
      · intro i j hi hj hne
        rw [hMB_get i hi, hMB_get j hj]
        split_ifs <;> refine ⟨?_, ?_, ?_, ?_⟩ <;> intro heq <;>
          have := congrArg Fin.val heq <;> dsimp at this <;> omega
      · intro q hq
        simp only [idxMB, List.mem_append, List.mem_map, List.mem_finRange, true_and,
          List.mem_singleton] at hq
        rcases hq with ⟨i, rfl⟩ | rfl <;> dsimp <;> omega
      · intro j i hj hi hlt
        rw [hMB_get i hi, hMB_get j hj]
        split_ifs <;> dsimp <;> constructor
        · omega
        · rw [Nat.mod_eq_of_lt (by omega)]; omega
        · omega
        · rw [Nat.mod_self]; omega
        · omega
        · omega
        · omega
        · omega
      · intro q hq
        simp only [idxMB, List.mem_append, List.mem_map, List.mem_finRange, true_and,
          List.mem_singleton] at hq
        have hmem_MB : ∀ a : Fin k, a.val ≠ 1 → ∃ r ∈ idxMB, a = r.1 ∨ a = r.2 := by
          intro a ha1
          have h1 : a ∈ (idxMB.map Prod.fst).toFinset ∪ (idxMB.map Prod.snd).toFinset := by
            rw [hMB_fst, hMB_snd]
            simp only [Finset.mem_union, Finset.mem_insert, OdIdx, EvIdx, Finset.mem_filter,
              Finset.mem_univ, true_and]
            by_cases ha0 : a.val = 0
            · exact Or.inr (Or.inl (Fin.ext ha0))
            · by_cases ha2m : a.val = 2 * m
              · exact Or.inl (Or.inl (Fin.ext ha2m))
              · by_cases hpar : a.val % 2 = 0
                · exact Or.inr (Or.inr ⟨by omega, by omega, hpar⟩)
                · exact Or.inl (Or.inr ⟨by omega, by omega, by omega⟩)
          simp only [Finset.mem_union, List.mem_toFinset, List.mem_map] at h1
          rcases h1 with ⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩
          · exact ⟨r, hr, Or.inl rfl⟩
          · exact ⟨r, hr, Or.inr rfl⟩
        rcases hq with ⟨i, rfl⟩ | rfl
        · exact ⟨Or.inl (hmem_MB _ (by dsimp; omega)),
                 Or.inl (hmem_MB _ (by dsimp; rw [Nat.mod_eq_of_lt (by omega)]; omega))⟩
        · exact ⟨Or.inl (hmem_MB _ (by dsimp; omega)),
                 Or.inl (hmem_MB _ (by dsimp; rw [Nat.mod_self]; omega))⟩
      · simp only [reduceCtorEq, false_and, exists_false, ↓reduceIte, add_zero]
        rw [card_filter_union _ _ hMB_disj_sets, hMB_fst_c, hMB_snd_c]
        omega
    · -- Use `M_C`! (`b1 + cEv ≤ 1 + cOd` since `blast + cOd ≥ 2 + cEv` and `b1, blast ≤ 1`!)
      have hMC_ok : b1 + cEv ≤ 1 + cOd := by dsimp [b1, blast] at *; split_ifs at * <;> omega
      have hMC_len : idxMC.length = m := by simp [idxMC]; omega
      have hMC_get : ∀ (i : ℕ) (hi : i < idxMC.length),
          idxMC[i] = if h : i < m - 1 then
            (⟨2 * m - 2 - 2 * i, by omega⟩, ⟨2 * m - 1 - 2 * i, by omega⟩)
          else (⟨1, by omega⟩, ⟨0, by omega⟩) := by
        intro i hi
        dsimp only [idxMC]
        by_cases h : i < m - 1
        · rw [List.getElem_append_left (by simp; omega), List.getElem_map, List.getElem_finRange]
          simp [h]
        · rw [List.getElem_append_right (by simp; omega)]
          simp [h]
      refine lift_idxM B₀ hB₀_ev idxMC (by simp [idxMC]) ?_ ?_ ?_ ?_ none (fun _ h => by cases h) ?_ ?_
      · intro q hq
        simp only [idxMC, List.mem_append, List.mem_map, List.mem_finRange, true_and,
          List.mem_singleton] at hq
        rcases hq with ⟨i, rfl⟩ | rfl
        · have h := hadj_consec (2 * m - 2 - 2 * i.val) (by omega)
          have heq : 2 * m - 2 - 2 * i.val + 1 = 2 * m - 1 - 2 * i.val := by omega
          simpa [heq] using h
        · exact (hadj_consec 0 (by omega)).symm
      · intro i j hi hj hne
        rw [hMC_get i hi, hMC_get j hj]
        split_ifs <;> refine ⟨?_, ?_, ?_, ?_⟩ <;> intro heq <;>
          have := congrArg Fin.val heq <;> dsimp at this <;> omega
      · intro q hq
        simp only [idxMC, List.mem_append, List.mem_map, List.mem_finRange, true_and,
          List.mem_singleton] at hq
        rcases hq with ⟨i, rfl⟩ | rfl <;> dsimp <;> omega
      · intro j i hj hi hlt
        rw [hMC_get i hi, hMC_get j hj]
        split_ifs <;> dsimp <;> constructor
        · omega
        · rw [Nat.mod_eq_of_lt (by omega)]; omega
        · omega
        · rw [Nat.mod_eq_of_lt (by omega)]; omega
        · omega
        · omega
        · omega
        · omega
      · intro q hq
        simp only [idxMC, List.mem_append, List.mem_map, List.mem_finRange, true_and,
          List.mem_singleton] at hq
        have hmem_MC : ∀ a : Fin k, a.val ≠ 2 * m → ∃ r ∈ idxMC, a = r.1 ∨ a = r.2 := by
          intro a ha2m
          have h1 : a ∈ (idxMC.map Prod.fst).toFinset ∪ (idxMC.map Prod.snd).toFinset := by
            rw [hMC_fst, hMC_snd]
            simp only [Finset.mem_union, Finset.mem_insert, OdIdx, EvIdx, Finset.mem_filter,
              Finset.mem_univ, true_and]
            by_cases ha0 : a.val = 0
            · exact Or.inr (Or.inl (Fin.ext ha0))
            · by_cases ha1 : a.val = 1
              · exact Or.inl (Or.inl (Fin.ext ha1))
              · by_cases hpar : a.val % 2 = 0
                · exact Or.inl (Or.inr ⟨by omega, by omega, hpar⟩)
                · exact Or.inr (Or.inr ⟨by omega, by omega, by omega⟩)
          simp only [Finset.mem_union, List.mem_toFinset, List.mem_map] at h1
          rcases h1 with ⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩
          · exact ⟨r, hr, Or.inl rfl⟩
          · exact ⟨r, hr, Or.inr rfl⟩
        rcases hq with ⟨i, rfl⟩ | rfl
        · exact ⟨Or.inl (hmem_MC _ (by dsimp; omega)),
                 Or.inl (hmem_MC _ (by dsimp; rw [Nat.mod_eq_of_lt (by omega)]; omega))⟩
        · exact ⟨Or.inl (hmem_MC _ (by dsimp; omega)),
                 Or.inl (hmem_MC _ (by dsimp; rw [Nat.mod_eq_of_lt (by omega)]; omega))⟩
      · simp only [reduceCtorEq, false_and, exists_false, ↓reduceIte, add_zero]
        rw [card_filter_union _ _ hMC_disj_sets, hMC_fst_c, hMC_snd_c]
        omega
  · -- `v 0 ∉ B₀`: EITHER `M₁` (no split) OR `M₂` (free split at `v 0 ∉ B₀`) works!
    have hM1_disj_sets : Disjoint (idxM₁.map Prod.fst).toFinset (idxM₁.map Prod.snd).toFinset := by
      rw [hM1_fst, hM1_snd, Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_insert, Finset.mem_erase, OdIdx, EvIdx, Finset.mem_filter,
        Finset.mem_univ, true_and] at hx1 hx2
      rcases hx1 with rfl | ⟨_, _, _⟩ <;> rcases hx2 with h2 | h2 | ⟨hne, _, _, _⟩
      · have := congrArg Fin.val h2; dsimp at this; omega
      · have := congrArg Fin.val h2; dsimp at this; omega
      · exact hne rfl
      · subst h2; dsimp at *; omega
      · subst h2; dsimp at *; omega
      · omega
    have hmem_M1_all : ∀ a : Fin k, a.val ≠ 0 → ∃ r ∈ idxM₁, a = r.1 ∨ a = r.2 := by
      intro a ha0
      have h1 : a ∈ (idxM₁.map Prod.fst).toFinset ∪ (idxM₁.map Prod.snd).toFinset := by
        rw [hM1_fst, hM1_snd]
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_erase, OdIdx, EvIdx,
          Finset.mem_filter, Finset.mem_univ, true_and]
        by_cases ha1 : a.val = 1
        · exact Or.inr (Or.inl (Fin.ext ha1))
        · by_cases ha2m : a.val = 2 * m
          · exact Or.inr (Or.inr (Or.inl (Fin.ext ha2m)))
          · by_cases ha2m1 : a.val = 2 * m - 1
            · exact Or.inl (Or.inl (Fin.ext ha2m1))
            · by_cases hpar : a.val % 2 = 0
              · exact Or.inl (Or.inr ⟨by omega, by omega, hpar⟩)
              · exact Or.inr (Or.inr (Or.inr ⟨fun h => ha2m1 (congrArg Fin.val h),
                  by omega, by omega, by omega⟩))
      simp only [Finset.mem_union, List.mem_toFinset, List.mem_map] at h1
      rcases h1 with ⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩
      · exact ⟨r, hr, Or.inl rfl⟩
      · exact ⟨r, hr, Or.inr rfl⟩
    by_cases hM1_le :
        ((idxM₁.map Prod.fst).toFinset.filter (fun i => v i ∈ B₀)).card ≤
        ((idxM₁.map Prod.snd).toFinset.filter (fun i => v i ∈ B₀)).card
    · -- Use `M₁`!
      have hM1_len : idxM₁.length = m := by simp [idxM₁]; omega
      have hM1_get : ∀ (i : ℕ) (hi : i < idxM₁.length),
          idxM₁[i] = if h : i < m - 1 then
            (⟨2 * i + 2, by omega⟩, ⟨2 * i + 1, by omega⟩)
          else (⟨2 * m - 1, by omega⟩, ⟨2 * m, by omega⟩) := by
        intro i hi
        dsimp only [idxM₁]
        by_cases h : i < m - 1
        · rw [List.getElem_append_left (by simp; omega), List.getElem_map, List.getElem_finRange]
          simp [h]
        · rw [List.getElem_append_right (by simp; omega)]
          simp [h]
      refine lift_idxM B₀ hB₀_ev idxM₁ (by simp [idxM₁]) ?_ ?_ ?_ ?_ none (fun _ h => by cases h) ?_ ?_
      · intro q hq
        simp only [idxM₁, List.mem_append, List.mem_map, List.mem_finRange, true_and,
          List.mem_singleton] at hq
        rcases hq with ⟨i, rfl⟩ | rfl
        · exact (hadj_consec (2 * i.val + 1) (by omega)).symm
        · have h := hadj_consec (2 * m - 1) (by omega)
          have heq : 2 * m - 1 + 1 = 2 * m := by omega
          simpa [heq] using h
      · intro i j hi hj hne
        rw [hM1_get i hi, hM1_get j hj]
        split_ifs <;> refine ⟨?_, ?_, ?_, ?_⟩ <;> intro heq <;>
          have := congrArg Fin.val heq <;> dsimp at this <;> omega
      · intro q hq
        simp only [idxM₁, List.mem_append, List.mem_map, List.mem_finRange, true_and,
          List.mem_singleton] at hq
        rcases hq with ⟨i, rfl⟩ | rfl <;> dsimp <;> omega
      · intro j i hj hi hlt
        rw [hM1_get i hi, hM1_get j hj]
        split_ifs <;> dsimp <;> constructor
        · omega
        · rw [Nat.mod_eq_of_lt (by omega)]; omega
        · omega
        · have : 2 * m - 1 + 1 = 2 * m := by omega
          rw [this, Nat.mod_eq_of_lt (by omega)]; omega
        · omega
        · omega
        · omega
        · omega
      · intro q hq
        simp only [idxM₁, List.mem_append, List.mem_map, List.mem_finRange, true_and,
          List.mem_singleton] at hq
        rcases hq with ⟨i, rfl⟩ | rfl
        · exact ⟨Or.inl (hmem_M1_all _ (by dsimp; omega)),
                 Or.inl (hmem_M1_all _ (by dsimp; rw [Nat.mod_eq_of_lt (by omega)]; omega))⟩
        · exact ⟨Or.inl (hmem_M1_all _ (by dsimp; omega)),
                 Or.inl (hmem_M1_all _ (by
                   dsimp
                   have h2m : 2 * m - 1 + 1 = 2 * m := by omega
                   rw [h2m, Nat.mod_eq_of_lt (by omega)]
                   omega))⟩
      · simp only [reduceCtorEq, false_and, exists_false, ↓reduceIte, add_zero]
        rw [card_filter_union _ _ hM1_disj_sets]
        omega
    · -- Use `M₂` with FREE external split at `v 0 ∉ B₀`!
      have hM2_len : idxM₂.length = m := by simp [idxM₂]; omega
      have hM2_get : ∀ (i : ℕ) (hi : i < idxM₂.length),
          idxM₂[i] = if h : i < m - 1 then
            (⟨2 * (m - 2 - i) + 1, by omega⟩, ⟨2 * (m - 2 - i) + 2, by omega⟩)
          else (⟨2 * m, by omega⟩, ⟨2 * m - 1, by omega⟩) := by
        intro i hi
        dsimp only [idxM₂]
        by_cases h : i < m - 1
        · rw [List.getElem_append_left (by simp; omega), List.getElem_map, List.getElem_finRange]
          simp [h]
        · rw [List.getElem_append_right (by simp; omega)]
          simp [h]
      have hmem_M2_all : ∀ a : Fin k, a.val ≠ 0 → ∃ r ∈ idxM₂, a = r.1 ∨ a = r.2 := by
        intro a ha0
        have h1 : a ∈ (idxM₂.map Prod.fst).toFinset ∪ (idxM₂.map Prod.snd).toFinset := by
          rw [hM2_fst, hM2_snd, Finset.union_comm]
          obtain ⟨r, hr, hr_eq⟩ := hmem_M1_all a ha0
          rcases hr_eq with rfl | rfl
          · exact Finset.mem_union_left _ (List.mem_toFinset.mpr (List.mem_map.mpr ⟨r, hr, rfl⟩))
          · exact Finset.mem_union_right _ (List.mem_toFinset.mpr (List.mem_map.mpr ⟨r, hr, rfl⟩))
        simp only [Finset.mem_union, List.mem_toFinset, List.mem_map] at h1
        rcases h1 with ⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩
        · exact ⟨r, hr, Or.inl rfl⟩
        · exact ⟨r, hr, Or.inr rfl⟩
      refine lift_idxM B₀ hB₀_ev idxM₂ (by simp [idxM₂]) ?_ ?_ ?_ ?_ (some ⟨0, by omega⟩) ?_ ?_ ?_
      · intro q hq
        simp only [idxM₂, List.mem_append, List.mem_map, List.mem_finRange, true_and,
          List.mem_singleton] at hq
        rcases hq with ⟨i, rfl⟩ | rfl
        · exact hadj_consec (2 * (m - 2 - i.val) + 1) (by omega)
        · have h := hadj_consec (2 * m - 1) (by omega)
          have heq : 2 * m - 1 + 1 = 2 * m := by omega
          have h' : G.Adj (v ⟨2 * m - 1, by omega⟩) (v ⟨2 * m, by omega⟩) := by simpa [heq] using h
          exact h'.symm
      · intro i j hi hj hne
        rw [hM2_get i hi, hM2_get j hj]
        split_ifs <;> refine ⟨?_, ?_, ?_, ?_⟩ <;> intro heq <;>
          have := congrArg Fin.val heq <;> dsimp at this <;> omega
      · intro q hq
        simp only [idxM₂, List.mem_append, List.mem_map, List.mem_finRange, true_and,
          List.mem_singleton] at hq
        rcases hq with ⟨i, rfl⟩ | rfl <;> dsimp <;> omega
      · intro j i hj hi hlt
        rw [hM2_get i hi, hM2_get j hj]
        split_ifs <;> dsimp <;> constructor
        · omega
        · rw [Nat.mod_eq_of_lt (by omega)]; omega
        · omega
        · rw [Nat.mod_self]; omega
        · omega
        · omega
        · omega
        · omega
      · intro e he
        have he_eq : e = ⟨0, by omega⟩ := (Option.some.inj he).symm
        subst he_eq
        refine ⟨?_, ⟨1, by omega⟩, hadj_consec 0 (by omega), ?_⟩
        · intro q hq
          simp only [idxM₂, List.mem_append, List.mem_map, List.mem_finRange, true_and,
            List.mem_singleton] at hq
          rcases hq with ⟨i, rfl⟩ | rfl <;> constructor <;> intro h <;>
            have := congrArg Fin.val h <;> dsimp at this <;> omega
        · intro q hq heq
          simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at heq
          have h0q : (⟨0, by omega⟩ : Fin k) = q.1 ∨ (⟨0, by omega⟩ : Fin k) = q.2 :=
            heq.elim (fun h => Or.inl (hv_inj h.1)) (fun h => Or.inr (hv_inj h.1))
          simp only [idxM₂, List.mem_append, List.mem_map, List.mem_finRange, true_and,
            List.mem_singleton] at hq
          rcases hq with ⟨i, rfl⟩ | rfl <;> rcases h0q with h | h <;>
            have := congrArg Fin.val h <;> dsimp at this <;> omega
      · intro q hq
        simp only [idxM₂, List.mem_append, List.mem_map, List.mem_finRange, true_and,
          List.mem_singleton] at hq
        rcases hq with ⟨i, rfl⟩ | rfl
        · constructor
          · by_cases hi0 : m - 2 - i.val = 0
            · right; congr 1; exact Fin.ext (by dsimp; omega)
            · left; exact hmem_M2_all _ (by dsimp; omega)
          · left; exact hmem_M2_all _ (by dsimp; rw [Nat.mod_eq_of_lt (by omega)]; omega)
        · exact ⟨Or.inl (hmem_M2_all _ (by dsimp; omega)),
                 Or.inr (by congr 1; exact Fin.ext (by dsimp; exact (Nat.mod_self k).symm))⟩
      · have hnot0 : ¬∃ e, some (⟨0, by omega⟩ : Fin k) = some e ∧ v e ∈ B₀ := by
          rintro ⟨e, he, heB⟩
          rw [← Option.some.inj he] at heB
          exact h0B heB
        rw [if_neg hnot0, add_zero, hM2_fst, hM2_snd, Finset.union_comm,
          card_filter_union _ _ hM1_disj_sets]
        omega

/-- **Theorem 2B (`halfClean_of_even_end_cycle_lift` — ALL `m ≥ 2`, ALL `Δ`!):**
For ANY even end-cycle `v : Fin (2*m) → V` (`m ≥ 2`) in `evenSubgraph G` with arbitrary
cut-vertex `v 0` (every `v i` for `i ≠ 0` has only `v (i-1)` and `v (i+1)` as even neighbors),
if every strict subgraph `H < G` with `evenSubgraph H ≤ evenSubgraph G` satisfies `HalfClean H`,
then **`HalfClean G`**! -/
theorem halfClean_of_even_end_cycle_lift {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {m : ℕ} (hm : 2 ≤ m)
    (v : Fin (2 * m) → V) (hv_inj : Function.Injective v)
    (hv_ev : ∀ i : Fin (2 * m), Even (G.degree (v i)))
    (hv_adj : ∀ i : Fin (2 * m),
      G.Adj (v i) (v ⟨(i.val + 1) % (2 * m), Nat.mod_lt _ (by omega)⟩))
    (hv_deg2 : ∀ i : Fin (2 * m), i.val ≠ 0 → ∀ w : V,
      G.Adj (v i) w → Even (G.degree w) →
      w = v ⟨i.val - 1, by omega⟩ ∨
      w = v ⟨(i.val + 1) % (2 * m), Nat.mod_lt _ (by omega)⟩)
    (hIH : ∀ (H : SimpleGraph V) [DecidableRel H.Adj],
      H ≤ G → H.edgeFinset.card < G.edgeFinset.card →
      evenSubgraph H ≤ evenSubgraph G → HalfClean H) :
    HalfClean G := by
  classical
  let k := 2 * m
  have hk_pos : 0 < k := by omega
  have hadj_succ : ∀ (a : ℕ) (ha : a < k),
      G.Adj (v ⟨a, ha⟩) (v ⟨(a + 1) % k, Nat.mod_lt _ hk_pos⟩) := fun a ha => hv_adj ⟨a, ha⟩
  have hadj_consec : ∀ (a : ℕ) (ha : a + 1 < k),
      G.Adj (v ⟨a, by omega⟩) (v ⟨a + 1, ha⟩) := by
    intro a ha
    have h := hadj_succ a (by omega)
    have hmod : (a + 1) % k = a + 1 := Nat.mod_eq_of_lt ha
    simpa [hmod] using h
  have hadj_wrap : G.Adj (v ⟨2 * m - 1, by omega⟩) (v ⟨0, by omega⟩) := by
    have h := hadj_succ (2 * m - 1) (by omega)
    have hmod : (2 * m - 1 + 1) % k = 0 := by
      have : 2 * m - 1 + 1 = k := by omega
      rw [this, Nat.mod_self]
    simpa [hmod] using h
  have hnot_adj_of_ne : ∀ (a b : ℕ) (ha : a < k) (hb : b < k),
      a ≠ 0 → b ≠ a - 1 → b ≠ (a + 1) % k → ¬G.Adj (v ⟨a, ha⟩) (v ⟨b, hb⟩) := by
    intro a b ha hb ha0 hb1 hb2 hadj
    rcases hv_deg2 ⟨a, ha⟩ ha0 (v ⟨b, hb⟩) hadj (hv_ev ⟨b, hb⟩) with heq | heq
    · exact hb1 (congrArg Fin.val (hv_inj heq))
    · exact hb2 (congrArg Fin.val (hv_inj heq))
  -- Master index-matching lift helper for `Fin k`:
  have lift_idxM : ∀ (B₀ : Finset V) (hB₀_ev : ∀ w ∈ B₀, Even (G.degree w))
      (idxM : List (Fin k × Fin k)) (hidxM_ne : idxM ≠ [])
      (hidxM_adj : ∀ q ∈ idxM, G.Adj (v q.1) (v q.2))
      (hidxM_disj : ∀ (i j : ℕ) (hi : i < idxM.length) (hj : j < idxM.length), i ≠ j →
        idxM[i].1 ≠ idxM[j].1 ∧ idxM[i].1 ≠ idxM[j].2 ∧
        idxM[i].2 ≠ idxM[j].1 ∧ idxM[i].2 ≠ idxM[j].2)
      (hidxM_no0 : ∀ q ∈ idxM, q.1.val ≠ 0)
      (hidxM_semi : ∀ (j i : ℕ) (hj : j < idxM.length) (hi : i < idxM.length), j < i →
        idxM[j].2.val ≠ idxM[i].1.val - 1 ∧
        idxM[j].2.val ≠ (idxM[i].1.val + 1) % k)
      (ext_idx : Option (Fin k))
      (hext_ok : ∀ e, ext_idx = some e →
        (∀ q ∈ idxM, e ≠ q.1 ∧ e ≠ q.2) ∧
        ∃ u : Fin k, G.Adj (v e) (v u) ∧
          (∀ q ∈ idxM, s(v e, v u) ≠ s(v q.1, v q.2)))
      (hN_ok : ∀ q ∈ idxM,
        ((∃ r ∈ idxM, (⟨q.1.val - 1, by omega⟩ : Fin k) = r.1 ∨ (⟨q.1.val - 1, by omega⟩ : Fin k) = r.2) ∨
          ext_idx = some ⟨q.1.val - 1, by omega⟩) ∧
        ((∃ r ∈ idxM, (⟨(q.1.val + 1) % k, Nat.mod_lt _ hk_pos⟩ : Fin k) = r.1 ∨
            (⟨(q.1.val + 1) % k, Nat.mod_lt _ hk_pos⟩ : Fin k) = r.2) ∨
          ext_idx = some ⟨(q.1.val + 1) % k, Nat.mod_lt _ hk_pos⟩))
      (hcnt : 2 * ((idxM.map Prod.fst).toFinset.filter (fun i => v i ∈ B₀)).card +
        (if ∃ e, ext_idx = some e ∧ v e ∈ B₀ then 2 else 0) ≤
        (((idxM.map Prod.fst).toFinset ∪ (idxM.map Prod.snd).toFinset).filter
          (fun i => v i ∈ B₀)).card),
      ∃ L : List (PathPiece G), IsCleanDecomp G L ∧
        2 * (B₀ ∩ evenSupport G L).card ≤ B₀.card := by
    intro B₀ hB₀_ev idxM hidxM_ne hidxM_adj hidxM_disj hidxM_no0 hidxM_semi
      ext_idx hext_ok hN_ok hcnt
    let M : List (V × V) := idxM.map (fun q => (v q.1, v q.2))
    have hM_ne : M ≠ [] := by simp [M, hidxM_ne]
    have hM_disj : IsDisjMatching G M := by
      refine ⟨?_, ?_⟩
      · intro q hq
        rcases List.mem_map.mp hq with ⟨p, hp, rfl⟩
        exact hidxM_adj p hp
      · intro i j hi hj hne
        simp only [M, List.length_map] at hi hj
        simp only [M, List.getElem_map]
        have hd := hidxM_disj i j hi hj hne
        exact ⟨fun h => hd.1 (hv_inj h), fun h => hd.2.1 (hv_inj h),
               fun h => hd.2.2.1 (hv_inj h), fun h => hd.2.2.2 (hv_inj h)⟩
    have hM_ev : ∀ q ∈ M, Even (G.degree q.1) ∧ Even (G.degree q.2) := by
      intro q hq
      rcases List.mem_map.mp hq with ⟨p, _, rfl⟩
      exact ⟨hv_ev p.1, hv_ev p.2⟩
    have hM_semi : ∀ (j i : ℕ) (hj : j < M.length) (hi : i < M.length),
        j < i → ¬G.Adj (M[i]).1 (M[j]).2 := by
      intro j i hj hi hlt
      simp only [M, List.length_map] at hj hi
      simp only [M, List.getElem_map]
      have hs := hidxM_semi j i hj hi hlt
      exact hnot_adj_of_ne (idxM[i]).1.val (idxM[j]).2.val (idxM[i]).1.isLt (idxM[j]).2.isLt
        (hidxM_no0 _ (List.getElem_mem hi)) hs.1 hs.2
    have hM_verts : matchingVerts M =
        ((idxM.map Prod.fst).toFinset ∪ (idxM.map Prod.snd).toFinset).image v := by
      ext x
      simp only [mem_matchingVerts, Finset.mem_image, Finset.mem_union,
        List.mem_toFinset, List.mem_map, M]
      constructor
      · rintro ⟨_, ⟨p, hp, rfl⟩, rfl | rfl⟩
        · exact ⟨p.1, Or.inl ⟨p, hp, rfl⟩, rfl⟩
        · exact ⟨p.2, Or.inr ⟨p, hp, rfl⟩, rfl⟩
      · rintro ⟨i, (⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩), rfl⟩
        · exact ⟨(v p.1, v p.2), ⟨p, hp, rfl⟩, Or.inl rfl⟩
        · exact ⟨(v p.1, v p.2), ⟨p, hp, rfl⟩, Or.inr rfl⟩
    have hM_pivs : matchingPivots M = (idxM.map Prod.fst).toFinset.image v := by
      ext x
      simp only [mem_matchingPivots, Finset.mem_image, List.mem_toFinset, List.mem_map, M]
      constructor
      · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩; exact ⟨p.1, ⟨p, hp, rfl⟩, rfl⟩
      · rintro ⟨i, ⟨p, hp, rfl⟩, rfl⟩; exact ⟨(v p.1, v p.2), ⟨p, hp, rfl⟩, rfl⟩
    let ext_opt : Option V := ext_idx.map v
    have hext_spec : ∀ e, ext_opt = some e →
        e ∉ matchingVerts M ∧ Even (G.degree e) ∧
        ∃ u : V, (delEdges G (matchingEdgeSet M)).Adj e u := by
      intro e he
      rcases Option.map_eq_some_iff.mp he with ⟨ei, hei, rfl⟩
      obtain ⟨hnot_ei, u, hu_adj, hu_not⟩ := hext_ok ei hei
      refine ⟨?_, hv_ev ei, v u, hu_adj, ?_⟩
      · intro hm
        obtain ⟨_, hqM, hve⟩ := mem_matchingVerts.mp hm
        rcases List.mem_map.mp hqM with ⟨p, hp, rfl⟩
        rcases hve with h1 | h2
        · exact (hnot_ei p hp).1 (hv_inj h1)
        · exact (hnot_ei p hp).2 (hv_inj h2)
      · rintro ⟨_, hqM, heq⟩
        rcases List.mem_map.mp hqM with ⟨p, hp, rfl⟩
        exact hu_not p hp heq
    have hN_good : ∀ q ∈ M, ∀ w : V, G.Adj q.1 w → Even (G.degree w) →
        w ∈ matchingVerts M ∨ ext_opt = some w := by
      intro q hq w hqw hw_ev
      rcases List.mem_map.mp hq with ⟨p, hp, rfl⟩
      rcases hv_deg2 p.1 (hidxM_no0 p hp) w hqw hw_ev with rfl | rfl
      · rcases (hN_ok p hp).1 with ⟨r, hr, hr_eq⟩ | hext
        · left
          rw [mem_matchingVerts]
          exact ⟨(v r.1, v r.2), List.mem_map.mpr ⟨r, hr, rfl⟩,
            hr_eq.elim (fun h => Or.inl (congrArg v h)) (fun h => Or.inr (congrArg v h))⟩
        · right; simp [ext_opt, hext]
      · rcases (hN_ok p hp).2 with ⟨r, hr, hr_eq⟩ | hext
        · left
          rw [mem_matchingVerts]
          exact ⟨(v r.1, v r.2), List.mem_map.mpr ⟨r, hr, rfl⟩,
            hr_eq.elim (fun h => Or.inl (congrArg v h)) (fun h => Or.inr (congrArg v h))⟩
        · right; simp [ext_opt, hext]; rfl
    obtain ⟨hle, hlt, _, _, hev_le⟩ := matching_delEdges_props G M hM_disj hM_ne hM_ev
    have hhc' : HalfClean (delEdges G (matchingEdgeSet M)) :=
      hIH (delEdges G (matchingEdgeSet M)) hle hlt hev_le
    have hcount_M : 2 * (B₀ ∩ matchingPivots M).card +
        (if ∃ e, ext_opt = some e ∧ e ∈ B₀ then 2 else 0) ≤ (B₀ ∩ matchingVerts M).card := by
      rw [hM_pivs, hM_verts, card_inter_image_finset v hv_inj, card_inter_image_finset v hv_inj]
      have hiff : (∃ e, ext_opt = some e ∧ e ∈ B₀) ↔ (∃ e, ext_idx = some e ∧ v e ∈ B₀) := by
        constructor
        · rintro ⟨e, he, heB⟩
          rcases Option.map_eq_some_iff.mp he with ⟨ei, hei, rfl⟩
          exact ⟨ei, hei, heB⟩
        · rintro ⟨ei, hei, heB⟩
          exact ⟨v ei, by simp [ext_opt, hei], heB⟩
      simp only [hiff]
      exact hcnt
    exact halfClean_of_ordered_even_matching_lift G B₀ hB₀_ev M hM_disj hM_ne hM_ev hM_semi
      ext_opt hext_spec hN_good hhc' hcount_M
  -- Now prove `HalfClean G` for arbitrary `B₀` using our 5 verified matchings!
  intro B₀ hB₀_ev
  let EvIdx : Finset (Fin k) := Finset.univ.filter (fun i => 2 ≤ i.val ∧ i.val ≤ 2 * m - 2 ∧ i.val % 2 = 0)
  let OdIdx : Finset (Fin k) := Finset.univ.filter (fun i => 3 ≤ i.val ∧ i.val ≤ 2 * m - 1 ∧ i.val % 2 = 1)
  have hEvOd_disj : Disjoint EvIdx OdIdx := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [EvIdx, OdIdx, Finset.mem_filter, Finset.mem_univ, true_and] at hx1 hx2
    omega
  let cEv := (EvIdx.filter (fun i => v i ∈ B₀)).card
  let cOd := (OdIdx.filter (fun i => v i ∈ B₀)).card
  let b0 := if v ⟨0, by omega⟩ ∈ B₀ then 1 else 0
  let b1 := if v ⟨1, by omega⟩ ∈ B₀ then 1 else 0
  let blast := if v ⟨2 * m - 1, by omega⟩ ∈ B₀ then 1 else 0
  have card_filter_union : ∀ (A B : Finset (Fin k)), Disjoint A B →
      ((A ∪ B).filter (fun i => v i ∈ B₀)).card =
        (A.filter (fun i => v i ∈ B₀)).card + (B.filter (fun i => v i ∈ B₀)).card := by
    intro A B hAB
    rw [Finset.filter_union, Finset.card_union_of_disjoint
      (hAB.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
  have card_filter_insert : ∀ (a : Fin k) (A : Finset (Fin k)), a ∉ A →
      ((insert a A).filter (fun i => v i ∈ B₀)).card =
        (if v a ∈ B₀ then 1 else 0) + (A.filter (fun i => v i ∈ B₀)).card := by
    intro a A ha
    rw [Finset.filter_insert]
    split_ifs with h
    · rw [Finset.card_insert_of_notMem (fun hm => ha (Finset.mem_filter.mp hm).1)]; omega
    · omega
  -- Construct the 5 matchings cleanly as local helpers!
  -- Helper Move 1 (`M_even`, ext = `1`): works whenever `2 * cEv + 2 * b1 ≤ cEv + cOd`!
  have move_Meven : 2 * cEv + (if v ⟨1, by omega⟩ ∈ B₀ then 2 else 0) ≤ cEv + cOd →
      ∃ L : List (PathPiece G), IsCleanDecomp G L ∧ 2 * (B₀ ∩ evenSupport G L).card ≤ B₀.card := by
    intro hcond
    let idxM : List (Fin k × Fin k) :=
      (List.finRange (m - 1)).map (fun i =>
        (⟨2 * (m - 1 - i.val), by omega⟩, ⟨2 * (m - 1 - i.val) + 1, by omega⟩))
    have hfst : (idxM.map Prod.fst).toFinset = EvIdx := by
      ext x
      simp only [idxM, List.map_map, List.mem_toFinset, List.mem_map, List.mem_finRange, true_and,
        Function.comp_apply, EvIdx, Finset.mem_filter, Finset.mem_univ]
      constructor
      · rintro ⟨i, rfl⟩; dsimp; omega
      · rintro ⟨h1, h2, h3⟩; exact ⟨⟨m - 1 - x.val / 2, by omega⟩, Fin.ext (by dsimp; omega)⟩
    have hsnd : (idxM.map Prod.snd).toFinset = OdIdx := by
      ext x
      simp only [idxM, List.map_map, List.mem_toFinset, List.mem_map, List.mem_finRange, true_and,
        Function.comp_apply, OdIdx, Finset.mem_filter, Finset.mem_univ]
      constructor
      · rintro ⟨i, rfl⟩; dsimp; omega
      · rintro ⟨h1, h2, h3⟩; exact ⟨⟨m - 1 - (x.val - 1) / 2, by omega⟩, Fin.ext (by dsimp; omega)⟩
    have hmem_M : ∀ a : Fin k, 2 ≤ a.val → ∃ r ∈ idxM, a = r.1 ∨ a = r.2 := by
      intro a ha2
      have h1 : a ∈ (idxM.map Prod.fst).toFinset ∪ (idxM.map Prod.snd).toFinset := by
        rw [hfst, hsnd]
        simp only [Finset.mem_union, EvIdx, OdIdx, Finset.mem_filter, Finset.mem_univ, true_and]
        by_cases hp : a.val % 2 = 0
        · exact Or.inl ⟨ha2, by omega, hp⟩
        · exact Or.inr ⟨by omega, by omega, by omega⟩
      simp only [Finset.mem_union, List.mem_toFinset, List.mem_map] at h1
      rcases h1 with ⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩
      · exact ⟨r, hr, Or.inl rfl⟩
      · exact ⟨r, hr, Or.inr rfl⟩
    refine lift_idxM B₀ hB₀_ev idxM (by simp [idxM]; omega) ?_ ?_ ?_ ?_ (some ⟨1, by omega⟩) ?_ ?_ ?_
    · intro q hq
      simp only [idxM, List.mem_map, List.mem_finRange, true_and] at hq
      rcases hq with ⟨i, rfl⟩
      exact hadj_consec (2 * (m - 1 - i.val)) (by omega)
    · intro i j hi hj hne
      simp only [idxM, List.length_map, List.length_finRange] at hi hj
      simp only [idxM, List.getElem_map, List.getElem_finRange]
      refine ⟨?_, ?_, ?_, ?_⟩ <;> intro heq <;>
        have := congrArg Fin.val heq <;> dsimp at this <;> omega
    · intro q hq
      simp only [idxM, List.mem_map, List.mem_finRange, true_and] at hq
      rcases hq with ⟨i, rfl⟩; dsimp; omega
    · intro j i hj hi hlt
      simp only [idxM, List.length_map, List.length_finRange] at hj hi
      simp only [idxM, List.getElem_map, List.getElem_finRange]
      dsimp; constructor
      · omega
      · rw [Nat.mod_eq_of_lt (by omega)]; omega
    · intro e he
      have he_eq : e = ⟨1, by omega⟩ := (Option.some.inj he).symm
      subst he_eq
      refine ⟨?_, ⟨0, by omega⟩, (hadj_consec 0 (by omega)).symm, ?_⟩
      · intro q hq
        simp only [idxM, List.mem_map, List.mem_finRange, true_and] at hq
        rcases hq with ⟨i, rfl⟩
        constructor <;> intro h <;> have := congrArg Fin.val h <;> dsimp at this <;> omega
      · intro q hq heq
        simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at heq
        have h1q : (⟨1, by omega⟩ : Fin k) = q.1 ∨ (⟨1, by omega⟩ : Fin k) = q.2 :=
          heq.elim (fun h => Or.inl (hv_inj h.1)) (fun h => Or.inr (hv_inj h.1))
        simp only [idxM, List.mem_map, List.mem_finRange, true_and] at hq
        rcases hq with ⟨i, rfl⟩; rcases h1q with h | h <;>
          have := congrArg Fin.val h <;> dsimp at this <;> omega
    · intro q hq
      simp only [idxM, List.mem_map, List.mem_finRange, true_and] at hq
      rcases hq with ⟨i, rfl⟩
      constructor
      · by_cases hi : m - 1 - i.val = 1
        · right; congr 1; exact Fin.ext (by dsimp; omega)
        · left; exact hmem_M _ (by dsimp; omega)
      · left; exact hmem_M _ (by dsimp; rw [Nat.mod_eq_of_lt (by omega)]; omega)
    · rw [hfst, hsnd, card_filter_union _ _ hEvOd_disj]
      have hiff : (∃ e, some (⟨1, by omega⟩ : Fin k) = some e ∧ v e ∈ B₀) ↔ v ⟨1, by omega⟩ ∈ B₀ := by
        constructor
        · rintro ⟨e, he, heB⟩; rwa [← Option.some.inj he] at heB
        · intro h; exact ⟨⟨1, by omega⟩, rfl, h⟩
      simp only [hiff]
      exact hcond
  -- Helper Move 2 (`M_odd`, ext = `0`): works whenever `2 * cOd + 2 * b0 ≤ cEv + cOd`!
  have move_Modd : 2 * cOd + (if v ⟨0, by omega⟩ ∈ B₀ then 2 else 0) ≤ cEv + cOd →
      ∃ L : List (PathPiece G), IsCleanDecomp G L ∧ 2 * (B₀ ∩ evenSupport G L).card ≤ B₀.card := by
    intro hcond
    let idxM : List (Fin k × Fin k) :=
      (List.finRange (m - 1)).map (fun i =>
        (⟨2 * i.val + 3, by omega⟩, ⟨2 * i.val + 2, by omega⟩))
    have hfst : (idxM.map Prod.fst).toFinset = OdIdx := by
      ext x
      simp only [idxM, List.map_map, List.mem_toFinset, List.mem_map, List.mem_finRange, true_and,
        Function.comp_apply, OdIdx, Finset.mem_filter, Finset.mem_univ]
      constructor
      · rintro ⟨i, rfl⟩; dsimp; omega
      · rintro ⟨h1, h2, h3⟩; exact ⟨⟨(x.val - 3) / 2, by omega⟩, Fin.ext (by dsimp; omega)⟩
    have hsnd : (idxM.map Prod.snd).toFinset = EvIdx := by
      ext x
      simp only [idxM, List.map_map, List.mem_toFinset, List.mem_map, List.mem_finRange, true_and,
        Function.comp_apply, EvIdx, Finset.mem_filter, Finset.mem_univ]
      constructor
      · rintro ⟨i, rfl⟩; dsimp; omega
      · rintro ⟨h1, h2, h3⟩; exact ⟨⟨(x.val - 2) / 2, by omega⟩, Fin.ext (by dsimp; omega)⟩
    have hmem_M : ∀ a : Fin k, 2 ≤ a.val → ∃ r ∈ idxM, a = r.1 ∨ a = r.2 := by
      intro a ha2
      have h1 : a ∈ (idxM.map Prod.fst).toFinset ∪ (idxM.map Prod.snd).toFinset := by
        rw [hfst, hsnd]
        simp only [Finset.mem_union, EvIdx, OdIdx, Finset.mem_filter, Finset.mem_univ, true_and]
        by_cases hp : a.val % 2 = 0
        · exact Or.inr ⟨ha2, by omega, hp⟩
        · exact Or.inl ⟨by omega, by omega, by omega⟩
      simp only [Finset.mem_union, List.mem_toFinset, List.mem_map] at h1
      rcases h1 with ⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩
      · exact ⟨r, hr, Or.inl rfl⟩
      · exact ⟨r, hr, Or.inr rfl⟩
    refine lift_idxM B₀ hB₀_ev idxM (by simp [idxM]; omega) ?_ ?_ ?_ ?_ (some ⟨0, by omega⟩) ?_ ?_ ?_
    · intro q hq
      simp only [idxM, List.mem_map, List.mem_finRange, true_and] at hq
      rcases hq with ⟨i, rfl⟩
      exact (hadj_consec (2 * i.val + 2) (by omega)).symm
    · intro i j hi hj hne
      simp only [idxM, List.length_map, List.length_finRange] at hi hj
      simp only [idxM, List.getElem_map, List.getElem_finRange]
      refine ⟨?_, ?_, ?_, ?_⟩ <;> intro heq <;>
        have := congrArg Fin.val heq <;> dsimp at this <;> omega
    · intro q hq
      simp only [idxM, List.mem_map, List.mem_finRange, true_and] at hq
      rcases hq with ⟨i, rfl⟩; dsimp; omega
    · intro j i hj hi hlt
      simp only [idxM, List.length_map, List.length_finRange] at hj hi
      simp only [idxM, List.getElem_map, List.getElem_finRange]
      dsimp; constructor
      · omega
      · by_cases him : 2 * i + 4 = k
        · have : 2 * i + 3 + 1 = k := by omega
          rw [this, Nat.mod_self]; omega
        · rw [Nat.mod_eq_of_lt (by omega)]; omega
    · intro e he
      have he_eq : e = ⟨0, by omega⟩ := (Option.some.inj he).symm
      subst he_eq
      refine ⟨?_, ⟨1, by omega⟩, hadj_consec 0 (by omega), ?_⟩
      · intro q hq
        simp only [idxM, List.mem_map, List.mem_finRange, true_and] at hq
        rcases hq with ⟨i, rfl⟩
        constructor <;> intro h <;> have := congrArg Fin.val h <;> dsimp at this <;> omega
      · intro q hq heq
        simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at heq
        have h0q : (⟨0, by omega⟩ : Fin k) = q.1 ∨ (⟨0, by omega⟩ : Fin k) = q.2 :=
          heq.elim (fun h => Or.inl (hv_inj h.1)) (fun h => Or.inr (hv_inj h.1))
        simp only [idxM, List.mem_map, List.mem_finRange, true_and] at hq
        rcases hq with ⟨i, rfl⟩; rcases h0q with h | h <;>
          have := congrArg Fin.val h <;> dsimp at this <;> omega
    · intro q hq
      simp only [idxM, List.mem_map, List.mem_finRange, true_and] at hq
      rcases hq with ⟨i, rfl⟩
      constructor
      · left; exact hmem_M _ (by dsimp; omega)
      · by_cases hi : i.val + 1 = m - 1
        · right; congr 1; exact Fin.ext (by
            dsimp; have : 2 * i.val + 3 + 1 = k := by omega
            rw [this, Nat.mod_self])
        · left; exact hmem_M _ (by dsimp; rw [Nat.mod_eq_of_lt (by omega)]; omega)
    · rw [hfst, hsnd, Finset.union_comm, card_filter_union _ _ hEvOd_disj]
      have hiff : (∃ e, some (⟨0, by omega⟩ : Fin k) = some e ∧ v e ∈ B₀) ↔ v ⟨0, by omega⟩ ∈ B₀ := by
        constructor
        · rintro ⟨e, he, heB⟩; rwa [← Option.some.inj he] at heB
        · intro h; exact ⟨⟨0, by omega⟩, rfl, h⟩
      simp only [hiff]
      exact hcond
  -- Helper Move 3 (`M₁'`, no split!): pivots `{1} ∪ EvIdx`, non-pivots `{0} ∪ OdIdx`!
  have move_M1p : b1 + cEv ≤ b0 + cOd →
      ∃ L : List (PathPiece G), IsCleanDecomp G L ∧ 2 * (B₀ ∩ evenSupport G L).card ≤ B₀.card := by
    intro hcond
    let idxM : List (Fin k × Fin k) :=
      (List.finRange (m - 1)).map (fun i =>
        (⟨2 * (m - 1 - i.val), by omega⟩, ⟨2 * (m - 1 - i.val) + 1, by omega⟩)) ++
      [(⟨1, by omega⟩, ⟨0, by omega⟩)]
    have hfst : (idxM.map Prod.fst).toFinset = insert ⟨1, by omega⟩ EvIdx := by
      ext x
      simp only [idxM, List.map_append, List.map_map, List.toFinset_append, Finset.mem_union,
        List.mem_toFinset, List.mem_map, List.mem_finRange, true_and, Function.comp_apply,
        List.map_cons, List.map_nil, List.toFinset_cons, List.toFinset_nil, Finset.mem_insert,
        Finset.notMem_empty, or_false, EvIdx, Finset.mem_filter, Finset.mem_univ]
      constructor
      · rintro (⟨i, hi⟩ | rfl)
        · right; rw [← hi]; dsimp; omega
        · left; rfl
      · rintro (rfl | ⟨h1, h2, h3⟩)
        · exact Or.inr rfl
        · left; exact ⟨⟨m - 1 - x.val / 2, by omega⟩, Fin.ext (by dsimp; omega)⟩
    have hsnd : (idxM.map Prod.snd).toFinset = insert ⟨0, by omega⟩ OdIdx := by
      ext x
      simp only [idxM, List.map_append, List.map_map, List.toFinset_append, Finset.mem_union,
        List.mem_toFinset, List.mem_map, List.mem_finRange, true_and, Function.comp_apply,
        List.map_cons, List.map_nil, List.toFinset_cons, List.toFinset_nil, Finset.mem_insert,
        Finset.notMem_empty, or_false, OdIdx, Finset.mem_filter, Finset.mem_univ]
      constructor
      · rintro (⟨i, hi⟩ | rfl)
        · right; rw [← hi]; dsimp; omega
        · left; rfl
      · rintro (rfl | ⟨h1, h2, h3⟩)
        · exact Or.inr rfl
        · left; exact ⟨⟨m - 1 - (x.val - 1) / 2, by omega⟩, Fin.ext (by dsimp; omega)⟩
    have hdisj_fs : Disjoint (idxM.map Prod.fst).toFinset (idxM.map Prod.snd).toFinset := by
      rw [hfst, hsnd, Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_insert, EvIdx, OdIdx, Finset.mem_filter, Finset.mem_univ, true_and] at hx1 hx2
      rcases hx1 with rfl | ⟨_, _, _⟩ <;> rcases hx2 with h2 | ⟨_, _, _⟩
      · have := congrArg Fin.val h2; dsimp at this; omega
      · dsimp at *; omega
      · subst h2; dsimp at *; omega
      · omega
    have hmem_all : ∀ a : Fin k, ∃ r ∈ idxM, a = r.1 ∨ a = r.2 := by
      intro a
      have h1 : a ∈ (idxM.map Prod.fst).toFinset ∪ (idxM.map Prod.snd).toFinset := by
        rw [hfst, hsnd]
        simp only [Finset.mem_union, Finset.mem_insert, EvIdx, OdIdx, Finset.mem_filter,
          Finset.mem_univ, true_and]
        by_cases ha0 : a.val = 0
        · exact Or.inr (Or.inl (Fin.ext ha0))
        · by_cases ha1 : a.val = 1
          · exact Or.inl (Or.inl (Fin.ext ha1))
          · by_cases hp : a.val % 2 = 0
            · exact Or.inl (Or.inr ⟨by omega, by omega, hp⟩)
            · exact Or.inr (Or.inr ⟨by omega, by omega, by omega⟩)
      simp only [Finset.mem_union, List.mem_toFinset, List.mem_map] at h1
      rcases h1 with ⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩
      · exact ⟨r, hr, Or.inl rfl⟩
      · exact ⟨r, hr, Or.inr rfl⟩
    have hlen : idxM.length = m := by simp [idxM]; omega
    have hget : ∀ (i : ℕ) (hi : i < idxM.length),
        idxM[i] = if h : i < m - 1 then
          (⟨2 * (m - 1 - i), by omega⟩, ⟨2 * (m - 1 - i) + 1, by omega⟩)
        else (⟨1, by omega⟩, ⟨0, by omega⟩) := by
      intro i hi
      dsimp only [idxM]
      by_cases h : i < m - 1
      · rw [List.getElem_append_left (by simp; omega), List.getElem_map, List.getElem_finRange]
        simp [h]
      · rw [List.getElem_append_right (by simp; omega)]
        simp [h]
    refine lift_idxM B₀ hB₀_ev idxM (by simp [idxM]) ?_ ?_ ?_ ?_ none (fun _ h => by cases h) ?_ ?_
    · intro q hq
      simp only [idxM, List.mem_append, List.mem_map, List.mem_finRange, true_and,
        List.mem_singleton] at hq
      rcases hq with ⟨i, rfl⟩ | rfl
      · exact hadj_consec (2 * (m - 1 - i.val)) (by omega)
      · exact (hadj_consec 0 (by omega)).symm
    · intro i j hi hj hne
      rw [hget i hi, hget j hj]
      split_ifs <;> refine ⟨?_, ?_, ?_, ?_⟩ <;> intro heq <;>
        have := congrArg Fin.val heq <;> dsimp at this <;> omega
    · intro q hq
      simp only [idxM, List.mem_append, List.mem_map, List.mem_finRange, true_and,
        List.mem_singleton] at hq
      rcases hq with ⟨i, rfl⟩ | rfl <;> dsimp <;> omega
    · intro j i hj hi hlt
      rw [hget i hi, hget j hj]
      split_ifs <;> dsimp <;> constructor
      · omega
      · rw [Nat.mod_eq_of_lt (by omega)]; omega
      · omega
      · rw [Nat.mod_eq_of_lt (by omega)]; omega
      · omega
      · omega
      · omega
      · omega
    · intro q _
      exact ⟨Or.inl (hmem_all _), Or.inl (hmem_all _)⟩
    · simp only [reduceCtorEq, false_and, exists_false, ↓reduceIte, add_zero]
      rw [card_filter_union _ _ hdisj_fs, hfst, hsnd,
        card_filter_insert _ _ (by simp [EvIdx]), card_filter_insert _ _ (by simp [OdIdx])]
      omega
  -- Helper Move 4 (`M₁`, no split!): pivots `EvIdx ∪ {2m-1}`, non-pivots `{0, 1} ∪ (OdIdx \ {2m-1})`!
  have move_M1 : cEv + 2 * blast ≤ b0 + b1 + cOd →
      ∃ L : List (PathPiece G), IsCleanDecomp G L ∧ 2 * (B₀ ∩ evenSupport G L).card ≤ B₀.card := by
    intro hcond
    let idxM : List (Fin k × Fin k) :=
      (List.finRange (m - 1)).map (fun i =>
        (⟨2 * i.val + 2, by omega⟩, ⟨2 * i.val + 1, by omega⟩)) ++
      [(⟨2 * m - 1, by omega⟩, ⟨0, by omega⟩)]
    have hfst : (idxM.map Prod.fst).toFinset = insert ⟨2 * m - 1, by omega⟩ EvIdx := by
      ext x
      simp only [idxM, List.map_append, List.map_map, List.toFinset_append, Finset.mem_union,
        List.mem_toFinset, List.mem_map, List.mem_finRange, true_and, Function.comp_apply,
        List.map_cons, List.map_nil, List.toFinset_cons, List.toFinset_nil, Finset.mem_insert,
        Finset.notMem_empty, or_false, EvIdx, Finset.mem_filter, Finset.mem_univ]
      constructor
      · rintro (⟨i, hi⟩ | rfl)
        · right; rw [← hi]; dsimp; omega
        · left; rfl
      · rintro (rfl | ⟨h1, h2, h3⟩)
        · exact Or.inr rfl
        · left; exact ⟨⟨(x.val - 2) / 2, by omega⟩, Fin.ext (by dsimp; omega)⟩
    have hsnd : (idxM.map Prod.snd).toFinset =
        insert ⟨0, by omega⟩ (insert ⟨1, by omega⟩ (OdIdx.erase ⟨2 * m - 1, by omega⟩)) := by
      ext x
      simp only [idxM, List.map_append, List.map_map, List.toFinset_append, Finset.mem_union,
        List.mem_toFinset, List.mem_map, List.mem_finRange, true_and, Function.comp_apply,
        List.map_cons, List.map_nil, List.toFinset_cons, List.toFinset_nil, Finset.mem_insert,
        Finset.notMem_empty, or_false, Finset.mem_erase, OdIdx, Finset.mem_filter, Finset.mem_univ]
      constructor
      · rintro (⟨i, hi⟩ | rfl)
        · by_cases hi0 : i.val = 0
          · right; left; rw [← hi]; exact Fin.ext (by dsimp; omega)
          · right; right; rw [← hi]
            exact ⟨fun h => by have := congrArg Fin.val h; dsimp at this; omega, by dsimp; omega⟩
        · left; rfl
      · rintro (rfl | rfl | ⟨hne, h1, h2, h3⟩)
        · right; rfl
        · left; exact ⟨⟨0, by omega⟩, Fin.ext (by dsimp)⟩
        · have hne_val : x.val ≠ 2 * m - 1 := fun h => hne (Fin.ext h)
          left; exact ⟨⟨(x.val - 1) / 2, by omega⟩, Fin.ext (by dsimp; omega)⟩
    have hdisj_fs : Disjoint (idxM.map Prod.fst).toFinset (idxM.map Prod.snd).toFinset := by
      rw [hfst, hsnd, Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_insert, Finset.mem_erase, EvIdx, OdIdx, Finset.mem_filter,
        Finset.mem_univ, true_and] at hx1 hx2
      rcases hx1 with rfl | ⟨_, _, _⟩ <;> rcases hx2 with h2 | h2 | ⟨hne, _, _, _⟩
      · have := congrArg Fin.val h2; dsimp at this; omega
      · have := congrArg Fin.val h2; dsimp at this; omega
      · exact hne rfl
      · subst h2; dsimp at *; omega
      · subst h2; dsimp at *; omega
      · omega
    have hmem_all : ∀ a : Fin k, ∃ r ∈ idxM, a = r.1 ∨ a = r.2 := by
      intro a
      have h1 : a ∈ (idxM.map Prod.fst).toFinset ∪ (idxM.map Prod.snd).toFinset := by
        rw [hfst, hsnd]
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_erase, EvIdx, OdIdx,
          Finset.mem_filter, Finset.mem_univ, true_and]
        by_cases ha0 : a.val = 0
        · exact Or.inr (Or.inl (Fin.ext ha0))
        · by_cases ha1 : a.val = 1
          · exact Or.inr (Or.inr (Or.inl (Fin.ext ha1)))
          · by_cases ha_last : a.val = 2 * m - 1
            · exact Or.inl (Or.inl (Fin.ext ha_last))
            · by_cases hp : a.val % 2 = 0
              · exact Or.inl (Or.inr ⟨by omega, by omega, hp⟩)
              · exact Or.inr (Or.inr (Or.inr ⟨fun h => ha_last (congrArg Fin.val h),
                  by omega, by omega, by omega⟩))
      simp only [Finset.mem_union, List.mem_toFinset, List.mem_map] at h1
      rcases h1 with ⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩
      · exact ⟨r, hr, Or.inl rfl⟩
      · exact ⟨r, hr, Or.inr rfl⟩
    have hlen : idxM.length = m := by simp [idxM]; omega
    have hget : ∀ (i : ℕ) (hi : i < idxM.length),
        idxM[i] = if h : i < m - 1 then
          (⟨2 * i + 2, by omega⟩, ⟨2 * i + 1, by omega⟩)
        else (⟨2 * m - 1, by omega⟩, ⟨0, by omega⟩) := by
      intro i hi
      dsimp only [idxM]
      by_cases h : i < m - 1
      · rw [List.getElem_append_left (by simp; omega), List.getElem_map, List.getElem_finRange]
        simp [h]
      · rw [List.getElem_append_right (by simp; omega)]
        simp [h]
    refine lift_idxM B₀ hB₀_ev idxM (by simp [idxM]) ?_ ?_ ?_ ?_ none (fun _ h => by cases h) ?_ ?_
    · intro q hq
      simp only [idxM, List.mem_append, List.mem_map, List.mem_finRange, true_and,
        List.mem_singleton] at hq
      rcases hq with ⟨i, rfl⟩ | rfl
      · exact (hadj_consec (2 * i.val + 1) (by omega)).symm
      · exact hadj_wrap
    · intro i j hi hj hne
      rw [hget i hi, hget j hj]
      split_ifs <;> refine ⟨?_, ?_, ?_, ?_⟩ <;> intro heq <;>
        have := congrArg Fin.val heq <;> dsimp at this <;> omega
    · intro q hq
      simp only [idxM, List.mem_append, List.mem_map, List.mem_finRange, true_and,
        List.mem_singleton] at hq
      rcases hq with ⟨i, rfl⟩ | rfl <;> dsimp <;> omega
    · intro j i hj hi hlt
      rw [hget i hi, hget j hj]
      split_ifs <;> dsimp <;> constructor
      · omega
      · rw [Nat.mod_eq_of_lt (by omega)]; omega
      · omega
      · have : 2 * m - 1 + 1 = k := by omega
        rw [this, Nat.mod_self]; omega
      · omega
      · omega
      · omega
      · omega
    · intro q _
      exact ⟨Or.inl (hmem_all _), Or.inl (hmem_all _)⟩
    · simp only [reduceCtorEq, false_and, exists_false, ↓reduceIte, add_zero]
      rw [card_filter_union _ _ hdisj_fs, hfst, hsnd,
        card_filter_insert _ _ (by simp [EvIdx]; omega),
        card_filter_insert _ _ (by simp [OdIdx]),
        card_filter_insert _ _ (by simp [OdIdx])]
      have hlast_in_Od : (⟨2 * m - 1, by omega⟩ : Fin k) ∈ OdIdx := by
        simp [OdIdx]; omega
      have herase_c : ((OdIdx.erase ⟨2 * m - 1, by omega⟩).filter (fun i => v i ∈ B₀)).card + blast = cOd := by
        have h1 := card_filter_insert (⟨2 * m - 1, by omega⟩ : Fin k) (OdIdx.erase ⟨2 * m - 1, by omega⟩)
          (Finset.notMem_erase _ _)
        rw [Finset.insert_erase hlast_in_Od] at h1
        dsimp only [cOd, blast]; omega
      omega
  -- Helper Move 5 (`M_split(j)` for `1 ≤ j ≤ m - 2`, FREE split at `v (2*j+1) ∉ B₀`!):
  have move_Msplit : ∀ (j : ℕ) (hj1 : 1 ≤ j) (hjm : j + 2 ≤ m),
      v ⟨2 * j + 1, by omega⟩ ∉ B₀ → cEv ≤ b1 + cOd →
      ∃ L : List (PathPiece G), IsCleanDecomp G L ∧ 2 * (B₀ ∩ evenSupport G L).card ≤ B₀.card := by
    intro j hj1 hjm hnotB hcond
    let idxM : List (Fin k × Fin k) :=
      (List.finRange j).map (fun i =>
        (⟨2 * i.val + 2, by omega⟩, ⟨2 * i.val + 1, by omega⟩)) ++
      (List.finRange (m - 1 - j)).map (fun i =>
        (⟨2 * (m - 1 - i.val), by omega⟩, ⟨2 * (m - 1 - i.val) + 1, by omega⟩))
    have hfst : (idxM.map Prod.fst).toFinset = EvIdx := by
      ext x
      simp only [idxM, List.map_append, List.map_map, List.toFinset_append, Finset.mem_union,
        List.mem_toFinset, List.mem_map, List.mem_finRange, true_and, Function.comp_apply,
        EvIdx, Finset.mem_filter, Finset.mem_univ]
      constructor
      · rintro (⟨i, rfl⟩ | ⟨i, rfl⟩) <;> dsimp <;> omega
      · rintro ⟨h1, h2, h3⟩
        by_cases hx : x.val ≤ 2 * j
        · left; exact ⟨⟨(x.val - 2) / 2, by omega⟩, Fin.ext (by dsimp; omega)⟩
        · right; exact ⟨⟨m - 1 - x.val / 2, by omega⟩, Fin.ext (by dsimp; omega)⟩
    have hsnd : (idxM.map Prod.snd).toFinset =
        insert ⟨1, by omega⟩ (OdIdx.erase ⟨2 * j + 1, by omega⟩) := by
      ext x
      simp only [idxM, List.map_append, List.map_map, List.toFinset_append, Finset.mem_union,
        List.mem_toFinset, List.mem_map, List.mem_finRange, true_and, Function.comp_apply,
        Finset.mem_insert, Finset.mem_erase, OdIdx, Finset.mem_filter, Finset.mem_univ]
      constructor
      · rintro (⟨i, hi⟩ | ⟨i, hi⟩)
        · by_cases hi0 : i.val = 0
          · left; rw [← hi]; exact Fin.ext (by dsimp; omega)
          · right; rw [← hi]
            exact ⟨fun h => by have := congrArg Fin.val h; dsimp at this; omega, by dsimp; omega⟩
        · right; rw [← hi]
          exact ⟨fun h => by have := congrArg Fin.val h; dsimp at this; omega, by dsimp; omega⟩
      · rintro (rfl | ⟨hne, h1, h2, h3⟩)
        · left; exact ⟨⟨0, by omega⟩, Fin.ext (by dsimp)⟩
        · have hne_val : x.val ≠ 2 * j + 1 := fun h => hne (Fin.ext h)
          by_cases hx : x.val < 2 * j + 1
          · left; exact ⟨⟨(x.val - 1) / 2, by omega⟩, Fin.ext (by dsimp; omega)⟩
          · right; exact ⟨⟨m - 1 - (x.val - 1) / 2, by omega⟩, Fin.ext (by dsimp; omega)⟩
    have hdisj_fs : Disjoint (idxM.map Prod.fst).toFinset (idxM.map Prod.snd).toFinset := by
      rw [hfst, hsnd, Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_insert, Finset.mem_erase, EvIdx, OdIdx, Finset.mem_filter,
        Finset.mem_univ, true_and] at hx1 hx2
      rcases hx2 with rfl | ⟨_, _, _, _⟩
      · dsimp at hx1; omega
      · omega
    have hmem_M : ∀ a : Fin k, a.val ≠ 0 → a.val ≠ 2 * j + 1 → ∃ r ∈ idxM, a = r.1 ∨ a = r.2 := by
      intro a ha0 haj
      have h1 : a ∈ (idxM.map Prod.fst).toFinset ∪ (idxM.map Prod.snd).toFinset := by
        rw [hfst, hsnd]
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_erase, EvIdx, OdIdx,
          Finset.mem_filter, Finset.mem_univ, true_and]
        by_cases ha1 : a.val = 1
        · exact Or.inr (Or.inl (Fin.ext ha1))
        · by_cases hp : a.val % 2 = 0
          · exact Or.inl ⟨by omega, by omega, hp⟩
          · exact Or.inr (Or.inr ⟨fun h => haj (congrArg Fin.val h), by omega, by omega, by omega⟩)
      simp only [Finset.mem_union, List.mem_toFinset, List.mem_map] at h1
      rcases h1 with ⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩
      · exact ⟨r, hr, Or.inl rfl⟩
      · exact ⟨r, hr, Or.inr rfl⟩
    have hlen : idxM.length = m - 1 := by simp [idxM]; omega
    have hget : ∀ (i : ℕ) (hi : i < idxM.length),
        idxM[i] = if h : i < j then
          (⟨2 * i + 2, by omega⟩, ⟨2 * i + 1, by omega⟩)
        else (⟨2 * (m - 1 - (i - j)), by omega⟩, ⟨2 * (m - 1 - (i - j)) + 1, by omega⟩) := by
      intro i hi
      dsimp only [idxM]
      by_cases h : i < j
      · rw [List.getElem_append_left (by simp; omega), List.getElem_map, List.getElem_finRange]
        simp [h]
      · rw [List.getElem_append_right (by simp; omega), List.getElem_map, List.getElem_finRange]
        simp [h]
    refine lift_idxM B₀ hB₀_ev idxM (by simp [idxM]; omega) ?_ ?_ ?_ ?_ (some ⟨2 * j + 1, by omega⟩) ?_ ?_ ?_
    · intro q hq
      simp only [idxM, List.mem_append, List.mem_map, List.mem_finRange, true_and] at hq
      rcases hq with ⟨i, rfl⟩ | ⟨i, rfl⟩
      · exact (hadj_consec (2 * i.val + 1) (by omega)).symm
      · exact hadj_consec (2 * (m - 1 - i.val)) (by omega)
    · intro i₁ i₂ hi₁ hi₂ hne
      rw [hget i₁ hi₁, hget i₂ hi₂]
      split_ifs <;> refine ⟨?_, ?_, ?_, ?_⟩ <;> intro heq <;>
        have := congrArg Fin.val heq <;> dsimp at this <;> omega
    · intro q hq
      simp only [idxM, List.mem_append, List.mem_map, List.mem_finRange, true_and] at hq
      rcases hq with ⟨i, rfl⟩ | ⟨i, rfl⟩ <;> dsimp <;> omega
    · intro i₁ i₂ hi₁ hi₂ hlt
      rw [hget i₂ hi₂, hget i₁ hi₁]
      split_ifs <;> dsimp <;> constructor
      · omega
      · rw [Nat.mod_eq_of_lt (by omega)]; omega
      · omega
      · rw [Nat.mod_eq_of_lt (by omega)]; omega
      · omega
      · omega
      · omega
      · rw [Nat.mod_eq_of_lt (by omega)]; omega
    · intro e he
      have he_eq : e = ⟨2 * j + 1, by omega⟩ := (Option.some.inj he).symm
      subst he_eq
      refine ⟨?_, ⟨2 * j, by omega⟩, (hadj_consec (2 * j) (by omega)).symm, ?_⟩
      · intro q hq
        simp only [idxM, List.mem_append, List.mem_map, List.mem_finRange, true_and] at hq
        rcases hq with ⟨i, rfl⟩ | ⟨i, rfl⟩ <;>
          constructor <;> intro h <;> have := congrArg Fin.val h <;> dsimp at this <;> omega
      · intro q hq heq
        simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at heq
        have hjq : (⟨2 * j + 1, by omega⟩ : Fin k) = q.1 ∨ (⟨2 * j + 1, by omega⟩ : Fin k) = q.2 :=
          heq.elim (fun h => Or.inl (hv_inj h.1)) (fun h => Or.inr (hv_inj h.1))
        simp only [idxM, List.mem_append, List.mem_map, List.mem_finRange, true_and] at hq
        rcases hq with ⟨i, rfl⟩ | ⟨i, rfl⟩ <;> rcases hjq with h | h <;>
          have := congrArg Fin.val h <;> dsimp at this <;> omega
    · intro q hq
      simp only [idxM, List.mem_append, List.mem_map, List.mem_finRange, true_and] at hq
      rcases hq with ⟨i, rfl⟩ | ⟨i, rfl⟩
      · constructor
        · left; exact hmem_M _ (by dsimp; omega) (by dsimp; omega)
        · by_cases hij : i.val + 1 = j
          · right; congr 1; exact Fin.ext (by dsimp; rw [Nat.mod_eq_of_lt (by omega)]; omega)
          · left; exact hmem_M _ (by dsimp; rw [Nat.mod_eq_of_lt (by omega)]; omega)
              (by dsimp; rw [Nat.mod_eq_of_lt (by omega)]; omega)
      · constructor
        · by_cases hij : m - 1 - i.val = j + 1
          · right; congr 1; exact Fin.ext (by dsimp; omega)
          · left; exact hmem_M _ (by dsimp; omega) (by dsimp; omega)
        · left; exact hmem_M _ (by dsimp; rw [Nat.mod_eq_of_lt (by omega)]; omega)
            (by dsimp; rw [Nat.mod_eq_of_lt (by omega)]; omega)
    · have hnot : ¬∃ e, some (⟨2 * j + 1, by omega⟩ : Fin k) = some e ∧ v e ∈ B₀ := by
        rintro ⟨e, he, heB⟩; rw [← Option.some.inj he] at heB; exact hnotB heB
      rw [if_neg hnot, add_zero, card_filter_union _ _ hdisj_fs, hfst, hsnd,
        card_filter_insert _ _ (by simp [OdIdx])]
      have hj_in_Od : (⟨2 * j + 1, by omega⟩ : Fin k) ∈ OdIdx := by simp [OdIdx]; omega
      have herase_c : ((OdIdx.erase ⟨2 * j + 1, by omega⟩).filter (fun i => v i ∈ B₀)).card = cOd := by
        have h1 := card_filter_insert (⟨2 * j + 1, by omega⟩ : Fin k) (OdIdx.erase ⟨2 * j + 1, by omega⟩)
          (Finset.notMem_erase _ _)
        rw [Finset.insert_erase hj_in_Od, if_neg hnotB] at h1
        dsimp only [cOd]; omega
      rw [herase_c]; dsimp only [cEv, b1] at *; omega
  -- Finally, dispatch ALL cases via pure elementary arithmetic!
  by_cases h0B : v ⟨0, by omega⟩ ∈ B₀
  · -- `b0 = 1`
    have hb0 : b0 = 1 := if_pos h0B
    by_cases hle : cEv ≤ cOd
    · exact move_M1p (by dsimp only [b1] at *; split_ifs at * <;> omega)
    · by_cases hge2 : cOd + 2 ≤ cEv
      · exact move_Modd (by rw [if_pos h0B]; omega)
      · -- `cEv = cOd + 1`
        have heq1 : cEv = cOd + 1 := by omega
        by_cases h1B : v ⟨1, by omega⟩ ∈ B₀
        · have hb1 : b1 = 1 := if_pos h1B
          by_cases hlastB : v ⟨2 * m - 1, by omega⟩ ∈ B₀
          · -- Must have `m ≥ 3` and some odd `2*j + 1 ∈ OdIdx` NOT in `B₀`!
            have hEv_card : EvIdx.card = m - 1 := by
              have hbi : EvIdx = (Finset.univ : Finset (Fin (m - 1))).image
                  (fun i => (⟨2 * i.val + 2, by omega⟩ : Fin k)) := by
                ext x
                simp only [EvIdx, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
                constructor
                · rintro ⟨h1, h2, h3⟩
                  exact ⟨⟨(x.val - 2) / 2, by omega⟩, Fin.ext (by dsimp; omega)⟩
                · rintro ⟨i, rfl⟩; dsimp; omega
              rw [hbi, Finset.card_image_of_injective _ (fun a b h => by
                have := congrArg Fin.val h; dsimp at this; exact Fin.ext (by omega)),
                Finset.card_univ, Fintype.card_fin]
            have hOd_card : OdIdx.card = m - 1 := by
              have hbi : OdIdx = (Finset.univ : Finset (Fin (m - 1))).image
                  (fun i => (⟨2 * i.val + 3, by omega⟩ : Fin k)) := by
                ext x
                simp only [OdIdx, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
                constructor
                · rintro ⟨h1, h2, h3⟩
                  exact ⟨⟨(x.val - 3) / 2, by omega⟩, Fin.ext (by dsimp; omega)⟩
                · rintro ⟨i, rfl⟩; dsimp; omega
              rw [hbi, Finset.card_image_of_injective _ (fun a b h => by
                have := congrArg Fin.val h; dsimp at this; exact Fin.ext (by omega)),
                Finset.card_univ, Fintype.card_fin]
            have hcEv_le : cEv ≤ m - 1 := hEv_card ▸ Finset.card_filter_le EvIdx _
            have hlt_Od : (OdIdx.filter (fun i => v i ∈ B₀)).card < OdIdx.card := by
              dsimp only [cOd] at heq1; omega
            obtain ⟨x, hxOd, hxnot⟩ : ∃ x ∈ OdIdx, v x ∉ B₀ := by
              by_contra hall; push Not at hall
              have heq_f : OdIdx.filter (fun i => v i ∈ B₀) = OdIdx :=
                Finset.filter_true_of_mem (fun x hx => hall x hx)
              rw [heq_f] at hlt_Od; omega
            have hx_props := (Finset.mem_filter.mp hxOd).2
            have hx_ne_last : x.val ≠ 2 * m - 1 := fun h =>
              hxnot (by convert hlastB using 2; exact Fin.ext h)
            let j := (x.val - 1) / 2
            have hx_eq : (⟨2 * j + 1, by omega⟩ : Fin k) = x := Fin.ext (by dsimp [j]; omega)
            exact move_Msplit j (by omega) (by omega) (by rwa [hx_eq]) (by omega)
          · have hbl : blast = 0 := if_neg hlastB
            exact move_M1 (by omega)
        · have hb1 : b1 = 0 := if_neg h1B
          exact move_M1p (by omega)
  · -- `b0 = 0`
    have hb0 : b0 = 0 := if_neg h0B
    by_cases hle : cOd ≤ cEv
    · exact move_Modd (by rw [if_neg h0B, Nat.add_zero, Nat.two_mul]; exact (Nat.add_le_add_left hle cOd).trans_eq (Nat.add_comm cOd cEv))
    · by_cases h1B : v ⟨1, by omega⟩ ∈ B₀
      · have hb1 : b1 = 1 := if_pos h1B
        have hlt : cEv + 1 ≤ cOd := Nat.lt_of_not_ge hle
        exact move_M1p (by rw [hb0, hb1, Nat.zero_add, Nat.add_comm]; exact hlt)
      · have hlt : cEv ≤ cOd := Nat.le_of_lt (Nat.lt_of_not_ge hle)
        exact move_Meven (by rw [if_neg h1B, Nat.add_zero, Nat.two_mul]; exact Nat.add_le_add_left hlt cEv)

/-- **Theorem 2C (`halfClean_of_end_cycle_lift` — ALL `k ≥ 4`, ALL `Δ`!):**
Unified end-cycle `HalfClean` lift for ANY cycle length `k ≥ 4` (even or odd!). -/
theorem halfClean_of_end_cycle_lift {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {k : ℕ} (hk : 4 ≤ k)
    (v : Fin k → V) (hv_inj : Function.Injective v)
    (hv_ev : ∀ i : Fin k, Even (G.degree (v i)))
    (hv_adj : ∀ i : Fin k,
      G.Adj (v i) (v ⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩))
    (hv_deg2 : ∀ i : Fin k, i.val ≠ 0 → ∀ w : V,
      G.Adj (v i) w → Even (G.degree w) →
      w = v ⟨i.val - 1, by omega⟩ ∨
      w = v ⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩)
    (hIH : ∀ (H : SimpleGraph V) [DecidableRel H.Adj],
      H ≤ G → H.edgeFinset.card < G.edgeFinset.card →
      evenSubgraph H ≤ evenSubgraph G → HalfClean H) :
    HalfClean G := by
  by_cases hpar : k % 2 = 0
  · obtain ⟨m, rfl⟩ : ∃ m, k = 2 * m := ⟨k / 2, by omega⟩
    exact halfClean_of_even_end_cycle_lift G (by omega) v hv_inj hv_ev hv_adj hv_deg2 hIH
  · obtain ⟨m, rfl⟩ : ∃ m, k = 2 * m + 1 := ⟨k / 2, by omega⟩
    exact halfClean_of_odd_end_cycle_lift G (by omega) v hv_inj hv_ev hv_adj hv_deg2 hIH

/- ## Section 3: Complete Inductive Theorems (`EveryCycleIsEndCycle` & Eulerian Triangle-Free Cacti) -/

/-- Helper: every edge of a walk `p : F.Walk a b` equals `s(p.getVert j, p.getVert (j + 1))`
for some `j < p.length`. -/
private lemma mem_edges_iff_exists_getVert {V : Type*} {F : SimpleGraph V} {a b : V}
    (p : F.Walk a b) (e : Sym2 V) :
    e ∈ p.edges ↔ ∃ j : ℕ, j < p.length ∧ e = s(p.getVert j, p.getVert (j + 1)) := by
  induction p with
  | nil => simp
  | @cons u v w huv q ih =>
    rw [Walk.edges_cons, List.mem_cons, ih]
    constructor
    · rintro (rfl | ⟨j, hj, rfl⟩)
      · exact ⟨0, by simp, by simp⟩
      · exact ⟨j + 1, by simp; omega, by simp⟩
    · rintro ⟨j, hj, rfl⟩
      cases j with
      | zero => left; simp
      | succ j' =>
        right
        exact ⟨j', by simp at hj; omega, by simp⟩

/-- Helper: convert any simple cycle `c : F.Walk v₀ v₀` of length `k ≥ 4` whose non-`v₀` vertices
only have incident edges inside `c` into an indexed end-cycle `v : Fin k → V`. -/
private lemma cycle_to_end_cycle {V : Type*} [DecidableEq V] {F : SimpleGraph V}
    {v₀ : V} (c : F.Walk v₀ v₀) (hc : c.IsCycle)
    (h4 : 4 ≤ c.length)
    (hend : ∀ x ∈ c.support, x ≠ v₀ → ∀ w : V, F.Adj x w → s(x, w) ∈ c.toSubgraph.edgeSet) :
    let v : Fin c.length → V := fun i => c.getVert i.val
    Function.Injective v ∧
    v ⟨0, by omega⟩ = v₀ ∧
    (∀ i : Fin c.length, F.Adj (v i) (v ⟨(i.val + 1) % c.length, Nat.mod_lt _ (by omega)⟩)) ∧
    (∀ i : Fin c.length, i.val ≠ 0 → ∀ w : V, F.Adj (v i) w →
      w = v ⟨i.val - 1, by omega⟩ ∨
      w = v ⟨(i.val + 1) % c.length, Nat.mod_lt _ (by omega)⟩) ∧
    (∀ e : Sym2 V, e ∈ c.toSubgraph.edgeSet ↔
      ∃ i : Fin c.length, e = s(v i, v ⟨(i.val + 1) % c.length, Nat.mod_lt _ (by omega)⟩)) := by
  intro v
  have hlen_pos : 0 < c.length := by omega
  have hsup_len : c.support.length = c.length + 1 := Walk.length_support c
  have htail_len : c.support.tail.length = c.length := by
    rw [List.length_tail, hsup_len]; omega
  have hget_tail : ∀ (j : ℕ) (hj1 : 1 ≤ j) (hjl : j ≤ c.length),
      c.getVert j = c.support.tail[j - 1]'(by rw [htail_len]; omega) := by
    intro j hj1 hjl
    rw [Walk.getVert_eq_support_getElem c (by omega), List.getElem_tail]
    congr 1; omega
  have hv_inj : Function.Injective v := by
    intro i j hij
    change c.getVert i.val = c.getVert j.val at hij
    have hnd : c.support.tail.Nodup := hc.support_nodup
    by_cases hi0 : i.val = 0
    · by_cases hj0 : j.val = 0
      · exact Fin.ext (by omega)
      · exfalso
        have h1 : c.getVert 0 = c.getVert c.length := by
          rw [Walk.getVert_zero, Walk.getVert_length]
        have h2 : c.getVert i.val = c.getVert c.length := by rw [hi0, h1]
        have heq : c.support.tail[c.length - 1]'(by omega) =
            c.support.tail[j.val - 1]'(by omega) := by
          rw [← hget_tail c.length (by omega) le_rfl, ← h2, hij, hget_tail j.val (by omega) (by omega)]
        have hidx := (List.Nodup.getElem_inj_iff hnd).mp heq
        omega
    · by_cases hj0 : j.val = 0
      · exfalso
        have h1 : c.getVert 0 = c.getVert c.length := by
          rw [Walk.getVert_zero, Walk.getVert_length]
        have h2 : c.getVert j.val = c.getVert c.length := by rw [hj0, h1]
        have heq : c.support.tail[i.val - 1]'(by omega) =
            c.support.tail[c.length - 1]'(by omega) := by
          rw [← hget_tail i.val (by omega) (by omega), hij, h2, hget_tail c.length (by omega) le_rfl]
        have hidx := (List.Nodup.getElem_inj_iff hnd).mp heq
        omega
      · have heq : c.support.tail[i.val - 1]'(by omega) =
            c.support.tail[j.val - 1]'(by omega) := by
          rw [← hget_tail i.val (by omega) (by omega), hij, hget_tail j.val (by omega) (by omega)]
        have hidx := (List.Nodup.getElem_inj_iff hnd).mp heq
        exact Fin.ext (by omega)
  have hv0 : v ⟨0, by omega⟩ = v₀ := Walk.getVert_zero c
  have hget_mod : ∀ i : Fin c.length,
      c.getVert (i.val + 1) = v ⟨(i.val + 1) % c.length, Nat.mod_lt _ hlen_pos⟩ := by
    intro i
    by_cases hlt : i.val + 1 < c.length
    · simp only [v, Nat.mod_eq_of_lt hlt]
    · have heq : i.val + 1 = c.length := by omega
      simp only [v, heq, Nat.mod_self, Walk.getVert_length, Walk.getVert_zero]
  have hv_adj : ∀ i : Fin c.length,
      F.Adj (v i) (v ⟨(i.val + 1) % c.length, Nat.mod_lt _ hlen_pos⟩) := by
    intro i
    rw [← hget_mod i]
    exact c.adj_getVert_succ i.isLt
  have hedges : ∀ e : Sym2 V, e ∈ c.toSubgraph.edgeSet ↔
      ∃ i : Fin c.length, e = s(v i, v ⟨(i.val + 1) % c.length, Nat.mod_lt _ hlen_pos⟩) := by
    intro e
    rw [Walk.mem_edges_toSubgraph, mem_edges_iff_exists_getVert]
    constructor
    · rintro ⟨j, hj, rfl⟩
      exact ⟨⟨j, hj⟩, by rw [hget_mod ⟨j, hj⟩]⟩
    · rintro ⟨i, rfl⟩
      exact ⟨i.val, i.isLt, by rw [hget_mod i]⟩
  have hv_deg2 : ∀ i : Fin c.length, i.val ≠ 0 → ∀ w : V, F.Adj (v i) w →
      w = v ⟨i.val - 1, by omega⟩ ∨
      w = v ⟨(i.val + 1) % c.length, Nat.mod_lt _ hlen_pos⟩ := by
    intro i hi0 w hvw
    have hmem_sup : v i ∈ c.support := Walk.getVert_mem_support c i.val
    have hne0 : v i ≠ v₀ := fun h => hi0 (congrArg Fin.val (hv_inj (h.trans hv0.symm)))
    have he_mem : s(v i, w) ∈ c.toSubgraph.edgeSet := hend (v i) hmem_sup hne0 w hvw
    obtain ⟨j, hj_eq⟩ := (hedges _).mp he_mem
    simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at hj_eq
    rcases hj_eq with ⟨h1, rfl⟩ | ⟨h1, rfl⟩
    · have hij : i = j := hv_inj h1
      subst hij; exact Or.inr rfl
    · have hij := congrArg Fin.val (hv_inj h1)
      dsimp at hij
      by_cases hjlt : j.val + 1 < c.length
      · rw [Nat.mod_eq_of_lt hjlt] at hij
        left; congr 1; exact Fin.ext (by dsimp; omega)
      · have hje : j.val + 1 = c.length := by omega
        rw [hje, Nat.mod_self] at hij
        exact absurd hij hi0
  exact ⟨hv_inj, hv0, hv_adj, hv_deg2, hedges⟩

/-- A graph `F` satisfies **`EveryCycleIsEndCycle F`** if every simple cycle `c` of `F`
has length `≥ 4` and at most one vertex of `c` has any incident edge outside `c`.
This hereditary class includes ALL forests, ALL single cycles `C_k` (`k ≥ 4`) attached to
arbitrary forests at a vertex, ALL disjoint unions of forests and cycles `C_k` (`k ≥ 4`),
and ALL flowers/windmills of cycles `C_k` (`k ≥ 4`) glued at a common hub! -/
def EveryCycleIsEndCycle {V : Type*} (F : SimpleGraph V) : Prop :=
  ∀ {u : V} (c : F.Walk u u), c.IsCycle →
    4 ≤ c.length ∧
    ∃ v₀ ∈ c.support, ∀ x ∈ c.support, x ≠ v₀ → ∀ w : V,
      F.Adj x w → s(x, w) ∈ c.toSubgraph.edgeSet

lemma everyCycleIsEndCycle_mono {V : Type*} {F₁ F₂ : SimpleGraph V}
    (hle : F₁ ≤ F₂) (h₂ : EveryCycleIsEndCycle F₂) : EveryCycleIsEndCycle F₁ := by
  intro u c hc
  let c₂ : F₂.Walk u u := c.map (homLe hle)
  have hc₂ : c₂.IsCycle := hc.map (homLe_injective hle)
  obtain ⟨h4, v₀, hv₀, hend⟩ := h₂ c₂ hc₂
  have hsup_eq : ∀ z, z ∈ c₂.support ↔ z ∈ c.support := by
    intro z; simp [c₂, Walk.support_map, homLe]
  have hedge_eq : ∀ e, e ∈ c₂.toSubgraph.edgeSet ↔ e ∈ c.toSubgraph.edgeSet := by
    intro e
    rw [Walk.mem_edges_toSubgraph, Walk.mem_edges_toSubgraph]
    have hm : c₂.edges = c.edges.map (Sym2.map (homLe hle)) := Walk.edges_map (homLe hle) c
    rw [hm, List.mem_map]
    constructor
    · rintro ⟨e', he', rfl⟩
      induction e' using Sym2.ind with | _ a b => exact he'
    · intro he
      exact ⟨e, he, by induction e using Sym2.ind with | _ a b => rfl⟩
  have hlen_eq : c₂.length = c.length := Walk.length_map _ _
  refine ⟨by omega, v₀, (hsup_eq v₀).mp hv₀, fun x hx hxv w hxw => ?_⟩
  exact (hedge_eq _).mp (hend x ((hsup_eq x).mpr hx) hxv w (hle hxw))

/-- **Theorem 3A (`halfClean_of_everyCycleIsEndCycle` — ALL `Δ`!):**
Every finite simple graph `G` (arbitrary `Δ` — both `H1` and `H2`!) whose even-degree subgraph
`evenSubgraph G` satisfies `EveryCycleIsEndCycle` admits **`HalfClean G`**! -/
theorem halfClean_of_everyCycleIsEndCycle {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hec : EveryCycleIsEndCycle (evenSubgraph G)) :
    HalfClean G := by
  classical
  suffices ∀ (m : ℕ) (G : SimpleGraph V) [DecidableRel G.Adj],
      G.edgeFinset.card = m → EveryCycleIsEndCycle (evenSubgraph G) → HalfClean G from
    this G.edgeFinset.card G rfl hec
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro G _ hm hec
    by_cases hcyc : ∃ (u : V) (c : (evenSubgraph G).Walk u u), c.IsCycle
    · rcases hcyc with ⟨u, c, hc⟩
      obtain ⟨h4, v₀, hv₀, hend⟩ := hec c hc
      let c_rot := c.rotate v₀ hv₀
      have hc_rot : c_rot.IsCycle := hc.rotate hv₀
      have h4_rot : 4 ≤ c_rot.length := by simpa [c_rot] using h4
      have hend_rot : ∀ x ∈ c_rot.support, x ≠ v₀ → ∀ w : V,
          (evenSubgraph G).Adj x w → s(x, w) ∈ c_rot.toSubgraph.edgeSet := by
        intro x hx hxv w hxw
        rw [Walk.mem_support_rotate_iff] at hx
        have hmem := hend x hx hxv w hxw
        rw [Walk.mem_edges_toSubgraph] at hmem ⊢
        exact (c.rotate_edges v₀ hv₀).mem_iff.mpr hmem
      obtain ⟨hv_inj, _, hv_adj_E, hv_deg2_E, _⟩ :=
        cycle_to_end_cycle c_rot hc_rot h4_rot hend_rot
      let v : Fin c_rot.length → V := fun i => c_rot.getVert i.val
      have hv_ev : ∀ i : Fin c_rot.length, Even (G.degree (v i)) := fun i =>
        (hv_adj_E i).2.1
      have hv_adj : ∀ i : Fin c_rot.length,
          G.Adj (v i) (v ⟨(i.val + 1) % c_rot.length, Nat.mod_lt _ (by omega)⟩) := fun i =>
        (hv_adj_E i).1
      have hv_deg2 : ∀ i : Fin c_rot.length, i.val ≠ 0 → ∀ w : V,
          G.Adj (v i) w → Even (G.degree w) →
          w = v ⟨i.val - 1, by omega⟩ ∨
          w = v ⟨(i.val + 1) % c_rot.length, Nat.mod_lt _ (by omega)⟩ := fun i hi0 w hvw hw_ev =>
        hv_deg2_E i hi0 w ⟨hvw, hv_ev i, hw_ev⟩
      refine halfClean_of_end_cycle_lift G h4_rot v hv_inj hv_ev hv_adj hv_deg2 ?_
      intro H _ _ hlt hev_le
      exact ih H.edgeFinset.card (by omega) H rfl (everyCycleIsEndCycle_mono hev_le hec)
    · -- No cycles in `evenSubgraph G` → `IsEvenForest G`!
      have hfor : IsEvenForest G := fun u c hc => hcyc ⟨u, c, hc⟩
      exact halfClean_of_evenForest G hfor

/-- **Theorem 3B (`pTree_of_everyCycleIsEndCycle` — ALL `Δ`!):**
Every 2-connected block `B` (arbitrary `Δ` — both `H1` and `H2`!) whose `evenSubgraph B` satisfies
`EveryCycleIsEndCycle` admits **FULL `PTree B`**! -/
theorem pTree_of_everyCycleIsEndCycle {W : Type*} [Fintype W] [DecidableEq W]
    (B : SimpleGraph W) [DecidableRel B.Adj]
    (h2c : IsTwoConnected B) (hec : EveryCycleIsEndCycle (evenSubgraph B)) :
    PTree B :=
  halfClean_implies_pTree_of_twoConnected h2c (halfClean_of_everyCycleIsEndCycle B hec)

/- ### Eulerian Triangle-Free Cacti (`HasCleanPair` & `PTree` — ALL `Δ`!) -/

/-- Helper: in any finite graph `F` with `∀ x, F.degree x ≠ 1` and `F.edgeSet.Nonempty`,
a maximal simple path closes into a simple cycle! -/
private lemma exists_cycle_of_no_deg1 {V : Type*} [Fintype V] [DecidableEq V]
    (F : SimpleGraph V) [DecidableRel F.Adj]
    (hne : F.edgeSet.Nonempty) (hno1 : ∀ x : V, F.degree x ≠ 1) :
    ∃ (u : V) (c : F.Walk u u), c.IsCycle := by
  classical
  rcases hne with ⟨e, he⟩
  induction e using Sym2.ind with | _ a₀ b₀ =>
  have hab : F.Adj a₀ b₀ := he
  let Pset : Set ℕ := {k : ℕ | ∃ (x y : V) (p : F.Walk x y), p.IsPath ∧ p.length = k}
  have hPne : Pset.Nonempty :=
    ⟨1, a₀, b₀, Walk.cons hab .nil, Walk.IsPath.cons Walk.IsPath.nil (by simp [hab.ne]), rfl⟩
  have hPbdd : BddAbove Pset := by
    refine ⟨Fintype.card V, ?_⟩
    rintro k ⟨x, y, p, hp, rfl⟩
    have h1 := p.length_support
    have h2 := hp.support_nodup.length_le_card
    omega
  have hge1 : 1 ≤ sSup Pset := le_csSup hPbdd
    ⟨a₀, b₀, Walk.cons hab .nil, Walk.IsPath.cons Walk.IsPath.nil (by simp [hab.ne]), rfl⟩
  rcases Nat.sSup_mem hPne hPbdd with ⟨x, y, p, hp, hplen⟩
  have hxy : y ≠ x := by
    intro h; subst h
    cases p with
    | nil => simp at hplen; omega
    | cons _ _ =>
      have hnd := hp.support_nodup
      simp only [Walk.support_cons, List.nodup_cons] at hnd
      exact hnd.1 (Walk.end_mem_support _)
  have hrev_nn : ¬p.reverse.Nil := by
    intro hn
    have h0 := Walk.Nil.length_eq_zero hn
    rw [Walk.length_reverse] at h0; omega
  let a := p.reverse.snd
  have hya : F.Adj y a := by
    cases hr : p.reverse with
    | nil => exact absurd (by simp [hr]) hrev_nn
    | @cons _ b _ hadj _ =>
      have hab' : a = b := by change p.reverse.snd = b; rw [hr]; simp [Walk.snd]
      rw [hab']; exact hadj
  have hdeg_ge2 : 2 ≤ F.degree y := by
    have hpos : 0 < F.degree y := by
      rw [← F.card_neighborFinset_eq_degree]
      exact Finset.card_pos.mpr ⟨a, (F.mem_neighborFinset y a).mpr hya⟩
    have hne1 := hno1 y
    omega
  have hex_z : ∃ z : V, F.Adj y z ∧ z ≠ a := by
    rw [← F.card_neighborFinset_eq_degree] at hdeg_ge2
    have ha_mem : a ∈ F.neighborFinset y := (F.mem_neighborFinset y a).mpr hya
    have her_pos : 0 < ((F.neighborFinset y).erase a).card := by
      have := Finset.card_erase_add_one ha_mem; omega
    obtain ⟨z, hz⟩ := Finset.card_pos.mp her_pos
    exact ⟨z, (F.mem_neighborFinset y z).mp (Finset.mem_erase.mp hz).2, (Finset.mem_erase.mp hz).1⟩
  rcases hex_z with ⟨z, hyz, hza⟩
  have hz_in : z ∈ p.support := by
    by_contra hnot
    let p_ext : F.Walk x z := p.append (Walk.cons hyz .nil)
    have hp_ext : p_ext.IsPath := by
      have hr : p_ext.reverse = Walk.cons hyz.symm p.reverse := by
        simp [p_ext, Walk.reverse_append]
      rw [← Walk.isPath_reverse_iff, hr]
      exact Walk.IsPath.cons hp.reverse (by simpa using hnot)
    have hmem : sSup Pset + 1 ∈ Pset := ⟨x, z, p_ext, hp_ext, by simp [p_ext, hplen]⟩
    have := le_csSup hPbdd hmem; omega
  have hz_rev : z ∈ p.reverse.support := by simpa using hz_in
  let q := p.reverse.takeUntil z hz_rev
  have hq_path : q.IsPath := hp.reverse.takeUntil hz_rev
  have hq_nn : ¬q.Nil := fun hn => hyz.ne (Walk.Nil.eq hn)
  have hq_ge2 : 2 ≤ q.length := by
    cases hq_eq : q with
    | nil => exact absurd (by simp [hq_eq]) hq_nn
    | @cons _ b _ hyb q' =>
      cases q' with
      | nil =>
        have hz_eq : z = a := by
          have hpref := Walk.take_spec p.reverse hz_rev
          change q.append (p.reverse.dropUntil z hz_rev) = p.reverse at hpref
          rw [hq_eq] at hpref
          have hsnd := congrArg Walk.snd hpref
          simpa [a] using hsnd
        exact absurd hz_eq hza
      | cons _ _ => simp
  have hcyc : (Walk.cons hyz.symm q).IsCycle := by
    rw [Walk.cons_isCycle_iff]
    refine ⟨hq_path, ?_⟩
    intro hmem_e
    cases hq_eq : q with
    | nil => exact absurd (by simp [hq_eq]) hq_nn
    | @cons _ b _ hyb q' =>
      rw [hq_eq] at hmem_e hq_path hq_ge2
      simp only [Walk.edges_cons, List.mem_cons, Sym2.eq_iff] at hmem_e
      rcases hmem_e with (⟨h1, _⟩ | ⟨hzb, _⟩) | hin
      · exact hyz.ne h1.symm
      · subst hzb
        cases q' with
        | nil => change 2 ≤ 1 at hq_ge2; omega
        | cons _ _ =>
          have hnd := hq_path.support_nodup
          simp only [Walk.support_cons, List.nodup_cons] at hnd
          exact hnd.2.1 (Walk.end_mem_support _)
      · have hy_in : y ∈ q'.support :=
          Walk.fst_mem_support_of_mem_edges q' (by simpa [Sym2.eq_swap] using hin)
        have hnd := hq_path.support_nodup
        simp only [Walk.support_cons, List.nodup_cons] at hnd
        exact hnd.1 hy_in
  exact ⟨z, Walk.cons hyz.symm q, hcyc⟩

/-- Helper: in any cactus `F`, deleting the edge set of a cycle `c` disconnects any two distinct
vertices of `c`. (Direct port of `C1OrderedEvenMatching` for Eulerian cactus end-cycle extraction.) -/
private lemma not_reach_del_cycle_of_cactus {V : Type*} [DecidableEq V]
    {F : SimpleGraph V} (hcac : IsCactus F) {u₀ : V} (c : F.Walk u₀ u₀) (hc : c.IsCycle)
    {x y : V} (hx : x ∈ c.support) (hy : y ∈ c.support) (hxy : x ≠ y) :
    ¬(delEdges F c.toSubgraph.edgeSet).Reachable x y := by
  intro ⟨p⟩
  let q := p.toPath.val
  have hq_path : q.IsPath := p.toPath.property
  have hex_bridge : ∃ (x' y' : V) (r : (delEdges F c.toSubgraph.edgeSet).Walk x' y'),
      r.IsPath ∧ x' ∈ c.support ∧ y' ∈ c.support ∧ x' ≠ y' ∧
      ∀ v ∈ r.support, v ∈ c.support → v = x' ∨ v = y' := by
    suffices ∀ (L : ℕ) (a b : V) (r : (delEdges F c.toSubgraph.edgeSet).Walk a b),
        r.IsPath → r.length = L → a ∈ c.support → b ∈ c.support → a ≠ b →
        ∃ (x' y' : V) (r' : (delEdges F c.toSubgraph.edgeSet).Walk x' y'),
          r'.IsPath ∧ x' ∈ c.support ∧ y' ∈ c.support ∧ x' ≠ y' ∧
          ∀ v ∈ r'.support, v ∈ c.support → v = x' ∨ v = y' from
      this q.length x y q hq_path rfl hx hy hxy
    intro L
    induction L using Nat.strong_induction_on with
    | h L ih =>
      intro a b r hr hlen ha hb hab
      by_cases hint : ∃ v ∈ r.support, v ∈ c.support ∧ v ≠ a ∧ v ≠ b
      · rcases hint with ⟨v, hvr, hvc, hva, hvb⟩
        let r₁ := r.takeUntil v hvr
        have hr₁_path : r₁.IsPath := hr.takeUntil hvr
        have hlt : r₁.length < L := by
          have hspec := Walk.take_spec r hvr
          have hsum := congrArg Walk.length hspec
          rw [Walk.length_append] at hsum
          have hdpos : 0 < (r.dropUntil v hvr).length := by
            cases hd : r.dropUntil v hvr with
            | nil => exact absurd rfl hvb
            | cons _ _ => simp
          dsimp only [r₁]; omega
        exact ih r₁.length hlt a v r₁ hr₁_path rfl ha hvc hva.symm
      · push Not at hint
        exact ⟨a, b, r, hr, ha, hb, hab, fun v hvr hvc => by
          by_cases hva : v = a
          · exact Or.inl hva
          · exact Or.inr (hint v hvr hvc hva)⟩
  rcases hex_bridge with ⟨x', y', r, hr_path, hx', hy', hx'y', hr_int⟩
  have hle : delEdges F c.toSubgraph.edgeSet ≤ F := delEdges_le F _
  let rF : F.Walk x' y' := r.map (homLe hle)
  have hrF_path : rF.IsPath := hr_path.map (homLe_injective hle)
  have hr_disj : ∀ e ∈ rF.edges, e ∉ c.toSubgraph.edgeSet := by
    intro e he
    have hm : rF.edges = r.edges.map (Sym2.map (homLe hle)) := Walk.edges_map (homLe hle) r
    rw [hm, List.mem_map] at he
    rcases he with ⟨e₀, he₀, rfl⟩
    have he₀_eq : Sym2.map (homLe hle) e₀ = e₀ := by
      induction e₀ using Sym2.ind with | _ s t => rfl
    rw [he₀_eq]
    have hmemG := Walk.edges_subset_edgeSet r he₀
    rw [delEdges_edgeSet] at hmemG
    exact hmemG.2
  let c_rot := c.rotate x' hx'
  have hc_rot : c_rot.IsCycle := hc.rotate hx'
  have hy'_rot : y' ∈ c_rot.support := by rw [Walk.mem_support_rotate_iff]; exact hy'
  let arc₁ := c_rot.takeUntil y' hy'_rot
  have harc₁_path : arc₁.IsPath := hc_rot.isPath_takeUntil hy'_rot
  have harc₁_nn : ¬arc₁.Nil := fun hn => hx'y' (Walk.Nil.eq hn)
  have harc₁_in_c : ∀ v ∈ arc₁.support, v ∈ c.support := by
    intro v hv
    have h1 : v ∈ c_rot.support := Walk.support_takeUntil_subset_support c_rot hy'_rot hv
    rwa [Walk.mem_support_rotate_iff] at h1
  let c₂ : F.Walk x' x' := arc₁.append rF.reverse
  have hc₂_cyc : c₂.IsCycle := by
    cases harc_eq : arc₁ with
    | nil => exact absurd (by simp [harc_eq]) harc₁_nn
    | @cons _ z _ hxz arc_tl =>
      have hc₂_eq : c₂ = Walk.cons hxz (arc_tl.append rF.reverse) := by
        simp [c₂, harc_eq]
      rw [hc₂_eq, Walk.cons_isCycle_iff]
      have htail_path : (arc_tl.append rF.reverse).IsPath := by
        rw [Walk.isPath_def, Walk.support_append]
        have h1 : arc_tl.support.Nodup := by
          rw [harc_eq] at harc₁_path
          exact harc₁_path.of_cons.support_nodup
        have h2 : rF.reverse.support.tail.Nodup := hrF_path.reverse.support_nodup.tail
        rw [List.nodup_append]
        refine ⟨h1, h2, ?_⟩
        intro u hu1 u' hu2 hu_eq
        subst hu_eq
        have hu_in_c : u ∈ c.support :=
          harc₁_in_c u (by rw [harc_eq]; exact List.mem_cons_of_mem x' hu1)
        have hu_in_r : u ∈ r.support := by
          have hmem : u ∈ rF.reverse.support := List.mem_of_mem_tail hu2
          rw [Walk.support_reverse, List.mem_reverse] at hmem
          simpa [rF, Walk.support_map, homLe] using hmem
        have hu_ne_y' : u ≠ y' := by
          intro h; subst h
          have hnd_r := hrF_path.reverse.support_nodup
          cases hrrev : rF.reverse with
          | nil =>
            have h0 : rF.length = 0 := by rw [← Walk.length_reverse, hrrev]; rfl
            have h1 : r.length = 0 := by have hlm : rF.length = r.length := Walk.length_map (homLe hle) r; omega
            cases r with
            | nil => exact hx'y' rfl
            | cons _ _ => simp at h1
          | cons _ _ =>
            rw [hrrev, Walk.support_cons, List.nodup_cons] at hnd_r
            rw [hrrev, Walk.support_cons, List.tail_cons] at hu2
            exact hnd_r.1 hu2
        have hu_ne_x' : u ≠ x' := by
          intro h; subst h
          rw [harc_eq] at harc₁_path
          have hnd := harc₁_path.support_nodup
          simp only [Walk.support_cons, List.nodup_cons] at hnd
          exact hnd.1 hu1
        rcases hr_int u hu_in_r hu_in_c with h | h
        · exact hu_ne_x' h
        · exact hu_ne_y' h
      refine ⟨htail_path, ?_⟩
      intro hmem
      rw [Walk.edges_append, List.mem_append] at hmem
      rcases hmem with h1 | h2
      · rw [harc_eq] at harc₁_path
        have hnd := harc₁_path.isTrail.edges_nodup
        simp only [Walk.edges_cons, List.nodup_cons] at hnd
        exact hnd.1 h1
      · have hmem_r : s(x', z) ∈ rF.edges := by simpa using h2
        have hmem_c : s(x', z) ∈ c.toSubgraph.edgeSet := by
          rw [Walk.mem_edges_toSubgraph]
          have h1 : s(x', z) ∈ arc₁.edges := by rw [harc_eq]; simp
          have h2 : s(x', z) ∈ c_rot.edges := by
            have hspec := Walk.take_spec c_rot hy'_rot
            rw [← hspec, Walk.edges_append, List.mem_append]; exact Or.inl h1
          exact (c.rotate_edges x' hx').mem_iff.mp h2
        exact hr_disj _ hmem_r hmem_c
  have hshare : ∃ e : Sym2 V, e ∈ c.edges ∧ e ∈ c₂.edges := by
    cases harc_eq : arc₁ with
    | nil => exact absurd (by simp [harc_eq]) harc₁_nn
    | @cons _ z _ hxz arc_tl =>
      refine ⟨s(x', z), ?_, by simp [c₂, harc_eq]⟩
      have h1 : s(x', z) ∈ arc₁.edges := by rw [harc_eq]; simp
      have h2 : s(x', z) ∈ c_rot.edges := by
        have hspec := Walk.take_spec c_rot hy'_rot
        rw [← hspec, Walk.edges_append, List.mem_append]; exact Or.inl h1
      exact (c.rotate_edges x' hx').mem_iff.mp h2
  have heq := hcac c c₂ hc hc₂_cyc hshare
  cases hr_eq : rF with
  | nil => exact absurd rfl hx'y'
  | @cons _ z _ hxz r' =>
    have hmem_r : s(x', z) ∈ rF.edges := by rw [hr_eq]; simp
    have hmem_c2 : s(x', z) ∈ c₂.toSubgraph.edgeSet := by
      rw [Walk.mem_edges_toSubgraph, Walk.edges_append, List.mem_append]
      right; simpa using hmem_r
    rw [← heq] at hmem_c2
    exact hr_disj _ hmem_r hmem_c2

/-- **End-Cycle Extraction for Eulerian / Min-Degree-2 Triangle-Free Cacti:**
Every finite triangle-free cactus `F` with `F.edgeSet.Nonempty` and `∀ x, F.degree x ≠ 1`
contains a simple cycle `c` of length `≥ 4` based at some `v₀` whose every non-`v₀` vertex
has ALL its `F`-incident edges inside `c`! -/
theorem exists_end_cycle_of_minDeg2_triangleFreeCactus {V : Type*} [Fintype V] [DecidableEq V]
    (F : SimpleGraph V) [DecidableRel F.Adj]
    (hcac : IsCactus F) (htf : IsTriangleFree F)
    (hne : F.edgeSet.Nonempty) (hno1 : ∀ x : V, F.degree x ≠ 1) :
    ∃ (v₀ : V) (c : F.Walk v₀ v₀),
      c.IsCycle ∧ 4 ≤ c.length ∧
      ∀ x ∈ c.support, x ≠ v₀ → ∀ w : V, F.Adj x w → s(x, w) ∈ c.toSubgraph.edgeSet := by
  classical
  let Rcard : ∀ {u : V}, F.Walk u u → V → ℕ := fun c v =>
    (Finset.univ.filter (fun z : V => (delEdges F c.toSubgraph.edgeSet).Reachable v z)).card
  let Mset : Set ℕ :=
    {k : ℕ | ∃ (u : V) (c : F.Walk u u) (v : V), c.IsCycle ∧ v ∈ c.support ∧ Rcard c v = k}
  obtain ⟨u₀, c₀, hc₀⟩ := exists_cycle_of_no_deg1 F hne hno1
  have hMne : Mset.Nonempty :=
    ⟨Rcard c₀ u₀, u₀, c₀, u₀, hc₀, Walk.start_mem_support c₀, rfl⟩
  have hMbdd : BddAbove Mset := by
    refine ⟨Fintype.card V, ?_⟩
    rintro k ⟨u, c, v, _, _, rfl⟩
    exact Finset.card_le_univ _
  rcases Nat.sSup_mem hMne hMbdd with ⟨u, c, v_cut, hc, hv_cut, hRmax⟩
  -- Prove that every `x ∈ c.support`, `x ≠ v_cut` has NO neighbor outside `c`!
  have hend : ∀ x ∈ c.support, x ≠ v_cut → ∀ w : V, F.Adj x w → s(x, w) ∈ c.toSubgraph.edgeSet := by
    intro x hx hxv w hxw
    by_contra hnot_e
    -- `H_del := delEdges F c.toSubgraph.edgeSet` has an edge `x - w`, and every `z ≠ x`
    -- reachable from `x` in `H_del` lies OUTSIDE `c.support` (by `not_reach_del_cycle_of_cactus`),
    -- hence keeps its full `F`-degree `≠ 1` in `H_del`!
    let H_del := delEdges F c.toSubgraph.edgeSet
    have hxw_del : H_del.Adj x w := ⟨hxw, hnot_e⟩
    have hreach_not_c : ∀ z : V, z ≠ x → H_del.Reachable x z → z ∉ c.support := by
      intro z hzx hrz hzc
      exact not_reach_del_cycle_of_cactus hcac c hc hx hzc hzx.symm hrz
    -- Restrict `H_del` to the `x`-component (keeping `x`'s edges in `H_del`) and find a cycle `c'_del`!
    -- Specifically, every vertex `z ≠ x` reachable from `x` in `H_del` has `H_del.degree z = F.degree z ≥ 2`!
    have hdeg_del : ∀ z : V, z ≠ x → H_del.Reachable x z → 2 ≤ H_del.degree z := by
      intro z hzx hrz
      have hz_not_c : z ∉ c.support := hreach_not_c z hzx hrz
      have hdeg_eq : H_del.degree z = F.degree z := by
        rw [← H_del.card_neighborFinset_eq_degree, ← F.card_neighborFinset_eq_degree]
        congr 1; ext y
        simp only [mem_neighborFinset, H_del]
        change (F.Adj z y ∧ s(z, y) ∉ c.toSubgraph.edgeSet) ↔ F.Adj z y
        refine ⟨fun h => h.1, fun hzy => ⟨hzy, fun hmem => ?_⟩⟩
        rw [Walk.mem_edges_toSubgraph] at hmem
        exact hz_not_c (Walk.fst_mem_support_of_mem_edges c hmem)
      rw [hdeg_eq]
      have hpos : 0 < F.degree z := by
        rcases hrz with ⟨p⟩
        cases hp_rev : p.reverse with
        | nil =>
          have h0 : p.reverse.length = 0 := by simp [hp_rev]
          rw [Walk.length_reverse] at h0
          cases p with
          | nil => exact absurd rfl hzx
          | cons _ _ => simp at h0
        | @cons _ y _ hzy _ =>
          rw [← F.card_neighborFinset_eq_degree]
          exact Finset.card_pos.mpr ⟨y, (F.mem_neighborFinset z y).mpr hzy.1⟩
      have := hno1 z
      omega
    -- Maximize length of simple paths in `H_del` starting at `x` to get a cycle `c'_del` in `x`-component!
    have hex_c' : ∃ (u' : V) (c'_del : H_del.Walk u' u'),
        c'_del.IsCycle ∧ ∀ z ∈ c'_del.support, H_del.Reachable x z := by
      let Pset : Set ℕ := {k : ℕ | ∃ (y : V) (p : H_del.Walk x y), p.IsPath ∧ p.length = k}
      have hPne : Pset.Nonempty :=
        ⟨1, w, Walk.cons hxw_del .nil, Walk.IsPath.cons Walk.IsPath.nil (by simp [hxw_del.ne]), rfl⟩
      have hPbdd : BddAbove Pset := by
        refine ⟨Fintype.card V, ?_⟩
        rintro k ⟨y, p, hp, rfl⟩
        have h1 := p.length_support; have h2 := hp.support_nodup.length_le_card; omega
      have hge1 : 1 ≤ sSup Pset := le_csSup hPbdd
        ⟨w, Walk.cons hxw_del .nil, Walk.IsPath.cons Walk.IsPath.nil (by simp [hxw_del.ne]), rfl⟩
      rcases Nat.sSup_mem hPne hPbdd with ⟨y, p, hp, hplen⟩
      have hyx : y ≠ x := by
        intro h; subst h
        cases p with
        | nil => simp at hplen; omega
        | cons _ _ =>
          have hnd := hp.support_nodup
          simp only [Walk.support_cons, List.nodup_cons] at hnd
          exact hnd.1 (Walk.end_mem_support _)
      have hrev_nn : ¬p.reverse.Nil := by
        intro hn; have h0 := Walk.Nil.length_eq_zero hn; rw [Walk.length_reverse] at h0; omega
      let a := p.reverse.snd
      have hya : H_del.Adj y a := by
        cases hr : p.reverse with
        | nil => exact absurd (by simp [hr]) hrev_nn
        | @cons _ b _ hadj _ =>
          have hab' : a = b := by change p.reverse.snd = b; rw [hr]; simp [Walk.snd]
          rw [hab']; exact hadj
      have hdeg2 : 2 ≤ H_del.degree y := hdeg_del y hyx ⟨p⟩
      have hex_z : ∃ z : V, H_del.Adj y z ∧ z ≠ a := by
        rw [← H_del.card_neighborFinset_eq_degree] at hdeg2
        have ha_mem : a ∈ H_del.neighborFinset y := (H_del.mem_neighborFinset y a).mpr hya
        have her_pos : 0 < ((H_del.neighborFinset y).erase a).card := by
          have := Finset.card_erase_add_one ha_mem; omega
        obtain ⟨z, hz⟩ := Finset.card_pos.mp her_pos
        exact ⟨z, (H_del.mem_neighborFinset y z).mp (Finset.mem_erase.mp hz).2,
          (Finset.mem_erase.mp hz).1⟩
      rcases hex_z with ⟨z, hyz, hza⟩
      have hz_in : z ∈ p.support := by
        by_contra hnot
        let p_ext : H_del.Walk x z := p.append (Walk.cons hyz .nil)
        have hp_ext : p_ext.IsPath := by
          have hr : p_ext.reverse = Walk.cons hyz.symm p.reverse := by
            simp [p_ext, Walk.reverse_append]
          rw [← Walk.isPath_reverse_iff, hr]
          exact Walk.IsPath.cons hp.reverse (by simpa using hnot)
        have hmem : sSup Pset + 1 ∈ Pset := ⟨z, p_ext, hp_ext, by simp [p_ext, hplen]⟩
        have := le_csSup hPbdd hmem; omega
      have hz_rev : z ∈ p.reverse.support := by simpa using hz_in
      let q := p.reverse.takeUntil z hz_rev
      have hq_path : q.IsPath := hp.reverse.takeUntil hz_rev
      have hq_nn : ¬q.Nil := fun hn => hyz.ne (Walk.Nil.eq hn)
      have hq_ge2 : 2 ≤ q.length := by
        cases hq_eq : q with
        | nil => exact absurd (by simp [hq_eq]) hq_nn
        | @cons _ b _ hyb q' =>
          cases q' with
          | nil =>
            have hz_eq : z = a := by
              have hpref := Walk.take_spec p.reverse hz_rev
              change q.append (p.reverse.dropUntil z hz_rev) = p.reverse at hpref
              rw [hq_eq] at hpref
              have hsnd := congrArg Walk.snd hpref
              simpa [a] using hsnd
            exact absurd hz_eq hza
          | cons _ _ => simp
      have hcyc' : (Walk.cons hyz.symm q).IsCycle := by
        rw [Walk.cons_isCycle_iff]
        refine ⟨hq_path, ?_⟩
        intro hmem_e
        cases hq_eq : q with
        | nil => exact absurd (by simp [hq_eq]) hq_nn
        | @cons _ b _ hyb q' =>
          rw [hq_eq] at hmem_e hq_path hq_ge2
          simp only [Walk.edges_cons, List.mem_cons, Sym2.eq_iff] at hmem_e
          rcases hmem_e with (⟨h1, _⟩ | ⟨hzb, _⟩) | hin
          · exact hyz.ne h1.symm
          · subst hzb
            cases q' with
            | nil => change 2 ≤ 1 at hq_ge2; omega
            | cons _ _ =>
              have hnd := hq_path.support_nodup
              simp only [Walk.support_cons, List.nodup_cons] at hnd
              exact hnd.2.1 (Walk.end_mem_support _)
          · have hy_in : y ∈ q'.support :=
              Walk.fst_mem_support_of_mem_edges q' (by simpa [Sym2.eq_swap] using hin)
            have hnd := hq_path.support_nodup
            simp only [Walk.support_cons, List.nodup_cons] at hnd
            exact hnd.1 hy_in
      refine ⟨z, Walk.cons hyz.symm q, hcyc', fun v hv => ?_⟩
      simp only [Walk.support_cons, List.mem_cons] at hv
      rcases hv with rfl | hvq
      · exact ⟨p.takeUntil v hz_in⟩
      · have hvp : v ∈ p.support := by
          have h1 : v ∈ p.reverse.support := Walk.support_takeUntil_subset_support _ _ hvq
          simpa using h1
        exact ⟨p.takeUntil v hvp⟩
    obtain ⟨u', c'_del, hc'_del, hc'_reach⟩ := hex_c'
    have hle_del : H_del ≤ F := delEdges_le F _
    let c' : F.Walk u' u' := c'_del.map (homLe hle_del)
    have hc' : c'.IsCycle := hc'_del.map (homLe_injective hle_del)
    obtain ⟨p_x⟩ := hc'_reach u' (Walk.start_mem_support c'_del)
    have hex_first : ∃ (v_cut' : V) (p₀ : H_del.Walk x v_cut'),
        v_cut' ∈ c'_del.support ∧ ∀ v ∈ p₀.support, v ∈ c'_del.support → v = v_cut' := by
      suffices ∀ (L : ℕ) (t : V) (p : H_del.Walk x t), p.length = L → t ∈ c'_del.support →
          ∃ (v_cut' : V) (p₀ : H_del.Walk x v_cut'),
            v_cut' ∈ c'_del.support ∧ ∀ v ∈ p₀.support, v ∈ c'_del.support → v = v_cut' from
        this p_x.length u' p_x rfl (Walk.start_mem_support c'_del)
      intro L
      induction L using Nat.strong_induction_on with
      | h L ih =>
        intro t p hlen ht
        by_cases hearly : ∃ v ∈ p.support, v ∈ c'_del.support ∧ v ≠ t
        · rcases hearly with ⟨v, hvp, hvc', hvt⟩
          let p₁ := p.takeUntil v hvp
          have hlt : p₁.length < L := by
            have hspec := Walk.take_spec p hvp
            have hsum := congrArg Walk.length hspec
            rw [Walk.length_append] at hsum
            have hdpos : 0 < (p.dropUntil v hvp).length := by
              cases hd : p.dropUntil v hvp with
              | nil => exact absurd rfl hvt
              | cons _ _ => simp
            dsimp only [p₁]; omega
          exact ih p₁.length hlt v p₁ rfl hvc'
        · push Not at hearly
          exact ⟨t, p, ht, fun v hvp hvc' => by by_contra hne; exact hne (hearly v hvp hvc')⟩
    rcases hex_first with ⟨v_cut', p₀, hv_cut'_del, hp₀_first⟩
    have hv_cut' : v_cut' ∈ c'.support := by
      simpa [c', Walk.support_map, homLe] using hv_cut'_del
    let H_del' := delEdges F c'.toSubgraph.edgeSet
    have hedge_c'_iff : ∀ e, e ∈ c'.toSubgraph.edgeSet ↔ e ∈ c'_del.edges := by
      intro e
      rw [Walk.mem_edges_toSubgraph]
      have hm : c'.edges = c'_del.edges.map (Sym2.map (homLe hle_del)) := Walk.edges_map (homLe hle_del) c'_del
      rw [hm, List.mem_map]
      constructor
      · rintro ⟨e₀, he₀, rfl⟩
        induction e₀ using Sym2.ind with | _ a b => exact he₀
      · intro he; exact ⟨e, he, by induction e using Sym2.ind with | _ a b => rfl⟩
    have hp₀_avoid_c' : H_del'.Reachable v_cut' x := by
      suffices ∀ {a b : V} (q : H_del.Walk a b),
          (∀ v ∈ q.support, v ∈ c'_del.support → v = b) → H_del'.Reachable a b from
        (this p₀ hp₀_first).symm
      intro a b q hq
      induction q with
      | nil => exact SimpleGraph.Reachable.refl _
      | @cons a₁ a₂ b hadj q' ih =>
        have ha1_ne : a₁ ≠ b → a₁ ∉ c'_del.support := fun hne hm => hne (hq a₁ (by simp) hm)
        have hreach_tl : H_del'.Reachable a₂ b :=
          ih (fun v hv hv' => hq v (List.mem_cons_of_mem a₁ hv) hv')
        by_cases ha1b : a₁ = b
        · subst ha1b; exact SimpleGraph.Reachable.refl _
        · have hnot_e' : s(a₁, a₂) ∉ c'.toSubgraph.edgeSet := fun hmem =>
            ha1_ne ha1b (Walk.fst_mem_support_of_mem_edges c'_del ((hedge_c'_iff _).mp hmem))
          exact SimpleGraph.Reachable.trans ⟨Walk.cons ⟨hadj.1, hnot_e'⟩ .nil⟩ hreach_tl
    have hc_disj_c' : ∀ e ∈ c.toSubgraph.edgeSet, e ∉ c'.toSubgraph.edgeSet := by
      intro e he1 he2
      have he₀ : e ∈ c'_del.edges := (hedge_c'_iff e).mp he2
      have heH : e ∈ H_del.edgeSet := Walk.edges_subset_edgeSet c'_del he₀
      rw [delEdges_edgeSet] at heH
      exact heH.2 he1
    have hreach_x_vcut : H_del'.Reachable x v_cut := by
      let c_rot := c.rotate x hx
      have hv_rot : v_cut ∈ c_rot.support := by rw [Walk.mem_support_rotate_iff]; exact hv_cut
      let q := c_rot.takeUntil v_cut hv_rot
      have hq_edges : ∀ e ∈ q.edges, e ∈ c.toSubgraph.edgeSet := by
        intro e he
        rw [Walk.mem_edges_toSubgraph]
        have hspec := Walk.take_spec c_rot hv_rot
        have h1 : e ∈ c_rot.edges := by
          rw [← hspec, Walk.edges_append, List.mem_append]; exact Or.inl he
        exact (c.rotate_edges x hx).mem_iff.mp h1
      suffices ∀ {a b : V} (r : F.Walk a b),
          (∀ e ∈ r.edges, e ∉ c'.toSubgraph.edgeSet) → H_del'.Reachable a b from
        this q (fun e he => hc_disj_c' e (hq_edges e he))
      intro a b r hr
      induction r with
      | nil => exact SimpleGraph.Reachable.refl _
      | @cons a₁ a₂ b hadj r' ih =>
        exact SimpleGraph.Reachable.trans
          ⟨Walk.cons ⟨hadj, hr _ (by simp)⟩ .nil⟩
          (ih (fun e he => hr e (List.mem_cons_of_mem _ he)))
    have hsub_R :
        Finset.univ.filter (fun v : V => H_del.Reachable v_cut v) ⊂
        Finset.univ.filter (fun v : V => H_del'.Reachable v_cut' v) := by
      rw [Finset.ssubset_iff_of_subset]
      · refine ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp₀_avoid_c'⟩, fun hx_in => ?_⟩
        exact not_reach_del_cycle_of_cactus hcac c hc hv_cut hx hxv.symm (Finset.mem_filter.mp hx_in).2
      · intro v hv
        have hreach_v : H_del.Reachable v_cut v := (Finset.mem_filter.mp hv).2
        have hreach_v' : H_del'.Reachable v_cut v := by
          rcases hreach_v with ⟨q⟩
          suffices ∀ {a b : V} (r : H_del.Walk a b), H_del.Reachable v_cut a → H_del'.Reachable a b from
            this q (SimpleGraph.Reachable.refl _)
          intro a b r ha
          induction r with
          | nil => exact SimpleGraph.Reachable.refl _
          | @cons a₁ a₂ b hadj r' ih =>
            have hnot_e' : s(a₁, a₂) ∉ c'.toSubgraph.edgeSet := fun hmem =>
              not_reach_del_cycle_of_cactus hcac c hc hx hv_cut hxv
                ((hc'_reach a₁ (Walk.fst_mem_support_of_mem_edges c'_del ((hedge_c'_iff _).mp hmem))).trans ha.symm)
            exact SimpleGraph.Reachable.trans
              ⟨Walk.cons ⟨hadj.1, hnot_e'⟩ .nil⟩
              (ih (ha.trans ⟨Walk.cons hadj .nil⟩))
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          hp₀_avoid_c'.trans (hreach_x_vcut.trans hreach_v')⟩
    have hgt : Rcard c v_cut < Rcard c' v_cut' := Finset.card_lt_card hsub_R
    have hle' := le_csSup hMbdd ⟨u', c', v_cut', hc', hv_cut', rfl⟩
    omega
  -- Rotate `c` to start at `v_cut`, and show `4 ≤ c_rot.length` via `htf`!
  let c_rot := c.rotate v_cut hv_cut
  have hc_rot : c_rot.IsCycle := hc.rotate hv_cut
  have h4 : 4 ≤ c_rot.length := by
    have h3 : 3 ≤ c_rot.length := hc_rot.three_le_length
    by_contra hlt4
    have hlen3 : c_rot.length = 3 := by omega
    have h01 := c_rot.adj_getVert_succ (by omega : 0 < c_rot.length)
    have h12 := c_rot.adj_getVert_succ (by omega : 1 < c_rot.length)
    have h23 := c_rot.adj_getVert_succ (by omega : 2 < c_rot.length)
    have h30 : c_rot.getVert 3 = c_rot.getVert 0 := by
      rw [← hlen3, Walk.getVert_length, Walk.getVert_zero]
    rw [h30] at h23
    exact htf _ _ _ h01 h12 h23
  refine ⟨v_cut, c_rot, hc_rot, h4, fun x hx hxv w hxw => ?_⟩
  rw [Walk.mem_support_rotate_iff] at hx
  have hmem := hend x hx hxv w hxw
  rw [Walk.mem_edges_toSubgraph] at hmem ⊢
  exact (c.rotate_edges v_cut hv_cut).mem_iff.mpr hmem

/-- Helper: trace a simple arc of length `d` (`1 ≤ d < k`) along a cycle `v : Fin k → V`
starting at index `a`. -/
private def cycleArcWalk {V : Type*} {G : SimpleGraph V} {k : ℕ} (hk : 0 < k)
    (v : Fin k → V)
    (hv_adj : ∀ i : Fin k, G.Adj (v i) (v ⟨(i.val + 1) % k, Nat.mod_lt _ hk⟩)) :
    (a d : ℕ) → G.Walk (v ⟨a % k, Nat.mod_lt _ hk⟩) (v ⟨(a + d) % k, Nat.mod_lt _ hk⟩)
  | a, 0 => Walk.nil
  | a, d + 1 =>
    have hadj : G.Adj (v ⟨a % k, Nat.mod_lt _ hk⟩) (v ⟨(a + 1) % k, Nat.mod_lt _ hk⟩) := by
      have h := hv_adj ⟨a % k, Nat.mod_lt _ hk⟩
      have hmod : (a % k + 1) % k = (a + 1) % k := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      simpa [hmod] using h
    have hcast : (a + 1 + d) % k = (a + (d + 1)) % k := by congr 1; omega
    Walk.cons hadj ((cycleArcWalk hk v hv_adj (a + 1) d).copy rfl (congrArg v (Fin.ext hcast)))

private lemma cycleArcWalk_support {V : Type*} {G : SimpleGraph V} {k : ℕ} (hk : 0 < k)
    (v : Fin k → V)
    (hv_adj : ∀ i : Fin k, G.Adj (v i) (v ⟨(i.val + 1) % k, Nat.mod_lt _ hk⟩))
    (a d : ℕ) :
    (cycleArcWalk hk v hv_adj a d).support =
      (List.range (d + 1)).map (fun t => v ⟨(a + t) % k, Nat.mod_lt _ hk⟩) := by
  induction d generalizing a with
  | zero => simp [cycleArcWalk]
  | succ d ih =>
    simp only [cycleArcWalk, Walk.support_cons, Walk.support_copy, ih (a + 1)]
    conv_rhs => rw [List.range_succ_eq_map, List.map_cons, List.map_map]
    refine congrArg₂ List.cons (congrArg v (Fin.ext (by dsimp))) ?_
    apply List.map_congr_left
    intro t _
    congr 1; exact Fin.ext (by dsimp; congr 1; omega)

private lemma cycleArcWalk_isPath {V : Type*} {G : SimpleGraph V} {k : ℕ} (hk : 0 < k)
    (v : Fin k → V) (hv_inj : Function.Injective v)
    (hv_adj : ∀ i : Fin k, G.Adj (v i) (v ⟨(i.val + 1) % k, Nat.mod_lt _ hk⟩))
    (a d : ℕ) (hdk : d < k) :
    (cycleArcWalk hk v hv_adj a d).IsPath := by
  rw [Walk.isPath_def, cycleArcWalk_support]
  rw [List.nodup_map_iff_inj_on List.nodup_range]
  intro t₁ ht₁ t₂ ht₂ heq
  rw [List.mem_range] at ht₁ ht₂
  have hmod := congrArg Fin.val (hv_inj heq)
  dsimp at hmod
  have h1 : (a + t₁) % k = (a % k + t₁) % k := by simp only [Nat.add_mod, Nat.mod_mod]
  have h2 : (a + t₂) % k = (a % k + t₂) % k := by simp only [Nat.add_mod, Nat.mod_mod]
  rw [h1, h2] at hmod
  have ham : a % k < k := Nat.mod_lt a hk
  by_cases ha1 : a % k + t₁ < k <;> by_cases ha2 : a % k + t₂ < k
  · rw [Nat.mod_eq_of_lt ha1, Nat.mod_eq_of_lt ha2] at hmod; omega
  · have hm2 : (a % k + t₂) % k = a % k + t₂ - k := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [Nat.mod_eq_of_lt ha1, hm2] at hmod; omega
  · have hm1 : (a % k + t₁) % k = a % k + t₁ - k := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [hm1, Nat.mod_eq_of_lt ha2] at hmod; omega
  · have hm1 : (a % k + t₁) % k = a % k + t₁ - k := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    have hm2 : (a % k + t₂) % k = a % k + t₂ - k := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [hm1, hm2] at hmod; omega

private lemma cycleArcWalk_edges {V : Type*} {G : SimpleGraph V} {k : ℕ} (hk : 0 < k)
    (v : Fin k → V)
    (hv_adj : ∀ i : Fin k, G.Adj (v i) (v ⟨(i.val + 1) % k, Nat.mod_lt _ hk⟩))
    (a d : ℕ) (e : Sym2 V) :
    e ∈ (cycleArcWalk hk v hv_adj a d).toSubgraph.edgeSet ↔
      ∃ t : ℕ, t < d ∧
        e = s(v ⟨(a + t) % k, Nat.mod_lt _ hk⟩, v ⟨(a + t + 1) % k, Nat.mod_lt _ hk⟩) := by
  rw [Walk.mem_edges_toSubgraph]
  induction d generalizing a with
  | zero => simp [cycleArcWalk]
  | succ d ih =>
    simp only [cycleArcWalk, Walk.edges_cons, List.mem_cons, Walk.edges_copy, ih (a + 1)]
    constructor
    · rintro (rfl | ⟨t, ht, rfl⟩)
      · exact ⟨0, by omega, by simp⟩
      · refine ⟨t + 1, by omega, ?_⟩
        congr 2 <;> exact Fin.ext (by dsimp; congr 1; omega)
    · rintro ⟨t, ht, rfl⟩
      cases t with
      | zero => left; simp
      | succ t' =>
        right
        refine ⟨t', by omega, ?_⟩
        congr 2 <;> exact Fin.ext (by dsimp; congr 1; omega)

/-- **Theorem 3C (`hasCleanPair_of_eulerian_triangleFreeCactus` — ALL `Δ`!):**
Every finite Eulerian (`∀ v, Even (G.degree v)`) triangle-free cactus `G` admits a disjoint
clean pair **`HasCleanPair G`**! -/
theorem hasCleanPair_of_eulerian_triangleFreeCactus {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (heul : ∀ v : V, Even (G.degree v))
    (hcac : IsCactus G) (htf : IsTriangleFree G) :
    HasCleanPair G := by
  classical
  suffices ∀ (m : ℕ) (G : SimpleGraph V) [DecidableRel G.Adj],
      G.edgeFinset.card = m → (∀ v : V, Even (G.degree v)) →
      IsCactus G → IsTriangleFree G → HasCleanPair G from
    this G.edgeFinset.card G rfl heul hcac htf
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro G _ hm heul hcac htf
    by_cases hne : G.edgeSet.Nonempty
    · have hno1 : ∀ x : V, G.degree x ≠ 1 := fun x h1 => by
        rcases heul x with ⟨r, hr⟩; omega
      obtain ⟨v₀, c, hc, h4, hend⟩ :=
        exists_end_cycle_of_minDeg2_triangleFreeCactus G hcac htf hne hno1
      obtain ⟨hv_inj, hv0, hv_adj, hv_deg2, hc_edges⟩ := cycle_to_end_cycle c hc h4 hend
      let k := c.length
      have hk : 4 ≤ k := h4
      have hk_pos : 0 < k := by omega
      let v : Fin k → V := fun i => c.getVert i.val
      let C_edges : Set (Sym2 V) := c.toSubgraph.edgeSet
      let G' := delEdges G C_edges
      have hG'_le : G' ≤ G := delEdges_le G _
      have hG'_lt : G'.edgeFinset.card < m := by
        rw [← hm]
        refine Finset.card_lt_card (Finset.ssubset_iff_of_subset
          (fun e he => by rw [mem_edgeFinset] at he ⊢; exact SimpleGraph.edgeSet_mono hG'_le he) |>.mpr
          ⟨s(v ⟨0, hk_pos⟩, v ⟨1 % k, Nat.mod_lt _ hk_pos⟩),
           mem_edgeFinset.mpr (hv_adj ⟨0, hk_pos⟩), fun hmem => by
            rw [mem_edgeFinset] at hmem
            exact hmem.2 ((hc_edges _).mpr ⟨⟨0, hk_pos⟩, rfl⟩)⟩)
      -- Degree formulas in `G'`:
      -- `v 0` loses 2 edges (`v 1` and `v (k-1)`), `v i` (`i ≠ 0`) has degree 0, others unchanged!
      have hdeg_i0 : ∀ i : Fin k, i.val ≠ 0 → G'.degree (v i) = 0 := by
        intro i hi0
        rw [← G'.card_neighborFinset_eq_degree, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro w hw
        have hadj : G'.Adj (v i) w := (G'.mem_neighborFinset (v i) w).mp hw
        exact hadj.2 (hend (v i) (Walk.getVert_mem_support c i.val)
          (fun h => hi0 (congrArg Fin.val (hv_inj (h.trans hv0.symm)))) w hadj.1)
      have hdeg_v0 : G'.degree (v ⟨0, hk_pos⟩) + 2 = G.degree (v ⟨0, hk_pos⟩) := by
        let w1 := v ⟨1, by omega⟩
        let wk := v ⟨k - 1, by omega⟩
        have hw1_ne_wk : w1 ≠ wk := fun h => by
          have := congrArg Fin.val (hv_inj h); dsimp at this; omega
        have hadj_w1 : G.Adj (v ⟨0, hk_pos⟩) w1 := by
          have h := hv_adj ⟨0, hk_pos⟩
          have h1 : (⟨(0 + 1) % k, Nat.mod_lt _ hk_pos⟩ : Fin k) = ⟨1, by omega⟩ :=
            Fin.ext (by dsimp; exact Nat.mod_eq_of_lt (by omega))
          rw [h1] at h; exact h
        have hadj_wk : G.Adj (v ⟨0, hk_pos⟩) wk := by
          have h := hv_adj ⟨k - 1, by omega⟩
          have h0 : (⟨(k - 1 + 1) % k, Nat.mod_lt _ hk_pos⟩ : Fin k) = ⟨0, hk_pos⟩ :=
            Fin.ext (by
              dsimp
              have hk1 : k - 1 + 1 = k := by omega
              rw [hk1, Nat.mod_self])
          rw [h0] at h; exact h.symm
        have hN_eq : G'.neighborFinset (v ⟨0, hk_pos⟩) =
            ((G.neighborFinset (v ⟨0, hk_pos⟩)).erase w1).erase wk := by
          ext z
          simp only [mem_neighborFinset, Finset.mem_erase, G']
          change (G.Adj (v ⟨0, hk_pos⟩) z ∧ s(v ⟨0, hk_pos⟩, z) ∉ C_edges) ↔
            z ≠ wk ∧ z ≠ w1 ∧ G.Adj (v ⟨0, hk_pos⟩) z
          constructor
          · rintro ⟨hgz, hnot⟩
            refine ⟨fun h => hnot ?_, fun h => hnot ?_, hgz⟩
            · subst h
              rw [hc_edges]
              refine ⟨⟨k - 1, by omega⟩, ?_⟩
              have h0 : (⟨(k - 1 + 1) % k, Nat.mod_lt _ hk_pos⟩ : Fin k) = ⟨0, hk_pos⟩ :=
                Fin.ext (by
                  dsimp
                  have hk1 : k - 1 + 1 = k := by omega
                  rw [hk1, Nat.mod_self])
              rw [h0, Sym2.eq_swap]
            · subst h
              rw [hc_edges]
              refine ⟨⟨0, hk_pos⟩, ?_⟩
              have h1 : (⟨(0 + 1) % k, Nat.mod_lt _ hk_pos⟩ : Fin k) = ⟨1, by omega⟩ :=
                Fin.ext (by dsimp; exact Nat.mod_eq_of_lt (by omega))
              rw [h1]
          · rintro ⟨hzk, hz1, hgz⟩
            refine ⟨hgz, fun hmem => ?_⟩
            obtain ⟨j, hj⟩ := (hc_edges _).mp hmem
            simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at hj
            rcases hj with ⟨h1, rfl⟩ | ⟨h1, rfl⟩
            · have h1' : v ⟨0, hk_pos⟩ = v j := h1
              have hj0 : j.val = 0 := (congrArg Fin.val (hv_inj h1')).symm
              apply hz1
              change v ⟨(j.val + 1) % k, Nat.mod_lt _ hk_pos⟩ = v ⟨1, by omega⟩
              exact congrArg v (Fin.ext (by dsimp; rw [hj0]; exact Nat.mod_eq_of_lt (by omega)))
            · have h1' : v ⟨0, hk_pos⟩ = v ⟨(j.val + 1) % k, Nat.mod_lt _ hk_pos⟩ := h1
              have hj_mod := congrArg Fin.val (hv_inj h1')
              dsimp at hj_mod
              by_cases hjlt : j.val + 1 < k
              · rw [Nat.mod_eq_of_lt hjlt] at hj_mod; omega
              · apply hzk
                change v j = v ⟨k - 1, by omega⟩
                exact congrArg v (Fin.ext (by dsimp; omega))
        rw [← G'.card_neighborFinset_eq_degree, ← G.card_neighborFinset_eq_degree, hN_eq]
        have hw1_mem : w1 ∈ G.neighborFinset (v ⟨0, hk_pos⟩) := (G.mem_neighborFinset _ _).mpr hadj_w1
        have hwk_mem : wk ∈ (G.neighborFinset (v ⟨0, hk_pos⟩)).erase w1 :=
          Finset.mem_erase.mpr ⟨hw1_ne_wk.symm, (G.mem_neighborFinset _ _).mpr hadj_wk⟩
        have h1 := Finset.card_erase_add_one hwk_mem
        have h2 := Finset.card_erase_add_one hw1_mem
        omega
      have hdeg_out : ∀ z : V, (∀ i : Fin k, z ≠ v i) → G'.degree z = G.degree z := by
        intro z hz
        rw [← G'.card_neighborFinset_eq_degree, ← G.card_neighborFinset_eq_degree]
        congr 1; ext y
        simp only [mem_neighborFinset, G']
        change (G.Adj z y ∧ s(z, y) ∉ C_edges) ↔ G.Adj z y
        refine ⟨fun h => h.1, fun hzy => ⟨hzy, fun hmem => ?_⟩⟩
        obtain ⟨i, hi⟩ := (hc_edges _).mp hmem
        simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at hi
        rcases hi with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact hz i h1
        · exact hz ⟨(i.val + 1) % k, Nat.mod_lt _ hk_pos⟩ h1
      have hG'_eul : ∀ z : V, Even (G'.degree z) := by
        intro z
        by_cases hz : ∃ i : Fin k, z = v i
        · rcases hz with ⟨i, rfl⟩
          by_cases hi0 : i.val = 0
          · have hi_eq : i = ⟨0, hk_pos⟩ := Fin.ext hi0
            rw [hi_eq]; rcases heul (v ⟨0, hk_pos⟩) with ⟨r, hr⟩
            exact ⟨r - 1, by omega⟩
          · rw [hdeg_i0 i hi0]; exact ⟨0, rfl⟩
        · push Not at hz
          rw [hdeg_out z hz]; exact heul z
      have hG'_cac : IsCactus G' := by
        intro u₁ u₂ c₁ c₂ hc₁ hc₂ ⟨e, he1, he2⟩
        have heq := hcac (c₁.map (homLe hG'_le)) (c₂.map (homLe hG'_le))
          (hc₁.map (homLe_injective hG'_le)) (hc₂.map (homLe_injective hG'_le))
          ⟨e, by rw [Walk.edges_map, List.mem_map]; exact ⟨e, he1, by induction e using Sym2.ind with | _ a b => rfl⟩,
              by rw [Walk.edges_map, List.mem_map]; exact ⟨e, he2, by induction e using Sym2.ind with | _ a b => rfl⟩⟩
        ext x
        have hconv : ∀ {u : V} (q : G'.Walk u u),
            x ∈ (q.map (homLe hG'_le)).toSubgraph.edgeSet ↔ x ∈ q.toSubgraph.edgeSet := by
          intro u q
          simp only [Walk.mem_edges_toSubgraph, Walk.edges_map, List.mem_map]
          constructor
          · rintro ⟨e₀, he₀, rfl⟩; induction e₀ using Sym2.ind with | _ a b => exact he₀
          · intro h; exact ⟨x, h, by induction x using Sym2.ind with | _ a b => rfl⟩
        rw [← hconv c₁, ← hconv c₂, heq]
      have hG'_tf : IsTriangleFree G' := fun a b d hab hbd hda => htf a b d hab.1 hbd.1 hda.1
      -- IH on `G'`!
      obtain ⟨L₁', L₂', hcl₁', hcl₂', hdisj'⟩ := ih G'.edgeFinset.card hG'_lt G' rfl hG'_eul hG'_cac hG'_tf
      -- In `G'`, `v i` (`i ≠ 0`) has degree 0, so `endCount = 0` and `v i ∉ P.walk.support` for all `P ∈ L'`!
      have hnot_sup_G' : ∀ (L' : List (PathPiece G')), IsPathListDecomp G' L' →
          ∀ (i : Fin k), i.val ≠ 0 → ∀ P ∈ L', v i ∉ P.walk.support := by
        intro L' hdec' i hi0 P hP hmem
        have hpos_len : 0 < P.walk.length := by
          rcases P with ⟨fst, snd, walk, _, hne_p⟩
          cases walk with
          | nil => exact absurd rfl hne_p
          | cons _ _ => simp
        -- Every vertex on a non-nil walk has at least one incident edge in `G'`!
        have hex_e : ∃ w : V, G'.Adj (v i) w := by
          have hwalk_deg : ∀ {a b : V} (p : G'.Walk a b), 0 < p.length → v i ∈ p.support →
              ∃ w : V, G'.Adj (v i) w := by
            intro a b p hlen hm
            induction p with
            | nil => simp at hlen
            | @cons a₁ a₂ b hadj q ih =>
              simp only [Walk.support_cons, List.mem_cons] at hm
              rcases hm with rfl | hmq
              · exact ⟨a₂, hadj⟩
              · cases q with
                | nil =>
                  simp only [Walk.support_nil, List.mem_singleton] at hmq
                  rw [hmq]; exact ⟨a₁, hadj.symm⟩
                | cons _ _ => exact ih (by simp) hmq
          exact hwalk_deg P.walk hpos_len hmem
        rcases hex_e with ⟨w, hw⟩
        have h0 := hdeg_i0 i hi0
        rw [← G'.card_neighborFinset_eq_degree] at h0
        have := Finset.card_pos.mpr ⟨w, (G'.mem_neighborFinset _ _).mpr hw⟩
        omega
      have hec_zero_i : ∀ (L' : List (PathPiece G')), IsPathListDecomp G' L' →
          ∀ (i : Fin k), i.val ≠ 0 → endCount L' (v i) = 0 := by
        intro L' hdec' i hi0
        by_contra hne0
        have hpos : 0 < L'.countP (fun P => decide (v i = P.fst ∨ v i = P.snd)) := by
          unfold endCount at hne0; omega
        obtain ⟨P, hPL, hPv⟩ := List.countP_pos_iff.mp hpos
        rcases of_decide_eq_true hPv with h1 | h2
        · exact hnot_sup_G' L' hdec' i hi0 P hPL (by rw [h1]; exact Walk.start_mem_support P.walk)
        · exact hnot_sup_G' L' hdec' i hi0 P hPL (by rw [h2]; exact Walk.end_mem_support P.walk)
      -- Helper 1: Split `C_k` at `{v a, v b}` (`0 ≤ a < b < k`, both with `endCount L' = 0`)
      -- to lift any clean `L'` of `G'` to `G` with `evenSupport = S' ∪ {v a, v b}`!
      have lift_split_two : ∀ (L' : List (PathPiece G')) (hcl' : IsCleanDecomp G' L')
          (a b : ℕ) (hab : a < b) (hbk : b < k),
          endCount L' (v ⟨a, by omega⟩) = 0 →
          endCount L' (v ⟨b, by omega⟩) = 0 →
          ∃ L : List (PathPiece G), IsCleanDecomp G L ∧
            ∀ z : V, z ∈ evenSupport G L ↔
              z ∈ evenSupport G' L' ∨ z = v ⟨a, by omega⟩ ∨ z = v ⟨b, by omega⟩ := by
        intro L' hcl' a b hab hbk ha0 hb0
        let LM := L'.map (PathPiece.map (homLe hG'_le) (homLe_injective hG'_le))
        have hLM_pd : PairwiseEdgeDisj LM := hcl'.1.1.map _ _
        have hLM_union : edgeUnion LM = G'.edgeSet := by
          rw [edgeUnion_map, hcl'.1.2]
          ext e; simp only [Set.mem_image]
          constructor
          · rintro ⟨e', he', rfl⟩; induction e' using Sym2.ind with | _ x y => exact he'
          · intro he; exact ⟨e, he, by induction e using Sym2.ind with | _ x y => rfl⟩
        have hLM_ec : ∀ z : V, endCount LM z = endCount L' z := fun z =>
          endCount_map_apply (homLe hG'_le) (homLe_injective hG'_le) L' z
        -- Arc 1: `v a → ... → v b` (length `b - a`), Arc 2: `v b → ... → v a` (length `k - (b - a)`)!
        have ha_mod : a % k = a := Nat.mod_eq_of_lt (by omega)
        have hb_mod : b % k = b := Nat.mod_eq_of_lt (by omega)
        have hab_mod : (a + (b - a)) % k = b := by rw [Nat.add_sub_cancel' (by omega)]; exact hb_mod
        have hba_mod : (b + (k - (b - a))) % k = a := by
          have : b + (k - (b - a)) = a + k := by omega
          rw [this, Nat.add_mod_right, ha_mod]
        let w₁ : G.Walk (v ⟨a, by omega⟩) (v ⟨b, by omega⟩) :=
          (cycleArcWalk hk_pos v hv_adj a (b - a)).copy
            (congrArg v (Fin.ext (by dsimp; exact ha_mod)))
            (congrArg v (Fin.ext (by dsimp; exact hab_mod)))
        let w₂ : G.Walk (v ⟨b, by omega⟩) (v ⟨a, by omega⟩) :=
          (cycleArcWalk hk_pos v hv_adj b (k - (b - a))).copy
            (congrArg v (Fin.ext (by dsimp; exact hb_mod)))
            (congrArg v (Fin.ext (by dsimp; exact hba_mod)))
        have hne_ab : v ⟨a, by omega⟩ ≠ v ⟨b, by omega⟩ := fun h => by
          have := congrArg Fin.val (hv_inj h); dsimp at this; omega
        let P₁ : PathPiece G :=
          ⟨v ⟨a, by omega⟩, v ⟨b, by omega⟩, w₁,
            (Walk.isPath_def _).mpr (by rw [Walk.support_copy]; exact (cycleArcWalk_isPath hk_pos v hv_inj hv_adj a (b - a) (by omega)).support_nodup), hne_ab⟩
        let P₂ : PathPiece G :=
          ⟨v ⟨b, by omega⟩, v ⟨a, by omega⟩, w₂,
            (Walk.isPath_def _).mpr (by rw [Walk.support_copy]; exact (cycleArcWalk_isPath hk_pos v hv_inj hv_adj b (k - (b - a)) (by omega)).support_nodup), hne_ab.symm⟩
        have hP1_e : ∀ e, e ∈ P₁.walk.toSubgraph.edgeSet ↔
            ∃ t : ℕ, t < b - a ∧
              e = s(v ⟨(a + t) % k, Nat.mod_lt _ hk_pos⟩, v ⟨(a + t + 1) % k, Nat.mod_lt _ hk_pos⟩) := by
          intro e
          change e ∈ w₁.toSubgraph.edgeSet ↔ _
          rw [Walk.mem_edges_toSubgraph, Walk.edges_copy, ← Walk.mem_edges_toSubgraph]
          exact cycleArcWalk_edges hk_pos v hv_adj a (b - a) e
        have hP2_e : ∀ e, e ∈ P₂.walk.toSubgraph.edgeSet ↔
            ∃ t : ℕ, t < k - (b - a) ∧
              e = s(v ⟨(b + t) % k, Nat.mod_lt _ hk_pos⟩, v ⟨(b + t + 1) % k, Nat.mod_lt _ hk_pos⟩) := by
          intro e
          change e ∈ w₂.toSubgraph.edgeSet ↔ _
          rw [Walk.mem_edges_toSubgraph, Walk.edges_copy, ← Walk.mem_edges_toSubgraph]
          exact cycleArcWalk_edges hk_pos v hv_adj b (k - (b - a)) e
        have hP1_sub_C : P₁.walk.toSubgraph.edgeSet ⊆ C_edges := by
          intro e he
          obtain ⟨t, _, rfl⟩ := (hP1_e e).mp he
          rw [hc_edges]
          refine ⟨⟨(a + t) % k, Nat.mod_lt _ hk_pos⟩, ?_⟩
          congr 2; exact Fin.ext (by dsimp only; change (a + t + 1) % k = ((a + t) % k + 1) % k; simp [Nat.add_mod])
        have hP2_sub_C : P₂.walk.toSubgraph.edgeSet ⊆ C_edges := by
          intro e he
          obtain ⟨t, _, rfl⟩ := (hP2_e e).mp he
          rw [hc_edges]
          refine ⟨⟨(b + t) % k, Nat.mod_lt _ hk_pos⟩, ?_⟩
          congr 2; exact Fin.ext (by dsimp only; change (b + t + 1) % k = ((b + t) % k + 1) % k; simp [Nat.add_mod])
        have hP12_disj : Disjoint P₁.walk.toSubgraph.edgeSet P₂.walk.toSubgraph.edgeSet := by
          rw [Set.disjoint_left]
          intro e he1 he2
          obtain ⟨t₁, ht₁, rfl⟩ := (hP1_e e).mp he1
          obtain ⟨t₂, ht₂, heq⟩ := (hP2_e _).mp he2
          simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at heq
          rcases heq with ⟨h1, _⟩ | ⟨h1, h2⟩
          · have hv1 := congrArg Fin.val (hv_inj h1); dsimp at hv1
            rw [Nat.mod_eq_of_lt (by omega : a + t₁ < k)] at hv1
            by_cases hbt : b + t₂ < k
            · rw [Nat.mod_eq_of_lt hbt] at hv1; omega
            · have hm2 : (b + t₂) % k = b + t₂ - k := by
                rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
              rw [hm2] at hv1; omega
          · have hv1 := congrArg Fin.val (hv_inj h1); have hv2 := congrArg Fin.val (hv_inj h2)
            dsimp at hv1 hv2
            rw [Nat.mod_eq_of_lt (by omega : a + t₁ < k)] at hv1
            rw [Nat.mod_eq_of_lt (by omega : a + t₁ + 1 < k)] at hv2
            have hdiff : (b + t₂ + 1) % k = ((b + t₂) % k + 1) % k := by
              simp [Nat.add_mod]
            rw [← hv2] at hdiff
            by_cases hlt : a + t₁ + 2 < k
            · rw [Nat.mod_eq_of_lt (by omega : a + t₁ + 1 + 1 < k)] at hdiff; omega
            · have hk_eq : a + t₁ + 1 + 1 = k := by omega
              rw [hk_eq, Nat.mod_self] at hdiff; omega
        have hP12_union : P₁.walk.toSubgraph.edgeSet ∪ P₂.walk.toSubgraph.edgeSet = C_edges := by
          apply Set.Subset.antisymm (Set.union_subset hP1_sub_C hP2_sub_C)
          intro e he
          obtain ⟨i, rfl⟩ := (hc_edges e).mp he
          by_cases hi : a ≤ i.val ∧ i.val < b
          · left; rw [hP1_e]
            refine ⟨i.val - a, by omega, ?_⟩
            have h1 : i.val = (a + (i.val - a)) % k := by symm; rw [Nat.add_sub_cancel' hi.1, Nat.mod_eq_of_lt i.isLt]
            have h2 : (i.val + 1) % k = (a + (i.val - a) + 1) % k := by symm; rw [Nat.add_sub_cancel' hi.1]
            congr 2 <;> exact Fin.ext (by dsimp; first | exact h1 | exact h2)
          · right; rw [hP2_e]
            by_cases hib : b ≤ i.val
            · refine ⟨i.val - b, by omega, ?_⟩
              have h1 : i.val = (b + (i.val - b)) % k := by symm; rw [Nat.add_sub_cancel' hib, Nat.mod_eq_of_lt i.isLt]
              have h2 : (i.val + 1) % k = (b + (i.val - b) + 1) % k := by symm; rw [Nat.add_sub_cancel' hib]
              congr 2 <;> exact Fin.ext (by dsimp; first | exact h1 | exact h2)
            · refine ⟨k - b + i.val, by omega, ?_⟩
              have h1 : i.val = (b + (k - b + i.val)) % k := by
                have : b + (k - b + i.val) = i.val + k := by omega
                rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
              have h2 : (i.val + 1) % k = (b + (k - b + i.val) + 1) % k := by
                have : b + (k - b + i.val) + 1 = (i.val + 1) + k := by omega
                rw [this, Nat.add_mod_right]
              congr 2 <;> exact Fin.ext (by dsimp; first | exact h1 | exact h2)
        have hC_disj_LM : ∀ Q ∈ LM, Disjoint C_edges Q.walk.toSubgraph.edgeSet := by
          intro Q hQ
          rw [Set.disjoint_left]
          intro e heC heQ
          have heG' : e ∈ G'.edgeSet := hLM_union ▸ Set.mem_iUnion₂.mpr ⟨Q, hQ, heQ⟩
          rw [delEdges_edgeSet] at heG'
          exact heG'.2 heC
        let L : List (PathPiece G) := P₁ :: P₂ :: LM
        have hL_pd : PairwiseEdgeDisj L := by
          rw [PairwiseEdgeDisj, List.pairwise_cons, List.pairwise_cons]
          refine ⟨?_, ?_, hLM_pd⟩
          · intro Q hQ
            simp only [List.mem_cons] at hQ
            rcases hQ with rfl | hQLM
            · exact hP12_disj
            · exact (hC_disj_LM Q hQLM).mono_left hP1_sub_C
          · intro Q hQ; exact (hC_disj_LM Q hQ).mono_left hP2_sub_C
        have hL_edge : edgeUnion L = G.edgeSet := by
          rw [edgeUnion_cons, edgeUnion_cons, hLM_union, ← Set.union_assoc, hP12_union]
          ext e; simp only [Set.mem_union, G', delEdges_edgeSet, Set.mem_sdiff]
          constructor
          · rintro (heC | ⟨heG, _⟩)
            · rw [hc_edges] at heC; rcases heC with ⟨i, rfl⟩; exact hv_adj i
            · exact heG
          · intro heG
            by_cases heC : e ∈ C_edges
            · exact Or.inl heC
            · exact Or.inr ⟨heG, heC⟩
        have hL_ec : ∀ z : V, endCount L z =
            (if z = v ⟨a, by omega⟩ ∨ z = v ⟨b, by omega⟩ then 2 else 0) + endCount L' z := by
          intro z
          simp only [L, endCount_cons, P₁, P₂, hLM_ec]
          by_cases hz : z = v ⟨a, by omega⟩ ∨ z = v ⟨b, by omega⟩
          · rcases hz with rfl | rfl <;> simp [hne_ab, hne_ab.symm] <;> omega
          · push Not at hz; simp [hz.1, hz.2]
        have hcl : IsCleanDecomp G L := by
          refine ⟨⟨hL_pd, hL_edge⟩, fun z hz => absurd (heul z) (Nat.not_even_iff_odd.mpr hz), fun z _ => ?_⟩
          rw [hL_ec z]
          by_cases hz : z = v ⟨a, by omega⟩ ∨ z = v ⟨b, by omega⟩
          · rcases hz with rfl | rfl
            · rw [if_pos (Or.inl rfl), ha0]; exact Or.inr rfl
            · rw [if_pos (Or.inr rfl), hb0]; exact Or.inr rfl
          · rw [if_neg hz, zero_add]; exact hcl'.2.2 z (hG'_eul z)
        refine ⟨L, hcl, fun z => ?_⟩
        simp only [mem_evenSupport, heul z, hG'_eul z, true_and, hL_ec z]
        by_cases hz : z = v ⟨a, by omega⟩ ∨ z = v ⟨b, by omega⟩
        · rcases hz with rfl | rfl
          · simp [ha0]
          · simp [hb0]
        · simp only [hz, ↓reduceIte, zero_add, or_false]
      -- Helper 2: When `endCount L' (v 0) = 2`, extend one piece at `v 0` by `v 0 - v 1`
      -- and prepend `v 1 → v 2 → ... → v 0` → `evenSupport = S' ∪ {v 1}`!
      have lift_extend_v0 : ∀ (L' : List (PathPiece G')) (hcl' : IsCleanDecomp G' L'),
          endCount L' (v ⟨0, hk_pos⟩) = 2 →
          ∃ L : List (PathPiece G), IsCleanDecomp G L ∧
            ∀ z : V, z ∈ evenSupport G L ↔ z ∈ evenSupport G' L' ∨ z = v ⟨1, by omega⟩ := by
        intro L' hcl' hv0_2
        have hpos : 0 < L'.countP (fun P => decide (v ⟨0, hk_pos⟩ = P.fst ∨ v ⟨0, hk_pos⟩ = P.snd)) := by
          unfold endCount at hv0_2; omega
        obtain ⟨P, L_rest, hPv0, _, hPL', hpd_rest, hunion_rest, _, hend_rest⟩ :=
          extract_piece L' (fun P => decide (v ⟨0, hk_pos⟩ = P.fst ∨ v ⟨0, hk_pos⟩ = P.snd)) hpos
        have hP_end0 : v ⟨0, hk_pos⟩ = P.fst ∨ v ⟨0, hk_pos⟩ = P.snd := of_decide_eq_true hPv0
        have hP_not_v1 : v ⟨1, by omega⟩ ∉ P.walk.support :=
          hnot_sup_G' L' hcl'.1 ⟨1, by omega⟩ (by dsimp; omega) P hPL'
        have h01 : G.Adj (v ⟨0, hk_pos⟩) (v ⟨1, by omega⟩) := by
          have h := hv_adj ⟨0, hk_pos⟩
          have h1 : (⟨(0 + 1) % k, Nat.mod_lt _ hk_pos⟩ : Fin k) = ⟨1, by omega⟩ :=
            Fin.ext (by dsimp; exact Nat.mod_eq_of_lt (by omega))
          rw [h1] at h; exact h
        -- Orient `P` in `G` to start at `v 0` and end at `u_oth ≠ v 0`:
        have hex_Pext : ∃ Pext : PathPiece G,
            Pext.walk.toSubgraph.edgeSet = insert s(v ⟨0, hk_pos⟩, v ⟨1, by omega⟩)
              (P.walk.map (homLe hG'_le)).toSubgraph.edgeSet ∧
            (∀ z : V, (if z = Pext.fst ∨ z = Pext.snd then 1 else 0) +
                (if z = v ⟨0, hk_pos⟩ then 1 else 0) =
              (if z = P.fst ∨ z = P.snd then 1 else 0) +
                (if z = v ⟨1, by omega⟩ then 1 else 0)) := by
          let PM := P.map (homLe hG'_le) (homLe_injective hG'_le)
          have hPM_not1 : v ⟨1, by omega⟩ ∉ PM.walk.support := by
            simpa [PM, PathPiece.map, Walk.support_map, homLe] using hP_not_v1
          rcases hP_end0 with hfst | hsnd
          · -- `P.fst = v 0`, extend at `fst` by `v 1 — v 0`!
            let w_copy : G.Walk (v ⟨0, hk_pos⟩) P.snd := PM.walk.copy hfst.symm rfl
            let w_ext : G.Walk (v ⟨1, by omega⟩) P.snd := Walk.cons h01.symm w_copy
            have hw_copy_sup : w_copy.support = PM.walk.support := Walk.support_copy _ _ _
            have hw_copy_edges : w_copy.edges = PM.walk.edges := Walk.edges_copy _ _ _
            have hw_path : w_ext.IsPath := by
              refine Walk.IsPath.cons ((Walk.isPath_def _).mpr ?_) ?_
              · rw [hw_copy_sup]; exact PM.isPath.support_nodup
              · rw [hw_copy_sup]; exact hPM_not1
            have hne_ext : v ⟨1, by omega⟩ ≠ P.snd := fun h =>
              hPM_not1 (by rw [h]; exact Walk.end_mem_support PM.walk)
            refine ⟨⟨v ⟨1, by omega⟩, P.snd, w_ext, hw_path, hne_ext⟩, ?_, fun z => ?_⟩
            · ext e
              rw [Walk.mem_edges_toSubgraph, Set.mem_insert_iff, Walk.mem_edges_toSubgraph]
              dsimp only [w_ext]
              rw [Walk.edges_cons, List.mem_cons, hw_copy_edges]
              change (e = s(v ⟨1, by omega⟩, v ⟨0, hk_pos⟩) ∨ e ∈ (P.walk.map (homLe hG'_le)).edges) ↔
                e = s(v ⟨0, hk_pos⟩, v ⟨1, by omega⟩) ∨ e ∈ (P.walk.map (homLe hG'_le)).edges
              rw [Sym2.eq_swap]
            · dsimp only
              by_cases hz1 : z = v ⟨1, by omega⟩
              · subst hz1
                have hne_f : v ⟨1, by omega⟩ ≠ P.fst := by rw [← hfst]; exact h01.ne.symm
                simp [hne_ext, h01.ne.symm, hne_f]
              · by_cases hz0 : z = v ⟨0, hk_pos⟩
                · subst hz0
                  have hne_s : v ⟨0, hk_pos⟩ ≠ P.snd := hfst ▸ P.ne_ends
                  simp [← hfst, h01.ne, hne_s]
                · by_cases hzs : z = P.snd
                  · subst hzs
                    have hne_f : P.snd ≠ P.fst := P.ne_ends.symm
                    simp [hz1, hz0, hne_f]
                  · have hne_f : z ≠ P.fst := by rw [← hfst]; exact hz0
                    simp [hz1, hz0, hzs, hne_f]
          · -- `P.snd = v 0`, reverse `PM`, extend at `v 0` by `v 1 — v 0`!
            let w_copy : G.Walk (v ⟨0, hk_pos⟩) P.fst := PM.walk.reverse.copy hsnd.symm rfl
            let w_ext : G.Walk (v ⟨1, by omega⟩) P.fst := Walk.cons h01.symm w_copy
            have hw_copy_sup : w_copy.support = PM.walk.reverse.support := Walk.support_copy _ _ _
            have hw_copy_edges : w_copy.edges = PM.walk.reverse.edges := Walk.edges_copy _ _ _
            have hw_path : w_ext.IsPath := by
              refine Walk.IsPath.cons ((Walk.isPath_def _).mpr ?_) ?_
              · rw [hw_copy_sup]; exact PM.isPath.reverse.support_nodup
              · rw [hw_copy_sup, Walk.support_reverse, List.mem_reverse]; exact hPM_not1
            have hne_ext : v ⟨1, by omega⟩ ≠ P.fst := fun h =>
              hPM_not1 (by rw [h]; exact Walk.start_mem_support PM.walk)
            refine ⟨⟨v ⟨1, by omega⟩, P.fst, w_ext, hw_path, hne_ext⟩, ?_, fun z => ?_⟩
            · ext e
              rw [Walk.mem_edges_toSubgraph, Set.mem_insert_iff, Walk.mem_edges_toSubgraph]
              dsimp only [w_ext]
              rw [Walk.edges_cons, List.mem_cons, hw_copy_edges, Walk.edges_reverse, List.mem_reverse]
              change (e = s(v ⟨1, by omega⟩, v ⟨0, hk_pos⟩) ∨ e ∈ (P.walk.map (homLe hG'_le)).edges) ↔
                e = s(v ⟨0, hk_pos⟩, v ⟨1, by omega⟩) ∨ e ∈ (P.walk.map (homLe hG'_le)).edges
              rw [Sym2.eq_swap]
            · dsimp only
              by_cases hz1 : z = v ⟨1, by omega⟩
              · subst hz1
                have hne_s : v ⟨1, by omega⟩ ≠ P.snd := by rw [← hsnd]; exact h01.ne.symm
                simp [hne_ext, h01.ne.symm, hne_s]
              · by_cases hz0 : z = v ⟨0, hk_pos⟩
                · subst hz0
                  have hne_f : v ⟨0, hk_pos⟩ ≠ P.fst := (hsnd ▸ P.ne_ends).symm
                  simp [← hsnd, h01.ne, hne_f]
                · by_cases hzf : z = P.fst
                  · subst hzf
                    have hne_s : P.fst ≠ P.snd := P.ne_ends
                    simp [hz1, hz0, hne_s]
                  · have hne_s : z ≠ P.snd := by rw [← hsnd]; exact hz0
                    simp [hz1, hz0, hzf, hne_s]
        obtain ⟨Pext, hPext_e, hPext_ec⟩ := hex_Pext
        -- Arc `Q` from `v 1` to `v 0` of length `k - 1` (covering `C_edges \ {s(v 0, v 1)}`)!
        have h1_mod : 1 % k = 1 := Nat.mod_eq_of_lt (by omega)
        have h1k_mod : (1 + (k - 1)) % k = 0 := by
          have : 1 + (k - 1) = k := by omega
          rw [this, Nat.mod_self]
        let wQ : G.Walk (v ⟨1, by omega⟩) (v ⟨0, hk_pos⟩) :=
          (cycleArcWalk hk_pos v hv_adj 1 (k - 1)).copy
            (congrArg v (Fin.ext (by dsimp; exact h1_mod)))
            (congrArg v (Fin.ext (by dsimp; exact h1k_mod)))
        let Q : PathPiece G :=
          ⟨v ⟨1, by omega⟩, v ⟨0, hk_pos⟩, wQ,
            (Walk.isPath_def _).mpr (by rw [Walk.support_copy]; exact (cycleArcWalk_isPath hk_pos v hv_inj hv_adj 1 (k - 1) (by omega)).support_nodup), h01.ne.symm⟩
        have hQ_e : ∀ e, e ∈ Q.walk.toSubgraph.edgeSet ↔
            ∃ t : ℕ, t < k - 1 ∧
              e = s(v ⟨(1 + t) % k, Nat.mod_lt _ hk_pos⟩, v ⟨(1 + t + 1) % k, Nat.mod_lt _ hk_pos⟩) := by
          intro e
          change e ∈ wQ.toSubgraph.edgeSet ↔ _
          rw [Walk.mem_edges_toSubgraph, Walk.edges_copy, ← Walk.mem_edges_toSubgraph]
          exact cycleArcWalk_edges hk_pos v hv_adj 1 (k - 1) e
        have hQ_sub_C : Q.walk.toSubgraph.edgeSet ⊆ C_edges := by
          intro e he
          obtain ⟨t, _, rfl⟩ := (hQ_e e).mp he
          rw [hc_edges]
          refine ⟨⟨(1 + t) % k, Nat.mod_lt _ hk_pos⟩, ?_⟩
          congr 2; exact Fin.ext (by dsimp only; change (1 + t + 1) % k = ((1 + t) % k + 1) % k; simp [Nat.add_mod])
        have h01_not_Q : s(v ⟨0, hk_pos⟩, v ⟨1, by omega⟩) ∉ Q.walk.toSubgraph.edgeSet := by
          intro hm
          obtain ⟨t, ht, heq⟩ := (hQ_e _).mp hm
          simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at heq
          rcases heq with ⟨h1, _⟩ | ⟨h1, h2⟩
          · have hv1 := congrArg Fin.val (hv_inj h1); dsimp at hv1
            rw [Nat.mod_eq_of_lt (by omega)] at hv1; omega
          · have hv1 := congrArg Fin.val (hv_inj h1); have hv2 := congrArg Fin.val (hv_inj h2)
            dsimp at hv1 hv2
            rw [Nat.mod_eq_of_lt (by omega)] at hv2
            by_cases hlt : 1 + t + 1 < k
            · rw [Nat.mod_eq_of_lt hlt] at hv1; omega
            · omega
        have hC_eq_ins : insert s(v ⟨0, hk_pos⟩, v ⟨1, by omega⟩) Q.walk.toSubgraph.edgeSet = C_edges := by
          apply Set.Subset.antisymm
          · refine Set.insert_subset ?_ hQ_sub_C
            rw [hc_edges]
            exact ⟨⟨0, hk_pos⟩, by congr 1; exact congrArg v (Fin.ext (by dsimp; exact (Nat.mod_eq_of_lt (by omega)).symm))⟩
          · intro e he
            obtain ⟨i, rfl⟩ := (hc_edges e).mp he
            by_cases hi0 : i.val = 0
            · left
              have hi_eq : i = ⟨0, hk_pos⟩ := Fin.ext hi0
              rw [hi_eq]; congr 1; exact congrArg v (Fin.ext (by dsimp; exact Nat.mod_eq_of_lt (by omega)))
            · right; rw [hQ_e]
              refine ⟨i.val - 1, by omega, ?_⟩
              have h1 : i.val = (1 + (i.val - 1)) % k := by
                have : 1 + (i.val - 1) = i.val := by omega
                rw [this, Nat.mod_eq_of_lt i.isLt]
              have h2 : (i.val + 1) % k = (1 + (i.val - 1) + 1) % k := by congr 1; omega
              congr 2 <;> exact Fin.ext (by dsimp; first | exact h1 | exact h2)
        let LMr := L_rest.map (PathPiece.map (homLe hG'_le) (homLe_injective hG'_le))
        have hrest_pd : PairwiseEdgeDisj L_rest := (hpd_rest hcl'.1.1).1
        have hP_pd : ∀ R ∈ L_rest, Disjoint P.walk.toSubgraph.edgeSet R.walk.toSubgraph.edgeSet :=
          fun R hR => (hpd_rest hcl'.1.1).2.mono_right (Set.subset_iUnion₂_of_subset R hR Set.Subset.rfl)
        have hC_disj_G' : ∀ e ∈ C_edges, e ∉ G'.edgeSet := fun e heC heG' =>
          (delEdges_edgeSet .. ▸ heG').2 heC
        have hmap_sub_G' : ∀ (R : PathPiece G'),
            (R.map (homLe hG'_le) (homLe_injective hG'_le)).walk.toSubgraph.edgeSet ⊆ G'.edgeSet := by
          intro R e he
          rw [Walk.mem_edges_toSubgraph] at he
          simp only [PathPiece.map, Walk.edges_map, List.mem_map] at he
          rcases he with ⟨e₀, he₀, rfl⟩
          have heq : Sym2.map (homLe hG'_le) e₀ = e₀ := by
            induction e₀ using Sym2.ind with | _ a b => rfl
          rw [heq]; exact Walk.edges_subset_edgeSet R.walk he₀
        let L : List (PathPiece G) := Q :: Pext :: LMr
        have hL_pd : PairwiseEdgeDisj L := by
          rw [PairwiseEdgeDisj, List.pairwise_cons, List.pairwise_cons]
          refine ⟨?_, ?_, hrest_pd.map _ _⟩
          · intro R hR
            simp only [List.mem_cons] at hR
            rcases hR with rfl | hRLM
            · rw [hPext_e, Set.disjoint_insert_right]
              refine ⟨h01_not_Q, Set.disjoint_left.mpr fun e heQ heP => ?_⟩
              exact hC_disj_G' e (hQ_sub_C heQ) (hmap_sub_G' P heP)
            · rcases List.mem_map.mp hRLM with ⟨R', _, rfl⟩
              exact Set.disjoint_left.mpr fun e heQ heR =>
                hC_disj_G' e (hQ_sub_C heQ) (hmap_sub_G' R' heR)
          · intro R hR
            rcases List.mem_map.mp hR with ⟨R', hR'r, rfl⟩
            rw [hPext_e, Set.disjoint_insert_left]
            refine ⟨fun hm => hC_disj_G' _ (hC_eq_ins ▸ Set.mem_insert _ _) (hmap_sub_G' R' hm), ?_⟩
            rw [Set.disjoint_left]
            intro e he1 he2
            have he1' : e ∈ P.walk.toSubgraph.edgeSet := by
              rw [Walk.mem_edges_toSubgraph] at he1 ⊢
              rw [Walk.edges_map, List.mem_map] at he1
              rcases he1 with ⟨e₀, he₀, rfl⟩
              induction e₀ using Sym2.ind with | _ a b => exact he₀
            have he2' : e ∈ R'.walk.toSubgraph.edgeSet := by
              rw [Walk.mem_edges_toSubgraph] at he2 ⊢
              simp only [PathPiece.map, Walk.edges_map, List.mem_map] at he2
              rcases he2 with ⟨e₀, he₀, rfl⟩
              induction e₀ using Sym2.ind with | _ a b => exact he₀
            exact Set.disjoint_left.mp (hP_pd R' hR'r) he1' he2'
        have hL_edge : edgeUnion L = G.edgeSet := by
          have hP_map_eq : (P.walk.map (homLe hG'_le)).toSubgraph.edgeSet = P.walk.toSubgraph.edgeSet := by
            ext e; simp only [Walk.mem_edges_toSubgraph, Walk.edges_map, List.mem_map]
            constructor
            · rintro ⟨e₀, he₀, rfl⟩; induction e₀ using Sym2.ind with | _ a b => exact he₀
            · intro h; exact ⟨e, h, by induction e using Sym2.ind with | _ a b => rfl⟩
          have hLMr_union : edgeUnion LMr = edgeUnion L_rest := by
            rw [edgeUnion_map]
            ext e; simp only [Set.mem_image]
            constructor
            · rintro ⟨e₀, he₀, rfl⟩; induction e₀ using Sym2.ind with | _ a b => exact he₀
            · intro h; exact ⟨e, h, by induction e using Sym2.ind with | _ a b => rfl⟩
          rw [edgeUnion_cons, edgeUnion_cons, hPext_e, hP_map_eq, hLMr_union]
          have hG'_eq : P.walk.toSubgraph.edgeSet ∪ edgeUnion L_rest = G'.edgeSet := by
            rw [← hunion_rest, hcl'.1.2]
          ext e
          simp only [Set.mem_union, Set.mem_insert_iff]
          constructor
          · rintro (heQ | (rfl | heP) | heR)
            · have := hQ_sub_C heQ; rw [hc_edges] at this; rcases this with ⟨i, rfl⟩; exact hv_adj i
            · exact h01
            · exact SimpleGraph.edgeSet_mono hG'_le (hG'_eq ▸ Set.mem_union_left _ heP)
            · exact SimpleGraph.edgeSet_mono hG'_le (hG'_eq ▸ Set.mem_union_right _ heR)
          · intro heG
            by_cases heC : e ∈ C_edges
            · rw [← hC_eq_ins, Set.mem_insert_iff] at heC
              rcases heC with rfl | heQ
              · exact Or.inr (Or.inl (Or.inl rfl))
              · exact Or.inl heQ
            · have heG' : e ∈ G'.edgeSet := by rw [delEdges_edgeSet]; exact ⟨heG, heC⟩
              rw [← hG'_eq, Set.mem_union] at heG'
              rcases heG' with heP | heR
              · exact Or.inr (Or.inl (Or.inr heP))
              · exact Or.inr (Or.inr heR)
        have hL_ec : ∀ z : V, endCount L z =
            (if z = v ⟨1, by omega⟩ then 2 else 0) + endCount L' z := by
          intro z
          have h1 : endCount L z =
              (if z = v ⟨1, by omega⟩ ∨ z = v ⟨0, hk_pos⟩ then 1 else 0) +
              (if z = Pext.fst ∨ z = Pext.snd then 1 else 0) +
              endCount L_rest z := by
            simp only [L, endCount_cons, Q, LMr]
            have hmr : endCount (L_rest.map (PathPiece.map (homLe hG'_le) (homLe_injective hG'_le))) z =
                endCount L_rest z :=
              endCount_map_apply (homLe hG'_le) (homLe_injective hG'_le) L_rest z
            rw [hmr]; omega
          have h2 := hend_rest z
          have h3 := hPext_ec z
          by_cases hz1 : z = v ⟨1, by omega⟩
          · rw [hz1] at h1 h2 h3 ⊢
            simp only [true_or, h01.ne.symm, ↓reduceIte] at h1 h3 ⊢; omega
          · by_cases hz0 : z = v ⟨0, hk_pos⟩
            · rw [hz0] at h1 h2 h3 ⊢
              simp only [or_true, h01.ne, ↓reduceIte] at h1 h3 ⊢; omega
            · simp only [hz1, hz0, or_self, ↓reduceIte] at h1 h3 ⊢; omega
        have h1_0 : endCount L' (v ⟨1, by omega⟩) = 0 :=
          hec_zero_i L' hcl'.1 ⟨1, by omega⟩ (by dsimp; omega)
        have hcl : IsCleanDecomp G L := by
          refine ⟨⟨hL_pd, hL_edge⟩, fun z hz => absurd (heul z) (Nat.not_even_iff_odd.mpr hz), fun z _ => ?_⟩
          rw [hL_ec z]
          by_cases hz1 : z = v ⟨1, by omega⟩
          · subst hz1; rw [if_pos rfl, h1_0]; exact Or.inr rfl
          · rw [if_neg hz1, zero_add]; exact hcl'.2.2 z (hG'_eul z)
        refine ⟨L, hcl, fun z => ?_⟩
        simp only [mem_evenSupport, heul z, hG'_eul z, true_and, hL_ec z]
        by_cases hz1 : z = v ⟨1, by omega⟩
        · subst hz1; simp [h1_0]
        · simp [hz1]
      -- Now combine Helpers 1 and 2 on `(L₁', L₂')`!
      have h1_notS : ∀ L' : List (PathPiece G'), IsPathListDecomp G' L' →
          ∀ i : Fin k, i.val ≠ 0 → v i ∉ evenSupport G' L' := by
        intro L' hdec' i hi0 hm
        have h2 := (mem_evenSupport.mp hm).2
        have h0 := hec_zero_i L' hdec' i hi0
        omega
      rcases hcl₁'.2.2 (v ⟨0, hk_pos⟩) (hG'_eul _) with h1_0 | h1_2
      · rcases hcl₂'.2.2 (v ⟨0, hk_pos⟩) (hG'_eul _) with h2_0 | h2_2
        · -- Both `e₁'(v 0) = 0` and `e₂'(v 0) = 0`: split `L₁'` at `{v 0, v 1}` and `L₂'` at `{v 2, v 3}`!
          obtain ⟨LG₁, hclG₁, hS₁⟩ := lift_split_two L₁' hcl₁' 0 1 (by omega) (by omega)
            h1_0 (hec_zero_i L₁' hcl₁'.1 ⟨1, by omega⟩ (by dsimp; omega))
          obtain ⟨LG₂, hclG₂, hS₂⟩ := lift_split_two L₂' hcl₂' 2 3 (by omega) (by omega)
            (hec_zero_i L₂' hcl₂'.1 ⟨2, by omega⟩ (by dsimp; omega))
            (hec_zero_i L₂' hcl₂'.1 ⟨3, by omega⟩ (by dsimp; omega))
          refine ⟨LG₁, LG₂, hclG₁, hclG₂, Finset.disjoint_left.mpr fun z hz1 hz2 => ?_⟩
          have hz1' := (hS₁ z).mp hz1
          have hz2' := (hS₂ z).mp hz2
          rcases hz1' with h1' | rfl | rfl <;> rcases hz2' with h2' | h2e | h2e
          · exact Finset.disjoint_left.mp hdisj' h1' h2'
          · exact h1_notS L₁' hcl₁'.1 ⟨2, by omega⟩ (by dsimp; omega) (h2e ▸ h1')
          · exact h1_notS L₁' hcl₁'.1 ⟨3, by omega⟩ (by dsimp; omega) (h2e ▸ h1')
          · have := (mem_evenSupport.mp h2').2; omega
          · have := congrArg Fin.val (hv_inj h2e); dsimp at this; omega
          · have := congrArg Fin.val (hv_inj h2e); dsimp at this; omega
          · exact h1_notS L₂' hcl₂'.1 ⟨1, by omega⟩ (by dsimp; omega) h2'
          · have := congrArg Fin.val (hv_inj h2e); dsimp at this; omega
          · have := congrArg Fin.val (hv_inj h2e); dsimp at this; omega
        · -- `e₁'(v 0) = 0`, `e₂'(v 0) = 2`: split `L₁'` at `{v 2, v 3}`, extend `L₂'` at `v 0` (`+{v 1}`)!
          obtain ⟨LG₁, hclG₁, hS₁⟩ := lift_split_two L₁' hcl₁' 2 3 (by omega) (by omega)
            (hec_zero_i L₁' hcl₁'.1 ⟨2, by omega⟩ (by dsimp; omega))
            (hec_zero_i L₁' hcl₁'.1 ⟨3, by omega⟩ (by dsimp; omega))
          obtain ⟨LG₂, hclG₂, hS₂⟩ := lift_extend_v0 L₂' hcl₂' h2_2
          refine ⟨LG₁, LG₂, hclG₁, hclG₂, Finset.disjoint_left.mpr fun z hz1 hz2 => ?_⟩
          have hz1' := (hS₁ z).mp hz1
          have hz2' := (hS₂ z).mp hz2
          rcases hz1' with h1' | rfl | rfl <;> rcases hz2' with h2' | h2e
          · exact Finset.disjoint_left.mp hdisj' h1' h2'
          · exact h1_notS L₁' hcl₁'.1 ⟨1, by omega⟩ (by dsimp; omega) (h2e ▸ h1')
          · exact h1_notS L₂' hcl₂'.1 ⟨2, by omega⟩ (by dsimp; omega) h2'
          · have := congrArg Fin.val (hv_inj h2e); dsimp at this; omega
          · exact h1_notS L₂' hcl₂'.1 ⟨3, by omega⟩ (by dsimp; omega) h2'
          · have := congrArg Fin.val (hv_inj h2e); dsimp at this; omega
      · -- `e₁'(v 0) = 2`: extend `L₁'` at `v 0` (`+{v 1}`), split `L₂'` at `{v 2, v 3}`!
        obtain ⟨LG₁, hclG₁, hS₁⟩ := lift_extend_v0 L₁' hcl₁' h1_2
        obtain ⟨LG₂, hclG₂, hS₂⟩ := lift_split_two L₂' hcl₂' 2 3 (by omega) (by omega)
          (hec_zero_i L₂' hcl₂'.1 ⟨2, by omega⟩ (by dsimp; omega))
          (hec_zero_i L₂' hcl₂'.1 ⟨3, by omega⟩ (by dsimp; omega))
        refine ⟨LG₁, LG₂, hclG₁, hclG₂, Finset.disjoint_left.mpr fun z hz1 hz2 => ?_⟩
        have hz1' := (hS₁ z).mp hz1
        have hz2' := (hS₂ z).mp hz2
        rcases hz1' with h1' | rfl <;> rcases hz2' with h2' | h2e | h2e
        · exact Finset.disjoint_left.mp hdisj' h1' h2'
        · exact h1_notS L₁' hcl₁'.1 ⟨2, by omega⟩ (by dsimp; omega) (h2e ▸ h1')
        · exact h1_notS L₁' hcl₁'.1 ⟨3, by omega⟩ (by dsimp; omega) (h2e ▸ h1')
        · exact h1_notS L₂' hcl₂'.1 ⟨1, by omega⟩ (by dsimp; omega) h2'
        · have := congrArg Fin.val (hv_inj h2e); dsimp at this; omega
        · have := congrArg Fin.val (hv_inj h2e); dsimp at this; omega
    · -- No edges: `G` is empty, hence `IsEvenForest G`!
      have hfor : IsEvenForest G := by
        intro u c hc
        cases c with
        | nil => exact absurd rfl hc.ne_nil
        | @cons _ w _ hadj _ => exact hne ⟨s(u, w), hadj.1⟩
      exact hasCleanPair_of_evenForest G hfor

/-- **Theorem 3D (`pTree_of_eulerian_triangleFreeCactus` — ALL `Δ`!):**
Every 2-connected Eulerian triangle-free cactus `B` satisfies **FULL `PTree B`**! -/
theorem pTree_of_eulerian_triangleFreeCactus {W : Type*} [Fintype W] [DecidableEq W]
    (B : SimpleGraph W) [DecidableRel B.Adj]
    (h2c : IsTwoConnected B)
    (heul : ∀ v : W, Even (B.degree v))
    (hcac : IsCactus B) (htf : IsTriangleFree B) :
    PTree B :=
  hasCleanPair_implies_pTree_of_twoConnected h2c
    (hasCleanPair_of_eulerian_triangleFreeCactus B heul hcac htf)

end Erdos583.C5TriFreeCactusPTree
