import C1SemiMatching

/-!
# Ordered Even-Matching Master Theorem & Triangle-Free Cactus `G[V_E]` Reduction (`C1OrderedEvenMatching`)

Imports `C1SemiMatching` (and transitively `C1LocalPivot`, `C6EvenExt`, `C6AllOdd`, `C5CleanPair`).
Works for ARBITRARY maximum degree `Δ` (both `H1` and `H2`)!

Main exported theorems:
1. `clean_absorb_ordered_even_matching`: Given ANY graph `G` and vertex-disjoint matching
   `M : List (V × V)` inside `V_E` such that for each `(p_i, y_i) = M[i]`:
   - `N_G(p_i) ∩ V_E ⊆ V(M)`, and
   - `∀ j < i, ¬G.Adj p_i y_j`,
   ANY `IsCleanDecomp (delEdges G (matchingEdgeSet M)) L'` lifts to `IsCleanDecomp G L` with
   **`L.length = L'.length`** (ZERO new paths!), `endCount L p_i = 2`, `endCount L y_i = 0`,
   and all `v ∉ V(M)` unchanged!
2. `clean_absorb_adj_deg2_in_even` (`r = 2` corollary): If `x₁, x₂ ∈ V_E` are adjacent degree-2
   vertices in `G[V_E]` with distinct other even neighbors `u ≠ w`, deleting
   `M = [(x₁, u), (x₂, w)]` lifts ANY `IsCleanDecomp` of `G \ M` to `G` with `L.length = L'.length`!
3. `IsDeg2Reducible` & `clean_gallai_of_reducible_GE`: Strong induction on `|V_E|` showing that
   for ANY graph `G` with `IsDeg2Reducible (evenSubgraph G)`, conditional ONLY on the independent-set
   base case `hIndep` (`IsEvenIndepSet H → ∃ L, IsCleanDecomp H L ∧ L.length ≤ n / 2`),
   `G` admits `∃ L, IsCleanDecomp G L ∧ L.length ≤ n / 2`!
4. `IsCactus`, `IsTriangleFree`, `isDeg2Reducible_of_triangleFreeCactus`, and
   `clean_gallai_of_triangleFreeCactus_GE`: Complete proof that EVERY finite triangle-free cactus
   is `IsDeg2Reducible`, immediately yielding clean Gallai (`≤ ⌊n/2⌋` clean paths!) for ALL
   graphs whose even-degree subgraph `G[V_E]` is a triangle-free cactus!
-/

namespace Erdos583.C1OrderedEvenMatching

open SimpleGraph
open Erdos583.C5BlockReduction
open Erdos583.C6AllOdd
open Erdos583.C5CleanPair
open Erdos583.C1LocalPivot
open Erdos583.C1SemiMatching

/- ## 1. Ordered Even-Matching Master Theorem (`clean_absorb_ordered_even_matching`) -/

private lemma isDisjMatching_map_swap {V : Type*} {G : SimpleGraph V} {M : List (V × V)}
    (hM : IsDisjMatching G M) :
    IsDisjMatching G (M.map Prod.swap) := by
  refine ⟨?_, ?_⟩
  · intro p hp
    rcases List.mem_map.mp hp with ⟨q, hq, rfl⟩
    exact (hM.1 q hq).symm
  · intro i j hi hj hij
    simp only [List.length_map] at hi hj
    have hd := hM.2 i j hi hj hij
    simp only [List.getElem_map, Prod.fst_swap, Prod.snd_swap]
    exact ⟨hd.2.2.2, hd.2.2.1, hd.2.1, hd.1⟩

private lemma matchingEdgeSet_map_swap {V : Type*} (M : List (V × V)) :
    matchingEdgeSet (M.map Prod.swap) = matchingEdgeSet M := by
  ext e
  simp only [matchingEdgeSet, Set.mem_ofPred_eq, List.mem_map]
  constructor
  · rintro ⟨_, ⟨q, hq, rfl⟩, rfl⟩
    exact ⟨q, hq, Sym2.eq_swap⟩
  · rintro ⟨q, hq, rfl⟩
    exact ⟨q.swap, ⟨q, hq, rfl⟩, Sym2.eq_swap⟩

private lemma degree_pos_of_adj'' {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {u v : V} (h : G.Adj u v) : 1 ≤ G.degree u := by
  rw [← G.card_neighborFinset_eq_degree]
  exact Finset.card_pos.mpr ⟨v, (SimpleGraph.mem_neighborFinset G u v).mpr h⟩

/-- **Theorem 1 (`clean_absorb_ordered_even_matching`):**
Given `G` and a vertex-disjoint matching `M : List (V × V)` inside `V_E` where each `(p_i, y_i) = M[i]`
satisfies `N_G(p_i) ∩ V_E ⊆ V(M)` and `∀ j < i, ¬G.Adj p_i y_j`, ANY clean decomposition `L'` of
`delEdges G (matchingEdgeSet M)` lifts to a clean decomposition `L` of `G` with:
- `L.length = L'.length` (ZERO new paths!),
- `endCount L (M[i]).1 = 2` and `endCount L (M[i]).2 = 0` for all `i < M.length`,
- `endCount L v = endCount L' v` for all `v ∉ V(M)`. -/
theorem clean_absorb_ordered_even_matching {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (M : List (V × V)) (hM : IsDisjMatching G M)
    (heven_in : ∀ q ∈ M, Even (G.degree q.1) ∧ Even (G.degree q.2))
    (hN_sub : ∀ q ∈ M, ∀ w : V, G.Adj q.1 w → Even (G.degree w) →
      ∃ r ∈ M, w = r.1 ∨ w = r.2)
    (hSemi_py : ∀ (j i : ℕ) (hj : j < M.length) (hi : i < M.length),
      j < i → ¬G.Adj (M[i]).1 (M[j]).2)
    [DecidableRel (delEdges G (matchingEdgeSet M)).Adj]
    {L' : List (PathPiece (delEdges G (matchingEdgeSet M)))}
    (hclean' : IsCleanDecomp (delEdges G (matchingEdgeSet M)) L') :
    ∃ L : List (PathPiece G),
      IsCleanDecomp G L ∧
      L.length = L'.length ∧
      (∀ (i : ℕ) (hi : i < M.length), endCount L (M[i]).1 = 2 ∧ endCount L (M[i]).2 = 0) ∧
      (∀ v : V, (∀ q ∈ M, v ≠ q.1 ∧ v ≠ q.2) → endCount L v = endCount L' v) := by
  classical
  let G' := delEdges G (matchingEdgeSet M)
  have hle : G' ≤ G := delEdges_le G _
  obtain ⟨hdeg_in, hdeg_out⟩ := degree_delEdges_matching G M hM
  -- Map L' into G via homLe
  let L₀ : List (PathPiece G) := L'.map (PathPiece.map (homLe hle) (homLe_injective hle))
  have hL₀_len : L₀.length = L'.length := List.length_map _
  have hL₀_pd : PairwiseEdgeDisj L₀ := hclean'.1.1.map _ _
  have hL₀_end : ∀ v : V, endCount L₀ v = endCount L' v :=
    fun v => endCount_map_apply (homLe hle) (homLe_injective hle) L' v
  have hL₀_union : edgeUnion L₀ = G.edgeSet \ matchingEdgeSet M := by
    rw [edgeUnion_map, hclean'.1.2, delEdges_edgeSet]
    ext e
    simp only [Set.mem_image]
    constructor
    · rintro ⟨e₀, he₀, rfl⟩
      have heq : Sym2.map (homLe hle) e₀ = e₀ := by
        induction e₀ using Sym2.ind with | _ x y => rfl
      rwa [heq]
    · intro he
      refine ⟨e, he, ?_⟩
      induction e using Sym2.ind with | _ x y => rfl
  -- Prepare M' = M.map Prod.swap so (M'[i]).1 = y_i and (M'[i]).2 = p_i (the pivot!)
  let M' := M.map Prod.swap
  have hM' : IsDisjMatching G M' := isDisjMatching_map_swap hM
  have hSemi' : IsSemiInduced G M' := by
    intro j i hj hi hji
    simp only [M', List.length_map] at hj hi
    simp only [M', List.getElem_map, Prod.fst_swap, Prod.snd_swap]
    intro hadj
    exact hSemi_py j i hj hi hji hadj.symm
  have hL₀_union' : edgeUnion L₀ = G.edgeSet \ matchingEdgeSet M' := by
    rw [matchingEdgeSet_map_swap]; exact hL₀_union
  -- Zero-endpoint set Z = V_E \ V(M)
  let Z : Set V := {z : V | Even (G.degree z) ∧ ∀ q ∈ M, z ≠ q.1 ∧ z ≠ q.2}
  have hZ_disj : ∀ z ∈ Z, ∀ q ∈ M', z ≠ q.1 ∧ z ≠ q.2 := by
    intro z hz q hq
    rcases List.mem_map.mp hq with ⟨r, hr, rfl⟩
    exact ⟨(hz.2 r hr).2, (hz.2 r hr).1⟩
  have hZ_nonadj : ∀ z ∈ Z, ∀ q ∈ M', ¬G.Adj z q.2 := by
    intro z hz q hq hadj
    rcases List.mem_map.mp hq with ⟨r, hr, rfl⟩
    rcases hN_sub r hr z hadj.symm hz.1 with ⟨s, hs, rfl | rfl⟩
    · exact (hz.2 s hs).1 rfl
    · exact (hz.2 s hs).2 rfl
  -- Every vertex in G' outside Z has ODD degree in G' (hence endCount L₀ v = 1)!
  have hodd_in : ∀ q ∈ M, Odd (G'.degree q.1) ∧ Odd (G'.degree q.2) := by
    intro q hq
    have h1 : G'.degree q.1 + 1 = G.degree q.1 := (hdeg_in q hq).1
    have h2 : G'.degree q.2 + 1 = G.degree q.2 := (hdeg_in q hq).2
    have hp1 := degree_pos_of_adj'' (hM.1 q hq)
    have hp2 := degree_pos_of_adj'' (hM.1 q hq).symm
    rcases (heven_in q hq).1 with ⟨k1, hk1⟩
    rcases (heven_in q hq).2 with ⟨k2, hk2⟩
    exact ⟨⟨k1 - 1, by omega⟩, ⟨k2 - 1, by omega⟩⟩
  have hpos₀ : ∀ v : V, v ∉ Z → 1 ≤ endCount L₀ v := by
    intro v hvZ
    rw [hL₀_end v]
    by_cases hvM : ∃ q ∈ M, v = q.1 ∨ v = q.2
    · rcases hvM with ⟨q, hq, rfl | rfl⟩
      · rw [hclean'.2.1 q.1 (hodd_in q hq).1]
      · rw [hclean'.2.1 q.2 (hodd_in q hq).2]
    · push Not at hvM
      have hodd_v : Odd (G.degree v) := by
        rw [← Nat.not_even_iff_odd]
        intro hev
        exact hvZ ⟨hev, hvM⟩
      have hodd_v' : Odd (G'.degree v) := by
        have hrel : G'.degree v = G.degree v := hdeg_out v hvM
        rwa [hrel]
      rw [hclean'.2.1 v hodd_v']
  -- Run `absorb_ordered_matching`!
  obtain ⟨L, hL_dec, hL_len, hL_snd, hL_fst, hL_out⟩ :=
    absorb_ordered_matching M' hM' hSemi' L₀ hL₀_pd hL₀_union' Z hZ_disj hZ_nonadj hpos₀
  have hL_in : ∀ (i : ℕ) (hi : i < M.length),
      endCount L (M[i]).1 = 2 ∧ endCount L (M[i]).2 = 0 := by
    intro i hi
    have hi' : i < M'.length := by simpa [M'] using hi
    have h1 := hL_snd i hi'
    have h2 := hL_fst i hi'
    simp only [M', List.getElem_map, Prod.fst_swap, Prod.snd_swap] at h1 h2
    have hmem := List.getElem_mem hi
    have he1 : endCount L₀ (M[i]).1 = 1 := (hL₀_end _).trans (hclean'.2.1 _ (hodd_in _ hmem).1)
    have he2 : endCount L₀ (M[i]).2 = 1 := (hL₀_end _).trans (hclean'.2.1 _ (hodd_in _ hmem).2)
    rw [he1] at h1; rw [he2] at h2
    exact ⟨h1, by omega⟩
  have hL_out' : ∀ v : V, (∀ q ∈ M, v ≠ q.1 ∧ v ≠ q.2) → endCount L v = endCount L' v := by
    intro v hv
    have hv' : ∀ q ∈ M', v ≠ q.1 ∧ v ≠ q.2 := by
      intro q hq
      rcases List.mem_map.mp hq with ⟨r, hr, rfl⟩
      exact ⟨(hv r hr).2, (hv r hr).1⟩
    exact (hL_out v hv').trans (hL₀_end v)
  refine ⟨L, ⟨hL_dec, ?_, ?_⟩, hL_len.trans hL₀_len, hL_in, hL_out'⟩
  · intro v hv_odd
    have hv_out : ∀ q ∈ M, v ≠ q.1 ∧ v ≠ q.2 := fun q hq =>
      ⟨fun h => by subst h; exact (Nat.not_even_iff_odd.mpr hv_odd) (heven_in q hq).1,
       fun h => by subst h; exact (Nat.not_even_iff_odd.mpr hv_odd) (heven_in q hq).2⟩
    rw [hL_out' v hv_out]
    have hrel : G'.degree v = G.degree v := hdeg_out v hv_out
    exact hclean'.2.1 v (by rwa [hrel])
  · intro v hv_ev
    by_cases hvM : ∃ q ∈ M, v = q.1 ∨ v = q.2
    · rcases hvM with ⟨q, hq, hqv⟩
      rw [List.mem_iff_getElem] at hq
      rcases hq with ⟨i, hi, rfl⟩
      rcases hqv with rfl | rfl
      · exact Or.inr (hL_in i hi).1
      · exact Or.inl (hL_in i hi).2
    · push Not at hvM
      rw [hL_out' v hvM]
      have hrel : G'.degree v = G.degree v := hdeg_out v hvM
      exact hclean'.2.2 v (by rwa [hrel])

/- ## 2. `r = 2` Corollary: Adjacent Degree-2 Pair in `G[V_E]` (`clean_absorb_adj_deg2_in_even`) -/

/-- **Theorem 2 (`clean_absorb_adj_deg2_in_even`):**
If `x₁, x₂ ∈ V_E` are adjacent degree-2 vertices in `G[V_E]` with distinct other even neighbors
`u ≠ w`, then deleting the 2-edge matching `M = [(x₁, u), (x₂, w)]` turns `{u, x₁, x₂, w}` odd
and lifts ANY clean decomposition `L'` of `G \ M` to a clean decomposition `L` of `G` with
`L.length = L'.length`! -/
theorem clean_absorb_adj_deg2_in_even {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {x₁ x₂ u w : V}
    (hx₁_ev : Even (G.degree x₁)) (hx₂_ev : Even (G.degree x₂))
    (hu_ev : Even (G.degree u)) (hw_ev : Even (G.degree w))
    (h12 : G.Adj x₁ x₂) (h1u : G.Adj x₁ u) (h2w : G.Adj x₂ w)
    (hux₂ : u ≠ x₂) (hwx₁ : w ≠ x₁) (huw : u ≠ w)
    (hdeg1 : ∀ z : V, G.Adj x₁ z → Even (G.degree z) → z = x₂ ∨ z = u)
    (hdeg2 : ∀ z : V, G.Adj x₂ z → Even (G.degree z) → z = x₁ ∨ z = w)
    [DecidableRel (delEdges G (matchingEdgeSet [(x₁, u), (x₂, w)])).Adj]
    {L' : List (PathPiece (delEdges G (matchingEdgeSet [(x₁, u), (x₂, w)])))}
    (hclean' : IsCleanDecomp (delEdges G (matchingEdgeSet [(x₁, u), (x₂, w)])) L') :
    ∃ L : List (PathPiece G),
      IsCleanDecomp G L ∧ L.length = L'.length := by
  let M : List (V × V) := [(x₁, u), (x₂, w)]
  have hM : IsDisjMatching G M := by
    refine ⟨?_, ?_⟩
    · intro q hq
      simp only [M, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · exact h1u
      · exact h2w
    · intro i j hi hj hij
      simp only [M, List.length_cons, List.length_nil] at hi hj
      interval_cases i <;> interval_cases j
      · exact absurd rfl hij
      · exact ⟨h12.ne, hwx₁.symm, hux₂, huw⟩
      · exact ⟨h12.ne.symm, hux₂.symm, hwx₁, huw.symm⟩
      · exact absurd rfl hij
  have heven_in : ∀ q ∈ M, Even (G.degree q.1) ∧ Even (G.degree q.2) := by
    intro q hq
    simp only [M, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact ⟨hx₁_ev, hu_ev⟩
    · exact ⟨hx₂_ev, hw_ev⟩
  have hN_sub : ∀ q ∈ M, ∀ z : V, G.Adj q.1 z → Even (G.degree z) →
      ∃ r ∈ M, z = r.1 ∨ z = r.2 := by
    intro q hq z hqz hz_ev
    simp only [M, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · rcases hdeg1 z hqz hz_ev with hz | hz
      · rw [hz]; exact ⟨(x₂, w), by simp [M], Or.inl rfl⟩
      · rw [hz]; exact ⟨(x₁, u), by simp [M], Or.inr rfl⟩
    · rcases hdeg2 z hqz hz_ev with hz | hz
      · rw [hz]; exact ⟨(x₁, u), by simp [M], Or.inl rfl⟩
      · rw [hz]; exact ⟨(x₂, w), by simp [M], Or.inr rfl⟩
  have hSemi_py : ∀ (j i : ℕ) (hj : j < M.length) (hi : i < M.length),
      j < i → ¬G.Adj (M[i]).1 (M[j]).2 := by
    intro j i hj hi hji
    simp only [M, List.length_cons, List.length_nil] at hj hi
    have hj0 : j = 0 := by omega
    have hi1 : i = 1 := by omega
    subst hj0; subst hi1
    change ¬G.Adj x₂ u
    intro hadj
    rcases hdeg2 u hadj hu_ev with h | h
    · exact h1u.ne.symm h
    · exact huw h
  obtain ⟨L, hclean, hlen, _, _⟩ :=
    clean_absorb_ordered_even_matching G M hM heven_in hN_sub hSemi_py hclean'
  exact ⟨L, hclean, hlen⟩

/- ## 3. Hereditary Deg-2 Reducibility & Clean Gallai Reduction (`clean_gallai_of_reducible_GE`) -/

/-- A graph `F : SimpleGraph V` is **deg-2 reducible** if every subset `S : Finset V` containing
at least one edge of `F` contains either:
1. a leaf `b ∈ S` with a unique neighbor `a ∈ S` in `F`, OR
2. two adjacent degree-2 vertices `x₁, x₂ ∈ S` in `F[S]` with distinct other neighbors `u, w ∈ S`. -/
def IsDeg2Reducible {V : Type*} (F : SimpleGraph V) : Prop :=
  ∀ S : Finset V, (∃ a ∈ S, ∃ b ∈ S, F.Adj a b) →
    (∃ b ∈ S, ∃ a ∈ S, F.Adj b a ∧ ∀ z ∈ S, F.Adj b z → z = a) ∨
    (∃ x₁ ∈ S, ∃ x₂ ∈ S, ∃ u ∈ S, ∃ w ∈ S,
      F.Adj x₁ x₂ ∧ F.Adj x₁ u ∧ F.Adj x₂ w ∧
      u ≠ x₂ ∧ w ≠ x₁ ∧ u ≠ w ∧
      (∀ z ∈ S, F.Adj x₁ z → z = x₂ ∨ z = u) ∧
      (∀ z ∈ S, F.Adj x₂ z → z = x₁ ∨ z = w))

/-- The finset of even-degree vertices of `G`. -/
def evenVerts {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] : Finset V :=
  Finset.univ.filter (fun v : V => Even (G.degree v))

/-- Deleting a vertex-disjoint matching `M` inside `evenVerts G` turns `evenSubgraph (G \ M)` into
the induced subgraph of `evenSubgraph G` on `evenVerts G \ V(M)`, preserving `IsDeg2Reducible`! -/
private lemma isDeg2Reducible_delEdges_matching {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (M : List (V × V)) (hM : IsDisjMatching G M)
    (heven_in : ∀ q ∈ M, Even (G.degree q.1) ∧ Even (G.degree q.2))
    (hred : IsDeg2Reducible (evenSubgraph G))
    [DecidableRel (delEdges G (matchingEdgeSet M)).Adj] :
    IsDeg2Reducible (evenSubgraph (delEdges G (matchingEdgeSet M))) := by
  let G' := delEdges G (matchingEdgeSet M)
  obtain ⟨hdeg_in, hdeg_out⟩ := degree_delEdges_matching G M hM
  have hodd_in : ∀ q ∈ M, Odd (G'.degree q.1) ∧ Odd (G'.degree q.2) := by
    intro q hq
    have h1 : G'.degree q.1 + 1 = G.degree q.1 := (hdeg_in q hq).1
    have h2 : G'.degree q.2 + 1 = G.degree q.2 := (hdeg_in q hq).2
    have hp1 := degree_pos_of_adj'' (hM.1 q hq)
    have hp2 := degree_pos_of_adj'' (hM.1 q hq).symm
    rcases (heven_in q hq).1 with ⟨k1, hk1⟩
    rcases (heven_in q hq).2 with ⟨k2, hk2⟩
    exact ⟨⟨k1 - 1, by omega⟩, ⟨k2 - 1, by omega⟩⟩
  -- For any vertex v with Even (G'.degree v), v is outside M and G'.degree v = G.degree v!
  have hev_out : ∀ v : V, Even (G'.degree v) → (∀ q ∈ M, v ≠ q.1 ∧ v ≠ q.2) ∧ Even (G.degree v) := by
    intro v hv
    have hout : ∀ q ∈ M, v ≠ q.1 ∧ v ≠ q.2 := fun q hq =>
      ⟨fun h => by subst h; exact (Nat.not_even_iff_odd.mpr (hodd_in q hq).1) hv,
       fun h => by subst h; exact (Nat.not_even_iff_odd.mpr (hodd_in q hq).2) hv⟩
    have hrel : G'.degree v = G.degree v := hdeg_out v hout
    exact ⟨hout, by rwa [← hrel]⟩
  intro S hS_edge
  let S' := S.filter (fun v : V => Even (G'.degree v))
  have hadj_iff : ∀ u ∈ S', ∀ v ∈ S', (evenSubgraph G').Adj u v ↔ (evenSubgraph G).Adj u v := by
    intro u hu v hv
    have hu' := (Finset.mem_filter.mp hu).2
    have hv' := (Finset.mem_filter.mp hv).2
    obtain ⟨hu_out, hu_G⟩ := hev_out u hu'
    obtain ⟨hv_out, hv_G⟩ := hev_out v hv'
    constructor
    · rintro ⟨huv', _, _⟩; exact ⟨huv'.1, hu_G, hv_G⟩
    · rintro ⟨huv, _, _⟩
      refine ⟨⟨huv, ?_⟩, hu', hv'⟩
      rintro ⟨q, hq, heq⟩
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact (hu_out q hq).1 h1
      · exact (hu_out q hq).2 h1
  have hS'_edge : ∃ a ∈ S', ∃ b ∈ S', (evenSubgraph G).Adj a b := by
    rcases hS_edge with ⟨a, ha, b, hb, hab⟩
    have ha' : a ∈ S' := Finset.mem_filter.mpr ⟨ha, hab.2.1⟩
    have hb' : b ∈ S' := Finset.mem_filter.mpr ⟨hb, hab.2.2⟩
    exact ⟨a, ha', b, hb', (hadj_iff a ha' b hb').mp hab⟩
  rcases hred S' hS'_edge with
    ⟨b, hb, a, ha, hba, huniq⟩ |
    ⟨x₁, hx₁, x₂, hx₂, u, hu, w, hw, h12, h1u, h2w, hux₂, hwx₁, huw, hd1, hd2⟩
  · left
    refine ⟨b, (Finset.mem_filter.mp hb).1, a, (Finset.mem_filter.mp ha).1,
      (hadj_iff b hb a ha).mpr hba, ?_⟩
    intro z hz hbz
    have hz' : z ∈ S' := Finset.mem_filter.mpr ⟨hz, hbz.2.2⟩
    exact huniq z hz' ((hadj_iff b hb z hz').mp hbz)
  · right
    refine ⟨x₁, (Finset.mem_filter.mp hx₁).1, x₂, (Finset.mem_filter.mp hx₂).1,
      u, (Finset.mem_filter.mp hu).1, w, (Finset.mem_filter.mp hw).1,
      (hadj_iff x₁ hx₁ x₂ hx₂).mpr h12,
      (hadj_iff x₁ hx₁ u hu).mpr h1u,
      (hadj_iff x₂ hx₂ w hw).mpr h2w,
      hux₂, hwx₁, huw, ?_, ?_⟩
    · intro z hz h1z
      have hz' : z ∈ S' := Finset.mem_filter.mpr ⟨hz, h1z.2.2⟩
      exact hd1 z hz' ((hadj_iff x₁ hx₁ z hz').mp h1z)
    · intro z hz h2z
      have hz' : z ∈ S' := Finset.mem_filter.mpr ⟨hz, h2z.2.2⟩
      exact hd2 z hz' ((hadj_iff x₂ hx₂ z hz').mp h2z)

/-- **Theorem 3 (`clean_gallai_of_reducible_GE`):**
Parameterized by ANY independent-set base solver `hIndep` (e.g., `C5PyberClean`), EVERY graph `G`
whose even-degree subgraph `evenSubgraph G` is `IsDeg2Reducible` admits a clean path decomposition
of size `≤ Fintype.card V / 2`! -/
theorem clean_gallai_of_reducible_GE {V : Type*} [Fintype V] [DecidableEq V]
    (hIndep : ∀ (H : SimpleGraph V) [DecidableRel H.Adj],
      IsEvenIndepSet H → ∃ L : List (PathPiece H), IsCleanDecomp H L ∧ L.length ≤ Fintype.card V / 2)
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hred : IsDeg2Reducible (evenSubgraph G)) :
    ∃ L : List (PathPiece G), IsCleanDecomp G L ∧ L.length ≤ Fintype.card V / 2 := by
  classical
  suffices ∀ (k : ℕ) (G : SimpleGraph V) [DecidableRel G.Adj],
      (evenVerts G).card = k → IsDeg2Reducible (evenSubgraph G) →
      ∃ L : List (PathPiece G), IsCleanDecomp G L ∧ L.length ≤ Fintype.card V / 2 from
    this (evenVerts G).card G rfl hred
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro G _ hk hred
    by_cases hEdge : ∃ a ∈ evenVerts G, ∃ b ∈ evenVerts G, (evenSubgraph G).Adj a b
    · rcases hred (evenVerts G) hEdge with
        ⟨b, hb, a, ha, hba, huniq⟩ |
        ⟨x₁, hx₁, x₂, hx₂, u, hu, w, hw, h12, h1u, h2w, hux₂, hwx₁, huw, hd1, hd2⟩
      · -- Case 1: Leaf `b` of `G_E` with unique even neighbor `a`!
        have hleaf : IsEvenLeaf G b a := by
          refine ⟨hba.1.symm, hba.2.2, hba.2.1, ?_⟩
          intro z hbz hza
          rw [← Nat.not_even_iff_odd]
          intro hz_ev
          exact hza (huniq z (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz_ev⟩) ⟨hbz, hba.2.1, hz_ev⟩)
        let G' := delEdges G {s(a, b)}
        have hG'_eq : G' = delEdges G (matchingEdgeSet [(a, b)]) := by
          ext x y; simp [G', delEdges, matchingEdgeSet]
        have hM1 : IsDisjMatching G [(a, b)] :=
          ⟨fun q hq => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rw [hq]; exact hleaf.1,
           fun i j hi hj hij => by simp at hi hj; omega⟩
        have hev1 : ∀ q ∈ ([(a, b)] : List (V × V)), Even (G.degree q.1) ∧ Even (G.degree q.2) := by
          intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
          rw [hq]; exact ⟨hleaf.2.1, hleaf.2.2.1⟩
        have hred' : IsDeg2Reducible (evenSubgraph G') := by
          have h := isDeg2Reducible_delEdges_matching G [(a, b)] hM1 hev1 hred
          simpa [hG'_eq] using h
        -- Cardinality drops strictly (`a ∈ evenVerts G`, `a ∉ evenVerts G'`, and `evenVerts G' ⊆ evenVerts G`)!
        obtain ⟨hdeg_a, hdeg_b, hdeg_other⟩ := degree_delEdge G hleaf.1
        have hdeg_a' : G'.degree a + 1 = G.degree a := hdeg_a
        have hdeg_b' : G'.degree b + 1 = G.degree b := hdeg_b
        have hpos_a := degree_pos_of_adj'' hleaf.1
        have hpos_b := degree_pos_of_adj'' hleaf.1.symm
        have hodd_a' : Odd (G'.degree a) := by rcases hleaf.2.1 with ⟨r, hr⟩; exact ⟨r - 1, by omega⟩
        have hodd_b' : Odd (G'.degree b) := by rcases hleaf.2.2.1 with ⟨r, hr⟩; exact ⟨r - 1, by omega⟩
        have hsub : evenVerts G' ⊂ evenVerts G := by
          rw [Finset.ssubset_iff_of_subset]
          · exact ⟨a, ha, fun h => (Nat.not_even_iff_odd.mpr hodd_a') (Finset.mem_filter.mp h).2⟩
          · intro v hv
            have hv' := (Finset.mem_filter.mp hv).2
            have hva : v ≠ a := fun h => by subst h; exact (Nat.not_even_iff_odd.mpr hodd_a') hv'
            have hvb : v ≠ b := fun h => by subst h; exact (Nat.not_even_iff_odd.mpr hodd_b') hv'
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rwa [← hdeg_other v hva hvb]⟩
        have hlt : (evenVerts G').card < k := hk ▸ Finset.card_lt_card hsub
        obtain ⟨L', hclean', hlen'⟩ := ih (evenVerts G').card hlt G' rfl hred'
        obtain ⟨L, hclean, hlen, _, _, _⟩ := leaf_even_edge_clean_absorb G hleaf hclean'
        exact ⟨L, hclean, hlen.symm ▸ hlen'⟩
      · -- Case 2: Adjacent deg-2 pair `u - x₁ - x₂ - w` (`u ≠ w`) in `G_E`!
        let M : List (V × V) := [(x₁, u), (x₂, w)]
        let G' := delEdges G (matchingEdgeSet M)
        have hM : IsDisjMatching G M := by
          refine ⟨?_, ?_⟩
          · intro q hq; simp only [M, List.mem_cons, List.not_mem_nil, or_false] at hq
            rcases hq with rfl | rfl; exact h1u.1; exact h2w.1
          · intro i j hi hj hij
            simp only [M, List.length_cons, List.length_nil] at hi hj
            interval_cases i <;> interval_cases j
            · exact absurd rfl hij
            · exact ⟨h12.1.ne, hwx₁.symm, hux₂, huw⟩
            · exact ⟨h12.1.ne.symm, hux₂.symm, hwx₁, huw.symm⟩
            · exact absurd rfl hij
        have hev_in : ∀ q ∈ M, Even (G.degree q.1) ∧ Even (G.degree q.2) := by
          intro q hq; simp only [M, List.mem_cons, List.not_mem_nil, or_false] at hq
          rcases hq with rfl | rfl
          · exact ⟨h1u.2.1, h1u.2.2⟩
          · exact ⟨h2w.2.1, h2w.2.2⟩
        have hred' : IsDeg2Reducible (evenSubgraph G') :=
          isDeg2Reducible_delEdges_matching G M hM hev_in hred
        obtain ⟨hdeg_in, hdeg_out⟩ := degree_delEdges_matching G M hM
        have hodd_in : ∀ q ∈ M, Odd (G'.degree q.1) ∧ Odd (G'.degree q.2) := by
          intro q hq
          have h1 : G'.degree q.1 + 1 = G.degree q.1 := (hdeg_in q hq).1
          have h2 : G'.degree q.2 + 1 = G.degree q.2 := (hdeg_in q hq).2
          have hp1 := degree_pos_of_adj'' (hM.1 q hq)
          have hp2 := degree_pos_of_adj'' (hM.1 q hq).symm
          rcases (hev_in q hq).1 with ⟨r1, hr1⟩
          rcases (hev_in q hq).2 with ⟨r2, hr2⟩
          exact ⟨⟨r1 - 1, by omega⟩, ⟨r2 - 1, by omega⟩⟩
        have hsub : evenVerts G' ⊂ evenVerts G := by
          rw [Finset.ssubset_iff_of_subset]
          · exact ⟨x₁, hx₁, fun h =>
              (Nat.not_even_iff_odd.mpr (hodd_in (x₁, u) (by simp [M])).1) (Finset.mem_filter.mp h).2⟩
          · intro v hv
            have hv' := (Finset.mem_filter.mp hv).2
            have hv_out : ∀ q ∈ M, v ≠ q.1 ∧ v ≠ q.2 := fun q hq =>
              ⟨fun h => by subst h; exact (Nat.not_even_iff_odd.mpr (hodd_in q hq).1) hv',
               fun h => by subst h; exact (Nat.not_even_iff_odd.mpr (hodd_in q hq).2) hv'⟩
            have hrel : G'.degree v = G.degree v := hdeg_out v hv_out
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rwa [← hrel]⟩
        have hlt : (evenVerts G').card < k := hk ▸ Finset.card_lt_card hsub
        obtain ⟨L', hclean', hlen'⟩ := ih (evenVerts G').card hlt G' rfl hred'
        obtain ⟨L, hclean, hlen⟩ := clean_absorb_adj_deg2_in_even G
          h12.2.1 h12.2.2 h1u.2.2 h2w.2.2 h12.1 h1u.1 h2w.1 hux₂ hwx₁ huw
          (fun z hz hz_ev => hd1 z (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz_ev⟩) ⟨hz, h12.2.1, hz_ev⟩)
          (fun z hz hz_ev => hd2 z (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz_ev⟩) ⟨hz, h12.2.2, hz_ev⟩)
          hclean'
        exact ⟨L, hclean, hlen.symm ▸ hlen'⟩
    · -- Base case: `evenSubgraph G` has no edges -> `IsEvenIndepSet G`!
      have hind : IsEvenIndepSet G := by
        intro u v huv hu_ev
        rw [← Nat.not_even_iff_odd]
        intro hv_ev
        exact hEdge ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu_ev⟩,
          v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv_ev⟩, huv, hu_ev, hv_ev⟩
      exact hIndep G hind

/- ## 4. Every Finite Triangle-Free Cactus Is `IsDeg2Reducible`! -/

/-- A simple graph `F` is a **cactus** if no two distinct simple cycles share an edge
(equivalently, every edge lies in at most one simple cycle). -/
def IsCactus {V : Type*} (F : SimpleGraph V) : Prop :=
  ∀ {u₁ u₂ : V} (c₁ : F.Walk u₁ u₁) (c₂ : F.Walk u₂ u₂),
    c₁.IsCycle → c₂.IsCycle →
    (∃ e : Sym2 V, e ∈ c₁.edges ∧ e ∈ c₂.edges) →
    c₁.toSubgraph.edgeSet = c₂.toSubgraph.edgeSet

/-- A simple graph `F` is **triangle-free** if it contains no 3-cycle. -/
def IsTriangleFree {V : Type*} (F : SimpleGraph V) : Prop :=
  ∀ a b c : V, F.Adj a b → F.Adj b c → ¬F.Adj c a

/-- Helper: in any finite graph `H`, if `x` has a neighbor `w` and every vertex `v ≠ x` reachable
from `w` in `H` has degree `≥ 2` in `H`, then `H` contains a simple cycle avoiding no vertex of `x`...
Specifically: starting from `x - w`, a maximal simple path from `x` in `H` ends at `y ≠ x` which
has a second neighbor `z` on the path, closing a simple cycle `C` inside `H`! -/
private lemma exists_cycle_in_no_leaf_comp {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) {x w : V} (hxw : H.Adj x w)
    (hdeg2 : ∀ v : V, v ≠ x → H.Reachable x v → ∃ a b : V, a ≠ b ∧ H.Adj v a ∧ H.Adj v b) :
    ∃ (u : V) (c : H.Walk u u), c.IsCycle ∧ ∀ v ∈ c.support, H.Reachable x v := by
  classical
  -- Maximize length of simple paths starting at `x` (nonempty: `x - w` has length 1)!
  let Pset : Set ℕ := {k : ℕ | ∃ (y : V) (p : H.Walk x y), p.IsPath ∧ p.length = k}
  have hne : Pset.Nonempty :=
    ⟨1, w, SimpleGraph.Walk.cons hxw .nil,
      SimpleGraph.Walk.IsPath.cons SimpleGraph.Walk.IsPath.nil (by simp [hxw.ne]), rfl⟩
  have hbdd : BddAbove Pset := by
    refine ⟨Fintype.card V, ?_⟩
    rintro k ⟨y, p, hp, rfl⟩
    have h1 := p.length_support
    have h2 := hp.support_nodup.length_le_card
    omega
  have hge1 : 1 ≤ sSup Pset :=
    le_csSup hbdd ⟨w, SimpleGraph.Walk.cons hxw .nil,
      SimpleGraph.Walk.IsPath.cons SimpleGraph.Walk.IsPath.nil (by simp [hxw.ne]), rfl⟩
  rcases Nat.sSup_mem hne hbdd with ⟨y, p, hp, hplen⟩
  have hxy : y ≠ x := by
    intro h; subst h
    cases p with
    | nil => simp at hplen; omega
    | cons _ _ =>
      have hnd := hp.support_nodup
      simp only [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
      exact hnd.1 (SimpleGraph.Walk.end_mem_support _)
  have hreach_y : H.Reachable x y := ⟨p⟩
  -- `y` has at least two neighbors in `H`; one of them is `≠ p.reverse.snd`!
  have hrev_nn : ¬p.reverse.Nil := by
    intro hn
    have h0 := SimpleGraph.Walk.Nil.length_eq_zero hn
    rw [SimpleGraph.Walk.length_reverse] at h0; omega
  let a := p.reverse.snd
  obtain ⟨u₁, u₂, hu12, hy1, hy2⟩ := hdeg2 y hxy hreach_y
  have hex_z : ∃ z : V, H.Adj y z ∧ z ≠ a := by
    by_cases h1 : u₁ = a
    · exact ⟨u₂, hy2, fun h2 => hu12 (h1.trans h2.symm)⟩
    · exact ⟨u₁, hy1, h1⟩
  rcases hex_z with ⟨z, hyz, hza⟩
  -- `z` MUST lie in `p.support` (otherwise extending `p` by `y - z` beats `sSup Pset`!)
  have hz_in : z ∈ p.support := by
    by_contra hnot
    let p_ext : H.Walk x z := p.append (SimpleGraph.Walk.cons hyz .nil)
    have hp_ext : p_ext.IsPath := by
      have hr : p_ext.reverse = SimpleGraph.Walk.cons hyz.symm p.reverse := by
        simp [p_ext, SimpleGraph.Walk.reverse_append]
      rw [← SimpleGraph.Walk.isPath_reverse_iff, hr]
      exact SimpleGraph.Walk.IsPath.cons hp.reverse (by simpa using hnot)
    have hmem : sSup Pset + 1 ∈ Pset := ⟨z, p_ext, hp_ext, by simp [p_ext, hplen]⟩
    have := le_csSup hbdd hmem
    omega
  -- Close cycle `Walk.cons hyz.symm (p.reverse.takeUntil z hz_rev)`!
  have hz_rev : z ∈ p.reverse.support := by simpa using hz_in
  let q := p.reverse.takeUntil z hz_rev
  have hq_path : q.IsPath := hp.reverse.takeUntil hz_rev
  have hq_nn : ¬q.Nil := fun hn => hyz.ne (SimpleGraph.Walk.Nil.eq hn)
  have hq_ge2 : 2 ≤ q.length := by
    cases hq_eq : q with
    | nil => exact absurd (by simp [hq_eq]) hq_nn
    | @cons _ b _ hyb q' =>
      cases q' with
      | nil =>
        have hz_eq : z = a := by
          have hpref := SimpleGraph.Walk.take_spec p.reverse hz_rev
          change q.append (p.reverse.dropUntil z hz_rev) = p.reverse at hpref
          rw [hq_eq] at hpref
          have hsnd := congrArg SimpleGraph.Walk.snd hpref
          simpa [a] using hsnd
        exact absurd hz_eq hza
      | cons _ _ => simp
  have hcyc : (SimpleGraph.Walk.cons hyz.symm q).IsCycle := by
    rw [SimpleGraph.Walk.cons_isCycle_iff]
    refine ⟨hq_path, ?_⟩
    intro hmem_e
    cases hq_eq : q with
    | nil => exact absurd (by simp [hq_eq]) hq_nn
    | @cons _ b _ hyb q' =>
      rw [hq_eq] at hmem_e hq_path hq_ge2
      simp only [SimpleGraph.Walk.edges_cons, List.mem_cons, Sym2.eq_iff] at hmem_e
      rcases hmem_e with (⟨h1, _⟩ | ⟨hzb, _⟩) | hin
      · exact hyz.ne h1.symm
      · subst hzb
        cases q' with
        | nil => change 2 ≤ 1 at hq_ge2; omega
        | cons _ _ =>
          have hnd := hq_path.support_nodup
          simp only [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
          exact hnd.2.1 (SimpleGraph.Walk.end_mem_support _)
      · have hy_in : y ∈ q'.support :=
          SimpleGraph.Walk.fst_mem_support_of_mem_edges q' (by simpa [Sym2.eq_swap] using hin)
        have hnd := hq_path.support_nodup
        simp only [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
        exact hnd.1 hy_in
  refine ⟨z, SimpleGraph.Walk.cons hyz.symm q, hcyc, ?_⟩
  intro v hv
  simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hv
  rcases hv with hvz | hvq
  · rw [hvz]; exact ⟨p.takeUntil z hz_in⟩
  · have hvp : v ∈ p.support := by
      have h1 : v ∈ p.reverse.support := SimpleGraph.Walk.support_takeUntil_subset_support _ _ hvq
      simpa using h1
    exact ⟨p.takeUntil v hvp⟩

private lemma mem_edges_map_homLe {V : Type*} {H₁ H₂ : SimpleGraph V} (hle : H₁ ≤ H₂)
    {a b : V} (p : H₁.Walk a b) (e : Sym2 V) :
    e ∈ (p.map (homLe hle)).edges ↔ e ∈ p.edges := by
  have h1 : (p.map (homLe hle)).edges = p.edges.map (Sym2.map (homLe hle)) :=
    SimpleGraph.Walk.edges_map (homLe hle) p
  rw [h1, List.mem_map]
  constructor
  · rintro ⟨e₀, he₀, rfl⟩
    have heq : Sym2.map (homLe hle) e₀ = e₀ := by
      induction e₀ using Sym2.ind with | _ s t => rfl
    rwa [heq]
  · intro he
    refine ⟨e, he, ?_⟩
    induction e using Sym2.ind with | _ s t => rfl

private lemma mem_support_map_homLe {V : Type*} {H₁ H₂ : SimpleGraph V} (hle : H₁ ≤ H₂)
    {a b : V} (p : H₁.Walk a b) (v : V) :
    v ∈ (p.map (homLe hle)).support ↔ v ∈ p.support := by
  have h1 : (p.map (homLe hle)).support = p.support.map (homLe hle) :=
    SimpleGraph.Walk.support_map (homLe hle) p
  rw [h1, List.mem_map]
  exact ⟨fun ⟨v₀, hv₀, hv⟩ => hv ▸ hv₀, fun hv => ⟨v, hv, rfl⟩⟩

/-- Helper: in a cactus `H`, for any simple cycle `c` and two distinct vertices `x ≠ y` on `c`,
NO walk in `delEdges H c.toSubgraph.edgeSet` connects `x` to `y`! -/
private lemma not_reachable_delEdges_cycle_of_isCactus {V : Type*} [DecidableEq V]
    {H : SimpleGraph V} (hcac : IsCactus H) {u₀ : V} (c : H.Walk u₀ u₀) (hc : c.IsCycle)
    {x y : V} (hx : x ∈ c.support) (hy : y ∈ c.support) (hxy : x ≠ y) :
    ¬(delEdges H c.toSubgraph.edgeSet).Reachable x y := by
  intro ⟨w⟩
  let q := w.toPath.val
  have hq_path : q.IsPath := w.toPath.property
  -- Walk along `q` from `x` to `y`, stopping at the FIRST vertex `y' ∈ c.support` after `x`!
  -- Actually take the first vertex `y' ∈ c.support` in `q.tail`, and the last vertex `x' ∈ c.support` before `y'`!
  -- Even cleaner: strong induction on `q.length` to find a subpath `r : H.Walk x' y'` of length ≥ 1
  -- with `x' ∈ c.support`, `y' ∈ c.support`, `x' ≠ y'`, all edges NOT in `c.toSubgraph.edgeSet`,
  -- and ALL internal vertices NOT in `c.support`!
  have hex_ear : ∃ (x' y' : V) (r : H.Walk x' y'),
      r.IsPath ∧ x' ∈ c.support ∧ y' ∈ c.support ∧ x' ≠ y' ∧
      (∀ e ∈ r.edges, e ∉ c.toSubgraph.edgeSet) ∧
      (∀ v ∈ r.support, v ∈ c.support → v = x' ∨ v = y') := by
    suffices ∀ (L : ℕ) (a b : V) (p : (delEdges H c.toSubgraph.edgeSet).Walk a b),
        p.IsPath → p.length = L → a ∈ c.support → b ∈ c.support → a ≠ b →
        ∃ (x' y' : V) (r : H.Walk x' y'),
          r.IsPath ∧ x' ∈ c.support ∧ y' ∈ c.support ∧ x' ≠ y' ∧
          (∀ e ∈ r.edges, e ∉ c.toSubgraph.edgeSet) ∧
          (∀ v ∈ r.support, v ∈ c.support → v = x' ∨ v = y') from
      this q.length x y q hq_path rfl hx hy hxy
    intro L
    induction L using Nat.strong_induction_on with
    | h L ih =>
      intro a b p hp hlen ha hb hab
      by_cases hint : ∃ v ∈ p.support, v ∈ c.support ∧ v ≠ a ∧ v ≠ b
      · rcases hint with ⟨v, hvp, hvc, hva, hvb⟩
        let p₁ := p.takeUntil v hvp
        have hp₁_path : p₁.IsPath := hp.takeUntil hvp
        have hp₁_lt : p₁.length < L := by
          have hspec := SimpleGraph.Walk.take_spec p hvp
          have hsum := congrArg SimpleGraph.Walk.length hspec
          rw [SimpleGraph.Walk.length_append] at hsum
          have hdrop_pos : 0 < (p.dropUntil v hvp).length := by
            cases hd : p.dropUntil v hvp with
            | nil => exact absurd rfl hvb
            | cons _ _ => simp
          dsimp only [p₁]; omega
        exact ih p₁.length hp₁_lt a v p₁ hp₁_path rfl ha hvc hva.symm
      · push Not at hint
        let hle := delEdges_le H c.toSubgraph.edgeSet
        refine ⟨a, b, p.map (homLe hle), hp.map (homLe_injective hle), ha, hb, hab, ?_, ?_⟩
        · intro e he
          have he₀ : e ∈ p.edges := (mem_edges_map_homLe hle p e).mp he
          have hadj : e ∈ (delEdges H c.toSubgraph.edgeSet).edgeSet :=
            SimpleGraph.Walk.edges_subset_edgeSet p he₀
          rw [delEdges_edgeSet] at hadj
          exact hadj.2
        · intro v hv hvc
          have hv₀ : v ∈ p.support := (mem_support_map_homLe hle p v).mp hv
          by_contra hne
          push Not at hne
          exact hne.2 (hint v hv₀ hvc hne.1)
  rcases hex_ear with ⟨x', y', r, hr_path, hx', hy', hx'y', hr_disj, hr_int⟩
  -- Rotate cycle `c` to start at `x'`, then split `c_rot` at `y'` into arc `arc₁ : x' → y'`!
  let c_rot := c.rotate x' hx'
  have hc_rot : c_rot.IsCycle := hc.rotate hx'
  have hy'_rot : y' ∈ c_rot.support := by
    rw [SimpleGraph.Walk.mem_support_rotate_iff]; exact hy'
  let arc₁ := c_rot.takeUntil y' hy'_rot
  have harc₁_path : arc₁.IsPath := hc_rot.isPath_takeUntil hy'_rot
  -- `arc₁` has length ≥ 1 (since `x' ≠ y'`) and `arc₁.edges ⊆ c.edges`, and `arc₁.length < c_rot.length`!
  have harc₁_nn : ¬arc₁.Nil := fun hn => hx'y' (SimpleGraph.Walk.Nil.eq hn)
  -- Glue `arc₁` and `r.reverse` to get a simple cycle `c₂ : H.Walk x' x'`!
  let c₂ : H.Walk x' x' := arc₁.append r.reverse
  have hc₂_cyc : c₂.IsCycle := by
    -- Build `c₂.IsCycle` via `cons_isCycle_iff` on `arc₁`!
    cases harc_eq : arc₁ with
    | nil => exact absurd (by simp [harc_eq]) harc₁_nn
    | @cons _ z _ hxz arc_tl =>
      have htail_path : (arc_tl.append r.reverse).IsPath := by
        rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_append]
        have hnd1 : arc_tl.support.Nodup := by
          rw [harc_eq] at harc₁_path
          exact (List.nodup_cons.mp harc₁_path.support_nodup).2
        have hnd2 : r.reverse.support.tail.Nodup :=
          hr_path.reverse.support_nodup.tail
        rw [List.nodup_append]
        refine ⟨hnd1, hnd2, ?_⟩
        intro v hv1 v' hv2 heq
        subst heq
        -- `v ∈ arc_tl.support ⊆ c.support`, and `v ∈ r.reverse.support.tail` implies `v ≠ y'` and `v ∈ r.support`!
        have hvc : v ∈ c.support := by
          have h1 : v ∈ arc₁.support := by rw [harc_eq]; exact List.mem_cons_of_mem x' hv1
          have h2 : v ∈ c_rot.support := SimpleGraph.Walk.support_takeUntil_subset_support _ _ h1
          rwa [SimpleGraph.Walk.mem_support_rotate_iff] at h2
        have hvr : v ∈ r.support := by
          have h1 : v ∈ r.reverse.support := List.mem_of_mem_tail hv2
          simpa using h1
        have hvy' : v ≠ y' := by
          intro h
          have hnd_r := hr_path.reverse.support_nodup
          have hhead : r.reverse.support = y' :: r.reverse.support.tail := by
            cases r.reverse with
            | nil => simp
            | cons _ _ => simp
          rw [hhead, List.nodup_cons] at hnd_r
          exact hnd_r.1 (h ▸ hv2)
        have hvx' : v ≠ x' := by
          rw [harc_eq] at harc₁_path
          have hnd := harc₁_path.support_nodup
          simp only [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
          intro h; exact hnd.1 (h ▸ hv1)
        rcases hr_int v hvr hvc with h | h
        · exact hvx' h
        · exact hvy' h
      have hc2_eq : c₂ = SimpleGraph.Walk.cons hxz (arc_tl.append r.reverse) := by
        dsimp only [c₂]; rw [harc_eq]; rfl
      rw [hc2_eq, SimpleGraph.Walk.cons_isCycle_iff]
      refine ⟨htail_path, ?_⟩
      rw [SimpleGraph.Walk.edges_append, List.mem_append]
      rintro (h1 | h2)
      · rw [harc_eq] at harc₁_path
        have hnd := harc₁_path.isTrail.edges_nodup
        simp only [SimpleGraph.Walk.edges_cons, List.nodup_cons] at hnd
        exact hnd.1 h1
      · have hmem_r : s(x', z) ∈ r.edges := by simpa using h2
        have hmem_c : s(x', z) ∈ c.toSubgraph.edgeSet := by
          rw [SimpleGraph.Walk.mem_edges_toSubgraph]
          have h1 : s(x', z) ∈ arc₁.edges := by rw [harc_eq]; simp
          have h2 : s(x', z) ∈ c_rot.edges := by
            have hspec := SimpleGraph.Walk.take_spec c_rot hy'_rot
            rw [← hspec, SimpleGraph.Walk.edges_append, List.mem_append]
            exact Or.inl h1
          exact (c.rotate_edges x' hx').mem_iff.mp h2
        exact hr_disj _ hmem_r hmem_c
  -- `c` and `c₂` share the first edge of `arc₁`!
  have hshare : ∃ e : Sym2 V, e ∈ c.edges ∧ e ∈ c₂.edges := by
    cases harc_eq : arc₁ with
    | nil => exact absurd (by simp [harc_eq]) harc₁_nn
    | @cons _ z _ hxz arc_tl =>
      refine ⟨s(x', z), ?_, ?_⟩
      · have h1 : s(x', z) ∈ arc₁.edges := by rw [harc_eq]; simp
        have h2 : s(x', z) ∈ c_rot.edges := by
          have hspec := SimpleGraph.Walk.take_spec c_rot hy'_rot
          rw [← hspec, SimpleGraph.Walk.edges_append, List.mem_append]
          exact Or.inl h1
        exact (c.rotate_edges x' hx').mem_iff.mp h2
      · simp [c₂, harc_eq]
  -- By cactus property, `c.toSubgraph.edgeSet = c₂.toSubgraph.edgeSet`, contradicting `r.edges` disjoint from `c`!
  have heq := hcac c c₂ hc hc₂_cyc hshare
  cases hr_eq : r with
  | nil => exact absurd rfl hx'y'
  | @cons _ z _ hxz r' =>
    have hmem_r : s(x', z) ∈ r.edges := by rw [hr_eq]; simp
    have hmem_c2 : s(x', z) ∈ c₂.toSubgraph.edgeSet := by
      rw [SimpleGraph.Walk.mem_edges_toSubgraph, SimpleGraph.Walk.edges_append, List.mem_append]
      right
      simpa using hmem_r
    rw [← heq] at hmem_c2
    exact hr_disj _ hmem_r hmem_c2

/-- Helper: in a cactus `H`, every cycle `c` is chordless! -/
private lemma cycle_chordless_of_isCactus {V : Type*} [DecidableEq V]
    {H : SimpleGraph V} (hcac : IsCactus H) {u₀ : V} (c : H.Walk u₀ u₀) (hc : c.IsCycle)
    {x y : V} (hx : x ∈ c.support) (hy : y ∈ c.support) (hadj : H.Adj x y) :
    s(x, y) ∈ c.toSubgraph.edgeSet := by
  by_contra hnot
  have hreach : (delEdges H c.toSubgraph.edgeSet).Reachable x y :=
    ⟨SimpleGraph.Walk.cons ⟨hadj, hnot⟩ .nil⟩
  exact not_reachable_delEdges_cycle_of_isCactus hcac c hc hx hy hadj.ne hreach

/-- **Theorem 4 (`isDeg2Reducible_of_triangleFreeCactus`):**
Every finite triangle-free cactus `F : SimpleGraph V` is `IsDeg2Reducible`! -/
theorem isDeg2Reducible_of_triangleFreeCactus {V : Type*} [Fintype V] [DecidableEq V]
    (F : SimpleGraph V) (hcac : IsCactus F) (htf : IsTriangleFree F) :
    IsDeg2Reducible F := by
  classical
  intro S hS_edge
  -- Work in the induced subgraph H := F restricted to S (still a triangle-free cactus on V!)
  let H : SimpleGraph V :=
    { Adj := fun u v => u ∈ S ∧ v ∈ S ∧ F.Adj u v
      symm := ⟨fun _ _ ⟨hu, hv, h⟩ => ⟨hv, hu, h.symm⟩⟩
      loopless := ⟨fun _ ⟨_, _, h⟩ => F.loopless.irrefl _ h⟩ }
  have hH_le : H ≤ F := fun _ _ h => h.2.2
  have hH_cac : IsCactus H := by
    intro u₁ u₂ c₁ c₂ hc₁ hc₂ ⟨e, he1, he2⟩
    have hmap := hcac (c₁.map (homLe hH_le)) (c₂.map (homLe hH_le))
      (hc₁.map (homLe_injective hH_le)) (hc₂.map (homLe_injective hH_le))
      ⟨e, by rw [SimpleGraph.Walk.edges_map, List.mem_map]; refine ⟨e, he1, ?_⟩
             induction e using Sym2.ind with | _ a b => rfl,
          by rw [SimpleGraph.Walk.edges_map, List.mem_map]; refine ⟨e, he2, ?_⟩
             induction e using Sym2.ind with | _ a b => rfl⟩
    ext e'
    have h1 : e' ∈ c₁.toSubgraph.edgeSet ↔ e' ∈ (c₁.map (homLe hH_le)).toSubgraph.edgeSet := by
      rw [SimpleGraph.Walk.mem_edges_toSubgraph, SimpleGraph.Walk.mem_edges_toSubgraph,
        SimpleGraph.Walk.edges_map, List.mem_map]
      constructor
      · intro h; refine ⟨e', h, ?_⟩; induction e' using Sym2.ind with | _ a b => rfl
      · rintro ⟨e₀, he₀, rfl⟩
        have heq : Sym2.map (homLe hH_le) e₀ = e₀ := by
          induction e₀ using Sym2.ind with | _ a b => rfl
        rwa [heq]
    have h2 : e' ∈ c₂.toSubgraph.edgeSet ↔ e' ∈ (c₂.map (homLe hH_le)).toSubgraph.edgeSet := by
      rw [SimpleGraph.Walk.mem_edges_toSubgraph, SimpleGraph.Walk.mem_edges_toSubgraph,
        SimpleGraph.Walk.edges_map, List.mem_map]
      constructor
      · intro h; refine ⟨e', h, ?_⟩; induction e' using Sym2.ind with | _ a b => rfl
      · rintro ⟨e₀, he₀, rfl⟩
        have heq : Sym2.map (homLe hH_le) e₀ = e₀ := by
          induction e₀ using Sym2.ind with | _ a b => rfl
        rwa [heq]
    rw [h1, h2, hmap]
  -- Case 1: H has a leaf!
  by_cases hleaf : ∃ b ∈ S, ∃ a ∈ S, F.Adj b a ∧ ∀ z ∈ S, F.Adj b z → z = a
  · exact Or.inl hleaf
  -- Case 2: H has NO leaf -> every vertex with ≥ 1 H-neighbor has ≥ 2 distinct H-neighbors!
  right
  have hno_leaf : ∀ v : V, (∃ w : V, H.Adj v w) → ∃ a b : V, a ≠ b ∧ H.Adj v a ∧ H.Adj v b := by
    intro v ⟨w, hvw⟩
    by_contra hall
    push Not at hall
    apply hleaf
    refine ⟨v, hvw.1, w, hvw.2.1, hvw.2.2, ?_⟩
    intro z hz hF
    by_contra hzw
    exact hall z w hzw ⟨hvw.1, hz, hF⟩ hvw
  -- Therefore H contains at least one simple cycle!
  have hex_cyc : ∃ (u : V) (c : H.Walk u u), c.IsCycle := by
    rcases hS_edge with ⟨a, ha, b, hb, hab⟩
    obtain ⟨u, c, hc, _⟩ := exists_cycle_in_no_leaf_comp H (x := a) (w := b) ⟨ha, hb, hab⟩
      (fun v _ ⟨p⟩ => by
        cases p.reverse with
        | nil => exact hno_leaf a ⟨b, ha, hb, hab⟩
        | cons hadj _ => exact hno_leaf v ⟨_, hadj⟩)
    exact ⟨u, c, hc⟩
  -- For any cycle c and vertex x ∈ c.support, define R(c, x) = finset of vertices reachable from x in H \ E(c)!
  let Rcard : ∀ {u : V} (c : H.Walk u u), V → ℕ := fun c x =>
    (Finset.univ.filter (fun v : V => (delEdges H c.toSubgraph.edgeSet).Reachable x v)).card
  let Mset : Set ℕ := {k : ℕ | ∃ (u : V) (c : H.Walk u u) (x : V), c.IsCycle ∧ x ∈ c.support ∧ Rcard c x = k}
  have hM_ne : Mset.Nonempty := by
    rcases hex_cyc with ⟨u, c, hc⟩
    exact ⟨Rcard c u, u, c, u, hc, SimpleGraph.Walk.start_mem_support c, rfl⟩
  have hM_bdd : BddAbove Mset := by
    refine ⟨Fintype.card V, ?_⟩
    rintro k ⟨_, _, _, _, _, rfl⟩
    exact Finset.card_le_univ _
  rcases Nat.sSup_mem hM_ne hM_bdd with ⟨u₀, c, v_cut, hc, hv_cut, hmax⟩
  -- CLAIM: Every vertex x ∈ c.support with x ≠ v_cut has NO edge in H \ E(c)!
  have hdeg2_on_c : ∀ x ∈ c.support, x ≠ v_cut → ∀ w : V, H.Adj x w → s(x, w) ∈ c.toSubgraph.edgeSet := by
    intro x hx hxv w hxw
    by_contra hnot_c
    -- `w` is a neighbor of `x` in `H_del := delEdges H c.toSubgraph.edgeSet`!
    let H_del := delEdges H c.toSubgraph.edgeSet
    have hxw_del : H_del.Adj x w := ⟨hxw, hnot_c⟩
    -- Every vertex `v ≠ x` reachable from `x` in `H_del` is NOT in `c.support`, so ALL its H-edges lie in `H_del`!
    have hnot_in_c : ∀ v : V, v ≠ x → H_del.Reachable x v → v ∉ c.support := by
      intro v hvx hreach hvc
      exact not_reachable_delEdges_cycle_of_isCactus hH_cac c hc hx hvc hvx.symm hreach
    have hdeg2_del : ∀ v : V, v ≠ x → H_del.Reachable x v →
        ∃ a b : V, a ≠ b ∧ H_del.Adj v a ∧ H_del.Adj v b := by
      intro v hvx hreach
      have hv_not_c : v ∉ c.support := hnot_in_c v hvx hreach
      have hv_has_nb : ∃ z : V, H.Adj v z := by
        rcases hreach with ⟨p⟩
        cases p.reverse with
        | nil => exact absurd rfl hvx
        | cons hadj _ => exact ⟨_, hadj.1⟩
      obtain ⟨a, b, hab, hva, hvb⟩ := hno_leaf v hv_has_nb
      have ha_not : s(v, a) ∉ c.toSubgraph.edgeSet := by
        intro hmem
        rw [SimpleGraph.Walk.mem_edges_toSubgraph] at hmem
        exact hv_not_c (SimpleGraph.Walk.fst_mem_support_of_mem_edges c hmem)
      have hb_not : s(v, b) ∉ c.toSubgraph.edgeSet := by
        intro hmem
        rw [SimpleGraph.Walk.mem_edges_toSubgraph] at hmem
        exact hv_not_c (SimpleGraph.Walk.fst_mem_support_of_mem_edges c hmem)
      exact ⟨a, b, hab, ⟨hva, ha_not⟩, ⟨hvb, hb_not⟩⟩
    -- So `H_del` contains a simple cycle `c'` in the `x`-component of `H_del`!
    obtain ⟨u', c'_del, hc'_del, hc'_reach⟩ := exists_cycle_in_no_leaf_comp H_del hxw_del hdeg2_del
    let hle_del := delEdges_le H c.toSubgraph.edgeSet
    let c' : H.Walk u' u' := c'_del.map (homLe hle_del)
    have hc' : c'.IsCycle := hc'_del.map (homLe_injective hle_del)
    -- Pick a walk `p_x` in `H_del` from `x` to `u'`, and stop at its FIRST vertex `v_cut' ∈ c'.support`!
    obtain ⟨p_x⟩ := hc'_reach u' (SimpleGraph.Walk.start_mem_support c'_del)
    -- Find first vertex along `p_x` lying in `c'_del.support`:
    have hex_first : ∃ (v_cut' : V) (p₀ : H_del.Walk x v_cut'),
        v_cut' ∈ c'_del.support ∧ ∀ v ∈ p₀.support, v ∈ c'_del.support → v = v_cut' := by
      suffices ∀ (L : ℕ) (t : V) (p : H_del.Walk x t), p.length = L → t ∈ c'_del.support →
          ∃ (v_cut' : V) (p₀ : H_del.Walk x v_cut'),
            v_cut' ∈ c'_del.support ∧ ∀ v ∈ p₀.support, v ∈ c'_del.support → v = v_cut' from
        this p_x.length u' p_x rfl (SimpleGraph.Walk.start_mem_support c'_del)
      intro L
      induction L using Nat.strong_induction_on with
      | h L ih =>
        intro t p hlen ht
        by_cases hearly : ∃ v ∈ p.support, v ∈ c'_del.support ∧ v ≠ t
        · rcases hearly with ⟨v, hvp, hvc', hvt⟩
          let p₁ := p.takeUntil v hvp
          have hlt : p₁.length < L := by
            have hspec := SimpleGraph.Walk.take_spec p hvp
            have hsum := congrArg SimpleGraph.Walk.length hspec
            rw [SimpleGraph.Walk.length_append] at hsum
            have hdpos : 0 < (p.dropUntil v hvp).length := by
              cases hd : p.dropUntil v hvp with
              | nil => exact absurd rfl hvt
              | cons _ _ => simp
            dsimp only [p₁]; omega
          exact ih p₁.length hlt v p₁ rfl hvc'
        · push Not at hearly
          exact ⟨t, p, ht, fun v hvp hvc' => by by_contra hne; exact hne (hearly v hvp hvc')⟩
    rcases hex_first with ⟨v_cut', p₀, hv_cut'_del, hp₀_first⟩
    have hv_cut' : v_cut' ∈ c'.support :=
      (mem_support_map_homLe hle_del c'_del v_cut').mpr hv_cut'_del
    -- Show `R(c, v_cut) ∪ {x} ⊆ R(c', v_cut')`, with `x ∉ R(c, v_cut)` -> STRICTLY LARGER `Rcard`!
    let H_del' := delEdges H c'.toSubgraph.edgeSet
    have hp₀_avoid_c' : H_del'.Reachable v_cut' x := by
      -- Walk `p₀.reverse` avoids `c'.toSubgraph.edgeSet` (its only vertex in `c'` is `v_cut'`, and every edge of `c'` has BOTH endpoints in `c'`)!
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
        · have hnot_e : s(a₁, a₂) ∉ c'.toSubgraph.edgeSet := by
            intro hmem
            rw [SimpleGraph.Walk.mem_edges_toSubgraph] at hmem
            have he₀ : s(a₁, a₂) ∈ c'_del.edges := (mem_edges_map_homLe hle_del c'_del _).mp hmem
            exact ha1_ne ha1b (SimpleGraph.Walk.fst_mem_support_of_mem_edges c'_del he₀)
          exact SimpleGraph.Reachable.trans ⟨SimpleGraph.Walk.cons ⟨hadj.1, hnot_e⟩ .nil⟩ hreach_tl
    -- Every edge of `c` and every edge of `R(c, v_cut)` is disjoint from `c'.toSubgraph.edgeSet`!
    have hc_disj_c' : ∀ e ∈ c.toSubgraph.edgeSet, e ∉ c'.toSubgraph.edgeSet := by
      intro e he1 he2
      rw [SimpleGraph.Walk.mem_edges_toSubgraph] at he2
      have he₀ : e ∈ c'_del.edges := (mem_edges_map_homLe hle_del c'_del e).mp he2
      have hadj : e ∈ H_del.edgeSet := SimpleGraph.Walk.edges_subset_edgeSet c'_del he₀
      rw [delEdges_edgeSet] at hadj
      exact hadj.2 he1
    have hreach_x_vcut : H_del'.Reachable x v_cut := by
      let c_rot := c.rotate x hx
      have hv_rot : v_cut ∈ c_rot.support := by
        rw [SimpleGraph.Walk.mem_support_rotate_iff]; exact hv_cut
      let q := c_rot.takeUntil v_cut hv_rot
      have hq_edges : ∀ e ∈ q.edges, e ∈ c.toSubgraph.edgeSet := by
        intro e he
        rw [SimpleGraph.Walk.mem_edges_toSubgraph]
        have hspec := SimpleGraph.Walk.take_spec c_rot hv_rot
        have h1 : e ∈ c_rot.edges := by rw [← hspec, SimpleGraph.Walk.edges_append, List.mem_append]; exact Or.inl he
        exact (c.rotate_edges x hx).mem_iff.mp h1
      -- Lift q into H_del'
      suffices ∀ {a b : V} (r : H.Walk a b), (∀ e ∈ r.edges, e ∉ c'.toSubgraph.edgeSet) → H_del'.Reachable a b from
        this q (fun e he => hc_disj_c' e (hq_edges e he))
      intro a b r hr
      induction r with
      | nil => exact SimpleGraph.Reachable.refl _
      | @cons a₁ a₂ b hadj r' ih =>
        exact SimpleGraph.Reachable.trans
          ⟨SimpleGraph.Walk.cons ⟨hadj, hr _ (by simp)⟩ .nil⟩
          (ih (fun e he => hr e (List.mem_cons_of_mem _ he)))
    have hsub_R :
        Finset.univ.filter (fun v : V => H_del.Reachable v_cut v) ⊂
        Finset.univ.filter (fun v : V => H_del'.Reachable v_cut' v) := by
      rw [Finset.ssubset_iff_of_subset]
      · refine ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp₀_avoid_c'⟩, ?_⟩
        intro hx_in
        exact not_reachable_delEdges_cycle_of_isCactus hH_cac c hc hv_cut hx hxv.symm
          (Finset.mem_filter.mp hx_in).2
      · intro v hv
        have hreach_v : H_del.Reachable v_cut v := (Finset.mem_filter.mp hv).2
        -- Every vertex reachable from `v_cut` in `H_del` avoids `c'` (since `c'` lies in the `x`-component of `H_del`, disjoint from `v_cut`-component!)
        have hreach_v' : H_del'.Reachable v_cut v := by
          rcases hreach_v with ⟨q⟩
          suffices ∀ {a b : V} (r : H_del.Walk a b), H_del.Reachable v_cut a → H_del'.Reachable a b from
            this q (SimpleGraph.Reachable.refl _)
          intro a b r ha
          induction r with
          | nil => exact SimpleGraph.Reachable.refl _
          | @cons a₁ a₂ b hadj r' ih =>
            have hnot_e : s(a₁, a₂) ∉ c'.toSubgraph.edgeSet := by
              intro hmem
              rw [SimpleGraph.Walk.mem_edges_toSubgraph] at hmem
              have he₀ : s(a₁, a₂) ∈ c'_del.edges := (mem_edges_map_homLe hle_del c'_del _).mp hmem
              have ha1_in_c' : a₁ ∈ c'_del.support :=
                SimpleGraph.Walk.fst_mem_support_of_mem_edges c'_del he₀
              have hreach_xa1 : H_del.Reachable x a₁ := hc'_reach a₁ ha1_in_c'
              exact not_reachable_delEdges_cycle_of_isCactus hH_cac c hc hx hv_cut hxv
                (hreach_xa1.trans ha.symm)
            exact SimpleGraph.Reachable.trans
              ⟨SimpleGraph.Walk.cons ⟨hadj.1, hnot_e⟩ .nil⟩
              (ih (ha.trans ⟨SimpleGraph.Walk.cons hadj .nil⟩))
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          hp₀_avoid_c'.trans (hreach_x_vcut.trans hreach_v')⟩
    have hgt : Rcard c v_cut < Rcard c' v_cut' := Finset.card_lt_card hsub_R
    have hmem' : Rcard c' v_cut' ∈ Mset := ⟨u', c', v_cut', hc', hv_cut', rfl⟩
    have hle' := le_csSup hM_bdd hmem'
    omega
  -- Now rotate `c` to start at `v_cut`: `c_rot` has length `L ≥ 4` (since `F` is triangle-free!)
  let c_rot := c.rotate v_cut hv_cut
  have hc_rot : c_rot.IsCycle := hc.rotate hv_cut
  have hc_len4 : 4 ≤ c_rot.length := by
    have h3 : 3 ≤ c_rot.length := hc_rot.three_le_length
    by_contra hlt4
    have hlen3 : c_rot.length = 3 := by omega
    have h01 : H.Adj (c_rot.getVert 0) (c_rot.getVert 1) := c_rot.adj_getVert_succ (by omega)
    have h12 : H.Adj (c_rot.getVert 1) (c_rot.getVert 2) := c_rot.adj_getVert_succ (by omega)
    have h23 : H.Adj (c_rot.getVert 2) (c_rot.getVert 3) := c_rot.adj_getVert_succ (by omega)
    have h30 : c_rot.getVert 3 = c_rot.getVert 0 := by
      rw [← hlen3, SimpleGraph.Walk.getVert_length, SimpleGraph.Walk.getVert_zero]
    rw [h30] at h23
    exact htf _ _ _ h01.2.2 h12.2.2 h23.2.2
  -- Pick `u := c_rot.getVert 0`, `x₁ := c_rot.getVert 1`, `x₂ := c_rot.getVert 2`, `w := c_rot.getVert 3`!
  let u := c_rot.getVert 0
  let x₁ := c_rot.getVert 1
  let x₂ := c_rot.getVert 2
  let w := c_rot.getVert 3
  have hu_eq : u = v_cut := SimpleGraph.Walk.getVert_zero c_rot
  have h1u : H.Adj x₁ u := (c_rot.adj_getVert_succ (by omega : 0 < c_rot.length)).symm
  have h12 : H.Adj x₁ x₂ := c_rot.adj_getVert_succ (by omega : 1 < c_rot.length)
  have h2w : H.Adj x₂ w := c_rot.adj_getVert_succ (by omega : 2 < c_rot.length)
  -- Distinctness of `u, x₁, x₂, w` from `c_rot.support_nodup` (`c_rot.support.tail.Nodup` + `0 < 1 < 2 < 3 < length`)!
  have hgv_inj : ∀ i j : ℕ, i < c_rot.length → j < c_rot.length →
      c_rot.getVert i = c_rot.getVert j → i = j := by
    intro i j hi hj heq
    have hnd : c_rot.support.dropLast.Nodup := by
      have htail : c_rot.support.tail.Nodup := hc_rot.support_nodup
      -- `c_rot` is a cycle from `v_cut` to `v_cut`, so `c_rot.support` has `v_cut` at 0 and at length,
      -- and indices `0..length-1` map injectively!
      cases hc_eq : c_rot with
      | nil => exact absurd hc_eq hc_rot.ne_nil
      | @cons _ b _ hvb q =>
        have hsupp_q : q.support.Nodup := by
          rw [hc_eq, SimpleGraph.Walk.support_cons, List.tail_cons] at htail
          exact htail
        have hsupp_eq : (SimpleGraph.Walk.cons hvb q).support.dropLast =
            v_cut :: q.support.dropLast := by
          rw [SimpleGraph.Walk.support_cons, List.dropLast_cons_of_ne_nil (SimpleGraph.Walk.support_ne_nil q)]
        rw [hsupp_eq, List.nodup_cons]
        refine ⟨?_, hsupp_q.sublist (List.dropLast_sublist _)⟩
        intro hv_in
        -- `v_cut` is the LAST element of `q.support`, so it cannot appear in `q.support.dropLast` since `q.support.Nodup`!
        have hlast : q.support.getLast (SimpleGraph.Walk.support_ne_nil q) = v_cut :=
          SimpleGraph.Walk.getLast_support q
        have hsplit : q.support = q.support.dropLast ++ [v_cut] := by
          have h := (List.dropLast_append_getLast (SimpleGraph.Walk.support_ne_nil q)).symm
          rwa [hlast] at h
        rw [hsplit, List.nodup_append] at hsupp_q
        exact hsupp_q.2.2 v_cut hv_in v_cut (List.mem_singleton.mpr rfl) rfl
    have hlen_dl : c_rot.support.dropLast.length = c_rot.length := by
      rw [List.length_dropLast, c_rot.length_support]; omega
    have hi' : i < c_rot.support.dropLast.length := by omega
    have hj' : j < c_rot.support.dropLast.length := by omega
    have hgi : c_rot.support.dropLast[i]'hi' = c_rot.getVert i := by
      rw [List.getElem_dropLast, SimpleGraph.Walk.getVert_eq_support_getElem c_rot (by omega)]
    have hgj : c_rot.support.dropLast[j]'hj' = c_rot.getVert j := by
      rw [List.getElem_dropLast, SimpleGraph.Walk.getVert_eq_support_getElem c_rot (by omega)]
    exact (List.Nodup.getElem_inj_iff hnd).mp (by rw [hgi, hgj]; exact heq)
  have hx1_ne_v : x₁ ≠ v_cut := fun h => by have := hgv_inj 1 0 (by omega) (by omega) (h.trans hu_eq.symm); omega
  have hx2_ne_v : x₂ ≠ v_cut := fun h => by have := hgv_inj 2 0 (by omega) (by omega) (h.trans hu_eq.symm); omega
  have hux₂ : u ≠ x₂ := fun h => by have := hgv_inj 0 2 (by omega) (by omega) h; omega
  have hwx₁ : w ≠ x₁ := fun h => by have := hgv_inj 3 1 (by omega) (by omega) h; omega
  have huw : u ≠ w := fun h => by have := hgv_inj 0 3 (by omega) (by omega) h; omega
  -- Helper: any edge of `c_rot` incident to `c_rot.getVert k` (`1 ≤ k ≤ 2`) connects it to `k - 1` or `k + 1`!
  have hc_nb : ∀ (k : ℕ), 1 ≤ k → k + 1 < c_rot.length → ∀ z : V,
      s(c_rot.getVert k, z) ∈ c.toSubgraph.edgeSet →
      z = c_rot.getVert (k - 1) ∨ z = c_rot.getVert (k + 1) := by
    intro k hk1 hk2 z hmem
    rw [SimpleGraph.Walk.mem_edges_toSubgraph, ← (c.rotate_edges v_cut hv_cut).mem_iff] at hmem
    change s(c_rot.getVert k, z) ∈ c_rot.edges at hmem
    rw [List.mem_iff_getElem] at hmem
    rcases hmem with ⟨idx, hidx, heq⟩
    have hlen_e : c_rot.edges.length = c_rot.length := SimpleGraph.Walk.length_edges c_rot
    have hidx' : idx < c_rot.length := by omega
    rw [getElem_edges_eq_mk c_rot idx hidx, Sym2.eq_iff] at heq
    rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hidx_k : idx = k := hgv_inj idx k hidx' (by omega) h1
      subst hidx_k; exact Or.inr h2.symm
    · by_cases hlast : idx + 1 = c_rot.length
      · have h0 : c_rot.getVert (idx + 1) = c_rot.getVert 0 := by
          rw [hlast, SimpleGraph.Walk.getVert_length, SimpleGraph.Walk.getVert_zero]
        rw [h0] at h2
        have := hgv_inj 0 k (by omega) (by omega) h2; omega
      · have hidx_k : idx + 1 = k := hgv_inj (idx + 1) k (by omega) (by omega) h2
        have hidx_eq : idx = k - 1 := by omega
        subst hidx_eq; exact Or.inl h1.symm
  have hx1_in_c : x₁ ∈ c.support := by
    rw [← SimpleGraph.Walk.mem_support_rotate_iff (h := hv_cut)]
    exact SimpleGraph.Walk.getVert_mem_support c_rot 1
  have hx2_in_c : x₂ ∈ c.support := by
    rw [← SimpleGraph.Walk.mem_support_rotate_iff (h := hv_cut)]
    exact SimpleGraph.Walk.getVert_mem_support c_rot 2
  refine ⟨x₁, h12.1, x₂, h12.2.1, u, h1u.2.1, w, h2w.2.1,
    h12.2.2, h1u.2.2, h2w.2.2, hux₂, hwx₁, huw, ?_, ?_⟩
  · intro z hz h1z
    have hm := hdeg2_on_c x₁ hx1_in_c hx1_ne_v z ⟨h12.1, hz, h1z⟩
    rcases hc_nb 1 le_rfl (by omega) z hm with h | h
    · exact Or.inr h
    · exact Or.inl h
  · intro z hz h2z
    have hm := hdeg2_on_c x₂ hx2_in_c hx2_ne_v z ⟨h12.2.1, hz, h2z⟩
    exact hc_nb 2 (by omega) (by omega) z hm

/-- **Theorem 5 (`clean_gallai_of_triangleFreeCactus_GE`):**
Parameterized ONLY by the independent-set base case `hIndep`, EVERY graph `G` whose even-degree
subgraph `evenSubgraph G` is a triangle-free cactus admits a clean path decomposition of size
`≤ Fintype.card V / 2`! -/
theorem clean_gallai_of_triangleFreeCactus_GE {V : Type*} [Fintype V] [DecidableEq V]
    (hIndep : ∀ (H : SimpleGraph V) [DecidableRel H.Adj],
      IsEvenIndepSet H → ∃ L : List (PathPiece H), IsCleanDecomp H L ∧ L.length ≤ Fintype.card V / 2)
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hcac : IsCactus (evenSubgraph G)) (htf : IsTriangleFree (evenSubgraph G)) :
    ∃ L : List (PathPiece G), IsCleanDecomp G L ∧ L.length ≤ Fintype.card V / 2 :=
  clean_gallai_of_reducible_GE hIndep G
    (isDeg2Reducible_of_triangleFreeCactus (evenSubgraph G) hcac htf)

end Erdos583.C1OrderedEvenMatching
