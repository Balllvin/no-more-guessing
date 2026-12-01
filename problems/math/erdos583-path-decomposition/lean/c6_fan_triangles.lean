import C1TriFreeUncond
import C6LovaszExtremal

/-!
# Erdős Problem 583 — ALL-`Δ` Triangle-Block, Diamond-Reducible, Even `g ≤ 4`, and Odd 2-Triangle Theorems (Coworker 6)

Works for **ARBITRARY maximum degree `Δ`** (both `H1` (`Δ ≤ 5`) and `H2` (`Δ ≥ 6`)!),
zero `sorry`, zero warnings, strictly `[propext, Classical.choice, Quot.sound]`:

1. **Universal Disconnected `g = 2` Endpoint-Choice (`clean_two_even_choose_two`):**
   For ANY finite simple graph `H` (connected or disconnected!) on even `n` with exactly two
   even-degree vertices `z ≠ d`, produces a clean path decomposition with `endCount z = 2`,
   `endCount d = 0`, `L.length = n / 2` (when `0 < H.degree z`) or `endCount z = endCount d = 0`,
   `L.length + 1 = n / 2` (when `H.degree z = 0`).
2. **ALL-`Δ` Inductive Triangle-Rich Reductions (Arbitrarily Many Triangles in `G[V_E]`!):**
   - `clean_absorb_diamond_in_even`: deletes `M = [(b, a), (d, c)]` on ANY `K_4 - e` diamond in
     `G[V_E]` (where `b, d` have no even neighbors outside `{a, b, c, d}` and `¬G.Adj d a`) with
     **ZERO new paths** (`L.length = L'.length`)!
   - `IsDiamondDeg2Reducible` & `uncond_clean_gallai_of_diamondDeg2Reducible_GE` &
     `uncond_erdos_583_of_diamondDeg2Reducible_GE`: generalizes `C1OrderedEvenMatching.IsDeg2Reducible`
     with the diamond reduction rule — unconditionally proves clean Gallai (`≤ ⌊n/2⌋` paths!)
     for ALL graphs whose `G[V_E]` is reducible by leaves, adjacent deg-2 pairs, AND `K_4 - e`
     diamonds (ALL `Δ`, even disconnected)!
   - `clean_absorb_pendant_triangle`: lifts ANY clean decomposition of `G - {a, b}` (`n - 2`
     vertices) across a pendant triangle `(a, b, c)` (`deg a = deg b = 2`, `4 ≤ deg c` even)
     with `L.length = L₀.length + 1` (preserving `≤ n / 2`, ALL `Δ`)!
3. **ALL-`Δ` Even-Order `g ≤ 4` Classification:**
   - `clean_even_g_le_four_ne_K4` & `erdos_583_even_g_le_four_ne_K4`: EVERY connected even-order
     graph `G` with `(evenVerts G).card ≤ 4` and `G[V_E] ≠ K_4` (including `K_3 ⊔ K_1`, `K_3 + e`,
     `K_4 - e`, `C_4`, and all forests!) admits a clean pure path decomposition of size `≤ n / 2`!
   - `clean_even_g_four_K4_of_non_full_odd_nb`: also closes `G[V_E] = K_4` whenever some odd
     neighbor of `K_4` has `≤ 2` neighbors in `K_4`.
   - `erdos_583_even_g_le_four_card_six`: 100% unconditional for ALL connected 6-vertex graphs
     with `g ≤ 4` (ZERO `K_4` exception!).
4. **ALL-`Δ` Odd-Order 2-Vertex Triangle-Hitting Theorem:**
   - `clean_odd_by_even_path_reducible`: generalizes `clean_odd_by_even_path` from `IsEvenForest`
     to ALL `IsDiamondDeg2Reducible`!
   - `clean_odd_of_two_vertex_triFreeCactus_GE` & `erdos_583_odd_of_two_vertex_triFreeCactus_GE`:
     EVERY connected odd-order graph `G` (ALL `Δ`) whose `evenSubgraph G` becomes a triangle-free
     cactus after removing two even vertices `u ≠ v` (covers up to TWO triangles + arbitrary
     triangle-free cactus, bowties, `K_4` + cactus, wheels `W_k` + cactus, etc.!) admits a clean
     pure path decomposition of size `≤ (n + 1) / 2`!
-/

set_option linter.style.moduleDocstring false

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

namespace Erdos583.C6FanTriangles

/-- Helper: any vertex with an incident edge has degree ≥ 1. -/
private lemma deg_pos_of_adj' {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {u v : V} (h : G.Adj u v) : 1 ≤ G.degree u := by
  rw [← G.card_neighborFinset_eq_degree]
  exact Finset.card_pos.mpr ⟨v, (SimpleGraph.mem_neighborFinset G u v).mpr h⟩

/-- Helper: build `IsEvenLeaf G b a` from `∀ z, G.Adj b z → Even (G.degree z) → z = a`. -/
private lemma isEvenLeaf_of_uniq_even {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {b a : V}
    (hab : G.Adj a b) (ha : Even (G.degree a)) (hb : Even (G.degree b))
    (huniq : ∀ z : V, G.Adj b z → Even (G.degree z) → z = a) :
    IsEvenLeaf G b a :=
  ⟨hab, ha, hb, fun w hbw hwa =>
    (Nat.not_even_iff_odd).mp (fun hw_ev => hwa (huniq w hbw hw_ev))⟩

/-! ## 1. Universal Disconnected `g = 2` Endpoint-Choice (`clean_two_even_choose_two`) -/

/-- Helper: split a simple path `P : PathPiece G` at an internal vertex `z` into two edge-disjoint
`PathPiece G`s covering `P.edgeSet`, increasing `endCount` by 2 at `z` and preserving all others! -/
lemma split_pathPiece_at_internal {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (P : PathPiece G) {z : V} (hz : z ∈ P.walk.support) (hz1 : z ≠ P.fst) (hz2 : z ≠ P.snd) :
    ∃ (P₁ P₂ : PathPiece G),
      Disjoint P₁.walk.toSubgraph.edgeSet P₂.walk.toSubgraph.edgeSet ∧
      P₁.walk.toSubgraph.edgeSet ∪ P₂.walk.toSubgraph.edgeSet = P.walk.toSubgraph.edgeSet ∧
      ∀ v : V, endCount [P₁, P₂] v = endCount [P] v + (if v = z then 2 else 0) := by
  let pL := P.walk.takeUntil z hz
  let pR := P.walk.dropUntil z hz
  have hspec : pL.append pR = P.walk := Walk.take_spec P.walk hz
  have happ : (pL.append pR).IsPath := hspec ▸ P.isPath
  have hpL : pL.IsPath := happ.of_append_left
  have hpR : pR.IsPath := happ.of_append_right
  let P₁ : PathPiece G := ⟨P.fst, z, pL, hpL, hz1.symm⟩
  let P₂ : PathPiece G := ⟨z, P.snd, pR, hpR, hz2⟩
  refine ⟨P₁, P₂, ?_, ?_, ?_⟩
  · have hnd := happ.isTrail.edges_nodup
    rw [Walk.edges_append, List.nodup_append] at hnd
    rw [Set.disjoint_left]
    intro e h1 h2
    exact hnd.2.2 e ((Walk.mem_edges_toSubgraph pL).mp h1)
      e ((Walk.mem_edges_toSubgraph pR).mp h2) rfl
  · rw [← hspec]
    ext e
    simp only [P₁, P₂, Set.mem_union, Walk.mem_edges_toSubgraph, Walk.edges_append, List.mem_append]
  · intro v
    simp only [endCount_cons, endCount_nil, P₁, P₂]
    by_cases hvz : v = z
    · subst hvz
      simp [hz1, hz2]
    · by_cases hv1 : v = P.fst <;> by_cases hv2 : v = P.snd <;>
        simp [hvz, hv1, hv2, P.ne_ends, P.ne_ends.symm, hz1.symm, hz2.symm]

/-- Helper: replace one path `L[i]` in a `PathPiece` list by two edge-disjoint paths covering its
edgeSet, increasing `L.length` by 1 and tracking `endCount`s! -/
lemma split_list_at_internal {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {L : List (PathPiece G)} (hL : IsPathListDecomp G L)
    {P : PathPiece G} (hP : P ∈ L) {z : V}
    (hz : z ∈ P.walk.support) (hz1 : z ≠ P.fst) (hz2 : z ≠ P.snd) :
    ∃ L' : List (PathPiece G),
      IsPathListDecomp G L' ∧
      L'.length = L.length + 1 ∧
      ∀ v : V, endCount L' v = endCount L v + (if v = z then 2 else 0) := by
  have hsplit_pd : ∀ (M : List (PathPiece G)), PairwiseEdgeDisj M → P ∈ M →
      ∃ M' : List (PathPiece G),
        PairwiseEdgeDisj M' ∧
        edgeUnion M' = edgeUnion M ∧
        M'.length = M.length + 1 ∧
        ∀ v : V, endCount M' v = endCount M v + (if v = z then 2 else 0) := by
    intro M hM hPM
    induction M with
    | nil => simp at hPM
    | cons A B ihB =>
      rw [PairwiseEdgeDisj, List.pairwise_cons] at hM
      rw [List.mem_cons] at hPM
      rcases hPM with rfl | hPB
      · obtain ⟨P₁, P₂, h12, hcov, hec⟩ := split_pathPiece_at_internal P hz hz1 hz2
        refine ⟨P₁ :: P₂ :: B, ?_, ?_, by simp, ?_⟩
        · rw [PairwiseEdgeDisj, List.pairwise_cons]
          refine ⟨?_, List.pairwise_cons.mpr ⟨?_, hM.2⟩⟩
          · intro R hR
            rw [List.mem_cons] at hR
            rcases hR with rfl | hRB
            · exact h12
            · exact (hM.1 R hRB).mono_left (hcov ▸ Set.subset_union_left)
          · intro R hRB
            exact (hM.1 R hRB).mono_left (hcov ▸ Set.subset_union_right)
        · rw [edgeUnion_cons, edgeUnion_cons, ← Set.union_assoc, hcov, ← edgeUnion_cons]
        · intro v
          have hv := hec v
          simp only [endCount_cons, endCount_nil] at hv ⊢
          omega
      · obtain ⟨B', hB'_pd, hB'_u, hB'_len, hB'_ec⟩ := ihB hM.2 hPB
        refine ⟨A :: B', ?_, ?_, by simp [hB'_len], ?_⟩
        · rw [PairwiseEdgeDisj, List.pairwise_cons]
          refine ⟨?_, hB'_pd⟩
          intro R hR
          rw [Set.disjoint_left]
          intro e heA heR
          have heB : e ∈ edgeUnion B := hB'_u ▸ Set.mem_iUnion₂.mpr ⟨R, hR, heR⟩
          rcases Set.mem_iUnion₂.mp heB with ⟨S, hSB, heS⟩
          exact Set.disjoint_left.mp (hM.1 S hSB) heA heS
        · rw [edgeUnion_cons, edgeUnion_cons, hB'_u]
        · intro v
          simp only [endCount_cons, hB'_ec v]; omega
  obtain ⟨L', hL'_pd, hL'_u, hL'_len, hL'_ec⟩ := hsplit_pd L hL.1 hP
  exact ⟨L', ⟨hL'_pd, hL'_u.trans hL.2⟩, hL'_len, hL'_ec⟩

/-- Combine path decompositions of two disconnected complementary vertex sets `S` and `Sᶜ`
(where no edge of `G` crosses between `S` and `Sᶜ`)! -/
lemma combine_disconnected_decomp {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (S : Set V)
    (hcut : ∀ u v : V, G.Adj u v → (u ∈ S ↔ v ∈ S))
    {L₁ : List (PathPiece (G.induce S))} (hL₁ : IsPathListDecomp (G.induce S) L₁)
    {L₂ : List (PathPiece (G.induce (Sᶜ)))} (hL₂ : IsPathListDecomp (G.induce (Sᶜ)) L₂) :
    ∃ L : List (PathPiece G),
      IsPathListDecomp G L ∧
      L.length = L₁.length + L₂.length ∧
      (∀ (x : S), endCount L x.val = endCount L₁ x) ∧
      (∀ (x : (Sᶜ : Set V)), endCount L x.val = endCount L₂ x) := by
  let emb₁ : (G.induce S) →g G := Embedding.induce S |>.toHom
  let emb₂ : (G.induce (Sᶜ)) →g G := Embedding.induce (Sᶜ) |>.toHom
  have hinj₁ : Function.Injective emb₁ := Subtype.val_injective
  have hinj₂ : Function.Injective emb₂ := Subtype.val_injective
  let M₁ : List (PathPiece G) := L₁.map (PathPiece.map emb₁ hinj₁)
  let M₂ : List (PathPiece G) := L₂.map (PathPiece.map emb₂ hinj₂)
  have hM₁_pd : PairwiseEdgeDisj M₁ := hL₁.1.map emb₁ hinj₁
  have hM₂_pd : PairwiseEdgeDisj M₂ := hL₂.1.map emb₂ hinj₂
  have hM₁_u : edgeUnion M₁ = {e : Sym2 V | e ∈ G.edgeSet ∧ ∀ x ∈ e, x ∈ S} := by
    rw [edgeUnion_map, hL₁.2]
    ext e
    simp only [Set.mem_image, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨e₀, he₀, rfl⟩
      induction e₀ using Sym2.ind with
      | _ u v =>
        refine ⟨he₀, ?_⟩
        intro x hx
        simp only [Sym2.map_mk, Sym2.mem_iff] at hx
        rcases hx with rfl | rfl
        · exact u.property
        · exact v.property
    · rintro ⟨heG, hS⟩
      induction e using Sym2.ind with
      | _ u v =>
        have hu : u ∈ S := hS u (Sym2.mem_mk_left u v)
        have hv : v ∈ S := hS v (Sym2.mem_mk_right u v)
        exact ⟨s(⟨u, hu⟩, ⟨v, hv⟩), heG, rfl⟩
  have hM₂_u : edgeUnion M₂ = {e : Sym2 V | e ∈ G.edgeSet ∧ ∀ x ∈ e, x ∈ Sᶜ} := by
    rw [edgeUnion_map, hL₂.2]
    ext e
    simp only [Set.mem_image, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨e₀, he₀, rfl⟩
      induction e₀ using Sym2.ind with
      | _ u v =>
        refine ⟨he₀, ?_⟩
        intro x hx
        simp only [Sym2.map_mk, Sym2.mem_iff] at hx
        rcases hx with rfl | rfl
        · exact u.property
        · exact v.property
    · rintro ⟨heG, hSc⟩
      induction e using Sym2.ind with
      | _ u v =>
        have hu : u ∈ Sᶜ := hSc u (Sym2.mem_mk_left u v)
        have hv : v ∈ Sᶜ := hSc v (Sym2.mem_mk_right u v)
        exact ⟨s(⟨u, hu⟩, ⟨v, hv⟩), heG, rfl⟩
  have hdisj_12 : ∀ P₁ ∈ M₁, ∀ P₂ ∈ M₂,
      Disjoint P₁.walk.toSubgraph.edgeSet P₂.walk.toSubgraph.edgeSet := by
    intro P₁ hP₁ P₂ hP₂
    rw [Set.disjoint_left]
    intro e h1 h2
    have hm1 : e ∈ edgeUnion M₁ := Set.mem_iUnion₂.mpr ⟨P₁, hP₁, h1⟩
    have hm2 : e ∈ edgeUnion M₂ := Set.mem_iUnion₂.mpr ⟨P₂, hP₂, h2⟩
    rw [hM₁_u] at hm1; rw [hM₂_u] at hm2
    induction e using Sym2.ind with
    | _ u v => exact hm2.2 u (Sym2.mem_mk_left u v) (hm1.2 u (Sym2.mem_mk_left u v))
  have hM_pd : PairwiseEdgeDisj (M₁ ++ M₂) := by
    rw [PairwiseEdgeDisj, List.pairwise_append]
    exact ⟨hM₁_pd, hM₂_pd, hdisj_12⟩
  have hM_u : edgeUnion (M₁ ++ M₂) = G.edgeSet := by
    have happ : edgeUnion (M₁ ++ M₂) = edgeUnion M₁ ∪ edgeUnion M₂ := by
      ext e; simp only [edgeUnion, Set.mem_iUnion, List.mem_append, Set.mem_union, exists_prop]
      constructor
      · rintro ⟨P, hP | hP, he⟩
        · exact Or.inl ⟨P, hP, he⟩
        · exact Or.inr ⟨P, hP, he⟩
      · rintro (⟨P, hP, he⟩ | ⟨P, hP, he⟩)
        · exact ⟨P, Or.inl hP, he⟩
        · exact ⟨P, Or.inr hP, he⟩
    rw [happ, hM₁_u, hM₂_u]
    ext e
    simp only [Set.mem_union, Set.mem_ofPred_eq]
    constructor
    · rintro (h | h) <;> exact h.1
    · intro he
      induction e using Sym2.ind with
      | _ u v =>
        have huv : G.Adj u v := he
        by_cases hu : u ∈ S
        · left
          refine ⟨he, ?_⟩
          intro x hx
          rcases Sym2.mem_iff.mp hx with hxu | hxv
          · rw [hxu]; exact hu
          · rw [hxv]; exact (hcut u v huv).mp hu
        · right
          refine ⟨he, ?_⟩
          intro x hx
          rcases Sym2.mem_iff.mp hx with hxu | hxv
          · rw [hxu]; exact hu
          · rw [hxv]; intro hv; exact hu ((hcut u v huv).mpr hv)
  have hec_append : ∀ v : V, endCount (M₁ ++ M₂) v = endCount M₁ v + endCount M₂ v := by
    intro v; simp [endCount, List.countP_append]
  have hec_M₂_zero_on_S : ∀ x : S, endCount M₂ x.val = 0 := by
    intro x
    unfold endCount
    rw [List.countP_eq_zero]
    intro P hP
    rcases List.mem_map.mp hP with ⟨Q, _, rfl⟩
    intro hdec
    rw [decide_eq_true_iff] at hdec
    dsimp only [PathPiece.map] at hdec
    rcases hdec with h | h
    · change x.val = Q.fst.val at h; exact Q.fst.property (h ▸ x.property)
    · change x.val = Q.snd.val at h; exact Q.snd.property (h ▸ x.property)
  have hec_M₁_zero_on_Sc : ∀ x : (Sᶜ : Set V), endCount M₁ x.val = 0 := by
    intro x
    unfold endCount
    rw [List.countP_eq_zero]
    intro P hP
    rcases List.mem_map.mp hP with ⟨Q, _, rfl⟩
    intro hdec
    rw [decide_eq_true_iff] at hdec
    dsimp only [PathPiece.map] at hdec
    rcases hdec with h | h
    · change x.val = Q.fst.val at h; exact x.property (h ▸ Q.fst.property)
    · change x.val = Q.snd.val at h; exact x.property (h ▸ Q.snd.property)
  refine ⟨M₁ ++ M₂, ⟨hM_pd, hM_u⟩, by simp [M₁, M₂], ?_, ?_⟩
  · intro x
    rw [hec_append, hec_M₂_zero_on_S x, add_zero]
    exact endCount_map_apply emb₁ hinj₁ L₁ x
  · intro x
    rw [hec_append, hec_M₁_zero_on_Sc x, zero_add]
    exact endCount_map_apply emb₂ hinj₂ L₂ x

/-- Degree preservation on an isolated union of connected components `S`. -/
private lemma degree_induce_of_cut {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Set V) [DecidablePred (· ∈ S)]
    (hcut : ∀ u v : V, G.Adj u v → (u ∈ S ↔ v ∈ S))
    [DecidableRel (G.induce S).Adj] (x : S) :
    (G.induce S).degree x = G.degree x.val := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
  refine Finset.card_bij (fun (y : S) _ => y.val) ?_ ?_ ?_
  · intro y hy
    rw [SimpleGraph.mem_neighborFinset] at hy ⊢
    exact hy
  · intro y₁ _ y₂ _ h; exact Subtype.ext h
  · intro w hw
    rw [SimpleGraph.mem_neighborFinset] at hw
    have hwS : w ∈ S := (hcut x.val w hw).mp x.property
    exact ⟨⟨w, hwS⟩, (SimpleGraph.mem_neighborFinset _ _ _).mpr hw, rfl⟩

/-- Parity of cardinality for a graph with a unique even-degree vertex `z` (MUST be odd!). -/
private lemma odd_card_of_one_even {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (z : V)
    (hz : Even (G.degree z)) (hodd : ∀ v : V, v ≠ z → Odd (G.degree v)) :
    Odd (Fintype.card V) := by
  have hsum : Even (∑ v : V, G.degree v) := by
    rw [G.sum_degrees_eq_twice_card_edges]; exact ⟨G.edgeFinset.card, by ring⟩
  have hparity : (∑ v : V, G.degree v) % 2 = (Fintype.card V - 1) % 2 := by
    have hsplit := Finset.add_sum_erase Finset.univ (fun v : V => G.degree v) (Finset.mem_univ z)
    have hodd_sum : (∑ v ∈ Finset.univ.erase z, G.degree v) % 2 =
        (Finset.univ.erase z).card % 2 := by
      have hmod : ∀ s : Finset V, (∀ v ∈ s, Odd (G.degree v)) →
          (∑ v ∈ s, G.degree v) % 2 = s.card % 2 := by
        intro s
        induction s using Finset.induction_on with
        | empty => intro _; simp
        | @insert a s ha ih =>
          intro hall
          rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
          have ha_odd := hall a (Finset.mem_insert_self a s)
          have hs_mod := ih (fun v hv => hall v (Finset.mem_insert_of_mem hv))
          rcases ha_odd with ⟨k, hk⟩
          omega
      exact hmod (Finset.univ.erase z) (fun v hv => hodd v (Finset.mem_erase.mp hv).1)
    rw [Finset.card_erase_of_mem (Finset.mem_univ z), Finset.card_univ] at hodd_sum
    rcases hz with ⟨k, hk⟩
    omega
  have hpos : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨z⟩
  rcases hsum with ⟨m, hm⟩
  rw [Nat.odd_iff]
  omega

/-- Parity of cardinality for an all-odd graph (MUST be even!). -/
private lemma even_card_of_all_odd {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hodd : ∀ v : V, Odd (G.degree v)) :
    Even (Fintype.card V) := by
  have hsum : Even (∑ v : V, G.degree v) := by
    rw [G.sum_degrees_eq_twice_card_edges]; exact ⟨G.edgeFinset.card, by ring⟩
  have hmod : ∀ s : Finset V, (∀ v ∈ s, Odd (G.degree v)) →
      (∑ v ∈ s, G.degree v) % 2 = s.card % 2 := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro _; simp
    | @insert a s ha ih =>
      intro hall
      rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
      have ha_odd := hall a (Finset.mem_insert_self a s)
      have hs_mod := ih (fun v hv => hall v (Finset.mem_insert_of_mem hv))
      rcases ha_odd with ⟨k, hk⟩
      omega
  have h1 := hmod Finset.univ (fun v _ => hodd v)
  rw [Finset.card_univ] at h1
  rcases hsum with ⟨m, hm⟩
  exact Nat.even_iff.mpr (by omega)

/-- **Universal Disconnected `g = 2` Endpoint-Choice (`clean_two_even_choose_two`):**
For ANY finite simple graph `H : SimpleGraph V` (connected OR disconnected, ANY `Δ`!) whose ONLY
two even-degree vertices are `z ≠ d`:
- If `0 < H.degree z`, `H` admits a clean path decomposition `L` with `L.length = Fintype.card V / 2`,
  `endCount L z = 2`, `endCount L d = 0`, and `endCount L v = 1` for all `v ∉ {z, d}`!
- If `H.degree z = 0`, `H` admits a clean path decomposition `L` with
  `L.length + 1 = Fintype.card V / 2`, `endCount L z = 0`, `endCount L d = 0`, and
  `endCount L v = 1` for all `v ∉ {z, d}`! -/
theorem clean_two_even_choose_two {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] {z d : V} (hzd : z ≠ d)
    (hz : Even (H.degree z)) (hd : Even (H.degree d))
    (hodd : ∀ v : V, v ≠ z → v ≠ d → Odd (H.degree v)) :
    (0 < H.degree z → ∃ L : List (PathPiece H),
      IsPathListDecomp H L ∧ L.length = Fintype.card V / 2 ∧
      endCount L z = 2 ∧ endCount L d = 0 ∧
      ∀ v : V, v ≠ z → v ≠ d → endCount L v = 1) ∧
    (H.degree z = 0 → ∃ L : List (PathPiece H),
      IsPathListDecomp H L ∧ L.length + 1 = Fintype.card V / 2 ∧
      endCount L z = 0 ∧ endCount L d = 0 ∧
      ∀ v : V, v ≠ z → v ≠ d → endCount L v = 1) := by
  classical
  -- Partition `V` into the connected component `S = {v | H.Reachable z v}` of `z` and `Sᶜ`!
  let S : Set V := {v : V | H.Reachable z v}
  have hcut : ∀ u v : V, H.Adj u v → (u ∈ S ↔ v ∈ S) := by
    intro u v huv
    exact ⟨fun hu => hu.trans huv.reachable, fun hv => hv.trans huv.symm.reachable⟩
  let Sc : Set V := Sᶜ
  have hcut_c : ∀ u v : V, H.Adj u v → (u ∈ Sc ↔ v ∈ Sc) := by
    intro u v huv; simp only [Sc, Set.mem_compl_iff, hcut u v huv]
  have hzS : z ∈ S := SimpleGraph.Reachable.refl z
  have hcard_split : Fintype.card S + Fintype.card Sc = Fintype.card V := by
    have h1 := Fintype.card_subtype_compl (fun v : V => v ∈ S)
    have hle : Fintype.card {x : V // x ∈ S} ≤ Fintype.card V := Fintype.card_subtype_le _
    change Fintype.card Sc = Fintype.card V - Fintype.card S at h1
    change Fintype.card S ≤ Fintype.card V at hle
    omega
  constructor
  · -- Case 1: `0 < H.degree z`
    intro hz_pos
    by_cases hdS : d ∈ S
    · -- Subcase 1a: `z` and `d` lie in the SAME connected component `S`!
      have : Nonempty S := ⟨⟨z, hzS⟩⟩
      have hconn_S : (H.induce S).Connected := by
        refine SimpleGraph.Connected.mk fun a b => ?_
        have hza : (H.induce S).Reachable ⟨z, hzS⟩ a := by
          obtain ⟨w⟩ := a.property
          have hmem_w : ∀ x ∈ w.support, x ∈ S := fun x hx =>
            (w.takeUntil x hx).reachable
          exact ⟨w.induce S hmem_w⟩
        have hzb : (H.induce S).Reachable ⟨z, hzS⟩ b := by
          obtain ⟨w⟩ := b.property
          have hmem_w : ∀ x ∈ w.support, x ∈ S := fun x hx =>
            (w.takeUntil x hx).reachable
          exact ⟨w.induce S hmem_w⟩
        exact hza.symm.trans hzb
      have hz_ev_S : Even ((H.induce S).degree ⟨z, hzS⟩) := by
        rwa [degree_induce_of_cut H S hcut]
      have hd_ev_S : Even ((H.induce S).degree ⟨d, hdS⟩) := by
        rwa [degree_induce_of_cut H S hcut]
      have hodd_S : ∀ v : S, v ≠ ⟨z, hzS⟩ → v ≠ ⟨d, hdS⟩ → Odd ((H.induce S).degree v) := by
        intro v hvz hvd
        rw [degree_induce_of_cut H S hcut]
        exact hodd v.val (fun h => hvz (Subtype.ext h)) (fun h => hvd (Subtype.ext h))
      obtain ⟨L₁, hL₁_dec, hL₁_len, hL₁_z, hL₁_d, hL₁_o⟩ :=
        path_decomp_two_even (H.induce S) hconn_S (fun h => hzd (congrArg Subtype.val h))
          hz_ev_S hd_ev_S hodd_S
      have hodd_Sc : ∀ v : Sc, Odd ((H.induce Sc).degree v) := by
        intro v
        rw [degree_induce_of_cut H Sc hcut_c]
        exact hodd v.val (fun h => v.property (h ▸ hzS)) (fun h => v.property (h ▸ hdS))
      obtain ⟨L₂, hL₂_dec, hL₂_len, hL₂_o⟩ := lovasz_all_odd_list (H.induce Sc) hodd_Sc
      have hev_Sc : Even (Fintype.card Sc) := even_card_of_all_odd (H.induce Sc) hodd_Sc
      obtain ⟨L, hL_dec, hL_len, hL_S, hL_Sc⟩ := combine_disconnected_decomp H S hcut hL₁_dec hL₂_dec
      refine ⟨L, hL_dec, ?_, ?_, ?_, ?_⟩
      · rcases hev_Sc with ⟨r, hr⟩; omega
      · exact (hL_S ⟨z, hzS⟩).trans hL₁_z
      · exact (hL_S ⟨d, hdS⟩).trans hL₁_d
      · intro v hvz hvd
        by_cases hvS : v ∈ S
        · exact (hL_S ⟨v, hvS⟩).trans
            (hL₁_o ⟨v, hvS⟩ (fun h => hvz (congrArg Subtype.val h))
              (fun h => hvd (congrArg Subtype.val h)))
        · exact (hL_Sc ⟨v, hvS⟩).trans (hL₂_o ⟨v, hvS⟩)
    · -- Subcase 1b: `z ∈ S` and `d ∈ Sc` (DIFFERENT components!)
      have hz_ev_S : Even ((H.induce S).degree ⟨z, hzS⟩) := by
        rwa [degree_induce_of_cut H S hcut]
      have hodd_S : ∀ v : S, v ≠ ⟨z, hzS⟩ → Odd ((H.induce S).degree v) := by
        intro v hvz
        rw [degree_induce_of_cut H S hcut]
        exact hodd v.val (fun h => hvz (Subtype.ext h)) (fun h => hdS (h ▸ v.property))
      obtain ⟨L₁₀, hL₁₀_dec, hL₁₀_len, hL₁₀_z, hL₁₀_o⟩ :=
        lovasz_one_even_list (H.induce S) ⟨z, hzS⟩ hz_ev_S hodd_S
      have hodd_card_S : Odd (Fintype.card S) :=
        odd_card_of_one_even (H.induce S) ⟨z, hzS⟩ hz_ev_S hodd_S
      have hz_deg_S : 0 < (H.induce S).degree ⟨z, hzS⟩ := by
        rwa [degree_induce_of_cut H S hcut]
      have hz_nb : ((H.induce S).neighborFinset ⟨z, hzS⟩).Nonempty := by
        rw [← Finset.card_pos, SimpleGraph.card_neighborFinset_eq_degree]; exact hz_deg_S
      obtain ⟨w, hw_nb⟩ := hz_nb
      have hzw : (H.induce S).Adj ⟨z, hzS⟩ w := (SimpleGraph.mem_neighborFinset _ _ _).mp hw_nb
      have he_mem : s(⟨z, hzS⟩, w) ∈ edgeUnion L₁₀ := hL₁₀_dec.2.symm ▸ hzw
      rcases Set.mem_iUnion₂.mp he_mem with ⟨P, hPL, heP⟩
      have hz_supp : ⟨z, hzS⟩ ∈ P.walk.support :=
        Walk.fst_mem_support_of_mem_edges P.walk ((Walk.mem_edges_toSubgraph P.walk).mp heP)
      have hz_ne_ends : ⟨z, hzS⟩ ≠ P.fst ∧ ⟨z, hzS⟩ ≠ P.snd := by
        have hcnt := hL₁₀_z
        unfold endCount at hcnt
        rw [List.countP_eq_zero] at hcnt
        have hnot := hcnt P hPL
        simp only [decide_eq_true_iff, not_or] at hnot
        exact hnot
      obtain ⟨L₁, hL₁_dec, hL₁_len, hL₁_ec⟩ :=
        split_list_at_internal hL₁₀_dec hPL hz_supp hz_ne_ends.1 hz_ne_ends.2
      have hdSc : d ∈ Sc := hdS
      have hd_ev_Sc : Even ((H.induce Sc).degree ⟨d, hdSc⟩) := by
        rwa [degree_induce_of_cut H Sc hcut_c]
      have hodd_Sc : ∀ v : Sc, v ≠ ⟨d, hdSc⟩ → Odd ((H.induce Sc).degree v) := by
        intro v hvd
        rw [degree_induce_of_cut H Sc hcut_c]
        exact hodd v.val (fun h => v.property (h ▸ hzS)) (fun h => hvd (Subtype.ext h))
      obtain ⟨L₂, hL₂_dec, hL₂_len, hL₂_d, hL₂_o⟩ :=
        lovasz_one_even_list (H.induce Sc) ⟨d, hdSc⟩ hd_ev_Sc hodd_Sc
      have hodd_card_Sc : Odd (Fintype.card Sc) :=
        odd_card_of_one_even (H.induce Sc) ⟨d, hdSc⟩ hd_ev_Sc hodd_Sc
      obtain ⟨L, hL_dec, hL_len, hL_S, hL_Sc⟩ := combine_disconnected_decomp H S hcut hL₁_dec hL₂_dec
      refine ⟨L, hL_dec, ?_, ?_, ?_, ?_⟩
      · rcases hodd_card_S with ⟨r, hr⟩; rcases hodd_card_Sc with ⟨s, hs⟩; omega
      · rw [hL_S ⟨z, hzS⟩, hL₁_ec ⟨z, hzS⟩, if_pos rfl, hL₁₀_z]
      · exact (hL_Sc ⟨d, hdSc⟩).trans hL₂_d
      · intro v hvz hvd
        by_cases hvS : v ∈ S
        · have hvne : (⟨v, hvS⟩ : S) ≠ ⟨z, hzS⟩ := fun h => hvz (congrArg Subtype.val h)
          rw [hL_S ⟨v, hvS⟩, hL₁_ec ⟨v, hvS⟩, if_neg hvne, add_zero]
          exact hL₁₀_o ⟨v, hvS⟩ hvne
        · have hvne : (⟨v, hvS⟩ : Sc) ≠ ⟨d, hdSc⟩ := fun h => hvd (congrArg Subtype.val h)
          exact (hL_Sc ⟨v, hvS⟩).trans (hL₂_o ⟨v, hvS⟩ hvne)
  · -- Case 2: `H.degree z = 0` (so `S = {z}` has card 1, and `Sc` has unique even vertex `d`!)
    intro hz0
    have hS_eq : ∀ v : V, v ∈ S → v = z := by
      intro v hv
      obtain ⟨w⟩ := hv
      cases w with
      | nil => rfl
      | @cons _ y _ hzy _ =>
        have hpos : 0 < H.degree z := by
          rw [← SimpleGraph.card_neighborFinset_eq_degree]
          exact Finset.card_pos.mpr ⟨y, (SimpleGraph.mem_neighborFinset H z y).mpr hzy⟩
        omega
    have hS_card : Fintype.card S = 1 := by
      have huniq : Unique S := ⟨⟨⟨z, hzS⟩⟩, fun x => Subtype.ext (hS_eq x.val x.property)⟩
      exact Fintype.card_unique
    have hdSc : d ∈ Sc := fun hdS => hzd.symm (hS_eq d hdS)
    have hd_ev_Sc : Even ((H.induce Sc).degree ⟨d, hdSc⟩) := by
      rwa [degree_induce_of_cut H Sc hcut_c]
    have hodd_Sc : ∀ v : Sc, v ≠ ⟨d, hdSc⟩ → Odd ((H.induce Sc).degree v) := by
      intro v hvd
      rw [degree_induce_of_cut H Sc hcut_c]
      exact hodd v.val (fun h => v.property (h ▸ hzS)) (fun h => hvd (Subtype.ext h))
    obtain ⟨L₂, hL₂_dec, hL₂_len, hL₂_d, hL₂_o⟩ :=
      lovasz_one_even_list (H.induce Sc) ⟨d, hdSc⟩ hd_ev_Sc hodd_Sc
    have hodd_card_Sc : Odd (Fintype.card Sc) :=
      odd_card_of_one_even (H.induce Sc) ⟨d, hdSc⟩ hd_ev_Sc hodd_Sc
    have hL₁_dec : IsPathListDecomp (H.induce S) [] := by
      refine ⟨by simp [PairwiseEdgeDisj], ?_⟩
      ext e
      induction e using Sym2.ind with
      | _ u v =>
        simp only [edgeUnion, Set.mem_iUnion, List.not_mem_nil, exists_prop, false_and,
          exists_false, false_iff]
        change ¬(H.induce S).Adj u v
        intro huv
        exact huv.ne (Subtype.ext ((hS_eq u.val u.property).trans (hS_eq v.val v.property).symm))
    obtain ⟨L, hL_dec, hL_len, hL_S, hL_Sc⟩ := combine_disconnected_decomp H S hcut hL₁_dec hL₂_dec
    refine ⟨L, hL_dec, ?_, ?_, ?_, ?_⟩
    · simp only [List.length_nil, zero_add] at hL_len
      rcases hodd_card_Sc with ⟨s, hs⟩; omega
    · exact (hL_S ⟨z, hzS⟩).trans rfl
    · exact (hL_Sc ⟨d, hdSc⟩).trans hL₂_d
    · intro v hvz hvd
      have hvSc : v ∈ Sc := fun hvS => hvz (hS_eq v hvS)
      exact (hL_Sc ⟨v, hvSc⟩).trans (hL₂_o ⟨v, hvSc⟩ (fun h => hvd (congrArg Subtype.val h)))

/-! ## 2. Diamond (`K_4 - e`) & `IsDiamondDeg2Reducible` ALL-`Δ` Inductive Engine -/

/-- **Diamond (`K_4 - e`) Clean Absorption in `G[V_E]` (`clean_absorb_diamond_in_even`):**
If `a, b, c, d ∈ V_E(G)` are 4 distinct even vertices with `G.Adj b a`, `G.Adj d c`,
`¬G.Adj d a`, and `b, d` have NO even neighbors outside `{a, b, c, d}` (`a, c` may have
ARBITRARY connections to the rest of `G[V_E]`!), then deleting `M = [(b, a), (d, c)]` turns
`a, b, c, d` odd and lifts ANY `IsCleanDecomp` of `G \ M` to `IsCleanDecomp G L` with
**`L.length = L'.length`** (ZERO new paths, ALL `Δ`!!)! -/
theorem clean_absorb_diamond_in_even {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {a b c d : V}
    (ha_ev : Even (G.degree a)) (hb_ev : Even (G.degree b))
    (hc_ev : Even (G.degree c)) (hd_ev : Even (G.degree d))
    (_hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (_hcd : c ≠ d)
    (hba_adj : G.Adj b a) (hdc_adj : G.Adj d c) (hnot_da : ¬G.Adj d a)
    (hb_nb : ∀ z : V, G.Adj b z → Even (G.degree z) → z = a ∨ z = c ∨ z = d)
    (hd_nb : ∀ z : V, G.Adj d z → Even (G.degree z) → z = b ∨ z = c)
    [DecidableRel (delEdges G (matchingEdgeSet [(b, a), (d, c)])).Adj]
    {L' : List (PathPiece (delEdges G (matchingEdgeSet [(b, a), (d, c)])))}
    (hclean' : IsCleanDecomp (delEdges G (matchingEdgeSet [(b, a), (d, c)])) L') :
    ∃ L : List (PathPiece G),
      IsCleanDecomp G L ∧ L.length = L'.length := by
  let M : List (V × V) := [(b, a), (d, c)]
  have hM : IsDisjMatching G M := by
    refine ⟨?_, ?_⟩
    · intro q hq
      simp only [M, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · exact hba_adj
      · exact hdc_adj
    · intro i j hi hj hij
      simp only [M, List.length_cons, List.length_nil] at hi hj
      interval_cases i <;> interval_cases j
      · exact absurd rfl hij
      · exact ⟨hbd, hbc, had, hac⟩
      · exact ⟨hbd.symm, had.symm, hbc.symm, hac.symm⟩
      · exact absurd rfl hij
  have heven_in : ∀ q ∈ M, Even (G.degree q.1) ∧ Even (G.degree q.2) := by
    intro q hq
    simp only [M, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact ⟨hb_ev, ha_ev⟩
    · exact ⟨hd_ev, hc_ev⟩
  have hN_sub : ∀ q ∈ M, ∀ z : V, G.Adj q.1 z → Even (G.degree z) →
      ∃ r ∈ M, z = r.1 ∨ z = r.2 := by
    intro q hq z hqz hz_ev
    simp only [M, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · rcases hb_nb z hqz hz_ev with hz | hz | hz
      · exact ⟨(b, a), by simp [M], Or.inr hz⟩
      · exact ⟨(d, c), by simp [M], Or.inr hz⟩
      · exact ⟨(d, c), by simp [M], Or.inl hz⟩
    · rcases hd_nb z hqz hz_ev with hz | hz
      · exact ⟨(b, a), by simp [M], Or.inl hz⟩
      · exact ⟨(d, c), by simp [M], Or.inr hz⟩
  have hSemi_py : ∀ (j i : ℕ) (hj : j < M.length) (hi : i < M.length),
      j < i → ¬G.Adj (M[i]).1 (M[j]).2 := by
    intro j i hj hi hji
    simp only [M, List.length_cons, List.length_nil] at hj hi
    have hj0 : j = 0 := by omega
    have hi1 : i = 1 := by omega
    subst hj0; subst hi1
    exact hnot_da
  obtain ⟨L, hclean, hlen, _, _⟩ :=
    clean_absorb_ordered_even_matching G M hM heven_in hN_sub hSemi_py hclean'
  exact ⟨L, hclean, hlen⟩

/-- **Extended Diamond + Deg-2 Reducibility (`IsDiamondDeg2Reducible`):**
Strictly generalizes `C1OrderedEvenMatching.IsDeg2Reducible`! Every subset `S` containing at
least one edge of `F` contains either:
1. a leaf `b ∈ S` with a unique neighbor `a ∈ S`, OR
2. two adjacent degree-2 vertices `x₁, x₂ ∈ S` with distinct other neighbors `u, w ∈ S`, OR
3. a diamond-type 4-tuple `(a, b, c, d)` in `S` with `F.Adj b a`, `F.Adj d c`, `¬F.Adj d a`,
   `N_F(b) ∩ S ⊆ {a, c, d}`, and `N_F(d) ∩ S ⊆ {b, c}`! -/
def IsDiamondDeg2Reducible {V : Type*} (F : SimpleGraph V) : Prop :=
  ∀ S : Finset V, (∃ a ∈ S, ∃ b ∈ S, F.Adj a b) →
    (∃ b ∈ S, ∃ a ∈ S, F.Adj b a ∧ ∀ z ∈ S, F.Adj b z → z = a) ∨
    (∃ x₁ ∈ S, ∃ x₂ ∈ S, ∃ u ∈ S, ∃ w ∈ S,
      F.Adj x₁ x₂ ∧ F.Adj x₁ u ∧ F.Adj x₂ w ∧
      u ≠ x₂ ∧ w ≠ x₁ ∧ u ≠ w ∧
      (∀ z ∈ S, F.Adj x₁ z → z = x₂ ∨ z = u) ∧
      (∀ z ∈ S, F.Adj x₂ z → z = x₁ ∨ z = w)) ∨
    (∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, ∃ d ∈ S,
      a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      F.Adj b a ∧ F.Adj d c ∧ ¬F.Adj d a ∧
      (∀ z ∈ S, F.Adj b z → z = a ∨ z = c ∨ z = d) ∧
      (∀ z ∈ S, F.Adj d z → z = b ∨ z = c))

lemma isDiamondDeg2Reducible_of_isDeg2Reducible {V : Type*} {F : SimpleGraph V}
    (h : IsDeg2Reducible F) : IsDiamondDeg2Reducible F := by
  intro S hE
  rcases h S hE with h1 | h2
  · exact Or.inl h1
  · exact Or.inr (Or.inl h2)

/-- **UNCONDITIONAL Clean Gallai for ALL `IsDiamondDeg2Reducible` `G[V_E]` Graphs (ALL `Δ`!):**
Every finite simple graph `G` (connected or disconnected, arbitrary `Δ`!) whose even-degree
subgraph `evenSubgraph G` is `IsDiamondDeg2Reducible` admits a clean pure path decomposition `L`
of size **`L.length ≤ Fintype.card V / 2`**! -/
theorem uncond_clean_gallai_of_diamondDeg2Reducible_GE {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hred : IsDiamondDeg2Reducible (evenSubgraph G)) :
    ∃ L : List (PathPiece G), IsCleanDecomp G L ∧ L.length ≤ Fintype.card V / 2 := by
  classical
  -- Strong induction on `(C1OrderedEvenMatching.evenVerts H).card` for subgraphs `H ≤ G`
  -- with `evenVerts H ⊆ evenVerts G` and `evenSubgraph H = evenSubgraph G` restricted to `evenVerts H`!
  suffices ∀ (k : ℕ) (H : SimpleGraph V) [DecidableRel H.Adj],
      (C1OrderedEvenMatching.evenVerts H).card = k →
      (∀ u v : V, u ∈ C1OrderedEvenMatching.evenVerts H → v ∈ C1OrderedEvenMatching.evenVerts H →
        (H.Adj u v ↔ G.Adj u v)) →
      C1OrderedEvenMatching.evenVerts H ⊆ C1OrderedEvenMatching.evenVerts G →
      ∃ L : List (PathPiece H), IsCleanDecomp H L ∧ L.length ≤ Fintype.card V / 2 by
    exact this (C1OrderedEvenMatching.evenVerts G).card G rfl (fun _ _ _ _ => Iff.rfl)
      (Finset.Subset.refl _)
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro H _ hk hsame hsub
    let S := C1OrderedEvenMatching.evenVerts H
    have hS_sub : S ⊆ C1OrderedEvenMatching.evenVerts G := hsub
    by_cases hedge : ∃ a ∈ S, ∃ b ∈ S, (evenSubgraph G).Adj a b
    · have hF_adj : ∀ u ∈ S, ∀ v ∈ S, (evenSubgraph G).Adj u v ↔ H.Adj u v := by
        intro u hu v hv
        have huG : Even (G.degree u) := (Finset.mem_filter.mp (hS_sub hu)).2
        have hvG : Even (G.degree v) := (Finset.mem_filter.mp (hS_sub hv)).2
        simp only [evenSubgraph, huG, hvG, and_true]
        exact (hsame u v hu hv).symm
      rcases hred S hedge with hleaf | hdeg2 | hdiam
      · -- Rule 1: Leaf `b` in `S` with unique neighbor `a`!
        rcases hleaf with ⟨b, hbS, a, haS, hbaF, huniq⟩
        have hbaH : H.Adj b a := (hF_adj b hbS a haS).mp hbaF
        have hb_ev : Even (H.degree b) := (Finset.mem_filter.mp hbS).2
        have ha_ev : Even (H.degree a) := (Finset.mem_filter.mp haS).2
        have hleafH : IsEvenLeaf H b a :=
          isEvenLeaf_of_uniq_even H hbaH.symm ha_ev hb_ev fun z hbz hz_ev =>
            let hzS : z ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ z, hz_ev⟩
            huniq z hzS ((hF_adj b hbS z hzS).mpr hbz)
        let H' := delEdges H {s(a, b)}
        obtain ⟨hda, hdb, hdout⟩ := degree_delEdge H hbaH.symm
        have hpos_a : 1 ≤ H.degree a := deg_pos_of_adj' hbaH.symm
        have hpos_b : 1 ≤ H.degree b := deg_pos_of_adj' hbaH
        have hev_H' : C1OrderedEvenMatching.evenVerts H' = (S.erase a).erase b := by
          ext v
          simp only [C1OrderedEvenMatching.evenVerts, S, Finset.mem_erase, Finset.mem_filter,
            Finset.mem_univ, true_and]
          by_cases hvb : v = b
          · subst v; rcases hb_ev with ⟨r, hr⟩
            change H'.degree b + 1 = H.degree b at hdb
            have : ¬Even (H'.degree b) := by rintro ⟨m, hm⟩; omega
            simp [this]
          · by_cases hva : v = a
            · subst v; rcases ha_ev with ⟨r, hr⟩
              change H'.degree a + 1 = H.degree a at hda
              have : ¬Even (H'.degree a) := by rintro ⟨m, hm⟩; omega
              simp [this]
            · rw [hdout v hva hvb]; simp [hva, hvb]
        have hlt : (C1OrderedEvenMatching.evenVerts H').card < k := by
          change S.card = k at hk
          have hposS : 0 < S.card := Finset.card_pos.mpr ⟨a, haS⟩
          rw [hev_H', Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hbaH.ne, hbS⟩),
            Finset.card_erase_of_mem haS]; omega
        have hsub' : C1OrderedEvenMatching.evenVerts H' ⊆ C1OrderedEvenMatching.evenVerts G := by
          rw [hev_H']
          exact Finset.Subset.trans (Finset.erase_subset _ _)
            (Finset.Subset.trans (Finset.erase_subset _ _) hS_sub)
        have hsame' : ∀ u v : V, u ∈ C1OrderedEvenMatching.evenVerts H' →
            v ∈ C1OrderedEvenMatching.evenVerts H' → (H'.Adj u v ↔ G.Adj u v) := by
          intro u v hu hv
          rw [hev_H', Finset.mem_erase, Finset.mem_erase] at hu hv
          have hnot_ab : s(u, v) ≠ s(a, b) := by
            intro heq; rw [Sym2.eq_iff] at heq
            rcases heq with ⟨rfl, _⟩ | ⟨rfl, _⟩
            · exact hu.2.1 rfl
            · exact hu.1 rfl
          change (H.Adj u v ∧ s(u, v) ∉ ({s(a, b)} : Set (Sym2 V))) ↔ G.Adj u v
          rw [Set.mem_singleton_iff]
          exact ⟨fun h => (hsame u v hu.2.2 hv.2.2).mp h.1,
            fun h => ⟨(hsame u v hu.2.2 hv.2.2).mpr h, hnot_ab⟩⟩
        obtain ⟨L', hclean', hlen'⟩ := ih _ hlt H' rfl hsame' hsub'
        obtain ⟨L, hclean, hlen, _, _, _⟩ := leaf_even_edge_clean_absorb H hleafH hclean'
        exact ⟨L, hclean, hlen ▸ hlen'⟩
      · -- Rule 2: Adjacent degree-2 pair `x₁, x₂` in `S` with distinct other neighbors `u, w`!
        rcases hdeg2 with ⟨x₁, hx₁S, x₂, hx₂S, u, huS, w, hwS,
          h12F, h1uF, h2wF, hux₂, hwx₁, huw, hd1F, hd2F⟩
        have h12 : H.Adj x₁ x₂ := (hF_adj x₁ hx₁S x₂ hx₂S).mp h12F
        have h1u : H.Adj x₁ u := (hF_adj x₁ hx₁S u huS).mp h1uF
        have h2w : H.Adj x₂ w := (hF_adj x₂ hx₂S w hwS).mp h2wF
        have hx₁_ev : Even (H.degree x₁) := (Finset.mem_filter.mp hx₁S).2
        have hx₂_ev : Even (H.degree x₂) := (Finset.mem_filter.mp hx₂S).2
        have hu_ev : Even (H.degree u) := (Finset.mem_filter.mp huS).2
        have hw_ev : Even (H.degree w) := (Finset.mem_filter.mp hwS).2
        let M : List (V × V) := [(x₁, u), (x₂, w)]
        have hM : IsDisjMatching H M := by
          refine ⟨?_, ?_⟩
          · intro q hq
            simp only [M, List.mem_cons, List.not_mem_nil, or_false] at hq
            rcases hq with rfl | rfl; exact h1u; exact h2w
          · intro i j hi hj hij
            simp only [M, List.length_cons, List.length_nil] at hi hj
            interval_cases i <;> interval_cases j
            · exact absurd rfl hij
            · exact ⟨h12.ne, hwx₁.symm, hux₂, huw⟩
            · exact ⟨h12.ne.symm, hux₂.symm, hwx₁, huw.symm⟩
            · exact absurd rfl hij
        let H' := delEdges H (matchingEdgeSet M)
        obtain ⟨hdeg_in, hdeg_out⟩ := degree_delEdges_matching H M hM
        have hev_H' : C1OrderedEvenMatching.evenVerts H' =
            (((S.erase x₁).erase u).erase x₂).erase w := by
          ext v
          simp only [C1OrderedEvenMatching.evenVerts, S, Finset.mem_erase, Finset.mem_filter,
            Finset.mem_univ, true_and]
          have hpos_m : ∀ q ∈ M, 1 ≤ H.degree q.1 ∧ 1 ≤ H.degree q.2 := fun q hq =>
            ⟨deg_pos_of_adj' (hM.1 q hq), deg_pos_of_adj' (hM.1 q hq).symm⟩
          by_cases hvw : v = w
          · subst v
            have h1 : H'.degree w + 1 = H.degree w := (hdeg_in (x₂, w) (by simp [M])).2
            have hp := (hpos_m (x₂, w) (by simp [M])).2
            rcases hw_ev with ⟨r, hr⟩
            have : ¬Even (H'.degree w) := by rintro ⟨m, hm⟩; omega
            simp [this]
          · by_cases hvx2 : v = x₂
            · subst v
              have h1 : H'.degree x₂ + 1 = H.degree x₂ := (hdeg_in (x₂, w) (by simp [M])).1
              have hp := (hpos_m (x₂, w) (by simp [M])).1
              rcases hx₂_ev with ⟨r, hr⟩
              have : ¬Even (H'.degree x₂) := by rintro ⟨m, hm⟩; omega
              simp [this]
            · by_cases hvu : v = u
              · subst v
                have h1 : H'.degree u + 1 = H.degree u := (hdeg_in (x₁, u) (by simp [M])).2
                have hp := (hpos_m (x₁, u) (by simp [M])).2
                rcases hu_ev with ⟨r, hr⟩
                have : ¬Even (H'.degree u) := by rintro ⟨m, hm⟩; omega
                simp [this]
              · by_cases hvx1 : v = x₁
                · subst v
                  have h1 : H'.degree x₁ + 1 = H.degree x₁ := (hdeg_in (x₁, u) (by simp [M])).1
                  have hp := (hpos_m (x₁, u) (by simp [M])).1
                  rcases hx₁_ev with ⟨r, hr⟩
                  have : ¬Even (H'.degree x₁) := by rintro ⟨m, hm⟩; omega
                  simp [this]
                · have hout : ∀ q ∈ M, v ≠ q.1 ∧ v ≠ q.2 := by
                    intro q hq
                    simp only [M, List.mem_cons, List.not_mem_nil, or_false] at hq
                    rcases hq with rfl | rfl
                    · exact ⟨hvx1, hvu⟩
                    · exact ⟨hvx2, hvw⟩
                  rw [hdeg_out v hout]; simp [hvw, hvx2, hvu, hvx1]
        have hlt : (C1OrderedEvenMatching.evenVerts H').card < k := by
          change S.card = k at hk
          have hsub_S : C1OrderedEvenMatching.evenVerts H' ⊆ S.erase x₁ := by
            rw [hev_H']
            exact Finset.Subset.trans (Finset.erase_subset _ _)
              (Finset.Subset.trans (Finset.erase_subset _ _) (Finset.erase_subset _ _))
          have h1 := Finset.card_le_card hsub_S
          rw [Finset.card_erase_of_mem hx₁S] at h1
          have hposS : 0 < S.card := Finset.card_pos.mpr ⟨x₁, hx₁S⟩
          omega
        have hsub' : C1OrderedEvenMatching.evenVerts H' ⊆ C1OrderedEvenMatching.evenVerts G := by
          rw [hev_H']
          exact Finset.Subset.trans (Finset.erase_subset _ _)
            (Finset.Subset.trans (Finset.erase_subset _ _)
              (Finset.Subset.trans (Finset.erase_subset _ _)
                (Finset.Subset.trans (Finset.erase_subset _ _) hS_sub)))
        have hsame' : ∀ p q : V, p ∈ C1OrderedEvenMatching.evenVerts H' →
            q ∈ C1OrderedEvenMatching.evenVerts H' → (H'.Adj p q ↔ G.Adj p q) := by
          intro p q hp hq
          rw [hev_H', Finset.mem_erase, Finset.mem_erase, Finset.mem_erase, Finset.mem_erase] at hp hq
          have hnotM : s(p, q) ∉ matchingEdgeSet M := by
            rintro ⟨r, hr, heq⟩
            simp only [M, List.mem_cons, List.not_mem_nil, or_false] at hr
            rcases hr with rfl | rfl
            · rw [Sym2.eq_iff] at heq
              rcases heq with ⟨rfl, _⟩ | ⟨rfl, _⟩
              · exact hp.2.2.2.1 rfl
              · exact hp.2.2.1 rfl
            · rw [Sym2.eq_iff] at heq
              rcases heq with ⟨rfl, _⟩ | ⟨rfl, _⟩
              · exact hp.2.1 rfl
              · exact hp.1 rfl
          change (H.Adj p q ∧ s(p, q) ∉ matchingEdgeSet M) ↔ G.Adj p q
          exact ⟨fun h => (hsame p q hp.2.2.2.2 hq.2.2.2.2).mp h.1,
            fun h => ⟨(hsame p q hp.2.2.2.2 hq.2.2.2.2).mpr h, hnotM⟩⟩
        obtain ⟨L', hclean', hlen'⟩ := ih _ hlt H' rfl hsame' hsub'
        obtain ⟨L, hclean, hlen⟩ :=
          clean_absorb_adj_deg2_in_even H hx₁_ev hx₂_ev hu_ev hw_ev h12 h1u h2w hux₂ hwx₁ huw
            (fun z hz hz_ev => hd1F z (Finset.mem_filter.mpr ⟨Finset.mem_univ z, hz_ev⟩)
              ((hF_adj x₁ hx₁S z (Finset.mem_filter.mpr ⟨Finset.mem_univ z, hz_ev⟩)).mpr hz))
            (fun z hz hz_ev => hd2F z (Finset.mem_filter.mpr ⟨Finset.mem_univ z, hz_ev⟩)
              ((hF_adj x₂ hx₂S z (Finset.mem_filter.mpr ⟨Finset.mem_univ z, hz_ev⟩)).mpr hz))
            hclean'
        exact ⟨L, hclean, hlen ▸ hlen'⟩
      · -- Rule 3: Diamond `(a, b, c, d)` in `S`!
        rcases hdiam with ⟨a, haS, b, hbS, c, hcS, d, hdS,
          hab, hac, had, hbc, hbd, hcd, hbaF, hdcF, hnot_daF, hb_nbF, hd_nbF⟩
        have hba : H.Adj b a := (hF_adj b hbS a haS).mp hbaF
        have hdc : H.Adj d c := (hF_adj d hdS c hcS).mp hdcF
        have hnot_da : ¬H.Adj d a := fun h => hnot_daF ((hF_adj d hdS a haS).mpr h)
        have ha_ev : Even (H.degree a) := (Finset.mem_filter.mp haS).2
        have hb_ev : Even (H.degree b) := (Finset.mem_filter.mp hbS).2
        have hc_ev : Even (H.degree c) := (Finset.mem_filter.mp hcS).2
        have hd_ev : Even (H.degree d) := (Finset.mem_filter.mp hdS).2
        let M : List (V × V) := [(b, a), (d, c)]
        have hM : IsDisjMatching H M := by
          refine ⟨?_, ?_⟩
          · intro q hq
            simp only [M, List.mem_cons, List.not_mem_nil, or_false] at hq
            rcases hq with rfl | rfl; exact hba; exact hdc
          · intro i j hi hj hij
            simp only [M, List.length_cons, List.length_nil] at hi hj
            interval_cases i <;> interval_cases j
            · exact absurd rfl hij
            · exact ⟨hbd, hbc, had, hac⟩
            · exact ⟨hbd.symm, had.symm, hbc.symm, hac.symm⟩
            · exact absurd rfl hij
        let H' := delEdges H (matchingEdgeSet M)
        obtain ⟨hdeg_in, hdeg_out⟩ := degree_delEdges_matching H M hM
        have hev_H' : C1OrderedEvenMatching.evenVerts H' =
            (((S.erase b).erase a).erase d).erase c := by
          ext v
          simp only [C1OrderedEvenMatching.evenVerts, S, Finset.mem_erase, Finset.mem_filter,
            Finset.mem_univ, true_and]
          have hpos_m : ∀ q ∈ M, 1 ≤ H.degree q.1 ∧ 1 ≤ H.degree q.2 := fun q hq =>
            ⟨deg_pos_of_adj' (hM.1 q hq), deg_pos_of_adj' (hM.1 q hq).symm⟩
          by_cases hvc : v = c
          · subst v
            have h1 : H'.degree c + 1 = H.degree c := (hdeg_in (d, c) (by simp [M])).2
            have hp := (hpos_m (d, c) (by simp [M])).2
            rcases hc_ev with ⟨r, hr⟩
            have : ¬Even (H'.degree c) := by rintro ⟨m, hm⟩; omega
            simp [this]
          · by_cases hvd : v = d
            · subst v
              have h1 : H'.degree d + 1 = H.degree d := (hdeg_in (d, c) (by simp [M])).1
              have hp := (hpos_m (d, c) (by simp [M])).1
              rcases hd_ev with ⟨r, hr⟩
              have : ¬Even (H'.degree d) := by rintro ⟨m, hm⟩; omega
              simp [this]
            · by_cases hva : v = a
              · subst v
                have h1 : H'.degree a + 1 = H.degree a := (hdeg_in (b, a) (by simp [M])).2
                have hp := (hpos_m (b, a) (by simp [M])).2
                rcases ha_ev with ⟨r, hr⟩
                have : ¬Even (H'.degree a) := by rintro ⟨m, hm⟩; omega
                simp [this]
              · by_cases hvb : v = b
                · subst v
                  have h1 : H'.degree b + 1 = H.degree b := (hdeg_in (b, a) (by simp [M])).1
                  have hp := (hpos_m (b, a) (by simp [M])).1
                  rcases hb_ev with ⟨r, hr⟩
                  have : ¬Even (H'.degree b) := by rintro ⟨m, hm⟩; omega
                  simp [this]
                · have hout : ∀ q ∈ M, v ≠ q.1 ∧ v ≠ q.2 := by
                    intro q hq
                    simp only [M, List.mem_cons, List.not_mem_nil, or_false] at hq
                    rcases hq with rfl | rfl
                    · exact ⟨hvb, hva⟩
                    · exact ⟨hvd, hvc⟩
                  rw [hdeg_out v hout]; simp [hvc, hvd, hva, hvb]
        have hlt : (C1OrderedEvenMatching.evenVerts H').card < k := by
          change S.card = k at hk
          have hsub_S : C1OrderedEvenMatching.evenVerts H' ⊆ S.erase b := by
            rw [hev_H']
            exact Finset.Subset.trans (Finset.erase_subset _ _)
              (Finset.Subset.trans (Finset.erase_subset _ _) (Finset.erase_subset _ _))
          have h1 := Finset.card_le_card hsub_S
          rw [Finset.card_erase_of_mem hbS] at h1
          have hposS : 0 < S.card := Finset.card_pos.mpr ⟨b, hbS⟩
          omega
        have hsub' : C1OrderedEvenMatching.evenVerts H' ⊆ C1OrderedEvenMatching.evenVerts G := by
          rw [hev_H']
          exact Finset.Subset.trans (Finset.erase_subset _ _)
            (Finset.Subset.trans (Finset.erase_subset _ _)
              (Finset.Subset.trans (Finset.erase_subset _ _)
                (Finset.Subset.trans (Finset.erase_subset _ _) hS_sub)))
        have hsame' : ∀ p q : V, p ∈ C1OrderedEvenMatching.evenVerts H' →
            q ∈ C1OrderedEvenMatching.evenVerts H' → (H'.Adj p q ↔ G.Adj p q) := by
          intro p q hp hq
          rw [hev_H', Finset.mem_erase, Finset.mem_erase, Finset.mem_erase, Finset.mem_erase] at hp hq
          have hnotM : s(p, q) ∉ matchingEdgeSet M := by
            rintro ⟨r, hr, heq⟩
            simp only [M, List.mem_cons, List.not_mem_nil, or_false] at hr
            rcases hr with rfl | rfl
            · rw [Sym2.eq_iff] at heq
              rcases heq with ⟨rfl, _⟩ | ⟨rfl, _⟩
              · exact hp.2.2.2.1 rfl
              · exact hp.2.2.1 rfl
            · rw [Sym2.eq_iff] at heq
              rcases heq with ⟨rfl, _⟩ | ⟨rfl, _⟩
              · exact hp.2.1 rfl
              · exact hp.1 rfl
          change (H.Adj p q ∧ s(p, q) ∉ matchingEdgeSet M) ↔ G.Adj p q
          exact ⟨fun h => (hsame p q hp.2.2.2.2 hq.2.2.2.2).mp h.1,
            fun h => ⟨(hsame p q hp.2.2.2.2 hq.2.2.2.2).mpr h, hnotM⟩⟩
        obtain ⟨L', hclean', hlen'⟩ := ih _ hlt H' rfl hsame' hsub'
        obtain ⟨L, hclean, hlen⟩ :=
          clean_absorb_diamond_in_even H ha_ev hb_ev hc_ev hd_ev hab hac had hbc hbd hcd
            hba hdc hnot_da
            (fun z hz hz_ev => hb_nbF z (Finset.mem_filter.mpr ⟨Finset.mem_univ z, hz_ev⟩)
              ((hF_adj b hbS z (Finset.mem_filter.mpr ⟨Finset.mem_univ z, hz_ev⟩)).mpr hz))
            (fun z hz hz_ev => hd_nbF z (Finset.mem_filter.mpr ⟨Finset.mem_univ z, hz_ev⟩)
              ((hF_adj d hdS z (Finset.mem_filter.mpr ⟨Finset.mem_univ z, hz_ev⟩)).mpr hz))
            hclean'
        exact ⟨L, hclean, hlen ▸ hlen'⟩
    · -- Base case: `S` is an independent set in `evenSubgraph G` -> `IsEvenIndepSet H` -> Pyber!
      have hindH : IsEvenIndepSet H := by
        intro u v huv hu_ev
        rw [← Nat.not_even_iff_odd]
        intro hv_ev
        have huS : u ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu_ev⟩
        have hvS : v ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv_ev⟩
        have huG : Even (G.degree u) := (Finset.mem_filter.mp (hS_sub huS)).2
        have hvG : Even (G.degree v) := (Finset.mem_filter.mp (hS_sub hvS)).2
        exact hedge ⟨u, huS, v, hvS, (hsame u v huS hvS).mp huv, huG, hvG⟩
      exact pyber_1996_clean_indep H hindH

/-- **UNCONDITIONAL Erdős #583 for ALL `IsDiamondDeg2Reducible` `G[V_E]` Graphs (ALL `Δ`!):** -/
theorem uncond_erdos_583_of_diamondDeg2Reducible_GE {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hred : IsDiamondDeg2Reducible (evenSubgraph G)) :
    ∃ D : Finset G.Subgraph,
      (∀ H ∈ D, Erdos583.IsPathSubgraph H) ∧
      IsDecomposition G D ∧
      D.card ≤ ⌈(Fintype.card V : ℚ) / 2⌉₊ := by
  obtain ⟨L, hclean, hlen⟩ := uncond_clean_gallai_of_diamondDeg2Reducible_GE G hred
  obtain ⟨D, hP, hDec, hCard⟩ := hclean.1.toFinset_decomp
  refine ⟨D, hP, hDec, ?_⟩
  rw [ceil_div_two_eq]; omega

/-! ### 2b. Pendant-Triangle Clean Lift (`clean_absorb_pendant_triangle`, ALL `Δ`!) -/

/-- **Pendant-Triangle Clean Lift (`clean_absorb_pendant_triangle`, ALL `Δ`!):**
If `(a, b, c)` is a pendant triangle in `G` (`G.Adj a b`, `G.Adj b c`, `G.Adj c a`,
`∀ w, G.Adj a w → w = b ∨ w = c`, `∀ w, G.Adj b w → w = a ∨ w = c`, and `4 ≤ G.degree c`),
then ANY clean path decomposition `L₀` of `G - {a, b}` lifts to a clean path decomposition `L`
of `G` with **`L.length = L₀.length + 1`** (so `L₀.length ≤ (n - 2)/2 ⟹ L.length ≤ n/2`)! -/
theorem clean_absorb_pendant_triangle {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {a b c : V} (hab : G.Adj a b) (hbc : G.Adj b c) (hca : G.Adj c a)
    (ha_nb : ∀ w : V, G.Adj a w → w = b ∨ w = c)
    (hb_nb : ∀ w : V, G.Adj b w → w = a ∨ w = c)
    (hc_deg : 4 ≤ G.degree c)
    {L₀ : List (PathPiece (G.induce ({a, b}ᶜ : Set V)))}
    (hclean₀ : IsCleanDecomp (G.induce ({a, b}ᶜ : Set V)) L₀) :
    ∃ L : List (PathPiece G),
      IsCleanDecomp G L ∧ L.length = L₀.length + 1 := by
  classical
  let W : Set V := ({a, b}ᶜ : Set V)
  have hcW : c ∈ W := by simp [W, hca.ne, hbc.ne.symm]
  let emb : (G.induce W) →g G := Embedding.induce W |>.toHom
  have hinj : Function.Injective emb := Subtype.val_injective
  -- Degree relation between `G.induce W` and `G`:
  have hdeg_W : ∀ x : W, (G.induce W).degree x =
      if x.val = c then G.degree c - 2 else G.degree x.val := by
    intro x
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    split_ifs with hxc
    · -- `x.val = c`: neighbors of `c` in `G.induce W` = `(G.neighborFinset c).erase a |>.erase b`!
      have hcard : ((G.induce W).neighborFinset x).card =
          (((G.neighborFinset c).erase a).erase b).card := by
        refine Finset.card_bij (fun (y : W) _ => y.val) ?_ ?_ ?_
        · intro y hy
          rw [SimpleGraph.mem_neighborFinset] at hy
          have hcy : G.Adj c y.val := hxc ▸ hy
          have hy_not_a : y.val ≠ a := fun h => y.property (by simp [h])
          have hy_not_b : y.val ≠ b := fun h => y.property (by simp [h])
          exact Finset.mem_erase.mpr ⟨hy_not_b, Finset.mem_erase.mpr
            ⟨hy_not_a, (SimpleGraph.mem_neighborFinset G c y.val).mpr hcy⟩⟩
        · intro y₁ _ y₂ _ h; exact Subtype.ext h
        · intro w hw
          rw [Finset.mem_erase, Finset.mem_erase, SimpleGraph.mem_neighborFinset] at hw
          have hwW : w ∈ W := by simp [W, hw.1, hw.2.1]
          exact ⟨⟨w, hwW⟩, (SimpleGraph.mem_neighborFinset _ _ _).mpr (show G.Adj x.val w by rw [hxc]; exact hw.2.2), rfl⟩
      rw [hcard, Finset.card_erase_of_mem (Finset.mem_erase.mpr
        ⟨hab.ne.symm, (SimpleGraph.mem_neighborFinset G c b).mpr hbc.symm⟩),
        Finset.card_erase_of_mem ((SimpleGraph.mem_neighborFinset G c a).mpr hca),
        SimpleGraph.card_neighborFinset_eq_degree]
      omega
    · rw [← SimpleGraph.card_neighborFinset_eq_degree]
      refine Finset.card_bij (fun (y : W) _ => y.val) ?_ ?_ ?_
      · intro y hy
        rw [SimpleGraph.mem_neighborFinset] at hy ⊢; exact hy
      · intro y₁ _ y₂ _ h; exact Subtype.ext h
      · intro w hw
        rw [SimpleGraph.mem_neighborFinset] at hw
        have hwW : w ∈ W := by
          simp only [W, Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
          refine ⟨fun hwa => ?_, fun hwb => ?_⟩
          · rcases ha_nb x.val (hwa ▸ hw.symm) with hxb | hxc'
            · exact x.property (by simp [hxb])
            · exact hxc hxc'
          · rcases hb_nb x.val (hwb ▸ hw.symm) with hxa | hxc'
            · exact x.property (by simp [hxa])
            · exact hxc hxc'
        exact ⟨⟨w, hwW⟩, (SimpleGraph.mem_neighborFinset _ _ _).mpr hw, rfl⟩
  -- Since `4 ≤ G.degree c`, `c` has degree ≥ 2 in `G.induce W`, so SOME path `P₀ ∈ L₀` visits `c`!
  have hc_deg_W : 0 < (G.induce W).degree ⟨c, hcW⟩ := by
    rw [hdeg_W ⟨c, hcW⟩, if_pos rfl]; omega
  have hc_nb_pos : 0 < ((G.induce W).neighborFinset ⟨c, hcW⟩).card := by
    rwa [SimpleGraph.card_neighborFinset_eq_degree]
  obtain ⟨y₀, hy₀⟩ := Finset.card_pos.mp hc_nb_pos
  have hcy₀ : (G.induce W).Adj ⟨c, hcW⟩ y₀ := (SimpleGraph.mem_neighborFinset _ _ _).mp hy₀
  have he_mem : s(⟨c, hcW⟩, y₀) ∈ edgeUnion L₀ := hclean₀.1.2.symm ▸ hcy₀
  rcases Set.mem_iUnion₂.mp he_mem with ⟨P₀, hP₀L, heP₀⟩
  -- Map `L₀` into `G`:
  let M : List (PathPiece G) := L₀.map (PathPiece.map emb hinj)
  have hM_pd : PairwiseEdgeDisj M := hclean₀.1.1.map emb hinj
  let P : PathPiece G := PathPiece.map emb hinj P₀
  have hPM : P ∈ M := List.mem_map.mpr ⟨P₀, hP₀L, rfl⟩
  have hP_W : ∀ z ∈ P.walk.support, z ∈ W := by
    intro z hz
    dsimp only [P, PathPiece.map] at hz
    rw [Walk.support_map, List.mem_map] at hz
    rcases hz with ⟨u, _, rfl⟩
    exact u.property
  have hcP : c ∈ P.walk.support := by
    have hcP₀ : ⟨c, hcW⟩ ∈ P₀.walk.support :=
      Walk.fst_mem_support_of_mem_edges P₀.walk ((Walk.mem_edges_toSubgraph P₀.walk).mp heP₀)
    dsimp only [P, PathPiece.map]
    rw [Walk.support_map]
    exact List.mem_map.mpr ⟨⟨c, hcW⟩, hcP₀, rfl⟩
  -- Split `P` at `c`: `pL : P.fst ⇝ c`, `pR : c ⇝ P.snd`!
  -- Build `Q₁ = pL ++ (c - a - b) : P.fst ⇝ b` and `Q₂ = (b - c) ++ pR : b ⇝ P.snd`!
  let pL := P.walk.takeUntil c hcP
  let pR := P.walk.dropUntil c hcP
  have hspec : pL.append pR = P.walk := Walk.take_spec P.walk hcP
  have happ : (pL.append pR).IsPath := hspec ▸ P.isPath
  have hpL : pL.IsPath := happ.of_append_left
  have hpR : pR.IsPath := happ.of_append_right
  have ha_not_P : a ∉ P.walk.support := fun h => (hP_W a h) (by simp)
  have hb_not_P : b ∉ P.walk.support := fun h => (hP_W b h) (by simp)
  have ha_not_pL : a ∉ pL.support := fun h =>
    ha_not_P (hspec ▸ (Walk.mem_support_append_iff _ _).mpr (Or.inl h))
  have hb_not_pL : b ∉ pL.support := fun h =>
    hb_not_P (hspec ▸ (Walk.mem_support_append_iff _ _).mpr (Or.inl h))
  have hb_not_pR : b ∉ pR.support := fun h =>
    hb_not_P (hspec ▸ (Walk.mem_support_append_iff _ _).mpr (Or.inr h))
  let w1 : G.Walk P.fst b := pL.append (Walk.cons hca (Walk.cons hab Walk.nil))
  let w2 : G.Walk b P.snd := Walk.cons hbc pR
  have hw1_path : w1.IsPath := by
    refine Walk.IsPath.mk' ?_
    rw [Walk.support_append, Walk.support_cons, Walk.support_cons, Walk.support_nil,
      List.tail_cons, List.nodup_append]
    refine ⟨hpL.support_nodup, by simp [hab.ne], ?_⟩
    intro x hx y hy hxy; subst hxy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl
    · exact ha_not_pL hx
    · exact hb_not_pL hx
  have hw2_path : w2.IsPath := (Walk.cons_isPath_iff hbc pR).mpr ⟨hpR, hb_not_pR⟩
  have hne1 : P.fst ≠ b := fun h => hb_not_pL (h ▸ Walk.start_mem_support pL)
  have hne2 : b ≠ P.snd := fun h => hb_not_pR (h.symm ▸ Walk.end_mem_support pR)
  let Q₁ : PathPiece G := ⟨P.fst, b, w1, hw1_path, hne1⟩
  let Q₂ : PathPiece G := ⟨b, P.snd, w2, hw2_path, hne2⟩
  have hT_disj_M : ∀ R ∈ M, Disjoint R.walk.toSubgraph.edgeSet {s(a, b), s(b, c), s(c, a)} := by
    intro R hR
    rcases List.mem_map.mp hR with ⟨R₀, _, rfl⟩
    rw [Set.disjoint_left]
    intro e heR heT
    change e ∈ (R₀.walk.map emb).toSubgraph.edgeSet at heR
    rw [Walk.mem_edges_toSubgraph, Walk.edges_map, List.mem_map] at heR
    rcases heR with ⟨e₀, _, rfl⟩
    induction e₀ using Sym2.ind with
    | _ x y =>
      simp only [Sym2.map_mk, Set.mem_insert_iff, Set.mem_singleton_iff] at heT
      rcases heT with h | h | h <;> rw [Sym2.eq_iff] at h
      · rcases h with ⟨hx, _⟩ | ⟨hx, _⟩
        · exact x.property (by change x.val = a ∨ x.val = b; exact Or.inl hx)
        · exact x.property (by change x.val = a ∨ x.val = b; exact Or.inr hx)
      · rcases h with ⟨hx, _⟩ | ⟨_, hy⟩
        · exact x.property (by change x.val = a ∨ x.val = b; exact Or.inr hx)
        · exact y.property (by change y.val = a ∨ y.val = b; exact Or.inr hy)
      · rcases h with ⟨_, hy⟩ | ⟨hx, _⟩
        · exact y.property (by change y.val = a ∨ y.val = b; exact Or.inl hy)
        · exact x.property (by change x.val = a ∨ x.val = b; exact Or.inl hx)
  have hQ12_disj : Disjoint Q₁.walk.toSubgraph.edgeSet Q₂.walk.toSubgraph.edgeSet := by
    have hnd := happ.isTrail.edges_nodup
    rw [Walk.edges_append, List.nodup_append] at hnd
    have hPT := hT_disj_M P hPM
    rw [Set.disjoint_left]
    intro e h1 h2
    simp only [Q₁, Q₂, w1, w2, Walk.mem_edges_toSubgraph, Walk.edges_append, Walk.edges_cons,
      Walk.edges_nil, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h1 h2
    rcases h1 with hL | rfl | rfl
    · rcases h2 with rfl | hR
      · exact Set.disjoint_left.mp hPT
          (hspec ▸ (Walk.mem_edges_toSubgraph _).mpr ((Walk.edges_append pL pR).symm ▸
            List.mem_append_left _ hL)) (by simp)
      · exact hnd.2.2 e hL e hR rfl
    · rcases h2 with h | hR
      · rw [Sym2.eq_iff] at h
        rcases h with ⟨h1', _⟩ | ⟨_, h2'⟩
        · exact hbc.ne.symm h1'
        · exact hab.ne h2'
      · exact Set.disjoint_left.mp hPT
          (hspec ▸ (Walk.mem_edges_toSubgraph _).mpr ((Walk.edges_append pL pR).symm ▸
            List.mem_append_right _ hR)) (by simp)
    · rcases h2 with h | hR
      · rw [Sym2.eq_iff] at h
        rcases h with ⟨h1', _⟩ | ⟨h1', _⟩
        · exact hab.ne h1'
        · exact hca.ne.symm h1'
      · exact Set.disjoint_left.mp hPT
          (hspec ▸ (Walk.mem_edges_toSubgraph _).mpr ((Walk.edges_append pL pR).symm ▸
            List.mem_append_right _ hR)) (by simp)
  have hQ12_cov : Q₁.walk.toSubgraph.edgeSet ∪ Q₂.walk.toSubgraph.edgeSet =
      P.walk.toSubgraph.edgeSet ∪ {s(a, b), s(b, c), s(c, a)} := by
    rw [← hspec]
    ext e
    change e ∈ w1.toSubgraph.edgeSet ∨ e ∈ w2.toSubgraph.edgeSet ↔ _
    simp only [w1, w2, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff,
      Walk.mem_edges_toSubgraph, Walk.edges_append, Walk.edges_cons, Walk.edges_nil,
      List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro ((hL | rfl | rfl) | (rfl | hR))
      · exact Or.inl (Or.inl hL)
      · exact Or.inr (Or.inr (Or.inr rfl))
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inl (Or.inr hR)
    · rintro ((hL | hR) | (rfl | rfl | rfl))
      · exact Or.inl (Or.inl hL)
      · exact Or.inr (Or.inr hR)
      · exact Or.inl (Or.inr (Or.inr rfl))
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl (Or.inr (Or.inl rfl))
  have hQ12_ec : ∀ v : V, endCount [Q₁, Q₂] v = endCount [P] v + (if v = b then 2 else 0) := by
    intro v
    simp only [endCount_cons, endCount_nil, Q₁, Q₂]
    by_cases hvb : v = b
    · subst hvb; simp [hne1.symm, hne2]
    · by_cases hv1 : v = P.fst <;> by_cases hv2 : v = P.snd <;>
        simp [hvb, hv1, hv2, P.ne_ends, P.ne_ends.symm, hne1, hne2.symm]
  -- Replace `P` in `M` by `[Q₁, Q₂]`!
  have hrep : ∀ (K : List (PathPiece G)), PairwiseEdgeDisj K → P ∈ K →
      (∀ R ∈ K, Disjoint R.walk.toSubgraph.edgeSet {s(a, b), s(b, c), s(c, a)}) →
      ∃ K' : List (PathPiece G),
        PairwiseEdgeDisj K' ∧
        edgeUnion K' = edgeUnion K ∪ {s(a, b), s(b, c), s(c, a)} ∧
        K'.length = K.length + 1 ∧
        ∀ v : V, endCount K' v = endCount K v + (if v = b then 2 else 0) := by
    intro K hK hPK hKT
    induction K with
    | nil => simp at hPK
    | cons A B ih =>
      rw [PairwiseEdgeDisj, List.pairwise_cons] at hK
      rw [List.mem_cons] at hPK
      rcases hPK with rfl | hPB
      · refine ⟨Q₁ :: Q₂ :: B, ?_, ?_, by simp, ?_⟩
        · rw [PairwiseEdgeDisj, List.pairwise_cons]
          refine ⟨?_, List.pairwise_cons.mpr ⟨?_, hK.2⟩⟩
          · intro R hR
            rw [List.mem_cons] at hR
            rcases hR with rfl | hRB
            · exact hQ12_disj
            · have hu := Disjoint.union_left (hK.1 R hRB) (hKT R (List.mem_cons_of_mem _ hRB)).symm
              rw [← hQ12_cov] at hu
              exact hu.mono_left Set.subset_union_left
          · intro R hRB
            have hu := Disjoint.union_left (hK.1 R hRB) (hKT R (List.mem_cons_of_mem _ hRB)).symm
            rw [← hQ12_cov] at hu
            exact hu.mono_left Set.subset_union_right
        · rw [edgeUnion_cons, edgeUnion_cons, ← Set.union_assoc, hQ12_cov, edgeUnion_cons]
          ext e; simp only [Set.mem_union]; tauto
        · intro v
          have hv := hQ12_ec v
          simp only [endCount_cons, endCount_nil] at hv ⊢
          omega
      · obtain ⟨B', hB'_pd, hB'_u, hB'_len, hB'_ec⟩ :=
          ih hK.2 hPB (fun R hR => hKT R (List.mem_cons_of_mem _ hR))
        refine ⟨A :: B', ?_, ?_, by simp [hB'_len], ?_⟩
        · rw [PairwiseEdgeDisj, List.pairwise_cons]
          refine ⟨?_, hB'_pd⟩
          intro R hR
          rw [Set.disjoint_left]
          intro e heA heR
          have hm : e ∈ edgeUnion B ∪ {s(a, b), s(b, c), s(c, a)} :=
            hB'_u ▸ Set.mem_iUnion₂.mpr ⟨R, hR, heR⟩
          rcases hm with heB | heT
          · rcases Set.mem_iUnion₂.mp heB with ⟨S, hSB, heS⟩
            exact Set.disjoint_left.mp (hK.1 S hSB) heA heS
          · exact Set.disjoint_left.mp (hKT A List.mem_cons_self) heA heT
        · rw [edgeUnion_cons, edgeUnion_cons, hB'_u, Set.union_assoc]
        · intro v; simp only [endCount_cons, hB'_ec v]; omega
  obtain ⟨L, hL_pd, hL_u, hL_len, hL_ec⟩ := hrep M hM_pd hPM hT_disj_M
  have hM_u : edgeUnion M = G.edgeSet \ {s(a, b), s(b, c), s(c, a)} := by
    rw [edgeUnion_map, hclean₀.1.2]
    ext e
    simp only [Set.mem_image, Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨e₀, he₀, rfl⟩
      induction e₀ using Sym2.ind with
      | _ x y =>
        refine ⟨he₀, ?_⟩
        simp only [Sym2.map_mk, not_or]
        refine ⟨?_, ?_, ?_⟩
        · intro h; rw [Sym2.eq_iff] at h
          rcases h with ⟨hx, _⟩ | ⟨hx, _⟩
          · exact x.property (by change x.val = a ∨ x.val = b; exact Or.inl hx)
          · exact x.property (by change x.val = a ∨ x.val = b; exact Or.inr hx)
        · intro h; rw [Sym2.eq_iff] at h
          rcases h with ⟨hx, _⟩ | ⟨_, hy⟩
          · exact x.property (by change x.val = a ∨ x.val = b; exact Or.inr hx)
          · exact y.property (by change y.val = a ∨ y.val = b; exact Or.inr hy)
        · intro h; rw [Sym2.eq_iff] at h
          rcases h with ⟨_, hy⟩ | ⟨hx, _⟩
          · exact y.property (by change y.val = a ∨ y.val = b; exact Or.inl hy)
          · exact x.property (by change x.val = a ∨ x.val = b; exact Or.inl hx)
    · rintro ⟨heG, hnotT⟩
      induction e using Sym2.ind with
      | _ x y =>
        simp only [not_or] at hnotT
        have hxW : x ∈ W := by
          simp only [W, Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
          refine ⟨fun hxa => ?_, fun hxb => ?_⟩
          · subst hxa
            rcases ha_nb y heG with rfl | rfl
            · exact hnotT.1 rfl
            · exact hnotT.2.2 Sym2.eq_swap
          · subst hxb
            rcases hb_nb y heG with rfl | rfl
            · exact hnotT.1 Sym2.eq_swap
            · exact hnotT.2.1 rfl
        have hyW : y ∈ W := by
          simp only [W, Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
          refine ⟨fun hya => ?_, fun hyb => ?_⟩
          · subst hya
            rcases ha_nb x heG.symm with rfl | rfl
            · exact hnotT.1 Sym2.eq_swap
            · exact hnotT.2.2 rfl
          · subst hyb
            rcases hb_nb x heG.symm with rfl | rfl
            · exact hnotT.1 rfl
            · exact hnotT.2.1 Sym2.eq_swap
        exact ⟨s(⟨x, hxW⟩, ⟨y, hyW⟩), heG, rfl⟩
  have hL_edge : edgeUnion L = G.edgeSet := by
    rw [hL_u, hM_u, Set.sdiff_union_of_subset]
    intro e he
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at he
    rcases he with rfl | rfl | rfl
    · exact hab
    · exact hbc
    · exact hca
  have hM_zero_a : endCount M a = 0 := by
    unfold endCount; rw [List.countP_eq_zero]
    intro R hR; rcases List.mem_map.mp hR with ⟨R₀, _, rfl⟩
    intro hdec; rw [decide_eq_true_iff] at hdec; dsimp only [PathPiece.map] at hdec
    rcases hdec with h | h
    · exact R₀.fst.property (by change R₀.fst.val = a ∨ R₀.fst.val = b; exact Or.inl h.symm)
    · exact R₀.snd.property (by change R₀.snd.val = a ∨ R₀.snd.val = b; exact Or.inl h.symm)
  have hM_zero_b : endCount M b = 0 := by
    unfold endCount; rw [List.countP_eq_zero]
    intro R hR; rcases List.mem_map.mp hR with ⟨R₀, _, rfl⟩
    intro hdec; rw [decide_eq_true_iff] at hdec; dsimp only [PathPiece.map] at hdec
    rcases hdec with h | h
    · exact R₀.fst.property (by change R₀.fst.val = a ∨ R₀.fst.val = b; exact Or.inr h.symm)
    · exact R₀.snd.property (by change R₀.snd.val = a ∨ R₀.snd.val = b; exact Or.inr h.symm)
  have ha_deg2 : G.degree a = 2 := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have heq : G.neighborFinset a = {b, c} := by
      ext w; simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨ha_nb w, by rintro (rfl | rfl); exact hab; exact hca.symm⟩
    rw [heq, Finset.card_pair hbc.ne]
  have hb_deg2 : G.degree b = 2 := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have heq : G.neighborFinset b = {a, c} := by
      ext w; simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨hb_nb w, by rintro (rfl | rfl); exact hab.symm; exact hbc⟩
    rw [heq, Finset.card_pair hca.ne.symm]
  refine ⟨L, ⟨⟨hL_pd, hL_edge⟩, ?_, ?_⟩, by simpa [M] using hL_len⟩
  · intro v hv_odd
    have hva : v ≠ a := fun h => by subst h; rw [ha_deg2] at hv_odd; exact (Nat.not_odd_iff_even.mpr ⟨1, rfl⟩) hv_odd
    have hvb : v ≠ b := fun h => by subst h; rw [hb_deg2] at hv_odd; exact (Nat.not_odd_iff_even.mpr ⟨1, rfl⟩) hv_odd
    have hvW : v ∈ W := by simp [W, hva, hvb]
    have hMec : endCount M v = endCount L₀ ⟨v, hvW⟩ := endCount_map_apply emb hinj L₀ ⟨v, hvW⟩
    rw [hL_ec v, if_neg hvb, add_zero, hMec]
    have hodd_W : Odd ((G.induce W).degree ⟨v, hvW⟩) := by
      rw [hdeg_W ⟨v, hvW⟩]
      split_ifs with hvc
      · dsimp only at hvc; rw [hvc] at hv_odd; rcases hv_odd with ⟨r, hr⟩; exact ⟨r - 1, by omega⟩
      · exact hv_odd
    exact hclean₀.2.1 ⟨v, hvW⟩ hodd_W
  · intro v hv_ev
    by_cases hva : v = a
    · subst v; left; rw [hL_ec a, if_neg hab.ne, add_zero, hM_zero_a]
    · by_cases hvb : v = b
      · subst v; right; rw [hL_ec b, if_pos rfl, hM_zero_b]
      · have hvW : v ∈ W := by simp [W, hva, hvb]
        have hMec : endCount M v = endCount L₀ ⟨v, hvW⟩ := endCount_map_apply emb hinj L₀ ⟨v, hvW⟩
        rw [hL_ec v, if_neg hvb, add_zero, hMec]
        have hev_W : Even ((G.induce W).degree ⟨v, hvW⟩) := by
          rw [hdeg_W ⟨v, hvW⟩]
          split_ifs with hvc
          · dsimp only at hvc; rw [hvc] at hv_ev; rcases hv_ev with ⟨r, hr⟩; exact ⟨r - 1, by omega⟩
          · exact hv_ev
        exact hclean₀.2.2 ⟨v, hvW⟩ hev_W

/-! ## 3. ALL-`Δ` Even-Order `g ≤ 4` Classification -/

/-- Extract 4 distinct elements from a `Finset` of cardinality 4. -/
private lemma exists_four_elems {V : Type*} [DecidableEq V] {S : Finset V} (hS : S.card = 4) :
    ∃ a b c d : V,
      a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      S = {a, b, c, d} := by
  obtain ⟨a, ha⟩ := Finset.card_pos.mp (show 0 < S.card by omega)
  let S₁ := S.erase a
  have hS₁ : S₁.card = 3 := by rw [Finset.card_erase_of_mem ha]; omega
  obtain ⟨b, hb⟩ := Finset.card_pos.mp (show 0 < S₁.card by omega)
  let S₂ := S₁.erase b
  have hS₂ : S₂.card = 2 := by rw [Finset.card_erase_of_mem hb]; omega
  obtain ⟨c, hc⟩ := Finset.card_pos.mp (show 0 < S₂.card by omega)
  let S₃ := S₂.erase c
  have hS₃ : S₃.card = 1 := by rw [Finset.card_erase_of_mem hc]; omega
  obtain ⟨d, hd_eq⟩ := Finset.card_eq_one.mp hS₃
  have hd : d ∈ S₃ := by rw [hd_eq]; exact Finset.mem_singleton_self d
  have hd2 := Finset.mem_erase.mp hd
  have hd1 := Finset.mem_erase.mp hd2.2
  have hd0 := Finset.mem_erase.mp hd1.2
  have hc1 := Finset.mem_erase.mp hc
  have hc0 := Finset.mem_erase.mp hc1.2
  have hb0 := Finset.mem_erase.mp hb
  refine ⟨a, b, c, d, hb0.1.symm, hc0.1.symm, hd0.1.symm, hc1.1.symm, hd1.1.symm, hd2.1.symm, ?_⟩
  ext x
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro hx
    by_cases hxa : x = a; · exact Or.inl hxa
    have hx1 : x ∈ S₁ := Finset.mem_erase.mpr ⟨hxa, hx⟩
    by_cases hxb : x = b; · exact Or.inr (Or.inl hxb)
    have hx2 : x ∈ S₂ := Finset.mem_erase.mpr ⟨hxb, hx1⟩
    by_cases hxc : x = c; · exact Or.inr (Or.inr (Or.inl hxc))
    have hx3 : x ∈ S₃ := Finset.mem_erase.mpr ⟨hxc, hx2⟩
    rw [hd_eq, Finset.mem_singleton] at hx3
    exact Or.inr (Or.inr (Or.inr hx3))
  · rintro (rfl | rfl | rfl | rfl)
    · exact ha
    · exact hb0.2
    · exact hc0.2
    · exact hd0.2

/-- Clean absorption of an isolated triangle `{a, b, c}` + isolated vertex `d` when `V_E(G) = {a,b,c,d}`
and `c` has an odd neighbor `z ∉ {a, b, c, d}`! -/
private lemma clean_even_K3_plus_K1 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {a b c d z : V}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (heq : C1OrderedEvenMatching.evenVerts G = {a, b, c, d})
    (h_ab : G.Adj a b) (h_cz : G.Adj c z) (hz_odd : Odd (G.degree z))
    (hnot_ad : ¬G.Adj a d) (hnot_cd : ¬G.Adj c d) :
    ∃ L : List (PathPiece G), IsCleanDecomp G L ∧ L.length ≤ Fintype.card V / 2 := by
  classical
  have ha_ev : Even (G.degree a) :=
    (Finset.mem_filter.mp (show a ∈ C1OrderedEvenMatching.evenVerts G by rw [heq]; simp)).2
  have hb_ev : Even (G.degree b) :=
    (Finset.mem_filter.mp (show b ∈ C1OrderedEvenMatching.evenVerts G by rw [heq]; simp)).2
  have hc_ev : Even (G.degree c) :=
    (Finset.mem_filter.mp (show c ∈ C1OrderedEvenMatching.evenVerts G by rw [heq]; simp)).2
  have hd_ev : Even (G.degree d) :=
    (Finset.mem_filter.mp (show d ∈ C1OrderedEvenMatching.evenVerts G by rw [heq]; simp)).2
  have hz_ne_a : z ≠ a := fun h => (Nat.not_even_iff_odd.mpr hz_odd) (h ▸ ha_ev)
  have hz_ne_b : z ≠ b := fun h => (Nat.not_even_iff_odd.mpr hz_odd) (h ▸ hb_ev)
  have hz_ne_c : z ≠ c := h_cz.ne.symm
  have hz_ne_d : z ≠ d := fun h => (Nat.not_even_iff_odd.mpr hz_odd) (h ▸ hd_ev)
  let M : List (V × V) := [(a, b), (c, z)]
  have hM : IsDisjMatching G M := by
    refine ⟨?_, ?_⟩
    · intro q hq
      simp only [M, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl; exact h_ab; exact h_cz
    · intro i j hi hj hij
      simp only [M, List.length_cons, List.length_nil] at hi hj
      interval_cases i <;> interval_cases j
      · exact absurd rfl hij
      · exact ⟨hac, hz_ne_a.symm, hbc, hz_ne_b.symm⟩
      · exact ⟨hac.symm, hbc.symm, hz_ne_a, hz_ne_b⟩
      · exact absurd rfl hij
  let H := delEdges G (matchingEdgeSet M)
  have hH_le : H ≤ G := delEdges_le G _
  obtain ⟨hdeg_in, hdeg_out⟩ := degree_delEdges_matching G M hM
  have hpos_m : ∀ q ∈ M, 1 ≤ G.degree q.1 ∧ 1 ≤ G.degree q.2 := fun q hq =>
    ⟨deg_pos_of_adj' (hM.1 q hq), deg_pos_of_adj' (hM.1 q hq).symm⟩
  have hHz_ev : Even (H.degree z) := by
    have h1 : H.degree z + 1 = G.degree z := (hdeg_in (c, z) (by simp [M])).2
    have hp := (hpos_m (c, z) (by simp [M])).2
    rcases hz_odd with ⟨r, hr⟩; exact ⟨r, by omega⟩
  have hHd_ev : Even (H.degree d) := by
    have hout : ∀ q ∈ M, d ≠ q.1 ∧ d ≠ q.2 := by
      intro q hq; simp only [M, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl; exact ⟨had.symm, hbd.symm⟩; exact ⟨hcd.symm, hz_ne_d.symm⟩
    rwa [hdeg_out d hout]
  have hH_odd : ∀ v : V, v ≠ z → v ≠ d → Odd (H.degree v) := by
    intro v hvz hvd
    by_cases hva : v = a
    · subst v; have h1 : H.degree a + 1 = G.degree a := (hdeg_in (a, b) (by simp [M])).1
      have hp := (hpos_m (a, b) (by simp [M])).1
      rcases ha_ev with ⟨r, hr⟩; exact ⟨r - 1, by omega⟩
    · by_cases hvb : v = b
      · subst v; have h1 : H.degree b + 1 = G.degree b := (hdeg_in (a, b) (by simp [M])).2
        have hp := (hpos_m (a, b) (by simp [M])).2
        rcases hb_ev with ⟨r, hr⟩; exact ⟨r - 1, by omega⟩
      · by_cases hvc : v = c
        · subst v; have h1 : H.degree c + 1 = G.degree c := (hdeg_in (c, z) (by simp [M])).1
          have hp := (hpos_m (c, z) (by simp [M])).1
          rcases hc_ev with ⟨r, hr⟩; exact ⟨r - 1, by omega⟩
        · have hout : ∀ q ∈ M, v ≠ q.1 ∧ v ≠ q.2 := by
            intro q hq; simp only [M, List.mem_cons, List.not_mem_nil, or_false] at hq
            rcases hq with rfl | rfl; exact ⟨hva, hvb⟩; exact ⟨hvc, hvz⟩
          rw [hdeg_out v hout, ← Nat.not_even_iff_odd]
          intro hv_ev
          have hm : v ∈ C1OrderedEvenMatching.evenVerts G :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv_ev⟩
          rw [heq] at hm
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with rfl | rfl | rfl | rfl
          · exact hva rfl
          · exact hvb rfl
          · exact hvc rfl
          · exact hvd rfl
  -- Step 1: obtain `L₁` covering `H ∪ {s(c, z)}` with `L₁.length = n/2`, `ec(c) = 2, ec(z) = 1, ec(d) = 0`, all other = 1!
  have hstep1 : ∃ L₁ : List (PathPiece G),
      PairwiseEdgeDisj L₁ ∧
      L₁.length = Fintype.card V / 2 ∧
      edgeUnion L₁ = insert s(c, z) H.edgeSet ∧
      endCount L₁ c = 2 ∧ endCount L₁ d = 0 ∧
      ∀ v : V, v ≠ c → v ≠ d → endCount L₁ v = 1 := by
    have h2e := clean_two_even_choose_two H hz_ne_d hHz_ev hHd_ev hH_odd
    by_cases hz_pos : 0 < H.degree z
    · obtain ⟨L_H, hLH_dec, hLH_len, hLH_z, hLH_d, hLH_o⟩ := h2e.1 hz_pos
      let L₀ := L_H.map (PathPiece.map (homLe hH_le) (homLe_injective hH_le))
      have hL₀_pd : PairwiseEdgeDisj L₀ := hLH_dec.1.map _ _
      have hL₀_u : edgeUnion L₀ = H.edgeSet := by
        rw [edgeUnion_map, hLH_dec.2]
        ext e; simp only [Set.mem_image]
        constructor
        · rintro ⟨e₀, he₀, rfl⟩
          induction e₀ using Sym2.ind with | _ x y => exact he₀
        · intro he
          induction e using Sym2.ind with | _ x y => exact ⟨s(x, y), he, rfl⟩
      have hL₀_ec : ∀ v : V, endCount L₀ v = endCount L_H v :=
        fun v => endCount_map_apply (homLe hH_le) (homLe_injective hH_le) L_H v
      have hcz_not : s(c, z) ∉ edgeUnion L₀ := by
        rw [hL₀_u]; exact fun hm => hm.2 ⟨(c, z), by simp [M], rfl⟩
      have hz_pos_ec : 1 ≤ endCount L₀ z := by rw [hL₀_ec, hLH_z]; omega
      have hnb_c : ∀ w : V, s(c, w) ∈ edgeUnion L₀ → 1 ≤ endCount L₀ w := by
        intro w hw
        rw [hL₀_u] at hw
        have hw_ne_d : w ≠ d := fun h => hnot_cd (h ▸ hw.1)
        rw [hL₀_ec]
        by_cases hwz : w = z
        · subst hwz; rw [hLH_z]; omega
        · rw [hLH_o w hwz hw_ne_d]
      obtain ⟨L₁, hL₁_len, hL₁_pd, hL₁_u, hL₁_c, hL₁_z, hL₁_o⟩ :=
        local_absorb_uncovered_edge L₀ hL₀_pd c z h_cz hcz_not hz_pos_ec hnb_c
      refine ⟨L₁, hL₁_pd, by simpa [L₀, hLH_len] using hL₁_len, by rwa [hL₀_u] at hL₁_u,
        ?_, ?_, ?_⟩
      · rw [hL₁_c, hL₀_ec, hLH_o c hz_ne_c.symm hcd]
      · rw [hL₁_o d hcd.symm hz_ne_d.symm, hL₀_ec, hLH_d]
      · intro v hvc hvd
        by_cases hvz : v = z
        · subst hvz; rw [hL₀_ec, hLH_z] at hL₁_z; omega
        · rw [hL₁_o v hvc hvz, hL₀_ec, hLH_o v hvz hvd]
    · have hz0 : H.degree z = 0 := by omega
      obtain ⟨L_H, hLH_dec, hLH_len, hLH_z, hLH_d, hLH_o⟩ := h2e.2 hz0
      let L₀ := L_H.map (PathPiece.map (homLe hH_le) (homLe_injective hH_le))
      have hL₀_pd : PairwiseEdgeDisj L₀ := hLH_dec.1.map _ _
      have hL₀_u : edgeUnion L₀ = H.edgeSet := by
        rw [edgeUnion_map, hLH_dec.2]
        ext e; simp only [Set.mem_image]
        constructor
        · rintro ⟨e₀, he₀, rfl⟩
          induction e₀ using Sym2.ind with | _ x y => exact he₀
        · intro he
          induction e using Sym2.ind with | _ x y => exact ⟨s(x, y), he, rfl⟩
      have hL₀_ec : ∀ v : V, endCount L₀ v = endCount L_H v :=
        fun v => endCount_map_apply (homLe hH_le) (homLe_injective hH_le) L_H v
      let Pcz : PathPiece G := ⟨c, z, Walk.cons h_cz Walk.nil,
        Walk.IsPath.cons Walk.IsPath.nil (by simp [h_cz.ne]), h_cz.ne⟩
      have hPcz_e : Pcz.walk.toSubgraph.edgeSet = {s(c, z)} := by ext e; simp [Pcz]
      refine ⟨Pcz :: L₀, ?_, by simp [L₀]; omega, ?_, ?_, ?_, ?_⟩
      · rw [PairwiseEdgeDisj, List.pairwise_cons]
        refine ⟨?_, hL₀_pd⟩
        intro R hR
        rw [hPcz_e, Set.disjoint_singleton_left]
        intro hmem
        have hm : s(c, z) ∈ H.edgeSet := hL₀_u ▸ Set.mem_iUnion₂.mpr ⟨R, hR, hmem⟩
        exact hm.2 ⟨(c, z), by simp [M], rfl⟩
      · rw [edgeUnion_cons, hPcz_e, hL₀_u, Set.singleton_union]
      · simp only [endCount_cons, Pcz, true_or, ↓reduceIte, hL₀_ec, hLH_o c hz_ne_c.symm hcd]
      · simp only [endCount_cons, Pcz, hcd.symm, hz_ne_d.symm, or_self, ↓reduceIte, add_zero,
          hL₀_ec, hLH_d]
      · intro v hvc hvd
        by_cases hvz : v = z
        · subst hvz; simp only [endCount_cons, Pcz, or_true, ↓reduceIte, hL₀_ec, hLH_z]
        · simp only [endCount_cons, Pcz, hvc, hvz, or_self, ↓reduceIte, hL₀_ec,
            hLH_o v hvz hvd]
  -- Step 2: Absorb `s(a, b)` at pivot `a` into `L₁`!
  obtain ⟨L₁, hL₁_pd, hL₁_len, hL₁_u, hL₁_c, hL₁_d, hL₁_o⟩ := hstep1
  have hab_not : s(a, b) ∉ edgeUnion L₁ := by
    rw [hL₁_u, Set.mem_insert_iff]
    rintro (heq | hm)
    · rw [Sym2.eq_iff] at heq
      rcases heq with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact hac h1
      · exact hz_ne_a.symm h1
    · exact hm.2 ⟨(a, b), by simp [M], rfl⟩
  have hb_pos : 1 ≤ endCount L₁ b := by rw [hL₁_o b hbc hbd]
  have hnb_a : ∀ w : V, s(a, w) ∈ edgeUnion L₁ → 1 ≤ endCount L₁ w := by
    intro w hw
    have hadj : G.Adj a w := by
      rw [hL₁_u, Set.mem_insert_iff] at hw
      rcases hw with heq | hm
      · rw [Sym2.eq_iff] at heq
        rcases heq with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact (hac h1).elim
        · exact (hz_ne_a.symm h1).elim
      · exact hm.1
    have hw_ne_d : w ≠ d := fun h => hnot_ad (h ▸ hadj)
    by_cases hwc : w = c
    · subst hwc; rw [hL₁_c]; omega
    · rw [hL₁_o w hwc hw_ne_d]
  obtain ⟨L₂, hL₂_len, hL₂_pd, hL₂_u, hL₂_a, hL₂_b, hL₂_o⟩ :=
    local_absorb_uncovered_edge L₁ hL₁_pd a b h_ab hab_not hb_pos hnb_a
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
  refine ⟨L₂, ⟨⟨hL₂_pd, hL₂_edge⟩, ?_, ?_⟩, by omega⟩
  · intro v hv_odd
    have hnot_ev : v ∉ C1OrderedEvenMatching.evenVerts G := fun hm =>
      (Nat.not_even_iff_odd.mpr hv_odd) (Finset.mem_filter.mp hm).2
    rw [heq] at hnot_ev
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot_ev
    rw [hL₂_o v hnot_ev.1 hnot_ev.2.1, hL₁_o v hnot_ev.2.2.1 hnot_ev.2.2.2]
  · intro v hv_ev
    have hm : v ∈ C1OrderedEvenMatching.evenVerts G :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv_ev⟩
    rw [heq] at hm
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with h | h | h | h
    · rw [h]; right; rw [hL₂_a, hL₁_o a hac had]
    · rw [h]; left; rw [hL₁_o b hbc hbd] at hL₂_b; omega
    · rw [h]; right; rw [hL₂_o c hac.symm hbc.symm, hL₁_c]
    · rw [h]; left; rw [hL₂_o d had.symm hbd.symm, hL₁_d]

/-- Parity of `(evenVerts G).card`: when `Fintype.card V` is even, `(evenVerts G).card` is even! -/
private lemma even_card_evenVerts_of_even_card {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (heven : Even (Fintype.card V)) :
    Even (C1OrderedEvenMatching.evenVerts G).card := by
  have hsum : Even (∑ v : V, G.degree v) := by
    rw [G.sum_degrees_eq_twice_card_edges]; exact ⟨G.edgeFinset.card, by ring⟩
  let E := C1OrderedEvenMatching.evenVerts G
  let O := Finset.univ.filter (fun v : V => Odd (G.degree v))
  have hdisj : Disjoint E O := by
    rw [Finset.disjoint_left]
    intro v hvE hvO
    exact (Nat.not_even_iff_odd.mpr (Finset.mem_filter.mp hvO).2) (Finset.mem_filter.mp hvE).2
  have hunion : E ∪ O = Finset.univ := by
    ext v; simp only [E, O, C1OrderedEvenMatching.evenVerts, Finset.mem_union, Finset.mem_filter,
      Finset.mem_univ, true_and, iff_true]
    exact Nat.even_or_odd (G.degree v)
  have hcard : E.card + O.card = Fintype.card V := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ]
  have hsum_split : (∑ v ∈ E, G.degree v) + (∑ v ∈ O, G.degree v) = ∑ v : V, G.degree v := by
    rw [← Finset.sum_union hdisj, hunion]
  have hE_mod : (∑ v ∈ E, G.degree v) % 2 = 0 := by
    have hmod : ∀ s : Finset V, (∀ v ∈ s, Even (G.degree v)) → (∑ v ∈ s, G.degree v) % 2 = 0 := by
      intro s
      induction s using Finset.induction_on with
      | empty => intro _; simp
      | @insert a s ha ih =>
        intro hall
        rw [Finset.sum_insert ha]
        rcases hall a (Finset.mem_insert_self a s) with ⟨k, hk⟩
        have hs := ih (fun v hv => hall v (Finset.mem_insert_of_mem hv))
        omega
    exact hmod E (fun v hv => (Finset.mem_filter.mp hv).2)
  have hO_mod : (∑ v ∈ O, G.degree v) % 2 = O.card % 2 := by
    have hmod : ∀ s : Finset V, (∀ v ∈ s, Odd (G.degree v)) → (∑ v ∈ s, G.degree v) % 2 = s.card % 2 := by
      intro s
      induction s using Finset.induction_on with
      | empty => intro _; simp
      | @insert a s ha ih =>
        intro hall
        rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
        rcases hall a (Finset.mem_insert_self a s) with ⟨k, hk⟩
        have hs := ih (fun v hv => hall v (Finset.mem_insert_of_mem hv))
        omega
    exact hmod O (fun v hv => (Finset.mem_filter.mp hv).2)
  rcases hsum with ⟨m, hm⟩
  rcases heven with ⟨k, hk⟩
  have hmod_tot : ((∑ v ∈ E, G.degree v) + (∑ v ∈ O, G.degree v)) % 2 = 0 := by
    rw [hsum_split]; omega
  have hO_even : O.card % 2 = 0 := by omega
  change Even E.card
  exact Nat.even_iff.mpr (by omega)

/-- Any graph with `(evenVerts G).card ≤ 2` satisfies `IsEvenForest G`. -/
private lemma isEvenForest_of_card_le_two {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (h2 : (C1OrderedEvenMatching.evenVerts G).card ≤ 2) :
    IsEvenForest G := by
  intro v c hc
  have hlen3 : 3 ≤ c.length := hc.three_le_length
  have hsub : c.support.tail.toFinset ⊆ C1OrderedEvenMatching.evenVerts G := by
    intro x hx
    rw [List.mem_toFinset] at hx
    have hx_sup : x ∈ c.support := List.mem_of_mem_tail hx
    have hcons : c.support = v :: c.support.tail := (Walk.cons_tail_support c).symm
    cases hc_eq : c with
    | nil => exact (hc.ne_nil hc_eq).elim
    | @cons _ w _ hadj q =>
      rw [hc_eq] at hx_sup
      rw [Walk.support_cons, List.mem_cons] at hx_sup
      rcases hx_sup with rfl | hxq
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj.2.1⟩
      · -- every vertex in `q.support` is incident to an edge of `q` (or is `w`)!
        cases hq_eq : q with
        | nil =>
          simp only [hq_eq, Walk.support_nil, List.mem_singleton] at hxq
          subst hxq; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj.2.2⟩
        | @cons _ w₂ _ hadj2 q2 =>
          -- walk along `q` to find an edge incident to `x`:
          have hmem_ev : ∀ {a b : V} (p : (evenSubgraph G).Walk a b),
              ¬p.Nil → ∀ z ∈ p.support, Even (G.degree z) := by
            intro a b p hne z hz
            induction p with
            | nil => exact (hne Walk.Nil.nil).elim
            | @cons u₁ u₂ _ h12 r ih =>
              rw [Walk.support_cons, List.mem_cons] at hz
              rcases hz with rfl | hzr
              · exact h12.2.1
              · cases r with
                | nil =>
                  simp only [Walk.support_nil, List.mem_singleton] at hzr
                  subst hzr; exact h12.2.2
                | cons h23 r' =>
                  exact ih (by intro hn; cases hn) hzr
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            hmem_ev q (by rw [hq_eq]; intro hn; cases hn) x hxq⟩
  have hcard := Finset.card_le_card hsub
  rw [List.toFinset_card_of_nodup hc.support_nodup, List.length_tail, Walk.length_support,
    Nat.add_sub_cancel] at hcard
  omega

/-- Helper for `clean_even_g_le_four_ne_K4`: if `x` has a unique even neighbor `y` when `g = 4`,
`leaf_even_edge_clean_absorb` + `pyber_1996_clean` finishes immediately. -/
private lemma clean_even_g4_leaf {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hcard4 : (C1OrderedEvenMatching.evenVerts G).card = 4)
    {x y : V} (hyx : G.Adj y x) (hy_ev : Even (G.degree y)) (hx_ev : Even (G.degree x))
    (huniq : ∀ z : V, G.Adj x z → Even (G.degree z) → z = y) :
    ∃ L : List (PathPiece G), IsCleanDecomp G L ∧ L.length ≤ Fintype.card V / 2 := by
  classical
  have hleaf : IsEvenLeaf G x y := isEvenLeaf_of_uniq_even G hyx hy_ev hx_ev huniq
  let H' := delEdges G {s(y, x)}
  obtain ⟨hdy, hdx, hdout⟩ := degree_delEdge G hleaf.1
  change H'.degree y + 1 = G.degree y at hdy
  change H'.degree x + 1 = G.degree x at hdx
  have hpx : 1 ≤ G.degree x := deg_pos_of_adj' hleaf.1.symm
  have hpy : 1 ≤ G.degree y := deg_pos_of_adj' hleaf.1
  have hev_H' : C1OrderedEvenMatching.evenVerts H' =
      ((C1OrderedEvenMatching.evenVerts G).erase y).erase x := by
    ext v
    simp only [C1OrderedEvenMatching.evenVerts, Finset.mem_erase, Finset.mem_filter,
      Finset.mem_univ, true_and]
    by_cases hvx : v = x
    · subst v; rcases hleaf.2.2.1 with ⟨r, hr⟩
      have : ¬Even (H'.degree x) := by rintro ⟨m, hm⟩; omega
      simp [this]
    · by_cases hvy : v = y
      · subst v; rcases hleaf.2.1 with ⟨r, hr⟩
        have : ¬Even (H'.degree y) := by rintro ⟨m, hm⟩; omega
        simp [this]
      · rw [hdout v hvy hvx]; simp [hvx, hvy]
  have hcard2 : (C1OrderedEvenMatching.evenVerts H').card ≤ 2 := by
    have hy_mem : y ∈ C1OrderedEvenMatching.evenVerts G :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ y, hleaf.2.1⟩
    have hx_mem : x ∈ (C1OrderedEvenMatching.evenVerts G).erase y :=
      Finset.mem_erase.mpr ⟨hleaf.1.ne.symm, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hleaf.2.2.1⟩⟩
    rw [hev_H', Finset.card_erase_of_mem hx_mem, Finset.card_erase_of_mem hy_mem]
    omega
  obtain ⟨L', hclean', hlen'⟩ := pyber_1996_clean H' (isEvenForest_of_card_le_two H' hcard2)
  obtain ⟨L, hclean, hlen, _, _, _⟩ := leaf_even_edge_clean_absorb G hleaf hclean'
  exact ⟨L, hclean, hlen ▸ hlen'⟩

/-- Helper for `clean_even_g_le_four_ne_K4`: isolated triangle `{x, y, w}` + isolated vertex `q`
in `G[V_E]` (with `G` connected). -/
private lemma clean_even_g4_tri_isolated {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hconn : G.Connected)
    {x y w q : V}
    (hxy : x ≠ y) (hxw : x ≠ w) (hxq : x ≠ q) (hyw : y ≠ w) (hyq : y ≠ q) (hwq : w ≠ q)
    (heq4 : C1OrderedEvenMatching.evenVerts G = {x, y, w, q})
    (h_xy : G.Adj x y) (h_yw : G.Adj y w) (h_wx : G.Adj w x)
    (hnxq : ¬G.Adj x q) (hnyq : ¬G.Adj y q) (hnwq : ¬G.Adj w q) :
    ∃ L : List (PathPiece G), IsCleanDecomp G L ∧ L.length ≤ Fintype.card V / 2 := by
  classical
  obtain ⟨walk⟩ := hconn x q
  have hexit : ∃ u ∈ ({x, y, w} : Finset V), ∃ z : V, z ∉ ({x, y, w} : Finset V) ∧ G.Adj u z := by
    have hwalk_exit : ∀ {s t : V} (p : G.Walk s t),
        s ∈ ({x, y, w} : Finset V) → t ∉ ({x, y, w} : Finset V) →
        ∃ u ∈ ({x, y, w} : Finset V), ∃ z : V, z ∉ ({x, y, w} : Finset V) ∧ G.Adj u z := by
      intro s t p
      induction p with
      | nil => intro hs ht; exact (ht hs).elim
      | @cons u₁ u₂ _ h12 r ih =>
        intro hu₁ ht
        by_cases hu₂ : u₂ ∈ ({x, y, w} : Finset V)
        · exact ih hu₂ ht
        · exact ⟨u₁, hu₁, u₂, hu₂, h12⟩
    exact hwalk_exit walk (by simp) (by simp [hxq.symm, hyq.symm, hwq.symm])
  rcases hexit with ⟨u, huT, z, hz_notT, huz⟩
  have hz_ne_q : z ≠ q := by
    intro hzq; subst hzq
    simp only [Finset.mem_insert, Finset.mem_singleton] at huT
    rcases huT with rfl | rfl | rfl
    · exact hnxq huz
    · exact hnyq huz
    · exact hnwq huz
  have hz_odd : Odd (G.degree z) := by
    rw [← Nat.not_even_iff_odd]; intro hz_ev
    have hm : z ∈ C1OrderedEvenMatching.evenVerts G := Finset.mem_filter.mpr ⟨Finset.mem_univ z, hz_ev⟩
    rw [heq4] at hm
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm hz_notT
    push Not at hz_notT
    rcases hm with rfl | rfl | rfl | rfl
    · exact hz_notT.1 rfl
    · exact hz_notT.2.1 rfl
    · exact hz_notT.2.2 rfl
    · exact hz_ne_q rfl
  simp only [Finset.mem_insert, Finset.mem_singleton] at huT
  rcases huT with rfl | rfl | rfl
  · have hperm : C1OrderedEvenMatching.evenVerts G = {y, w, u, q} := by
      rw [heq4]; ext v; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
    exact clean_even_K3_plus_K1 G hyw hxy.symm hyq hxw.symm hwq hxq hperm h_yw huz hz_odd hnyq hnxq
  · have hperm : C1OrderedEvenMatching.evenVerts G = {x, w, u, q} := by
      rw [heq4]; ext v; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
    exact clean_even_K3_plus_K1 G hxw hxy hxq hyw.symm hwq hyq hperm h_wx.symm huz hz_odd hnxq hnyq
  · exact clean_even_K3_plus_K1 G hxy hxw hxq hyw hyq hwq heq4 h_xy huz hz_odd hnxq hnwq

/-- Helper for `clean_even_g_le_four_ne_K4`: `C_4` or `K_4 - e` diamond (`a, d` non-adjacent,
both adjacent to `b, c`). -/
private lemma clean_even_g4_C4_or_diamond {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {a b c d : V}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (ha_ev : Even (G.degree a)) (hb_ev : Even (G.degree b))
    (hc_ev : Even (G.degree c)) (hd_ev : Even (G.degree d))
    (hev_mem4 : ∀ z : V, Even (G.degree z) → z = a ∨ z = b ∨ z = c ∨ z = d)
    (h_ab : G.Adj a b) (h_dc : G.Adj d c) (hnot_ad : ¬G.Adj a d) :
    ∃ L : List (PathPiece G), IsCleanDecomp G L ∧ L.length ≤ Fintype.card V / 2 := by
  classical
  have hnot_da : ¬G.Adj d a := fun h => hnot_ad h.symm
  let M : List (V × V) := [(b, a), (d, c)]
  have hM : IsDisjMatching G M := by
    refine ⟨?_, ?_⟩
    · intro q hq; simp only [M, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl; exact h_ab.symm; exact h_dc
    · intro i j hi hj hij
      simp only [M, List.length_cons, List.length_nil] at hi hj
      interval_cases i <;> interval_cases j
      · exact absurd rfl hij
      · exact ⟨hbd, hbc, had, hac⟩
      · exact ⟨hbd.symm, had.symm, hbc.symm, hac.symm⟩
      · exact absurd rfl hij
  let H' := delEdges G (matchingEdgeSet M)
  obtain ⟨hdeg_in, hdeg_out⟩ := degree_delEdges_matching G M hM
  have hH'_odd : ∀ v : V, Odd (H'.degree v) := by
    intro v
    have hpos_m : ∀ q ∈ M, 1 ≤ G.degree q.1 ∧ 1 ≤ G.degree q.2 := fun q hq =>
      ⟨deg_pos_of_adj' (hM.1 q hq), deg_pos_of_adj' (hM.1 q hq).symm⟩
    by_cases hvb : v = b
    · subst v; have h1 : H'.degree b + 1 = G.degree b := (hdeg_in (b, a) (by simp [M])).1
      have hp := (hpos_m (b, a) (by simp [M])).1; rcases hb_ev with ⟨r, hr⟩; exact ⟨r - 1, by omega⟩
    · by_cases hva : v = a
      · subst v; have h1 : H'.degree a + 1 = G.degree a := (hdeg_in (b, a) (by simp [M])).2
        have hp := (hpos_m (b, a) (by simp [M])).2; rcases ha_ev with ⟨r, hr⟩; exact ⟨r - 1, by omega⟩
      · by_cases hvd : v = d
        · subst v; have h1 : H'.degree d + 1 = G.degree d := (hdeg_in (d, c) (by simp [M])).1
          have hp := (hpos_m (d, c) (by simp [M])).1; rcases hd_ev with ⟨r, hr⟩; exact ⟨r - 1, by omega⟩
        · by_cases hvc : v = c
          · subst v; have h1 : H'.degree c + 1 = G.degree c := (hdeg_in (d, c) (by simp [M])).2
            have hp := (hpos_m (d, c) (by simp [M])).2; rcases hc_ev with ⟨r, hr⟩; exact ⟨r - 1, by omega⟩
          · have hout : ∀ q ∈ M, v ≠ q.1 ∧ v ≠ q.2 := by
              intro q hq; simp only [M, List.mem_cons, List.not_mem_nil, or_false] at hq
              rcases hq with rfl | rfl; exact ⟨hvb, hva⟩; exact ⟨hvd, hvc⟩
            rw [hdeg_out v hout, ← Nat.not_even_iff_odd]; intro hv_ev
            rcases hev_mem4 v hv_ev with rfl | rfl | rfl | rfl
            · exact hva rfl
            · exact hvb rfl
            · exact hvc rfl
            · exact hvd rfl
  obtain ⟨L', hL'_dec, hL'_len, hL'_ec⟩ := lovasz_all_odd_list H' hH'_odd
  have hclean' : IsCleanDecomp H' L' :=
    ⟨hL'_dec, fun v _ => hL'_ec v, fun v hv => (Nat.not_even_iff_odd.mpr (hH'_odd v) hv).elim⟩
  obtain ⟨L, hclean, hlen⟩ :=
    clean_absorb_diamond_in_even G ha_ev hb_ev hc_ev hd_ev hab hac had hbc hbd hcd
      h_ab.symm h_dc hnot_da
      (fun z hbz hz_ev => by
        rcases hev_mem4 z hz_ev with rfl | rfl | rfl | rfl
        · exact Or.inl rfl
        · exact (hbz.ne rfl).elim
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl))
      (fun z hdz hz_ev => by
        rcases hev_mem4 z hz_ev with rfl | rfl | rfl | rfl
        · exact (hnot_da hdz).elim
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact (hdz.ne rfl).elim)
      hclean'
  exact ⟨L, hclean, by omega⟩

/-- **ALL-`Δ` Even-Order `g ≤ 4` Theorem (`clean_even_g_le_four_ne_K4`):**
For EVERY connected finite simple graph `G` (ARBITRARY `Δ`!) on EVEN order with
`(C1OrderedEvenMatching.evenVerts G).card ≤ 4` and `G[V_E] ≠ K_4`, `G` admits a **clean** pure
path decomposition `L` with `L.length ≤ Fintype.card V / 2`! -/
theorem clean_even_g_le_four_ne_K4 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hconn : G.Connected) (heven : Even (Fintype.card V))
    (hg4 : (C1OrderedEvenMatching.evenVerts G).card ≤ 4)
    (hneK4 : (C1OrderedEvenMatching.evenVerts G).card = 4 →
      ∃ u ∈ C1OrderedEvenMatching.evenVerts G, ∃ v ∈ C1OrderedEvenMatching.evenVerts G,
        u ≠ v ∧ ¬G.Adj u v) :
    ∃ L : List (PathPiece G), IsCleanDecomp G L ∧ L.length ≤ Fintype.card V / 2 := by
  classical
  have hg_ev : Even (C1OrderedEvenMatching.evenVerts G).card :=
    even_card_evenVerts_of_even_card G heven
  by_cases hg2 : (C1OrderedEvenMatching.evenVerts G).card ≤ 2
  · exact pyber_1996_clean G (isEvenForest_of_card_le_two G hg2)
  have hcard4 : (C1OrderedEvenMatching.evenVerts G).card = 4 := by
    rcases hg_ev with ⟨m, hm⟩; omega
  obtain ⟨u₀, hu₀, v₀, hv₀, huv₀, hnot_uv₀⟩ := hneK4 hcard4
  let S₂ := ((C1OrderedEvenMatching.evenVerts G).erase u₀).erase v₀
  have hS₂_card : S₂.card = 2 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨huv₀.symm, hv₀⟩),
      Finset.card_erase_of_mem hu₀]; omega
  obtain ⟨b, hb_S₂⟩ := Finset.card_pos.mp (show 0 < S₂.card by omega)
  let S₁ := S₂.erase b
  have hS₁_card : S₁.card = 1 := by rw [Finset.card_erase_of_mem hb_S₂]; omega
  obtain ⟨c, hc_eq⟩ := Finset.card_eq_one.mp hS₁_card
  have hc_S₁ : c ∈ S₁ := by rw [hc_eq]; exact Finset.mem_singleton_self c
  have hc_ne_b : c ≠ b := (Finset.mem_erase.mp hc_S₁).1
  have hc_S₂ : c ∈ S₂ := (Finset.mem_erase.mp hc_S₁).2
  have hb_ne_v : b ≠ v₀ := (Finset.mem_erase.mp hb_S₂).1
  have hb_ne_u : b ≠ u₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hb_S₂).2).1
  have hb_ev_mem : b ∈ C1OrderedEvenMatching.evenVerts G :=
    (Finset.mem_erase.mp (Finset.mem_erase.mp hb_S₂).2).2
  have hc_ne_v : c ≠ v₀ := (Finset.mem_erase.mp hc_S₂).1
  have hc_ne_u : c ≠ u₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hc_S₂).2).1
  have hc_ev_mem : c ∈ C1OrderedEvenMatching.evenVerts G :=
    (Finset.mem_erase.mp (Finset.mem_erase.mp hc_S₂).2).2
  let a := u₀
  let d := v₀
  have hab : a ≠ b := hb_ne_u.symm
  have hac : a ≠ c := hc_ne_u.symm
  have had : a ≠ d := huv₀
  have hbc : b ≠ c := hc_ne_b.symm
  have hbd : b ≠ d := hb_ne_v
  have hcd : c ≠ d := hc_ne_v
  have hnot_ad : ¬G.Adj a d := hnot_uv₀
  have heq : C1OrderedEvenMatching.evenVerts G = {a, b, c, d} := by
    ext x
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hx
      by_cases hxa : x = a; · exact Or.inl hxa
      by_cases hxd : x = d; · exact Or.inr (Or.inr (Or.inr hxd))
      have hx2 : x ∈ S₂ := Finset.mem_erase.mpr ⟨hxd, Finset.mem_erase.mpr ⟨hxa, hx⟩⟩
      by_cases hxb : x = b; · exact Or.inr (Or.inl hxb)
      have hx1 : x ∈ S₁ := Finset.mem_erase.mpr ⟨hxb, hx2⟩
      rw [hc_eq, Finset.mem_singleton] at hx1
      exact Or.inr (Or.inr (Or.inl hx1))
    · rintro (rfl | rfl | rfl | rfl)
      · exact hu₀
      · exact hb_ev_mem
      · exact hc_ev_mem
      · exact hv₀
  have ha_ev : Even (G.degree a) := (Finset.mem_filter.mp hu₀).2
  have hb_ev : Even (G.degree b) := (Finset.mem_filter.mp hb_ev_mem).2
  have hc_ev : Even (G.degree c) := (Finset.mem_filter.mp hc_ev_mem).2
  have hd_ev : Even (G.degree d) := (Finset.mem_filter.mp hv₀).2
  have hev_mem4 : ∀ z : V, Even (G.degree z) → z = a ∨ z = b ∨ z = c ∨ z = d := by
    intro z hz
    have hm : z ∈ C1OrderedEvenMatching.evenVerts G := Finset.mem_filter.mpr ⟨Finset.mem_univ z, hz⟩
    rw [heq] at hm; simpa using hm
  by_cases h_ab : G.Adj a b
  · by_cases h_ac : G.Adj a c
    · by_cases h_db : G.Adj d b
      · by_cases h_dc : G.Adj d c
        · exact clean_even_g4_C4_or_diamond G hab hac had hbc hbd hcd
            ha_ev hb_ev hc_ev hd_ev hev_mem4 h_ab h_dc hnot_ad
        · refine clean_even_g4_leaf G hcard4 h_db.symm hb_ev hd_ev fun z hdz hz_ev => ?_
          rcases hev_mem4 z hz_ev with rfl | rfl | rfl | rfl
          · exact (hnot_ad hdz.symm).elim
          · rfl
          · exact (h_dc hdz).elim
          · exact (hdz.ne rfl).elim
      · by_cases h_dc : G.Adj d c
        · refine clean_even_g4_leaf G hcard4 h_dc.symm hc_ev hd_ev fun z hdz hz_ev => ?_
          rcases hev_mem4 z hz_ev with rfl | rfl | rfl | rfl
          · exact (hnot_ad hdz.symm).elim
          · exact (h_db hdz).elim
          · rfl
          · exact (hdz.ne rfl).elim
        · by_cases h_bc : G.Adj b c
          · exact clean_even_g4_tri_isolated G hconn hab hac had hbc hbd hcd heq
              h_ab h_bc h_ac.symm hnot_ad (fun h => h_db h.symm) (fun h => h_dc h.symm)
          · refine clean_even_g4_leaf G hcard4 h_ab ha_ev hb_ev fun z hbz hz_ev => ?_
            rcases hev_mem4 z hz_ev with rfl | rfl | rfl | rfl
            · rfl
            · exact (hbz.ne rfl).elim
            · exact (h_bc hbz).elim
            · exact (h_db hbz.symm).elim
    · refine clean_even_g4_leaf G hcard4 h_ab.symm hb_ev ha_ev fun z haz hz_ev => ?_
      rcases hev_mem4 z hz_ev with rfl | rfl | rfl | rfl
      · exact (haz.ne rfl).elim
      · rfl
      · exact (h_ac haz).elim
      · exact (hnot_ad haz).elim
  · by_cases h_ac : G.Adj a c
    · refine clean_even_g4_leaf G hcard4 h_ac.symm hc_ev ha_ev fun z haz hz_ev => ?_
      rcases hev_mem4 z hz_ev with rfl | rfl | rfl | rfl
      · exact (haz.ne rfl).elim
      · exact (h_ab haz).elim
      · rfl
      · exact (hnot_ad haz).elim
    · by_cases h_db : G.Adj d b
      · by_cases h_dc : G.Adj d c
        · by_cases h_bc : G.Adj b c
          · have heq' : C1OrderedEvenMatching.evenVerts G = {d, b, c, a} := by
              rw [heq]; ext v; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
            exact clean_even_g4_tri_isolated G hconn hbd.symm hcd.symm had.symm hbc hab.symm hac.symm
              heq' h_db h_bc h_dc.symm (fun h => hnot_ad h.symm) (fun h => h_ab h.symm) (fun h => h_ac h.symm)
          · refine clean_even_g4_leaf G hcard4 h_db hd_ev hb_ev fun z hbz hz_ev => ?_
            rcases hev_mem4 z hz_ev with rfl | rfl | rfl | rfl
            · exact (h_ab hbz.symm).elim
            · exact (hbz.ne rfl).elim
            · exact (h_bc hbz).elim
            · rfl
        · refine clean_even_g4_leaf G hcard4 h_db.symm hb_ev hd_ev fun z hdz hz_ev => ?_
          rcases hev_mem4 z hz_ev with rfl | rfl | rfl | rfl
          · exact (hnot_ad hdz.symm).elim
          · rfl
          · exact (h_dc hdz).elim
          · exact (hdz.ne rfl).elim
      · by_cases h_dc : G.Adj d c
        · refine clean_even_g4_leaf G hcard4 h_dc.symm hc_ev hd_ev fun z hdz hz_ev => ?_
          rcases hev_mem4 z hz_ev with rfl | rfl | rfl | rfl
          · exact (hnot_ad hdz.symm).elim
          · exact (h_db hdz).elim
          · rfl
          · exact (hdz.ne rfl).elim
        · by_cases h_bc : G.Adj b c
          · refine clean_even_g4_leaf G hcard4 h_bc.symm hc_ev hb_ev fun z hbz hz_ev => ?_
            rcases hev_mem4 z hz_ev with rfl | rfl | rfl | rfl
            · exact (h_ab hbz.symm).elim
            · exact (hbz.ne rfl).elim
            · rfl
            · exact (h_db hbz.symm).elim
          · refine pyber_1996_clean_indep G ?_
            intro u v huv hu_ev
            rw [← Nat.not_even_iff_odd]; intro hv_ev
            rcases hev_mem4 u hu_ev with rfl | rfl | rfl | rfl <;>
              rcases hev_mem4 v hv_ev with rfl | rfl | rfl | rfl
            all_goals try exact huv.ne rfl
            · exact h_ab huv
            · exact h_ac huv
            · exact hnot_ad huv
            · exact h_ab huv.symm
            · exact h_bc huv
            · exact h_db huv.symm
            · exact h_ac huv.symm
            · exact h_bc huv.symm
            · exact h_dc huv.symm
            · exact hnot_ad huv.symm
            · exact h_db huv
            · exact h_dc huv

/-- Immediate `Erdos583` (`Finset G.Subgraph`) corollary of `clean_even_g_le_four_ne_K4`! -/
theorem erdos_583_even_g_le_four_ne_K4 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hconn : G.Connected) (heven : Even (Fintype.card V))
    (hg4 : (C1OrderedEvenMatching.evenVerts G).card ≤ 4)
    (hneK4 : (C1OrderedEvenMatching.evenVerts G).card = 4 →
      ∃ u ∈ C1OrderedEvenMatching.evenVerts G, ∃ v ∈ C1OrderedEvenMatching.evenVerts G,
        u ≠ v ∧ ¬G.Adj u v) :
    ∃ D : Finset G.Subgraph,
      (∀ H ∈ D, Erdos583.IsPathSubgraph H) ∧
      IsDecomposition G D ∧
      D.card ≤ ⌈(Fintype.card V : ℚ) / 2⌉₊ := by
  obtain ⟨L, hclean, hlen⟩ := clean_even_g_le_four_ne_K4 G hconn heven hg4 hneK4
  obtain ⟨D, hP, hDec, hCard⟩ := hclean.1.toFinset_decomp
  refine ⟨D, hP, hDec, ?_⟩
  rw [ceil_div_two_eq]; omega

/-- **Even `g = 4` with `G[V_E] = K_4` and a Low-Degree Odd Neighbor (`clean_even_g_four_K4_of_non_full_odd_nb`):**
When `evenVerts G = {a, b, c, d}`, `G.Adj a b`, `G.Adj c z` (`Odd (G.degree z)`),
`¬G.Adj a z`, `¬G.Adj b z`, and `0 < G.degree d` (automatic when `G[V_E] = K_4`!),
`G` admits a clean pure path decomposition of size **`L.length = Fintype.card V / 2`**! -/
theorem clean_even_g_four_K4_of_non_full_odd_nb {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {a b c d z : V}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (heq : C1OrderedEvenMatching.evenVerts G = {a, b, c, d})
    (h_ab : G.Adj a b) (h_cz : G.Adj c z) (hz_odd : Odd (G.degree z))
    (hnot_az : ¬G.Adj a z) (hnot_bz : ¬G.Adj b z) (hd_pos : 0 < G.degree d) :
    ∃ L : List (PathPiece G), IsCleanDecomp G L ∧ L.length ≤ Fintype.card V / 2 := by
  classical
  have ha_ev : Even (G.degree a) :=
    (Finset.mem_filter.mp (show a ∈ C1OrderedEvenMatching.evenVerts G by rw [heq]; simp)).2
  have hb_ev : Even (G.degree b) :=
    (Finset.mem_filter.mp (show b ∈ C1OrderedEvenMatching.evenVerts G by rw [heq]; simp)).2
  have hc_ev : Even (G.degree c) :=
    (Finset.mem_filter.mp (show c ∈ C1OrderedEvenMatching.evenVerts G by rw [heq]; simp)).2
  have hd_ev : Even (G.degree d) :=
    (Finset.mem_filter.mp (show d ∈ C1OrderedEvenMatching.evenVerts G by rw [heq]; simp)).2
  have hz_ne_a : z ≠ a := fun h => (Nat.not_even_iff_odd.mpr hz_odd) (h ▸ ha_ev)
  have hz_ne_b : z ≠ b := fun h => (Nat.not_even_iff_odd.mpr hz_odd) (h ▸ hb_ev)
  have hz_ne_c : z ≠ c := h_cz.ne.symm
  have hz_ne_d : z ≠ d := fun h => (Nat.not_even_iff_odd.mpr hz_odd) (h ▸ hd_ev)
  let M : List (V × V) := [(a, b), (c, z)]
  have hM : IsDisjMatching G M := by
    refine ⟨?_, ?_⟩
    · intro q hq; simp only [M, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl; exact h_ab; exact h_cz
    · intro i j hi hj hij
      simp only [M, List.length_cons, List.length_nil] at hi hj
      interval_cases i <;> interval_cases j
      · exact absurd rfl hij
      · exact ⟨hac, hz_ne_a.symm, hbc, hz_ne_b.symm⟩
      · exact ⟨hac.symm, hbc.symm, hz_ne_a, hz_ne_b⟩
      · exact absurd rfl hij
  let H := delEdges G (matchingEdgeSet M)
  have hH_le : H ≤ G := delEdges_le G _
  obtain ⟨hdeg_in, hdeg_out⟩ := degree_delEdges_matching G M hM
  have hpos_m : ∀ q ∈ M, 1 ≤ G.degree q.1 ∧ 1 ≤ G.degree q.2 := fun q hq =>
    ⟨deg_pos_of_adj' (hM.1 q hq), deg_pos_of_adj' (hM.1 q hq).symm⟩
  have hHz_ev : Even (H.degree z) := by
    have h1 : H.degree z + 1 = G.degree z := (hdeg_in (c, z) (by simp [M])).2
    have hp := (hpos_m (c, z) (by simp [M])).2
    rcases hz_odd with ⟨r, hr⟩; exact ⟨r, by omega⟩
  have hHd_eq : H.degree d = G.degree d := by
    have hout : ∀ q ∈ M, d ≠ q.1 ∧ d ≠ q.2 := by
      intro q hq; simp only [M, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl; exact ⟨had.symm, hbd.symm⟩; exact ⟨hcd.symm, hz_ne_d.symm⟩
    exact hdeg_out d hout
  have hHd_ev : Even (H.degree d) := hHd_eq ▸ hd_ev
  have hHd_pos : 0 < H.degree d := hHd_eq ▸ hd_pos
  have hH_odd : ∀ v : V, v ≠ d → v ≠ z → Odd (H.degree v) := by
    intro v hvd hvz
    by_cases hva : v = a
    · subst v; have h1 : H.degree a + 1 = G.degree a := (hdeg_in (a, b) (by simp [M])).1
      have hp := (hpos_m (a, b) (by simp [M])).1; rcases ha_ev with ⟨r, hr⟩; exact ⟨r - 1, by omega⟩
    · by_cases hvb : v = b
      · subst v; have h1 : H.degree b + 1 = G.degree b := (hdeg_in (a, b) (by simp [M])).2
        have hp := (hpos_m (a, b) (by simp [M])).2; rcases hb_ev with ⟨r, hr⟩; exact ⟨r - 1, by omega⟩
      · by_cases hvc : v = c
        · subst v; have h1 : H.degree c + 1 = G.degree c := (hdeg_in (c, z) (by simp [M])).1
          have hp := (hpos_m (c, z) (by simp [M])).1; rcases hc_ev with ⟨r, hr⟩; exact ⟨r - 1, by omega⟩
        · have hout : ∀ q ∈ M, v ≠ q.1 ∧ v ≠ q.2 := by
            intro q hq; simp only [M, List.mem_cons, List.not_mem_nil, or_false] at hq
            rcases hq with rfl | rfl; exact ⟨hva, hvb⟩; exact ⟨hvc, hvz⟩
          rw [hdeg_out v hout, ← Nat.not_even_iff_odd]; intro hv_ev
          have hm : v ∈ C1OrderedEvenMatching.evenVerts G :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv_ev⟩
          rw [heq] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with rfl | rfl | rfl | rfl
          · exact hva rfl
          · exact hvb rfl
          · exact hvc rfl
          · exact hvd rfl
  -- Choose `endCount L_H d = 2, endCount L_H z = 0`!
  obtain ⟨L_H, hLH_dec, hLH_len, hLH_d, hLH_z, hLH_o⟩ :=
    (clean_two_even_choose_two H hz_ne_d.symm hHd_ev hHz_ev hH_odd).1 hHd_pos
  let L₀ := L_H.map (PathPiece.map (homLe hH_le) (homLe_injective hH_le))
  have hL₀_pd : PairwiseEdgeDisj L₀ := hLH_dec.1.map _ _
  have hL₀_u : edgeUnion L₀ = H.edgeSet := by
    rw [edgeUnion_map, hLH_dec.2]
    ext e; simp only [Set.mem_image]
    constructor
    · rintro ⟨e₀, he₀, rfl⟩
      induction e₀ using Sym2.ind with | _ x y => exact he₀
    · intro he
      induction e using Sym2.ind with | _ x y => exact ⟨s(x, y), he, rfl⟩
  have hL₀_ec : ∀ v : V, endCount L₀ v = endCount L_H v :=
    fun v => endCount_map_apply (homLe hH_le) (homLe_injective hH_le) L_H v
  -- Step 1: Absorb `s(a, b)` at pivot `a` (only 0-endpoint vertex is `z`, and `¬G.Adj a z`!)
  have hab_not : s(a, b) ∉ edgeUnion L₀ := by
    rw [hL₀_u]; exact fun hm => hm.2 ⟨(a, b), by simp [M], rfl⟩
  have hb_pos : 1 ≤ endCount L₀ b := by rw [hL₀_ec, hLH_o b hbd hz_ne_b.symm]
  have hnb_a : ∀ w : V, s(a, w) ∈ edgeUnion L₀ → 1 ≤ endCount L₀ w := by
    intro w hw; rw [hL₀_u] at hw
    have hw_ne_z : w ≠ z := fun h => hnot_az (h ▸ hw.1)
    rw [hL₀_ec]
    by_cases hwd : w = d
    · subst w; rw [hLH_d]; omega
    · rw [hLH_o w hwd hw_ne_z]
  obtain ⟨L₁, hL₁_len, hL₁_pd, hL₁_u, hL₁_a, hL₁_b, hL₁_o⟩ :=
    local_absorb_uncovered_edge L₀ hL₀_pd a b h_ab hab_not hb_pos hnb_a
  -- Step 2: Absorb `s(z, c)` at pivot `z` (only 0-endpoint vertices are `{b, z}`, and `¬G.Adj b z`!)
  have hzc_not : s(z, c) ∉ edgeUnion L₁ := by
    rw [hL₁_u, Set.mem_insert_iff]
    rintro (heq' | hm)
    · rw [Sym2.eq_iff] at heq'
      rcases heq' with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact hz_ne_a h1
      · exact hz_ne_b h1
    · rw [hL₀_u] at hm; exact hm.2 ⟨(c, z), by simp [M], Sym2.eq_swap⟩
  have hc_pos : 1 ≤ endCount L₁ c := by
    rw [hL₁_o c hac.symm hbc.symm, hL₀_ec, hLH_o c hcd hz_ne_c.symm]
  have hnb_z : ∀ w : V, s(z, w) ∈ edgeUnion L₁ → 1 ≤ endCount L₁ w := by
    intro w hw
    have hadj : G.Adj z w := by
      rw [hL₁_u, Set.mem_insert_iff] at hw
      rcases hw with heq' | hm
      · rw [Sym2.eq_iff] at heq'
        rcases heq' with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact (hz_ne_a h1).elim
        · exact (hz_ne_b h1).elim
      · rw [hL₀_u] at hm; exact hm.1
    have hw_ne_z : w ≠ z := hadj.ne.symm
    have hw_ne_b : w ≠ b := fun h => hnot_bz (h ▸ hadj.symm)
    by_cases hwa : w = a
    · subst w; rw [hL₁_a, hL₀_ec, hLH_o a had hz_ne_a.symm]; omega
    · rw [hL₁_o w hwa hw_ne_b, hL₀_ec]
      by_cases hwd : w = d
      · subst w; rw [hLH_d]; omega
      · rw [hLH_o w hwd hw_ne_z]
  obtain ⟨L₂, hL₂_len, hL₂_pd, hL₂_u, hL₂_z, hL₂_c, hL₂_o⟩ :=
    local_absorb_uncovered_edge L₁ hL₁_pd z c h_cz.symm hzc_not hc_pos hnb_z
  have hL₂_edge : edgeUnion L₂ = G.edgeSet := by
    rw [hL₂_u, hL₁_u, hL₀_u]
    ext e
    simp only [Set.mem_insert_iff, H, delEdges_edgeSet, Set.mem_sdiff, matchingEdgeSet,
      Set.mem_ofPred_eq, M, List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro (rfl | rfl | ⟨heG, _⟩)
      · exact h_cz.symm
      · exact h_ab
      · exact heG
    · intro heG
      by_cases h1 : e = s(z, c); · exact Or.inl h1
      by_cases h2 : e = s(a, b); · exact Or.inr (Or.inl h2)
      refine Or.inr (Or.inr ⟨heG, ?_⟩)
      rintro ⟨r, rfl | rfl, rfl⟩
      · exact h2 rfl
      · exact h1 Sym2.eq_swap
  refine ⟨L₂, ⟨⟨hL₂_pd, hL₂_edge⟩, ?_, ?_⟩, ?_⟩
  · intro v hv_odd
    have hnot_ev : v ∉ C1OrderedEvenMatching.evenVerts G := fun hm =>
      (Nat.not_even_iff_odd.mpr hv_odd) (Finset.mem_filter.mp hm).2
    rw [heq] at hnot_ev
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot_ev
    by_cases hvz : v = z
    · subst v; rw [hL₂_z, hL₁_o z hz_ne_a hz_ne_b, hL₀_ec, hLH_z]
    · rw [hL₂_o v hvz hnot_ev.2.2.1, hL₁_o v hnot_ev.1 hnot_ev.2.1, hL₀_ec,
        hLH_o v hnot_ev.2.2.2 hvz]
  · intro v hv_ev
    have hm : v ∈ C1OrderedEvenMatching.evenVerts G :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv_ev⟩
    rw [heq] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with h | h | h | h
    · rw [h]; right; rw [hL₂_o a hz_ne_a.symm hac, hL₁_a, hL₀_ec, hLH_o a had hz_ne_a.symm]
    · rw [h]; left
      rw [hL₂_o b hz_ne_b.symm hbc]
      rw [hL₀_ec, hLH_o b hbd hz_ne_b.symm] at hL₁_b; omega
    · rw [h]; left
      rw [hL₁_o c hac.symm hbc.symm, hL₀_ec, hLH_o c hcd hz_ne_c.symm] at hL₂_c; omega
    · rw [h]; right; rw [hL₂_o d hz_ne_d.symm hcd.symm, hL₁_o d had.symm hbd.symm, hL₀_ec, hLH_d]
  · rw [hL₂_len, hL₁_len]; simp [L₀, hLH_len]

/-! ## 4. ALL-`Δ` Odd-Order 2-Vertex Triangle-Hitting Theorem -/

/-- **General Even-Path Deletion to `IsDiamondDeg2Reducible` (`clean_odd_by_even_path_reducible`):**
For ANY finite simple graph `G` (ALL `Δ`!) and ANY `P : PathPiece G` whose endpoints `P.fst, P.snd`
both have EVEN degree in `G`, if deleting `E(P)` leaves `IsDiamondDeg2Reducible (evenSubgraph H)`,
then `G` admits a **clean** pure path decomposition `L` with `L.length ≤ Fintype.card V / 2 + 1`! -/
theorem clean_odd_by_even_path_reducible {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (P : PathPiece G) (hfst_ev : Even (G.degree P.fst)) (hsnd_ev : Even (G.degree P.snd))
    (hred : let _ : DecidableRel (delEdges G P.walk.toSubgraph.edgeSet).Adj := Classical.decRel _
      IsDiamondDeg2Reducible (evenSubgraph (delEdges G P.walk.toSubgraph.edgeSet))) :
    ∃ L : List (PathPiece G), IsCleanDecomp G L ∧ L.length ≤ Fintype.card V / 2 + 1 := by
  classical
  let H := delEdges G P.walk.toSubgraph.edgeSet
  have hH_le : H ≤ G := delEdges_le G P.walk.toSubgraph.edgeSet
  have hred' : IsDiamondDeg2Reducible (evenSubgraph H) := by convert hred
  obtain ⟨L_H, hLH_clean, hLH_len⟩ := uncond_clean_gallai_of_diamondDeg2Reducible_GE H hred'
  let L_emb := L_H.map (PathPiece.map (homLe hH_le) (homLe_injective hH_le))
  let L := P :: L_emb
  have hLemb_pd : PairwiseEdgeDisj L_emb := hLH_clean.1.1.map _ _
  have hLemb_u : edgeUnion L_emb = H.edgeSet := by
    rw [edgeUnion_map, hLH_clean.1.2]
    ext e; simp only [Set.mem_image]
    constructor
    · rintro ⟨e₀, he₀, rfl⟩
      induction e₀ using Sym2.ind with | _ x y => exact he₀
    · intro he
      induction e using Sym2.ind with | _ x y => exact ⟨s(x, y), he, rfl⟩
  have hL_dec : IsPathListDecomp G L := by
    refine ⟨?_, ?_⟩
    · rw [PairwiseEdgeDisj, List.pairwise_cons]
      refine ⟨?_, hLemb_pd⟩
      intro Q hQ; rw [Set.disjoint_left]; intro e heP heQ
      have hm : e ∈ H.edgeSet := hLemb_u ▸ Set.mem_iUnion₂.mpr ⟨Q, hQ, heQ⟩
      rw [delEdges_edgeSet] at hm
      exact hm.2 heP
    · rw [edgeUnion_cons, hLemb_u, delEdges_edgeSet, Set.union_sdiff_cancel]
      exact P.walk.toSubgraph.edgeSet_subset
  have hdeg_rel : ∀ v : V, H.degree v + (incEdges P.walk.toSubgraph v).card = G.degree v :=
    fun v => degree_delEdges_subgraph G P.walk.toSubgraph v
  have hLemb_ec : ∀ v : V, endCount L_emb v = endCount L_H v :=
    fun v => endCount_map_apply (homLe hH_le) (homLe_injective hH_le) L_H v
  refine ⟨L, ⟨hL_dec, ?_, ?_⟩, by simp [L, L_emb]; omega⟩
  · intro v hv_odd
    have hv1 : v ≠ P.fst := fun h => (Nat.not_odd_iff_even.mpr (h ▸ hfst_ev)) hv_odd
    have hv2 : v ≠ P.snd := fun h => (Nat.not_odd_iff_even.mpr (h ▸ hsnd_ev)) hv_odd
    have hinc := even_incEdges_of_isPath_of_ne_endpoints P.isPath hv1 hv2
    have hH_odd : Odd (H.degree v) := by
      have hd := hdeg_rel v; rcases hv_odd with ⟨k, hk⟩; rcases hinc with ⟨m, hm⟩
      exact ⟨k - m, by omega⟩
    simp only [L, endCount_cons, hv1, hv2, or_self, ↓reduceIte, zero_add, hLemb_ec]
    exact hLH_clean.2.1 v hH_odd
  · intro v hv_ev
    by_cases hv1 : v = P.fst
    · subst hv1
      have h1 := card_incEdges_startpoint_of_isPath P.isPath P.ne_ends
      have hd := hdeg_rel P.fst; rw [h1] at hd
      have hH_odd : Odd (H.degree P.fst) := by
        rcases hv_ev with ⟨k, hk⟩; exact ⟨k - 1, by omega⟩
      right
      simp only [L, endCount_cons, true_or, ↓reduceIte, hLemb_ec, hLH_clean.2.1 P.fst hH_odd]
    · by_cases hv2 : v = P.snd
      · subst hv2
        have h1 := card_incEdges_endpoint_of_isPath P.isPath P.ne_ends
        have hd := hdeg_rel P.snd; rw [h1] at hd
        have hH_odd : Odd (H.degree P.snd) := by
          rcases hv_ev with ⟨k, hk⟩; exact ⟨k - 1, by omega⟩
        right
        simp only [L, endCount_cons, or_true, ↓reduceIte, hLemb_ec, hLH_clean.2.1 P.snd hH_odd]
      · have hinc := even_incEdges_of_isPath_of_ne_endpoints P.isPath hv1 hv2
        have hH_ev : Even (H.degree v) := by
          have hd := hdeg_rel v; rcases hv_ev with ⟨k, hk⟩; rcases hinc with ⟨m, hm⟩
          exact ⟨k - m, by omega⟩
        simp only [L, endCount_cons, hv1, hv2, or_self, ↓reduceIte, zero_add, hLemb_ec]
        exact hLH_clean.2.2 v hH_ev

/-- Subgraph monotonicity of `IsCactus`: any subgraph of a cactus is a cactus! -/
lemma isCactus_mono {V : Type*} {F₁ F₂ : SimpleGraph V} (hle : F₁ ≤ F₂)
    (hcac : IsCactus F₂) : IsCactus F₁ := by
  intro u₁ u₂ c₁ c₂ hc₁ hc₂ hshare
  let c₁' : F₂.Walk u₁ u₁ := c₁.map (homLe hle)
  let c₂' : F₂.Walk u₂ u₂ := c₂.map (homLe hle)
  have hc₁' : c₁'.IsCycle := hc₁.map (homLe_injective hle)
  have hc₂' : c₂'.IsCycle := hc₂.map (homLe_injective hle)
  have hmap_edges : ∀ {v : V} (p : F₁.Walk v v) (e : Sym2 V),
      e ∈ (p.map (homLe hle)).edges ↔ e ∈ p.edges := by
    intro v p e
    rw [Walk.edges_map, List.mem_map]
    constructor
    · rintro ⟨e₀, he₀, rfl⟩
      induction e₀ using Sym2.ind with | _ x y => exact he₀
    · intro he
      induction e using Sym2.ind with | _ x y => exact ⟨s(x, y), he, rfl⟩
  have hshare' : ∃ e : Sym2 V, e ∈ c₁'.edges ∧ e ∈ c₂'.edges := by
    rcases hshare with ⟨e, he1, he2⟩
    exact ⟨e, (hmap_edges c₁ e).mpr he1, (hmap_edges c₂ e).mpr he2⟩
  have heq' := hcac c₁' c₂' hc₁' hc₂' hshare'
  ext e
  rw [Walk.mem_edges_toSubgraph, Walk.mem_edges_toSubgraph, ← hmap_edges c₁ e, ← hmap_edges c₂ e,
    ← Walk.mem_edges_toSubgraph, ← Walk.mem_edges_toSubgraph]
  exact Set.ext_iff.mp heq' e

/-- Subgraph monotonicity of `IsTriangleFree`: any subgraph of a triangle-free graph is triangle-free! -/
lemma isTriangleFree_mono {V : Type*} {F₁ F₂ : SimpleGraph V} (hle : F₁ ≤ F₂)
    (htf : IsTriangleFree F₂) : IsTriangleFree F₁ :=
  fun x y z hxy hyz hzx => htf x y z (hle hxy) (hle hyz) (hle hzx)

/-- **ALL-`Δ` Odd-Order 2-Vertex Triangle-Hitting Theorem (`clean_odd_of_two_vertex_triFreeCactus_GE`):**
For ANY **CONNECTED** finite simple graph `G` (ARBITRARY `Δ`!) on **ODD** order `n`,
if there exist two distinct even-degree vertices `u ≠ v` (`u, v ∈ evenVerts G`) such that
removing `{u, v}` from `evenSubgraph G` leaves a **triangle-free cactus** (`IsCactus` ∧
`IsTriangleFree` on `delVerts` — equivalently on the graph `F` with `F.Adj x y ↔ (evenSubgraph G).Adj x y ∧ x ≠ u ∧ x ≠ v ∧ y ≠ u ∧ y ≠ v`),
then `G` admits a **CLEAN** pure path decomposition `L` of size **`L.length ≤ (Fintype.card V + 1) / 2`**!
*(Immediately covers ALL odd-order connected graphs whose `G[V_E]` has up to TWO triangles +
arbitrary triangle-free cactus, bowties, `K_4` + cactus, wheels `W_k` + cactus, etc. — ALL `Δ`!!)* -/
theorem clean_odd_of_two_vertex_triFreeCactus_GE {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hconn : G.Connected) (hodd : Odd (Fintype.card V))
    {u v : V} (huv : u ≠ v) (hu_ev : Even (G.degree u)) (hv_ev : Even (G.degree v))
    (hcac : IsCactus
      (SimpleGraph.fromRel (fun x y : V =>
        (evenSubgraph G).Adj x y ∧ x ≠ u ∧ x ≠ v ∧ y ≠ u ∧ y ≠ v)))
    (htf : IsTriangleFree
      (SimpleGraph.fromRel (fun x y : V =>
        (evenSubgraph G).Adj x y ∧ x ≠ u ∧ x ≠ v ∧ y ≠ u ∧ y ≠ v))) :
    ∃ L : List (PathPiece G), IsCleanDecomp G L ∧ L.length ≤ (Fintype.card V + 1) / 2 := by
  classical
  -- Pick ANY simple path `P` from `u` to `v` in connected `G`!
  obtain ⟨w⟩ := hconn u v
  let P : PathPiece G := ⟨u, v, w.toPath.val, w.toPath.property, huv⟩
  let H := delEdges G P.walk.toSubgraph.edgeSet
  let F : SimpleGraph V := SimpleGraph.fromRel (fun x y : V =>
    (evenSubgraph G).Adj x y ∧ x ≠ u ∧ x ≠ v ∧ y ≠ u ∧ y ≠ v)
  -- Show `evenSubgraph H ≤ F`!
  have hsub_F : evenSubgraph H ≤ F := by
    intro x y hxy
    have hxyH : H.Adj x y := hxy.1
    have hxH_ev : Even (H.degree x) := hxy.2.1
    have hyH_ev : Even (H.degree y) := hxy.2.2
    have hdeg_rel : ∀ z : V, H.degree z + (incEdges P.walk.toSubgraph z).card = G.degree z :=
      fun z => degree_delEdges_subgraph G P.walk.toSubgraph z
    have hne_end : ∀ z : V, Even (H.degree z) → z ≠ u ∧ z ≠ v ∧ Even (G.degree z) := by
      intro z hzH
      have hzu : z ≠ u := by
        intro h; subst h
        have h1 := card_incEdges_startpoint_of_isPath P.isPath P.ne_ends
        have hd := hdeg_rel z; rw [h1] at hd
        rcases hzH with ⟨r, hr⟩; rcases hu_ev with ⟨k, hk⟩; omega
      have hzv : z ≠ v := by
        intro h; subst h
        have h1 := card_incEdges_endpoint_of_isPath P.isPath P.ne_ends
        have hd := hdeg_rel z; rw [h1] at hd
        rcases hzH with ⟨r, hr⟩; rcases hv_ev with ⟨k, hk⟩; omega
      have hinc := even_incEdges_of_isPath_of_ne_endpoints P.isPath hzu hzv
      have hd := hdeg_rel z
      rcases hzH with ⟨r, hr⟩; rcases hinc with ⟨m, hm⟩
      exact ⟨hzu, hzv, ⟨r + m, by omega⟩⟩
    obtain ⟨hxu, hxv, hxG⟩ := hne_end x hxH_ev
    obtain ⟨hyu, hyv, hyG⟩ := hne_end y hyH_ev
    have hxyG : G.Adj x y := hxyH.1
    exact ⟨hxyG.ne, Or.inl ⟨⟨hxyG, hxG, hyG⟩, hxu, hxv, hyu, hyv⟩⟩
  have hH_cac : IsCactus (evenSubgraph H) := isCactus_mono hsub_F hcac
  have hH_tf : IsTriangleFree (evenSubgraph H) := isTriangleFree_mono hsub_F htf
  have hH_red : IsDiamondDeg2Reducible (evenSubgraph H) :=
    isDiamondDeg2Reducible_of_isDeg2Reducible
      (isDeg2Reducible_of_triangleFreeCactus (evenSubgraph H) hH_cac hH_tf)
  obtain ⟨L, hclean, hlen⟩ := clean_odd_by_even_path_reducible G P hu_ev hv_ev hH_red
  refine ⟨L, hclean, ?_⟩
  rcases hodd with ⟨m, hm⟩; omega

/-- Immediate `Erdos583` (`Finset G.Subgraph`) corollary of `clean_odd_of_two_vertex_triFreeCactus_GE`! -/
theorem erdos_583_odd_of_two_vertex_triFreeCactus_GE {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hconn : G.Connected) (hodd : Odd (Fintype.card V))
    {u v : V} (huv : u ≠ v) (hu_ev : Even (G.degree u)) (hv_ev : Even (G.degree v))
    (hcac : IsCactus
      (SimpleGraph.fromRel (fun x y : V =>
        (evenSubgraph G).Adj x y ∧ x ≠ u ∧ x ≠ v ∧ y ≠ u ∧ y ≠ v)))
    (htf : IsTriangleFree
      (SimpleGraph.fromRel (fun x y : V =>
        (evenSubgraph G).Adj x y ∧ x ≠ u ∧ x ≠ v ∧ y ≠ u ∧ y ≠ v))) :
    ∃ D : Finset G.Subgraph,
      (∀ H ∈ D, Erdos583.IsPathSubgraph H) ∧
      IsDecomposition G D ∧
      D.card ≤ ⌈(Fintype.card V : ℚ) / 2⌉₊ := by
  obtain ⟨L, hclean, hlen⟩ :=
    clean_odd_of_two_vertex_triFreeCactus_GE G hconn hodd huv hu_ev hv_ev hcac htf
  obtain ⟨D, hP, hDec, hCard⟩ := hclean.1.toFinset_decomp
  refine ⟨D, hP, hDec, ?_⟩
  rw [ceil_div_two_eq]; exact le_trans hCard hlen

end Erdos583.C6FanTriangles
