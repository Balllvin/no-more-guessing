import C1LocalPivot

/-!
# Semi-Induced Matching Theorem (`C1SemiMatching`)

Imports `C1LocalPivot` (and transitively `C6EvenExt`, `C6AllOdd`, `C5CleanPair`, `C1PTreeCut`).
Works for ARBITRARY maximum degree `Δ` (both `H1` and `H2`)!

A list `M : List (V × V)` of pairwise vertex-disjoint edges of `G` is **semi-induced** if
for all `j < i < M.length`, `¬G.Adj (M[j]).1 (M[i]).2` (no backward edges from an earlier left
endpoint `u_j` to a later right endpoint `v_i`).

Main exported theorems:
1. `absorb_ordered_matching`: Core ordered absorption engine using `local_absorb_uncovered_edge`
   sequentially along any semi-induced edge list `M` (allowing a pre-existing zero-endpoint set `Z`
   non-adjacent to all right endpoints of `M`).
2. `hasCleanPair_of_semiInducedMatching_even` (`g = 2r`): If `M` covers ALL even-degree vertices
   of `G` and is semi-induced, forward + reverse absorption yield **`HasCleanPair G`**!
3. `hasCleanPair_of_semiInducedMatching_odd` (`g = 2r + 1`): Same with one leftover even-degree
   vertex `z` non-adjacent to every left endpoint `u_i` of `M` → **`HasCleanPair G`**!
4. Immediate `PTreeStrong` & `PTree` corollaries (`pTreeStrong_of_semiInducedMatching_even`,
   `pTree_of_semiInducedMatching_even`, `pTreeStrong_of_semiInducedMatching_odd`,
   `pTree_of_semiInducedMatching_odd`) for any graph whose even-degree vertices are non-isolated
   (e.g. any 2-connected graph or connected graph on `≥ 2` vertices)!
-/

namespace Erdos583.C1SemiMatching

open SimpleGraph
open Erdos583.C5BlockReduction
open Erdos583.C5BlockExt
open Erdos583.C6AllOdd
open Erdos583.C5CleanPair
open Erdos583.C1LocalPivot

/- ## 1. Matching Definitions & Edge-Set / Degree Helpers -/

/-- Edge set `E(M) ⊆ Sym2 V` of a list of ordered pairs `M : List (V × V)`. -/
def matchingEdgeSet {V : Type*} (M : List (V × V)) : Set (Sym2 V) :=
  {e : Sym2 V | ∃ p ∈ M, e = s(p.1, p.2)}

/-- `IsDisjMatching G M` says `M` is a list of pairwise vertex-disjoint edges of `G`. -/
def IsDisjMatching {V : Type*} (G : SimpleGraph V) (M : List (V × V)) : Prop :=
  (∀ p ∈ M, G.Adj p.1 p.2) ∧
  (∀ (i j : ℕ) (hi : i < M.length) (hj : j < M.length), i ≠ j →
    (M[i]).1 ≠ (M[j]).1 ∧ (M[i]).1 ≠ (M[j]).2 ∧
    (M[i]).2 ≠ (M[j]).1 ∧ (M[i]).2 ≠ (M[j]).2)

/-- `IsSemiInduced G M` says there are no edges in `G` from `(M[j]).1` to `(M[i]).2` for `j < i`. -/
def IsSemiInduced {V : Type*} (G : SimpleGraph V) (M : List (V × V)) : Prop :=
  ∀ (j i : ℕ) (hj : j < M.length) (hi : i < M.length), j < i → ¬G.Adj (M[j]).1 (M[i]).2

/-- Every vertex in `M` has its own two endpoints distinct (since `G` is loopless). -/
private lemma fst_ne_snd_of_mem {V : Type*} {G : SimpleGraph V} {M : List (V × V)}
    (hM : IsDisjMatching G M) {i : ℕ} (hi : i < M.length) :
    (M[i]).1 ≠ (M[i]).2 :=
  (hM.1 _ (List.getElem_mem hi)).ne

/-- Distinct indices in a vertex-disjoint matching give distinct `Sym2` edges. -/
private lemma matching_edges_ne {V : Type*} {G : SimpleGraph V} {M : List (V × V)}
    (hM : IsDisjMatching G M) {i j : ℕ} (hi : i < M.length) (hj : j < M.length) (hij : i ≠ j) :
    s((M[i]).1, (M[i]).2) ≠ s((M[j]).1, (M[j]).2) := by
  intro h
  rw [Sym2.eq_iff] at h
  have hd := hM.2 i j hi hj hij
  rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
  · exact hd.1 h1
  · exact hd.2.1 h1

/-- Reversing and swapping pairs preserves `IsDisjMatching`. -/
private lemma isDisjMatching_reverse_swap {V : Type*} {G : SimpleGraph V} {M : List (V × V)}
    (hM : IsDisjMatching G M) :
    IsDisjMatching G (M.reverse.map Prod.swap) := by
  refine ⟨?_, ?_⟩
  · intro p hp
    rcases List.mem_map.mp hp with ⟨q, hq, rfl⟩
    exact (hM.1 q (List.mem_reverse.mp hq)).symm
  · intro i j hi hj hij
    simp only [List.length_map, List.length_reverse] at hi hj
    have hi' : M.length - 1 - i < M.length := by omega
    have hj' : M.length - 1 - j < M.length := by omega
    have hne' : M.length - 1 - i ≠ M.length - 1 - j := by omega
    have hd := hM.2 (M.length - 1 - i) (M.length - 1 - j) hi' hj' hne'
    simp only [List.getElem_map, List.getElem_reverse, Prod.fst_swap, Prod.snd_swap]
    exact ⟨hd.2.2.2, hd.2.2.1, hd.2.1, hd.1⟩

/-- Reversing and swapping pairs preserves `IsSemiInduced`! -/
private lemma isSemiInduced_reverse_swap {V : Type*} {G : SimpleGraph V} {M : List (V × V)}
    (hS : IsSemiInduced G M) :
    IsSemiInduced G (M.reverse.map Prod.swap) := by
  intro j i hj hi hji
  simp only [List.length_map, List.length_reverse] at hi hj
  have hi' : M.length - 1 - i < M.length := by omega
  have hj' : M.length - 1 - j < M.length := by omega
  have hlt : M.length - 1 - i < M.length - 1 - j := by omega
  simp only [List.getElem_map, List.getElem_reverse, Prod.fst_swap, Prod.snd_swap]
  intro hadj
  exact hS (M.length - 1 - i) (M.length - 1 - j) hi' hj' hlt hadj.symm

/-- Reversing and swapping pairs preserves `matchingEdgeSet`. -/
private lemma matchingEdgeSet_reverse_swap {V : Type*} (M : List (V × V)) :
    matchingEdgeSet (M.reverse.map Prod.swap) = matchingEdgeSet M := by
  ext e
  simp only [matchingEdgeSet, Set.mem_ofPred_eq, List.mem_map, List.mem_reverse]
  constructor
  · rintro ⟨_, ⟨q, hq, rfl⟩, rfl⟩
    exact ⟨q, hq, Sym2.eq_swap⟩
  · rintro ⟨q, hq, rfl⟩
    exact ⟨q.swap, ⟨q, hq, rfl⟩, Sym2.eq_swap⟩

/-- Degree update when deleting a vertex-disjoint matching `M` from `G`:
every endpoint of `M` drops degree by 1, and every non-endpoint keeps its exact degree! -/
lemma degree_delEdges_matching {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (M : List (V × V))
    (hM : IsDisjMatching G M) [DecidableRel (delEdges G (matchingEdgeSet M)).Adj] :
    (∀ p ∈ M, (delEdges G (matchingEdgeSet M)).degree p.1 + 1 = G.degree p.1 ∧
              (delEdges G (matchingEdgeSet M)).degree p.2 + 1 = G.degree p.2) ∧
    (∀ v : V, (∀ p ∈ M, v ≠ p.1 ∧ v ≠ p.2) →
      (delEdges G (matchingEdgeSet M)).degree v = G.degree v) := by
  classical
  induction M generalizing G with
  | nil =>
    have hEq : ∀ v : V, (delEdges G (matchingEdgeSet ([] : List (V × V)))).degree v = G.degree v := by
      intro v
      rw [← (delEdges G _).card_neighborFinset_eq_degree, ← G.card_neighborFinset_eq_degree]
      congr 1; ext w
      rw [SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborFinset]
      simp [delEdges, matchingEdgeSet]
    exact ⟨fun _ hp => False.elim (List.not_mem_nil hp), fun v _ => hEq v⟩
  | cons p tl ih =>
    have hp_adj : G.Adj p.1 p.2 := hM.1 p (List.mem_cons_self ..)
    have hdisj_p : ∀ q ∈ tl, p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.1 ∧ p.2 ≠ q.2 := by
      intro q hq
      rw [List.mem_iff_getElem] at hq
      rcases hq with ⟨j, hj, rfl⟩
      have hd := hM.2 0 (j + 1) (by simp) (by simp; omega) (by omega)
      simpa using hd
    let G₁ := delEdges G {s(p.1, p.2)}
    have hM_tl : IsDisjMatching G₁ tl := by
      refine ⟨?_, ?_⟩
      · intro q hq
        refine ⟨hM.1 q (List.mem_cons_of_mem p hq), ?_⟩
        simp only [Set.mem_singleton_iff, Sym2.eq_iff]
        have hd := hdisj_p q hq
        rintro (⟨h1, _⟩ | ⟨h1, _⟩)
        · exact hd.1 h1.symm
        · exact hd.2.2.1 h1.symm
      · intro i j hi hj hij
        have hd := hM.2 (i + 1) (j + 1) (by simp; omega) (by simp; omega) (by omega)
        simpa using hd
    obtain ⟨hdeg1_a, hdeg1_b, hdeg1_other⟩ := degree_delEdge G hp_adj
    obtain ⟨htl_ep, htl_out⟩ := ih G₁ hM_tl
    -- Identify `delEdges G₁ (matchingEdgeSet tl)` with `delEdges G (matchingEdgeSet (p :: tl))`
    have hsame_deg : ∀ v : V,
        (delEdges G (matchingEdgeSet (p :: tl))).degree v =
        (delEdges G₁ (matchingEdgeSet tl)).degree v := by
      intro v
      rw [← (delEdges G _).card_neighborFinset_eq_degree,
          ← (delEdges G₁ _).card_neighborFinset_eq_degree]
      congr 1; ext w
      rw [SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborFinset]
      simp only [delEdges, G₁, matchingEdgeSet, Set.mem_ofPred_eq, List.mem_cons,
        Set.mem_singleton_iff]
      constructor
      · rintro ⟨hvw, hnot⟩
        exact ⟨⟨hvw, fun heq => hnot ⟨p, Or.inl rfl, heq⟩⟩,
          fun ⟨q, hq, heq⟩ => hnot ⟨q, Or.inr hq, heq⟩⟩
      · rintro ⟨⟨hvw, hnp⟩, hntl⟩
        refine ⟨hvw, ?_⟩
        rintro ⟨q, rfl | hq, heq⟩
        · exact hnp heq
        · exact hntl ⟨q, hq, heq⟩
    refine ⟨?_, ?_⟩
    · intro q hq
      rcases List.mem_cons.mp hq with hqp | hq_tl
      · subst q
        have hp1_out : ∀ r ∈ tl, p.1 ≠ r.1 ∧ p.1 ≠ r.2 :=
          fun r hr => ⟨(hdisj_p r hr).1, (hdisj_p r hr).2.1⟩
        have hp2_out : ∀ r ∈ tl, p.2 ≠ r.1 ∧ p.2 ≠ r.2 :=
          fun r hr => ⟨(hdisj_p r hr).2.2.1, (hdisj_p r hr).2.2.2⟩
        rw [hsame_deg p.1, hsame_deg p.2, htl_out p.1 hp1_out, htl_out p.2 hp2_out]
        exact ⟨hdeg1_a, hdeg1_b⟩
      · have hd := hdisj_p q hq_tl
        rw [hsame_deg q.1, hsame_deg q.2]
        have h1 := (htl_ep q hq_tl).1
        have h2 := (htl_ep q hq_tl).2
        rw [hdeg1_other q.1 hd.1.symm hd.2.2.1.symm] at h1
        rw [hdeg1_other q.2 hd.2.1.symm hd.2.2.2.symm] at h2
        exact ⟨h1, h2⟩
    · intro v hv
      rw [hsame_deg v]
      have hv_tl : ∀ q ∈ tl, v ≠ q.1 ∧ v ≠ q.2 := fun q hq => hv q (List.mem_cons_of_mem p hq)
      have hv_p := hv p (List.mem_cons_self ..)
      rw [htl_out v hv_tl, hdeg1_other v hv_p.1 hv_p.2]

/- ## 2. Core Ordered Matching Absorption Engine (`absorb_ordered_matching`) -/

/-- **Theorem 1 (`absorb_ordered_matching`):**
Given a semi-induced vertex-disjoint matching `M` of `G`, a pairwise edge-disjoint path list
`L₀` covering `G.edgeSet \ matchingEdgeSet M`, and a set `Z : Set V` of pre-existing zero-endpoint
vertices disjoint from `M` and non-adjacent to every right endpoint `(M[i]).2`, sequentially
absorbing `M[0], ..., M[r-1]` with pivots `(M[i]).2` via `local_absorb_uncovered_edge` produces
a full path decomposition `L` of `G` with `L.length = L₀.length`, right endpoints `+1`,
left endpoints `-1`, and all non-matching vertices unchanged! -/
theorem absorb_ordered_matching {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V}
    (M : List (V × V)) (hM : IsDisjMatching G M) (hSemi : IsSemiInduced G M)
    (L₀ : List (PathPiece G)) (hL₀_pd : PairwiseEdgeDisj L₀)
    (hL₀_union : edgeUnion L₀ = G.edgeSet \ matchingEdgeSet M)
    (Z : Set V)
    (hZ_disj : ∀ z ∈ Z, ∀ p ∈ M, z ≠ p.1 ∧ z ≠ p.2)
    (hZ_nonadj : ∀ z ∈ Z, ∀ p ∈ M, ¬G.Adj z p.2)
    (hpos₀ : ∀ v : V, v ∉ Z → 1 ≤ endCount L₀ v) :
    ∃ L : List (PathPiece G),
      IsPathListDecomp G L ∧
      L.length = L₀.length ∧
      (∀ (i : ℕ) (hi : i < M.length), endCount L (M[i]).2 = endCount L₀ (M[i]).2 + 1) ∧
      (∀ (i : ℕ) (hi : i < M.length), endCount L (M[i]).1 + 1 = endCount L₀ (M[i]).1) ∧
      (∀ v : V, (∀ p ∈ M, v ≠ p.1 ∧ v ≠ p.2) → endCount L v = endCount L₀ v) := by
  have hstep : ∀ k : ℕ, k ≤ M.length →
      ∃ L : List (PathPiece G),
        L.length = L₀.length ∧
        PairwiseEdgeDisj L ∧
        edgeUnion L = (G.edgeSet \ matchingEdgeSet M) ∪
          {e : Sym2 V | ∃ (j : ℕ) (hj : j < M.length), j < k ∧ e = s((M[j]).1, (M[j]).2)} ∧
        (∀ (j : ℕ) (hj : j < M.length), j < k →
          endCount L (M[j]).2 = endCount L₀ (M[j]).2 + 1 ∧
          endCount L (M[j]).1 + 1 = endCount L₀ (M[j]).1) ∧
        (∀ v : V, (∀ (j : ℕ) (hj : j < M.length), j < k → v ≠ (M[j]).1 ∧ v ≠ (M[j]).2) →
          endCount L v = endCount L₀ v) := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨L₀, rfl, hL₀_pd, ?_, fun j _ hlt => absurd hlt (Nat.not_lt_zero j), fun _ _ => rfl⟩
      rw [hL₀_union]; ext e; simp
    | succ k ih =>
      intro hk_le
      obtain ⟨Lk, hLk_len, hLk_pd, hLk_union, hLk_done, hLk_rem⟩ := ih (by omega)
      have hk_lt : k < M.length := by omega
      let u := (M[k]).1
      let v := (M[k]).2
      have huv : G.Adj u v := hM.1 _ (List.getElem_mem hk_lt)
      have hnot_k : s(v, u) ∉ edgeUnion Lk := by
        rw [hLk_union, Set.mem_union]
        rintro (⟨_, hnotM⟩ | ⟨j, hj, hjk, heq⟩)
        · exact hnotM ⟨M[k], List.getElem_mem hk_lt, Sym2.eq_swap⟩
        · exact matching_edges_ne hM hk_lt hj (by omega) (Sym2.eq_swap.trans heq)
      -- Show `u` has not been touched in steps `< k`, and `u ∉ Z`, so `1 ≤ endCount Lk u`!
      have hu_untouched : ∀ (j : ℕ) (hj : j < M.length), j < k → u ≠ (M[j]).1 ∧ u ≠ (M[j]).2 := by
        intro j hj hjk
        have hd := hM.2 k j hk_lt hj (by omega)
        exact ⟨hd.1, hd.2.1⟩
      have hu_notZ : u ∉ Z := fun hZ => (hZ_disj u hZ _ (List.getElem_mem hk_lt)).1 rfl
      have hu_pos : 1 ≤ endCount Lk u := by
        rw [hLk_rem u hu_untouched]; exact hpos₀ u hu_notZ
      -- Show EVERY `w` with `s(v, w) ∈ edgeUnion Lk` satisfies `1 ≤ endCount Lk w`!
      have hnb_pos : ∀ w : V, s(v, w) ∈ edgeUnion Lk → 1 ≤ endCount Lk w := by
        intro w hw
        have hvw : G.Adj v w := by
          rcases Set.mem_iUnion₂.mp hw with ⟨P, _, hP⟩
          exact P.walk.toSubgraph.adj_sub hP
        -- Case 1: `w` was touched at some step `j < k`
        by_cases htouch : ∃ (j : ℕ) (hj : j < M.length), j < k ∧ (w = (M[j]).1 ∨ w = (M[j]).2)
        · rcases htouch with ⟨j, hj, hjk, rfl | rfl⟩
          · -- `w = (M[j]).1` with `j < k`: IMPOSSIBLE by `hSemi` (`¬G.Adj (M[j]).1 v`)!
            exact absurd hvw.symm (hSemi j k hj hk_lt hjk)
          · -- `w = (M[j]).2` with `j < k`: `endCount Lk (M[j]).2 = endCount L₀ + 1 ≥ 1`!
            have h := (hLk_done j hj hjk).1
            omega
        · -- Case 2: `w` was NOT touched in steps `< k`, and `w ∉ Z` (since `¬G.Adj z v`)!
          push Not at htouch
          have hw_notZ : w ∉ Z := fun hZ => hZ_nonadj w hZ _ (List.getElem_mem hk_lt) hvw.symm
          rw [hLk_rem w (fun j hj hjk => htouch j hj hjk)]
          exact hpos₀ w hw_notZ
      -- Apply `local_absorb_uncovered_edge` with pivot `v` and endpoint `u`!
      obtain ⟨L', hL'_len, hL'_pd, hL'_union, hL'_v, hL'_u, hL'_other⟩ :=
        local_absorb_uncovered_edge Lk hLk_pd v u huv.symm hnot_k hu_pos hnb_pos
      have hv_untouched : ∀ (j : ℕ) (hj : j < M.length), j < k → v ≠ (M[j]).1 ∧ v ≠ (M[j]).2 := by
        intro j hj hjk
        have hd := hM.2 k j hk_lt hj (by omega)
        exact ⟨hd.2.2.1, hd.2.2.2⟩
      refine ⟨L', hL'_len.trans hLk_len, hL'_pd, ?_, ?_, ?_⟩
      · rw [hL'_union, hLk_union]
        ext e
        simp only [Set.mem_insert_iff, Set.mem_union, Set.mem_ofPred_eq]
        constructor
        · rintro (rfl | hdiff | ⟨j, hj, hjk, rfl⟩)
          · exact Or.inr ⟨k, hk_lt, Nat.lt_succ_self k, Sym2.eq_swap⟩
          · exact Or.inl hdiff
          · exact Or.inr ⟨j, hj, Nat.lt_succ_of_lt hjk, rfl⟩
        · rintro (hdiff | ⟨j, hj, hjk, rfl⟩)
          · exact Or.inr (Or.inl hdiff)
          · rcases Nat.lt_succ_iff_lt_or_eq.mp hjk with hlt | rfl
            · exact Or.inr (Or.inr ⟨j, hj, hlt, rfl⟩)
            · exact Or.inl Sym2.eq_swap
      · intro j hj hjk
        rcases Nat.lt_succ_iff_lt_or_eq.mp hjk with hlt | rfl
        · have hd := hM.2 j k hj hk_lt (by omega)
          have h1 := hL'_other (M[j]).2 hd.2.2.2 hd.2.2.1
          have h2 := hL'_other (M[j]).1 hd.2.1 hd.1
          rw [h1, h2]
          exact hLk_done j hj hlt
        · rw [hL'_v, hLk_rem v hv_untouched, hLk_rem u hu_untouched] at *
          exact ⟨rfl, hL'_u⟩
      · intro x hx
        have hxk := hx k hk_lt (Nat.lt_succ_self k)
        rw [hL'_other x hxk.2 hxk.1]
        exact hLk_rem x (fun j hj hjk => hx j hj (Nat.lt_succ_of_lt hjk))
  obtain ⟨L, hlen, hpd, hunion, hdone, hrem⟩ := hstep M.length le_rfl
  have hunion_G : edgeUnion L = G.edgeSet := by
    rw [hunion]
    ext e
    simp only [Set.mem_union, Set.mem_sdiff, Set.mem_ofPred_eq]
    constructor
    · rintro (⟨he, _⟩ | ⟨j, hj, _, rfl⟩)
      · exact he
      · exact hM.1 _ (List.getElem_mem hj)
    · intro he
      by_cases hM_mem : e ∈ matchingEdgeSet M
      · rcases hM_mem with ⟨p, hp, rfl⟩
        rw [List.mem_iff_getElem] at hp
        rcases hp with ⟨j, hj, rfl⟩
        exact Or.inr ⟨j, hj, hj, rfl⟩
      · exact Or.inl ⟨he, hM_mem⟩
  refine ⟨L, ⟨hpd, hunion_G⟩, hlen,
    fun i hi => (hdone i hi hi).1,
    fun i hi => (hdone i hi hi).2,
    fun w hw => hrem w (fun j hj _ => hw _ (List.getElem_mem hj))⟩

/- ## 3. `HasCleanPair` from Semi-Induced Matchings (`g = 2r` & `g = 2r + 1`) -/

/-- Helper: lift `IsPathListDecomp (delEdges G E) L'` into `G` via `homLe`. -/
private lemma map_delEdges_decomp {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} (E : Set (Sym2 V))
    {L' : List (PathPiece (delEdges G E))} (hL' : IsPathListDecomp (delEdges G E) L') :
    let hle := delEdges_le G E
    let L₀ := L'.map (PathPiece.map (homLe hle) (homLe_injective hle))
    L₀.length = L'.length ∧
    PairwiseEdgeDisj L₀ ∧
    edgeUnion L₀ = G.edgeSet \ E ∧
    (∀ v : V, endCount L₀ v = endCount L' v) := by
  let hle := delEdges_le G E
  let L₀ := L'.map (PathPiece.map (homLe hle) (homLe_injective hle))
  refine ⟨List.length_map _, hL'.1.map _ _, ?_,
    fun v => endCount_map_apply (homLe hle) (homLe_injective hle) L' v⟩
  rw [edgeUnion_map, hL'.2, delEdges_edgeSet]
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

/-- Helper: positive degree from adjacency. -/
private lemma degree_pos_of_adj' {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {u v : V} (h : G.Adj u v) : 1 ≤ G.degree u := by
  rw [← G.card_neighborFinset_eq_degree]
  exact Finset.card_pos.mpr ⟨v, (SimpleGraph.mem_neighborFinset G u v).mpr h⟩

/-- **Theorem 2 (`hasCleanPair_of_semiInducedMatching_even`, `g = 2r`):**
If `M : List (V × V)` is a semi-induced vertex-disjoint matching of `G` whose endpoints are
EXACTLY the even-degree vertices of `G`, then **`HasCleanPair G`** holds! -/
theorem hasCleanPair_of_semiInducedMatching_even {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (M : List (V × V)) (hM : IsDisjMatching G M) (hSemi : IsSemiInduced G M)
    (heven_in : ∀ p ∈ M, Even (G.degree p.1) ∧ Even (G.degree p.2))
    (hodd_out : ∀ v : V, (∀ p ∈ M, v ≠ p.1 ∧ v ≠ p.2) → Odd (G.degree v)) :
    HasCleanPair G := by
  classical
  let H := delEdges G (matchingEdgeSet M)
  obtain ⟨hdeg_in, hdeg_out⟩ := degree_delEdges_matching G M hM
  -- Step 1: Every vertex of H = G \ M has ODD degree!
  have hH_odd : ∀ v : V, Odd (H.degree v) := by
    intro v
    by_cases hv : ∃ p ∈ M, v = p.1 ∨ v = p.2
    · rcases hv with ⟨p, hp, rfl | rfl⟩
      · have hpos := degree_pos_of_adj' (hM.1 p hp)
        have hrel : H.degree p.1 + 1 = G.degree p.1 := (hdeg_in p hp).1
        rcases (heven_in p hp).1 with ⟨k, hk⟩
        exact ⟨k - 1, by omega⟩
      · have hpos := degree_pos_of_adj' (hM.1 p hp).symm
        have hrel : H.degree p.2 + 1 = G.degree p.2 := (hdeg_in p hp).2
        rcases (heven_in p hp).2 with ⟨k, hk⟩
        exact ⟨k - 1, by omega⟩
    · push Not at hv
      have hrel : H.degree v = G.degree v := hdeg_out v hv
      rw [hrel]
      exact hodd_out v hv
  -- Step 2: Apply `lovasz_all_odd_list` to H and map into G!
  obtain ⟨L₀', hL₀'_dec, _, hL₀'_end⟩ := lovasz_all_odd_list H hH_odd
  have hmap := map_delEdges_decomp (matchingEdgeSet M) hL₀'_dec
  let L₀ := L₀'.map (PathPiece.map (homLe (delEdges_le G (matchingEdgeSet M)))
    (homLe_injective (delEdges_le G (matchingEdgeSet M))))
  have hL₀_pd : PairwiseEdgeDisj L₀ := hmap.2.1
  have hL₀_union : edgeUnion L₀ = G.edgeSet \ matchingEdgeSet M := hmap.2.2.1
  have hL₀_end : ∀ v : V, endCount L₀ v = 1 := fun v => (hmap.2.2.2 v).trans (hL₀'_end v)
  -- Step 3: Forward absorption on M -> clean L₁ with evenSupport = {M[i].2}!
  obtain ⟨L₁, hL₁_dec, _, hL₁_snd, hL₁_fst, hL₁_out⟩ :=
    absorb_ordered_matching M hM hSemi L₀ hL₀_pd hL₀_union ∅
      (fun _ h => h.elim) (fun _ h => h.elim) (fun v _ => by rw [hL₀_end v])
  -- Step 4: Reverse absorption on M.reverse.map Prod.swap -> clean L₂ with evenSupport = {M[i].1}!
  let M' := M.reverse.map Prod.swap
  have hL₀_union' : edgeUnion L₀ = G.edgeSet \ matchingEdgeSet M' := by
    rw [matchingEdgeSet_reverse_swap]; exact hL₀_union
  obtain ⟨L₂, hL₂_dec, _, hL₂_snd, hL₂_fst, hL₂_out⟩ :=
    absorb_ordered_matching M' (isDisjMatching_reverse_swap hM) (isSemiInduced_reverse_swap hSemi)
      L₀ hL₀_pd hL₀_union' ∅
      (fun _ h => h.elim) (fun _ h => h.elim) (fun v _ => by rw [hL₀_end v])
  -- Helper: relate endpoints of M' back to endpoints of M!
  have hL₂_of_M : ∀ (i : ℕ) (hi : i < M.length),
      endCount L₂ (M[i]).1 = 2 ∧ endCount L₂ (M[i]).2 = 0 := by
    intro i hi
    let j := M.length - 1 - i
    have hj : j < M'.length := by simp [M']; omega
    have h1 := hL₂_snd j hj
    have h2 := hL₂_fst j hj
    have hget : M'[j] = (M[i]).swap := by
      have hidx : M.length - 1 - j = i := by omega
      simp only [M', List.getElem_map, List.getElem_reverse, hidx]
    rw [hget] at h1 h2
    simp only [Prod.snd_swap, Prod.fst_swap] at h1 h2
    rw [hL₀_end] at h1 h2
    exact ⟨h1, by omega⟩
  have hL₁_of_M : ∀ (i : ℕ) (hi : i < M.length),
      endCount L₁ (M[i]).2 = 2 ∧ endCount L₁ (M[i]).1 = 0 := by
    intro i hi
    have h1 := hL₁_snd i hi
    have h2 := hL₁_fst i hi
    rw [hL₀_end] at h1 h2
    exact ⟨h1, by omega⟩
  -- Verify cleanliness of L₁ and L₂, and disjointness of evenSupport!
  have hclean₁ : IsCleanDecomp G L₁ := by
    refine ⟨hL₁_dec, ?_, ?_⟩
    · intro v hv_odd
      have hout : ∀ p ∈ M, v ≠ p.1 ∧ v ≠ p.2 := by
        intro p hp
        exact ⟨fun h => by subst h; exact (Nat.not_even_iff_odd.mpr hv_odd) (heven_in p hp).1,
               fun h => by subst h; exact (Nat.not_even_iff_odd.mpr hv_odd) (heven_in p hp).2⟩
      rw [hL₁_out v hout, hL₀_end v]
    · intro v hv_ev
      by_cases hv : ∃ p ∈ M, v = p.1 ∨ v = p.2
      · rcases hv with ⟨p, hp, hvp⟩
        rw [List.mem_iff_getElem] at hp
        rcases hp with ⟨i, hi, rfl⟩
        rcases hvp with rfl | rfl
        · exact Or.inl (hL₁_of_M i hi).2
        · exact Or.inr (hL₁_of_M i hi).1
      · push Not at hv
        exact absurd hv_ev (Nat.not_even_iff_odd.mpr (hodd_out v hv))
  have hclean₂ : IsCleanDecomp G L₂ := by
    refine ⟨hL₂_dec, ?_, ?_⟩
    · intro v hv_odd
      have hout : ∀ p ∈ M', v ≠ p.1 ∧ v ≠ p.2 := by
        intro p hp
        rcases List.mem_map.mp hp with ⟨q, hq, rfl⟩
        have hqM := List.mem_reverse.mp hq
        exact ⟨fun h => by subst h; exact (Nat.not_even_iff_odd.mpr hv_odd) (heven_in q hqM).2,
               fun h => by subst h; exact (Nat.not_even_iff_odd.mpr hv_odd) (heven_in q hqM).1⟩
      rw [hL₂_out v hout, hL₀_end v]
    · intro v hv_ev
      by_cases hv : ∃ p ∈ M, v = p.1 ∨ v = p.2
      · rcases hv with ⟨p, hp, hvp⟩
        rw [List.mem_iff_getElem] at hp
        rcases hp with ⟨i, hi, rfl⟩
        rcases hvp with rfl | rfl
        · exact Or.inr (hL₂_of_M i hi).1
        · exact Or.inl (hL₂_of_M i hi).2
      · push Not at hv
        exact absurd hv_ev (Nat.not_even_iff_odd.mpr (hodd_out v hv))
  refine ⟨L₁, L₂, hclean₁, hclean₂, ?_⟩
  rw [Finset.disjoint_left]
  intro v hv₁ hv₂
  rw [mem_evenSupport] at hv₁ hv₂
  by_cases hv : ∃ p ∈ M, v = p.1 ∨ v = p.2
  · rcases hv with ⟨p, hp, hvp⟩
    rw [List.mem_iff_getElem] at hp
    rcases hp with ⟨i, hi, rfl⟩
    rcases hvp with rfl | rfl
    · have := (hL₁_of_M i hi).2; omega
    · have := (hL₂_of_M i hi).2; omega
  · push Not at hv
    exact (Nat.not_even_iff_odd.mpr (hodd_out v hv)) hv₁.1

/-- **Theorem 3 (`hasCleanPair_of_semiInducedMatching_odd`, `g = 2r + 1`):**
If `M : List (V × V)` is a semi-induced vertex-disjoint matching of `G` and `z : V` is one
leftover even-degree vertex disjoint from `M` with `∀ p ∈ M, ¬G.Adj z p.1` (and every vertex
outside `{z} ∪ V(M)` has odd degree), then **`HasCleanPair G`** holds! -/
theorem hasCleanPair_of_semiInducedMatching_odd {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (M : List (V × V)) (z : V) (hM : IsDisjMatching G M) (hSemi : IsSemiInduced G M)
    (hz_ev : Even (G.degree z))
    (hz_disj : ∀ p ∈ M, z ≠ p.1 ∧ z ≠ p.2)
    (hz_nonadj : ∀ p ∈ M, ¬G.Adj z p.1)
    (heven_in : ∀ p ∈ M, Even (G.degree p.1) ∧ Even (G.degree p.2))
    (hodd_out : ∀ v : V, v ≠ z → (∀ p ∈ M, v ≠ p.1 ∧ v ≠ p.2) → Odd (G.degree v)) :
    HasCleanPair G := by
  classical
  let H := delEdges G (matchingEdgeSet M)
  obtain ⟨hdeg_in, hdeg_out⟩ := degree_delEdges_matching G M hM
  -- Step 1: In H = G \ M, `z` is the UNIQUE even-degree vertex!
  have hH_z_ev : Even (H.degree z) := by
    have hrel : H.degree z = G.degree z := hdeg_out z hz_disj
    rwa [hrel]
  have hH_odd : ∀ v : V, v ≠ z → Odd (H.degree v) := by
    intro v hvz
    by_cases hv : ∃ p ∈ M, v = p.1 ∨ v = p.2
    · rcases hv with ⟨p, hp, rfl | rfl⟩
      · have hpos := degree_pos_of_adj' (hM.1 p hp)
        have hrel : H.degree p.1 + 1 = G.degree p.1 := (hdeg_in p hp).1
        rcases (heven_in p hp).1 with ⟨k, hk⟩
        exact ⟨k - 1, by omega⟩
      · have hpos := degree_pos_of_adj' (hM.1 p hp).symm
        have hrel : H.degree p.2 + 1 = G.degree p.2 := (hdeg_in p hp).2
        rcases (heven_in p hp).2 with ⟨k, hk⟩
        exact ⟨k - 1, by omega⟩
    · push Not at hv
      have hrel : H.degree v = G.degree v := hdeg_out v hv
      rw [hrel]
      exact hodd_out v hvz hv
  -- Step 2: Apply `lovasz_one_even_list` to (H, z): `endCount L₀' z = 0`, `1` everywhere else!
  obtain ⟨L₀', hL₀'_dec, _, hL₀'_z, hL₀'_other⟩ := lovasz_one_even_list H z hH_z_ev hH_odd
  -- Step 3: Build L₂ by reverse absorption directly from L₀' (keeping endCount z = 0, since ¬Adj z p.1)!
  have hmap₂ := map_delEdges_decomp (matchingEdgeSet M) hL₀'_dec
  let L₂₀ := L₀'.map (PathPiece.map (homLe (delEdges_le G (matchingEdgeSet M)))
    (homLe_injective (delEdges_le G (matchingEdgeSet M))))
  have hL₂₀_end : ∀ v : V, endCount L₂₀ v = endCount L₀' v := hmap₂.2.2.2
  let M' := M.reverse.map Prod.swap
  have hL₂₀_union' : edgeUnion L₂₀ = G.edgeSet \ matchingEdgeSet M' := by
    rw [matchingEdgeSet_reverse_swap]; exact hmap₂.2.2.1
  have hz_disj' : ∀ w ∈ ({z} : Set V), ∀ p ∈ M', w ≠ p.1 ∧ w ≠ p.2 := by
    intro w hw p hp
    rw [Set.mem_singleton_iff] at hw; subst hw
    rcases List.mem_map.mp hp with ⟨q, hq, rfl⟩
    have hd := hz_disj q (List.mem_reverse.mp hq)
    exact ⟨hd.2, hd.1⟩
  have hz_nonadj' : ∀ w ∈ ({z} : Set V), ∀ p ∈ M', ¬G.Adj w p.2 := by
    intro w hw p hp
    rw [Set.mem_singleton_iff] at hw; subst hw
    rcases List.mem_map.mp hp with ⟨q, hq, rfl⟩
    exact hz_nonadj q (List.mem_reverse.mp hq)
  obtain ⟨L₂, hL₂_dec, _, hL₂_snd, hL₂_fst, hL₂_out⟩ :=
    absorb_ordered_matching M' (isDisjMatching_reverse_swap hM) (isSemiInduced_reverse_swap hSemi)
      L₂₀ hmap₂.2.1 hL₂₀_union' {z} hz_disj' hz_nonadj'
      (fun v hvz => by rw [hL₂₀_end v, hL₀'_other v hvz])
  -- Step 4: Build L₁ by forward absorption!
  -- If `z` has a neighbor in H, split L₀' at `z` first (`endCount z = 2`), else `z` is isolated!
  have hL₁_ex : ∃ L₁ : List (PathPiece G),
      IsPathListDecomp G L₁ ∧
      (endCount L₁ z = 0 ∨ endCount L₁ z = 2) ∧
      (∀ (i : ℕ) (hi : i < M.length), endCount L₁ (M[i]).2 = 2 ∧ endCount L₁ (M[i]).1 = 0) ∧
      (∀ v : V, v ≠ z → (∀ p ∈ M, v ≠ p.1 ∧ v ≠ p.2) → endCount L₁ v = 1) := by
    by_cases hz_adj : ∃ w : V, H.Adj z w
    · rcases hz_adj with ⟨w, hzw⟩
      obtain ⟨L₁', hL₁'_dec, hL₁'_z, hL₁'_other⟩ := exists_split_at_internal hL₀'_dec hzw hL₀'_z
      have hmap₁ := map_delEdges_decomp (matchingEdgeSet M) hL₁'_dec
      let L₁₀ := L₁'.map (PathPiece.map (homLe (delEdges_le G (matchingEdgeSet M)))
        (homLe_injective (delEdges_le G (matchingEdgeSet M))))
      have hL₁₀_end : ∀ v : V, endCount L₁₀ v = endCount L₁' v := hmap₁.2.2.2
      have hpos₁ : ∀ v : V, v ∉ (∅ : Set V) → 1 ≤ endCount L₁₀ v := by
        intro v _
        rw [hL₁₀_end v]
        by_cases hvz : v = z
        · rw [hvz, hL₁'_z]; omega
        · rw [hL₁'_other v hvz, hL₀'_other v hvz]
      obtain ⟨L₁, hL₁_dec, _, hL₁_snd, hL₁_fst, hL₁_out⟩ :=
        absorb_ordered_matching M hM hSemi L₁₀ hmap₁.2.1 hmap₁.2.2.1 ∅
          (fun _ h => h.elim) (fun _ h => h.elim) hpos₁
      refine ⟨L₁, hL₁_dec, Or.inr ?_, ?_, ?_⟩
      · rw [hL₁_out z hz_disj, hL₁₀_end z, hL₁'_z]
      · intro i hi
        have h1 := hL₁_snd i hi
        have h2 := hL₁_fst i hi
        have hne1 : (M[i]).1 ≠ z := (hz_disj _ (List.getElem_mem hi)).1.symm
        have hne2 : (M[i]).2 ≠ z := (hz_disj _ (List.getElem_mem hi)).2.symm
        rw [hL₁₀_end, hL₁'_other _ hne2, hL₀'_other _ hne2] at h1
        rw [hL₁₀_end, hL₁'_other _ hne1, hL₀'_other _ hne1] at h2
        exact ⟨h1, by omega⟩
      · intro v hvz hvM
        rw [hL₁_out v hvM, hL₁₀_end v, hL₁'_other v hvz, hL₀'_other v hvz]
    · push Not at hz_adj
      -- `z` is isolated in H AND not in M, so `z` is isolated in G (hence `¬G.Adj z p.2` for all `p ∈ M`)!
      have hz_iso_G : ∀ w : V, ¬G.Adj z w := by
        intro w hzw
        apply hz_adj w
        refine ⟨hzw, ?_⟩
        rintro ⟨p, hp, heq⟩
        rw [Sym2.eq_iff] at heq
        have hd := hz_disj p hp
        rcases heq with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact hd.1 h1
        · exact hd.2 h1
      obtain ⟨L₁, hL₁_dec, _, hL₁_snd, hL₁_fst, hL₁_out⟩ :=
        absorb_ordered_matching M hM hSemi L₂₀ hmap₂.2.1 hmap₂.2.2.1 {z}
          (fun w hw p hp => by rw [Set.mem_singleton_iff] at hw; subst hw; exact hz_disj p hp)
          (fun w hw p _ => by rw [Set.mem_singleton_iff] at hw; subst hw; exact hz_iso_G p.2)
          (fun v hvz => by rw [hL₂₀_end v, hL₀'_other v hvz])
      refine ⟨L₁, hL₁_dec, Or.inl ?_, ?_, ?_⟩
      · rw [hL₁_out z hz_disj, hL₂₀_end z, hL₀'_z]
      · intro i hi
        have h1 := hL₁_snd i hi
        have h2 := hL₁_fst i hi
        have hne1 : (M[i]).1 ≠ z := (hz_disj _ (List.getElem_mem hi)).1.symm
        have hne2 : (M[i]).2 ≠ z := (hz_disj _ (List.getElem_mem hi)).2.symm
        rw [hL₂₀_end, hL₀'_other _ hne2] at h1
        rw [hL₂₀_end, hL₀'_other _ hne1] at h2
        exact ⟨h1, by omega⟩
      · intro v hvz hvM
        rw [hL₁_out v hvM, hL₂₀_end v, hL₀'_other v hvz]
  obtain ⟨L₁, hL₁_dec, hL₁_z, hL₁_of_M, hL₁_out⟩ := hL₁_ex
  -- Relate L₂ back to M and z!
  have hL₂_z : endCount L₂ z = 0 := by
    rw [hL₂_out z (fun p hp => hz_disj' z rfl p hp), hL₂₀_end z, hL₀'_z]
  have hL₂_of_M : ∀ (i : ℕ) (hi : i < M.length),
      endCount L₂ (M[i]).1 = 2 ∧ endCount L₂ (M[i]).2 = 0 := by
    intro i hi
    let j := M.length - 1 - i
    have hj : j < M'.length := by simp [M']; omega
    have h1 := hL₂_snd j hj
    have h2 := hL₂_fst j hj
    have hget : M'[j] = (M[i]).swap := by
      have hidx : M.length - 1 - j = i := by omega
      simp only [M', List.getElem_map, List.getElem_reverse, hidx]
    rw [hget] at h1 h2
    simp only [Prod.snd_swap, Prod.fst_swap] at h1 h2
    have hne1 : (M[i]).1 ≠ z := (hz_disj _ (List.getElem_mem hi)).1.symm
    have hne2 : (M[i]).2 ≠ z := (hz_disj _ (List.getElem_mem hi)).2.symm
    rw [hL₂₀_end, hL₀'_other _ hne1] at h1
    rw [hL₂₀_end, hL₀'_other _ hne2] at h2
    exact ⟨h1, by omega⟩
  -- Cleanliness of L₁ & L₂, and disjointness!
  have hclean₁ : IsCleanDecomp G L₁ := by
    refine ⟨hL₁_dec, ?_, ?_⟩
    · intro v hv_odd
      have hvz : v ≠ z := fun h => by subst h; exact (Nat.not_even_iff_odd.mpr hv_odd) hz_ev
      have hout : ∀ p ∈ M, v ≠ p.1 ∧ v ≠ p.2 := fun p hp =>
        ⟨fun h => by subst h; exact (Nat.not_even_iff_odd.mpr hv_odd) (heven_in p hp).1,
         fun h => by subst h; exact (Nat.not_even_iff_odd.mpr hv_odd) (heven_in p hp).2⟩
      exact hL₁_out v hvz hout
    · intro v hv_ev
      by_cases hvz : v = z
      · subst hvz; exact hL₁_z
      · by_cases hv : ∃ p ∈ M, v = p.1 ∨ v = p.2
        · rcases hv with ⟨p, hp, hvp⟩
          rw [List.mem_iff_getElem] at hp
          rcases hp with ⟨i, hi, rfl⟩
          rcases hvp with rfl | rfl
          · exact Or.inl (hL₁_of_M i hi).2
          · exact Or.inr (hL₁_of_M i hi).1
        · push Not at hv
          exact absurd hv_ev (Nat.not_even_iff_odd.mpr (hodd_out v hvz hv))
  have hclean₂ : IsCleanDecomp G L₂ := by
    refine ⟨hL₂_dec, ?_, ?_⟩
    · intro v hv_odd
      have hvz : v ≠ z := fun h => by subst h; exact (Nat.not_even_iff_odd.mpr hv_odd) hz_ev
      have hout : ∀ p ∈ M', v ≠ p.1 ∧ v ≠ p.2 := by
        intro p hp
        rcases List.mem_map.mp hp with ⟨q, hq, rfl⟩
        have hqM := List.mem_reverse.mp hq
        exact ⟨fun h => by subst h; exact (Nat.not_even_iff_odd.mpr hv_odd) (heven_in q hqM).2,
               fun h => by subst h; exact (Nat.not_even_iff_odd.mpr hv_odd) (heven_in q hqM).1⟩
      rw [hL₂_out v hout, hL₂₀_end v, hL₀'_other v hvz]
    · intro v hv_ev
      by_cases hvz : v = z
      · subst hvz; exact Or.inl hL₂_z
      · by_cases hv : ∃ p ∈ M, v = p.1 ∨ v = p.2
        · rcases hv with ⟨p, hp, hvp⟩
          rw [List.mem_iff_getElem] at hp
          rcases hp with ⟨i, hi, rfl⟩
          rcases hvp with rfl | rfl
          · exact Or.inr (hL₂_of_M i hi).1
          · exact Or.inl (hL₂_of_M i hi).2
        · push Not at hv
          exact absurd hv_ev (Nat.not_even_iff_odd.mpr (hodd_out v hvz hv))
  refine ⟨L₁, L₂, hclean₁, hclean₂, ?_⟩
  rw [Finset.disjoint_left]
  intro v hv₁ hv₂
  rw [mem_evenSupport] at hv₁ hv₂
  by_cases hvz : v = z
  · subst hvz; omega
  · by_cases hv : ∃ p ∈ M, v = p.1 ∨ v = p.2
    · rcases hv with ⟨p, hp, hvp⟩
      rw [List.mem_iff_getElem] at hp
      rcases hp with ⟨i, hi, rfl⟩
      rcases hvp with rfl | rfl
      · have := (hL₁_of_M i hi).2; omega
      · have := (hL₂_of_M i hi).2; omega
    · push Not at hv
      exact (Nat.not_even_iff_odd.mpr (hodd_out v hvz hv)) hv₁.1

/- ## 4. Immediate `PTreeStrong` & `PTree` Corollaries -/

theorem pTreeStrong_of_semiInducedMatching_even {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hnoiso : ∀ v : V, Even (G.degree v) → ∃ u : V, G.Adj v u)
    (M : List (V × V)) (hM : IsDisjMatching G M) (hSemi : IsSemiInduced G M)
    (heven_in : ∀ p ∈ M, Even (G.degree p.1) ∧ Even (G.degree p.2))
    (hodd_out : ∀ v : V, (∀ p ∈ M, v ≠ p.1 ∧ v ≠ p.2) → Odd (G.degree v)) :
    PTreeStrong G :=
  hasCleanPair_implies_pTreeStrong hnoiso
    (hasCleanPair_of_semiInducedMatching_even G M hM hSemi heven_in hodd_out)

theorem pTree_of_semiInducedMatching_even {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hnoiso : ∀ v : V, Even (G.degree v) → ∃ u : V, G.Adj v u)
    (M : List (V × V)) (hM : IsDisjMatching G M) (hSemi : IsSemiInduced G M)
    (heven_in : ∀ p ∈ M, Even (G.degree p.1) ∧ Even (G.degree p.2))
    (hodd_out : ∀ v : V, (∀ p ∈ M, v ≠ p.1 ∧ v ≠ p.2) → Odd (G.degree v)) :
    PTree G :=
  pTreeStrong_implies_pTree
    (pTreeStrong_of_semiInducedMatching_even G hnoiso M hM hSemi heven_in hodd_out)

theorem pTreeStrong_of_semiInducedMatching_odd {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hnoiso : ∀ v : V, Even (G.degree v) → ∃ u : V, G.Adj v u)
    (M : List (V × V)) (z : V) (hM : IsDisjMatching G M) (hSemi : IsSemiInduced G M)
    (hz_ev : Even (G.degree z))
    (hz_disj : ∀ p ∈ M, z ≠ p.1 ∧ z ≠ p.2)
    (hz_nonadj : ∀ p ∈ M, ¬G.Adj z p.1)
    (heven_in : ∀ p ∈ M, Even (G.degree p.1) ∧ Even (G.degree p.2))
    (hodd_out : ∀ v : V, v ≠ z → (∀ p ∈ M, v ≠ p.1 ∧ v ≠ p.2) → Odd (G.degree v)) :
    PTreeStrong G :=
  hasCleanPair_implies_pTreeStrong hnoiso
    (hasCleanPair_of_semiInducedMatching_odd G M z hM hSemi hz_ev hz_disj hz_nonadj
      heven_in hodd_out)

theorem pTree_of_semiInducedMatching_odd {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hnoiso : ∀ v : V, Even (G.degree v) → ∃ u : V, G.Adj v u)
    (M : List (V × V)) (z : V) (hM : IsDisjMatching G M) (hSemi : IsSemiInduced G M)
    (hz_ev : Even (G.degree z))
    (hz_disj : ∀ p ∈ M, z ≠ p.1 ∧ z ≠ p.2)
    (hz_nonadj : ∀ p ∈ M, ¬G.Adj z p.1)
    (heven_in : ∀ p ∈ M, Even (G.degree p.1) ∧ Even (G.degree p.2))
    (hodd_out : ∀ v : V, v ≠ z → (∀ p ∈ M, v ≠ p.1 ∧ v ≠ p.2) → Odd (G.degree v)) :
    PTree G :=
  pTreeStrong_implies_pTree
    (pTreeStrong_of_semiInducedMatching_odd G hnoiso M z hM hSemi hz_ev hz_disj hz_nonadj
      heven_in hodd_out)

end Erdos583.C1SemiMatching
