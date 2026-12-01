import C6EvenExt
import C1PTreeCut
import C5CleanPair

/-!
# Local Pivot-Chain Absorption & `G_E`-Leaf Stripping Reduction (`C1LocalPivot`)

Imports `C6EvenExt`, `C1PTreeCut`, and `C5CleanPair` (zero duplicated definitions!).
Works for ARBITRARY maximum degree `Δ` (both `H1` and `H2`)!

Main exported theorems:
1. `local_absorb_uncovered_edge`: Weakens `C6AllOdd.absorb_uncovered_edge` from the global
   hypothesis `∀ v ≠ p, 1 ≤ endCount L v` to the purely LOCAL hypothesis
   `1 ≤ endCount L y ∧ ∀ w, s(p, w) ∈ edgeUnion L → 1 ≤ endCount L w`.
2. `local_absorb_uncovered_edge_of_sub`: Subgraph version assuming
   `1 ≤ endCount L y ∧ ∀ w, H.Adj p w → 1 ≤ endCount L w`.
3. `odd_endCount_of_odd_degree` & `one_le_endCount_of_odd_degree`: For ANY path decomposition `L`
   of `G`, `Odd (G.degree v) → Odd (endCount L v)` and hence `1 ≤ endCount L v`.
4. `leaf_even_edge_absorb` & `leaf_even_edge_clean_absorb`: Any leaf `b` of the even-degree
   subgraph `G_E` (with unique even neighbor `a`) absorbs `s(a, b)` from `G' = G - ab` with
   ZERO new paths (`L.length = L'.length`), `endCount L b = endCount L' b + 1` (`= 2` if clean),
   `endCount L a + 1 = endCount L' a` (`= 0` if clean), and all other `endCount`s unchanged!
5. `isolated_even_edge_hasCleanPair`: For an isolated edge `s(a, b)` of `G_E`,
   `HasCleanPair (G - ab) → HasCleanPair G`.
6. `ge_forest_reduces_to_indep_even`: Strong induction stripping all leaves of `G_E` so ANY
   graph whose even-degree subgraph `G_E` is a forest reduces (preserving BOTH path count AND
   cleanliness!) directly to a subgraph `H ≤ G` whose even-degree vertices form an independent set!
7. `absorb_cycle_hitting_even_indep`: In any graph where `V_even` is an independent set, any simple
   cycle `C` containing an even-degree vertex `u` is absorbed into `L` with `+1` path,
   `endCount L' u = endCount L u + 2`, and all other `endCount`s unchanged!
-/

namespace Erdos583.C1LocalPivot

open SimpleGraph
open Erdos583.C6Api
open Erdos583.C6Lovasz
open Erdos583.C5BlockReduction
open Erdos583.C5BlockExt
open Erdos583.C6AllOdd
open Erdos583.C5CleanPair

/- ## 1. Local Pivot-Chain Absorption (`local_absorb_uncovered_edge`) -/

/-- Any edge `s(p, w) ∈ edgeUnion L` satisfies `G.Adj p w` (and in particular `w ≠ p`). -/
private lemma adj_of_mem_edgeUnion {V : Type*} {G : SimpleGraph V}
    {L : List (PathPiece G)} {p w : V} (h : s(p, w) ∈ edgeUnion L) : G.Adj p w := by
  rcases Set.mem_iUnion₂.mp h with ⟨P, _, hP⟩
  exact P.walk.toSubgraph.adj_sub hP

/-- **Theorem 1 (`local_absorb_uncovered_edge`):**
Given a pairwise edge-disjoint path list `L`, pivot `p : V`, uncovered edge
`s(p, y) ∈ G.edgeSet \ edgeUnion L`, and ONLY the local endpoint positivity hypotheses
`1 ≤ endCount L y` and `∀ w, s(p, w) ∈ edgeUnion L → 1 ≤ endCount L w`,
there exists `L' : List (PathPiece G)` absorbing `s(p, y)` with `L'.length = L.length`,
`endCount L' p = endCount L p + 1`, `endCount L' y + 1 = endCount L y`,
and all other `endCount`s unchanged! -/
theorem local_absorb_uncovered_edge {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (L : List (PathPiece G)) (hL : PairwiseEdgeDisj L)
    (p y : V) (hpy : G.Adj p y) (hnot : s(p, y) ∉ edgeUnion L)
    (hy_pos : 1 ≤ endCount L y)
    (hnb_pos : ∀ w : V, s(p, w) ∈ edgeUnion L → 1 ≤ endCount L w) :
    ∃ L' : List (PathPiece G),
      L'.length = L.length ∧
      PairwiseEdgeDisj L' ∧
      edgeUnion L' = insert s(p, y) (edgeUnion L) ∧
      endCount L' p = endCount L p + 1 ∧
      endCount L' y + 1 = endCount L y ∧
      (∀ v : V, v ≠ p → v ≠ y → endCount L' v = endCount L v) := by
  classical
  -- Restrict pivot domain strictly to Dom = {u : V // u = y ∨ s(p, u) ∈ edgeUnion L}!
  let Dom := {u : V // u = y ∨ s(p, u) ∈ edgeUnion L}
  have hdom_ne : ∀ v : Dom, v.val ≠ p := by
    intro v
    rcases v.property with hvy | hmem
    · rw [hvy]; exact hpy.ne.symm
    · exact (adj_of_mem_edgeUnion hmem).ne.symm
  have hdom_pos : ∀ v : Dom, 1 ≤ endCount L v.val := by
    intro v
    rcases v.property with hvy | hmem
    · rw [hvy]; exact hy_pos
    · exact hnb_pos v.val hmem
  -- Step 1: For each `v : Dom`, pick an index `idx v : Fin L.length` with `v` an endpoint!
  have hex_idx : ∀ v : Dom, ∃ i : Fin L.length,
      v.val = (L[i.val]).fst ∨ v.val = (L[i.val]).snd := by
    intro v
    have hpos : 0 < L.countP (fun P => decide (v.val = P.fst ∨ v.val = P.snd)) := by
      have := hdom_pos v; unfold endCount at this; omega
    obtain ⟨P, hPL, hPv⟩ := List.countP_pos_iff.mp hpos
    rw [List.mem_iff_getElem] at hPL
    rcases hPL with ⟨i, hi, rfl⟩
    exact ⟨⟨i, hi⟩, of_decide_eq_true hPv⟩
  choose idx hidx using hex_idx
  -- Step 2: Partial-injective map `step : Dom → Option Dom` (closed in `Dom` since `s(p, w) ∈ edgeUnion L`!)
  have hex_step : ∀ v : Dom,
      ∃ o : Option Dom,
        (o = none ∧ p ∉ (L[idx v]).walk.support) ∨
        (∃ w : Dom, o = some w ∧ IsFirstStepFrom (L[idx v]) p v.val w.val) := by
    intro v
    by_cases hp : p ∈ (L[idx v]).walk.support
    · obtain ⟨w, hw⟩ := exists_isFirstStepFrom (L[idx v]) (hidx v) hp (hdom_ne v).symm
      have hw_mem : s(p, w) ∈ edgeUnion L :=
        Set.mem_iUnion₂.mpr ⟨L[idx v], List.getElem_mem (idx v).isLt, isFirstStepFrom_edge_mem hw⟩
      exact ⟨some ⟨w, Or.inr hw_mem⟩, Or.inr ⟨⟨w, Or.inr hw_mem⟩, rfl, hw⟩⟩
    · exact ⟨none, Or.inl ⟨rfl, hp⟩⟩
  choose step hstep using hex_step
  -- Step 3: `y₀ ∉ range step` and partial-injectivity of `step`!
  let y₀ : Dom := ⟨y, Or.inl rfl⟩
  have hy_not_range : ∀ v : Dom, step v ≠ some y₀ := by
    intro v h
    rcases hstep v with ⟨hnone, _⟩ | ⟨w, hsome, hfs⟩
    · rw [hnone] at h; cases h
    · rw [hsome] at h
      have hwy : w = y₀ := Option.some.inj h
      rw [hwy] at hfs
      exact hnot (Set.mem_iUnion₂.mpr
        ⟨L[idx v], List.getElem_mem (idx v).isLt, isFirstStepFrom_edge_mem hfs⟩)
  have hstep_inj : ∀ v₁ v₂ w : Dom, step v₁ = some w → step v₂ = some w → v₁ = v₂ := by
    intro v₁ v₂ w h1 h2
    rcases hstep v₁ with ⟨hnone, _⟩ | ⟨w₁, hs1, hfs1⟩
    · rw [hnone] at h1; cases h1
    · rcases hstep v₂ with ⟨hnone, _⟩ | ⟨w₂, hs2, hfs2⟩
      · rw [hnone] at h2; cases h2
      · rw [hs1] at h1; rw [hs2] at h2
        have hw1 : w₁ = w := Option.some.inj h1
        have hw2 : w₂ = w := Option.some.inj h2
        subst hw1; subst hw2
        by_cases hidx_eq : idx v₁ = idx v₂
        · have hget : L[idx v₁] = L[idx v₂] := by
            have : ∀ {a b : Fin L.length}, a = b → L[a.val] = L[b.val] := by
              intro a b hab; cases hab; rfl
            exact this hidx_eq
          rw [hget] at hfs1
          exact Subtype.ext (isFirstStepFrom_same_path_eq hfs1 hfs2)
        · exfalso
          have hm1 := isFirstStepFrom_edge_mem hfs1
          have hm2 := isFirstStepFrom_edge_mem hfs2
          have hd : Disjoint (L[idx v₁]).walk.toSubgraph.edgeSet
              (L[idx v₂]).walk.toSubgraph.edgeSet := by
            rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hidx_eq) with hlt | hgt
            · exact List.pairwise_iff_getElem.mp hL (idx v₁).val (idx v₂).val
                (idx v₁).isLt (idx v₂).isLt hlt
            · exact (List.pairwise_iff_getElem.mp hL (idx v₂).val (idx v₁).val
                (idx v₂).isLt (idx v₁).isLt hgt).symm
          exact Set.disjoint_left.mp hd hm1 hm2
  -- Step 4: Iterate `step` from `y₀` until `none` and apply `absorb_chain`!
  let iter : ℕ → Option Dom := fun k => Nat.rec (some y₀) (fun _ acc => acc.bind step) k
  have hiter_inj : ∀ i j u, iter i = some u → iter j = some u → i = j := by
    intro i
    induction i with
    | zero =>
      intro j u hi hj
      cases j with
      | zero => rfl
      | succ j' =>
        exfalso
        have hu : u = y₀ := (Option.some.inj hi).symm
        subst hu
        change (iter j').bind step = some y₀ at hj
        cases hprev : iter j' with
        | none => rw [hprev] at hj; simp at hj
        | some v => rw [hprev] at hj; exact hy_not_range v hj
    | succ i' ih =>
      intro j u hi hj
      cases j with
      | zero =>
        exfalso
        have hu : u = y₀ := (Option.some.inj hj).symm
        subst hu
        change (iter i').bind step = some y₀ at hi
        cases hprev : iter i' with
        | none => rw [hprev] at hi; simp at hi
        | some v => rw [hprev] at hi; exact hy_not_range v hi
      | succ j' =>
        change (iter i').bind step = some u at hi
        change (iter j').bind step = some u at hj
        cases h1 : iter i' with
        | none => rw [h1] at hi; simp at hi
        | some v₁ =>
          cases h2 : iter j' with
          | none => rw [h2] at hj; simp at hj
          | some v₂ =>
            rw [h1] at hi; rw [h2] at hj
            have hv : v₁ = v₂ := hstep_inj v₁ v₂ u hi hj
            subst hv
            exact congrArg Nat.succ (ih j' v₁ h1 h2)
  have hex_none : ∃ k : ℕ, iter k = none := by
    refine Classical.byContradiction fun hall => ?_
    push Not at hall
    let N := Fintype.card Dom
    have hsome : ∀ i : Fin (N + 1), ∃ u, iter i.val = some u :=
      fun i => Option.ne_none_iff_exists'.mp (hall i.val)
    choose val hval using hsome
    have hlt : Fintype.card Dom < Fintype.card (Fin (N + 1)) := by simp [N]
    obtain ⟨a, b, hab, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt val hlt
    have : a.val = b.val := hiter_inj a.val b.val (val a) (hval a) (heq ▸ hval b)
    exact hab (Fin.ext this)
  let kmin := @Nat.find (fun n => iter n = none) (Classical.decPred _) hex_none
  have hkmin_spec : iter kmin = none :=
    @Nat.find_spec (fun n => iter n = none) (Classical.decPred _) hex_none
  have hkmin_pos : 0 < kmin := by
    by_contra h0
    have hk0 : kmin = 0 := by omega
    rw [hk0] at hkmin_spec
    cases hkmin_spec
  let m := kmin - 1
  have hm_succ : m + 1 = kmin := by omega
  have hsome_le : ∀ i : Fin (m + 1), ∃ u : Dom, iter i.val = some u := by
    intro i
    have hlt : i.val < kmin := by omega
    exact Option.ne_none_iff_exists'.mp
      (@Nat.find_min (fun n => iter n = none) (Classical.decPred _) hex_none i.val hlt)
  choose chain hchain using hsome_le
  have hchain0 : (chain 0).val = y := by
    have h0 := hchain 0
    have : chain 0 = y₀ := (Option.some.inj h0).symm
    exact congrArg Subtype.val this
  have habs := absorb_chain m L hL p (fun i => (chain i).val) (fun i => idx (chain i))
    (fun a b h => Fin.ext (hiter_inj a.val b.val (chain a) (hchain a) (Subtype.ext h ▸ hchain b)))
    (fun i => hdom_ne (chain i))
    (hchain0.symm ▸ hpy)
    (hchain0.symm ▸ hnot)
    (fun i => hidx (chain i))
    (by
      intro i
      have h1 := hchain i.castSucc
      rw [Fin.val_castSucc] at h1
      have h2 := hchain i.succ
      have hbind : (iter i.val).bind step = some (chain i.succ) := h2
      rw [h1] at hbind
      simp only [Option.bind_some] at hbind
      rcases hstep (chain i.castSucc) with ⟨hnone, _⟩ | ⟨w, hsome, hfs⟩
      · rw [hnone] at hbind; cases hbind
      · rw [hsome] at hbind
        have hw : w = chain i.succ := Option.some.inj hbind
        rwa [← hw])
    (by
      have hm_eq := hchain (Fin.last m)
      rw [Fin.val_last] at hm_eq
      have hlast_none : (iter m).bind step = none := by
        change iter (m + 1) = none; rw [hm_succ]; exact hkmin_spec
      rw [hm_eq] at hlast_none
      simp only [Option.bind_some] at hlast_none
      rcases hstep (chain (Fin.last m)) with ⟨_, hp_not⟩ | ⟨w, hsome, _⟩
      · exact hp_not
      · rw [hsome] at hlast_none; cases hlast_none)
  rw [hchain0] at habs
  exact habs

/-- Subgraph corollary of `local_absorb_uncovered_edge`: when `edgeUnion L = H.edgeSet` (`H ≤ G`),
only `1 ≤ endCount L y` and `∀ w, H.Adj p w → 1 ≤ endCount L w` are needed. -/
theorem local_absorb_uncovered_edge_of_sub {V : Type*} [Fintype V] [DecidableEq V]
    {G H : SimpleGraph V}
    (L : List (PathPiece G)) (hL : PairwiseEdgeDisj L) (hU : edgeUnion L = H.edgeSet)
    (p y : V) (hpy : G.Adj p y) (hnot : ¬H.Adj p y)
    (hy_pos : 1 ≤ endCount L y)
    (hnb_pos : ∀ w : V, H.Adj p w → 1 ≤ endCount L w) :
    ∃ L' : List (PathPiece G),
      L'.length = L.length ∧
      PairwiseEdgeDisj L' ∧
      edgeUnion L' = insert s(p, y) H.edgeSet ∧
      endCount L' p = endCount L p + 1 ∧
      endCount L' y + 1 = endCount L y ∧
      (∀ v : V, v ≠ p → v ≠ y → endCount L' v = endCount L v) := by
  have hnot' : s(p, y) ∉ edgeUnion L := by rwa [hU, SimpleGraph.mem_edgeSet]
  have hnb' : ∀ w : V, s(p, w) ∈ edgeUnion L → 1 ≤ endCount L w := by
    intro w hw; rw [hU, SimpleGraph.mem_edgeSet] at hw; exact hnb_pos w hw
  simpa only [hU] using local_absorb_uncovered_edge L hL p y hpy hnot' hy_pos hnb'

/- ## 2. Parity of `endCount` for Arbitrary Path Decompositions -/

section Parity
open scoped Classical

/-- Number of edges in `edgeUnion L` incident to `v` has the same parity as `endCount L v`. -/
private lemma card_incEdges_edgeUnion_parity {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (L : List (PathPiece G)) (hL : PairwiseEdgeDisj L) (v : V) :
    (Finset.univ.filter (fun e : Sym2 V => e ∈ edgeUnion L ∧ v ∈ e)).card % 2 =
      endCount L v % 2 := by
  induction L with
  | nil =>
    have hEmpty : Finset.univ.filter (fun e : Sym2 V => e ∈ edgeUnion ([] : List (PathPiece G)) ∧ v ∈ e) = ∅ := by
      ext e; simp [edgeUnion_nil]
    rw [hEmpty]; simp [endCount]
  | cons P tl ih =>
    have hdisj_head : ∀ Q ∈ tl, Disjoint P.walk.toSubgraph.edgeSet Q.walk.toSubgraph.edgeSet :=
      (List.pairwise_cons.mp hL).1
    have htl_pd : PairwiseEdgeDisj tl := (List.pairwise_cons.mp hL).2
    have hih := ih htl_pd
    let A : Finset (Sym2 V) :=
      Finset.univ.filter (fun e => e ∈ P.walk.toSubgraph.edgeSet ∧ v ∈ e)
    let B : Finset (Sym2 V) :=
      Finset.univ.filter (fun e => e ∈ edgeUnion tl ∧ v ∈ e)
    have hAB_disj : Disjoint A B := by
      rw [Finset.disjoint_left]
      intro e heA heB
      simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and] at heA heB
      rcases Set.mem_iUnion₂.mp heB.1 with ⟨Q, hQ, heQ⟩
      exact Set.disjoint_left.mp (hdisj_head Q hQ) heA.1 heQ
    have hAB_union :
        Finset.univ.filter (fun e : Sym2 V => e ∈ edgeUnion (P :: tl) ∧ v ∈ e) = A ∪ B := by
      ext e
      simp only [A, B, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        edgeUnion_cons, Set.mem_union]
      tauto
    have hA_eq : A = incEdges P.walk.toSubgraph v := by
      ext e
      simp only [A, incEdges, Finset.mem_filter, Finset.mem_univ, true_and]
    have hA_par : A.card % 2 = (if v = P.fst ∨ v = P.snd then 1 else 0) % 2 := by
      rw [hA_eq]
      by_cases h1 : v = P.fst
      · subst h1
        rw [card_incEdges_startpoint_of_isPath P.isPath P.ne_ends]
        simp
      · by_cases h2 : v = P.snd
        · subst h2
          rw [card_incEdges_endpoint_of_isPath P.isPath P.ne_ends]
          simp
        · have hev := even_incEdges_of_isPath_of_ne_endpoints P.isPath h1 h2
          rcases hev with ⟨k, hk⟩
          rw [if_neg (not_or.mpr ⟨h1, h2⟩), hk]
          omega
    have hB_par : B.card % 2 = endCount tl v % 2 := hih
    rw [hAB_union, Finset.card_union_of_disjoint hAB_disj, endCount_cons]
    change (A.card + B.card) % 2 =
      ((if v = P.fst ∨ v = P.snd then 1 else 0) + endCount tl v) % 2
    omega

/-- For ANY path decomposition `L` of `G` and ANY vertex `v`, `G.degree v` and `endCount L v`
have the same parity. -/
theorem degree_mod_two_eq_endCount_mod_two {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {L : List (PathPiece G)}
    (hL : IsPathListDecomp G L) (v : V) :
    G.degree v % 2 = endCount L v % 2 := by
  have hpar := card_incEdges_edgeUnion_parity L hL.1 v
  rw [hL.2] at hpar
  rw [← G.card_incidenceFinset_eq_degree v]
  convert hpar using 3
  ext e
  simp only [SimpleGraph.mem_incidenceFinset, Finset.mem_filter, Finset.mem_univ, true_and]
  rfl

theorem odd_endCount_of_odd_degree {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {L : List (PathPiece G)}
    (hL : IsPathListDecomp G L) {v : V} (hodd : Odd (G.degree v)) :
    Odd (endCount L v) := by
  have hpar := degree_mod_two_eq_endCount_mod_two hL v
  rcases hodd with ⟨k, hk⟩
  refine ⟨endCount L v / 2, ?_⟩
  omega

theorem one_le_endCount_of_odd_degree {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {L : List (PathPiece G)}
    (hL : IsPathListDecomp G L) {v : V} (hodd : Odd (G.degree v)) :
    1 ≤ endCount L v := by
  rcases odd_endCount_of_odd_degree hL hodd with ⟨k, hk⟩
  omega

end Parity

/- ## 3. Even Subgraph `G_E`, Leaf-Edge Deletion, & `leaf_even_edge_absorb` -/

/-- The subgraph `G_E` of `G` consisting of edges between two even-degree vertices of `G`. -/
def evenSubgraph {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    SimpleGraph V where
  Adj u v := G.Adj u v ∧ Even (G.degree u) ∧ Even (G.degree v)
  symm := ⟨fun _ _ ⟨h, hu, hv⟩ => ⟨h.symm, hv, hu⟩⟩
  loopless := ⟨fun _ ⟨h, _, _⟩ => G.loopless.irrefl _ h⟩

/-- `b` is a leaf of `G_E` with unique even-degree neighbor `a` in `G`. -/
def IsEvenLeaf {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (b a : V) : Prop :=
  G.Adj a b ∧ Even (G.degree a) ∧ Even (G.degree b) ∧
    ∀ w : V, G.Adj b w → w ≠ a → Odd (G.degree w)

/-- The even-degree subgraph `G_E` is acyclic (a forest). -/
def IsEvenForest {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  (evenSubgraph G).IsAcyclic

/-- The even-degree vertices of `G` form an independent set (`E(G_E) = ∅`). -/
def IsEvenIndepSet {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∀ u v : V, G.Adj u v → Even (G.degree u) → Odd (G.degree v)

/-- Degree update when deleting a single edge `s(a, b)` from `G`. -/
lemma degree_delEdge {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {a b : V} (hab : G.Adj a b)
    [DecidableRel (delEdges G {s(a, b)}).Adj] :
    (delEdges G {s(a, b)}).degree a + 1 = G.degree a ∧
    (delEdges G {s(a, b)}).degree b + 1 = G.degree b ∧
    ∀ v : V, v ≠ a → v ≠ b → (delEdges G {s(a, b)}).degree v = G.degree v := by
  let G' := delEdges G {s(a, b)}
  have hnb : ∀ v : V, G'.neighborFinset v =
      if v = a then (G.neighborFinset a).erase b
      else if v = b then (G.neighborFinset b).erase a
      else G.neighborFinset v := by
    intro v
    ext w
    simp only [SimpleGraph.mem_neighborFinset]
    split_ifs with hva hvb
    · subst hva
      simp only [Finset.mem_erase, SimpleGraph.mem_neighborFinset, G', delEdges,
        Set.mem_singleton_iff, Sym2.eq_iff, true_and]
      constructor
      · rintro ⟨haw, hne⟩
        exact ⟨fun h => hne (Or.inl h), haw⟩
      · rintro ⟨hwb, haw⟩
        refine ⟨haw, ?_⟩
        rintro (rfl | ⟨h1, _⟩)
        · exact hwb rfl
        · exact hab.ne h1
    · subst hvb
      simp only [Finset.mem_erase, SimpleGraph.mem_neighborFinset, G', delEdges,
        Set.mem_singleton_iff, Sym2.eq_iff, true_and]
      constructor
      · rintro ⟨hbw, hne⟩
        exact ⟨fun h => hne (Or.inr h), hbw⟩
      · rintro ⟨hwa, hbw⟩
        refine ⟨hbw, ?_⟩
        rintro (⟨h1, _⟩ | rfl)
        · exact hab.ne.symm h1
        · exact hwa rfl
    · simp only [SimpleGraph.mem_neighborFinset, G', delEdges, Set.mem_singleton_iff, Sym2.eq_iff]
      constructor
      · exact And.left
      · intro hvw
        refine ⟨hvw, ?_⟩
        rintro (⟨h1, _⟩ | ⟨h1, _⟩)
        · exact hva h1
        · exact hvb h1
  refine ⟨?_, ?_, ?_⟩
  · rw [← G'.card_neighborFinset_eq_degree, ← G.card_neighborFinset_eq_degree, hnb a, if_pos rfl]
    have hmem : b ∈ G.neighborFinset a := (SimpleGraph.mem_neighborFinset G a b).mpr hab
    have hcard := Finset.card_erase_of_mem hmem
    have hpos : 1 ≤ (G.neighborFinset a).card := Finset.card_pos.mpr ⟨b, hmem⟩
    omega
  · rw [← G'.card_neighborFinset_eq_degree, ← G.card_neighborFinset_eq_degree, hnb b,
      if_neg hab.ne.symm, if_pos rfl]
    have hmem : a ∈ G.neighborFinset b := (SimpleGraph.mem_neighborFinset G b a).mpr hab.symm
    have hcard := Finset.card_erase_of_mem hmem
    have hpos : 1 ≤ (G.neighborFinset b).card := Finset.card_pos.mpr ⟨a, hmem⟩
    omega
  · intro v hva hvb
    rw [← G'.card_neighborFinset_eq_degree, ← G.card_neighborFinset_eq_degree, hnb v,
      if_neg hva, if_neg hvb]

private lemma degree_pos_of_adj {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {u v : V} (h : G.Adj u v) : 1 ≤ G.degree u := by
  rw [← G.card_neighborFinset_eq_degree]
  exact Finset.card_pos.mpr ⟨v, (SimpleGraph.mem_neighborFinset G u v).mpr h⟩

/-- **Theorem 2 (`leaf_even_edge_absorb`):**
If `b` is a leaf of `G_E` with unique even neighbor `a`, then ANY path decomposition `L'` of
`G' = delEdges G {s(a, b)}` lifts to a path decomposition `L` of `G` with ZERO new paths
(`L.length = L'.length`), `endCount L b = endCount L' b + 1`, `endCount L a + 1 = endCount L' a`,
and all other `endCount`s unchanged! -/
theorem leaf_even_edge_absorb {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {b a : V}
    (hleaf : IsEvenLeaf G b a)
    [DecidableRel (delEdges G {s(a, b)}).Adj]
    {L' : List (PathPiece (delEdges G {s(a, b)}))}
    (hL' : IsPathListDecomp (delEdges G {s(a, b)}) L') :
    ∃ L : List (PathPiece G),
      IsPathListDecomp G L ∧
      L.length = L'.length ∧
      endCount L b = endCount L' b + 1 ∧
      endCount L a + 1 = endCount L' a ∧
      (∀ v : V, v ≠ b → v ≠ a → endCount L v = endCount L' v) := by
  let G' := delEdges G {s(a, b)}
  have hle : G' ≤ G := delEdges_le G _
  obtain ⟨hdeg_a, hdeg_b, hdeg_other⟩ := degree_delEdge G hleaf.1
  have hpos_a : 1 ≤ G.degree a := degree_pos_of_adj hleaf.1
  -- Map L' into G via homLe
  let M : List (PathPiece G) := L'.map (PathPiece.map (homLe hle) (homLe_injective hle))
  have hM_pd : PairwiseEdgeDisj M := hL'.1.map (homLe hle) (homLe_injective hle)
  have hM_len : M.length = L'.length := List.length_map _
  have hM_end : ∀ v : V, endCount M v = endCount L' v :=
    fun v => endCount_map_apply (homLe hle) (homLe_injective hle) L' v
  have hM_union : edgeUnion M = G'.edgeSet := by
    rw [edgeUnion_map, hL'.2]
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
  -- Check local endpoint positivity in G' at a and all G'-neighbors of b!
  have hdeg_a' : G'.degree a + 1 = G.degree a := hdeg_a
  have hodd_a' : Odd (G'.degree a) := by
    rcases hleaf.2.1 with ⟨k, hk⟩
    exact ⟨k - 1, by omega⟩
  have ha_pos : 1 ≤ endCount M a := by
    rw [hM_end a]; exact one_le_endCount_of_odd_degree hL' hodd_a'
  have hnb_pos : ∀ w : V, G'.Adj b w → 1 ≤ endCount M w := by
    intro w hbw'
    have hbw : G.Adj b w := hbw'.1
    have hwa : w ≠ a := by
      intro h; subst h
      exact hbw'.2 (by simp [Sym2.eq_swap])
    have hwb : w ≠ b := hbw.ne.symm
    have hodd_w' : Odd (G'.degree w) := by
      rw [hdeg_other w hwa hwb]
      exact hleaf.2.2.2 w hbw hwa
    rw [hM_end w]
    exact one_le_endCount_of_odd_degree hL' hodd_w'
  have hnot_ba : ¬G'.Adj b a := fun h => h.2 (by simp [Sym2.eq_swap])
  obtain ⟨L, hlen, hpd, hunion, hend_b, hend_a, hend_other⟩ :=
    local_absorb_uncovered_edge_of_sub M hM_pd hM_union b a hleaf.1.symm hnot_ba ha_pos hnb_pos
  have hunion_G : edgeUnion L = G.edgeSet := by
    rw [hunion, delEdges_edgeSet]
    ext e
    simp only [Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff]
    constructor
    · rintro (rfl | ⟨he, _⟩)
      · exact hleaf.1.symm
      · exact he
    · intro he
      by_cases h : e = s(b, a)
      · exact Or.inl h
      · exact Or.inr ⟨he, fun h' => h (h'.trans Sym2.eq_swap)⟩
  refine ⟨L, ⟨hpd, hunion_G⟩, hlen.trans hM_len, ?_, ?_, ?_⟩
  · rwa [hM_end b] at hend_b
  · rwa [hM_end a] at hend_a
  · intro v hvb hva
    rw [hend_other v hvb hva, hM_end v]

/-- Clean-decomposition corollary of `leaf_even_edge_absorb`:
an `IsCleanDecomp` of `G - ab` lifts to an `IsCleanDecomp` of `G` with `L.length = L'.length`,
`endCount L b = 2`, `endCount L a = 0`, and `evenSupport G L = insert b (evenSupport G' L')`! -/
theorem leaf_even_edge_clean_absorb {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {b a : V}
    (hleaf : IsEvenLeaf G b a)
    [DecidableRel (delEdges G {s(a, b)}).Adj]
    {L' : List (PathPiece (delEdges G {s(a, b)}))}
    (hclean' : IsCleanDecomp (delEdges G {s(a, b)}) L') :
    ∃ L : List (PathPiece G),
      IsCleanDecomp G L ∧
      L.length = L'.length ∧
      endCount L b = 2 ∧
      endCount L a = 0 ∧
      (∀ v : V, v ≠ b → v ≠ a → endCount L v = endCount L' v) := by
  let G' := delEdges G {s(a, b)}
  obtain ⟨hdeg_a, hdeg_b, hdeg_other⟩ := degree_delEdge G hleaf.1
  have hdeg_a' : G'.degree a + 1 = G.degree a := hdeg_a
  have hdeg_b' : G'.degree b + 1 = G.degree b := hdeg_b
  have hpos_a : 1 ≤ G.degree a := degree_pos_of_adj hleaf.1
  have hpos_b : 1 ≤ G.degree b := degree_pos_of_adj hleaf.1.symm
  have hodd_a' : Odd (G'.degree a) := by rcases hleaf.2.1 with ⟨k, hk⟩; exact ⟨k - 1, by omega⟩
  have hodd_b' : Odd (G'.degree b) := by rcases hleaf.2.2.1 with ⟨k, hk⟩; exact ⟨k - 1, by omega⟩
  have he'a : endCount L' a = 1 := hclean'.2.1 a hodd_a'
  have he'b : endCount L' b = 1 := hclean'.2.1 b hodd_b'
  obtain ⟨L, hdec, hlen, heb, hea, hother⟩ := leaf_even_edge_absorb G hleaf hclean'.1
  have heb2 : endCount L b = 2 := by omega
  have hea0 : endCount L a = 0 := by omega
  refine ⟨L, ⟨hdec, ?_, ?_⟩, hlen, heb2, hea0, hother⟩
  · intro v hodd_v
    have hvb : v ≠ b := fun h => by subst h; exact (Nat.not_even_iff_odd.mpr hodd_v) hleaf.2.2.1
    have hva : v ≠ a := fun h => by subst h; exact (Nat.not_even_iff_odd.mpr hodd_v) hleaf.2.1
    rw [hother v hvb hva]
    exact hclean'.2.1 v (by rwa [hdeg_other v hva hvb])
  · intro v hev_v
    by_cases hvb : v = b
    · subst hvb; exact Or.inr heb2
    · by_cases hva : v = a
      · subst hva; exact Or.inl hea0
      · rw [hother v hvb hva]
        exact hclean'.2.2 v (by rwa [hdeg_other v hva hvb])

/-- **Isolated `G_E`-edge `HasCleanPair` Lift:**
If `s(a, b)` is an isolated edge of `G_E` (both `b` and `a` are leaves of `G_E`), then
`HasCleanPair (G - ab) → HasCleanPair G`! -/
theorem isolated_even_edge_hasCleanPair {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {a b : V}
    (hleaf_b : IsEvenLeaf G b a) (hleaf_a : IsEvenLeaf G a b)
    [DecidableRel (delEdges G {s(a, b)}).Adj]
    (hcp' : HasCleanPair (delEdges G {s(a, b)})) :
    HasCleanPair G := by
  classical
  let G' := delEdges G {s(a, b)}
  let G'' := delEdges G {s(b, a)}
  obtain ⟨L₁', L₂', hc₁', hc₂', hdisj'⟩ := hcp'
  obtain ⟨L₁, hc₁, _, hb₁, ha₁, ho₁⟩ := leaf_even_edge_clean_absorb G hleaf_b hc₁'
  -- Map L₂' along the identity graph isomorphism G' ≃g G''
  have hle_ba : G' ≤ G'' := fun u v ⟨huv, hne⟩ =>
    ⟨huv, fun h => hne (by simpa [Sym2.eq_swap] using h)⟩
  have hle_ab : G'' ≤ G' := fun u v ⟨huv, hne⟩ =>
    ⟨huv, fun h => hne (by simpa [Sym2.eq_swap] using h)⟩
  let L₂'' : List (PathPiece G'') := L₂'.map (PathPiece.map (homLe hle_ba) (homLe_injective hle_ba))
  have hdeg_eq : ∀ v : V, G''.degree v = G'.degree v := by
    intro v
    rw [← G''.card_neighborFinset_eq_degree, ← G'.card_neighborFinset_eq_degree]
    congr 1; ext w
    simp only [SimpleGraph.mem_neighborFinset]
    exact ⟨fun h => hle_ab h, fun h => hle_ba h⟩
  have hL₂''_end : ∀ v : V, endCount L₂'' v = endCount L₂' v :=
    fun v => endCount_map_apply (homLe hle_ba) (homLe_injective hle_ba) L₂' v
  have hc₂'' : IsCleanDecomp G'' L₂'' := by
    refine ⟨⟨hc₂'.1.1.map _ _, ?_⟩, ?_, ?_⟩
    · rw [edgeUnion_map, hc₂'.1.2]
      dsimp only [G', G'']
      rw [delEdges_edgeSet, delEdges_edgeSet]
      ext e
      simp only [Set.mem_image, Set.mem_sdiff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨e₀, ⟨he₀, hne⟩, rfl⟩
        have heq : Sym2.map (homLe hle_ba) e₀ = e₀ := by
          induction e₀ using Sym2.ind with | _ x y => rfl
        rw [heq]
        exact ⟨he₀, fun h => hne (h.trans Sym2.eq_swap)⟩
      · rintro ⟨he, hne⟩
        refine ⟨e, ⟨he, fun h => hne (h.trans Sym2.eq_swap)⟩, ?_⟩
        induction e using Sym2.ind with | _ x y => rfl
    · intro v hv; rw [hL₂''_end v]; exact hc₂'.2.1 v (by rwa [← hdeg_eq v])
    · intro v hv; rw [hL₂''_end v]; exact hc₂'.2.2 v (by rwa [← hdeg_eq v])
  obtain ⟨L₂, hc₂, _, ha₂, hb₂, ho₂⟩ := leaf_even_edge_clean_absorb G hleaf_a hc₂''
  obtain ⟨_, _, hdeg_other⟩ := degree_delEdge G hleaf_b.1
  refine ⟨L₁, L₂, hc₁, hc₂, ?_⟩
  rw [Finset.disjoint_left]
  intro v hv₁ hv₂
  rw [mem_evenSupport] at hv₁ hv₂
  by_cases hva : v = a
  · subst hva; omega
  · by_cases hvb : v = b
    · subst hvb; omega
    · have hev' : Even (G'.degree v) := by rw [hdeg_other v hva hvb]; exact hv₁.1
      have h1 : v ∈ evenSupport G' L₁' := by
        rw [mem_evenSupport]; exact ⟨hev', by rw [← ho₁ v hvb hva]; exact hv₁.2⟩
      have h2 : v ∈ evenSupport G' L₂' := by
        rw [mem_evenSupport]; exact ⟨hev', by rw [← hL₂''_end v, ← ho₂ v hva hvb]; exact hv₂.2⟩
      exact Finset.disjoint_left.mp hdisj' h1 h2

/- ## 4. Full Leaf-Stripping Reduction (`ge_forest_reduces_to_indep_even`) -/

/-- Every nonempty finite acyclic simple graph has a vertex of degree 1 (a leaf `b` with unique
neighbor `a`). -/
private lemma exists_leaf_of_isAcyclic_nonempty {V : Type*} [Fintype V] [DecidableEq V]
    (F : SimpleGraph V) (hacyc : F.IsAcyclic) (hne : F.edgeSet.Nonempty) :
    ∃ a b : V, F.Adj a b ∧ ∀ w : V, F.Adj b w → w = a := by
  classical
  let S : Set ℕ := {k : ℕ | ∃ (u v : V) (p : F.Walk u v), p.IsPath ∧ p.length = k}
  have hS_ne : S.Nonempty := by
    rcases hne with ⟨e, he⟩
    induction e using Sym2.ind with | _ x y =>
    exact ⟨1, x, y, SimpleGraph.Walk.cons he .nil,
      SimpleGraph.Walk.IsPath.cons SimpleGraph.Walk.IsPath.nil (by simp [he.ne]), rfl⟩
  have hS_bdd : BddAbove S := by
    refine ⟨Fintype.card V, ?_⟩
    rintro k ⟨u, v, p, hp, rfl⟩
    have hlen : p.support.length = p.length + 1 := p.length_support
    have hcard : p.support.length ≤ Fintype.card V := hp.support_nodup.length_le_card
    omega
  have h1_mem : ∃ k ∈ S, 1 ≤ k := by
    rcases hne with ⟨e, he⟩
    induction e using Sym2.ind with | _ x y =>
    exact ⟨1, ⟨x, y, SimpleGraph.Walk.cons he .nil,
      SimpleGraph.Walk.IsPath.cons SimpleGraph.Walk.IsPath.nil (by simp [he.ne]), rfl⟩, le_rfl⟩
  let kmax := sSup S
  have hkmax_mem : kmax ∈ S := Nat.sSup_mem hS_ne hS_bdd
  have hkmax_ge1 : 1 ≤ kmax := by
    rcases h1_mem with ⟨k, hkS, hk1⟩
    exact le_trans hk1 (le_csSup hS_bdd hkS)
  rcases hkmax_mem with ⟨u, b, p, hp, hplen⟩
  have hrev_not_nil : ¬p.reverse.Nil := by
    intro hnil
    have h0 : p.reverse.length = 0 := SimpleGraph.Walk.Nil.length_eq_zero hnil
    rw [SimpleGraph.Walk.length_reverse] at h0
    omega
  let a := p.reverse.snd
  have hba : F.Adj b a := p.reverse.adj_snd hrev_not_nil
  refine ⟨a, b, hba.symm, ?_⟩
  intro w hbw
  by_contra hwa
  by_cases hw_in : w ∈ p.support
  · have hw_rev : w ∈ p.reverse.support := by simpa using hw_in
    let q := p.reverse.takeUntil w hw_rev
    have hq_path : q.IsPath := hp.reverse.takeUntil hw_rev
    have hq_ne_nil : ¬q.Nil := by
      intro hnil
      exact hbw.ne (SimpleGraph.Walk.Nil.eq hnil)
    have hq_ge2 : 2 ≤ q.length := by
      cases hq_eq : q with
      | nil => exact absurd (by simp [hq_eq]) hq_ne_nil
      | @cons _ z _ hbz q' =>
        cases q' with
        | nil =>
          have hw_eq : w = a := by
            have hprefix := SimpleGraph.Walk.take_spec p.reverse hw_rev
            change q.append (p.reverse.dropUntil w hw_rev) = p.reverse at hprefix
            rw [hq_eq] at hprefix
            have hsnd := congrArg SimpleGraph.Walk.snd hprefix
            simpa [a] using hsnd
          exact absurd hw_eq hwa
        | cons _ _ => simp
    have hcyc : (SimpleGraph.Walk.cons hbw.symm q).IsCycle := by
      rw [SimpleGraph.Walk.cons_isCycle_iff]
      refine ⟨hq_path, ?_⟩
      intro hmem_edges
      cases hq_eq : q with
      | nil => exact absurd (by simp [hq_eq]) hq_ne_nil
      | @cons _ z _ hbz q' =>
        rw [hq_eq] at hmem_edges hq_path hq_ge2
        simp only [SimpleGraph.Walk.edges_cons, List.mem_cons, Sym2.eq_iff] at hmem_edges
        rcases hmem_edges with (⟨h1, _⟩ | ⟨hwz, _⟩) | hin
        · exact hbw.ne h1.symm
        · subst hwz
          cases q' with
          | nil =>
            change 2 ≤ 1 at hq_ge2; omega
          | cons _ _ =>
            have hnd := hq_path.support_nodup
            simp only [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
            exact hnd.2.1 (SimpleGraph.Walk.end_mem_support _)
        · have hb_in : b ∈ q'.support :=
            SimpleGraph.Walk.fst_mem_support_of_mem_edges q' (by simpa [Sym2.eq_swap] using hin)
          have hnd := hq_path.support_nodup
          simp only [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
          exact hnd.1 hb_in
    exact hacyc _ hcyc
  · let p_ext : F.Walk w u := SimpleGraph.Walk.cons hbw.symm p.reverse
    have hp_ext : p_ext.IsPath :=
      SimpleGraph.Walk.IsPath.cons hp.reverse (by simpa using hw_in)
    have hmem_ext : kmax + 1 ∈ S :=
      ⟨w, u, p_ext, hp_ext, by simp [p_ext, hplen]⟩
    have hle := le_csSup hS_bdd hmem_ext
    omega

/-- Deleting a leaf edge `s(a, b)` of `G_E` keeps `G_E` a forest with strictly fewer edges! -/
private lemma evenSubgraph_delEdge_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {b a : V}
    (hleaf : IsEvenLeaf G b a)
    [DecidableRel (delEdges G {s(a, b)}).Adj] :
    evenSubgraph (delEdges G {s(a, b)}) ≤ evenSubgraph G := by
  let G' := delEdges G {s(a, b)}
  obtain ⟨hdeg_a, hdeg_b, hdeg_other⟩ := degree_delEdge G hleaf.1
  have hdeg_a' : G'.degree a + 1 = G.degree a := hdeg_a
  have hdeg_b' : G'.degree b + 1 = G.degree b := hdeg_b
  have hpos_a : 1 ≤ G.degree a := degree_pos_of_adj hleaf.1
  have hpos_b : 1 ≤ G.degree b := degree_pos_of_adj hleaf.1.symm
  have hodd_a' : Odd (G'.degree a) := by rcases hleaf.2.1 with ⟨k, hk⟩; exact ⟨k - 1, by omega⟩
  have hodd_b' : Odd (G'.degree b) := by rcases hleaf.2.2.1 with ⟨k, hk⟩; exact ⟨k - 1, by omega⟩
  intro u v ⟨huv', hu', hv'⟩
  have hua : u ≠ a := fun h => by subst h; exact (Nat.not_even_iff_odd.mpr hodd_a') hu'
  have hub : u ≠ b := fun h => by subst h; exact (Nat.not_even_iff_odd.mpr hodd_b') hu'
  have hva : v ≠ a := fun h => by subst h; exact (Nat.not_even_iff_odd.mpr hodd_a') hv'
  have hvb : v ≠ b := fun h => by subst h; exact (Nat.not_even_iff_odd.mpr hodd_b') hv'
  exact ⟨huv'.1, by rwa [← hdeg_other u hua hub], by rwa [← hdeg_other v hva hvb]⟩

/-- **Theorem 3 (`ge_forest_reduces_to_indep_even` — Complete `G_E` Leaf-Stripping Reduction):**
For EVERY graph `G` whose even-degree subgraph `G_E` is a forest (`IsEvenForest G`), there exists
a subgraph `H ≤ G` such that:
1. `IsEvenIndepSet H` (the even-degree vertices of `H` form an independent set!),
2. ANY path decomposition `L_H` of `H` lifts to a path decomposition `L_G` of `G` with
   **`L_G.length = L_H.length`** (ZERO new paths!),
3. ANY clean decomposition `L_H` of `H` lifts to a clean decomposition `L_G` of `G` with
   **`L_G.length = L_H.length`**! -/
theorem ge_forest_reduces_to_indep_even {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hfor : IsEvenForest G) :
    ∃ (H : SimpleGraph V) (_ : DecidableRel H.Adj),
      H ≤ G ∧
      IsEvenIndepSet H ∧
      (∀ L_H : List (PathPiece H), IsPathListDecomp H L_H →
        ∃ L_G : List (PathPiece G), IsPathListDecomp G L_G ∧ L_G.length = L_H.length) ∧
      (∀ L_H : List (PathPiece H), IsCleanDecomp H L_H →
        ∃ L_G : List (PathPiece G), IsCleanDecomp G L_G ∧ L_G.length = L_H.length) := by
  classical
  suffices ∀ (m : ℕ) (G : SimpleGraph V) [DecidableRel G.Adj],
      G.edgeFinset.card = m → IsEvenForest G →
      ∃ (H : SimpleGraph V) (_ : DecidableRel H.Adj),
        H ≤ G ∧
        IsEvenIndepSet H ∧
        (∀ L_H : List (PathPiece H), IsPathListDecomp H L_H →
          ∃ L_G : List (PathPiece G), IsPathListDecomp G L_G ∧ L_G.length = L_H.length) ∧
        (∀ L_H : List (PathPiece H), IsCleanDecomp H L_H →
          ∃ L_G : List (PathPiece G), IsCleanDecomp G L_G ∧ L_G.length = L_H.length) from
    this G.edgeFinset.card G rfl hfor
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro G _ hm hfor
    by_cases hne : (evenSubgraph G).edgeSet.Nonempty
    · obtain ⟨a, b, habE, huniq⟩ := exists_leaf_of_isAcyclic_nonempty (evenSubgraph G) hfor hne
      have hleaf : IsEvenLeaf G b a := by
        refine ⟨habE.1, habE.2.1, habE.2.2, ?_⟩
        intro w hbw hwa
        rw [← Nat.not_even_iff_odd]
        intro hev_w
        exact hwa (huniq w ⟨hbw, habE.2.2, hev_w⟩)
      let G' := delEdges G {s(a, b)}
      have hG'_le : G' ≤ G := delEdges_le G _
      have hG'_lt : G'.edgeFinset.card < m := by
        rw [← hm]
        exact card_edgeFinset_delEdges_lt G {s(a, b)} (e := s(a, b)) hleaf.1 rfl
      have hG'_for : IsEvenForest G' := by
        have hsub : evenSubgraph G' ≤ evenSubgraph G := evenSubgraph_delEdge_le G hleaf
        intro v c hc
        exact hfor (c.map (homLe hsub)) (hc.map (homLe_injective hsub))
      obtain ⟨H, instH, hHG', hHind, hlift, hlift_clean⟩ :=
        ih G'.edgeFinset.card hG'_lt G' rfl hG'_for
      refine ⟨H, instH, le_trans hHG' hG'_le, hHind, ?_, ?_⟩
      · intro L_H hdec_H
        obtain ⟨L', hdec', hlen'⟩ := hlift L_H hdec_H
        obtain ⟨L_G, hdec_G, hlen_G, _, _, _⟩ := leaf_even_edge_absorb G hleaf hdec'
        exact ⟨L_G, hdec_G, hlen_G.trans hlen'⟩
      · intro L_H hclean_H
        obtain ⟨L', hclean', hlen'⟩ := hlift_clean L_H hclean_H
        obtain ⟨L_G, hclean_G, hlen_G, _, _, _⟩ := leaf_even_edge_clean_absorb G hleaf hclean'
        exact ⟨L_G, hclean_G, hlen_G.trans hlen'⟩
    · have hind : IsEvenIndepSet G := by
        intro u v huv hev_u
        rw [← Nat.not_even_iff_odd]
        intro hev_v
        exact hne ⟨s(u, v), huv, hev_u, hev_v⟩
      refine ⟨G, inferInstance, le_rfl, hind,
        fun L_H h => ⟨L_H, h, rfl⟩,
        fun L_H h => ⟨L_H, h, rfl⟩⟩

/- ## 5. Cycle-Absorption Lemma for `G_E = Independent Set` -/

/-- **Theorem 4 (`absorb_cycle_hitting_even_indep`):**
In ANY graph `G` where `V_even` is an independent set (`IsEvenIndepSet G`), if `L` is a pairwise
edge-disjoint path list with `1 ≤ endCount L v` for all odd-degree vertices `v` of `G`, and
`c : G.Walk u u` is an uncovered simple cycle based at an even-degree vertex `u`, then `c` is
absorbed into `L` as a single additional path (`L'.length = L.length + 1`), with
`endCount L' u = endCount L u + 2` and ALL other `endCount`s unchanged! -/
theorem absorb_cycle_hitting_even_indep {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hind : IsEvenIndepSet G)
    (L : List (PathPiece G)) (hL : PairwiseEdgeDisj L)
    (hodd_pos : ∀ v : V, Odd (G.degree v) → 1 ≤ endCount L v)
    {u : V} (hu_ev : Even (G.degree u))
    (c : G.Walk u u) (hc : c.IsCycle)
    (hdisj : Disjoint c.toSubgraph.edgeSet (edgeUnion L)) :
    ∃ L' : List (PathPiece G),
      L'.length = L.length + 1 ∧
      PairwiseEdgeDisj L' ∧
      edgeUnion L' = c.toSubgraph.edgeSet ∪ edgeUnion L ∧
      endCount L' u = endCount L u + 2 ∧
      (∀ v : V, v ≠ u → endCount L' v = endCount L v) := by
  cases c with
  | nil => exact absurd rfl hc.ne_nil
  | @cons _ w _ hadj q =>
    have hq_path : q.IsPath := by simpa using hc.isPath_tail
    have hwu : w ≠ u := hadj.ne.symm
    have hnot_uw : s(u, w) ∉ edgeUnion L := by
      have hmem : s(u, w) ∈ (SimpleGraph.Walk.cons hadj q).toSubgraph.edgeSet := by
        rw [SimpleGraph.Walk.mem_edges_toSubgraph]; simp
      exact Set.disjoint_left.mp hdisj hmem
    have hw_odd : Odd (G.degree w) := hind u w hadj hu_ev
    have hw_pos : 1 ≤ endCount L w := hodd_pos w hw_odd
    have hnb_pos : ∀ z : V, s(u, z) ∈ edgeUnion L → 1 ≤ endCount L z :=
      fun z hz => hodd_pos z (hind u z (adj_of_mem_edgeUnion hz) hu_ev)
    obtain ⟨L₁, hL₁_len, hL₁_pd, hL₁_union, hL₁_u, hL₁_w, hL₁_other⟩ :=
      local_absorb_uncovered_edge L hL u w hadj hnot_uw hw_pos hnb_pos
    let Q : PathPiece G := ⟨w, u, q, hq_path, hwu⟩
    have hQ_disj_L₁ : ∀ P ∈ L₁, Disjoint Q.walk.toSubgraph.edgeSet P.walk.toSubgraph.edgeSet := by
      intro P hP
      rw [Set.disjoint_left]
      intro e heQ heP
      have heL₁ : e ∈ edgeUnion L₁ := Set.mem_iUnion₂.mpr ⟨P, hP, heP⟩
      rw [hL₁_union, Set.mem_insert_iff] at heL₁
      rcases heL₁ with rfl | heL
      · have hnd := hc.isTrail.edges_nodup
        simp only [SimpleGraph.Walk.edges_cons, List.nodup_cons] at hnd
        have hmem_e : s(u, w) ∈ q.edges := by rwa [← SimpleGraph.Walk.mem_edges_toSubgraph]
        exact hnd.1 hmem_e
      · have hmem_c : e ∈ (SimpleGraph.Walk.cons hadj q).toSubgraph.edgeSet := by
          rw [SimpleGraph.Walk.mem_edges_toSubgraph, SimpleGraph.Walk.edges_cons, List.mem_cons]
          exact Or.inr (by rwa [← SimpleGraph.Walk.mem_edges_toSubgraph])
        exact Set.disjoint_left.mp hdisj hmem_c heL
    have hQ_pd : PairwiseEdgeDisj (Q :: L₁) := List.pairwise_cons.mpr ⟨hQ_disj_L₁, hL₁_pd⟩
    have hQ_union : edgeUnion (Q :: L₁) =
        (SimpleGraph.Walk.cons hadj q).toSubgraph.edgeSet ∪ edgeUnion L := by
      rw [edgeUnion_cons, hL₁_union]
      ext e
      simp only [Q, Set.mem_union, Set.mem_insert_iff, SimpleGraph.Walk.mem_edges_toSubgraph,
        SimpleGraph.Walk.edges_cons, List.mem_cons]
      tauto
    refine ⟨Q :: L₁, by simp [hL₁_len], hQ_pd, hQ_union, ?_, ?_⟩
    · simp only [endCount_cons, Q, hwu.symm, or_true, ↓reduceIte, hL₁_u]; omega
    · intro v hvu
      by_cases hvw : v = w
      · subst hvw
        simp only [endCount_cons, Q, true_or, ↓reduceIte]; omega
      · simp only [endCount_cons, Q, hvw, hvu, or_self, ↓reduceIte, zero_add]
        exact hL₁_other v hvu hvw

end Erdos583.C1LocalPivot
