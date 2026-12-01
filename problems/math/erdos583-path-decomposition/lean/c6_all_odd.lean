import C5BlockExt
import C6LovaszBase

/-!
# Erdős Problem 583 — Unconditional Proof of Lovász's All-Odd-Degree Theorem (Coworker 6)

Self-contained, zero-sorry Lean 4 formalization of Lovász's (1968) All-Odd-Degree Path
Decomposition Theorem (via Coworker 4's atomic pivot-absorption / partial-injective-map proof)
and its immediate corollary for graphs with at most one even-degree vertex (`g ≤ 1`):

1. `forest_path_decomp`: every finite acyclic graph `F` decomposes into `(oddVerts F).card / 2`
   edge-disjoint simple paths (`endCount = 1` on odd vertices, `0` on even vertices).
2. `flip_half_path`: atomic single-path rotation replacing `p - w₁ - ... - y` with
   `p - y - ... - w₁`, preserving vertex set, edge-disjointness, and the untouched `p → z` half.
3. `absorb_chain`: induction on chain length `m` absorbing an uncovered edge `(p, w₀)` with
   `endCount' p = endCount p + 1`, `endCount' w₀ = endCount w₀ - 1`, all others unchanged.
4. `exists_pivot_chain`: finite pigeonhole on the partial-injective map `step` on `V \ {p}`
   producing a valid absorption chain whenever `∀ v ≠ p, 1 ≤ endCount L v`.
5. `lovasz_all_odd_list` & `lovasz_all_odd`: every finite graph with all odd degrees decomposes
   into `n / 2` edge-disjoint simple paths with `endCount L v = 1` for all `v`!
6. `pTree_of_all_odd`: unconditional `PTree B` for every all-odd graph (plugging directly into
   `C5BlockExt.pTree_of_all_odd_decomp`!).
7. `erdos_583_of_at_most_one_even`: unconditional `Erdos583` bound for every finite graph with
   at most one even-degree vertex!
-/

set_option linter.style.moduleDocstring false

open SimpleGraph Erdos583.C6Api Erdos583.C6Lovasz Erdos583.C5BlockReduction Erdos583.C5BlockExt

namespace Erdos583.C6AllOdd

/-! ## 0. Small Helpers on Graph Edge Deletion & List Mutation -/

/-- Delete a set of edges `E` from `G` (represented via `Adj a b := G.Adj a b ∧ s(a, b) ∉ E`). -/
def delEdges {V : Type*} (G : SimpleGraph V) (E : Set (Sym2 V)) : SimpleGraph V where
  Adj a b := G.Adj a b ∧ s(a, b) ∉ E
  symm := ⟨fun _ _ h => ⟨h.1.symm, fun h' => h.2 (by rwa [Sym2.eq_swap] at h')⟩⟩
  loopless := ⟨fun a h => G.loopless.irrefl a h.1⟩

/-- Graph homomorphism induced by `G₁ ≤ G₂`. -/
def homLe {V : Type*} {G₁ G₂ : SimpleGraph V} (h : G₁ ≤ G₂) : G₁ →g G₂ where
  toFun := id
  map_rel' hab := h hab

lemma homLe_injective {V : Type*} {G₁ G₂ : SimpleGraph V} (h : G₁ ≤ G₂) :
    Function.Injective (homLe h) := Function.injective_id

lemma delEdges_le {V : Type*} (G : SimpleGraph V) (E : Set (Sym2 V)) :
    delEdges G E ≤ G := fun _ _ h => h.1

lemma delEdges_edgeSet {V : Type*} (G : SimpleGraph V) (E : Set (Sym2 V)) :
    (delEdges G E).edgeSet = G.edgeSet \ E := by
  ext e
  induction e using Sym2.ind with | _ a b =>
  rfl

lemma delEdges_isAcyclic {V : Type*} {G : SimpleGraph V} (h : G.IsAcyclic) (E : Set (Sym2 V)) :
    (delEdges G E).IsAcyclic := by
  intro v c hc
  exact h (c.map (homLe (delEdges_le G E))) (hc.map (homLe_injective (delEdges_le G E)))

lemma degree_delEdges_subgraph {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (H : G.Subgraph)
    [DecidableRel (delEdges G H.edgeSet).Adj] (v : V) :
    (delEdges G H.edgeSet).degree v + (incEdges H v).card = G.degree v := by
  classical
  rw [← card_graphIncEdges_eq_degree (delEdges G H.edgeSet) v,
      ← card_graphIncEdges_eq_degree G v]
  have hdisj : Disjoint (graphIncEdges (delEdges G H.edgeSet) v) (incEdges H v) := by
    rw [Finset.disjoint_left]
    intro e h1 h2
    simp only [graphIncEdges, incEdges, Finset.mem_filter, Finset.mem_univ, true_and,
      delEdges_edgeSet, Set.mem_sdiff] at h1 h2
    exact h1.1.2 h2.1
  have hunion : graphIncEdges (delEdges G H.edgeSet) v ∪ incEdges H v = graphIncEdges G v := by
    ext e
    simp only [Finset.mem_union, graphIncEdges, incEdges, Finset.mem_filter, Finset.mem_univ,
      true_and, delEdges_edgeSet, Set.mem_sdiff]
    constructor
    · rintro (⟨⟨heG, _⟩, hv⟩ | ⟨heH, hv⟩)
      · exact ⟨heG, hv⟩
      · exact ⟨H.edgeSet_subset heH, hv⟩
    · rintro ⟨heG, hv⟩
      by_cases heH : e ∈ H.edgeSet
      · exact Or.inr ⟨heH, hv⟩
      · exact Or.inl ⟨⟨heG, heH⟩, hv⟩
  rw [← Finset.card_union_of_disjoint hdisj, hunion]

lemma card_edgeFinset_delEdges_lt {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (E : Set (Sym2 V))
    [DecidableRel (delEdges G E).Adj] {e : Sym2 V} (heG : e ∈ G.edgeSet) (heE : e ∈ E) :
    (delEdges G E).edgeFinset.card < G.edgeFinset.card := by
  refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩)
  · intro x hx
    rw [mem_edgeFinset, delEdges_edgeSet] at hx
    exact mem_edgeFinset.mpr hx.1
  · intro hEq
    have : e ∈ (delEdges G E).edgeFinset := by rw [hEq]; exact mem_edgeFinset.mpr heG
    rw [mem_edgeFinset, delEdges_edgeSet] at this
    exact this.2 heE

lemma endCount_set {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (L : List (PathPiece G)) (i : Fin L.length) (Q' : PathPiece G) (v : V) :
    endCount (L.set i.val Q') v + (if v = (L[i.val]).fst ∨ v = (L[i.val]).snd then 1 else 0) =
      endCount L v + (if v = Q'.fst ∨ v = Q'.snd then 1 else 0) := by
  induction L with
  | nil => exact Fin.elim0 i
  | cons P L' ih =>
    rcases i with ⟨idx, hidx⟩
    cases idx with
    | zero =>
      simp only [List.set_cons_zero, endCount_cons, List.getElem_cons_zero]
      omega
    | succ k =>
      simp only [List.set_cons_succ, endCount_cons, List.getElem_cons_succ]
      have hsub := ih ⟨k, Nat.lt_of_succ_lt_succ hidx⟩
      dsimp only at hsub
      omega

lemma pairwiseEdgeDisj_set {V : Type*} {G : SimpleGraph V}
    {L : List (PathPiece G)} (hL : PairwiseEdgeDisj L) (i : Fin L.length) (Q' : PathPiece G)
    (hdisj : ∀ (j : Fin L.length), j ≠ i →
      Disjoint Q'.walk.toSubgraph.edgeSet (L[j.val]).walk.toSubgraph.edgeSet) :
    PairwiseEdgeDisj (L.set i.val Q') := by
  rw [PairwiseEdgeDisj, List.pairwise_iff_getElem] at hL ⊢
  intro a b ha hb hab
  simp only [List.length_set] at ha hb
  by_cases hai : a = i.val
  · subst hai
    have hbi : b ≠ i.val := Nat.ne_of_gt hab
    rw [List.getElem_set_self, List.getElem_set_ne (Ne.symm hbi)]
    exact hdisj ⟨b, hb⟩ (fun h => hbi (congrArg Fin.val h))
  · by_cases hbi : b = i.val
    · subst hbi
      rw [List.getElem_set_ne (Ne.symm hai), List.getElem_set_self]
      exact (hdisj ⟨a, ha⟩ (fun h => hai (congrArg Fin.val h))).symm
    · rw [List.getElem_set_ne (Ne.symm hai), List.getElem_set_ne (Ne.symm hbi)]
      exact hL a b ha hb hab

lemma edgeUnion_set {V : Type*} {G : SimpleGraph V}
    (L : List (PathPiece G)) (i : Fin L.length) (Q' : PathPiece G)
    (hL : PairwiseEdgeDisj L) :
    edgeUnion (L.set i.val Q') =
      Q'.walk.toSubgraph.edgeSet ∪ (edgeUnion L \ (L[i.val]).walk.toSubgraph.edgeSet) := by
  ext e
  simp only [edgeUnion, Set.mem_iUnion, Set.mem_union, Set.mem_sdiff, exists_prop]
  constructor
  · rintro ⟨P, hP, he⟩
    rw [List.mem_iff_getElem] at hP
    rcases hP with ⟨j, hj, rfl⟩
    simp only [List.length_set] at hj
    by_cases hji : j = i.val
    · subst hji
      rw [List.getElem_set_self] at he
      exact Or.inl he
    · rw [List.getElem_set_ne (Ne.symm hji)] at he
      right
      refine ⟨⟨L[j], List.getElem_mem hj, he⟩, ?_⟩
      intro hei
      have hd : Disjoint (L[j]).walk.toSubgraph.edgeSet (L[i.val]).walk.toSubgraph.edgeSet := by
        rcases lt_or_gt_of_ne hji with hlt | hgt
        · exact List.pairwise_iff_getElem.mp hL j i.val hj i.isLt hlt
        · exact (List.pairwise_iff_getElem.mp hL i.val j i.isLt hj hgt).symm
      exact Set.disjoint_left.mp hd he hei
  · rintro (heQ | ⟨⟨P, hP, heP⟩, heNot⟩)
    · refine ⟨Q', ?_, heQ⟩
      rw [List.mem_iff_getElem]
      exact ⟨i.val, by simp, by simp⟩
    · rw [List.mem_iff_getElem] at hP
      rcases hP with ⟨j, hj, rfl⟩
      have hji : j ≠ i.val := by intro h; subst h; exact heNot heP
      refine ⟨L[j], ?_, heP⟩
      rw [List.mem_iff_getElem]
      exact ⟨j, by simpa using hj, by rw [List.getElem_set_ne (Ne.symm hji)]⟩

lemma getElem_edges_eq_mk {V : Type*} {G : SimpleGraph V} :
    ∀ {u v : V} (w : G.Walk u v) (i : ℕ) (hi : i < w.edges.length),
      w.edges[i] = s(w.getVert i, w.getVert (i + 1))
  | _, _, Walk.nil, _, hi => by simp at hi
  | _, _, Walk.cons h w', 0, _ => by simp
  | _, _, Walk.cons h w', i + 1, hi => by
    simp only [Walk.edges_cons, List.getElem_cons_succ, Walk.getVert_cons_succ]
    exact getElem_edges_eq_mk w' i (Nat.lt_of_succ_lt_succ hi)

lemma takeUntil_append_left_end {V : Type*} [DecidableEq V] {G : SimpleGraph V} :
    ∀ {a b c : V} (p : G.Walk a b) (q : G.Walk b c), p.IsPath →
      ∀ (hm : b ∈ (p.append q).support),
      (p.append q).takeUntil b hm = p
  | _, _, _, Walk.nil, _, _, _ => by simp
  | a, b, _, Walk.cons h p', q, hp, _ => by
    have hiff := (Walk.cons_isPath_iff h p').mp hp
    have hab : a ≠ b := fun heq => hiff.2 (heq ▸ Walk.end_mem_support p')
    simp only [Walk.cons_append, Walk.takeUntil, dif_neg hab]
    exact congrArg (Walk.cons h) (takeUntil_append_left_end p' q hiff.1 _)

/-! ## 1. Lemma 1: Forest Path Decomposition (`forest_path_decomp`) -/

/-- Any finite acyclic graph `F` decomposes into `(oddVerts F).card / 2` edge-disjoint simple paths
with `endCount = 1` on odd vertices and `0` on even vertices. -/
theorem forest_path_decomp {V : Type*} [Fintype V] [DecidableEq V]
    (F : SimpleGraph V) [DecidableRel F.Adj] (hacyc : F.IsAcyclic) :
    ∃ L : List (PathPiece F),
      IsPathListDecomp F L ∧
      (∀ v : V, endCount L v = if Odd (F.degree v) then 1 else 0) ∧
      L.length = (oddVerts F).card / 2 := by
  classical
  -- Helper deriving `L.length = (oddVerts F).card / 2` from the `endCount` invariant:
  have hlen_of : ∀ (F : SimpleGraph V) [DecidableRel F.Adj] (L : List (PathPiece F)),
      (∀ v : V, endCount L v = if Odd (F.degree v) then 1 else 0) →
      L.length = (oddVerts F).card / 2 := by
    intro F _ L hend
    have hsum := sum_endCount_eq_two_mul_length L
    have hrhs : (∑ v : V, endCount L v) = (oddVerts F).card := by
      simp_rw [hend]
      rw [Finset.sum_boole]
      simp [oddVerts]
    omega
  -- Strong induction on `m = F.edgeFinset.card`!
  suffices ∀ (m : ℕ) (F : SimpleGraph V) [DecidableRel F.Adj],
      F.edgeFinset.card = m → F.IsAcyclic →
      ∃ L : List (PathPiece F),
        IsPathListDecomp F L ∧
        (∀ v : V, endCount L v = if Odd (F.degree v) then 1 else 0) by
    obtain ⟨L, hL, hend⟩ := this F.edgeFinset.card F rfl hacyc
    exact ⟨L, hL, hend, hlen_of F L hend⟩
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro F _ hm hacyc
    by_cases hemp : F.edgeFinset = ∅
    · refine ⟨[], ⟨List.Pairwise.nil, ?_⟩, ?_⟩
      · ext e
        have : e ∉ F.edgeSet := by
          intro h; have := mem_edgeFinset.mpr h; rw [hemp] at this; exact Finset.notMem_empty e this
        simp [edgeUnion, this]
      · intro v
        have hdeg0 : F.degree v = 0 := by
          rw [← F.card_neighborFinset_eq_degree, Finset.card_eq_zero]
          ext w; simp only [mem_neighborFinset, Finset.notMem_empty, iff_false]
          intro h; have := mem_edgeFinset.mpr (show s(v, w) ∈ F.edgeSet from h)
          rw [hemp] at this; exact Finset.notMem_empty _ this
        simp [hdeg0]
    · -- `F` has at least one edge, so the set of lengths of simple paths in `F` is nonempty
      -- and bounded by `Fintype.card V`; pick a maximum-length simple path `p`!
      obtain ⟨e₀, he₀⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
      let Lset : Set ℕ := {k : ℕ | ∃ (u w : V) (p : F.Walk u w), p.IsPath ∧ p.length = k}
      have hne_Lset : Lset.Nonempty := by
        induction e₀ using Sym2.ind with | _ a b =>
        have hab : F.Adj a b := mem_edgeFinset.mp he₀
        exact ⟨1, a, b, Walk.cons hab Walk.nil,
          Walk.IsPath.cons Walk.IsPath.nil (by simp [hab.ne]), rfl⟩
      have hbdd_Lset : BddAbove Lset := by
        refine ⟨Fintype.card V, ?_⟩
        rintro k ⟨u, w, p, hp, rfl⟩
        exact Nat.le_of_lt hp.length_lt
      let kmax := sSup Lset
      have hkmax_mem : kmax ∈ Lset := Nat.sSup_mem hne_Lset hbdd_Lset
      have hkmax_ge1 : 1 ≤ kmax := by
        induction e₀ using Sym2.ind with | _ a b =>
        have hab : F.Adj a b := mem_edgeFinset.mp he₀
        have h1 : 1 ∈ Lset := ⟨a, b, Walk.cons hab Walk.nil,
          Walk.IsPath.cons Walk.IsPath.nil (by simp [hab.ne]), rfl⟩
        exact le_csSup hbdd_Lset h1
      rcases hkmax_mem with ⟨u, w, p, hp, hplen⟩
      have huw : u ≠ w := by
        intro h; subst h
        have hnil : p = Walk.nil := by
          cases p with
          | nil => rfl
          | cons h p' => exfalso; exact ((Walk.cons_isPath_iff h p').mp hp).2 (Walk.end_mem_support p')
        subst hnil; simp at hplen; omega
      -- Both endpoints `u` and `w` of a maximum-length path in an acyclic graph have degree 1!
      have hdeg_end : ∀ {a b : V} (q : F.Walk a b), q.IsPath → q.length = kmax → a ≠ b →
          F.degree a = 1 := by
        intro a b q hq hqlen hab
        have hnil : ¬q.Nil := fun h => hab (Walk.Nil.eq h)
        have hsnd_adj : F.Adj a q.snd := q.adj_snd hnil
        have hnbr_eq : F.neighborFinset a = {q.snd} := by
          ext x
          simp only [mem_neighborFinset, Finset.mem_singleton]
          constructor
          · intro hax
            by_contra hx_ne
            by_cases hx_sup : x ∈ q.support
            · -- `x ∈ q.support`, `x ≠ a`, `x ≠ q.snd`: then `cons hax (q.takeUntil x).reverse` is a cycle!
              let r := (q.takeUntil x hx_sup).reverse
              have hr_path : r.IsPath := (hq.takeUntil hx_sup).reverse
              have hax_not_r : s(a, x) ∉ r.edges := by
                intro hmem
                have hmem' : s(a, x) ∈ (q.takeUntil x hx_sup).edges := by
                  rwa [Walk.edges_reverse, List.mem_reverse] at hmem
                -- Since `q.takeUntil x` starts at `a` with edge `s(a, q.snd)` (and is a path!),
                -- its ONLY edge incident to `a` is `s(a, q.snd)`!
                have hsub_adj : (q.takeUntil x hx_sup).toSubgraph.Adj a x :=
                  (Walk.mem_edges_toSubgraph _).mpr hmem'
                have hq_adj : q.toSubgraph.Adj a x := by
                  have hsub := Walk.edges_takeUntil_subset_edges q hx_sup hmem'
                  exact (Walk.mem_edges_toSubgraph q).mpr hsub
                have hx_mem_ns : x ∈ q.toSubgraph.neighborSet a := hq_adj
                rw [hq.neighborSet_toSubgraph_startpoint hnil, Set.mem_singleton_iff] at hx_mem_ns
                exact hx_ne hx_mem_ns
              have hcyc : (Walk.cons hax r).IsCycle :=
                (Walk.cons_isCycle_iff r hax).mpr ⟨hr_path, hax_not_r⟩
              exact hacyc (Walk.cons hax r) hcyc
            · -- `x ∉ q.support`: `Walk.cons hax.symm q` has length `kmax + 1`, contradicting maximality!
              have hlonger : kmax + 1 ∈ Lset :=
                ⟨x, b, Walk.cons hax.symm q, (Walk.cons_isPath_iff hax.symm q).mpr ⟨hq, hx_sup⟩,
                  by simp [hqlen]⟩
              have hle := le_csSup hbdd_Lset hlonger
              omega
          · rintro rfl; exact hsnd_adj
        rw [← F.card_neighborFinset_eq_degree, hnbr_eq, Finset.card_singleton]
      have hdeg_u : F.degree u = 1 := hdeg_end p hp hplen huw
      have hdeg_w : F.degree w = 1 := hdeg_end p.reverse hp.reverse (by simp [hplen]) huw.symm
      -- Delete `p.toSubgraph.edgeSet` from `F`!
      let F' := delEdges F p.toSubgraph.edgeSet
      have hF'_le : F' ≤ F := delEdges_le F _
      have hF'_acyc : F'.IsAcyclic := delEdges_isAcyclic hacyc _
      have hF'_lt : F'.edgeFinset.card < m := by
        rw [← hm]
        have hnil : ¬p.Nil := fun h => huw (Walk.Nil.eq h)
        exact card_edgeFinset_delEdges_lt F p.toSubgraph.edgeSet (e := s(u, p.snd))
          (p.adj_snd hnil) (p.toSubgraph_adj_snd hnil)
      obtain ⟨L', hL'_dec, hL'_end⟩ := ih F'.edgeFinset.card hF'_lt F' rfl hF'_acyc
      let P : PathPiece F := ⟨u, w, p, hp, huw⟩
      let L : List (PathPiece F) := P :: L'.map (PathPiece.map (homLe hF'_le) (homLe_injective hF'_le))
      refine ⟨L, ⟨?_, ?_⟩, ?_⟩
      · -- `PairwiseEdgeDisj L`
        rw [PairwiseEdgeDisj, List.pairwise_cons]
        refine ⟨?_, hL'_dec.1.map (homLe hF'_le) (homLe_injective hF'_le)⟩
        intro Q hQ
        rw [List.mem_map] at hQ
        rcases hQ with ⟨Q', hQ', rfl⟩
        rw [PathPiece.map_edgeSet, Set.disjoint_left]
        rintro e heP ⟨e₀, he₀, rfl⟩
        have he₀' : e₀ ∈ F'.edgeSet := by
          rw [← hL'_dec.2]
          exact Set.mem_iUnion₂.mpr ⟨Q', hQ', he₀⟩
        rw [delEdges_edgeSet] at he₀'
        have heq : Sym2.map (homLe hF'_le) e₀ = e₀ := by
          induction e₀ using Sym2.ind with | _ a b => rfl
        rw [heq] at heP
        exact he₀'.2 heP
      · -- `edgeUnion L = F.edgeSet`
        ext e
        simp only [L, edgeUnion, List.mem_cons, Set.mem_iUnion, exists_prop]
        constructor
        · rintro ⟨Q, rfl | hQm, heQ⟩
          · exact p.toSubgraph.edgeSet_subset heQ
          · rw [List.mem_map] at hQm
            rcases hQm with ⟨Q', hQ', rfl⟩
            rw [PathPiece.map_edgeSet] at heQ
            rcases heQ with ⟨e₀, he₀, rfl⟩
            have he₀' : e₀ ∈ F'.edgeSet := by
              rw [← hL'_dec.2]; exact Set.mem_iUnion₂.mpr ⟨Q', hQ', he₀⟩
            have heq : Sym2.map (homLe hF'_le) e₀ = e₀ := by
              induction e₀ using Sym2.ind with | _ a b => rfl
            rw [heq]
            exact (delEdges_edgeSet F _ ▸ he₀').1
        · intro heF
          by_cases hep : e ∈ p.toSubgraph.edgeSet
          · exact ⟨P, Or.inl rfl, hep⟩
          · have heF' : e ∈ F'.edgeSet := by rw [delEdges_edgeSet]; exact ⟨heF, hep⟩
            rw [← hL'_dec.2] at heF'
            rcases Set.mem_iUnion₂.mp heF' with ⟨Q', hQ', heQ'⟩
            refine ⟨Q'.map (homLe hF'_le) (homLe_injective hF'_le),
              Or.inr (List.mem_map.mpr ⟨Q', hQ', rfl⟩), ?_⟩
            rw [PathPiece.map_edgeSet]
            refine ⟨e, heQ', ?_⟩
            induction e using Sym2.ind with | _ a b => rfl
      · -- `endCount L v = if Odd (F.degree v) then 1 else 0`
        intro v
        have hmap_end : endCount (L'.map (PathPiece.map (homLe hF'_le) (homLe_injective hF'_le))) v =
            endCount L' v := by
          have h := endCount_map_apply (homLe hF'_le) (homLe_injective hF'_le) L' v
          exact h
        rw [show L = P :: L'.map (PathPiece.map (homLe hF'_le) (homLe_injective hF'_le)) from rfl,
          endCount_cons, hmap_end, hL'_end v]
        have hdeg_rel : F'.degree v + (incEdges p.toSubgraph v).card = F.degree v :=
          degree_delEdges_subgraph F p.toSubgraph v
        by_cases hvu : v = u
        · subst hvu
          have hinc1 : (incEdges p.toSubgraph v).card = 1 :=
            card_incEdges_startpoint_of_isPath hp huw
          have hF'0 : F'.degree v = 0 := by omega
          simp [P, hdeg_u, hF'0]
        · by_cases hvw : v = w
          · subst hvw
            have hinc1 : (incEdges p.toSubgraph v).card = 1 :=
              card_incEdges_endpoint_of_isPath hp huw
            have hF'0 : F'.degree v = 0 := by omega
            simp [P, hdeg_w, hF'0]
          · have hev_inc : Even (incEdges p.toSubgraph v).card :=
              even_incEdges_of_isPath_of_ne_endpoints hp hvu hvw
            have hodd_iff : Odd (F'.degree v) ↔ Odd (F.degree v) := by
              rcases hev_inc with ⟨r, hr⟩
              constructor <;> rintro ⟨t, ht⟩
              · exact ⟨t + r, by omega⟩
              · exact ⟨t - r, by omega⟩
            simp [P, hvu, hvw, hodd_iff]

/-! ## 2. Lemma 2: Atomic Half-Path Rotation (`flip_half_path`) -/

/-- Orientation-free specification that `w` is the unique first neighbor of `p` along the
subpath of `Q` from `p` toward endpoint `v` (with `z` being the other endpoint of `Q`). -/
def IsFirstStepFrom {V : Type*} {G : SimpleGraph V}
    (Q : PathPiece G) (p v w : V) : Prop :=
  ∃ (z : V) (qL : G.Walk z p) (h : G.Adj p w) (qR' : G.Walk w v),
    (qL.append (Walk.cons h qR')).IsPath ∧
    ((Q.fst = z ∧ Q.snd = v) ∨ (Q.fst = v ∧ Q.snd = z)) ∧
    Q.walk.toSubgraph.edgeSet = (qL.append (Walk.cons h qR')).toSubgraph.edgeSet ∧
    (∀ u, u ∈ Q.walk.support ↔ u ∈ (qL.append (Walk.cons h qR')).support)

lemma isFirstStepFrom_edge_mem {V : Type*} {G : SimpleGraph V}
    {Q : PathPiece G} {p v w : V} (h : IsFirstStepFrom Q p v w) :
    s(p, w) ∈ Q.walk.toSubgraph.edgeSet := by
  rcases h with ⟨z, qL, hadj, qR', _, _, hE, _⟩
  rw [hE, Walk.mem_edges_toSubgraph, Walk.edges_append, List.mem_append]
  right
  simp

lemma isFirstStepFrom_ne {V : Type*} {G : SimpleGraph V}
    {Q : PathPiece G} {p v w : V} (h : IsFirstStepFrom Q p v w) :
    p ≠ w ∧ p ≠ v := by
  rcases h with ⟨z, qL, hadj, qR', hpath, _, _, _⟩
  refine ⟨hadj.ne, ?_⟩
  have hR : (Walk.cons hadj qR').IsPath := hpath.of_append_right
  intro hpv; subst hpv
  exact ((Walk.cons_isPath_iff hadj qR').mp hR).2 (Walk.end_mem_support qR')

/-- Existence of the unique first step from `p` toward endpoint `v` whenever `p ∈ Q.walk.support`
and `p ≠ v`. -/
lemma exists_isFirstStepFrom {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (Q : PathPiece G) {p v : V}
    (hv : v = Q.fst ∨ v = Q.snd) (hp : p ∈ Q.walk.support) (hpv : p ≠ v) :
    ∃ w : V, IsFirstStepFrom Q p v w := by
  -- Orient `Q` to end at `v`:
  have horient : ∃ (z : V) (q : G.Walk z v),
      q.IsPath ∧
      ((Q.fst = z ∧ Q.snd = v) ∨ (Q.fst = v ∧ Q.snd = z)) ∧
      Q.walk.toSubgraph.edgeSet = q.toSubgraph.edgeSet ∧
      (∀ u, u ∈ Q.walk.support ↔ u ∈ q.support) := by
    rcases hv with rfl | rfl
    · exact ⟨Q.snd, Q.walk.reverse, Q.isPath.reverse, Or.inr ⟨rfl, rfl⟩,
        congrArg Subgraph.edgeSet (Walk.toSubgraph_reverse Q.walk).symm, by simp [Walk.support_reverse]⟩
    · exact ⟨Q.fst, Q.walk, Q.isPath, Or.inl ⟨rfl, rfl⟩, rfl, fun _ => Iff.rfl⟩
  rcases horient with ⟨z, q, hq, hends, hE, hS⟩
  have hpq : p ∈ q.support := (hS p).mp hp
  let qL := q.takeUntil p hpq
  let qR := q.dropUntil p hpq
  have hspec : qL.append qR = q := q.take_spec hpq
  cases hqR : qR with
  | nil =>
    exact absurd (Walk.Nil.eq (hqR ▸ Walk.Nil.nil)) hpv
  | @cons _ w _ hadj qR' =>
    refine ⟨w, z, qL, hadj, qR', ?_, hends, ?_, ?_⟩
    · rwa [← hqR, hspec]
    · rw [hE, ← hqR, hspec]
    · intro u; rw [hS u, ← hqR, hspec]

/-- Same-path injectivity: if `IsFirstStepFrom Q p v₁ w` and `IsFirstStepFrom Q p v₂ w` for the
SAME path `Q`, then `v₁ = v₂`! (Because the two halves of `Q` at `p` are edge-disjoint!) -/
lemma isFirstStepFrom_same_path_eq {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {Q : PathPiece G} {p v₁ v₂ w : V}
    (h1 : IsFirstStepFrom Q p v₁ w) (h2 : IsFirstStepFrom Q p v₂ w) :
    v₁ = v₂ := by
  by_contra hne
  rcases h1 with ⟨z₁, qL₁, hadj₁, qR₁', hp1, hends1, hE1, _⟩
  rcases h2 with ⟨z₂, qL₂, hadj₂, qR₂', hp2, hends2, hE2, _⟩
  -- Since `v₁ ≠ v₂` and both are in `{Q.fst, Q.snd}`, we have `z₁ = v₂` and `z₂ = v₁`!
  have hz1 : z₁ = v₂ := by
    rcases hends1 with ⟨h1a, h1b⟩ | ⟨h1a, h1b⟩ <;> rcases hends2 with ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩
    · exact absurd (h1b.symm.trans h2b) hne
    · exact h1a.symm.trans h2a
    · exact h1b.symm.trans h2b
    · exact absurd (h1a.symm.trans h2a) hne
  -- Both `q₁ := qL₁.append (cons hadj₁ qR₁')` and `q₂ := (qL₂.append (cons hadj₂ qR₂')).reverse`
  -- are simple paths from `z₁ = v₂` to `v₁` with the EXACT SAME edgeSet `Q.walk.toSubgraph.edgeSet`!
  -- Wait: even simpler! In `Q.walk.toSubgraph`, deleting edge `s(p, w)` splits `Q` into two
  -- connected components: `qL₁` (containing `z₁ = v₂` and `p`) and `qR₁'` (containing `w` and `v₁`)!
  -- So `v₁` is reachable from `w` without using `s(p, w)`, AND `v₂` is reachable from `p` without
  -- using `s(p, w)` — wait: `qR₂'` ALSO connects `w` to `v₂` without using `s(p, w)`!
  -- Together `qL₁` (from `v₂` to `p`) + `qR₂'.reverse` (from `v₂` to `w`) + `s(p, w)` would be
  -- impossible because `Q.walk.toSubgraph` is a TREE (acyclic)!!
  -- Even simpler: in `Q.walk.toSubgraph` (which is acyclic since `Q.isPath`), `qL₁` and `qR₂'`
  -- give TWO walks from `v₂` to `p` in `Q.toSubgraph` — one NOT using `s(p, w)` (`qL₁`) and one
  -- USING `s(p, w)` (`(Walk.cons hadj₂ qR₂').reverse`)!
  let Gq := Q.walk.toSubgraph.coe
  -- Lift any walk `r` with `r.edgeSet ⊆ Q.walk.toSubgraph.edgeSet` into `Q.walk.toSubgraph`!
  -- Better yet: in `G`, prove directly that `qL₁.toSubgraph.edgeSet` and `(cons hadj₁ qR₁').toSubgraph.edgeSet`
  -- partition `Q.walk.toSubgraph.edgeSet`, and every walk in `Q.walk.toSubgraph` from `p` starting
  -- with `s(p, w)` MUST stay inside `(cons hadj₁ qR₁')`!
  -- Wait: EVEN SIMPLER (5 lines!!): `q₁.toSubgraph` is the SAME subgraph as `q₂.reverse.toSubgraph`,
  -- and a simple path's walk is UNIQUELY determined by its endpoints and edgeSet!
  have huniq : ∀ {a b : V} (r₁ r₂ : G.Walk a b), r₁.IsPath → r₂.IsPath →
      r₁.toSubgraph.edgeSet = r₂.toSubgraph.edgeSet → r₁ = r₂ := by
    intro a b r₁
    induction r₁ with
    | @nil a =>
      intro r₂ _ _ hEq
      cases r₂ with
      | nil => rfl
      | @cons _ mid _ h r₂' =>
        exfalso
        have hmem : s(a, mid) ∈ (Walk.cons h r₂').toSubgraph.edgeSet := by
          rw [Walk.mem_edges_toSubgraph, Walk.edges_cons]; exact List.mem_cons_self
        rw [← hEq, Walk.mem_edges_toSubgraph, Walk.edges_nil] at hmem
        exact List.not_mem_nil hmem
    | @cons a mid₁ _ h₁ r₁' ih =>
      intro r₂ hr₁ hr₂ hEq
      cases r₂ with
      | nil =>
        exfalso
        have hmem : s(a, mid₁) ∈ (Walk.cons h₁ r₁').toSubgraph.edgeSet := by
          rw [Walk.mem_edges_toSubgraph, Walk.edges_cons]; exact List.mem_cons_self
        rw [hEq, Walk.mem_edges_toSubgraph, Walk.edges_nil] at hmem
        exact List.not_mem_nil hmem
      | @cons _ mid₂ _ h₂ r₂' =>
        have h1_iff := (Walk.cons_isPath_iff h₁ r₁').mp hr₁
        have h2_iff := (Walk.cons_isPath_iff h₂ r₂').mp hr₂
        have hmem2 : s(a, mid₂) ∈ (Walk.cons h₁ r₁').toSubgraph.edgeSet := by
          rw [hEq, Walk.mem_edges_toSubgraph, Walk.edges_cons]; exact List.mem_cons_self
        rw [Walk.mem_edges_toSubgraph, Walk.edges_cons, List.mem_cons] at hmem2
        have hmid : mid₁ = mid₂ := by
          rcases hmem2 with heq | hmem_r1'
          · simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at heq
            rcases heq with ⟨_, h⟩ | ⟨h, _⟩
            · exact h.symm
            · exact absurd h h₁.ne
          · exfalso; exact h1_iff.2 (Walk.fst_mem_support_of_mem_edges r₁' hmem_r1')
        subst hmid
        have hEq' : r₁'.toSubgraph.edgeSet = r₂'.toSubgraph.edgeSet := by
          ext e
          have hnot1 : s(a, mid₁) ∉ r₁'.toSubgraph.edgeSet := by
            intro hm; rw [Walk.mem_edges_toSubgraph] at hm
            exact h1_iff.2 (Walk.fst_mem_support_of_mem_edges r₁' hm)
          have hnot2 : s(a, mid₁) ∉ r₂'.toSubgraph.edgeSet := by
            intro hm; rw [Walk.mem_edges_toSubgraph] at hm
            exact h2_iff.2 (Walk.fst_mem_support_of_mem_edges r₂' hm)
          have hce1 : (Walk.cons h₁ r₁').toSubgraph.edgeSet = insert s(a, mid₁) r₁'.toSubgraph.edgeSet := by
            ext x; simp only [Walk.mem_edges_toSubgraph, Walk.edges_cons, List.mem_cons, Set.mem_insert_iff]
          have hce2 : (Walk.cons h₂ r₂').toSubgraph.edgeSet = insert s(a, mid₁) r₂'.toSubgraph.edgeSet := by
            ext x; simp only [Walk.mem_edges_toSubgraph, Walk.edges_cons, List.mem_cons, Set.mem_insert_iff]
          have hmem_iff : e ∈ insert s(a, mid₁) r₁'.toSubgraph.edgeSet ↔
              e ∈ insert s(a, mid₁) r₂'.toSubgraph.edgeSet := by
            rw [← hce1, ← hce2, hEq]
          by_cases he : e = s(a, mid₁)
          · subst he; exact iff_of_false hnot1 hnot2
          · simpa [Set.mem_insert_iff, he] using hmem_iff
        exact congrArg (Walk.cons h₁) (ih r₂' h1_iff.1 h2_iff.1 hEq')
  subst hz1
  have hz2 : z₂ = v₁ := by
    rcases hends1 with ⟨h1a, h1b⟩ | ⟨h1a, h1b⟩ <;> rcases hends2 with ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩
    · exact absurd (h1b.symm.trans h2b) hne
    · exact h2b.symm.trans h1b
    · exact h2a.symm.trans h1a
    · exact absurd (h1a.symm.trans h2a) hne
  subst hz2
  have hEq_walks : qL₁.append (Walk.cons hadj₁ qR₁') =
      (qL₂.append (Walk.cons hadj₂ qR₂')).reverse := by
    apply huniq _ _ hp1 hp2.reverse
    rw [Walk.toSubgraph_reverse, ← hE1, ← hE2]
  have h1_edges := hp1.isTrail.edges_nodup
  rw [Walk.edges_append, List.nodup_append] at h1_edges
  have hp_in_q1 : p ∈ (qL₁.append (Walk.cons hadj₁ qR₁')).support := by
    rw [Walk.support_append]; exact List.mem_append_left _ (Walk.end_mem_support qL₁)
  have htake1 : (qL₁.append (Walk.cons hadj₁ qR₁')).takeUntil p hp_in_q1 = qL₁ :=
    takeUntil_append_left_end qL₁ (Walk.cons hadj₁ qR₁') (Walk.IsPath.of_append_left hp1) hp_in_q1
  have hp_in_q2r : p ∈ (qL₂.append (Walk.cons hadj₂ qR₂')).reverse.support := by
    rw [← hEq_walks]; exact hp_in_q1
  have htake2 : (qL₂.append (Walk.cons hadj₂ qR₂')).reverse.takeUntil p hp_in_q2r =
      (Walk.cons hadj₂ qR₂').reverse := by
    have hr_eq : (qL₂.append (Walk.cons hadj₂ qR₂')).reverse =
        (Walk.cons hadj₂ qR₂').reverse.append qL₂.reverse := Walk.reverse_append _ _
    have : ∀ (r : G.Walk z₁ z₂) (hr : r = (Walk.cons hadj₂ qR₂').reverse.append qL₂.reverse)
        (hpr : p ∈ r.support), r.takeUntil p hpr = (Walk.cons hadj₂ qR₂').reverse := by
      intro r hr hpr; subst hr
      exact takeUntil_append_left_end _ _ (Walk.IsPath.of_append_right hp2).reverse hpr
    exact this _ hr_eq hp_in_q2r
  have hqL1_eq : qL₁ = (Walk.cons hadj₂ qR₂').reverse := by
    have : ∀ (r₁ r₂ : G.Walk z₁ z₂) (heq : r₁ = r₂) (h1 : p ∈ r₁.support) (h2 : p ∈ r₂.support),
        r₁.takeUntil p h1 = r₂.takeUntil p h2 := by
      intro r₁ r₂ heq h1 h2; subst heq; rfl
    rw [← htake1, ← htake2]
    exact this _ _ hEq_walks hp_in_q1 hp_in_q2r
  have hmem_qL1 : s(p, w) ∈ qL₁.edges := by
    rw [hqL1_eq, Walk.edges_reverse, List.mem_reverse, Walk.edges_cons]
    exact List.mem_cons_self
  have hmem_qR1 : s(p, w) ∈ (Walk.cons hadj₁ qR₁').edges := List.mem_cons_self
  exact h1_edges.2.2 _ hmem_qL1 _ hmem_qR1 rfl

/-- **Lemma 2 (`flip_half_path`)**:
Given a simple path `Q` with `IsFirstStepFrom Q p y w₁`, `G.Adj p y`, and
`s(p, y) ∉ Q.walk.toSubgraph.edgeSet`, produces a simple path `Q' : PathPiece G` such that:
1. `Q'` has the same vertex set (`∀ u, u ∈ Q'.walk.support ↔ u ∈ Q.walk.support`),
2. `Q'.walk.toSubgraph.edgeSet = insert s(p, y) (Q.walk.toSubgraph.edgeSet \ {s(p, w₁)})`,
3. `Q'` replaces endpoint `y` by `w₁` while keeping the other endpoint `z` fixed,
4. For the OTHER endpoint `z` of `Q` (with `z ≠ y`), if `IsFirstStepFrom Q p z w₂`, then
   `IsFirstStepFrom Q' p z w₂` STILL HOLDS! -/
theorem flip_half_path {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (Q : PathPiece G) {p y w₁ : V}
    (hstep : IsFirstStepFrom Q p y w₁)
    (hpy : G.Adj p y) (hpy_not : s(p, y) ∉ Q.walk.toSubgraph.edgeSet) :
    ∃ (z : V) (Q' : PathPiece G),
      ((Q.fst = z ∧ Q.snd = y) ∨ (Q.fst = y ∧ Q.snd = z)) ∧
      Q'.fst = z ∧ Q'.snd = w₁ ∧
      (∀ u, u ∈ Q'.walk.support ↔ u ∈ Q.walk.support) ∧
      Q'.walk.toSubgraph.edgeSet = insert s(p, y) (Q.walk.toSubgraph.edgeSet \ {s(p, w₁)}) ∧
      (∀ w₂ : V, IsFirstStepFrom Q p z w₂ → IsFirstStepFrom Q' p z w₂) := by
  rcases hstep with ⟨z, qL, h_pw₁, qR', hpath, hends, hE, hS⟩
  have hqL_path : qL.IsPath := hpath.of_append_left
  have hqR_path : (Walk.cons h_pw₁ qR').IsPath := hpath.of_append_right
  have hqR_iff := (Walk.cons_isPath_iff h_pw₁ qR').mp hqR_path
  have hqR'_path : qR'.IsPath := hqR_iff.1
  have hp_not_qR' : p ∉ qR'.support := hqR_iff.2
  -- Build the flipped right half `qR_flip := Walk.cons hpy qR'.reverse : G.Walk p w₁`!
  let qR_flip : G.Walk p w₁ := Walk.cons hpy qR'.reverse
  have hqR_flip_path : qR_flip.IsPath :=
    (Walk.cons_isPath_iff hpy qR'.reverse).mpr ⟨hqR'_path.reverse, by simpa [Walk.support_reverse] using hp_not_qR'⟩
  have hnd_orig := hpath.support_nodup
  rw [Walk.support_append, List.nodup_append] at hnd_orig
  have hdisj_sup : qL.support.Disjoint qR_flip.support.tail := by
    intro u huL huR
    simp only [qR_flip, Walk.support_cons, List.tail_cons, Walk.support_reverse, List.mem_reverse] at huR
    exact hnd_orig.2.2 u huL u (by simpa [Walk.support_cons] using huR) rfl
  let q' : G.Walk z w₁ := qL.append qR_flip
  have hq'_path : q'.IsPath := isPath_append_of_disjoint hqL_path hqR_flip_path hdisj_sup
  have hzw₁ : z ≠ w₁ := by
    intro h; subst h
    have hw1_in_tail : z ∈ qR_flip.support.tail := by
      simp only [qR_flip, Walk.support_cons, List.tail_cons, Walk.support_reverse, List.mem_reverse]
      exact Walk.start_mem_support qR'
    exact hdisj_sup (Walk.start_mem_support qL) hw1_in_tail
  let Q' : PathPiece G := ⟨z, w₁, q', hq'_path, hzw₁⟩
  -- Edge set identity:
  have hq'_edges : q'.toSubgraph.edgeSet = insert s(p, y) (Q.walk.toSubgraph.edgeSet \ {s(p, w₁)}) := by
    have hnd_e := hpath.isTrail.edges_nodup
    rw [Walk.edges_append, Walk.edges_cons, List.nodup_append] at hnd_e
    have hpw1_not_qL : s(p, w₁) ∉ qL.edges :=
      fun hm => hnd_e.2.2 _ hm _ List.mem_cons_self rfl
    have hpw1_not_qR' : s(p, w₁) ∉ qR'.edges := (List.nodup_cons.mp hnd_e.2.1).1
    ext e
    rw [hE]
    simp only [q', qR_flip, Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff,
      Walk.mem_edges_toSubgraph, Walk.edges_append, Walk.edges_cons, Walk.edges_reverse,
      List.mem_append, List.mem_cons, List.mem_reverse]
    constructor
    · rintro (hL | rfl | hR)
      · exact Or.inr ⟨Or.inl hL, fun heq => hpw1_not_qL (heq ▸ hL)⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨Or.inr (Or.inr hR), fun heq => hpw1_not_qR' (heq ▸ hR)⟩
    · rintro (rfl | ⟨hL | rfl | hR, hne⟩)
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl hL
      · exact absurd rfl hne
      · exact Or.inr (Or.inr hR)
  -- Support identity:
  have hq'_sup : ∀ u, u ∈ q'.support ↔ u ∈ Q.walk.support := by
    intro u
    rw [hS u]
    simp only [q', qR_flip, Walk.support_append, Walk.support_cons, List.tail_cons,
      Walk.support_reverse, List.mem_append, List.mem_reverse]
  refine ⟨z, Q', hends, rfl, rfl, hq'_sup, hq'_edges, ?_⟩
  -- Property 4: `IsFirstStepFrom Q p z w₂ → IsFirstStepFrom Q' p z w₂`!
  intro w₂ hstep2
  have hpz : p ≠ z := (isFirstStepFrom_ne hstep2).2
  -- Since `p ≠ z`, `qL.reverse : G.Walk p z` is non-nil: write `qL.reverse = Walk.cons h_pz₁ qL'`!
  cases hqLr : qL.reverse with
  | nil => exact absurd (Walk.Nil.eq (hqLr ▸ Walk.Nil.nil)) hpz
  | @cons _ z₁ _ h_pz₁ qL' =>
    -- Show `IsFirstStepFrom Q p z z₁` holds (so `w₂ = z₁` by uniqueness, or actually `IsFirstStepFrom`
    -- is uniquely determined by `Q, p, z` since `s(p, w₂)` is the unique edge of `qL` at `p`!)
    have hrev_orig : (qL.append (Walk.cons h_pw₁ qR')).reverse =
        (Walk.cons h_pw₁ qR').reverse.append (Walk.cons h_pz₁ qL') := by
      rw [Walk.reverse_append, hqLr]
    have hrev_new : q'.reverse = qR_flip.reverse.append (Walk.cons h_pz₁ qL') := by
      dsimp only [q']; rw [Walk.reverse_append, hqLr]
    -- Show `w₂ = z₁`! Since `IsFirstStepFrom Q p z w₂` gives `s(p, w₂) ∈ Q.walk.toSubgraph.edgeSet`,
    -- and `p` has only TWO incident edges in `Q.walk.toSubgraph`: `s(p, w₁)` (in `qR`) and `s(p, z₁)` (in `qL`)!
    have hw2_eq : w₂ = z₁ := by
      have hm2 := isFirstStepFrom_edge_mem hstep2
      rw [hE, Walk.mem_edges_toSubgraph, ← List.mem_reverse, ← Walk.edges_reverse, hrev_orig] at hm2
      -- Look at `s(p, w₂) ∈ (qR.reverse.append (cons h_pz₁ qL')).edges`:
      -- It CANNOT be `s(p, w₁)` (else `IsFirstStepFrom Q p y w₁` and `IsFirstStepFrom Q p z w₁` would
      -- force `y = z`, contradicting `Q.ne_ends`!)
      have hne_yz : y ≠ z := by
        rcases hends with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Q.ne_ends.symm
        · exact Q.ne_ends
      have hw2_ne_w1 : w₂ ≠ w₁ := by
        intro heq; subst heq
        have hstep1 : IsFirstStepFrom Q p y w₂ := ⟨z, qL, h_pw₁, qR', hpath, hends, hE, hS⟩
        exact hne_yz (isFirstStepFrom_same_path_eq hstep1 hstep2)
      -- Every edge incident to `p` in `qL.append (cons h_pw₁ qR')` is either `s(p, w₁)` or `s(p, z₁)`!
      rw [Walk.edges_append, Walk.edges_reverse, List.mem_append, List.mem_reverse,
        Walk.edges_cons, Walk.edges_cons, List.mem_cons, List.mem_cons] at hm2
      rcases hm2 with (heq | hm_qR') | (heq | hm_qL')
      · simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at heq
        rcases heq with ⟨_, h⟩ | ⟨h, _⟩
        · exact absurd h hw2_ne_w1
        · exact absurd h h_pw₁.ne
      · exfalso; exact hp_not_qR' (Walk.fst_mem_support_of_mem_edges qR' hm_qR')
      · simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at heq
        rcases heq with ⟨_, h⟩ | ⟨h, _⟩
        · exact h
        · exact absurd h h_pz₁.ne
      · exfalso
        have hqL_rev_path : (Walk.cons h_pz₁ qL').IsPath := hqLr ▸ hqL_path.reverse
        exact ((Walk.cons_isPath_iff h_pz₁ qL').mp hqL_rev_path).2
          (Walk.fst_mem_support_of_mem_edges qL' hm_qL')
    subst hw2_eq
    -- Now `q'.reverse = qR_flip.reverse.append (Walk.cons h_pz₁ qL')` directly witnesses `IsFirstStepFrom Q' p z w₂`!
    refine ⟨w₁, qR_flip.reverse, h_pz₁, qL', ?_, Or.inr ⟨rfl, rfl⟩, ?_, ?_⟩
    · rw [← hrev_new]; exact hq'_path.reverse
    · change q'.toSubgraph.edgeSet = _
      rw [← hrev_new, Walk.toSubgraph_reverse]
    · intro u
      change u ∈ q'.support ↔ _
      rw [← hrev_new, Walk.support_reverse, List.mem_reverse]

/-! ## 3. Lemma 3: Inductive Chain Absorption (`absorb_chain`) -/

/-- **Lemma 3 (`absorb_chain`)**:
Given a pairwise edge-disjoint path list `L`, pivot `p : V`, a `Nodup` chain `w : Fin (m + 1) → V`
in `V \ {p}` with `s(p, w 0) ∈ G.edgeSet \ edgeUnion L`, and indices `idx : Fin (m + 1) → Fin L.length`
satisfying the pivot-chain invariant:
- for all `i`, `w i` is an endpoint of `L[idx i]`,
- for `i < m`, `IsFirstStepFrom (L[idx i]) p (w i) (w (i + 1))`,
- for `i = m`, `p ∉ (L[idx m]).walk.support`,
there exists `L' : List (PathPiece G)` with `L'.length = L.length`, `PairwiseEdgeDisj L'`,
`edgeUnion L' = insert s(p, w 0) (edgeUnion L)`, `endCount L' p = endCount L p + 1`,
`endCount L' (w 0) = endCount L (w 0) - 1`, and `endCount L' v = endCount L v` for all `v ∉ {p, w 0}`! -/
theorem absorb_chain {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (m : ℕ) :
    ∀ (L : List (PathPiece G)) (_hL : PairwiseEdgeDisj L)
      (p : V) (w : Fin (m + 1) → V) (idx : Fin (m + 1) → Fin L.length),
      Function.Injective w →
      (∀ i, w i ≠ p) →
      G.Adj p (w 0) →
      s(p, w 0) ∉ edgeUnion L →
      (∀ i : Fin (m + 1), w i = (L[idx i]).fst ∨ w i = (L[idx i]).snd) →
      (∀ (i : Fin m), IsFirstStepFrom (L[idx i.castSucc]) p (w i.castSucc) (w i.succ)) →
      p ∉ (L[idx (Fin.last m)]).walk.support →
      ∃ L' : List (PathPiece G),
        L'.length = L.length ∧
        PairwiseEdgeDisj L' ∧
        edgeUnion L' = insert s(p, w 0) (edgeUnion L) ∧
        endCount L' p = endCount L p + 1 ∧
        endCount L' (w 0) + 1 = endCount L (w 0) ∧
        (∀ v : V, v ≠ p → v ≠ w 0 → endCount L' v = endCount L v) := by
  induction m with
  | zero =>
    intro L hL p w idx _ hne_p hadj hnot hends _ hp_not
    -- Base case `m = 0`: extend `Q := L[idx 0]` by the single edge `s(w 0, p)`!
    let i0 : Fin L.length := idx 0
    let Q : PathPiece G := L[i0.val]
    have hQ_end : w 0 = Q.fst ∨ w 0 = Q.snd := hends 0
    have hp_not_Q : p ∉ Q.walk.support := hp_not
    -- Orient `Q` to end at `w 0`:
    have horient_gen : ∀ (Q : PathPiece G) (x : V), (x = Q.fst ∨ x = Q.snd) → p ∉ Q.walk.support →
        ∃ (z : V) (q : G.Walk z x),
          q.IsPath ∧
          ((Q.fst = z ∧ Q.snd = x) ∨ (Q.fst = x ∧ Q.snd = z)) ∧
          Q.walk.toSubgraph.edgeSet = q.toSubgraph.edgeSet ∧
          p ∉ q.support := by
      intro Q x hx hpnot
      rcases hx with rfl | rfl
      · exact ⟨Q.snd, Q.walk.reverse, Q.isPath.reverse, Or.inr ⟨rfl, rfl⟩,
          congrArg Subgraph.edgeSet (Walk.toSubgraph_reverse Q.walk).symm,
          by simpa [Walk.support_reverse] using hpnot⟩
      · exact ⟨Q.fst, Q.walk, Q.isPath, Or.inl ⟨rfl, rfl⟩, rfl, hpnot⟩
    rcases horient_gen Q (w 0) hQ_end hp_not_Q with ⟨z, q, hq, hQ_ends, hQ_edge, hp_not_q⟩
    have hext := extend_path_by_fresh_vertex q hq hadj.symm hp_not_q
    have hzp : z ≠ p := fun h => hp_not_q (h ▸ Walk.start_mem_support q)
    let Q' : PathPiece G := ⟨z, p, q.concat hadj.symm, hext.1, hzp⟩
    have hQ'_edge : Q'.walk.toSubgraph.edgeSet = insert s(p, w 0) Q.walk.toSubgraph.edgeSet := by
      change (q.concat hadj.symm).toSubgraph.edgeSet = _
      rw [hext.2.2, ← hQ_edge, Sym2.eq_swap]
    let L' := L.set i0.val Q'
    have hL'_disj : PairwiseEdgeDisj L' := by
      apply pairwiseEdgeDisj_set hL i0 Q'
      intro j hji
      rw [hQ'_edge, Set.disjoint_insert_left]
      refine ⟨?_, ?_⟩
      · intro hm
        exact hnot (Set.mem_iUnion₂.mpr ⟨L[j.val], List.getElem_mem j.isLt, hm⟩)
      · rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hji.symm) with hlt | hgt
        · exact List.pairwise_iff_getElem.mp hL i0.val j.val i0.isLt j.isLt hlt
        · exact (List.pairwise_iff_getElem.mp hL j.val i0.val j.isLt i0.isLt hgt).symm
    have hL'_union : edgeUnion L' = insert s(p, w 0) (edgeUnion L) := by
      rw [edgeUnion_set L i0 Q' hL, hQ'_edge]
      ext e
      simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_sdiff]
      have hQ_sub : Q.walk.toSubgraph.edgeSet ⊆ edgeUnion L :=
        fun x hx => Set.mem_iUnion₂.mpr ⟨Q, List.getElem_mem i0.isLt, hx⟩
      by_cases heQ : e ∈ Q.walk.toSubgraph.edgeSet
      · have heL := hQ_sub heQ
        tauto
      · tauto
    have hQ_iff : ∀ v : V, (v = Q.fst ∨ v = Q.snd) ↔ (v = z ∨ v = w 0) := by
      intro v
      rcases hQ_ends with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, h2]
      · rw [h1, h2]; exact or_comm
    have hne_zw0 : z ≠ w 0 := by
      rcases hQ_ends with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [← h1, ← h2]; exact Q.ne_ends
      · rw [← h1, ← h2]; exact Q.ne_ends.symm
    refine ⟨L', List.length_set, hL'_disj, hL'_union, ?_, ?_, ?_⟩
    · have hc := endCount_set L i0 Q' p
      have h1 : ¬(p = Q.fst ∨ p = Q.snd) := by rw [hQ_iff]; push Not; exact ⟨hzp.symm, (hne_p 0).symm⟩
      have h2 : p = Q'.fst ∨ p = Q'.snd := Or.inr rfl
      change endCount L' p + (if p = Q.fst ∨ p = Q.snd then 1 else 0) =
        endCount L p + (if p = Q'.fst ∨ p = Q'.snd then 1 else 0) at hc
      simp only [h1, h2, ↓reduceIte] at hc
      omega
    · have hc := endCount_set L i0 Q' (w 0)
      have h1 : w 0 = Q.fst ∨ w 0 = Q.snd := (hQ_iff _).mpr (Or.inr rfl)
      have h2 : ¬(w 0 = Q'.fst ∨ w 0 = Q'.snd) := by
        push Not; exact ⟨hne_zw0.symm, hne_p 0⟩
      change endCount L' (w 0) + (if w 0 = Q.fst ∨ w 0 = Q.snd then 1 else 0) =
        endCount L (w 0) + (if w 0 = Q'.fst ∨ w 0 = Q'.snd then 1 else 0) at hc
      simp only [h1, h2, ↓reduceIte] at hc
      omega
    · intro v hvp hvw0
      have hc := endCount_set L i0 Q' v
      have hiff : (v = Q.fst ∨ v = Q.snd) ↔ (v = Q'.fst ∨ v = Q'.snd) := by
        rw [hQ_iff]; simp only [Q', hvw0, hvp, or_false]
      change endCount L' v + (if v = Q.fst ∨ v = Q.snd then 1 else 0) =
        endCount L v + (if v = Q'.fst ∨ v = Q'.snd then 1 else 0) at hc
      by_cases hvz : v = Q.fst ∨ v = Q.snd
      · have hvz' := hiff.mp hvz
        simp only [hvz, hvz', ↓reduceIte] at hc; omega
      · have hvz' : ¬(v = Q'.fst ∨ v = Q'.snd) := fun h => hvz (hiff.mpr h)
        simp only [hvz, hvz', ↓reduceIte] at hc; omega
  | succ m ih =>
    intro L hL p w idx hw_inj hne_p hadj hnot hends hsteps hp_not
    -- Inductive step `m + 1 ≥ 1`: apply `flip_half_path` to `Q₀ := L[idx 0]`!
    let i0 : Fin L.length := idx 0
    let Q₀ : PathPiece G := L[i0.val]
    have h01_fin : (0 : Fin (m + 2)) ≠ 1 := by intro h; have := congrArg Fin.val h; simp at this
    have hne_01 : w 0 ≠ w 1 := fun h => h01_fin (hw_inj h)
    have hstep0 : IsFirstStepFrom Q₀ p (w 0) (w 1) := hsteps 0
    have hnot_Q0 : s(p, w 0) ∉ Q₀.walk.toSubgraph.edgeSet :=
      fun hm => hnot (Set.mem_iUnion₂.mpr ⟨Q₀, List.getElem_mem i0.isLt, hm⟩)
    obtain ⟨z, Q₀', hQ0_ends, hQ0'_fst, hQ0'_snd, hQ0'_sup, hQ0'_edge, hQ0'_other⟩ :=
      flip_half_path Q₀ hstep0 hadj hnot_Q0
    let L₁ : List (PathPiece G) := L.set i0.val Q₀'
    have hL₁_len : L₁.length = L.length := List.length_set
    have hpw1_in_Q0 : s(p, w 1) ∈ Q₀.walk.toSubgraph.edgeSet := isFirstStepFrom_edge_mem hstep0
    have hL₁_disj : PairwiseEdgeDisj L₁ := by
      apply pairwiseEdgeDisj_set hL i0 Q₀'
      intro j hji
      rw [hQ0'_edge, Set.disjoint_insert_left]
      refine ⟨?_, ?_⟩
      · intro hm
        exact hnot (Set.mem_iUnion₂.mpr ⟨L[j.val], List.getElem_mem j.isLt, hm⟩)
      · have hd : Disjoint Q₀.walk.toSubgraph.edgeSet (L[j.val]).walk.toSubgraph.edgeSet := by
          rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hji.symm) with hlt | hgt
          · exact List.pairwise_iff_getElem.mp hL i0.val j.val i0.isLt j.isLt hlt
          · exact (List.pairwise_iff_getElem.mp hL j.val i0.val j.isLt i0.isLt hgt).symm
        exact hd.mono_left Set.sdiff_subset
    have hne_edge_10 : s(p, w 1) ≠ s(p, w 0) := by
      intro h
      simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at h
      rcases h with ⟨_, h'⟩ | ⟨h', _⟩
      · exact hne_01 h'.symm
      · exact absurd h' (hne_p 0).symm
    have hL₁_union : edgeUnion L₁ = insert s(p, w 0) (edgeUnion L \ {s(p, w 1)}) := by
      rw [edgeUnion_set L i0 Q₀' hL, hQ0'_edge]
      ext e
      simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff]
      have hQ0_sub : Q₀.walk.toSubgraph.edgeSet ⊆ edgeUnion L :=
        fun x hx => Set.mem_iUnion₂.mpr ⟨Q₀, List.getElem_mem i0.isLt, hx⟩
      by_cases heQ0 : e ∈ Q₀.walk.toSubgraph.edgeSet
      · have heL := hQ0_sub heQ0
        by_cases he1 : e = s(p, w 1)
        · subst he1
          constructor
          · rintro ((h0 | ⟨_, hne⟩) | ⟨_, hnq⟩)
            · exact absurd h0 hne_edge_10
            · exact absurd rfl hne
            · exact absurd heQ0 hnq
          · rintro (h0 | ⟨_, hne⟩)
            · exact absurd h0 hne_edge_10
            · exact absurd rfl hne
        · exact ⟨fun _ => Or.inr ⟨heL, he1⟩, fun _ => Or.inl (Or.inr ⟨heQ0, he1⟩)⟩
      · by_cases he1 : e = s(p, w 1)
        · subst he1; exact absurd hpw1_in_Q0 heQ0
        · constructor
          · rintro ((h0 | ⟨hQ, _⟩) | ⟨hL', _⟩)
            · exact Or.inl h0
            · exact absurd hQ heQ0
            · exact Or.inr ⟨hL', he1⟩
          · rintro (h0 | ⟨hL', _⟩)
            · exact Or.inl (Or.inl h0)
            · exact Or.inr ⟨hL', heQ0⟩
    have hpw1_adj : G.Adj p (w 1) := Q₀.walk.toSubgraph.adj_sub hpw1_in_Q0
    have hpw1_not_L1 : s(p, w 1) ∉ edgeUnion L₁ := by
      rw [hL₁_union, Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff]
      rintro (heq | ⟨_, hne⟩)
      · exact hne_edge_10 heq
      · exact hne rfl
    let idx' : Fin (m + 1) → Fin L₁.length := fun i => ⟨(idx i.succ).val, by rw [hL₁_len]; exact (idx i.succ).isLt⟩
    let w' : Fin (m + 1) → V := fun i => w i.succ
    have hne_w0_w : ∀ i : Fin (m + 1), w i.succ ≠ w 0 :=
      fun i h => absurd (hw_inj h) (Fin.succ_ne_zero i)
    have hget_fin : ∀ {a b : Fin L.length}, a = b → L[a.val]'a.isLt = L[b.val]'b.isLt := by
      intro a b h; cases h; rfl
    have hidx'_get : ∀ i : Fin (m + 1),
        (idx i.succ = i0 ∧ L₁[idx' i] = Q₀' ∧ w i.succ = z) ∨
        (idx i.succ ≠ i0 ∧ L₁[idx' i] = L[idx i.succ]) := by
      intro i
      by_cases hi : idx i.succ = i0
      · left
        have hval : (idx i.succ).val = i0.val := congrArg Fin.val hi
        have hget : L₁[idx' i] = Q₀' := by
          change (L.set i0.val Q₀')[(idx i.succ).val]'(by rw [List.length_set]; exact (idx i.succ).isLt) = Q₀'
          simp [hval]
        have hwz : w i.succ = z := by
          have hend := hends i.succ
          have hgetL : L[idx i.succ] = Q₀ := hget_fin hi
          rw [hgetL] at hend
          rcases hQ0_ends with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rw [h1, h2] at hend
            exact hend.resolve_right (hne_w0_w i)
          · rw [h1, h2] at hend
            exact hend.resolve_left (hne_w0_w i)
        exact ⟨hi, hget, hwz⟩
      · right
        refine ⟨hi, ?_⟩
        change (L.set i0.val Q₀')[(idx i.succ).val]'(by rw [List.length_set]; exact (idx i.succ).isLt) =
          L[(idx i.succ).val]
        exact List.getElem_set_ne (Fin.val_ne_of_ne hi).symm _
    have h_ih_ends : ∀ i : Fin (m + 1),
        w' i = (L₁[idx' i]).fst ∨ w' i = (L₁[idx' i]).snd := by
      intro i
      rcases hidx'_get i with ⟨_, hget, hwz⟩ | ⟨_, hget⟩
      · rw [hget, hQ0'_fst]; exact Or.inl hwz
      · rw [hget]; exact hends i.succ
    have h_ih_steps : ∀ i : Fin m,
        IsFirstStepFrom (L₁[idx' i.castSucc]) p (w' i.castSucc) (w' i.succ) := by
      intro i
      have hstep_i : IsFirstStepFrom (L[(idx i.succ.castSucc).val]'(idx i.succ.castSucc).isLt)
          p (w i.succ.castSucc) (w i.succ.succ) := hsteps i.succ
      have hcs : i.castSucc.succ = i.succ.castSucc := (Fin.succ_castSucc i).symm
      have hL_cs : L[(idx i.castSucc.succ).val]'(idx i.castSucc.succ).isLt =
          L[(idx i.succ.castSucc).val]'(idx i.succ.castSucc).isLt :=
        hget_fin (congrArg idx hcs)
      have hw_cs : w i.castSucc.succ = w i.succ.castSucc := congrArg w hcs
      rcases hidx'_get i.castSucc with ⟨hi, hget, hwz⟩ | ⟨_, hget⟩
      · rw [hget]
        change IsFirstStepFrom Q₀' p (w i.castSucc.succ) (w i.succ.succ)
        rw [hwz]
        apply hQ0'_other
        rw [← hwz]
        have hgetL : L[(idx i.succ.castSucc).val]'(idx i.succ.castSucc).isLt = Q₀ :=
          hL_cs.symm.trans (hget_fin hi)
        rw [hgetL, ← hw_cs] at hstep_i
        exact hstep_i
      · rw [hget]
        change IsFirstStepFrom (L[(idx i.castSucc.succ).val]'(idx i.castSucc.succ).isLt)
          p (w i.castSucc.succ) (w i.succ.succ)
        rw [hL_cs, hw_cs]
        exact hstep_i
    have h_ih_not : p ∉ (L₁[idx' (Fin.last m)]).walk.support := by
      have hlast : (Fin.last m).succ = Fin.last (m + 1) := Fin.succ_last m
      have hL_last : L[(idx (Fin.last m).succ).val]'(idx (Fin.last m).succ).isLt =
          L[(idx (Fin.last (m + 1))).val]'(idx (Fin.last (m + 1))).isLt :=
        hget_fin (congrArg idx hlast)
      rcases hidx'_get (Fin.last m) with ⟨hi, hget, _⟩ | ⟨_, hget⟩
      · rw [hget]
        intro hm
        have hm0 := (hQ0'_sup p).mp hm
        have hgetL : L[(idx (Fin.last (m + 1))).val]'(idx (Fin.last (m + 1))).isLt = Q₀ :=
          hL_last.symm.trans (hget_fin hi)
        rw [← hgetL] at hm0
        exact hp_not hm0
      · rw [hget]
        change p ∉ (L[(idx (Fin.last m).succ).val]'(idx (Fin.last m).succ).isLt).walk.support
        rw [hL_last]; exact hp_not
    obtain ⟨L₂, hL₂_len, hL₂_disj, hL₂_union, hL₂_p, hL₂_w1, hL₂_other⟩ :=
      ih L₁ hL₁_disj p w' idx'
        (fun a b h => Fin.succ_injective _ (hw_inj h))
        (fun i => hne_p i.succ)
        hpw1_adj
        hpw1_not_L1
        h_ih_ends
        h_ih_steps
        h_ih_not
    have hQ0_iff : ∀ v : V, (v = Q₀.fst ∨ v = Q₀.snd) ↔ (v = z ∨ v = w 0) := by
      intro v
      rcases hQ0_ends with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, h2]
      · rw [h1, h2]; exact or_comm
    have hQ0'_iff : ∀ v : V, (v = Q₀'.fst ∨ v = Q₀'.snd) ↔ (v = z ∨ v = w 1) := by
      intro v; rw [hQ0'_fst, hQ0'_snd]
    have hne_zw0 : z ≠ w 0 := by
      rcases hQ0_ends with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [← h1, ← h2]; exact Q₀.ne_ends
      · rw [← h1, ← h2]; exact Q₀.ne_ends.symm
    have hne_zw1 : z ≠ w 1 := by rw [← hQ0'_fst, ← hQ0'_snd]; exact Q₀'.ne_ends
    have hend1_w0 : endCount L₁ (w 0) + 1 = endCount L (w 0) := by
      have hc := endCount_set L i0 Q₀' (w 0)
      have h1 : w 0 = Q₀.fst ∨ w 0 = Q₀.snd := (hQ0_iff _).mpr (Or.inr rfl)
      have h2 : ¬(w 0 = Q₀'.fst ∨ w 0 = Q₀'.snd) := by
        rw [hQ0'_iff]; push Not; exact ⟨hne_zw0.symm, hne_01⟩
      change endCount L₁ (w 0) + (if w 0 = Q₀.fst ∨ w 0 = Q₀.snd then 1 else 0) =
        endCount L (w 0) + (if w 0 = Q₀'.fst ∨ w 0 = Q₀'.snd then 1 else 0) at hc
      simp only [h1, h2, ↓reduceIte] at hc; omega
    have hend1_w1 : endCount L₁ (w 1) = endCount L (w 1) + 1 := by
      have hc := endCount_set L i0 Q₀' (w 1)
      have h1 : ¬(w 1 = Q₀.fst ∨ w 1 = Q₀.snd) := by
        rw [hQ0_iff]; push Not; exact ⟨hne_zw1.symm, hne_01.symm⟩
      have h2 : w 1 = Q₀'.fst ∨ w 1 = Q₀'.snd := (hQ0'_iff _).mpr (Or.inr rfl)
      change endCount L₁ (w 1) + (if w 1 = Q₀.fst ∨ w 1 = Q₀.snd then 1 else 0) =
        endCount L (w 1) + (if w 1 = Q₀'.fst ∨ w 1 = Q₀'.snd then 1 else 0) at hc
      simp only [h1, h2, ↓reduceIte] at hc; omega
    have hend1_other : ∀ v : V, v ≠ w 0 → v ≠ w 1 → endCount L₁ v = endCount L v := by
      intro v hv0 hv1
      have hc := endCount_set L i0 Q₀' v
      have hiff : (v = Q₀.fst ∨ v = Q₀.snd) ↔ (v = Q₀'.fst ∨ v = Q₀'.snd) := by
        rw [hQ0_iff, hQ0'_iff]; simp [hv0, hv1]
      change endCount L₁ v + (if v = Q₀.fst ∨ v = Q₀.snd then 1 else 0) =
        endCount L v + (if v = Q₀'.fst ∨ v = Q₀'.snd then 1 else 0) at hc
      by_cases hv : v = Q₀.fst ∨ v = Q₀.snd
      · have hv' := hiff.mp hv
        simp only [hv, hv', ↓reduceIte] at hc; omega
      · have hv' : ¬(v = Q₀'.fst ∨ v = Q₀'.snd) := fun h => hv (hiff.mpr h)
        simp only [hv, hv', ↓reduceIte] at hc; omega
    refine ⟨L₂, hL₂_len.trans hL₁_len, hL₂_disj, ?_, ?_, ?_, ?_⟩
    · rw [hL₂_union, hL₁_union]
      ext e
      simp only [Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff]
      have hpw1_in_L : s(p, w 1) ∈ edgeUnion L :=
        Set.mem_iUnion₂.mpr ⟨Q₀, List.getElem_mem i0.isLt, hpw1_in_Q0⟩
      by_cases he : e = s(p, w 1)
      · subst he; exact ⟨fun _ => Or.inr hpw1_in_L, fun _ => Or.inl rfl⟩
      · constructor
        · rintro (h1 | h0 | ⟨hL', _⟩)
          · exact absurd h1 he
          · exact Or.inl h0
          · exact Or.inr hL'
        · rintro (h0 | hL')
          · exact Or.inr (Or.inl h0)
          · exact Or.inr (Or.inr ⟨hL', he⟩)
    · rw [hL₂_p, hend1_other p (hne_p 0).symm (hne_p 1).symm]
    · rw [hL₂_other (w 0) (hne_p 0) hne_01, hend1_w0]
    · intro v hvp hv0
      by_cases hv1 : v = w 1
      · subst hv1
        have h1 : endCount L₂ (w 1) + 1 = endCount L₁ (w 1) := hL₂_w1
        omega
      · rw [hL₂_other v hvp hv1, hend1_other v hv0 hv1]

/-! ## 4. Lemma 4: Existence of a Pivot Chain (`exists_pivot_chain`) & Single-Edge Absorption -/

/-- **Lemma 4 (`absorb_uncovered_edge`)**:
Given a pairwise edge-disjoint path list `L`, pivot `p : V`, uncovered edge `s(p, y) ∈ G.edgeSet \ edgeUnion L`,
and `∀ v ≠ p, 1 ≤ endCount L v`, there exists `L' : List (PathPiece G)` absorbing `s(p, y)` with
`L'.length = L.length`, `endCount L' p = endCount L p + 1`, `endCount L' y + 1 = endCount L y`,
and all other `endCount`s unchanged! -/
theorem absorb_uncovered_edge {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (L : List (PathPiece G)) (hL : PairwiseEdgeDisj L)
    (p y : V) (hpy : G.Adj p y) (hnot : s(p, y) ∉ edgeUnion L)
    (hend_pos : ∀ v : V, v ≠ p → 1 ≤ endCount L v) :
    ∃ L' : List (PathPiece G),
      L'.length = L.length ∧
      PairwiseEdgeDisj L' ∧
      edgeUnion L' = insert s(p, y) (edgeUnion L) ∧
      endCount L' p = endCount L p + 1 ∧
      endCount L' y + 1 = endCount L y ∧
      (∀ v : V, v ≠ p → v ≠ y → endCount L' v = endCount L v) := by
  classical
  -- Step 1: For each `v : {u : V // u ≠ p}`, pick an index `idx v : Fin L.length` with `v` an endpoint!
  have hex_idx : ∀ v : {u : V // u ≠ p}, ∃ i : Fin L.length,
      v.val = (L[i.val]).fst ∨ v.val = (L[i.val]).snd := by
    intro v
    have hpos : 0 < L.countP (fun P => decide (v.val = P.fst ∨ v.val = P.snd)) := by
      have := hend_pos v.val v.property; unfold endCount at this; omega
    obtain ⟨P, hPL, hPv⟩ := List.countP_pos_iff.mp hpos
    rw [List.mem_iff_getElem] at hPL
    rcases hPL with ⟨i, hi, rfl⟩
    exact ⟨⟨i, hi⟩, of_decide_eq_true hPv⟩
  choose idx hidx using hex_idx
  -- Step 2: Define partial-injective map `step : {u : V // u ≠ p} → Option {u : V // u ≠ p}`!
  have hex_step : ∀ v : {u : V // u ≠ p},
      ∃ o : Option {u : V // u ≠ p},
        (o = none ∧ p ∉ (L[idx v]).walk.support) ∨
        (∃ w : {u : V // u ≠ p}, o = some w ∧ IsFirstStepFrom (L[idx v]) p v.val w.val) := by
    intro v
    by_cases hp : p ∈ (L[idx v]).walk.support
    · obtain ⟨w, hw⟩ := exists_isFirstStepFrom (L[idx v]) (hidx v) hp v.property.symm
      have hwp : w ≠ p := (isFirstStepFrom_ne hw).1.symm
      exact ⟨some ⟨w, hwp⟩, Or.inr ⟨⟨w, hwp⟩, rfl, hw⟩⟩
    · exact ⟨none, Or.inl ⟨rfl, hp⟩⟩
  choose step hstep using hex_step
  -- Step 3: Prove `y ∉ range step` and partial-injectivity of `step`!
  let y₀ : {u : V // u ≠ p} := ⟨y, hpy.ne.symm⟩
  have hy_not_range : ∀ v, step v ≠ some y₀ := by
    intro v h
    rcases hstep v with ⟨hnone, _⟩ | ⟨w, hsome, hfs⟩
    · rw [hnone] at h; cases h
    · rw [hsome] at h
      have hwy : w = y₀ := Option.some.inj h
      rw [hwy] at hfs
      exact hnot (Set.mem_iUnion₂.mpr ⟨L[idx v], List.getElem_mem (idx v).isLt, isFirstStepFrom_edge_mem hfs⟩)
  have hstep_inj : ∀ v₁ v₂ w, step v₁ = some w → step v₂ = some w → v₁ = v₂ := by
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
          have hd : Disjoint (L[idx v₁]).walk.toSubgraph.edgeSet (L[idx v₂]).walk.toSubgraph.edgeSet := by
            rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hidx_eq) with hlt | hgt
            · exact List.pairwise_iff_getElem.mp hL (idx v₁).val (idx v₂).val (idx v₁).isLt (idx v₂).isLt hlt
            · exact (List.pairwise_iff_getElem.mp hL (idx v₂).val (idx v₁).val (idx v₂).isLt (idx v₁).isLt hgt).symm
          exact Set.disjoint_left.mp hd hm1 hm2
  -- Step 4: Iterate `step` from `y₀`: `iter 0 = some y₀`, `iter (k + 1) = (iter k).bind step`!
  let iter : ℕ → Option {u : V // u ≠ p} := fun k => Nat.rec (some y₀) (fun _ acc => acc.bind step) k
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
    let N := Fintype.card {u : V // u ≠ p}
    have hsome : ∀ i : Fin (N + 1), ∃ u, iter i.val = some u :=
      fun i => Option.ne_none_iff_exists'.mp (hall i.val)
    choose val hval using hsome
    have hlt : Fintype.card {u : V // u ≠ p} < Fintype.card (Fin (N + 1)) := by simp [N]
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
  have hsome_le : ∀ i : Fin (m + 1), ∃ u : {u : V // u ≠ p}, iter i.val = some u := by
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
    (fun i => (chain i).property)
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

/-! ## 5. Lovász's (1968) All-Odd-Degree Theorem (`lovasz_all_odd`) & `g ≤ 1` Corollary! -/

/-- **Lovász's (1968) All-Odd-Degree Theorem (List/PathPiece form):**
Every finite simple graph `G` in which every vertex has odd degree decomposes into
`Fintype.card V / 2` edge-disjoint simple paths with `endCount L v = 1` for every `v : V`! -/
theorem lovasz_all_odd_list {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hodd : ∀ v : V, Odd (G.degree v)) :
    ∃ L : List (PathPiece G),
      IsPathListDecomp G L ∧
      L.length = Fintype.card V / 2 ∧
      (∀ v : V, endCount L v = 1) := by
  classical
  suffices ∀ (m : ℕ) (G : SimpleGraph V) [DecidableRel G.Adj],
      G.edgeFinset.card = m → (∀ v : V, Odd (G.degree v)) →
      ∃ L : List (PathPiece G),
        IsPathListDecomp G L ∧
        L.length = Fintype.card V / 2 ∧
        (∀ v : V, endCount L v = 1) from
    this G.edgeFinset.card G rfl hodd
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro G _ hm hodd
    by_cases hacyc : G.IsAcyclic
    · obtain ⟨L, hL, hend, hlen⟩ := forest_path_decomp G hacyc
      have hodd_all : oddVerts G = Finset.univ := by
        ext v; simp [oddVerts, hodd v]
      refine ⟨L, hL, ?_, fun v => by simp [hend v, hodd v]⟩
      rw [hlen, hodd_all, Finset.card_univ]
    · -- `G` contains a simple cycle `c : G.Walk v₀ v₀`!
      rw [SimpleGraph.IsAcyclic] at hacyc
      push Not at hacyc
      rcases hacyc with ⟨v₀, c, hc⟩
      -- Delete `c.toSubgraph.edgeSet` from `G`: still all-odd, strictly fewer edges!
      let G' := delEdges G c.toSubgraph.edgeSet
      have hG'_le : G' ≤ G := delEdges_le G _
      have hG'_odd : ∀ v : V, Odd (G'.degree v) := by
        intro v
        have hrel := degree_delEdges_subgraph G c.toSubgraph v
        have hev := even_incEdges_of_isCycle hc v
        rcases hodd v with ⟨a, ha⟩
        rcases hev with ⟨b, hb⟩
        change (G'.degree v) + (incEdges c.toSubgraph v).card = G.degree v at hrel
        exact ⟨a - b, by omega⟩
      have hG'_lt : G'.edgeFinset.card < m := by
        rw [← hm]
        exact card_edgeFinset_delEdges_lt G c.toSubgraph.edgeSet (e := s(v₀, c.snd))
          (c.adj_snd hc.not_nil) (c.toSubgraph_adj_snd hc.not_nil)
      obtain ⟨L₀', hL₀'_dec, hL₀'_len, hL₀'_end⟩ := ih G'.edgeFinset.card hG'_lt G' rfl hG'_odd
      -- Map `L₀'` into `G`:
      let L₀ : List (PathPiece G) :=
        L₀'.map (PathPiece.map (homLe hG'_le) (homLe_injective hG'_le))
      have hL₀_len : L₀.length = Fintype.card V / 2 := by simp [L₀, hL₀'_len]
      have hL₀_disj : PairwiseEdgeDisj L₀ := hL₀'_dec.1.map (homLe hG'_le) (homLe_injective hG'_le)
      have hL₀_union : edgeUnion L₀ = G.edgeSet \ c.toSubgraph.edgeSet := by
        rw [edgeUnion_map, hL₀'_dec.2, delEdges_edgeSet]
        ext e
        simp only [Set.mem_image]
        constructor
        · rintro ⟨e₀, he₀, rfl⟩
          have heq : Sym2.map (homLe hG'_le) e₀ = e₀ := by
            induction e₀ using Sym2.ind with | _ a b => rfl
          rwa [heq]
        · intro he
          refine ⟨e, he, ?_⟩
          induction e using Sym2.ind with | _ a b => rfl
      have hL₀_end : ∀ v : V, endCount L₀ v = 1 := by
        intro v
        have h := endCount_map_apply (homLe hG'_le) (homLe_injective hG'_le) L₀' v
        exact h.trans (hL₀'_end v)
      let r := c.length
      have hr3 : 3 ≤ r := hc.three_le_length
      have hce_distinct : ∀ i j : ℕ, i < r → j < r → i ≠ j →
          s(c.getVert i, c.getVert (i + 1)) ≠ s(c.getVert j, c.getVert (j + 1)) := by
        intro i j hi hj hij
        have hnd := hc.isTrail.edges_nodup
        have hlen_e : c.edges.length = r := Walk.length_edges c
        have hgi : c.edges[i]'(by omega) = s(c.getVert i, c.getVert (i + 1)) :=
          getElem_edges_eq_mk c i (by omega)
        have hgj : c.edges[j]'(by omega) = s(c.getVert j, c.getVert (j + 1)) :=
          getElem_edges_eq_mk c j (by omega)
        rw [← hgi, ← hgj]
        exact fun h => hij ((List.Nodup.getElem_inj_iff hnd).mp h)
      have hce_in_c : ∀ i : ℕ, i < r → s(c.getVert i, c.getVert (i + 1)) ∈ c.toSubgraph.edgeSet :=
        fun i hi => c.toSubgraph_adj_getVert hi
      have hstep_loop : ∀ k : ℕ, k ≤ r →
          ∃ L : List (PathPiece G),
            L.length = Fintype.card V / 2 ∧
            PairwiseEdgeDisj L ∧
            edgeUnion L = (G.edgeSet \ c.toSubgraph.edgeSet) ∪
              {e : Sym2 V | ∃ i < k, e = s(c.getVert i, c.getVert (i + 1))} ∧
            (if k = 0 ∨ k = r then (∀ v : V, endCount L v = 1)
             else endCount L v₀ = 2 ∧ endCount L (c.getVert k) = 0 ∧
               ∀ v : V, v ≠ v₀ → v ≠ c.getVert k → endCount L v = 1) := by
        intro k
        induction k with
        | zero =>
          intro _
          refine ⟨L₀, hL₀_len, hL₀_disj, ?_, ?_⟩
          · rw [hL₀_union]; ext e; simp
          · simp [hL₀_end]
        | succ k ihk =>
          intro hk_le
          obtain ⟨Lk, hLk_len, hLk_disj, hLk_union, hLk_end⟩ := ihk (by omega)
          have hk_lt : k < r := by omega
          have hadj_k : G.Adj (c.getVert k) (c.getVert (k + 1)) := c.adj_getVert_succ hk_lt
          have hnot_k : s(c.getVert k, c.getVert (k + 1)) ∉ edgeUnion Lk := by
            rw [hLk_union, Set.mem_union]
            rintro (⟨_, hnotc⟩ | ⟨i, hi, heq⟩)
            · exact hnotc (hce_in_c k hk_lt)
            · exact hce_distinct k i hk_lt (by omega) (by omega) heq
          have hend_pos : ∀ v : V, v ≠ c.getVert k → 1 ≤ endCount Lk v := by
            intro v hvk
            by_cases hk0 : k = 0
            · simp only [hk0, true_or, ↓reduceIte] at hLk_end
              rw [hLk_end v]
            · have hkr : k ≠ r := by omega
              simp only [hk0, hkr, or_self, ↓reduceIte] at hLk_end
              by_cases hv0 : v = v₀
              · rw [hv0, hLk_end.1]; omega
              · rw [hLk_end.2.2 v hv0 hvk]
          obtain ⟨Lk', hLk'_len, hLk'_disj, hLk'_union, hLk'_p, hLk'_y, hLk'_other⟩ :=
            absorb_uncovered_edge Lk hLk_disj (c.getVert k) (c.getVert (k + 1))
              hadj_k hnot_k hend_pos
          refine ⟨Lk', hLk'_len.trans hLk_len, hLk'_disj, ?_, ?_⟩
          · rw [hLk'_union, hLk_union]
            ext e
            simp only [Set.mem_insert_iff, Set.mem_union, Set.mem_ofPred_eq]
            constructor
            · rintro (rfl | hdiff | ⟨i, hi, rfl⟩)
              · exact Or.inr ⟨k, Nat.lt_succ_self k, rfl⟩
              · exact Or.inl hdiff
              · exact Or.inr ⟨i, Nat.lt_succ_of_lt hi, rfl⟩
            · rintro (hdiff | ⟨i, hi, rfl⟩)
              · exact Or.inr (Or.inl hdiff)
              · rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
                · exact Or.inr (Or.inr ⟨i, hlt, rfl⟩)
                · exact Or.inl rfl
          · by_cases hk_last : k + 1 = r
            · simp only [hk_last, or_true, ↓reduceIte]
              have hk0 : k ≠ 0 := by omega
              have hkr : k ≠ r := by omega
              simp only [hk0, hkr, or_self, ↓reduceIte] at hLk_end
              have hgv_end : c.getVert (k + 1) = v₀ := by rw [hk_last]; exact c.getVert_length
              intro v
              by_cases hvk : v = c.getVert k
              · rw [hvk, hLk'_p, hLk_end.2.1]
              · by_cases hv0 : v = v₀
                · subst hv0
                  have h1 : endCount Lk' (c.getVert (k + 1)) + 1 = endCount Lk (c.getVert (k + 1)) := hLk'_y
                  rw [hgv_end, hLk_end.1] at h1; omega
                · have hv_ne_end : v ≠ c.getVert (k + 1) := fun h => hv0 (h.trans hgv_end)
                  rw [hLk'_other v hvk hv_ne_end, hLk_end.2.2 v hv0 hvk]
            · simp only [Nat.succ_ne_zero, hk_last, or_self, ↓reduceIte]
              have hk1_lt : k + 1 < r := by omega
              have hne_k1_v0 : c.getVert (k + 1) ≠ v₀ := by
                intro heq
                have := (hc.getVert_endpoint_iff (le_of_lt hk1_lt)).mp heq
                omega
              by_cases hk0 : k = 0
              · subst hk0
                simp only [true_or, ↓reduceIte] at hLk_end
                have hgv0 : c.getVert 0 = v₀ := Walk.getVert_zero c
                rw [hgv0] at hLk'_p hLk'_other
                refine ⟨by rw [hLk'_p, hLk_end v₀], ?_, ?_⟩
                · have h1 := hLk'_y; rw [hLk_end (c.getVert 1)] at h1; omega
                · intro v hv0 hv1; rw [hLk'_other v hv0 hv1, hLk_end v]
              · have hkr : k ≠ r := by omega
                simp only [hk0, hkr, or_self, ↓reduceIte] at hLk_end
                have hne_k_v0 : c.getVert k ≠ v₀ := by
                  intro heq
                  have := (hc.getVert_endpoint_iff (le_of_lt hk_lt)).mp heq
                  omega
                refine ⟨?_, ?_, ?_⟩
                · rw [hLk'_other v₀ hne_k_v0.symm hne_k1_v0.symm, hLk_end.1]
                · have h1 := hLk'_y
                  rw [hLk_end.2.2 (c.getVert (k + 1)) hne_k1_v0 hadj_k.ne.symm] at h1
                  omega
                · intro v hv0 hv1
                  by_cases hvk : v = c.getVert k
                  · rw [hvk, hLk'_p, hLk_end.2.1]
                  · rw [hLk'_other v hvk hv1, hLk_end.2.2 v hv0 hvk]
      obtain ⟨L, hL_len, hL_disj, hL_union, hL_end⟩ := hstep_loop r le_rfl
      simp only [or_true, ↓reduceIte] at hL_end
      refine ⟨L, ⟨hL_disj, ?_⟩, hL_len, hL_end⟩
      rw [hL_union]
      ext e
      simp only [Set.mem_union, Set.mem_sdiff, Set.mem_ofPred_eq]
      constructor
      · rintro (⟨heG, _⟩ | ⟨i, hi, rfl⟩)
        · exact heG
        · exact c.adj_getVert_succ hi
      · intro heG
        by_cases hec : e ∈ c.toSubgraph.edgeSet
        · right
          induction e using Sym2.ind with | _ a b =>
          rw [Subgraph.mem_edgeSet, Walk.toSubgraph_adj_iff] at hec
          rcases hec with ⟨i, heq, hi⟩
          exact ⟨i, hi, heq.symm⟩
        · exact Or.inl ⟨heG, hec⟩

/-- **Lovász's (1968) All-Odd-Degree Theorem (`Finset G.Subgraph` form — closes `R1.H1`!):** -/
theorem lovasz_all_odd {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hodd : ∀ v : V, Odd (G.degree v)) :
    ∃ D : Finset G.Subgraph,
      (∀ H ∈ D, Erdos583.IsPathSubgraph H) ∧
      IsDecomposition G D ∧
      D.card ≤ Fintype.card V / 2 := by
  classical
  obtain ⟨L, hL, hlen, _⟩ := lovasz_all_odd_list G hodd
  obtain ⟨D, hP, hDec, hCard⟩ := hL.toFinset_decomp
  exact ⟨D, hP, hDec, hCard.trans (le_of_eq hlen)⟩

/-- **Unconditional `PTree` for EVERY All-Odd-Degree Graph** (plugs directly into `C5BlockExt`)! -/
theorem pTree_of_all_odd {W : Type*} [Fintype W] [DecidableEq W]
    (B : SimpleGraph W) [DecidableRel B.Adj]
    (hodd : ∀ v : W, Odd (B.degree v)) :
    PTree B := by
  obtain ⟨L, hL, hlen, _⟩ := lovasz_all_odd_list B hodd
  exact pTree_of_all_odd_decomp B hodd hL (le_of_eq hlen)

end Erdos583.C6AllOdd
