import T2ExtremalLovaszAndG6
import T2Card8G6

/-!
# Erdős Problem 583 — Extended H2/Small-Block ReductionALL-`Δ` `g ≤ 6` Unconditional Closers & Tight-Core Reduction (`T2AllG6TightCore`)

Zero `sorry`, zero custom `axiom`, zero `native_decide`, zero `maxHeartbeats`, strictly standard
axioms `[propext, Classical.choice, Quot.sound]`.

## Contents
1. **Section 1 — Universal ALL-`Δ` Extremal `(P, C)` Cycle-Killing & Cycle-Shortening Engine (100% Unconditional):**
   - `cycle_path_first_hit_posa` (**`S4_first_hit`**): Generalized `S4` replacing `P ∪ C` by **2 simple
     paths** whenever the predecessor `w` of a `C`-neighbor `v₁` of `P`'s first hit `u ∈ V(C)` lies
     outside `V(C)` (works even when `P.fst ∉ V(C)`!).
   - `pc_split_triangle`: ANY simple path `P` sharing a vertex with ANY edge-disjoint 3-cycle `C`
     decomposes into **2 edge-disjoint simple paths**.
   - `minimal_no_triangle_touch` & `minimal_no_triangle_in_connected`: In ANY connected graph `G`
     with `4 ≤ |V(G)|`, NO `IsMinCycleDecomp G B D` can contain a 3-cycle!
   - `cycle_path_gap_chord_shorten` & `minimal_no_gap_chord`: If `P` contains an edge `s(a, b)`
     spanning a `C`-arc of length `≥ 2` whose internal vertices avoid `V(P)`, then `P ∪ C`
     re-decomposes into `(P', C')` with strictly shorter cycle `C'.walk.length < C.walk.length`,
     contradicting `IsMinCycleDecomp.min_edgeSum`!
2. **Section 2 — Unconditional ALL-`n`, ALL-`Δ` `K₆` & `K₆ - e` Closers (ZERO `PCSplitHyp`/`CCSplitHyp`):**
   - `erdos_583_of_g_le_six_pendant_to_VE`: Any graph with `|V_E(G)| ≤ 6` having a degree-1 vertex
     adjacent to `V_E(G)` satisfies Gallai's conjecture.
   - `erdos_583_of_K6MinusEEven_deg3_odd_in_deg5`: `K₆ - e` with a degree-3 odd vertex whose 3
     neighbors lie in `V_E \ {u₀, v₀}` satisfies Gallai's conjecture.
   - `erdos_583_of_K6Even_deg6_nonuniv` & `erdos_583_of_K6Even_deg6_odd_deg_le5`: `K₆` with a
     degree-6 even vertex `u ∈ V_E` whose unique odd neighbor `w` is not universal to `V_E` (in
     particular whenever `G.degree w ≤ 5`, arbitrary `Δ` elsewhere!) satisfies Gallai's conjecture.
   - `erdos_583_of_g_le_six_card_eight_twoConnected`: Any 2-connected 8-vertex graph with
     `|V_E(G)| ≤ 6` (ALL `Δ`, including `K₆` and `K₆ - e`!) satisfies Gallai's conjecture.
3. **Section 3 — Strengthened 156/156 ALL-`Δ` `g ≤ 6` Tight-Core Reduction (`erdos_583_of_g_le_six_of_split_or_shorten`):**
   - Strictly weakens `PCSplitHyp` to `PCSplitOrShortenHyp` (allowing either 2-path splitting OR
     strict cycle-shortening `|C'| < |C|` for `|V(C)| ≥ 4`, with triangles completely eliminated!)
     and weakens `CCSplitHyp` to `CCSplitHypGe4` (`|V(C₁)| ≥ 4`).
-/

set_option linter.style.moduleDocstring false

open SimpleGraph
open Erdos583.C6Api
open Erdos583.C6Lovasz
open Erdos583.C6LovaszFull
open Erdos583.C6LovaszExtremal
open Erdos583.C3CycleKill
open Erdos583.C5BlockReduction
open Erdos583.C5CleanPair
open Erdos583.C5PyberClean
open Erdos583.C6AllOdd
open Erdos583.C1LocalPivot
open Erdos583.C1OrderedEvenMatching
open Erdos583.C6UncondG4AndTriangles
open Erdos583.C6UncondG6
open Erdos583.T2ExtremalLovaszAndG6
open Erdos583.T2Card8G6

namespace Erdos583.T2AllG6TightCore

/-! ## Section 1. Universal ALL-`Δ` Extremal `(P, C)` Cycle-Killing & Cycle-Shortening Engine -/

/-- Helper: appending two simple paths meeting only at the join vertex produces a simple path. -/
private lemma isPath_append_only_join {V : Type*} {G : SimpleGraph V}
    {x y z : V} {p₁ : G.Walk x y} {p₂ : G.Walk y z}
    (hp₁ : p₁.IsPath) (hp₂ : p₂.IsPath)
    (honly : ∀ w ∈ p₁.support, w ∈ p₂.support → w = y) :
    (p₁.append p₂).IsPath := by
  refine Walk.IsPath.mk' ?_
  rw [Walk.support_append, List.nodup_append]
  refine ⟨hp₁.support_nodup, hp₂.support_nodup.tail, fun a ha b hb hab => ?_⟩
  subst hab
  have hb_supp : a ∈ p₂.support := List.mem_of_mem_tail hb
  have hay : a = y := honly a ha hb_supp
  subst hay
  have hnd₂ := hp₂.support_nodup
  rw [← Walk.cons_tail_support, List.nodup_cons] at hnd₂
  exact hnd₂.1 hb

/-- Helper: decomposing a non-nil path `p : G.Walk x y` into `q.concat h_wy` (its prefix + final edge). -/
private lemma walk_split_last_edge {V : Type*} {G : SimpleGraph V}
    {x y : V} (p : G.Walk x y) (hne : x ≠ y) :
    ∃ (w : V) (q : G.Walk x w) (h_wy : G.Adj w y),
      p = q.concat h_wy := by
  cases hrev : p.reverse with
  | nil => exact absurd rfl hne
  | @cons _ w _ h_yw qrev =>
    refine ⟨w, qrev.reverse, h_yw.symm, ?_⟩
    have h1 : p.reverse.reverse = (Walk.cons h_yw qrev).reverse := congrArg Walk.reverse hrev
    rw [Walk.reverse_reverse, Walk.reverse_cons] at h1
    exact h1

/-- Helper: replacing a `(path, cycle)` pair at distinct indices `(i, j)` in `D` with `(P', C')`
where `C'.walk.length < C.walk.length` strictly decreases `cycleEdgeSum` while preserving `cycleCount`
and `length`, directly contradicting `IsMinCycleDecomp`! -/
theorem minimal_no_path_cycle_shorten {V : Type*} [DecidableEq V] {G : SimpleGraph V} {B_budg : ℕ}
    {D : List (Piece G)} (hmin : IsMinCycleDecomp G B_budg D)
    {i j : Fin D.length} (hij : i ≠ j) {P P' : PathPiece G} {C C' : CyclePiece G}
    (hi : D[i.val] = Piece.path P) (hj : D[j.val] = Piece.cycle C)
    (h12 : Disjoint P'.walk.toSubgraph.edgeSet C'.walk.toSubgraph.edgeSet)
    (hcov : P'.walk.toSubgraph.edgeSet ∪ C'.walk.toSubgraph.edgeSet =
      P.walk.toSubgraph.edgeSet ∪ C.walk.toSubgraph.edgeSet)
    (hlt : C'.walk.length < C.walk.length) : False := by
  let D' : List (Piece G) := (D.set i.val (Piece.path P')).set j.val (Piece.cycle C')
  have hij_val : i.val ≠ j.val := Fin.val_ne_of_ne hij
  have hD'_len : D'.length = D.length := by simp [D']
  have hD'_get : ∀ (k : ℕ) (hk : k < D.length),
      D'[k]'(by omega) = if k = j.val then Piece.cycle C'
        else if k = i.val then Piece.path P' else D[k] := by
    intro k hk; dsimp only [D']
    by_cases hkj : k = j.val
    · subst hkj; simp
    · rw [List.getElem_set_ne (Ne.symm hkj), if_neg hkj]
      by_cases hki : k = i.val
      · subst hki; simp
      · rw [List.getElem_set_ne (Ne.symm hki), if_neg hki]
  have hD_pair : ∀ (p q : ℕ) (hp : p < D.length) (hq : q < D.length), p ≠ q →
      Disjoint (D[p]).edgeSet (D[q]).edgeSet := fun p q hp hq hpq =>
    piecePairwiseDisj_getElem_disjoint hmin.decomp.1
      (show (⟨p, hp⟩ : Fin D.length) ≠ ⟨q, hq⟩ from fun h => hpq (congrArg Fin.val h))
  have hP'C'_sub : ∀ (k : ℕ) (hk : k < D.length), k ≠ i.val → k ≠ j.val →
      Disjoint (Piece.path P').edgeSet (D[k]).edgeSet ∧
      Disjoint (Piece.cycle C').edgeSet (D[k]).edgeSet := by
    intro k hk hki hkj
    have h1 := hD_pair i.val k i.isLt hk (Ne.symm hki)
    have h2 := hD_pair j.val k j.isLt hk (Ne.symm hkj)
    rw [hi] at h1; rw [hj] at h2
    have hun : Disjoint (P.walk.toSubgraph.edgeSet ∪ C.walk.toSubgraph.edgeSet) (D[k]).edgeSet :=
      Set.disjoint_union_left.mpr ⟨h1, h2⟩
    rw [← hcov] at hun
    exact Set.disjoint_union_left.mp hun
  have hD'_pw : PiecePairwiseDisj D' := by
    rw [PiecePairwiseDisj, List.pairwise_iff_getElem]
    intro p q hp hq hpq
    have hp' : p < D.length := by omega
    have hq' : q < D.length := by omega
    rw [hD'_get p hp', hD'_get q hq']
    have hne : p ≠ q := Nat.ne_of_lt hpq
    by_cases hpj : p = j.val
    · rw [if_pos hpj]
      by_cases hqj : q = j.val
      · exact (hne (hpj.trans hqj.symm)).elim
      · rw [if_neg hqj]
        by_cases hqi : q = i.val
        · rw [if_pos hqi]; exact h12.symm
        · rw [if_neg hqi]; exact (hP'C'_sub q hq' hqi hqj).2
    · rw [if_neg hpj]
      by_cases hpi : p = i.val
      · rw [if_pos hpi]
        by_cases hqj : q = j.val
        · rw [if_pos hqj]; exact h12
        · rw [if_neg hqj]
          by_cases hqi : q = i.val
          · exact (hne (hpi.trans hqi.symm)).elim
          · rw [if_neg hqi]; exact (hP'C'_sub q hq' hqi hqj).1
      · rw [if_neg hpi]
        by_cases hqj : q = j.val
        · rw [if_pos hqj]; exact (hP'C'_sub p hp' hpi hpj).2.symm
        · rw [if_neg hqj]
          by_cases hqi : q = i.val
          · rw [if_pos hqi]; exact (hP'C'_sub p hp' hpi hpj).1.symm
          · rw [if_neg hqi]; exact hD_pair p q hp' hq' hne
  have hD'_un : pieceEdgeUnion D' = G.edgeSet := by
    rw [← hmin.decomp.2]
    ext e
    simp only [pieceEdgeUnion, Set.mem_iUnion, List.mem_iff_getElem, exists_prop]
    constructor
    · rintro ⟨_, ⟨k, hk, rfl⟩, he⟩
      have hk' : k < D.length := by omega
      rw [hD'_get k hk'] at he
      by_cases hkj : k = j.val
      · rw [if_pos hkj] at he
        have : e ∈ P.walk.toSubgraph.edgeSet ∪ C.walk.toSubgraph.edgeSet := by rw [← hcov]; exact Or.inr he
        rcases this with hP | hC
        · exact ⟨D[i.val], ⟨i.val, i.isLt, rfl⟩, by rwa [hi]⟩
        · exact ⟨D[j.val], ⟨j.val, j.isLt, rfl⟩, by rwa [hj]⟩
      · rw [if_neg hkj] at he
        by_cases hki : k = i.val
        · rw [if_pos hki] at he
          have : e ∈ P.walk.toSubgraph.edgeSet ∪ C.walk.toSubgraph.edgeSet := by rw [← hcov]; exact Or.inl he
          rcases this with hP | hC
          · exact ⟨D[i.val], ⟨i.val, i.isLt, rfl⟩, by rwa [hi]⟩
          · exact ⟨D[j.val], ⟨j.val, j.isLt, rfl⟩, by rwa [hj]⟩
        · rw [if_neg hki] at he
          exact ⟨D[k], ⟨k, hk', rfl⟩, he⟩
    · rintro ⟨_, ⟨k, hk, rfl⟩, he⟩
      by_cases hkj : k = j.val
      · subst hkj; rw [hj] at he
        have : e ∈ P'.walk.toSubgraph.edgeSet ∪ C'.walk.toSubgraph.edgeSet := by rw [hcov]; exact Or.inr he
        rcases this with hP' | hC'
        · refine ⟨D'[i.val]'(by omega), ⟨i.val, by omega, rfl⟩, ?_⟩
          rwa [hD'_get i.val i.isLt, if_neg hij_val, if_pos rfl]
        · refine ⟨D'[j.val]'(by omega), ⟨j.val, by omega, rfl⟩, ?_⟩
          rwa [hD'_get j.val j.isLt, if_pos rfl]
      · by_cases hki : k = i.val
        · subst hki; rw [hi] at he
          have : e ∈ P'.walk.toSubgraph.edgeSet ∪ C'.walk.toSubgraph.edgeSet := by rw [hcov]; exact Or.inl he
          rcases this with hP' | hC'
          · refine ⟨D'[i.val]'(by omega), ⟨i.val, by omega, rfl⟩, ?_⟩
            rwa [hD'_get i.val i.isLt, if_neg hij_val, if_pos rfl]
          · refine ⟨D'[j.val]'(by omega), ⟨j.val, by omega, rfl⟩, ?_⟩
            rwa [hD'_get j.val j.isLt, if_pos rfl]
        · refine ⟨D'[k]'(by omega), ⟨k, by omega, rfl⟩, ?_⟩
          rwa [hD'_get k hk, if_neg hkj, if_neg hki]
  have hsum_set : ∀ (f : Piece G → ℕ) (L : List (Piece G)) (k : ℕ) (hk : k < L.length) (x : Piece G),
      ((L.set k x).map f).sum + f L[k] = (L.map f).sum + f x := by
    intro f L
    induction L with
    | nil => intro k hk; simp at hk
    | cons a tl ih =>
      intro k hk x
      cases k with
      | zero => simp; omega
      | succ k' =>
        simp only [List.set_cons_succ, List.map_cons, List.sum_cons, List.getElem_cons_succ]
        have := ih k' (Nat.lt_of_succ_lt_succ hk) x
        omega
  have hcyc_eq_sum : ∀ L : List (Piece G),
      cycleCount L = (L.map (fun a => match a with | Piece.cycle _ => 1 | Piece.path _ => 0)).sum := by
    intro L; induction L with
    | nil => rfl
    | cons a tl ih =>
      cases a <;> simp only [cycleCount_cons_path, cycleCount_cons_cycle, List.map_cons, List.sum_cons] <;> omega
  have hD'_cyc : cycleCount D' = cycleCount D := by
    let fc : Piece G → ℕ := fun a => match a with | Piece.cycle _ => 1 | Piece.path _ => 0
    have h1 := hsum_set fc D i.val i.isLt (Piece.path P')
    have h2 := hsum_set fc (D.set i.val (Piece.path P')) j.val (by simp [j.isLt]) (Piece.cycle C')
    have hget_j : (D.set i.val (Piece.path P'))[j.val]'(by simp [j.isLt]) = D[j.val] :=
      List.getElem_set_ne hij_val (by simp [j.isLt])
    rw [hget_j, hj] at h2
    rw [hi] at h1
    rw [hcyc_eq_sum D', hcyc_eq_sum D]
    dsimp only [D', fc] at h1 h2 ⊢
    omega
  have hD'_edgeSum : cycleEdgeSum D' < cycleEdgeSum D := by
    let fe : Piece G → ℕ := fun a => match a with | Piece.cycle c => c.walk.length | Piece.path _ => 0
    have h1 := hsum_set fe D i.val i.isLt (Piece.path P')
    have h2 := hsum_set fe (D.set i.val (Piece.path P')) j.val (by simp [j.isLt]) (Piece.cycle C')
    have hget_j : (D.set i.val (Piece.path P'))[j.val]'(by simp [j.isLt]) = D[j.val] :=
      List.getElem_set_ne hij_val (by simp [j.isLt])
    rw [hget_j, hj] at h2
    rw [hi] at h1
    change (D'.map fe).sum < (D.map fe).sum
    dsimp only [D', fe] at h1 h2 ⊢
    omega
  have hle := hmin.min_edgeSum D' ⟨hD'_pw, hD'_un⟩ (hD'_len.symm ▸ hmin.len_le) hD'_cyc
  omega

/-- **Generalized First-Hit `S4` (`cycle_path_first_hit_posa` — `S4_first_hit`):**
Given edge-disjoint `P : PathPiece G` and `C : CyclePiece G`, let `u` be the FIRST hit of `P` on
`V(C)`, and suppose `P.walk.dropUntil u hu = pM.append (Walk.cons h_wv₁ pR)` where
`s(u, v₁) ∈ C.walk.edges` and `w ∉ C.walk.support`. Then `P ∪ C` decomposes into **TWO
edge-disjoint simple paths** `Q₁, Q₂`! -/
theorem cycle_path_first_hit_posa {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (P : PathPiece G) (C : CyclePiece G)
    (hdisj : Disjoint P.walk.toSubgraph.edgeSet C.walk.toSubgraph.edgeSet)
    {u w v₁ : V} (hu : u ∈ P.walk.support)
    (hfirst : ∀ x ∈ (P.walk.takeUntil u hu).support, x ∈ C.walk.support → x = u)
    (pM : G.Walk u w) (h_wv₁ : G.Adj w v₁) (pR : G.Walk v₁ P.snd)
    (hdrop : P.walk.dropUntil u hu = pM.append (Walk.cons h_wv₁ pR))
    (he : s(u, v₁) ∈ C.walk.edges)
    (hw_not : w ∉ C.walk.support) :
    ∃ Q₁ Q₂ : PathPiece G,
      Disjoint Q₁.walk.toSubgraph.edgeSet Q₂.walk.toSubgraph.edgeSet ∧
      Q₁.walk.toSubgraph.edgeSet ∪ Q₂.walk.toSubgraph.edgeSet =
        P.walk.toSubgraph.edgeSet ∪ C.walk.toSubgraph.edgeSet := by
  let pL : G.Walk P.fst u := P.walk.takeUntil u hu
  have hP_split : pL.append (pM.append (Walk.cons h_wv₁ pR)) = P.walk := by
    rw [← hdrop]; exact Walk.take_spec P.walk hu
  have hpL_path : pL.IsPath := P.isPath.takeUntil hu
  have hdrop_path : (pM.append (Walk.cons h_wv₁ pR)).IsPath := hdrop ▸ P.isPath.dropUntil hu
  have hnd_drop := hdrop_path.support_nodup
  rw [Walk.support_append, List.nodup_append] at hnd_drop
  have hpM_path : pM.IsPath := Walk.IsPath.mk' hnd_drop.1
  have hpR_path : pR.IsPath := by
    have htl := hnd_drop.2.1
    rw [Walk.support_cons, List.tail_cons] at htl
    exact Walk.IsPath.mk' htl
  have hpM_disj_pR : ∀ x ∈ pM.support, x ∉ pR.support := by
    intro x hxM hxR
    have hx_tl : x ∈ (Walk.cons h_wv₁ pR).support.tail := by
      rw [Walk.support_cons, List.tail_cons]; exact hxR
    exact hnd_drop.2.2 x hxM x hx_tl rfl
  have hpL_only_drop : ∀ x ∈ pL.support, x ∈ (pM.append (Walk.cons h_wv₁ pR)).support → x = u := by
    intro x hxL hxD
    have hndP := P.isPath.support_nodup
    rw [← hP_split, Walk.support_append, List.nodup_append] at hndP
    by_contra hne
    have hx_tl : x ∈ (pM.append (Walk.cons h_wv₁ pR)).support.tail := by
      rw [← Walk.cons_tail_support] at hxD
      rcases List.mem_cons.mp hxD with rfl | htl
      · exact (hne rfl).elim
      · exact htl
    exact hndP.2.2 x hxL x hx_tl rfl
  have hw_ne_u : w ≠ u := fun h => hw_not (h ▸ Walk.fst_mem_support_of_mem_edges C.walk he)
  have hw_not_pL : w ∉ pL.support := by
    intro hwm
    have hwD : w ∈ (pM.append (Walk.cons h_wv₁ pR)).support := by
      rw [Walk.support_append, List.mem_append]; exact Or.inl (Walk.end_mem_support pM)
    exact hw_ne_u (hpL_only_drop w hwm hwD)
  obtain ⟨h_uv₁, q, hq_path, huv₁_not_q, hq_edge, hq_supp⟩ :=
    cycle_split_edge C.walk C.isCycle he
  have hqrev_path : q.reverse.IsPath := hq_path.reverse
  have hqrev_supp : ∀ x, x ∈ q.reverse.support ↔ x ∈ C.walk.support := fun x => by
    rw [Walk.support_reverse, List.mem_reverse, hq_supp]
  let w₁_tail : G.Walk u w := q.reverse.concat h_wv₁.symm
  have hw₁_tail_path : w₁_tail.IsPath := by
    have hq_not_w : w ∉ q.reverse.support := fun h => hw_not ((hqrev_supp w).mp h)
    refine Walk.IsPath.mk' ?_
    rw [show w₁_tail.support = q.reverse.support ++ [w] from Walk.support_concat _ _]
    rw [List.nodup_append]
    exact ⟨hqrev_path.support_nodup, List.nodup_singleton w, fun a ha b hb hab => by
      simp only [List.mem_singleton] at hb; subst hb; subst hab; exact hq_not_w ha⟩
  have hQ₁_path : (pL.append w₁_tail).IsPath := by
    refine isPath_append_only_join hpL_path hw₁_tail_path (fun x hxL hxT => ?_)
    rw [show w₁_tail.support = q.reverse.support ++ [w] from Walk.support_concat _ _,
      List.mem_append, List.mem_singleton] at hxT
    rcases hxT with hxC | rfl
    · exact hfirst x hxL ((hqrev_supp x).mp hxC)
    · exact (hw_not_pL hxL).elim
  have hQ₁_ne : P.fst ≠ w := fun h => hw_not_pL (h ▸ Walk.start_mem_support pL)
  let Q₁ : PathPiece G := ⟨P.fst, w, pL.append w₁_tail, hQ₁_path, hQ₁_ne⟩
  have hu_not_pR : u ∉ pR.support := hpM_disj_pR u (Walk.start_mem_support pM)
  have hcons_path : (Walk.cons h_uv₁ pR).IsPath := by
    refine Walk.IsPath.mk' ?_
    rw [Walk.support_cons, List.nodup_cons]
    exact ⟨hu_not_pR, hpR_path.support_nodup⟩
  have hQ₂_path : (pM.reverse.append (Walk.cons h_uv₁ pR)).IsPath := by
    refine isPath_append_only_join hpM_path.reverse hcons_path (fun x hxM hxC => ?_)
    rw [Walk.support_reverse, List.mem_reverse] at hxM
    rw [Walk.support_cons, List.mem_cons] at hxC
    rcases hxC with rfl | hxR
    · rfl
    · exact (hpM_disj_pR x hxM hxR).elim
  have hQ₂_ne : w ≠ P.snd := fun h => hpM_disj_pR w (Walk.end_mem_support pM) (h ▸ Walk.end_mem_support pR)
  let Q₂ : PathPiece G := ⟨w, P.snd, pM.reverse.append (Walk.cons h_uv₁ pR), hQ₂_path, hQ₂_ne⟩
  have hP_edges : P.walk.toSubgraph.edgeSet =
      pL.toSubgraph.edgeSet ∪ pM.toSubgraph.edgeSet ∪ {s(w, v₁)} ∪ pR.toSubgraph.edgeSet := by
    rw [← hP_split]; ext e
    simp only [Walk.mem_edges_toSubgraph, Walk.edges_append, Walk.edges_cons, List.mem_append,
      List.mem_cons, Set.mem_union, Set.mem_singleton_iff]
    tauto
  have hP_pw_edges : (pL.edges ++ (pM.edges ++ (s(w, v₁) :: pR.edges))).Nodup := by
    have h := P.isPath.isTrail.edges_nodup
    rwa [← hP_split, Walk.edges_append, Walk.edges_append, Walk.edges_cons] at h
  have hQ₁_edges : Q₁.walk.toSubgraph.edgeSet =
      pL.toSubgraph.edgeSet ∪ (C.walk.toSubgraph.edgeSet \ {s(u, v₁)}) ∪ {s(w, v₁)} := by
    ext e
    change e ∈ (pL.append w₁_tail).toSubgraph.edgeSet ↔ _
    have hw₁_e : w₁_tail.edges = q.reverse.edges ++ [s(v₁, w)] := by
      simp [w₁_tail, Walk.edges_concat]
    rw [Walk.mem_edges_toSubgraph, Walk.edges_append, List.mem_append, hw₁_e,
      List.mem_append, List.mem_singleton, Walk.edges_reverse, List.mem_reverse,
      ← Walk.mem_edges_toSubgraph, ← Walk.mem_edges_toSubgraph, hq_edge, Sym2.eq_swap (a := v₁) (b := w)]
    simp only [Set.mem_union, Set.mem_singleton_iff]
    tauto
  have hQ₂_edges : Q₂.walk.toSubgraph.edgeSet =
      pM.toSubgraph.edgeSet ∪ {s(u, v₁)} ∪ pR.toSubgraph.edgeSet := by
    ext e
    change e ∈ (pM.reverse.append (Walk.cons h_uv₁ pR)).toSubgraph.edgeSet ↔ _
    rw [Walk.mem_edges_toSubgraph, Walk.edges_append, List.mem_append, Walk.edges_reverse,
      List.mem_reverse, Walk.edges_cons, List.mem_cons, ← Walk.mem_edges_toSubgraph,
      ← Walk.mem_edges_toSubgraph]
    simp only [Set.mem_union, Set.mem_singleton_iff]
    tauto
  have hpL_sub_P : pL.toSubgraph.edgeSet ⊆ P.walk.toSubgraph.edgeSet := fun e he => by
    rw [hP_edges]; exact Or.inl (Or.inl (Or.inl he))
  have hpM_sub_P : pM.toSubgraph.edgeSet ⊆ P.walk.toSubgraph.edgeSet := fun e he => by
    rw [hP_edges]; exact Or.inl (Or.inl (Or.inr he))
  have hpR_sub_P : pR.toSubgraph.edgeSet ⊆ P.walk.toSubgraph.edgeSet := fun e he => by
    rw [hP_edges]; exact Or.inr he
  have hwv₁_in_P : s(w, v₁) ∈ P.walk.toSubgraph.edgeSet := by
    rw [hP_edges]; exact Or.inl (Or.inr rfl)
  have huv₁_in_C : s(u, v₁) ∈ C.walk.toSubgraph.edgeSet := (Walk.mem_edges_toSubgraph _).mpr he
  have hnd1 := List.nodup_append.mp hP_pw_edges
  have hnd2 := List.nodup_append.mp hnd1.2.1
  have hnd3 := List.nodup_cons.mp hnd2.2.1
  refine ⟨Q₁, Q₂, ?_, ?_⟩
  · rw [hQ₁_edges, hQ₂_edges, Set.disjoint_left]
    rintro e ((heL | heC) | hew) ((heM | heu) | heR)
    · exact hnd1.2.2 e ((Walk.mem_edges_toSubgraph _).mp heL) e
        (List.mem_append_left _ ((Walk.mem_edges_toSubgraph _).mp heM)) rfl
    · rw [Set.mem_singleton_iff] at heu; subst heu
      exact Set.disjoint_left.mp hdisj (hpL_sub_P heL) huv₁_in_C
    · exact hnd1.2.2 e ((Walk.mem_edges_toSubgraph _).mp heL) e
        (List.mem_append_right _ (List.mem_cons_of_mem _ ((Walk.mem_edges_toSubgraph _).mp heR))) rfl
    · exact Set.disjoint_left.mp hdisj (hpM_sub_P heM) heC.1
    · rw [Set.mem_singleton_iff] at heu; exact heC.2 heu
    · exact Set.disjoint_left.mp hdisj (hpR_sub_P heR) heC.1
    · rw [Set.mem_singleton_iff] at hew; subst hew
      exact hnd2.2.2 s(w, v₁) ((Walk.mem_edges_toSubgraph _).mp heM) s(w, v₁) List.mem_cons_self rfl
    · rw [Set.mem_singleton_iff] at hew heu
      exact Set.disjoint_left.mp hdisj (hew ▸ hwv₁_in_P) (heu ▸ huv₁_in_C)
    · rw [Set.mem_singleton_iff] at hew; subst hew
      exact hnd3.1 ((Walk.mem_edges_toSubgraph _).mp heR)
  · rw [hQ₁_edges, hQ₂_edges, hP_edges]
    ext e
    simp only [Set.mem_union, Set.mem_sdiff, Set.mem_singleton_iff]
    constructor
    · rintro (((hL | ⟨hC, _⟩) | rfl) | ((hM | rfl) | hR))
      · exact Or.inl (Or.inl (Or.inl (Or.inl hL)))
      · exact Or.inr hC
      · exact Or.inl (Or.inl (Or.inr rfl))
      · exact Or.inl (Or.inl (Or.inl (Or.inr hM)))
      · exact Or.inr huv₁_in_C
      · exact Or.inl (Or.inr hR)
    · rintro ((((hL | hM) | rfl) | hR) | hC)
      · exact Or.inl (Or.inl (Or.inl hL))
      · exact Or.inr (Or.inl (Or.inl hM))
      · exact Or.inl (Or.inr rfl)
      · exact Or.inr (Or.inr hR)
      · by_cases heq : e = s(u, v₁)
        · exact Or.inr (Or.inl (Or.inr heq))
        · exact Or.inl (Or.inl (Or.inr ⟨hC, heq⟩))

/-- **No `S4_first_hit` in Minimal-Cycle Decompositions (`minimal_no_S4_first_hit`).** -/
theorem minimal_no_S4_first_hit {V : Type*} [DecidableEq V] {G : SimpleGraph V} {B : ℕ}
    {D : List (Piece G)} (hmin : IsMinCycleDecomp G B D)
    {i j : Fin D.length} (hij : i ≠ j) {P : PathPiece G} {C : CyclePiece G}
    (hi : D[i.val] = Piece.path P) (hj : D[j.val] = Piece.cycle C)
    {u w v₁ : V} (hu : u ∈ P.walk.support)
    (hfirst : ∀ x ∈ (P.walk.takeUntil u hu).support, x ∈ C.walk.support → x = u)
    (pM : G.Walk u w) (h_wv₁ : G.Adj w v₁) (pR : G.Walk v₁ P.snd)
    (hdrop : P.walk.dropUntil u hu = pM.append (Walk.cons h_wv₁ pR))
    (he : s(u, v₁) ∈ C.walk.edges)
    (hw_not : w ∉ C.walk.support) : False := by
  have hdisj : Disjoint P.walk.toSubgraph.edgeSet C.walk.toSubgraph.edgeSet := by
    have := piecePairwiseDisj_getElem_disjoint hmin.decomp.1 hij
    rwa [hi, hj] at this
  obtain ⟨Q₁, Q₂, h12, hcov⟩ :=
    cycle_path_first_hit_posa P C hdisj hu hfirst pM h_wv₁ pR hdrop he hw_not
  obtain ⟨D', hD', hlen', hcyc'⟩ :=
    replace_two_with_two hmin.decomp hij (Piece.path Q₁) (Piece.path Q₂) h12
      (by rw [hi, hj]; exact hcov)
  rw [hi, hj] at hcyc'
  simp only [cycleCount_cons_path, cycleCount_cons_cycle, cycleCount_nil] at hcyc'
  have hle := hmin.min_cycles D' hD' (hlen'.symm ▸ hmin.len_le)
  omega

/-- **Triangle-Path Kill (`pc_split_triangle`):**
ANY simple path `P` sharing a vertex with ANY edge-disjoint 3-cycle `C` (`C.walk.length = 3`)
decomposes into **TWO edge-disjoint simple paths** `Q₁, Q₂`! -/
theorem pc_split_triangle {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (P : PathPiece G) (C : CyclePiece G)
    (hdisj : Disjoint P.walk.toSubgraph.edgeSet C.walk.toSubgraph.edgeSet)
    (htri : C.walk.length = 3)
    (hhit : ∃ v : V, v ∈ P.walk.support ∧ v ∈ C.walk.support) :
    ∃ Q₁ Q₂ : PathPiece G,
      Disjoint Q₁.walk.toSubgraph.edgeSet Q₂.walk.toSubgraph.edgeSet ∧
      Q₁.walk.toSubgraph.edgeSet ∪ Q₂.walk.toSubgraph.edgeSet =
        P.walk.toSubgraph.edgeSet ∪ C.walk.toSubgraph.edgeSet := by
  obtain ⟨u, huP, huC, hfirst⟩ := exists_first_hit P.walk (fun x => x ∈ C.walk.support) hhit
  let d : G.Walk u P.snd := P.walk.dropUntil u huP
  have hd_path : d.IsPath := P.isPath.dropUntil huP
  by_cases hmiss : ∃ z ∈ C.walk.support, z ∉ d.support
  · rcases hmiss with ⟨z, hzC, hz_not⟩
    have hzu : z ≠ u := fun h => hz_not (h ▸ Walk.start_mem_support d)
    have he : s(u, z) ∈ C.walk.edges := mem_edges_of_triangle_cycle C.walk C.isCycle htri huC hzC hzu
    obtain ⟨Q₁, Q₂, h12, hcov, _⟩ :=
      cycle_path_first_hit_split P C.walk C.isCycle hdisj huP hfirst he hz_not
    exact ⟨Q₁, Q₂, h12, hcov⟩
  · push Not at hmiss
    obtain ⟨a, _, h_ua, _, _, _, _, _, hua_C, _, _, _, _, _⟩ :=
      cycle_decompose_at_vertex C.walk C.isCycle huC
    have ha_C : a ∈ C.walk.support := Walk.snd_mem_support_of_mem_edges C.walk hua_C
    have ha_d : a ∈ d.support := hmiss a ha_C
    have hau : a ≠ u := h_ua.ne.symm
    cases hd_eq : d with
    | nil =>
      rw [hd_eq, Walk.support_nil, List.mem_singleton] at ha_d
      exact absurd ha_d hau
    | @cons _ y _ h_uy d' =>
      have hnd_d := (hd_eq ▸ hd_path).support_nodup
      rw [Walk.support_cons, List.nodup_cons] at hnd_d
      have ha_d' : a ∈ d'.support := by
        rw [hd_eq, Walk.support_cons, List.mem_cons] at ha_d
        exact ha_d.resolve_left hau
      have hhit' : ∃ v ∈ d'.support, v ∈ C.walk.support := ⟨a, ha_d', ha_C⟩
      obtain ⟨v₁, hv₁_d', hv₁_C, hfirst'⟩ := exists_first_hit d' (fun x => x ∈ C.walk.support) hhit'
      have hv₁_ne_u : v₁ ≠ u := fun h => hnd_d.1 (h ▸ hv₁_d')
      have he_uv₁ : s(u, v₁) ∈ C.walk.edges :=
        mem_edges_of_triangle_cycle C.walk C.isCycle htri huC hv₁_C hv₁_ne_u
      have hy_ne_v₁ : y ≠ v₁ := by
        intro hEq; subst hEq
        have huy_P : s(u, y) ∈ P.walk.toSubgraph.edgeSet := by
          have h1 : s(u, y) ∈ d.edges := by rw [hd_eq, Walk.edges_cons]; exact List.mem_cons_self
          have hsp := Walk.take_spec P.walk huP
          rw [← hsp, Walk.mem_edges_toSubgraph, Walk.edges_append, List.mem_append]
          exact Or.inr h1
        exact Set.disjoint_left.mp hdisj huy_P ((Walk.mem_edges_toSubgraph _).mpr he_uv₁)
      obtain ⟨w, q', h_wv₁, htake_eq⟩ := walk_split_last_edge (d'.takeUntil v₁ hv₁_d') hy_ne_v₁
      have hw_in_take : w ∈ (d'.takeUntil v₁ hv₁_d').support := by
        rw [htake_eq, Walk.support_concat, List.mem_append]
        exact Or.inl (Walk.end_mem_support q')
      have hw_ne_v₁ : w ≠ v₁ := h_wv₁.ne
      have hw_not_C : w ∉ C.walk.support := fun hwC => hw_ne_v₁ (hfirst' w hw_in_take hwC)
      let pM : G.Walk u w := Walk.cons h_uy q'
      let pR : G.Walk v₁ P.snd := d'.dropUntil v₁ hv₁_d'
      have hdrop_eq : P.walk.dropUntil u huP = pM.append (Walk.cons h_wv₁ pR) := by
        change d = pM.append (Walk.cons h_wv₁ pR)
        rw [hd_eq]
        have hspec : (d'.takeUntil v₁ hv₁_d').append pR = d' := Walk.take_spec d' hv₁_d'
        rw [← hspec, htake_eq]
        change Walk.cons h_uy ((q'.concat h_wv₁).append pR) = Walk.cons h_uy (q'.append (Walk.cons h_wv₁ pR))
        congr 1
        rw [Walk.concat_eq_append, ← Walk.append_assoc]
        rfl
      exact cycle_path_first_hit_posa P C hdisj huP hfirst pM h_wv₁ pR hdrop_eq he_uv₁ hw_not_C

/-- **No Triangle Touches Any Piece in `IsMinCycleDecomp` (`minimal_no_triangle_touch`).** -/
theorem minimal_no_triangle_touch {V : Type*} [DecidableEq V] {G : SimpleGraph V} {B : ℕ}
    {D : List (Piece G)} (hmin : IsMinCycleDecomp G B D)
    {i j : Fin D.length} (hij : i ≠ j) {C : CyclePiece G}
    (hi : D[i.val] = Piece.cycle C) (htri : C.walk.length = 3)
    {u : V} (huC : u ∈ C.walk.support) (huJ : u ∈ pieceSupport D[j.val]) : False := by
  cases hj : D[j.val] with
  | path P =>
    rw [hj] at huJ
    have hdisj : Disjoint P.walk.toSubgraph.edgeSet C.walk.toSubgraph.edgeSet := by
      have := piecePairwiseDisj_getElem_disjoint hmin.decomp.1 hij.symm
      rwa [hj, hi] at this
    obtain ⟨Q₁, Q₂, h12, hcov⟩ := pc_split_triangle P C hdisj htri ⟨u, huJ, huC⟩
    obtain ⟨D', hD', hlen', hcyc'⟩ :=
      replace_two_with_two hmin.decomp hij.symm (Piece.path Q₁) (Piece.path Q₂) h12
        (by rw [hj, hi]; exact hcov)
    rw [hj, hi] at hcyc'
    simp only [cycleCount_cons_path, cycleCount_cons_cycle, cycleCount_nil] at hcyc'
    have hle := hmin.min_cycles D' hD' (hlen'.symm ▸ hmin.len_le)
    omega
  | cycle C₂ =>
    rw [hj] at huJ
    exact minimal_no_triangle_cycle_touch hmin hij hi hj htri huC huJ

/-- **No 3-Cycle in ANY Connected Graph with `≥ 4` Vertices (`minimal_no_triangle_in_connected`):**
In ANY connected graph `G` with `4 ≤ Fintype.card V`, NO `IsMinCycleDecomp G B D` can contain
a 3-cycle! -/
theorem minimal_no_triangle_in_connected {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hconn : G.Connected) (hcard : 4 ≤ Fintype.card V)
    {B : ℕ} {D : List (Piece G)} (hmin : IsMinCycleDecomp G B D)
    {i : Fin D.length} {C : CyclePiece G} (hi : D[i.val] = Piece.cycle C)
    (htri : C.walk.length = 3) : False := by
  classical
  let S : Finset V := C.walk.support.toFinset
  have hS_card : S.card = 3 := by
    have hnd : C.walk.support.tail.Nodup := C.isCycle.support_nodup
    have htail_eq : C.walk.support.tail.toFinset = S := by
      ext w; simp only [S, List.mem_toFinset]
      constructor
      · exact List.mem_of_mem_tail
      · intro hw
        rw [← Walk.cons_tail_support] at hw
        rcases List.mem_cons.mp hw with rfl | htl
        · cases hc_eq : C.walk with
          | nil => exact absurd (hc_eq ▸ C.isCycle) Walk.not_isCycle_nil
          | cons _ p' => rw [Walk.support_cons, List.tail_cons]; exact Walk.end_mem_support p'
        · exact htl
    rw [← htail_eq, List.toFinset_card_of_nodup hnd, List.length_tail, Walk.length_support, htri]
  have hex_out : ∃ v : V, v ∉ S := by
    by_contra hall; push Not at hall
    have : S = Finset.univ := Finset.eq_univ_iff_forall.mpr hall
    have := congrArg Finset.card this
    rw [Finset.card_univ, hS_card] at this
    omega
  obtain ⟨v_out, hv_out⟩ := hex_out
  let u₀ : V := C.base
  have hu₀_S : u₀ ∈ S := List.mem_toFinset.mpr (Walk.start_mem_support C.walk)
  obtain ⟨w_conn⟩ := hconn.preconnected v_out u₀
  have hhit : ∃ x ∈ w_conn.support, x ∈ S := ⟨u₀, Walk.end_mem_support w_conn, hu₀_S⟩
  obtain ⟨u, hu_w, hu_S, hfirst_w⟩ := exists_first_hit w_conn (fun x => x ∈ S) hhit
  have hne_vu : v_out ≠ u := fun h => hv_out (h ▸ hu_S)
  obtain ⟨x, _, h_xu, htake_eq⟩ := walk_split_last_edge (w_conn.takeUntil u hu_w) hne_vu
  have hx_in : x ∈ (w_conn.takeUntil u hu_w).support := by
    rw [htake_eq, Walk.support_concat, List.mem_append]; exact Or.inl (Walk.end_mem_support _)
  have hx_not_S : x ∉ S := fun hxS => h_xu.ne (hfirst_w x hx_in hxS)
  have hxu_mem : s(x, u) ∈ pieceEdgeUnion D := by rw [hmin.decomp.2]; exact h_xu
  rcases Set.mem_iUnion₂.mp hxu_mem with ⟨a, ha_D, hxu_a⟩
  rw [List.mem_iff_getElem] at ha_D
  rcases ha_D with ⟨j, hj_lt, rfl⟩
  have hij : i ≠ ⟨j, hj_lt⟩ := by
    intro hEq
    have hval : j = i.val := (congrArg Fin.val hEq).symm
    subst hval
    rw [hi] at hxu_a
    have hxC : x ∈ C.walk.support :=
      Walk.mem_support_of_mem_edges ((Walk.mem_edges_toSubgraph _).mp hxu_a) (by simp)
    exact hx_not_S (List.mem_toFinset.mpr hxC)
  have huJ : u ∈ pieceSupport D[j] := by
    cases hDj : D[j] with
    | path P =>
      rw [hDj] at hxu_a
      exact Walk.mem_support_of_mem_edges ((Walk.mem_edges_toSubgraph _).mp hxu_a) (by simp)
    | cycle C₂ =>
      rw [hDj] at hxu_a
      exact Walk.mem_support_of_mem_edges ((Walk.mem_edges_toSubgraph _).mp hxu_a) (by simp)
  exact minimal_no_triangle_touch hmin hij hi htri (List.mem_toFinset.mp hu_S) huJ

/-- **Gap-Chord Cycle Shortening (`cycle_path_gap_chord_shorten`):**
If `P` contains an edge `s(a, b)` (`P.walk = pL.append (Walk.cons h_ab pR)`) where `C` decomposes
into two edge-disjoint simple paths `A : G.Walk a b` (length `≥ 2`, internal vertices avoiding
`P.walk.support`) and `B : G.Walk b a`, then `P ∪ C` re-decomposes into `(P', C')` with
**`C'.walk.length < C.walk.length`**! -/
theorem cycle_path_gap_chord_shorten {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (P : PathPiece G) (C : CyclePiece G)
    (hdisj : Disjoint P.walk.toSubgraph.edgeSet C.walk.toSubgraph.edgeSet)
    {a b : V} (pL : G.Walk P.fst a) (h_ab : G.Adj a b) (pR : G.Walk b P.snd)
    (hP_eq : P.walk = pL.append (Walk.cons h_ab pR))
    (A : G.Walk a b) (B : G.Walk b a)
    (hA_path : A.IsPath) (hB_path : B.IsPath)
    (hA_len : 2 ≤ A.length)
    (hB_len : 2 ≤ B.length)
    (hAB_disj : Disjoint A.toSubgraph.edgeSet B.toSubgraph.edgeSet)
    (hC_edge : C.walk.toSubgraph.edgeSet = A.toSubgraph.edgeSet ∪ B.toSubgraph.edgeSet)
    (hC_len : C.walk.length = A.length + B.length)
    (hA_out : ∀ x ∈ A.support, x ≠ a → x ≠ b → x ∉ P.walk.support) :
    ∃ (P' : PathPiece G) (C' : CyclePiece G),
      Disjoint P'.walk.toSubgraph.edgeSet C'.walk.toSubgraph.edgeSet ∧
      P'.walk.toSubgraph.edgeSet ∪ C'.walk.toSubgraph.edgeSet =
        P.walk.toSubgraph.edgeSet ∪ C.walk.toSubgraph.edgeSet ∧
      C'.walk.length < C.walk.length := by
  have hndP := P.isPath.support_nodup
  rw [hP_eq, Walk.support_append, List.nodup_append] at hndP
  have hpL_path : pL.IsPath := Walk.IsPath.mk' hndP.1
  have hpR_path : pR.IsPath := by
    have htl := hndP.2.1; rw [Walk.support_cons, List.tail_cons] at htl; exact Walk.IsPath.mk' htl
  have hpL_disj_pR : ∀ x ∈ pL.support, x ∉ pR.support := fun x hxL hxR => by
    have : x ∈ (Walk.cons h_ab pR).support.tail := by rw [Walk.support_cons, List.tail_cons]; exact hxR
    exact hndP.2.2 x hxL x this rfl
  have hpL_sub_P : ∀ x ∈ pL.support, x ∈ P.walk.support := fun x hx => by
    rw [hP_eq, Walk.support_append, List.mem_append]; exact Or.inl hx
  have hpR_sub_P : ∀ x ∈ pR.support, x ∈ P.walk.support := fun x hx => by
    rw [hP_eq, Walk.support_append, List.mem_append]
    right; rw [Walk.support_cons, List.tail_cons]; exact hx
  have hpLA_path : (pL.append A).IsPath := by
    refine isPath_append_only_join hpL_path hA_path (fun x hxL hxA => ?_)
    by_contra hxa
    by_cases hxb : x = b
    · subst hxb; exact hpL_disj_pR x hxL (Walk.start_mem_support pR)
    · exact hA_out x hxA hxa hxb (hpL_sub_P x hxL)
  have hP'_path : ((pL.append A).append pR).IsPath := by
    refine isPath_append_only_join hpLA_path hpR_path (fun x hxLA hxR => ?_)
    rw [Walk.support_append, List.mem_append] at hxLA
    rcases hxLA with hxL | hxA_tl
    · exact (hpL_disj_pR x hxL hxR).elim
    · have hxA : x ∈ A.support := List.mem_of_mem_tail hxA_tl
      by_contra hxb
      by_cases hxa : x = a
      · subst hxa; exact hpL_disj_pR x (Walk.end_mem_support pL) hxR
      · exact hA_out x hxA hxa hxb (hpR_sub_P x hxR)
  let P' : PathPiece G := ⟨P.fst, P.snd, (pL.append A).append pR, hP'_path, P.ne_ends⟩
  have hab_in_P : s(a, b) ∈ P.walk.toSubgraph.edgeSet := by
    rw [hP_eq, Walk.mem_edges_toSubgraph, Walk.edges_append, Walk.edges_cons, List.mem_append, List.mem_cons]
    exact Or.inr (Or.inl rfl)
  have hab_not_B : s(a, b) ∉ B.edges := fun hm =>
    Set.disjoint_left.mp hdisj hab_in_P (by rw [hC_edge]; exact Or.inr ((Walk.mem_edges_toSubgraph _).mpr hm))
  have hC'_cyc : (Walk.cons h_ab B).IsCycle := (Walk.cons_isCycle_iff B h_ab).mpr ⟨hB_path, hab_not_B⟩
  let C' : CyclePiece G := ⟨a, Walk.cons h_ab B, hC'_cyc⟩
  have hP_edges : P.walk.toSubgraph.edgeSet =
      pL.toSubgraph.edgeSet ∪ {s(a, b)} ∪ pR.toSubgraph.edgeSet := by
    rw [hP_eq]; ext e
    simp only [Walk.mem_edges_toSubgraph, Walk.edges_append, Walk.edges_cons, List.mem_append,
      List.mem_cons, Set.mem_union, Set.mem_singleton_iff]
    tauto
  have hP'_edges : P'.walk.toSubgraph.edgeSet =
      pL.toSubgraph.edgeSet ∪ A.toSubgraph.edgeSet ∪ pR.toSubgraph.edgeSet := by
    ext e; change e ∈ ((pL.append A).append pR).toSubgraph.edgeSet ↔ _
    simp only [Walk.mem_edges_toSubgraph, Walk.edges_append, List.mem_append, Set.mem_union]
  have hC'_edges : C'.walk.toSubgraph.edgeSet = {s(a, b)} ∪ B.toSubgraph.edgeSet := by
    ext e; change e ∈ (Walk.cons h_ab B).toSubgraph.edgeSet ↔ _
    simp only [Walk.mem_edges_toSubgraph, Walk.edges_cons, List.mem_cons, Set.mem_union,
      Set.mem_singleton_iff]
  have hnd_e := P.isPath.isTrail.edges_nodup
  rw [hP_eq, Walk.edges_append, Walk.edges_cons] at hnd_e
  have hnd1 := List.nodup_append.mp hnd_e
  have hnd2 := List.nodup_cons.mp hnd1.2.1
  have hpL_sub_Pe : pL.toSubgraph.edgeSet ⊆ P.walk.toSubgraph.edgeSet := fun e he => by
    rw [hP_edges]; exact Or.inl (Or.inl he)
  have hpR_sub_Pe : pR.toSubgraph.edgeSet ⊆ P.walk.toSubgraph.edgeSet := fun e he => by
    rw [hP_edges]; exact Or.inr he
  have hA_sub_Ce : A.toSubgraph.edgeSet ⊆ C.walk.toSubgraph.edgeSet := fun e he => by
    rw [hC_edge]; exact Or.inl he
  have hB_sub_Ce : B.toSubgraph.edgeSet ⊆ C.walk.toSubgraph.edgeSet := fun e he => by
    rw [hC_edge]; exact Or.inr he
  refine ⟨P', C', ?_, ?_, ?_⟩
  · rw [hP'_edges, hC'_edges, Set.disjoint_left]
    rintro e ((heL | heA) | heR) (rfl | heB)
    · exact hnd1.2.2 s(a, b) ((Walk.mem_edges_toSubgraph _).mp heL) s(a, b) List.mem_cons_self rfl
    · exact Set.disjoint_left.mp hdisj (hpL_sub_Pe heL) (hB_sub_Ce heB)
    · exact Set.disjoint_left.mp hdisj hab_in_P (hA_sub_Ce heA)
    · exact Set.disjoint_left.mp hAB_disj heA heB
    · exact hnd2.1 ((Walk.mem_edges_toSubgraph _).mp heR)
    · exact Set.disjoint_left.mp hdisj (hpR_sub_Pe heR) (hB_sub_Ce heB)
  · rw [hP'_edges, hC'_edges, hP_edges, hC_edge]
    ext e; simp only [Set.mem_union, Set.mem_singleton_iff]; tauto
  · change (Walk.cons h_ab B).length < C.walk.length
    rw [Walk.length_cons, hC_len]
    omega

/-- **No Gap-Chord in `IsMinCycleDecomp` (`minimal_no_gap_chord`).** -/
theorem minimal_no_gap_chord {V : Type*} [DecidableEq V] {G : SimpleGraph V} {B_budg : ℕ}
    {D : List (Piece G)} (hmin : IsMinCycleDecomp G B_budg D)
    {i j : Fin D.length} (hij : i ≠ j) {P : PathPiece G} {C : CyclePiece G}
    (hi : D[i.val] = Piece.path P) (hj : D[j.val] = Piece.cycle C)
    {a b : V} (pL : G.Walk P.fst a) (h_ab : G.Adj a b) (pR : G.Walk b P.snd)
    (hP_eq : P.walk = pL.append (Walk.cons h_ab pR))
    (A : G.Walk a b) (B_arc : G.Walk b a)
    (hA_path : A.IsPath) (hB_path : B_arc.IsPath)
    (hA_len : 2 ≤ A.length) (hB_len : 2 ≤ B_arc.length)
    (hAB_disj : Disjoint A.toSubgraph.edgeSet B_arc.toSubgraph.edgeSet)
    (hC_edge : C.walk.toSubgraph.edgeSet = A.toSubgraph.edgeSet ∪ B_arc.toSubgraph.edgeSet)
    (hC_len : C.walk.length = A.length + B_arc.length)
    (hA_out : ∀ x ∈ A.support, x ≠ a → x ≠ b → x ∉ P.walk.support) : False := by
  have hdisj : Disjoint P.walk.toSubgraph.edgeSet C.walk.toSubgraph.edgeSet := by
    have := piecePairwiseDisj_getElem_disjoint hmin.decomp.1 hij
    rwa [hi, hj] at this
  obtain ⟨P', C', h12, hcov, hlt⟩ :=
    cycle_path_gap_chord_shorten P C hdisj pL h_ab pR hP_eq A B_arc hA_path hB_path hA_len hB_len
      hAB_disj hC_edge hC_len hA_out
  exact minimal_no_path_cycle_shorten hmin hij hi hj h12 hcov hlt

/-! ## Section 2. Unconditional ALL-`n`, ALL-`Δ` `K₆` & `K₆ - e` Closers (ZERO `PCSplit`/`CCSplit`) -/

section Section2
open scoped Classical

/-- Reusable vertex-deletion helper: lifting a path list `L₀` of `H = G.induce ({u₀}ᶜ)` into `G`. -/
private lemma induce_compl_singleton_props {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u₀ : V) :
    let T : Set V := {u₀}ᶜ
    let H : SimpleGraph T := G.induce T
    Fintype.card T = Fintype.card V - 1 ∧
    (∀ x : T, H.degree x + (if G.Adj u₀ x.1 then 1 else 0) = G.degree x.1) := by
  intro T H
  constructor
  · change Fintype.card {x : V // x ∉ ({u₀} : Set V)} = Fintype.card V - 1
    rw [Fintype.card_subtype_compl]
    have h1 : Fintype.card {x : V // x ∈ ({u₀} : Set V)} = 1 := by simp
    omega
  · intro x
    have hbij : (G.neighborFinset x.1).filter (fun w => w ≠ u₀) =
        (H.neighborFinset x).map ⟨Subtype.val, Subtype.val_injective⟩ := by
      ext w
      simp only [Finset.mem_filter, mem_neighborFinset, Finset.mem_map, Function.Embedding.coeFn_mk]
      constructor
      · rintro ⟨hadj, hne⟩; exact ⟨⟨w, hne⟩, hadj, rfl⟩
      · rintro ⟨⟨w', hw'⟩, hadj, rfl⟩; exact ⟨hadj, hw'⟩
    have hcard_map : ((G.neighborFinset x.1).filter (fun w => w ≠ u₀)).card = H.degree x := by
      rw [hbij, Finset.card_map, H.card_neighborFinset_eq_degree]
    rw [← hcard_map, ← G.card_neighborFinset_eq_degree]
    by_cases hadj : G.Adj u₀ x.1
    · rw [if_pos hadj]
      have hu₀_mem : u₀ ∈ G.neighborFinset x.1 := (mem_neighborFinset G x.1 u₀).mpr hadj.symm
      have her : (G.neighborFinset x.1).filter (fun w => w ≠ u₀) = (G.neighborFinset x.1).erase u₀ := by
        ext w; simp [Finset.mem_erase, and_comm]
      rw [her]; exact Finset.card_erase_add_one hu₀_mem
    · rw [if_neg hadj, add_zero]
      have hfil : (G.neighborFinset x.1).filter (fun w => w ≠ u₀) = G.neighborFinset x.1 := by
        rw [Finset.filter_eq_self]
        intro w hw hEq
        exact hadj (hEq ▸ (mem_neighborFinset G x.1 w).mp hw).symm
      rw [hfil]

/-- Helper: lift a path-list decomposition `L₀` of `G.induce ({u₀}ᶜ)` into `G`. -/
private lemma lift_from_erase_vertex {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (u₀ : V)
    (L₀ : List (PathPiece (G.induce ({u₀}ᶜ : Set V))))
    (hdec₀ : IsPathListDecomp (G.induce ({u₀}ᶜ : Set V)) L₀) :
    ∃ L₁ : List (PathPiece G),
      L₁.length = L₀.length ∧
      PairwiseEdgeDisj L₁ ∧
      edgeUnion L₁ = { e ∈ G.edgeSet | u₀ ∉ e } ∧
      (∀ P ∈ L₁, u₀ ∉ P.walk.support) ∧
      (∀ x : ({u₀}ᶜ : Set V), endCount L₁ x.1 = endCount L₀ x) ∧
      endCount L₁ u₀ = 0 := by
  let T : Set V := {u₀}ᶜ
  let emb : G.induce T ↪g G := Embedding.induce T
  let L₁ : List (PathPiece G) := L₀.map (PathPiece.map emb.toHom emb.injective)
  refine ⟨L₁, List.length_map _, hdec₀.1.map emb.toHom emb.injective, ?_, ?_, ?_, ?_⟩
  · rw [edgeUnion_map emb.toHom emb.injective, hdec₀.2]
    ext e
    induction e using Sym2.ind with
    | _ x y =>
      simp only [Set.mem_image, Set.mem_ofPred_eq, SimpleGraph.mem_edgeSet]
      constructor
      · rintro ⟨e', he', heq⟩
        induction e' using Sym2.ind with
        | _ a b =>
          simp only [Sym2.map_mk] at heq
          rw [Sym2.eq_iff] at heq
          rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact ⟨he', by simp only [Sym2.mem_iff, not_or]; exact ⟨fun h => a.2 h.symm, fun h => b.2 h.symm⟩⟩
          · exact ⟨he'.symm, by simp only [Sym2.mem_iff, not_or]; exact ⟨fun h => b.2 h.symm, fun h => a.2 h.symm⟩⟩
      · rintro ⟨hxy, hu_not⟩
        simp only [Sym2.mem_iff, not_or] at hu_not
        refine ⟨s(⟨x, fun h => hu_not.1 h.symm⟩, ⟨y, fun h => hu_not.2 h.symm⟩), hxy, rfl⟩
  · intro P hP
    rw [List.mem_map] at hP
    rcases hP with ⟨P₀, _, rfl⟩
    intro hm
    simp only [PathPiece.map, Walk.support_map, List.mem_map] at hm
    rcases hm with ⟨x, _, hx_eq⟩
    exact x.2 hx_eq
  · intro x
    exact endCount_map_apply emb.toHom emb.injective L₀ x
  · unfold endCount
    rw [List.countP_eq_zero]
    intro P hP hdec
    rw [List.mem_map] at hP
    rcases hP with ⟨P₀, _, rfl⟩
    rw [decide_eq_true_iff] at hdec
    rcases hdec with h | h
    · exact P₀.fst.2 h.symm
    · exact P₀.snd.2 h.symm

/-- Helper: extend `P : PathPiece G` at endpoint `x ∈ {P.fst, P.snd}` by a fresh vertex `u₀ ∉ P.walk.support`,
recording both the exact new edge set and the exact endpoint set (`{other, u₀}`). -/
private noncomputable def extendFresh {V : Type*} {G : SimpleGraph V}
    (P : PathPiece G) {x u₀ : V} (hx : x = P.fst ∨ x = P.snd)
    (hadj : G.Adj x u₀) (hu₀ : u₀ ∉ P.walk.support) :
    { Q : PathPiece G //
      Q.walk.toSubgraph.edgeSet = P.walk.toSubgraph.edgeSet ∪ {s(x, u₀)} ∧
      (∀ v : V, (v = Q.fst ∨ v = Q.snd) ↔
        (v = u₀ ∨ (v = P.fst ∨ v = P.snd) ∧ v ≠ x)) } := by
  by_cases hxf : x = P.fst
  · subst hxf
    let w : G.Walk u₀ P.snd := Walk.cons hadj.symm P.walk
    have hw_path : w.IsPath := by
      refine Walk.IsPath.mk' ?_
      rw [Walk.support_cons, List.nodup_cons]
      exact ⟨hu₀, P.isPath.support_nodup⟩
    have hne : u₀ ≠ P.snd := fun h => hu₀ (h ▸ Walk.end_mem_support P.walk)
    refine ⟨⟨u₀, P.snd, w, hw_path, hne⟩, ?_, ?_⟩
    · ext e; change e ∈ w.toSubgraph.edgeSet ↔ _
      rw [Walk.mem_edges_toSubgraph, show w.edges = s(u₀, P.fst) :: P.walk.edges from rfl,
        List.mem_cons, Sym2.eq_swap, ← Walk.mem_edges_toSubgraph]
      simp only [Set.mem_union, Set.mem_singleton_iff, or_comm]
    · intro v; dsimp only; constructor
      · rintro (rfl | rfl)
        · exact Or.inl rfl
        · exact Or.inr ⟨Or.inr rfl, P.ne_ends.symm⟩
      · rintro (rfl | ⟨rfl | rfl, hne'⟩)
        · exact Or.inl rfl
        · exact (hne' rfl).elim
        · exact Or.inr rfl
  · have hxs : x = P.snd := hx.resolve_left hxf
    subst hxs
    let w : G.Walk u₀ P.fst := Walk.cons hadj.symm P.walk.reverse
    have hw_path : w.IsPath := by
      refine Walk.IsPath.mk' ?_
      rw [Walk.support_cons, List.nodup_cons]
      exact ⟨by rwa [Walk.support_reverse, List.mem_reverse], P.isPath.reverse.support_nodup⟩
    have hne : u₀ ≠ P.fst := fun h => hu₀ (h ▸ Walk.start_mem_support P.walk)
    refine ⟨⟨u₀, P.fst, w, hw_path, hne⟩, ?_, ?_⟩
    · ext e; change e ∈ w.toSubgraph.edgeSet ↔ _
      rw [Walk.mem_edges_toSubgraph, show w.edges = s(u₀, P.snd) :: P.walk.reverse.edges from rfl,
        List.mem_cons, Sym2.eq_swap, Walk.edges_reverse, List.mem_reverse, ← Walk.mem_edges_toSubgraph]
      simp only [Set.mem_union, Set.mem_singleton_iff, or_comm]
    · intro v; dsimp only; constructor
      · rintro (rfl | rfl)
        · exact Or.inl rfl
        · exact Or.inr ⟨Or.inl rfl, P.ne_ends⟩
      · rintro (rfl | ⟨rfl | rfl, hne'⟩)
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact (hne' rfl).elim

/-- Helper: if `1 ≤ endCount L x`, there exists `i : Fin L.length` with `x = L[i].fst ∨ x = L[i].snd`. -/
private lemma exists_end_idx {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (L : List (PathPiece G)) (x : V) (hpos : 1 ≤ endCount L x) :
    ∃ i : Fin L.length, x = (L[i.val]).fst ∨ x = (L[i.val]).snd := by
  induction L with
  | nil => simp [endCount] at hpos
  | cons P tl ih =>
    simp only [endCount, List.countP_cons] at hpos
    by_cases hP : x = P.fst ∨ x = P.snd
    · exact ⟨⟨0, Nat.zero_lt_succ _⟩, hP⟩
    · rw [decide_eq_false hP] at hpos
      obtain ⟨j, hj⟩ := ih (by simpa [endCount] using hpos)
      exact ⟨⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩, hj⟩

/-- Helper: `endCount` update when replacing `L[i]` with `Q` extending `L[i]` at `x` by fresh `u₀`. -/
private lemma endCount_set_extendFresh {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (L : List (PathPiece G)) (i : Fin L.length) {x u₀ : V}
    (hx : x = (L[i.val]).fst ∨ x = (L[i.val]).snd)
    (hadj : G.Adj x u₀) (hu₀ : u₀ ∉ (L[i.val]).walk.support) (v : V) :
    let Q := (extendFresh (L[i.val]) hx hadj hu₀).1
    endCount (L.set i.val Q) v + (if v = x then 1 else 0) =
      endCount L v + (if v = u₀ then 1 else 0) := by
  intro Q
  have hQ_ends := (extendFresh (L[i.val]) hx hadj hu₀).2.2 v
  have hne_xu : x ≠ u₀ := hadj.ne
  have hu₀_not_end : ¬(u₀ = (L[i.val]).fst ∨ u₀ = (L[i.val]).snd) := by
    rintro (h | h)
    · exact hu₀ (h ▸ Walk.start_mem_support (L[i.val]).walk)
    · exact hu₀ (h ▸ Walk.end_mem_support (L[i.val]).walk)
  -- General list-set formula for `countP`!
  have hcp : ∀ (p : PathPiece G → Bool) (M : List (PathPiece G)) (k : ℕ) (hk : k < M.length) (q : PathPiece G),
      (M.set k q).countP p + (if p M[k] then 1 else 0) = M.countP p + (if p q then 1 else 0) := by
    intro p M; induction M with
    | nil => intro k hk; simp at hk
    | cons a tl ih =>
      intro k hk q
      cases k with
      | zero => simp [List.countP_cons]; omega
      | succ k' =>
        simp only [List.set_cons_succ, List.countP_cons, List.getElem_cons_succ]
        have := ih k' (Nat.lt_of_succ_lt_succ hk) q
        omega
  have h1 := hcp (fun P => decide (v = P.fst ∨ v = P.snd)) L i.val i.isLt Q
  change endCount (L.set i.val Q) v + (if decide (v = (L[i.val]).fst ∨ v = (L[i.val]).snd) then 1 else 0) =
    endCount L v + (if decide (v = Q.fst ∨ v = Q.snd) then 1 else 0) at h1
  by_cases hvx : v = x
  · subst hvx
    rw [if_pos rfl, if_neg hne_xu]
    have hL : decide (v = (L[i.val]).fst ∨ v = (L[i.val]).snd) = true := decide_eq_true hx
    have hQ : decide (v = Q.fst ∨ v = Q.snd) = false := decide_eq_false (by rw [hQ_ends]; simp [hne_xu])
    rw [hL, hQ] at h1; simpa using h1
  · by_cases hvu : v = u₀
    · subst hvu
      rw [if_neg hvx, if_pos rfl]
      have hL : decide (v = (L[i.val]).fst ∨ v = (L[i.val]).snd) = false := decide_eq_false hu₀_not_end
      have hQ : decide (v = Q.fst ∨ v = Q.snd) = true := decide_eq_true (hQ_ends.mpr (Or.inl rfl))
      rw [hL, hQ] at h1; simpa using h1
    · rw [if_neg hvx, if_neg hvu]
      have hiff : (v = Q.fst ∨ v = Q.snd) ↔ (v = (L[i.val]).fst ∨ v = (L[i.val]).snd) := by
        rw [hQ_ends]; simp [hvu, hvx]
      have hdec : decide (v = Q.fst ∨ v = Q.snd) = decide (v = (L[i.val]).fst ∨ v = (L[i.val]).snd) :=
        decide_eq_decide.mpr hiff
      rw [hdec] at h1; omega

/-- Helper: distinct neighbors of `u` determine distinct edges incident to `u`. -/
private lemma sym2_pair_ne_of_ne {V : Type*} {x y u : V} (hxy : x ≠ y) (hxu : x ≠ u) :
    s(x, u) ≠ s(y, u) := by
  intro h; rw [Sym2.eq_iff] at h
  rcases h with ⟨h, _⟩ | ⟨h, _⟩
  · exact hxy h
  · exact hxu h

/-- Single-step extension of `L[i]` at endpoint `x` by fresh vertex `u₀` along an uncovered edge `s(x, u₀)`. -/
private lemma set_extendFresh_props {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (L : List (PathPiece G)) (hL : PairwiseEdgeDisj L) (i : Fin L.length) {x u₀ : V}
    (hx : x = (L[i.val]).fst ∨ x = (L[i.val]).snd)
    (hadj : G.Adj x u₀) (hu₀ : u₀ ∉ (L[i.val]).walk.support)
    (hnot_e : s(x, u₀) ∉ edgeUnion L) :
    ∃ L' : List (PathPiece G),
      L'.length = L.length ∧
      PairwiseEdgeDisj L' ∧
      edgeUnion L' = insert s(x, u₀) (edgeUnion L) ∧
      (∀ (k : ℕ) (hk : k < L.length) (hk' : k < L'.length), k ≠ i.val → L'[k]'hk' = L[k]) ∧
      (∀ v : V, endCount L' v + (if v = x then 1 else 0) = endCount L v + (if v = u₀ then 1 else 0)) := by
  let Qs := extendFresh (L[i.val]) hx hadj hu₀
  let Q : PathPiece G := Qs.1
  let L' : List (PathPiece G) := L.set i.val Q
  have hlen : L'.length = L.length := List.length_set
  have hnot_k : ∀ (k : ℕ) (hk : k < L.length), Disjoint (L[k]).walk.toSubgraph.edgeSet {s(x, u₀)} := by
    intro k hk; rw [Set.disjoint_singleton_right]; intro hm
    exact hnot_e (Set.mem_iUnion₂.mpr ⟨L[k], List.getElem_mem hk, hm⟩)
  have hpair : ∀ (a b : ℕ) (ha : a < L.length) (hb : b < L.length), a ≠ b →
      Disjoint (L[a]).walk.toSubgraph.edgeSet (L[b]).walk.toSubgraph.edgeSet := by
    intro a b ha hb hab
    rw [PairwiseEdgeDisj, List.pairwise_iff_getElem] at hL
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · exact hL a b ha hb hlt
    · exact (hL b a hb ha hgt).symm
  have hget_self : ∀ (k : ℕ) (hk : k < L'.length), k = i.val → L'[k]'hk = Q := by
    intro k hk hki
    have hki' : i.val = k := hki.symm
    cases hki'
    exact List.getElem_set_self (by omega)
  have hget_ne : ∀ (k : ℕ) (hk : k < L.length) (hk' : k < L'.length), k ≠ i.val → L'[k]'hk' = L[k] := by
    intro k hk hk' hki
    exact List.getElem_set_ne (Ne.symm hki) hk'
  have hdisj : PairwiseEdgeDisj L' := by
    rw [PairwiseEdgeDisj, List.pairwise_iff_getElem]
    intro p q hp hq hpq
    have hp' : p < L.length := by omega
    have hq' : q < L.length := by omega
    have hne : p ≠ q := Nat.ne_of_lt hpq
    by_cases hpi : p = i.val
    · have hqi : q ≠ i.val := fun h => hne (hpi.trans h.symm)
      rw [hget_self p hp hpi, hget_ne q hq' hq hqi, Qs.2.1, Set.disjoint_union_left]
      have hLi : L[i.val] = L[p] := by congr 1; exact hpi.symm
      rw [hLi]
      exact ⟨hpair p q hp' hq' hne, (hnot_k q hq').symm⟩
    · by_cases hqi : q = i.val
      · rw [hget_ne p hp' hp hpi, hget_self q hq hqi, Qs.2.1, Set.disjoint_union_right]
        have hLi : L[i.val] = L[q] := by congr 1; exact hqi.symm
        rw [hLi]
        exact ⟨hpair p q hp' hq' hne, hnot_k p hp'⟩
      · rw [hget_ne p hp' hp hpi, hget_ne q hq' hq hqi]
        exact hpair p q hp' hq' hne
  have hedge : edgeUnion L' = insert s(x, u₀) (edgeUnion L) := by
    ext e
    simp only [edgeUnion, Set.mem_iUnion, Set.mem_insert_iff, List.mem_iff_getElem, exists_prop]
    constructor
    · rintro ⟨_, ⟨k, hk, rfl⟩, he⟩
      have hk' : k < L.length := by omega
      by_cases hki : k = i.val
      · rw [hget_self k hk hki, Qs.2.1] at he
        rcases he with h1 | h2
        · exact Or.inr ⟨L[i.val], ⟨i.val, i.isLt, rfl⟩, h1⟩
        · exact Or.inl (Set.mem_singleton_iff.mp h2)
      · rw [hget_ne k hk' hk hki] at he
        exact Or.inr ⟨L[k], ⟨k, hk', rfl⟩, he⟩
    · rintro (rfl | ⟨_, ⟨k, hk, rfl⟩, he⟩)
      · refine ⟨L'[i.val]'(by omega), ⟨i.val, by omega, rfl⟩, ?_⟩
        rw [hget_self i.val (by omega) rfl, Qs.2.1]
        exact Or.inr rfl
      · refine ⟨L'[k]'(by omega), ⟨k, by omega, rfl⟩, ?_⟩
        by_cases hki : k = i.val
        · rw [hget_self k (by omega) hki, Qs.2.1]
          have hLi : L[i.val] = L[k] := by congr 1; exact hki.symm
          rw [hLi]; exact Or.inl he
        · rw [hget_ne k hk (by omega) hki]; exact he
  exact ⟨L', hlen, hdisj, hedge, hget_ne, endCount_set_extendFresh L i hx hadj hu₀⟩

/-- Prepend the 2-edge path `a - u₀ - b` to `L` when both `s(a, u₀)` and `s(b, u₀)` are uncovered. -/
private lemma cons_twoEdge_props {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (L : List (PathPiece G)) (hL : PairwiseEdgeDisj L) {a b u₀ : V}
    (hab : a ≠ b) (hau : G.Adj a u₀) (hbu : G.Adj b u₀)
    (hna : s(a, u₀) ∉ edgeUnion L) (hnb : s(b, u₀) ∉ edgeUnion L) :
    ∃ L' : List (PathPiece G),
      L'.length = L.length + 1 ∧
      PairwiseEdgeDisj L' ∧
      edgeUnion L' = insert s(a, u₀) (insert s(b, u₀) (edgeUnion L)) ∧
      (∀ v : V, endCount L' v = endCount L v + (if v = a ∨ v = b then 1 else 0)) := by
  let w0 : G.Walk a b := Walk.cons hau (Walk.cons hbu.symm Walk.nil)
  have hw0 : w0.IsPath := Walk.IsPath.mk' (by simp [w0, hab, hau.ne, hbu.ne.symm])
  let Q0 : PathPiece G := ⟨a, b, w0, hw0, hab⟩
  have hQ0_edge : Q0.walk.toSubgraph.edgeSet = {s(a, u₀), s(b, u₀)} := by
    ext e; change e ∈ w0.toSubgraph.edgeSet ↔ _
    simp only [Walk.mem_edges_toSubgraph, w0, Walk.edges_cons, Walk.edges_nil, List.mem_cons,
      List.not_mem_nil, or_false, Set.mem_insert_iff, Set.mem_singleton_iff, Sym2.eq_swap (a := u₀)]
  have hdisj : PairwiseEdgeDisj (Q0 :: L) := by
    refine List.pairwise_cons.mpr ⟨?_, hL⟩
    intro P hP
    rw [hQ0_edge, Set.disjoint_left]
    rintro e (rfl | rfl) heP
    · exact hna (Set.mem_iUnion₂.mpr ⟨P, hP, heP⟩)
    · exact hnb (Set.mem_iUnion₂.mpr ⟨P, hP, heP⟩)
  have hedge : edgeUnion (Q0 :: L) = insert s(a, u₀) (insert s(b, u₀) (edgeUnion L)) := by
    ext e
    simp only [edgeUnion, Set.mem_iUnion, List.mem_cons, Set.mem_insert_iff, exists_prop]
    constructor
    · rintro ⟨P, rfl | hP, he⟩
      · rw [hQ0_edge] at he; rcases he with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr ⟨P, hP, he⟩)
    · rintro (rfl | rfl | ⟨P, hP, he⟩)
      · exact ⟨Q0, Or.inl rfl, by rw [hQ0_edge]; exact Or.inl rfl⟩
      · exact ⟨Q0, Or.inl rfl, by rw [hQ0_edge]; exact Or.inr rfl⟩
      · exact ⟨P, Or.inr hP, he⟩
  have hec : ∀ v : V, endCount (Q0 :: L) v = endCount L v + (if v = a ∨ v = b then 1 else 0) := by
    intro v
    simp only [endCount, List.countP_cons, Q0]
    by_cases hv : v = a ∨ v = b
    · rw [if_pos hv, decide_eq_true hv]; simp
    · rw [if_neg hv, decide_eq_false hv]; simp
  exact ⟨Q0 :: L, rfl, hdisj, hedge, hec⟩

/-- Helper: even order `n` follows from `(evenVerts G).card = 6`. -/
private lemma even_card_of_g6 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hg6 : (C1OrderedEvenMatching.evenVerts G).card = 6) : Even (Fintype.card V) := by
  have hodd_ev : Even (Finset.univ.filter (fun v : V => Odd (G.degree v))).card :=
    G.even_card_odd_degree_vertices
  have hsplit : (Finset.univ.filter (fun v : V => Even (G.degree v))).card +
      (Finset.univ.filter (fun v : V => ¬Even (G.degree v))).card = Fintype.card V := by
    simpa [Finset.card_univ] using
      Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset V))
        (p := fun v => Even (G.degree v))
  have hfilt_eq : Finset.univ.filter (fun v : V => ¬Even (G.degree v)) =
      Finset.univ.filter (fun v : V => Odd (G.degree v)) := by
    ext v; simp [Nat.not_even_iff_odd]
  rw [hfilt_eq] at hsplit
  change (C1OrderedEvenMatching.evenVerts G).card +
    (Finset.univ.filter (fun v : V => Odd (G.degree v))).card = Fintype.card V at hsplit
  rcases hodd_ev with ⟨r, hr⟩
  exact ⟨r + 3, by omega⟩

/-- **Unconditional Closer 1 (`erdos_583_of_g_le_six_pendant_to_VE`):**
ANY graph `G` (ALL `n`, ALL `Δ`, including `K₆` and `K₆ - e`!) with `(evenVerts G).card ≤ 6`
containing a degree-1 vertex `w` whose neighbor `v` has even degree satisfies Gallai's conjecture! -/
theorem erdos_583_of_g_le_six_pendant_to_VE {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hg6 : (C1OrderedEvenMatching.evenVerts G).card ≤ 6)
    {w v : V} (hdeg1 : G.degree w = 1) (hwv : G.Adj w v) (hv_ev : Even (G.degree v)) :
    ∃ D : Finset G.Subgraph,
      (∀ H ∈ D, Erdos583.IsPathSubgraph H) ∧
      IsDecomposition G D ∧
      D.card ≤ ⌈(Fintype.card V : ℚ) / 2⌉₊ := by
  by_cases hg5 : (C1OrderedEvenMatching.evenVerts G).card ≤ 5
  · exact erdos_583_of_g_le_five G hg5
  · have hg_eq : (C1OrderedEvenMatching.evenVerts G).card = 6 := by omega
    have heven : Even (Fintype.card V) := even_card_of_g6 G hg_eq
    have hw_adj_iff : ∀ x : V, G.Adj w x ↔ x = v := by
      have hnb : G.neighborFinset w = {v} := by
        refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
        · intro x hx; rw [Finset.mem_singleton] at hx; rw [hx]; exact (mem_neighborFinset G w v).mpr hwv
        · rw [G.card_neighborFinset_eq_degree, hdeg1, Finset.card_singleton]
      intro x; rw [← mem_neighborFinset, hnb, Finset.mem_singleton]
    let T : Set V := {w}ᶜ
    let H : SimpleGraph T := G.induce T
    obtain ⟨hcard_T, hdeg_H⟩ := induce_compl_singleton_props G w
    have hH_ev_sub : (C1OrderedEvenMatching.evenVerts H).map ⟨Subtype.val, Subtype.val_injective⟩ ⊆
        (C1OrderedEvenMatching.evenVerts G).erase v := by
      intro x hx
      rw [Finset.mem_map] at hx
      rcases hx with ⟨y, hy, rfl⟩
      have hy_ev : Even (H.degree y) := (Finset.mem_filter.mp hy).2
      have hd : H.degree y + (if G.Adj w y.1 then 1 else 0) = G.degree y.1 := hdeg_H y
      by_cases hyv : y.1 = v
      · exfalso
        rw [if_pos ((hw_adj_iff y.1).mpr hyv), hyv] at hd
        rcases hy_ev with ⟨a, ha⟩; rcases hv_ev with ⟨b, hb⟩; omega
      · rw [if_neg (fun h => hyv ((hw_adj_iff y.1).mp h)), add_zero] at hd
        exact Finset.mem_erase.mpr ⟨hyv, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd ▸ hy_ev⟩⟩
    have hv_in_VE : v ∈ C1OrderedEvenMatching.evenVerts G :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv_ev⟩
    have hH_g5 : (C1OrderedEvenMatching.evenVerts H).card ≤ 5 := by
      have h1 : (C1OrderedEvenMatching.evenVerts H).card ≤ ((C1OrderedEvenMatching.evenVerts G).erase v).card := by
        rw [← Finset.card_map ⟨Subtype.val, Subtype.val_injective⟩]
        exact Finset.card_le_card hH_ev_sub
      have h2 := Finset.card_erase_add_one hv_in_VE
      omega
    obtain ⟨L₀, hcl₀, hlen₀⟩ := clean_of_g_le_five_uncond H hH_g5
    obtain ⟨L₁, hL₁_len, hL₁_disj, hL₁_edge, hL₁_now, hL₁_ec, _⟩ :=
      lift_from_erase_vertex G w L₀ hcl₀.1
    have hv_odd_H : Odd (H.degree ⟨v, hwv.ne.symm⟩) := by
      have hd : H.degree ⟨v, hwv.ne.symm⟩ + (if G.Adj w v then 1 else 0) = G.degree v :=
        hdeg_H ⟨v, hwv.ne.symm⟩
      rw [if_pos hwv] at hd
      rcases hv_ev with ⟨b, hb⟩; exact ⟨b - 1, by omega⟩
    have hv_ec1 : endCount L₁ v = 1 := by
      rw [hL₁_ec ⟨v, hwv.ne.symm⟩]; exact hcl₀.2.1 ⟨v, hwv.ne.symm⟩ hv_odd_H
    obtain ⟨i, hi_end⟩ := exists_end_idx L₁ v (by omega)
    have hnot_vw : s(v, w) ∉ edgeUnion L₁ := by
      rw [hL₁_edge]; intro hm; exact hm.2 (by simp)
    obtain ⟨L₂, hL₂_len, hL₂_disj, hL₂_u, _, _⟩ :=
      set_extendFresh_props L₁ hL₁_disj i hi_end hwv.symm (hL₁_now _ (List.getElem_mem i.isLt)) hnot_vw
    have hL₂_edge : edgeUnion L₂ = G.edgeSet := by
      rw [hL₂_u, hL₁_edge]
      ext e
      simp only [Set.mem_insert_iff, Set.mem_ofPred_eq]
      constructor
      · rintro (rfl | ⟨he, _⟩); exact hwv.symm; exact he
      · intro he
        by_cases hwin : w ∈ e
        · left
          induction e using Sym2.ind with
          | _ a b =>
            simp only [Sym2.mem_iff] at hwin
            rcases hwin with rfl | rfl
            · rw [(hw_adj_iff b).mp he]; exact Sym2.eq_swap
            · rw [(hw_adj_iff a).mp he.symm]
        · exact Or.inr ⟨he, hwin⟩
    have hdec₂ : IsPathListDecomp G L₂ := ⟨hL₂_disj, hL₂_edge⟩
    obtain ⟨D, hP, hDec, hcard⟩ := hdec₂.toFinset_decomp
    refine ⟨D, hP, hDec, ?_⟩
    rw [ceil_div_two_eq]
    have hV6 : 6 ≤ Fintype.card V := by
      have := Finset.card_le_univ (C1OrderedEvenMatching.evenVerts G); omega
    rw [hcard_T] at hlen₀
    rcases heven with ⟨r, hr⟩
    omega

/-- **Unconditional Closer 2 (`erdos_583_of_K6MinusEEven_deg3_odd_in_deg5`):**
For ANY `K₆ - e` graph `G` (ALL `n`, ALL `Δ`) with non-adjacent `{u₀, v₀}` having a degree-3 odd
vertex `w` whose 3 neighbors lie in `V_E \ {u₀, v₀}`, `G` satisfies Gallai's conjecture! -/
theorem erdos_583_of_K6MinusEEven_deg3_odd_in_deg5 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hg6 : (C1OrderedEvenMatching.evenVerts G).card = 6)
    {u₀ v₀ : V} (hu₀ : u₀ ∈ C1OrderedEvenMatching.evenVerts G)
    (hv₀ : v₀ ∈ C1OrderedEvenMatching.evenVerts G)
    (huv : u₀ ≠ v₀) (hnadj : ¬G.Adj u₀ v₀)
    {w : V} (hdeg3 : G.degree w = 3)
    (hnb_sub : ∀ x : V, G.Adj w x → x ∈ C1OrderedEvenMatching.evenVerts G ∧ x ≠ u₀ ∧ x ≠ v₀) :
    ∃ D : Finset G.Subgraph,
      (∀ H ∈ D, Erdos583.IsPathSubgraph H) ∧
      IsDecomposition G D ∧
      D.card ≤ ⌈(Fintype.card V : ℚ) / 2⌉₊ := by
  have heven : Even (Fintype.card V) := even_card_of_g6 G hg6
  let S := C1OrderedEvenMatching.evenVerts G
  have hS_card : S.card = 6 := hg6
  let N3 : Finset V := G.neighborFinset w
  have hN3_card : N3.card = 3 := by rw [G.card_neighborFinset_eq_degree, hdeg3]
  have hrem_card : (S \ N3).card = 3 := by
    have hsubS : N3 ⊆ S := fun x hx => (hnb_sub x ((mem_neighborFinset G w x).mp hx)).1
    have h1 := Finset.card_sdiff_add_card_eq_card hsubS
    omega
  have hu₀_rem : u₀ ∈ S \ N3 := Finset.mem_sdiff.mpr ⟨hu₀, fun h => (hnb_sub u₀ ((mem_neighborFinset G w u₀).mp h)).2.1 rfl⟩
  have hv₀_rem : v₀ ∈ S \ N3 := Finset.mem_sdiff.mpr ⟨hv₀, fun h => (hnb_sub v₀ ((mem_neighborFinset G w v₀).mp h)).2.2 rfl⟩
  have hrem_er_card : (((S \ N3).erase u₀).erase v₀).card = 1 := by
    have h1 := Finset.card_erase_add_one hu₀_rem
    have h2 := Finset.card_erase_add_one (Finset.mem_erase.mpr ⟨huv.symm, hv₀_rem⟩)
    omega
  obtain ⟨d, hd_eq⟩ := Finset.card_eq_one.mp hrem_er_card
  have hd_rem : d ∈ S \ N3 := by
    have hm : d ∈ ((S \ N3).erase u₀).erase v₀ := by rw [hd_eq]; simp
    exact (Finset.mem_erase.mp (Finset.mem_erase.mp hm).2).2
  have hrem_eq : S \ N3 = {u₀, v₀, d} := by
    ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hx
      by_cases h1 : x = u₀; exact Or.inl h1
      by_cases h2 : x = v₀; exact Or.inr (Or.inl h2)
      have hm : x ∈ ((S \ N3).erase u₀).erase v₀ := Finset.mem_erase.mpr ⟨h2, Finset.mem_erase.mpr ⟨h1, hx⟩⟩
      rw [hd_eq, Finset.mem_singleton] at hm; exact Or.inr (Or.inr hm)
    · rintro (rfl | rfl | rfl)
      · exact hu₀_rem
      · exact hv₀_rem
      · exact hd_rem
  let T : Set V := {w}ᶜ
  let H : SimpleGraph T := G.induce T
  obtain ⟨hcard_T, hdeg_H⟩ := induce_compl_singleton_props G w
  have hH_ev_sub : ∀ x : T, Even (H.degree x) → x.1 ∈ ({u₀, v₀, d} : Finset V) := by
    intro x hx_ev
    rw [← hrem_eq, Finset.mem_sdiff]
    have hd : H.degree x + (if G.Adj w x.1 then 1 else 0) = G.degree x.1 := hdeg_H x
    by_cases hwx : G.Adj w x.1
    · exfalso
      rw [if_pos hwx] at hd
      have hx_ev_G : Even (G.degree x.1) := (Finset.mem_filter.mp (hnb_sub x.1 hwx).1).2
      rcases hx_ev with ⟨a, ha⟩; rcases hx_ev_G with ⟨b, hb⟩; omega
    · rw [if_neg hwx, add_zero] at hd
      exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd ▸ hx_ev⟩, fun hm => hwx ((mem_neighborFinset G w x.1).mp hm)⟩
  have hH_forest : IsEvenForest H := by
    intro x c hc
    have hlen3 : 3 ≤ c.length := hc.three_le_length
    have hnd : c.support.tail.Nodup := hc.support_nodup
    have hsub3 : c.support.tail.toFinset.image Subtype.val ⊆ ({u₀, v₀, d} : Finset V) := by
      intro z hz; rw [Finset.mem_image] at hz; rcases hz with ⟨y, hy, rfl⟩
      rw [List.mem_toFinset] at hy
      have hy_supp : y ∈ c.support := List.mem_of_mem_tail hy
      cases hc_eq : c with
      | nil => rw [hc_eq] at hlen3; simp at hlen3
      | @cons _ y₁ _ hxy₁ p =>
        rw [hc_eq] at hy_supp
        have hmem_e : ∃ e ∈ (Walk.cons hxy₁ p).edges, y ∈ e := by
          cases hy_m : List.mem_cons.mp hy_supp with
          | inl h => exact ⟨s(x, y₁), List.mem_cons_self, by simp [h]⟩
          | inr h =>
            have hplen : 1 ≤ p.length := by rw [hc_eq] at hlen3; simp at hlen3; omega
            have haux : ∀ {a b : T} (q : (evenSubgraph H).Walk a b), 1 ≤ q.length →
                ∀ z ∈ q.support, ∃ e ∈ q.edges, z ∈ e := by
              intro a b q; induction q with
              | nil => intro h; simp at h
              | @cons a₁ a₂ b₁ ha₁ q' ih =>
                intro _ z hz
                rw [Walk.support_cons, List.mem_cons] at hz
                rcases hz with hza | hz'
                · exact ⟨s(a₁, a₂), List.mem_cons_self, by simp [hza]⟩
                · cases q' with
                  | nil =>
                    rw [Walk.support_nil, List.mem_singleton] at hz'
                    exact ⟨s(a₁, a₂), List.mem_cons_self, by simp [hz']⟩
                  | cons ha₂ q'' =>
                    obtain ⟨e, he, hze⟩ := ih (by simp) z hz'
                    exact ⟨e, List.mem_cons_of_mem _ he, hze⟩
            obtain ⟨e, he, hye⟩ := haux p hplen y h
            exact ⟨e, List.mem_cons_of_mem _ he, hye⟩
        rcases hmem_e with ⟨e, he, hye⟩
        induction e using Sym2.ind with
        | _ p₁ p₂ =>
          have hadj_ev : (evenSubgraph H).Adj p₁ p₂ := Walk.adj_of_mem_edges _ he
          simp only [Sym2.mem_iff] at hye
          rcases hye with rfl | rfl
          · exact hH_ev_sub y hadj_ev.2.1
          · exact hH_ev_sub y hadj_ev.2.2
    have hcard_ge3 : 3 ≤ (c.support.tail.toFinset.image Subtype.val).card := by
      rw [Finset.card_image_of_injective _ Subtype.val_injective,
        List.toFinset_card_of_nodup hnd, List.length_tail, Walk.length_support]
      omega
    have h3_le : ({u₀, v₀, d} : Finset V).card ≤ 3 := by
      calc ({u₀, v₀, d} : Finset V).card ≤ ({v₀, d} : Finset V).card + 1 := Finset.card_insert_le _ _
        _ ≤ ({d} : Finset V).card + 1 + 1 := Nat.add_le_add_right (Finset.card_insert_le _ _) 1
        _ = 3 := by simp
    have hcard_eq3 : (c.support.tail.toFinset.image Subtype.val).card = 3 := by
      have := Finset.card_le_card hsub3; omega
    have hlen_eq3 : c.length = 3 := by
      rw [Finset.card_image_of_injective _ Subtype.val_injective,
        List.toFinset_card_of_nodup hnd, List.length_tail, Walk.length_support] at hcard_eq3
      omega
    have hset_eq : c.support.tail.toFinset.image Subtype.val = {u₀, v₀, d} :=
      Finset.eq_of_subset_of_card_le hsub3 (by omega)
    have hu₀_in : u₀ ∈ c.support.tail.toFinset.image Subtype.val := by rw [hset_eq]; simp
    have hv₀_in : v₀ ∈ c.support.tail.toFinset.image Subtype.val := by rw [hset_eq]; simp
    rcases Finset.mem_image.mp hu₀_in with ⟨u', hu', hu'_eq⟩
    rcases Finset.mem_image.mp hv₀_in with ⟨v', hv', hv'_eq⟩
    have hu'_supp : u' ∈ c.support := List.mem_of_mem_tail (List.mem_toFinset.mp hu')
    have hv'_supp : v' ∈ c.support := List.mem_of_mem_tail (List.mem_toFinset.mp hv')
    have hne_uv' : v' ≠ u' := fun h => huv (hu'_eq.symm.trans (congrArg Subtype.val h.symm |>.trans hv'_eq))
    have he_tri : s(u', v') ∈ c.edges := mem_edges_of_triangle_cycle c hc hlen_eq3 hu'_supp hv'_supp hne_uv'
    have hadj_H : H.Adj u' v' := (Walk.adj_of_mem_edges c he_tri).1
    exact hnadj (hu'_eq ▸ hv'_eq ▸ hadj_H)
  obtain ⟨L₀, hcl₀, hlen₀⟩ := pyber_1996_clean H hH_forest
  obtain ⟨L₁, hL₁_len, hL₁_disj, hL₁_edge, hL₁_now, hL₁_ec, _⟩ :=
    lift_from_erase_vertex G w L₀ hcl₀.1
  obtain ⟨a, b, c_v, hab, hac, hbc, hN3_eq⟩ := Finset.card_eq_three.mp hN3_card
  have ha_adj : G.Adj w a := (mem_neighborFinset G w a).mp (show a ∈ N3 by rw [hN3_eq]; simp)
  have hb_adj : G.Adj w b := (mem_neighborFinset G w b).mp (show b ∈ N3 by rw [hN3_eq]; simp)
  have hc_adj : G.Adj w c_v := (mem_neighborFinset G w c_v).mp (show c_v ∈ N3 by rw [hN3_eq]; simp)
  have ha_odd_H : Odd (H.degree ⟨a, ha_adj.ne.symm⟩) := by
    have hd : H.degree ⟨a, ha_adj.ne.symm⟩ + (if G.Adj w a then 1 else 0) = G.degree a :=
      hdeg_H ⟨a, ha_adj.ne.symm⟩
    rw [if_pos ha_adj] at hd
    have hev : Even (G.degree a) := (Finset.mem_filter.mp (hnb_sub a ha_adj).1).2
    rcases hev with ⟨r, hr⟩; exact ⟨r - 1, by omega⟩
  have ha_ec1 : endCount L₁ a = 1 := by
    rw [hL₁_ec ⟨a, ha_adj.ne.symm⟩]; exact hcl₀.2.1 ⟨a, ha_adj.ne.symm⟩ ha_odd_H
  obtain ⟨i, hi_end⟩ := exists_end_idx L₁ a (by omega)
  have hnot_L₁ : ∀ z : V, s(z, w) ∉ edgeUnion L₁ := fun z hm => by
    rw [hL₁_edge] at hm; exact hm.2 (by simp)
  obtain ⟨L_s, hLs_len, hLs_disj, hLs_edge, _, _⟩ :=
    set_extendFresh_props L₁ hL₁_disj i hi_end ha_adj.symm (hL₁_now _ (List.getElem_mem i.isLt)) (hnot_L₁ a)
  have hnot_b : s(b, w) ∉ edgeUnion L_s := by
    rw [hLs_edge, Set.mem_insert_iff]; push Not
    exact ⟨sym2_pair_ne_of_ne hab.symm hb_adj.ne.symm, hnot_L₁ b⟩
  have hnot_c : s(c_v, w) ∉ edgeUnion L_s := by
    rw [hLs_edge, Set.mem_insert_iff]; push Not
    exact ⟨sym2_pair_ne_of_ne hac.symm hc_adj.ne.symm, hnot_L₁ c_v⟩
  obtain ⟨L₂, hL₂_len, hL₂_disj, hL₂_u, _⟩ :=
    cons_twoEdge_props L_s hLs_disj hbc hb_adj.symm hc_adj.symm hnot_b hnot_c
  have hL₂_edge : edgeUnion L₂ = G.edgeSet := by
    rw [hL₂_u, hLs_edge, hL₁_edge]
    ext e
    simp only [Set.mem_insert_iff, Set.mem_ofPred_eq]
    constructor
    · rintro (rfl | rfl | rfl | ⟨he, _⟩)
      · exact hb_adj.symm
      · exact hc_adj.symm
      · exact ha_adj.symm
      · exact he
    · intro he
      by_cases hwin : w ∈ e
      · induction e using Sym2.ind with
        | _ x y =>
          simp only [Sym2.mem_iff] at hwin
          have hex : ∃ z ∈ N3, s(x, y) = s(z, w) := by
            rcases hwin with rfl | rfl
            · exact ⟨y, (mem_neighborFinset G w y).mpr he, Sym2.eq_swap⟩
            · exact ⟨x, (mem_neighborFinset G w x).mpr he.symm, rfl⟩
          rcases hex with ⟨z, hzN, hEq⟩
          rw [hN3_eq] at hzN; simp only [Finset.mem_insert, Finset.mem_singleton] at hzN
          rcases hzN with rfl | rfl | rfl
          · exact Or.inr (Or.inr (Or.inl hEq))
          · exact Or.inl hEq
          · exact Or.inr (Or.inl hEq)
      · exact Or.inr (Or.inr (Or.inr ⟨he, hwin⟩))
  have hdec₂ : IsPathListDecomp G L₂ := ⟨hL₂_disj, hL₂_edge⟩
  obtain ⟨D, hP, hDec, hcard⟩ := hdec₂.toFinset_decomp
  refine ⟨D, hP, hDec, ?_⟩
  rw [ceil_div_two_eq]
  have hV6 : 6 ≤ Fintype.card V := by
    have := Finset.card_le_univ (C1OrderedEvenMatching.evenVerts G); omega
  rw [hcard_T] at hlen₀
  rcases heven with ⟨r, hr⟩
  omega

/-- Helper for `erdos_583_of_K6Even_deg6_nonuniv`: given 5 vertices `N5`, a distinguished `xstar ∈ N5`,
and a path-index assignment `idx : V → Fin L₁.length` where every `x ∈ N5` is an endpoint of `L₁[idx x]`,
either 4 vertices of `N5` hit 4 distinct paths, OR `N5` splits as `{x₁,x₂}, {x₃,x₄}, {x₅}` across 3 distinct
paths with `xstar ∈ {x₂, x₄, x₅}`! -/
private lemma split_five_endpoints_4_or_221 {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (L₁ : List (PathPiece G)) (N5 : Finset V) (hN5 : N5.card = 5)
    {xstar : V} (hxstar : xstar ∈ N5)
    (idx : V → Fin L₁.length)
    (hidx : ∀ x ∈ N5, x = (L₁[(idx x).val]).fst ∨ x = (L₁[(idx x).val]).snd) :
    (∃ (a₁ a₂ a₃ a₄ a₅ : V) (i₁ i₂ i₃ i₄ : Fin L₁.length),
      ([a₁, a₂, a₃, a₄, a₅] : List V).Nodup ∧
      N5 = {a₁, a₂, a₃, a₄, a₅} ∧
      ([i₁, i₂, i₃, i₄] : List (Fin L₁.length)).Nodup ∧
      (a₁ = (L₁[i₁.val]).fst ∨ a₁ = (L₁[i₁.val]).snd) ∧
      (a₂ = (L₁[i₂.val]).fst ∨ a₂ = (L₁[i₂.val]).snd) ∧
      (a₃ = (L₁[i₃.val]).fst ∨ a₃ = (L₁[i₃.val]).snd) ∧
      (a₄ = (L₁[i₄.val]).fst ∨ a₄ = (L₁[i₄.val]).snd)) ∨
    (∃ (x₁ x₂ x₃ x₄ x₅ : V) (i₁ i₂ i₃ : Fin L₁.length),
      ([x₁, x₂, x₃, x₄, x₅] : List V).Nodup ∧
      N5 = {x₁, x₂, x₃, x₄, x₅} ∧
      xstar ∈ ({x₂, x₄, x₅} : Finset V) ∧
      i₁ ≠ i₂ ∧ i₁ ≠ i₃ ∧ i₂ ≠ i₃ ∧
      (x₂ = (L₁[i₁.val]).fst ∨ x₂ = (L₁[i₁.val]).snd) ∧
      (x₄ = (L₁[i₂.val]).fst ∨ x₄ = (L₁[i₂.val]).snd) ∧
      (x₅ = (L₁[i₃.val]).fst ∨ x₅ = (L₁[i₃.val]).snd)) := by
  let I : Finset (Fin L₁.length) := N5.image idx
  have hfib_le2 : ∀ i ∈ I, (N5.filter (fun x => idx x = i)).card ≤ 2 := by
    intro i _
    have hsub : N5.filter (fun x => idx x = i) ⊆ {(L₁[i.val]).fst, (L₁[i.val]).snd} := by
      intro x hx; simp only [Finset.mem_filter] at hx
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rw [← hx.2]; exact hidx x hx.1
    exact le_trans (Finset.card_le_card hsub) (le_trans (Finset.card_insert_le _ _) (by simp))
  have hsum5 : ∑ i ∈ I, (N5.filter (fun x => idx x = i)).card = 5 := by
    rw [← Finset.card_eq_sum_card_fiberwise (f := idx) (t := I) (fun x hx => Finset.mem_image_of_mem idx hx), hN5]
  have hI_ge3 : 3 ≤ I.card := by
    have hle : ∑ i ∈ I, (N5.filter (fun x => idx x = i)).card ≤ ∑ _i ∈ I, 2 :=
      Finset.sum_le_sum hfib_le2
    simp only [Finset.sum_const, smul_eq_mul] at hle
    omega
  by_cases hI4 : 4 ≤ I.card
  · left
    obtain ⟨J, hJ_sub, hJ_card⟩ := Finset.exists_subset_card_eq hI4
    -- Extract 4 distinct elements of `J`!
    obtain ⟨i₁, hi₁J⟩ := Finset.card_pos.mp (show 0 < J.card by omega)
    have hJ1 : (J.erase i₁).card = 3 := by have := Finset.card_erase_add_one hi₁J; omega
    obtain ⟨i₂, i₃, i₄, h23, h24, h34, hJ1_eq⟩ := Finset.card_eq_three.mp hJ1
    have hi₂_er : i₂ ∈ J.erase i₁ := by rw [hJ1_eq]; simp
    have hi₃_er : i₃ ∈ J.erase i₁ := by rw [hJ1_eq]; simp
    have hi₄_er : i₄ ∈ J.erase i₁ := by rw [hJ1_eq]; simp
    have h12 : i₁ ≠ i₂ := (Finset.mem_erase.mp hi₂_er).1.symm
    have h13 : i₁ ≠ i₃ := (Finset.mem_erase.mp hi₃_er).1.symm
    have h14 : i₁ ≠ i₄ := (Finset.mem_erase.mp hi₄_er).1.symm
    have hi₁I : i₁ ∈ I := hJ_sub hi₁J
    have hi₂I : i₂ ∈ I := hJ_sub (Finset.mem_erase.mp hi₂_er).2
    have hi₃I : i₃ ∈ I := hJ_sub (Finset.mem_erase.mp hi₃_er).2
    have hi₄I : i₄ ∈ I := hJ_sub (Finset.mem_erase.mp hi₄_er).2
    rcases Finset.mem_image.mp hi₁I with ⟨a₁, ha₁N, ha₁i⟩
    rcases Finset.mem_image.mp hi₂I with ⟨a₂, ha₂N, ha₂i⟩
    rcases Finset.mem_image.mp hi₃I with ⟨a₃, ha₃N, ha₃i⟩
    rcases Finset.mem_image.mp hi₄I with ⟨a₄, ha₄N, ha₄i⟩
    have ha12 : a₁ ≠ a₂ := fun h => h12 (ha₁i.symm.trans (congrArg idx h |>.trans ha₂i))
    have ha13 : a₁ ≠ a₃ := fun h => h13 (ha₁i.symm.trans (congrArg idx h |>.trans ha₃i))
    have ha14 : a₁ ≠ a₄ := fun h => h14 (ha₁i.symm.trans (congrArg idx h |>.trans ha₄i))
    have ha23 : a₂ ≠ a₃ := fun h => h23 (ha₂i.symm.trans (congrArg idx h |>.trans ha₃i))
    have ha24 : a₂ ≠ a₄ := fun h => h24 (ha₂i.symm.trans (congrArg idx h |>.trans ha₄i))
    have ha34 : a₃ ≠ a₄ := fun h => h34 (ha₃i.symm.trans (congrArg idx h |>.trans ha₄i))
    have h4sub : ({a₁, a₂, a₃, a₄} : Finset V) ⊆ N5 := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> assumption
    have h4card : ({a₁, a₂, a₃, a₄} : Finset V).card = 4 := by
      simp [Finset.card_insert_of_notMem, ha12, ha13, ha14, ha23, ha24, ha34]
    have hrem1 : (N5 \ {a₁, a₂, a₃, a₄}).card = 1 := by
      have := Finset.card_sdiff_add_card_eq_card h4sub; omega
    obtain ⟨a₅, ha₅_eq⟩ := Finset.card_eq_one.mp hrem1
    have ha₅_mem : a₅ ∈ N5 \ {a₁, a₂, a₃, a₄} := by rw [ha₅_eq]; simp
    have ha₅N : a₅ ∈ N5 := (Finset.mem_sdiff.mp ha₅_mem).1
    have ha₅_not : a₅ ∉ ({a₁, a₂, a₃, a₄} : Finset V) := (Finset.mem_sdiff.mp ha₅_mem).2
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ha₅_not
    refine ⟨a₁, a₂, a₃, a₄, a₅, i₁, i₂, i₃, i₄, ?_, ?_, ?_,
      ha₁i ▸ hidx a₁ ha₁N, ha₂i ▸ hidx a₂ ha₂N, ha₃i ▸ hidx a₃ ha₃N, ha₄i ▸ hidx a₄ ha₄N⟩
    · simp [ha12, ha13, ha14, ha23, ha24, ha34, Ne.symm ha₅_not.1, Ne.symm ha₅_not.2.1,
        Ne.symm ha₅_not.2.2.1, Ne.symm ha₅_not.2.2.2]
    · ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hx
        by_cases h4 : x ∈ ({a₁, a₂, a₃, a₄} : Finset V)
        · simp only [Finset.mem_insert, Finset.mem_singleton] at h4
          rcases h4 with rfl | rfl | rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr (Or.inl rfl))
          · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
        · have hx5 : x ∈ N5 \ {a₁, a₂, a₃, a₄} := Finset.mem_sdiff.mpr ⟨hx, h4⟩
          rw [ha₅_eq, Finset.mem_singleton] at hx5
          exact Or.inr (Or.inr (Or.inr (Or.inr hx5)))
      · rintro (rfl | rfl | rfl | rfl | rfl) <;> assumption
    · simp [h12, h13, h14, h23, h24, h34]
  · right
    have hI3 : I.card = 3 := by omega
    obtain ⟨j₁, j₂, j₃, hj12, hj13, hj23, hI_eq⟩ := Finset.card_eq_three.mp hI3
    have hj₁I : j₁ ∈ I := by rw [hI_eq]; simp
    have hj₂I : j₂ ∈ I := by rw [hI_eq]; simp
    have hj₃I : j₃ ∈ I := by rw [hI_eq]; simp
    let F := fun j : Fin L₁.length => N5.filter (fun x => idx x = j)
    have hsum_3 : (F j₁).card + (F j₂).card + (F j₃).card = 5 := by
      rw [hI_eq, Finset.sum_insert (by simp [hj12, hj13]), Finset.sum_insert (by simp [hj23]),
        Finset.sum_singleton] at hsum5
      change (F j₁).card + ((F j₂).card + (F j₃).card) = 5 at hsum5
      omega
    have hf1 : (F j₁).card ≤ 2 := hfib_le2 j₁ hj₁I
    have hf2 : (F j₂).card ≤ 2 := hfib_le2 j₂ hj₂I
    have hf3 : (F j₃).card ≤ 2 := hfib_le2 j₃ hj₃I
    -- Reorder `(j₁, j₂, j₃)` so `(F i₁).card = 2, (F i₂).card = 2, (F i₃).card = 1`!
    have hex_ord : ∃ i₁ i₂ i₃ : Fin L₁.length,
        i₁ ≠ i₂ ∧ i₁ ≠ i₃ ∧ i₂ ≠ i₃ ∧ I = {i₁, i₂, i₃} ∧
        (F i₁).card = 2 ∧ (F i₂).card = 2 ∧ (F i₃).card = 1 := by
      by_cases h3 : (F j₃).card = 1
      · exact ⟨j₁, j₂, j₃, hj12, hj13, hj23, hI_eq, by omega, by omega, h3⟩
      · by_cases h2 : (F j₂).card = 1
        · refine ⟨j₁, j₃, j₂, hj13, hj12, hj23.symm, ?_, by omega, by omega, h2⟩
          rw [hI_eq]; ext z; simp only [Finset.mem_insert, Finset.mem_singleton]
          exact ⟨fun h => by rcases h with h | h | h <;> simp [h], fun h => by rcases h with h | h | h <;> simp [h]⟩
        · refine ⟨j₂, j₃, j₁, hj23, hj12.symm, hj13.symm, ?_, by omega, by omega, by omega⟩
          rw [hI_eq]; ext z; simp only [Finset.mem_insert, Finset.mem_singleton]
          exact ⟨fun h => by rcases h with h | h | h <;> simp [h], fun h => by rcases h with h | h | h <;> simp [h]⟩
    obtain ⟨i₁, i₂, i₃, hi12, hi13, hi23, hI3_eq, hc1, hc2, hc3⟩ := hex_ord
    obtain ⟨p₁, q₁, hpq1, hF1_eq⟩ := Finset.card_eq_two.mp hc1
    obtain ⟨p₂, q₂, hpq2, hF2_eq⟩ := Finset.card_eq_two.mp hc2
    obtain ⟨x₅, hF3_eq⟩ := Finset.card_eq_one.mp hc3
    have hmem_F : ∀ {j : Fin L₁.length} {z : V}, z ∈ F j → z ∈ N5 ∧ idx z = j := fun hz =>
      Finset.mem_filter.mp hz
    have hp1 := hmem_F (show p₁ ∈ F i₁ by rw [hF1_eq]; simp)
    have hq1 := hmem_F (show q₁ ∈ F i₁ by rw [hF1_eq]; simp)
    have hp2 := hmem_F (show p₂ ∈ F i₂ by rw [hF2_eq]; simp)
    have hq2 := hmem_F (show q₂ ∈ F i₂ by rw [hF2_eq]; simp)
    have hx5 := hmem_F (show x₅ ∈ F i₃ by rw [hF3_eq]; simp)
    have hN5_5 : ∀ z : V, z ∈ N5 ↔ z = p₁ ∨ z = q₁ ∨ z = p₂ ∨ z = q₂ ∨ z = x₅ := by
      intro z; constructor
      · intro hz
        have hiz : idx z ∈ ({i₁, i₂, i₃} : Finset (Fin L₁.length)) := by
          rw [← hI3_eq]; exact Finset.mem_image_of_mem idx hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hiz
        rcases hiz with h1 | h2 | h3
        · have : z ∈ F i₁ := Finset.mem_filter.mpr ⟨hz, h1⟩
          rw [hF1_eq, Finset.mem_insert, Finset.mem_singleton] at this
          rcases this with rfl | rfl; exact Or.inl rfl; exact Or.inr (Or.inl rfl)
        · have : z ∈ F i₂ := Finset.mem_filter.mpr ⟨hz, h2⟩
          rw [hF2_eq, Finset.mem_insert, Finset.mem_singleton] at this
          rcases this with rfl | rfl; exact Or.inr (Or.inr (Or.inl rfl)); exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
        · have : z ∈ F i₃ := Finset.mem_filter.mpr ⟨hz, h3⟩
          rw [hF3_eq, Finset.mem_singleton] at this
          exact Or.inr (Or.inr (Or.inr (Or.inr this)))
      · rintro (rfl | rfl | rfl | rfl | rfl)
        · exact hp1.1
        · exact hq1.1
        · exact hp2.1
        · exact hq2.1
        · exact hx5.1
    -- Pick orientation `(x₁, x₂)` of `{p₁, q₁}` and `(x₃, x₄)` of `{p₂, q₂}` so `xstar ∈ {x₂, x₄, x₅}`!
    let x₁ := if xstar = p₁ then q₁ else p₁
    let x₂ := if xstar = p₁ then p₁ else q₁
    let x₃ := if xstar = p₂ then q₂ else p₂
    let x₄ := if xstar = p₂ then p₂ else q₂
    have hx12 : x₁ ≠ x₂ := by dsimp only [x₁, x₂]; split_ifs <;> [exact hpq1.symm; exact hpq1]
    have hx34 : x₃ ≠ x₄ := by dsimp only [x₃, x₄]; split_ifs <;> [exact hpq2.symm; exact hpq2]
    have hx1_f : x₁ ∈ N5 ∧ idx x₁ = i₁ := by dsimp only [x₁]; split_ifs <;> assumption
    have hx2_f : x₂ ∈ N5 ∧ idx x₂ = i₁ := by dsimp only [x₂]; split_ifs <;> assumption
    have hx3_f : x₃ ∈ N5 ∧ idx x₃ = i₂ := by dsimp only [x₃]; split_ifs <;> assumption
    have hx4_f : x₄ ∈ N5 ∧ idx x₄ = i₂ := by dsimp only [x₄]; split_ifs <;> assumption
    have hne_cross : ∀ {u v : V} {a b : Fin L₁.length}, idx u = a → idx v = b → a ≠ b → u ≠ v :=
      fun hu hv hab hEq => hab (hu.symm.trans (congrArg idx hEq |>.trans hv))
    refine ⟨x₁, x₂, x₃, x₄, x₅, i₁, i₂, i₃, ?_, ?_, ?_, hi12, hi13, hi23,
      hx2_f.2 ▸ hidx x₂ hx2_f.1, hx4_f.2 ▸ hidx x₄ hx4_f.1, hx5.2 ▸ hidx x₅ hx5.1⟩
    · simp [hx12, hx34,
        hne_cross hx1_f.2 hx3_f.2 hi12, hne_cross hx1_f.2 hx4_f.2 hi12, hne_cross hx1_f.2 hx5.2 hi13,
        hne_cross hx2_f.2 hx3_f.2 hi12, hne_cross hx2_f.2 hx4_f.2 hi12, hne_cross hx2_f.2 hx5.2 hi13,
        hne_cross hx3_f.2 hx5.2 hi23, hne_cross hx4_f.2 hx5.2 hi23]
    · ext z; rw [hN5_5 z]; simp only [Finset.mem_insert, Finset.mem_singleton]
      have h12 : (z = p₁ ∨ z = q₁) ↔ (z = x₁ ∨ z = x₂) := by
        dsimp only [x₁, x₂]; by_cases h : xstar = p₁ <;> simp [h, or_comm]
      have h34 : (z = p₂ ∨ z = q₂) ↔ (z = x₃ ∨ z = x₄) := by
        dsimp only [x₃, x₄]; by_cases h : xstar = p₂ <;> simp [h, or_comm]
      rw [← or_assoc, ← or_assoc (a := z = x₁), h12]
      refine or_congr_right ?_
      rw [← or_assoc, ← or_assoc (a := z = x₃), h34]
    · have hxm := (hN5_5 xstar).mp hxstar
      simp only [Finset.mem_insert, Finset.mem_singleton]
      dsimp only [x₂, x₄]
      rcases hxm with rfl | rfl | rfl | rfl | rfl
      · left; simp
      · left; simp [hpq1.symm]
      · right; left; simp
      · right; left; simp [hpq2.symm]
      · right; right; rfl

/-- **Unconditional Closer 3 (`erdos_583_of_K6Even_deg6_nonuniv`):**
For ANY `K₆` graph `G` (ALL `n`, ALL `Δ`) having a degree-6 vertex `u ∈ V_E` whose unique odd
neighbor `w ∈ V_O` is NOT adjacent to some `xstar ∈ V_E \ {u}`, `G` satisfies Gallai's conjecture! -/
theorem erdos_583_of_K6Even_deg6_nonuniv {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hK6 : IsK6Even G)
    {u w xstar : V}
    (hu : u ∈ C1OrderedEvenMatching.evenVerts G)
    (hdeg6 : G.degree u = 6)
    (huw : G.Adj u w) (hw_notE : w ∉ C1OrderedEvenMatching.evenVerts G)
    (hxstar : xstar ∈ C1OrderedEvenMatching.evenVerts G)
    (hxstar_ne : xstar ≠ u) (hnadj_wx : ¬G.Adj w xstar) :
    ∃ D : Finset G.Subgraph,
      (∀ H ∈ D, Erdos583.IsPathSubgraph H) ∧
      IsDecomposition G D ∧
      D.card ≤ ⌈(Fintype.card V : ℚ) / 2⌉₊ := by
  let S := C1OrderedEvenMatching.evenVerts G
  have hS_card : S.card = 6 := hK6.1
  have heven : Even (Fintype.card V) := even_card_of_g6 G hS_card
  let N5 : Finset V := S.erase u
  have hN5_card : N5.card = 5 := by
    have h1 := Finset.card_erase_add_one (s := S) hu
    dsimp only [N5]; omega
  have hN5_adj : ∀ x ∈ N5, G.Adj u x := fun x hx =>
    hK6.2 u hu x (Finset.mem_erase.mp hx).2 (Finset.mem_erase.mp hx).1.symm
  have hw_notN5 : w ∉ N5 := fun h => hw_notE (Finset.mem_erase.mp h).2
  have hnb_u : G.neighborFinset u = insert w N5 := by
    refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
    · intro x hx; rw [Finset.mem_insert] at hx
      rcases hx with hxw | hx5
      · rw [hxw]; exact (mem_neighborFinset G u w).mpr huw
      · exact (mem_neighborFinset G u x).mpr (hN5_adj x hx5)
    · rw [G.card_neighborFinset_eq_degree, hdeg6, Finset.card_insert_of_notMem hw_notN5, hN5_card]
  have hu_adj_iff : ∀ x : V, G.Adj u x ↔ x = w ∨ x ∈ N5 := fun x => by
    rw [← mem_neighborFinset, hnb_u, Finset.mem_insert]
  let T : Set V := {u}ᶜ
  let H : SimpleGraph T := G.induce T
  obtain ⟨hcard_T, hdeg_H⟩ := induce_compl_singleton_props G u
  have hH_ev_sub : ∀ x : T, Even (H.degree x) → x.1 = w := by
    intro x hx_ev
    have hd : H.degree x + (if G.Adj u x.1 then 1 else 0) = G.degree x.1 := hdeg_H x
    by_cases hx5 : x.1 ∈ N5
    · exfalso
      rw [if_pos (hN5_adj x.1 hx5)] at hd
      have hx_ev_G : Even (G.degree x.1) := (Finset.mem_filter.mp (Finset.mem_erase.mp hx5).2).2
      rcases hx_ev with ⟨a, ha⟩; rcases hx_ev_G with ⟨b, hb⟩; omega
    · by_cases hxw : x.1 = w
      · exact hxw
      · exfalso
        have hnot_ux : ¬G.Adj u x.1 := by rw [hu_adj_iff]; push Not; exact ⟨hxw, hx5⟩
        rw [if_neg hnot_ux, add_zero] at hd
        have hxS : x.1 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd ▸ hx_ev⟩
        exact hx5 (Finset.mem_erase.mpr ⟨x.2, hxS⟩)
  have hH_forest : IsEvenForest H := by
    intro x c hc
    have hlen : 3 ≤ c.length := hc.three_le_length
    cases hc_eq : c with
    | nil => rw [hc_eq] at hlen; simp at hlen
    | @cons _ y _ hxy p =>
      exact hxy.1.ne (Subtype.ext ((hH_ev_sub x hxy.2.1).trans (hH_ev_sub y hxy.2.2).symm))
  obtain ⟨L₀, hcl₀, hlen₀⟩ := pyber_1996_clean H hH_forest
  obtain ⟨L₁, hL₁_len, hL₁_disj, hL₁_edge, hL₁_nou, hL₁_ec, hL₁_ecu⟩ :=
    lift_from_erase_vertex G u L₀ hcl₀.1
  have hL₁_len_le : L₁.length ≤ Fintype.card V / 2 - 1 := by
    rw [hL₁_len]; rw [hcard_T] at hlen₀
    have hV6 : 6 ≤ Fintype.card V := by have := Finset.card_le_univ S; omega
    rcases heven with ⟨r, hr⟩; omega
  have hL₁_ec_other : ∀ v : V, v ≠ u → v ≠ w → endCount L₁ v = 1 := by
    intro v hvu hvw
    rw [hL₁_ec ⟨v, hvu⟩]
    refine hcl₀.2.1 ⟨v, hvu⟩ ?_
    rw [← Nat.not_even_iff_odd]; intro hev; exact hvw (hH_ev_sub ⟨v, hvu⟩ hev)
  have hN5_ec1 : ∀ x ∈ N5, 1 ≤ endCount L₁ x := fun x hx => by
    have hxu : x ≠ u := (Finset.mem_erase.mp hx).1
    have hxw : x ≠ w := fun h => hw_notN5 (h ▸ hx)
    rw [hL₁_ec_other x hxu hxw]
  have hxstar5 : xstar ∈ N5 := Finset.mem_erase.mpr ⟨hxstar_ne, hxstar⟩
  let idx : V → Fin L₁.length := fun x =>
    if hx : x ∈ N5 then (exists_end_idx L₁ x (hN5_ec1 x hx)).choose
    else (exists_end_idx L₁ xstar (hN5_ec1 xstar hxstar5)).choose
  have hidx_all : ∀ x ∈ N5, x = (L₁[(idx x).val]).fst ∨ x = (L₁[(idx x).val]).snd := by
    intro x hx
    have hEq : idx x = (exists_end_idx L₁ x (hN5_ec1 x hx)).choose := dif_pos hx
    simpa only [hEq] using (exists_end_idx L₁ x (hN5_ec1 x hx)).choose_spec
  have hnot_L₁ : ∀ z : V, s(z, u) ∉ edgeUnion L₁ := fun z hm => by
    rw [hL₁_edge] at hm; exact hm.2 (by simp)
  rcases split_five_endpoints_4_or_221 L₁ N5 hN5_card hxstar5 idx (fun x hx => hidx_all x hx) with
    ⟨a₁, a₂, a₃, a₄, a₅, i₁, i₂, i₃, i₄, hnd_a, hN5_eq, hnd_i, he1, he2, he3, he4⟩ |
    ⟨x₁, x₂, x₃, x₄, x₅, i₁, i₂, i₃, hnd_x, hN5_eq, hxstar_3, hi12, hi13, hi23, he2, he4, he5⟩
  · -- Case 1: 4 distinct paths end at `a₁, a₂, a₃, a₄` -> extend all 4 by `u`, add 2-edge path `a₅ - u - w`!
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil,
      not_false_eq_true, and_true] at hnd_a hnd_i
    have ha1_adj : G.Adj a₁ u := (hN5_adj a₁ (by rw [hN5_eq]; simp)).symm
    have ha2_adj : G.Adj a₂ u := (hN5_adj a₂ (by rw [hN5_eq]; simp)).symm
    have ha3_adj : G.Adj a₃ u := (hN5_adj a₃ (by rw [hN5_eq]; simp)).symm
    have ha4_adj : G.Adj a₄ u := (hN5_adj a₄ (by rw [hN5_eq]; simp)).symm
    have ha5_adj : G.Adj a₅ u := (hN5_adj a₅ (by rw [hN5_eq]; simp)).symm
    have hw_ne_a : ∀ z ∈ N5, w ≠ z := fun z hz h => hw_notN5 (h ▸ hz)
    have hw1 : w ≠ a₁ := hw_ne_a a₁ (by rw [hN5_eq]; simp)
    have hw2 : w ≠ a₂ := hw_ne_a a₂ (by rw [hN5_eq]; simp)
    have hw3 : w ≠ a₃ := hw_ne_a a₃ (by rw [hN5_eq]; simp)
    have hw4 : w ≠ a₄ := hw_ne_a a₄ (by rw [hN5_eq]; simp)
    have ha5_ne_w : a₅ ≠ w := (hw_ne_a a₅ (by rw [hN5_eq]; simp)).symm
    have h12v : i₁.val ≠ i₂.val := Fin.val_ne_of_ne hnd_i.1.1
    have h13v : i₁.val ≠ i₃.val := Fin.val_ne_of_ne hnd_i.1.2.1
    have h14v : i₁.val ≠ i₄.val := Fin.val_ne_of_ne hnd_i.1.2.2
    have h23v : i₂.val ≠ i₃.val := Fin.val_ne_of_ne hnd_i.2.1.1
    have h24v : i₂.val ≠ i₄.val := Fin.val_ne_of_ne hnd_i.2.1.2
    have h34v : i₃.val ≠ i₄.val := Fin.val_ne_of_ne hnd_i.2.2
    obtain ⟨L_s1, hlen1, hdisj1, hedge1, hget1, _⟩ :=
      set_extendFresh_props L₁ hL₁_disj i₁ he1 ha1_adj (hL₁_nou _ (List.getElem_mem i₁.isLt)) (hnot_L₁ a₁)
    have hi2_lt1 : i₂.val < L_s1.length := by omega
    have hg12 : L_s1[i₂.val]'hi2_lt1 = L₁[i₂.val] := hget1 i₂.val i₂.isLt hi2_lt1 h12v.symm
    have hnot2 : s(a₂, u) ∉ edgeUnion L_s1 := by
      rw [hedge1, Set.mem_insert_iff]; push Not
      exact ⟨sym2_pair_ne_of_ne (Ne.symm hnd_a.1.1) ha2_adj.ne, hnot_L₁ a₂⟩
    obtain ⟨L_s2, hlen2, hdisj2, hedge2, hget2, _⟩ :=
      set_extendFresh_props L_s1 hdisj1 ⟨i₂.val, hi2_lt1⟩ (by rwa [hg12]) ha2_adj
        (by rw [hg12]; exact hL₁_nou _ (List.getElem_mem i₂.isLt)) hnot2
    have hi3_lt2 : i₃.val < L_s2.length := by omega
    have hg23 : L_s2[i₃.val]'hi3_lt2 = L₁[i₃.val] :=
      (hget2 i₃.val (by omega) hi3_lt2 h23v.symm).trans (hget1 i₃.val i₃.isLt (by omega) h13v.symm)
    have hnot3 : s(a₃, u) ∉ edgeUnion L_s2 := by
      rw [hedge2, hedge1]; simp only [Set.mem_insert_iff, not_or]
      exact ⟨sym2_pair_ne_of_ne (Ne.symm hnd_a.2.1.1) ha3_adj.ne,
        sym2_pair_ne_of_ne (Ne.symm hnd_a.1.2.1) ha3_adj.ne, hnot_L₁ a₃⟩
    obtain ⟨L_s3, hlen3, hdisj3, hedge3, hget3, _⟩ :=
      set_extendFresh_props L_s2 hdisj2 ⟨i₃.val, hi3_lt2⟩ (by rwa [hg23]) ha3_adj
        (by rw [hg23]; exact hL₁_nou _ (List.getElem_mem i₃.isLt)) hnot3
    have hi4_lt3 : i₄.val < L_s3.length := by omega
    have hg34 : L_s3[i₄.val]'hi4_lt3 = L₁[i₄.val] :=
      (hget3 i₄.val (by omega) hi4_lt3 h34v.symm).trans
        ((hget2 i₄.val (by omega) (by omega) h24v.symm).trans (hget1 i₄.val i₄.isLt (by omega) h14v.symm))
    have hnot4 : s(a₄, u) ∉ edgeUnion L_s3 := by
      rw [hedge3, hedge2, hedge1]; simp only [Set.mem_insert_iff, not_or]
      exact ⟨sym2_pair_ne_of_ne (Ne.symm hnd_a.2.2.1.1) ha4_adj.ne,
        sym2_pair_ne_of_ne (Ne.symm hnd_a.2.1.2.1) ha4_adj.ne,
        sym2_pair_ne_of_ne (Ne.symm hnd_a.1.2.2.1) ha4_adj.ne, hnot_L₁ a₄⟩
    obtain ⟨L_s4, hlen4, hdisj4, hedge4, _, _⟩ :=
      set_extendFresh_props L_s3 hdisj3 ⟨i₄.val, hi4_lt3⟩ (by rwa [hg34]) ha4_adj
        (by rw [hg34]; exact hL₁_nou _ (List.getElem_mem i₄.isLt)) hnot4
    have hnot5 : s(a₅, u) ∉ edgeUnion L_s4 := by
      rw [hedge4, hedge3, hedge2, hedge1]; simp only [Set.mem_insert_iff, not_or]
      exact ⟨sym2_pair_ne_of_ne (Ne.symm hnd_a.2.2.2) ha5_adj.ne,
        sym2_pair_ne_of_ne (Ne.symm hnd_a.2.2.1.2) ha5_adj.ne,
        sym2_pair_ne_of_ne (Ne.symm hnd_a.2.1.2.2) ha5_adj.ne,
        sym2_pair_ne_of_ne (Ne.symm hnd_a.1.2.2.2) ha5_adj.ne, hnot_L₁ a₅⟩
    have hnotw : s(w, u) ∉ edgeUnion L_s4 := by
      rw [hedge4, hedge3, hedge2, hedge1]; simp only [Set.mem_insert_iff, not_or]
      exact ⟨sym2_pair_ne_of_ne hw4 huw.ne.symm, sym2_pair_ne_of_ne hw3 huw.ne.symm,
        sym2_pair_ne_of_ne hw2 huw.ne.symm, sym2_pair_ne_of_ne hw1 huw.ne.symm, hnot_L₁ w⟩
    obtain ⟨L₂, hL₂_len, hL₂_disj, hL₂_u, _⟩ :=
      cons_twoEdge_props L_s4 hdisj4 ha5_ne_w ha5_adj huw.symm hnot5 hnotw
    have hL₂_edge : edgeUnion L₂ = G.edgeSet := by
      rw [hL₂_u, hedge4, hedge3, hedge2, hedge1, hL₁_edge]
      ext e
      simp only [Set.mem_insert_iff, Set.mem_ofPred_eq]
      constructor
      · rintro (rfl | rfl | rfl | rfl | rfl | rfl | ⟨he, _⟩)
        · exact ha5_adj
        · exact huw.symm
        · exact ha4_adj
        · exact ha3_adj
        · exact ha2_adj
        · exact ha1_adj
        · exact he
      · intro he
        by_cases hu_in : u ∈ e
        · induction e using Sym2.ind with
          | _ p q =>
            simp only [Sym2.mem_iff] at hu_in
            have hex : ∃ z, (z = w ∨ z ∈ N5) ∧ s(p, q) = s(z, u) := by
              rcases hu_in with rfl | rfl
              · exact ⟨q, (hu_adj_iff q).mp he, Sym2.eq_swap⟩
              · exact ⟨p, (hu_adj_iff p).mp he.symm, rfl⟩
            rcases hex with ⟨z, rfl | hz5, hEq⟩
            · exact Or.inr (Or.inl hEq)
            · rw [hN5_eq] at hz5; simp only [Finset.mem_insert, Finset.mem_singleton] at hz5
              rcases hz5 with rfl | rfl | rfl | rfl | rfl
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hEq)))))
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hEq))))
              · exact Or.inr (Or.inr (Or.inr (Or.inl hEq)))
              · exact Or.inr (Or.inr (Or.inl hEq))
              · exact Or.inl hEq
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨he, hu_in⟩)))))
    have hdec₂ : IsPathListDecomp G L₂ := ⟨hL₂_disj, hL₂_edge⟩
    obtain ⟨D, hP, hDec, hcard⟩ := hdec₂.toFinset_decomp
    refine ⟨D, hP, hDec, ?_⟩
    rw [ceil_div_two_eq]
    rcases heven with ⟨r, hr⟩
    omega
  · -- Case 2: `{x₁, x₂}, {x₃, x₄}, {x₅}` across 3 distinct paths `i₁, i₂, i₃` with `xstar ∈ {x₂, x₄, x₅}`!
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil,
      not_false_eq_true, and_true] at hnd_x
    have hx1_adj : G.Adj x₁ u := (hN5_adj x₁ (by rw [hN5_eq]; simp)).symm
    have hx2_adj : G.Adj x₂ u := (hN5_adj x₂ (by rw [hN5_eq]; simp)).symm
    have hx3_adj : G.Adj x₃ u := (hN5_adj x₃ (by rw [hN5_eq]; simp)).symm
    have hx4_adj : G.Adj x₄ u := (hN5_adj x₄ (by rw [hN5_eq]; simp)).symm
    have hx5_adj : G.Adj x₅ u := (hN5_adj x₅ (by rw [hN5_eq]; simp)).symm
    have hw_ne_x : ∀ z ∈ N5, z ≠ w := fun z hz h => hw_notN5 (h ▸ hz)
    have hx1w : x₁ ≠ w := hw_ne_x x₁ (by rw [hN5_eq]; simp)
    have hx2w : x₂ ≠ w := hw_ne_x x₂ (by rw [hN5_eq]; simp)
    have hx3w : x₃ ≠ w := hw_ne_x x₃ (by rw [hN5_eq]; simp)
    have hx4w : x₄ ≠ w := hw_ne_x x₄ (by rw [hN5_eq]; simp)
    have hx5w : x₅ ≠ w := hw_ne_x x₅ (by rw [hN5_eq]; simp)
    have h12v : i₁.val ≠ i₂.val := Fin.val_ne_of_ne hi12
    have h13v : i₁.val ≠ i₃.val := Fin.val_ne_of_ne hi13
    have h23v : i₂.val ≠ i₃.val := Fin.val_ne_of_ne hi23
    obtain ⟨L_s1, hlen1, hdisj1, hedge1, hget1, hec1⟩ :=
      set_extendFresh_props L₁ hL₁_disj i₁ he2 hx2_adj (hL₁_nou _ (List.getElem_mem i₁.isLt)) (hnot_L₁ x₂)
    have hi2_lt1 : i₂.val < L_s1.length := by omega
    have hg12 : L_s1[i₂.val]'hi2_lt1 = L₁[i₂.val] := hget1 i₂.val i₂.isLt hi2_lt1 h12v.symm
    have hnot4 : s(x₄, u) ∉ edgeUnion L_s1 := by
      rw [hedge1, Set.mem_insert_iff]; push Not
      exact ⟨sym2_pair_ne_of_ne (Ne.symm hnd_x.2.1.2.1) hx4_adj.ne, hnot_L₁ x₄⟩
    obtain ⟨L_s2, hlen2, hdisj2, hedge2, hget2, hec2⟩ :=
      set_extendFresh_props L_s1 hdisj1 ⟨i₂.val, hi2_lt1⟩ (by rwa [hg12]) hx4_adj
        (by rw [hg12]; exact hL₁_nou _ (List.getElem_mem i₂.isLt)) hnot4
    have hi3_lt2 : i₃.val < L_s2.length := by omega
    have hg23 : L_s2[i₃.val]'hi3_lt2 = L₁[i₃.val] :=
      (hget2 i₃.val (by omega) hi3_lt2 h23v.symm).trans (hget1 i₃.val i₃.isLt (by omega) h13v.symm)
    have hnot5 : s(x₅, u) ∉ edgeUnion L_s2 := by
      rw [hedge2, hedge1]; simp only [Set.mem_insert_iff, not_or]
      exact ⟨sym2_pair_ne_of_ne (Ne.symm hnd_x.2.2.2) hx5_adj.ne,
        sym2_pair_ne_of_ne (Ne.symm hnd_x.2.1.2.2) hx5_adj.ne, hnot_L₁ x₅⟩
    obtain ⟨L_s3, hlen3, hdisj3, hedge3, _, hec3⟩ :=
      set_extendFresh_props L_s2 hdisj2 ⟨i₃.val, hi3_lt2⟩ (by rwa [hg23]) hx5_adj
        (by rw [hg23]; exact hL₁_nou _ (List.getElem_mem i₃.isLt)) hnot5
    have hnot1 : s(x₁, u) ∉ edgeUnion L_s3 := by
      rw [hedge3, hedge2, hedge1]; simp only [Set.mem_insert_iff, not_or]
      exact ⟨sym2_pair_ne_of_ne hnd_x.1.2.2.2 hx1_adj.ne,
        sym2_pair_ne_of_ne hnd_x.1.2.2.1 hx1_adj.ne,
        sym2_pair_ne_of_ne hnd_x.1.1 hx1_adj.ne, hnot_L₁ x₁⟩
    have hnot3 : s(x₃, u) ∉ edgeUnion L_s3 := by
      rw [hedge3, hedge2, hedge1]; simp only [Set.mem_insert_iff, not_or]
      exact ⟨sym2_pair_ne_of_ne hnd_x.2.2.1.2 hx3_adj.ne,
        sym2_pair_ne_of_ne hnd_x.2.2.1.1 hx3_adj.ne,
        sym2_pair_ne_of_ne (Ne.symm hnd_x.2.1.1) hx3_adj.ne, hnot_L₁ x₃⟩
    obtain ⟨L₂, hL₂_len, hL₂_disj, hL₂_u, hec4⟩ :=
      cons_twoEdge_props L_s3 hdisj3 hnd_x.1.2.1 hx1_adj hx3_adj hnot1 hnot3
    have hL₂_edge : edgeUnion L₂ = G.edgeSet \ {s(w, u)} := by
      rw [hL₂_u, hedge3, hedge2, hedge1, hL₁_edge]
      ext e
      simp only [Set.mem_insert_iff, Set.mem_ofPred_eq, Set.mem_sdiff, Set.mem_singleton_iff]
      constructor
      · rintro (rfl | rfl | rfl | rfl | rfl | ⟨he, hnou⟩)
        · exact ⟨hx1_adj, sym2_pair_ne_of_ne hx1w hx1_adj.ne⟩
        · exact ⟨hx3_adj, sym2_pair_ne_of_ne hx3w hx3_adj.ne⟩
        · exact ⟨hx5_adj, sym2_pair_ne_of_ne hx5w hx5_adj.ne⟩
        · exact ⟨hx4_adj, sym2_pair_ne_of_ne hx4w hx4_adj.ne⟩
        · exact ⟨hx2_adj, sym2_pair_ne_of_ne hx2w hx2_adj.ne⟩
        · exact ⟨he, fun h => hnou (by rw [h]; simp)⟩
      · rintro ⟨he, hne_wu⟩
        by_cases hu_in : u ∈ e
        · induction e using Sym2.ind with
          | _ p q =>
            simp only [Sym2.mem_iff] at hu_in
            have hex : ∃ z, (z = w ∨ z ∈ N5) ∧ s(p, q) = s(z, u) := by
              rcases hu_in with rfl | rfl
              · exact ⟨q, (hu_adj_iff q).mp he, Sym2.eq_swap⟩
              · exact ⟨p, (hu_adj_iff p).mp he.symm, rfl⟩
            rcases hex with ⟨z, rfl | hz5, hEq⟩
            · exact (hne_wu hEq).elim
            · rw [hN5_eq] at hz5; simp only [Finset.mem_insert, Finset.mem_singleton] at hz5
              rcases hz5 with rfl | rfl | rfl | rfl | rfl
              · exact Or.inl hEq
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hEq))))
              · exact Or.inr (Or.inl hEq)
              · exact Or.inr (Or.inr (Or.inr (Or.inl hEq)))
              · exact Or.inr (Or.inr (Or.inl hEq))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨he, hu_in⟩))))
    have hec_Ls3 : ∀ v : V,
        endCount L_s3 v + (if v = x₂ then 1 else 0) + (if v = x₄ then 1 else 0) + (if v = x₅ then 1 else 0) =
          endCount L₁ v + (if v = u then 3 else 0) := by
      intro v
      have h1 := hec1 v; have h2 := hec2 v; have h3 := hec3 v
      split_ifs at h1 h2 h3 ⊢ <;> omega
    have hec_L₂_u : endCount L₂ u = 3 := by
      have h := hec_Ls3 u
      have h4 := hec4 u
      rw [if_neg hx2_adj.ne.symm, if_neg hx4_adj.ne.symm, if_neg hx5_adj.ne.symm,
        if_pos rfl, hL₁_ecu] at h
      have hnot13 : ¬(u = x₁ ∨ u = x₃) := by
        push Not; exact ⟨hx1_adj.ne.symm, hx3_adj.ne.symm⟩
      rw [if_neg hnot13] at h4
      omega
    have hZ_sub : Finset.univ.filter (fun v : V => G.Adj w v ∧ endCount L₂ v = 0) ⊆
        ({x₂, x₄, x₅} : Finset V).erase xstar := by
      intro v hv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
      have hvw : v ≠ w := hv.1.ne.symm
      have hvu : v ≠ u := fun hEq => by rw [hEq] at hv; omega
      have hv_ne_xs : v ≠ xstar := fun hEq => hnadj_wx (hEq ▸ hv.1)
      have hv_L₁ : endCount L₁ v = 1 := hL₁_ec_other v hvu hvw
      have h3 := hec_Ls3 v
      have h4 := hec4 v
      have hLs3_zero : endCount L_s3 v = 0 := by omega
      rw [hLs3_zero, hv_L₁, if_neg hvu] at h3
      refine Finset.mem_erase.mpr ⟨hv_ne_xs, ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton]
      by_contra hnot
      push Not at hnot
      rw [if_neg hnot.1, if_neg hnot.2.1, if_neg hnot.2.2] at h3
      omega
    have hsurp : (Finset.univ.filter (fun v : V => G.Adj w v ∧ endCount L₂ v = 0)).card < endCount L₂ u := by
      have h1 : (Finset.univ.filter (fun v : V => G.Adj w v ∧ endCount L₂ v = 0)).card ≤
          (({x₂, x₄, x₅} : Finset V).erase xstar).card := Finset.card_le_card hZ_sub
      have h2 := Finset.card_erase_add_one hxstar_3
      have h3 : ({x₂, x₄, x₅} : Finset V).card = 3 := by
        simp [Finset.card_insert_of_notMem, hnd_x.2.1.2.1, hnd_x.2.1.2.2, hnd_x.2.2.2]
      omega
    have hnot_wu : s(w, u) ∉ edgeUnion L₂ := by rw [hL₂_edge]; simp
    obtain ⟨L₃, hL₃_len, hL₃_disj, hL₃_u, _, _, _⟩ :=
      absorb_uncovered_edge_of_nb_surplus L₂ hL₂_disj w u huw.symm hnot_wu hsurp
    have hL₃_edge : edgeUnion L₃ = G.edgeSet := by
      rw [hL₃_u, hL₂_edge]; ext e; simp only [Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff]
      constructor
      · rintro (rfl | ⟨he, _⟩); exact huw.symm; exact he
      · intro he; by_cases hEq : e = s(w, u); exact Or.inl hEq; exact Or.inr ⟨he, hEq⟩
    have hdec₃ : IsPathListDecomp G L₃ := ⟨hL₃_disj, hL₃_edge⟩
    obtain ⟨D, hP, hDec, hcard⟩ := hdec₃.toFinset_decomp
    refine ⟨D, hP, hDec, ?_⟩
    rw [ceil_div_two_eq]
    rcases heven with ⟨r, hr⟩
    omega

/-- **Unconditional Closer 4 (`erdos_583_of_K6Even_deg6_odd_deg_le5`):**
Immediate corollary: if `IsK6Even G` has a degree-6 vertex `u ∈ V_E` whose odd neighbor `w` has
`G.degree w ≤ 5`, then `w` cannot be adjacent to all 5 vertices of `V_E \ {u}`, so `G` satisfies
Gallai's conjecture! -/
theorem erdos_583_of_K6Even_deg6_odd_deg_le5 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hK6 : IsK6Even G)
    {u w : V} (hu : u ∈ C1OrderedEvenMatching.evenVerts G)
    (hdeg6 : G.degree u = 6)
    (huw : G.Adj u w) (hw_notE : w ∉ C1OrderedEvenMatching.evenVerts G)
    (hw_le5 : G.degree w ≤ 5) :
    ∃ D : Finset G.Subgraph,
      (∀ H ∈ D, Erdos583.IsPathSubgraph H) ∧
      IsDecomposition G D ∧
      D.card ≤ ⌈(Fintype.card V : ℚ) / 2⌉₊ := by
  let N5 := (C1OrderedEvenMatching.evenVerts G).erase u
  have hN5_card : N5.card = 5 := by
    have h1 := Finset.card_erase_add_one hu
    have h2 : (C1OrderedEvenMatching.evenVerts G).card = 6 := hK6.1
    dsimp only [N5]; omega
  have hex_x : ∃ xstar ∈ N5, ¬G.Adj w xstar := by
    by_contra hall; push Not at hall
    have hsub : insert u N5 ⊆ G.neighborFinset w := by
      intro x hx; rw [Finset.mem_insert] at hx
      rcases hx with hxu | hx5
      · rw [hxu]; exact (mem_neighborFinset G w u).mpr huw.symm
      · exact (mem_neighborFinset G w x).mpr (hall x hx5)
    have hcard6 : (insert u N5).card = 6 := by
      rw [Finset.card_insert_of_notMem (Finset.notMem_erase u _), hN5_card]
    have hle := Finset.card_le_card hsub
    rw [G.card_neighborFinset_eq_degree, hcard6] at hle
    omega
  rcases hex_x with ⟨xstar, hxstar5, hnadj⟩
  exact erdos_583_of_K6Even_deg6_nonuniv G hK6 hu hdeg6 huw hw_notE
    (Finset.mem_erase.mp hxstar5).2 (Finset.mem_erase.mp hxstar5).1 hnadj

/-- **Unconditional Closer 5 (`erdos_583_of_g_le_six_card_eight_twoConnected`):**
Every 2-connected 8-vertex graph `G` with `(evenVerts G).card ≤ 6` (ALL `Δ`, including `K₆` and
`K₆ - e`!) satisfies Gallai's conjecture unconditionally! -/
theorem erdos_583_of_g_le_six_card_eight_twoConnected {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hcard8 : Fintype.card V = 8) (h2c : IsTwoConnected G)
    (hg6 : (C1OrderedEvenMatching.evenVerts G).card ≤ 6) :
    ∃ D : Finset G.Subgraph,
      (∀ H ∈ D, Erdos583.IsPathSubgraph H) ∧
      IsDecomposition G D ∧
      D.card ≤ ⌈(Fintype.card V : ℚ) / 2⌉₊ := by
  by_cases hg5 : (C1OrderedEvenMatching.evenVerts G).card ≤ 5
  · exact erdos_583_of_g_le_five G hg5
  · have hg_eq : (C1OrderedEvenMatching.evenVerts G).card = 6 := by omega
    obtain ⟨w, hw⟩ := Finset.card_pos.mp (show 0 < (C1OrderedEvenMatching.evenVerts G).card by omega)
    obtain ⟨L, hcl, hlen, _⟩ := hasCleanAtTwo_card8_g6 G hcard8 h2c hg_eq hw
    obtain ⟨D, hP, hDec, hcard⟩ := hcl.1.toFinset_decomp
    refine ⟨D, hP, hDec, ?_⟩
    rw [ceil_div_two_eq, hcard8]
    omega

end Section2

/-! ## Section 3. Strengthened 156/156 ALL-`Δ` `g ≤ 6` Tight-Core Reduction -/

section Section3
open scoped Classical

/-- **Tight-Core `(Path, Cycle)` Splitting Predicate (`PCSplitTightCoreHyp`):**
Only requires 2-path splitting for `(P, C)` with **`4 ≤ C.walk.length`** where BOTH `S1` (missing
`C`-neighbor at first hit `u`) AND `S4_first_hit` (outside predecessor of a `C`-neighbor of `u`)
fail! All triangles (`C.walk.length = 3`), all `S1` configurations, and all `S4_first_hit`
configurations are closed unconditionally by Section 1! -/
def PCSplitTightCoreHyp {V : Type*} [DecidableEq V] (G : SimpleGraph V) : Prop :=
  ∀ (P : PathPiece G) (C : CyclePiece G),
    Disjoint P.walk.toSubgraph.edgeSet C.walk.toSubgraph.edgeSet →
    4 ≤ C.walk.length →
    (∃ v : V, v ∈ P.walk.support ∧ v ∈ C.walk.support) →
    ¬IsContigSubpath P C.walk.support.toFinset →
    -- Neither `S1` nor `S4_first_hit` applies at the first hit `u`:
    (∀ {u : V} (hu : u ∈ P.walk.support),
      (∀ x ∈ (P.walk.takeUntil u hu).support, x ∈ C.walk.support → x = u) →
      ∀ v₁ : V, s(u, v₁) ∈ C.walk.edges → v₁ ∈ (P.walk.dropUntil u hu).support) →
    (∀ {u w v₁ : V} (hu : u ∈ P.walk.support),
      (∀ x ∈ (P.walk.takeUntil u hu).support, x ∈ C.walk.support → x = u) →
      ∀ (pM : G.Walk u w) (h_wv₁ : G.Adj w v₁) (pR : G.Walk v₁ P.snd),
      P.walk.dropUntil u hu = pM.append (Walk.cons h_wv₁ pR) →
      s(u, v₁) ∈ C.walk.edges → w ∈ C.walk.support) →
    ∃ Q₁ Q₂ : PathPiece G,
      Disjoint Q₁.walk.toSubgraph.edgeSet Q₂.walk.toSubgraph.edgeSet ∧
      Q₁.walk.toSubgraph.edgeSet ∪ Q₂.walk.toSubgraph.edgeSet =
        P.walk.toSubgraph.edgeSet ∪ C.walk.toSubgraph.edgeSet

/-- **Tight-Core `(Cycle, Cycle)` Splitting Predicate (`CCSplitTightCoreHyp`):**
Only requires 2-path splitting for `(C₁, C₂)` with **`4 ≤ C₁.walk.length`** (all 3-cycles are
closed unconditionally by `T2ExtremalLovaszAndG6.triangle_cycle_kill`!). -/
def CCSplitTightCoreHyp {V : Type*} [DecidableEq V] (G : SimpleGraph V) : Prop :=
  ∀ (C₁ C₂ : CyclePiece G),
    Disjoint C₁.walk.toSubgraph.edgeSet C₂.walk.toSubgraph.edgeSet →
    4 ≤ C₁.walk.length →
    (∃ v : V, v ∈ C₁.walk.support ∧ v ∈ C₂.walk.support) →
    C₁.walk.support.toFinset.card ≤ C₂.walk.support.toFinset.card →
    ¬IsContigArc C₂ C₁.walk.support.toFinset →
    ∃ Q₁ Q₂ : PathPiece G,
      Disjoint Q₁.walk.toSubgraph.edgeSet Q₂.walk.toSubgraph.edgeSet ∧
      Q₁.walk.toSubgraph.edgeSet ∪ Q₂.walk.toSubgraph.edgeSet =
        C₁.walk.toSubgraph.edgeSet ∪ C₂.walk.toSubgraph.edgeSet

/-- `PCSplitTightCoreHyp G` implies full `PCSplitHyp G` via our unconditional `pc_split_triangle`,
`cycle_path_first_hit_split` (`S1`), and `cycle_path_first_hit_posa` (`S4_first_hit`)! -/
theorem pcSplitHyp_of_tightCore {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (hTight : PCSplitTightCoreHyp G) : PCSplitHyp G := by
  intro P C hdisj hhit hnc
  by_cases htri : C.walk.length = 3
  · exact pc_split_triangle P C hdisj htri hhit
  · have hge4 : 4 ≤ C.walk.length := by have := C.isCycle.three_le_length; omega
    by_cases hS1 : ∀ {u : V} (hu : u ∈ P.walk.support),
        (∀ x ∈ (P.walk.takeUntil u hu).support, x ∈ C.walk.support → x = u) →
        ∀ v₁ : V, s(u, v₁) ∈ C.walk.edges → v₁ ∈ (P.walk.dropUntil u hu).support
    · by_cases hS4 : ∀ {u w v₁ : V} (hu : u ∈ P.walk.support),
          (∀ x ∈ (P.walk.takeUntil u hu).support, x ∈ C.walk.support → x = u) →
          ∀ (pM : G.Walk u w) (h_wv₁ : G.Adj w v₁) (pR : G.Walk v₁ P.snd),
          P.walk.dropUntil u hu = pM.append (Walk.cons h_wv₁ pR) →
          s(u, v₁) ∈ C.walk.edges → w ∈ C.walk.support
      · exact hTight P C hdisj hge4 hhit hnc hS1 hS4
      · push Not at hS4
        rcases hS4 with ⟨u, w, v₁, hu, hfirst, pM, h_wv₁, pR, hdrop, he, hw_not⟩
        exact cycle_path_first_hit_posa P C hdisj hu hfirst pM h_wv₁ pR hdrop he hw_not
    · push Not at hS1
      rcases hS1 with ⟨u, hu, hfirst, v₁, he, hv₁_not⟩
      obtain ⟨Q₁, Q₂, h12, hcov, _⟩ :=
        cycle_path_first_hit_split P C.walk C.isCycle hdisj hu hfirst he hv₁_not
      exact ⟨Q₁, Q₂, h12, hcov⟩

/-- `CCSplitTightCoreHyp G` implies full `CCSplitHyp G` via `T2ExtremalLovaszAndG6.triangle_cycle_kill`! -/
theorem ccSplitHyp_of_tightCore {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (hTight : CCSplitTightCoreHyp G) : CCSplitHyp G := by
  intro C₁ C₂ hdisj hhit hle hnc
  by_cases htri : C₁.walk.length = 3
  · rcases hhit with ⟨u, hu₁, hu₂⟩
    exact triangle_cycle_kill C₁ C₂ hdisj htri hu₁ hu₂
  · have hge4 : 4 ≤ C₁.walk.length := by have := C₁.isCycle.three_le_length; omega
    exact hTight C₁ C₂ hdisj hge4 hhit hle hnc

/-- **Master 156/156 ALL-`Δ` `g ≤ 6` Tight-Core Theorem (`erdos_583_of_g_le_six_tight_core`):**
For EVERY connected graph `G` (ALL `n`, ALL `Δ`, even OR odd!) with `(evenVerts G).card ≤ 6`:
- 154/156 topologies of `G[V_E]` are closed **100% unconditionally** (`C6UncondG6`);
- All 2-connected `n = 8` graphs, all graphs with a pendant vertex adjacent to `V_E`, all `K₆ - e`
  graphs with a deg-4 even vertex or deg-3 odd vertex in `V_E \ {u₀, v₀}`, and all `K₆` graphs with
  a deg-6 even vertex whose odd neighbor is non-universal to `V_E` (including `deg(w) ≤ 5`) are
  closed **100% unconditionally**;
- The ONLY remaining subcase (hard dense `K₆` / `K₆ - e`) reduces directly to
  `PCSplitTightCoreHyp G` and `CCSplitTightCoreHyp G` (cycles of length `≥ 4` surviving `S1` and
  `S4_first_hit`)! -/
theorem erdos_583_of_g_le_six_tight_core {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hconn : G.Connected)
    (hg6 : (C1OrderedEvenMatching.evenVerts G).card ≤ 6)
    (hPC : PCSplitTightCoreHyp G) (hCC : CCSplitTightCoreHyp G) :
    ∃ D : Finset G.Subgraph,
      (∀ H ∈ D, Erdos583.IsPathSubgraph H) ∧
      IsDecomposition G D ∧
      D.card ≤ ⌈(Fintype.card V : ℚ) / 2⌉₊ :=
  erdos_583_of_g_le_six_of_split G hconn hg6
    (pcSplitHyp_of_tightCore hPC) (ccSplitHyp_of_tightCore hCC)

end Section3

end Erdos583.T2AllG6TightCore
