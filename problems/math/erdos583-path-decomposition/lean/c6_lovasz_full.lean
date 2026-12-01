import C6AllOdd

/-!
# Erdős Problem 583 — Full Proof of Lovász's (1968) Theorem 1 (Coworker 6)

Complete, zero-sorry, kernel-verified Lean 4 proof of **Lovász's 1968 Path-and-Cycle Decomposition
Theorem**:

> Every finite simple graph `G` on `n` vertices decomposes into at most `⌊n / 2⌋` edge-disjoint
> simple paths and simple cycles (`lovasz_1968`).

### Proof Architecture (100% self-contained on top of `C6AllOdd.olean`)
1. `Piece G`: uniform `Piece.path (PathPiece G) | Piece.cycle (CyclePiece G)` representation so
   converting a path into a cycle via `D.set i (Piece.cycle C)` preserves `D.length` and all
   remaining indices!
2. `exists_path_ending_at_of_odd_deg`: in any edge-disjoint path-and-cycle decomposition of `H`,
   every odd-degree vertex of `H` is an endpoint of at least one `Piece.path` in `D`.
3. `execute_chains`: single clean strong induction on `Cs.flatten.length` executing any list of
   pairwise vertex-disjoint pivot chains sequentially via `flip_half_path` (internal step),
   `extend_path_by_fresh_vertex` (Type-1 sink, automatically promoting the opposite endpoint to a
   Type-2 sink!), and `Walk.cons` (Type-2 sink closing into a simple cycle!). Zero new pieces!
4. `build_disjoint_chains`: constructs pairwise vertex-disjoint chains from any partial-injective
   map `step : W → Option W` and any subset `S ⊆ W` disjoint from `range step`.
5. `multi_pivot_absorb_local`: combines `build_disjoint_chains` + `execute_chains` to absorb any
   set of uncovered edges incident to `p` in `G` with ZERO new pieces whenever every `G`-neighbor
   of `p` is an endpoint of some path in `D`.
6. `lovasz_1968_list` & `lovasz_1968`: 20-line strong induction on `G.edgeFinset.card`!
   - Case 1 (every even-degree vertex has degree 0): apply `lovasz_all_odd_list` to odd vertices!
   - Case 2 (some even-degree vertex `w₀` has `deg ≥ 2`, pick neighbor `p`): delete
     `S = {s(p, w) | G.Adj p w ∧ Even (G.degree w)}`, apply IH to `H = G \ S` (every `w ∈ N_G(p)`
     now has odd degree in `H`), and absorb `S` via `multi_pivot_absorb_local`! Q.E.D.!
-/

set_option linter.style.moduleDocstring false

open SimpleGraph Erdos583.C6Api Erdos583.C6Lovasz Erdos583.C5BlockReduction Erdos583.C6AllOdd

namespace Erdos583.C6LovaszFull

/-! ## 1. Unified Path-or-Cycle Pieces -/

/-- A simple cycle in `G`. -/
structure CyclePiece {V : Type*} (G : SimpleGraph V) where
  base : V
  walk : G.Walk base base
  isCycle : walk.IsCycle

/-- Either a simple path (`PathPiece G`) or a simple cycle (`CyclePiece G`) in `G`. -/
inductive Piece {V : Type*} (G : SimpleGraph V)
  | path (P : PathPiece G)
  | cycle (C : CyclePiece G)

/-- Underlying subgraph of a `Piece G`. -/
def Piece.toSubgraph {V : Type*} {G : SimpleGraph V} : Piece G → G.Subgraph
  | Piece.path P => P.walk.toSubgraph
  | Piece.cycle C => C.walk.toSubgraph

/-- Edge set of a `Piece G`. -/
def Piece.edgeSet {V : Type*} {G : SimpleGraph V} (a : Piece G) : Set (Sym2 V) :=
  a.toSubgraph.edgeSet

lemma Piece.isPathOrCycle {V : Type*} {G : SimpleGraph V} (a : Piece G) :
    IsPathOrCycle a.toSubgraph := by
  cases a with
  | path P => exact Or.inl ⟨P.fst, P.snd, P.walk, P.isPath, rfl⟩
  | cycle C => exact Or.inr ⟨C.base, C.walk, C.isCycle, rfl⟩

/-- Pairwise edge-disjointness of a list of `Piece G`. -/
def PiecePairwiseDisj {V : Type*} {G : SimpleGraph V} (D : List (Piece G)) : Prop :=
  D.Pairwise (fun a b => Disjoint a.edgeSet b.edgeSet)

/-- Union of edge sets of a list of `Piece G`. -/
def pieceEdgeUnion {V : Type*} {G : SimpleGraph V} (D : List (Piece G)) : Set (Sym2 V) :=
  ⋃ a ∈ D, a.edgeSet

/-- A list of `Piece G` decomposing `G`. -/
def IsPieceDecomp {V : Type*} (G : SimpleGraph V) (D : List (Piece G)) : Prop :=
  PiecePairwiseDisj D ∧ pieceEdgeUnion D = G.edgeSet

lemma piecePairwiseDisj_set {V : Type*} {G : SimpleGraph V}
    {D : List (Piece G)} (hD : PiecePairwiseDisj D) (i : Fin D.length) (a' : Piece G)
    (hdisj : ∀ j : Fin D.length, j ≠ i → Disjoint a'.edgeSet (D[j.val]).edgeSet) :
    PiecePairwiseDisj (D.set i.val a') := by
  rw [PiecePairwiseDisj, List.pairwise_iff_getElem] at hD ⊢
  intro x y hx hy hxy
  simp only [List.length_set] at hx hy
  by_cases hxi : x = i.val
  · subst hxi
    have hyi : y ≠ i.val := Nat.ne_of_gt hxy
    rw [List.getElem_set_self, List.getElem_set_ne (Ne.symm hyi)]
    exact hdisj ⟨y, hy⟩ (fun h => hyi (congrArg Fin.val h))
  · by_cases hyi : y = i.val
    · subst hyi
      rw [List.getElem_set_ne (Ne.symm hxi), List.getElem_set_self]
      exact (hdisj ⟨x, hx⟩ (fun h => hxi (congrArg Fin.val h))).symm
    · rw [List.getElem_set_ne (Ne.symm hxi), List.getElem_set_ne (Ne.symm hyi)]
      exact hD x y hx hy hxy

lemma pieceEdgeUnion_set {V : Type*} {G : SimpleGraph V}
    (D : List (Piece G)) (i : Fin D.length) (a' : Piece G)
    (hD : PiecePairwiseDisj D) :
    pieceEdgeUnion (D.set i.val a') =
      a'.edgeSet ∪ (pieceEdgeUnion D \ (D[i.val]).edgeSet) := by
  ext e
  simp only [pieceEdgeUnion, Set.mem_iUnion, Set.mem_union, Set.mem_sdiff, exists_prop]
  constructor
  · rintro ⟨a, ha, he⟩
    rw [List.mem_iff_getElem] at ha
    rcases ha with ⟨j, hj, rfl⟩
    simp only [List.length_set] at hj
    by_cases hji : j = i.val
    · subst hji; rw [List.getElem_set_self] at he; exact Or.inl he
    · rw [List.getElem_set_ne (Ne.symm hji)] at he
      right
      refine ⟨⟨D[j], List.getElem_mem hj, he⟩, ?_⟩
      intro hei
      have hd : Disjoint (D[j]).edgeSet (D[i.val]).edgeSet := by
        rcases lt_or_gt_of_ne hji with hlt | hgt
        · exact List.pairwise_iff_getElem.mp hD j i.val hj i.isLt hlt
        · exact (List.pairwise_iff_getElem.mp hD i.val j i.isLt hj hgt).symm
      exact Set.disjoint_left.mp hd he hei
  · rintro (hea' | ⟨⟨a, ha, hea⟩, heNot⟩)
    · refine ⟨a', ?_, hea'⟩
      rw [List.mem_iff_getElem]; exact ⟨i.val, by simp, by simp⟩
    · rw [List.mem_iff_getElem] at ha
      rcases ha with ⟨j, hj, rfl⟩
      have hji : j ≠ i.val := by intro h; subst h; exact heNot hea
      refine ⟨D[j], ?_, hea⟩
      rw [List.mem_iff_getElem]
      exact ⟨j, by simpa using hj, by rw [List.getElem_set_ne (Ne.symm hji)]⟩

lemma piecePairwiseDisj_getElem_disjoint {V : Type*} {G : SimpleGraph V}
    {D : List (Piece G)} (hD : PiecePairwiseDisj D) {i j : Fin D.length} (hij : i ≠ j) :
    Disjoint (D[i.val]).edgeSet (D[j.val]).edgeSet := by
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
  · exact List.pairwise_iff_getElem.mp hD i.val j.val i.isLt j.isLt hlt
  · exact (List.pairwise_iff_getElem.mp hD j.val i.val j.isLt i.isLt hgt).symm

/-- Push a `Piece H` forward along `H ≤ G` (identity on vertices). -/
def Piece.mapLe {V : Type*} {H G : SimpleGraph V} (hle : H ≤ G) : Piece H → Piece G
  | Piece.path P =>
      Piece.path ⟨(homLe hle) P.fst, (homLe hle) P.snd, P.walk.map (homLe hle),
        P.isPath.map (homLe_injective hle), P.ne_ends⟩
  | Piece.cycle C =>
      Piece.cycle ⟨(homLe hle) C.base, C.walk.map (homLe hle),
        C.isCycle.map (homLe_injective hle)⟩

lemma Piece.mapLe_edgeSet {V : Type*} {H G : SimpleGraph V} (hle : H ≤ G) (a : Piece H) :
    (a.mapLe hle).edgeSet = a.edgeSet := by
  cases a with
  | path P =>
    ext e
    dsimp only [Piece.mapLe, Piece.edgeSet, Piece.toSubgraph]
    rw [Walk.mem_edges_toSubgraph, Walk.mem_edges_toSubgraph, Walk.edges_map, List.mem_map]
    constructor
    · rintro ⟨e₀, he₀, rfl⟩
      induction e₀ using Sym2.ind with | _ x y => simpa [homLe] using he₀
    · intro he
      refine ⟨e, he, ?_⟩
      induction e using Sym2.ind with | _ x y => simp [homLe]
  | cycle C =>
    ext e
    dsimp only [Piece.mapLe, Piece.edgeSet, Piece.toSubgraph]
    rw [Walk.mem_edges_toSubgraph, Walk.mem_edges_toSubgraph, Walk.edges_map, List.mem_map]
    constructor
    · rintro ⟨e₀, he₀, rfl⟩
      induction e₀ using Sym2.ind with | _ x y => simpa [homLe] using he₀
    · intro he
      refine ⟨e, he, ?_⟩
      induction e using Sym2.ind with | _ x y => simp [homLe]

lemma piecePairwiseDisj_mapLe {V : Type*} {H G : SimpleGraph V} (hle : H ≤ G)
    {D : List (Piece H)} (hD : PiecePairwiseDisj D) :
    PiecePairwiseDisj (D.map (Piece.mapLe hle)) := by
  rw [PiecePairwiseDisj, List.pairwise_map]
  exact hD.imp fun {a b} hab => by rwa [Piece.mapLe_edgeSet, Piece.mapLe_edgeSet]

lemma pieceEdgeUnion_mapLe {V : Type*} {H G : SimpleGraph V} (hle : H ≤ G)
    (D : List (Piece H)) :
    pieceEdgeUnion (D.map (Piece.mapLe hle)) = pieceEdgeUnion D := by
  ext e
  simp only [pieceEdgeUnion, Set.mem_iUnion, List.mem_map, exists_prop]
  constructor
  · rintro ⟨_, ⟨a, ha, rfl⟩, he⟩
    rw [Piece.mapLe_edgeSet] at he; exact ⟨a, ha, he⟩
  · rintro ⟨a, ha, he⟩
    exact ⟨a.mapLe hle, ⟨a, ha, rfl⟩, (Piece.mapLe_edgeSet hle a).symm ▸ he⟩

/-! ## 2. Parity Lemma: Every Odd-Degree Vertex of `H` Ends a Path Piece -/

lemma exists_path_ending_at_of_odd_deg {V : Type*} [Fintype V] [DecidableEq V]
    {G H : SimpleGraph V} [DecidableRel H.Adj]
    (D : List (Piece G)) (hDisj : PiecePairwiseDisj D) (hUnion : pieceEdgeUnion D = H.edgeSet)
    {w : V} (hodd : Odd (H.degree w)) :
    ∃ (i : Fin D.length) (Q : PathPiece G),
      D[i.val] = Piece.path Q ∧ (w = Q.fst ∨ w = Q.snd) := by
  classical
  by_contra hnone
  push Not at hnone
  -- Every piece `a ∈ D` has EVEN incidence count at `w`!
  have hall_even : ∀ a ∈ D, Even (incEdges a.toSubgraph w).card := by
    intro a ha
    rw [List.mem_iff_getElem] at ha
    rcases ha with ⟨j, hj, rfl⟩
    cases hDj : D[j] with
    | cycle C =>
      exact even_incEdges_of_isCycle C.isCycle w
    | path Q =>
      have hne := hnone ⟨j, hj⟩ Q hDj
      exact even_incEdges_of_isPath_of_ne_endpoints Q.isPath hne.1 hne.2
  -- Show `(H.degree w)` equals `(D.map (fun a => (incEdges a.toSubgraph w).card)).sum`, which is even!
  have hsum_card : ∀ (L : List (Piece G)), PiecePairwiseDisj L →
      (Finset.univ.filter (fun e : Sym2 V => e ∈ pieceEdgeUnion L ∧ w ∈ e)).card =
        (L.map (fun a => (incEdges a.toSubgraph w).card)).sum := by
    intro L
    induction L with
    | nil =>
      intro _
      have hemp : pieceEdgeUnion ([] : List (Piece G)) = ∅ := by simp [pieceEdgeUnion]
      simp [hemp]
    | cons a t ih =>
      intro hL
      rw [PiecePairwiseDisj, List.pairwise_cons] at hL
      have hunion : Finset.univ.filter (fun e : Sym2 V => e ∈ pieceEdgeUnion (a :: t) ∧ w ∈ e) =
          incEdges a.toSubgraph w ∪
            Finset.univ.filter (fun e : Sym2 V => e ∈ pieceEdgeUnion t ∧ w ∈ e) := by
        ext e
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, incEdges,
          pieceEdgeUnion, Piece.edgeSet, Set.mem_iUnion, List.mem_cons, exists_prop]
        constructor
        · rintro ⟨⟨b, rfl | hb, he⟩, hw⟩
          · exact Or.inl ⟨he, hw⟩
          · exact Or.inr ⟨⟨b, hb, he⟩, hw⟩
        · rintro (⟨he, hw⟩ | ⟨⟨b, hb, he⟩, hw⟩)
          · exact ⟨⟨a, Or.inl rfl, he⟩, hw⟩
          · exact ⟨⟨b, Or.inr hb, he⟩, hw⟩
      have hdisj_f : Disjoint (incEdges a.toSubgraph w)
          (Finset.univ.filter (fun e : Sym2 V => e ∈ pieceEdgeUnion t ∧ w ∈ e)) := by
        rw [Finset.disjoint_left]
        intro e h1 h2
        simp only [incEdges, Finset.mem_filter, Finset.mem_univ, true_and, pieceEdgeUnion,
          Set.mem_iUnion, exists_prop] at h1 h2
        rcases h2.1 with ⟨b, hb, heb⟩
        exact Set.disjoint_left.mp (hL.1 b hb) h1.1 heb
      rw [hunion, Finset.card_union_of_disjoint hdisj_f, ih hL.2, List.map_cons, List.sum_cons]
  have hdeg_eq : H.degree w = (D.map (fun a => (incEdges a.toSubgraph w).card)).sum := by
    rw [← card_graphIncEdges_eq_degree H w, ← hsum_card D hDisj]
    congr 1; ext e
    simp [graphIncEdges, hUnion]
  have heven_sum : ∀ (L : List (Piece G)), (∀ a ∈ L, Even (incEdges a.toSubgraph w).card) →
      Even (L.map (fun a => (incEdges a.toSubgraph w).card)).sum := by
    intro L
    induction L with
    | nil => intro _; exact ⟨0, rfl⟩
    | cons a t ih =>
      intro h
      rw [List.map_cons, List.sum_cons]
      exact (h a (by simp)).add (ih (fun b hb => h b (by simp [hb])))
  have hev : Even (H.degree w) := hdeg_eq ▸ heven_sum D hall_even
  exact (Nat.not_odd_iff_even.mpr hev) hodd

/-! ## 3. Sequential Execution of Pairwise-Disjoint Pivot Chains (`execute_chains`) -/

lemma getElem_eq_of_val_eq {α : Type*} (L : List α) {i j : Fin L.length} (h : i.val = j.val) :
    L[i.val] = L[j.val] := by
  congr 1

lemma getElem_set_eq_of_val_eq {α : Type*} (L : List α) (i : Fin L.length) (x : α)
    (j : Fin (L.set i.val x).length) (h : j.val = i.val) :
    (L.set i.val x)[j.val] = x := by
  simp [h]

lemma isFirstStepFrom_mem_support {V : Type*} {G : SimpleGraph V}
    {Q : PathPiece G} {p v w : V} (h : IsFirstStepFrom Q p v w) :
    p ∈ Q.walk.support :=
  Walk.fst_mem_support_of_mem_edges Q.walk ((Walk.mem_edges_toSubgraph Q.walk).mp (isFirstStepFrom_edge_mem h))

/-- Exact invariant for executing a remaining list `Cs` of pairwise vertex-disjoint pivot chains
on a path-and-cycle decomposition `D` around pivot `p`. -/
structure ValidChainState {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (p : V) (D : List (Piece G)) (idx : V → Fin D.length) (Cs : List (List V)) : Prop where
  disj : PiecePairwiseDisj D
  nonempty : ∀ ch ∈ Cs, ch ≠ []
  nodup_all : Cs.flatten.Nodup
  adj_p : ∀ v ∈ Cs.flatten, G.Adj p v
  head_uncov : ∀ ch ∈ Cs, ∀ y, ch.head? = some y → s(p, y) ∉ pieceEdgeUnion D
  is_path_end : ∀ v ∈ Cs.flatten, ∃ Q : PathPiece G,
    D[(idx v).val] = Piece.path Q ∧ (v = Q.fst ∨ v = Q.snd)
  step_valid : ∀ ch ∈ Cs, ∀ (k : ℕ) (hk : k + 1 < ch.length),
    ∃ Q : PathPiece G, D[(idx (ch[k]'(by omega))).val] = Piece.path Q ∧
      IsFirstStepFrom Q p (ch[k]'(by omega)) (ch[k + 1]'hk)
  sink_valid : ∀ ch ∈ Cs, ∀ s, ch.getLast? = some s →
    ∃ Q : PathPiece G, D[(idx s).val] = Piece.path Q ∧
      (p ∉ Q.walk.support ∨
        (((Q.fst = p ∧ Q.snd = s) ∨ (Q.fst = s ∧ Q.snd = p)) ∧
          s(p, s) ∉ Q.walk.toSubgraph.edgeSet))

/-- Set of edges `{s(p, head c) | c ∈ Cs}` to be absorbed by `Cs`. -/
def chainHeadEdges {V : Type*} (p : V) (Cs : List (List V)) : Set (Sym2 V) :=
  {e | ∃ c ∈ Cs, ∃ y, c.head? = some y ∧ e = s(p, y)}

/-- **Core Chain-Execution Engine (`execute_chains`):**
Single induction on `Cs.flatten.length` executing ALL pairwise-disjoint chains `Cs` sequentially,
absorbing every head edge `{s(p, head c) | c ∈ Cs}` into `D` with ZERO new pieces! -/
theorem execute_chains {V : Type*} [DecidableEq V] {G : SimpleGraph V} (p : V) :
    ∀ (N : ℕ) (D : List (Piece G)) (idx : V → Fin D.length) (Cs : List (List V)),
      Cs.flatten.length ≤ N →
      ValidChainState p D idx Cs →
      ∃ D' : List (Piece G),
        D'.length = D.length ∧
        PiecePairwiseDisj D' ∧
        pieceEdgeUnion D' = pieceEdgeUnion D ∪ chainHeadEdges p Cs := by
  intro N
  induction N with
  | zero =>
    intro D idx Cs hlen hst
    have hCs_nil : Cs = [] := by
      cases Cs with
      | nil => rfl
      | cons c t =>
        exfalso
        have hne := hst.nonempty c (by simp)
        cases c with
        | nil => exact hne rfl
        | cons x xs => simp at hlen
    subst hCs_nil
    refine ⟨D, rfl, hst.disj, ?_⟩
    ext e; simp [chainHeadEdges]
  | succ N ih =>
    intro D idx Cs hlen hst
    cases Cs with
    | nil =>
      refine ⟨D, rfl, hst.disj, ?_⟩
      ext e; simp [chainHeadEdges]
    | cons c Cs_tail =>
      cases hc : c with
      | nil => exact absurd hc (hst.nonempty c (by simp))
      | cons v rest =>
        subst hc
        have hv_flat : v ∈ ((v :: rest) :: Cs_tail).flatten := by simp
        have hadj_v : G.Adj p v := hst.adj_p v hv_flat
        have huncov_v : s(p, v) ∉ pieceEdgeUnion D := hst.head_uncov (v :: rest) (by simp) v rfl
        have hnd_all := hst.nodup_all
        rw [List.flatten_cons, List.cons_append, List.nodup_cons] at hnd_all
        have hv_not_rest_tail : v ∉ rest ++ Cs_tail.flatten := hnd_all.1
        cases rest with
        | nil =>
          -- **SINK STEP (`c = [v]`): extend Type-1 sink or close Type-2 sink into a simple cycle!**
          obtain ⟨Q, hDQ, hsink⟩ := hst.sink_valid [v] (by simp) v rfl
          obtain ⟨Q_end, hDQ_end, hv_end⟩ := hst.is_path_end v hv_flat
          have hQ_eq : Q_end = Q := by
            have := hDQ_end.symm.trans hDQ; injection this
          cases hQ_eq
          set iv : Fin D.length := idx v
          rcases hsink with hp_not | ⟨hends_pv, hpv_not_Q⟩
          · -- **Subcase 1: Type-1 Good Sink (`p ∉ Q.walk.support`) — extend `Q` by `s(v, p)`!**
            have horient : ∃ (z : V) (q : G.Walk z v),
                q.IsPath ∧
                ((Q.fst = z ∧ Q.snd = v) ∨ (Q.fst = v ∧ Q.snd = z)) ∧
                Q.walk.toSubgraph.edgeSet = q.toSubgraph.edgeSet ∧
                p ∉ q.support := by
              rcases hv_end with rfl | rfl
              · exact ⟨Q.snd, Q.walk.reverse, Q.isPath.reverse, Or.inr ⟨rfl, rfl⟩,
                  congrArg Subgraph.edgeSet (Walk.toSubgraph_reverse Q.walk).symm,
                  by simpa [Walk.support_reverse] using hp_not⟩
              · exact ⟨Q.fst, Q.walk, Q.isPath, Or.inl ⟨rfl, rfl⟩, rfl, hp_not⟩
            obtain ⟨z, q, hq_path, hQ_ends, hQ_edge, hp_not_q⟩ := horient
            have hext := extend_path_by_fresh_vertex q hq_path hadj_v.symm hp_not_q
            have hzp : z ≠ p := fun h => hp_not_q (h ▸ Walk.start_mem_support q)
            let Q' : PathPiece G := ⟨z, p, q.concat hadj_v.symm, hext.1, hzp⟩
            have hQ'_edge : (Piece.path Q').edgeSet = insert s(p, v) (Piece.path Q).edgeSet := by
              change (q.concat hadj_v.symm).toSubgraph.edgeSet = insert s(p, v) Q.walk.toSubgraph.edgeSet
              rw [hext.2.2, ← hQ_edge, Sym2.eq_swap]
            let D₁ := D.set iv.val (Piece.path Q')
            have hD₁_len : D₁.length = D.length := List.length_set
            have hD₁_disj : PiecePairwiseDisj D₁ := by
              refine piecePairwiseDisj_set hst.disj iv (Piece.path Q') fun j hji => ?_
              rw [hQ'_edge, Set.disjoint_insert_left]
              refine ⟨?_, ?_⟩
              · intro hm
                exact huncov_v (Set.mem_iUnion₂.mpr ⟨D[j.val], List.getElem_mem j.isLt, hm⟩)
              · rw [← hDQ]; exact piecePairwiseDisj_getElem_disjoint hst.disj hji.symm
            have hD₁_union : pieceEdgeUnion D₁ = insert s(p, v) (pieceEdgeUnion D) := by
              rw [pieceEdgeUnion_set D iv (Piece.path Q') hst.disj, hDQ, hQ'_edge]
              have hsub : (Piece.path Q).edgeSet ⊆ pieceEdgeUnion D :=
                fun e he => Set.mem_iUnion₂.mpr ⟨D[iv.val], List.getElem_mem iv.isLt, hDQ.symm ▸ he⟩
              ext e; simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_sdiff]
              constructor
              · rintro ((rfl | hQ) | ⟨hD, _⟩)
                · exact Or.inl rfl
                · exact Or.inr (hsub hQ)
                · exact Or.inr hD
              · rintro (rfl | hD)
                · exact Or.inl (Or.inl rfl)
                · by_cases hQ : e ∈ (Piece.path Q).edgeSet
                  · exact Or.inl (Or.inr hQ)
                  · exact Or.inr ⟨hD, hQ⟩
            let idx₁ : V → Fin D₁.length := fun x => ⟨(idx x).val, by rw [hD₁_len]; exact (idx x).isLt⟩
            have hst₁ : ValidChainState p D₁ idx₁ Cs_tail := by
              refine ⟨hD₁_disj, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
              · exact fun ch hc' => hst.nonempty ch (by simp [hc'])
              · simpa using hnd_all.2
              · exact fun x hx => hst.adj_p x (by simp [hx])
              · intro ch hc' y hy
                rw [hD₁_union, Set.mem_insert_iff]
                rintro (heq | hm)
                · have hy_mem : y ∈ Cs_tail.flatten := by
                    rw [List.mem_flatten]
                    exact ⟨ch, hc', List.mem_of_head? hy⟩
                  have hyv : y ≠ v := fun h => hv_not_rest_tail (by simpa [h] using hy_mem)
                  simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at heq
                  rcases heq with ⟨_, h⟩ | ⟨h, _⟩
                  · exact hyv h
                  · exact hadj_v.ne h
                · exact hst.head_uncov ch (by simp [hc']) y hy hm
              · intro x hx
                obtain ⟨Qx, hDQx, hx_end⟩ := hst.is_path_end x (by simp [hx])
                by_cases hix : (idx x).val = iv.val
                · refine ⟨Q', ?_, ?_⟩
                  · exact getElem_set_eq_of_val_eq D iv (Piece.path Q') (idx₁ x) hix
                  · have hQx_eq : Qx = Q := by
                      have h1 : D[(idx x).val] = D[iv.val] := getElem_eq_of_val_eq D hix
                      rw [hDQx, hDQ] at h1; injection h1
                    cases hQx_eq
                    have hxv : x ≠ v := fun h => hv_not_rest_tail (by simpa [h] using hx)
                    have hxz : x = z := by
                      rcases hQ_ends with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hx_end with h3 | h3
                      · exact h3.trans h1
                      · exact absurd (h3.trans h2) hxv
                      · exact absurd (h3.trans h1) hxv
                      · exact h3.trans h2
                    exact Or.inl hxz
                · refine ⟨Qx, ?_, hx_end⟩
                  dsimp only [D₁, idx₁]; rw [List.getElem_set_ne (Ne.symm hix)]; exact hDQx
              · intro ch hc' k hk
                obtain ⟨Qk, hDQk, hstepk⟩ := hst.step_valid ch (by simp [hc']) k hk
                have hne_iv : (idx (ch[k]'(by omega))).val ≠ iv.val := by
                  intro hEq
                  have hQk_eq : Qk = Q := by
                    have h1 : D[(idx (ch[k]'(by omega))).val] = D[iv.val] := getElem_eq_of_val_eq D hEq
                    rw [hDQk, hDQ] at h1; injection h1
                  cases hQk_eq
                  exact hp_not (isFirstStepFrom_mem_support hstepk)
                refine ⟨Qk, ?_, hstepk⟩
                dsimp only [D₁, idx₁]; rw [List.getElem_set_ne (Ne.symm hne_iv)]; exact hDQk
              · intro ch hc' s hs
                obtain ⟨Qs, hDQs, hsink_s⟩ := hst.sink_valid ch (by simp [hc']) s hs
                have hs_mem : s ∈ Cs_tail.flatten := by
                  rw [List.mem_flatten]
                  exact ⟨ch, hc', List.mem_of_getLast? hs⟩
                by_cases his : (idx s).val = iv.val
                · -- `s` is the OTHER endpoint `z` of `Q` → promoted to a Type-2 Good Sink!
                  have hQs_eq : Qs = Q := by
                    have h1 : D[(idx s).val] = D[iv.val] := getElem_eq_of_val_eq D his
                    rw [hDQs, hDQ] at h1; injection h1
                  cases hQs_eq
                  obtain ⟨Qse, hDQse, hs_end⟩ := hst.is_path_end s (by simp [hs_mem])
                  have hQse_eq : Qse = Q := by
                    have h1 : D[(idx s).val] = D[iv.val] := getElem_eq_of_val_eq D his
                    rw [hDQse, hDQ] at h1; injection h1
                  cases hQse_eq
                  have hsv : s ≠ v := fun h => hv_not_rest_tail (by simpa [h] using hs_mem)
                  have hsz : s = z := by
                    rcases hQ_ends with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hs_end with h3 | h3
                    · exact h3.trans h1
                    · exact absurd (h3.trans h2) hsv
                    · exact absurd (h3.trans h1) hsv
                    · exact h3.trans h2
                  refine ⟨Q', ?_, Or.inr ⟨Or.inr ⟨hsz.symm, rfl⟩, ?_⟩⟩
                  · exact getElem_set_eq_of_val_eq D iv (Piece.path Q') (idx₁ s) his
                  · change s(p, s) ∉ (Piece.path Q').edgeSet
                    rw [hQ'_edge, Set.mem_insert_iff]
                    rintro (heq | hm)
                    · simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at heq
                      rcases heq with ⟨_, h⟩ | ⟨h, _⟩
                      · exact hsv h
                      · exact hadj_v.ne h
                    · rw [Piece.edgeSet, Piece.toSubgraph, Walk.mem_edges_toSubgraph] at hm
                      exact hp_not (Walk.fst_mem_support_of_mem_edges Q.walk hm)
                · refine ⟨Qs, ?_, hsink_s⟩
                  dsimp only [D₁, idx₁]; rw [List.getElem_set_ne (Ne.symm his)]; exact hDQs
            have hlen₁ : Cs_tail.flatten.length ≤ N := by
              simp only [List.flatten_cons, List.length_append, List.length_cons, List.length_nil] at hlen
              omega
            obtain ⟨D', hD'_len, hD'_disj, hD'_union⟩ := ih D₁ idx₁ Cs_tail hlen₁ hst₁
            refine ⟨D', hD'_len.trans hD₁_len, hD'_disj, ?_⟩
            rw [hD'_union, hD₁_union]
            ext e
            simp only [Set.mem_union, Set.mem_insert_iff, chainHeadEdges, Set.mem_ofPred,
              List.mem_cons]
            constructor
            · rintro ((rfl | heD) | ⟨c', hc', y, hy, rfl⟩)
              · exact Or.inr ⟨[v], Or.inl rfl, v, rfl, rfl⟩
              · exact Or.inl heD
              · exact Or.inr ⟨c', Or.inr hc', y, hy, rfl⟩
            · rintro (heD | ⟨c', rfl | hc', y, hy, rfl⟩)
              · exact Or.inl (Or.inr heD)
              · simp only [List.head?_cons, Option.some.injEq] at hy; subst hy
                exact Or.inl (Or.inl rfl)
              · exact Or.inr ⟨c', hc', y, hy, rfl⟩
          · -- **Subcase 2: Type-2 Good Sink (`Q` has endpoints `{p, v}` and `s(p, v) ∉ Q.edgeSet`) — close into cycle!**
            have horient : ∃ (q : G.Walk v p),
                q.IsPath ∧ Q.walk.toSubgraph.edgeSet = q.toSubgraph.edgeSet := by
              rcases hends_pv with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · refine ⟨Q.walk.reverse.copy h2 h1, ?_, ?_⟩
                · rw [Walk.isPath_def, Walk.support_copy]; exact Q.isPath.reverse.support_nodup
                · ext e; rw [Walk.mem_edges_toSubgraph, Walk.mem_edges_toSubgraph, Walk.edges_copy,
                    Walk.edges_reverse, List.mem_reverse]
              · refine ⟨Q.walk.copy h1 h2, ?_, ?_⟩
                · rw [Walk.isPath_def, Walk.support_copy]; exact Q.isPath.support_nodup
                · ext e; rw [Walk.mem_edges_toSubgraph, Walk.mem_edges_toSubgraph, Walk.edges_copy]
            obtain ⟨q, hq_path, hQ_edge⟩ := horient
            have hcyc : (Walk.cons hadj_v q).IsCycle := by
              rw [Walk.cons_isCycle_iff]
              refine ⟨hq_path, ?_⟩
              intro hm
              exact hpv_not_Q (hQ_edge.symm ▸ (Walk.mem_edges_toSubgraph q).mpr hm)
            let C : CyclePiece G := ⟨p, Walk.cons hadj_v q, hcyc⟩
            have hC_edge : (Piece.cycle C).edgeSet = insert s(p, v) (Piece.path Q).edgeSet := by
              ext e
              change e ∈ (Walk.cons hadj_v q).toSubgraph.edgeSet ↔
                e = s(p, v) ∨ e ∈ Q.walk.toSubgraph.edgeSet
              rw [hQ_edge, Walk.mem_edges_toSubgraph, Walk.mem_edges_toSubgraph, Walk.edges_cons,
                List.mem_cons]
            let D₁ := D.set iv.val (Piece.cycle C)
            have hD₁_len : D₁.length = D.length := List.length_set
            have hD₁_disj : PiecePairwiseDisj D₁ := by
              refine piecePairwiseDisj_set hst.disj iv (Piece.cycle C) fun j hji => ?_
              rw [hC_edge, Set.disjoint_insert_left]
              refine ⟨?_, ?_⟩
              · intro hm
                exact huncov_v (Set.mem_iUnion₂.mpr ⟨D[j.val], List.getElem_mem j.isLt, hm⟩)
              · rw [← hDQ]; exact piecePairwiseDisj_getElem_disjoint hst.disj hji.symm
            have hD₁_union : pieceEdgeUnion D₁ = insert s(p, v) (pieceEdgeUnion D) := by
              rw [pieceEdgeUnion_set D iv (Piece.cycle C) hst.disj, hDQ, hC_edge]
              have hsub : (Piece.path Q).edgeSet ⊆ pieceEdgeUnion D :=
                fun e he => Set.mem_iUnion₂.mpr ⟨D[iv.val], List.getElem_mem iv.isLt, hDQ.symm ▸ he⟩
              ext e; simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_sdiff]
              constructor
              · rintro ((rfl | hQ) | ⟨hD, _⟩)
                · exact Or.inl rfl
                · exact Or.inr (hsub hQ)
                · exact Or.inr hD
              · rintro (rfl | hD)
                · exact Or.inl (Or.inl rfl)
                · by_cases hQ : e ∈ (Piece.path Q).edgeSet
                  · exact Or.inl (Or.inr hQ)
                  · exact Or.inr ⟨hD, hQ⟩
            -- NO vertex `x ∈ Cs_tail.flatten` can have `idx x = iv`, since `ends Q = {p, v}`!
            have hno_share : ∀ x ∈ Cs_tail.flatten, (idx x).val ≠ iv.val := by
              intro x hx hEq
              obtain ⟨Qx, hDQx, hx_end⟩ := hst.is_path_end x (by simp [hx])
              have hQx_eq : Qx = Q := by
                have h1 : D[(idx x).val] = D[iv.val] := getElem_eq_of_val_eq D hEq
                rw [hDQx, hDQ] at h1; injection h1
              cases hQx_eq
              have hxp : x ≠ p := (hst.adj_p x (by simp [hx])).ne.symm
              have hxv : x ≠ v := fun h => hv_not_rest_tail (by simpa [h] using hx)
              rcases hends_pv with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hx_end with h3 | h3
              · exact hxp (h3.trans h1)
              · exact hxv (h3.trans h2)
              · exact hxv (h3.trans h1)
              · exact hxp (h3.trans h2)
            let idx₁ : V → Fin D₁.length := fun x => ⟨(idx x).val, by rw [hD₁_len]; exact (idx x).isLt⟩
            have hD₁_same : ∀ x ∈ Cs_tail.flatten, D₁[(idx₁ x).val] = D[(idx x).val] := by
              intro x hx
              dsimp only [D₁, idx₁]
              exact List.getElem_set_ne (Ne.symm (hno_share x hx)) _
            have hst₁ : ValidChainState p D₁ idx₁ Cs_tail := by
              refine ⟨hD₁_disj, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
              · exact fun ch hc' => hst.nonempty ch (by simp [hc'])
              · simpa using hnd_all.2
              · exact fun x hx => hst.adj_p x (by simp [hx])
              · intro ch hc' y hy
                rw [hD₁_union, Set.mem_insert_iff]
                rintro (heq | hm)
                · have hy_mem : y ∈ Cs_tail.flatten :=
                    List.mem_flatten.mpr ⟨ch, hc', List.mem_of_head? hy⟩
                  have hyv : y ≠ v := fun h => hv_not_rest_tail (by simpa [h] using hy_mem)
                  simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at heq
                  rcases heq with ⟨_, h⟩ | ⟨h, _⟩
                  · exact hyv h
                  · exact hadj_v.ne h
                · exact hst.head_uncov ch (by simp [hc']) y hy hm
              · intro x hx
                rw [hD₁_same x hx]; exact hst.is_path_end x (by simp [hx])
              · intro ch hc' k hk
                have hck_mem : (ch[k]'(by omega)) ∈ Cs_tail.flatten :=
                  List.mem_flatten.mpr ⟨ch, hc', List.getElem_mem (by omega)⟩
                rw [hD₁_same (ch[k]'(by omega)) hck_mem]; exact hst.step_valid ch (by simp [hc']) k hk
              · intro ch hc' s hs
                have hs_mem : s ∈ Cs_tail.flatten :=
                  List.mem_flatten.mpr ⟨ch, hc', List.mem_of_getLast? hs⟩
                rw [hD₁_same s hs_mem]; exact hst.sink_valid ch (by simp [hc']) s hs
            have hlen₁ : Cs_tail.flatten.length ≤ N := by
              simp only [List.flatten_cons, List.length_append, List.length_cons, List.length_nil] at hlen
              omega
            obtain ⟨D', hD'_len, hD'_disj, hD'_union⟩ := ih D₁ idx₁ Cs_tail hlen₁ hst₁
            refine ⟨D', hD'_len.trans hD₁_len, hD'_disj, ?_⟩
            rw [hD'_union, hD₁_union]
            ext e
            simp only [Set.mem_union, Set.mem_insert_iff, chainHeadEdges, Set.mem_ofPred,
              List.mem_cons]
            constructor
            · rintro ((rfl | heD) | ⟨c', hc', y, hy, rfl⟩)
              · exact Or.inr ⟨[v], Or.inl rfl, v, rfl, rfl⟩
              · exact Or.inl heD
              · exact Or.inr ⟨c', Or.inr hc', y, hy, rfl⟩
            · rintro (heD | ⟨c', rfl | hc', y, hy, rfl⟩)
              · exact Or.inl (Or.inr heD)
              · simp only [List.head?_cons, Option.some.injEq] at hy; subst hy
                exact Or.inl (Or.inl rfl)
              · exact Or.inr ⟨c', hc', y, hy, rfl⟩
        | cons u rest' =>
          -- **INTERNAL FLIP STEP (`c = v :: u :: rest'`): flip `D[idx v]` by `flip_half_path`!**
          obtain ⟨Q, hDQ, hstep⟩ := hst.step_valid (v :: u :: rest') (by simp) 0 (by simp)
          simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hDQ hstep
          set iv : Fin D.length := idx v
          have hpu_mem_Q : s(p, u) ∈ Q.walk.toSubgraph.edgeSet := isFirstStepFrom_edge_mem hstep
          have hpu_mem_D : s(p, u) ∈ pieceEdgeUnion D :=
            Set.mem_iUnion₂.mpr ⟨D[iv.val], List.getElem_mem iv.isLt, by rw [hDQ]; exact hpu_mem_Q⟩
          have hpv_not_Q : s(p, v) ∉ Q.walk.toSubgraph.edgeSet :=
            fun hm => huncov_v (Set.mem_iUnion₂.mpr ⟨D[iv.val], List.getElem_mem iv.isLt, by rw [hDQ]; exact hm⟩)
          obtain ⟨z, Q', hQ_ends, hQ'_fst, hQ'_snd, hQ'_sup, hQ'_edge, hQ'_other⟩ :=
            flip_half_path Q hstep hadj_v hpv_not_Q
          let D₁ := D.set iv.val (Piece.path Q')
          have hD₁_len : D₁.length = D.length := List.length_set
          have hD₁_disj : PiecePairwiseDisj D₁ := by
            refine piecePairwiseDisj_set hst.disj iv (Piece.path Q') fun j hji => ?_
            change Disjoint Q'.walk.toSubgraph.edgeSet (D[j.val]).edgeSet
            rw [hQ'_edge, Set.disjoint_insert_left]
            refine ⟨?_, ?_⟩
            · intro hm
              exact huncov_v (Set.mem_iUnion₂.mpr ⟨D[j.val], List.getElem_mem j.isLt, hm⟩)
            · have hdj : Disjoint Q.walk.toSubgraph.edgeSet (D[j.val]).edgeSet := by
                have := piecePairwiseDisj_getElem_disjoint hst.disj hji.symm
                rwa [hDQ] at this
              exact hdj.mono_left Set.sdiff_subset
          have hD₁_union : pieceEdgeUnion D₁ =
              insert s(p, v) (pieceEdgeUnion D \ {s(p, u)}) := by
            rw [pieceEdgeUnion_set D iv (Piece.path Q') hst.disj, hDQ]
            change Q'.walk.toSubgraph.edgeSet ∪ (pieceEdgeUnion D \ Q.walk.toSubgraph.edgeSet) = _
            rw [hQ'_edge]
            have hQ_sub : Q.walk.toSubgraph.edgeSet ⊆ pieceEdgeUnion D :=
              fun e he => Set.mem_iUnion₂.mpr ⟨D[iv.val], List.getElem_mem iv.isLt, by rw [hDQ]; exact he⟩
            ext e
            simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff]
            constructor
            · rintro ((rfl | ⟨heQ, heu⟩) | ⟨heD, heNotQ⟩)
              · exact Or.inl rfl
              · exact Or.inr ⟨hQ_sub heQ, heu⟩
              · exact Or.inr ⟨heD, fun heu => heNotQ (heu ▸ hpu_mem_Q)⟩
            · rintro (rfl | ⟨heD, heu⟩)
              · exact Or.inl (Or.inl rfl)
              · by_cases heQ : e ∈ Q.walk.toSubgraph.edgeSet
                · exact Or.inl (Or.inr ⟨heQ, heu⟩)
                · exact Or.inr ⟨heD, heQ⟩
          let Cs₁ : List (List V) := (u :: rest') :: Cs_tail
          let idx₁ : V → Fin D₁.length := fun x => ⟨(idx x).val, by rw [hD₁_len]; exact (idx x).isLt⟩
          have hst₁ : ValidChainState p D₁ idx₁ Cs₁ := by
            refine ⟨hD₁_disj, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
            · intro c' hc'
              rcases List.mem_cons.mp hc' with rfl | hc'_t
              · simp
              · exact hst.nonempty c' (by simp [hc'_t])
            · simpa [Cs₁] using hnd_all.2
            · intro x hx
              exact hst.adj_p x (by
                simp only [Cs₁, List.flatten_cons, List.cons_append, List.mem_cons] at hx ⊢
                exact Or.inr hx)
            · intro c' hc' y hy
              rw [hD₁_union, Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff]
              rcases List.mem_cons.mp hc' with rfl | hc'_t
              · simp only [List.head?_cons, Option.some.injEq] at hy; subst hy
                rintro (heq | ⟨_, hne⟩)
                · exact huncov_v (heq.symm ▸ hpu_mem_D)
                · exact hne rfl
              · rintro (heq | ⟨hm, _⟩)
                · have hy_mem : y ∈ Cs_tail.flatten :=
                    List.mem_flatten.mpr ⟨c', hc'_t, List.mem_of_head? hy⟩
                  have hyv : y ≠ v := by
                    rintro rfl; exact hv_not_rest_tail (List.mem_append_right _ hy_mem)
                  simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at heq
                  rcases heq with ⟨_, h⟩ | ⟨h, _⟩
                  · exact hyv h
                  · exact hadj_v.ne h
                · exact hst.head_uncov c' (by simp [hc'_t]) y hy hm
            · intro x hx
              have hx_old : x ∈ ((v :: u :: rest') :: Cs_tail).flatten := by
                simp only [Cs₁, List.flatten_cons, List.cons_append, List.mem_cons] at hx ⊢
                exact Or.inr hx
              have hxv : x ≠ v := fun h => hv_not_rest_tail (by simpa [Cs₁, h] using hx)
              obtain ⟨Qx, hDQx, hx_end⟩ := hst.is_path_end x hx_old
              by_cases hix : (idx x).val = iv.val
              · have hQx_eq : Qx = Q := by
                  have h1 : D[(idx x).val] = D[iv.val] := getElem_eq_of_val_eq D hix
                  rw [hDQx, hDQ] at h1; injection h1
                cases hQx_eq
                have hxz : x = z := by
                  rcases hQ_ends with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hx_end with h3 | h3
                  · exact h3.trans h1
                  · exact absurd (h3.trans h2) hxv
                  · exact absurd (h3.trans h1) hxv
                  · exact h3.trans h2
                refine ⟨Q', ?_, Or.inl (hxz.trans hQ'_fst.symm)⟩
                exact getElem_set_eq_of_val_eq D iv (Piece.path Q') (idx₁ x) hix
              · refine ⟨Qx, ?_, hx_end⟩
                dsimp only [D₁, idx₁]; rw [List.getElem_set_ne (Ne.symm hix)]; exact hDQx
            · intro ch hc' k hk
              have hstep_old : ∃ Qk : PathPiece G,
                  D[(idx (ch[k]'(by omega))).val] = Piece.path Qk ∧
                    IsFirstStepFrom Qk p (ch[k]'(by omega)) (ch[k + 1]'hk) := by
                rcases List.mem_cons.mp hc' with rfl | hc'_t
                · have h := hst.step_valid (v :: u :: rest') (by simp) (k + 1) (by simpa using hk)
                  simpa using h
                · exact hst.step_valid ch (by simp [hc'_t]) k hk
              obtain ⟨Qk, hDQk, hstepk⟩ := hstep_old
              have hck_mem : (ch[k]'(by omega)) ∈ Cs₁.flatten :=
                List.mem_flatten.mpr ⟨ch, hc', List.getElem_mem (by omega)⟩
              have hck_ne_v : (ch[k]'(by omega)) ≠ v := fun h => hv_not_rest_tail (by simpa [Cs₁, h] using hck_mem)
              by_cases hik : (idx (ch[k]'(by omega))).val = iv.val
              · have hQk_eq : Qk = Q := by
                  have h1 : D[(idx (ch[k]'(by omega))).val] = D[iv.val] := getElem_eq_of_val_eq D hik
                  rw [hDQk, hDQ] at h1; injection h1
                cases hQk_eq
                obtain ⟨Qke, hDQke, hck_end⟩ := hst.is_path_end (ch[k]'(by omega)) (by
                  simp only [Cs₁, List.flatten_cons, List.cons_append, List.mem_cons] at hck_mem ⊢
                  exact Or.inr hck_mem)
                have hQke_eq : Qke = Q := by
                  have h1 : D[(idx (ch[k]'(by omega))).val] = D[iv.val] := getElem_eq_of_val_eq D hik
                  rw [hDQke, hDQ] at h1; injection h1
                cases hQke_eq
                have hck_z : (ch[k]'(by omega)) = z := by
                  rcases hQ_ends with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hck_end with h3 | h3
                  · exact h3.trans h1
                  · exact absurd (h3.trans h2) hck_ne_v
                  · exact absurd (h3.trans h1) hck_ne_v
                  · exact h3.trans h2
                refine ⟨Q', ?_, ?_⟩
                · exact getElem_set_eq_of_val_eq D iv (Piece.path Q') (idx₁ (ch[k]'(by omega))) hik
                · rw [hck_z]; exact hQ'_other (ch[k + 1]'hk) (hck_z ▸ hstepk)
              · refine ⟨Qk, ?_, hstepk⟩
                dsimp only [D₁, idx₁]; rw [List.getElem_set_ne (Ne.symm hik)]; exact hDQk
            · intro ch hc' s hs
              have hsink_old : ∃ Qs : PathPiece G,
                  D[(idx s).val] = Piece.path Qs ∧
                  (p ∉ Qs.walk.support ∨
                    (((Qs.fst = p ∧ Qs.snd = s) ∨ (Qs.fst = s ∧ Qs.snd = p)) ∧
                      s(p, s) ∉ Qs.walk.toSubgraph.edgeSet)) := by
                rcases List.mem_cons.mp hc' with rfl | hc'_t
                · exact hst.sink_valid (v :: u :: rest') (by simp) s (by simpa using hs)
                · exact hst.sink_valid ch (by simp [hc'_t]) s hs
              obtain ⟨Qs, hDQs, hsink_s⟩ := hsink_old
              -- `idx s` CANNOT equal `iv`, because `p` is INTERNAL in `Q`!
              have his_ne : (idx s).val ≠ iv.val := by
                intro hEq
                have hQs_eq : Qs = Q := by
                  have h1 : D[(idx s).val] = D[iv.val] := getElem_eq_of_val_eq D hEq
                  rw [hDQs, hDQ] at h1; injection h1
                cases hQs_eq
                rcases hsink_s with hp_not | ⟨hends_ps, _⟩
                · exact hp_not (isFirstStepFrom_mem_support hstep)
                · have hp_ne_v : p ≠ v := hadj_v.ne
                  have hs_mem : s ∈ Cs₁.flatten :=
                    List.mem_flatten.mpr ⟨ch, hc', List.mem_of_getLast? hs⟩
                  have hp_ne_z : p ≠ z := by
                    rcases hQ_ends with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hends_ps with ⟨h3, h4⟩ | ⟨h3, h4⟩
                    · have hsv : s = v := h4.symm.trans h2
                      exact absurd (by simpa [Cs₁, hsv] using hs_mem) hv_not_rest_tail
                    · exact absurd (h2.symm.trans h4) hp_ne_v.symm
                    · exact absurd (h1.symm.trans h3) hp_ne_v.symm
                    · have hsv : s = v := h3.symm.trans h1
                      exact absurd (by simpa [Cs₁, hsv] using hs_mem) hv_not_rest_tail
                  rcases hQ_ends with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hends_ps with ⟨h3, h4⟩ | ⟨h3, h4⟩
                  · exact hp_ne_z (h3.symm.trans h1)
                  · exact hp_ne_v (h4.symm.trans h2)
                  · exact hp_ne_v (h3.symm.trans h1)
                  · exact hp_ne_z (h4.symm.trans h2)
              refine ⟨Qs, ?_, hsink_s⟩
              dsimp only [D₁, idx₁]; rw [List.getElem_set_ne (Ne.symm his_ne)]; exact hDQs
          have hlen₁ : Cs₁.flatten.length ≤ N := by
            simp only [Cs₁, List.flatten_cons, List.length_append, List.length_cons] at hlen ⊢
            omega
          obtain ⟨D', hD'_len, hD'_disj, hD'_union⟩ := ih D₁ idx₁ Cs₁ hlen₁ hst₁
          refine ⟨D', hD'_len.trans hD₁_len, hD'_disj, ?_⟩
          rw [hD'_union, hD₁_union]
          ext e
          simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff,
            chainHeadEdges, Set.mem_ofPred, Cs₁, List.mem_cons]
          constructor
          · rintro ((rfl | ⟨heD, _⟩) | ⟨c', rfl | hc', y, hy, rfl⟩)
            · exact Or.inr ⟨v :: u :: rest', Or.inl rfl, v, rfl, rfl⟩
            · exact Or.inl heD
            · simp only [List.head?_cons, Option.some.injEq] at hy; subst hy
              exact Or.inl hpu_mem_D
            · exact Or.inr ⟨c', Or.inr hc', y, hy, rfl⟩
          · rintro (heD | ⟨c', rfl | hc', y, hy, rfl⟩)
            · by_cases heu : e = s(p, u)
              · subst heu; exact Or.inr ⟨u :: rest', Or.inl rfl, u, rfl, rfl⟩
              · exact Or.inl (Or.inr ⟨heD, heu⟩)
            · simp only [List.head?_cons, Option.some.injEq] at hy; subst hy
              exact Or.inl (Or.inl rfl)
            · exact Or.inr ⟨c', Or.inr hc', y, hy, rfl⟩

/-! ## 4. Partial-Injective Functional Graph → Pairwise-Disjoint Chains -/

/-- Iterate a partial map `step : α → Option α` for `k` steps starting at `x`. -/
def iterOpt {α : Type*} (step : α → Option α) : ℕ → α → Option α
  | 0, x => some x
  | k + 1, x => (iterOpt step k x).bind step

lemma iterOpt_succ_eq_some {α : Type*} (step : α → Option α) (k : ℕ) (x y : α) :
    iterOpt step (k + 1) x = some y ↔ ∃ z, iterOpt step k x = some z ∧ step z = some y := by
  simp only [iterOpt]
  cases iterOpt step k x with
  | none => simp
  | some z => simp

/-- Build the finite chain `[x, step x, ..., sink]` of a partial-injective map on a `Fintype`
starting from a source `x ∉ range step`. -/
def buildChain {α : Type*} (step : α → Option α) : ℕ → α → List α
  | 0, x => [x]
  | k + 1, x =>
    match step x with
    | none => [x]
    | some y => x :: buildChain step k y

lemma buildChain_head? {α : Type*} (step : α → Option α) (k : ℕ) (x : α) :
    (buildChain step k x).head? = some x := by
  cases k with
  | zero => rfl
  | succ k' =>
    dsimp only [buildChain]
    cases step x <;> rfl

lemma buildChain_ne_nil {α : Type*} (step : α → Option α) (k : ℕ) (x : α) :
    buildChain step k x ≠ [] := by
  cases k with
  | zero => simp [buildChain]
  | succ k' =>
    dsimp only [buildChain]
    cases step x <;> simp

lemma buildChain_getElem_iterOpt {α : Type*} (step : α → Option α) :
    ∀ (k : ℕ) (x : α) (j : ℕ) (hj : j < (buildChain step k x).length),
      iterOpt step j x = some (buildChain step k x)[j]
  | 0, x, j, hj => by
    have hj0 : j = 0 := by simp [buildChain] at hj; omega
    subst hj0; simp [buildChain, iterOpt]
  | k + 1, x, j, hj => by
    revert hj
    dsimp only [buildChain]
    cases hst : step x with
    | none =>
      intro hj
      simp only [List.length_singleton] at hj
      have hj0 : j = 0 := by omega
      subst hj0; simp [iterOpt]
    | some y =>
      intro hj
      simp only [List.length_cons] at hj
      cases j with
      | zero => simp [iterOpt]
      | succ j' =>
        simp only [List.getElem_cons_succ]
        have ih := buildChain_getElem_iterOpt step k y j' (by omega)
        have hshift : ∀ (m : ℕ) (a b : α), step a = some b →
            iterOpt step (m + 1) a = iterOpt step m b := by
          intro m a b hab
          induction m with
          | zero => simp [iterOpt, hab]
          | succ m' ihm =>
            simp only [iterOpt] at ihm ⊢
            rw [ihm]
        rw [hshift j' x y hst, ih]

lemma buildChain_step_adj {α : Type*} (step : α → Option α) :
    ∀ (k : ℕ) (x : α) (j : ℕ) (hj : j + 1 < (buildChain step k x).length),
      step (buildChain step k x)[j] = some (buildChain step k x)[j + 1]
  | 0, x, j, hj => by simp [buildChain] at hj
  | k + 1, x, j, hj => by
    have hdef : buildChain step (k + 1) x =
        match step x with | none => [x] | some y => x :: buildChain step k y := rfl
    cases hst : step x with
    | none =>
      rw [hst] at hdef
      simp [hdef] at hj
    | some y =>
      rw [hst] at hdef
      dsimp only at hdef
      have hge : ∀ (i : ℕ) (hi : i < (buildChain step (k + 1) x).length),
          (buildChain step (k + 1) x)[i] =
            (x :: buildChain step k y)[i]'(by rwa [← hdef]) := by
        intro i hi; simp [hdef]
      rw [hge j (by omega), hge (j + 1) hj]
      have hj' : j + 1 < (x :: buildChain step k y).length := by rwa [← hdef]
      cases j with
      | zero =>
        simp only [List.getElem_cons_zero, List.getElem_cons_succ]
        have hhead := buildChain_head? step k y
        obtain ⟨as, hc⟩ := List.head?_eq_some_iff.mp hhead
        have h0 : (buildChain step k y)[0]'(by simp [hc]) = y := by simp [hc]
        rw [h0]; exact hst
      | succ j' =>
        simp only [List.getElem_cons_succ]
        exact buildChain_step_adj step k y j' (by simp only [List.length_cons] at hj'; omega)

lemma buildChain_last_none {α : Type*} (step : α → Option α) :
    ∀ (k : ℕ) (x : α), (buildChain step k x).length ≤ k →
      ∀ s, (buildChain step k x).getLast? = some s → step s = none
  | 0, x, hlen, _, _ => by simp [buildChain] at hlen
  | k + 1, x, hlen, s, hs => by
    dsimp only [buildChain] at hlen hs
    cases hst : step x with
    | none =>
      simp only [hst, List.getLast?_singleton, Option.some.injEq] at hs
      subst hs; exact hst
    | some y =>
      simp only [hst, List.length_cons] at hlen
      simp only [hst] at hs
      have hne := buildChain_ne_nil step k y
      have hlast : (x :: buildChain step k y).getLast? = (buildChain step k y).getLast? := by
        cases hc : buildChain step k y with
        | nil => exact absurd hc hne
        | cons a as => simp
      rw [hlast] at hs
      exact buildChain_last_none step k y (by omega) s hs

/-- Strong-induction orbit lemma: orbits of distinct sources under a partial-injective map are
pairwise disjoint and each orbit is injective! -/
lemma iterOpt_disjoint_of_sources {α : Type*} (step : α → Option α) (S : Set α)
    (hinj : ∀ a b c : α, step a = some c → step b = some c → a = b)
    (hsrc : ∀ y ∈ S, ∀ a : α, step a ≠ some y) :
    ∀ (k₁ k₂ : ℕ) (y₁ y₂ : α) (z : α),
      y₁ ∈ S → y₂ ∈ S →
      iterOpt step k₁ y₁ = some z → iterOpt step k₂ y₂ = some z →
      y₁ = y₂ ∧ k₁ = k₂ := by
  have hmain : ∀ m : ℕ, ∀ k₁ k₂ y₁ y₂ z,
      k₁ + k₂ = m → y₁ ∈ S → y₂ ∈ S →
      iterOpt step k₁ y₁ = some z → iterOpt step k₂ y₂ = some z →
      y₁ = y₂ ∧ k₁ = k₂ := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro k₁ k₂ y₁ y₂ z hm hy1 hy2 h1 h2
      cases k₁ with
      | zero =>
        cases k₂ with
        | zero =>
          simp only [iterOpt, Option.some.injEq] at h1 h2
          exact ⟨h1.trans h2.symm, rfl⟩
        | succ k₂' =>
          simp only [iterOpt, Option.some.injEq] at h1; subst h1
          obtain ⟨a, _, ha⟩ := (iterOpt_succ_eq_some step k₂' y₂ y₁).mp h2
          exact absurd ha (hsrc y₁ hy1 a)
      | succ k₁' =>
        cases k₂ with
        | zero =>
          simp only [iterOpt, Option.some.injEq] at h2; subst h2
          obtain ⟨a, _, ha⟩ := (iterOpt_succ_eq_some step k₁' y₁ y₂).mp h1
          exact absurd ha (hsrc y₂ hy2 a)
        | succ k₂' =>
          obtain ⟨a₁, ha1_it, ha1_st⟩ := (iterOpt_succ_eq_some step k₁' y₁ z).mp h1
          obtain ⟨a₂, ha2_it, ha2_st⟩ := (iterOpt_succ_eq_some step k₂' y₂ z).mp h2
          have ha_eq : a₁ = a₂ := hinj a₁ a₂ z ha1_st ha2_st
          subst ha_eq
          obtain ⟨hy, hk⟩ := ih (k₁' + k₂') (by omega) k₁' k₂' y₁ y₂ a₁ rfl hy1 hy2 ha1_it ha2_it
          exact ⟨hy, by omega⟩
  exact fun k₁ k₂ y₁ y₂ z => hmain (k₁ + k₂) k₁ k₂ y₁ y₂ z rfl

lemma buildChain_nodup_and_len_le {α : Type*} [Fintype α]
    (step : α → Option α) (S : Set α)
    (hinj : ∀ a b c : α, step a = some c → step b = some c → a = b)
    (hsrc : ∀ y ∈ S, ∀ a : α, step a ≠ some y)
    (y : α) (hy : y ∈ S) :
    (buildChain step (Fintype.card α) y).Nodup ∧
    (buildChain step (Fintype.card α) y).length ≤ Fintype.card α := by
  have hnd : (buildChain step (Fintype.card α) y).Nodup := by
    rw [List.nodup_iff_injective_getElem]
    intro i j hij
    have h1 := buildChain_getElem_iterOpt step (Fintype.card α) y i.val i.isLt
    have h2 := buildChain_getElem_iterOpt step (Fintype.card α) y j.val j.isLt
    have h1' : iterOpt step i.val y = some (buildChain step (Fintype.card α) y)[j.val] := by
      simpa [hij] using h1
    exact Fin.ext (iterOpt_disjoint_of_sources step S hinj hsrc i.val j.val y y _ hy hy h1' h2).2
  exact ⟨hnd, hnd.length_le_card⟩

/-! ## 5. Local Multi-Pivot Absorption (`multi_pivot_absorb_local`) -/

/-- **Theorem (`multi_pivot_absorb_local`):**
Given `D : List (Piece G)` pairwise edge-disjoint, pivot `p : V`, and a subset `Ep : Finset V`
of uncovered `G`-neighbors of `p` (`∀ y ∈ Ep, G.Adj p y ∧ s(p, y) ∉ pieceEdgeUnion D`),
if EVERY `G`-neighbor `w` of `p` is an endpoint of at least one `Piece.path` in `D`,
then there exists `D' : List (Piece G)` of the **EXACT SAME LENGTH** (`D'.length = D.length`)
absorbing ALL edges `{s(p, y) | y ∈ Ep}`! -/
theorem multi_pivot_absorb_local {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V}
    (D : List (Piece G)) (hDisj : PiecePairwiseDisj D) (p : V)
    (Ep : Finset V)
    (hEp_adj : ∀ y ∈ Ep, G.Adj p y)
    (hEp_uncov : ∀ y ∈ Ep, s(p, y) ∉ pieceEdgeUnion D)
    (hNbr_end : ∀ w : V, G.Adj p w →
      ∃ (i : Fin D.length) (Q : PathPiece G), D[i.val] = Piece.path Q ∧ (w = Q.fst ∨ w = Q.snd)) :
    ∃ D' : List (Piece G),
      D'.length = D.length ∧
      PiecePairwiseDisj D' ∧
      pieceEdgeUnion D' = pieceEdgeUnion D ∪ {e | ∃ y ∈ Ep, e = s(p, y)} := by
  classical
  -- Step 1: Choose one index `idx0 w : Fin D.length` for every neighbor `w ∈ N_G(p)`!
  let Np := {w : V // G.Adj p w}
  have hQ0 : ∀ w : Np, ∃ (i : Fin D.length) (Q : PathPiece G),
      D[i.val] = Piece.path Q ∧ (w.val = Q.fst ∨ w.val = Q.snd) := fun w => hNbr_end w.val w.property
  let idxNp : Np → Fin D.length := fun w => Classical.choose (hQ0 w)
  let QNp : Np → PathPiece G := fun w => Classical.choose (Classical.choose_spec (hQ0 w))
  have hQNp_spec : ∀ w : Np, D[(idxNp w).val] = Piece.path (QNp w) ∧
      (w.val = (QNp w).fst ∨ w.val = (QNp w).snd) := fun w =>
    Classical.choose_spec (Classical.choose_spec (hQ0 w))
  -- Step 2: Build the partial-injective map `step : Np → Option Np`!
  -- - `p ∉ (QNp w).walk.support` → `none` (Type-1 Good Sink)
  -- - `p = fst ∨ p = snd`:
  --     - `s(p, w) ∈ (QNp w).edgeSet` → `some w` (self-loop, unreachable from `Ep`!)
  --     - `s(p, w) ∉ (QNp w).edgeSet` → `none` (Type-2 Good Sink!)
  -- - `p` internal in `QNp w` → `some ⟨u, hadj⟩` where `IsFirstStepFrom (QNp w) p w u`!
  have hstep_exists : ∀ w : Np,
      ∃ o : Option Np,
        (o = none →
          p ∉ (QNp w).walk.support ∨
            ((((QNp w).fst = p ∧ (QNp w).snd = w.val) ∨ ((QNp w).fst = w.val ∧ (QNp w).snd = p)) ∧
              s(p, w.val) ∉ (QNp w).walk.toSubgraph.edgeSet)) ∧
        (∀ u : Np, o = some u →
          (s(p, u.val) ∈ (QNp w).walk.toSubgraph.edgeSet ∧
            (((p = (QNp w).fst ∨ p = (QNp w).snd) ∧ u = w) ∨
             (p ≠ (QNp w).fst ∧ p ≠ (QNp w).snd ∧ IsFirstStepFrom (QNp w) p w.val u.val)))) := by
    intro w
    by_cases hp_sup : p ∈ (QNp w).walk.support
    · by_cases hp_end : p = (QNp w).fst ∨ p = (QNp w).snd
      · by_cases hpw_e : s(p, w.val) ∈ (QNp w).walk.toSubgraph.edgeSet
        · refine ⟨some w, fun h => absurd h (Option.some_ne_none _), fun u hu => ?_⟩
          injection hu with hu'; subst hu'
          exact ⟨hpw_e, Or.inl ⟨hp_end, rfl⟩⟩
        · refine ⟨none, fun _ => Or.inr ⟨?_, hpw_e⟩, fun _ h => absurd h.symm (Option.some_ne_none _)⟩
          have hpw_ne : p ≠ w.val := w.property.ne
          rcases hp_end with h1 | h1 <;> rcases (hQNp_spec w).2 with h2 | h2
          · exact absurd (h1.trans h2.symm) hpw_ne
          · exact Or.inl ⟨h1.symm, h2.symm⟩
          · exact Or.inr ⟨h2.symm, h1.symm⟩
          · exact absurd (h1.trans h2.symm) hpw_ne
      · push Not at hp_end
        obtain ⟨u, hstep⟩ := exists_isFirstStepFrom (QNp w)
          (hQNp_spec w).2 hp_sup w.property.ne
        have hpu_e : s(p, u) ∈ (QNp w).walk.toSubgraph.edgeSet := isFirstStepFrom_edge_mem hstep
        have hpu_adj : G.Adj p u := (QNp w).walk.toSubgraph.edgeSet_subset hpu_e
        refine ⟨some ⟨u, hpu_adj⟩, fun h => absurd h (Option.some_ne_none _), fun u' hu' => ?_⟩
        injection hu' with heq; subst heq
        exact ⟨hpu_e, Or.inr ⟨hp_end.1, hp_end.2, hstep⟩⟩
    · exact ⟨none, fun _ => Or.inl hp_sup, fun _ h => absurd h.symm (Option.some_ne_none _)⟩
  let step : Np → Option Np := fun w => Classical.choose (hstep_exists w)
  have hstep_none : ∀ w : Np, step w = none →
      p ∉ (QNp w).walk.support ∨
        ((((QNp w).fst = p ∧ (QNp w).snd = w.val) ∨ ((QNp w).fst = w.val ∧ (QNp w).snd = p)) ∧
          s(p, w.val) ∉ (QNp w).walk.toSubgraph.edgeSet) := fun w =>
    (Classical.choose_spec (hstep_exists w)).1
  have hstep_some : ∀ w u : Np, step w = some u →
      s(p, u.val) ∈ (QNp w).walk.toSubgraph.edgeSet ∧
        (((p = (QNp w).fst ∨ p = (QNp w).snd) ∧ u = w) ∨
         (p ≠ (QNp w).fst ∧ p ≠ (QNp w).snd ∧ IsFirstStepFrom (QNp w) p w.val u.val)) := fun w =>
    (Classical.choose_spec (hstep_exists w)).2
  -- Step 3: Partial injectivity of `step` + `Ep` disjoint from `range step`!
  have hstep_inj : ∀ a b c : Np, step a = some c → step b = some c → a = b := by
    intro a b c ha hb
    obtain ⟨hec_a, hcase_a⟩ := hstep_some a c ha
    obtain ⟨hec_b, hcase_b⟩ := hstep_some b c hb
    have hidx_eq : idxNp a = idxNp b := by
      by_contra hne
      have hd := piecePairwiseDisj_getElem_disjoint hDisj hne
      rw [(hQNp_spec a).1, (hQNp_spec b).1] at hd
      exact Set.disjoint_left.mp hd hec_a hec_b
    have hQ_eq : QNp a = QNp b := by
      have h1 : D[(idxNp a).val] = D[(idxNp b).val] := by
        congr 1; exact congrArg Fin.val hidx_eq
      rw [(hQNp_spec a).1, (hQNp_spec b).1] at h1; injection h1
    rcases hcase_a with ⟨hpa, hca⟩ | ⟨hpa1, hpa2, hsa⟩
    · rcases hcase_b with ⟨_, hcb⟩ | ⟨hpb1, hpb2, _⟩
      · exact hca.symm.trans hcb
      · rw [hQ_eq] at hpa; rcases hpa with h | h
        · exact absurd h hpb1
        · exact absurd h hpb2
    · rcases hcase_b with ⟨hpb, _⟩ | ⟨_, _, hsb⟩
      · rw [← hQ_eq] at hpb; rcases hpb with h | h
        · exact absurd h hpa1
        · exact absurd h hpa2
      · rw [hQ_eq] at hsa
        exact Subtype.ext (isFirstStepFrom_same_path_eq hsa hsb)
  let S : Set Np := {w : Np | w.val ∈ Ep}
  have hS_src : ∀ y ∈ S, ∀ a : Np, step a ≠ some y := by
    intro y hy a ha
    have he := (hstep_some a y ha).1
    have hmem : s(p, y.val) ∈ pieceEdgeUnion D :=
      Set.mem_iUnion₂.mpr ⟨D[(idxNp a).val], List.getElem_mem (idxNp a).isLt, by
        rw [(hQNp_spec a).1]; exact he⟩
    exact hEp_uncov y.val hy hmem
  -- Step 4: Build pairwise-disjoint chains `Cs` starting from `Ep`!
  -- First handle empty `Ep` (so `D` can be empty without needing `Fin D.length` default!)
  by_cases hEp_empty : Ep = ∅
  · subst hEp_empty
    refine ⟨D, rfl, hDisj, ?_⟩
    ext e; simp
  · obtain ⟨y₀, hy₀⟩ := Finset.nonempty_iff_ne_empty.mpr hEp_empty
    let iDefault : Fin D.length := idxNp ⟨y₀, hEp_adj y₀ hy₀⟩
    let idx : V → Fin D.length := fun v =>
      if h : G.Adj p v then idxNp ⟨v, h⟩ else iDefault
    let EpNp : List Np :=
      Ep.toList.attach.map (fun ⟨y, hy⟩ => ⟨y, hEp_adj y (Finset.mem_toList.mp hy)⟩)
    have hEpNp_nodup : EpNp.Nodup := by
      refine List.Nodup.map ?_ (List.nodup_attach.mpr (Finset.nodup_toList Ep))
      rintro ⟨y₁, hy₁⟩ ⟨y₂, hy₂⟩ h
      exact Subtype.ext (congrArg (fun x : Np => x.val) h)
    have hEpNp_mem_S : ∀ w ∈ EpNp, w ∈ S := by
      intro w hw
      rcases List.mem_map.mp hw with ⟨⟨y, hy⟩, _, rfl⟩
      exact Finset.mem_toList.mp hy
    let K := Fintype.card Np
    let CsNp : List (List Np) := EpNp.map (buildChain step K)
    let Cs : List (List V) := CsNp.map (List.map Subtype.val)
    -- Prove `CsNp.flatten.Nodup`!
    have hCsNp_nodup : CsNp.flatten.Nodup := by
      have hpw_disj : ∀ l : List Np, l.Nodup → (∀ y ∈ l, y ∈ S) →
          (l.map (buildChain step K)).flatten.Nodup := by
        intro l
        induction l with
        | nil => intro _ _; simp
        | cons y t ih =>
          intro hnd hmem
          rw [List.nodup_cons] at hnd
          rw [List.map_cons, List.flatten_cons, List.nodup_append]
          refine ⟨(buildChain_nodup_and_len_le step S hstep_inj hS_src y (hmem y (by simp))).1,
            ih hnd.2 (fun z hz => hmem z (by simp [hz])), ?_⟩
          intro a ha b hb hab
          subst hab
          rw [List.mem_flatten] at hb
          rcases hb with ⟨c', hc', hac'⟩
          rcases List.mem_map.mp hc' with ⟨y', hy', rfl⟩
          rw [List.mem_iff_getElem] at ha hac'
          rcases ha with ⟨j1, hj1, rfl⟩
          rcases hac' with ⟨j2, hj2, heq⟩
          have h1 := buildChain_getElem_iterOpt step K y j1 hj1
          have h2 := buildChain_getElem_iterOpt step K y' j2 hj2
          rw [heq] at h2
          have hy_eq := (iterOpt_disjoint_of_sources step S hstep_inj hS_src j1 j2 y y' _
            (hmem y (by simp)) (hmem y' (by simp [hy'])) h1 h2).1
          exact hnd.1 (hy_eq ▸ hy')
      exact hpw_disj EpNp hEpNp_nodup hEpNp_mem_S
    have hCs_flatten_eq : Cs.flatten = CsNp.flatten.map Subtype.val := by
      dsimp only [Cs]
      induction CsNp with
      | nil => rfl
      | cons c t ih => rw [List.map_cons, List.flatten_cons, List.flatten_cons, List.map_append, ih]
    -- Verify `ValidChainState p D idx Cs`!
    have hidx_val : ∀ w : Np, (idx w.val).val = (idxNp w).val := by
      intro w; dsimp only [idx]; rw [dif_pos w.property]
    have hst : ValidChainState p D idx Cs := by
      refine ⟨hDisj, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro ch hc
        rcases List.mem_map.mp hc with ⟨cNp, hcNp, rfl⟩
        rcases List.mem_map.mp hcNp with ⟨y, _, rfl⟩
        exact mt List.map_eq_nil_iff.mp (buildChain_ne_nil step K y)
      · rw [hCs_flatten_eq]
        exact hCsNp_nodup.map Subtype.val_injective
      · intro v hv
        rw [hCs_flatten_eq, List.mem_map] at hv
        rcases hv with ⟨w, _, rfl⟩
        exact w.property
      · intro ch hc y hy
        rcases List.mem_map.mp hc with ⟨cNp, hcNp, rfl⟩
        rcases List.mem_map.mp hcNp with ⟨w, hw, rfl⟩
        rw [List.head?_map, buildChain_head?] at hy
        simp only [Option.map_some, Option.some.injEq] at hy
        subst hy
        exact hEp_uncov w.val (hEpNp_mem_S w hw)
      · intro v hv
        rw [hCs_flatten_eq, List.mem_map] at hv
        rcases hv with ⟨w, _, rfl⟩
        refine ⟨QNp w, ?_, (hQNp_spec w).2⟩
        exact (getElem_eq_of_val_eq D (hidx_val w)).trans (hQNp_spec w).1
      · intro ch hc k hk
        rcases List.mem_map.mp hc with ⟨cNp, hcNp, rfl⟩
        rcases List.mem_map.mp hcNp with ⟨w, hw, rfl⟩
        simp only [List.length_map] at hk
        simp only [List.getElem_map]
        have hadj_step := buildChain_step_adj step K w k hk
        set w1 : Np := (buildChain step K w)[k]'(by omega)
        set w2 : Np := (buildChain step K w)[k + 1]'hk
        -- Notice `w1 ≠ w2` since `buildChain step K w` is `Nodup`!
        have hnd_c := (buildChain_nodup_and_len_le step S hstep_inj hS_src w (hEpNp_mem_S w hw)).1
        have hw12 : w1 ≠ w2 := by
          intro hEq
          have h1 := buildChain_getElem_iterOpt step K w k (by omega)
          have h2 := buildChain_getElem_iterOpt step K w (k + 1) hk
          have h1' : iterOpt step k w = some w2 := hEq ▸ h1
          have := (iterOpt_disjoint_of_sources step S hstep_inj hS_src k (k + 1) w w w2
            (hEpNp_mem_S w hw) (hEpNp_mem_S w hw) h1' h2).2
          omega
        obtain ⟨_, hcase⟩ := hstep_some w1 w2 hadj_step
        rcases hcase with ⟨_, hEq⟩ | ⟨_, _, hfirst⟩
        · exact absurd hEq.symm hw12
        · refine ⟨QNp w1, ?_, hfirst⟩
          exact (getElem_eq_of_val_eq D (hidx_val w1)).trans (hQNp_spec w1).1
      · intro ch hc s hs
        rcases List.mem_map.mp hc with ⟨cNp, hcNp, rfl⟩
        rcases List.mem_map.mp hcNp with ⟨w, hw, rfl⟩
        rw [List.getLast?_map] at hs
        cases hlast : (buildChain step K w).getLast? with
        | none => rw [hlast] at hs; simp at hs
        | some sNp =>
          rw [hlast] at hs; simp only [Option.map_some, Option.some.injEq] at hs; subst hs
          have hlen_le := (buildChain_nodup_and_len_le step S hstep_inj hS_src w (hEpNp_mem_S w hw)).2
          have hnone := buildChain_last_none step K w hlen_le sNp hlast
          refine ⟨QNp sNp, ?_, hstep_none sNp hnone⟩
          exact (getElem_eq_of_val_eq D (hidx_val sNp)).trans (hQNp_spec sNp).1
    -- Step 5: Execute ALL chains via `execute_chains`!
    obtain ⟨D', hD'_len, hD'_disj, hD'_union⟩ := execute_chains p Cs.flatten.length D idx Cs le_rfl hst
    refine ⟨D', hD'_len, hD'_disj, ?_⟩
    rw [hD'_union]
    congr 1
    ext e
    simp only [chainHeadEdges, Set.mem_ofPred, Cs, CsNp, List.mem_map]
    constructor
    · rintro ⟨_, ⟨_, ⟨w, hw, rfl⟩, rfl⟩, y, hy, rfl⟩
      rw [List.head?_map, buildChain_head?] at hy
      simp only [Option.map_some, Option.some.injEq] at hy; subst hy
      exact ⟨w.val, hEpNp_mem_S w hw, rfl⟩
    · rintro ⟨y, hy, rfl⟩
      let w : Np := ⟨y, hEp_adj y hy⟩
      have hw : w ∈ EpNp := by
        dsimp only [EpNp]
        rw [List.mem_map]
        exact ⟨⟨y, Finset.mem_toList.mpr hy⟩, List.mem_attach _ _, rfl⟩
      refine ⟨(buildChain step K w).map Subtype.val,
        ⟨buildChain step K w, ⟨w, hw, rfl⟩, rfl⟩, y, ?_, rfl⟩
      rw [List.head?_map, buildChain_head?]; rfl

/-! ## 6. Full Proof of Lovász's (1968) Theorem 1 (`lovasz_1968_list` & `lovasz_1968`) -/

/-- **Lovász's (1968) Theorem 1 (List Form):**
Every finite simple graph `G` decomposes into at most `⌊|V| / 2⌋` edge-disjoint simple paths and
simple cycles! -/
theorem lovasz_1968_list {V : Type*} [Fintype V] [DecidableEq V] :
    ∀ (m : ℕ) (G : SimpleGraph V) [DecidableRel G.Adj],
      G.edgeFinset.card ≤ m →
      ∃ D : List (Piece G), IsPieceDecomp G D ∧ D.length ≤ Fintype.card V / 2 := by
  intro m
  induction m with
  | zero =>
    intro G _ hm
    have hemp : G.edgeSet = ∅ := by
      have h0 : G.edgeFinset = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hm)
      ext e; simp [← SimpleGraph.mem_edgeFinset, h0]
    refine ⟨[], ⟨by simp [PiecePairwiseDisj], ?_⟩, by simp⟩
    rw [hemp]; simp [pieceEdgeUnion]
  | succ m ih =>
    intro G _ hm
    classical
    -- **Case 1:** Every even-degree vertex has degree `0` → apply `lovasz_all_odd_list` to odd vertices!
    by_cases hcase1 : ∀ v : V, Even (G.degree v) → G.degree v = 0
    · let S : Set V := {v : V | Odd (G.degree v)}
      let G_odd : SimpleGraph S := G.induce S
      have hGodd_odd : ∀ x : S, Odd (G_odd.degree x) := by
        intro x
        have hdeg_eq : G_odd.degree x = G.degree x.val := by
          rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
          refine Finset.card_bij (fun y _ => y.val) ?_ ?_ ?_
          · intro y hy
            rw [SimpleGraph.mem_neighborFinset] at hy ⊢
            exact hy
          · intro y₁ _ y₂ _ h; exact Subtype.ext h
          · intro w hw
            rw [SimpleGraph.mem_neighborFinset] at hw
            have hw_odd : Odd (G.degree w) := by
              by_contra hnot
              have h0 := hcase1 w (Nat.not_odd_iff_even.mp hnot)
              have hpos : 0 < G.degree w := by
                rw [← SimpleGraph.card_neighborFinset_eq_degree]
                exact Finset.card_pos.mpr ⟨x.val, (G.mem_neighborFinset _ _).mpr hw.symm⟩
              omega
            exact ⟨⟨w, hw_odd⟩, (G_odd.mem_neighborFinset _ _).mpr hw, rfl⟩
        rw [hdeg_eq]; exact x.property
      obtain ⟨L, hL_decomp, hL_len, _⟩ := lovasz_all_odd_list G_odd hGodd_odd
      let f := indHom G S
      have hf := indHom_injective G S
      let mapP (P : PathPiece G_odd) : Piece G :=
        Piece.path ⟨f P.fst, f P.snd, P.walk.map f, P.isPath.map hf, fun h => P.ne_ends (hf h)⟩
      have hmapP_e : ∀ P : PathPiece G_odd,
          (mapP P).edgeSet = Sym2.map f '' P.walk.toSubgraph.edgeSet := by
        intro P; ext e
        simp only [mapP, Piece.edgeSet, Piece.toSubgraph, Walk.mem_edges_toSubgraph, Walk.edges_map,
          List.mem_map, Set.mem_image]
      refine ⟨L.map mapP, ⟨?_, ?_⟩, ?_⟩
      · rw [PiecePairwiseDisj, List.pairwise_map]
        refine hL_decomp.1.imp fun {P Q} hPQ => ?_
        rw [hmapP_e P, hmapP_e Q]
        exact Set.disjoint_image_of_injective (sym2_map_injective hf) hPQ
      · ext e
        simp only [pieceEdgeUnion, Set.mem_iUnion, List.mem_map, exists_prop]
        constructor
        · rintro ⟨_, ⟨P, _, rfl⟩, he⟩
          exact (mapP P).toSubgraph.edgeSet_subset he
        · intro heG
          induction e using Sym2.ind with | _ a b =>
          simp only [SimpleGraph.mem_edgeSet] at heG
          have ha_odd : Odd (G.degree a) := by
            by_contra hnot
            have h0 := hcase1 a (Nat.not_odd_iff_even.mp hnot)
            have hpos : 0 < G.degree a := by
              rw [← SimpleGraph.card_neighborFinset_eq_degree]
              exact Finset.card_pos.mpr ⟨b, (G.mem_neighborFinset _ _).mpr heG⟩
            omega
          have hb_odd : Odd (G.degree b) := by
            by_contra hnot
            have h0 := hcase1 b (Nat.not_odd_iff_even.mp hnot)
            have hpos : 0 < G.degree b := by
              rw [← SimpleGraph.card_neighborFinset_eq_degree]
              exact Finset.card_pos.mpr ⟨a, (G.mem_neighborFinset _ _).mpr heG.symm⟩
            omega
          have he_odd : s((⟨a, ha_odd⟩ : S), ⟨b, hb_odd⟩) ∈ G_odd.edgeSet := heG
          rw [← hL_decomp.2] at he_odd
          simp only [edgeUnion, Set.mem_iUnion, exists_prop] at he_odd
          rcases he_odd with ⟨P, hP, heP⟩
          refine ⟨mapP P, ⟨P, hP, rfl⟩, ?_⟩
          rw [hmapP_e P]
          exact ⟨s(⟨a, ha_odd⟩, ⟨b, hb_odd⟩), heP, rfl⟩
      · rw [List.length_map, hL_len]
        have hcard_le : Fintype.card S ≤ Fintype.card V := Fintype.card_subtype_le _
        omega
    · -- **Case 2:** Exists `w₀` with `Even (G.degree w₀)` and `G.degree w₀ > 0`!
      push Not at hcase1
      obtain ⟨w₀, hw₀_even, hw₀_pos⟩ := hcase1
      have hw₀_nbr : (G.neighborFinset w₀).Nonempty := by
        rw [← Finset.card_pos, SimpleGraph.card_neighborFinset_eq_degree]; omega
      obtain ⟨p, hp_nbr⟩ := hw₀_nbr
      have hp_adj_w₀ : G.Adj p w₀ := ((G.mem_neighborFinset _ _).mp hp_nbr).symm
      let Ep : Finset V := Finset.univ.filter (fun w => G.Adj p w ∧ Even (G.degree w))
      have hw₀_Ep : w₀ ∈ Ep := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp_adj_w₀, hw₀_even⟩
      let Eset : Set (Sym2 V) := {e | ∃ y ∈ Ep, e = s(p, y)}
      let H : SimpleGraph V := delEdges G Eset
      have hH_le : H ≤ G := delEdges_le G Eset
      have hH_card_lt : H.edgeFinset.card < G.edgeFinset.card :=
        card_edgeFinset_delEdges_lt G Eset (e := s(p, w₀)) hp_adj_w₀ ⟨w₀, hw₀_Ep, rfl⟩
      obtain ⟨D_H, hDH_decomp, hDH_len⟩ := ih H (by omega)
      -- Push `D_H` into `G` via `Piece.mapLe hH_le`!
      let D : List (Piece G) := D_H.map (Piece.mapLe hH_le)
      have hD_disj : PiecePairwiseDisj D := piecePairwiseDisj_mapLe hH_le hDH_decomp.1
      have hD_union : pieceEdgeUnion D = H.edgeSet := by
        rw [pieceEdgeUnion_mapLe, hDH_decomp.2]
      -- Check that EVERY `w` with `G.Adj p w` has ODD degree in `H`!
      have hH_deg_odd : ∀ w : V, G.Adj p w → Odd (H.degree w) := by
        intro w hpw
        by_cases hw_even : Even (G.degree w)
        · -- `w ∈ Ep`: ONLY edge `s(p, w)` was deleted at `w`, so `H.degree w = G.degree w - 1` (odd)!
          have hw_Ep : w ∈ Ep := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpw, hw_even⟩
          have hnbr_eq : H.neighborFinset w = (G.neighborFinset w).erase p := by
            ext x
            rw [H.mem_neighborFinset, Finset.mem_erase, G.mem_neighborFinset]
            dsimp only [H, delEdges]
            constructor
            · rintro ⟨hwx, hnot⟩
              refine ⟨?_, hwx⟩
              rintro rfl
              exact hnot ⟨w, hw_Ep, Sym2.eq_swap⟩
            · rintro ⟨hxp, hwx⟩
              refine ⟨hwx, ?_⟩
              rintro ⟨y, _, heq⟩
              simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at heq
              rcases heq with ⟨h1, _⟩ | ⟨_, h2⟩
              · exact hpw.ne h1.symm
              · exact hxp h2
          have hdeg_w : H.degree w + 1 = G.degree w := by
            rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree,
                hnbr_eq]
            exact Finset.card_erase_add_one ((G.mem_neighborFinset _ _).mpr hpw.symm)
          rcases hw_even with ⟨k, hk⟩
          exact ⟨k - 1, by omega⟩
        · -- `w ∉ Ep`: NO edge incident to `w` was deleted, so `H.degree w = G.degree w` (odd)!
          have hnbr_eq : H.neighborFinset w = G.neighborFinset w := by
            ext x
            rw [H.mem_neighborFinset, G.mem_neighborFinset]
            dsimp only [H, delEdges]
            constructor
            · exact fun h => h.1
            · intro hwx
              refine ⟨hwx, ?_⟩
              rintro ⟨y, hy, heq⟩
              have hy_even := (Finset.mem_filter.mp hy).2.2
              simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at heq
              rcases heq with ⟨h1, _⟩ | ⟨h1, _⟩
              · exact hpw.ne h1.symm
              · subst h1; exact hw_even hy_even
          have hdeg_w : H.degree w = G.degree w := by
            rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree,
                hnbr_eq]
          rw [hdeg_w]
          exact Nat.not_even_iff_odd.mp hw_even
      -- Apply `multi_pivot_absorb_local` to absorb ALL of `Eset` with ZERO new pieces!
      obtain ⟨D', hD'_len, hD'_disj, hD'_union⟩ :=
        multi_pivot_absorb_local D hD_disj p Ep
          (fun y hy => (Finset.mem_filter.mp hy).2.1)
          (fun y hy hm => by
            rw [hD_union, delEdges_edgeSet] at hm
            exact hm.2 ⟨y, hy, rfl⟩)
          (fun w hpw => exists_path_ending_at_of_odd_deg D hD_disj hD_union (hH_deg_odd w hpw))
      refine ⟨D', ⟨hD'_disj, ?_⟩, ?_⟩
      · rw [hD'_union, hD_union, delEdges_edgeSet]
        ext e
        simp only [Set.mem_union, Set.mem_sdiff, Eset, Set.mem_ofPred]
        constructor
        · rintro (⟨heG, _⟩ | ⟨y, hy, rfl⟩)
          · exact heG
          · exact (Finset.mem_filter.mp hy).2.1
        · intro heG
          by_cases hE : ∃ y ∈ Ep, e = s(p, y)
          · exact Or.inr hE
          · exact Or.inl ⟨heG, hE⟩
      · rw [hD'_len, List.length_map]
        exact hDH_len

/-- **Lovász's (1968) Theorem 1 (Standard `Finset G.Subgraph` Form):**
Every finite simple graph `G` on `V` decomposes into at most `⌊|V| / 2⌋` edge-disjoint simple
paths and simple cycles! -/
theorem lovasz_1968 {V : Type*} [Fintype V] (G : SimpleGraph V) :
    ∃ D : Finset G.Subgraph,
      (∀ H ∈ D, IsPathOrCycle H) ∧
      IsDecomposition G D ∧
      D.card ≤ Fintype.card V / 2 := by
  classical
  obtain ⟨L, ⟨hDisj, hUnion⟩, hLen⟩ := lovasz_1968_list G.edgeFinset.card G le_rfl
  let D : Finset G.Subgraph := (L.map Piece.toSubgraph).toFinset
  refine ⟨D, ?_, ⟨?_, ?_⟩, ?_⟩
  · intro H hH
    rw [List.mem_toFinset, List.mem_map] at hH
    rcases hH with ⟨a, _, rfl⟩
    exact a.isPathOrCycle
  · intro H₁ hH₁ H₂ hH₂ hne
    rw [Finset.mem_coe, List.mem_toFinset, List.mem_map] at hH₁ hH₂
    rcases hH₁ with ⟨a₁, ha₁, rfl⟩
    rcases hH₂ with ⟨a₂, ha₂, rfl⟩
    have ha_ne : a₁ ≠ a₂ := fun h => hne (by subst h; rfl)
    rw [List.mem_iff_getElem] at ha₁ ha₂
    rcases ha₁ with ⟨i₁, hi₁, rfl⟩
    rcases ha₂ with ⟨i₂, hi₂, rfl⟩
    have hi_ne : (⟨i₁, hi₁⟩ : Fin L.length) ≠ ⟨i₂, hi₂⟩ := by
      intro h; exact ha_ne (by cases h; rfl)
    exact piecePairwiseDisj_getElem_disjoint hDisj hi_ne
  · rw [← hUnion]
    ext e
    simp only [Set.mem_iUnion, D, List.mem_toFinset, List.mem_map, pieceEdgeUnion, Piece.edgeSet,
      exists_prop]
    constructor
    · rintro ⟨_, ⟨a, ha, rfl⟩, he⟩; exact ⟨a, ha, he⟩
    · rintro ⟨a, ha, he⟩; exact ⟨a.toSubgraph, ⟨a, ha, rfl⟩, he⟩
  · exact le_trans (List.toFinset_card_le _) (by simpa using hLen)

end Erdos583.C6LovaszFull
