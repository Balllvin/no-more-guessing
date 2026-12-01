import T2Card9AllEven

/-!
# Extended H2/Small-Block Reduction— Unconditional `PTree B` for ALL 2-Connected `|V(B)| = 9, |V_E(B)| = 7` Blocks (ALL `Δ`)

Proves **unconditionally** (`[propext, Classical.choice, Quot.sound]`, zero hypotheses, zero `sorry`):
1. **Universal Middle-Vertex Split Vertex-Insertion Combinator** (`insert_vertex_middle_split_one`,
   `insert_vertex_master_lift`): given a path `P1` ending at `a1 ∈ N(z)` and 3 distinct neighbors
   `x₁, x₂, x₃ ∈ N(z) \ {a1}`, either some `x_k` avoids `P1` (giving a 1-continuation + 2-edge star
   pair) or all three lie on `P1` and splitting `P1` at the middle vertex produces two edge-disjoint
   paths with `endCount z = 0`, `-1` at `a1`, and `+1` at `{x₁, x₂, x₃}` — with **ZERO degree
   assumptions**!
2. **Unconditional `HalfCleanAt B B₀` for `|V_E(B)| = 7` and `|B₀| ≤ 4`** (ALL odd `n`, ALL `Δ`)
   via double pendant-edge attachment reducing to `T2Card9G5.halfCleanAt_of_odd_g5_proper`.
3. **Unconditional `HalfCleanAt B B₀` for ALL proper `B₀ ⊊ V_E(B)` on `|V(B)| = 9, |V_E(B)| = 7`**
   (`halfCleanAt_of_card_nine_g7_proper`, ALL `Δ`).
4. **Unconditional `pTree_of_card_nine_g7`**: EVERY 2-connected `9`-vertex block `B` with
   `|V_E(B)| = 7` (ALL `Δ`) satisfies `PTree B`!
-/

namespace Erdos583.T2Card9G7

open SimpleGraph
open Erdos583.C5BlockReduction
open Erdos583.C5CleanPair
open Erdos583.C5ForestCleanPair
open Erdos583.C5HalfCleanCore
open Erdos583.C5TriFreeCactusPTree
open Erdos583.C3H2BookProofs7And8
open Erdos583.C4FullPTreeCard7
open Erdos583.T2Card7PTree
open Erdos583.T2Card8HalfClean
open Erdos583.T2Card9G5
open Erdos583.T2Card9AllEven

/- ## 1. Reusable Walk Builders & Universal Middle-Vertex Split Lift -/

private def listEdges {α : Type*} : List α → List (Sym2 α)
  | [] => []
  | [_] => []
  | a :: b :: rest => s(a, b) :: listEdges (b :: rest)

private def walkOfCons {α : Type*} {G : SimpleGraph α} :
    (a : α) → (vs : List α) →
    (∀ e ∈ listEdges (a :: vs), e ∈ G.edgeSet) →
    G.Walk a ((a :: vs).getLast (List.cons_ne_nil a vs))
  | _, [], _ => Walk.nil
  | a, b :: rest, hadj =>
    Walk.copy
      (Walk.cons (G.mem_edgeSet.mp (hadj s(a, b) (by simp [listEdges])))
        (walkOfCons b rest (fun e he => hadj e (by simp [listEdges, he]))))
      rfl (List.getLast_cons (List.cons_ne_nil b rest)).symm

private lemma walkOfCons_support {α : Type*} {G : SimpleGraph α} :
    ∀ (a : α) (vs : List α) (h : ∀ e ∈ listEdges (a :: vs), e ∈ G.edgeSet),
      (walkOfCons a vs h).support = a :: vs
  | _, [], _ => rfl
  | a, b :: rest, hadj => by
    unfold walkOfCons
    rw [Walk.support_copy, Walk.support_cons, walkOfCons_support b rest]

private lemma walkOfCons_edges {α : Type*} {G : SimpleGraph α} :
    ∀ (a : α) (vs : List α) (h : ∀ e ∈ listEdges (a :: vs), e ∈ G.edgeSet),
      (walkOfCons a vs h).edges = listEdges (a :: vs)
  | _, [], _ => rfl
  | a, b :: rest, hadj => by
    unfold walkOfCons
    rw [Walk.edges_copy, Walk.edges_cons, walkOfCons_edges b rest]; rfl

private def reversePiece {α : Type*} {G : SimpleGraph α} (P : PathPiece G) : PathPiece G :=
  { fst := P.snd, snd := P.fst, walk := P.walk.reverse,
    isPath := P.isPath.reverse, ne_ends := P.ne_ends.symm }

private lemma reversePiece_edgeSet {α : Type*} {G : SimpleGraph α} (P : PathPiece G) :
    (reversePiece P).walk.toSubgraph.edgeSet = P.walk.toSubgraph.edgeSet := by
  ext e; simp [reversePiece]

private lemma reversePiece_support {α : Type*} {G : SimpleGraph α} (P : PathPiece G) (v : α) :
    v ∈ (reversePiece P).walk.support ↔ v ∈ P.walk.support := by
  simp [reversePiece, Walk.support_reverse]

private def appendSuffixPiece {α : Type*} [DecidableEq α] {G : SimpleGraph α}
    (P : PathPiece G) (suf : List α) (hsuf_ne : suf ≠ [])
    (hsuf_nd : suf.Nodup)
    (hsuf_disj : ∀ x ∈ suf, x ∉ P.walk.support)
    (hadj : ∀ e ∈ listEdges (P.snd :: suf), e ∈ G.edgeSet) : PathPiece G :=
  let w2 := walkOfCons P.snd suf hadj
  let w := Walk.copy (P.walk.append w2) rfl (List.getLast_cons hsuf_ne)
  have hsupp : w.support = P.walk.support ++ suf := by
    rw [Walk.support_copy, Walk.support_append, walkOfCons_support]; simp
  have hnd : w.support.Nodup := by
    rw [hsupp, List.nodup_append]
    exact ⟨P.isPath.support_nodup, hsuf_nd, fun a ha b hb hab => hsuf_disj b hb (hab ▸ ha)⟩
  { fst := P.fst, snd := suf.getLast hsuf_ne, walk := w
    isPath := Walk.IsPath.mk' hnd
    ne_ends := fun h => hsuf_disj _ (List.getLast_mem hsuf_ne) (h ▸ P.walk.start_mem_support) }

private lemma appendSuffixPiece_edgeSet {α : Type*} [DecidableEq α] {G : SimpleGraph α}
    (P : PathPiece G) (suf : List α) (hsuf_ne : suf ≠ [])
    (hsuf_nd : suf.Nodup) (hsuf_disj : ∀ x ∈ suf, x ∉ P.walk.support)
    (hadj : ∀ e ∈ listEdges (P.snd :: suf), e ∈ G.edgeSet) (e : Sym2 α) :
    e ∈ (appendSuffixPiece P suf hsuf_ne hsuf_nd hsuf_disj hadj).walk.toSubgraph.edgeSet ↔
      e ∈ P.walk.toSubgraph.edgeSet ∨ e ∈ listEdges (P.snd :: suf) := by
  simp only [appendSuffixPiece, Walk.mem_edges_toSubgraph, Walk.edges_copy, Walk.edges_append,
    walkOfCons_edges, List.mem_append]

private lemma splitPathAtInternal {α : Type*} [DecidableEq α] {G : SimpleGraph α}
    (P : PathPiece G) {x : α} (hx : x ∈ P.walk.support)
    (hx_fst : x ≠ P.fst) (hx_snd : x ≠ P.snd) :
    ∃ (PA PB : PathPiece G),
      PA.fst = P.fst ∧ PA.snd = x ∧ PB.fst = x ∧ PB.snd = P.snd ∧
      Disjoint PA.walk.toSubgraph.edgeSet PB.walk.toSubgraph.edgeSet ∧
      (∀ e : Sym2 α, e ∈ P.walk.toSubgraph.edgeSet ↔
        e ∈ PA.walk.toSubgraph.edgeSet ∨ e ∈ PB.walk.toSubgraph.edgeSet) ∧
      (∀ v, v ∈ PA.walk.support → v ∈ P.walk.support) ∧
      (∀ v, v ∈ PB.walk.support → v ∈ P.walk.support) ∧
      (∀ v, v ∈ PA.walk.support → v ∈ PB.walk.support → v = x) ∧
      P.walk.support = PA.walk.support ++ PB.walk.support.tail := by
  let wL : G.Walk P.fst x := P.walk.takeUntil x hx
  let wR : G.Walk x P.snd := P.walk.dropUntil x hx
  have hspec : wL.append wR = P.walk := Walk.take_spec P.walk hx
  have hpL : wL.IsPath := P.isPath.takeUntil hx
  have hpR : wR.IsPath := P.isPath.dropUntil hx
  let PA : PathPiece G := { fst := P.fst, snd := x, walk := wL, isPath := hpL, ne_ends := hx_fst.symm }
  let PB : PathPiece G := { fst := x, snd := P.snd, walk := wR, isPath := hpR, ne_ends := hx_snd }
  have hsupp_eq : P.walk.support = PA.walk.support ++ PB.walk.support.tail := by
    conv_lhs => rw [← hspec]
    rw [Walk.support_append]
  have hnd_app : (PA.walk.support ++ PB.walk.support.tail).Nodup := hsupp_eq ▸ P.isPath.support_nodup
  have hdisj_v : ∀ v ∈ PA.walk.support, v ∉ PB.walk.support.tail :=
    fun v hvA hvBt => (List.nodup_append.mp hnd_app).2.2 v hvA v hvBt rfl
  have hRB_cons : PB.walk.support = x :: PB.walk.support.tail := (Walk.cons_tail_support wR).symm
  have hedge_eq : P.walk.edges = PA.walk.edges ++ PB.walk.edges := by
    conv_lhs => rw [← hspec]
    exact Walk.edges_append wL wR
  have hdisj_e : Disjoint PA.walk.toSubgraph.edgeSet PB.walk.toSubgraph.edgeSet := by
    have hnd_e : (PA.walk.edges ++ PB.walk.edges).Nodup := hedge_eq ▸ P.isPath.edges_nodup
    rw [Set.disjoint_left]; intro e heA heB
    rw [Walk.mem_edges_toSubgraph] at heA heB
    exact (List.nodup_append.mp hnd_e).2.2 e heA e heB rfl
  refine ⟨PA, PB, rfl, rfl, rfl, rfl, hdisj_e, ?_, ?_, ?_, ?_, hsupp_eq⟩
  · intro e; simp only [Walk.mem_edges_toSubgraph, hedge_eq, List.mem_append]
  · intro v hv; rw [hsupp_eq]; exact List.mem_append_left _ hv
  · intro v hv
    rw [hRB_cons, List.mem_cons] at hv
    rcases hv with rfl | hv'
    · exact hx
    · rw [hsupp_eq]; exact List.mem_append_right _ hv'
  · intro v hvA hvB
    rw [hRB_cons, List.mem_cons] at hvB
    rcases hvB with rfl | hvB'
    · rfl
    · exact absurd hvB' (hdisj_v v hvA)

/-- Two-edge star piece `[u, z, v]` for distinct neighbors `u ≠ v` of `z`. -/
private def starPairPiece {W : Type*} [DecidableEq W] {B : SimpleGraph W}
    (z u v : W) (huv : u ≠ v) (hzu : B.Adj z u) (hzv : B.Adj z v) : PathPiece B :=
  have hzu' : B.Adj u z := hzu.symm
  have hne_uz : u ≠ z := B.ne_of_adj hzu'
  have hne_vz : v ≠ z := B.ne_of_adj hzv.symm
  have hnd : ([u, z, v] : List W).Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true]
    exact ⟨⟨hne_uz, huv⟩, ⟨hne_vz.symm, not_false⟩⟩
  { fst := u, snd := v
    walk := Walk.cons hzu' (Walk.cons hzv Walk.nil)
    isPath := Walk.IsPath.mk' hnd
    ne_ends := huv }

private lemma starPairPiece_edgeSet {W : Type*} [DecidableEq W] {B : SimpleGraph W}
    (z u v : W) (huv : u ≠ v) (hzu : B.Adj z u) (hzv : B.Adj z v) (e : Sym2 W) :
    e ∈ (starPairPiece z u v huv hzu hzv).walk.toSubgraph.edgeSet ↔ e = s(z, u) ∨ e = s(z, v) := by
  simp [starPairPiece, Sym2.eq_swap, or_comm]

/-- Pair any even-length `Nodup` list `xs` of neighbors of `z` into 2-edge star paths `[u, z, v]`. -/
private lemma pairStarEdges {W : Type*} [DecidableEq W] {B : SimpleGraph W}
    (z : W) (xs : List W) (heven : Even xs.length) (hnd : xs.Nodup)
    (hadj : ∀ x ∈ xs, B.Adj z x) :
    ∃ L : List (PathPiece B),
      PairwiseEdgeDisj L ∧
      (∀ e : Sym2 W, e ∈ edgeUnion L ↔ ∃ x ∈ xs, e = s(z, x)) ∧
      (∀ v : W, endCount L v = if v ∈ xs then 1 else 0) := by
  induction hn : xs.length using Nat.strong_induction_on generalizing xs with
  | h n ih =>
    cases xs with
    | nil =>
      exact ⟨[], List.Pairwise.nil, fun e => by simp [edgeUnion], fun v => by simp [endCount]⟩
    | cons a rest =>
      cases rest with
      | nil =>
        rcases heven with ⟨k, hk⟩; simp at hk; omega
      | cons b tl =>
        have hnd' := hnd
        simp only [List.nodup_cons, List.mem_cons, not_or] at hnd'
        have heven_tl : Even tl.length := by
          rcases heven with ⟨k, hk⟩; simp at hk; exact ⟨k - 1, by omega⟩
        obtain ⟨L_tl, hpd_tl, hu_tl, hec_tl⟩ := ih tl.length (by simp at hn; omega) tl heven_tl hnd'.2.2
          (fun x hx => hadj x (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx))) rfl
        let Q := starPairPiece z a b hnd'.1.1 (hadj a List.mem_cons_self)
          (hadj b (List.mem_cons_of_mem _ List.mem_cons_self))
        have hstar_eq : ∀ u v : W, s(z, u) = s(z, v) → u = v := fun u v h => by
          have hm : u ∈ s(z, v) := h ▸ Sym2.mem_iff.mpr (Or.inr rfl)
          rcases Sym2.mem_iff.mp hm with rfl | rfl
          · have hm2 : v ∈ s(u, u) := h.symm ▸ Sym2.mem_iff.mpr (Or.inr rfl)
            rcases Sym2.mem_iff.mp hm2 with h1 | h1 <;> exact h1.symm
          · rfl
        refine ⟨Q :: L_tl, ?_, ?_, ?_⟩
        · rw [PairwiseEdgeDisj, List.pairwise_cons]
          refine ⟨fun P hP => ?_, hpd_tl⟩
          rw [Set.disjoint_left]; intro e heQ heP
          rcases (hu_tl e).mp (Set.mem_iUnion₂.mpr ⟨P, hP, heP⟩) with ⟨x, hxtl, rfl⟩
          rcases (starPairPiece_edgeSet z a b _ _ _ _).mp heQ with h | h
          · exact hnd'.1.2 (hstar_eq x a h ▸ hxtl)
          · exact hnd'.2.1 (hstar_eq x b h ▸ hxtl)
        · intro e
          simp only [edgeUnion, Set.mem_iUnion, List.mem_cons]
          constructor
          · rintro ⟨P, rfl | hP, heP⟩
            · rcases (starPairPiece_edgeSet z a b _ _ _ e).mp heP with rfl | rfl
              · exact ⟨a, Or.inl rfl, rfl⟩
              · exact ⟨b, Or.inr (Or.inl rfl), rfl⟩
            · rcases (hu_tl e).mp (Set.mem_iUnion₂.mpr ⟨P, hP, heP⟩) with ⟨x, hx, rfl⟩
              exact ⟨x, Or.inr (Or.inr hx), rfl⟩
          · rintro ⟨x, hx, rfl⟩
            rcases hx with rfl | rfl | hxtl
            · exact ⟨Q, Or.inl rfl, (starPairPiece_edgeSet _ _ _ _ _ _ _).mpr (Or.inl rfl)⟩
            · exact ⟨Q, Or.inl rfl, (starPairPiece_edgeSet _ _ _ _ _ _ _).mpr (Or.inr rfl)⟩
            · rcases Set.mem_iUnion₂.mp ((hu_tl _).mpr ⟨x, hxtl, rfl⟩) with ⟨P, hP, heP⟩
              exact ⟨P, Or.inr hP, heP⟩
        · intro v
          rw [endCount_cons, hec_tl v]
          change (if v = a ∨ v = b then 1 else 0) + (if v ∈ tl then 1 else 0) =
            if v ∈ a :: b :: tl then 1 else 0
          by_cases ha : v = a
          · subst ha; simp [hnd'.1.2]
          · by_cases hb : v = b
            · subst hb; simp [hnd'.2.1]
            · simp [ha, hb]

/-- **CORE UNIVERSAL MIDDLE-VERTEX SPLIT LEMMA (`insert_vertex_middle_split_one`):**
Given `z`, a path `P1` avoiding `z` with `a1 ∈ {P1.fst, P1.snd}`, and ANY 3 distinct neighbors
`x₁, x₂, x₃ ∈ N(z) \ {a1}`, replaces `P1` + the 4 star edges `{s(z, a1), s(z, x₁), s(z, x₂), s(z, x₃)}`
by a pairwise edge-disjoint list `L_rep` of 2 paths with:
- `endCount L_rep z = 0`,
- `endCount L_rep a1 = endCount [P1] a1 - 1`,
- `endCount L_rep x = endCount [P1] x + 1` for `x ∈ {x₁, x₂, x₃}`,
- `endCount L_rep v = endCount [P1] v` for all other `v`!
**ZERO degree assumptions, works for ALL `n`, ALL `Δ`!** -/
private lemma insert_vertex_middle_split_one {W : Type*} [DecidableEq W]
    {B : SimpleGraph W} (z : W) (P1 : PathPiece B)
    (hz_av : z ∉ P1.walk.support)
    (a1 x₁ x₂ x₃ : W)
    (ha1_end : a1 = P1.fst ∨ a1 = P1.snd)
    (hnd4 : [a1, x₁, x₂, x₃].Nodup)
    (hadj : ∀ x ∈ ([a1, x₁, x₂, x₃] : List W), B.Adj z x) :
    ∃ L_rep : List (PathPiece B),
      PairwiseEdgeDisj L_rep ∧
      (∀ e : Sym2 W, e ∈ edgeUnion L_rep ↔
        e ∈ P1.walk.toSubgraph.edgeSet ∨ ∃ x ∈ ([a1, x₁, x₂, x₃] : List W), e = s(z, x)) ∧
      (∀ v : W, endCount L_rep v + (if v = a1 then 1 else 0) =
        endCount [P1] v + (if v ∈ ([x₁, x₂, x₃] : List W) then 1 else 0)) := by
  -- Orient `P1` so `P.fst = a1`, `P.snd = b1`
  let P : PathPiece B := if P1.fst = a1 then P1 else reversePiece P1
  have hP_fst : P.fst = a1 := by
    by_cases h : P1.fst = a1
    · have hp : P = P1 := if_pos h; rw [hp]; exact h
    · have hp : P = reversePiece P1 := if_neg h; rw [hp]
      rcases ha1_end with h1 | h2
      · exact absurd h1.symm h
      · exact h2.symm
  have hP_edge : P.walk.toSubgraph.edgeSet = P1.walk.toSubgraph.edgeSet := by
    by_cases h : P1.fst = a1
    · have hp : P = P1 := if_pos h; rw [hp]
    · have hp : P = reversePiece P1 := if_neg h; rw [hp]; exact reversePiece_edgeSet P1
  have hP_supp : ∀ v, v ∈ P.walk.support ↔ v ∈ P1.walk.support := fun v => by
    by_cases h : P1.fst = a1
    · have hp : P = P1 := if_pos h; rw [hp]
    · have hp : P = reversePiece P1 := if_neg h; rw [hp]; exact reversePiece_support P1 v
  have hP_ec : ∀ v, endCount [P] v = endCount [P1] v := fun v => by
    by_cases h : P1.fst = a1
    · have hp : P = P1 := if_pos h; rw [hp]
    · have hp : P = reversePiece P1 := if_neg h
      rw [hp]; simp [endCount, reversePiece, or_comm]
  have hz_avP : z ∉ P.walk.support := fun hm => hz_av ((hP_supp z).mp hm)
  have hnot_z_edge : ∀ e ∈ P.walk.toSubgraph.edgeSet, z ∉ e := fun e he hm => by
    have he' := (Walk.mem_edges_toSubgraph _).mp he
    induction e using Sym2.ind with | _ u v =>
    rcases Sym2.mem_iff.mp hm with rfl | rfl
    · exact hz_avP (Walk.fst_mem_support_of_mem_edges P.walk he')
    · exact hz_avP (Walk.snd_mem_support_of_mem_edges P.walk he')
  have hstar_eq : ∀ u v : W, s(z, u) = s(z, v) → u = v := fun u v h => by
    have hm : u ∈ s(z, v) := h ▸ Sym2.mem_iff.mpr (Or.inr rfl)
    rcases Sym2.mem_iff.mp hm with rfl | rfl
    · have hm2 : v ∈ s(u, u) := h.symm ▸ Sym2.mem_iff.mpr (Or.inr rfl)
      rcases Sym2.mem_iff.mp hm2 with h1 | h1 <;> exact h1.symm
    · rfl
  -- Helper: Case 1 (some `w` among `{x₁, x₂, x₃}` avoids `P`, with other two `u, v`)
  have hcase_avoid : ∀ w u v : W, [a1, w, u, v].Perm [a1, x₁, x₂, x₃] → w ∉ P.walk.support →
      ∃ L_rep : List (PathPiece B),
        PairwiseEdgeDisj L_rep ∧
        (∀ e : Sym2 W, e ∈ edgeUnion L_rep ↔
          e ∈ P1.walk.toSubgraph.edgeSet ∨ ∃ x ∈ ([a1, x₁, x₂, x₃] : List W), e = s(z, x)) ∧
        (∀ t : W, endCount L_rep t + (if t = a1 then 1 else 0) =
          endCount [P1] t + (if t ∈ ([x₁, x₂, x₃] : List W) then 1 else 0)) := by
    intro w u v hperm hw_av
    have hnd_w : [a1, w, u, v].Nodup := hperm.nodup_iff.mpr hnd4
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true] at hnd_w
    have hadj_w : ∀ x ∈ ([a1, w, u, v] : List W), B.Adj z x := fun x hx => hadj x (hperm.subset hx)
    have hzw : z ≠ w := B.ne_of_adj (hadj_w w (by simp))
    let Q1 : PathPiece B := appendSuffixPiece (reversePiece P) [z, w] (by simp) (by simp [hzw])
      (fun x hx hm => by
        rw [reversePiece_support] at hm
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl
        · exact hz_avP hm
        · exact hw_av hm)
      (fun e he => by
        have hr : (reversePiece P).snd = a1 := hP_fst
        rw [hr] at he; simp only [listEdges, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl
        · exact (hadj_w a1 (by simp)).symm
        · exact hadj_w w (by simp))
    let Q2 : PathPiece B := starPairPiece z u v hnd_w.2.2.1
      (hadj_w u (by simp)) (hadj_w v (by simp))
    have hQ1e : ∀ e, e ∈ Q1.walk.toSubgraph.edgeSet ↔
        e ∈ P.walk.toSubgraph.edgeSet ∨ e = s(z, a1) ∨ e = s(z, w) := fun e => by
      dsimp only [Q1]; rw [appendSuffixPiece_edgeSet, reversePiece_edgeSet]
      have hr : (reversePiece P).snd = a1 := hP_fst
      rw [hr]; simp [listEdges, Sym2.eq_swap]
    have hQ2e : ∀ e, e ∈ Q2.walk.toSubgraph.edgeSet ↔ e = s(z, u) ∨ e = s(z, v) :=
      starPairPiece_edgeSet z u v _ _ _
    refine ⟨[Q1, Q2], ?_, ?_, ?_⟩
    · rw [PairwiseEdgeDisj, List.pairwise_cons]
      refine ⟨fun Q hQ => ?_, List.pairwise_singleton _ _⟩
      rw [List.mem_singleton.mp hQ, Set.disjoint_left]; intro e he1 he2
      rcases (hQ2e e).mp he2 with rfl | rfl
      · rcases (hQ1e _).mp he1 with hP | h1 | h2
        · exact hnot_z_edge _ hP (Sym2.mem_iff.mpr (Or.inl rfl))
        · exact hnd_w.1.2.1 (hstar_eq _ _ h1).symm
        · exact hnd_w.2.1.1 (hstar_eq _ _ h2).symm
      · rcases (hQ1e _).mp he1 with hP | h1 | h2
        · exact hnot_z_edge _ hP (Sym2.mem_iff.mpr (Or.inl rfl))
        · exact hnd_w.1.2.2 (hstar_eq _ _ h1).symm
        · exact hnd_w.2.1.2 (hstar_eq _ _ h2).symm
    · intro e; rw [← hP_edge]
      simp only [edgeUnion, Set.mem_iUnion, List.mem_cons, List.not_mem_nil, or_false]
      constructor
      · rintro ⟨Q, rfl | rfl, heQ⟩
        · rcases (hQ1e e).mp heQ with hP | rfl | rfl
          · exact Or.inl hP
          · exact Or.inr ⟨a1, Or.inl rfl, rfl⟩
          · exact Or.inr ⟨w, by simpa using hperm.subset (by simp : w ∈ [a1, w, u, v]), rfl⟩
        · rcases (hQ2e e).mp heQ with rfl | rfl
          · exact Or.inr ⟨u, by simpa using hperm.subset (by simp : u ∈ [a1, w, u, v]), rfl⟩
          · exact Or.inr ⟨v, by simpa using hperm.subset (by simp : v ∈ [a1, w, u, v]), rfl⟩
      · rintro (hP | ⟨x, hx, rfl⟩)
        · exact ⟨Q1, Or.inl rfl, (hQ1e _).mpr (Or.inl hP)⟩
        · have hx' : x ∈ [a1, w, u, v] := hperm.symm.subset (by simpa using hx)
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx'
          rcases hx' with rfl | rfl | rfl | rfl
          · exact ⟨Q1, Or.inl rfl, (hQ1e _).mpr (Or.inr (Or.inl rfl))⟩
          · exact ⟨Q1, Or.inl rfl, (hQ1e _).mpr (Or.inr (Or.inr rfl))⟩
          · exact ⟨Q2, Or.inr rfl, (hQ2e _).mpr (Or.inl rfl)⟩
          · exact ⟨Q2, Or.inr rfl, (hQ2e _).mpr (Or.inr rfl)⟩
    · intro t; rw [← hP_ec t]
      have hperm3 : [w, u, v].Perm [x₁, x₂, x₃] := List.Perm.cons_inv hperm
      have hmem3 : (t ∈ ([x₁, x₂, x₃] : List W)) ↔ (t ∈ ([w, u, v] : List W)) := hperm3.mem_iff.symm
      rw [if_congr hmem3 rfl rfl]
      have hQ1f : Q1.fst = P.snd := rfl
      have hQ1s : Q1.snd = w := rfl
      have hQ2f : Q2.fst = u := rfl
      have hQ2s : Q2.snd = v := rfl
      have hsp : ∀ c d : W, c ≠ d → (if t = c ∨ t = d then 1 else 0) = (if t = c then 1 else 0) + (if t = d then 1 else 0) := by
        intro c d hcd; by_cases hc : t = c
        · subst hc; simp [hcd]
        · by_cases hd : t = d
          · subst hd; simp [hcd.symm]
          · simp [hc, hd]
      have hne_Pb : P.snd ≠ w := fun h => hw_av (h ▸ P.walk.end_mem_support)
      have hne_P : P.fst ≠ P.snd := P.ne_ends
      simp only [endCount, List.countP_cons, List.countP_nil, decide_eq_true_eq, hQ1f, hQ1s, hQ2f, hQ2s, hP_fst]
      rw [hsp P.snd w hne_Pb, hsp u v hnd_w.2.2.1, hsp a1 P.snd (hP_fst ▸ hne_P)]
      have h3 : (if t ∈ ([w, u, v] : List W) then 1 else 0) =
          (if t = w then 1 else 0) + (if t = u then 1 else 0) + (if t = v then 1 else 0) := by
        by_cases hw : t = w
        · subst hw; simp [hnd_w.2.1.1, hnd_w.2.1.2]
        · by_cases hu : t = u
          · subst hu; simp [hnd_w.2.2.1, Ne.symm hnd_w.2.1.1]
          · by_cases hv : t = v
            · subst hv; simp [Ne.symm hnd_w.2.1.2, Ne.symm hnd_w.2.2.1]
            · simp [hw, hu, hv]
      omega
  -- Check if any of `x₁, x₂, x₃` avoids `P`
  by_cases h1 : x₁ ∉ P.walk.support
  · exact hcase_avoid x₁ x₂ x₃ (List.Perm.refl _) h1
  · by_cases h2 : x₂ ∉ P.walk.support
    · exact hcase_avoid x₂ x₁ x₃ (List.Perm.cons a1 (List.Perm.swap x₁ x₂ [x₃])) h2
    · by_cases h3 : x₃ ∉ P.walk.support
      · exact hcase_avoid x₃ x₁ x₂ (List.Perm.cons a1
          ((List.Perm.swap x₁ x₃ [x₂]).trans (List.Perm.cons x₁ (List.Perm.swap x₂ x₃ [])))) h3
      · -- Case 2: ALL THREE of `x₁, x₂, x₃` lie in `P.walk.support` → order by `List.idxOf` and split at the middle!
        push Not at h1 h2 h3
        let idx : W → ℕ := fun v => P.walk.support.idxOf v
        have hnd4' := hnd4
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true] at hnd4'
        have hinj : ∀ u v : W, u ∈ P.walk.support → v ∈ P.walk.support → u ≠ v → idx u ≠ idx v := by
          intro u v hu hv huv heq
          have hgetu : P.walk.support[idx u]'(List.idxOf_lt_length_iff.mpr hu) = u :=
            List.getElem_idxOf (List.idxOf_lt_length_iff.mpr hu)
          have hgetv : P.walk.support[idx v]'(List.idxOf_lt_length_iff.mpr hv) = v :=
            List.getElem_idxOf (List.idxOf_lt_length_iff.mpr hv)
          exact huv (by rw [← hgetu, ← hgetv]; congr 1)
        have h12 : idx x₁ ≠ idx x₂ := hinj x₁ x₂ h1 h2 hnd4'.2.1.1
        have h13 : idx x₁ ≠ idx x₃ := hinj x₁ x₃ h1 h3 hnd4'.2.1.2
        have h23 : idx x₂ ≠ idx x₃ := hinj x₂ x₃ h2 h3 hnd4'.2.2.1
        -- Sort `(x₁, x₂, x₃)` into `(y₁, y₂, y₃)` with `idx y₁ < idx y₂ < idx y₃`
        have hsort : ∃ y₁ y₂ y₃ : W, [a1, y₁, y₂, y₃].Perm [a1, x₁, x₂, x₃] ∧
            y₁ ∈ P.walk.support ∧ y₂ ∈ P.walk.support ∧ y₃ ∈ P.walk.support ∧
            idx y₁ < idx y₂ ∧ idx y₂ < idx y₃ := by
          rcases lt_or_gt_of_ne h12 with h12' | h21'
          · rcases lt_or_gt_of_ne h23 with h23' | h32'
            · exact ⟨x₁, x₂, x₃, List.Perm.refl _, h1, h2, h3, h12', h23'⟩
            · rcases lt_or_gt_of_ne h13 with h13' | h31'
              · exact ⟨x₁, x₃, x₂, List.Perm.cons a1 (List.Perm.cons x₁ (List.Perm.swap x₂ x₃ [])),
                  h1, h3, h2, h13', h32'⟩
              · exact ⟨x₃, x₁, x₂, List.Perm.cons a1
                  ((List.Perm.swap x₁ x₃ [x₂]).trans (List.Perm.cons x₁ (List.Perm.swap x₂ x₃ []))),
                  h3, h1, h2, h31', h12'⟩
          · rcases lt_or_gt_of_ne h13 with h13' | h31'
            · exact ⟨x₂, x₁, x₃, List.Perm.cons a1 (List.Perm.swap x₁ x₂ [x₃]),
                h2, h1, h3, h21', h13'⟩
            · rcases lt_or_gt_of_ne h23 with h23' | h32'
              · exact ⟨x₂, x₃, x₁, List.Perm.cons a1
                  ((List.Perm.cons x₂ (List.Perm.swap x₁ x₃ [])).trans (List.Perm.swap x₁ x₂ [x₃])),
                  h2, h3, h1, h23', h31'⟩
              · exact ⟨x₃, x₂, x₁, List.Perm.cons a1
                  ((List.Perm.swap x₂ x₃ [x₁]).trans
                    ((List.Perm.cons x₂ (List.Perm.swap x₁ x₃ [])).trans (List.Perm.swap x₁ x₂ [x₃]))),
                  h3, h2, h1, h32', h21'⟩
        obtain ⟨y₁, y₂, y₃, hperm, hy1s, hy2s, hy3s, hlt12, hlt23⟩ := hsort
        have hnd_y : [a1, y₁, y₂, y₃].Nodup := hperm.nodup_iff.mpr hnd4
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true] at hnd_y
        have hadj_y : ∀ x ∈ ([a1, y₁, y₂, y₃] : List W), B.Adj z x := fun x hx => hadj x (hperm.subset hx)
        -- `y₂ ≠ P.fst` (since `a1 ≠ y₂`) and `y₂ ≠ P.snd` (since `idx y₂ < idx y₃ < P.walk.support.length` and `P.snd` is last!)
        have hy2_fst : y₂ ≠ P.fst := hP_fst ▸ Ne.symm hnd_y.1.2.1
        have hlast_idx : ∀ v ∈ P.walk.support, v = P.snd → idx v = P.walk.support.length - 1 := by
          intro v hv hvs; subst hvs
          have hne_s : P.walk.support ≠ [] := Walk.support_ne_nil P.walk
          have hlast_eq : P.walk.support[P.walk.support.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil hne_s) Nat.zero_lt_one) = P.snd := by
            rw [← List.getLast_eq_getElem]; exact Walk.getLast_support P.walk
          have hlt_v := List.idxOf_lt_length_iff.mpr hv
          have hget_v : P.walk.support[idx P.snd]'hlt_v = P.snd := List.getElem_idxOf hlt_v
          exact (List.Nodup.getElem_inj_iff P.isPath.support_nodup).mp (hget_v.trans hlast_eq.symm)
        have hy2_snd : y₂ ≠ P.snd := fun h => by
          have hlt3 : idx y₃ < P.walk.support.length := List.idxOf_lt_length_iff.mpr hy3s
          have heq2 := hlast_idx y₂ hy2s h
          omega
        have hy1_snd : y₁ ≠ P.snd := fun h => by
          have hlt3 : idx y₃ < P.walk.support.length := List.idxOf_lt_length_iff.mpr hy3s
          have heq1 := hlast_idx y₁ hy1s h
          omega
        obtain ⟨PA, PB, hAf, hAs, hBf, hBs, hABd, hABu, hAsub, hBsub, hABi, hsupp_eq⟩ :=
          splitPathAtInternal P hy2s hy2_fst hy2_snd
        -- Prove `y₃ ∉ PA.walk.support` and `y₁ ∉ PB.walk.support` using `idx` order!
        have hidx_PA : ∀ v ∈ PA.walk.support, idx v < PA.walk.support.length := fun v hv => by
          have h1' : (PA.walk.support ++ PB.walk.support.tail).idxOf v = PA.walk.support.idxOf v :=
            List.idxOf_append_of_mem hv
          change P.walk.support.idxOf v < PA.walk.support.length
          rw [hsupp_eq, h1']; exact List.idxOf_lt_length_iff.mpr hv
        have hidx_y2_eq : idx y₂ = PA.walk.support.length - 1 := by
          have hneA : PA.walk.support ≠ [] := Walk.support_ne_nil PA.walk
          have hy2_inA : y₂ ∈ PA.walk.support := Eq.mp (congrArg (· ∈ PA.walk.support) hAs) PA.walk.end_mem_support
          have hlastA : PA.walk.support[PA.walk.support.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil hneA) Nat.zero_lt_one) = y₂ := by
            rw [← List.getLast_eq_getElem, ← hAs]; exact Walk.getLast_support PA.walk
          have h1' : (PA.walk.support ++ PB.walk.support.tail).idxOf y₂ = PA.walk.support.idxOf y₂ :=
            List.idxOf_append_of_mem hy2_inA
          change P.walk.support.idxOf y₂ = PA.walk.support.length - 1
          rw [hsupp_eq, h1']
          have hltA := List.idxOf_lt_length_iff.mpr hy2_inA
          exact (List.Nodup.getElem_inj_iff PA.isPath.support_nodup).mp ((List.getElem_idxOf (h := hltA)).trans hlastA.symm)
        have hidx_PB_tail : ∀ v ∈ PB.walk.support.tail, PA.walk.support.length ≤ idx v := fun v hv => by
          have hv_notA : v ∉ PA.walk.support := fun hA =>
            (List.nodup_append.mp (hsupp_eq ▸ P.isPath.support_nodup)).2.2 v hA v hv rfl
          have h1' : (PA.walk.support ++ PB.walk.support.tail).idxOf v = PA.walk.support.length + PB.walk.support.tail.idxOf v :=
            List.idxOf_append_of_notMem hv_notA
          change PA.walk.support.length ≤ P.walk.support.idxOf v
          rw [hsupp_eq, h1']; omega
        have hy3_notA : y₃ ∉ PA.walk.support := fun hA => by
          have hlt := hidx_PA y₃ hA; omega
        have hy1_notB : y₁ ∉ PB.walk.support := fun hB => by
          have hRB : PB.walk.support = y₂ :: PB.walk.support.tail := hBf ▸ (Walk.cons_tail_support PB.walk).symm
          rw [hRB, List.mem_cons] at hB
          rcases hB with rfl | ht
          · exact hnd_y.2.1.1 rfl
          · have hge := hidx_PB_tail y₁ ht; omega
        have hzy3 : z ≠ y₃ := B.ne_of_adj (hadj_y y₃ (by simp))
        have hzy1 : z ≠ y₁ := B.ne_of_adj (hadj_y y₁ (by simp))
        let Q1A : PathPiece B := appendSuffixPiece (reversePiece PA) [z, y₃] (by simp) (by simp [hzy3])
          (fun x hx hm => by
            rw [reversePiece_support] at hm
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
            rcases hx with rfl | rfl
            · exact hz_avP (hAsub _ hm)
            · exact hy3_notA hm)
          (fun e he => by
            have hr : (reversePiece PA).snd = a1 := by change PA.fst = a1; rw [hAf, hP_fst]
            rw [hr] at he; simp only [listEdges, List.mem_cons, List.not_mem_nil, or_false] at he
            rcases he with rfl | rfl
            · exact (hadj_y a1 (by simp)).symm
            · exact hadj_y y₃ (by simp))
        let Q1B : PathPiece B := appendSuffixPiece (reversePiece PB) [z, y₁] (by simp) (by simp [hzy1])
          (fun x hx hm => by
            rw [reversePiece_support] at hm
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
            rcases hx with rfl | rfl
            · exact hz_avP (hBsub _ hm)
            · exact hy1_notB hm)
          (fun e he => by
            have hr : (reversePiece PB).snd = y₂ := hBf
            rw [hr] at he; simp only [listEdges, List.mem_cons, List.not_mem_nil, or_false] at he
            rcases he with rfl | rfl
            · exact (hadj_y y₂ (by simp)).symm
            · exact hadj_y y₁ (by simp))
        have hQ1Ae : ∀ e, e ∈ Q1A.walk.toSubgraph.edgeSet ↔
            e ∈ PA.walk.toSubgraph.edgeSet ∨ e = s(z, a1) ∨ e = s(z, y₃) := fun e => by
          dsimp only [Q1A]; rw [appendSuffixPiece_edgeSet, reversePiece_edgeSet]
          have hr : (reversePiece PA).snd = a1 := by change PA.fst = a1; rw [hAf, hP_fst]
          rw [hr]; simp [listEdges, Sym2.eq_swap]
        have hQ1Be : ∀ e, e ∈ Q1B.walk.toSubgraph.edgeSet ↔
            e ∈ PB.walk.toSubgraph.edgeSet ∨ e = s(z, y₂) ∨ e = s(z, y₁) := fun e => by
          dsimp only [Q1B]; rw [appendSuffixPiece_edgeSet, reversePiece_edgeSet]
          have hr : (reversePiece PB).snd = y₂ := hBf
          rw [hr]; simp [listEdges, Sym2.eq_swap]
        refine ⟨[Q1A, Q1B], ?_, ?_, ?_⟩
        · rw [PairwiseEdgeDisj, List.pairwise_cons]
          refine ⟨fun Q hQ => ?_, List.pairwise_singleton _ _⟩
          rw [List.mem_singleton.mp hQ, Set.disjoint_left]; intro e heA heB
          rcases (hQ1Ae e).mp heA with hA | rfl | rfl
          · rcases (hQ1Be e).mp heB with hB | rfl | rfl
            · exact Set.disjoint_left.mp hABd hA hB
            · exact hnot_z_edge _ ((hABu _).mpr (Or.inl hA)) (Sym2.mem_iff.mpr (Or.inl rfl))
            · exact hnot_z_edge _ ((hABu _).mpr (Or.inl hA)) (Sym2.mem_iff.mpr (Or.inl rfl))
          · rcases (hQ1Be _).mp heB with hB | h2 | h1
            · exact hnot_z_edge _ ((hABu _).mpr (Or.inr hB)) (Sym2.mem_iff.mpr (Or.inl rfl))
            · exact hnd_y.1.2.1 (hstar_eq _ _ h2)
            · exact hnd_y.1.1 (hstar_eq _ _ h1)
          · rcases (hQ1Be _).mp heB with hB | h2 | h1
            · exact hnot_z_edge _ ((hABu _).mpr (Or.inr hB)) (Sym2.mem_iff.mpr (Or.inl rfl))
            · exact hnd_y.2.2.1 (hstar_eq _ _ h2).symm
            · exact hnd_y.2.1.2 (hstar_eq _ _ h1).symm
        · intro e; rw [← hP_edge]
          simp only [edgeUnion, Set.mem_iUnion, List.mem_cons, List.not_mem_nil, or_false]
          constructor
          · rintro ⟨Q, rfl | rfl, heQ⟩
            · rcases (hQ1Ae e).mp heQ with hA | rfl | rfl
              · exact Or.inl ((hABu e).mpr (Or.inl hA))
              · exact Or.inr ⟨a1, Or.inl rfl, rfl⟩
              · exact Or.inr ⟨y₃, by simpa using hperm.subset (by simp : y₃ ∈ [a1, y₁, y₂, y₃]), rfl⟩
            · rcases (hQ1Be e).mp heQ with hB | rfl | rfl
              · exact Or.inl ((hABu e).mpr (Or.inr hB))
              · exact Or.inr ⟨y₂, by simpa using hperm.subset (by simp : y₂ ∈ [a1, y₁, y₂, y₃]), rfl⟩
              · exact Or.inr ⟨y₁, by simpa using hperm.subset (by simp : y₁ ∈ [a1, y₁, y₂, y₃]), rfl⟩
          · rintro (hP | ⟨x, hx, rfl⟩)
            · rcases (hABu e).mp hP with hA | hB
              · exact ⟨Q1A, Or.inl rfl, (hQ1Ae e).mpr (Or.inl hA)⟩
              · exact ⟨Q1B, Or.inr rfl, (hQ1Be e).mpr (Or.inl hB)⟩
            · have hx' : x ∈ [a1, y₁, y₂, y₃] := hperm.symm.subset (by simpa using hx)
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hx'
              rcases hx' with rfl | rfl | rfl | rfl
              · exact ⟨Q1A, Or.inl rfl, (hQ1Ae _).mpr (Or.inr (Or.inl rfl))⟩
              · exact ⟨Q1B, Or.inr rfl, (hQ1Be _).mpr (Or.inr (Or.inr rfl))⟩
              · exact ⟨Q1B, Or.inr rfl, (hQ1Be _).mpr (Or.inr (Or.inl rfl))⟩
              · exact ⟨Q1A, Or.inl rfl, (hQ1Ae _).mpr (Or.inr (Or.inr rfl))⟩
        · intro t; rw [← hP_ec t]
          have hperm3 : [y₁, y₂, y₃].Perm [x₁, x₂, x₃] := List.Perm.cons_inv hperm
          have hmem3 : (t ∈ ([x₁, x₂, x₃] : List W)) ↔ (t ∈ ([y₁, y₂, y₃] : List W)) := hperm3.mem_iff.symm
          rw [if_congr hmem3 rfl rfl]
          have hQ1Af : Q1A.fst = y₂ := hAs
          have hQ1As : Q1A.snd = y₃ := rfl
          have hQ1Bf : Q1B.fst = P.snd := hBs
          have hQ1Bs : Q1B.snd = y₁ := rfl
          have hsp : ∀ c d : W, c ≠ d → (if t = c ∨ t = d then 1 else 0) = (if t = c then 1 else 0) + (if t = d then 1 else 0) := by
            intro c d hcd; by_cases hc : t = c
            · subst hc; simp [hcd]
            · by_cases hd : t = d
              · subst hd; simp [hcd.symm]
              · simp [hc, hd]
          simp only [endCount, List.countP_cons, List.countP_nil, decide_eq_true_eq, hQ1Af, hQ1As, hQ1Bf, hQ1Bs, hP_fst]
          rw [hsp y₂ y₃ hnd_y.2.2.1, hsp P.snd y₁ hy1_snd.symm, hsp a1 P.snd (hP_fst ▸ P.ne_ends)]
          have h3 : (if t ∈ ([y₁, y₂, y₃] : List W) then 1 else 0) =
              (if t = y₁ then 1 else 0) + (if t = y₂ then 1 else 0) + (if t = y₃ then 1 else 0) := by
            by_cases h1' : t = y₁
            · subst h1'; simp [hnd_y.2.1.1, hnd_y.2.1.2]
            · by_cases h2' : t = y₂
              · subst h2'; simp [hnd_y.2.2.1, Ne.symm hnd_y.2.1.1]
              · by_cases h3' : t = y₃
                · subst h3'; simp [Ne.symm hnd_y.2.1.2, Ne.symm hnd_y.2.2.1]
                · simp [h1', h2', h3']
          omega

/-- Helper: orient a `PathPiece B` so `.fst = a`. -/
private def orientPieceAt {W : Type*} [DecidableEq W] {B : SimpleGraph W}
    (P : PathPiece B) (a : W) : PathPiece B :=
  if P.fst = a then P else reversePiece P

private lemma orientPieceAt_fst {W : Type*} [DecidableEq W] {B : SimpleGraph W}
    (P : PathPiece B) {a : W} (h : P.fst = a ∨ P.snd = a) : (orientPieceAt P a).fst = a := by
  by_cases h1 : P.fst = a
  · have ho : orientPieceAt P a = P := if_pos h1; rw [ho]; exact h1
  · have ho : orientPieceAt P a = reversePiece P := if_neg h1; rw [ho]
    rcases h with ha | hb
    · exact absurd ha h1
    · exact hb

private lemma orientPieceAt_edgeSet {W : Type*} [DecidableEq W] {B : SimpleGraph W}
    (P : PathPiece B) (a : W) :
    (orientPieceAt P a).walk.toSubgraph.edgeSet = P.walk.toSubgraph.edgeSet := by
  by_cases h1 : P.fst = a
  · have ho : orientPieceAt P a = P := if_pos h1; rw [ho]
  · have ho : orientPieceAt P a = reversePiece P := if_neg h1; rw [ho]; exact reversePiece_edgeSet P

private lemma orientPieceAt_support {W : Type*} [DecidableEq W] {B : SimpleGraph W}
    (P : PathPiece B) (a v : W) :
    v ∈ (orientPieceAt P a).walk.support ↔ v ∈ P.walk.support := by
  by_cases h1 : P.fst = a
  · have ho : orientPieceAt P a = P := if_pos h1; rw [ho]
  · have ho : orientPieceAt P a = reversePiece P := if_neg h1; rw [ho]; exact reversePiece_support P v

private lemma orientPieceAt_endCount {W : Type*} [DecidableEq W] {B : SimpleGraph W}
    (P : PathPiece B) (a v : W) :
    endCount [orientPieceAt P a] v = endCount [P] v := by
  by_cases h1 : P.fst = a
  · have ho : orientPieceAt P a = P := if_pos h1; rw [ho]
  · have ho : orientPieceAt P a = reversePiece P := if_neg h1
    rw [ho]; simp [endCount, reversePiece, or_comm]

/-- Helper: build the `L_cont` block of 1-continuations for `insert_vertex_master_lift`. -/
private lemma build_cont_pieces {W : Type*} [DecidableEq W] {B : SimpleGraph W}
    (z : W) (L_H : List (PathPiece (deleteVertexEdges B z)))
    (hpd_H : PairwiseEdgeDisj L_H)
    (l : List (W × Fin L_H.length × W))
    (hni : (l.map (fun p => p.2.1)).Nodup)
    (hnn : (l.map Prod.fst ++ l.map (fun p => p.2.2)).Nodup)
    (hadj : ∀ p ∈ l, B.Adj z p.1 ∧ B.Adj z p.2.2)
    (hspec : ∀ p ∈ l, ((L_H.get p.2.1).fst = p.1 ∨ (L_H.get p.2.1).snd = p.1) ∧
      p.2.2 ∉ (L_H.get p.2.1).walk.support) :
    ∃ Lc : List (PathPiece B),
      PairwiseEdgeDisj Lc ∧
      (∀ e, e ∈ edgeUnion Lc ↔
        (∃ i ∈ l.map (fun p => p.2.1), e ∈ (L_H.get i).walk.toSubgraph.edgeSet) ∨
        ∃ a ∈ l.map Prod.fst ++ l.map (fun p => p.2.2), e = s(z, a)) ∧
      (∀ v, endCount Lc v + (if v ∈ l.map Prod.fst then 1 else 0) =
        endCount (l.map (fun p => L_H.get p.2.1)) v + (if v ∈ l.map (fun p => p.2.2) then 1 else 0)) := by
  have hdisj_H : ∀ a b : Fin L_H.length, a ≠ b →
      Disjoint (L_H.get a).walk.toSubgraph.edgeSet (L_H.get b).walk.toSubgraph.edgeSet := fun a b hab => by
    have hp2 := List.pairwise_iff_getElem.mp hpd_H
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hab) with hlt | hgt
    · exact hp2 a.1 b.1 a.2 b.2 hlt
    · exact (hp2 b.1 a.1 b.2 a.2 hgt).symm
  have hnot_z_H : ∀ (j : Fin L_H.length) (e : Sym2 W), e ∈ (L_H.get j).walk.toSubgraph.edgeSet → z ∉ e := fun j e he hm => by
    have he' := (Walk.mem_edges_toSubgraph _).mp he
    induction e using Sym2.ind with | _ u v =>
    rcases Sym2.mem_iff.mp hm with rfl | rfl
    · exact not_mem_support_of_deleteVertexEdges (L_H.get j) (Walk.fst_mem_support_of_mem_edges _ he')
    · exact not_mem_support_of_deleteVertexEdges (L_H.get j) (Walk.snd_mem_support_of_mem_edges _ he')
  have hstar_eq : ∀ u v : W, s(z, u) = s(z, v) → u = v := fun u v h => by
    have hm : u ∈ s(z, v) := h ▸ Sym2.mem_iff.mpr (Or.inr rfl)
    rcases Sym2.mem_iff.mp hm with rfl | rfl
    · have hm2 : v ∈ s(u, u) := h.symm ▸ Sym2.mem_iff.mpr (Or.inr rfl)
      rcases Sym2.mem_iff.mp hm2 with h1 | h1 <;> exact h1.symm
    · rfl
  induction l with
  | nil => exact ⟨[], List.Pairwise.nil, fun _ => by simp [edgeUnion], fun _ => by simp [endCount]⟩
  | cons p tl ih =>
    have hni' := List.nodup_cons.mp hni
    have hnn_app := List.nodup_append.mp hnn
    have hnn1 := List.nodup_cons.mp hnn_app.1
    have hnn2 := List.nodup_cons.mp hnn_app.2.1
    have hnn_tl : (tl.map Prod.fst ++ tl.map (fun q => q.2.2)).Nodup :=
      List.nodup_append.mpr ⟨hnn1.2, hnn2.2, fun a ha b hb =>
        hnn_app.2.2 a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb)⟩
    obtain ⟨L_tl, hpd_tl, hu_tl, hec_tl⟩ := ih hni'.2 hnn_tl
      (fun q hq => hadj q (List.mem_cons_of_mem _ hq))
      (fun q hq => hspec q (List.mem_cons_of_mem _ hq))
    have hsp0 := hspec p List.mem_cons_self
    have hadj0 := hadj p List.mem_cons_self
    let P0 := liftPieceToG (L_H.get p.2.1)
    let P := orientPieceAt P0 p.1
    have hPf : P.fst = p.1 := orientPieceAt_fst P0 hsp0.1
    have hz_avP : z ∉ P.walk.support := fun hm =>
      liftPieceToG_v_not_mem (L_H.get p.2.1) ((orientPieceAt_support P0 p.1 z).mp hm)
    have hx_avP : p.2.2 ∉ P.walk.support := fun hm =>
      hsp0.2 ((liftPieceToG_mem_support _ _).mp ((orientPieceAt_support P0 p.1 _).mp hm))
    have hzx : z ≠ p.2.2 := B.ne_of_adj hadj0.2
    let Q0 : PathPiece B := appendSuffixPiece (reversePiece P) [z, p.2.2] (by simp) (by simp [hzx])
      (fun u hu hm => by
        rw [reversePiece_support] at hm
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
        rcases hu with rfl | rfl
        · exact hz_avP hm
        · exact hx_avP hm)
      (fun e he => by
        have hr : (reversePiece P).snd = p.1 := hPf
        rw [hr] at he; simp only [listEdges, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl
        · exact hadj0.1.symm
        · exact hadj0.2)
    have hQ0e : ∀ e, e ∈ Q0.walk.toSubgraph.edgeSet ↔
        e ∈ (L_H.get p.2.1).walk.toSubgraph.edgeSet ∨ e = s(z, p.1) ∨ e = s(z, p.2.2) := fun e => by
      dsimp only [Q0]; rw [appendSuffixPiece_edgeSet, reversePiece_edgeSet, orientPieceAt_edgeSet, liftPieceToG_edgeSet]
      have hr : (reversePiece P).snd = p.1 := hPf
      rw [hr]; simp [listEdges, Sym2.eq_swap]
    refine ⟨Q0 :: L_tl, ?_, ?_, ?_⟩
    · rw [PairwiseEdgeDisj, List.pairwise_cons]
      refine ⟨fun Q hQ => ?_, hpd_tl⟩
      rw [Set.disjoint_left]; intro e he1 he2
      rcases (hu_tl e).mp (Set.mem_iUnion₂.mpr ⟨Q, hQ, he2⟩) with ⟨j, hj, hej⟩ | ⟨b, hb, rfl⟩
      · rcases (hQ0e e).mp he1 with hi | rfl | rfl
        · exact Set.disjoint_left.mp (hdisj_H p.2.1 j (fun h => hni'.1 (by dsimp only; rw [h]; exact hj))) hi hej
        · exact hnot_z_H j _ hej (Sym2.mem_iff.mpr (Or.inl rfl))
        · exact hnot_z_H j _ hej (Sym2.mem_iff.mpr (Or.inl rfl))
      · rcases (hQ0e _).mp he1 with hi | h1 | h2
        · exact hnot_z_H p.2.1 _ hi (Sym2.mem_iff.mpr (Or.inl rfl))
        · rcases List.mem_append.mp hb with hbf | hbs
          · exact hnn1.1 (by rw [← hstar_eq b p.1 h1]; exact hbf)
          · exact hnn_app.2.2 p.1 List.mem_cons_self b (List.mem_cons_of_mem _ hbs) (hstar_eq b p.1 h1).symm
        · rcases List.mem_append.mp hb with hbf | hbs
          · exact hnn_app.2.2 b (List.mem_cons_of_mem _ hbf) p.2.2 List.mem_cons_self (hstar_eq b p.2.2 h2)
          · exact hnn2.1 (by dsimp only; rw [← hstar_eq b p.2.2 h2]; exact hbs)
    · intro e; simp only [edgeUnion, Set.mem_iUnion, List.mem_cons]
      constructor
      · rintro ⟨Q, rfl | hQ, heQ⟩
        · rcases (hQ0e e).mp heQ with hi | rfl | rfl
          · exact Or.inl ⟨p.2.1, List.mem_cons_self, hi⟩
          · exact Or.inr ⟨p.1, List.mem_append_left _ List.mem_cons_self, rfl⟩
          · exact Or.inr ⟨p.2.2, List.mem_append_right _ List.mem_cons_self, rfl⟩
        · rcases (hu_tl e).mp (Set.mem_iUnion₂.mpr ⟨Q, hQ, heQ⟩) with ⟨j, hj, hej⟩ | ⟨b, hb, rfl⟩
          · exact Or.inl ⟨j, List.mem_cons_of_mem _ hj, hej⟩
          · rcases List.mem_append.mp hb with h1 | h2
            · exact Or.inr ⟨b, List.mem_append_left _ (List.mem_cons_of_mem _ h1), rfl⟩
            · exact Or.inr ⟨b, List.mem_append_right _ (List.mem_cons_of_mem _ h2), rfl⟩
      · rintro (⟨j, hj, hej⟩ | ⟨b, hb, rfl⟩)
        · rcases List.mem_cons.mp hj with rfl | hj'
          · exact ⟨Q0, Or.inl rfl, (hQ0e e).mpr (Or.inl hej)⟩
          · rcases Set.mem_iUnion₂.mp ((hu_tl e).mpr (Or.inl ⟨j, hj', hej⟩)) with ⟨Q, hQ, heQ⟩
            exact ⟨Q, Or.inr hQ, heQ⟩
        · rcases List.mem_append.mp hb with hbf | hbs
          · rcases List.mem_cons.mp hbf with rfl | hbf'
            · exact ⟨Q0, Or.inl rfl, (hQ0e _).mpr (Or.inr (Or.inl rfl))⟩
            · rcases Set.mem_iUnion₂.mp ((hu_tl _).mpr (Or.inr ⟨b, List.mem_append_left _ hbf', rfl⟩)) with ⟨Q, hQ, heQ⟩
              exact ⟨Q, Or.inr hQ, heQ⟩
          · rcases List.mem_cons.mp hbs with rfl | hbs'
            · exact ⟨Q0, Or.inl rfl, (hQ0e _).mpr (Or.inr (Or.inr rfl))⟩
            · rcases Set.mem_iUnion₂.mp ((hu_tl _).mpr (Or.inr ⟨b, List.mem_append_right _ hbs', rfl⟩)) with ⟨Q, hQ, heQ⟩
              exact ⟨Q, Or.inr hQ, heQ⟩
    · intro v; simp only [List.map_cons, endCount_cons]
      have hsp : ∀ c d : W, c ≠ d → (if v = c ∨ v = d then 1 else 0) = (if v = c then 1 else 0) + (if v = d then 1 else 0) := by
        intro c d hcd; by_cases hc : v = c
        · subst hc; simp [hcd]
        · by_cases hd : v = d
          · subst hd; simp [hcd.symm]
          · simp [hc, hd]
      have hne_end : P.snd ≠ p.2.2 := fun h => hx_avP (h ▸ P.walk.end_mem_support)
      have hecP : (if v = P.fst ∨ v = P.snd then 1 else 0) =
          (if v = (L_H.get p.2.1).fst ∨ v = (L_H.get p.2.1).snd then 1 else 0) := by
        have h1 : endCount [P] v = endCount [P0] v := orientPieceAt_endCount P0 p.1 v
        simp only [endCount_cons, P0, liftPieceToG_fst, liftPieceToG_snd] at h1
        simp only [endCount, List.countP_nil] at h1
        by_cases h : v = (L_H.get p.2.1).fst ∨ v = (L_H.get p.2.1).snd
        · simp only [h, ↓reduceIte] at h1 ⊢; omega
        · simp only [h, ↓reduceIte] at h1 ⊢; omega
      have hQ0f : Q0.fst = P.snd := rfl
      have hQ0s : Q0.snd = p.2.2 := rfl
      have hQ0_eq : (if v = Q0.fst ∨ v = Q0.snd then 1 else 0) + (if v = p.1 then 1 else 0) =
          (if v = (L_H.get p.2.1).fst ∨ v = (L_H.get p.2.1).snd then 1 else 0) + (if v = p.2.2 then 1 else 0) := by
        rw [← hecP, hQ0f, hQ0s, hsp P.snd p.2.2 hne_end, hPf, hsp p.1 P.snd (hPf ▸ P.ne_ends)]; omega
      have hf_sp : (if v ∈ p.1 :: tl.map Prod.fst then 1 else 0) =
          (if v = p.1 then 1 else 0) + (if v ∈ tl.map Prod.fst then 1 else 0) := by
        by_cases h : v = p.1
        · subst h; rw [if_pos List.mem_cons_self, if_pos rfl, if_neg hnn1.1]
        · rw [if_neg h, zero_add]; simp only [List.mem_cons, h, false_or]
      have hs_sp : (if v ∈ p.2.2 :: tl.map (fun q => q.2.2) then 1 else 0) =
          (if v = p.2.2 then 1 else 0) + (if v ∈ tl.map (fun q => q.2.2) then 1 else 0) := by
        by_cases h : v = p.2.2
        · subst h; rw [if_pos List.mem_cons_self, if_pos rfl, if_neg hnn2.1]
        · rw [if_neg h, zero_add]; simp only [List.mem_cons, h, false_or]
      have h2 := hec_tl v
      rw [hf_sp, hs_sp]; omega

/-- Helper: build the `L_plain` block of plain extensions for `insert_vertex_master_lift`. -/
private lemma build_plain_pieces {W : Type*} [DecidableEq W] {B : SimpleGraph W}
    (z : W) (L_H : List (PathPiece (deleteVertexEdges B z)))
    (hpd_H : PairwiseEdgeDisj L_H)
    (l : List (W × Fin L_H.length))
    (hni : (l.map Prod.snd).Nodup)
    (hnn : (l.map Prod.fst).Nodup)
    (hadj : ∀ p ∈ l, B.Adj z p.1)
    (hend : ∀ p ∈ l, (L_H.get p.2).fst = p.1 ∨ (L_H.get p.2).snd = p.1) :
    ∃ Lp : List (PathPiece B),
      PairwiseEdgeDisj Lp ∧
      (∀ e, e ∈ edgeUnion Lp ↔
        (∃ i ∈ l.map Prod.snd, e ∈ (L_H.get i).walk.toSubgraph.edgeSet) ∨
        ∃ a ∈ l.map Prod.fst, e = s(z, a)) ∧
      (∀ v, endCount Lp v + (if v ∈ l.map Prod.fst then 1 else 0) =
        endCount (l.map (fun p => L_H.get p.2)) v + (if v = z then l.length else 0)) := by
  have hdisj_H : ∀ a b : Fin L_H.length, a ≠ b →
      Disjoint (L_H.get a).walk.toSubgraph.edgeSet (L_H.get b).walk.toSubgraph.edgeSet := fun a b hab => by
    have hp2 := List.pairwise_iff_getElem.mp hpd_H
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hab) with hlt | hgt
    · exact hp2 a.1 b.1 a.2 b.2 hlt
    · exact (hp2 b.1 a.1 b.2 a.2 hgt).symm
  have hnot_z_H : ∀ (j : Fin L_H.length) (e : Sym2 W), e ∈ (L_H.get j).walk.toSubgraph.edgeSet → z ∉ e := fun j e he hm => by
    have he' := (Walk.mem_edges_toSubgraph _).mp he
    induction e using Sym2.ind with | _ u v =>
    rcases Sym2.mem_iff.mp hm with rfl | rfl
    · exact not_mem_support_of_deleteVertexEdges (L_H.get j) (Walk.fst_mem_support_of_mem_edges _ he')
    · exact not_mem_support_of_deleteVertexEdges (L_H.get j) (Walk.snd_mem_support_of_mem_edges _ he')
  have hstar_eq : ∀ u v : W, s(z, u) = s(z, v) → u = v := fun u v h => by
    have hm : u ∈ s(z, v) := h ▸ Sym2.mem_iff.mpr (Or.inr rfl)
    rcases Sym2.mem_iff.mp hm with rfl | rfl
    · have hm2 : v ∈ s(u, u) := h.symm ▸ Sym2.mem_iff.mpr (Or.inr rfl)
      rcases Sym2.mem_iff.mp hm2 with h1 | h1 <;> exact h1.symm
    · rfl
  induction l with
  | nil => exact ⟨[], List.Pairwise.nil, fun _ => by simp [edgeUnion], fun _ => by simp [endCount]⟩
  | cons p tl ih =>
    have hni' := List.nodup_cons.mp hni
    have hnn' := List.nodup_cons.mp hnn
    obtain ⟨L_tl, hpd_tl, hu_tl, hec_tl⟩ := ih hni'.2 hnn'.2
      (fun q hq => hadj q (List.mem_cons_of_mem _ hq))
      (fun q hq => hend q (List.mem_cons_of_mem _ hq))
    have hend0 := hend p List.mem_cons_self
    have hadj0 := hadj p List.mem_cons_self
    let P0 := liftPieceToG (L_H.get p.2)
    let P := orientPieceAt P0 p.1
    have hPf : P.fst = p.1 := orientPieceAt_fst P0 hend0
    have hz_avP : z ∉ P.walk.support := fun hm =>
      liftPieceToG_v_not_mem (L_H.get p.2) ((orientPieceAt_support P0 p.1 z).mp hm)
    let Q0 : PathPiece B := appendSuffixPiece (reversePiece P) [z] (by simp) (by simp)
      (fun u hu hm => by
        rw [reversePiece_support] at hm
        rw [List.mem_singleton.mp hu] at hm; exact hz_avP hm)
      (fun e he => by
        have hr : (reversePiece P).snd = p.1 := hPf
        rw [hr] at he; simp only [listEdges, List.mem_cons, List.not_mem_nil, or_false] at he
        rw [he]; exact hadj0.symm)
    have hQ0e : ∀ e, e ∈ Q0.walk.toSubgraph.edgeSet ↔
        e ∈ (L_H.get p.2).walk.toSubgraph.edgeSet ∨ e = s(z, p.1) := fun e => by
      dsimp only [Q0]; rw [appendSuffixPiece_edgeSet, reversePiece_edgeSet, orientPieceAt_edgeSet, liftPieceToG_edgeSet]
      have hr : (reversePiece P).snd = p.1 := hPf
      rw [hr]; simp [listEdges, Sym2.eq_swap]
    refine ⟨Q0 :: L_tl, ?_, ?_, ?_⟩
    · rw [PairwiseEdgeDisj, List.pairwise_cons]
      refine ⟨fun Q hQ => ?_, hpd_tl⟩
      rw [Set.disjoint_left]; intro e he1 he2
      rcases (hu_tl e).mp (Set.mem_iUnion₂.mpr ⟨Q, hQ, he2⟩) with ⟨j, hj, hej⟩ | ⟨b, hb, rfl⟩
      · rcases (hQ0e e).mp he1 with hi | rfl
        · exact Set.disjoint_left.mp (hdisj_H p.2 j (fun h => hni'.1 (by rw [h]; exact hj))) hi hej
        · exact hnot_z_H j _ hej (Sym2.mem_iff.mpr (Or.inl rfl))
      · rcases (hQ0e _).mp he1 with hi | h1
        · exact hnot_z_H p.2 _ hi (Sym2.mem_iff.mpr (Or.inl rfl))
        · exact hnn'.1 (by rw [← hstar_eq b p.1 h1]; exact hb)
    · intro e; simp only [edgeUnion, Set.mem_iUnion, List.mem_cons]
      constructor
      · rintro ⟨Q, rfl | hQ, heQ⟩
        · rcases (hQ0e e).mp heQ with hi | rfl
          · exact Or.inl ⟨p.2, List.mem_cons_self, hi⟩
          · exact Or.inr ⟨p.1, List.mem_cons_self, rfl⟩
        · rcases (hu_tl e).mp (Set.mem_iUnion₂.mpr ⟨Q, hQ, heQ⟩) with ⟨j, hj, hej⟩ | ⟨b, hb, rfl⟩
          · exact Or.inl ⟨j, List.mem_cons_of_mem _ hj, hej⟩
          · exact Or.inr ⟨b, List.mem_cons_of_mem _ hb, rfl⟩
      · rintro (⟨j, hj, hej⟩ | ⟨b, hb, rfl⟩)
        · rcases List.mem_cons.mp hj with rfl | hj'
          · exact ⟨Q0, Or.inl rfl, (hQ0e e).mpr (Or.inl hej)⟩
          · rcases Set.mem_iUnion₂.mp ((hu_tl e).mpr (Or.inl ⟨j, hj', hej⟩)) with ⟨Q, hQ, heQ⟩
            exact ⟨Q, Or.inr hQ, heQ⟩
        · rcases List.mem_cons.mp hb with rfl | hb'
          · exact ⟨Q0, Or.inl rfl, (hQ0e _).mpr (Or.inr rfl)⟩
          · rcases Set.mem_iUnion₂.mp ((hu_tl _).mpr (Or.inr ⟨b, hb', rfl⟩)) with ⟨Q, hQ, heQ⟩
            exact ⟨Q, Or.inr hQ, heQ⟩
    · intro v; simp only [List.map_cons, List.length_cons, endCount_cons]
      have hsp : ∀ c d : W, c ≠ d → (if v = c ∨ v = d then 1 else 0) = (if v = c then 1 else 0) + (if v = d then 1 else 0) := by
        intro c d hcd; by_cases hc : v = c
        · subst hc; simp [hcd]
        · by_cases hd : v = d
          · subst hd; simp [hcd.symm]
          · simp [hc, hd]
      have hne_end : P.snd ≠ z := fun h => hz_avP (h ▸ P.walk.end_mem_support)
      have hecP : (if v = P.fst ∨ v = P.snd then 1 else 0) =
          (if v = (L_H.get p.2).fst ∨ v = (L_H.get p.2).snd then 1 else 0) := by
        have h1 : endCount [P] v = endCount [P0] v := orientPieceAt_endCount P0 p.1 v
        simp only [endCount_cons, P0, liftPieceToG_fst, liftPieceToG_snd] at h1
        simp only [endCount, List.countP_nil] at h1
        by_cases h : v = (L_H.get p.2).fst ∨ v = (L_H.get p.2).snd
        · simp only [h, ↓reduceIte] at h1 ⊢; omega
        · simp only [h, ↓reduceIte] at h1 ⊢; omega
      have hQ0f : Q0.fst = P.snd := rfl
      have hQ0s : Q0.snd = z := rfl
      have hQ0_eq : (if v = Q0.fst ∨ v = Q0.snd then 1 else 0) + (if v = p.1 then 1 else 0) =
          (if v = (L_H.get p.2).fst ∨ v = (L_H.get p.2).snd then 1 else 0) + (if v = z then 1 else 0) := by
        rw [← hecP, hQ0f, hQ0s, hsp P.snd z hne_end, hPf, hsp p.1 P.snd (hPf ▸ P.ne_ends)]; omega
      have hf_sp : (if v ∈ p.1 :: tl.map Prod.fst then 1 else 0) =
          (if v = p.1 then 1 else 0) + (if v ∈ tl.map Prod.fst then 1 else 0) := by
        by_cases h : v = p.1
        · subst h; rw [if_pos List.mem_cons_self, if_pos rfl, if_neg hnn'.1]
        · rw [if_neg h, zero_add]; simp only [List.mem_cons, h, false_or]
      have h2 := hec_tl v
      rw [hf_sp]; split_ifs at * <;> omega

/-- **MASTER MIDDLE-VERTEX SPLIT VERTEX-INSERTION LIFT (`insert_vertex_master_lift`):**
Unifies ALL 5 combinators (`e=3, d≥6`; `e=2, d≥5`; `e=4, d=7`; `e=3, d=7` w/ avoid; `e=4, d=8` w/ avoid)! -/
private lemma insert_vertex_master_lift {W : Type*} [Fintype W] [DecidableEq W]
    {B : SimpleGraph W} [DecidableRel B.Adj]
    (z : W) (L_H : List (PathPiece (deleteVertexEdges B z)))
    (hdec_H : IsPathListDecomp (deleteVertexEdges B z) L_H)
    (a1 : W) (i1 : Fin L_H.length)
    (x₁ x₂ x₃ : W)
    (ext_cont : List (W × Fin L_H.length × W))
    (ext_plain : List (W × Fin L_H.length))
    (xs_pair : List W)
    (heven_pair : Even xs_pair.length)
    (hnd_idx : (i1 :: ext_cont.map (fun p => p.2.1) ++ ext_plain.map Prod.snd).Nodup)
    (hnd_nbrs : ([a1, x₁, x₂, x₃] ++
      (ext_cont.map Prod.fst ++ ext_cont.map (fun p => p.2.2)) ++
      ext_plain.map Prod.fst ++ xs_pair).Nodup)
    (hset_nbrs : ([a1, x₁, x₂, x₃] ++
      (ext_cont.map Prod.fst ++ ext_cont.map (fun p => p.2.2)) ++
      ext_plain.map Prod.fst ++ xs_pair).toFinset = B.neighborFinset z)
    (ha1_end : (L_H.get i1).fst = a1 ∨ (L_H.get i1).snd = a1)
    (hcont_spec : ∀ p ∈ ext_cont,
      ((L_H.get p.2.1).fst = p.1 ∨ (L_H.get p.2.1).snd = p.1) ∧
      p.2.2 ∉ (L_H.get p.2.1).walk.support)
    (hplain_end : ∀ p ∈ ext_plain,
      (L_H.get p.2).fst = p.1 ∨ (L_H.get p.2).snd = p.1) :
    let ext_verts : List W := a1 :: ext_cont.map Prod.fst ++ ext_plain.map Prod.fst
    ∃ L : List (PathPiece B),
      IsPathListDecomp B L ∧
      endCount L z = ext_plain.length ∧
      (∀ w ∈ B.neighborFinset z, endCount L w =
        if w ∈ ext_verts then endCount L_H w - 1 else endCount L_H w + 1) ∧
      (∀ w : W, w ≠ z → w ∉ B.neighborFinset z → endCount L w = endCount L_H w) := by
  classical
  let all_nbrs : List W := [a1, x₁, x₂, x₃] ++
    (ext_cont.map Prod.fst ++ ext_cont.map (fun p => p.2.2)) ++ ext_plain.map Prod.fst ++ xs_pair
  have hadj_all : ∀ w ∈ all_nbrs, B.Adj z w := fun w hw =>
    (mem_neighborFinset B z w).mp (hset_nbrs ▸ List.mem_toFinset.mpr hw)
  have hstar_eq : ∀ u v : W, s(z, u) = s(z, v) → u = v := fun u v h => by
    have hm : u ∈ s(z, v) := h ▸ Sym2.mem_iff.mpr (Or.inr rfl)
    rcases Sym2.mem_iff.mp hm with rfl | rfl
    · have hm2 : v ∈ s(u, u) := h.symm ▸ Sym2.mem_iff.mpr (Or.inr rfl)
      rcases Sym2.mem_iff.mp hm2 with h1 | h1 <;> exact h1.symm
    · rfl
  have hnd_n1 := List.nodup_append.mp hnd_nbrs
  have hnd_n2 := List.nodup_append.mp hnd_n1.1
  have hnd_n3 := List.nodup_append.mp hnd_n2.1
  have hnd_i1 := List.nodup_cons.mp hnd_idx
  have hnd_i2 := List.nodup_append.mp hnd_i1.2
  -- 1. Build `L_split`, `L_cont`, `L_plain`, `L_pair`, `L_rest`
  obtain ⟨L_split, hpd_split, hu_split, hec_split⟩ :=
    insert_vertex_middle_split_one z (liftPieceToG (L_H.get i1)) (liftPieceToG_v_not_mem _)
      a1 x₁ x₂ x₃ (by rcases ha1_end with h | h; exact Or.inl h.symm; exact Or.inr h.symm)
      hnd_n3.1 (fun x hx => hadj_all x (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hx))))
  obtain ⟨L_cont, hcont_all⟩ := build_cont_pieces z L_H hdec_H.1 ext_cont hnd_i2.1 hnd_n3.2.1
    (fun p hp => ⟨hadj_all p.1 (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_append_left _ (List.mem_map_of_mem hp))))),
      hadj_all p.2.2 (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_map_of_mem hp)))))⟩)
    hcont_spec
  obtain ⟨L_plain, hplain_all⟩ := build_plain_pieces z L_H hdec_H.1 ext_plain hnd_i2.2.1 hnd_n2.2.1
    (fun p hp => hadj_all p.1 (List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem hp))))
    hplain_end
  obtain ⟨L_pair, hpd_pair, hu_pair, hec_pair⟩ := pairStarEdges z xs_pair heven_pair hnd_n1.2.1
    (fun x hx => hadj_all x (List.mem_append_right _ hx))
  let used_idx : List (Fin L_H.length) := i1 :: ext_cont.map (fun p => p.2.1) ++ ext_plain.map Prod.snd
  let rest_idx : List (Fin L_H.length) := (List.finRange L_H.length).filter (fun j => j ∉ used_idx)
  let L_rest : List (PathPiece B) := rest_idx.map (fun j => liftPieceToG (L_H.get j))
  have hdisj_H : ∀ a b : Fin L_H.length, a ≠ b →
      Disjoint (L_H.get a).walk.toSubgraph.edgeSet (L_H.get b).walk.toSubgraph.edgeSet := fun a b hab => by
    have hp2 := List.pairwise_iff_getElem.mp hdec_H.1
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hab) with hlt | hgt
    · exact hp2 a.1 b.1 a.2 b.2 hlt
    · exact (hp2 b.1 a.1 b.2 a.2 hgt).symm
  have hnot_z_H : ∀ (j : Fin L_H.length) (e : Sym2 W), e ∈ (L_H.get j).walk.toSubgraph.edgeSet → z ∉ e := fun j e he hm => by
    have he' := (Walk.mem_edges_toSubgraph _).mp he
    induction e using Sym2.ind with | _ u v =>
    rcases Sym2.mem_iff.mp hm with rfl | rfl
    · exact not_mem_support_of_deleteVertexEdges (L_H.get j) (Walk.fst_mem_support_of_mem_edges _ he')
    · exact not_mem_support_of_deleteVertexEdges (L_H.get j) (Walk.snd_mem_support_of_mem_edges _ he')
  have hblock_disj : ∀ (I1 I2 : List (Fin L_H.length)) (S1 S2 : List W) (L1 L2 : List (PathPiece B)),
      (∀ i ∈ I1, ∀ j ∈ I2, i ≠ j) →
      (∀ a ∈ S1, ∀ b ∈ S2, a ≠ b) →
      (∀ e ∈ edgeUnion L1, (∃ i ∈ I1, e ∈ (L_H.get i).walk.toSubgraph.edgeSet) ∨ ∃ a ∈ S1, e = s(z, a)) →
      (∀ e ∈ edgeUnion L2, (∃ j ∈ I2, e ∈ (L_H.get j).walk.toSubgraph.edgeSet) ∨ ∃ b ∈ S2, e = s(z, b)) →
      ∀ P ∈ L1, ∀ Q ∈ L2, Disjoint P.walk.toSubgraph.edgeSet Q.walk.toSubgraph.edgeSet := by
    intro I1 I2 S1 S2 L1 L2 hI hS hL1 hL2 P hP Q hQ
    rw [Set.disjoint_left]; intro e heP heQ
    rcases hL1 e (Set.mem_iUnion₂.mpr ⟨P, hP, heP⟩) with ⟨i, hi, hei⟩ | ⟨a, ha, rfl⟩
    · rcases hL2 e (Set.mem_iUnion₂.mpr ⟨Q, hQ, heQ⟩) with ⟨j, hj, hej⟩ | ⟨b, _, rfl⟩
      · exact Set.disjoint_left.mp (hdisj_H i j (hI i hi j hj)) hei hej
      · exact hnot_z_H i _ hei (Sym2.mem_iff.mpr (Or.inl rfl))
    · rcases hL2 _ (Set.mem_iUnion₂.mpr ⟨Q, hQ, heQ⟩) with ⟨j, _, hej⟩ | ⟨b, hb, heq⟩
      · exact hnot_z_H j _ hej (Sym2.mem_iff.mpr (Or.inl rfl))
      · exact hS a ha b hb (hstar_eq a b heq)
  -- 6. Edge union, pairwise disjointness, and endCount of `L_rest`
  have hperm_idx : (used_idx ++ rest_idx).Perm (List.finRange L_H.length) := by
    have hnd_ur : (used_idx ++ rest_idx).Nodup := List.nodup_append.mpr
      ⟨hnd_idx, (List.nodup_finRange _).filter _, fun a ha b hb hab => by
        subst hab; exact (of_decide_eq_true (List.mem_filter.mp hb).2) ha⟩
    exact (List.perm_ext_iff_of_nodup hnd_ur (List.nodup_finRange _)).mpr (fun j => by
      simp only [List.mem_append, rest_idx, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
      exact ⟨fun _ => trivial, fun _ => em (j ∈ used_idx)⟩)
  have hpd_rest : PairwiseEdgeDisj L_rest := by
    rw [PairwiseEdgeDisj, List.pairwise_map]
    have hpw : rest_idx.Pairwise (· ≠ ·) := (List.nodup_finRange _).filter _
    exact hpw.imp (fun {a b} hab => by
      rw [liftPieceToG_edgeSet, liftPieceToG_edgeSet]; exact hdisj_H a b hab)
  have hu_rest : ∀ e, e ∈ edgeUnion L_rest ↔ ∃ i ∈ rest_idx, e ∈ (L_H.get i).walk.toSubgraph.edgeSet := fun e => by
    simp only [edgeUnion, Set.mem_iUnion, L_rest, List.mem_map]
    exact ⟨fun ⟨_, ⟨i, hi, rfl⟩, he⟩ => ⟨i, hi, (liftPieceToG_edgeSet _).symm ▸ he⟩,
      fun ⟨i, hi, he⟩ => ⟨_, ⟨i, hi, rfl⟩, (liftPieceToG_edgeSet _).symm ▸ he⟩⟩
  have hec_rest : ∀ v, endCount L_rest v = endCount (rest_idx.map L_H.get) v := fun v => by
    have haux : ∀ l : List (Fin L_H.length), endCount (l.map (fun j => liftPieceToG (L_H.get j))) v =
        endCount (l.map L_H.get) v := fun l => by
      induction l with
      | nil => simp [endCount]
      | cons a tl ih => simp only [List.map_cons, endCount_cons, liftPieceToG_fst, liftPieceToG_snd]; rw [ih]; rfl
    exact haux rest_idx
  -- 7. Combine all 5 blocks: `L := L_split ++ L_cont ++ L_plain ++ L_pair ++ L_rest`!
  let L : List (PathPiece B) := L_split ++ L_cont ++ L_plain ++ L_pair ++ L_rest
  have hS_split : ∀ e ∈ edgeUnion L_split, (∃ i ∈ [i1], e ∈ (L_H.get i).walk.toSubgraph.edgeSet) ∨
      ∃ a ∈ [a1, x₁, x₂, x₃], e = s(z, a) := fun e he => by
    rcases (hu_split e).mp he with h1 | h2
    · rw [liftPieceToG_edgeSet] at h1; exact Or.inl ⟨i1, List.mem_singleton_self _, h1⟩
    · exact Or.inr h2
  have hS_cont : ∀ e ∈ edgeUnion L_cont,
      (∃ i ∈ ext_cont.map (fun p => p.2.1), e ∈ (L_H.get i).walk.toSubgraph.edgeSet) ∨
      ∃ a ∈ ext_cont.map Prod.fst ++ ext_cont.map (fun p => p.2.2), e = s(z, a) := fun e he => (hcont_all.2.1 e).mp he
  have hS_plain : ∀ e ∈ edgeUnion L_plain,
      (∃ i ∈ ext_plain.map Prod.snd, e ∈ (L_H.get i).walk.toSubgraph.edgeSet) ∨
      ∃ a ∈ ext_plain.map Prod.fst, e = s(z, a) := fun e he => (hplain_all.2.1 e).mp he
  have hS_pair : ∀ e ∈ edgeUnion L_pair,
      (∃ i ∈ ([] : List (Fin L_H.length)), e ∈ (L_H.get i).walk.toSubgraph.edgeSet) ∨
      ∃ a ∈ xs_pair, e = s(z, a) := fun e he => Or.inr ((hu_pair e).mp he)
  have hS_rest : ∀ e ∈ edgeUnion L_rest,
      (∃ i ∈ rest_idx, e ∈ (L_H.get i).walk.toSubgraph.edgeSet) ∨
      ∃ a ∈ ([] : List W), e = s(z, a) := fun e he => Or.inl ((hu_rest e).mp he)
  have hnot_rest_of_used : ∀ i ∈ used_idx, ∀ j ∈ rest_idx, i ≠ j := fun i hi j hj hab => by
    subst hab; exact (of_decide_eq_true (List.mem_filter.mp hj).2) hi
  have hpd_L : PairwiseEdgeDisj L := by
    have hpd12 : PairwiseEdgeDisj (L_split ++ L_cont) := List.pairwise_append.mpr
      ⟨hpd_split, hcont_all.1, hblock_disj _ _ _ _ L_split L_cont
        (fun i hi j hj => by rw [List.mem_singleton.mp hi]; exact fun h => hnd_i1.1 (List.mem_append_left _ (h ▸ hj)))
        hnd_n3.2.2 hS_split hS_cont⟩
    have hpd123 : PairwiseEdgeDisj (L_split ++ L_cont ++ L_plain) := List.pairwise_append.mpr
      ⟨hpd12, hplain_all.1, fun P hP Q hQ => by
        rcases List.mem_append.mp hP with hP1 | hP2
        · exact hblock_disj _ _ _ _ L_split L_plain
            (fun i hi j hj => by rw [List.mem_singleton.mp hi]; exact fun h => hnd_i1.1 (List.mem_append_right _ (h ▸ hj)))
            (fun a ha b hb => hnd_n2.2.2 a (List.mem_append_left _ ha) b hb) hS_split hS_plain P hP1 Q hQ
        · exact hblock_disj _ _ _ _ L_cont L_plain hnd_i2.2.2
            (fun a ha b hb => hnd_n2.2.2 a (List.mem_append_right _ ha) b hb) hS_cont hS_plain P hP2 Q hQ⟩
    have hpd1234 : PairwiseEdgeDisj (L_split ++ L_cont ++ L_plain ++ L_pair) := List.pairwise_append.mpr
      ⟨hpd123, hpd_pair, fun P hP Q hQ => by
        rcases List.mem_append.mp hP with hP12 | hP3
        · rcases List.mem_append.mp hP12 with hP1 | hP2
          · exact hblock_disj _ _ _ _ L_split L_pair (fun _ _ _ h => absurd h (List.not_mem_nil))
              (fun a ha b hb => hnd_n1.2.2 a (List.mem_append_left _ (List.mem_append_left _ ha)) b hb) hS_split hS_pair P hP1 Q hQ
          · exact hblock_disj _ _ _ _ L_cont L_pair (fun _ _ _ h => absurd h (List.not_mem_nil))
              (fun a ha b hb => hnd_n1.2.2 a (List.mem_append_left _ (List.mem_append_right _ ha)) b hb) hS_cont hS_pair P hP2 Q hQ
        · exact hblock_disj _ _ _ _ L_plain L_pair (fun _ _ _ h => absurd h (List.not_mem_nil))
            (fun a ha b hb => hnd_n1.2.2 a (List.mem_append_right _ ha) b hb) hS_plain hS_pair P hP3 Q hQ⟩
    exact List.pairwise_append.mpr ⟨hpd1234, hpd_rest, fun P hP Q hQ => by
      rcases List.mem_append.mp hP with hP123 | hP4
      · rcases List.mem_append.mp hP123 with hP12 | hP3
        · rcases List.mem_append.mp hP12 with hP1 | hP2
          · exact hblock_disj _ _ _ _ L_split L_rest
              (fun i hi j hj => hnot_rest_of_used i (by rw [List.mem_singleton.mp hi]; exact List.mem_cons_self) j hj)
              (fun _ _ _ h => absurd h (List.not_mem_nil)) hS_split hS_rest P hP1 Q hQ
          · exact hblock_disj _ _ _ _ L_cont L_rest
              (fun i hi j hj => hnot_rest_of_used i (List.mem_cons_of_mem _ (List.mem_append_left _ hi)) j hj)
              (fun _ _ _ h => absurd h (List.not_mem_nil)) hS_cont hS_rest P hP2 Q hQ
        · exact hblock_disj _ _ _ _ L_plain L_rest
            (fun i hi j hj => hnot_rest_of_used i (List.mem_cons_of_mem _ (List.mem_append_right _ hi)) j hj)
            (fun _ _ _ h => absurd h (List.not_mem_nil)) hS_plain hS_rest P hP3 Q hQ
      · exact hblock_disj _ _ _ _ L_pair L_rest (fun _ h _ _ => absurd h (List.not_mem_nil))
          (fun _ _ _ h => absurd h (List.not_mem_nil)) hS_pair hS_rest P hP4 Q hQ⟩
  have hu_L : edgeUnion L = B.edgeSet := by
    have hmem_L : ∀ e, e ∈ edgeUnion L ↔
        e ∈ edgeUnion L_split ∨ e ∈ edgeUnion L_cont ∨ e ∈ edgeUnion L_plain ∨
        e ∈ edgeUnion L_pair ∨ e ∈ edgeUnion L_rest := fun e => by
      simp only [L, edgeUnion, Set.mem_iUnion, List.mem_append]
      constructor
      · rintro ⟨P, (((h1 | h2) | h3) | h4) | h5, heP⟩
        · exact Or.inl ⟨P, h1, heP⟩
        · exact Or.inr (Or.inl ⟨P, h2, heP⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨P, h3, heP⟩))
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨P, h4, heP⟩)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨P, h5, heP⟩)))
      · rintro (⟨P, h1, heP⟩ | ⟨P, h2, heP⟩ | ⟨P, h3, heP⟩ | ⟨P, h4, heP⟩ | ⟨P, h5, heP⟩)
        · exact ⟨P, Or.inl (Or.inl (Or.inl (Or.inl h1))), heP⟩
        · exact ⟨P, Or.inl (Or.inl (Or.inl (Or.inr h2))), heP⟩
        · exact ⟨P, Or.inl (Or.inl (Or.inr h3)), heP⟩
        · exact ⟨P, Or.inl (Or.inr h4), heP⟩
        · exact ⟨P, Or.inr h5, heP⟩
    ext e; rw [hmem_L e]
    constructor
    · rintro (h1 | h2 | h3 | h4 | h5)
      · rcases hS_split e h1 with ⟨i, _, hi⟩ | ⟨a, ha, rfl⟩
        · exact SimpleGraph.edgeSet_mono (deleteVertexEdges_le B z) ((L_H.get i).walk.edges_subset_edgeSet ((Walk.mem_edges_toSubgraph _).mp hi))
        · exact hadj_all a (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ ha)))
      · rcases hS_cont e h2 with ⟨i, _, hi⟩ | ⟨a, ha, rfl⟩
        · exact SimpleGraph.edgeSet_mono (deleteVertexEdges_le B z) ((L_H.get i).walk.edges_subset_edgeSet ((Walk.mem_edges_toSubgraph _).mp hi))
        · exact hadj_all a (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ ha)))
      · rcases hS_plain e h3 with ⟨i, _, hi⟩ | ⟨a, ha, rfl⟩
        · exact SimpleGraph.edgeSet_mono (deleteVertexEdges_le B z) ((L_H.get i).walk.edges_subset_edgeSet ((Walk.mem_edges_toSubgraph _).mp hi))
        · exact hadj_all a (List.mem_append_left _ (List.mem_append_right _ ha))
      · rcases hS_pair e h4 with ⟨_, hi, _⟩ | ⟨a, ha, rfl⟩
        · exact absurd hi (List.not_mem_nil)
        · exact hadj_all a (List.mem_append_right _ ha)
      · rcases hS_rest e h5 with ⟨i, _, hi⟩ | ⟨_, ha, _⟩
        · exact SimpleGraph.edgeSet_mono (deleteVertexEdges_le B z) ((L_H.get i).walk.edges_subset_edgeSet ((Walk.mem_edges_toSubgraph _).mp hi))
        · exact absurd ha (List.not_mem_nil)
    · intro heB
      by_cases hze : z ∈ e
      · induction e using Sym2.ind with | _ u v =>
        have hsw : ∃ w ∈ B.neighborFinset z, s(u, v) = s(z, w) := by
          rcases Sym2.mem_iff.mp hze with rfl | rfl
          · exact ⟨v, (mem_neighborFinset B z v).mpr heB, rfl⟩
          · exact ⟨u, (mem_neighborFinset B z u).mpr heB.symm, Sym2.eq_swap⟩
        rcases hsw with ⟨w, hwN, hEq⟩; rw [hEq]
        have hw_all : w ∈ all_nbrs := List.mem_toFinset.mp (hset_nbrs.symm ▸ hwN)
        simp only [all_nbrs, List.mem_append] at hw_all
        rcases hw_all with ((hw1 | hw2) | hw3) | hw4
        · exact Or.inl ((hu_split _).mpr (Or.inr ⟨w, hw1, rfl⟩))
        · exact Or.inr (Or.inl ((hcont_all.2.1 _).mpr (Or.inr ⟨w, List.mem_append.mpr hw2, rfl⟩)))
        · exact Or.inr (Or.inr (Or.inl ((hplain_all.2.1 _).mpr (Or.inr ⟨w, hw3, rfl⟩))))
        · exact Or.inr (Or.inr (Or.inr (Or.inl ((hu_pair _).mpr ⟨w, hw4, rfl⟩))))
      · have heH : e ∈ (deleteVertexEdges B z).edgeSet := by
          induction e using Sym2.ind with | _ u v => exact ⟨heB, hze⟩
        rcases Set.mem_iUnion₂.mp (hdec_H.2.symm ▸ heH) with ⟨P, hP, heP⟩
        obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hP
        have hk_mem : (⟨k, hk⟩ : Fin L_H.length) ∈ used_idx ++ rest_idx :=
          hperm_idx.mem_iff.mpr (List.mem_finRange _)
        have hmem_e : ∀ j : Fin L_H.length, (⟨k, hk⟩ : Fin L_H.length) = j → e ∈ (L_H.get j).walk.toSubgraph.edgeSet := by
          intro j hj; subst hj; exact heP
        simp only [used_idx, List.mem_append, List.mem_cons] at hk_mem
        rcases hk_mem with ((h1 | h2) | h3) | h4
        · exact Or.inl ((hu_split e).mpr (Or.inl (by rw [liftPieceToG_edgeSet]; exact hmem_e i1 h1)))
        · exact Or.inr (Or.inl ((hcont_all.2.1 e).mpr (Or.inl ⟨⟨k, hk⟩, h2, heP⟩)))
        · exact Or.inr (Or.inr (Or.inl ((hplain_all.2.1 e).mpr (Or.inl ⟨⟨k, hk⟩, h3, heP⟩))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr ((hu_rest e).mpr ⟨⟨k, hk⟩, h4, heP⟩))))
  -- 8. Exact `endCount` formula for EVERY vertex `v`!
  have hec_all : ∀ v : W,
      endCount L v + (if v ∈ a1 :: ext_cont.map Prod.fst ++ ext_plain.map Prod.fst then 1 else 0) =
      endCount L_H v + (if v = z then ext_plain.length else 0) +
      (if v ∈ [x₁, x₂, x₃] ++ ext_cont.map (fun p => p.2.2) ++ xs_pair then 1 else 0) := by
    intro v
    have hL_sum : endCount L v = endCount L_split v + endCount L_cont v + endCount L_plain v +
        endCount L_pair v + endCount L_rest v := by
      simp only [L, endCount, List.countP_append]
    have hLH_sum : endCount L_H v = endCount [L_H.get i1] v +
        endCount (ext_cont.map (fun p => L_H.get p.2.1)) v +
        endCount (ext_plain.map (fun p => L_H.get p.2)) v +
        endCount (rest_idx.map L_H.get) v := by
      have hp : ((used_idx ++ rest_idx).map L_H.get).Perm L_H := by
        simpa [List.map_get_finRange] using hperm_idx.map L_H.get
      rw [endCount, ← hp.countP_eq _]
      simp only [used_idx, List.map_append, List.map_cons, endCount, List.countP_append,
        List.countP_cons, List.countP_nil, List.map_map, Function.comp_def]
      omega
    have hsp1 := hec_split v
    have hsp1' : endCount L_split v + (if v = a1 then 1 else 0) =
        endCount [L_H.get i1] v + (if v ∈ ([x₁, x₂, x₃] : List W) then 1 else 0) := by
      simp only [endCount_cons, liftPieceToG_fst, liftPieceToG_snd] at hsp1 ⊢
      simp only [endCount, List.countP_nil] at hsp1 ⊢
      by_cases h : v = (L_H.get i1).fst ∨ v = (L_H.get i1).snd
      · simp only [h, ↓reduceIte] at hsp1 ⊢; omega
      · simp only [h, ↓reduceIte] at hsp1 ⊢; omega
    have hsp2 := hcont_all.2.2 v
    have hsp3 := hplain_all.2.2 v
    have hsp4 := hec_pair v
    have hsp5 := hec_rest v
    -- Split the two membership indicators using `hnd_nbrs`!
    have h_ext_ind : (if v ∈ a1 :: ext_cont.map Prod.fst ++ ext_plain.map Prod.fst then 1 else 0) =
        (if v = a1 then 1 else 0) + (if v ∈ ext_cont.map Prod.fst then 1 else 0) +
        (if v ∈ ext_plain.map Prod.fst then 1 else 0) := by
      by_cases h1 : v = a1
      · have hnot2 : v ∉ ext_cont.map Prod.fst := fun h =>
          hnd_n3.2.2 a1 List.mem_cons_self v (List.mem_append_left _ h) h1.symm
        have hnot3 : v ∉ ext_plain.map Prod.fst := fun h =>
          hnd_n2.2.2 a1 (List.mem_append_left _ List.mem_cons_self) v h h1.symm
        rw [if_pos (List.mem_append_left _ (h1 ▸ List.mem_cons_self)), if_pos h1, if_neg hnot2, if_neg hnot3]
      · by_cases h2 : v ∈ ext_cont.map Prod.fst
        · have hnot3 : v ∉ ext_plain.map Prod.fst := fun h =>
            hnd_n2.2.2 v (List.mem_append_right _ (List.mem_append_left _ h2)) v h rfl
          rw [if_pos (List.mem_append_left _ (List.mem_cons_of_mem _ h2)), if_neg h1, if_pos h2, if_neg hnot3]
        · by_cases h3 : v ∈ ext_plain.map Prod.fst
          · rw [if_pos (List.mem_append_right _ h3), if_neg h1, if_neg h2, if_pos h3]
          · have hnot123 : v ∉ a1 :: ext_cont.map Prod.fst ++ ext_plain.map Prod.fst := fun hm => by
              simp only [List.mem_append, List.mem_cons] at hm
              rcases hm with (h | h) | h
              · exact h1 h
              · exact h2 h
              · exact h3 h
            rw [if_neg hnot123, if_neg h1, if_neg h2, if_neg h3]
    have h_non_ind : (if v ∈ [x₁, x₂, x₃] ++ ext_cont.map (fun p => p.2.2) ++ xs_pair then 1 else 0) =
        (if v ∈ ([x₁, x₂, x₃] : List W) then 1 else 0) +
        (if v ∈ ext_cont.map (fun p => p.2.2) then 1 else 0) +
        (if v ∈ xs_pair then 1 else 0) := by
      by_cases h1 : v ∈ ([x₁, x₂, x₃] : List W)
      · have hnot2 : v ∉ ext_cont.map (fun p => p.2.2) := fun h =>
          hnd_n3.2.2 v (List.mem_cons_of_mem _ h1) v (List.mem_append_right _ h) rfl
        have hnot3 : v ∉ xs_pair := fun h =>
          hnd_n1.2.2 v (List.mem_append_left _ (List.mem_append_left _ (List.mem_cons_of_mem _ h1))) v h rfl
        rw [if_pos (List.mem_append_left _ (List.mem_append_left _ h1)), if_pos h1, if_neg hnot2, if_neg hnot3]
      · by_cases h2 : v ∈ ext_cont.map (fun p => p.2.2)
        · have hnot3 : v ∉ xs_pair := fun h =>
            hnd_n1.2.2 v (List.mem_append_left _ (List.mem_append_right _ (List.mem_append_right _ h2))) v h rfl
          rw [if_pos (List.mem_append_left _ (List.mem_append_right _ h2)), if_neg h1, if_pos h2, if_neg hnot3]
        · by_cases h3 : v ∈ xs_pair
          · rw [if_pos (List.mem_append_right _ h3), if_neg h1, if_neg h2, if_pos h3]
          · have hnot123 : v ∉ [x₁, x₂, x₃] ++ ext_cont.map (fun p => p.2.2) ++ xs_pair := fun hm => by
              simp only [List.mem_append] at hm
              rcases hm with (h | h) | h
              · exact h1 h
              · exact h2 h
              · exact h3 h
            rw [if_neg hnot123, if_neg h1, if_neg h2, if_neg h3]
    omega
  have hext_sub_all : ∀ u, u ∈ a1 :: ext_cont.map Prod.fst ++ ext_plain.map Prod.fst → u ∈ all_nbrs := by
    intro u hu; simp only [List.mem_append, List.mem_cons] at hu
    rcases hu with (rfl | hc) | hp
    · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ List.mem_cons_self))
    · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_append_left _ hc)))
    · exact List.mem_append_left _ (List.mem_append_right _ hp)
  have hnon_sub_all : ∀ u, u ∈ [x₁, x₂, x₃] ++ ext_cont.map (fun p => p.2.2) ++ xs_pair → u ∈ all_nbrs := by
    intro u hu; simp only [List.mem_append] at hu
    rcases hu with (h3 | hc) | hpr
    · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_cons_of_mem _ h3)))
    · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_append_right _ hc)))
    · exact List.mem_append_right _ hpr
  refine ⟨L, ⟨hpd_L, hu_L⟩, ?_, ?_, ?_⟩
  · have hz_not_nbr : z ∉ B.neighborFinset z := B.notMem_neighborFinset_self z
    have hz_not_all : z ∉ all_nbrs := fun h => hz_not_nbr (hset_nbrs ▸ List.mem_toFinset.mpr h)
    have hz_not_ext : z ∉ a1 :: ext_cont.map Prod.fst ++ ext_plain.map Prod.fst := fun h => hz_not_all (hext_sub_all z h)
    have hz_not_non : z ∉ [x₁, x₂, x₃] ++ ext_cont.map (fun p => p.2.2) ++ xs_pair := fun h => hz_not_all (hnon_sub_all z h)
    have hec_Hz : endCount L_H z = 0 := by
      rw [endCount, List.countP_eq_zero]
      intro P hP; simp only [decide_eq_true_eq, not_or]
      have hav := not_mem_support_of_deleteVertexEdges P
      exact ⟨fun h => hav (Eq.mp (congrArg (· ∈ P.walk.support) h.symm) P.walk.start_mem_support),
        fun h => hav (Eq.mp (congrArg (· ∈ P.walk.support) h.symm) P.walk.end_mem_support)⟩
    have h := hec_all z
    rw [if_neg hz_not_ext, if_neg hz_not_non, if_pos rfl, hec_Hz] at h; omega
  · intro w hwN
    have hwz : w ≠ z := (B.ne_of_adj ((mem_neighborFinset B z w).mp hwN)).symm
    have hw_all : w ∈ all_nbrs := List.mem_toFinset.mp (hset_nbrs.symm ▸ hwN)
    have h := hec_all w; rw [if_neg hwz] at h
    by_cases hwe : w ∈ a1 :: ext_cont.map Prod.fst ++ ext_plain.map Prod.fst
    · have hwn : w ∉ [x₁, x₂, x₃] ++ ext_cont.map (fun p => p.2.2) ++ xs_pair := by
        intro hn
        simp only [List.mem_append, List.mem_cons] at hwe
        simp only [List.mem_append] at hn
        rcases hwe with (h1 | hc) | hp
        · rcases hn with (h3 | hc2) | hpr
          · exact (List.nodup_cons.mp hnd_n3.1).1 (h1 ▸ h3)
          · exact hnd_n3.2.2 a1 List.mem_cons_self w (List.mem_append_right _ hc2) h1.symm
          · exact hnd_n1.2.2 a1 (List.mem_append_left _ (List.mem_append_left _ List.mem_cons_self)) w hpr h1.symm
        · rcases hn with (h3 | hc2) | hpr
          · exact hnd_n3.2.2 w (List.mem_cons_of_mem _ h3) w (List.mem_append_left _ hc) rfl
          · exact (List.nodup_append.mp hnd_n3.2.1).2.2 w hc w hc2 rfl
          · exact hnd_n1.2.2 w (List.mem_append_left _ (List.mem_append_right _ (List.mem_append_left _ hc))) w hpr rfl
        · rcases hn with (h3 | hc2) | hpr
          · exact hnd_n2.2.2 w (List.mem_append_left _ (List.mem_cons_of_mem _ h3)) w hp rfl
          · exact hnd_n2.2.2 w (List.mem_append_right _ (List.mem_append_right _ hc2)) w hp rfl
          · exact hnd_n1.2.2 w (List.mem_append_right _ hp) w hpr rfl
      rw [if_pos hwe, if_neg hwn] at h; rw [if_pos hwe]; omega
    · have hwn : w ∈ [x₁, x₂, x₃] ++ ext_cont.map (fun p => p.2.2) ++ xs_pair := by
        simp only [all_nbrs, List.mem_append] at hw_all
        rcases hw_all with ((h4 | hc) | hp) | hpr
        · rcases List.mem_cons.mp h4 with rfl | h3
          · exact absurd (List.mem_append_left _ List.mem_cons_self) hwe
          · exact List.mem_append_left _ (List.mem_append_left _ h3)
        · rcases hc with hc1 | hc2
          · exact absurd (List.mem_append_left _ (List.mem_cons_of_mem _ hc1)) hwe
          · exact List.mem_append_left _ (List.mem_append_right _ hc2)
        · exact absurd (List.mem_append_right _ hp) hwe
        · exact List.mem_append_right _ hpr
      rw [if_neg hwe, if_pos hwn] at h; rw [if_neg hwe]; omega
  · intro w hwz hwN
    have hw_not_all : w ∉ all_nbrs := fun h => hwN (hset_nbrs ▸ List.mem_toFinset.mpr h)
    have hw_not_ext : w ∉ a1 :: ext_cont.map Prod.fst ++ ext_plain.map Prod.fst := fun h => hw_not_all (hext_sub_all w h)
    have hw_not_non : w ∉ [x₁, x₂, x₃] ++ ext_cont.map (fun p => p.2.2) ++ xs_pair := fun h => hw_not_all (hnon_sub_all w h)
    have h := hec_all w
    rw [if_neg hwz, if_neg hw_not_ext, if_neg hw_not_non] at h; omega

/- ## Section 1b: Exact-Size Matching Trimmer, Unified Clean Accounting & Master Lift Wrappers -/

/-- Trim `exists_endpoint_matching` to an exact target `e_R` whenever `2 * e_R ≤ R.card + 1`. -/
private lemma exists_exact_endpoint_matching {W : Type*} [DecidableEq W] {G : SimpleGraph W}
    (L : List (PathPiece G)) (R Q : Finset W) (hdisj : Disjoint R Q)
    (hR : ∀ u ∈ R, endCount L u = 1) (hQ : ∀ o ∈ Q, endCount L o = 2)
    (e_R : ℕ) (heR_half : 2 * e_R ≤ R.card + 1) :
    ∃ (R_sub : Finset W) (ext : List (W × Fin L.length)),
      R_sub ⊆ R ∧ R_sub.card = e_R ∧
      (ext.map Prod.fst).Nodup ∧ (ext.map Prod.snd).Nodup ∧
      (ext.map Prod.fst).toFinset = R_sub ∪ Q ∧
      ext.length = e_R + Q.card ∧
      (∀ p ∈ ext, (L.get p.2).fst = p.1 ∨ (L.get p.2).snd = p.1) := by
  classical
  obtain ⟨R', ext0, hR'_sub, hR'_half, hnd_v0, hnd_i0, hset0, hend0⟩ :=
    exists_endpoint_matching L R Q hdisj hR hQ
  have heR_le' : e_R ≤ R'.card := by omega
  obtain ⟨R_sub, hR_sub_R', hR_sub_card⟩ := Finset.exists_subset_card_eq heR_le'
  have hS_sub : R_sub ∪ Q ⊆ (ext0.map Prod.fst).toFinset := by
    rw [hset0]; exact Finset.union_subset_union_left hR_sub_R'
  obtain ⟨ext, hnd_v, hnd_i, hset, hend⟩ :=
    filter_matching_subset ext0 hnd_v0 hnd_i0 hend0 (R_sub ∪ Q) hS_sub
  have hR_sub_R : R_sub ⊆ R := hR_sub_R'.trans hR'_sub
  have hlen : ext.length = e_R + Q.card := by
    rw [← List.length_map Prod.fst, ← List.toFinset_card_of_nodup hnd_v, hset,
      Finset.card_union_of_disjoint (Disjoint.mono_left hR_sub_R hdisj), hR_sub_card]
  exact ⟨R_sub, ext, hR_sub_R, hR_sub_card, hnd_v, hnd_i, hset, hlen, hend⟩

/-- **Unified `del-z` Cleanliness & `B₀ ∩ evenSupport` Accounting Lemma:**
For ANY vertex `z` (even OR odd!) and ANY `B₀ ⊆ V_E(B)` with `z ∉ B₀`, any decomposition `L` of `B`
whose endpoint counts match a clean decomposition `L_H` of `H = deleteVertexEdges B z` up to
`-1` on `R_sub ∪ Q_hit` and `+1` on `N(z) \ (R_sub ∪ Q_hit)` (and clean at `z`) is automatically
CLEAN with `(B₀ ∩ evenSupport B L).card = (R.card - R_sub.card) + (B₀' ∩ evenSupport H L_H).card`! -/
private lemma clean_of_del_z_ec {W : Type*} [Fintype W] [DecidableEq W]
    {B : SimpleGraph W} [DecidableRel B.Adj]
    (z : W) {B₀ : Finset W} (hB₀_ev : ∀ w ∈ B₀, Even (B.degree w)) (hz_not : z ∉ B₀)
    {L_H : List (PathPiece (deleteVertexEdges B z))}
    (hcl_H : IsCleanDecomp (deleteVertexEdges B z) L_H)
    {R_sub : Finset W} (hR_sub : R_sub ⊆ B₀ ∩ B.neighborFinset z)
    (L : List (PathPiece B)) (hdec : IsPathListDecomp B L)
    (hz_ev : Even (B.degree z) → endCount L z = 0 ∨ endCount L z = 2)
    (hz_odd : Odd (B.degree z) → endCount L z = 1)
    (hec_nbr : ∀ w ∈ B.neighborFinset z,
      endCount L w =
        if w ∈ R_sub ∪ ((B.neighborFinset z).filter (fun v => Odd (B.degree v)) ∩
            evenSupport (deleteVertexEdges B z) L_H)
        then endCount L_H w - 1 else endCount L_H w + 1)
    (hec_out : ∀ w : W, w ≠ z → w ∉ B.neighborFinset z → endCount L w = endCount L_H w) :
    IsCleanDecomp B L ∧
    (B₀ ∩ evenSupport B L).card =
      ((B₀ ∩ B.neighborFinset z).card - R_sub.card) +
      ((B₀ \ insert z (B.neighborFinset z)) ∩ evenSupport (deleteVertexEdges B z) L_H).card := by
  classical
  let H := deleteVertexEdges B z
  let N := B.neighborFinset z
  let Q_hit := N.filter (fun v => Odd (B.degree v)) ∩ evenSupport H L_H
  have hHw_ev_of_odd : ∀ w ∈ N, Odd (B.degree w) → Even (H.degree w) := fun w hwN hw_odd => by
    have hd : H.degree w + 1 = B.degree w := deleteVertexEdges_degree_adj B ((mem_neighborFinset B z w).mp hwN)
    rcases hw_odd with ⟨m, hm⟩; exact ⟨m, by omega⟩
  have hHw_odd_of_ev : ∀ w ∈ N, Even (B.degree w) → Odd (H.degree w) := fun w hwN hw_ev => by
    have hd : H.degree w + 1 = B.degree w := deleteVertexEdges_degree_adj B ((mem_neighborFinset B z w).mp hwN)
    have hpos : 0 < B.degree w := by
      rw [← B.card_neighborFinset_eq_degree]
      exact Finset.card_pos.mpr ⟨z, (mem_neighborFinset B w z).mpr ((mem_neighborFinset B z w).mp hwN).symm⟩
    rcases hw_ev with ⟨m, hm⟩; exact ⟨m - 1, by omega⟩
  have hclean : IsCleanDecomp B L := by
    refine ⟨hdec, ?_, ?_⟩
    · intro w hw_odd
      by_cases hwz : w = z
      · subst w; exact hz_odd hw_odd
      · by_cases hwN : w ∈ N
        · have hHw_ev := hHw_ev_of_odd w hwN hw_odd
          have hnotR : w ∉ R_sub := fun h =>
            Nat.not_even_iff_odd.mpr hw_odd (hB₀_ev w (Finset.mem_inter.mp (hR_sub h)).1)
          have hec := hec_nbr w hwN
          by_cases hwS : w ∈ evenSupport H L_H
          · have hwQ : w ∈ Q_hit := Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨hwN, hw_odd⟩, hwS⟩
            rw [if_pos (Finset.mem_union_right _ hwQ)] at hec
            have h2 : endCount L_H w = 2 := (mem_evenSupport.mp hwS).2
            omega
          · have hwQ : w ∉ Q_hit := fun h => hwS (Finset.mem_inter.mp h).2
            have hnotU : w ∉ R_sub ∪ Q_hit := fun h => by
              rcases Finset.mem_union.mp h with h1 | h2
              · exact hnotR h1
              · exact hwQ h2
            rw [if_neg hnotU] at hec
            have h0 : endCount L_H w = 0 := by
              rcases hcl_H.2.2 w hHw_ev with h0 | h2
              · exact h0
              · exact absurd (mem_evenSupport.mpr ⟨hHw_ev, h2⟩) hwS
            omega
        · rw [hec_out w hwz hwN]
          have hd := deleteVertexEdges_degree_not_adj B hwz (fun h => hwN ((mem_neighborFinset B z w).mpr h))
          exact hcl_H.2.1 w (hd.symm ▸ hw_odd)
    · intro w hw_ev
      by_cases hwz : w = z
      · subst w; exact hz_ev hw_ev
      · by_cases hwN : w ∈ N
        · have hHw_odd := hHw_odd_of_ev w hwN hw_ev
          have h1 : endCount L_H w = 1 := hcl_H.2.1 w hHw_odd
          have hnotQ : w ∉ Q_hit := fun h =>
            Nat.not_even_iff_odd.mpr (Finset.mem_filter.mp (Finset.mem_inter.mp h).1).2 hw_ev
          have hec := hec_nbr w hwN
          by_cases hwR : w ∈ R_sub
          · rw [if_pos (Finset.mem_union_left _ hwR)] at hec; omega
          · have hnotU : w ∉ R_sub ∪ Q_hit := fun h => by
              rcases Finset.mem_union.mp h with h1 | h2
              · exact hwR h1
              · exact hnotQ h2
            rw [if_neg hnotU] at hec; omega
        · rw [hec_out w hwz hwN]
          have hd := deleteVertexEdges_degree_not_adj B hwz (fun h => hwN ((mem_neighborFinset B z w).mpr h))
          exact hcl_H.2.2 w (hd.symm ▸ hw_ev)
  refine ⟨hclean, ?_⟩
  let R := B₀ ∩ N
  let B₀' := B₀ \ insert z N
  have hpart : B₀ ∩ evenSupport B L = (R \ R_sub) ∪ (B₀' ∩ evenSupport H L_H) := by
    ext w
    simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff, Finset.mem_insert,
      mem_evenSupport, R, B₀', N, H]
    constructor
    · rintro ⟨hwB, hw_ev, hec2⟩
      have hwz : w ≠ z := fun h => hz_not (h ▸ hwB)
      by_cases hwN : w ∈ B.neighborFinset z
      · left
        refine ⟨⟨hwB, hwN⟩, fun hwR => ?_⟩
        have h1 : endCount L_H w = 1 := hcl_H.2.1 w (hHw_odd_of_ev w hwN hw_ev)
        have hec := hec_nbr w hwN
        rw [if_pos (Finset.mem_union_left _ hwR)] at hec; omega
      · right
        have hd := deleteVertexEdges_degree_not_adj B hwz (fun h => hwN ((mem_neighborFinset B z w).mpr h))
        refine ⟨⟨hwB, by simp [hwz, hwN]⟩, hd.symm ▸ hw_ev, ?_⟩
        rw [← hec_out w hwz hwN]; exact hec2
    · rintro (⟨⟨hwB, hwN⟩, hw_notR⟩ | ⟨⟨hwB, hnot⟩, hwH_ev, hecH2⟩)
      · have hw_ev := hB₀_ev w hwB
        have h1 : endCount L_H w = 1 := hcl_H.2.1 w (hHw_odd_of_ev w hwN hw_ev)
        have hnotQ : w ∉ Q_hit := fun h =>
          Nat.not_even_iff_odd.mpr (Finset.mem_filter.mp (Finset.mem_inter.mp h).1).2 hw_ev
        have hnotU : w ∉ R_sub ∪ Q_hit := fun h => by
          rcases Finset.mem_union.mp h with h1 | h2
          · exact hw_notR h1
          · exact hnotQ h2
        have hec := hec_nbr w hwN
        rw [if_neg hnotU] at hec
        exact ⟨hwB, hw_ev, by omega⟩
      · push Not at hnot
        refine ⟨hwB, hB₀_ev w hwB, ?_⟩
        rw [hec_out w hnot.1 hnot.2]; exact hecH2
  have hdisj : Disjoint (R \ R_sub) (B₀' ∩ evenSupport H L_H) :=
    Finset.disjoint_left.mpr (fun w h1 h2 =>
      (Finset.mem_sdiff.mp (Finset.mem_inter.mp h2).1).2
        (Finset.mem_insert_of_mem (Finset.mem_inter.mp (Finset.mem_sdiff.mp h1).1).2))
  rw [hpart, Finset.card_union_of_disjoint hdisj, Finset.card_sdiff_of_subset hR_sub]

/-- **Master Lift Wrapper #1 (No 1-continuations, `ext_cont = []`):**
Given `ext` of length `e ≥ 1` with `B.degree z ≥ e + 3` and `Even (B.degree z - e - 3)`,
produces `L` with **`endCount L z = ext.length - 1`**!
Covers `(e = 3, even d ≥ 6 → endCount = 2)`, `(e = 2, odd d ≥ 5 → endCount = 1)`, AND
`(e = 4, d = 7 → endCount = 3)`! -/
private lemma lift_del_z_master_no_cont {W : Type*} [Fintype W] [DecidableEq W]
    {B : SimpleGraph W} [DecidableRel B.Adj]
    (z : W) (L_H : List (PathPiece (deleteVertexEdges B z)))
    (hdec_H : IsPathListDecomp (deleteVertexEdges B z) L_H)
    (ext : List (W × Fin L_H.length))
    (hnd_v : (ext.map Prod.fst).Nodup) (hnd_i : (ext.map Prod.snd).Nodup)
    (hsub_N : (ext.map Prod.fst).toFinset ⊆ B.neighborFinset z)
    (hend : ∀ p ∈ ext, (L_H.get p.2).fst = p.1 ∨ (L_H.get p.2).snd = p.1)
    (he_pos : 1 ≤ ext.length)
    (hd_ge : ext.length + 3 ≤ B.degree z)
    (heven_rem : Even (B.degree z - ext.length - 3)) :
    ∃ L : List (PathPiece B),
      IsPathListDecomp B L ∧
      endCount L z = ext.length - 1 ∧
      (∀ w ∈ B.neighborFinset z,
        endCount L w = if w ∈ ext.map Prod.fst then endCount L_H w - 1 else endCount L_H w + 1) ∧
      (∀ w : W, w ≠ z → w ∉ B.neighborFinset z → endCount L w = endCount L_H w) := by
  classical
  cases hext_eq : ext with
  | nil => subst hext_eq; simp at he_pos
  | cons p1 ext_plain =>
    rcases p1 with ⟨a1, i1⟩
    subst hext_eq
    let S_ext : Finset W := (a1 :: ext_plain.map Prod.fst).toFinset
    have hS_eq : S_ext = (((a1, i1) :: ext_plain).map Prod.fst).toFinset := rfl
    have hS_sub : S_ext ⊆ B.neighborFinset z := hsub_N
    have hS_card : S_ext.card = ext_plain.length + 1 := by
      rw [hS_eq, List.toFinset_card_of_nodup hnd_v]; simp
    let rem_fs : Finset W := B.neighborFinset z \ S_ext
    have hrem_card : rem_fs.card = B.degree z - (ext_plain.length + 1) := by
      rw [Finset.card_sdiff_of_subset hS_sub, B.card_neighborFinset_eq_degree, hS_card]
    let rem : List W := rem_fs.toList
    have hrem_nd : rem.Nodup := Finset.nodup_toList rem_fs
    have hrem_len : rem.length = B.degree z - (ext_plain.length + 1) := by
      rw [Finset.length_toList, hrem_card]
    have hrem_ge3 : 3 ≤ rem.length := by simp at hd_ge; omega
    match hrem_eq : rem with
    | [] => simp at hrem_ge3
    | [_] => simp at hrem_ge3
    | [_, _] => simp at hrem_ge3
    | x₁ :: x₂ :: x₃ :: xs_pair =>
      have hlen_xs : xs_pair.length = B.degree z - ((a1, i1) :: ext_plain).length - 3 := by
        simp only [List.length_cons] at hrem_len; simp; omega
      have heven_xs : Even xs_pair.length := hlen_xs ▸ heven_rem
      have hnd_v' : (a1 :: ext_plain.map Prod.fst).Nodup := hnd_v
      have hnd_i' : (i1 :: ([] : List (W × Fin L_H.length × W)).map (fun p => p.2.1) ++
          ext_plain.map Prod.snd).Nodup := by simpa using hnd_i
      have hmem_rem : ∀ u, u ∈ x₁ :: x₂ :: x₃ :: xs_pair ↔ u ∈ rem_fs := fun u => by
        rw [← hrem_eq]; exact Finset.mem_toList
      have hdisj_Sr : ∀ a ∈ a1 :: ext_plain.map Prod.fst, ∀ b ∈ x₁ :: x₂ :: x₃ :: xs_pair, a ≠ b := by
        intro a ha b hb hab; subst hab
        exact (Finset.mem_sdiff.mp ((hmem_rem a).mp hb)).2 (List.mem_toFinset.mpr ha)
      have hperm : ([a1, x₁, x₂, x₃] ++
          (([] : List (W × Fin L_H.length × W)).map Prod.fst ++
            ([] : List (W × Fin L_H.length × W)).map (fun p => p.2.2)) ++
          ext_plain.map Prod.fst ++ xs_pair).Perm
          ((a1 :: ext_plain.map Prod.fst) ++ (x₁ :: x₂ :: x₃ :: xs_pair)) := by
        simp only [List.map_nil, List.append_nil, List.cons_append, List.nil_append]
        refine List.Perm.cons a1 ?_
        have := List.perm_append_comm (l₁ := [x₁, x₂, x₃]) (l₂ := ext_plain.map Prod.fst)
        simpa [List.append_assoc] using this.append_right xs_pair
      have hnd_nbrs : ([a1, x₁, x₂, x₃] ++
          (([] : List (W × Fin L_H.length × W)).map Prod.fst ++
            ([] : List (W × Fin L_H.length × W)).map (fun p => p.2.2)) ++
          ext_plain.map Prod.fst ++ xs_pair).Nodup := by
        rw [hperm.nodup_iff, List.nodup_append]
        exact ⟨hnd_v', hrem_nd, hdisj_Sr⟩
      have hset_nbrs : ([a1, x₁, x₂, x₃] ++
          (([] : List (W × Fin L_H.length × W)).map Prod.fst ++
            ([] : List (W × Fin L_H.length × W)).map (fun p => p.2.2)) ++
          ext_plain.map Prod.fst ++ xs_pair).toFinset = B.neighborFinset z := by
        have hto : ([a1, x₁, x₂, x₃] ++
            (([] : List (W × Fin L_H.length × W)).map Prod.fst ++
              ([] : List (W × Fin L_H.length × W)).map (fun p => p.2.2)) ++
            ext_plain.map Prod.fst ++ xs_pair).toFinset =
            ((a1 :: ext_plain.map Prod.fst) ++ (x₁ :: x₂ :: x₃ :: xs_pair)).toFinset := by
          ext u; simp only [List.mem_toFinset, hperm.mem_iff]
        rw [hto, List.toFinset_append, ← hrem_eq, Finset.toList_toFinset]
        exact Finset.union_sdiff_of_subset hS_sub
      obtain ⟨L, hdec, hec_z, hec_nbr, hec_out⟩ :=
        insert_vertex_master_lift z L_H hdec_H a1 i1 x₁ x₂ x₃ [] ext_plain xs_pair heven_xs
          hnd_i' hnd_nbrs hset_nbrs
          (hend (a1, i1) List.mem_cons_self)
          (fun _ h => absurd h List.not_mem_nil)
          (fun p hp => hend p (List.mem_cons_of_mem _ hp))
      refine ⟨L, hdec, by simpa using hec_z, ?_, hec_out⟩
      intro w hwN
      simpa using hec_nbr w hwN

/-- **Master Lift Wrapper #2 (One avoiding 1-continuation, `ext_cont = [(a_av, i_av, x_av)]`):**
Given `ext` of length `e ≥ 2`, a designated `(a_av, i_av) ∈ ext`, and `x_av ∈ N(z) \ ext` with
`x_av ∉ (L_H.get i_av).walk.support`, where `B.degree z ≥ e + 4` and `Even (B.degree z - e - 4)`,
produces `L` with **`endCount L z = ext.length - 2`**!
Covers `(e = 4, d = 8 → endCount = 2)` AND `(e = 3, d = 7 → endCount = 1)`! -/
private lemma lift_del_z_master_one_avoid {W : Type*} [Fintype W] [DecidableEq W]
    {B : SimpleGraph W} [DecidableRel B.Adj]
    (z : W) (L_H : List (PathPiece (deleteVertexEdges B z)))
    (hdec_H : IsPathListDecomp (deleteVertexEdges B z) L_H)
    (ext : List (W × Fin L_H.length))
    (hnd_v : (ext.map Prod.fst).Nodup) (hnd_i : (ext.map Prod.snd).Nodup)
    (hsub_N : (ext.map Prod.fst).toFinset ⊆ B.neighborFinset z)
    (hend : ∀ p ∈ ext, (L_H.get p.2).fst = p.1 ∨ (L_H.get p.2).snd = p.1)
    (a_av : W) (i_av : Fin L_H.length) (hav_mem : (a_av, i_av) ∈ ext)
    (x_av : W) (hx_avN : x_av ∈ B.neighborFinset z)
    (hx_av_not : x_av ∉ (ext.map Prod.fst).toFinset)
    (hx_av_supp : x_av ∉ (L_H.get i_av).walk.support)
    (he_ge2 : 2 ≤ ext.length)
    (hd_ge : ext.length + 4 ≤ B.degree z)
    (heven_rem : Even (B.degree z - ext.length - 4)) :
    ∃ L : List (PathPiece B),
      IsPathListDecomp B L ∧
      endCount L z = ext.length - 2 ∧
      (∀ w ∈ B.neighborFinset z,
        endCount L w = if w ∈ ext.map Prod.fst then endCount L_H w - 1 else endCount L_H w + 1) ∧
      (∀ w : W, w ≠ z → w ∉ B.neighborFinset z → endCount L w = endCount L_H w) := by
  classical
  obtain ⟨l1, l2, hext_eq⟩ := List.append_of_mem hav_mem
  let ext_rem := l1 ++ l2
  have hperm_ext : ((a_av, i_av) :: ext_rem).Perm ext := by
    rw [hext_eq]; exact List.perm_middle.symm
  have hlen_rem : ext_rem.length + 1 = ext.length := by
    have := hperm_ext.length_eq; simp at this; omega
  cases hrem_ext_eq : ext_rem with
  | nil => simp [hrem_ext_eq] at hlen_rem; omega
  | cons p1 ext_plain =>
    rcases p1 with ⟨a1, i1⟩
    have hperm_ext' : ((a_av, i_av) :: (a1, i1) :: ext_plain).Perm ext := hrem_ext_eq ▸ hperm_ext
    have hlen_plain : ext_plain.length = ext.length - 2 := by
      have := hperm_ext'.length_eq; simp at this; omega
    have hnd_v' : (a_av :: a1 :: ext_plain.map Prod.fst).Nodup :=
      ((hperm_ext'.map Prod.fst).nodup_iff.mpr hnd_v)
    have hnd_i' : (i_av :: i1 :: ext_plain.map Prod.snd).Nodup :=
      ((hperm_ext'.map Prod.snd).nodup_iff.mpr hnd_i)
    have hnd_i_arg : (i1 :: [(a_av, i_av, x_av)].map (fun p => p.2.1) ++ ext_plain.map Prod.snd).Nodup := by
      simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append]
      exact (List.Perm.swap i_av i1 (ext_plain.map Prod.snd)).nodup_iff.mpr hnd_i'
    let S_ext : Finset W := (ext.map Prod.fst).toFinset
    let S_used : Finset W := insert x_av S_ext
    have hS_used_sub : S_used ⊆ B.neighborFinset z := Finset.insert_subset hx_avN hsub_N
    have hS_used_card : S_used.card = ext.length + 1 := by
      rw [Finset.card_insert_of_notMem hx_av_not, List.toFinset_card_of_nodup hnd_v, List.length_map]
    let rem_fs : Finset W := B.neighborFinset z \ S_used
    have hrem_card : rem_fs.card = B.degree z - (ext.length + 1) := by
      rw [Finset.card_sdiff_of_subset hS_used_sub, B.card_neighborFinset_eq_degree, hS_used_card]
    let rem : List W := rem_fs.toList
    have hrem_nd : rem.Nodup := Finset.nodup_toList rem_fs
    have hrem_len : rem.length = B.degree z - (ext.length + 1) := by
      rw [Finset.length_toList, hrem_card]
    have hrem_ge3 : 3 ≤ rem.length := by omega
    match hrem_eq : rem with
    | [] => simp at hrem_ge3
    | [_] => simp at hrem_ge3
    | [_, _] => simp at hrem_ge3
    | x₁ :: x₂ :: x₃ :: xs_pair =>
      have hlen_xs : xs_pair.length = B.degree z - ext.length - 4 := by
        simp only [List.length_cons] at hrem_len; omega
      have heven_xs : Even xs_pair.length := hlen_xs ▸ heven_rem
      have hperm_nbrs : ([a1, x₁, x₂, x₃] ++
          ([(a_av, i_av, x_av)].map Prod.fst ++ [(a_av, i_av, x_av)].map (fun p => p.2.2)) ++
          ext_plain.map Prod.fst ++ xs_pair).Perm
          ((x_av :: a_av :: a1 :: ext_plain.map Prod.fst) ++ (x₁ :: x₂ :: x₃ :: xs_pair)) := by
        simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append]
        have h1 : ([a1, x₁, x₂, x₃, a_av, x_av] : List W).Perm [x_av, a_av, a1, x₁, x₂, x₃] := by
          have : ([a1, x₁, x₂, x₃] ++ [a_av, x_av]).Perm ([a_av, x_av] ++ [a1, x₁, x₂, x₃]) :=
            List.perm_append_comm
          exact this.trans (List.Perm.swap x_av a_av _)
        have h2 : (a1 :: x₁ :: x₂ :: x₃ :: a_av :: x_av :: ext_plain.map Prod.fst ++ xs_pair).Perm
            (x_av :: a_av :: a1 :: x₁ :: x₂ :: x₃ :: ext_plain.map Prod.fst ++ xs_pair) := by
          simpa [List.append_assoc] using h1.append_right (ext_plain.map Prod.fst ++ xs_pair)
        have h3 : (x₁ :: x₂ :: x₃ :: ext_plain.map Prod.fst ++ xs_pair).Perm
            (ext_plain.map Prod.fst ++ (x₁ :: x₂ :: x₃ :: xs_pair)) := by
          have := List.perm_append_comm (l₁ := [x₁, x₂, x₃]) (l₂ := ext_plain.map Prod.fst)
          simpa [List.append_assoc] using this.append_right xs_pair
        exact h2.trans (List.Perm.cons x_av (List.Perm.cons a_av (List.Perm.cons a1 h3)))
      have hx_not_v' : x_av ∉ a_av :: a1 :: ext_plain.map Prod.fst := fun h =>
        hx_av_not (List.mem_toFinset.mpr ((hperm_ext'.map Prod.fst).mem_iff.mp h))
      have hnd_xext : (x_av :: a_av :: a1 :: ext_plain.map Prod.fst).Nodup :=
        List.nodup_cons.mpr ⟨hx_not_v', hnd_v'⟩
      have hmem_rem : ∀ u, u ∈ x₁ :: x₂ :: x₃ :: xs_pair ↔ u ∈ rem_fs := fun u => by
        rw [← hrem_eq]; exact Finset.mem_toList
      have hdisj_ur : ∀ a ∈ x_av :: a_av :: a1 :: ext_plain.map Prod.fst, ∀ b ∈ x₁ :: x₂ :: x₃ :: xs_pair, a ≠ b := by
        intro a ha b hb hab; subst hab
        have h1 : a ∈ S_used := by
          rcases List.mem_cons.mp ha with rfl | ha'
          · exact Finset.mem_insert_self _ _
          · exact Finset.mem_insert_of_mem (List.mem_toFinset.mpr ((hperm_ext'.map Prod.fst).mem_iff.mp ha'))
        exact (Finset.mem_sdiff.mp ((hmem_rem a).mp hb)).2 h1
      have hnd_nbrs : ([a1, x₁, x₂, x₃] ++
          ([(a_av, i_av, x_av)].map Prod.fst ++ [(a_av, i_av, x_av)].map (fun p => p.2.2)) ++
          ext_plain.map Prod.fst ++ xs_pair).Nodup := by
        rw [hperm_nbrs.nodup_iff, List.nodup_append]
        exact ⟨hnd_xext, hrem_nd, hdisj_ur⟩
      have hset_nbrs : ([a1, x₁, x₂, x₃] ++
          ([(a_av, i_av, x_av)].map Prod.fst ++ [(a_av, i_av, x_av)].map (fun p => p.2.2)) ++
          ext_plain.map Prod.fst ++ xs_pair).toFinset = B.neighborFinset z := by
        ext u
        rw [List.mem_toFinset, hperm_nbrs.mem_iff, List.mem_append]
        constructor
        · rintro (hL | hR)
          · rcases List.mem_cons.mp hL with rfl | hL'
            · exact hx_avN
            · exact hsub_N (List.mem_toFinset.mpr ((hperm_ext'.map Prod.fst).mem_iff.mp hL'))
          · exact (Finset.mem_sdiff.mp ((hmem_rem u).mp hR)).1
        · intro huN
          by_cases huU : u ∈ S_used
          · left
            rcases Finset.mem_insert.mp huU with rfl | huE
            · exact List.mem_cons_self
            · exact List.mem_cons_of_mem _ ((hperm_ext'.map Prod.fst).mem_iff.mpr (List.mem_toFinset.mp huE))
          · right
            exact (hmem_rem u).mpr (Finset.mem_sdiff.mpr ⟨huN, huU⟩)
      obtain ⟨L, hdec, hec_z, hec_nbr, hec_out⟩ :=
        insert_vertex_master_lift z L_H hdec_H a1 i1 x₁ x₂ x₃ [(a_av, i_av, x_av)] ext_plain xs_pair heven_xs
          hnd_i_arg hnd_nbrs hset_nbrs
          (hend (a1, i1) (hperm_ext'.mem_iff.mp (List.mem_cons_of_mem _ List.mem_cons_self)))
          (fun p hp => by
            rw [List.mem_singleton.mp hp]
            exact ⟨hend (a_av, i_av) hav_mem, hx_av_supp⟩)
          (fun p hp => hend p (hperm_ext'.mem_iff.mp (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hp))))
      refine ⟨L, hdec, hec_z.trans hlen_plain, ?_, hec_out⟩
      intro w hwN
      have hmem_iff : w ∈ a1 :: [(a_av, i_av, x_av)].map Prod.fst ++ ext_plain.map Prod.fst ↔
          w ∈ ext.map Prod.fst := by
        rw [← (hperm_ext'.map Prod.fst).mem_iff]
        simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.mem_cons]
        constructor
        · rintro (rfl | rfl | h)
          · exact Or.inr (Or.inl rfl)
          · exact Or.inl rfl
          · exact Or.inr (Or.inr h)
        · rintro (rfl | rfl | h)
          · exact Or.inr (Or.inl rfl)
          · exact Or.inl rfl
          · exact Or.inr (Or.inr h)
      rw [hec_nbr w hwN, if_congr hmem_iff rfl rfl]

/- ## Section 2: All-`n`, All-`Δ` Double-Pendant Reduction for `|V_E(B)| = 7, |B₀| ≤ 4` -/

private def pendantGraph {W : Type*} (B : SimpleGraph W) (z : W) : SimpleGraph (Option W) where
  Adj u v := match u, v with
    | some a, some b => B.Adj a b
    | none, some b => b = z
    | some a, none => a = z
    | none, none => False
  symm := ⟨fun u v h => by cases u <;> cases v <;> simp_all [SimpleGraph.adj_comm]⟩
  loopless := ⟨fun u => by cases u <;> simp⟩

private instance pendantGraphDecidableRel {W : Type*} [DecidableEq W]
    (B : SimpleGraph W) [DecidableRel B.Adj] (z : W) :
    DecidableRel (pendantGraph B z).Adj := fun u v => by
  cases u <;> cases v <;> unfold pendantGraph <;> dsimp only <;> infer_instance

private lemma pendantGraph_degree_none {W : Type*} [Fintype W] [DecidableEq W]
    (B : SimpleGraph W) [DecidableRel B.Adj] (z : W) :
    (pendantGraph B z).degree none = 1 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have heq : (pendantGraph B z).neighborFinset none = {some z} := by
    ext u; rw [SimpleGraph.mem_neighborFinset]; cases u <;> simp [pendantGraph]
  rw [heq, Finset.card_singleton]

private lemma pendantGraph_degree_some_z {W : Type*} [Fintype W] [DecidableEq W]
    (B : SimpleGraph W) [DecidableRel B.Adj] (z : W) :
    (pendantGraph B z).degree (some z) = B.degree z + 1 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← B.card_neighborFinset_eq_degree]
  have heq : (pendantGraph B z).neighborFinset (some z) =
      insert none ((B.neighborFinset z).image Option.some) := by
    ext u; rw [SimpleGraph.mem_neighborFinset]
    cases u <;> simp [pendantGraph, SimpleGraph.mem_neighborFinset]
  rw [heq, Finset.card_insert_of_notMem (by simp),
    Finset.card_image_of_injective _ (Option.some_injective W)]

private lemma pendantGraph_degree_some_ne {W : Type*} [Fintype W] [DecidableEq W]
    (B : SimpleGraph W) [DecidableRel B.Adj] {z v : W} (hvz : v ≠ z) :
    (pendantGraph B z).degree (some v) = B.degree v := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← B.card_neighborFinset_eq_degree]
  have heq : (pendantGraph B z).neighborFinset (some v) =
      (B.neighborFinset v).image Option.some := by
    ext u; rw [SimpleGraph.mem_neighborFinset]
    cases u <;> simp [pendantGraph, SimpleGraph.mem_neighborFinset, hvz]
  rw [heq, Finset.card_image_of_injective _ (Option.some_injective W)]

private lemma pendantGraph_connected {W : Type*} {B : SimpleGraph W} (hconn : B.Connected) (z : W) :
    (pendantGraph B z).Connected := by
  have hlift : ∀ {a b : W}, B.Walk a b → (pendantGraph B z).Walk (some a) (some b) := by
    intro a b p; induction p with
    | nil => exact Walk.nil
    | cons h _ ih => exact Walk.cons (show (pendantGraph B z).Adj (some _) (some _) from h) ih
  have hreach_some : ∀ v : W, (pendantGraph B z).Reachable (some z) (some v) := fun v => by
    obtain ⟨p⟩ := hconn z v; exact ⟨hlift p⟩
  have hnz : (pendantGraph B z).Adj none (some z) := rfl
  refine ⟨fun u v => ?_⟩
  cases u with
  | none =>
    cases v with
    | none => exact Reachable.refl _
    | some b => exact (Adj.reachable hnz).trans (hreach_some b)
  | some a =>
    cases v with
    | none => exact (hreach_some a).symm.trans (Adj.reachable hnz.symm)
    | some b => exact (hreach_some a).symm.trans (hreach_some b)

private def projectWalk {W : Type*} {B : SimpleGraph W} {z : W} :
    ∀ {a b : W} (p : (pendantGraph B z).Walk (some a) (some b)), none ∉ p.support → B.Walk a b
  | _, _, Walk.nil, _ => Walk.nil
  | _, _, @Walk.cons _ _ _ none _ _ rest, hnot =>
    False.elim (hnot (by simp [Walk.support_cons, rest.start_mem_support]))
  | _, _, @Walk.cons _ _ _ (some _) _ hadj rest, hnot =>
    Walk.cons (show B.Adj _ _ from hadj) (projectWalk rest (fun h => hnot (by simp [h])))

private lemma projectWalk_support {W : Type*} {B : SimpleGraph W} {z : W} :
    ∀ {a b : W} (p : (pendantGraph B z).Walk (some a) (some b)) (hnot : none ∉ p.support),
      (projectWalk p hnot).support.map Option.some = p.support
  | _, _, Walk.nil, _ => by simp [projectWalk]
  | _, _, @Walk.cons _ _ _ none _ _ rest, hnot =>
    False.elim (hnot (by simp [Walk.support_cons, rest.start_mem_support]))
  | _, _, @Walk.cons _ _ _ (some _) _ hadj rest, hnot => by
    simp only [projectWalk, Walk.support_cons, List.map_cons,
      projectWalk_support rest (fun h => hnot (by simp [h]))]

private lemma projectWalk_isPath {W : Type*} {B : SimpleGraph W} {z : W}
    {a b : W} (p : (pendantGraph B z).Walk (some a) (some b)) (hnot : none ∉ p.support)
    (hp : p.IsPath) : (projectWalk p hnot).IsPath := by
  rw [Walk.isPath_def]
  have hnd : ((projectWalk p hnot).support.map Option.some).Nodup := by
    rw [projectWalk_support p hnot]; exact hp.support_nodup
  exact List.Nodup.of_map Option.some hnd

private lemma projectWalk_edges {W : Type*} {B : SimpleGraph W} {z : W} :
    ∀ {a b : W} (p : (pendantGraph B z).Walk (some a) (some b)) (hnot : none ∉ p.support),
      (projectWalk p hnot).edges.map (Sym2.map Option.some) = p.edges
  | _, _, Walk.nil, _ => by simp [projectWalk]
  | _, _, @Walk.cons _ _ _ none _ _ rest, hnot =>
    False.elim (hnot (by simp [Walk.support_cons, rest.start_mem_support]))
  | _, _, @Walk.cons _ _ _ (some _) _ hadj rest, hnot => by
    simp only [projectWalk, Walk.edges_cons, List.map_cons, Sym2.map_mk,
      projectWalk_edges rest (fun h => hnot (by simp [h]))]

private lemma projectWalk_edgeSet {W : Type*} {B : SimpleGraph W} {z : W}
    {a b : W} (p : (pendantGraph B z).Walk (some a) (some b)) (hnot : none ∉ p.support)
    (e : Sym2 W) :
    e ∈ (projectWalk p hnot).toSubgraph.edgeSet ↔
      Sym2.map Option.some e ∈ p.toSubgraph.edgeSet := by
  simp only [Walk.mem_edges_toSubgraph, ← projectWalk_edges p hnot, List.mem_map]
  constructor
  · intro he; exact ⟨e, he, rfl⟩
  · rintro ⟨e', he', hmap⟩
    have hinj : Function.Injective (Sym2.map (Option.some : W → Option W)) :=
      Sym2.map.injective (Option.some_injective W)
    rwa [← hinj hmap]

private lemma none_not_mem_support_of_edge_not_mem {W : Type*} {B : SimpleGraph W} {z : W}
    (P : PathPiece (pendantGraph B z))
    (hnot : s(none, some z) ∉ P.walk.toSubgraph.edgeSet) :
    none ∉ P.walk.support := by
  rcases P with ⟨pf, ps, pw, php, phne⟩
  dsimp only at hnot ⊢
  intro hmem
  have hlen : 0 < pw.length := by
    cases pw with
    | nil => exact absurd rfl phne
    | cons _ _ => simp
  have hex : ∃ u, s(none, u) ∈ pw.edges := by
    have haux : ∀ {a b : Option W} (p : (pendantGraph B z).Walk a b),
        0 < p.length → none ∈ p.support → ∃ u, s(none, u) ∈ p.edges := by
      intro a b p; induction p with
      | nil => intro h; simp at h
      | @cons a u b hadj rest ih =>
        intro _ hmem'
        simp only [Walk.support_cons, List.mem_cons] at hmem'
        rcases hmem' with rfl | hrest
        · exact ⟨u, by simp⟩
        · cases rest with
          | nil =>
            simp only [Walk.support_nil, List.mem_singleton] at hrest
            subst hrest; exact ⟨a, by simp [Sym2.eq_swap]⟩
          | cons _ _ =>
            obtain ⟨w, hw⟩ := ih (by simp) hrest
            exact ⟨w, List.mem_cons_of_mem _ hw⟩
    exact haux pw hlen hmem
  obtain ⟨u, hu⟩ := hex
  have hadj : (pendantGraph B z).Adj none u := pw.adj_of_mem_edges hu
  cases u with
  | none => exact hadj
  | some b =>
    have hbz : b = z := hadj
    subst hbz
    exact hnot (by rw [Walk.mem_edges_toSubgraph]; exact hu)

private def projectPiece {W : Type*} {B : SimpleGraph W} {z : W} :
    (P : PathPiece (pendantGraph B z)) →
    (s(none, some z) ∉ P.walk.toSubgraph.edgeSet) →
    PathPiece B
  | ⟨none, _, w, _, _⟩, hnot =>
    False.elim (none_not_mem_support_of_edge_not_mem ⟨none, _, w, ‹_›, ‹_›⟩ hnot w.start_mem_support)
  | ⟨_, none, w, _, _⟩, hnot =>
    False.elim (none_not_mem_support_of_edge_not_mem ⟨_, none, w, ‹_›, ‹_›⟩ hnot w.end_mem_support)
  | ⟨some a, some b, w, hp, hne⟩, hnot =>
    have hns : none ∉ w.support :=
      none_not_mem_support_of_edge_not_mem ⟨some a, some b, w, hp, hne⟩ hnot
    { fst := a, snd := b
      walk := projectWalk w hns
      isPath := projectWalk_isPath w hns hp
      ne_ends := fun h => hne (congrArg Option.some h) }

private lemma projectPiece_ends {W : Type*} {B : SimpleGraph W} {z : W}
    (P : PathPiece (pendantGraph B z))
    (hnot : s(none, some z) ∉ P.walk.toSubgraph.edgeSet) :
    some (projectPiece P hnot).fst = P.fst ∧ some (projectPiece P hnot).snd = P.snd := by
  have hns : none ∉ P.walk.support := none_not_mem_support_of_edge_not_mem P hnot
  rcases P with ⟨u, v, w, hp, hne⟩
  dsimp only at hnot hns ⊢
  cases u with
  | none => exact absurd w.start_mem_support hns
  | some a =>
    cases v with
    | none => exact absurd w.end_mem_support hns
    | some b => exact ⟨rfl, rfl⟩

private lemma projectPiece_edgeSet {W : Type*} {B : SimpleGraph W} {z : W}
    (P : PathPiece (pendantGraph B z))
    (hnot : s(none, some z) ∉ P.walk.toSubgraph.edgeSet) (e : Sym2 W) :
    e ∈ (projectPiece P hnot).walk.toSubgraph.edgeSet ↔
      Sym2.map Option.some e ∈ P.walk.toSubgraph.edgeSet := by
  have hns : none ∉ P.walk.support := none_not_mem_support_of_edge_not_mem P hnot
  rcases P with ⟨u, v, w, hp, hne⟩
  dsimp only at hnot hns ⊢
  cases u with
  | none => exact absurd w.start_mem_support hns
  | some a =>
    cases v with
    | none => exact absurd w.end_mem_support hns
    | some b => exact projectWalk_edgeSet w hns e

private lemma clean_project_pendant_even {W : Type*} [Fintype W] [DecidableEq W]
    (B : SimpleGraph W) [DecidableRel B.Adj]
    {z : W} (hz_ev : Even (B.degree z))
    (L' : List (PathPiece (pendantGraph B z)))
    (hclean' : IsCleanDecomp (pendantGraph B z) L') :
    ∃ L : List (PathPiece B),
      IsCleanDecomp B L ∧ ∀ v : W, v ≠ z → endCount L v = endCount L' (some v) := by
  classical
  let B' := pendantGraph B z
  have hz_odd' : Odd (B'.degree (some z)) := by
    rw [pendantGraph_degree_some_z B z]; rcases hz_ev with ⟨k, hk⟩; exact ⟨k, by omega⟩
  have hec'_z : endCount L' (some z) = 1 := hclean'.2.1 (some z) hz_odd'
  have hpend_mem : s(none, some z) ∈ edgeUnion L' := by rw [hclean'.1.2]; exact rfl
  rcases Set.mem_iUnion₂.mp hpend_mem with ⟨P, hPL', hP_pend⟩
  obtain ⟨L1, L2, hL'_eq⟩ := List.append_of_mem hPL'
  let rest' : List (PathPiece B') := L1 ++ L2
  have hrest'_disj : PairwiseEdgeDisj rest' := by
    have hpd := hclean'.1.1; rw [hL'_eq] at hpd
    rw [PairwiseEdgeDisj, List.pairwise_append] at hpd ⊢
    refine ⟨hpd.1, (List.pairwise_cons.mp hpd.2.1).2, fun a ha b hb => hpd.2.2 a ha b (List.mem_cons_of_mem P hb)⟩
  have hrest'_no_pend : ∀ Q ∈ rest', s(none, some z) ∉ Q.walk.toSubgraph.edgeSet := by
    intro Q hQ hQp
    have hpd := hclean'.1.1; rw [hL'_eq] at hpd
    rw [PairwiseEdgeDisj, List.pairwise_append] at hpd
    rcases List.mem_append.mp hQ with h1 | h2
    · exact Set.disjoint_left.mp (hpd.2.2 Q h1 P (List.mem_cons_self)) hQp hP_pend
    · exact Set.disjoint_left.mp ((List.pairwise_cons.mp hpd.2.1).1 Q h2) hP_pend hQp
  have hrest'_disj_P : ∀ Q ∈ rest', Disjoint Q.walk.toSubgraph.edgeSet P.walk.toSubgraph.edgeSet := by
    intro Q hQ
    have hpd := hclean'.1.1; rw [hL'_eq] at hpd
    rw [PairwiseEdgeDisj, List.pairwise_append] at hpd
    rcases List.mem_append.mp hQ with h1 | h2
    · exact hpd.2.2 Q h1 P (List.mem_cons_self)
    · exact ((List.pairwise_cons.mp hpd.2.1).1 Q h2).symm
  let rest : List (PathPiece B) := rest'.pmap projectPiece hrest'_no_pend
  have hrest_ec : ∀ v : W, endCount rest v = endCount rest' (some v) := by
    intro v
    have haux : ∀ (l : List (PathPiece B'))
        (hl : ∀ Q ∈ l, s(none, some z) ∉ Q.walk.toSubgraph.edgeSet),
        endCount (l.pmap projectPiece hl) v = endCount l (some v) := by
      intro l; induction l with
      | nil => intro _; simp [endCount]
      | cons Q tl ih =>
        intro hl
        simp only [List.pmap, endCount_cons]
        have he := projectPiece_ends Q (hl Q List.mem_cons_self)
        have hiff : (v = (projectPiece Q (hl Q List.mem_cons_self)).fst ∨
            v = (projectPiece Q (hl Q List.mem_cons_self)).snd) ↔
            (some v = Q.fst ∨ some v = Q.snd) := by
          rw [← he.1, ← he.2]; simp
        rw [if_congr hiff rfl rfl, ih (fun R hR => hl R (List.mem_cons_of_mem Q hR))]
    exact haux rest' hrest'_no_pend
  have hrest_disj : PairwiseEdgeDisj rest := by
    have haux : ∀ (l : List (PathPiece B'))
        (hl : ∀ Q ∈ l, s(none, some z) ∉ Q.walk.toSubgraph.edgeSet),
        PairwiseEdgeDisj l → PairwiseEdgeDisj (l.pmap projectPiece hl) := by
      intro l; induction l with
      | nil => intro _ _; exact List.Pairwise.nil
      | cons Q tl ih =>
        intro hl hpd
        simp only [List.pmap]
        rw [PairwiseEdgeDisj, List.pairwise_cons] at hpd ⊢
        refine ⟨fun R hR => ?_, ih (fun A hA => hl A (List.mem_cons_of_mem Q hA)) hpd.2⟩
        rcases List.mem_pmap.mp hR with ⟨A, hA, rfl⟩
        rw [Set.disjoint_left]; intro e he1 he2
        rw [projectPiece_edgeSet] at he1 he2
        exact Set.disjoint_left.mp (hpd.1 A hA) he1 he2
    exact haux rest' hrest'_no_pend hrest'_disj
  have hrest_edge : ∀ e : Sym2 W, e ∈ edgeUnion rest ↔ Sym2.map Option.some e ∈ edgeUnion rest' := by
    intro e; simp only [edgeUnion, Set.mem_iUnion, rest, List.mem_pmap]
    constructor
    · rintro ⟨_, ⟨Q, hQ, rfl⟩, he⟩
      exact ⟨Q, hQ, (projectPiece_edgeSet Q (hrest'_no_pend Q hQ) e).mp he⟩
    · rintro ⟨Q, hQ, he⟩
      exact ⟨projectPiece Q (hrest'_no_pend Q hQ), ⟨Q, hQ, rfl⟩,
        (projectPiece_edgeSet Q (hrest'_no_pend Q hQ) e).mpr he⟩
  have hL'_ec_split : ∀ u : Option W,
      endCount L' u = (if u = P.fst ∨ u = P.snd then 1 else 0) + endCount rest' u := fun u => by
    have h1 : ∀ (a b : List (PathPiece B')), endCount (a ++ b) u = endCount a u + endCount b u :=
      fun a b => by simp [endCount, List.countP_append]
    rw [hL'_eq, h1, endCount_cons, h1]; omega
  have hL'_u_split : ∀ e : Sym2 (Option W),
      e ∈ B'.edgeSet ↔ e ∈ P.walk.toSubgraph.edgeSet ∨ e ∈ edgeUnion rest' := fun e => by
    rw [← hclean'.1.2, hL'_eq]
    simp only [edgeUnion, Set.mem_iUnion, List.mem_append, List.mem_cons, rest']
    constructor
    · rintro ⟨Q, hQ1 | rfl | hQ2, he⟩
      · exact Or.inr ⟨Q, Or.inl hQ1, he⟩
      · exact Or.inl he
      · exact Or.inr ⟨Q, Or.inr hQ2, he⟩
    · rintro (he | ⟨Q, hQ1 | hQ2, he⟩)
      · exact ⟨P, Or.inr (Or.inl rfl), he⟩
      · exact ⟨Q, Or.inl hQ1, he⟩
      · exact ⟨Q, Or.inr (Or.inr hQ2), he⟩
  have hnone_end : P.fst = none ∨ P.snd = none := by
    by_contra hnot_end; push Not at hnot_end
    have hmem_s : none ∈ P.walk.support := by
      have hed : s(none, some z) ∈ P.walk.edges := by rwa [← Walk.mem_edges_toSubgraph]
      exact Walk.fst_mem_support_of_mem_edges P.walk hed
    have htwo : ∀ {a b : Option W} (p : B'.Walk a b),
        p.IsPath → none ∈ p.support → a ≠ none → b ≠ none → False := by
      intro a b p; induction p with
      | nil => intro _ hm ha _; simp at hm; exact ha hm.symm
      | @cons a u b hadj rest ih =>
        intro hp hm ha hb
        simp only [Walk.support_cons, List.mem_cons] at hm
        rcases hm with rfl | hrest
        · exact ha rfl
        · by_cases hu : u = none
          · subst hu
            cases rest with
            | nil => exact hb rfl
            | @cons _ w _ hadj2 _ =>
              have hnd := hp.support_nodup
              simp only [Walk.support_cons, List.nodup_cons, List.mem_cons] at hnd
              have haw : a = w := by
                cases a with
                | none => exact absurd hadj (by simp [B', pendantGraph])
                | some a' =>
                  cases w with
                  | none => exact absurd hadj2 (by simp [B', pendantGraph])
                  | some w' =>
                    have h1 : a' = z := hadj; have h2 : w' = z := hadj2; rw [h1, h2]
              exact hnd.1 (by simp [haw])
          · exact ih hp.of_cons hrest hu hb
    exact htwo P.walk P.isPath hmem_s hnot_end.1 hnot_end.2
  obtain ⟨b_end, wP, hwP_path, hwP_ne, hwP_edges, hwP_ends⟩ :
      ∃ (b_end : Option W) (wP : B'.Walk none b_end),
        wP.IsPath ∧ none ≠ b_end ∧
        wP.toSubgraph.edgeSet = P.walk.toSubgraph.edgeSet ∧
        (∀ u : Option W, (u = none ∨ u = b_end) ↔ (u = P.fst ∨ u = P.snd)) := by
    have haux : ∀ (P0 : PathPiece B'), P0.fst = none ∨ P0.snd = none →
        ∃ (b_end : Option W) (wP : B'.Walk none b_end),
          wP.IsPath ∧ none ≠ b_end ∧
          wP.toSubgraph.edgeSet = P0.walk.toSubgraph.edgeSet ∧
          (∀ u : Option W, (u = none ∨ u = b_end) ↔ (u = P0.fst ∨ u = P0.snd)) := by
      rintro ⟨pf, ps, pw, php, phne⟩ hne0
      dsimp only at hne0 ⊢
      rcases hne0 with rfl | rfl
      · exact ⟨ps, pw, php, phne, rfl, fun _ => Iff.rfl⟩
      · refine ⟨pf, pw.reverse, php.reverse, phne.symm, ?_, fun u => by rw [or_comm]⟩
        ext e; simp
    exact haux P hnone_end
  cases hwP_eq : wP with
  | nil => exact absurd rfl hwP_ne
  | @cons _ mid _ hmid tail =>
    rw [hwP_eq] at hwP_path hwP_edges
    have hmid_eq : mid = some z := by
      cases mid with
      | none => exact absurd hmid (by simp [B', pendantGraph])
      | some m => exact congrArg Option.some hmid
    subst hmid_eq
    have hnone_not_tail : none ∉ tail.support := by
      have hnd := hwP_path.support_nodup
      simp only [Walk.support_cons, List.nodup_cons] at hnd; exact hnd.1
    cases hb_eq : b_end with
    | none => exact absurd hb_eq.symm hwP_ne
    | some t_end =>
      subst hb_eq
      have hclean_of_ec : ∀ (L : List (PathPiece B)), IsPathListDecomp B L →
          (endCount L z = 0 ∨ endCount L z = 2) →
          (∀ v : W, v ≠ z → endCount L v = endCount L' (some v)) →
          IsCleanDecomp B L := by
        intro L hpd hcz hne
        refine ⟨hpd, ?_, ?_⟩
        · intro v hv_odd
          have hvz : v ≠ z := fun h => Nat.not_even_iff_odd.mpr hv_odd (h ▸ hz_ev)
          rw [hne v hvz]
          exact hclean'.2.1 (some v) (by rw [pendantGraph_degree_some_ne B hvz]; exact hv_odd)
        · intro v hv_ev
          by_cases hvz : v = z
          · subst v; exact hcz
          · rw [hne v hvz]
            exact hclean'.2.2 (some v) (by rw [pendantGraph_degree_some_ne B hvz]; exact hv_ev)
      by_cases htz : t_end = z
      · have htail_nil : tail.edges = [] := by
          subst htz
          cases tail with
          | nil => rfl
          | cons _ _ =>
            exfalso
            have hnd := hwP_path.of_cons.support_nodup
            simp only [Walk.support_cons, List.nodup_cons] at hnd
            exact hnd.1 (Walk.end_mem_support _)
        have hP_only : ∀ e : Sym2 W, Sym2.map Option.some e ∉ P.walk.toSubgraph.edgeSet := by
          intro e he
          rw [← hwP_edges, Walk.mem_edges_toSubgraph, Walk.edges_cons, htail_nil,
            List.mem_singleton] at he
          induction e using Sym2.ind with | _ a b =>
          simp only [Sym2.map_mk, Sym2.eq_iff] at he
          rcases he with ⟨h1, _⟩ | ⟨_, h2⟩
          · cases h1
          · cases h2
        have hrest_u : edgeUnion rest = B.edgeSet := by
          ext e; rw [hrest_edge e]
          have hBe : e ∈ B.edgeSet ↔ Sym2.map Option.some e ∈ B'.edgeSet := by
            induction e using Sym2.ind with | _ a b => rfl
          rw [hBe, hL'_u_split]; exact ⟨Or.inr, fun h => h.resolve_left (hP_only e)⟩
        have hec_z : endCount rest z = 0 := by
          rw [hrest_ec z]
          have h1 := hL'_ec_split (some z)
          have hcond : some z = P.fst ∨ some z = P.snd :=
            (hwP_ends (some z)).mp (Or.inr (congrArg Option.some htz.symm))
          rw [if_pos hcond, hec'_z] at h1; omega
        have hec_ne : ∀ v : W, v ≠ z → endCount rest v = endCount L' (some v) := fun v hvz => by
          rw [hrest_ec v]
          have h1 := hL'_ec_split (some v)
          have hcond : ¬(some v = P.fst ∨ some v = P.snd) := by
            rw [← hwP_ends (some v)]; simp [htz, hvz]
          rw [if_neg hcond, zero_add] at h1; exact h1.symm
        exact ⟨rest, hclean_of_ec rest ⟨hrest_disj, hrest_u⟩ (Or.inl hec_z) hec_ne, hec_ne⟩
      · let P_trim : PathPiece B :=
          { fst := z, snd := t_end
            walk := projectWalk tail hnone_not_tail
            isPath := projectWalk_isPath tail hnone_not_tail hwP_path.of_cons
            ne_ends := fun h => htz h.symm }
        have hP_trim_e : ∀ e : Sym2 W,
            e ∈ P_trim.walk.toSubgraph.edgeSet ↔ Sym2.map Option.some e ∈ P.walk.toSubgraph.edgeSet := fun e => by
          rw [projectWalk_edgeSet tail hnone_not_tail e, ← hwP_edges]
          simp only [Walk.mem_edges_toSubgraph, Walk.edges_cons, List.mem_cons]
          constructor
          · exact Or.inr
          · rintro (heq | hmem)
            · exfalso; induction e using Sym2.ind with | _ a b =>
              simp only [Sym2.map_mk, Sym2.eq_iff] at heq
              rcases heq with ⟨h1, _⟩ | ⟨_, h2⟩
              · cases h1
              · cases h2
            · exact hmem
        have hpd : PairwiseEdgeDisj (P_trim :: rest) := by
          rw [PairwiseEdgeDisj, List.pairwise_cons]
          refine ⟨fun Q hQ => Set.disjoint_left.mpr (fun e he1 he2 => ?_), hrest_disj⟩
          rcases List.mem_pmap.mp hQ with ⟨Q', hQ', rfl⟩
          rw [hP_trim_e] at he1; rw [projectPiece_edgeSet] at he2
          exact Set.disjoint_left.mp (hrest'_disj_P Q' hQ') he2 he1
        have hu : edgeUnion (P_trim :: rest) = B.edgeSet := by
          ext e; rw [edgeUnion_cons, Set.mem_union, hP_trim_e e, hrest_edge e]
          have hBe : e ∈ B.edgeSet ↔ Sym2.map Option.some e ∈ B'.edgeSet := by
            induction e using Sym2.ind with | _ a b => rfl
          rw [hBe, hL'_u_split]
        have hec_z : endCount (P_trim :: rest) z = 2 := by
          rw [endCount_cons, if_pos (Or.inl rfl), hrest_ec z]
          have h1 := hL'_ec_split (some z)
          have hcond : ¬(some z = P.fst ∨ some z = P.snd) := by
            rw [← hwP_ends (some z)]; simp [Ne.symm htz]
          rw [if_neg hcond, zero_add, hec'_z] at h1; omega
        have hec_ne : ∀ v : W, v ≠ z → endCount (P_trim :: rest) v = endCount L' (some v) := fun v hvz => by
          rw [endCount_cons, hrest_ec v]
          have h1 := hL'_ec_split (some v)
          have hiff : (v = z ∨ v = t_end) ↔ (some v = P.fst ∨ some v = P.snd) := by
            rw [← hwP_ends (some v)]; simp [hvz]
          rw [if_congr hiff rfl rfl]; exact h1.symm
        exact ⟨P_trim :: rest, hclean_of_ec (P_trim :: rest) ⟨hpd, hu⟩ (Or.inr hec_z) hec_ne, hec_ne⟩

private lemma pendantGraph_evenVerts {W : Type*} [Fintype W] [DecidableEq W]
    (B : SimpleGraph W) [DecidableRel B.Adj] {z : W} (hz_ev : Even (B.degree z)) :
    C1OrderedEvenMatching.evenVerts (pendantGraph B z) =
      ((C1OrderedEvenMatching.evenVerts B).erase z).image Option.some := by
  ext u
  simp only [C1OrderedEvenMatching.evenVerts, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_image, Finset.mem_erase]
  cases u with
  | none =>
    have h1 : (pendantGraph B z).degree none = 1 := pendantGraph_degree_none B z
    simp [h1]
  | some v =>
    by_cases hvz : v = z
    · subst v
      have hodd_z : ¬ Even ((pendantGraph B z).degree (some z)) := by
        rw [pendantGraph_degree_some_z B z]; rcases hz_ev with ⟨k, hk⟩; intro ⟨m, hm⟩; omega
      simp [hodd_z]
    · rw [pendantGraph_degree_some_ne B hvz]
      constructor
      · intro hv; exact ⟨v, ⟨hvz, hv⟩, rfl⟩
      · rintro ⟨w, ⟨_, hw⟩, hEq⟩; cases hEq; exact hw

/-- **ALL-`n`, ALL-`Δ` Double-Pendant Reduction for `|V_E(B)| = 7, |B₀| ≤ 4`:**
Every connected odd-order graph `B` with `|V_E(B)| = 7` satisfies `HalfCleanAt B B₀` for EVERY
`B₀ ⊆ V_E(B)` with `B₀.card ≤ 4`! (Attaches two pendant leaves at `z₁, z₂ ∈ V_E(B) \ B₀` to reach
an odd-order `|V_E| = 5` graph with `z₃` still outside `B₀`, calls `T2Card9G5.halfCleanAt_of_odd_g5_proper`,
and peels both pendants cleanly!) -/
theorem halfCleanAt_of_odd_g7_card_le_four {W : Type*} [Fintype W] [DecidableEq W]
    (B : SimpleGraph W) [DecidableRel B.Adj]
    (hodd : Odd (Fintype.card W)) (hconn : B.Connected)
    (hg7 : (C1OrderedEvenMatching.evenVerts B).card = 7)
    {B₀ : Finset W} (hB₀_sub : B₀ ⊆ C1OrderedEvenMatching.evenVerts B)
    (hB₀_le4 : B₀.card ≤ 4) :
    ∃ L : List (PathPiece B),
      IsCleanDecomp B L ∧ 2 * (B₀ ∩ evenSupport B L).card ≤ B₀.card := by
  classical
  let E := C1OrderedEvenMatching.evenVerts B
  have hsdiff_ge3 : 3 ≤ (E \ B₀).card := by
    rw [Finset.card_sdiff_of_subset hB₀_sub]; omega
  obtain ⟨z₁, hz1_mem⟩ := Finset.card_pos.mp (by omega : 0 < (E \ B₀).card)
  have hcard2 : 2 ≤ ((E \ B₀).erase z₁).card := by
    rw [Finset.card_erase_of_mem hz1_mem]; omega
  obtain ⟨z₂, hz2_mem⟩ := Finset.card_pos.mp (by omega : 0 < ((E \ B₀).erase z₁).card)
  have hcard1 : 1 ≤ (((E \ B₀).erase z₁).erase z₂).card := by
    rw [Finset.card_erase_of_mem hz2_mem]; omega
  obtain ⟨z₃, hz3_mem⟩ := Finset.card_pos.mp (by omega : 0 < (((E \ B₀).erase z₁).erase z₂).card)
  have hz1_E : z₁ ∈ E := (Finset.mem_sdiff.mp hz1_mem).1
  have hz1_not : z₁ ∉ B₀ := (Finset.mem_sdiff.mp hz1_mem).2
  have hz21 : z₂ ≠ z₁ := (Finset.mem_erase.mp hz2_mem).1
  have hz2_E : z₂ ∈ E := (Finset.mem_sdiff.mp (Finset.mem_erase.mp hz2_mem).2).1
  have hz2_not : z₂ ∉ B₀ := (Finset.mem_sdiff.mp (Finset.mem_erase.mp hz2_mem).2).2
  have hz32 : z₃ ≠ z₂ := (Finset.mem_erase.mp hz3_mem).1
  have hz31 : z₃ ≠ z₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hz3_mem).2).1
  have hz3_E : z₃ ∈ E := (Finset.mem_sdiff.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hz3_mem).2).2).1
  have hz3_not : z₃ ∉ B₀ := (Finset.mem_sdiff.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hz3_mem).2).2).2
  have hz1_ev : Even (B.degree z₁) := (Finset.mem_filter.mp hz1_E).2
  have hz2_ev : Even (B.degree z₂) := (Finset.mem_filter.mp hz2_E).2
  let B₁ := pendantGraph B z₁
  have hconn₁ : B₁.Connected := pendantGraph_connected hconn z₁
  have hVE₁ : C1OrderedEvenMatching.evenVerts B₁ = (E.erase z₁).image Option.some :=
    pendantGraph_evenVerts B hz1_ev
  have hVE₁_card : (C1OrderedEvenMatching.evenVerts B₁).card = 6 := by
    rw [hVE₁, Finset.card_image_of_injective _ (Option.some_injective W), Finset.card_erase_of_mem hz1_E]
    exact by dsimp only [E]; rw [hg7]
  have hz2_ev₁ : Even (B₁.degree (some z₂)) := by
    rw [pendantGraph_degree_some_ne B hz21]; exact hz2_ev
  have hz2_E₁ : some z₂ ∈ C1OrderedEvenMatching.evenVerts B₁ :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz2_ev₁⟩
  let B₂ := pendantGraph B₁ (some z₂)
  have hodd₂ : Odd (Fintype.card (Option (Option W))) := by
    rw [Fintype.card_option, Fintype.card_option]; rcases hodd with ⟨k, hk⟩; exact ⟨k + 1, by omega⟩
  have hconn₂ : B₂.Connected := pendantGraph_connected hconn₁ (some z₂)
  have hVE₂ : C1OrderedEvenMatching.evenVerts B₂ =
      ((C1OrderedEvenMatching.evenVerts B₁).erase (some z₂)).image Option.some :=
    pendantGraph_evenVerts B₁ hz2_ev₁
  have hVE₂_card : (C1OrderedEvenMatching.evenVerts B₂).card = 5 := by
    rw [hVE₂, Finset.card_image_of_injective _ (Option.some_injective (Option W)),
      Finset.card_erase_of_mem hz2_E₁, hVE₁_card]
  let B₀₁ : Finset (Option W) := B₀.image Option.some
  let B₀₂ : Finset (Option (Option W)) := B₀₁.image Option.some
  have hB₀₂_sub : B₀₂ ⊆ C1OrderedEvenMatching.evenVerts B₂ := by
    intro u hu
    rcases Finset.mem_image.mp hu with ⟨u1, hu1, rfl⟩
    rcases Finset.mem_image.mp hu1 with ⟨v, hvB, rfl⟩
    have hv1 : v ≠ z₁ := fun h => hz1_not (h ▸ hvB)
    have hv2 : v ≠ z₂ := fun h => hz2_not (h ▸ hvB)
    rw [hVE₂]
    refine Finset.mem_image.mpr ⟨some v, Finset.mem_erase.mpr ⟨by simp [hv2], ?_⟩, rfl⟩
    rw [hVE₁]
    exact Finset.mem_image.mpr ⟨v, Finset.mem_erase.mpr ⟨hv1, hB₀_sub hvB⟩, rfl⟩
  have hz3_E₂ : some (some z₃) ∈ C1OrderedEvenMatching.evenVerts B₂ := by
    rw [hVE₂]
    refine Finset.mem_image.mpr ⟨some z₃, Finset.mem_erase.mpr ⟨by simp [hz32], ?_⟩, rfl⟩
    rw [hVE₁]
    exact Finset.mem_image.mpr ⟨z₃, Finset.mem_erase.mpr ⟨hz31, hz3_E⟩, rfl⟩
  have hz3_not₂ : some (some z₃) ∉ B₀₂ := by
    intro h
    rcases Finset.mem_image.mp h with ⟨u1, hu1, hEq1⟩
    cases hEq1
    rcases Finset.mem_image.mp hu1 with ⟨v, hvB, hEq2⟩
    cases hEq2
    exact hz3_not hvB
  obtain ⟨L₂, hcl₂, hhalf₂⟩ :=
    T2Card9G5.halfCleanAt_of_odd_g5_proper B₂ hodd₂ hconn₂ hVE₂_card hB₀₂_sub hz3_E₂ hz3_not₂
  obtain ⟨L₁, hcl₁, hec₁⟩ := clean_project_pendant_even B₁ hz2_ev₁ L₂ hcl₂
  obtain ⟨L, hcl, hec⟩ := clean_project_pendant_even B hz1_ev L₁ hcl₁
  have hinj2 : Function.Injective (fun v : W => some (some v)) :=
    (Option.some_injective (Option W)).comp (Option.some_injective W)
  have hB₀₂_eq : B₀₂ = B₀.image (fun v => some (some v)) := by
    ext u; simp [B₀₂, B₀₁]
  have hB₀₂_card : B₀₂.card = B₀.card := by
    rw [hB₀₂_eq, Finset.card_image_of_injective _ hinj2]
  have hinter_eq : B₀₂ ∩ evenSupport B₂ L₂ = (B₀ ∩ evenSupport B L).image (fun v => some (some v)) := by
    ext u
    simp only [hB₀₂_eq, Finset.mem_inter, Finset.mem_image, mem_evenSupport]
    constructor
    · rintro ⟨⟨v, hvB, rfl⟩, _, hec2⟩
      have hv1 : v ≠ z₁ := fun h => hz1_not (h ▸ hvB)
      have hv2 : v ≠ z₂ := fun h => hz2_not (h ▸ hvB)
      have hv2' : some v ≠ some z₂ := fun h => hv2 (Option.some.inj h)
      refine ⟨v, ⟨hvB, (Finset.mem_filter.mp (hB₀_sub hvB)).2, ?_⟩, rfl⟩
      rw [hec v hv1, hec₁ (some v) hv2']; exact hec2
    · rintro ⟨v, ⟨hvB, hv_ev, hec0⟩, rfl⟩
      have hv1 : v ≠ z₁ := fun h => hz1_not (h ▸ hvB)
      have hv2 : v ≠ z₂ := fun h => hz2_not (h ▸ hvB)
      have hv2' : some v ≠ some z₂ := fun h => hv2 (Option.some.inj h)
      refine ⟨⟨v, hvB, rfl⟩, ?_, ?_⟩
      · rw [pendantGraph_degree_some_ne B₁ hv2', pendantGraph_degree_some_ne B hv1]; exact hv_ev
      · rw [← hec₁ (some v) hv2', ← hec v hv1]; exact hec0
  have hinter_card : (B₀ ∩ evenSupport B L).card = (B₀₂ ∩ evenSupport B₂ L₂).card := by
    rw [hinter_eq, Finset.card_image_of_injective _ hinj2]
  exact ⟨L, hcl, by rw [hinter_card, ← hB₀₂_card]; exact hhalf₂⟩

/- ## Section 3: Proper-Subset `HalfCleanAt` for ALL 2-Connected `|V| = 9, |V_E| = 7` Blocks -/

private lemma sum_endCount_eq_two_mul_length {W : Type*} [Fintype W] [DecidableEq W]
    {G : SimpleGraph W} (L : List (PathPiece G)) :
    ∑ v : W, endCount L v = 2 * L.length := by
  induction L with
  | nil => simp [endCount]
  | cons P tl ih =>
    simp only [endCount_cons, Finset.sum_add_distrib, List.length_cons]
    have hP : ∑ v : W, (if v = P.fst ∨ v = P.snd then 1 else 0) = 2 := by
      have h1 : ∑ v : W, (if v = P.fst ∨ v = P.snd then 1 else 0) =
          (Finset.univ.filter (fun v : W => v = P.fst ∨ v = P.snd)).card := by
        rw [Finset.card_filter]
      rw [h1]
      have hset : Finset.univ.filter (fun v : W => v = P.fst ∨ v = P.snd) = {P.fst, P.snd} := by
        ext v; simp
      rw [hset, Finset.card_pair P.ne_ends]
    omega

private lemma exists_two_odd_verts_g7 {W : Type*} [Fintype W] [DecidableEq W]
    (B : SimpleGraph W) [DecidableRel B.Adj]
    (hcard : Fintype.card W = 9)
    (hg7 : (C1OrderedEvenMatching.evenVerts B).card = 7) :
    ∃ o₁ o₂ : W, o₁ ≠ o₂ ∧ Odd (B.degree o₁) ∧ Odd (B.degree o₂) ∧
      ∀ v : W, Odd (B.degree v) ↔ v = o₁ ∨ v = o₂ := by
  classical
  let O := Finset.univ \ C1OrderedEvenMatching.evenVerts B
  have hO_card : O.card = 2 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hcard, hg7]
  obtain ⟨o₁, o₂, hne, hO_eq⟩ := Finset.card_eq_two.mp hO_card
  have hmem_iff : ∀ v : W, v ∈ O ↔ Odd (B.degree v) := fun v => by
    simp only [O, C1OrderedEvenMatching.evenVerts, Finset.mem_sdiff, Finset.mem_univ,
      Finset.mem_filter, true_and, Nat.not_even_iff_odd]
  refine ⟨o₁, o₂, hne, (hmem_iff o₁).mp (hO_eq ▸ Finset.mem_insert_self _ _),
    (hmem_iff o₂).mp (hO_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)), fun v => ?_⟩
  rw [← hmem_iff v, hO_eq, Finset.mem_insert, Finset.mem_singleton]

/-- Sub-lemma 3A: `del-z` for an even vertex `z ∈ V_E(B) \ B₀` when `|B₀| ∈ {5, 6}`, covering ALL
degree/neighborhood configurations except the two `|B₀| = 5` configurations
`(d = 4, q = 2, r = 2)` and `(d = 6, q = 2, r = 4)`. -/
private lemma halfCleanAt_g7_del_even {W : Type*} [Fintype W] [DecidableEq W]
    (B : SimpleGraph W) [DecidableRel B.Adj]
    (h2c : IsTwoConnected B) (hcard : Fintype.card W = 9)
    (hg7 : (C1OrderedEvenMatching.evenVerts B).card = 7)
    {B₀ : Finset W} (hB₀_sub : B₀ ⊆ C1OrderedEvenMatching.evenVerts B)
    (hB₀_56 : B₀.card = 5 ∨ B₀.card = 6)
    {z : W} (hzE : z ∈ C1OrderedEvenMatching.evenVerts B) (hz_not : z ∉ B₀)
    (hnot_422 : ¬ (B₀.card = 5 ∧ B.degree z = 4 ∧
      ((B.neighborFinset z).filter (fun v => Odd (B.degree v))).card = 2 ∧
      (B₀ ∩ B.neighborFinset z).card = 2))
    (hnot_624 : ¬ (B₀.card = 5 ∧ B.degree z = 6 ∧
      ((B.neighborFinset z).filter (fun v => Odd (B.degree v))).card = 2 ∧
      (B₀ ∩ B.neighborFinset z).card = 4)) :
    ∃ L : List (PathPiece B),
      IsCleanDecomp B L ∧ 2 * (B₀ ∩ evenSupport B L).card ≤ B₀.card := by
  classical
  let H := deleteVertexEdges B z
  let N := B.neighborFinset z
  let R := B₀ ∩ N
  let B₀' := B₀ \ insert z N
  let Q := N.filter (fun v => Odd (B.degree v))
  change ¬ (B₀.card = 5 ∧ B.degree z = 4 ∧ Q.card = 2 ∧ R.card = 2) at hnot_422
  change ¬ (B₀.card = 5 ∧ B.degree z = 6 ∧ Q.card = 2 ∧ R.card = 4) at hnot_624
  have hz_ev : Even (B.degree z) := (Finset.mem_filter.mp hzE).2
  have hB₀_ev : ∀ w ∈ B₀, Even (B.degree w) := fun w hw => (Finset.mem_filter.mp (hB₀_sub hw)).2
  have hdz_ge2 : 2 ≤ B.degree z := T2Card9G5.min_deg_ge_two_of_twoConnected h2c z
  have hdz_le8 : B.degree z ≤ 8 := by
    have hlt := B.degree_lt_card_verts z; omega
  have hdz_cases : B.degree z = 2 ∨ B.degree z = 4 ∨ B.degree z = 6 ∨ B.degree z = 8 := by
    rcases hz_ev with ⟨k, hk⟩; omega
  have hr_b'_sum : R.card + B₀'.card = B₀.card := by
    have hdisj : Disjoint R B₀' := Finset.disjoint_left.mpr (fun v h1 h2 =>
      (Finset.mem_sdiff.mp h2).2 (Finset.mem_insert_of_mem (Finset.mem_inter.mp h1).2))
    have hunion : R ∪ B₀' = B₀ := by
      ext v; simp only [R, B₀', Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff, Finset.mem_insert]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro hv
        have hvz : v ≠ z := fun h => hz_not (h ▸ hv)
        by_cases hvN : v ∈ N
        · exact Or.inl ⟨hv, hvN⟩
        · exact Or.inr ⟨hv, by simp [hvz, hvN]⟩
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  have hdisj_RQ : Disjoint R Q := Finset.disjoint_left.mpr (fun v h1 h2 =>
    Nat.not_even_iff_odd.mpr (Finset.mem_filter.mp h2).2 (hB₀_ev v (Finset.mem_inter.mp h1).1))
  have hrq_le_d : R.card + Q.card ≤ B.degree z := by
    rw [← Finset.card_union_of_disjoint hdisj_RQ, ← B.card_neighborFinset_eq_degree z]
    exact Finset.card_le_card (Finset.union_subset Finset.inter_subset_right (Finset.filter_subset _ _))
  have hd_le_rq : B.degree z ≤ R.card + Q.card + (7 - 1 - B₀.card) := by
    have hsub : N \ (R ∪ Q) ⊆ (C1OrderedEvenMatching.evenVerts B).erase z \ B₀ := by
      intro v hv
      rcases Finset.mem_sdiff.mp hv with ⟨hvN, hv_not⟩
      have hvz : v ≠ z := ((mem_neighborFinset B z v).mp hvN).ne.symm
      have hv_ev : Even (B.degree v) := by
        rcases Nat.even_or_odd (B.degree v) with hev | hodd
        · exact hev
        · exact absurd (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hvN, hodd⟩)) hv_not
      have hv_notB : v ∉ B₀ := fun hvB => hv_not (Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hvB, hvN⟩))
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hvz, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv_ev⟩⟩, hv_notB⟩
    have hB₀_sub_er : B₀ ⊆ (C1OrderedEvenMatching.evenVerts B).erase z := fun v hv =>
      Finset.mem_erase.mpr ⟨fun h => hz_not (h ▸ hv), hB₀_sub hv⟩
    have hle := Finset.card_le_card hsub
    rw [Finset.card_sdiff_of_subset (Finset.union_subset Finset.inter_subset_right (Finset.filter_subset _ _)),
      Finset.card_union_of_disjoint hdisj_RQ, B.card_neighborFinset_eq_degree z,
      Finset.card_sdiff_of_subset hB₀_sub_er, Finset.card_erase_of_mem hzE, hg7] at hle
    omega
  obtain ⟨o₁, o₂, ho12, ho1_odd, ho2_odd, hodd_iff⟩ := exists_two_odd_verts_g7 B hcard hg7
  have hQ_sub_o : Q ⊆ {o₁, o₂} := fun v hv => by
    have := (hodd_iff v).mp (Finset.mem_filter.mp hv).2
    simpa using this
  have hQ_le2 : Q.card ≤ 2 := (Finset.card_le_card hQ_sub_o).trans (Finset.card_pair ho12).le
  have hH_odd_R : ∀ v ∈ R, Odd (H.degree v) := fun v hv => by
    have hvN := (Finset.mem_inter.mp hv).2
    have hev := hB₀_ev v (Finset.mem_inter.mp hv).1
    have hd : H.degree v + 1 = B.degree v := deleteVertexEdges_degree_adj B ((mem_neighborFinset B z v).mp hvN)
    have hpos : 0 < B.degree v := by
      rw [← B.card_neighborFinset_eq_degree]
      exact Finset.card_pos.mpr ⟨z, (mem_neighborFinset B v z).mpr ((mem_neighborFinset B z v).mp hvN).symm⟩
    rcases hev with ⟨m, hm⟩; exact ⟨m - 1, by omega⟩
  have hH_ev_Q : ∀ v ∈ Q, Even (H.degree v) := fun v hv => by
    rcases Finset.mem_filter.mp hv with ⟨hvN, hodd⟩
    have hd : H.degree v + 1 = B.degree v := deleteVertexEdges_degree_adj B ((mem_neighborFinset B z v).mp hvN)
    rcases hodd with ⟨m, hm⟩; exact ⟨m, by omega⟩
  have hH_ev_B0' : ∀ v ∈ B₀', Even (H.degree v) := fun v hv => by
    rcases Finset.mem_sdiff.mp hv with ⟨hvB, hv_not⟩
    simp only [Finset.mem_insert, not_or] at hv_not
    have hd := deleteVertexEdges_degree_not_adj B hv_not.1 (fun h => hv_not.2 ((mem_neighborFinset B z v).mpr h))
    exact hd.symm ▸ hB₀_ev v hvB
  -- Helper: finish from ANY `L_H` and target `e_R` when `e = e_R + q_hit ≤ 2` (0-cont) OR `(e = 3, d ∈ {6, 8})`!
  have hfinish_0_or_3 : ∀ (L_H : List (PathPiece H)) (hcl_H : IsCleanDecomp H L_H) (e_R : ℕ),
      2 * e_R ≤ R.card + 1 →
      2 * ((R.card - e_R) + (B₀' ∩ evenSupport H L_H).card) ≤ B₀.card →
      (e_R + (Q ∩ evenSupport H L_H).card ≤ 2 ∨
        (e_R + (Q ∩ evenSupport H L_H).card = 3 ∧ (B.degree z = 6 ∨ B.degree z = 8))) →
      ∃ L : List (PathPiece B), IsCleanDecomp B L ∧ 2 * (B₀ ∩ evenSupport B L).card ≤ B₀.card := by
    intro L_H hcl_H e_R heR_half hbound hcase
    let Q_hit := Q ∩ evenSupport H L_H
    have hdisj_RQh : Disjoint R Q_hit := Disjoint.mono_right Finset.inter_subset_left hdisj_RQ
    obtain ⟨R_sub, ext, hR_sub, hR_card, hnd_v, hnd_i, hset, hlen, hend⟩ :=
      exists_exact_endpoint_matching L_H R Q_hit hdisj_RQh
        (fun u hu => hcl_H.2.1 u (hH_odd_R u hu))
        (fun o ho => (mem_evenSupport.mp (Finset.mem_inter.mp ho).2).2) e_R heR_half
    have hsub_N : (ext.map Prod.fst).toFinset ⊆ N := by
      rw [hset]
      exact Finset.union_subset (hR_sub.trans Finset.inter_subset_right)
        (Finset.inter_subset_left.trans (Finset.filter_subset _ _))
    have hadj : ∀ p ∈ ext, B.Adj z p.1 := fun p hp =>
      (mem_neighborFinset B z p.1).mp (hsub_N (List.mem_toFinset.mpr (List.mem_map_of_mem hp)))
    have hlen' : ext.length = e_R + (Q ∩ evenSupport H L_H).card := hlen
    rcases hcase with hle2 | ⟨heq3, hd68⟩
    · obtain ⟨L, hdec, hec_z, hec_nbr, hec_out⟩ :=
        insert_vertex_zero_cont z L_H hcl_H.1 ext hnd_v hnd_i hadj hend
      have hec_nbr' : ∀ w ∈ N, endCount L w = if w ∈ R_sub ∪ Q_hit then endCount L_H w - 1 else endCount L_H w + 1 := by
        intro w hw; rw [hec_nbr w hw, ← hset]; simp [List.mem_toFinset]
      have hz_ev_ok : Even (B.degree z) → endCount L z = 0 ∨ endCount L z = 2 := fun hev => by
        rw [hec_z]; rcases hev with ⟨m, hm⟩; omega
      have hz_odd_ok : Odd (B.degree z) → endCount L z = 1 := fun hodd =>
        absurd hz_ev (Nat.not_even_iff_odd.mpr hodd)
      obtain ⟨hcl, hcard_B⟩ := clean_of_del_z_ec z hB₀_ev hz_not hcl_H hR_sub L hdec hz_ev_ok hz_odd_ok hec_nbr' hec_out
      exact ⟨L, hcl, by rw [hcard_B, hR_card]; exact hbound⟩
    · have heven_rem : Even (B.degree z - ext.length - 3) := by
        rcases hd68 with hd | hd <;> rw [hd, hlen', heq3]
        · exact ⟨0, by omega⟩
        · exact ⟨1, by omega⟩
      obtain ⟨L, hdec, hec_z, hec_nbr, hec_out⟩ :=
        lift_del_z_master_no_cont z L_H hcl_H.1 ext hnd_v hnd_i hsub_N hend (by omega) (by omega) heven_rem
      have hec_nbr' : ∀ w ∈ N, endCount L w = if w ∈ R_sub ∪ Q_hit then endCount L_H w - 1 else endCount L_H w + 1 := by
        intro w hw; rw [hec_nbr w hw, ← hset]; simp [List.mem_toFinset]
      have hz_ev_ok : Even (B.degree z) → endCount L z = 0 ∨ endCount L z = 2 := fun _ => Or.inr (by omega)
      have hz_odd_ok : Odd (B.degree z) → endCount L z = 1 := fun hodd =>
        absurd hz_ev (Nat.not_even_iff_odd.mpr hodd)
      obtain ⟨hcl, hcard_B⟩ := clean_of_del_z_ec z hB₀_ev hz_not hcl_H hR_sub L hdec hz_ev_ok hz_odd_ok hec_nbr' hec_out
      exact ⟨L, hcl, by rw [hcard_B, hR_card]; exact hbound⟩
  -- Dispatch by `B.degree z ∈ {2, 4, 6, 8}`!
  rcases hdz_cases with hd2 | hd4 | hd6 | hd8
  · -- Case `d = 2`: `T = B₀'`, `e_R = (r + 1) / 2` → 0-cont ALWAYS!
    obtain ⟨L_H, hcl_H, hhalf_T⟩ := halfClean_del_y_card9 h2c hcard z B₀'
      (fun v hv => by
        have h := (Finset.mem_sdiff.mp hv).2; simp only [Finset.mem_insert, not_or] at h; exact h.1)
      hH_ev_B0'
    change 2 * (B₀' ∩ evenSupport H L_H).card ≤ B₀'.card at hhalf_T
    have hqh_le : (Q ∩ evenSupport H L_H).card ≤ Q.card := Finset.card_le_card Finset.inter_subset_left
    exact hfinish_0_or_3 L_H hcl_H ((R.card + 1) / 2) (by omega) (by omega) (Or.inl (by omega))
  · -- Case `d = 4`:
    by_cases hq2 : Q.card = 2
    · -- `d = 4, q = 2`: `r ≤ 2`, and `(B₀=5, r=2)` is excluded by `hnot_422`!
      by_cases hr0 : R.card = 0
      · obtain ⟨L_H, hcl_H, hhalf_T⟩ := halfClean_del_y_card9 h2c hcard z B₀'
          (fun v hv => by
            have h := (Finset.mem_sdiff.mp hv).2; simp only [Finset.mem_insert, not_or] at h; exact h.1)
          hH_ev_B0'
        change 2 * (B₀' ∩ evenSupport H L_H).card ≤ B₀'.card at hhalf_T
        have hqh_le : (Q ∩ evenSupport H L_H).card ≤ Q.card := Finset.card_le_card Finset.inter_subset_left
        exact hfinish_0_or_3 L_H hcl_H 0 (by omega) (by omega) (Or.inl (by omega))
      · -- `r ∈ {1, 2}` and `b' = 4`! Take `T = insert q₁ B₀'` (size 5, ODD → `s_H + hit(q₁) ≤ 2`!)
        obtain ⟨q₁, hq1_mem⟩ := Finset.card_pos.mp (by omega : 0 < Q.card)
        let T := insert q₁ B₀'
        have hq1_notB : q₁ ∉ B₀' := fun h =>
          (Finset.mem_sdiff.mp h).2 (Finset.mem_insert_of_mem (Finset.mem_filter.mp hq1_mem).1)
        have hT_card : T.card = 5 := by
          rw [Finset.card_insert_of_notMem hq1_notB]; omega
        obtain ⟨L_H, hcl_H, hhalf_T⟩ := halfClean_del_y_card9 h2c hcard z T
          (fun v hv => by
            rcases Finset.mem_insert.mp hv with rfl | hvB
            · exact ((mem_neighborFinset B z v).mp (Finset.mem_filter.mp hq1_mem).1).ne.symm
            · have h := (Finset.mem_sdiff.mp hvB).2; simp only [Finset.mem_insert, not_or] at h; exact h.1)
          (fun v hv => by
            rcases Finset.mem_insert.mp hv with rfl | hvB
            · exact hH_ev_Q v hq1_mem
            · exact hH_ev_B0' v hvB)
        change 2 * (T ∩ evenSupport H L_H).card ≤ T.card at hhalf_T
        have hsH_le : (B₀' ∩ evenSupport H L_H).card ≤ 2 := by
          have := Finset.card_le_card (Finset.inter_subset_inter_right (Finset.subset_insert q₁ B₀') :
            B₀' ∩ evenSupport H L_H ⊆ T ∩ evenSupport H L_H)
          omega
        by_cases hqh2 : (Q ∩ evenSupport H L_H).card = 2
        · have hq1_inS : q₁ ∈ evenSupport H L_H := by
            have hQ_eq : Q ∩ evenSupport H L_H = Q :=
              Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
            exact (Finset.mem_inter.mp (hQ_eq ▸ hq1_mem)).2
          have hsub : insert q₁ (B₀' ∩ evenSupport H L_H) ⊆ T ∩ evenSupport H L_H := by
            intro v hv; rcases Finset.mem_insert.mp hv with rfl | hvB
            · exact Finset.mem_inter.mpr ⟨Finset.mem_insert_self _ _, hq1_inS⟩
            · exact Finset.mem_inter.mpr ⟨Finset.mem_insert_of_mem (Finset.mem_inter.mp hvB).1,
                (Finset.mem_inter.mp hvB).2⟩
          have hcard_ins := Finset.card_le_card hsub
          rw [Finset.card_insert_of_notMem (fun h => hq1_notB (Finset.mem_inter.mp h).1)] at hcard_ins
          exact hfinish_0_or_3 L_H hcl_H 0 (by omega) (by omega) (Or.inl (by omega))
        · have hqh_le : (Q ∩ evenSupport H L_H).card ≤ Q.card := Finset.card_le_card Finset.inter_subset_left
          exact hfinish_0_or_3 L_H hcl_H 1 (by omega) (by omega) (Or.inl (by omega))
    · -- `d = 4, q ≤ 1` → `E_nbrs.card ∈ {3, 4}` → 1-line call to `halfCleanAt_deg4_zero_cont`!
      have hE_card : (N.filter (fun w => Even (B.degree w))).card = 3 ∨
          (N.filter (fun w => Even (B.degree w))).card = 4 := by
        have hdisj : Disjoint (N.filter (fun w => Even (B.degree w))) Q :=
          Finset.disjoint_left.mpr (fun w h1 h2 =>
            Nat.not_even_iff_odd.mpr (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2)
        have hunion : N.filter (fun w => Even (B.degree w)) ∪ Q = N := by
          ext w; simp only [Q, Finset.mem_union, Finset.mem_filter]
          constructor
          · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
          · intro hw; rcases Nat.even_or_odd (B.degree w) with hev | hodd
            · exact Or.inl ⟨hw, hev⟩
            · exact Or.inr ⟨hw, hodd⟩
        have hsum : (N.filter (fun w => Even (B.degree w))).card + Q.card = 4 := by
          rw [← Finset.card_union_of_disjoint hdisj, hunion, B.card_neighborFinset_eq_degree, hd4]
        omega
      exact halfCleanAt_deg4_zero_cont hd4 hB₀_ev hE_card (Or.inl hz_not)
        (T2Card9G5.halfClean_induce_erase_of_twoConnected_card9 h2c hcard z)
  · -- Case `d = 6`:
    by_cases hq0 : Q.card = 0
    · -- `d = 6, q = 0`: `r ∈ {5, 6}, b' = 0`!
      obtain ⟨L_H, hcl_H, _⟩ := halfClean_del_y_card9 h2c hcard z ∅ (by simp) (by simp)
      have hqh0 : (Q ∩ evenSupport H L_H).card = 0 := by
        have := Finset.card_le_card (Finset.inter_subset_left : Q ∩ evenSupport H L_H ⊆ Q); omega
      have hb'0 : (B₀' ∩ evenSupport H L_H).card = 0 := by
        have := Finset.card_le_card (Finset.inter_subset_left : B₀' ∩ evenSupport H L_H ⊆ B₀'); omega
      exact hfinish_0_or_3 L_H hcl_H 3 (by omega) (by omega) (Or.inr ⟨by omega, Or.inl hd6⟩)
    · by_cases hq1 : Q.card = 1
      · -- `d = 6, q = 1`: either `b' = 1` (`T = B₀'`, `s_H = 0`, `e_R = 2`) or `b' = 0` (`T = Q`, `q_hit = 0`, `e_R = 3`)!
        by_cases hb'0 : B₀'.card = 0
        · obtain ⟨L_H, hcl_H, hhalf_Q⟩ := halfClean_del_y_card9 h2c hcard z Q
            (fun v hv => ((mem_neighborFinset B z v).mp (Finset.mem_filter.mp hv).1).ne.symm) hH_ev_Q
          change 2 * (Q ∩ evenSupport H L_H).card ≤ Q.card at hhalf_Q
          have hbh0 : (B₀' ∩ evenSupport H L_H).card = 0 := by
            have := Finset.card_le_card (Finset.inter_subset_left : B₀' ∩ evenSupport H L_H ⊆ B₀'); omega
          exact hfinish_0_or_3 L_H hcl_H 3 (by omega) (by omega) (Or.inr ⟨by omega, Or.inl hd6⟩)
        · obtain ⟨L_H, hcl_H, hhalf_B⟩ := halfClean_del_y_card9 h2c hcard z B₀'
            (fun v hv => by
              have h := (Finset.mem_sdiff.mp hv).2; simp only [Finset.mem_insert, not_or] at h; exact h.1)
            hH_ev_B0'
          change 2 * (B₀' ∩ evenSupport H L_H).card ≤ B₀'.card at hhalf_B
          have hqh_le : (Q ∩ evenSupport H L_H).card ≤ 1 :=
            (Finset.card_le_card Finset.inter_subset_left).trans hq1.le
          have hcase : 2 + (Q ∩ evenSupport H L_H).card ≤ 2 ∨
              (2 + (Q ∩ evenSupport H L_H).card = 3 ∧ (B.degree z = 6 ∨ B.degree z = 8)) := by
            by_cases h : (Q ∩ evenSupport H L_H).card = 0
            · exact Or.inl (by omega)
            · exact Or.inr ⟨by omega, Or.inl hd6⟩
          exact hfinish_0_or_3 L_H hcl_H 2 (by omega) (by omega) hcase
      · -- `d = 6, q = 2`: `b' = 2` (since `(B₀=5, r=4)` excluded by `hnot_624`!) → `T = insert q₁ B₀'` (size 3, ODD!)
        have hq2 : Q.card = 2 := by omega
        obtain ⟨q₁, hq1_mem⟩ := Finset.card_pos.mp (by omega : 0 < Q.card)
        let T := insert q₁ B₀'
        have hq1_notB : q₁ ∉ B₀' := fun h =>
          (Finset.mem_sdiff.mp h).2 (Finset.mem_insert_of_mem (Finset.mem_filter.mp hq1_mem).1)
        have hT_card : T.card = 3 := by
          rw [Finset.card_insert_of_notMem hq1_notB]; omega
        obtain ⟨L_H, hcl_H, hhalf_T⟩ := halfClean_del_y_card9 h2c hcard z T
          (fun v hv => by
            rcases Finset.mem_insert.mp hv with rfl | hvB
            · exact ((mem_neighborFinset B z v).mp (Finset.mem_filter.mp hq1_mem).1).ne.symm
            · have h := (Finset.mem_sdiff.mp hvB).2; simp only [Finset.mem_insert, not_or] at h; exact h.1)
          (fun v hv => by
            rcases Finset.mem_insert.mp hv with rfl | hvB
            · exact hH_ev_Q v hq1_mem
            · exact hH_ev_B0' v hvB)
        change 2 * (T ∩ evenSupport H L_H).card ≤ T.card at hhalf_T
        have hsH_le1 : (B₀' ∩ evenSupport H L_H).card ≤ 1 := by
          have := Finset.card_le_card (Finset.inter_subset_inter_right (Finset.subset_insert q₁ B₀') :
            B₀' ∩ evenSupport H L_H ⊆ T ∩ evenSupport H L_H)
          omega
        have hqh_le2 : (Q ∩ evenSupport H L_H).card ≤ 2 :=
          (Finset.card_le_card Finset.inter_subset_left).trans hq2.le
        have hsum_le2 : (B₀' ∩ evenSupport H L_H).card + (Q ∩ evenSupport H L_H).card ≤ 2 := by
          by_cases hqh2 : (Q ∩ evenSupport H L_H).card = 2
          · have hq1_inS : q₁ ∈ evenSupport H L_H := by
              have hQ_eq : Q ∩ evenSupport H L_H = Q :=
                Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
              exact (Finset.mem_inter.mp (hQ_eq ▸ hq1_mem)).2
            have hsub : insert q₁ (B₀' ∩ evenSupport H L_H) ⊆ T ∩ evenSupport H L_H := by
              intro v hv; rcases Finset.mem_insert.mp hv with rfl | hvB
              · exact Finset.mem_inter.mpr ⟨Finset.mem_insert_self _ _, hq1_inS⟩
              · exact Finset.mem_inter.mpr ⟨Finset.mem_insert_of_mem (Finset.mem_inter.mp hvB).1,
                  (Finset.mem_inter.mp hvB).2⟩
            have hcard_ins := Finset.card_le_card hsub
            rw [Finset.card_insert_of_notMem (fun h => hq1_notB (Finset.mem_inter.mp h).1)] at hcard_ins
            omega
          · omega
        let e_R := (B₀' ∩ evenSupport H L_H).card + 1
        have hcase : e_R + (Q ∩ evenSupport H L_H).card ≤ 2 ∨
            (e_R + (Q ∩ evenSupport H L_H).card = 3 ∧ (B.degree z = 6 ∨ B.degree z = 8)) := by
          by_cases h : e_R + (Q ∩ evenSupport H L_H).card ≤ 2
          · exact Or.inl h
          · exact Or.inr ⟨by omega, Or.inl hd6⟩
        exact hfinish_0_or_3 L_H hcl_H e_R (by omega) (by omega) hcase
  · -- Case `d = 8`: `N = univ.erase z`, `Q = {o₁, o₂}`, `b' = 0`, `r = B₀.card ∈ {5, 6}`!
    have hN_eq : N = Finset.univ.erase z := Finset.eq_of_subset_of_card_le
      (fun v hv => Finset.mem_erase.mpr ⟨((mem_neighborFinset B z v).mp hv).ne.symm, Finset.mem_univ _⟩)
      (by rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hcard,
        B.card_neighborFinset_eq_degree, hd8])
    have ho1_N : o₁ ∈ N := by
      rw [hN_eq]; exact Finset.mem_erase.mpr ⟨fun h => Nat.not_even_iff_odd.mpr ho1_odd (h ▸ hz_ev), Finset.mem_univ _⟩
    have ho1_Q : o₁ ∈ Q := Finset.mem_filter.mpr ⟨ho1_N, ho1_odd⟩
    obtain ⟨L_H, hcl_H, hhalf_o1⟩ := halfClean_del_y_card9 h2c hcard z {o₁}
      (fun v hv => by rw [Finset.mem_singleton.mp hv]; exact ((mem_neighborFinset B z o₁).mp ho1_N).ne.symm)
      (fun v hv => by rw [Finset.mem_singleton.mp hv]; exact hH_ev_Q o₁ ho1_Q)
    change 2 * ({o₁} ∩ evenSupport H L_H).card ≤ ({o₁} : Finset W).card at hhalf_o1
    have ho1_notS : o₁ ∉ evenSupport H L_H := by
      intro hS
      have hsub : ({o₁} : Finset W) ⊆ {o₁} ∩ evenSupport H L_H := fun v hv => by
        rw [Finset.mem_singleton.mp hv]; exact Finset.mem_inter.mpr ⟨Finset.mem_singleton_self _, hS⟩
      have h1 := Finset.card_le_card hsub; rw [Finset.card_singleton] at h1 hhalf_o1; omega
    have hbh0 : (B₀' ∩ evenSupport H L_H).card = 0 := by
      have hB'e : B₀' = ∅ := by
        ext v; simp only [B₀', hN_eq, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase,
          Finset.mem_univ, and_true, Finset.notMem_empty, iff_false]
        rintro ⟨_, hnot⟩; by_cases hvz : v = z <;> simp [hvz] at hnot
      simp [hB'e]
    have hR_eq : R = B₀ := by
      ext v; simp only [R, hN_eq, Finset.mem_inter, Finset.mem_erase, Finset.mem_univ, and_true]
      exact ⟨fun h => h.1, fun hv => ⟨hv, fun h => hz_not (h ▸ hv)⟩⟩
    have hqh_le1 : (Q ∩ evenSupport H L_H).card ≤ 1 := by
      have hsub : Q ∩ evenSupport H L_H ⊆ {o₂} := by
        intro v hv
        rcases Finset.mem_inter.mp hv with ⟨hvQ, hvS⟩
        rcases (hodd_iff v).mp (Finset.mem_filter.mp hvQ).2 with rfl | rfl
        · exact absurd hvS ho1_notS
        · exact Finset.mem_singleton_self _
      exact (Finset.card_le_card hsub).trans (by simp)
    by_cases hqh0 : (Q ∩ evenSupport H L_H).card = 0
    · exact hfinish_0_or_3 L_H hcl_H 3 (by rw [hR_eq]; omega) (by rw [hR_eq, hbh0]; omega)
        (Or.inr ⟨by omega, Or.inr hd8⟩)
    · -- `q_hit = 1` (`e = 4, d = 8`): `o₁` has `endCount L_H o₁ = 0` and `H.degree o₁ ≤ 6 < 8 = 2 * 4`!
      let Q_hit := Q ∩ evenSupport H L_H
      have hdisj_RQh : Disjoint R Q_hit := Disjoint.mono_right Finset.inter_subset_left hdisj_RQ
      obtain ⟨R_sub, ext, hR_sub, hR_card, hnd_v, hnd_i, hset, hlen, hend⟩ :=
        exists_exact_endpoint_matching L_H R Q_hit hdisj_RQh
          (fun u hu => hcl_H.2.1 u (hH_odd_R u hu))
          (fun o ho => (mem_evenSupport.mp (Finset.mem_inter.mp ho).2).2) 3 (by rw [hR_eq]; omega)
      have hsub_N : (ext.map Prod.fst).toFinset ⊆ N := by
        rw [hset]
        exact Finset.union_subset (hR_sub.trans Finset.inter_subset_right)
          (Finset.inter_subset_left.trans (Finset.filter_subset _ _))
      have hec_o1 : endCount L_H o₁ = 0 := by
        rcases hcl_H.2.2 o₁ (hH_ev_Q o₁ ho1_Q) with h0 | h2
        · exact h0
        · exact absurd (mem_evenSupport.mpr ⟨hH_ev_Q o₁ ho1_Q, h2⟩) ho1_notS
      have hdeg_o1 : (deleteVertexEdges B z).degree o₁ ≤ 6 := by
        have hd : (deleteVertexEdges B z).degree o₁ + 1 = B.degree o₁ :=
          deleteVertexEdges_degree_adj B ((mem_neighborFinset B z o₁).mp ho1_N)
        have hlt := B.degree_lt_card_verts o₁
        rcases ho1_odd with ⟨m, hm⟩; omega
      have hlen' : ext.length = 3 + (Q ∩ evenSupport H L_H).card := hlen
      have hlen4 : ext.length = 4 := by omega
      obtain ⟨a_av, i_av, _, hav_mem, ho1_supp, _, _, _, _, _⟩ :=
        exists_avoiding_in_matching hcl_H.1.1 ext hnd_v hnd_i o₁ (by omega)
      have ho1_not_ext : o₁ ∉ (ext.map Prod.fst).toFinset := by
        rw [hset]; intro h
        rcases Finset.mem_union.mp h with hR | hQ
        · exact Nat.not_even_iff_odd.mpr ho1_odd (hB₀_ev o₁ (Finset.mem_inter.mp (hR_sub hR)).1)
        · exact ho1_notS (Finset.mem_inter.mp hQ).2
      obtain ⟨L, hdec, hec_z, hec_nbr, hec_out⟩ :=
        lift_del_z_master_one_avoid z L_H hcl_H.1 ext hnd_v hnd_i hsub_N hend
          a_av i_av hav_mem o₁ ho1_N ho1_not_ext ho1_supp (by omega) (by omega)
          (by rw [hd8, hlen4]; exact ⟨0, by omega⟩)
      have hec_nbr' : ∀ w ∈ N, endCount L w = if w ∈ R_sub ∪ Q_hit then endCount L_H w - 1 else endCount L_H w + 1 := by
        intro w hw; rw [hec_nbr w hw, ← hset]; simp [List.mem_toFinset]
      have hz_ev_ok : Even (B.degree z) → endCount L z = 0 ∨ endCount L z = 2 := fun _ => Or.inr (by omega)
      have hz_odd_ok : Odd (B.degree z) → endCount L z = 1 := fun hodd =>
        absurd hz_ev (Nat.not_even_iff_odd.mpr hodd)
      obtain ⟨hcl, hcard_B⟩ := clean_of_del_z_ec z hB₀_ev hz_not hcl_H hR_sub L hdec hz_ev_ok hz_odd_ok hec_nbr' hec_out
      change (B₀ ∩ evenSupport B L).card = (R.card - R_sub.card) + (B₀' ∩ evenSupport H L_H).card at hcard_B
      exact ⟨L, hcl, by rw [hcard_B, hR_eq, hR_card, hbh0]; omega⟩

/-- Helper: relate `Fin`-index filter cardinality to `List.countP`. -/
private lemma card_filter_fin_eq_countP {α : Type*} (L : List α) (p : α → Prop) [DecidablePred p] :
    (Finset.univ.filter (fun i : Fin L.length => p (L.get i))).card =
      L.countP (fun x => decide (p x)) := by
  classical
  have h1 : L.countP (fun x => decide (p x)) =
      ((List.finRange L.length).filter (fun i => decide (p (L.get i)))).length := by
    rw [List.countP_eq_length_filter]
    conv_lhs => rw [← List.map_get_finRange L]
    rw [List.filter_map, List.length_map]; rfl
  rw [h1]
  have hnd : ((List.finRange L.length).filter (fun i => decide (p (L.get i)))).Nodup :=
    List.filter_sublist.nodup (List.nodup_finRange L.length)
  rw [← List.toFinset_card_of_nodup hnd]
  congr 1; ext i; simp

/-- Helper: `Fin`-index count of pieces having `v` as an endpoint equals `endCount L v`. -/
private lemma card_fin_end_eq_endCount {W : Type*} [DecidableEq W] {G : SimpleGraph W}
    (L : List (PathPiece G)) (v : W) :
    (Finset.univ.filter (fun i : Fin L.length => (L.get i).fst = v ∨ (L.get i).snd = v)).card =
      endCount L v := by
  have h1 := card_filter_fin_eq_countP L (fun P => P.fst = v ∨ P.snd = v)
  rw [h1, endCount]
  congr 1; funext P; simp only [eq_comm]

/-- Helper: when `L.length = 4` and `H.degree v + endCount L v ≤ 6`, `v` avoids some piece `i`. -/
private lemma exists_avoiding_fin_card4 {W : Type*} [Fintype W] [DecidableEq W]
    {H : SimpleGraph W} [DecidableRel H.Adj]
    {L : List (PathPiece H)} (hpd : PairwiseEdgeDisj L) (hlen4 : L.length = 4)
    (v : W) (hdeg : H.degree v + endCount L v ≤ 6) :
    ∃ i : Fin L.length, v ∉ (L.get i).walk.support := by
  classical
  have hcnt := two_mul_countP_mem_support_le_degree hpd v
  have hcardS : (Finset.univ.filter (fun i : Fin L.length => v ∈ (L.get i).walk.support)).card ≤ 3 := by
    have h1 := card_filter_fin_eq_countP L (fun P => v ∈ P.walk.support)
    omega
  by_contra hall; push Not at hall
  have heq : Finset.univ.filter (fun i : Fin L.length => v ∈ (L.get i).walk.support) = Finset.univ := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; exact hall i
  rw [heq, Finset.card_univ, Fintype.card_fin] at hcardS; omega

/-- Helper: when `L.length = 4`, `H.degree v + endCount L v ≤ 6`, and `v ∈ (L.get i0).walk.support`,
`v` avoids some piece `j ≠ i0`! -/
private lemma exists_avoiding_fin_ne_card4 {W : Type*} [Fintype W] [DecidableEq W]
    {H : SimpleGraph W} [DecidableRel H.Adj]
    {L : List (PathPiece H)} (hpd : PairwiseEdgeDisj L) (hlen4 : L.length = 4)
    (v : W) (hdeg : H.degree v + endCount L v ≤ 6)
    (i0 : Fin L.length) (hi0 : v ∈ (L.get i0).walk.support) :
    ∃ j : Fin L.length, j ≠ i0 ∧ v ∉ (L.get j).walk.support := by
  classical
  have hcnt := two_mul_countP_mem_support_le_degree hpd v
  let S := Finset.univ.filter (fun i : Fin L.length => v ∈ (L.get i).walk.support)
  have hcardS : S.card ≤ 3 := by
    have h1 := card_filter_fin_eq_countP L (fun P => v ∈ P.walk.support)
    change S.card = _ at h1; omega
  have hi0S : i0 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi0⟩
  by_contra hall; push Not at hall
  have hsub : Finset.univ.erase i0 ⊆ S.erase i0 := fun j hj => by
    have hjne := (Finset.mem_erase.mp hj).1
    exact Finset.mem_erase.mpr ⟨hjne, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hall j hjne⟩⟩
  have hle := Finset.card_le_card hsub
  have h1 : (Finset.univ.erase i0).card = L.length - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  have h2 : (S.erase i0).card = S.card - 1 := Finset.card_erase_of_mem hi0S
  omega

/-- Sub-lemma 3B: `del-o₁` for `|B₀| = 5` when both `z₁, z₂ ∈ V_E(B) \ B₀` are adjacent to `o₁`
and satisfy `B.degree z₁ ≤ 6, B.degree z₂ ≤ 6`. -/
private lemma halfCleanAt_g7_card5_del_odd {W : Type*} [Fintype W] [DecidableEq W]
    (B : SimpleGraph W) [DecidableRel B.Adj]
    (h2c : IsTwoConnected B) (hcard : Fintype.card W = 9)
    (hg7 : (C1OrderedEvenMatching.evenVerts B).card = 7)
    {B₀ : Finset W} (hB₀_sub : B₀ ⊆ C1OrderedEvenMatching.evenVerts B) (hB₀_5 : B₀.card = 5)
    {o₁ o₂ : W} (ho12 : o₁ ≠ o₂) (ho1_odd : Odd (B.degree o₁)) (ho2_odd : Odd (B.degree o₂))
    (hodd_iff : ∀ v : W, Odd (B.degree v) ↔ v = o₁ ∨ v = o₂)
    {z₁ z₂ : W} (hz12 : z₁ ≠ z₂)
    (hz1_E : z₁ ∈ C1OrderedEvenMatching.evenVerts B) (hz2_E : z₂ ∈ C1OrderedEvenMatching.evenVerts B)
    (hz1_notB : z₁ ∉ B₀) (hz2_notB : z₂ ∉ B₀)
    (hadj_z1 : B.Adj o₁ z₁) (hadj_z2 : B.Adj o₁ z₂)
    (hdz1_le6 : B.degree z₁ ≤ 6) (hdz2_le6 : B.degree z₂ ≤ 6) :
    ∃ L : List (PathPiece B),
      IsCleanDecomp B L ∧ 2 * (B₀ ∩ evenSupport B L).card ≤ B₀.card := by
  classical
  let H := deleteVertexEdges B o₁
  let N := B.neighborFinset o₁
  let R := B₀ ∩ N
  let B₀' := B₀ \ insert o₁ N
  let Q := N.filter (fun v => Odd (B.degree v))
  have hB₀_ev : ∀ w ∈ B₀, Even (B.degree w) := fun w hw => (Finset.mem_filter.mp (hB₀_sub hw)).2
  have ho1_notB : o₁ ∉ B₀ := fun h => Nat.not_even_iff_odd.mpr ho1_odd (hB₀_ev o₁ h)
  have hd1_ge2 : 2 ≤ B.degree o₁ := T2Card9G5.min_deg_ge_two_of_twoConnected h2c o₁
  have hd1_le8 : B.degree o₁ ≤ 8 := by have := B.degree_lt_card_verts o₁; omega
  have hd1_cases : B.degree o₁ = 3 ∨ B.degree o₁ = 5 ∨ B.degree o₁ = 7 := by
    rcases ho1_odd with ⟨k, hk⟩; omega
  have hr_b'_sum : R.card + B₀'.card = 5 := by
    have hdisj : Disjoint R B₀' := Finset.disjoint_left.mpr (fun v h1 h2 =>
      (Finset.mem_sdiff.mp h2).2 (Finset.mem_insert_of_mem (Finset.mem_inter.mp h1).2))
    have hunion : R ∪ B₀' = B₀ := by
      ext v; simp only [R, B₀', Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff, Finset.mem_insert]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro hv
        have hvo : v ≠ o₁ := fun h => ho1_notB (h ▸ hv)
        by_cases hvN : v ∈ N
        · exact Or.inl ⟨hv, hvN⟩
        · exact Or.inr ⟨hv, by simp [hvo, hvN]⟩
    rw [← Finset.card_union_of_disjoint hdisj, hunion, hB₀_5]
  have hdisj_RQ : Disjoint R Q := Finset.disjoint_left.mpr (fun v h1 h2 =>
    Nat.not_even_iff_odd.mpr (Finset.mem_filter.mp h2).2 (hB₀_ev v (Finset.mem_inter.mp h1).1))
  have hz1_N : z₁ ∈ N := (mem_neighborFinset B o₁ z₁).mpr hadj_z1
  have hz2_N : z₂ ∈ N := (mem_neighborFinset B o₁ z₂).mpr hadj_z2
  have hz1_ev : Even (B.degree z₁) := (Finset.mem_filter.mp hz1_E).2
  have hz2_ev : Even (B.degree z₂) := (Finset.mem_filter.mp hz2_E).2
  have hdisj_Z : Disjoint (R ∪ Q) {z₁, z₂} := Finset.disjoint_left.mpr (fun v h1 h2 => by
    rcases Finset.mem_insert.mp h2 with rfl | h2'
    · rcases Finset.mem_union.mp h1 with hR | hQ
      · exact hz1_notB (Finset.mem_inter.mp hR).1
      · exact Nat.not_even_iff_odd.mpr (Finset.mem_filter.mp hQ).2 hz1_ev
    · rw [Finset.mem_singleton.mp h2'] at h1
      rcases Finset.mem_union.mp h1 with hR | hQ
      · exact hz2_notB (Finset.mem_inter.mp hR).1
      · exact Nat.not_even_iff_odd.mpr (Finset.mem_filter.mp hQ).2 hz2_ev)
  have hrq2_le_d : R.card + Q.card + 2 ≤ B.degree o₁ := by
    have hsub : (R ∪ Q) ∪ {z₁, z₂} ⊆ N := Finset.union_subset
      (Finset.union_subset Finset.inter_subset_right (Finset.filter_subset _ _))
      (Finset.insert_subset hz1_N (Finset.singleton_subset_iff.mpr hz2_N))
    have hle := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdisj_Z, Finset.card_union_of_disjoint hdisj_RQ,
      Finset.card_pair hz12, B.card_neighborFinset_eq_degree o₁] at hle
    exact hle
  have hQ_sub : Q ⊆ {o₂} := fun v hv => by
    rcases Finset.mem_filter.mp hv with ⟨hvN, hodd⟩
    rcases (hodd_iff v).mp hodd with rfl | rfl
    · exact absurd hvN (B.notMem_neighborFinset_self v)
    · exact Finset.mem_singleton_self _
  have hQ_le1 : Q.card ≤ 1 := (Finset.card_le_card hQ_sub).trans (by simp)
  have hH_odd_R : ∀ v ∈ R, Odd (H.degree v) := fun v hv => by
    have hvN := (Finset.mem_inter.mp hv).2
    have hev := hB₀_ev v (Finset.mem_inter.mp hv).1
    have hd : H.degree v + 1 = B.degree v := deleteVertexEdges_degree_adj B ((mem_neighborFinset B o₁ v).mp hvN)
    have hpos : 0 < B.degree v := by
      rw [← B.card_neighborFinset_eq_degree]
      exact Finset.card_pos.mpr ⟨o₁, (mem_neighborFinset B v o₁).mpr ((mem_neighborFinset B o₁ v).mp hvN).symm⟩
    rcases hev with ⟨m, hm⟩; exact ⟨m - 1, by omega⟩
  have hH_ev_Q : ∀ v ∈ Q, Even (H.degree v) := fun v hv => by
    rcases Finset.mem_filter.mp hv with ⟨hvN, hodd⟩
    have hd : H.degree v + 1 = B.degree v := deleteVertexEdges_degree_adj B ((mem_neighborFinset B o₁ v).mp hvN)
    rcases hodd with ⟨m, hm⟩; exact ⟨m, by omega⟩
  have hH_ev_B0' : ∀ v ∈ B₀', Even (H.degree v) := fun v hv => by
    rcases Finset.mem_sdiff.mp hv with ⟨hvB, hv_not⟩
    simp only [Finset.mem_insert, not_or] at hv_not
    have hd := deleteVertexEdges_degree_not_adj B hv_not.1 (fun h => hv_not.2 ((mem_neighborFinset B o₁ v).mpr h))
    exact hd.symm ▸ hB₀_ev v hvB
  -- Helper: finish whenever `e = e_R + q_hit ≤ 1` (0-cont) OR `(e = 2 ∧ d₁ ≥ 5)` (`lift_del_z_master_no_cont`)!
  have hfinish_le2 : ∀ (L_H : List (PathPiece H)) (hcl_H : IsCleanDecomp H L_H) (e_R : ℕ),
      2 * e_R ≤ R.card + 1 →
      2 * ((R.card - e_R) + (B₀' ∩ evenSupport H L_H).card) ≤ 5 →
      (e_R + (Q ∩ evenSupport H L_H).card ≤ 1 ∨
        (e_R + (Q ∩ evenSupport H L_H).card = 2 ∧ (B.degree o₁ = 5 ∨ B.degree o₁ = 7))) →
      ∃ L : List (PathPiece B), IsCleanDecomp B L ∧ 2 * (B₀ ∩ evenSupport B L).card ≤ B₀.card := by
    intro L_H hcl_H e_R heR_half hbound hcase
    let Q_hit := Q ∩ evenSupport H L_H
    have hdisj_RQh : Disjoint R Q_hit := Disjoint.mono_right Finset.inter_subset_left hdisj_RQ
    obtain ⟨R_sub, ext, hR_sub, hR_card, hnd_v, hnd_i, hset, hlen, hend⟩ :=
      exists_exact_endpoint_matching L_H R Q_hit hdisj_RQh
        (fun u hu => hcl_H.2.1 u (hH_odd_R u hu))
        (fun o ho => (mem_evenSupport.mp (Finset.mem_inter.mp ho).2).2) e_R heR_half
    have hsub_N : (ext.map Prod.fst).toFinset ⊆ N := by
      rw [hset]
      exact Finset.union_subset (hR_sub.trans Finset.inter_subset_right)
        (Finset.inter_subset_left.trans (Finset.filter_subset _ _))
    have hadj : ∀ p ∈ ext, B.Adj o₁ p.1 := fun p hp =>
      (mem_neighborFinset B o₁ p.1).mp (hsub_N (List.mem_toFinset.mpr (List.mem_map_of_mem hp)))
    have hlen' : ext.length = e_R + (Q ∩ evenSupport H L_H).card := hlen
    rcases hcase with hle1 | ⟨heq2, hd57⟩
    · obtain ⟨L, hdec, hec_z, hec_nbr, hec_out⟩ :=
        insert_vertex_zero_cont o₁ L_H hcl_H.1 ext hnd_v hnd_i hadj hend
      have hec_nbr' : ∀ w ∈ N, endCount L w = if w ∈ R_sub ∪ Q_hit then endCount L_H w - 1 else endCount L_H w + 1 := by
        intro w hw; rw [hec_nbr w hw, ← hset]; simp [List.mem_toFinset]
      have hz_ev_ok : Even (B.degree o₁) → endCount L o₁ = 0 ∨ endCount L o₁ = 2 := fun hev =>
        absurd hev (Nat.not_even_iff_odd.mpr ho1_odd)
      have hz_odd_ok : Odd (B.degree o₁) → endCount L o₁ = 1 := fun hodd => by
        rw [hec_z]; rcases hodd with ⟨m, hm⟩; omega
      obtain ⟨hcl, hcard_B⟩ := clean_of_del_z_ec o₁ hB₀_ev ho1_notB hcl_H hR_sub L hdec hz_ev_ok hz_odd_ok hec_nbr' hec_out
      exact ⟨L, hcl, by rw [hcard_B, hR_card, hB₀_5]; exact hbound⟩
    · have heven_rem : Even (B.degree o₁ - ext.length - 3) := by
        rcases hd57 with hd | hd <;> rw [hd, hlen', heq2]
        · exact ⟨0, by omega⟩
        · exact ⟨1, by omega⟩
      obtain ⟨L, hdec, hec_z, hec_nbr, hec_out⟩ :=
        lift_del_z_master_no_cont o₁ L_H hcl_H.1 ext hnd_v hnd_i hsub_N hend (by omega) (by omega) heven_rem
      have hec_nbr' : ∀ w ∈ N, endCount L w = if w ∈ R_sub ∪ Q_hit then endCount L_H w - 1 else endCount L_H w + 1 := by
        intro w hw; rw [hec_nbr w hw, ← hset]; simp [List.mem_toFinset]
      have hz_ev_ok : Even (B.degree o₁) → endCount L o₁ = 0 ∨ endCount L o₁ = 2 := fun hev =>
        absurd hev (Nat.not_even_iff_odd.mpr ho1_odd)
      have hz_odd_ok : Odd (B.degree o₁) → endCount L o₁ = 1 := fun _ => by omega
      obtain ⟨hcl, hcard_B⟩ := clean_of_del_z_ec o₁ hB₀_ev ho1_notB hcl_H hR_sub L hdec hz_ev_ok hz_odd_ok hec_nbr' hec_out
      exact ⟨L, hcl, by rw [hcard_B, hR_card, hB₀_5]; exact hbound⟩
  -- Helper: finish in `d₁ = 7` from ANY 3-matching `(R_sub, ext)` + avoiding `(a_av, i_av, x_av)`!
  have hfinish_d7_avoid : ∀ (hd7 : B.degree o₁ = 7) (L_H : List (PathPiece H)) (hcl_H : IsCleanDecomp H L_H)
      (R_sub : Finset W) (hR_sub : R_sub ⊆ R)
      (ext : List (W × Fin L_H.length)) (hnd_v : (ext.map Prod.fst).Nodup) (hnd_i : (ext.map Prod.snd).Nodup)
      (hset : (ext.map Prod.fst).toFinset = R_sub ∪ (Q ∩ evenSupport H L_H))
      (hlen3 : ext.length = 3)
      (hend : ∀ p ∈ ext, (L_H.get p.2).fst = p.1 ∨ (L_H.get p.2).snd = p.1)
      (a_av : W) (i_av : Fin L_H.length) (hav_mem : (a_av, i_av) ∈ ext)
      (x_av : W) (hx_avN : x_av ∈ N) (hx_av_not : x_av ∉ (ext.map Prod.fst).toFinset)
      (hx_av_supp : x_av ∉ (L_H.get i_av).walk.support)
      (hbound : 2 * ((R.card - R_sub.card) + (B₀' ∩ evenSupport H L_H).card) ≤ 5),
      ∃ L : List (PathPiece B), IsCleanDecomp B L ∧ 2 * (B₀ ∩ evenSupport B L).card ≤ B₀.card := by
    intro hd7 L_H hcl_H R_sub hR_sub ext hnd_v hnd_i hset hlen3 hend a_av i_av hav_mem x_av hx_avN hx_av_not hx_av_supp hbound
    have hsub_N : (ext.map Prod.fst).toFinset ⊆ N := by
      rw [hset]
      exact Finset.union_subset (hR_sub.trans Finset.inter_subset_right)
        (Finset.inter_subset_left.trans (Finset.filter_subset _ _))
    obtain ⟨L, hdec, hec_z, hec_nbr, hec_out⟩ :=
      lift_del_z_master_one_avoid o₁ L_H hcl_H.1 ext hnd_v hnd_i hsub_N hend
        a_av i_av hav_mem x_av hx_avN hx_av_not hx_av_supp (by omega) (by omega)
        (by rw [hd7, hlen3]; exact ⟨0, by omega⟩)
    have hec_nbr' : ∀ w ∈ N, endCount L w = if w ∈ R_sub ∪ (Q ∩ evenSupport H L_H) then endCount L_H w - 1 else endCount L_H w + 1 := by
      intro w hw; rw [hec_nbr w hw, ← hset]; simp [List.mem_toFinset]
    have hz_ev_ok : Even (B.degree o₁) → endCount L o₁ = 0 ∨ endCount L o₁ = 2 := fun hev =>
      absurd hev (Nat.not_even_iff_odd.mpr ho1_odd)
    have hz_odd_ok : Odd (B.degree o₁) → endCount L o₁ = 1 := fun _ => by omega
    obtain ⟨hcl, hcard_B⟩ := clean_of_del_z_ec o₁ hB₀_ev ho1_notB hcl_H hR_sub L hdec hz_ev_ok hz_odd_ok hec_nbr' hec_out
    exact ⟨L, hcl, by rw [hcard_B, hB₀_5]; exact hbound⟩
  -- Dispatch on `d₁ ∈ {3, 5, 7}`!
  rcases hd1_cases with hd3 | hd5 | hd7
  · -- `d₁ = 3`: `r + q ≤ 1`, `T = B₀'`, `e_R = r` → 0-cont!
    obtain ⟨L_H, hcl_H, hhalf_B⟩ := halfClean_del_y_card9 h2c hcard o₁ B₀'
      (fun v hv => by
        have h := (Finset.mem_sdiff.mp hv).2; simp only [Finset.mem_insert, not_or] at h; exact h.1)
      hH_ev_B0'
    change 2 * (B₀' ∩ evenSupport H L_H).card ≤ B₀'.card at hhalf_B
    have hqh_le : (Q ∩ evenSupport H L_H).card ≤ Q.card := Finset.card_le_card Finset.inter_subset_left
    exact hfinish_le2 L_H hcl_H R.card (by omega) (by omega) (Or.inl (by omega))
  · -- `d₁ = 5`: `r + q ≤ 3`, `T = B₀'`, `e_R = if r = 3 then 2 else if r = 0 then 0 else 1`!
    obtain ⟨L_H, hcl_H, hhalf_B⟩ := halfClean_del_y_card9 h2c hcard o₁ B₀'
      (fun v hv => by
        have h := (Finset.mem_sdiff.mp hv).2; simp only [Finset.mem_insert, not_or] at h; exact h.1)
      hH_ev_B0'
    change 2 * (B₀' ∩ evenSupport H L_H).card ≤ B₀'.card at hhalf_B
    have hqh_le : (Q ∩ evenSupport H L_H).card ≤ Q.card := Finset.card_le_card Finset.inter_subset_left
    let e_R := if R.card = 3 then 2 else if R.card = 0 then 0 else 1
    have hcase : e_R + (Q ∩ evenSupport H L_H).card ≤ 1 ∨
        (e_R + (Q ∩ evenSupport H L_H).card = 2 ∧ (B.degree o₁ = 5 ∨ B.degree o₁ = 7)) := by
      by_cases h : e_R + (Q ∩ evenSupport H L_H).card ≤ 1
      · exact Or.inl h
      · exact Or.inr ⟨by dsimp only [e_R] at h ⊢; split_ifs at h ⊢ <;> omega, Or.inl hd5⟩
    exact hfinish_le2 L_H hcl_H e_R (by dsimp only [e_R]; split_ifs <;> omega)
      (by dsimp only [e_R]; split_ifs <;> omega) hcase
  · -- `d₁ = 7`: `r + q ≤ 5`!
    by_cases hr_le2 : R.card ≤ 2
    · obtain ⟨L_H, hcl_H, hhalf_B⟩ := halfClean_del_y_card9 h2c hcard o₁ B₀'
        (fun v hv => by
          have h := (Finset.mem_sdiff.mp hv).2; simp only [Finset.mem_insert, not_or] at h; exact h.1)
        hH_ev_B0'
      change 2 * (B₀' ∩ evenSupport H L_H).card ≤ B₀'.card at hhalf_B
      have hqh_le : (Q ∩ evenSupport H L_H).card ≤ Q.card := Finset.card_le_card Finset.inter_subset_left
      let e_R := if R.card = 0 then 0 else 1
      have hcase : e_R + (Q ∩ evenSupport H L_H).card ≤ 1 ∨
          (e_R + (Q ∩ evenSupport H L_H).card = 2 ∧ (B.degree o₁ = 5 ∨ B.degree o₁ = 7)) := by
        by_cases h : e_R + (Q ∩ evenSupport H L_H).card ≤ 1
        · exact Or.inl h
        · exact Or.inr ⟨by dsimp only [e_R] at h ⊢; split_ifs at h ⊢ <;> omega, Or.inr hd7⟩
      exact hfinish_le2 L_H hcl_H e_R (by dsimp only [e_R]; split_ifs <;> omega)
        (by dsimp only [e_R]; split_ifs <;> omega) hcase
    · by_cases hr3 : R.card = 3
      · by_cases hq1 : Q.card = 1
        · -- `d₁ = 7, r = 3, q = 1, b' = 2`: `T = insert o₂ B₀'` (size 3, ODD → `s_H + q_hit ≤ 1`!)
          obtain ⟨q₁, hq1_mem⟩ := Finset.card_pos.mp (by omega : 0 < Q.card)
          have hQ_eq : Q = {q₁} := Finset.eq_singleton_iff_unique_mem.mpr
            ⟨hq1_mem, fun v hv => by
              have hsub : {v, q₁} ⊆ Q := Finset.insert_subset hv (Finset.singleton_subset_iff.mpr hq1_mem)
              by_contra hne; have := Finset.card_le_card hsub; rw [Finset.card_pair hne] at this; omega⟩
          let T := insert q₁ B₀'
          have hq1_notB : q₁ ∉ B₀' := fun h =>
            (Finset.mem_sdiff.mp h).2 (Finset.mem_insert_of_mem (Finset.mem_filter.mp hq1_mem).1)
          have hT_card : T.card = 3 := by rw [Finset.card_insert_of_notMem hq1_notB]; omega
          obtain ⟨L_H, hcl_H, hhalf_T⟩ := halfClean_del_y_card9 h2c hcard o₁ T
            (fun v hv => by
              rcases Finset.mem_insert.mp hv with rfl | hvB
              · exact ((mem_neighborFinset B o₁ v).mp (Finset.mem_filter.mp hq1_mem).1).ne.symm
              · have h := (Finset.mem_sdiff.mp hvB).2; simp only [Finset.mem_insert, not_or] at h; exact h.1)
            (fun v hv => by
              rcases Finset.mem_insert.mp hv with rfl | hvB
              · exact hH_ev_Q v hq1_mem
              · exact hH_ev_B0' v hvB)
          change 2 * (T ∩ evenSupport H L_H).card ≤ T.card at hhalf_T
          have hsH_qh_le1 : (B₀' ∩ evenSupport H L_H).card + (Q ∩ evenSupport H L_H).card ≤ 1 := by
            have hdisj_BQ : Disjoint (B₀' ∩ evenSupport H L_H) (Q ∩ evenSupport H L_H) :=
              Finset.disjoint_left.mpr (fun v h1 h2 => hq1_notB (by
                have hvq : v = q₁ := Finset.mem_singleton.mp (hQ_eq ▸ (Finset.mem_inter.mp h2).1)
                exact hvq ▸ (Finset.mem_inter.mp h1).1))
            have hun : (B₀' ∩ evenSupport H L_H) ∪ (Q ∩ evenSupport H L_H) = T ∩ evenSupport H L_H := by
              ext v; simp only [T, hQ_eq, Finset.mem_union, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
              tauto
            have := Finset.card_union_of_disjoint hdisj_BQ
            rw [hun] at this; omega
          let e_R := (B₀' ∩ evenSupport H L_H).card + 1
          have hcase : e_R + (Q ∩ evenSupport H L_H).card ≤ 1 ∨
              (e_R + (Q ∩ evenSupport H L_H).card = 2 ∧ (B.degree o₁ = 5 ∨ B.degree o₁ = 7)) := by
            by_cases h : e_R + (Q ∩ evenSupport H L_H).card ≤ 1
            · exact Or.inl h
            · exact Or.inr ⟨by omega, Or.inr hd7⟩
          exact hfinish_le2 L_H hcl_H e_R (by omega) (by omega) hcase
        · -- `d₁ = 7, r = 3, q = 0, b' = 2`: `T = B₀'`, `e_R = 2`, `e = 2`!
          obtain ⟨L_H, hcl_H, hhalf_B⟩ := halfClean_del_y_card9 h2c hcard o₁ B₀'
            (fun v hv => by
              have h := (Finset.mem_sdiff.mp hv).2; simp only [Finset.mem_insert, not_or] at h; exact h.1)
            hH_ev_B0'
          change 2 * (B₀' ∩ evenSupport H L_H).card ≤ B₀'.card at hhalf_B
          have hqh0 : (Q ∩ evenSupport H L_H).card = 0 := by
            have := Finset.card_le_card (Finset.inter_subset_left : Q ∩ evenSupport H L_H ⊆ Q); omega
          exact hfinish_le2 L_H hcl_H 2 (by omega) (by omega) (Or.inr ⟨by omega, Or.inr hd7⟩)
      · -- Now `r ∈ {4, 5}`!
        have hH_odd_z1 : Odd (H.degree z₁) := by
          have hd : H.degree z₁ + 1 = B.degree z₁ := deleteVertexEdges_degree_adj B hadj_z1
          have hpos : 0 < B.degree z₁ := by
            rw [← B.card_neighborFinset_eq_degree]; exact Finset.card_pos.mpr ⟨o₁, (mem_neighborFinset B z₁ o₁).mpr hadj_z1.symm⟩
          rcases hz1_ev with ⟨m, hm⟩; exact ⟨m - 1, by omega⟩
        have hH_odd_z2 : Odd (H.degree z₂) := by
          have hd : H.degree z₂ + 1 = B.degree z₂ := deleteVertexEdges_degree_adj B hadj_z2
          have hpos : 0 < B.degree z₂ := by
            rw [← B.card_neighborFinset_eq_degree]; exact Finset.card_pos.mpr ⟨o₁, (mem_neighborFinset B z₂ o₁).mpr hadj_z2.symm⟩
          rcases hz2_ev with ⟨m, hm⟩; exact ⟨m - 1, by omega⟩
        have hHz1_le5 : (deleteVertexEdges B o₁).degree z₁ ≤ 5 := by
          have hd : (deleteVertexEdges B o₁).degree z₁ + 1 = B.degree z₁ := deleteVertexEdges_degree_adj B hadj_z1; omega
        have hHz2_le5 : (deleteVertexEdges B o₁).degree z₂ ≤ 5 := by
          have hd : (deleteVertexEdges B o₁).degree z₂ + 1 = B.degree z₂ := deleteVertexEdges_degree_adj B hadj_z2; omega
        by_cases hr4 : R.card = 4
        · -- `d₁ = 7, r = 4, b' = 1`: `T = B₀'` (size 1 ODD → `s_H = 0`!)
          obtain ⟨L_H, hcl_H, hhalf_B⟩ := halfClean_del_y_card9 h2c hcard o₁ B₀'
            (fun v hv => by
              have h := (Finset.mem_sdiff.mp hv).2; simp only [Finset.mem_insert, not_or] at h; exact h.1)
            hH_ev_B0'
          change 2 * (B₀' ∩ evenSupport H L_H).card ≤ B₀'.card at hhalf_B
          have hsH0 : (B₀' ∩ evenSupport H L_H).card = 0 := by omega
          by_cases hqh0 : (Q ∩ evenSupport H L_H).card = 0
          · exact hfinish_le2 L_H hcl_H 2 (by omega) (by omega) (Or.inr ⟨by omega, Or.inr hd7⟩)
          · -- `d₁ = 7, r = 4, q = 1, q_hit = 1, b' = 1, s_H = 0`: `L_H.length = 4`!
            have hqh1 : (Q ∩ evenSupport H L_H).card = 1 := by
              have := Finset.card_le_card (Finset.inter_subset_left : Q ∩ evenSupport H L_H ⊆ Q); omega
            have hQ_hit_eq : Q ∩ evenSupport H L_H = {o₂} := Finset.eq_of_subset_of_card_le
              (Finset.inter_subset_left.trans hQ_sub) (by simp [hqh1])
            have ho2_inS : o₂ ∈ evenSupport H L_H := (Finset.mem_inter.mp (hQ_hit_eq ▸ Finset.mem_singleton_self o₂)).2
            have hec_o2 : endCount L_H o₂ = 2 := (mem_evenSupport.mp ho2_inS).2
            have hec_z1 : endCount L_H z₁ = 1 := hcl_H.2.1 z₁ hH_odd_z1
            have hec_z2 : endCount L_H z₂ = 1 := hcl_H.2.1 z₂ hH_odd_z2
            have hec_o1 : endCount L_H o₁ = 0 := by
              rw [endCount, List.countP_eq_zero]; intro P _; simp only [decide_eq_true_eq, not_or]
              have hav := not_mem_support_of_deleteVertexEdges P
              exact ⟨fun h => hav (Eq.mp (congrArg (· ∈ P.walk.support) h.symm) P.walk.start_mem_support),
                fun h => hav (Eq.mp (congrArg (· ∈ P.walk.support) h.symm) P.walk.end_mem_support)⟩
            have hec_B0' : ∀ v ∈ B₀', endCount L_H v = 0 := fun v hv => by
              rcases hcl_H.2.2 v (hH_ev_B0' v hv) with h0 | h2
              · exact h0
              · exfalso
                have hvS : v ∈ B₀' ∩ evenSupport H L_H := Finset.mem_inter.mpr ⟨hv, mem_evenSupport.mpr ⟨hH_ev_B0' v hv, h2⟩⟩
                have := Finset.card_pos.mpr ⟨v, hvS⟩; omega
            have hlen4 : L_H.length = 4 := by
              have hsum := sum_endCount_eq_two_mul_length L_H
              have hV_sum : ∑ v : W, endCount L_H v = 8 := by
                have hpart : ∀ v : W, endCount L_H v =
                    (if v ∈ R then 1 else 0) + (if v = z₁ then 1 else 0) + (if v = z₂ then 1 else 0) +
                    (if v = o₂ then 2 else 0) := fun v => by
                  by_cases hvR : v ∈ R
                  · have hvz1 : v ≠ z₁ := fun h => hz1_notB (h ▸ (Finset.mem_inter.mp hvR).1)
                    have hvz2 : v ≠ z₂ := fun h => hz2_notB (h ▸ (Finset.mem_inter.mp hvR).1)
                    have hvo2 : v ≠ o₂ := fun h => Nat.not_even_iff_odd.mpr ho2_odd (h ▸ hB₀_ev v (Finset.mem_inter.mp hvR).1)
                    simp [hvR, hvz1, hvz2, hvo2, hcl_H.2.1 v (hH_odd_R v hvR)]
                  · by_cases hvz1 : v = z₁
                    · subst v
                      have hne_o2 : z₁ ≠ o₂ := fun h => Nat.not_even_iff_odd.mpr ho2_odd (h ▸ hz1_ev)
                      rw [if_neg hvR, if_pos rfl, if_neg hz12, if_neg hne_o2, hec_z1]
                    · by_cases hvz2 : v = z₂
                      · subst v
                        have hne_o2 : z₂ ≠ o₂ := fun h => Nat.not_even_iff_odd.mpr ho2_odd (h ▸ hz2_ev)
                        rw [if_neg hvR, if_neg hz12.symm, if_pos rfl, if_neg hne_o2, hec_z2]
                      · by_cases hvo2 : v = o₂
                        · subst v; rw [if_neg hvR, if_neg hvz1, if_neg hvz2, if_pos rfl, hec_o2]
                        · by_cases hvo1 : v = o₁
                          · subst v; rw [if_neg hvR, if_neg hvz1, if_neg hvz2, if_neg hvo2, hec_o1]
                          · have hv_ev : Even (B.degree v) := by
                              rcases Nat.even_or_odd (B.degree v) with hev | hodd
                              · exact hev
                              · rcases (hodd_iff v).mp hodd with rfl | rfl
                                · exact absurd rfl hvo1
                                · exact absurd rfl hvo2
                            have hvB : v ∈ B₀ := by
                              by_contra hv_notB
                              have hsub : ({z₁, z₂, v} : Finset W) ⊆ C1OrderedEvenMatching.evenVerts B \ B₀ := by
                                intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
                                rcases hu with rfl | rfl | rfl
                                · exact Finset.mem_sdiff.mpr ⟨hz1_E, hz1_notB⟩
                                · exact Finset.mem_sdiff.mpr ⟨hz2_E, hz2_notB⟩
                                · exact Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv_ev⟩, hv_notB⟩
                              have h3 : ({z₁, z₂, v} : Finset W).card = 3 := by
                                rw [Finset.card_insert_of_notMem (by simp [hz12, Ne.symm hvz1]),
                                  Finset.card_pair (Ne.symm hvz2)]
                              have hle := Finset.card_le_card hsub
                              rw [h3, Finset.card_sdiff_of_subset hB₀_sub, hg7, hB₀_5] at hle; omega
                            have hvB' : v ∈ B₀' := Finset.mem_sdiff.mpr ⟨hvB, by
                              simp only [Finset.mem_insert, not_or]
                              exact ⟨hvo1, fun hvN => hvR (Finset.mem_inter.mpr ⟨hvB, hvN⟩)⟩⟩
                            rw [if_neg hvR, if_neg hvz1, if_neg hvz2, if_neg hvo2, hec_B0' v hvB']
                simp only [hpart, Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter,
                  Finset.sum_const, smul_eq_mul, mul_one, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hr4]
              omega
            -- Pick `i_av` avoiding `z₁`!
            obtain ⟨i_av, hz1_supp⟩ := exists_avoiding_fin_card4 hcl_H.1.1 hlen4 z₁ (by omega)
            have huniq_R : ∀ u ∈ R, ∀ i j : Fin L_H.length,
                ((L_H.get i).fst = u ∨ (L_H.get i).snd = u) →
                ((L_H.get j).fst = u ∨ (L_H.get j).snd = u) → i = j := by
              intro u hu i j hi hj
              have hcard1 : (Finset.univ.filter (fun k : Fin L_H.length =>
                  (L_H.get k).fst = u ∨ (L_H.get k).snd = u)).card = 1 := by
                rw [card_fin_end_eq_endCount]; exact hcl_H.2.1 u (hH_odd_R u hu)
              obtain ⟨k0, hk0⟩ := Finset.card_eq_one.mp hcard1
              have hi0 : i = k0 := Finset.mem_singleton.mp (hk0 ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩)
              have hj0 : j = k0 := Finset.mem_singleton.mp (hk0 ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩)
              exact hi0.trans hj0.symm
            have hex_R : ∀ u ∈ R, ∃ i : Fin L_H.length, (L_H.get i).fst = u ∨ (L_H.get i).snd = u := by
              intro u hu
              have hcard1 : (Finset.univ.filter (fun k : Fin L_H.length =>
                  (L_H.get k).fst = u ∨ (L_H.get k).snd = u)).card = 1 := by
                rw [card_fin_end_eq_endCount]; exact hcl_H.2.1 u (hH_odd_R u hu)
              obtain ⟨k, hk⟩ := Finset.card_pos.mp (by omega : 0 < (Finset.univ.filter (fun k : Fin L_H.length =>
                (L_H.get k).fst = u ∨ (L_H.get k).snd = u)).card)
              exact ⟨k, (Finset.mem_filter.mp hk).2⟩
            have ho2_two : ∃ j₁ j₂ : Fin L_H.length, j₁ ≠ j₂ ∧
                ((L_H.get j₁).fst = o₂ ∨ (L_H.get j₁).snd = o₂) ∧
                ((L_H.get j₂).fst = o₂ ∨ (L_H.get j₂).snd = o₂) := by
              have hcard2 : (Finset.univ.filter (fun k : Fin L_H.length =>
                  (L_H.get k).fst = o₂ ∨ (L_H.get k).snd = o₂)).card = 2 := by
                rw [card_fin_end_eq_endCount]; exact hec_o2
              obtain ⟨j₁, j₂, hj12, hEq⟩ := Finset.card_eq_two.mp hcard2
              have hj1_m : j₁ ∈ Finset.univ.filter (fun k : Fin L_H.length => (L_H.get k).fst = o₂ ∨ (L_H.get k).snd = o₂) :=
                hEq ▸ Finset.mem_insert_self _ _
              have hj2_m : j₂ ∈ Finset.univ.filter (fun k : Fin L_H.length => (L_H.get k).fst = o₂ ∨ (L_H.get k).snd = o₂) :=
                hEq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
              exact ⟨j₁, j₂, hj12, (Finset.mem_filter.mp hj1_m).2, (Finset.mem_filter.mp hj2_m).2⟩
            -- Helper to build a 3-matching `[(r₁, k₁), (r₂, k₂), (o₂, k₃)]` and finish!
            have hbuild3 : ∀ (r₁ r₂ : W) (k₁ k₂ k₃ : Fin L_H.length),
                r₁ ∈ R → r₂ ∈ R → k₁ ≠ k₂ → k₁ ≠ k₃ → k₂ ≠ k₃ →
                ((L_H.get k₁).fst = r₁ ∨ (L_H.get k₁).snd = r₁) →
                ((L_H.get k₂).fst = r₂ ∨ (L_H.get k₂).snd = r₂) →
                ((L_H.get k₃).fst = o₂ ∨ (L_H.get k₃).snd = o₂) →
                ∀ (x_av : W), (x_av = z₁ ∨ x_av = z₂) →
                (x_av ∉ (L_H.get k₁).walk.support ∨ x_av ∉ (L_H.get k₂).walk.support ∨ x_av ∉ (L_H.get k₃).walk.support) →
                ∃ L : List (PathPiece B), IsCleanDecomp B L ∧ 2 * (B₀ ∩ evenSupport B L).card ≤ B₀.card := by
              intro r₁ r₂ k₁ k₂ k₃ hr1 hr2 hk12 hk13 hk23 he1 he2 he3 x_av hx_z hav3
              have hr12 : r₁ ≠ r₂ := fun h => hk12 (huniq_R r₁ hr1 k₁ k₂ he1 (h ▸ he2))
              have hr1_o2 : r₁ ≠ o₂ := fun h => Nat.not_even_iff_odd.mpr ho2_odd (h ▸ hB₀_ev r₁ (Finset.mem_inter.mp hr1).1)
              have hr2_o2 : r₂ ≠ o₂ := fun h => Nat.not_even_iff_odd.mpr ho2_odd (h ▸ hB₀_ev r₂ (Finset.mem_inter.mp hr2).1)
              let ext : List (W × Fin L_H.length) := [(r₁, k₁), (r₂, k₂), (o₂, k₃)]
              have hnd_v : (ext.map Prod.fst).Nodup := by simp [ext, hr12, hr1_o2, hr2_o2]
              have hnd_i : (ext.map Prod.snd).Nodup := by simp [ext, hk12, hk13, hk23]
              have hset : (ext.map Prod.fst).toFinset = {r₁, r₂} ∪ (Q ∩ evenSupport H L_H) := by
                rw [hQ_hit_eq]; ext u; simp [ext]
              have hRsub : ({r₁, r₂} : Finset W) ⊆ R := Finset.insert_subset hr1 (Finset.singleton_subset_iff.mpr hr2)
              have hRcard : ({r₁, r₂} : Finset W).card = 2 := Finset.card_pair hr12
              have hxN : x_av ∈ N := by rcases hx_z with rfl | rfl; exact hz1_N; exact hz2_N
              have hx_not : x_av ∉ (ext.map Prod.fst).toFinset := by
                rw [hset, hQ_hit_eq]; intro hm; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hm
                rcases hx_z with rfl | rfl
                · rcases hm with (rfl | rfl) | rfl
                  · exact hz1_notB (Finset.mem_inter.mp hr1).1
                  · exact hz1_notB (Finset.mem_inter.mp hr2).1
                  · exact Nat.not_even_iff_odd.mpr ho2_odd hz1_ev
                · rcases hm with (rfl | rfl) | rfl
                  · exact hz2_notB (Finset.mem_inter.mp hr1).1
                  · exact hz2_notB (Finset.mem_inter.mp hr2).1
                  · exact Nat.not_even_iff_odd.mpr ho2_odd hz2_ev
              have hend : ∀ p ∈ ext, (L_H.get p.2).fst = p.1 ∨ (L_H.get p.2).snd = p.1 := fun p hp => by
                simp only [ext, List.mem_cons, List.not_mem_nil, or_false] at hp
                rcases hp with rfl | rfl | rfl
                · exact he1
                · exact he2
                · exact he3
              rcases hav3 with h1 | h2 | h3
              · exact hfinish_d7_avoid hd7 L_H hcl_H {r₁, r₂} hRsub ext hnd_v hnd_i hset rfl hend
                  r₁ k₁ (by simp [ext]) x_av hxN hx_not h1 (by rw [hRcard]; omega)
              · exact hfinish_d7_avoid hd7 L_H hcl_H {r₁, r₂} hRsub ext hnd_v hnd_i hset rfl hend
                  r₂ k₂ (by simp [ext]) x_av hxN hx_not h2 (by rw [hRcard]; omega)
              · exact hfinish_d7_avoid hd7 L_H hcl_H {r₁, r₂} hRsub ext hnd_v hnd_i hset rfl hend
                  o₂ k₃ (by simp [ext]) x_av hxN hx_not h3 (by rw [hRcard]; omega)
            -- Helper: given a set `I` of `3` indices and `R' ⊆ R` (`R'.card ≥ 3`) all mapped into `I`, find 2 distinct indices in `I` hitting `R'`!
            have htwo_hit_R : ∀ (I : Finset (Fin L_H.length)) (R' : Finset W),
                R' ⊆ R → 3 ≤ R'.card →
                (∀ u ∈ R', ∃ k ∈ I, (L_H.get k).fst = u ∨ (L_H.get k).snd = u) →
                ∃ k₁ ∈ I, ∃ k₂ ∈ I, k₁ ≠ k₂ ∧
                  (∃ r₁ ∈ R', (L_H.get k₁).fst = r₁ ∨ (L_H.get k₁).snd = r₁) ∧
                  (∃ r₂ ∈ R', (L_H.get k₂).fst = r₂ ∨ (L_H.get k₂).snd = r₂) := by
              intro I R' _ hR'3 hmap
              let I_hit := I.filter (fun k => ∃ r ∈ R', (L_H.get k).fst = r ∨ (L_H.get k).snd = r)
              have hcard_ge2 : 2 ≤ I_hit.card := by
                by_contra hlt; push Not at hlt
                have hle_sum : R'.card ≤ ∑ k ∈ I_hit, (R'.filter (fun u => (L_H.get k).fst = u ∨ (L_H.get k).snd = u)).card := by
                  have hsub : R' ⊆ I_hit.biUnion (fun k => R'.filter (fun u => (L_H.get k).fst = u ∨ (L_H.get k).snd = u)) := by
                    intro u hu
                    rcases hmap u hu with ⟨k, hkI, hku⟩
                    exact Finset.mem_biUnion.mpr ⟨k, Finset.mem_filter.mpr ⟨hkI, ⟨u, hu, hku⟩⟩, Finset.mem_filter.mpr ⟨hu, hku⟩⟩
                  exact (Finset.card_le_card hsub).trans Finset.card_biUnion_le
                have hterm_le2 : ∀ k ∈ I_hit, (R'.filter (fun u => (L_H.get k).fst = u ∨ (L_H.get k).snd = u)).card ≤ 2 := fun k _ => by
                  have hsub : R'.filter (fun u => (L_H.get k).fst = u ∨ (L_H.get k).snd = u) ⊆ {(L_H.get k).fst, (L_H.get k).snd} := by
                    intro u hu; rcases (Finset.mem_filter.mp hu).2 with rfl | rfl <;> simp
                  exact (Finset.card_le_card hsub).trans Finset.card_le_two
                have hsum_le : ∑ k ∈ I_hit, (R'.filter (fun u => (L_H.get k).fst = u ∨ (L_H.get k).snd = u)).card ≤ 2 * I_hit.card := by
                  calc _ ≤ ∑ _k ∈ I_hit, 2 := Finset.sum_le_sum hterm_le2
                    _ = 2 * I_hit.card := by simp [mul_comm]
                omega
              obtain ⟨k₁, hk1⟩ := Finset.card_pos.mp (by omega : 0 < I_hit.card)
              have hpos2 : 0 < (I_hit.erase k₁).card := by rw [Finset.card_erase_of_mem hk1]; omega
              obtain ⟨k₂, hk2⟩ := Finset.card_pos.mp hpos2
              exact ⟨k₁, (Finset.mem_filter.mp hk1).1, k₂, (Finset.mem_filter.mp (Finset.mem_erase.mp hk2).2).1,
                (Finset.mem_erase.mp hk2).1.symm, (Finset.mem_filter.mp hk1).2,
                (Finset.mem_filter.mp (Finset.mem_erase.mp hk2).2).2⟩
            -- Now the 3 clean cases for `P_av = L_H.get i_av`!
            by_cases ho2_av : (L_H.get i_av).fst = o₂ ∨ (L_H.get i_av).snd = o₂
            · -- Subcase (ii.1): `o₂` is an endpoint of `i_av` → `i_av` uses `≤ 1` vertex of `R`, so `univ.erase i_av` hits `≥ 3` vertices of `R`!
              let R' := R.filter (fun u => ¬((L_H.get i_av).fst = u ∨ (L_H.get i_av).snd = u))
              have hR'_ge3 : 3 ≤ R'.card := by
                have hsub : R \ R' ⊆ {(L_H.get i_av).fst, (L_H.get i_av).snd} \ {o₂} := by
                  intro u hu
                  rcases Finset.mem_sdiff.mp hu with ⟨huR, hu_notR'⟩
                  have hhit : (L_H.get i_av).fst = u ∨ (L_H.get i_av).snd = u := by
                    by_contra hn; exact hu_notR' (Finset.mem_filter.mpr ⟨huR, hn⟩)
                  have hu_neo2 : u ≠ o₂ := fun h => Nat.not_even_iff_odd.mpr ho2_odd (h ▸ hB₀_ev u (Finset.mem_inter.mp huR).1)
                  exact Finset.mem_sdiff.mpr ⟨by rcases hhit with rfl | rfl <;> simp, by simp [hu_neo2]⟩
                have ho2_in_pair : o₂ ∈ ({(L_H.get i_av).fst, (L_H.get i_av).snd} : Finset W) := by
                  rcases ho2_av with h | h <;> rw [← h] <;> simp
                have hcard1 : (({(L_H.get i_av).fst, (L_H.get i_av).snd} : Finset W) \ {o₂}).card = 1 := by
                  rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr ho2_in_pair),
                    Finset.card_pair (L_H.get i_av).ne_ends, Finset.card_singleton]
                have hle := (Finset.card_le_card hsub).trans hcard1.le
                rw [Finset.card_sdiff_of_subset (Finset.filter_subset _ _), hr4] at hle
                change 4 - R'.card ≤ 1 at hle; omega
              obtain ⟨k₁, hk1, k₂, hk2, hk12, ⟨r₁, hr1', he1⟩, ⟨r₂, hr2', he2⟩⟩ :=
                htwo_hit_R (Finset.univ.erase i_av) R' (Finset.filter_subset _ _) hR'_ge3 (fun u hu => by
                  obtain ⟨k, hku⟩ := hex_R u (Finset.mem_filter.mp hu).1
                  have hkne : k ≠ i_av := fun h => (Finset.mem_filter.mp hu).2 (h ▸ hku)
                  exact ⟨k, Finset.mem_erase.mpr ⟨hkne, Finset.mem_univ _⟩, hku⟩)
              exact hbuild3 r₁ r₂ k₁ k₂ i_av (Finset.mem_filter.mp hr1').1 (Finset.mem_filter.mp hr2').1
                hk12 (Finset.mem_erase.mp hk1).1 (Finset.mem_erase.mp hk2).1 he1 he2 ho2_av
                z₁ (Or.inl rfl) (Or.inr (Or.inr hz1_supp))
            · -- `o₂` is NOT an endpoint of `i_av`!
              by_cases hz2_av : (L_H.get i_av).fst = z₂ ∨ (L_H.get i_av).snd = z₂
              · -- Subcase (ii.3): `z₂` IS an endpoint of `i_av` → use ALL THREE pieces of `univ.erase i_av`, avoided by `z₂`!
                have hz2_supp_av : z₂ ∈ (L_H.get i_av).walk.support := by
                  rcases hz2_av with h | h
                  · exact Eq.mp (congrArg (· ∈ (L_H.get i_av).walk.support) h) (L_H.get i_av).walk.start_mem_support
                  · exact Eq.mp (congrArg (· ∈ (L_H.get i_av).walk.support) h) (L_H.get i_av).walk.end_mem_support
                obtain ⟨j_av, hj_av_ne, hz2_not_jav⟩ :=
                  exists_avoiding_fin_ne_card4 hcl_H.1.1 hlen4 z₂ (by omega) i_av hz2_supp_av
                obtain ⟨j₁, j₂, hj12, ho2_j1, ho2_j2⟩ := ho2_two
                have hj1_ne : j₁ ≠ i_av := fun h => ho2_av (h ▸ ho2_j1)
                have hj2_ne : j₂ ≠ i_av := fun h => ho2_av (h ▸ ho2_j2)
                have h3card : (Finset.univ.erase i_av).card = 3 := by
                  rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin, hlen4]
                have hrem1 : (((Finset.univ.erase i_av).erase j₁).erase j₂).card = 1 := by
                  rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hj12.symm, Finset.mem_erase.mpr ⟨hj2_ne, Finset.mem_univ _⟩⟩),
                    Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hj1_ne, Finset.mem_univ _⟩), h3card]
                obtain ⟨j₃, hj3_eq⟩ := Finset.card_eq_one.mp hrem1
                have hj3_mem : j₃ ∈ ((Finset.univ.erase i_av).erase j₁).erase j₂ := hj3_eq.symm ▸ Finset.mem_singleton_self j₃
                have hj32 : j₃ ≠ j₂ := (Finset.mem_erase.mp hj3_mem).1
                have hj31 : j₃ ≠ j₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hj3_mem).2).1
                have hj3_av : j₃ ≠ i_av := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hj3_mem).2).2).1
                have herase_eq : Finset.univ.erase i_av = {j₁, j₂, j₃} := Finset.eq_of_subset_of_card_le
                  (fun k hk => by
                    by_cases h1 : k = j₁
                    · simp [h1]
                    · by_cases h2 : k = j₂
                      · simp [h2]
                      · have : k ∈ ((Finset.univ.erase i_av).erase j₁).erase j₂ :=
                          Finset.mem_erase.mpr ⟨h2, Finset.mem_erase.mpr ⟨h1, hk⟩⟩
                        rw [hj3_eq, Finset.mem_singleton] at this; simp [this])
                  (by rw [h3card, Finset.card_insert_of_notMem (by simp [hj12, hj31.symm]), Finset.card_pair hj32.symm])
                have hjav_cases : j_av = j₁ ∨ j_av = j₂ ∨ j_av = j₃ := by
                  have : j_av ∈ ({j₁, j₂, j₃} : Finset (Fin L_H.length)) :=
                    herase_eq ▸ Finset.mem_erase.mpr ⟨hj_av_ne, Finset.mem_univ _⟩
                  simpa using this
                -- `R' = R` not hitting `i_av` has size `≥ 3` (since `z₂` is an endpoint of `i_av`!)
                let R' := R.filter (fun u => ¬((L_H.get i_av).fst = u ∨ (L_H.get i_av).snd = u))
                have hR'_ge3 : 3 ≤ R'.card := by
                  have hsub : R \ R' ⊆ {(L_H.get i_av).fst, (L_H.get i_av).snd} \ {z₂} := by
                    intro u hu
                    rcases Finset.mem_sdiff.mp hu with ⟨huR, hu_notR'⟩
                    have hhit : (L_H.get i_av).fst = u ∨ (L_H.get i_av).snd = u := by
                      by_contra hn; exact hu_notR' (Finset.mem_filter.mpr ⟨huR, hn⟩)
                    have hu_nez2 : u ≠ z₂ := fun h => hz2_notB (h ▸ (Finset.mem_inter.mp huR).1)
                    exact Finset.mem_sdiff.mpr ⟨by rcases hhit with rfl | rfl <;> simp, by simp [hu_nez2]⟩
                  have hz2_in_pair : z₂ ∈ ({(L_H.get i_av).fst, (L_H.get i_av).snd} : Finset W) := by
                    rcases hz2_av with h | h <;> rw [← h] <;> simp
                  have hcard1 : (({(L_H.get i_av).fst, (L_H.get i_av).snd} : Finset W) \ {z₂}).card = 1 := by
                    rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr hz2_in_pair),
                      Finset.card_pair (L_H.get i_av).ne_ends, Finset.card_singleton]
                  have hle := (Finset.card_le_card hsub).trans hcard1.le
                  rw [Finset.card_sdiff_of_subset (Finset.filter_subset _ _), hr4] at hle
                  change 4 - R'.card ≤ 1 at hle; omega
                -- Every `u ∈ R'` hits one of `{j₁, j₂, j₃}`!
                have hmap_R' : ∀ u ∈ R', ∃ k ∈ ({j₁, j₂, j₃} : Finset (Fin L_H.length)),
                    (L_H.get k).fst = u ∨ (L_H.get k).snd = u := fun u hu => by
                  obtain ⟨k, hku⟩ := hex_R u (Finset.mem_filter.mp hu).1
                  have hkne : k ≠ i_av := fun h => (Finset.mem_filter.mp hu).2 (h ▸ hku)
                  exact ⟨k, herase_eq ▸ Finset.mem_erase.mpr ⟨hkne, Finset.mem_univ _⟩, hku⟩
                -- `j₁` and `j₂` each hold `o₂` so each hits `≤ 1` vertex of `R'`! Thus `j₃` hits `≥ 1` vertex of `R'`, AND at least one of `{j₁, j₂}` hits `R'`!
                have hj12_le1 : ∀ k, ((L_H.get k).fst = o₂ ∨ (L_H.get k).snd = o₂) →
                    (R'.filter (fun u => (L_H.get k).fst = u ∨ (L_H.get k).snd = u)).card ≤ 1 := fun k ho2k => by
                  have hsub : R'.filter (fun u => (L_H.get k).fst = u ∨ (L_H.get k).snd = u) ⊆
                      {(L_H.get k).fst, (L_H.get k).snd} \ {o₂} := by
                    intro u hu
                    rcases Finset.mem_filter.mp hu with ⟨huR', hku⟩
                    have hne : u ≠ o₂ := fun h => Nat.not_even_iff_odd.mpr ho2_odd (h ▸ hB₀_ev u (Finset.mem_inter.mp (Finset.mem_filter.mp huR').1).1)
                    exact Finset.mem_sdiff.mpr ⟨by rcases hku with rfl | rfl <;> simp, by simp [hne]⟩
                  have ho2_in : o₂ ∈ ({(L_H.get k).fst, (L_H.get k).snd} : Finset W) := by
                    rcases ho2k with h | h <;> rw [← h] <;> simp
                  have h1 : (({(L_H.get k).fst, (L_H.get k).snd} : Finset W) \ {o₂}).card = 1 := by
                    rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr ho2_in),
                      Finset.card_pair (L_H.get k).ne_ends, Finset.card_singleton]
                  exact (Finset.card_le_card hsub).trans h1.le
                have hsum3 : R'.card ≤
                    (R'.filter (fun u => (L_H.get j₁).fst = u ∨ (L_H.get j₁).snd = u)).card +
                    (R'.filter (fun u => (L_H.get j₂).fst = u ∨ (L_H.get j₂).snd = u)).card +
                    (R'.filter (fun u => (L_H.get j₃).fst = u ∨ (L_H.get j₃).snd = u)).card := by
                  have hsub : R' ⊆
                      (R'.filter (fun u => (L_H.get j₁).fst = u ∨ (L_H.get j₁).snd = u)) ∪
                      (R'.filter (fun u => (L_H.get j₂).fst = u ∨ (L_H.get j₂).snd = u)) ∪
                      (R'.filter (fun u => (L_H.get j₃).fst = u ∨ (L_H.get j₃).snd = u)) := by
                    intro u hu
                    rcases hmap_R' u hu with ⟨k, hk, hku⟩
                    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
                    rcases hk with rfl | rfl | rfl
                    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hu, hku⟩))
                    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hu, hku⟩))
                    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hu, hku⟩)
                  have h1 := Finset.card_le_card hsub
                  have h2 := Finset.card_union_le
                    ((R'.filter (fun u => (L_H.get j₁).fst = u ∨ (L_H.get j₁).snd = u)) ∪
                     (R'.filter (fun u => (L_H.get j₂).fst = u ∨ (L_H.get j₂).snd = u)))
                    (R'.filter (fun u => (L_H.get j₃).fst = u ∨ (L_H.get j₃).snd = u))
                  have h3 := Finset.card_union_le
                    (R'.filter (fun u => (L_H.get j₁).fst = u ∨ (L_H.get j₁).snd = u))
                    (R'.filter (fun u => (L_H.get j₂).fst = u ∨ (L_H.get j₂).snd = u))
                  omega
                have hj3_le2 : (R'.filter (fun u => (L_H.get j₃).fst = u ∨ (L_H.get j₃).snd = u)).card ≤ 2 := by
                  have hsub : R'.filter (fun u => (L_H.get j₃).fst = u ∨ (L_H.get j₃).snd = u) ⊆
                      {(L_H.get j₃).fst, (L_H.get j₃).snd} := fun u hu => by
                    rcases (Finset.mem_filter.mp hu).2 with rfl | rfl <;> simp
                  exact (Finset.card_le_card hsub).trans Finset.card_le_two
                have hj1_le := hj12_le1 j₁ ho2_j1
                have hj2_le := hj12_le1 j₂ ho2_j2
                obtain ⟨r₃, hr3_mem⟩ := Finset.card_pos.mp (by omega :
                  0 < (R'.filter (fun u => (L_H.get j₃).fst = u ∨ (L_H.get j₃).snd = u)).card)
                rcases Finset.mem_filter.mp hr3_mem with ⟨hr3', he3⟩
                by_cases hj1_pos : 0 < (R'.filter (fun u => (L_H.get j₁).fst = u ∨ (L_H.get j₁).snd = u)).card
                · obtain ⟨r₁, hr1_mem⟩ := Finset.card_pos.mp hj1_pos
                  rcases Finset.mem_filter.mp hr1_mem with ⟨hr1', he1⟩
                  have hav3 : z₂ ∉ (L_H.get j₃).walk.support ∨ z₂ ∉ (L_H.get j₁).walk.support ∨ z₂ ∉ (L_H.get j₂).walk.support := by
                    rcases hjav_cases with rfl | rfl | rfl
                    · exact Or.inr (Or.inl hz2_not_jav)
                    · exact Or.inr (Or.inr hz2_not_jav)
                    · exact Or.inl hz2_not_jav
                  exact hbuild3 r₃ r₁ j₃ j₁ j₂ (Finset.mem_filter.mp hr3').1 (Finset.mem_filter.mp hr1').1
                    hj31 hj32 hj12 he3 he1 ho2_j2 z₂ (Or.inr rfl) hav3
                · obtain ⟨r₂, hr2_mem⟩ := Finset.card_pos.mp (by omega :
                    0 < (R'.filter (fun u => (L_H.get j₂).fst = u ∨ (L_H.get j₂).snd = u)).card)
                  rcases Finset.mem_filter.mp hr2_mem with ⟨hr2', he2⟩
                  have hav3 : z₂ ∉ (L_H.get j₃).walk.support ∨ z₂ ∉ (L_H.get j₂).walk.support ∨ z₂ ∉ (L_H.get j₁).walk.support := by
                    rcases hjav_cases with rfl | rfl | rfl
                    · exact Or.inr (Or.inr hz2_not_jav)
                    · exact Or.inr (Or.inl hz2_not_jav)
                    · exact Or.inl hz2_not_jav
                  exact hbuild3 r₃ r₂ j₃ j₂ j₁ (Finset.mem_filter.mp hr3').1 (Finset.mem_filter.mp hr2').1
                    hj32 hj31 hj12.symm he3 he2 ho2_j1 z₂ (Or.inr rfl) hav3
              · -- Subcase (ii.2): NEITHER `o₂` NOR `z₂` (nor `z₁`) is an endpoint of `i_av` → BOTH endpoints of `i_av` lie in `R`!
                have hfst_R : (L_H.get i_av).fst ∈ R := by
                  have hv_nz1 : (L_H.get i_av).fst ≠ z₁ := fun h => hz1_supp (h ▸ (L_H.get i_av).walk.start_mem_support)
                  have hv_nz2 : (L_H.get i_av).fst ≠ z₂ := fun h => hz2_av (Or.inl h)
                  have hv_no2 : (L_H.get i_av).fst ≠ o₂ := fun h => ho2_av (Or.inl h)
                  have hec_pos : 0 < endCount L_H (L_H.get i_av).fst := by
                    rw [← card_fin_end_eq_endCount]
                    exact Finset.card_pos.mpr ⟨i_av, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl rfl⟩⟩
                  by_contra hnotR
                  have hv_no1 : (L_H.get i_av).fst ≠ o₁ := fun h => by rw [h, hec_o1] at hec_pos; omega
                  have hv_ev : Even (B.degree (L_H.get i_av).fst) := by
                    rcases Nat.even_or_odd (B.degree (L_H.get i_av).fst) with hev | hodd
                    · exact hev
                    · rcases (hodd_iff _).mp hodd with h | h
                      · exact absurd h hv_no1
                      · exact absurd h hv_no2
                  have hvB : (L_H.get i_av).fst ∈ B₀ := by
                    by_contra hv_notB
                    have hsub : ({z₁, z₂, (L_H.get i_av).fst} : Finset W) ⊆ C1OrderedEvenMatching.evenVerts B \ B₀ := by
                      intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
                      rcases hu with rfl | rfl | rfl
                      · exact Finset.mem_sdiff.mpr ⟨hz1_E, hz1_notB⟩
                      · exact Finset.mem_sdiff.mpr ⟨hz2_E, hz2_notB⟩
                      · exact Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv_ev⟩, hv_notB⟩
                    have h3 : ({z₁, z₂, (L_H.get i_av).fst} : Finset W).card = 3 := by
                      rw [Finset.card_insert_of_notMem (by
                            simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
                            exact ⟨hz12, hv_nz1.symm⟩),
                        Finset.card_pair hv_nz2.symm]
                    have hle := Finset.card_le_card hsub
                    rw [h3, Finset.card_sdiff_of_subset hB₀_sub, hg7, hB₀_5] at hle; omega
                  have hvB' : (L_H.get i_av).fst ∈ B₀' := Finset.mem_sdiff.mpr ⟨hvB, by
                    simp only [Finset.mem_insert, not_or]
                    exact ⟨hv_no1, fun hvN => hnotR (Finset.mem_inter.mpr ⟨hvB, hvN⟩)⟩⟩
                  have := hec_B0' _ hvB'; omega
                -- Pick another `r₂ ∈ R` not hitting `i_av` (`R.card = 4 > 2`), and pick one of `o₂`'s 2 indices `≠ k₂`!
                let R' := R \ {(L_H.get i_av).fst, (L_H.get i_av).snd}
                have hR'_pos : 0 < R'.card := by
                  have hsub : R ∩ {(L_H.get i_av).fst, (L_H.get i_av).snd} ⊆ {(L_H.get i_av).fst, (L_H.get i_av).snd} :=
                    Finset.inter_subset_right
                  have hle := (Finset.card_le_card hsub).trans Finset.card_le_two
                  have hsum := Finset.card_sdiff_add_card_inter R {(L_H.get i_av).fst, (L_H.get i_av).snd}
                  change R'.card + _ = _ at hsum
                  omega
                obtain ⟨r₂, hr2_mem⟩ := Finset.card_pos.mp hR'_pos
                rcases Finset.mem_sdiff.mp hr2_mem with ⟨hr2R, hr2_not_av⟩
                obtain ⟨k₂, hk2_r2⟩ := hex_R r₂ hr2R
                have hk2_ne_av : k₂ ≠ i_av := fun h => hr2_not_av (by
                  rw [h] at hk2_r2; rcases hk2_r2 with rfl | rfl <;> simp)
                obtain ⟨j₁, j₂, hj12, ho2_j1, ho2_j2⟩ := ho2_two
                have hj1_ne_av : j₁ ≠ i_av := fun h => ho2_av (h ▸ ho2_j1)
                have hj2_ne_av : j₂ ≠ i_av := fun h => ho2_av (h ▸ ho2_j2)
                by_cases hk2j1 : k₂ = j₁
                · exact hbuild3 (L_H.get i_av).fst r₂ i_av k₂ j₂ hfst_R hr2R hk2_ne_av.symm hj2_ne_av.symm
                    (hk2j1 ▸ hj12) (Or.inl rfl) hk2_r2 ho2_j2 z₁ (Or.inl rfl) (Or.inl hz1_supp)
                · exact hbuild3 (L_H.get i_av).fst r₂ i_av k₂ j₁ hfst_R hr2R hk2_ne_av.symm hj1_ne_av.symm
                    hk2j1 (Or.inl rfl) hk2_r2 ho2_j1 z₁ (Or.inl rfl) (Or.inl hz1_supp)
        · -- `d₁ = 7, r = 5, q = 0, b' = 0`: ALL 8 vertices `≠ o₁` are `H`-ODD → `L_H.length = 4`!
          have hr5 : R.card = 5 := by omega
          have hq0 : Q.card = 0 := by omega
          have hb'0 : B₀'.card = 0 := by omega
          obtain ⟨L_H, hcl_H, _⟩ := halfClean_del_y_card9 h2c hcard o₁ ∅ (by simp) (by simp)
          have hqh_empty : Q ∩ evenSupport H L_H = ∅ := by
            rw [Finset.eq_empty_iff_forall_notMem]; intro v hv
            have : 0 < Q.card := Finset.card_pos.mpr ⟨v, (Finset.mem_inter.mp hv).1⟩; omega
          have hbh0 : (B₀' ∩ evenSupport H L_H).card = 0 := by
            have := Finset.card_le_card (Finset.inter_subset_left : B₀' ∩ evenSupport H L_H ⊆ B₀'); omega
          have ho2_notN : o₂ ∉ N := fun h => by
            have : 0 < Q.card := Finset.card_pos.mpr ⟨o₂, Finset.mem_filter.mpr ⟨h, ho2_odd⟩⟩; omega
          have hH_odd_o2 : Odd (H.degree o₂) := by
            have hd := deleteVertexEdges_degree_not_adj B ho12.symm (fun h => ho2_notN ((mem_neighborFinset B o₁ o₂).mpr h))
            exact hd.symm ▸ ho2_odd
          have hec_z1 : endCount L_H z₁ = 1 := hcl_H.2.1 z₁ hH_odd_z1
          have hec_z2 : endCount L_H z₂ = 1 := hcl_H.2.1 z₂ hH_odd_z2
          have hec_o2 : endCount L_H o₂ = 1 := hcl_H.2.1 o₂ hH_odd_o2
          have hec_o1 : endCount L_H o₁ = 0 := by
            rw [endCount, List.countP_eq_zero]; intro P _; simp only [decide_eq_true_eq, not_or]
            have hav := not_mem_support_of_deleteVertexEdges P
            exact ⟨fun h => hav (Eq.mp (congrArg (· ∈ P.walk.support) h.symm) P.walk.start_mem_support),
              fun h => hav (Eq.mp (congrArg (· ∈ P.walk.support) h.symm) P.walk.end_mem_support)⟩
          have hR_eq_B0 : R = B₀ := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
          have hlen4 : L_H.length = 4 := by
            have hsum := sum_endCount_eq_two_mul_length L_H
            have hall_odd : ∀ v : W, v ≠ o₁ → endCount L_H v = 1 := fun v hvo1 => by
              by_cases hvR : v ∈ R
              · exact hcl_H.2.1 v (hH_odd_R v hvR)
              · by_cases hvz1 : v = z₁
                · exact hvz1 ▸ hec_z1
                · by_cases hvz2 : v = z₂
                  · exact hvz2 ▸ hec_z2
                  · by_cases hvo2 : v = o₂
                    · exact hvo2 ▸ hec_o2
                    · exfalso
                      have hv_ev : Even (B.degree v) := by
                        rcases Nat.even_or_odd (B.degree v) with hev | hodd
                        · exact hev
                        · rcases (hodd_iff v).mp hodd with h | h
                          · exact absurd h hvo1
                          · exact absurd h hvo2
                      have hv_notB : v ∉ B₀ := fun hvB => hvR (hR_eq_B0.symm ▸ hvB)
                      have hsub : ({z₁, z₂, v} : Finset W) ⊆ C1OrderedEvenMatching.evenVerts B \ B₀ := by
                        intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
                        rcases hu with rfl | rfl | rfl
                        · exact Finset.mem_sdiff.mpr ⟨hz1_E, hz1_notB⟩
                        · exact Finset.mem_sdiff.mpr ⟨hz2_E, hz2_notB⟩
                        · exact Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv_ev⟩, hv_notB⟩
                      have h3 : ({z₁, z₂, v} : Finset W).card = 3 := by
                        rw [Finset.card_insert_of_notMem (by simp [hz12, Ne.symm hvz1]), Finset.card_pair (Ne.symm hvz2)]
                      have hle := Finset.card_le_card hsub
                      rw [h3, Finset.card_sdiff_of_subset hB₀_sub, hg7, hB₀_5] at hle; omega
            have hV_sum : ∑ v : W, endCount L_H v = 8 := by
              rw [← Finset.add_sum_erase _ _ (Finset.mem_univ o₁), hec_o1, zero_add]
              rw [Finset.sum_congr rfl (fun v hv => hall_odd v (Finset.mem_erase.mp hv).1)]
              rw [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_erase_of_mem (Finset.mem_univ _),
                Finset.card_univ, hcard]
            omega
          have huniq_R : ∀ u ∈ R, ∀ i j : Fin L_H.length,
              ((L_H.get i).fst = u ∨ (L_H.get i).snd = u) →
              ((L_H.get j).fst = u ∨ (L_H.get j).snd = u) → i = j := by
            intro u hu i j hi hj
            have hcard1 : (Finset.univ.filter (fun k : Fin L_H.length =>
                (L_H.get k).fst = u ∨ (L_H.get k).snd = u)).card = 1 := by
              rw [card_fin_end_eq_endCount]; exact hcl_H.2.1 u (hH_odd_R u hu)
            obtain ⟨k0, hk0⟩ := Finset.card_eq_one.mp hcard1
            have hi0 : i = k0 := Finset.mem_singleton.mp (hk0 ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩)
            have hj0 : j = k0 := Finset.mem_singleton.mp (hk0 ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩)
            exact hi0.trans hj0.symm
          have hex_R : ∀ u ∈ R, ∃ i : Fin L_H.length, (L_H.get i).fst = u ∨ (L_H.get i).snd = u := by
            intro u hu
            have hcard1 : (Finset.univ.filter (fun k : Fin L_H.length =>
                (L_H.get k).fst = u ∨ (L_H.get k).snd = u)).card = 1 := by
              rw [card_fin_end_eq_endCount]; exact hcl_H.2.1 u (hH_odd_R u hu)
            obtain ⟨k, hk⟩ := Finset.card_pos.mp (by omega : 0 < (Finset.univ.filter (fun k : Fin L_H.length =>
              (L_H.get k).fst = u ∨ (L_H.get k).snd = u)).card)
            exact ⟨k, (Finset.mem_filter.mp hk).2⟩
          -- Helper to build a 3-matching `[(r₁, k₁), (r₂, k₂), (r₃, k₃)]` into `R` and finish!
          have hbuild3R : ∀ (r₁ r₂ r₃ : W) (k₁ k₂ k₃ : Fin L_H.length),
              r₁ ∈ R → r₂ ∈ R → r₃ ∈ R → k₁ ≠ k₂ → k₁ ≠ k₃ → k₂ ≠ k₃ →
              ((L_H.get k₁).fst = r₁ ∨ (L_H.get k₁).snd = r₁) →
              ((L_H.get k₂).fst = r₂ ∨ (L_H.get k₂).snd = r₂) →
              ((L_H.get k₃).fst = r₃ ∨ (L_H.get k₃).snd = r₃) →
              ∀ (x_av : W), (x_av = z₁ ∨ x_av = z₂) →
              (x_av ∉ (L_H.get k₁).walk.support ∨ x_av ∉ (L_H.get k₂).walk.support ∨ x_av ∉ (L_H.get k₃).walk.support) →
              ∃ L : List (PathPiece B), IsCleanDecomp B L ∧ 2 * (B₀ ∩ evenSupport B L).card ≤ B₀.card := by
            intro r₁ r₂ r₃ k₁ k₂ k₃ hr1 hr2 hr3 hk12 hk13 hk23 he1 he2 he3 x_av hx_z hav3
            have hr12 : r₁ ≠ r₂ := fun h => hk12 (huniq_R r₁ hr1 k₁ k₂ he1 (h ▸ he2))
            have hr13 : r₁ ≠ r₃ := fun h => hk13 (huniq_R r₁ hr1 k₁ k₃ he1 (h ▸ he3))
            have hr23 : r₂ ≠ r₃ := fun h => hk23 (huniq_R r₂ hr2 k₂ k₃ he2 (h ▸ he3))
            let ext : List (W × Fin L_H.length) := [(r₁, k₁), (r₂, k₂), (r₃, k₃)]
            have hnd_v : (ext.map Prod.fst).Nodup := by simp [ext, hr12, hr13, hr23]
            have hnd_i : (ext.map Prod.snd).Nodup := by simp [ext, hk12, hk13, hk23]
            have hset : (ext.map Prod.fst).toFinset = {r₁, r₂, r₃} ∪ (Q ∩ evenSupport H L_H) := by
              rw [hqh_empty, Finset.union_empty]; ext u; simp [ext]
            have hRsub : ({r₁, r₂, r₃} : Finset W) ⊆ R :=
              Finset.insert_subset hr1 (Finset.insert_subset hr2 (Finset.singleton_subset_iff.mpr hr3))
            have hRcard : ({r₁, r₂, r₃} : Finset W).card = 3 := by
              rw [Finset.card_insert_of_notMem (by simp [hr12, hr13]), Finset.card_pair hr23]
            have hxN : x_av ∈ N := by rcases hx_z with rfl | rfl; exact hz1_N; exact hz2_N
            have hx_not : x_av ∉ (ext.map Prod.fst).toFinset := by
              rw [hset, hqh_empty, Finset.union_empty]; intro hm
              have hxR : x_av ∈ R := hRsub hm
              rcases hx_z with rfl | rfl
              · exact hz1_notB (Finset.mem_inter.mp hxR).1
              · exact hz2_notB (Finset.mem_inter.mp hxR).1
            have hend : ∀ p ∈ ext, (L_H.get p.2).fst = p.1 ∨ (L_H.get p.2).snd = p.1 := fun p hp => by
              simp only [ext, List.mem_cons, List.not_mem_nil, or_false] at hp
              rcases hp with rfl | rfl | rfl
              · exact he1
              · exact he2
              · exact he3
            rcases hav3 with h1 | h2 | h3
            · exact hfinish_d7_avoid hd7 L_H hcl_H {r₁, r₂, r₃} hRsub ext hnd_v hnd_i hset rfl hend
                r₁ k₁ (by simp [ext]) x_av hxN hx_not h1 (by rw [hRcard]; omega)
            · exact hfinish_d7_avoid hd7 L_H hcl_H {r₁, r₂, r₃} hRsub ext hnd_v hnd_i hset rfl hend
                r₂ k₂ (by simp [ext]) x_av hxN hx_not h2 (by rw [hRcard]; omega)
            · exact hfinish_d7_avoid hd7 L_H hcl_H {r₁, r₂, r₃} hRsub ext hnd_v hnd_i hset rfl hend
                r₃ k₃ (by simp [ext]) x_av hxN hx_not h3 (by rw [hRcard]; omega)
          obtain ⟨i_av, hz1_supp⟩ := exists_avoiding_fin_card4 hcl_H.1.1 hlen4 z₁ (by omega)
          by_cases hhit_av : ∃ r₁ ∈ R, (L_H.get i_av).fst = r₁ ∨ (L_H.get i_av).snd = r₁
          · -- Subcase (i.1): `i_av` hits `R` → at least 2 of `univ.erase i_av` hit `R`!
            rcases hhit_av with ⟨r₁, hr1, he1⟩
            let R' := R \ {(L_H.get i_av).fst, (L_H.get i_av).snd}
            have hR'_ge3 : 3 ≤ R'.card := by
              have hle := (Finset.card_le_card (Finset.inter_subset_right : R ∩ {(L_H.get i_av).fst, (L_H.get i_av).snd} ⊆
                {(L_H.get i_av).fst, (L_H.get i_av).snd})).trans Finset.card_le_two
              have hsum := Finset.card_sdiff_add_card_inter R {(L_H.get i_av).fst, (L_H.get i_av).snd}
              change R'.card + _ = _ at hsum
              omega
            let I_hit := (Finset.univ.erase i_av).filter (fun k => ∃ r ∈ R', (L_H.get k).fst = r ∨ (L_H.get k).snd = r)
            have hI_ge2 : 2 ≤ I_hit.card := by
              by_contra hlt; push Not at hlt
              have hsub : R' ⊆ I_hit.biUnion (fun k => R'.filter (fun u => (L_H.get k).fst = u ∨ (L_H.get k).snd = u)) := by
                intro u hu
                rcases Finset.mem_sdiff.mp hu with ⟨huR, hu_not⟩
                obtain ⟨k, hku⟩ := hex_R u huR
                have hkne : k ≠ i_av := fun h => hu_not (by rw [h] at hku; rcases hku with rfl | rfl <;> simp)
                exact Finset.mem_biUnion.mpr ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hkne, Finset.mem_univ _⟩,
                  ⟨u, hu, hku⟩⟩, Finset.mem_filter.mpr ⟨hu, hku⟩⟩
              have hle_sum : R'.card ≤ ∑ k ∈ I_hit, (R'.filter (fun u => (L_H.get k).fst = u ∨ (L_H.get k).snd = u)).card :=
                (Finset.card_le_card hsub).trans Finset.card_biUnion_le
              have hterm : ∀ k ∈ I_hit, (R'.filter (fun u => (L_H.get k).fst = u ∨ (L_H.get k).snd = u)).card ≤ 2 := fun k _ => by
                have hsub2 : R'.filter (fun u => (L_H.get k).fst = u ∨ (L_H.get k).snd = u) ⊆ {(L_H.get k).fst, (L_H.get k).snd} := by
                  intro u hu; rcases (Finset.mem_filter.mp hu).2 with rfl | rfl <;> simp
                exact (Finset.card_le_card hsub2).trans Finset.card_le_two
              have hsum_le : ∑ k ∈ I_hit, (R'.filter (fun u => (L_H.get k).fst = u ∨ (L_H.get k).snd = u)).card ≤ 2 * I_hit.card := by
                calc _ ≤ ∑ _k ∈ I_hit, 2 := Finset.sum_le_sum hterm
                  _ = 2 * I_hit.card := by simp [mul_comm]
              omega
            obtain ⟨k₂, hk2⟩ := Finset.card_pos.mp (by omega : 0 < I_hit.card)
            obtain ⟨k₃, hk3⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hk2]; omega : 0 < (I_hit.erase k₂).card)
            rcases (Finset.mem_filter.mp hk2).2 with ⟨r₂, hr2', he2⟩
            rcases (Finset.mem_filter.mp (Finset.mem_erase.mp hk3).2).2 with ⟨r₃, hr3', he3⟩
            exact hbuild3R r₁ r₂ r₃ i_av k₂ k₃ hr1 (Finset.mem_sdiff.mp hr2').1 (Finset.mem_sdiff.mp hr3').1
              (Finset.mem_erase.mp (Finset.mem_filter.mp hk2).1).1.symm
              (Finset.mem_erase.mp (Finset.mem_filter.mp (Finset.mem_erase.mp hk3).2).1).1.symm
              (Finset.mem_erase.mp hk3).1.symm he1 he2 he3 z₁ (Or.inl rfl) (Or.inl hz1_supp)
          · -- Subcase (i.2): `i_av` does NOT hit `R` → `i_av` has endpoints `{z₂, o₂}`, so EVERY piece in `univ.erase i_av` hits `R`, and `z₂` avoids one of them!
            push Not at hhit_av
            have hz2_av : (L_H.get i_av).fst = z₂ ∨ (L_H.get i_av).snd = z₂ := by
              -- Both distinct endpoints of `i_av` have `endCount > 0`, `∉ R`, `≠ z₁`, `≠ o₁` → must be `{z₂, o₂}`!
              have hmem_z2o2 : ∀ v : W, ((L_H.get i_av).fst = v ∨ (L_H.get i_av).snd = v) → v = z₂ ∨ v = o₂ := fun v hv => by
                have hv_nz1 : v ≠ z₁ := fun h => hz1_supp (by
                  rw [← h]; rcases hv with h1 | h2
                  · exact Eq.mp (congrArg (· ∈ (L_H.get i_av).walk.support) h1) (L_H.get i_av).walk.start_mem_support
                  · exact Eq.mp (congrArg (· ∈ (L_H.get i_av).walk.support) h2) (L_H.get i_av).walk.end_mem_support)
                have hv_notR : v ∉ R := fun hvR => not_or.mpr (hhit_av v hvR) hv
                have hec_pos : 0 < endCount L_H v := by
                  rw [← card_fin_end_eq_endCount]
                  exact Finset.card_pos.mpr ⟨i_av, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩⟩
                have hv_no1 : v ≠ o₁ := fun h => by rw [h, hec_o1] at hec_pos; omega
                by_contra hnot; push Not at hnot
                have hv_ev : Even (B.degree v) := by
                  rcases Nat.even_or_odd (B.degree v) with hev | hodd
                  · exact hev
                  · rcases (hodd_iff v).mp hodd with h | h
                    · exact absurd h hv_no1
                    · exact absurd h hnot.2
                have hv_notB : v ∉ B₀ := fun hvB => hv_notR (hR_eq_B0.symm ▸ hvB)
                have hsub : ({z₁, z₂, v} : Finset W) ⊆ C1OrderedEvenMatching.evenVerts B \ B₀ := by
                  intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
                  rcases hu with rfl | rfl | rfl
                  · exact Finset.mem_sdiff.mpr ⟨hz1_E, hz1_notB⟩
                  · exact Finset.mem_sdiff.mpr ⟨hz2_E, hz2_notB⟩
                  · exact Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv_ev⟩, hv_notB⟩
                have h3 : ({z₁, z₂, v} : Finset W).card = 3 := by
                  rw [Finset.card_insert_of_notMem (by simp [hz12, Ne.symm hv_nz1]), Finset.card_pair (Ne.symm hnot.1)]
                have hle := Finset.card_le_card hsub
                rw [h3, Finset.card_sdiff_of_subset hB₀_sub, hg7, hB₀_5] at hle; omega
              rcases hmem_z2o2 (L_H.get i_av).fst (Or.inl rfl) with h1 | h1
              · exact Or.inl h1
              · rcases hmem_z2o2 (L_H.get i_av).snd (Or.inr rfl) with h2 | h2
                · exact Or.inr h2
                · exact absurd (h1.trans h2.symm) (L_H.get i_av).ne_ends
            have hz2_supp_av : z₂ ∈ (L_H.get i_av).walk.support := by
              rcases hz2_av with h | h
              · exact Eq.mp (congrArg (· ∈ (L_H.get i_av).walk.support) h) (L_H.get i_av).walk.start_mem_support
              · exact Eq.mp (congrArg (· ∈ (L_H.get i_av).walk.support) h) (L_H.get i_av).walk.end_mem_support
            obtain ⟨j_av, hj_av_ne, hz2_not_jav⟩ :=
              exists_avoiding_fin_ne_card4 hcl_H.1.1 hlen4 z₂ (by omega) i_av hz2_supp_av
            -- Enumerate the 3 indices of `univ.erase i_av` = `{j_av, k₂, k₃}`!
            have h3card : (Finset.univ.erase i_av).card = 3 := by
              rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin, hlen4]
            have h2card : ((Finset.univ.erase i_av).erase j_av).card = 2 := by
              rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hj_av_ne, Finset.mem_univ _⟩), h3card]
            obtain ⟨k₂, k₃, hk23, h2eq⟩ := Finset.card_eq_two.mp h2card
            have hk2_mem : k₂ ∈ (Finset.univ.erase i_av).erase j_av := h2eq ▸ Finset.mem_insert_self _ _
            have hk3_mem : k₃ ∈ (Finset.univ.erase i_av).erase j_av := h2eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
            have hk2_ne_jav : k₂ ≠ j_av := (Finset.mem_erase.mp hk2_mem).1
            have hk3_ne_jav : k₃ ≠ j_av := (Finset.mem_erase.mp hk3_mem).1
            -- Every one of `{j_av, k₂, k₃}` hits `R` (since `R.card = 5` and the other 2 hold `≤ 4` vertices)!
            have hall_hit : ∀ k ∈ Finset.univ.erase i_av, ∃ r ∈ R, (L_H.get k).fst = r ∨ (L_H.get k).snd = r := by
              intro k hk; by_contra hno; push Not at hno
              let I2 := (Finset.univ.erase i_av).erase k
              have hI2_card : I2.card = 2 := by rw [Finset.card_erase_of_mem hk, h3card]
              have hsub : R ⊆ I2.biUnion (fun j => R.filter (fun u => (L_H.get j).fst = u ∨ (L_H.get j).snd = u)) := by
                intro u hu
                obtain ⟨j, hju⟩ := hex_R u hu
                have hj_av' : j ≠ i_av := fun h => not_or.mpr (hhit_av u hu) (h ▸ hju)
                have hjk : j ≠ k := fun h => not_or.mpr (hno u hu) (h ▸ hju)
                exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_erase.mpr ⟨hjk, Finset.mem_erase.mpr ⟨hj_av', Finset.mem_univ _⟩⟩,
                  Finset.mem_filter.mpr ⟨hu, hju⟩⟩
              have hle := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
              have hterm : ∀ j ∈ I2, (R.filter (fun u => (L_H.get j).fst = u ∨ (L_H.get j).snd = u)).card ≤ 2 := fun j _ => by
                have hs : R.filter (fun u => (L_H.get j).fst = u ∨ (L_H.get j).snd = u) ⊆ {(L_H.get j).fst, (L_H.get j).snd} := by
                  intro u hu; rcases (Finset.mem_filter.mp hu).2 with rfl | rfl <;> simp
                exact (Finset.card_le_card hs).trans Finset.card_le_two
              have hsum_le : ∑ j ∈ I2, (R.filter (fun u => (L_H.get j).fst = u ∨ (L_H.get j).snd = u)).card ≤ 2 * I2.card := by
                calc _ ≤ ∑ _j ∈ I2, 2 := Finset.sum_le_sum hterm
                  _ = 2 * I2.card := by simp [mul_comm]
              omega
            obtain ⟨r₁, hr1, he1⟩ := hall_hit j_av (Finset.mem_erase.mpr ⟨hj_av_ne, Finset.mem_univ _⟩)
            obtain ⟨r₂, hr2, he2⟩ := hall_hit k₂ (Finset.mem_erase.mp hk2_mem).2
            obtain ⟨r₃, hr3, he3⟩ := hall_hit k₃ (Finset.mem_erase.mp hk3_mem).2
            exact hbuild3R r₁ r₂ r₃ j_av k₂ k₃ hr1 hr2 hr3 hk2_ne_jav.symm hk3_ne_jav.symm hk23
              he1 he2 he3 z₂ (Or.inr rfl) (Or.inl hz2_not_jav)

/-- **Complete Proper-Subset `HalfCleanAt` for ALL 2-Connected `|V| = 9, |V_E| = 7` Blocks:**
For EVERY 2-connected `9`-vertex graph `B` with `|V_E(B)| = 7` (ALL `Δ`) and EVERY proper subset
`B₀ ⊊ V_E(B)`, `B` admits a clean decomposition `L` with `2 * |B₀ ∩ S(L)| ≤ |B₀|`! -/
theorem halfCleanAt_of_card_nine_g7_proper {W : Type*} [Fintype W] [DecidableEq W]
    (B : SimpleGraph W) [DecidableRel B.Adj]
    (h2c : IsTwoConnected B) (hcard : Fintype.card W = 9)
    (hg7 : (C1OrderedEvenMatching.evenVerts B).card = 7)
    {B₀ : Finset W} (hB₀_sub : B₀ ⊆ C1OrderedEvenMatching.evenVerts B)
    (hB₀_ne : B₀ ≠ C1OrderedEvenMatching.evenVerts B) :
    ∃ L : List (PathPiece B),
      IsCleanDecomp B L ∧ 2 * (B₀ ∩ evenSupport B L).card ≤ B₀.card := by
  classical
  have hB₀_lt : B₀.card < 7 := by
    have hle := Finset.card_le_card hB₀_sub
    by_contra hge
    exact hB₀_ne (Finset.eq_of_subset_of_card_le hB₀_sub (by omega))
  by_cases hle4 : B₀.card ≤ 4
  · exact halfCleanAt_of_odd_g7_card_le_four B ⟨4, by omega⟩ h2c.2.1 hg7 hB₀_sub hle4
  · by_cases hc6 : B₀.card = 6
    · have hpos : 0 < (C1OrderedEvenMatching.evenVerts B \ B₀).card := by
        rw [Finset.card_sdiff_of_subset hB₀_sub, hg7, hc6]; omega
      obtain ⟨z, hz⟩ := Finset.card_pos.mp hpos
      rcases Finset.mem_sdiff.mp hz with ⟨hzE, hz_not⟩
      exact halfCleanAt_g7_del_even B h2c hcard hg7 hB₀_sub (Or.inr hc6) hzE hz_not
        (by omega) (by omega)
    · have hc5 : B₀.card = 5 := by omega
      have hdiff2 : (C1OrderedEvenMatching.evenVerts B \ B₀).card = 2 := by
        rw [Finset.card_sdiff_of_subset hB₀_sub, hg7, hc5]
      obtain ⟨z₁, z₂, hz12, hdiff_eq⟩ := Finset.card_eq_two.mp hdiff2
      have hz1_mem : z₁ ∈ C1OrderedEvenMatching.evenVerts B \ B₀ := hdiff_eq ▸ Finset.mem_insert_self _ _
      have hz2_mem : z₂ ∈ C1OrderedEvenMatching.evenVerts B \ B₀ :=
        hdiff_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      rcases Finset.mem_sdiff.mp hz1_mem with ⟨hz1_E, hz1_not⟩
      rcases Finset.mem_sdiff.mp hz2_mem with ⟨hz2_E, hz2_not⟩
      let bad (z : W) : Prop :=
        (B₀.card = 5 ∧ B.degree z = 4 ∧
          ((B.neighborFinset z).filter (fun v => Odd (B.degree v))).card = 2 ∧
          (B₀ ∩ B.neighborFinset z).card = 2) ∨
        (B₀.card = 5 ∧ B.degree z = 6 ∧
          ((B.neighborFinset z).filter (fun v => Odd (B.degree v))).card = 2 ∧
          (B₀ ∩ B.neighborFinset z).card = 4)
      by_cases hbad1 : bad z₁
      · by_cases hbad2 : bad z₂
        · -- BOTH `z₁` and `z₂` are bad → BOTH have `q = 2` (so adjacent to `o₁`!) and `degree ≤ 6`!
          obtain ⟨o₁, o₂, ho12, ho1_odd, ho2_odd, hodd_iff⟩ := exists_two_odd_verts_g7 B hcard hg7
          have hbad_props : ∀ z, bad z → B.Adj o₁ z ∧ B.degree z ≤ 6 := fun z hbz => by
            have hq2 : ((B.neighborFinset z).filter (fun v => Odd (B.degree v))).card = 2 := by
              rcases hbz with h | h <;> exact h.2.2.1
            have hdeg6 : B.degree z ≤ 6 := by rcases hbz with h | h <;> omega
            have hsub : (B.neighborFinset z).filter (fun v => Odd (B.degree v)) ⊆ {o₁, o₂} := fun v hv => by
              have := (hodd_iff v).mp (Finset.mem_filter.mp hv).2; simpa using this
            have heq : (B.neighborFinset z).filter (fun v => Odd (B.degree v)) = {o₁, o₂} :=
              Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair ho12, hq2])
            have ho1_in : o₁ ∈ (B.neighborFinset z).filter (fun v => Odd (B.degree v)) :=
              heq ▸ Finset.mem_insert_self _ _
            exact ⟨((mem_neighborFinset B z o₁).mp (Finset.mem_filter.mp ho1_in).1).symm, hdeg6⟩
          exact halfCleanAt_g7_card5_del_odd B h2c hcard hg7 hB₀_sub hc5 ho12 ho1_odd ho2_odd hodd_iff
            hz12 hz1_E hz2_E hz1_not hz2_not (hbad_props z₁ hbad1).1 (hbad_props z₂ hbad2).1
            (hbad_props z₁ hbad1).2 (hbad_props z₂ hbad2).2
        · simp only [bad, not_or] at hbad2
          exact halfCleanAt_g7_del_even B h2c hcard hg7 hB₀_sub (Or.inl hc5) hz2_E hz2_not hbad2.1 hbad2.2
      · simp only [bad, not_or] at hbad1
        exact halfCleanAt_g7_del_even B h2c hcard hg7 hB₀_sub (Or.inl hc5) hz1_E hz1_not hbad1.1 hbad1.2

/- ## Section 4: Unconditional `PTree` for ALL 2-Connected `|V| = 9, |V_E| = 7` Blocks -/

/-- **MAIN THEOREM (`pTree_of_card_nine_g7`):**
Every 2-connected `9`-vertex graph `B` with `|V_E(B)| = 7` (ALL `Δ`) satisfies `PTree B`! -/
theorem pTree_of_card_nine_g7 {W : Type*} [Fintype W] [DecidableEq W]
    (B : SimpleGraph W) [DecidableRel B.Adj]
    (h2c : IsTwoConnected B) (hcard : Fintype.card W = 9)
    (hg7 : (C1OrderedEvenMatching.evenVerts B).card = 7) :
    PTree B := by
  classical
  intro y t ht
  let B₀ := (Finset.univ.erase y).filter (fun v => Even (B.degree v) ∧ t v = 0)
  have hB₀_sub : B₀ ⊆ C1OrderedEvenMatching.evenVerts B := fun v hv =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hv).2.1⟩
  have hpos_ev : ∀ v : W, Even (B.degree v) → ∃ u : W, B.Adj v u := fun v _ => by
    have hge2 : 2 ≤ B.degree v := T2Card9G5.min_deg_ge_two_of_twoConnected h2c v
    rw [← B.card_neighborFinset_eq_degree] at hge2
    obtain ⟨u, hu⟩ := Finset.card_pos.mp (by omega : 0 < (B.neighborFinset v).card)
    exact ⟨u, (mem_neighborFinset B v u).mp hu⟩
  have hcard_er : (Finset.univ.erase y).card + 1 = Fintype.card W := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ y), Finset.card_univ]; omega
  by_cases hB0_ne : B₀ ≠ C1OrderedEvenMatching.evenVerts B
  · obtain ⟨L₀, hcl, hhalf⟩ := halfCleanAt_of_card_nine_g7_proper B h2c hcard hg7 hB₀_sub hB0_ne
    obtain ⟨L, hdec, hec_y, hbd⟩ := C5TriFreeCactusPTree.clean_split_bound_pub hpos_ev hcl y t ht
    change (∑ v ∈ Finset.univ.erase y, Nat.dist (endCount L v) (t v)) + B₀.card ≤
      (Finset.univ.erase y).card + 2 * (B₀ ∩ evenSupport B L₀).card at hbd
    have hec_y_le2 : endCount L₀ y ≤ 2 := by
      rcases Nat.even_or_odd (B.degree y) with hev | hodd_y
      · rcases hcl.2.2 y hev with h0 | h2 <;> omega
      · rw [hcl.2.1 y hodd_y]; omega
    exact ⟨L, hdec, by omega, by omega⟩
  · push Not at hB0_ne
    by_cases hslack : ∃ v₀ ∈ Finset.univ.erase y, (Even (B.degree v₀) ∧ t v₀ = 2) ∨ (Odd (B.degree v₀) ∧ t v₀ = 1)
    · -- Slack at some `v₀ ≠ y`: erase ANY `u ∈ V_E(B)` from `B₀`, apply `halfCleanAt_of_card_nine_g7_proper` + `clean_split_bound_with_slack`!
      obtain ⟨u, huE⟩ := Finset.card_pos.mp (by omega : 0 < (C1OrderedEvenMatching.evenVerts B).card)
      let B₀' := (C1OrderedEvenMatching.evenVerts B).erase u
      have hB₀'_sub : B₀' ⊆ C1OrderedEvenMatching.evenVerts B := Finset.erase_subset _ _
      have hB₀'_ne : B₀' ≠ C1OrderedEvenMatching.evenVerts B := fun h =>
        (Finset.notMem_erase u _) (h ▸ huE)
      obtain ⟨L₀, hcl, hhalf⟩ := halfCleanAt_of_card_nine_g7_proper B h2c hcard hg7 hB₀'_sub hB₀'_ne
      rcases hslack with ⟨v₀, hv0_er, hv0_sl⟩
      obtain ⟨L, hdec, hec_y, hbd⟩ := clean_split_bound_with_slack hpos_ev hcl y t ht v₀ hv0_er hv0_sl
      change (∑ v ∈ Finset.univ.erase y, Nat.dist (endCount L v) (t v)) + B₀.card + 1 ≤
        (Finset.univ.erase y).card + 2 * (B₀ ∩ evenSupport B L₀).card at hbd
      have hsub : B₀ ∩ evenSupport B L₀ ⊆ insert u (B₀' ∩ evenSupport B L₀) := by
        intro v hv; rcases Finset.mem_inter.mp hv with ⟨hvB, hvS⟩
        by_cases hvu : v = u
        · exact hvu ▸ Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (Finset.mem_inter.mpr ⟨Finset.mem_erase.mpr ⟨hvu, hB₀_sub hvB⟩, hvS⟩)
      have hle_plus1 : (B₀ ∩ evenSupport B L₀).card ≤ (B₀' ∩ evenSupport B L₀).card + 1 :=
        (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
      have hB₀'_card : B₀'.card = 6 := by rw [Finset.card_erase_of_mem huE, hg7]
      have hB₀_card : B₀.card = 7 := by rw [hB0_ne, hg7]
      have hec_y_le2 : endCount L₀ y ≤ 2 := by
        rcases Nat.even_or_odd (B.degree y) with hev | hodd_y
        · rcases hcl.2.2 y hev with h0 | h2 <;> omega
        · rw [hcl.2.1 y hodd_y]; omega
      exact ⟨L, hdec, by omega, by omega⟩
    · -- No slack, `B₀ = V_E(B)` (size 7), `y` is odd (`d ∈ {3, 5, 7}`)!
      push Not at hslack
      have hy_odd : Odd (B.degree y) := by
        rw [← Nat.not_even_iff_odd]; intro hy_ev
        have hy_in : y ∈ C1OrderedEvenMatching.evenVerts B := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy_ev⟩
        rw [← hB0_ne] at hy_in
        exact (Finset.mem_erase.mp (Finset.mem_filter.mp hy_in).1).1 rfl
      have ht_ev0 : ∀ v : W, v ≠ y → Even (B.degree v) → t v = 0 := fun v _ hev => by
        have hv_in : v ∈ B₀ := hB0_ne.symm ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hev⟩
        exact (Finset.mem_filter.mp hv_in).2.2
      have ht_ev : ∀ v : W, v ≠ y → Even (B.degree v) → t v = 0 ∨ t v = 1 := fun v hv hev => Or.inl (ht_ev0 v hv hev)
      have ht_odd02 : ∀ v : W, v ≠ y → Odd (B.degree v) → t v = 0 ∨ t v = 2 := fun v hvy hodd => by
        have hle2 := ht v hvy
        have hne1 : t v ≠ 1 := fun h1 => (hslack v (Finset.mem_erase.mpr ⟨hvy, Finset.mem_univ _⟩)).2 hodd h1
        omega
      let H := deleteVertexEdges B y
      let N := B.neighborFinset y
      let M := (Finset.univ.erase y) \ N
      let R := N.filter (fun v => Even (B.degree v) ∧ t v = 0)
      let Q₀ := N.filter (fun v => Odd (B.degree v) ∧ t v = 0)
      let B₀' := M.filter (fun v => Even (B.degree v) ∧ t v = 0)
      have hdy_ge2 : 2 ≤ B.degree y := T2Card9G5.min_deg_ge_two_of_twoConnected h2c y
      have hdy_lt9 : B.degree y < 9 := hcard ▸ B.degree_lt_card_verts y
      have hdy_cases : B.degree y = 3 ∨ B.degree y = 5 ∨ B.degree y = 7 := by
        rcases hy_odd with ⟨k, hk⟩; omega
      have hdisj_RQ0 : Disjoint R Q₀ := Finset.disjoint_left.mpr (fun v h1 h2 =>
        Nat.not_even_iff_odd.mpr (Finset.mem_filter.mp h2).2.1 (Finset.mem_filter.mp h1).2.1)
      have hRQ_le_d : R.card + Q₀.card ≤ B.degree y := by
        rw [← Finset.card_union_of_disjoint hdisj_RQ0, ← B.card_neighborFinset_eq_degree y]
        exact Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
      have hRB_eq7 : R.card + B₀'.card = 7 := by
        have hdisj_RB : Disjoint R B₀' := Finset.disjoint_left.mpr (fun v h1 h2 =>
          (Finset.mem_sdiff.mp (Finset.mem_filter.mp h2).1).2 (Finset.mem_filter.mp h1).1)
        have hunion : R ∪ B₀' = C1OrderedEvenMatching.evenVerts B := by
          ext v; simp only [R, B₀', M, Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_erase,
            Finset.mem_univ, true_and, and_true, C1OrderedEvenMatching.evenVerts]
          constructor
          · rintro (⟨_, hev, _⟩ | ⟨_, hev, _⟩) <;> exact hev
          · intro hev
            have hvy : v ≠ y := fun h => Nat.not_even_iff_odd.mpr hy_odd (h ▸ hev)
            by_cases hvN : v ∈ N
            · exact Or.inl ⟨hvN, hev, ht_ev0 v hvy hev⟩
            · exact Or.inr ⟨⟨hvy, hvN⟩, hev, ht_ev0 v hvy hev⟩
        rw [← Finset.card_union_of_disjoint hdisj_RB, hunion, hg7]
      have hd_le_R1 : B.degree y ≤ R.card + 1 := by
        have hsub : N \ R ⊆ (Finset.univ \ C1OrderedEvenMatching.evenVerts B).erase y := by
          intro v hv
          rcases Finset.mem_sdiff.mp hv with ⟨hvN, hv_notR⟩
          have hvy : v ≠ y := ((mem_neighborFinset B y v).mp hvN).ne.symm
          refine Finset.mem_erase.mpr ⟨hvy, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hvE => ?_⟩⟩
          have hev := (Finset.mem_filter.mp hvE).2
          exact hv_notR (Finset.mem_filter.mpr ⟨hvN, hev, ht_ev0 v hvy hev⟩)
        have hyO : y ∈ Finset.univ \ C1OrderedEvenMatching.evenVerts B :=
          Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h => Nat.not_even_iff_odd.mpr hy_odd (Finset.mem_filter.mp h).2⟩
        have hcard1 : ((Finset.univ \ C1OrderedEvenMatching.evenVerts B).erase y).card = 1 := by
          rw [Finset.card_erase_of_mem hyO, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hcard, hg7]
        have hle := (Finset.card_le_card hsub).trans hcard1.le
        rw [Finset.card_sdiff_of_subset (Finset.filter_subset _ _), B.card_neighborFinset_eq_degree y] at hle
        change B.degree y - R.card ≤ 1 at hle
        omega
      have hH_odd_R : ∀ v ∈ R, Odd (H.degree v) := fun v hv => by
        rcases Finset.mem_filter.mp hv with ⟨hvN, hev, _⟩
        have hd : H.degree v + 1 = B.degree v := deleteVertexEdges_degree_adj B ((mem_neighborFinset B y v).mp hvN)
        have hpos : 0 < B.degree v := by
          rw [← B.card_neighborFinset_eq_degree]
          exact Finset.card_pos.mpr ⟨y, (mem_neighborFinset B v y).mpr ((mem_neighborFinset B y v).mp hvN).symm⟩
        rcases hev with ⟨m, hm⟩; exact ⟨m - 1, by omega⟩
      have hH_ev_B0' : ∀ v ∈ B₀', Even (H.degree v) := fun v hv => by
        rcases Finset.mem_filter.mp hv with ⟨hvM, hev, _⟩
        rcases Finset.mem_sdiff.mp hvM with ⟨hvy, hvN⟩
        have hd := deleteVertexEdges_degree_not_adj B (Finset.mem_erase.mp hvy).1 (fun h => hvN ((mem_neighborFinset B y v).mpr h))
        exact hd.symm ▸ hev
      obtain ⟨L_H, hcl_H, hhalf_B⟩ := halfClean_del_y_card9 h2c hcard y B₀'
        (fun v hv => (Finset.mem_erase.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp hv).1).1).1)
        hH_ev_B0'
      change 2 * (B₀' ∩ evenSupport H L_H).card ≤ B₀'.card at hhalf_B
      let Q_hit := Q₀ ∩ evenSupport H L_H
      have hqh_le : Q_hit.card ≤ Q₀.card := Finset.card_le_card Finset.inter_subset_left
      have hdisj_RQh : Disjoint R Q_hit := Disjoint.mono_right Finset.inter_subset_left hdisj_RQ0
      let e_R := (R.card + 1) / 2
      obtain ⟨R_sub, ext, hR_sub, hR_card, hnd_v, hnd_i, hset, hlen, hend⟩ :=
        exists_exact_endpoint_matching L_H R Q_hit hdisj_RQh
          (fun u hu => hcl_H.2.1 u (hH_odd_R u hu))
          (fun o ho => (mem_evenSupport.mp (Finset.mem_inter.mp ho).2).2) e_R (by omega)
      by_cases he4 : ext.length = 4
      · -- `d = 7` and `e = 4` (`r = 7` OR `r = 6 ∧ q_hit = 1`) → `lift_del_z_master_no_cont` (`endCount L y = 3`) + `del_y_phi_eq_gen`!
        have hd7 : B.degree y = 7 := by omega
        have hsub_N : (ext.map Prod.fst).toFinset ⊆ N := by
          rw [hset]
          exact Finset.union_subset (hR_sub.trans (Finset.filter_subset _ _))
            (Finset.inter_subset_left.trans (Finset.filter_subset _ _))
        obtain ⟨L, hdec, hec_y, hec_nbr, hec_out⟩ :=
          lift_del_z_master_no_cont y L_H hcl_H.1 ext hnd_v hnd_i hsub_N hend (by omega) (by omega)
            (by rw [hd7, he4]; exact ⟨0, by omega⟩)
        have hec_nbr' : ∀ w ∈ N, endCount L w = if w ∈ R_sub ∪ Q_hit then endCount L_H w - 1 else endCount L_H w + 1 := by
          intro w hw; rw [hec_nbr w hw, ← hset]; simp [List.mem_toFinset]
        have hphi := T2Card9G5.del_y_phi_eq_gen y t ht_ev ht_odd02 hcl_H hR_sub hec_nbr' hec_out
        change (∑ v ∈ Finset.univ.erase y, Nat.dist (endCount L v) (t v)) + 2 * R_sub.card + B₀'.card =
          Fintype.card W - 1 + R.card + 2 * (B₀' ∩ evenSupport H L_H).card at hphi
        rw [hcard] at hphi ⊢
        exact ⟨L, hdec, by omega, by omega⟩
      · -- `e ≤ 3`: `del_y_zero_cont_ptree` closes EVERY remaining case (`d = 3`, `d = 5`, AND `d = 7, r = 6, q_hit = 0`)!
        have he_le3 : ext.length ≤ 3 := by omega
        exact T2Card9G5.del_y_zero_cont_ptree hcard y t ht_ev ht_odd02 hcl_H hR_sub ext hnd_v hnd_i hset hend
          (by change R.card + 2 * (B₀' ∩ evenSupport H L_H).card ≤ 2 * R_sub.card + B₀'.card; omega)
          (by change R.card + 2 * (B₀' ∩ evenSupport H L_H).card + ext.length + (B.degree y - ext.length) % 2 ≤
                2 + 2 * R_sub.card + B₀'.card; omega)

end Erdos583.T2Card9G7
