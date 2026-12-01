import C2BPBase

set_option linter.style.moduleDocstring false
set_option maxHeartbeats 400000

namespace Erdos583.C2BPExceptionsAndC5

open SimpleGraph
open Erdos583.C6Api
open Erdos583.C5BlockReduction
open Erdos583.C3CycleKill
open Erdos583.C1LocalPivot
open Erdos583.C2FourRegTri244
open Erdos583.C2FourRegClose
open Erdos583.C3Deg2Inline
open Erdos583.C6LovaszFull
open Erdos583.C6LovaszExtremal
open Erdos583.C5PyberClean

/-! ## Shared Path-Surgery Helpers (Walk Splitting, Merging, Edge Subdivision) -/

/-- Helper: `e ∈ edgeUnion L ↔ ∃ P ∈ L, e ∈ P.walk.toSubgraph.edgeSet`. -/
private lemma mem_edgeUnion_iff' {V : Type*} {G : SimpleGraph V}
    (L : List (PathPiece G)) (e : Sym2 V) :
    e ∈ edgeUnion L ↔ ∃ P ∈ L, e ∈ P.walk.toSubgraph.edgeSet := by
  simp [edgeUnion]

/-- Helper: orient a `PathPiece` so a chosen endpoint `x` becomes `.fst`. -/
private lemma orient_path_fst {V : Type*} {G : SimpleGraph V}
    (P : PathPiece G) {x : V} (hx : x = P.fst ∨ x = P.snd) :
    ∃ Q : PathPiece G,
      Q.fst = x ∧
      Q.walk.toSubgraph.edgeSet = P.walk.toSubgraph.edgeSet ∧
      (∀ z : V, z ∈ Q.walk.support ↔ z ∈ P.walk.support) := by
  rcases hx with rfl | rfl
  · exact ⟨P, rfl, rfl, fun _ => Iff.rfl⟩
  · refine ⟨P.reverse, rfl, ?_, fun z => by simp [PathPiece.reverse]⟩
    ext e; simp [PathPiece.reverse]

/-- Helper: merge two edge-disjoint simple paths meeting ONLY at their shared `.fst` endpoint! -/
private lemma merge_paths_at_fst {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (P Q : PathPiece G) {x : V}
    (hP : P.fst = x) (hQ : Q.fst = x)
    (hmeet : ∀ z : V, z ∈ P.walk.support → z ∈ Q.walk.support → z = x) :
    ∃ R : PathPiece G,
      R.walk.toSubgraph.edgeSet = P.walk.toSubgraph.edgeSet ∪ Q.walk.toSubgraph.edgeSet ∧
      R.fst = P.snd ∧ R.snd = Q.snd ∧
      (∀ z : V, z ∈ R.walk.support ↔ z ∈ P.walk.support ∨ z ∈ Q.walk.support) := by
  rcases P with ⟨p1, p2, wp, hwp, hnep⟩
  rcases Q with ⟨q1, q2, wq, hwq, hneq⟩
  dsimp only at hP hQ hmeet ⊢
  subst p1; subst q1
  let w : G.Walk p2 q2 := wp.reverse.append wq
  have hw_path : w.IsPath := by
    rw [Walk.isPath_def, Walk.support_append]
    have hnd1 : wp.reverse.support.Nodup := by
      rw [Walk.support_reverse]; exact List.nodup_reverse.mpr hwp.support_nodup
    have hnd2 : wq.support.tail.Nodup := hwq.support_nodup.tail
    rw [List.nodup_append]
    refine ⟨hnd1, hnd2, fun a ha b hb hab => ?_⟩
    subst hab
    rw [Walk.support_reverse, List.mem_reverse] at ha
    have haQ : a ∈ wq.support := List.mem_of_mem_tail hb
    have hax : a = x := hmeet a ha haQ
    subst hax
    have hndQ := hwq.support_nodup
    cases hQw : wq with
    | nil => exact absurd rfl hneq
    | cons _ _ =>
      rw [hQw, Walk.support_cons, List.nodup_cons] at hndQ
      rw [hQw, Walk.support_cons, List.tail_cons] at hb
      exact hndQ.1 hb
  have hne : p2 ≠ q2 := by
    intro h
    have h1 := hmeet p2 (Walk.end_mem_support wp) (h ▸ Walk.end_mem_support wq)
    exact hnep h1.symm
  refine ⟨⟨p2, q2, w, hw_path, hne⟩, ?_, rfl, rfl, ?_⟩
  · ext e
    simp only [w, Set.mem_union, Walk.mem_edges_toSubgraph, Walk.edges_append, Walk.edges_reverse,
      List.mem_append, List.mem_reverse]
  · intro z
    simp only [w, Walk.support_append, Walk.support_reverse, List.mem_append, List.mem_reverse]
    constructor
    · rintro (hz1 | hz2)
      · exact Or.inl hz1
      · exact Or.inr (List.mem_of_mem_tail hz2)
    · rintro (hz1 | hz2)
      · exact Or.inl hz1
      · by_cases hzx : z = x
        · subst hzx; exact Or.inl (Walk.start_mem_support wp)
        · right
          cases hQw : wq with
          | nil => rw [hQw] at hz2; simp at hz2; exact absurd hz2 hzx
          | cons _ _ =>
            rw [hQw, Walk.support_cons, List.mem_cons] at hz2
            rw [Walk.support_cons, List.tail_cons]
            exact hz2.resolve_left hzx

/-- Helper: split a simple path `P` at an internal vertex `x ∈ P.walk.support` (`x ≠ P.fst, x ≠ P.snd`)
into TWO edge-disjoint simple paths `P₁, P₂` both starting at `x` and meeting ONLY at `x`! -/
private lemma split_path_at_internal {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (P : PathPiece G) {x : V} (hx : x ∈ P.walk.support) (hx1 : x ≠ P.fst) (hx2 : x ≠ P.snd) :
    ∃ (P₁ P₂ : PathPiece G),
      P₁.fst = x ∧ P₂.fst = x ∧
      Disjoint P₁.walk.toSubgraph.edgeSet P₂.walk.toSubgraph.edgeSet ∧
      P₁.walk.toSubgraph.edgeSet ∪ P₂.walk.toSubgraph.edgeSet = P.walk.toSubgraph.edgeSet ∧
      (∀ z : V, z ∈ P₁.walk.support → z ∈ P₂.walk.support → z = x) ∧
      (∀ z : V, z ∈ P₁.walk.support ∨ z ∈ P₂.walk.support ↔ z ∈ P.walk.support) := by
  let pL : G.Walk P.fst x := P.walk.takeUntil x hx
  let pR : G.Walk x P.snd := P.walk.dropUntil x hx
  have hspec : pL.append pR = P.walk := Walk.take_spec P.walk hx
  have hpL_path : pL.IsPath := (hspec.symm ▸ P.isPath).of_append_left
  have hpR_path : pR.IsPath := (hspec.symm ▸ P.isPath).of_append_right
  let P₁ : PathPiece G := ⟨x, P.fst, pL.reverse, hpL_path.reverse, hx1⟩
  let P₂ : PathPiece G := ⟨x, P.snd, pR, hpR_path, hx2⟩
  have hnd : (pL.support ++ pR.support.tail).Nodup := by
    rw [← Walk.support_append, hspec]; exact P.isPath.support_nodup
  have hmeet : ∀ z : V, z ∈ P₁.walk.support → z ∈ P₂.walk.support → z = x := by
    intro z hz1 hz2
    simp only [P₁, Walk.support_reverse, List.mem_reverse] at hz1
    simp only [P₂] at hz2
    by_contra hzx
    have hz2' : z ∈ pR.support.tail := by
      cases hpRw : pR with
      | nil => exact absurd rfl hx2
      | cons _ _ =>
        rw [hpRw, Walk.support_cons, List.mem_cons] at hz2
        rw [Walk.support_cons, List.tail_cons]
        exact hz2.resolve_left hzx
    exact List.disjoint_of_nodup_append hnd hz1 hz2'
  have hdisj : Disjoint P₁.walk.toSubgraph.edgeSet P₂.walk.toSubgraph.edgeSet := by
    rw [Set.disjoint_left]; intro e h1 h2
    have hnd_e : (pL.edges ++ pR.edges).Nodup := by
      rw [← Walk.edges_append, hspec]; exact P.isPath.isTrail.edges_nodup
    simp only [P₁, P₂, Walk.mem_edges_toSubgraph, Walk.edges_reverse, List.mem_reverse] at h1 h2
    exact List.disjoint_of_nodup_append hnd_e h1 h2
  have hcov : P₁.walk.toSubgraph.edgeSet ∪ P₂.walk.toSubgraph.edgeSet = P.walk.toSubgraph.edgeSet := by
    ext e
    rw [← hspec]
    simp only [P₁, P₂, Set.mem_union, Walk.mem_edges_toSubgraph, Walk.edges_append,
      Walk.edges_reverse, List.mem_append, List.mem_reverse]
  have hsupp : ∀ z : V, z ∈ P₁.walk.support ∨ z ∈ P₂.walk.support ↔ z ∈ P.walk.support := by
    intro z
    rw [← hspec]
    simp only [P₁, P₂, Walk.support_append, Walk.support_reverse, List.mem_reverse, List.mem_append]
    constructor
    · rintro (hz1 | hz2)
      · exact Or.inl hz1
      · by_cases hzx : z = x
        · subst hzx; exact Or.inl (Walk.end_mem_support pL)
        · right
          cases hpRw : pR with
          | nil => exact absurd rfl hx2
          | cons _ _ =>
            rw [Walk.support_cons, List.tail_cons]
            rw [hpRw, Walk.support_cons, List.mem_cons] at hz2
            exact hz2.resolve_left hzx
    · rintro (hz1 | hz2)
      · exact Or.inl hz1
      · exact Or.inr (List.mem_of_mem_tail hz2)
  exact ⟨P₁, P₂, rfl, rfl, hdisj, hcov, hmeet, hsupp⟩

/-- Helper: replace ONE path `P` in `L = L₁ ++ P :: L₂` by a list `M` of pairwise edge-disjoint
paths covering `P.edgeSet ∪ E` (with `E` disjoint from `edgeUnion L`). -/
private lemma replace_one_path_with_list {V : Type*} {G : SimpleGraph V}
    (L₁ L₂ M : List (PathPiece G)) (P : PathPiece G) (E : Set (Sym2 V))
    (hL : PairwiseEdgeDisj (L₁ ++ P :: L₂))
    (hE_disj : Disjoint (edgeUnion (L₁ ++ P :: L₂)) E)
    (hM_pd : PairwiseEdgeDisj M)
    (hM_cov : edgeUnion M = P.walk.toSubgraph.edgeSet ∪ E) :
    PairwiseEdgeDisj (L₁ ++ M ++ L₂) ∧
    edgeUnion (L₁ ++ M ++ L₂) = edgeUnion (L₁ ++ P :: L₂) ∪ E ∧
    (L₁ ++ M ++ L₂).length + 1 = (L₁ ++ P :: L₂).length + M.length := by
  have hL_split := List.pairwise_append.mp hL
  have hP_L₂ : ∀ Q ∈ L₂, Disjoint P.walk.toSubgraph.edgeSet Q.walk.toSubgraph.edgeSet :=
    (List.pairwise_cons.mp hL_split.2.1).1
  have hL₂_pd : PairwiseEdgeDisj L₂ := (List.pairwise_cons.mp hL_split.2.1).2
  have hL₁_P : ∀ Q ∈ L₁, Disjoint Q.walk.toSubgraph.edgeSet P.walk.toSubgraph.edgeSet :=
    fun Q hQ => hL_split.2.2 Q hQ P (List.mem_cons_self ..)
  have hL₁_L₂ : ∀ Q₁ ∈ L₁, ∀ Q₂ ∈ L₂, Disjoint Q₁.walk.toSubgraph.edgeSet Q₂.walk.toSubgraph.edgeSet :=
    fun Q₁ hQ₁ Q₂ hQ₂ => hL_split.2.2 Q₁ hQ₁ Q₂ (List.mem_cons_of_mem _ hQ₂)
  have hQ_disj_E : ∀ Q ∈ L₁ ++ P :: L₂, Disjoint Q.walk.toSubgraph.edgeSet E :=
    fun Q hQ => Disjoint.mono_left (fun e he => (mem_edgeUnion_iff' _ e).mpr ⟨Q, hQ, he⟩) hE_disj
  have hM_sub : ∀ R ∈ M, R.walk.toSubgraph.edgeSet ⊆ P.walk.toSubgraph.edgeSet ∪ E := by
    intro R hR e he
    rw [← hM_cov, mem_edgeUnion_iff']; exact ⟨R, hR, he⟩
  have hpd : PairwiseEdgeDisj (L₁ ++ M ++ L₂) := by
    rw [PairwiseEdgeDisj, List.pairwise_append, List.pairwise_append]
    refine ⟨⟨hL_split.1, hM_pd, fun Q hQ R hR => ?_⟩, hL₂_pd, fun Q hQ R hR => ?_⟩
    · refine Disjoint.mono_right (hM_sub R hR) ?_
      rw [Set.disjoint_union_right]
      exact ⟨hL₁_P Q hQ, hQ_disj_E Q (List.mem_append_left _ hQ)⟩
    · rw [List.mem_append] at hQ
      rcases hQ with hQ1 | hQM
      · exact hL₁_L₂ Q hQ1 R hR
      · refine Disjoint.mono_left (hM_sub Q hQM) ?_
        rw [Set.disjoint_union_left]
        exact ⟨hP_L₂ R hR, (hQ_disj_E R (List.mem_append_right _ (List.mem_cons_of_mem _ hR))).symm⟩
  have hu : edgeUnion (L₁ ++ M ++ L₂) = edgeUnion (L₁ ++ P :: L₂) ∪ E := by
    ext e
    simp only [Set.mem_union, mem_edgeUnion_iff', List.mem_append, List.mem_cons]
    constructor
    · rintro ⟨Q, (hQ1 | hQM) | hQ2, heQ⟩
      · exact Or.inl ⟨Q, Or.inl hQ1, heQ⟩
      · rcases hM_sub Q hQM heQ with hP | hE
        · exact Or.inl ⟨P, Or.inr (Or.inl rfl), hP⟩
        · exact Or.inr hE
      · exact Or.inl ⟨Q, Or.inr (Or.inr hQ2), heQ⟩
    · rintro (⟨Q, hQ1 | rfl | hQ2, heQ⟩ | hE)
      · exact ⟨Q, Or.inl (Or.inl hQ1), heQ⟩
      · have hm : e ∈ edgeUnion M := by rw [hM_cov]; exact Or.inl heQ
        obtain ⟨R, hRM, heR⟩ := (mem_edgeUnion_iff' M e).mp hm
        exact ⟨R, Or.inl (Or.inr hRM), heR⟩
      · exact ⟨Q, Or.inr hQ2, heQ⟩
      · have hm : e ∈ edgeUnion M := by rw [hM_cov]; exact Or.inr hE
        obtain ⟨R, hRM, heR⟩ := (mem_edgeUnion_iff' M e).mp hm
        exact ⟨R, Or.inl (Or.inr hRM), heR⟩
  refine ⟨hpd, hu, by simp; omega⟩

/-! ## 4. `C5a` Lift (`{2, 2, 4}` Triangle) -/

/-- **`C5a` Structural Properties & Lift (`bp_C5a_lift`):**
Given a connected graph `G` with a triangle `{u, v, w}` where `G.degree u = 4`, `G.degree v = 2`,
`G.degree w = 2`:
Let `S := ({v, w}ᶜ : Set V)` and `H := G.induce S`. Then:
1. `H` is connected, `Fintype.card S = Fintype.card V - 2`, `H.degree ⟨u, _⟩ = 2`, and
   `∀ z : S, H.degree z ≤ G.degree z.1`.
2. If `IsBPException H`, then `Fintype.card V = 5` and `G` decomposes into `≤ 2 = Fintype.card V / 2` paths!
3. Given ANY `IsPathListDecomp H L'`, absorbing triangle `{u, v, w}` via `triangle_absorb_any_path`
   gives `IsPathListDecomp G L` with `L.length = L'.length + 1`! -/
theorem bp_C5a_lift {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hconn : G.Connected)
    {u v w : V} (huv : G.Adj u v) (hvw : G.Adj v w) (hwu : G.Adj w u)
    (hu4 : G.degree u = 4) (hv2 : G.degree v = 2) (hw2 : G.degree w = 2) :
    let S : Set V := ({v, w}ᶜ : Set V)
    let H : SimpleGraph S := G.induce S
    have huS : u ∈ S := by
      simp only [S, Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
      exact ⟨huv.ne, hwu.ne.symm⟩
    H.Connected ∧
    Fintype.card S = Fintype.card V - 2 ∧
    (∀ [DecidableRel H.Adj], H.degree ⟨u, huS⟩ = 2 ∧ ∀ z : S, H.degree z ≤ G.degree z.1) ∧
    (IsBPException H → ∃ L : List (PathPiece G), IsPathListDecomp G L ∧ L.length ≤ Fintype.card V / 2) ∧
    (∀ L' : List (PathPiece H), IsPathListDecomp H L' →
      ∃ L : List (PathPiece G), IsPathListDecomp G L ∧ L.length = L'.length + 1) := by
  classical
  intro S H huS
  have hv_nb : G.neighborFinset v = {u, w} := by
    symm; refine Finset.eq_of_subset_of_card_le ?_ (by rw [Finset.card_pair hwu.ne.symm, card_neighborFinset_eq_degree, hv2])
    intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rw [mem_neighborFinset]; rcases hz with rfl | rfl; exact huv.symm; exact hvw
  have hw_nb : G.neighborFinset w = {u, v} := by
    symm; refine Finset.eq_of_subset_of_card_le ?_ (by rw [Finset.card_pair huv.ne, card_neighborFinset_eq_degree, hw2])
    intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rw [mem_neighborFinset]; rcases hz with rfl | rfl; exact hwu; exact hvw.symm
  -- No vertex outside `{u, v, w}` is adjacent to `v` or `w`
  have hno_v : ∀ z : V, G.Adj v z → z = u ∨ z = w := fun z hz => by
    have hm : z ∈ ({u, w} : Finset V) := hv_nb ▸ (mem_neighborFinset G v z).mpr hz
    simpa only [Finset.mem_insert, Finset.mem_singleton] using hm
  have hno_w : ∀ z : V, G.Adj w z → z = u ∨ z = v := fun z hz => by
    have hm : z ∈ ({u, v} : Finset V) := hw_nb ▸ (mem_neighborFinset G w z).mpr hz
    simpa only [Finset.mem_insert, Finset.mem_singleton] using hm
  -- 1. Connectedness of `H`: any simple path in `G` between `x, y ∈ S` avoids `{v, w}`!
  have hH_conn : H.Connected := by
    have : Nonempty S := ⟨⟨u, huS⟩⟩
    refine ⟨fun x y => ?_⟩
    obtain ⟨p⟩ := hconn x.1 y.1
    let q := p.toPath
    have hq_avoid : ∀ z ∈ q.val.support, z ∈ S := by
      intro z hz
      simp only [S, Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
      -- Any vertex `z ∈ {v, w}` on a simple path from `x ∉ {v, w}` to `y ∉ {v, w}` must be internal,
      -- so both its path predecessor and path successor lie in `N(z) ⊆ {u, v, w}`; following the path
      -- past `z` must revisit `u` (impossible in a simple path!).
      have hbad : ∀ {a b : V} (r : G.Walk a b), r.IsPath → a ∉ ({v, w} : Set V) → b ∉ ({v, w} : Set V) →
          ∀ m ∈ r.support, m ∉ ({v, w} : Set V) := by
        intro a b r hr ha hb m hm hmin
        have hma : m ≠ a := fun h => ha (h ▸ hmin)
        have hmb : m ≠ b := fun h => hb (h ▸ hmin)
        -- Split `r` at `m`: `r = rL ++ rR`, both non-nil!
        let rL := r.takeUntil m hm
        let rR := r.dropUntil m hm
        have hspec : rL.append rR = r := Walk.take_spec r hm
        have hnd : (rL.support ++ rR.support.tail).Nodup := by
          rw [← Walk.support_append, hspec]; exact hr.support_nodup
        -- Predecessor `p₁` of `m` on `rL` and successor `p₂` of `m` on `rR` are distinct neighbors of `m`!
        cases hrL_rev : rL.reverse with
        | nil => exact hma rfl
        | @cons _ p₁ _ hmp₁ rL' =>
          cases hrR_eq : rR with
          | nil => exact hmb rfl
          | @cons _ p₂ _ hmp₂ rR' =>
            have hp1_in_rL : p₁ ∈ rL.support := by
              rw [← List.mem_reverse, ← Walk.support_reverse, hrL_rev]; simp
            have hp2_in_tail : p₂ ∈ rR.support.tail := by
              rw [hrR_eq, Walk.support_cons, List.tail_cons]; exact Walk.start_mem_support rR'
            have hp12 : p₁ ≠ p₂ := fun h => List.disjoint_of_nodup_append hnd hp1_in_rL (h ▸ hp2_in_tail)
            -- One of `p₁, p₂` is `u` and the other is the other vertex of `{v, w}`!
            have hcases : (p₁ = u ∧ (p₂ = v ∨ p₂ = w)) ∨ (p₂ = u ∧ (p₁ = v ∨ p₁ = w)) := by
              rcases hmin with rfl | rfl
              · rcases hno_v p₁ hmp₁ with rfl | rfl <;> rcases hno_v p₂ hmp₂ with rfl | rfl
                · exact absurd rfl hp12
                · exact Or.inl ⟨rfl, Or.inr rfl⟩
                · exact Or.inr ⟨rfl, Or.inr rfl⟩
                · exact absurd rfl hp12
              · rcases hno_w p₁ hmp₁ with rfl | rfl <;> rcases hno_w p₂ hmp₂ with rfl | rfl
                · exact absurd rfl hp12
                · exact Or.inl ⟨rfl, Or.inl rfl⟩
                · exact Or.inr ⟨rfl, Or.inl rfl⟩
                · exact absurd rfl hp12
            rcases hcases with ⟨hp1u, hp2vw⟩ | ⟨hp2u, hp1vw⟩
            · -- `p₁ = u ∈ rL.support` and `p₂ ∈ {v, w}`, while `b ∉ {v, w}`, so `rR'` must step from `p₂` to `p₃`!
              cases hrR'_eq : rR' with
              | nil => exact hb hp2vw
              | @cons _ p₃ _ hp23 rR'' =>
                have hp3_in_tail : p₃ ∈ rR.support.tail := by
                  rw [hrR_eq, hrR'_eq, Walk.support_cons, Walk.support_cons, List.tail_cons]
                  exact List.mem_cons_of_mem _ (Walk.start_mem_support rR'')
                have hp3_ne_m : p₃ ≠ m := by
                  intro h; subst h
                  have hnd_rR := (hspec.symm ▸ hr).of_append_right.support_nodup
                  rw [hrR_eq, hrR'_eq, Walk.support_cons, Walk.support_cons, List.nodup_cons] at hnd_rR
                  exact hnd_rR.1 (List.mem_cons_of_mem _ (Walk.start_mem_support rR''))
                have hp3_eq_u : p₃ = u := by
                  rcases hp2vw with hp2v | hp2w
                  · subst p₂
                    rcases hno_v p₃ hp23 with rfl | rfl
                    · rfl
                    · exfalso; rcases hmin with hm1 | hm2
                      · exact hmp₂.ne hm1
                      · exact hp3_ne_m hm2.symm
                  · subst p₂
                    rcases hno_w p₃ hp23 with rfl | rfl
                    · rfl
                    · exfalso; rcases hmin with hm1 | hm2
                      · exact hp3_ne_m hm1.symm
                      · exact hmp₂.ne hm2
                exact List.disjoint_of_nodup_append hnd (hp1u ▸ hp1_in_rL) (hp3_eq_u ▸ hp3_in_tail)
            · -- Symmetric: `p₂ = u ∈ rR.support.tail` and `p₁ ∈ {v, w}`, while `a ∉ {v, w}`!
              cases hrL'_eq : rL' with
              | nil => exact ha hp1vw
              | @cons _ p₃ _ hp13 rL'' =>
                have hp3_in_rL : p₃ ∈ rL.support := by
                  rw [← List.mem_reverse, ← Walk.support_reverse, hrL_rev, hrL'_eq]
                  simp
                have hp3_ne_m : p₃ ≠ m := by
                  intro h; subst h
                  have hnd_rev := (hspec.symm ▸ hr).of_append_left.reverse.support_nodup
                  rw [hrL_rev, hrL'_eq, Walk.support_cons, Walk.support_cons, List.nodup_cons] at hnd_rev
                  exact hnd_rev.1 (List.mem_cons_of_mem _ (Walk.start_mem_support rL''))
                have hp3_eq_u : p₃ = u := by
                  rcases hp1vw with hp1v | hp1w
                  · subst p₁
                    rcases hno_v p₃ hp13 with rfl | rfl
                    · rfl
                    · exfalso; rcases hmin with hm1 | hm2
                      · exact hmp₁.ne hm1
                      · exact hp3_ne_m hm2.symm
                  · subst p₁
                    rcases hno_w p₃ hp13 with rfl | rfl
                    · rfl
                    · exfalso; rcases hmin with hm1 | hm2
                      · exact hp3_ne_m hm1.symm
                      · exact hmp₁.ne hm2
                exact List.disjoint_of_nodup_append hnd (hp3_eq_u ▸ hp3_in_rL) (hp2u ▸ hp2_in_tail)
      have hres := hbad q.val q.property x.2 y.2 z hz
      simpa only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] using hres
    -- Lift `q.val` into `H`!
    let rec liftW : ∀ {a b : V} (r : G.Walk a b) (ha : a ∈ S) (hb : b ∈ S),
        (∀ z ∈ r.support, z ∈ S) → H.Walk ⟨a, ha⟩ ⟨b, hb⟩
      | _, _, Walk.nil, _, _, _ => Walk.nil
      | _, _, @Walk.cons _ _ _ c _ hac r', ha, hb, hall =>
        have hc : c ∈ S := hall c (by simp)
        @Walk.cons _ H ⟨_, ha⟩ ⟨c, hc⟩ ⟨_, hb⟩ hac (liftW r' hc hb (fun z hz => hall z (by simp [hz])))
    exact ⟨liftW q.val x.2 y.2 hq_avoid⟩
  -- 2. Cardinality `|S| = |V| - 2`
  have hS_card : Fintype.card S = Fintype.card V - 2 := by
    have h1 : Fintype.card S = (Finset.univ \ ({v, w} : Finset V)).card := by
      rw [Fintype.card_subtype]
      congr 1; ext z; simp [S]
    rw [h1, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Finset.card_pair hvw.ne]
  -- 3. Degrees in `H`: `H.degree ⟨u, huS⟩ = 2` and `H.degree z ≤ G.degree z.1`
  have hdeg_u_cl : H.degree ⟨u, huS⟩ = 2 := by
    have hnb_eq : G.neighborFinset u = insert v (insert w ((H.neighborFinset ⟨u, huS⟩).image Subtype.val)) := by
      ext z
      simp only [mem_neighborFinset, Finset.mem_insert, Finset.mem_image, Subtype.exists]
      constructor
      · intro huz
        by_cases hzv : z = v
        · exact Or.inl hzv
        · by_cases hzw : z = w
          · exact Or.inr (Or.inl hzw)
          · exact Or.inr (Or.inr ⟨z, by simp [S, hzv, hzw], huz, rfl⟩)
      · rintro (rfl | rfl | ⟨z, _, huz, rfl⟩)
        · exact huv
        · exact hwu.symm
        · exact huz
    have hv_not : v ∉ insert w ((H.neighborFinset ⟨u, huS⟩).image Subtype.val) := by
      simp only [Finset.mem_insert, Finset.mem_image, not_or, not_exists, not_and]
      exact ⟨hvw.ne, fun x _ hx => x.2 (by simp [S, hx])⟩
    have hw_not : w ∉ (H.neighborFinset ⟨u, huS⟩).image Subtype.val := by
      simp only [Finset.mem_image, not_exists, not_and]
      exact fun x _ hx => x.2 (by simp [S, hx])
    have hcard_eq : G.degree u = H.degree ⟨u, huS⟩ + 2 := by
      rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree, hnb_eq,
        Finset.card_insert_of_notMem hv_not, Finset.card_insert_of_notMem hw_not,
        Finset.card_image_of_injective _ Subtype.val_injective]
    omega
  have hdeg_le_cl : ∀ z : S, H.degree z ≤ G.degree z.1 := by
    intro z
    rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree,
      ← Finset.card_image_of_injective (H.neighborFinset z) Subtype.val_injective]
    refine Finset.card_le_card (fun x hx => ?_)
    rcases Finset.mem_image.mp hx with ⟨y, hy, rfl⟩
    exact (mem_neighborFinset G z.1 y.1).mpr ((mem_neighborFinset H z y).mp hy)
  -- 4. Exception check on `H`: `H.degree ⟨u, huS⟩ = 2` forces `IsK3 H` (`|V| = 5`, `¬IsBPException G`)!
  have hexc_G : IsBPException H →
      ∃ L : List (PathPiece G), IsPathListDecomp G L ∧ L.length ≤ Fintype.card V / 2 := by
    intro hH_exc
    have hcard_V5 : Fintype.card V = 5 := by
      rcases hH_exc with hK3 | hK5 | hK5me
      · have h3 := hK3.1; omega
      · exfalso
        have h4 : H.degree ⟨u, huS⟩ = 4 := by
          have hnb : H.neighborFinset ⟨u, huS⟩ = Finset.univ.erase ⟨u, huS⟩ := by
            ext z; simp only [mem_neighborFinset, Finset.mem_erase, Finset.mem_univ, and_true]
            exact ⟨fun h => h.ne.symm, fun h => hK5.2 _ _ h.symm⟩
          rw [← card_neighborFinset_eq_degree, hnb, Finset.card_erase_of_mem (Finset.mem_univ _),
            Finset.card_univ, hK5.1]
        omega
      · exfalso
        obtain ⟨h5, x, y, hxy, hadjH⟩ := hK5me
        -- In `K₅ - e`, every vertex has degree ≥ 3, contradicting `H.degree ⟨u, huS⟩ = 2`!
        have h3 : 3 ≤ H.degree ⟨u, huS⟩ := by
          have hsub : (Finset.univ.erase ⟨u, huS⟩) \ ({x, y} : Finset S) ⊆ H.neighborFinset ⟨u, huS⟩ := by
            intro z hz
            simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_univ, and_true,
              Finset.mem_insert, Finset.mem_singleton, not_or] at hz
            rw [mem_neighborFinset, hadjH]
            exact ⟨hz.1.symm, fun h => by
              rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨_, h2⟩
              · exact hz.2.2 h2
              · exact hz.2.1 h2⟩
          -- Either `⟨u, huS⟩ ∈ {x, y}` (`|{x,y} ∩ univ.erase u| = 1`) or not (`≤ 2`) — actually directly:
          by_cases hux : ⟨u, huS⟩ = x
          · have hsub' : (Finset.univ.erase ⟨u, huS⟩).erase y ⊆ H.neighborFinset ⟨u, huS⟩ := by
              intro z hz; simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hz
              rw [mem_neighborFinset, hadjH]
              exact ⟨hz.2.symm, fun h => by
                rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨h1, _⟩
                · exact hz.1 h2
                · exact hxy (hux.symm.trans h1)⟩
            have hc := Finset.card_le_card hsub'
            rw [card_neighborFinset_eq_degree, Finset.card_erase_of_mem,
              Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, h5] at hc
            · exact hc
            · rw [Finset.mem_erase]; exact ⟨hux ▸ hxy.symm, Finset.mem_univ _⟩
          · have hsub' : (Finset.univ.erase ⟨u, huS⟩).erase x ⊆ H.neighborFinset ⟨u, huS⟩ := by
              intro z hz; simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hz
              rw [mem_neighborFinset, hadjH]
              by_cases huy : ⟨u, huS⟩ = y
              · exact ⟨hz.2.symm, fun h => by
                  rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨_, h2⟩
                  · exact hux h1
                  · exact hz.1 h2⟩
              · exact ⟨hz.2.symm, fun h => by
                  rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
                  · exact hux h1
                  · exact huy h1⟩
            have hc := Finset.card_le_card hsub'
            rw [card_neighborFinset_eq_degree, Finset.card_erase_of_mem,
              Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, h5] at hc
            · exact hc
            · rw [Finset.mem_erase]; exact ⟨Ne.symm hux, Finset.mem_univ _⟩
        omega
    -- `G` has `|V| = 5` and `G.degree v = 2`, so `G` cannot be `K₃, K₅, K₅ - e` (`min deg ≥ 3` on `|V| = 5`)!
    have hnot_exc_G : ¬IsBPException G := by
      rintro (hK3 | hK5 | hK5me)
      · have := hK3.1; omega
      · have h4 : G.degree v = 4 := by
          have hnb : G.neighborFinset v = Finset.univ.erase v := by
            ext z; simp only [mem_neighborFinset, Finset.mem_erase, Finset.mem_univ, and_true]
            exact ⟨fun h => h.ne.symm, fun h => hK5.2 _ _ h.symm⟩
          rw [← card_neighborFinset_eq_degree, hnb, Finset.card_erase_of_mem (Finset.mem_univ _),
            Finset.card_univ, hK5.1]
        omega
      · obtain ⟨h5, x, y, hxy, hadjG⟩ := hK5me
        have h3 : 3 ≤ G.degree v := by
          by_cases hvx : v = x
          · have hsub' : (Finset.univ.erase v).erase y ⊆ G.neighborFinset v := by
              intro z hz; simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hz
              rw [mem_neighborFinset, hadjG]
              exact ⟨hz.2.symm, fun h => by
                rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨h1, _⟩
                · exact hz.1 h2
                · exact hxy (hvx.symm.trans h1)⟩
            have hc := Finset.card_le_card hsub'
            rw [card_neighborFinset_eq_degree, Finset.card_erase_of_mem,
              Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, h5] at hc
            · exact hc
            · rw [Finset.mem_erase]; exact ⟨hvx ▸ hxy.symm, Finset.mem_univ _⟩
          · have hsub' : (Finset.univ.erase v).erase x ⊆ G.neighborFinset v := by
              intro z hz; simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hz
              rw [mem_neighborFinset, hadjG]
              by_cases hvy : v = y
              · exact ⟨hz.2.symm, fun h => by
                  rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨_, h2⟩
                  · exact hvx h1
                  · exact hz.1 h2⟩
              · exact ⟨hz.2.symm, fun h => by
                  rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
                  · exact hvx h1
                  · exact hvy h1⟩
            have hc := Finset.card_le_card hsub'
            rw [card_neighborFinset_eq_degree, Finset.card_erase_of_mem,
              Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, h5] at hc
            · exact hc
            · rw [Finset.mem_erase]; exact ⟨Ne.symm hvx, Finset.mem_univ _⟩
        omega
    exact hasPathListDecomp_card_le_five_of_not_exc G hconn (by omega) hnot_exc_G
  -- 5. Lifting ANY path decomposition `L'` of `H` by absorbing triangle `{u, v, w}`!
  have hlift : ∀ L' : List (PathPiece H), IsPathListDecomp H L' →
      ∃ L : List (PathPiece G), IsPathListDecomp G L ∧ L.length = L'.length + 1 := by
    intro L' ⟨hpd', hu'⟩
    let emb : H →g G := ⟨Subtype.val, fun h => h⟩
    have hemb_inj : Function.Injective emb := Subtype.val_injective
    let L_G : List (PathPiece G) := L'.map (PathPiece.map emb hemb_inj)
    have hLG_pd : PairwiseEdgeDisj L_G := hpd'.map emb hemb_inj
    have hLG_len : L_G.length = L'.length := List.length_map _
    -- Find a neighbor of `⟨u, huS⟩` in `H` (`deg = 2 > 0`) → some `P ∈ L_G` touches `u`!
    have hu_pos : 0 < (H.neighborFinset ⟨u, huS⟩).card := by rw [card_neighborFinset_eq_degree, hdeg_u_cl]; omega
    obtain ⟨z₀, hz₀⟩ := Finset.card_pos.mp hu_pos
    have huz₀ : H.Adj ⟨u, huS⟩ z₀ := (mem_neighborFinset H _ _).mp hz₀
    have hmem_e : s(⟨u, huS⟩, z₀) ∈ edgeUnion L' := by rw [hu']; exact huz₀
    obtain ⟨P', hP'L, heP'⟩ := (mem_edgeUnion_iff' L' _).mp hmem_e
    let P : PathPiece G := PathPiece.map emb hemb_inj P'
    have hPL : P ∈ L_G := List.mem_map.mpr ⟨P', hP'L, rfl⟩
    have huP : u ∈ P.walk.support := by
      rw [PathPiece.map_support]
      exact List.mem_map.mpr ⟨⟨u, huS⟩, Walk.fst_mem_support_of_mem_edges P'.walk
        ((Walk.mem_edges_toSubgraph P'.walk).mp heP'), rfl⟩
    let T : G.Walk u u := Walk.cons huv (Walk.cons hvw (Walk.cons hwu Walk.nil))
    have hT_edges : T.toSubgraph.edgeSet = {s(u, v), s(v, w), s(w, u)} := by
      ext e; simp [T]; tauto
    have hLG_disj_T : Disjoint (edgeUnion L_G) T.toSubgraph.edgeSet := by
      rw [hT_edges, Set.disjoint_left]
      intro e heL heT
      obtain ⟨Q, hQL, heQ⟩ := (mem_edgeUnion_iff' L_G e).mp heL
      rcases List.mem_map.mp hQL with ⟨Q', _, rfl⟩
      simp only [PathPiece.map, Walk.mem_edges_toSubgraph, Walk.edges_map, List.mem_map] at heQ
      rcases heQ with ⟨e₀, _, rfl⟩
      induction e₀ using Sym2.ind with | _ a b =>
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Sym2.map_mk, emb] at heT
      rcases heT with h | h | h <;> rcases Sym2.eq_iff.mp h with ⟨l, r⟩ | ⟨l, r⟩
      · exact b.2 (Or.inl r)
      · exact a.2 (Or.inl l)
      · exact a.2 (Or.inl l)
      · exact a.2 (Or.inr l)
      · exact a.2 (Or.inr l)
      · exact b.2 (Or.inr r)
    have hPT_disj : Disjoint P.walk.toSubgraph.edgeSet T.toSubgraph.edgeSet :=
      Disjoint.mono_left (fun e he => (mem_edgeUnion_iff' L_G e).mpr ⟨P, hPL, he⟩) hLG_disj_T
    obtain ⟨_, P₁, P₂, h12, hcov_PT, _⟩ := triangle_absorb_any_path P huv hvw hwu hPT_disj (Or.inl huP)
    obtain ⟨L₁, L₂, hLG_eq⟩ := List.append_of_mem hPL
    have hM_pd : PairwiseEdgeDisj [P₁, P₂] := by
      rw [PairwiseEdgeDisj, List.pairwise_cons]
      exact ⟨fun Q hQ => by rw [List.mem_singleton.mp hQ]; exact h12, List.pairwise_singleton _ _⟩
    have hM_cov : edgeUnion [P₁, P₂] = P.walk.toSubgraph.edgeSet ∪ T.toSubgraph.edgeSet := by
      rw [← hcov_PT]; ext e; simp [edgeUnion]
    obtain ⟨hnew_pd, hnew_u, hnew_len⟩ :=
      replace_one_path_with_list L₁ L₂ [P₁, P₂] P T.toSubgraph.edgeSet
        (hLG_eq ▸ hLG_pd) (hLG_eq ▸ hLG_disj_T) hM_pd hM_cov
    rw [← hLG_eq] at hnew_u hnew_len
    have hfull_cov : edgeUnion (L₁ ++ [P₁, P₂] ++ L₂) = G.edgeSet := by
      rw [hnew_u, edgeUnion_map, hu', hT_edges]
      ext e; induction e using Sym2.ind with | _ a b =>
      simp only [Set.mem_union, Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff,
        SimpleGraph.mem_edgeSet]
      constructor
      · rintro (⟨e₀, he₀, heq⟩ | h | h | h)
        · induction e₀ using Sym2.ind with | _ x y =>
          change s(a, b) ∈ G.edgeSet; rw [← heq]; exact he₀
        · change s(a, b) ∈ G.edgeSet; rw [h]; exact huv
        · change s(a, b) ∈ G.edgeSet; rw [h]; exact hvw
        · change s(a, b) ∈ G.edgeSet; rw [h]; exact hwu
      · intro hab
        by_cases ha_vw : a = v ∨ a = w
        · rcases ha_vw with rfl | rfl
          · rcases hno_v b hab with rfl | rfl
            · exact Or.inr (Or.inl Sym2.eq_swap)
            · exact Or.inr (Or.inr (Or.inl rfl))
          · rcases hno_w b hab with rfl | rfl
            · exact Or.inr (Or.inr (Or.inr rfl))
            · exact Or.inr (Or.inr (Or.inl Sym2.eq_swap))
        · by_cases hb_vw : b = v ∨ b = w
          · rcases hb_vw with rfl | rfl
            · rcases hno_v a hab.symm with rfl | rfl
              · exact Or.inr (Or.inl rfl)
              · exact Or.inr (Or.inr (Or.inl Sym2.eq_swap))
            · rcases hno_w a hab.symm with rfl | rfl
              · exact Or.inr (Or.inr (Or.inr Sym2.eq_swap))
              · exact Or.inr (Or.inr (Or.inl rfl))
          · push Not at ha_vw hb_vw
            have haS : a ∈ S := by simp [S, ha_vw.1, ha_vw.2]
            have hbS : b ∈ S := by simp [S, hb_vw.1, hb_vw.2]
            exact Or.inl ⟨s(⟨a, haS⟩, ⟨b, hbS⟩), hab, rfl⟩
    refine ⟨L₁ ++ [P₁, P₂] ++ L₂, ⟨hnew_pd, hfull_cov⟩, ?_⟩
    simp only [List.length_cons, List.length_nil] at hnew_len
    omega
  refine ⟨hH_conn, hS_card, fun {instH} => ?_, hexc_G, hlift⟩
  exact ⟨by convert hdeg_u_cl, fun z => by convert hdeg_le_cl z⟩

/-! ## 5. `C5b` Lift (`{2, 4, 4}` Triangle Contraction) -/

/-- Contract the `{2, 4, 4}` triangle `{u, v, w}` (`deg v = 2`, `deg u = deg w = 4`) into vertex `v`
on the reduced vertex set `{u, w}ᶜ`. -/
def bpC5bGraph {V : Type*} (G : SimpleGraph V) (u v w : V) : SimpleGraph ({u, w}ᶜ : Set V) where
  Adj x y :=
    (x.1 ≠ v ∧ y.1 ≠ v ∧ G.Adj x.1 y.1) ∨
    (x.1 = v ∧ y.1 ≠ v ∧ (G.Adj u y.1 ∨ G.Adj w y.1)) ∨
    (y.1 = v ∧ x.1 ≠ v ∧ (G.Adj u x.1 ∨ G.Adj w x.1))
  symm := ⟨fun _ _ h => by
    rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · exact Or.inl ⟨h2, h1, h3.symm⟩
    · exact Or.inr (Or.inr ⟨h1, h2, h3⟩)
    · exact Or.inr (Or.inl ⟨h1, h2, h3⟩)⟩
  loopless := ⟨fun x h => by
    rcases h with ⟨_, _, h3⟩ | ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩
    · exact G.loopless.irrefl _ h3
    · exact h2 h1
    · exact h2 h1⟩

/-- Helper: clean `Sym2` inequality check without unused `simp` arguments. -/
private lemma sym2_ne' {α : Type*} {a b c d : α} (h1 : a ≠ c ∨ b ≠ d) (h2 : a ≠ d ∨ b ≠ c) :
    s(a, b) ≠ s(c, d) := by
  intro h
  rcases Sym2.eq_iff.mp h with ⟨l, r⟩ | ⟨l, r⟩
  · rcases h1 with h1 | h1; exact h1 l; exact h1 r
  · rcases h2 with h2 | h2; exact h2 l; exact h2 r

/-- Helper: `C5b` exception Shape 1 (`K₅` on `{t, x₁, x₂, y₁, y₂}`) → 3 explicit paths! -/
private lemma bp_C5b_exc_shape1 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {a₁ v a₂ x₁ x₂ y₁ y₂ : V}
    (ha1v : G.Adj a₁ v) (hva2 : G.Adj v a₂) (ha2a1 : G.Adj a₂ a₁)
    (ha1x1 : G.Adj a₁ x₁) (ha1x2 : G.Adj a₁ x₂) (ha2y1 : G.Adj a₂ y₁) (ha2y2 : G.Adj a₂ y₂)
    (hx1x2 : G.Adj x₁ x₂) (hx1y1 : G.Adj x₁ y₁) (hx1y2 : G.Adj x₁ y₂)
    (hx2y1 : G.Adj x₂ y₁) (hx2y2 : G.Adj x₂ y₂) (hy1y2 : G.Adj y₁ y₂)
    (hno_v : ∀ z, G.Adj v z → z = a₁ ∨ z = a₂)
    (ha1_nb : ∀ z, G.Adj a₁ z → z = v ∨ z = a₂ ∨ z = x₁ ∨ z = x₂)
    (ha2_nb : ∀ z, G.Adj a₂ z → z = a₁ ∨ z = v ∨ z = y₁ ∨ z = y₂)
    (h_a1v : a₁ ≠ v) (h_a1a2 : a₁ ≠ a₂) (h_a1x1 : a₁ ≠ x₁) (h_a1x2 : a₁ ≠ x₂) (h_a1y1 : a₁ ≠ y₁) (h_a1y2 : a₁ ≠ y₂)
    (h_va2 : v ≠ a₂) (h_vx1 : v ≠ x₁) (h_vx2 : v ≠ x₂) (h_vy1 : v ≠ y₁) (h_vy2 : v ≠ y₂)
    (h_a2x1 : a₂ ≠ x₁) (h_a2x2 : a₂ ≠ x₂) (h_a2y1 : a₂ ≠ y₁) (h_a2y2 : a₂ ≠ y₂)
    (h_x1x2 : x₁ ≠ x₂) (h_x1y1 : x₁ ≠ y₁) (h_x1y2 : x₁ ≠ y₂) (h_x2y1 : x₂ ≠ y₁) (h_x2y2 : x₂ ≠ y₂) (h_y1y2 : y₁ ≠ y₂)
    (hall : ∀ z : V, z = a₁ ∨ z = v ∨ z = a₂ ∨ z = x₁ ∨ z = x₂ ∨ z = y₁ ∨ z = y₂) :
    ∃ L : List (PathPiece G), IsPathListDecomp G L ∧ L.length ≤ 3 := by
  let P₁ : PathPiece G := ⟨x₁, y₂,
    Walk.cons hx1y1 (Walk.cons hx2y1.symm (Walk.cons ha1x2.symm (Walk.cons ha2a1.symm (Walk.cons ha2y2 Walk.nil)))),
    by rw [Walk.isPath_def]; simp [h_x1y1, h_x1x2, h_a1x1.symm, h_a2x1.symm, h_x1y2, h_x2y1.symm, h_a1y1.symm, h_a2y1.symm, h_y1y2, h_a1x2.symm, h_a2x2.symm, h_x2y2, h_a1a2, h_a1y2, h_a2y2], h_x1y2⟩
  let P₂ : PathPiece G := ⟨x₁, x₂,
    Walk.cons ha1x1.symm (Walk.cons ha1v (Walk.cons hva2 (Walk.cons ha2y1 (Walk.cons hy1y2 (Walk.cons hx2y2.symm Walk.nil))))),
    by rw [Walk.isPath_def]; simp [h_a1x1.symm, h_vx1.symm, h_a2x1.symm, h_x1y1, h_x1y2, h_x1x2, h_a1v, h_a1a2, h_a1y1, h_a1y2, h_a1x2, h_va2, h_vy1, h_vy2, h_vx2, h_a2y1, h_a2y2, h_a2x2, h_y1y2, h_x2y1.symm, h_x2y2.symm], h_x1x2⟩
  let P₃ : PathPiece G := ⟨y₂, x₂,
    Walk.cons hx1y2.symm (Walk.cons hx1x2 Walk.nil),
    by rw [Walk.isPath_def]; simp [h_x1y2.symm, h_x2y2.symm, h_x1x2], h_x2y2.symm⟩
  have hneq : ∀ {p q : V}, p = q → ¬(p ≠ q) := fun h hn => hn h
  have hdisj12 : Disjoint P₁.walk.toSubgraph.edgeSet P₂.walk.toSubgraph.edgeSet := by
    rw [Set.disjoint_left]; intro s h1 h2
    simp only [P₁, P₂, Walk.mem_edges_toSubgraph, Walk.edges_cons, Walk.edges_nil,
      List.mem_cons, List.not_mem_nil, or_false] at h1 h2
    rcases h1 with rfl | rfl | rfl | rfl | rfl <;> rcases h2 with h | h | h | h | h | h <;>
    rcases Sym2.eq_iff.mp h with ⟨l, r⟩ | ⟨l, r⟩ <;>
    first | exact h_a1v l | exact h_a1v r | exact h_a1v l.symm | exact h_a1v r.symm
          | exact h_a1a2 l | exact h_a1a2 r | exact h_a1a2 l.symm | exact h_a1a2 r.symm
          | exact h_a1x1 l | exact h_a1x1 r | exact h_a1x1 l.symm | exact h_a1x1 r.symm
          | exact h_a1x2 l | exact h_a1x2 r | exact h_a1x2 l.symm | exact h_a1x2 r.symm
          | exact h_a1y1 l | exact h_a1y1 r | exact h_a1y1 l.symm | exact h_a1y1 r.symm
          | exact h_a1y2 l | exact h_a1y2 r | exact h_a1y2 l.symm | exact h_a1y2 r.symm
          | exact h_va2 l | exact h_va2 r | exact h_va2 l.symm | exact h_va2 r.symm
          | exact h_vx1 l | exact h_vx1 r | exact h_vx1 l.symm | exact h_vx1 r.symm
          | exact h_vx2 l | exact h_vx2 r | exact h_vx2 l.symm | exact h_vx2 r.symm
          | exact h_vy1 l | exact h_vy1 r | exact h_vy1 l.symm | exact h_vy1 r.symm
          | exact h_vy2 l | exact h_vy2 r | exact h_vy2 l.symm | exact h_vy2 r.symm
          | exact h_a2x1 l | exact h_a2x1 r | exact h_a2x1 l.symm | exact h_a2x1 r.symm
          | exact h_a2x2 l | exact h_a2x2 r | exact h_a2x2 l.symm | exact h_a2x2 r.symm
          | exact h_a2y1 l | exact h_a2y1 r | exact h_a2y1 l.symm | exact h_a2y1 r.symm
          | exact h_a2y2 l | exact h_a2y2 r | exact h_a2y2 l.symm | exact h_a2y2 r.symm
          | exact h_x1x2 l | exact h_x1x2 r | exact h_x1x2 l.symm | exact h_x1x2 r.symm
          | exact h_x1y1 l | exact h_x1y1 r | exact h_x1y1 l.symm | exact h_x1y1 r.symm
          | exact h_x1y2 l | exact h_x1y2 r | exact h_x1y2 l.symm | exact h_x1y2 r.symm
          | exact h_x2y1 l | exact h_x2y1 r | exact h_x2y1 l.symm | exact h_x2y1 r.symm
          | exact h_x2y2 l | exact h_x2y2 r | exact h_x2y2 l.symm | exact h_x2y2 r.symm
          | exact h_y1y2 l | exact h_y1y2 r | exact h_y1y2 l.symm | exact h_y1y2 r.symm
  have hdisj13 : Disjoint P₁.walk.toSubgraph.edgeSet P₃.walk.toSubgraph.edgeSet := by
    rw [Set.disjoint_left]; intro s h1 h2
    simp only [P₁, P₃, Walk.mem_edges_toSubgraph, Walk.edges_cons, Walk.edges_nil,
      List.mem_cons, List.not_mem_nil, or_false] at h1 h2
    rcases h1 with rfl | rfl | rfl | rfl | rfl <;> rcases h2 with h | h <;>
    rcases Sym2.eq_iff.mp h with ⟨l, r⟩ | ⟨l, r⟩ <;>
    first | exact h_a1x1 l | exact h_a1x1 r | exact h_a1x1 l.symm | exact h_a1x1 r.symm
          | exact h_a1x2 l | exact h_a1x2 r | exact h_a1x2 l.symm | exact h_a1x2 r.symm
          | exact h_a1y2 l | exact h_a1y2 r | exact h_a1y2 l.symm | exact h_a1y2 r.symm
          | exact h_a2x1 l | exact h_a2x1 r | exact h_a2x1 l.symm | exact h_a2x1 r.symm
          | exact h_a2x2 l | exact h_a2x2 r | exact h_a2x2 l.symm | exact h_a2x2 r.symm
          | exact h_a2y2 l | exact h_a2y2 r | exact h_a2y2 l.symm | exact h_a2y2 r.symm
          | exact h_x1x2 l | exact h_x1x2 r | exact h_x1x2 l.symm | exact h_x1x2 r.symm
          | exact h_x1y1 l | exact h_x1y1 r | exact h_x1y1 l.symm | exact h_x1y1 r.symm
          | exact h_x1y2 l | exact h_x1y2 r | exact h_x1y2 l.symm | exact h_x1y2 r.symm
          | exact h_x2y1 l | exact h_x2y1 r | exact h_x2y1 l.symm | exact h_x2y1 r.symm
          | exact h_x2y2 l | exact h_x2y2 r | exact h_x2y2 l.symm | exact h_x2y2 r.symm
          | exact h_y1y2 l | exact h_y1y2 r
  have hdisj23 : Disjoint P₂.walk.toSubgraph.edgeSet P₃.walk.toSubgraph.edgeSet := by
    rw [Set.disjoint_left]; intro s h1 h2
    simp only [P₂, P₃, Walk.mem_edges_toSubgraph, Walk.edges_cons, Walk.edges_nil,
      List.mem_cons, List.not_mem_nil, or_false] at h1 h2
    rcases h1 with rfl | rfl | rfl | rfl | rfl | rfl <;> rcases h2 with h | h <;>
    rcases Sym2.eq_iff.mp h with ⟨l, r⟩ | ⟨l, r⟩ <;>
    first | exact h_a1x1 l | exact h_a1x1 r | exact h_a1x1 l.symm | exact h_a1x1 r.symm
          | exact h_a1x2 l | exact h_a1x2 r | exact h_a1x2 l.symm | exact h_a1x2 r.symm
          | exact h_a1y2 l | exact h_a1y2 r | exact h_a1y2 l.symm | exact h_a1y2 r.symm
          | exact h_vx1 l | exact h_vx1 r | exact h_vx1 l.symm | exact h_vx1 r.symm
          | exact h_vx2 l | exact h_vx2 r | exact h_vx2 l.symm | exact h_vx2 r.symm
          | exact h_vy2 l | exact h_vy2 r | exact h_vy2 l.symm | exact h_vy2 r.symm
          | exact h_a2x1 l | exact h_a2x1 r | exact h_a2x1 l.symm | exact h_a2x1 r.symm
          | exact h_a2x2 l | exact h_a2x2 r | exact h_a2x2 l.symm | exact h_a2x2 r.symm
          | exact h_a2y2 l | exact h_a2y2 r | exact h_a2y2 l.symm | exact h_a2y2 r.symm
          | exact h_x1x2 l | exact h_x1x2 r | exact h_x1x2 l.symm | exact h_x1x2 r.symm
          | exact h_x1y1 l | exact h_x1y1 r | exact h_x1y1 l.symm | exact h_x1y1 r.symm
          | exact h_x1y2 l | exact h_x1y2 r | exact h_x1y2 l.symm | exact h_x1y2 r.symm
  have hna1y1 : ¬G.Adj a₁ y₁ := fun h => by
    rcases ha1_nb _ h with e | e | e | e
    · exact h_vy1.symm e
    · exact h_a2y1.symm e
    · exact h_x1y1.symm e
    · exact h_x2y1.symm e
  have hna1y2 : ¬G.Adj a₁ y₂ := fun h => by
    rcases ha1_nb _ h with e | e | e | e
    · exact h_vy2.symm e
    · exact h_a2y2.symm e
    · exact h_x1y2.symm e
    · exact h_x2y2.symm e
  have hna2x1 : ¬G.Adj a₂ x₁ := fun h => by
    rcases ha2_nb _ h with e | e | e | e
    · exact h_a1x1.symm e
    · exact h_vx1.symm e
    · exact h_x1y1 e
    · exact h_x1y2 e
  have hna2x2 : ¬G.Adj a₂ x₂ := fun h => by
    rcases ha2_nb _ h with e | e | e | e
    · exact h_a1x2.symm e
    · exact h_vx2.symm e
    · exact h_x2y1 e
    · exact h_x2y2 e
  have hnvx1 : ¬G.Adj v x₁ := fun h => by rcases hno_v _ h with e | e; exact h_a1x1.symm e; exact h_a2x1.symm e
  have hnvx2 : ¬G.Adj v x₂ := fun h => by rcases hno_v _ h with e | e; exact h_a1x2.symm e; exact h_a2x2.symm e
  have hnvy1 : ¬G.Adj v y₁ := fun h => by rcases hno_v _ h with e | e; exact h_a1y1.symm e; exact h_a2y1.symm e
  have hnvy2 : ¬G.Adj v y₂ := fun h => by rcases hno_v _ h with e | e; exact h_a1y2.symm e; exact h_a2y2.symm e
  have hcov : edgeUnion [P₁, P₂, P₃] = G.edgeSet := by
    ext s; constructor
    · intro hs; simp only [edgeUnion, Set.mem_iUnion, exists_prop, List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with ⟨Q, rfl | rfl | rfl, hQ⟩
      · exact P₁.walk.toSubgraph.edgeSet_subset hQ
      · exact P₂.walk.toSubgraph.edgeSet_subset hQ
      · exact P₃.walk.toSubgraph.edgeSet_subset hQ
    · induction s using Sym2.ind with | _ p q =>
      intro hpq
      simp only [edgeUnion, Set.mem_iUnion, exists_prop, List.mem_cons, List.not_mem_nil, or_false]
      have hor : s(p, q) ∈ P₁.walk.toSubgraph.edgeSet ∨ s(p, q) ∈ P₂.walk.toSubgraph.edgeSet ∨
          s(p, q) ∈ P₃.walk.toSubgraph.edgeSet := by
        simp only [P₁, P₂, P₃, Walk.mem_edges_toSubgraph, Walk.edges_cons, Walk.edges_nil,
          List.mem_cons, List.not_mem_nil, or_false]
        rcases hall p with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        rcases hall q with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        all_goals
          first
          | exact absurd hpq (G.loopless.irrefl _)
          | exact absurd hpq hna1y1 | exact absurd hpq.symm hna1y1
          | exact absurd hpq hna1y2 | exact absurd hpq.symm hna1y2
          | exact absurd hpq hna2x1 | exact absurd hpq.symm hna2x1
          | exact absurd hpq hna2x2 | exact absurd hpq.symm hna2x2
          | exact absurd hpq hnvx1 | exact absurd hpq.symm hnvx1
          | exact absurd hpq hnvx2 | exact absurd hpq.symm hnvx2
          | exact absurd hpq hnvy1 | exact absurd hpq.symm hnvy1
          | exact absurd hpq hnvy2 | exact absurd hpq.symm hnvy2
          | (left; simp; done)
          | (right; left; simp; done)
          | (right; right; simp)
      rcases hor with h1 | h2 | h3
      · exact ⟨P₁, Or.inl rfl, h1⟩
      · exact ⟨P₂, Or.inr (Or.inl rfl), h2⟩
      · exact ⟨P₃, Or.inr (Or.inr rfl), h3⟩
  refine ⟨[P₁, P₂, P₃], ⟨?_, hcov⟩, by simp⟩
  rw [PairwiseEdgeDisj, List.pairwise_cons, List.pairwise_cons]
  refine ⟨?_, ?_, List.pairwise_singleton _ _⟩
  · intro Q hQ; simp only [List.mem_cons, List.not_mem_nil, or_false] at hQ
    rcases hQ with rfl | rfl; exact hdisj12; exact hdisj13
  · intro Q hQ; rw [List.mem_singleton.mp hQ]; exact hdisj23

/-- Helper: `C5b` exception Shape 2 (missing `s(y₁, y₂)`) → 3 explicit paths! -/
private lemma bp_C5b_exc_shape2 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {a₁ v a₂ x₁ x₂ y₁ y₂ : V}
    (ha1v : G.Adj a₁ v) (hva2 : G.Adj v a₂) (ha2a1 : G.Adj a₂ a₁)
    (ha1x1 : G.Adj a₁ x₁) (ha1x2 : G.Adj a₁ x₂) (ha2y1 : G.Adj a₂ y₁) (ha2y2 : G.Adj a₂ y₂)
    (hx1x2 : G.Adj x₁ x₂) (hx1y1 : G.Adj x₁ y₁) (hx1y2 : G.Adj x₁ y₂)
    (hx2y1 : G.Adj x₂ y₁) (hx2y2 : G.Adj x₂ y₂) (hny1y2 : ¬G.Adj y₁ y₂)
    (hno_v : ∀ z, G.Adj v z → z = a₁ ∨ z = a₂)
    (ha1_nb : ∀ z, G.Adj a₁ z → z = v ∨ z = a₂ ∨ z = x₁ ∨ z = x₂)
    (ha2_nb : ∀ z, G.Adj a₂ z → z = a₁ ∨ z = v ∨ z = y₁ ∨ z = y₂)
    (h_a1v : a₁ ≠ v) (h_a1a2 : a₁ ≠ a₂) (h_a1x1 : a₁ ≠ x₁) (h_a1x2 : a₁ ≠ x₂) (h_a1y1 : a₁ ≠ y₁) (h_a1y2 : a₁ ≠ y₂)
    (h_va2 : v ≠ a₂) (h_vx1 : v ≠ x₁) (h_vx2 : v ≠ x₂) (h_vy1 : v ≠ y₁) (h_vy2 : v ≠ y₂)
    (h_a2x1 : a₂ ≠ x₁) (h_a2x2 : a₂ ≠ x₂) (h_a2y1 : a₂ ≠ y₁) (h_a2y2 : a₂ ≠ y₂)
    (h_x1x2 : x₁ ≠ x₂) (h_x1y1 : x₁ ≠ y₁) (h_x1y2 : x₁ ≠ y₂) (h_x2y1 : x₂ ≠ y₁) (h_x2y2 : x₂ ≠ y₂) (h_y1y2 : y₁ ≠ y₂)
    (hall : ∀ z : V, z = a₁ ∨ z = v ∨ z = a₂ ∨ z = x₁ ∨ z = x₂ ∨ z = y₁ ∨ z = y₂) :
    ∃ L : List (PathPiece G), IsPathListDecomp G L ∧ L.length ≤ 3 := by
  let P₁ : PathPiece G := ⟨x₁, y₂,
    Walk.cons hx1y1 (Walk.cons hx2y1.symm (Walk.cons ha1x2.symm (Walk.cons ha2a1.symm (Walk.cons ha2y2 Walk.nil)))),
    by rw [Walk.isPath_def]; simp [h_x1y1, h_x1x2, h_a1x1.symm, h_a2x1.symm, h_x1y2, h_x2y1.symm, h_a1y1.symm, h_a2y1.symm, h_y1y2, h_a1x2.symm, h_a2x2.symm, h_x2y2, h_a1a2, h_a1y2, h_a2y2], h_x1y2⟩
  let P₂ : PathPiece G := ⟨x₂, y₁,
    Walk.cons hx1x2.symm (Walk.cons ha1x1.symm (Walk.cons ha1v (Walk.cons hva2 (Walk.cons ha2y1 Walk.nil)))),
    by rw [Walk.isPath_def]; simp [h_x1x2.symm, h_a1x2.symm, h_vx2.symm, h_a2x2.symm, h_x2y1, h_a1x1.symm, h_vx1.symm, h_a2x1.symm, h_x1y1, h_a1v, h_a1a2, h_a1y1, h_va2, h_vy1, h_a2y1], h_x2y1⟩
  let P₃ : PathPiece G := ⟨x₂, x₁,
    Walk.cons hx2y2 (Walk.cons hx1y2.symm Walk.nil),
    by rw [Walk.isPath_def]; simp [h_x2y2, h_x1x2.symm, h_x1y2.symm], h_x1x2.symm⟩
  have hdisj12 : Disjoint P₁.walk.toSubgraph.edgeSet P₂.walk.toSubgraph.edgeSet := by
    rw [Set.disjoint_left]; intro s h1 h2
    simp only [P₁, P₂, Walk.mem_edges_toSubgraph, Walk.edges_cons, Walk.edges_nil,
      List.mem_cons, List.not_mem_nil, or_false] at h1 h2
    rcases h1 with rfl | rfl | rfl | rfl | rfl <;> rcases h2 with h | h | h | h | h <;>
    rcases Sym2.eq_iff.mp h with ⟨l, r⟩ | ⟨l, r⟩ <;>
    first | exact h_a1v l | exact h_a1v r | exact h_a1v l.symm | exact h_a1v r.symm
          | exact h_a1a2 l | exact h_a1a2 r | exact h_a1a2 l.symm | exact h_a1a2 r.symm
          | exact h_a1x1 l | exact h_a1x1 r | exact h_a1x1 l.symm | exact h_a1x1 r.symm
          | exact h_a1x2 l | exact h_a1x2 r | exact h_a1x2 l.symm | exact h_a1x2 r.symm
          | exact h_a1y1 l | exact h_a1y1 r | exact h_a1y1 l.symm | exact h_a1y1 r.symm
          | exact h_a1y2 l | exact h_a1y2 r | exact h_a1y2 l.symm | exact h_a1y2 r.symm
          | exact h_va2 l | exact h_va2 r | exact h_va2 l.symm | exact h_va2 r.symm
          | exact h_vx1 l | exact h_vx1 r | exact h_vx1 l.symm | exact h_vx1 r.symm
          | exact h_vx2 l | exact h_vx2 r | exact h_vx2 l.symm | exact h_vx2 r.symm
          | exact h_vy1 l | exact h_vy1 r | exact h_vy1 l.symm | exact h_vy1 r.symm
          | exact h_vy2 l | exact h_vy2 r | exact h_vy2 l.symm | exact h_vy2 r.symm
          | exact h_a2x1 l | exact h_a2x1 r | exact h_a2x1 l.symm | exact h_a2x1 r.symm
          | exact h_a2x2 l | exact h_a2x2 r | exact h_a2x2 l.symm | exact h_a2x2 r.symm
          | exact h_a2y1 l | exact h_a2y1 r | exact h_a2y1 l.symm | exact h_a2y1 r.symm
          | exact h_a2y2 l | exact h_a2y2 r | exact h_a2y2 l.symm | exact h_a2y2 r.symm
          | exact h_x1x2 l | exact h_x1x2 r | exact h_x1x2 l.symm | exact h_x1x2 r.symm
          | exact h_x1y1 l | exact h_x1y1 r | exact h_x1y1 l.symm | exact h_x1y1 r.symm
          | exact h_x1y2 l | exact h_x1y2 r | exact h_x1y2 l.symm | exact h_x1y2 r.symm
          | exact h_x2y1 l | exact h_x2y1 r | exact h_x2y1 l.symm | exact h_x2y1 r.symm
          | exact h_x2y2 l | exact h_x2y2 r | exact h_x2y2 l.symm | exact h_x2y2 r.symm
          | exact h_y1y2 l | exact h_y1y2 r | exact h_y1y2 l.symm | exact h_y1y2 r.symm
  have hdisj13 : Disjoint P₁.walk.toSubgraph.edgeSet P₃.walk.toSubgraph.edgeSet := by
    rw [Set.disjoint_left]; intro s h1 h2
    simp only [P₁, P₃, Walk.mem_edges_toSubgraph, Walk.edges_cons, Walk.edges_nil,
      List.mem_cons, List.not_mem_nil, or_false] at h1 h2
    rcases h1 with rfl | rfl | rfl | rfl | rfl <;> rcases h2 with h | h <;>
    rcases Sym2.eq_iff.mp h with ⟨l, r⟩ | ⟨l, r⟩ <;>
    first | exact h_a1x1 l | exact h_a1x1 r | exact h_a1x1 l.symm | exact h_a1x1 r.symm
          | exact h_a1x2 l | exact h_a1x2 r | exact h_a1x2 l.symm | exact h_a1x2 r.symm
          | exact h_a1y2 l | exact h_a1y2 r | exact h_a1y2 l.symm | exact h_a1y2 r.symm
          | exact h_a2x1 l | exact h_a2x1 r | exact h_a2x1 l.symm | exact h_a2x1 r.symm
          | exact h_a2x2 l | exact h_a2x2 r | exact h_a2x2 l.symm | exact h_a2x2 r.symm
          | exact h_a2y2 l | exact h_a2y2 r | exact h_a2y2 l.symm | exact h_a2y2 r.symm
          | exact h_x1x2 l | exact h_x1x2 r | exact h_x1x2 l.symm | exact h_x1x2 r.symm
          | exact h_x1y1 l | exact h_x1y1 r | exact h_x1y1 l.symm | exact h_x1y1 r.symm
          | exact h_x1y2 l | exact h_x1y2 r | exact h_x1y2 l.symm | exact h_x1y2 r.symm
          | exact h_x2y1 l | exact h_x2y1 r | exact h_x2y1 l.symm | exact h_x2y1 r.symm
          | exact h_x2y2 l | exact h_x2y2 r | exact h_x2y2 l.symm | exact h_x2y2 r.symm
          | exact h_y1y2 l | exact h_y1y2 r
  have hdisj23 : Disjoint P₂.walk.toSubgraph.edgeSet P₃.walk.toSubgraph.edgeSet := by
    rw [Set.disjoint_left]; intro s h1 h2
    simp only [P₂, P₃, Walk.mem_edges_toSubgraph, Walk.edges_cons, Walk.edges_nil,
      List.mem_cons, List.not_mem_nil, or_false] at h1 h2
    rcases h1 with rfl | rfl | rfl | rfl | rfl <;> rcases h2 with h | h <;>
    rcases Sym2.eq_iff.mp h with ⟨l, r⟩ | ⟨l, r⟩ <;>
    first | exact h_a1x1 l | exact h_a1x1 r | exact h_a1x1 l.symm | exact h_a1x1 r.symm
          | exact h_a1x2 l | exact h_a1x2 r | exact h_a1x2 l.symm | exact h_a1x2 r.symm
          | exact h_a1y2 l | exact h_a1y2 r | exact h_a1y2 l.symm | exact h_a1y2 r.symm
          | exact h_vx1 l | exact h_vx1 r | exact h_vx1 l.symm | exact h_vx1 r.symm
          | exact h_vx2 l | exact h_vx2 r | exact h_vx2 l.symm | exact h_vx2 r.symm
          | exact h_vy2 l | exact h_vy2 r | exact h_vy2 l.symm | exact h_vy2 r.symm
          | exact h_a2x1 l | exact h_a2x1 r | exact h_a2x1 l.symm | exact h_a2x1 r.symm
          | exact h_a2x2 l | exact h_a2x2 r | exact h_a2x2 l.symm | exact h_a2x2 r.symm
          | exact h_a2y2 l | exact h_a2y2 r | exact h_a2y2 l.symm | exact h_a2y2 r.symm
          | exact h_x1x2 l | exact h_x1x2 r | exact h_x1x2 l.symm | exact h_x1x2 r.symm
          | exact h_x1y1 l | exact h_x1y1 r | exact h_x1y1 l.symm | exact h_x1y1 r.symm
          | exact h_x1y2 l | exact h_x1y2 r | exact h_x1y2 l.symm | exact h_x1y2 r.symm
          | exact h_x2y1 l | exact h_x2y1 r | exact h_x2y1 l.symm | exact h_x2y1 r.symm
          | exact h_x2y2 l
  have hna1y1 : ¬G.Adj a₁ y₁ := fun h => by
    rcases ha1_nb _ h with e | e | e | e
    · exact h_vy1.symm e
    · exact h_a2y1.symm e
    · exact h_x1y1.symm e
    · exact h_x2y1.symm e
  have hna1y2 : ¬G.Adj a₁ y₂ := fun h => by
    rcases ha1_nb _ h with e | e | e | e
    · exact h_vy2.symm e
    · exact h_a2y2.symm e
    · exact h_x1y2.symm e
    · exact h_x2y2.symm e
  have hna2x1 : ¬G.Adj a₂ x₁ := fun h => by
    rcases ha2_nb _ h with e | e | e | e
    · exact h_a1x1.symm e
    · exact h_vx1.symm e
    · exact h_x1y1 e
    · exact h_x1y2 e
  have hna2x2 : ¬G.Adj a₂ x₂ := fun h => by
    rcases ha2_nb _ h with e | e | e | e
    · exact h_a1x2.symm e
    · exact h_vx2.symm e
    · exact h_x2y1 e
    · exact h_x2y2 e
  have hnvx1 : ¬G.Adj v x₁ := fun h => by rcases hno_v _ h with e | e; exact h_a1x1.symm e; exact h_a2x1.symm e
  have hnvx2 : ¬G.Adj v x₂ := fun h => by rcases hno_v _ h with e | e; exact h_a1x2.symm e; exact h_a2x2.symm e
  have hnvy1 : ¬G.Adj v y₁ := fun h => by rcases hno_v _ h with e | e; exact h_a1y1.symm e; exact h_a2y1.symm e
  have hnvy2 : ¬G.Adj v y₂ := fun h => by rcases hno_v _ h with e | e; exact h_a1y2.symm e; exact h_a2y2.symm e
  have hcov : edgeUnion [P₁, P₂, P₃] = G.edgeSet := by
    ext s; constructor
    · intro hs; simp only [edgeUnion, Set.mem_iUnion, exists_prop, List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with ⟨Q, rfl | rfl | rfl, hQ⟩
      · exact P₁.walk.toSubgraph.edgeSet_subset hQ
      · exact P₂.walk.toSubgraph.edgeSet_subset hQ
      · exact P₃.walk.toSubgraph.edgeSet_subset hQ
    · induction s using Sym2.ind with | _ p q =>
      intro hpq
      simp only [edgeUnion, Set.mem_iUnion, exists_prop, List.mem_cons, List.not_mem_nil, or_false]
      have hor : s(p, q) ∈ P₁.walk.toSubgraph.edgeSet ∨ s(p, q) ∈ P₂.walk.toSubgraph.edgeSet ∨
          s(p, q) ∈ P₃.walk.toSubgraph.edgeSet := by
        simp only [P₁, P₂, P₃, Walk.mem_edges_toSubgraph, Walk.edges_cons, Walk.edges_nil,
          List.mem_cons, List.not_mem_nil, or_false]
        rcases hall p with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        rcases hall q with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        all_goals
          first
          | exact absurd hpq (G.loopless.irrefl _)
          | exact absurd hpq hny1y2 | exact absurd hpq.symm hny1y2
          | exact absurd hpq hna1y1 | exact absurd hpq.symm hna1y1
          | exact absurd hpq hna1y2 | exact absurd hpq.symm hna1y2
          | exact absurd hpq hna2x1 | exact absurd hpq.symm hna2x1
          | exact absurd hpq hna2x2 | exact absurd hpq.symm hna2x2
          | exact absurd hpq hnvx1 | exact absurd hpq.symm hnvx1
          | exact absurd hpq hnvx2 | exact absurd hpq.symm hnvx2
          | exact absurd hpq hnvy1 | exact absurd hpq.symm hnvy1
          | exact absurd hpq hnvy2 | exact absurd hpq.symm hnvy2
          | (left; simp; done)
          | (right; left; simp; done)
          | (right; right; simp)
      rcases hor with h1 | h2 | h3
      · exact ⟨P₁, Or.inl rfl, h1⟩
      · exact ⟨P₂, Or.inr (Or.inl rfl), h2⟩
      · exact ⟨P₃, Or.inr (Or.inr rfl), h3⟩
  refine ⟨[P₁, P₂, P₃], ⟨?_, hcov⟩, by simp⟩
  rw [PairwiseEdgeDisj, List.pairwise_cons, List.pairwise_cons]
  refine ⟨?_, ?_, List.pairwise_singleton _ _⟩
  · intro Q hQ; simp only [List.mem_cons, List.not_mem_nil, or_false] at hQ
    rcases hQ with rfl | rfl; exact hdisj12; exact hdisj13
  · intro Q hQ; rw [List.mem_singleton.mp hQ]; exact hdisj23

/-- Helper: `C5b` exception Shape 3 (missing `s(x₂, y₂)`) → 3 explicit paths! -/
private lemma bp_C5b_exc_shape3 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {a₁ v a₂ x₁ x₂ y₁ y₂ : V}
    (ha1v : G.Adj a₁ v) (hva2 : G.Adj v a₂) (ha2a1 : G.Adj a₂ a₁)
    (ha1x1 : G.Adj a₁ x₁) (ha1x2 : G.Adj a₁ x₂) (ha2y1 : G.Adj a₂ y₁) (ha2y2 : G.Adj a₂ y₂)
    (hx1x2 : G.Adj x₁ x₂) (hx1y1 : G.Adj x₁ y₁) (hx1y2 : G.Adj x₁ y₂)
    (hx2y1 : G.Adj x₂ y₁) (hnx2y2 : ¬G.Adj x₂ y₂) (hy1y2 : G.Adj y₁ y₂)
    (hno_v : ∀ z, G.Adj v z → z = a₁ ∨ z = a₂)
    (ha1_nb : ∀ z, G.Adj a₁ z → z = v ∨ z = a₂ ∨ z = x₁ ∨ z = x₂)
    (ha2_nb : ∀ z, G.Adj a₂ z → z = a₁ ∨ z = v ∨ z = y₁ ∨ z = y₂)
    (h_a1v : a₁ ≠ v) (h_a1a2 : a₁ ≠ a₂) (h_a1x1 : a₁ ≠ x₁) (h_a1x2 : a₁ ≠ x₂) (h_a1y1 : a₁ ≠ y₁) (h_a1y2 : a₁ ≠ y₂)
    (h_va2 : v ≠ a₂) (h_vx1 : v ≠ x₁) (h_vx2 : v ≠ x₂) (h_vy1 : v ≠ y₁) (h_vy2 : v ≠ y₂)
    (h_a2x1 : a₂ ≠ x₁) (h_a2x2 : a₂ ≠ x₂) (h_a2y1 : a₂ ≠ y₁) (h_a2y2 : a₂ ≠ y₂)
    (h_x1x2 : x₁ ≠ x₂) (h_x1y1 : x₁ ≠ y₁) (h_x1y2 : x₁ ≠ y₂) (h_x2y1 : x₂ ≠ y₁) (h_x2y2 : x₂ ≠ y₂) (h_y1y2 : y₁ ≠ y₂)
    (hall : ∀ z : V, z = a₁ ∨ z = v ∨ z = a₂ ∨ z = x₁ ∨ z = x₂ ∨ z = y₁ ∨ z = y₂) :
    ∃ L : List (PathPiece G), IsPathListDecomp G L ∧ L.length ≤ 3 := by
  let P₁ : PathPiece G := ⟨x₁, y₂,
    Walk.cons hx1y1 (Walk.cons hx2y1.symm (Walk.cons ha1x2.symm (Walk.cons ha2a1.symm (Walk.cons ha2y2 Walk.nil)))),
    by rw [Walk.isPath_def]; simp [h_x1y1, h_x1x2, h_a1x1.symm, h_a2x1.symm, h_x1y2, h_x2y1.symm, h_a1y1.symm, h_a2y1.symm, h_y1y2, h_a1x2.symm, h_a2x2.symm, h_x2y2, h_a1a2, h_a1y2, h_a2y2], h_x1y2⟩
  let P₂ : PathPiece G := ⟨x₁, y₁,
    Walk.cons ha1x1.symm (Walk.cons ha1v (Walk.cons hva2 (Walk.cons ha2y1 Walk.nil))),
    by rw [Walk.isPath_def]; simp [h_a1x1.symm, h_vx1.symm, h_a2x1.symm, h_x1y1, h_a1v, h_a1a2, h_a1y1, h_va2, h_vy1, h_a2y1], h_x1y1⟩
  let P₃ : PathPiece G := ⟨y₁, x₂,
    Walk.cons hy1y2 (Walk.cons hx1y2.symm (Walk.cons hx1x2 Walk.nil)),
    by rw [Walk.isPath_def]; simp [h_y1y2, h_x1y1.symm, h_x2y1.symm, h_x1y2.symm, h_x2y2.symm, h_x1x2], h_x2y1.symm⟩
  have hdisj12 : Disjoint P₁.walk.toSubgraph.edgeSet P₂.walk.toSubgraph.edgeSet := by
    rw [Set.disjoint_left]; intro s h1 h2
    simp only [P₁, P₂, Walk.mem_edges_toSubgraph, Walk.edges_cons, Walk.edges_nil,
      List.mem_cons, List.not_mem_nil, or_false] at h1 h2
    rcases h1 with rfl | rfl | rfl | rfl | rfl <;> rcases h2 with h | h | h | h <;>
    rcases Sym2.eq_iff.mp h with ⟨l, r⟩ | ⟨l, r⟩ <;>
    first | exact h_a1v l | exact h_a1v r | exact h_a1v l.symm | exact h_a1v r.symm
          | exact h_a1a2 l | exact h_a1a2 r | exact h_a1a2 l.symm | exact h_a1a2 r.symm
          | exact h_a1x1 l | exact h_a1x1 r | exact h_a1x1 l.symm | exact h_a1x1 r.symm
          | exact h_a1x2 l | exact h_a1x2 r | exact h_a1x2 l.symm | exact h_a1x2 r.symm
          | exact h_a1y1 l | exact h_a1y1 r | exact h_a1y1 l.symm | exact h_a1y1 r.symm
          | exact h_a1y2 l | exact h_a1y2 r | exact h_a1y2 l.symm | exact h_a1y2 r.symm
          | exact h_va2 l | exact h_va2 r | exact h_va2 l.symm | exact h_va2 r.symm
          | exact h_vx1 l | exact h_vx1 r | exact h_vx1 l.symm | exact h_vx1 r.symm
          | exact h_vx2 l | exact h_vx2 r | exact h_vx2 l.symm | exact h_vx2 r.symm
          | exact h_vy1 l | exact h_vy1 r | exact h_vy1 l.symm | exact h_vy1 r.symm
          | exact h_vy2 l | exact h_vy2 r | exact h_vy2 l.symm | exact h_vy2 r.symm
          | exact h_a2x1 l | exact h_a2x1 r | exact h_a2x1 l.symm | exact h_a2x1 r.symm
          | exact h_a2x2 l | exact h_a2x2 r | exact h_a2x2 l.symm | exact h_a2x2 r.symm
          | exact h_a2y1 l | exact h_a2y1 r | exact h_a2y1 l.symm | exact h_a2y1 r.symm
          | exact h_a2y2 l | exact h_a2y2 r | exact h_a2y2 l.symm | exact h_a2y2 r.symm
          | exact h_x1x2 l | exact h_x1x2 r | exact h_x1x2 l.symm | exact h_x1x2 r.symm
          | exact h_x1y1 l | exact h_x1y1 r | exact h_x1y1 l.symm | exact h_x1y1 r.symm
          | exact h_x1y2 l | exact h_x1y2 r | exact h_x1y2 l.symm | exact h_x1y2 r.symm
          | exact h_x2y1 l | exact h_x2y1 r | exact h_x2y1 l.symm | exact h_x2y1 r.symm
          | exact h_x2y2 l | exact h_x2y2 r | exact h_x2y2 l.symm | exact h_x2y2 r.symm
          | exact h_y1y2 l | exact h_y1y2 r | exact h_y1y2 l.symm | exact h_y1y2 r.symm
  have hdisj13 : Disjoint P₁.walk.toSubgraph.edgeSet P₃.walk.toSubgraph.edgeSet := by
    rw [Set.disjoint_left]; intro s h1 h2
    simp only [P₁, P₃, Walk.mem_edges_toSubgraph, Walk.edges_cons, Walk.edges_nil,
      List.mem_cons, List.not_mem_nil, or_false] at h1 h2
    rcases h1 with rfl | rfl | rfl | rfl | rfl <;> rcases h2 with h | h | h <;>
    rcases Sym2.eq_iff.mp h with ⟨l, r⟩ | ⟨l, r⟩ <;>
    first | exact h_a1x1 l | exact h_a1x1 r | exact h_a1x1 l.symm | exact h_a1x1 r.symm
          | exact h_a1x2 l | exact h_a1x2 r | exact h_a1x2 l.symm | exact h_a1x2 r.symm
          | exact h_a1y1 l | exact h_a1y1 r | exact h_a1y1 l.symm | exact h_a1y1 r.symm
          | exact h_a1y2 l | exact h_a1y2 r | exact h_a1y2 l.symm | exact h_a1y2 r.symm
          | exact h_a2x1 l | exact h_a2x1 r | exact h_a2x1 l.symm | exact h_a2x1 r.symm
          | exact h_a2x2 l | exact h_a2x2 r | exact h_a2x2 l.symm | exact h_a2x2 r.symm
          | exact h_a2y1 l | exact h_a2y1 r | exact h_a2y1 l.symm | exact h_a2y1 r.symm
          | exact h_a2y2 l | exact h_a2y2 r | exact h_a2y2 l.symm | exact h_a2y2 r.symm
          | exact h_x1x2 l | exact h_x1x2 r | exact h_x1x2 l.symm | exact h_x1x2 r.symm
          | exact h_x1y1 l | exact h_x1y1 r | exact h_x1y1 l.symm | exact h_x1y1 r.symm
          | exact h_x1y2 l | exact h_x1y2 r | exact h_x1y2 l.symm | exact h_x1y2 r.symm
          | exact h_x2y1 l | exact h_x2y1 r | exact h_x2y1 l.symm | exact h_x2y1 r.symm
          | exact h_x2y2 l | exact h_x2y2 r | exact h_x2y2 l.symm | exact h_x2y2 r.symm
          | exact h_y1y2 l | exact h_y1y2 r
  have hdisj23 : Disjoint P₂.walk.toSubgraph.edgeSet P₃.walk.toSubgraph.edgeSet := by
    rw [Set.disjoint_left]; intro s h1 h2
    simp only [P₂, P₃, Walk.mem_edges_toSubgraph, Walk.edges_cons, Walk.edges_nil,
      List.mem_cons, List.not_mem_nil, or_false] at h1 h2
    rcases h1 with rfl | rfl | rfl | rfl <;> rcases h2 with h | h | h <;>
    rcases Sym2.eq_iff.mp h with ⟨l, r⟩ | ⟨l, r⟩ <;>
    first | exact h_a1x1 l | exact h_a1x1 r | exact h_a1x1 l.symm | exact h_a1x1 r.symm
          | exact h_a1x2 l | exact h_a1x2 r | exact h_a1x2 l.symm | exact h_a1x2 r.symm
          | exact h_a1y1 l | exact h_a1y1 r | exact h_a1y1 l.symm | exact h_a1y1 r.symm
          | exact h_a1y2 l | exact h_a1y2 r | exact h_a1y2 l.symm | exact h_a1y2 r.symm
          | exact h_vx1 l | exact h_vx1 r | exact h_vx1 l.symm | exact h_vx1 r.symm
          | exact h_vx2 l | exact h_vx2 r | exact h_vx2 l.symm | exact h_vx2 r.symm
          | exact h_vy1 l | exact h_vy1 r | exact h_vy1 l.symm | exact h_vy1 r.symm
          | exact h_vy2 l | exact h_vy2 r | exact h_vy2 l.symm | exact h_vy2 r.symm
          | exact h_a2x1 l | exact h_a2x1 r | exact h_a2x1 l.symm | exact h_a2x1 r.symm
          | exact h_a2x2 l | exact h_a2x2 r | exact h_a2x2 l.symm | exact h_a2x2 r.symm
          | exact h_a2y1 l | exact h_a2y1 r | exact h_a2y1 l.symm | exact h_a2y1 r.symm
          | exact h_a2y2 l
  have hna1y1 : ¬G.Adj a₁ y₁ := fun h => by
    rcases ha1_nb _ h with e | e | e | e
    · exact h_vy1.symm e
    · exact h_a2y1.symm e
    · exact h_x1y1.symm e
    · exact h_x2y1.symm e
  have hna1y2 : ¬G.Adj a₁ y₂ := fun h => by
    rcases ha1_nb _ h with e | e | e | e
    · exact h_vy2.symm e
    · exact h_a2y2.symm e
    · exact h_x1y2.symm e
    · exact h_x2y2.symm e
  have hna2x1 : ¬G.Adj a₂ x₁ := fun h => by
    rcases ha2_nb _ h with e | e | e | e
    · exact h_a1x1.symm e
    · exact h_vx1.symm e
    · exact h_x1y1 e
    · exact h_x1y2 e
  have hna2x2 : ¬G.Adj a₂ x₂ := fun h => by
    rcases ha2_nb _ h with e | e | e | e
    · exact h_a1x2.symm e
    · exact h_vx2.symm e
    · exact h_x2y1 e
    · exact h_x2y2 e
  have hnvx1 : ¬G.Adj v x₁ := fun h => by rcases hno_v _ h with e | e; exact h_a1x1.symm e; exact h_a2x1.symm e
  have hnvx2 : ¬G.Adj v x₂ := fun h => by rcases hno_v _ h with e | e; exact h_a1x2.symm e; exact h_a2x2.symm e
  have hnvy1 : ¬G.Adj v y₁ := fun h => by rcases hno_v _ h with e | e; exact h_a1y1.symm e; exact h_a2y1.symm e
  have hnvy2 : ¬G.Adj v y₂ := fun h => by rcases hno_v _ h with e | e; exact h_a1y2.symm e; exact h_a2y2.symm e
  have hcov : edgeUnion [P₁, P₂, P₃] = G.edgeSet := by
    ext s; constructor
    · intro hs; simp only [edgeUnion, Set.mem_iUnion, exists_prop, List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with ⟨Q, rfl | rfl | rfl, hQ⟩
      · exact P₁.walk.toSubgraph.edgeSet_subset hQ
      · exact P₂.walk.toSubgraph.edgeSet_subset hQ
      · exact P₃.walk.toSubgraph.edgeSet_subset hQ
    · induction s using Sym2.ind with | _ p q =>
      intro hpq
      simp only [edgeUnion, Set.mem_iUnion, exists_prop, List.mem_cons, List.not_mem_nil, or_false]
      have hor : s(p, q) ∈ P₁.walk.toSubgraph.edgeSet ∨ s(p, q) ∈ P₂.walk.toSubgraph.edgeSet ∨
          s(p, q) ∈ P₃.walk.toSubgraph.edgeSet := by
        simp only [P₁, P₂, P₃, Walk.mem_edges_toSubgraph, Walk.edges_cons, Walk.edges_nil,
          List.mem_cons, List.not_mem_nil, or_false]
        rcases hall p with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        rcases hall q with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        all_goals
          first
          | exact absurd hpq (G.loopless.irrefl _)
          | exact absurd hpq hnx2y2 | exact absurd hpq.symm hnx2y2
          | exact absurd hpq hna1y1 | exact absurd hpq.symm hna1y1
          | exact absurd hpq hna1y2 | exact absurd hpq.symm hna1y2
          | exact absurd hpq hna2x1 | exact absurd hpq.symm hna2x1
          | exact absurd hpq hna2x2 | exact absurd hpq.symm hna2x2
          | exact absurd hpq hnvx1 | exact absurd hpq.symm hnvx1
          | exact absurd hpq hnvx2 | exact absurd hpq.symm hnvx2
          | exact absurd hpq hnvy1 | exact absurd hpq.symm hnvy1
          | exact absurd hpq hnvy2 | exact absurd hpq.symm hnvy2
          | (left; simp; done)
          | (right; left; simp; done)
          | (right; right; simp)
      rcases hor with h1 | h2 | h3
      · exact ⟨P₁, Or.inl rfl, h1⟩
      · exact ⟨P₂, Or.inr (Or.inl rfl), h2⟩
      · exact ⟨P₃, Or.inr (Or.inr rfl), h3⟩
  refine ⟨[P₁, P₂, P₃], ⟨?_, hcov⟩, by simp⟩
  rw [PairwiseEdgeDisj, List.pairwise_cons, List.pairwise_cons]
  refine ⟨?_, ?_, List.pairwise_singleton _ _⟩
  · intro Q hQ; simp only [List.mem_cons, List.not_mem_nil, or_false] at hQ
    rcases hQ with rfl | rfl; exact hdisj12; exact hdisj13
  · intro Q hQ; rw [List.mem_singleton.mp hQ]; exact hdisj23

/-- **Explicit 3-Path Lift for `C5b` Exception Case (`bpC5bGraph = K₅` or `K₅ - e`, `n = 7`!):**
Given `G` on 7 vertices `{u, v, w, b₁, b₂, c₁, c₂}` where `{u, v, w}` is a `{2, 4, 4}` triangle
with `N(u) = {v, w, b₁, b₂}`, `N(w) = {u, v, c₁, c₂}`, and `bpC5bGraph G u v w` is `K₅` or `K₅ - e`,
`G` decomposes into **3 = `⌊7/2⌋`** edge-disjoint simple paths! -/
theorem bp_C5b_exception_lift {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {u v w b₁ b₂ c₁ c₂ : V}
    (huv : G.Adj u v) (hvw : G.Adj v w) (hwu : G.Adj w u)
    (hv2 : G.degree v = 2)
    (hNu : G.neighborFinset u = {v, w, b₁, b₂})
    (hNw : G.neighborFinset w = {u, v, c₁, c₂})
    (hcard7 : Fintype.card V = 7)
    (hb12 : b₁ ≠ b₂) (hc12 : c₁ ≠ c₂)
    (hb1c1 : b₁ ≠ c₁) (hb1c2 : b₁ ≠ c₂) (hb2c1 : b₂ ≠ c₁) (hb2c2 : b₂ ≠ c₂)
    (hb1_out : b₁ ≠ u ∧ b₁ ≠ v ∧ b₁ ≠ w) (hb2_out : b₂ ≠ u ∧ b₂ ≠ v ∧ b₂ ≠ w)
    (hc1_out : c₁ ≠ u ∧ c₁ ≠ v ∧ c₁ ≠ w) (hc2_out : c₂ ≠ u ∧ c₂ ≠ v ∧ c₂ ≠ w)
    (hexc : IsBPException (bpC5bGraph G u v w)) :
    ∃ L : List (PathPiece G), IsPathListDecomp G L ∧ L.length ≤ 3 := by
  classical
  have hall7 : ∀ z : V, z = u ∨ z = v ∨ z = w ∨ z = b₁ ∨ z = b₂ ∨ z = c₁ ∨ z = c₂ := by
    have h7c : ({u, v, w, b₁, b₂, c₁, c₂} : Finset V).card = 7 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_insert_of_notMem, Finset.card_pair hc12]
      · simp [hb2c1, hb2c2]
      · simp [hb12, hb1c1, hb1c2]
      · simp [hb1_out.2.2.symm, hb2_out.2.2.symm, hc1_out.2.2.symm, hc2_out.2.2.symm]
      · simp [hvw.ne, hb1_out.2.1.symm, hb2_out.2.1.symm, hc1_out.2.1.symm, hc2_out.2.1.symm]
      · simp [huv.ne, hwu.ne.symm, hb1_out.1.symm, hb2_out.1.symm, hc1_out.1.symm, hc2_out.1.symm]
    have huniv : ({u, v, w, b₁, b₂, c₁, c₂} : Finset V) = Finset.univ :=
      Finset.eq_univ_of_card _ (by rw [h7c, hcard7])
    intro z
    have hz : z ∈ ({u, v, w, b₁, b₂, c₁, c₂} : Finset V) := huniv ▸ Finset.mem_univ z
    simpa only [Finset.mem_insert, Finset.mem_singleton] using hz
  have hS_card : Fintype.card ({u, w}ᶜ : Set V) = 5 := by
    have h1 : Fintype.card ({u, w}ᶜ : Set V) = (Finset.univ \ ({u, w} : Finset V)).card := by
      rw [Fintype.card_subtype]; congr 1; ext z; simp
    rw [h1, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Finset.card_pair hwu.ne.symm, hcard7]
  have hvS : v ∈ ({u, w}ᶜ : Set V) := by simp [huv.ne.symm, hvw.ne]
  have hno_v : ∀ z : V, G.Adj v z → z = u ∨ z = w := by
    have hv_nb : G.neighborFinset v = {u, w} := by
      symm; refine Finset.eq_of_subset_of_card_le ?_ (by rw [Finset.card_pair hwu.ne.symm, card_neighborFinset_eq_degree, hv2])
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rw [mem_neighborFinset]; rcases hz with rfl | rfl; exact huv.symm; exact hvw
    intro z hz
    have hm : z ∈ ({u, w} : Finset V) := hv_nb ▸ (mem_neighborFinset G v z).mpr hz
    simpa only [Finset.mem_insert, Finset.mem_singleton] using hm
  have hu_b1 : G.Adj u b₁ := (mem_neighborFinset G u b₁).mp (hNu ▸ by simp)
  have hu_b2 : G.Adj u b₂ := (mem_neighborFinset G u b₂).mp (hNu ▸ by simp)
  have hw_c1 : G.Adj w c₁ := (mem_neighborFinset G w c₁).mp (hNw ▸ by simp)
  have hw_c2 : G.Adj w c₂ := (mem_neighborFinset G w c₂).mp (hNw ▸ by simp)
  have hu_nadj : ∀ z : V, G.Adj u z → z = v ∨ z = w ∨ z = b₁ ∨ z = b₂ := fun z hz => by
    have hm : z ∈ ({v, w, b₁, b₂} : Finset V) := hNu ▸ (mem_neighborFinset G u z).mpr hz
    simpa only [Finset.mem_insert, Finset.mem_singleton] using hm
  have hw_nadj : ∀ z : V, G.Adj w z → z = u ∨ z = v ∨ z = c₁ ∨ z = c₂ := fun z hz => by
    have hm : z ∈ ({u, v, c₁, c₂} : Finset V) := hNw ▸ (mem_neighborFinset G w z).mpr hz
    simpa only [Finset.mem_insert, Finset.mem_singleton] using hm
  have hdeg_t4 : ∀ z : ({u, w}ᶜ : Set V), z.1 ≠ v → (bpC5bGraph G u v w).Adj ⟨v, hvS⟩ z := by
    intro ⟨z, hz⟩ hzv
    right; left; refine ⟨rfl, hzv, ?_⟩
    rcases hall7 z with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd (by simp) hz
    · exact absurd rfl hzv
    · exact absurd (by simp) hz
    · exact Or.inl hu_b1
    · exact Or.inl hu_b2
    · exact Or.inr hw_c1
    · exact Or.inr hw_c2
  have hmiss : ∃ m₁ m₂ : V, (∀ p q : V,
      (p = b₁ ∨ p = b₂ ∨ p = c₁ ∨ p = c₂) → (q = b₁ ∨ q = b₂ ∨ q = c₁ ∨ q = c₂) →
      (G.Adj p q ↔ p ≠ q ∧ s(p, q) ≠ s(m₁, m₂))) ∧
      ((m₁ = u ∧ m₂ = u) ∨ ((m₁ = b₁ ∨ m₁ = b₂ ∨ m₁ = c₁ ∨ m₁ = c₂) ∧
        (m₂ = b₁ ∨ m₂ = b₂ ∨ m₂ = c₁ ∨ m₂ = c₂) ∧ m₁ ≠ m₂)) := by
    rcases hexc with hK3 | hK5 | hK5me
    · exfalso; have := hK3.1; omega
    · refine ⟨u, u, fun p q hp hq => ?_, Or.inl ⟨rfl, rfl⟩⟩
      constructor
      · intro hpq
        refine ⟨hpq.ne, fun heq => ?_⟩
        rcases Sym2.eq_iff.mp heq with ⟨l, _⟩ | ⟨l, _⟩ <;>
        rcases hp with rfl | rfl | rfl | rfl <;> first | exact hb1_out.1 l | exact hb2_out.1 l | exact hc1_out.1 l | exact hc2_out.1 l
      · rintro ⟨hpq, _⟩
        have hpS : p ∈ ({u, w}ᶜ : Set V) := by rcases hp with rfl | rfl | rfl | rfl <;> simp [hb1_out, hb2_out, hc1_out, hc2_out]
        have hqS : q ∈ ({u, w}ᶜ : Set V) := by rcases hq with rfl | rfl | rfl | rfl <;> simp [hb1_out, hb2_out, hc1_out, hc2_out]
        have hadj := hK5.2 ⟨p, hpS⟩ ⟨q, hqS⟩ (fun h => hpq (congrArg Subtype.val h))
        rcases hadj with ⟨_, _, hG⟩ | ⟨hpv, _, _⟩ | ⟨hqv, _, _⟩
        · exact hG
        · rcases hp with rfl | rfl | rfl | rfl <;> first | exact absurd hpv hb1_out.2.1 | exact absurd hpv hb2_out.2.1 | exact absurd hpv hc1_out.2.1 | exact absurd hpv hc2_out.2.1
        · rcases hq with rfl | rfl | rfl | rfl <;> first | exact absurd hqv hb1_out.2.1 | exact absurd hqv hb2_out.2.1 | exact absurd hqv hc1_out.2.1 | exact absurd hqv hc2_out.2.1
    · obtain ⟨_, x, y, hxy, hadjB⟩ := hK5me
      have hx_nv : x.1 ≠ v := by
        intro hxv
        have hxv' : x = ⟨v, hvS⟩ := Subtype.ext hxv
        have hy_nv : y.1 ≠ v := fun h => hxy (hxv'.trans (Subtype.ext h).symm)
        have hadj_xy : (bpC5bGraph G u v w).Adj x y := hxv' ▸ hdeg_t4 y hy_nv
        exact ((hadjB x y).mp hadj_xy).2 rfl
      have hy_nv : y.1 ≠ v := by
        intro hyv
        have hyv' : y = ⟨v, hvS⟩ := Subtype.ext hyv
        have hadj_yx : (bpC5bGraph G u v w).Adj y x := hyv' ▸ hdeg_t4 x hx_nv
        exact ((hadjB y x).mp hadj_yx).2 Sym2.eq_swap
      have hx_in : x.1 = b₁ ∨ x.1 = b₂ ∨ x.1 = c₁ ∨ x.1 = c₂ := by
        rcases hall7 x.1 with h | h | h | h | h | h | h
        · exact absurd (by simp [h]) x.2
        · exact absurd h hx_nv
        · exact absurd (by simp [h]) x.2
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inr (Or.inr h))
      have hy_in : y.1 = b₁ ∨ y.1 = b₂ ∨ y.1 = c₁ ∨ y.1 = c₂ := by
        rcases hall7 y.1 with h | h | h | h | h | h | h
        · exact absurd (by simp [h]) y.2
        · exact absurd h hy_nv
        · exact absurd (by simp [h]) y.2
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inr (Or.inr h))
      refine ⟨x.1, y.1, fun p q hp hq => ?_, Or.inr ⟨hx_in, hy_in, fun h => hxy (Subtype.ext h)⟩⟩
      have hpS : p ∈ ({u, w}ᶜ : Set V) := by rcases hp with rfl | rfl | rfl | rfl <;> simp [hb1_out, hb2_out, hc1_out, hc2_out]
      have hqS : q ∈ ({u, w}ᶜ : Set V) := by rcases hq with rfl | rfl | rfl | rfl <;> simp [hb1_out, hb2_out, hc1_out, hc2_out]
      have hpv : p ≠ v := by rcases hp with rfl | rfl | rfl | rfl <;> simp [hb1_out, hb2_out, hc1_out, hc2_out]
      have hqv : q ≠ v := by rcases hq with rfl | rfl | rfl | rfl <;> simp [hb1_out, hb2_out, hc1_out, hc2_out]
      constructor
      · intro hpq
        have hB : (bpC5bGraph G u v w).Adj ⟨p, hpS⟩ ⟨q, hqS⟩ := Or.inl ⟨hpv, hqv, hpq⟩
        have hne := ((hadjB ⟨p, hpS⟩ ⟨q, hqS⟩).mp hB).2
        refine ⟨hpq.ne, fun h => hne ?_⟩
        rcases Sym2.eq_iff.mp h with ⟨l, r⟩ | ⟨l, r⟩
        · have hl : (⟨p, hpS⟩ : ({u, w}ᶜ : Set V)) = x := Subtype.ext l
          have hr : (⟨q, hqS⟩ : ({u, w}ᶜ : Set V)) = y := Subtype.ext r
          rw [hl, hr]
        · have hl : (⟨p, hpS⟩ : ({u, w}ᶜ : Set V)) = y := Subtype.ext l
          have hr : (⟨q, hqS⟩ : ({u, w}ᶜ : Set V)) = x := Subtype.ext r
          rw [hl, hr, Sym2.eq_swap]
      · rintro ⟨hpq, hnes⟩
        have hne' : s((⟨p, hpS⟩ : ({u, w}ᶜ : Set V)), ⟨q, hqS⟩) ≠ s(x, y) := fun h => hnes (by
          rcases Sym2.eq_iff.mp h with ⟨l, r⟩ | ⟨l, r⟩
          · have hl : p = x.1 := congrArg Subtype.val l
            have hr : q = y.1 := congrArg Subtype.val r
            rw [hl, hr]
          · have hl : p = y.1 := congrArg Subtype.val l
            have hr : q = x.1 := congrArg Subtype.val r
            rw [hl, hr, Sym2.eq_swap])
        have hB := (hadjB ⟨p, hpS⟩ ⟨q, hqS⟩).mpr ⟨fun h => hpq (congrArg Subtype.val h), hne'⟩
        rcases hB with ⟨_, _, hG⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩
        · exact hG
        · exact absurd h hpv
        · exact absurd h hqv
  obtain ⟨m₁, m₂, hG_out, hm_cases⟩ := hmiss
  have hb1m : b₁ = b₁ ∨ b₁ = b₂ ∨ b₁ = c₁ ∨ b₁ = c₂ := Or.inl rfl
  have hb2m : b₂ = b₁ ∨ b₂ = b₂ ∨ b₂ = c₁ ∨ b₂ = c₂ := Or.inr (Or.inl rfl)
  have hc1m : c₁ = b₁ ∨ c₁ = b₂ ∨ c₁ = c₁ ∨ c₁ = c₂ := Or.inr (Or.inr (Or.inl rfl))
  have hc2m : c₂ = b₁ ∨ c₂ = b₂ ∨ c₂ = c₁ ∨ c₂ = c₂ := Or.inr (Or.inr (Or.inr rfl))
  rcases hm_cases with ⟨hm1u, hm2u⟩ | ⟨hm1, hm2, hm12⟩
  · subst m₁; subst m₂
    exact bp_C5b_exc_shape1 G huv hvw hwu hu_b1 hu_b2 hw_c1 hw_c2
      ((hG_out b₁ b₂ hb1m hb2m).mpr ⟨hb12, sym2_ne' (Or.inl hb1_out.1) (Or.inl hb1_out.1)⟩)
      ((hG_out b₁ c₁ hb1m hc1m).mpr ⟨hb1c1, sym2_ne' (Or.inl hb1_out.1) (Or.inl hb1_out.1)⟩)
      ((hG_out b₁ c₂ hb1m hc2m).mpr ⟨hb1c2, sym2_ne' (Or.inl hb1_out.1) (Or.inl hb1_out.1)⟩)
      ((hG_out b₂ c₁ hb2m hc1m).mpr ⟨hb2c1, sym2_ne' (Or.inl hb2_out.1) (Or.inl hb2_out.1)⟩)
      ((hG_out b₂ c₂ hb2m hc2m).mpr ⟨hb2c2, sym2_ne' (Or.inl hb2_out.1) (Or.inl hb2_out.1)⟩)
      ((hG_out c₁ c₂ hc1m hc2m).mpr ⟨hc12, sym2_ne' (Or.inl hc1_out.1) (Or.inl hc1_out.1)⟩)
      hno_v hu_nadj hw_nadj
      huv.ne hwu.ne.symm hb1_out.1.symm hb2_out.1.symm hc1_out.1.symm hc2_out.1.symm
      hvw.ne hb1_out.2.1.symm hb2_out.2.1.symm hc1_out.2.1.symm hc2_out.2.1.symm
      hb1_out.2.2.symm hb2_out.2.2.symm hc1_out.2.2.symm hc2_out.2.2.symm
      hb12 hb1c1 hb1c2 hb2c1 hb2c2 hc12 hall7
  · have hmiss_b1b2 : s(m₁, m₂) = s(b₁, b₂) →
        ∃ L : List (PathPiece G), IsPathListDecomp G L ∧ L.length ≤ 3 := by
      intro heq
      have hG' : ∀ p q, (p = b₁ ∨ p = b₂ ∨ p = c₁ ∨ p = c₂) → (q = b₁ ∨ q = b₂ ∨ q = c₁ ∨ q = c₂) →
          (G.Adj p q ↔ p ≠ q ∧ s(p, q) ≠ s(b₁, b₂)) := fun p q hp hq => by rw [← heq]; exact hG_out p q hp hq
      exact bp_C5b_exc_shape2 G hvw.symm huv.symm hwu.symm hw_c1 hw_c2 hu_b1 hu_b2
        ((hG' c₁ c₂ hc1m hc2m).mpr ⟨hc12, sym2_ne' (Or.inl hb1c1.symm) (Or.inl hb2c1.symm)⟩)
        ((hG' c₁ b₁ hc1m hb1m).mpr ⟨hb1c1.symm, sym2_ne' (Or.inl hb1c1.symm) (Or.inl hb2c1.symm)⟩)
        ((hG' c₁ b₂ hc1m hb2m).mpr ⟨hb2c1.symm, sym2_ne' (Or.inl hb1c1.symm) (Or.inl hb2c1.symm)⟩)
        ((hG' c₂ b₁ hc2m hb1m).mpr ⟨hb1c2.symm, sym2_ne' (Or.inl hb1c2.symm) (Or.inl hb2c2.symm)⟩)
        ((hG' c₂ b₂ hc2m hb2m).mpr ⟨hb2c2.symm, sym2_ne' (Or.inl hb1c2.symm) (Or.inl hb2c2.symm)⟩)
        (fun h => ((hG' b₁ b₂ hb1m hb2m).mp h).2 rfl)
        (fun z hz => by rcases hno_v z hz with h | h; exact Or.inr h; exact Or.inl h)
        (fun z hz => by rcases hw_nadj z hz with h | h | h | h
                        · exact Or.inr (Or.inl h)
                        · exact Or.inl h
                        · exact Or.inr (Or.inr (Or.inl h))
                        · exact Or.inr (Or.inr (Or.inr h)))
        (fun z hz => by rcases hu_nadj z hz with h | h | h | h
                        · exact Or.inr (Or.inl h)
                        · exact Or.inl h
                        · exact Or.inr (Or.inr (Or.inl h))
                        · exact Or.inr (Or.inr (Or.inr h)))
        hvw.ne.symm hwu.ne hc1_out.2.2.symm hc2_out.2.2.symm hb1_out.2.2.symm hb2_out.2.2.symm
        huv.ne.symm hc1_out.2.1.symm hc2_out.2.1.symm hb1_out.2.1.symm hb2_out.2.1.symm
        hc1_out.1.symm hc2_out.1.symm hb1_out.1.symm hb2_out.1.symm
        hc12 hb1c1.symm hb2c1.symm hb1c2.symm hb2c2.symm hb12
        (fun z => by rcases hall7 z with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp)
    have hmiss_c1c2 : s(m₁, m₂) = s(c₁, c₂) →
        ∃ L : List (PathPiece G), IsPathListDecomp G L ∧ L.length ≤ 3 := by
      intro heq
      have hG' : ∀ p q, (p = b₁ ∨ p = b₂ ∨ p = c₁ ∨ p = c₂) → (q = b₁ ∨ q = b₂ ∨ q = c₁ ∨ q = c₂) →
          (G.Adj p q ↔ p ≠ q ∧ s(p, q) ≠ s(c₁, c₂)) := fun p q hp hq => by rw [← heq]; exact hG_out p q hp hq
      exact bp_C5b_exc_shape2 G huv hvw hwu hu_b1 hu_b2 hw_c1 hw_c2
        ((hG' b₁ b₂ hb1m hb2m).mpr ⟨hb12, sym2_ne' (Or.inl hb1c1) (Or.inl hb1c2)⟩)
        ((hG' b₁ c₁ hb1m hc1m).mpr ⟨hb1c1, sym2_ne' (Or.inl hb1c1) (Or.inl hb1c2)⟩)
        ((hG' b₁ c₂ hb1m hc2m).mpr ⟨hb1c2, sym2_ne' (Or.inl hb1c1) (Or.inl hb1c2)⟩)
        ((hG' b₂ c₁ hb2m hc1m).mpr ⟨hb2c1, sym2_ne' (Or.inl hb2c1) (Or.inl hb2c2)⟩)
        ((hG' b₂ c₂ hb2m hc2m).mpr ⟨hb2c2, sym2_ne' (Or.inl hb2c1) (Or.inl hb2c2)⟩)
        (fun h => ((hG' c₁ c₂ hc1m hc2m).mp h).2 rfl)
        hno_v hu_nadj hw_nadj
        huv.ne hwu.ne.symm hb1_out.1.symm hb2_out.1.symm hc1_out.1.symm hc2_out.1.symm
        hvw.ne hb1_out.2.1.symm hb2_out.2.1.symm hc1_out.2.1.symm hc2_out.2.1.symm
        hb1_out.2.2.symm hb2_out.2.2.symm hc1_out.2.2.symm hc2_out.2.2.symm
        hb12 hb1c1 hb1c2 hb2c1 hb2c2 hc12 hall7
    have hmiss_cross : ∀ {x₁ x₂ y₁ y₂ : V},
        ({x₁, x₂} : Finset V) = {b₁, b₂} → ({y₁, y₂} : Finset V) = {c₁, c₂} →
        s(m₁, m₂) = s(x₂, y₂) →
        ∃ L : List (PathPiece G), IsPathListDecomp G L ∧ L.length ≤ 3 := by
      intro x₁ x₂ y₁ y₂ hbx hcy heq
      -- Simply check the 4 cross pairs via `rcases` below!
      have hx1b : x₁ = b₁ ∨ x₁ = b₂ := by
        have hm : x₁ ∈ ({b₁, b₂} : Finset V) := hbx ▸ by simp
        simpa only [Finset.mem_insert, Finset.mem_singleton] using hm
      have hx2b : x₂ = b₁ ∨ x₂ = b₂ := by
        have hm : x₂ ∈ ({b₁, b₂} : Finset V) := hbx ▸ by simp
        simpa only [Finset.mem_insert, Finset.mem_singleton] using hm
      have hy1c : y₁ = c₁ ∨ y₁ = c₂ := by
        have hm : y₁ ∈ ({c₁, c₂} : Finset V) := hcy ▸ by simp
        simpa only [Finset.mem_insert, Finset.mem_singleton] using hm
      have hy2c : y₂ = c₁ ∨ y₂ = c₂ := by
        have hm : y₂ ∈ ({c₁, c₂} : Finset V) := hcy ▸ by simp
        simpa only [Finset.mem_insert, Finset.mem_singleton] using hm
      have hx12 : x₁ ≠ x₂ := by
        intro h; subst h
        have hc := congrArg Finset.card hbx
        rw [Finset.pair_eq_singleton, Finset.card_singleton, Finset.card_pair hb12] at hc; omega
      have hy12 : y₁ ≠ y₂ := by
        intro h; subst h
        have hc := congrArg Finset.card hcy
        rw [Finset.pair_eq_singleton, Finset.card_singleton, Finset.card_pair hc12] at hc; omega
      have hx1_in : x₁ = b₁ ∨ x₁ = b₂ ∨ x₁ = c₁ ∨ x₁ = c₂ := by rcases hx1b with h | h <;> simp [h]
      have hx2_in : x₂ = b₁ ∨ x₂ = b₂ ∨ x₂ = c₁ ∨ x₂ = c₂ := by rcases hx2b with h | h <;> simp [h]
      have hy1_in : y₁ = b₁ ∨ y₁ = b₂ ∨ y₁ = c₁ ∨ y₁ = c₂ := by rcases hy1c with h | h <;> simp [h]
      have hy2_in : y₂ = b₁ ∨ y₂ = b₂ ∨ y₂ = c₁ ∨ y₂ = c₂ := by rcases hy2c with h | h <;> simp [h]
      have hG' : ∀ p q, (p = b₁ ∨ p = b₂ ∨ p = c₁ ∨ p = c₂) → (q = b₁ ∨ q = b₂ ∨ q = c₁ ∨ q = c₂) →
          (G.Adj p q ↔ p ≠ q ∧ s(p, q) ≠ s(x₂, y₂)) := fun p q hp hq => by rw [← heq]; exact hG_out p q hp hq
      have hx1_out : x₁ ≠ u ∧ x₁ ≠ v ∧ x₁ ≠ w := by rcases hx1b with rfl | rfl; exact hb1_out; exact hb2_out
      have hx2_out : x₂ ≠ u ∧ x₂ ≠ v ∧ x₂ ≠ w := by rcases hx2b with rfl | rfl; exact hb1_out; exact hb2_out
      have hy1_out : y₁ ≠ u ∧ y₁ ≠ v ∧ y₁ ≠ w := by rcases hy1c with rfl | rfl; exact hc1_out; exact hc2_out
      have hy2_out : y₂ ≠ u ∧ y₂ ≠ v ∧ y₂ ≠ w := by rcases hy2c with rfl | rfl; exact hc1_out; exact hc2_out
      have hx1y1 : x₁ ≠ y₁ := by rcases hx1b with rfl | rfl <;> rcases hy1c with rfl | rfl <;> assumption
      have hx1y2 : x₁ ≠ y₂ := by rcases hx1b with rfl | rfl <;> rcases hy2c with rfl | rfl <;> assumption
      have hx2y1 : x₂ ≠ y₁ := by rcases hx2b with rfl | rfl <;> rcases hy1c with rfl | rfl <;> assumption
      have hx2y2 : x₂ ≠ y₂ := by rcases hx2b with rfl | rfl <;> rcases hy2c with rfl | rfl <;> assumption
      have hux1 : G.Adj u x₁ := by rcases hx1b with rfl | rfl; exact hu_b1; exact hu_b2
      have hux2 : G.Adj u x₂ := by rcases hx2b with rfl | rfl; exact hu_b1; exact hu_b2
      have hwy1 : G.Adj w y₁ := by rcases hy1c with rfl | rfl; exact hw_c1; exact hw_c2
      have hwy2 : G.Adj w y₂ := by rcases hy2c with rfl | rfl; exact hw_c1; exact hw_c2
      have hu_nadj' : ∀ z, G.Adj u z → z = v ∨ z = w ∨ z = x₁ ∨ z = x₂ := by
        intro z hz
        rcases hu_nadj z hz with hz' | hz' | hz' | hz'
        · exact Or.inl hz'
        · exact Or.inr (Or.inl hz')
        · have hm : z ∈ ({x₁, x₂} : Finset V) := by rw [hbx, hz']; simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with h | h; exact Or.inr (Or.inr (Or.inl h)); exact Or.inr (Or.inr (Or.inr h))
        · have hm : z ∈ ({x₁, x₂} : Finset V) := by rw [hbx, hz']; simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with h | h; exact Or.inr (Or.inr (Or.inl h)); exact Or.inr (Or.inr (Or.inr h))
      have hw_nadj' : ∀ z, G.Adj w z → z = u ∨ z = v ∨ z = y₁ ∨ z = y₂ := by
        intro z hz
        rcases hw_nadj z hz with hz' | hz' | hz' | hz'
        · exact Or.inl hz'
        · exact Or.inr (Or.inl hz')
        · have hm : z ∈ ({y₁, y₂} : Finset V) := by rw [hcy, hz']; simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with h | h; exact Or.inr (Or.inr (Or.inl h)); exact Or.inr (Or.inr (Or.inr h))
        · have hm : z ∈ ({y₁, y₂} : Finset V) := by rw [hcy, hz']; simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with h | h; exact Or.inr (Or.inr (Or.inl h)); exact Or.inr (Or.inr (Or.inr h))
      have hall' : ∀ z : V, z = u ∨ z = v ∨ z = w ∨ z = x₁ ∨ z = x₂ ∨ z = y₁ ∨ z = y₂ := by
        intro z
        rcases hall7 z with hz | hz | hz | hz | hz | hz | hz
        · exact Or.inl hz
        · exact Or.inr (Or.inl hz)
        · exact Or.inr (Or.inr (Or.inl hz))
        · have hm : z ∈ ({x₁, x₂} : Finset V) := by rw [hbx, hz]; simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with h | h
          · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
        · have hm : z ∈ ({x₁, x₂} : Finset V) := by rw [hbx, hz]; simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with h | h
          · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
        · have hm : z ∈ ({y₁, y₂} : Finset V) := by rw [hcy, hz]; simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with h | h
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))
        · have hm : z ∈ ({y₁, y₂} : Finset V) := by rw [hcy, hz]; simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with h | h
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))
      exact bp_C5b_exc_shape3 G huv hvw hwu hux1 hux2 hwy1 hwy2
        ((hG' _ _ hx1_in hx2_in).mpr ⟨hx12, sym2_ne' (Or.inl hx12) (Or.inl hx1y2)⟩)
        ((hG' _ _ hx1_in hy1_in).mpr ⟨hx1y1, sym2_ne' (Or.inl hx12) (Or.inl hx1y2)⟩)
        ((hG' _ _ hx1_in hy2_in).mpr ⟨hx1y2, sym2_ne' (Or.inl hx12) (Or.inr hx2y2.symm)⟩)
        ((hG' _ _ hx2_in hy1_in).mpr ⟨hx2y1, sym2_ne' (Or.inr hy12) (Or.inl hx2y2)⟩)
        (fun h => ((hG' _ _ hx2_in hy2_in).mp h).2 rfl)
        ((hG' _ _ hy1_in hy2_in).mpr ⟨hy12, sym2_ne' (Or.inl hx2y1.symm) (Or.inl hy12)⟩)
        hno_v hu_nadj' hw_nadj'
        huv.ne hwu.ne.symm hx1_out.1.symm hx2_out.1.symm hy1_out.1.symm hy2_out.1.symm
        hvw.ne hx1_out.2.1.symm hx2_out.2.1.symm hy1_out.2.1.symm hy2_out.2.1.symm
        hx1_out.2.2.symm hx2_out.2.2.symm hy1_out.2.2.symm hy2_out.2.2.symm
        hx12 hx1y1 hx1y2 hx2y1 hx2y2 hy12 hall'
    rcases hm1 with rfl | rfl | rfl | rfl <;> rcases hm2 with rfl | rfl | rfl | rfl
    · exact absurd rfl hm12
    · exact hmiss_b1b2 rfl
    · exact hmiss_cross (Finset.pair_comm _ _) (Finset.pair_comm _ _) rfl
    · exact hmiss_cross (Finset.pair_comm _ _) rfl rfl
    · exact hmiss_b1b2 Sym2.eq_swap
    · exact absurd rfl hm12
    · exact hmiss_cross rfl (Finset.pair_comm _ _) rfl
    · exact hmiss_cross rfl rfl rfl
    · exact hmiss_cross (Finset.pair_comm _ _) (Finset.pair_comm _ _) Sym2.eq_swap
    · exact hmiss_cross rfl (Finset.pair_comm _ _) Sym2.eq_swap
    · exact absurd rfl hm12
    · exact hmiss_c1c2 rfl
    · exact hmiss_cross (Finset.pair_comm _ _) rfl Sym2.eq_swap
    · exact hmiss_cross rfl rfl Sym2.eq_swap
    · exact hmiss_c1c2 Sym2.eq_swap
    · exact absurd rfl hm12



/-! ## Additional Path-Surgery Helpers -/

lemma sym2_ne'' {α : Type*} {a b c d : α} (h1 : a ≠ c ∨ b ≠ d) (h2 : a ≠ d ∨ b ≠ c) :
    s(a, b) ≠ s(c, d) := by
  intro h
  rcases Sym2.eq_iff.mp h with ⟨l, r⟩ | ⟨l, r⟩
  · rcases h1 with h1 | h1; exact h1 l; exact h1 r
  · rcases h2 with h2 | h2; exact h2 l; exact h2 r

lemma walk_not_mem_tail_of_nodup {V : Type*} {G : SimpleGraph V} {a b : V}
    (w : G.Walk a b) (hnd : w.support.Nodup) : a ∉ w.support.tail := by
  cases w with
  | nil => simp
  | cons _ _ =>
    rw [Walk.support_cons, List.nodup_cons] at hnd
    exact hnd.1

lemma walk_mem_tail_of_ne_start {V : Type*} {G : SimpleGraph V} {a b z : V}
    (w : G.Walk a b) (hz : z ∈ w.support) (hne : z ≠ a) : z ∈ w.support.tail := by
  cases w with
  | nil => simp at hz; exact absurd hz hne
  | cons _ _ =>
    rw [Walk.support_cons, List.mem_cons] at hz
    exact hz.resolve_left hne

lemma mem_edgeUnion_iff'' {V : Type*} {G : SimpleGraph V}
    (L : List (PathPiece G)) (e : Sym2 V) :
    e ∈ edgeUnion L ↔ ∃ P ∈ L, e ∈ P.walk.toSubgraph.edgeSet := by
  simp [edgeUnion]

/-- Helper: orient a `PathPiece` so a chosen endpoint `x` becomes `.fst`. -/
lemma orient_fst {V : Type*} {G : SimpleGraph V}
    (P : PathPiece G) {x : V} (hx : x = P.fst ∨ x = P.snd) :
    ∃ Q : PathPiece G,
      Q.fst = x ∧
      Q.walk.toSubgraph.edgeSet = P.walk.toSubgraph.edgeSet ∧
      (∀ z : V, z ∈ Q.walk.support ↔ z ∈ P.walk.support) := by
  rcases hx with rfl | rfl
  · exact ⟨P, rfl, rfl, fun _ => Iff.rfl⟩
  · refine ⟨P.reverse, rfl, ?_, fun z => by simp [PathPiece.reverse]⟩
    ext e; simp [PathPiece.reverse]

/-- Helper: merge two edge-disjoint simple paths meeting ONLY at their shared `.fst` endpoint! -/
lemma merge_fst {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (P Q : PathPiece G) {x : V}
    (hP : P.fst = x) (hQ : Q.fst = x)
    (hmeet : ∀ z : V, z ∈ P.walk.support → z ∈ Q.walk.support → z = x) :
    ∃ R : PathPiece G,
      R.walk.toSubgraph.edgeSet = P.walk.toSubgraph.edgeSet ∪ Q.walk.toSubgraph.edgeSet ∧
      R.fst = P.snd ∧ R.snd = Q.snd ∧
      (∀ z : V, z ∈ R.walk.support ↔ z ∈ P.walk.support ∨ z ∈ Q.walk.support) := by
  rcases P with ⟨p1, p2, wp, hwp, hnep⟩
  rcases Q with ⟨q1, q2, wq, hwq, hneq⟩
  dsimp only at hP hQ hmeet ⊢
  subst p1; subst q1
  let w : G.Walk p2 q2 := wp.reverse.append wq
  have hw_path : w.IsPath := by
    rw [Walk.isPath_def, Walk.support_append]
    have hnd1 : wp.reverse.support.Nodup := by
      rw [Walk.support_reverse]; exact List.nodup_reverse.mpr hwp.support_nodup
    have hnd2 : wq.support.tail.Nodup := hwq.support_nodup.tail
    rw [List.nodup_append]
    refine ⟨hnd1, hnd2, fun a ha b hb hab => ?_⟩
    subst hab
    rw [Walk.support_reverse, List.mem_reverse] at ha
    have haQ : a ∈ wq.support := List.mem_of_mem_tail hb
    have hax : a = x := hmeet a ha haQ
    subst hax
    have hndQ := hwq.support_nodup
    cases hQw : wq with
    | nil => exact absurd rfl hneq
    | cons _ _ =>
      rw [hQw, Walk.support_cons, List.nodup_cons] at hndQ
      rw [hQw, Walk.support_cons, List.tail_cons] at hb
      exact hndQ.1 hb
  have hne : p2 ≠ q2 := by
    intro h
    have h1 := hmeet p2 (Walk.end_mem_support wp) (h ▸ Walk.end_mem_support wq)
    exact hnep h1.symm
  refine ⟨⟨p2, q2, w, hw_path, hne⟩, ?_, rfl, rfl, ?_⟩
  · ext e
    simp only [w, Set.mem_union, Walk.mem_edges_toSubgraph, Walk.edges_append, Walk.edges_reverse,
      List.mem_append, List.mem_reverse]
  · intro z
    simp only [w, Walk.support_append, Walk.support_reverse, List.mem_append, List.mem_reverse]
    constructor
    · rintro (hz1 | hz2)
      · exact Or.inl hz1
      · exact Or.inr (List.mem_of_mem_tail hz2)
    · rintro (hz1 | hz2)
      · exact Or.inl hz1
      · by_cases hzx : z = x
        · subst hzx; exact Or.inl (Walk.start_mem_support wp)
        · right
          cases hQw : wq with
          | nil => rw [hQw] at hz2; simp at hz2; exact absurd hz2 hzx
          | cons _ _ =>
            rw [hQw, Walk.support_cons, List.mem_cons] at hz2
            rw [Walk.support_cons, List.tail_cons]
            exact hz2.resolve_left hzx

/-- Helper: split a simple path `P` at an internal vertex `x ∈ P.walk.support` (`x ≠ P.fst, x ≠ P.snd`). -/
lemma split_internal {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (P : PathPiece G) {x : V} (hx : x ∈ P.walk.support) (hx1 : x ≠ P.fst) (hx2 : x ≠ P.snd) :
    ∃ (P₁ P₂ : PathPiece G),
      P₁.fst = x ∧ P₂.fst = x ∧
      Disjoint P₁.walk.toSubgraph.edgeSet P₂.walk.toSubgraph.edgeSet ∧
      P₁.walk.toSubgraph.edgeSet ∪ P₂.walk.toSubgraph.edgeSet = P.walk.toSubgraph.edgeSet ∧
      (∀ z : V, z ∈ P₁.walk.support → z ∈ P₂.walk.support → z = x) ∧
      (∀ z : V, z ∈ P₁.walk.support ∨ z ∈ P₂.walk.support ↔ z ∈ P.walk.support) := by
  let pL : G.Walk P.fst x := P.walk.takeUntil x hx
  let pR : G.Walk x P.snd := P.walk.dropUntil x hx
  have hspec : pL.append pR = P.walk := Walk.take_spec P.walk hx
  have hpL_path : pL.IsPath := (hspec.symm ▸ P.isPath).of_append_left
  have hpR_path : pR.IsPath := (hspec.symm ▸ P.isPath).of_append_right
  let P₁ : PathPiece G := ⟨x, P.fst, pL.reverse, hpL_path.reverse, hx1⟩
  let P₂ : PathPiece G := ⟨x, P.snd, pR, hpR_path, hx2⟩
  have hnd : (pL.support ++ pR.support.tail).Nodup := by
    rw [← Walk.support_append, hspec]; exact P.isPath.support_nodup
  have hmeet : ∀ z : V, z ∈ P₁.walk.support → z ∈ P₂.walk.support → z = x := by
    intro z hz1 hz2
    simp only [P₁, Walk.support_reverse, List.mem_reverse] at hz1
    simp only [P₂] at hz2
    by_contra hzx
    have hz2' : z ∈ pR.support.tail := by
      cases hpRw : pR with
      | nil => exact absurd rfl hx2
      | cons _ _ =>
        rw [hpRw, Walk.support_cons, List.mem_cons] at hz2
        rw [Walk.support_cons, List.tail_cons]
        exact hz2.resolve_left hzx
    exact List.disjoint_of_nodup_append hnd hz1 hz2'
  have hdisj : Disjoint P₁.walk.toSubgraph.edgeSet P₂.walk.toSubgraph.edgeSet := by
    rw [Set.disjoint_left]; intro e h1 h2
    have hnd_e : (pL.edges ++ pR.edges).Nodup := by
      rw [← Walk.edges_append, hspec]; exact P.isPath.isTrail.edges_nodup
    simp only [P₁, P₂, Walk.mem_edges_toSubgraph, Walk.edges_reverse, List.mem_reverse] at h1 h2
    exact List.disjoint_of_nodup_append hnd_e h1 h2
  have hcov : P₁.walk.toSubgraph.edgeSet ∪ P₂.walk.toSubgraph.edgeSet = P.walk.toSubgraph.edgeSet := by
    ext e
    rw [← hspec]
    simp only [P₁, P₂, Set.mem_union, Walk.mem_edges_toSubgraph, Walk.edges_append,
      Walk.edges_reverse, List.mem_append, List.mem_reverse]
  have hsupp : ∀ z : V, z ∈ P₁.walk.support ∨ z ∈ P₂.walk.support ↔ z ∈ P.walk.support := by
    intro z
    rw [← hspec]
    simp only [P₁, P₂, Walk.support_append, Walk.support_reverse, List.mem_reverse, List.mem_append]
    constructor
    · rintro (hz1 | hz2)
      · exact Or.inl hz1
      · by_cases hzx : z = x
        · subst hzx; exact Or.inl (Walk.end_mem_support pL)
        · right
          cases hpRw : pR with
          | nil => exact absurd rfl hx2
          | cons _ _ =>
            rw [Walk.support_cons, List.tail_cons]
            rw [hpRw, Walk.support_cons, List.mem_cons] at hz2
            exact hz2.resolve_left hzx
    · rintro (hz1 | hz2)
      · exact Or.inl hz1
      · exact Or.inr (List.mem_of_mem_tail hz2)
  exact ⟨P₁, P₂, rfl, rfl, hdisj, hcov, hmeet, hsupp⟩

lemma pairwiseEdgeDisj_forall {V : Type*} {G : SimpleGraph V} {L : List (PathPiece G)}
    (hL : PairwiseEdgeDisj L) :
    ∀ P ∈ L, ∀ Q ∈ L, P ≠ Q → Disjoint P.walk.toSubgraph.edgeSet Q.walk.toSubgraph.edgeSet := by
  induction L with
  | nil => intro _ h; exact absurd h List.not_mem_nil
  | cons A l ih =>
    rw [PairwiseEdgeDisj, List.pairwise_cons] at hL
    intro P hP Q hQ hPQ
    rcases List.mem_cons.mp hP with rfl | hPl <;> rcases List.mem_cons.mp hQ with rfl | hQl
    · exact absurd rfl hPQ
    · exact hL.1 Q hQl
    · exact (hL.1 P hPl).symm
    · exact ih hL.2 P hPl Q hQl hPQ

/-- Helper: replace ANY filtered sublist `L.filter p` of `L` by a list `M` of pairwise edge-disjoint
paths covering `edgeUnion (L.filter p) ∪ E` (with `E` disjoint from `edgeUnion L`)! -/
lemma replace_filter_with_list {V : Type*} {G : SimpleGraph V}
    (L M : List (PathPiece G)) (p : PathPiece G → Bool) (E : Set (Sym2 V))
    (hL : PairwiseEdgeDisj L)
    (hE_disj : Disjoint (edgeUnion L) E)
    (hM_pd : PairwiseEdgeDisj M)
    (hM_cov : edgeUnion M = edgeUnion (L.filter p) ∪ E) :
    let L_keep := L.filter (fun P => !p P)
    PairwiseEdgeDisj (L_keep ++ M) ∧
    edgeUnion (L_keep ++ M) = edgeUnion L ∪ E ∧
    (L_keep ++ M).length + (L.filter p).length = L.length + M.length := by
  intro L_keep
  have hkeep_pd : PairwiseEdgeDisj L_keep := hL.filter _
  have hkeep_disj_mod : Disjoint (edgeUnion L_keep) (edgeUnion (L.filter p)) := by
    rw [Set.disjoint_left]; intro e h1 h2
    obtain ⟨P, hP, heP⟩ := (mem_edgeUnion_iff'' L_keep e).mp h1
    obtain ⟨Q, hQ, heQ⟩ := (mem_edgeUnion_iff'' (L.filter p) e).mp h2
    have hPL : P ∈ L := (List.mem_filter.mp hP).1
    have hQL : Q ∈ L := (List.mem_filter.mp hQ).1
    have hPQ : P ≠ Q := by
      intro h; subst h
      have h1' := (List.mem_filter.mp hP).2
      have h2' := (List.mem_filter.mp hQ).2
      simp [h2'] at h1'
    exact Set.disjoint_left.mp (pairwiseEdgeDisj_forall hL P hPL Q hQL hPQ) heP heQ
  have hkeep_disj_E : Disjoint (edgeUnion L_keep) E := by
    refine Disjoint.mono_left (fun e he => ?_) hE_disj
    obtain ⟨P, hP, heP⟩ := (mem_edgeUnion_iff'' L_keep e).mp he
    exact (mem_edgeUnion_iff'' L e).mpr ⟨P, (List.mem_filter.mp hP).1, heP⟩
  have hpd : PairwiseEdgeDisj (L_keep ++ M) := by
    rw [PairwiseEdgeDisj, List.pairwise_append]
    refine ⟨hkeep_pd, hM_pd, fun P hP R hR => ?_⟩
    rw [Set.disjoint_left]; intro e heP heR
    have he1 : e ∈ edgeUnion L_keep := (mem_edgeUnion_iff'' L_keep e).mpr ⟨P, hP, heP⟩
    have he2 : e ∈ edgeUnion M := (mem_edgeUnion_iff'' M e).mpr ⟨R, hR, heR⟩
    rw [hM_cov] at he2
    rcases he2 with hmod | hE
    · exact Set.disjoint_left.mp hkeep_disj_mod he1 hmod
    · exact Set.disjoint_left.mp hkeep_disj_E he1 hE
  have hu : edgeUnion (L_keep ++ M) = edgeUnion L ∪ E := by
    ext e
    simp only [Set.mem_union, mem_edgeUnion_iff'', List.mem_append]
    constructor
    · rintro ⟨Q, hQk | hQM, heQ⟩
      · exact Or.inl ⟨Q, (List.mem_filter.mp hQk).1, heQ⟩
      · have h2 : e ∈ edgeUnion M := (mem_edgeUnion_iff'' M e).mpr ⟨Q, hQM, heQ⟩
        rw [hM_cov] at h2
        rcases h2 with hmod | hE
        · obtain ⟨R, hR, heR⟩ := (mem_edgeUnion_iff'' (L.filter p) e).mp hmod
          exact Or.inl ⟨R, (List.mem_filter.mp hR).1, heR⟩
        · exact Or.inr hE
    · rintro (⟨Q, hQL, heQ⟩ | hE)
      · cases hpQ : p Q
        · exact ⟨Q, Or.inl (List.mem_filter.mpr ⟨hQL, by simp [hpQ]⟩), heQ⟩
        · have hmod : e ∈ edgeUnion (L.filter p) :=
            (mem_edgeUnion_iff'' _ e).mpr ⟨Q, List.mem_filter.mpr ⟨hQL, hpQ⟩, heQ⟩
          have hM : e ∈ edgeUnion M := by rw [hM_cov]; exact Or.inl hmod
          obtain ⟨R, hRM, heR⟩ := (mem_edgeUnion_iff'' M e).mp hM
          exact ⟨R, Or.inr hRM, heR⟩
      · have hM : e ∈ edgeUnion M := by rw [hM_cov]; exact Or.inr hE
        obtain ⟨R, hRM, heR⟩ := (mem_edgeUnion_iff'' M e).mp hM
        exact ⟨R, Or.inr hRM, heR⟩
  have hlen : (L_keep ++ M).length + (L.filter p).length = L.length + M.length := by
    have hpart : ∀ l : List (PathPiece G), (l.filter (fun P => !p P)).length + (l.filter p).length = l.length := by
      intro l; induction l with
      | nil => simp
      | cons a l ih =>
        cases hpa : p a
        · simp [List.filter, hpa]; omega
        · simp [List.filter, hpa]; omega
    rw [List.length_append]
    have := hpart L
    dsimp only [L_keep]; omega
  exact ⟨hpd, hu, hlen⟩

/-- Direct recursive lift of a walk `w : H.Walk a b` into `G.Walk a.1 b.1` whenever every edge
of `w` is an edge of `G`! -/
def liftWalkToG {V : Type*} {S : Set V} {G : SimpleGraph V} {H : SimpleGraph S} :
    ∀ {a b : S} (w : H.Walk a b),
      (∀ e ∈ w.edges, e.map Subtype.val ∈ G.edgeSet) → G.Walk a.1 b.1
  | _, _, Walk.nil, _ => Walk.nil
  | a, _, @Walk.cons _ _ _ c _ _ w', hall =>
    have hac : G.Adj a.1 c.1 := by
      have h1 := hall s(a, c) (by simp)
      simpa only [Sym2.map_mk, SimpleGraph.mem_edgeSet] using h1
    Walk.cons hac (liftWalkToG w' (fun e he => hall e (by simp [he])))

lemma liftWalkToG_support {V : Type*} {S : Set V} {G : SimpleGraph V} {H : SimpleGraph S} :
    ∀ {a b : S} (w : H.Walk a b) (hall : ∀ e ∈ w.edges, e.map Subtype.val ∈ G.edgeSet),
      (liftWalkToG w hall).support = w.support.map Subtype.val
  | _, _, Walk.nil, _ => rfl
  | _, _, Walk.cons _ w', hall => by
    simp only [liftWalkToG, Walk.support_cons, List.map_cons, liftWalkToG_support w']

lemma liftWalkToG_edges {V : Type*} {S : Set V} {G : SimpleGraph V} {H : SimpleGraph S} :
    ∀ {a b : S} (w : H.Walk a b) (hall : ∀ e ∈ w.edges, e.map Subtype.val ∈ G.edgeSet),
      (liftWalkToG w hall).edges = w.edges.map (Sym2.map Subtype.val)
  | _, _, Walk.nil, _ => rfl
  | _, _, Walk.cons _ w', hall => by
    simp only [liftWalkToG, Walk.edges_cons, List.map_cons, Sym2.map_mk, liftWalkToG_edges w']

/-- Lift a `PathPiece H` into `PathPiece G` whenever all its edges are edges of `G`! -/
def liftPathToG {V : Type*} {S : Set V} {G : SimpleGraph V} {H : SimpleGraph S}
    (P : PathPiece H) (hall : ∀ e ∈ P.walk.edges, e.map Subtype.val ∈ G.edgeSet) : PathPiece G where
  fst := P.fst.1
  snd := P.snd.1
  walk := liftWalkToG P.walk hall
  isPath := by
    rw [Walk.isPath_def, liftWalkToG_support]
    exact P.isPath.support_nodup.map Subtype.val_injective
  ne_ends := fun h => P.ne_ends (Subtype.ext h)

lemma liftPathToG_edgeSet {V : Type*} {S : Set V} {G : SimpleGraph V} {H : SimpleGraph S}
    (P : PathPiece H) (hall : ∀ e ∈ P.walk.edges, e.map Subtype.val ∈ G.edgeSet) :
    (liftPathToG P hall).walk.toSubgraph.edgeSet = (Sym2.map Subtype.val) '' P.walk.toSubgraph.edgeSet := by
  ext e
  simp only [liftPathToG, Walk.mem_edges_toSubgraph, liftWalkToG_edges, List.mem_map, Set.mem_image]

lemma liftPathToG_support {V : Type*} {S : Set V} {G : SimpleGraph V} {H : SimpleGraph S}
    (P : PathPiece H) (hall : ∀ e ∈ P.walk.edges, e.map Subtype.val ∈ G.edgeSet) :
    (liftPathToG P hall).walk.support = P.walk.support.map Subtype.val :=
  liftWalkToG_support P.walk hall

/-- Helper: given a path `P : PathPiece H` containing edge `s(x, y)` (`x ≠ y`), decompose `P` around
`s(x, y)` into two (possibly empty) walks `wL : H.Walk a x` and `wR : H.Walk y b` such that
`P.walk` (or `P.reverse.walk`) equals `wL.append (Walk.cons hxy wR)`! -/
lemma split_path_at_edge {V : Type*} [DecidableEq V] {H : SimpleGraph V}
    (P : PathPiece H) {x y : V} (he : s(x, y) ∈ P.walk.edges) :
    ∃ (a b : V) (hxy : H.Adj x y) (wL : H.Walk a x) (wR : H.Walk y b),
      (wL.append (Walk.cons hxy wR)).IsPath ∧
      (wL.append (Walk.cons hxy wR)).toSubgraph.edgeSet = P.walk.toSubgraph.edgeSet ∧
      (∀ z : V, z ∈ (wL.append (Walk.cons hxy wR)).support ↔ z ∈ P.walk.support) ∧
      (a = P.fst ∧ b = P.snd ∨ a = P.snd ∧ b = P.fst) := by
  have hx : x ∈ P.walk.support := Walk.fst_mem_support_of_mem_edges P.walk he
  have hy : y ∈ P.walk.support := Walk.snd_mem_support_of_mem_edges P.walk he
  -- Either `y ∈ (P.walk.dropUntil x hx).support` (`x` comes before `y`) or `x ∈ (P.walk.dropUntil y hy).support`!
  have hrec : ∀ {u v : V} (w : H.Walk u v), w.IsPath → s(x, y) ∈ w.edges →
      (∃ (hxy : H.Adj x y) (wL : H.Walk u x) (wR : H.Walk y v),
        w = wL.append (Walk.cons hxy wR)) ∨
      (∃ (hyx : H.Adj y x) (wL : H.Walk u y) (wR : H.Walk x v),
        w = wL.append (Walk.cons hyx wR)) := by
    intro u v w hw hmem
    induction w with
    | nil => simp at hmem
    | @cons a c d hac w' ih =>
      simp only [Walk.edges_cons, List.mem_cons] at hmem
      rcases hmem with heq | hmem'
      · rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inl ⟨hac, Walk.nil, w', rfl⟩
        · exact Or.inr ⟨hac, Walk.nil, w', rfl⟩
      · rcases ih hw.of_cons hmem' with ⟨hxy, wL, wR, hw'⟩ | ⟨hyx, wL, wR, hw'⟩
        · exact Or.inl ⟨hxy, Walk.cons hac wL, wR, by rw [hw']; rfl⟩
        · exact Or.inr ⟨hyx, Walk.cons hac wL, wR, by rw [hw']; rfl⟩
  rcases hrec P.walk P.isPath he with ⟨hxy, wL, wR, heq⟩ | ⟨hyx, wL, wR, heq⟩
  · refine ⟨P.fst, P.snd, hxy, wL, wR, heq ▸ P.isPath, by rw [← heq], fun _ => by rw [← heq], Or.inl ⟨rfl, rfl⟩⟩
  · -- Reverse! `(wL ++ (y-x) :: wR).reverse = wR.reverse ++ (x-y) :: wL.reverse`!
    have hrev : P.walk.reverse = wR.reverse.append (Walk.cons hyx.symm wL.reverse) := by
      rw [heq, Walk.reverse_append, Walk.reverse_cons, ← Walk.append_assoc]; rfl
    refine ⟨P.snd, P.fst, hyx.symm, wR.reverse, wL.reverse, hrev ▸ P.isPath.reverse, ?_, ?_, Or.inr ⟨rfl, rfl⟩⟩
    · rw [← hrev]; ext e; simp
    · intro z; rw [← hrev]; simp

/-- **Virtual-Edge Subdivision Lemma (`subdivide_virtual_edge`):**
Given `S : Set V`, `H : SimpleGraph S`, a virtual edge `s(x, y)` in `H` (`x ≠ y`) such that every
OTHER edge of `H` is an edge of `G`, and a simple path `B : G.Walk x.1 y.1` whose INTERNAL vertices
all lie outside `S`:
replacing `s(x, y)` in ANY `P : PathPiece H` (with `s(x, y) ∈ P.walk.edges`) by `B` produces a
valid `PathPiece G` whose edge set is
`((Sym2.map Subtype.val) '' P.walk.toSubgraph.edgeSet \ {s(x.1, y.1)}) ∪ B.toSubgraph.edgeSet`! -/
lemma subdivide_virtual_edge {V : Type*} [DecidableEq V] {S : Set V}
    {G : SimpleGraph V} {H : SimpleGraph S}
    {x y : S} (hxy_ne : x ≠ y)
    (hother : ∀ {a b : S}, H.Adj a b → s(a, b) ≠ s(x, y) → G.Adj a.1 b.1)
    (B : G.Walk x.1 y.1) (hB_path : B.IsPath)
    (hB_int : ∀ z ∈ B.support, z ∈ S → z = x.1 ∨ z = y.1)
    (P : PathPiece H) (he_xy : s(x, y) ∈ P.walk.edges) :
    ∃ R : PathPiece G,
      R.walk.toSubgraph.edgeSet =
        (((Sym2.map Subtype.val) '' P.walk.toSubgraph.edgeSet) \ {s(x.1, y.1)}) ∪ B.toSubgraph.edgeSet ∧
      (∀ z : V, z ∈ R.walk.support ↔ (∃ u ∈ P.walk.support, u.1 = z) ∨ z ∈ B.support) := by
  obtain ⟨a, b, hxyH, wL, wR, hpath_eq, hedge_eq, hsupp_eq, hab⟩ := split_path_at_edge P he_xy
  have hnd_e : (wL.edges ++ s(x, y) :: wR.edges).Nodup := by
    have h1 := hpath_eq.isTrail.edges_nodup
    rwa [Walk.edges_append, Walk.edges_cons] at h1
  have hno_L : s(x, y) ∉ wL.edges := by
    intro h
    have hdisj := List.disjoint_of_nodup_append hnd_e h
    exact hdisj (List.mem_cons_self ..)
  have hno_R : s(x, y) ∉ wR.edges := by
    have h2 := (List.nodup_append.mp hnd_e).2.1
    exact (List.nodup_cons.mp h2).1
  have hall_L : ∀ e ∈ wL.edges, e.map Subtype.val ∈ G.edgeSet := by
    intro e he
    induction e using Sym2.ind with | _ p q =>
    have hpqH : H.Adj p q := Walk.adj_of_mem_edges wL he
    have hne : s(p, q) ≠ s(x, y) := fun h => hno_L (h ▸ he)
    simpa only [Sym2.map_mk, SimpleGraph.mem_edgeSet] using hother hpqH hne
  have hall_R : ∀ e ∈ wR.edges, e.map Subtype.val ∈ G.edgeSet := by
    intro e he
    induction e using Sym2.ind with | _ p q =>
    have hpqH : H.Adj p q := Walk.adj_of_mem_edges wR he
    have hne : s(p, q) ≠ s(x, y) := fun h => hno_R (h ▸ he)
    simpa only [Sym2.map_mk, SimpleGraph.mem_edgeSet] using hother hpqH hne
  let wLG : G.Walk a.1 x.1 := liftWalkToG wL hall_L
  let wRG : G.Walk y.1 b.1 := liftWalkToG wR hall_R
  let wFull : G.Walk a.1 b.1 := (wLG.append B).append wRG
  have hnd_H : (wL.support ++ wR.support).Nodup := by
    have h1 := hpath_eq.support_nodup
    rw [Walk.support_append, Walk.support_cons, List.tail_cons] at h1
    exact h1
  have hwL_nd : wLG.support.Nodup := by
    rw [liftWalkToG_support]; exact (List.nodup_append.mp hnd_H).1.map Subtype.val_injective
  have hwR_nd : wRG.support.Nodup := by
    rw [liftWalkToG_support]; exact (List.nodup_append.mp hnd_H).2.1.map Subtype.val_injective
  have hLR_disj : ∀ z ∈ wLG.support, z ∉ wRG.support := by
    intro z h1 h2
    rw [liftWalkToG_support, List.mem_map] at h1 h2
    rcases h1 with ⟨u1, hu1, rfl⟩
    rcases h2 with ⟨u2, hu2, heq⟩
    have h12 : u1 = u2 := Subtype.ext heq.symm
    subst h12
    exact List.disjoint_of_nodup_append hnd_H hu1 hu2
  have hB_tail_not_x : x.1 ∉ B.support.tail := walk_not_mem_tail_of_nodup B hB_path.support_nodup
  have hB_in_L_only_x : ∀ z ∈ wLG.support, z ∈ B.support.tail → False := by
    intro z hL hBt
    rw [liftWalkToG_support, List.mem_map] at hL
    rcases hL with ⟨u, hu, rfl⟩
    rcases hB_int u.1 (List.mem_of_mem_tail hBt) u.2 with hux | huy
    · rw [hux] at hBt; exact hB_tail_not_x hBt
    · have huy' : u = y := Subtype.ext huy
      subst huy'
      exact List.disjoint_of_nodup_append hnd_H hu (Walk.start_mem_support wR)
  have hwRG_tail_not_y : y.1 ∉ wRG.support.tail := walk_not_mem_tail_of_nodup wRG hwR_nd
  have hwFull_path : wFull.IsPath := by
    rw [Walk.isPath_def, Walk.support_append, Walk.support_append, List.nodup_append, List.nodup_append]
    refine ⟨⟨hwL_nd, hB_path.support_nodup.tail, fun p hp q hq heq => hB_in_L_only_x p hp (heq ▸ hq)⟩,
      hwR_nd.tail, fun p hp q hq heq => ?_⟩
    subst heq
    have hpR : p ∈ wRG.support := List.mem_of_mem_tail hq
    rw [List.mem_append] at hp
    rcases hp with hpL | hpBt
    · exact hLR_disj p hpL hpR
    · rw [liftWalkToG_support, List.mem_map] at hpR
      rcases hpR with ⟨u, hu, rfl⟩
      rcases hB_int u.1 (List.mem_of_mem_tail hpBt) u.2 with hux | huy
      · rw [hux] at hpBt; exact hB_tail_not_x hpBt
      · rw [huy] at hq; exact hwRG_tail_not_y hq
  have hab_ne : a.1 ≠ b.1 := by
    intro h
    have hab' : a = b := Subtype.ext h
    rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact P.ne_ends hab'
    · exact P.ne_ends hab'.symm
  have hxy_not_G : ∀ e ∈ wL.edges, e.map Subtype.val ≠ s(x.1, y.1) := by
    intro e he h
    have heq : e = s(x, y) := by
      induction e using Sym2.ind with | _ p q =>
      simp only [Sym2.map_mk] at h
      rcases Sym2.eq_iff.mp h with ⟨l, r⟩ | ⟨l, r⟩
      · have hl : p = x := Subtype.ext l; have hr : q = y := Subtype.ext r; rw [hl, hr]
      · have hl : p = y := Subtype.ext l; have hr : q = x := Subtype.ext r; rw [hl, hr, Sym2.eq_swap]
    exact hno_L (heq ▸ he)
  have hxy_not_GR : ∀ e ∈ wR.edges, e.map Subtype.val ≠ s(x.1, y.1) := by
    intro e he h
    have heq : e = s(x, y) := by
      induction e using Sym2.ind with | _ p q =>
      simp only [Sym2.map_mk] at h
      rcases Sym2.eq_iff.mp h with ⟨l, r⟩ | ⟨l, r⟩
      · have hl : p = x := Subtype.ext l; have hr : q = y := Subtype.ext r; rw [hl, hr]
      · have hl : p = y := Subtype.ext l; have hr : q = x := Subtype.ext r; rw [hl, hr, Sym2.eq_swap]
    exact hno_R (heq ▸ he)
  refine ⟨⟨a.1, b.1, wFull, hwFull_path, hab_ne⟩, ?_, ?_⟩
  · ext e
    rw [← hedge_eq]
    simp only [wFull, wLG, wRG, Set.mem_union, Set.mem_sdiff, Set.mem_singleton_iff, Set.mem_image,
      Walk.mem_edges_toSubgraph, Walk.edges_append, Walk.edges_cons, List.mem_append, List.mem_cons,
      liftWalkToG_edges, List.mem_map]
    constructor
    · rintro ((⟨e₀, he₀, rfl⟩ | hB) | ⟨e₀, he₀, rfl⟩)
      · exact Or.inl ⟨⟨e₀, Or.inl he₀, rfl⟩, hxy_not_G e₀ he₀⟩
      · exact Or.inr hB
      · exact Or.inl ⟨⟨e₀, Or.inr (Or.inr he₀), rfl⟩, hxy_not_GR e₀ he₀⟩
    · rintro (⟨⟨e₀, heL | rfl | heR, rfl⟩, hne⟩ | hB)
      · exact Or.inl (Or.inl ⟨e₀, heL, rfl⟩)
      · exact absurd rfl hne
      · exact Or.inr ⟨e₀, heR, rfl⟩
      · exact Or.inl (Or.inr hB)
  · intro z
    simp only [wFull, wLG, wRG, Walk.support_append, List.mem_append]
    constructor
    · rintro ((hL | hBt) | hRt)
      · rw [liftWalkToG_support, List.mem_map] at hL
        rcases hL with ⟨u, hu, rfl⟩
        exact Or.inl ⟨u, (hsupp_eq u).mp (by rw [Walk.support_append]; exact List.mem_append_left _ hu), rfl⟩
      · exact Or.inr (List.mem_of_mem_tail hBt)
      · have hzR : z ∈ (liftWalkToG wR hall_R).support := List.mem_of_mem_tail hRt
        rw [liftWalkToG_support, List.mem_map] at hzR
        rcases hzR with ⟨u, hu, rfl⟩
        refine Or.inl ⟨u, (hsupp_eq u).mp ?_, rfl⟩
        rw [Walk.support_append, Walk.support_cons, List.tail_cons]
        exact List.mem_append_right _ hu
    · rintro (⟨u, hu, rfl⟩ | hB)
      · have hu' := (hsupp_eq u).mpr hu
        rw [Walk.support_append, Walk.support_cons, List.tail_cons, List.mem_append] at hu'
        rcases hu' with huL | huR
        · exact Or.inl (Or.inl (by rw [liftWalkToG_support, List.mem_map]; exact ⟨u, huL, rfl⟩))
        · by_cases huy : u = y
          · subst huy
            exact Or.inl (Or.inr (walk_mem_tail_of_ne_start B (Walk.end_mem_support B) (fun h => hxy_ne (Subtype.ext h.symm))))
          · right
            have hmem : u.1 ∈ (liftWalkToG wR hall_R).support := by
              rw [liftWalkToG_support, List.mem_map]; exact ⟨u, huR, rfl⟩
            exact walk_mem_tail_of_ne_start (liftWalkToG wR hall_R) hmem (fun h => huy (Subtype.ext h))
      · by_cases hzx : z = x.1
        · subst hzx
          exact Or.inl (Or.inl (by rw [liftWalkToG_support, List.mem_map]; exact ⟨x, Walk.end_mem_support wL, rfl⟩))
        · exact Or.inl (Or.inr (walk_mem_tail_of_ne_start B hB hzx))

/-! ## 5 (Part 2). General `C5b` Contraction Lift (`bp_C5b_lift`) -/

/-- Top-level helper: lift a walk in `bpC5bGraph G u v w` by mapping `t = ⟨v, _⟩ ↦ a_v` (`a_v ∈ {u, w}`). -/
private def bpC5bLiftWalk {V : Type*} [DecidableEq V] (G : SimpleGraph V) (u v w a_v : V) :
    ∀ {x y : ({u, w}ᶜ : Set V)} (r : (bpC5bGraph G u v w).Walk x y),
      (∀ z : ({u, w}ᶜ : Set V), ∀ hv : v ∈ ({u, w}ᶜ : Set V), s(⟨v, hv⟩, z) ∈ r.edges → G.Adj a_v z.1) →
      G.Walk (if x.1 = v then a_v else x.1) (if y.1 = v then a_v else y.1)
  | _, _, Walk.nil, _ => Walk.nil
  | x, _, @Walk.cons _ _ _ c _ hxc r', hok =>
    have hstep : G.Adj (if x.1 = v then a_v else x.1) (if c.1 = v then a_v else c.1) := by
      by_cases hx : x.1 = v
      · have hc : c.1 ≠ v := fun h => hxc.ne (Subtype.ext (hx.trans h.symm))
        simp only [hx, hc, ite_true, ite_false]
        have hv : v ∈ ({u, w}ᶜ : Set V) := hx ▸ x.2
        exact hok c hv (by have hxt : x = ⟨v, hv⟩ := Subtype.ext hx; rw [← hxt]; simp)
      · by_cases hc : c.1 = v
        · simp only [hx, hc, ite_true, ite_false]
          have hv : v ∈ ({u, w}ᶜ : Set V) := hc ▸ c.2
          exact (hok x hv (by have hct : c = ⟨v, hv⟩ := Subtype.ext hc; rw [← hct]; simp [Sym2.eq_swap])).symm
        · simp only [hx, hc, ite_false]
          rcases hxc with ⟨_, _, hG⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩
          · exact hG
          · exact absurd h hx
          · exact absurd h hc
    Walk.cons hstep (bpC5bLiftWalk G u v w a_v r' (fun z hv hz => hok z hv (List.mem_cons_of_mem _ hz)))

private lemma bpC5bLiftWalk_support {V : Type*} [DecidableEq V] (G : SimpleGraph V) (u v w a_v : V) :
    ∀ {x y : ({u, w}ᶜ : Set V)} (r : (bpC5bGraph G u v w).Walk x y)
      (hok : ∀ z : ({u, w}ᶜ : Set V), ∀ hv : v ∈ ({u, w}ᶜ : Set V), s(⟨v, hv⟩, z) ∈ r.edges → G.Adj a_v z.1),
      (bpC5bLiftWalk G u v w a_v r hok).support = r.support.map (fun z => if z.1 = v then a_v else z.1)
  | _, _, Walk.nil, _ => rfl
  | _, _, Walk.cons _ r', hok => by
    simp only [bpC5bLiftWalk, Walk.support_cons, List.map_cons, bpC5bLiftWalk_support G u v w a_v r']

private lemma bpC5bLiftWalk_edges {V : Type*} [DecidableEq V] (G : SimpleGraph V) (u v w a_v : V) :
    ∀ {x y : ({u, w}ᶜ : Set V)} (r : (bpC5bGraph G u v w).Walk x y)
      (hok : ∀ z : ({u, w}ᶜ : Set V), ∀ hv : v ∈ ({u, w}ᶜ : Set V), s(⟨v, hv⟩, z) ∈ r.edges → G.Adj a_v z.1),
      (bpC5bLiftWalk G u v w a_v r hok).edges = r.edges.map (Sym2.map (fun z => if z.1 = v then a_v else z.1))
  | _, _, Walk.nil, _ => rfl
  | _, _, Walk.cons _ r', hok => by
    simp only [bpC5bLiftWalk, Walk.edges_cons, List.map_cons, Sym2.map_mk, bpC5bLiftWalk_edges G u v w a_v r']

/-- Top-level helper: edge bijection `mapE` from `bpC5bGraph G u v w` onto `G.edgeSet \ {s(u,v), s(v,w), s(w,u)}`! -/
private noncomputable def bpC5bMapE {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (u v w : V) : Sym2 ({u, w}ᶜ : Set V) → Sym2 V :=
  Sym2.lift ⟨fun x y =>
    if x.1 = v then (if G.Adj u y.1 then s(u, y.1) else s(w, y.1))
    else if y.1 = v then (if G.Adj u x.1 then s(u, x.1) else s(w, x.1))
    else s(x.1, y.1),
    by intro x y; by_cases hx : x.1 = v <;> by_cases hy : y.1 = v <;> simp [hx, hy, Sym2.eq_swap]⟩

private lemma bpC5bMapE_props {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {u v w : V} (huv : G.Adj u v) (hvw : G.Adj v w) (hwu : G.Adj w u)
    (hno_v : ∀ z : V, G.Adj v z → z = u ∨ z = w)
    (hdisj_uw : ∀ z : V, z ≠ u → z ≠ v → z ≠ w → ¬(G.Adj u z ∧ G.Adj w z)) :
    Set.InjOn (bpC5bMapE G u v w) (bpC5bGraph G u v w).edgeSet ∧
    (bpC5bMapE G u v w) '' (bpC5bGraph G u v w).edgeSet = G.edgeSet \ {s(u, v), s(v, w), s(w, u)} := by
  have hvS : v ∈ ({u, w}ᶜ : Set V) := by simp [huv.ne.symm, hvw.ne]
  let t : ({u, w}ᶜ : Set V) := ⟨v, hvS⟩
  have hnot_uw : ∀ z : ({u, w}ᶜ : Set V), z.1 ≠ u ∧ z.1 ≠ w := fun z => by
    have := z.2; simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at this; exact this
  constructor
  · intro e₁ he₁ e₂ he₂ heq
    induction e₁ using Sym2.ind with | _ x₁ y₁ =>
    induction e₂ using Sym2.ind with | _ x₂ y₂ =>
    change (bpC5bGraph G u v w).Adj x₁ y₁ at he₁
    change (bpC5bGraph G u v w).Adj x₂ y₂ at he₂
    simp only [bpC5bMapE, Sym2.lift_mk] at heq
    by_cases hx1 : x₁.1 = v <;> by_cases hy1 : y₁.1 = v
    · exact absurd (Subtype.ext (hx1.trans hy1.symm)) he₁.ne
    · by_cases hx2 : x₂.1 = v <;> by_cases hy2 : y₂.1 = v
      · exact absurd (Subtype.ext (hx2.trans hy2.symm)) he₂.ne
      · simp only [hx1, hy1, hx2, hy2, ite_true, ite_false] at heq
        have hy12 : y₁ = y₂ := by
          split_ifs at heq with ha1 ha2 ha2
          · rcases Sym2.eq_iff.mp heq with ⟨_, r⟩ | ⟨l, _⟩
            · exact Subtype.ext r
            · exact absurd l.symm (hnot_uw y₂).1
          · exfalso; rcases Sym2.eq_iff.mp heq with ⟨l, _⟩ | ⟨l, _⟩
            · exact hwu.ne.symm l
            · exact (hnot_uw y₂).1 l.symm
          · exfalso; rcases Sym2.eq_iff.mp heq with ⟨l, _⟩ | ⟨l, _⟩
            · exact hwu.ne l
            · exact (hnot_uw y₂).2 l.symm
          · rcases Sym2.eq_iff.mp heq with ⟨_, r⟩ | ⟨l, _⟩
            · exact Subtype.ext r
            · exact absurd l.symm (hnot_uw y₂).2
        have hx12 : x₁ = x₂ := Subtype.ext (hx1.trans hx2.symm)
        rw [hx12, hy12]
      · simp only [hx1, hy1, hx2, hy2, ite_true, ite_false] at heq
        have hy1x2 : y₁ = x₂ := by
          split_ifs at heq with ha1 ha2 ha2
          · rcases Sym2.eq_iff.mp heq with ⟨_, r⟩ | ⟨l, _⟩
            · exact Subtype.ext r
            · exact absurd l.symm (hnot_uw x₂).1
          · exfalso; rcases Sym2.eq_iff.mp heq with ⟨l, _⟩ | ⟨l, _⟩
            · exact hwu.ne.symm l
            · exact (hnot_uw x₂).1 l.symm
          · exfalso; rcases Sym2.eq_iff.mp heq with ⟨l, _⟩ | ⟨l, _⟩
            · exact hwu.ne l
            · exact (hnot_uw x₂).2 l.symm
          · rcases Sym2.eq_iff.mp heq with ⟨_, r⟩ | ⟨l, _⟩
            · exact Subtype.ext r
            · exact absurd l.symm (hnot_uw x₂).2
        have hx1y2 : x₁ = y₂ := Subtype.ext (hx1.trans hy2.symm)
        rw [hx1y2, hy1x2, Sym2.eq_swap]
      · exfalso; simp only [hx1, hy1, hx2, hy2, ite_true, ite_false] at heq
        split_ifs at heq with ha1
        · rcases Sym2.eq_iff.mp heq with ⟨l, _⟩ | ⟨l, _⟩
          · exact (hnot_uw x₂).1 l.symm
          · exact (hnot_uw y₂).1 l.symm
        · rcases Sym2.eq_iff.mp heq with ⟨l, _⟩ | ⟨l, _⟩
          · exact (hnot_uw x₂).2 l.symm
          · exact (hnot_uw y₂).2 l.symm
    · by_cases hx2 : x₂.1 = v <;> by_cases hy2 : y₂.1 = v
      · exact absurd (Subtype.ext (hx2.trans hy2.symm)) he₂.ne
      · simp only [hx1, hy1, hx2, hy2, ite_true, ite_false] at heq
        have hx1y2 : x₁ = y₂ := by
          split_ifs at heq with ha1 ha2 ha2
          · rcases Sym2.eq_iff.mp heq with ⟨_, r⟩ | ⟨l, _⟩
            · exact Subtype.ext r
            · exact absurd l.symm (hnot_uw y₂).1
          · exfalso; rcases Sym2.eq_iff.mp heq with ⟨l, _⟩ | ⟨l, _⟩
            · exact hwu.ne.symm l
            · exact (hnot_uw y₂).1 l.symm
          · exfalso; rcases Sym2.eq_iff.mp heq with ⟨l, _⟩ | ⟨l, _⟩
            · exact hwu.ne l
            · exact (hnot_uw y₂).2 l.symm
          · rcases Sym2.eq_iff.mp heq with ⟨_, r⟩ | ⟨l, _⟩
            · exact Subtype.ext r
            · exact absurd l.symm (hnot_uw y₂).2
        have hy1x2 : y₁ = x₂ := Subtype.ext (hy1.trans hx2.symm)
        rw [hx1y2, hy1x2, Sym2.eq_swap]
      · simp only [hx1, hy1, hx2, hy2, ite_true, ite_false] at heq
        have hx12 : x₁ = x₂ := by
          split_ifs at heq with ha1 ha2 ha2
          · rcases Sym2.eq_iff.mp heq with ⟨_, r⟩ | ⟨l, _⟩
            · exact Subtype.ext r
            · exact absurd l.symm (hnot_uw x₂).1
          · exfalso; rcases Sym2.eq_iff.mp heq with ⟨l, _⟩ | ⟨l, _⟩
            · exact hwu.ne.symm l
            · exact (hnot_uw x₂).1 l.symm
          · exfalso; rcases Sym2.eq_iff.mp heq with ⟨l, _⟩ | ⟨l, _⟩
            · exact hwu.ne l
            · exact (hnot_uw x₂).2 l.symm
          · rcases Sym2.eq_iff.mp heq with ⟨_, r⟩ | ⟨l, _⟩
            · exact Subtype.ext r
            · exact absurd l.symm (hnot_uw x₂).2
        have hy12 : y₁ = y₂ := Subtype.ext (hy1.trans hy2.symm)
        rw [hx12, hy12]
      · exfalso; simp only [hx1, hy1, hx2, hy2, ite_true, ite_false] at heq
        split_ifs at heq with ha1
        · rcases Sym2.eq_iff.mp heq with ⟨l, _⟩ | ⟨l, _⟩
          · exact (hnot_uw x₂).1 l.symm
          · exact (hnot_uw y₂).1 l.symm
        · rcases Sym2.eq_iff.mp heq with ⟨l, _⟩ | ⟨l, _⟩
          · exact (hnot_uw x₂).2 l.symm
          · exact (hnot_uw y₂).2 l.symm
    · by_cases hx2 : x₂.1 = v <;> by_cases hy2 : y₂.1 = v
      · exact absurd (Subtype.ext (hx2.trans hy2.symm)) he₂.ne
      · exfalso; simp only [hx1, hy1, hx2, hy2, ite_true, ite_false] at heq
        split_ifs at heq with ha2
        · rcases Sym2.eq_iff.mp heq with ⟨l, _⟩ | ⟨_, r⟩
          · exact (hnot_uw x₁).1 l
          · exact (hnot_uw y₁).1 r
        · rcases Sym2.eq_iff.mp heq with ⟨l, _⟩ | ⟨_, r⟩
          · exact (hnot_uw x₁).2 l
          · exact (hnot_uw y₁).2 r
      · exfalso; simp only [hx1, hy1, hx2, hy2, ite_true, ite_false] at heq
        split_ifs at heq with ha2
        · rcases Sym2.eq_iff.mp heq with ⟨l, _⟩ | ⟨_, r⟩
          · exact (hnot_uw x₁).1 l
          · exact (hnot_uw y₁).1 r
        · rcases Sym2.eq_iff.mp heq with ⟨l, _⟩ | ⟨_, r⟩
          · exact (hnot_uw x₁).2 l
          · exact (hnot_uw y₁).2 r
      · simp only [hx1, hy1, hx2, hy2, ite_false] at heq
        rcases Sym2.eq_iff.mp heq with ⟨l, r⟩ | ⟨l, r⟩
        · have hl : x₁ = x₂ := Subtype.ext l; have hr : y₁ = y₂ := Subtype.ext r; rw [hl, hr]
        · have hl : x₁ = y₂ := Subtype.ext l; have hr : y₁ = x₂ := Subtype.ext r; rw [hl, hr, Sym2.eq_swap]
  · ext e; induction e using Sym2.ind with | _ p q =>
    simp only [Set.mem_image, Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨e₀, he₀, heq⟩
      induction e₀ using Sym2.ind with | _ x y =>
      change (bpC5bGraph G u v w).Adj x y at he₀
      simp only [bpC5bMapE, Sym2.lift_mk] at heq
      have hnx := hnot_uw x
      have hny := hnot_uw y
      by_cases hx : x.1 = v
      · have hy : y.1 ≠ v := fun h => he₀.ne (Subtype.ext (hx.trans h.symm))
        have huw : G.Adj u y.1 ∨ G.Adj w y.1 := by
          rcases he₀ with ⟨h, _, _⟩ | ⟨_, _, huw⟩ | ⟨h, _, _⟩
          · exact absurd hx h
          · exact huw
          · exact absurd h hy
        simp only [hx, hy, ite_true, ite_false] at heq
        split_ifs at heq with huy
        · rw [← heq]
          refine ⟨huy, ?_⟩
          simp only [not_or]
          exact ⟨sym2_ne'' (Or.inr hy) (Or.inl huv.ne),
            sym2_ne'' (Or.inl huv.ne) (Or.inr hy),
            sym2_ne'' (Or.inl hwu.ne.symm) (Or.inr hny.2)⟩
        · have hwy : G.Adj w y.1 := huw.resolve_left huy
          rw [← heq]
          refine ⟨hwy, ?_⟩
          simp only [not_or]
          exact ⟨sym2_ne'' (Or.inl hwu.ne) (Or.inr hny.1),
            sym2_ne'' (Or.inl hvw.ne.symm) (Or.inr hy),
            sym2_ne'' (Or.inr hny.1) (Or.inl hwu.ne)⟩
      · by_cases hy : y.1 = v
        · have huw : G.Adj u x.1 ∨ G.Adj w x.1 := by
            rcases he₀ with ⟨_, h, _⟩ | ⟨h, _, _⟩ | ⟨_, _, huw⟩
            · exact absurd hy h
            · exact absurd h hx
            · exact huw
          simp only [hx, hy, ite_true, ite_false] at heq
          split_ifs at heq with hux
          · rw [← heq]
            refine ⟨hux, ?_⟩
            simp only [not_or]
            exact ⟨sym2_ne'' (Or.inr hx) (Or.inl huv.ne),
              sym2_ne'' (Or.inl huv.ne) (Or.inr hx),
              sym2_ne'' (Or.inl hwu.ne.symm) (Or.inr hnx.2)⟩
          · have hwx : G.Adj w x.1 := huw.resolve_left hux
            rw [← heq]
            refine ⟨hwx, ?_⟩
            simp only [not_or]
            exact ⟨sym2_ne'' (Or.inl hwu.ne) (Or.inr hnx.1),
              sym2_ne'' (Or.inl hvw.ne.symm) (Or.inr hx),
              sym2_ne'' (Or.inr hnx.1) (Or.inl hwu.ne)⟩
        · simp only [hx, hy, ite_false] at heq
          have hG : G.Adj x.1 y.1 := by
            rcases he₀ with ⟨_, _, h⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩
            · exact h
            · exact absurd h hx
            · exact absurd h hy
          rw [← heq]
          refine ⟨hG, ?_⟩
          simp only [not_or]
          exact ⟨sym2_ne'' (Or.inl hnx.1) (Or.inr hny.1),
            sym2_ne'' (Or.inl hx) (Or.inr hy),
            sym2_ne'' (Or.inl hnx.2) (Or.inr hny.2)⟩
    · rintro ⟨hpq, hnotT⟩
      change G.Adj p q at hpq
      simp only [not_or] at hnotT
      by_cases hpu : p = u
      · subst p
        have hqv : q ≠ v := fun h => hnotT.1 (by rw [h])
        have hqw : q ≠ w := fun h => hnotT.2.2 (by rw [h, Sym2.eq_swap])
        have hqS : q ∈ ({u, w}ᶜ : Set V) := by simp [hpq.ne.symm, hqw]
        exact ⟨s(t, ⟨q, hqS⟩), Or.inr (Or.inl ⟨rfl, hqv, Or.inl hpq⟩), by simp [bpC5bMapE, t, hpq]⟩
      · by_cases hpw : p = w
        · subst p
          have hqv : q ≠ v := fun h => hnotT.2.1 (by rw [h, Sym2.eq_swap])
          have hqu : q ≠ u := fun h => hnotT.2.2 (by rw [h])
          have hqS : q ∈ ({u, w}ᶜ : Set V) := by simp [hqu, hpq.ne.symm]
          have hnuq : ¬G.Adj u q := fun h => hdisj_uw q hqu hqv hpq.ne.symm ⟨h, hpq⟩
          exact ⟨s(t, ⟨q, hqS⟩), Or.inr (Or.inl ⟨rfl, hqv, Or.inr hpq⟩), by simp [bpC5bMapE, t, hnuq]⟩
        · by_cases hpv : p = v
          · subst p
            rcases hno_v q hpq with rfl | rfl
            · exact absurd Sym2.eq_swap hnotT.1
            · exact absurd rfl hnotT.2.1
          · by_cases hqu : q = u
            · subst q
              have hpS : p ∈ ({u, w}ᶜ : Set V) := by simp [hpu, hpw]
              exact ⟨s(⟨p, hpS⟩, t), Or.inr (Or.inr ⟨rfl, hpv, Or.inl hpq.symm⟩),
                by simp [bpC5bMapE, t, hpq.symm, Sym2.eq_swap]⟩
            · by_cases hqw : q = w
              · subst q
                have hpS : p ∈ ({u, w}ᶜ : Set V) := by simp [hpu, hpw]
                have hnup : ¬G.Adj u p := fun h => hdisj_uw p hpu hpv hpw ⟨h, hpq.symm⟩
                exact ⟨s(⟨p, hpS⟩, t), Or.inr (Or.inr ⟨rfl, hpv, Or.inr hpq.symm⟩),
                  by simp [bpC5bMapE, t, hnup, Sym2.eq_swap]⟩
              · by_cases hqv : q = v
                · subst q
                  rcases hno_v p hpq.symm with rfl | rfl
                  · exact absurd rfl hnotT.1
                  · exact absurd Sym2.eq_swap hnotT.2.1
                · have hpS : p ∈ ({u, w}ᶜ : Set V) := by simp [hpu, hpw]
                  have hqS : q ∈ ({u, w}ᶜ : Set V) := by simp [hqu, hqw]
                  exact ⟨s(⟨p, hpS⟩, ⟨q, hqS⟩), Or.inl ⟨hpv, hqv, hpq⟩, by simp [bpC5bMapE, hpv, hqv]⟩

/-- Top-level helper: lift a `PathPiece` of `bpC5bGraph` when every `t`-edge maps to `a_v ∈ {u, w}`! -/
private lemma bpC5b_lift_hom_path {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {u v w : V} (huv : G.Adj u v) (hvw : G.Adj v w)
    (a_v : V) (ha_uw : a_v = u ∨ a_v = w)
    (P : PathPiece (bpC5bGraph G u v w))
    (ht_adj : ∀ z : ({u, w}ᶜ : Set V), ∀ hv : v ∈ ({u, w}ᶜ : Set V),
      s(⟨v, hv⟩, z) ∈ P.walk.edges → G.Adj a_v z.1 ∧ (a_v = u → G.Adj u z.1) ∧ (a_v = w → ¬G.Adj u z.1)) :
    have hvS : v ∈ ({u, w}ᶜ : Set V) := by simp [huv.ne.symm, hvw.ne]
    ∃ Q : PathPiece G,
      Q.walk.toSubgraph.edgeSet = (bpC5bMapE G u v w) '' P.walk.toSubgraph.edgeSet ∧
      (P.fst = ⟨v, hvS⟩ → Q.fst = a_v) ∧
      (P.snd = ⟨v, hvS⟩ → Q.snd = a_v) ∧
      (⟨v, hvS⟩ ∈ P.walk.support → a_v ∈ Q.walk.support) ∧
      (∀ z : V, z ∈ Q.walk.support → z = a_v ∨ ∃ q ∈ P.walk.support, q ≠ ⟨v, hvS⟩ ∧ q.1 = z) := by
  intro hvS
  have ha_notS : a_v ∉ ({u, w}ᶜ : Set V) := by rcases ha_uw with rfl | rfl <;> simp
  let f : ({u, w}ᶜ : Set V) → V := fun z => if z.1 = v then a_v else z.1
  have hf_inj : Function.Injective f := by
    intro x y hxy
    simp only [f] at hxy
    split_ifs at hxy with hx hy hy
    · exact Subtype.ext (hx.trans hy.symm)
    · exact absurd (hxy ▸ y.2) ha_notS
    · exact absurd (hxy.symm ▸ x.2) ha_notS
    · exact Subtype.ext hxy
  let wG := bpC5bLiftWalk G u v w a_v P.walk (fun z hv hz => (ht_adj z hv hz).1)
  have hwG_path : wG.IsPath := by
    rw [Walk.isPath_def, bpC5bLiftWalk_support]
    exact P.isPath.support_nodup.map hf_inj
  refine ⟨⟨f P.fst, f P.snd, wG, hwG_path, fun h => P.ne_ends (hf_inj h)⟩, ?_,
    fun h => by simp [f, h], fun h => by simp [f, h], ?_, ?_⟩
  · ext e
    simp only [wG, Walk.mem_edges_toSubgraph, bpC5bLiftWalk_edges, List.mem_map, Set.mem_image]
    constructor
    · rintro ⟨e₀, he₀, rfl⟩
      refine ⟨e₀, he₀, ?_⟩
      induction e₀ using Sym2.ind with | _ x y =>
      simp only [Sym2.map_mk, bpC5bMapE, Sym2.lift_mk]
      by_cases hx : x.1 = v
      · have hxt : x = ⟨v, hvS⟩ := Subtype.ext hx
        have hy : y.1 ≠ v := fun h => (Walk.adj_of_mem_edges P.walk he₀).ne (Subtype.ext (hx.trans h.symm))
        simp only [hx, hy, ite_true, ite_false]
        rcases ha_uw with rfl | rfl
        · rw [if_pos ((ht_adj y hvS (hxt ▸ he₀)).2.1 rfl)]
        · rw [if_neg ((ht_adj y hvS (hxt ▸ he₀)).2.2 rfl)]
      · by_cases hy : y.1 = v
        · have hyt : y = ⟨v, hvS⟩ := Subtype.ext hy
          simp only [hx, hy, ite_true, ite_false]
          rcases ha_uw with rfl | rfl
          · rw [if_pos ((ht_adj x hvS (hyt ▸ (Sym2.eq_swap ▸ he₀))).2.1 rfl), Sym2.eq_swap]
          · rw [if_neg ((ht_adj x hvS (hyt ▸ (Sym2.eq_swap ▸ he₀))).2.2 rfl), Sym2.eq_swap]
        · simp only [hx, hy, ite_false]
    · rintro ⟨e₀, he₀, rfl⟩
      refine ⟨e₀, he₀, ?_⟩
      induction e₀ using Sym2.ind with | _ x y =>
      simp only [Sym2.map_mk, bpC5bMapE, Sym2.lift_mk]
      by_cases hx : x.1 = v
      · have hxt : x = ⟨v, hvS⟩ := Subtype.ext hx
        have hy : y.1 ≠ v := fun h => (Walk.adj_of_mem_edges P.walk he₀).ne (Subtype.ext (hx.trans h.symm))
        simp only [hx, hy, ite_true, ite_false]
        rcases ha_uw with rfl | rfl
        · rw [if_pos ((ht_adj y hvS (hxt ▸ he₀)).2.1 rfl)]
        · rw [if_neg ((ht_adj y hvS (hxt ▸ he₀)).2.2 rfl)]
      · by_cases hy : y.1 = v
        · have hyt : y = ⟨v, hvS⟩ := Subtype.ext hy
          simp only [hx, hy, ite_true, ite_false]
          rcases ha_uw with rfl | rfl
          · rw [if_pos ((ht_adj x hvS (hyt ▸ (Sym2.eq_swap ▸ he₀))).2.1 rfl), Sym2.eq_swap]
          · rw [if_neg ((ht_adj x hvS (hyt ▸ (Sym2.eq_swap ▸ he₀))).2.2 rfl), Sym2.eq_swap]
        · simp only [hx, hy, ite_false]
  · intro htP
    rw [bpC5bLiftWalk_support, List.mem_map]
    exact ⟨⟨v, hvS⟩, htP, by simp⟩
  · intro z hz
    rw [bpC5bLiftWalk_support, List.mem_map] at hz
    rcases hz with ⟨q, hq, rfl⟩
    split_ifs with hqv
    · exact Or.inl rfl
    · exact Or.inr ⟨q, hq, fun h => hqv (congrArg Subtype.val h), rfl⟩

/-- Helper: in any `PathPiece H` with `Q.fst = t`, AT MOST ONE edge in `Q.walk.edges` hits `t`! -/
lemma path_fst_unique_edge {V : Type*} {H : SimpleGraph V}
    (Q : PathPiece H) {t : V} (hQ : Q.fst = t) :
    ∃ z : V, ∀ q : V, s(t, q) ∈ Q.walk.edges → q = z := by
  rcases Q with ⟨q1, q2, wq, hwq, hneq⟩
  dsimp only at hQ; subst q1
  cases wq with
  | nil => exact absurd rfl hneq
  | @cons _ z _ htz r' =>
    have hnd := hwq.support_nodup
    rw [Walk.support_cons, List.nodup_cons] at hnd
    refine ⟨z, fun q hq => ?_⟩
    simp only [Walk.edges_cons, List.mem_cons] at hq
    rcases hq with h1 | h2
    · rcases Sym2.eq_iff.mp h1 with ⟨_, r⟩ | ⟨l, _⟩
      · exact r
      · exact absurd l htz.ne
    · exact absurd (Walk.fst_mem_support_of_mem_edges r' h2) hnd.1

/-- Helper: in any `PathPiece H`, if `t ∈ P.walk.support` and ALL edges at `t` go to a single `z₀`,
then `t` MUST be an endpoint of `P`! -/
lemma path_end_of_unique_edge {V : Type*} [DecidableEq V] {H : SimpleGraph V}
    (P : PathPiece H) {t z₀ : V} (htP : t ∈ P.walk.support)
    (huniq : ∀ z : V, s(t, z) ∈ P.walk.edges → z = z₀) :
    t = P.fst ∨ t = P.snd := by
  by_contra hnot; push Not at hnot
  obtain ⟨R₁, R₂, hR1, hR2, hR12_disj, hR12_cov, _, _⟩ := split_internal P htP hnot.1 hnot.2
  have hfirst : ∀ (Q : PathPiece H), Q.fst = t → ∃ z, s(t, z) ∈ Q.walk.toSubgraph.edgeSet := by
    intro Q hQ; rcases Q with ⟨q1, q2, wq, _, hneq⟩; dsimp only at hQ; subst q1
    cases wq with
    | nil => exact absurd rfl hneq
    | @cons _ z _ _ _ => exact ⟨z, by simp⟩
  obtain ⟨z1, hz1⟩ := hfirst R₁ hR1
  obtain ⟨z2, hz2⟩ := hfirst R₂ hR2
  have h1 : z1 = z₀ := huniq z1 ((Walk.mem_edges_toSubgraph _).mp (hR12_cov ▸ Or.inl hz1))
  have h2 : z2 = z₀ := huniq z2 ((Walk.mem_edges_toSubgraph _).mp (hR12_cov ▸ Or.inr hz2))
  exact Set.disjoint_left.mp hR12_disj (h1 ▸ hz1) (h2 ▸ hz2)

/-- Helper: a simple path `P : PathPiece H` CANNOT contain 3 distinct edges incident to `t`! -/
private lemma path_no_three_edges_at {V : Type*} [DecidableEq V] {H : SimpleGraph V}
    (P : PathPiece H) {t a b c : V} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha : s(t, a) ∈ P.walk.edges) (hb : s(t, b) ∈ P.walk.edges) (hc : s(t, c) ∈ P.walk.edges) :
    False := by
  have ht_in : t ∈ P.walk.support := Walk.fst_mem_support_of_mem_edges P.walk ha
  have ht1 : t ≠ P.fst := fun h => by
    obtain ⟨z, hz⟩ := path_fst_unique_edge P h.symm
    exact hab ((hz a ha).trans (hz b hb).symm)
  have ht2 : t ≠ P.snd := fun h => by
    obtain ⟨z, hz⟩ := path_fst_unique_edge P.reverse h.symm
    exact hab ((hz a (by simp [PathPiece.reverse, ha])).trans (hz b (by simp [PathPiece.reverse, hb])).symm)
  obtain ⟨Q₁, Q₂, hQ1, hQ2, _, hQcov, _, _⟩ := split_internal P ht_in ht1 ht2
  obtain ⟨z1, hz1⟩ := path_fst_unique_edge Q₁ hQ1
  obtain ⟨z2, hz2⟩ := path_fst_unique_edge Q₂ hQ2
  have hin : ∀ q, s(t, q) ∈ P.walk.edges → q = z1 ∨ q = z2 := fun q hq => by
    have hm : s(t, q) ∈ Q₁.walk.toSubgraph.edgeSet ∪ Q₂.walk.toSubgraph.edgeSet :=
      hQcov ▸ (Walk.mem_edges_toSubgraph _).mpr hq
    rcases hm with hm1 | hm2
    · exact Or.inl (hz1 q ((Walk.mem_edges_toSubgraph _).mp hm1))
    · exact Or.inr (hz2 q ((Walk.mem_edges_toSubgraph _).mp hm2))
  rcases hin a ha with ea | ea <;> rcases hin b hb with eb | eb <;> rcases hin c hc with ec | ec
  · exact hab (ea.trans eb.symm)
  · exact hab (ea.trans eb.symm)
  · exact hac (ea.trans ec.symm)
  · exact hbc (eb.trans ec.symm)
  · exact hbc (eb.trans ec.symm)
  · exact hac (ea.trans ec.symm)
  · exact hab (ea.trans eb.symm)
  · exact hab (ea.trans eb.symm)

/-- Top-level helper: lift a cross path `P` in `bpC5bGraph` via `[u, w]` (`use_v = false`) or
`[u, v, w]` (`use_v = true`)! -/
private lemma bpC5b_lift_cross_path {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {u v w b₁ b₂ c₁ c₂ : V}
    (huv : G.Adj u v) (hvw : G.Adj v w) (hwu : G.Adj w u)
    (hu_b1 : G.Adj u b₁) (hu_b2 : G.Adj u b₂) (hw_c1 : G.Adj w c₁) (hw_c2 : G.Adj w c₂)
    (hdisj_uw : ∀ z : V, z ≠ u → z ≠ v → z ≠ w → ¬(G.Adj u z ∧ G.Adj w z))
    (hb1c1 : b₁ ≠ c₁) (hb1c2 : b₁ ≠ c₂) (hb2c1 : b₂ ≠ c₁) (hb2c2 : b₂ ≠ c₂)
    (hb1_out : b₁ ≠ u ∧ b₁ ≠ v ∧ b₁ ≠ w) (hb2_out : b₂ ≠ u ∧ b₂ ≠ v ∧ b₂ ≠ w)
    (hc1_out : c₁ ≠ u ∧ c₁ ≠ v ∧ c₁ ≠ w) (hc2_out : c₂ ≠ u ∧ c₂ ≠ v ∧ c₂ ≠ w)
    (P : PathPiece (bpC5bGraph G u v w))
    (hB : s(⟨v, by simp [huv.ne.symm, hvw.ne]⟩, ⟨b₁, by simp [hb1_out.1, hb1_out.2.2]⟩) ∈ P.walk.edges ∨
          s(⟨v, by simp [huv.ne.symm, hvw.ne]⟩, ⟨b₂, by simp [hb2_out.1, hb2_out.2.2]⟩) ∈ P.walk.edges)
    (hC : s(⟨v, by simp [huv.ne.symm, hvw.ne]⟩, ⟨c₁, by simp [hc1_out.1, hc1_out.2.2]⟩) ∈ P.walk.edges ∨
          s(⟨v, by simp [huv.ne.symm, hvw.ne]⟩, ⟨c₂, by simp [hc2_out.1, hc2_out.2.2]⟩) ∈ P.walk.edges)
    (use_v : Bool) :
    ∃ Q : PathPiece G,
      Q.walk.toSubgraph.edgeSet =
        ((bpC5bMapE G u v w) '' P.walk.toSubgraph.edgeSet) ∪ (if use_v then {s(u, v), s(v, w)} else {s(u, w)}) := by
  have hvS : v ∈ ({u, w}ᶜ : Set V) := by simp [huv.ne.symm, hvw.ne]
  let t : ({u, w}ᶜ : Set V) := ⟨v, hvS⟩
  let b1S : ({u, w}ᶜ : Set V) := ⟨b₁, by simp [hb1_out.1, hb1_out.2.2]⟩
  let b2S : ({u, w}ᶜ : Set V) := ⟨b₂, by simp [hb2_out.1, hb2_out.2.2]⟩
  let c1S : ({u, w}ᶜ : Set V) := ⟨c₁, by simp [hc1_out.1, hc1_out.2.2]⟩
  let c2S : ({u, w}ᶜ : Set V) := ⟨c₂, by simp [hc2_out.1, hc2_out.2.2]⟩
  obtain ⟨bS, hb_in, htb_e⟩ : ∃ bS : ({u, w}ᶜ : Set V), (bS = b1S ∨ bS = b2S) ∧ s(t, bS) ∈ P.walk.edges := by
    rcases hB with h | h; exact ⟨b1S, Or.inl rfl, h⟩; exact ⟨b2S, Or.inr rfl, h⟩
  obtain ⟨cS, hc_in, htc_e⟩ : ∃ cS : ({u, w}ᶜ : Set V), (cS = c1S ∨ cS = c2S) ∧ s(t, cS) ∈ P.walk.edges := by
    rcases hC with h | h; exact ⟨c1S, Or.inl rfl, h⟩; exact ⟨c2S, Or.inr rfl, h⟩
  have hbc_ne : bS ≠ cS := by
    rcases hb_in with rfl | rfl <;> rcases hc_in with rfl | rfl <;>
    intro h <;> first | exact hb1c1 (congrArg Subtype.val h) | exact hb1c2 (congrArg Subtype.val h)
                      | exact hb2c1 (congrArg Subtype.val h) | exact hb2c2 (congrArg Subtype.val h)
  have ht_in : t ∈ P.walk.support := Walk.fst_mem_support_of_mem_edges P.walk htb_e
  have ht_ne_fst : t ≠ P.fst := fun h => by
    obtain ⟨z, hz⟩ := path_fst_unique_edge P h.symm
    exact hbc_ne ((hz bS htb_e).trans (hz cS htc_e).symm)
  have ht_ne_snd : t ≠ P.snd := fun h => by
    obtain ⟨z, hz⟩ := path_fst_unique_edge P.reverse h.symm
    exact hbc_ne ((hz bS (by simp [PathPiece.reverse, htb_e])).trans (hz cS (by simp [PathPiece.reverse, htc_e])).symm)
  obtain ⟨P₁, P₂, hP1_fst, hP2_fst, _, hP12_cov, hP12_meet, _⟩ := split_internal P ht_in ht_ne_fst ht_ne_snd
  obtain ⟨z1, hz1⟩ := path_fst_unique_edge P₁ hP1_fst
  obtain ⟨z2, hz2⟩ := path_fst_unique_edge P₂ hP2_fst
  have hb_adj : G.Adj u bS.1 := by rcases hb_in with rfl | rfl; exact hu_b1; exact hu_b2
  have hc_adj : G.Adj w cS.1 ∧ ¬G.Adj u cS.1 := by
    rcases hc_in with rfl | rfl
    · exact ⟨hw_c1, fun h => hdisj_uw c₁ hc1_out.1 hc1_out.2.1 hc1_out.2.2 ⟨h, hw_c1⟩⟩
    · exact ⟨hw_c2, fun h => hdisj_uw c₂ hc2_out.1 hc2_out.2.1 hc2_out.2.2 ⟨h, hw_c2⟩⟩
  have hsplit_BC : ∃ (PB PC : PathPiece (bpC5bGraph G u v w)),
      PB.fst = t ∧ PC.fst = t ∧
      PB.walk.toSubgraph.edgeSet ∪ PC.walk.toSubgraph.edgeSet = P.walk.toSubgraph.edgeSet ∧
      (∀ z : ({u, w}ᶜ : Set V), z ∈ PB.walk.support → z ∈ PC.walk.support → z = t) ∧
      (∀ q : ({u, w}ᶜ : Set V), s(t, q) ∈ PB.walk.edges → G.Adj u q.1) ∧
      (∀ q : ({u, w}ᶜ : Set V), s(t, q) ∈ PC.walk.edges → G.Adj w q.1 ∧ ¬G.Adj u q.1) := by
    have htb_mem : s(t, bS) ∈ P₁.walk.toSubgraph.edgeSet ∨ s(t, bS) ∈ P₂.walk.toSubgraph.edgeSet := by
      rw [← Set.mem_union, hP12_cov, Walk.mem_edges_toSubgraph]; exact htb_e
    have htc_mem : s(t, cS) ∈ P₁.walk.toSubgraph.edgeSet ∨ s(t, cS) ∈ P₂.walk.toSubgraph.edgeSet := by
      rw [← Set.mem_union, hP12_cov, Walk.mem_edges_toSubgraph]; exact htc_e
    rcases htb_mem with h1b | h2b
    · have hb1 : bS = z1 := hz1 bS ((Walk.mem_edges_toSubgraph _).mp h1b)
      have h2c : s(t, cS) ∈ P₂.walk.toSubgraph.edgeSet := htc_mem.resolve_left (fun h1c =>
        hbc_ne (hb1.trans (hz1 cS ((Walk.mem_edges_toSubgraph _).mp h1c)).symm))
      have hc2 : cS = z2 := hz2 cS ((Walk.mem_edges_toSubgraph _).mp h2c)
      exact ⟨P₁, P₂, hP1_fst, hP2_fst, hP12_cov, hP12_meet,
        fun q hq => by rw [(hz1 q hq).trans hb1.symm]; exact hb_adj,
        fun q hq => by rw [(hz2 q hq).trans hc2.symm]; exact hc_adj⟩
    · have hb2 : bS = z2 := hz2 bS ((Walk.mem_edges_toSubgraph _).mp h2b)
      have h1c : s(t, cS) ∈ P₁.walk.toSubgraph.edgeSet := htc_mem.resolve_right (fun h2c =>
        hbc_ne (hb2.trans (hz2 cS ((Walk.mem_edges_toSubgraph _).mp h2c)).symm))
      have hc1 : cS = z1 := hz1 cS ((Walk.mem_edges_toSubgraph _).mp h1c)
      exact ⟨P₂, P₁, hP2_fst, hP1_fst, by rw [Set.union_comm]; exact hP12_cov,
        fun z h2 h1 => hP12_meet z h1 h2,
        fun q hq => by rw [(hz2 q hq).trans hb2.symm]; exact hb_adj,
        fun q hq => by rw [(hz1 q hq).trans hc1.symm]; exact hc_adj⟩
  obtain ⟨PB, PC, hPB_fst, hPC_fst, hPBC_cov, hPBC_meet, hPB_u, hPC_w⟩ := hsplit_BC
  obtain ⟨QB, hQB_e, hQB_fst, _, _, hQB_supp⟩ := bpC5b_lift_hom_path G huv hvw u (Or.inl rfl) PB
    (fun q _ hq => ⟨hPB_u q hq, fun _ => hPB_u q hq, fun h => absurd h hwu.ne.symm⟩)
  obtain ⟨QC, hQC_e, hQC_fst, _, _, hQC_supp⟩ := bpC5b_lift_hom_path G huv hvw w (Or.inr rfl) PC
    (fun q _ hq => ⟨(hPC_w q hq).1, fun h => absurd h hwu.ne, fun _ => (hPC_w q hq).2⟩)
  have hmerge_B : ∀ (B : PathPiece G), B.fst = u → B.snd = w →
      (∀ z ∈ B.walk.support, z = u ∨ z = v ∨ z = w) →
      ∃ Q : PathPiece G,
        Q.walk.toSubgraph.edgeSet = ((bpC5bMapE G u v w) '' P.walk.toSubgraph.edgeSet) ∪ B.walk.toSubgraph.edgeSet := by
    intro B hB_fst hB_snd hB_supp
    have hQB_meet_B : ∀ z, z ∈ QB.walk.support → z ∈ B.walk.support → z = u := by
      intro z hz1 hz2
      rcases hQB_supp z hz1 with rfl | ⟨q, _, hqt, rfl⟩
      · rfl
      · rcases hB_supp q.1 hz2 with h | h | h
        · exact absurd (by simp [h]) q.2
        · exact absurd (Subtype.ext h) hqt
        · exact absurd (by simp [h]) q.2
    obtain ⟨R₁, hR1_e, _, hR1_snd, hR1_supp⟩ := merge_fst QB B (hQB_fst hPB_fst) hB_fst hQB_meet_B
    obtain ⟨R₁', hR1'_fst, hR1'_e, hR1'_supp⟩ := orient_fst R₁ (Or.inr (hR1_snd.trans hB_snd).symm)
    have hR1'_meet_QC : ∀ z, z ∈ R₁'.walk.support → z ∈ QC.walk.support → z = w := by
      intro z hz1 hz2
      rw [hR1'_supp, hR1_supp] at hz1
      rcases hQC_supp z hz2 with rfl | ⟨q2, hq2, hq2t, rfl⟩
      · rfl
      · rcases hz1 with hzB | hzBr
        · rcases hQB_supp q2.1 hzB with huq | ⟨q1, hq1, hq1t, h12⟩
          · exact absurd (by simp [huq]) q2.2
          · have hqeq : q1 = q2 := Subtype.ext h12
            subst hqeq
            exact absurd (hPBC_meet q1 hq1 hq2) hq1t
        · rcases hB_supp q2.1 hzBr with h | h | h
          · exact absurd (by simp [h]) q2.2
          · exact absurd (Subtype.ext h) hq2t
          · exact absurd (by simp [h]) q2.2
    obtain ⟨Q, hQ_e, _, _, _⟩ := merge_fst R₁' QC hR1'_fst (hQC_fst hPC_fst) hR1'_meet_QC
    refine ⟨Q, ?_⟩
    rw [hQ_e, hR1'_e, hR1_e, hQB_e, hQC_e, ← hPBC_cov, Set.image_union]
    ext e; simp only [Set.mem_union]
    constructor
    · rintro ((h1 | h2) | h3)
      · exact Or.inl (Or.inl h1)
      · exact Or.inr h2
      · exact Or.inl (Or.inr h3)
    · rintro ((h1 | h3) | h2)
      · exact Or.inl (Or.inl h1)
      · exact Or.inr h3
      · exact Or.inl (Or.inr h2)
  cases use_v
  · let B0 : PathPiece G := ⟨u, w, Walk.cons hwu.symm Walk.nil, by rw [Walk.isPath_def]; simp [hwu.ne.symm], hwu.ne.symm⟩
    obtain ⟨Q, hQe⟩ := hmerge_B B0 rfl rfl (fun z hz => by
      simp only [B0, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inr h))
    refine ⟨Q, ?_⟩
    rw [hQe]; simp only [Bool.false_eq_true, ↓reduceIte]; congr 1; ext e; simp [B0]
  · let B1 : PathPiece G := ⟨u, w, Walk.cons huv (Walk.cons hvw Walk.nil),
      by rw [Walk.isPath_def]; simp [huv.ne, hwu.ne.symm, hvw.ne], hwu.ne.symm⟩
    obtain ⟨Q, hQe⟩ := hmerge_B B1 rfl rfl (fun z hz => by
      simp only [B1, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h))
    refine ⟨Q, ?_⟩
    rw [hQe]; simp only [↓reduceIte]; congr 1; ext e
    simp only [B1, Walk.mem_edges_toSubgraph, Walk.edges_cons, Walk.edges_nil,
      List.mem_cons, List.not_mem_nil, or_false, Set.mem_insert_iff, Set.mem_singleton_iff]

/-- Top-level helper: lift ANY `IsPathListDecomp (bpC5bGraph G u v w) L'` into `G` with `≤ L'.length + 1` paths! -/
private lemma bpC5b_lift_decomp {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {u v w b₁ b₂ c₁ c₂ : V}
    (huv : G.Adj u v) (hvw : G.Adj v w) (hwu : G.Adj w u)
    (hno_v : ∀ z : V, G.Adj v z → z = u ∨ z = w)
    (hu_b1 : G.Adj u b₁) (hu_b2 : G.Adj u b₂) (hw_c1 : G.Adj w c₁) (hw_c2 : G.Adj w c₂)
    (hdisj_uw : ∀ z : V, z ≠ u → z ≠ v → z ≠ w → ¬(G.Adj u z ∧ G.Adj w z))
    (hb12 : b₁ ≠ b₂) (hc12 : c₁ ≠ c₂)
    (hb1c1 : b₁ ≠ c₁) (hb1c2 : b₁ ≠ c₂) (hb2c1 : b₂ ≠ c₁) (hb2c2 : b₂ ≠ c₂)
    (hb1_out : b₁ ≠ u ∧ b₁ ≠ v ∧ b₁ ≠ w) (hb2_out : b₂ ≠ u ∧ b₂ ≠ v ∧ b₂ ≠ w)
    (hc1_out : c₁ ≠ u ∧ c₁ ≠ v ∧ c₁ ≠ w) (hc2_out : c₂ ≠ u ∧ c₂ ≠ v ∧ c₂ ≠ w)
    (ht_nb : ∀ z : ({u, w}ᶜ : Set V), (bpC5bGraph G u v w).Adj ⟨v, by simp [huv.ne.symm, hvw.ne]⟩ z →
      z = ⟨b₁, by simp [hb1_out.1, hb1_out.2.2]⟩ ∨ z = ⟨b₂, by simp [hb2_out.1, hb2_out.2.2]⟩ ∨
      z = ⟨c₁, by simp [hc1_out.1, hc1_out.2.2]⟩ ∨ z = ⟨c₂, by simp [hc2_out.1, hc2_out.2.2]⟩)
    (L' : List (PathPiece (bpC5bGraph G u v w))) (hL' : IsPathListDecomp (bpC5bGraph G u v w) L') :
    ∃ L : List (PathPiece G), IsPathListDecomp G L ∧ L.length ≤ L'.length + 1 := by
  classical
  rcases hL' with ⟨hpd', hu'⟩
  have hvS : v ∈ ({u, w}ᶜ : Set V) := by simp [huv.ne.symm, hvw.ne]
  let t : ({u, w}ᶜ : Set V) := ⟨v, hvS⟩
  let b1S : ({u, w}ᶜ : Set V) := ⟨b₁, by simp [hb1_out.1, hb1_out.2.2]⟩
  let b2S : ({u, w}ᶜ : Set V) := ⟨b₂, by simp [hb2_out.1, hb2_out.2.2]⟩
  let c1S : ({u, w}ᶜ : Set V) := ⟨c₁, by simp [hc1_out.1, hc1_out.2.2]⟩
  let c2S : ({u, w}ᶜ : Set V) := ⟨c₂, by simp [hc2_out.1, hc2_out.2.2]⟩
  obtain ⟨hmapE_inj, hmapE_img⟩ := bpC5bMapE_props G huv hvw hwu hno_v hdisj_uw
  let IsBEdge : PathPiece (bpC5bGraph G u v w) → Prop := fun P => s(t, b1S) ∈ P.walk.edges ∨ s(t, b2S) ∈ P.walk.edges
  let IsCEdge : PathPiece (bpC5bGraph G u v w) → Prop := fun P => s(t, c1S) ∈ P.walk.edges ∨ s(t, c2S) ∈ P.walk.edges
  have hlift_noncross : ∀ (P : PathPiece (bpC5bGraph G u v w)), ¬(IsBEdge P ∧ IsCEdge P) →
      ∃ Q : PathPiece G,
        Q.walk.toSubgraph.edgeSet = (bpC5bMapE G u v w) '' P.walk.toSubgraph.edgeSet ∧
        (IsBEdge P → u ∈ Q.walk.support) := by
    intro P hnc
    by_cases hC : IsCEdge P
    · have hnotB : ¬IsBEdge P := fun hB => hnc ⟨hB, hC⟩
      obtain ⟨Q, hQe, _, _, _, _⟩ := bpC5b_lift_hom_path G huv hvw w (Or.inr rfl) P (fun z _ hz => by
        rcases ht_nb z (Walk.adj_of_mem_edges P.walk hz) with rfl | rfl | rfl | rfl
        · exact absurd (Or.inl hz) hnotB
        · exact absurd (Or.inr hz) hnotB
        · exact ⟨hw_c1, fun h => absurd h hwu.ne, fun _ h => hdisj_uw c₁ hc1_out.1 hc1_out.2.1 hc1_out.2.2 ⟨h, hw_c1⟩⟩
        · exact ⟨hw_c2, fun h => absurd h hwu.ne, fun _ h => hdisj_uw c₂ hc2_out.1 hc2_out.2.1 hc2_out.2.2 ⟨h, hw_c2⟩⟩)
      exact ⟨Q, hQe, fun hB => absurd hB hnotB⟩
    · obtain ⟨Q, hQe, _, _, huQ, _⟩ := bpC5b_lift_hom_path G huv hvw u (Or.inl rfl) P (fun z _ hz => by
        rcases ht_nb z (Walk.adj_of_mem_edges P.walk hz) with rfl | rfl | rfl | rfl
        · exact ⟨hu_b1, fun _ => hu_b1, fun h => absurd h hwu.ne.symm⟩
        · exact ⟨hu_b2, fun _ => hu_b2, fun h => absurd h hwu.ne.symm⟩
        · exact absurd (Or.inl hz) hC
        · exact absurd (Or.inr hz) hC)
      refine ⟨Q, hQe, fun hB => huQ ?_⟩
      rcases hB with h1 | h2
      · exact Walk.fst_mem_support_of_mem_edges P.walk h1
      · exact Walk.fst_mem_support_of_mem_edges P.walk h2
  by_cases hhas_cross : ∃ P₁ ∈ L', IsBEdge P₁ ∧ IsCEdge P₁
  · obtain ⟨P₁, hP1L, hP1_B, hP1_C⟩ := hhas_cross
    have hb12S : b1S ≠ b2S := fun h => hb12 (congrArg Subtype.val h)
    have hc12S : c1S ≠ c2S := fun h => hc12 (congrArg Subtype.val h)
    have hnot_both_B : ¬(s(t, b1S) ∈ P₁.walk.edges ∧ s(t, b2S) ∈ P₁.walk.edges) := by
      rintro ⟨h1, h2⟩
      rcases hP1_C with h3 | h3
      · exact path_no_three_edges_at P₁ hb12S (fun h => hb1c1 (congrArg Subtype.val h)) (fun h => hb2c1 (congrArg Subtype.val h)) h1 h2 h3
      · exact path_no_three_edges_at P₁ hb12S (fun h => hb1c2 (congrArg Subtype.val h)) (fun h => hb2c2 (congrArg Subtype.val h)) h1 h2 h3
    have hnot_both_C : ¬(s(t, c1S) ∈ P₁.walk.edges ∧ s(t, c2S) ∈ P₁.walk.edges) := by
      rintro ⟨h1, h2⟩
      rcases hP1_B with h3 | h3
      · exact path_no_three_edges_at P₁ hc12S (fun h => hb1c1 (congrArg Subtype.val h).symm) (fun h => hb1c2 (congrArg Subtype.val h).symm) h1 h2 h3
      · exact path_no_three_edges_at P₁ hc12S (fun h => hb2c1 (congrArg Subtype.val h).symm) (fun h => hb2c2 (congrArg Subtype.val h).symm) h1 h2 h3
    obtain ⟨bA, bB, hbAB_set, hP1_bA, hP1_nbB⟩ : ∃ bA bB : ({u, w}ᶜ : Set V),
        ({bA, bB} : Finset ({u, w}ᶜ : Set V)) = {b1S, b2S} ∧ s(t, bA) ∈ P₁.walk.edges ∧ s(t, bB) ∉ P₁.walk.edges := by
      rcases hP1_B with h1 | h2
      · exact ⟨b1S, b2S, rfl, h1, fun h2 => hnot_both_B ⟨h1, h2⟩⟩
      · exact ⟨b2S, b1S, Finset.pair_comm _ _, h2, fun h1 => hnot_both_B ⟨h1, h2⟩⟩
    obtain ⟨cA, cB, hcAB_set, hP1_cA, hP1_ncB⟩ : ∃ cA cB : ({u, w}ᶜ : Set V),
        ({cA, cB} : Finset ({u, w}ᶜ : Set V)) = {c1S, c2S} ∧ s(t, cA) ∈ P₁.walk.edges ∧ s(t, cB) ∉ P₁.walk.edges := by
      rcases hP1_C with h1 | h2
      · exact ⟨c1S, c2S, rfl, h1, fun h2 => hnot_both_C ⟨h1, h2⟩⟩
      · exact ⟨c2S, c1S, Finset.pair_comm _ _, h2, fun h1 => hnot_both_C ⟨h1, h2⟩⟩
    have hbB_adj : (bpC5bGraph G u v w).Adj t bB := by
      have hm : bB ∈ ({b1S, b2S} : Finset ({u, w}ᶜ : Set V)) := hbAB_set ▸ by simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with rfl | rfl
      · exact Or.inr (Or.inl ⟨rfl, hb1_out.2.1, Or.inl hu_b1⟩)
      · exact Or.inr (Or.inl ⟨rfl, hb2_out.2.1, Or.inl hu_b2⟩)
    have hcB_adj : (bpC5bGraph G u v w).Adj t cB := by
      have hm : cB ∈ ({c1S, c2S} : Finset ({u, w}ᶜ : Set V)) := hcAB_set ▸ by simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with rfl | rfl
      · exact Or.inr (Or.inl ⟨rfl, hc1_out.2.1, Or.inr hw_c1⟩)
      · exact Or.inr (Or.inl ⟨rfl, hc2_out.2.1, Or.inr hw_c2⟩)
    obtain ⟨P_b, hPbL, hPb_e⟩ := (mem_edgeUnion_iff'' L' s(t, bB)).mp (hu'.symm ▸ hbB_adj)
    obtain ⟨P_c, hPcL, hPc_e⟩ := (mem_edgeUnion_iff'' L' s(t, cB)).mp (hu'.symm ▸ hcB_adj)
    have hPb_ne_P1 : P_b ≠ P₁ := fun h => hP1_nbB (h ▸ (Walk.mem_edges_toSubgraph _).mp hPb_e)
    have hPc_ne_P1 : P_c ≠ P₁ := fun h => hP1_ncB (h ▸ (Walk.mem_edges_toSubgraph _).mp hPc_e)
    have hdisj_L' : ∀ Q₁ ∈ L', ∀ Q₂ ∈ L', Q₁ ≠ Q₂ → Disjoint Q₁.walk.toSubgraph.edgeSet Q₂.walk.toSubgraph.edgeSet :=
      pairwiseEdgeDisj_forall hpd'
    have ht_nb_AB : ∀ z : ({u, w}ᶜ : Set V), (bpC5bGraph G u v w).Adj t z → z = bA ∨ z = bB ∨ z = cA ∨ z = cB := by
      intro z htz
      rcases ht_nb z htz with h | h | h | h
      · have hm : z ∈ ({bA, bB} : Finset ({u, w}ᶜ : Set V)) := by rw [hbAB_set, h]; simp [b1S]
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with rfl | rfl; exact Or.inl rfl; exact Or.inr (Or.inl rfl)
      · have hm : z ∈ ({bA, bB} : Finset ({u, w}ᶜ : Set V)) := by rw [hbAB_set, h]; simp [b2S]
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with rfl | rfl; exact Or.inl rfl; exact Or.inr (Or.inl rfl)
      · have hm : z ∈ ({cA, cB} : Finset ({u, w}ᶜ : Set V)) := by rw [hcAB_set, h]; simp [c1S]
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with rfl | rfl; exact Or.inr (Or.inr (Or.inl rfl)); exact Or.inr (Or.inr (Or.inr rfl))
      · have hm : z ∈ ({cA, cB} : Finset ({u, w}ᶜ : Set V)) := by rw [hcAB_set, h]; simp [c2S]
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with rfl | rfl; exact Or.inr (Or.inr (Or.inl rfl)); exact Or.inr (Or.inr (Or.inr rfl))
    have hother_no_t : ∀ Q ∈ L', Q ≠ P₁ → Q ≠ P_b → Q ≠ P_c → ∀ z, s(t, z) ∉ Q.walk.edges := by
      intro Q hQL hQ1 hQb hQc z hz
      have hz' : s(t, z) ∈ Q.walk.toSubgraph.edgeSet := (Walk.mem_edges_toSubgraph _).mpr hz
      rcases ht_nb_AB z (Walk.adj_of_mem_edges Q.walk hz) with rfl | rfl | rfl | rfl
      · exact Set.disjoint_left.mp (hdisj_L' Q hQL P₁ hP1L hQ1) hz' ((Walk.mem_edges_toSubgraph _).mpr hP1_bA)
      · exact Set.disjoint_left.mp (hdisj_L' Q hQL P_b hPbL hQb) hz' hPb_e
      · exact Set.disjoint_left.mp (hdisj_L' Q hQL P₁ hP1L hQ1) hz' ((Walk.mem_edges_toSubgraph _).mpr hP1_cA)
      · exact Set.disjoint_left.mp (hdisj_L' Q hQL P_c hPcL hQc) hz' hPc_e
    obtain ⟨Q₁, hQ1_e⟩ := bpC5b_lift_cross_path G huv hvw hwu hu_b1 hu_b2 hw_c1 hw_c2 hdisj_uw
      hb1c1 hb1c2 hb2c1 hb2c2 hb1_out hb2_out hc1_out hc2_out P₁ hP1_B hP1_C false
    simp only [Bool.false_eq_true, ↓reduceIte] at hQ1_e
    have hbuild_from_map : ∀ (f_extra : PathPiece (bpC5bGraph G u v w) → Set (Sym2 V))
        (hlift_all : ∀ Q ∈ L', ∃ R : PathPiece G, R.walk.toSubgraph.edgeSet = ((bpC5bMapE G u v w) '' Q.walk.toSubgraph.edgeSet) ∪ f_extra Q)
        (hex_sub : ∀ Q ∈ L', f_extra Q ⊆ {s(u, v), s(v, w), s(w, u)})
        (hex_disj : ∀ Q₁ ∈ L', ∀ Q₂ ∈ L', Q₁ ≠ Q₂ → Disjoint (f_extra Q₁) (f_extra Q₂))
        (hex_cov : (⋃ Q ∈ L', f_extra Q) = {s(u, v), s(v, w), s(w, u)}),
        ∃ L : List (PathPiece G), IsPathListDecomp G L ∧ L.length = L'.length := by
      intro f_extra hlift_all hex_sub hex_disj hex_cov
      let g : PathPiece (bpC5bGraph G u v w) → PathPiece G := fun Q =>
        if hQ : Q ∈ L' then Classical.choose (hlift_all Q hQ) else Q₁
      have hg_e : ∀ Q, (hQ : Q ∈ L') → (g Q).walk.toSubgraph.edgeSet = ((bpC5bMapE G u v w) '' Q.walk.toSubgraph.edgeSet) ∪ f_extra Q := by
        intro Q hQ; dsimp only [g]; rw [dif_pos hQ]; exact Classical.choose_spec (hlift_all Q hQ)
      have hT_disj_mapE : ∀ Q ∈ L', Disjoint ((bpC5bMapE G u v w) '' Q.walk.toSubgraph.edgeSet) {s(u, v), s(v, w), s(w, u)} := by
        intro Q _
        rw [Set.disjoint_left]; intro e he1 heT
        have he_img : e ∈ (bpC5bMapE G u v w) '' (bpC5bGraph G u v w).edgeSet := Set.image_mono Q.walk.toSubgraph.edgeSet_subset he1
        rw [hmapE_img] at he_img; exact he_img.2 heT
      have hne_of_disj : ∀ (A B : PathPiece (bpC5bGraph G u v w)), Disjoint A.walk.toSubgraph.edgeSet B.walk.toSubgraph.edgeSet → A ≠ B := by
        intro A B hAB heq; subst heq
        rcases A with ⟨a1, a2, wa, _, hnea⟩; dsimp only at hAB
        cases wa with
        | nil => exact hnea rfl
        | @cons _ z _ haz w' =>
          have hm : s(a1, z) ∈ (Walk.cons haz w').toSubgraph.edgeSet := by simp
          exact Set.disjoint_left.mp hAB hm hm
      have hpd_g : PairwiseEdgeDisj (L'.map g) := by
        rw [PairwiseEdgeDisj, List.pairwise_map]
        refine List.Pairwise.imp_of_mem (fun {A B} hAL hBL hAB => ?_) hpd'
        have hAB_ne : A ≠ B := hne_of_disj A B hAB
        rw [hg_e A hAL, hg_e B hBL, Set.disjoint_union_left, Set.disjoint_union_right, Set.disjoint_union_right]
        refine ⟨⟨?_, Disjoint.mono_right (hex_sub B hBL) (hT_disj_mapE A hAL)⟩,
          ⟨(Disjoint.mono_right (hex_sub A hAL) (hT_disj_mapE B hBL)).symm, hex_disj A hAL B hBL hAB_ne⟩⟩
        rw [Set.disjoint_left]; rintro e ⟨e1, he1, rfl⟩ ⟨e2, he2, heq⟩
        have he12 : e1 = e2 := hmapE_inj (A.walk.toSubgraph.edgeSet_subset he1) (B.walk.toSubgraph.edgeSet_subset he2) heq.symm
        exact Set.disjoint_left.mp hAB he1 (he12 ▸ he2)
      have hu_g : edgeUnion (L'.map g) = G.edgeSet := by
        ext e; simp only [mem_edgeUnion_iff'', List.mem_map]
        constructor
        · rintro ⟨R, ⟨Q, hQL, rfl⟩, heR⟩
          rw [hg_e Q hQL] at heR
          rcases heR with heM | heT
          · have hm : e ∈ (bpC5bMapE G u v w) '' (bpC5bGraph G u v w).edgeSet := Set.image_mono Q.walk.toSubgraph.edgeSet_subset heM
            rw [hmapE_img] at hm; exact hm.1
          · have hm := hex_sub Q hQL heT
            simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hm
            rcases hm with rfl | rfl | rfl; exact huv; exact hvw; exact hwu
        · intro heG
          by_cases heT : e ∈ ({s(u, v), s(v, w), s(w, u)} : Set (Sym2 V))
          · rw [← hex_cov, Set.mem_iUnion] at heT
            rcases heT with ⟨Q, heT'⟩; rw [Set.mem_iUnion] at heT'; rcases heT' with ⟨hQL, heQ⟩
            exact ⟨g Q, ⟨Q, hQL, rfl⟩, by rw [hg_e Q hQL]; exact Or.inr heQ⟩
          · have hm : e ∈ (bpC5bMapE G u v w) '' (bpC5bGraph G u v w).edgeSet := by rw [hmapE_img]; exact ⟨heG, heT⟩
            rcases hm with ⟨e₀, he₀, rfl⟩
            rw [← hu', mem_edgeUnion_iff''] at he₀; rcases he₀ with ⟨Q, hQL, heQ⟩
            exact ⟨g Q, ⟨Q, hQL, rfl⟩, by rw [hg_e Q hQL]; exact Or.inl ⟨e₀, heQ, rfl⟩⟩
      exact ⟨L'.map g, ⟨hpd_g, hu_g⟩, List.length_map _⟩
    by_cases hPbc : P_b = P_c
    · subst hPbc
      have hPb_B : IsBEdge P_b := by
        have hm : bB ∈ ({b1S, b2S} : Finset ({u, w}ᶜ : Set V)) := hbAB_set ▸ by simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with rfl | rfl
        · exact Or.inl ((Walk.mem_edges_toSubgraph _).mp hPb_e)
        · exact Or.inr ((Walk.mem_edges_toSubgraph _).mp hPb_e)
      have hPb_C : IsCEdge P_b := by
        have hm : cB ∈ ({c1S, c2S} : Finset ({u, w}ᶜ : Set V)) := hcAB_set ▸ by simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with rfl | rfl
        · exact Or.inl ((Walk.mem_edges_toSubgraph _).mp hPc_e)
        · exact Or.inr ((Walk.mem_edges_toSubgraph _).mp hPc_e)
      obtain ⟨Q₂, hQ2_e⟩ := bpC5b_lift_cross_path G huv hvw hwu hu_b1 hu_b2 hw_c1 hw_c2 hdisj_uw
        hb1c1 hb1c2 hb2c1 hb2c2 hb1_out hb2_out hc1_out hc2_out P_b hPb_B hPb_C true
      simp only [↓reduceIte] at hQ2_e
      let f_ex : PathPiece (bpC5bGraph G u v w) → Set (Sym2 V) := fun Q =>
        if Q = P₁ then {s(w, u)} else if Q = P_b then {s(u, v), s(v, w)} else ∅
      obtain ⟨L, hL, hlen⟩ := hbuild_from_map f_ex
        (fun Q hQL => by
          by_cases h1 : Q = P₁
          · subst h1; refine ⟨Q₁, ?_⟩; simp only [f_ex, ↓reduceIte, hQ1_e, Sym2.eq_swap]
          · by_cases h2 : Q = P_b
            · subst h2; refine ⟨Q₂, ?_⟩; simp only [f_ex, h1, ↓reduceIte, hQ2_e]
            · have hno : ∀ z, s(t, z) ∉ Q.walk.edges := hother_no_t Q hQL h1 h2 h2
              obtain ⟨R, hRe, _⟩ := hlift_noncross Q (fun ⟨hB, _⟩ => by rcases hB with h | h <;> exact hno _ h)
              exact ⟨R, by simp only [f_ex, h1, h2, ↓reduceIte, Set.union_empty, hRe]⟩)
        (fun Q _ => by
          simp only [f_ex]; split_ifs <;> intro e he
          · rw [Set.mem_singleton_iff.mp he]; exact Or.inr (Or.inr rfl)
          · rcases he with rfl | rfl; exact Or.inl rfl; exact Or.inr (Or.inl rfl)
          · exact absurd he (Set.notMem_empty _))
        (fun A _ B _ hAB => by
          have hwu_uv : s(w, u) ≠ s(u, v) := sym2_ne'' (Or.inl hwu.ne) (Or.inl hvw.ne.symm)
          have hwu_vw : s(w, u) ≠ s(v, w) := sym2_ne'' (Or.inl hvw.ne.symm) (Or.inr huv.ne)
          simp only [f_ex]; split_ifs with hA1 hB1 hB2 hA2 hB1' hB2'
          · exact absurd (hA1.trans hB1.symm) hAB
          · rw [Set.disjoint_left]; intro e h1 h2; rw [Set.mem_singleton_iff.mp h1] at h2
            rcases h2 with h | h; exact hwu_uv h; exact hwu_vw h
          · simp
          · rw [Set.disjoint_left]; intro e h1 h2; rw [Set.mem_singleton_iff.mp h2] at h1
            rcases h1 with h | h; exact hwu_uv h; exact hwu_vw h
          · exact absurd (hA2.trans hB2'.symm) hAB
          · simp
          · simp
          · simp
          · simp)
        (by
          ext e; simp only [Set.mem_iUnion, exists_prop, Set.mem_insert_iff, Set.mem_singleton_iff, f_ex]
          constructor
          · rintro ⟨Q, _, he⟩; split_ifs at he
            · exact Or.inr (Or.inr he)
            · rcases he with rfl | rfl; exact Or.inl rfl; exact Or.inr (Or.inl rfl)
            · exact absurd he (Set.notMem_empty _)
          · rintro (rfl | rfl | rfl)
            · exact ⟨P_b, hPbL, by simp [hPb_ne_P1]⟩
            · exact ⟨P_b, hPbL, by simp [hPb_ne_P1]⟩
            · exact ⟨P₁, hP1L, by simp⟩)
      exact ⟨L, hL, by omega⟩
    · have hPb_only : ∀ z, s(t, z) ∈ P_b.walk.edges → z = bB := by
        intro z hz
        have hz' : s(t, z) ∈ P_b.walk.toSubgraph.edgeSet := (Walk.mem_edges_toSubgraph _).mpr hz
        rcases ht_nb_AB z (Walk.adj_of_mem_edges P_b.walk hz) with rfl | rfl | rfl | rfl
        · exact absurd ((Walk.mem_edges_toSubgraph _).mpr hP1_bA) (Set.disjoint_left.mp (hdisj_L' P_b hPbL P₁ hP1L hPb_ne_P1) hz')
        · rfl
        · exact absurd ((Walk.mem_edges_toSubgraph _).mpr hP1_cA) (Set.disjoint_left.mp (hdisj_L' P_b hPbL P₁ hP1L hPb_ne_P1) hz')
        · exact absurd hPc_e (Set.disjoint_left.mp (hdisj_L' P_b hPbL P_c hPcL hPbc) hz')
      have hPc_only : ∀ z, s(t, z) ∈ P_c.walk.edges → z = cB := by
        intro z hz
        have hz' : s(t, z) ∈ P_c.walk.toSubgraph.edgeSet := (Walk.mem_edges_toSubgraph _).mpr hz
        rcases ht_nb_AB z (Walk.adj_of_mem_edges P_c.walk hz) with rfl | rfl | rfl | rfl
        · exact absurd ((Walk.mem_edges_toSubgraph _).mpr hP1_bA) (Set.disjoint_left.mp (hdisj_L' P_c hPcL P₁ hP1L hPc_ne_P1) hz')
        · exact absurd hPb_e (Set.disjoint_left.mp (hdisj_L' P_c hPcL P_b hPbL (Ne.symm hPbc)) hz')
        · exact absurd ((Walk.mem_edges_toSubgraph _).mpr hP1_cA) (Set.disjoint_left.mp (hdisj_L' P_c hPcL P₁ hP1L hPc_ne_P1) hz')
        · rfl
      have hPb_end := path_end_of_unique_edge P_b (Walk.fst_mem_support_of_mem_edges P_b.walk ((Walk.mem_edges_toSubgraph _).mp hPb_e)) hPb_only
      have hPc_end := path_end_of_unique_edge P_c (Walk.fst_mem_support_of_mem_edges P_c.walk ((Walk.mem_edges_toSubgraph _).mp hPc_e)) hPc_only
      obtain ⟨Pb', hPb'_fst, hPb'_e, _⟩ := orient_fst P_b hPb_end
      have hbB_u : G.Adj u bB.1 := by
        have hm : bB ∈ ({b1S, b2S} : Finset ({u, w}ᶜ : Set V)) := hbAB_set ▸ by simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with rfl | rfl; exact hu_b1; exact hu_b2
      obtain ⟨Qb, hQb_e, hQb_fst, _, _, hQb_supp⟩ := bpC5b_lift_hom_path G huv hvw u (Or.inl rfl) Pb'
        (fun z _ hz => by
          have hz' : z = bB := hPb_only z ((Walk.mem_edges_toSubgraph _).mp (hPb'_e ▸ (Walk.mem_edges_toSubgraph _).mpr hz))
          subst hz'; exact ⟨hbB_u, fun _ => hbB_u, fun h => absurd h hwu.ne.symm⟩)
      let Euv : PathPiece G := ⟨u, v, Walk.cons huv Walk.nil, by rw [Walk.isPath_def]; simp [huv.ne], huv.ne⟩
      have hQb_meet_uv : ∀ z, z ∈ Qb.walk.support → z ∈ Euv.walk.support → z = u := by
        intro z hz1 hz2
        rcases hQb_supp z hz1 with rfl | ⟨q, _, hqt, rfl⟩
        · rfl
        · simp only [Euv, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hz2
          rcases hz2 with h | h; exact absurd (by simp [h]) q.2; exact absurd (Subtype.ext h) hqt
      obtain ⟨Qb_ext, hQb_ext_e, _, _, _⟩ := merge_fst Qb Euv (hQb_fst hPb'_fst) rfl hQb_meet_uv
      have hQb_final : Qb_ext.walk.toSubgraph.edgeSet = ((bpC5bMapE G u v w) '' P_b.walk.toSubgraph.edgeSet) ∪ {s(u, v)} := by
        rw [hQb_ext_e, hQb_e, hPb'_e]; congr 1; ext e; simp [Euv]
      obtain ⟨Pc', hPc'_fst, hPc'_e, _⟩ := orient_fst P_c hPc_end
      have hcB_w : G.Adj w cB.1 ∧ ¬G.Adj u cB.1 := by
        have hm : cB ∈ ({c1S, c2S} : Finset ({u, w}ᶜ : Set V)) := hcAB_set ▸ by simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with rfl | rfl
        · exact ⟨hw_c1, fun h => hdisj_uw c₁ hc1_out.1 hc1_out.2.1 hc1_out.2.2 ⟨h, hw_c1⟩⟩
        · exact ⟨hw_c2, fun h => hdisj_uw c₂ hc2_out.1 hc2_out.2.1 hc2_out.2.2 ⟨h, hw_c2⟩⟩
      obtain ⟨Qc, hQc_e, hQc_fst, _, _, hQc_supp⟩ := bpC5b_lift_hom_path G huv hvw w (Or.inr rfl) Pc'
        (fun z _ hz => by
          have hz' : z = cB := hPc_only z ((Walk.mem_edges_toSubgraph _).mp (hPc'_e ▸ (Walk.mem_edges_toSubgraph _).mpr hz))
          subst hz'; exact ⟨hcB_w.1, fun h => absurd h hwu.ne, fun _ => hcB_w.2⟩)
      let Ewv : PathPiece G := ⟨w, v, Walk.cons hvw.symm Walk.nil, by rw [Walk.isPath_def]; simp [hvw.ne.symm], hvw.ne.symm⟩
      have hQc_meet_wv : ∀ z, z ∈ Qc.walk.support → z ∈ Ewv.walk.support → z = w := by
        intro z hz1 hz2
        rcases hQc_supp z hz1 with rfl | ⟨q, _, hqt, rfl⟩
        · rfl
        · simp only [Ewv, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hz2
          rcases hz2 with h | h; exact absurd (by simp [h]) q.2; exact absurd (Subtype.ext h) hqt
      obtain ⟨Qc_ext, hQc_ext_e, _, _, _⟩ := merge_fst Qc Ewv (hQc_fst hPc'_fst) rfl hQc_meet_wv
      have hQc_final : Qc_ext.walk.toSubgraph.edgeSet = ((bpC5bMapE G u v w) '' P_c.walk.toSubgraph.edgeSet) ∪ {s(v, w)} := by
        rw [hQc_ext_e, hQc_e, hPc'_e]; congr 1; ext e; simp [Ewv, Sym2.eq_swap]
      let f_ex : PathPiece (bpC5bGraph G u v w) → Set (Sym2 V) := fun Q =>
        if Q = P₁ then {s(w, u)} else if Q = P_b then {s(u, v)} else if Q = P_c then {s(v, w)} else ∅
      obtain ⟨L, hL, hlen⟩ := hbuild_from_map f_ex
        (fun Q hQL => by
          by_cases h1 : Q = P₁
          · subst h1; refine ⟨Q₁, ?_⟩; simp only [f_ex, ↓reduceIte, hQ1_e, Sym2.eq_swap]
          · by_cases h2 : Q = P_b
            · subst h2; refine ⟨Qb_ext, ?_⟩; simp only [f_ex, h1, ↓reduceIte, hQb_final]
            · by_cases h3 : Q = P_c
              · subst h3; refine ⟨Qc_ext, ?_⟩; simp only [f_ex, h1, h2, ↓reduceIte, hQc_final]
              · have hno : ∀ z, s(t, z) ∉ Q.walk.edges := hother_no_t Q hQL h1 h2 h3
                obtain ⟨R, hRe, _⟩ := hlift_noncross Q (fun ⟨hB, _⟩ => by rcases hB with h | h <;> exact hno _ h)
                exact ⟨R, by simp only [f_ex, h1, h2, h3, ↓reduceIte, Set.union_empty, hRe]⟩)
        (fun Q _ => by
          simp only [f_ex]; split_ifs <;> intro e he
          · rw [Set.mem_singleton_iff.mp he]; exact Or.inr (Or.inr rfl)
          · rw [Set.mem_singleton_iff.mp he]; exact Or.inl rfl
          · rw [Set.mem_singleton_iff.mp he]; exact Or.inr (Or.inl rfl)
          · exact absurd he (Set.notMem_empty _))
        (fun A _ B _ hAB => by
          have hwu_uv : s(w, u) ≠ s(u, v) := sym2_ne'' (Or.inl hwu.ne) (Or.inl hvw.ne.symm)
          have hwu_vw : s(w, u) ≠ s(v, w) := sym2_ne'' (Or.inl hvw.ne.symm) (Or.inr huv.ne)
          have huv_vw : s(u, v) ≠ s(v, w) := sym2_ne'' (Or.inl huv.ne) (Or.inl hwu.ne.symm)
          simp only [f_ex]; split_ifs with hA1 hB1 hB2 hB3 hA2 hB1' hB2' hB3' hA3 hB1'' hB2'' hB3''
          all_goals
            first
            | exact absurd (hA1.trans hB1.symm) hAB
            | exact absurd (hA2.trans hB2'.symm) hAB
            | exact absurd (hA3.trans hB3''.symm) hAB
            | (simp; done)
            | (rw [Set.disjoint_singleton]; exact hwu_uv)
            | (rw [Set.disjoint_singleton]; exact hwu_uv.symm)
            | (rw [Set.disjoint_singleton]; exact hwu_vw)
            | (rw [Set.disjoint_singleton]; exact hwu_vw.symm)
            | (rw [Set.disjoint_singleton]; exact huv_vw)
            | (rw [Set.disjoint_singleton]; exact huv_vw.symm))
        (by
          ext e; simp only [Set.mem_iUnion, exists_prop, Set.mem_insert_iff, Set.mem_singleton_iff, f_ex]
          constructor
          · rintro ⟨Q, _, he⟩; split_ifs at he
            · exact Or.inr (Or.inr he)
            · exact Or.inl he
            · exact Or.inr (Or.inl he)
            · exact absurd he (Set.notMem_empty _)
          · rintro (rfl | rfl | rfl)
            · exact ⟨P_b, hPbL, by simp [hPb_ne_P1]⟩
            · exact ⟨P_c, hPcL, by simp [hPc_ne_P1, Ne.symm hPbc]⟩
            · exact ⟨P₁, hP1L, by simp⟩)
      exact ⟨L, hL, by omega⟩
  · have hno_cross : ∀ Q ∈ L', ¬(IsBEdge Q ∧ IsCEdge Q) := fun Q hQ h => hhas_cross ⟨Q, hQ, h⟩
    let g : PathPiece (bpC5bGraph G u v w) → PathPiece G := fun Q =>
      if hQ : Q ∈ L' then Classical.choose (hlift_noncross Q (hno_cross Q hQ))
      else ⟨u, v, Walk.cons huv Walk.nil, by rw [Walk.isPath_def]; simp [huv.ne], huv.ne⟩
    have hg_spec : ∀ Q (hQ : Q ∈ L'),
        (g Q).walk.toSubgraph.edgeSet = (bpC5bMapE G u v w) '' Q.walk.toSubgraph.edgeSet ∧
        (IsBEdge Q → u ∈ (g Q).walk.support) := by
      intro Q hQ; dsimp only [g]; rw [dif_pos hQ]; exact Classical.choose_spec (hlift_noncross Q (hno_cross Q hQ))
    let L_G : List (PathPiece G) := L'.map g
    have hLG_pd : PairwiseEdgeDisj L_G := by
      rw [PairwiseEdgeDisj, List.pairwise_map]
      refine List.Pairwise.imp_of_mem (fun {A B} hAL hBL hAB => ?_) hpd'
      rw [(hg_spec A hAL).1, (hg_spec B hBL).1, Set.disjoint_left]
      rintro e ⟨e1, he1, rfl⟩ ⟨e2, he2, heq⟩
      have he12 := hmapE_inj (A.walk.toSubgraph.edgeSet_subset he1) (B.walk.toSubgraph.edgeSet_subset he2) heq.symm
      exact Set.disjoint_left.mp hAB he1 (he12 ▸ he2)
    have hLG_u : edgeUnion L_G = G.edgeSet \ {s(u, v), s(v, w), s(w, u)} := by
      rw [← hmapE_img, ← hu']
      ext e; simp only [L_G, mem_edgeUnion_iff'', List.mem_map, Set.mem_image]
      constructor
      · rintro ⟨R, ⟨Q, hQL, rfl⟩, heR⟩
        rw [(hg_spec Q hQL).1] at heR; rcases heR with ⟨e₀, he₀, rfl⟩
        exact ⟨e₀, ⟨Q, hQL, he₀⟩, rfl⟩
      · rintro ⟨e₀, ⟨Q, hQL, he₀⟩, rfl⟩
        exact ⟨g Q, ⟨Q, hQL, rfl⟩, by rw [(hg_spec Q hQL).1]; exact ⟨e₀, he₀, rfl⟩⟩
    have htb1 : (bpC5bGraph G u v w).Adj t b1S := Or.inr (Or.inl ⟨rfl, hb1_out.2.1, Or.inl hu_b1⟩)
    obtain ⟨P_u, hPuL, hPu_e⟩ := (mem_edgeUnion_iff'' L' s(t, b1S)).mp (hu'.symm ▸ htb1)
    have hu_in_g : u ∈ (g P_u).walk.support :=
      (hg_spec P_u hPuL).2 (Or.inl ((Walk.mem_edges_toSubgraph _).mp hPu_e))
    let T : G.Walk u u := Walk.cons huv (Walk.cons hvw (Walk.cons hwu Walk.nil))
    have hT_e : T.toSubgraph.edgeSet = {s(u, v), s(v, w), s(w, u)} := by ext e; simp [T]; tauto
    have hLG_disj_T : Disjoint (edgeUnion L_G) T.toSubgraph.edgeSet := by
      rw [hLG_u, hT_e]; exact Set.disjoint_sdiff_left
    have hPu_mem : g P_u ∈ L_G := List.mem_map.mpr ⟨P_u, hPuL, rfl⟩
    have hPT_disj : Disjoint (g P_u).walk.toSubgraph.edgeSet T.toSubgraph.edgeSet :=
      Disjoint.mono_left (fun e he => (mem_edgeUnion_iff'' L_G e).mpr ⟨g P_u, hPu_mem, he⟩) hLG_disj_T
    obtain ⟨_, R₁, R₂, h12, hcov_PT, _⟩ := triangle_absorb_any_path (g P_u) huv hvw hwu hPT_disj (Or.inl hu_in_g)
    obtain ⟨L₁, L₂, hLG_eq⟩ := List.append_of_mem hPu_mem
    have hM_pd : PairwiseEdgeDisj [R₁, R₂] := by
      rw [PairwiseEdgeDisj, List.pairwise_cons]
      exact ⟨fun Q hQ => by rw [List.mem_singleton.mp hQ]; exact h12, List.pairwise_singleton _ _⟩
    have hM_cov : edgeUnion [R₁, R₂] = (g P_u).walk.toSubgraph.edgeSet ∪ T.toSubgraph.edgeSet := by
      rw [← hcov_PT]; ext e; simp [edgeUnion]
    have hL_split := List.pairwise_append.mp (hLG_eq ▸ hLG_pd)
    have hP_L₂ := (List.pairwise_cons.mp hL_split.2.1).1
    have hL₂_pd := (List.pairwise_cons.mp hL_split.2.1).2
    have hL₁_P := fun Q hQ => hL_split.2.2 Q hQ (g P_u) (List.mem_cons_self ..)
    have hL₁_L₂ := fun Q₁ hQ₁ Q₂ hQ₂ => hL_split.2.2 Q₁ hQ₁ Q₂ (List.mem_cons_of_mem _ hQ₂)
    have hQ_disj_T : ∀ Q ∈ L_G, Disjoint Q.walk.toSubgraph.edgeSet T.toSubgraph.edgeSet :=
      fun Q hQ => Disjoint.mono_left (fun e he => (mem_edgeUnion_iff'' L_G e).mpr ⟨Q, hQ, he⟩) hLG_disj_T
    have hM_sub : ∀ R ∈ ([R₁, R₂] : List (PathPiece G)), R.walk.toSubgraph.edgeSet ⊆ (g P_u).walk.toSubgraph.edgeSet ∪ T.toSubgraph.edgeSet := by
      intro R hR e he; rw [← hM_cov, mem_edgeUnion_iff'']; exact ⟨R, hR, he⟩
    have hnew_pd : PairwiseEdgeDisj (L₁ ++ [R₁, R₂] ++ L₂) := by
      rw [PairwiseEdgeDisj, List.pairwise_append, List.pairwise_append]
      refine ⟨⟨hL_split.1, hM_pd, fun Q hQ R hR => Disjoint.mono_right (hM_sub R hR)
        (Set.disjoint_union_right.mpr ⟨hL₁_P Q hQ, hQ_disj_T Q (hLG_eq ▸ List.mem_append_left _ hQ)⟩)⟩,
        hL₂_pd, fun Q hQ R hR => ?_⟩
      rw [List.mem_append] at hQ
      rcases hQ with hQ1 | hQM
      · exact hL₁_L₂ Q hQ1 R hR
      · exact Disjoint.mono_left (hM_sub Q hQM)
          (Set.disjoint_union_left.mpr ⟨hP_L₂ R hR, (hQ_disj_T R (hLG_eq ▸ List.mem_append_right _ (List.mem_cons_of_mem _ hR))).symm⟩)
    have hnew_u : edgeUnion (L₁ ++ [R₁, R₂] ++ L₂) = G.edgeSet := by
      have hT_sub : T.toSubgraph.edgeSet ⊆ G.edgeSet := T.toSubgraph.edgeSet_subset
      have hEq_u : edgeUnion (L₁ ++ [R₁, R₂] ++ L₂) = edgeUnion L_G ∪ T.toSubgraph.edgeSet := by
        rw [hLG_eq]; ext e
        simp only [Set.mem_union, mem_edgeUnion_iff'', List.mem_append]
        constructor
        · rintro ⟨Q, (hQ1 | hQM) | hQ2, heQ⟩
          · exact Or.inl ⟨Q, Or.inl hQ1, heQ⟩
          · rcases hM_sub Q hQM heQ with h1 | h2
            · exact Or.inl ⟨g P_u, Or.inr (List.mem_cons_self ..), h1⟩
            · exact Or.inr h2
          · exact Or.inl ⟨Q, Or.inr (List.mem_cons_of_mem _ hQ2), heQ⟩
        · rintro (⟨Q, hQ1 | hQ2, heQ⟩ | hE)
          · exact ⟨Q, Or.inl (Or.inl hQ1), heQ⟩
          · rcases List.mem_cons.mp hQ2 with rfl | hQ2'
            · obtain ⟨R, hRM, heR⟩ := (mem_edgeUnion_iff'' [R₁, R₂] e).mp (hM_cov ▸ Or.inl heQ)
              exact ⟨R, Or.inl (Or.inr hRM), heR⟩
            · exact ⟨Q, Or.inr hQ2', heQ⟩
          · obtain ⟨R, hRM, heR⟩ := (mem_edgeUnion_iff'' [R₁, R₂] e).mp (hM_cov ▸ Or.inr hE)
            exact ⟨R, Or.inl (Or.inr hRM), heR⟩
      rw [hEq_u, hLG_u, hT_e, Set.sdiff_union_of_subset (hT_e ▸ hT_sub)]
    have hlen : (L₁ ++ [R₁, R₂] ++ L₂).length = L'.length + 1 := by
      have h1 : L_G.length = L'.length := List.length_map _
      have h2 : L_G.length = L₁.length + 1 + L₂.length := by rw [hLG_eq]; simp; omega
      simp; omega
    exact ⟨L₁ ++ [R₁, R₂] ++ L₂, ⟨hnew_pd, hnew_u⟩, by omega⟩

/-- **`C5b` Contraction Structural Properties & General Lift (`bp_C5b_lift`):**
Given a connected graph `G` with a `{2, 4, 4}` triangle `{u, v, w}` (`deg v = 2`,
`N(u) = {v, w, b₁, b₂}`, `N(w) = {u, v, c₁, c₂}` with `{b₁, b₂} ∩ {c₁, c₂} = ∅`):
Let `S := ({u, w}ᶜ : Set V)` and `H := bpC5bGraph G u v w`. Then:
1. `H` is connected, `Fintype.card S = Fintype.card V - 2`.
2. `H.degree ⟨v, hvS⟩ = 4`, and for every `z : S` with `z.1 ≠ v`, `H.degree z = G.degree z.1`!
3. If `IsBPException H`, then `Fintype.card V = 7` and `G` decomposes into `≤ 3 = Fintype.card V / 2` paths!
4. Given ANY `IsPathListDecomp H L'`, `G` decomposes into `L` with `L.length ≤ L'.length + 1`! -/
theorem bp_C5b_lift {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hconn : G.Connected)
    {u v w b₁ b₂ c₁ c₂ : V}
    (huv : G.Adj u v) (hvw : G.Adj v w) (hwu : G.Adj w u)
    (hv2 : G.degree v = 2)
    (hNu : G.neighborFinset u = {v, w, b₁, b₂})
    (hNw : G.neighborFinset w = {u, v, c₁, c₂})
    (hb12 : b₁ ≠ b₂) (hc12 : c₁ ≠ c₂)
    (hb1c1 : b₁ ≠ c₁) (hb1c2 : b₁ ≠ c₂) (hb2c1 : b₂ ≠ c₁) (hb2c2 : b₂ ≠ c₂)
    (hb1_out : b₁ ≠ u ∧ b₁ ≠ v ∧ b₁ ≠ w) (hb2_out : b₂ ≠ u ∧ b₂ ≠ v ∧ b₂ ≠ w)
    (hc1_out : c₁ ≠ u ∧ c₁ ≠ v ∧ c₁ ≠ w) (hc2_out : c₂ ≠ u ∧ c₂ ≠ v ∧ c₂ ≠ w) :
    let S : Set V := ({u, w}ᶜ : Set V)
    let H : SimpleGraph S := bpC5bGraph G u v w
    have hvS : v ∈ S := by simp [S, huv.ne.symm, hvw.ne]
    H.Connected ∧
    Fintype.card S = Fintype.card V - 2 ∧
    (∀ [DecidableRel H.Adj], H.degree ⟨v, hvS⟩ = 4 ∧ ∀ z : S, z.1 ≠ v → H.degree z = G.degree z.1) ∧
    (IsBPException H → ∃ L : List (PathPiece G), IsPathListDecomp G L ∧ L.length ≤ Fintype.card V / 2) ∧
    (∀ L' : List (PathPiece H), IsPathListDecomp H L' →
      ∃ L : List (PathPiece G), IsPathListDecomp G L ∧ L.length ≤ L'.length + 1) := by
  classical
  intro S H hvS
  let t : S := ⟨v, hvS⟩
  have hno_v : ∀ z : V, G.Adj v z → z = u ∨ z = w := by
    have hv_nb : G.neighborFinset v = {u, w} := by
      symm; refine Finset.eq_of_subset_of_card_le ?_ (by rw [Finset.card_pair hwu.ne.symm, card_neighborFinset_eq_degree, hv2])
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rw [mem_neighborFinset]; rcases hz with rfl | rfl; exact huv.symm; exact hvw
    intro z hz
    have hm : z ∈ ({u, w} : Finset V) := hv_nb ▸ (mem_neighborFinset G v z).mpr hz
    simpa only [Finset.mem_insert, Finset.mem_singleton] using hm
  have hu_b1 : G.Adj u b₁ := (mem_neighborFinset G u b₁).mp (hNu ▸ by simp)
  have hu_b2 : G.Adj u b₂ := (mem_neighborFinset G u b₂).mp (hNu ▸ by simp)
  have hw_c1 : G.Adj w c₁ := (mem_neighborFinset G w c₁).mp (hNw ▸ by simp)
  have hw_c2 : G.Adj w c₂ := (mem_neighborFinset G w c₂).mp (hNw ▸ by simp)
  have hu_nadj : ∀ z : V, G.Adj u z → z = v ∨ z = w ∨ z = b₁ ∨ z = b₂ := fun z hz => by
    have hm : z ∈ ({v, w, b₁, b₂} : Finset V) := hNu ▸ (mem_neighborFinset G u z).mpr hz
    simpa only [Finset.mem_insert, Finset.mem_singleton] using hm
  have hw_nadj : ∀ z : V, G.Adj w z → z = u ∨ z = v ∨ z = c₁ ∨ z = c₂ := fun z hz => by
    have hm : z ∈ ({u, v, c₁, c₂} : Finset V) := hNw ▸ (mem_neighborFinset G w z).mpr hz
    simpa only [Finset.mem_insert, Finset.mem_singleton] using hm
  have hdisj_uw : ∀ z : V, z ≠ u → z ≠ v → z ≠ w → ¬(G.Adj u z ∧ G.Adj w z) := by
    intro z hzu hzv hzw ⟨huz, hwz⟩
    rcases hu_nadj z huz with h | h | h | h
    · exact hzv h
    · exact hzw h
    · rcases hw_nadj z hwz with h' | h' | h' | h'
      · exact hzu h'
      · exact hzv h'
      · exact hb1c1 (h.symm.trans h')
      · exact hb1c2 (h.symm.trans h')
    · rcases hw_nadj z hwz with h' | h' | h' | h'
      · exact hzu h'
      · exact hzv h'
      · exact hb2c1 (h.symm.trans h')
      · exact hb2c2 (h.symm.trans h')
  have hb1S : b₁ ∈ S := by simp [S, hb1_out.1, hb1_out.2.2]
  have hb2S : b₂ ∈ S := by simp [S, hb2_out.1, hb2_out.2.2]
  have hc1S : c₁ ∈ S := by simp [S, hc1_out.1, hc1_out.2.2]
  have hc2S : c₂ ∈ S := by simp [S, hc2_out.1, hc2_out.2.2]
  -- 1. Connectedness of `H`
  have hH_conn : H.Connected := by
    have : Nonempty S := ⟨t⟩
    let proj : V → S := fun z => if hz : z ∈ S then ⟨z, hz⟩ else t
    have hproj_step : ∀ {a b : V}, G.Adj a b → proj a = proj b ∨ H.Adj (proj a) (proj b) := by
      intro a b hab
      by_cases ha : a ∈ S <;> by_cases hb : b ∈ S
      · simp only [proj, dif_pos ha, dif_pos hb]
        by_cases hav : a = v
        · subst hav; rcases hno_v b hab with rfl | rfl <;> exact absurd (by simp) hb
        · by_cases hbv : b = v
          · subst hbv; rcases hno_v a hab.symm with rfl | rfl <;> exact absurd (by simp) ha
          · exact Or.inr (Or.inl ⟨hav, hbv, hab⟩)
      · simp only [proj, dif_pos ha, dif_neg hb]
        by_cases hav : a = v
        · left; exact Subtype.ext hav
        · right; right; right
          have hb_uw : b = u ∨ b = w := by
            simp only [S, Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_not] at hb; exact hb
          exact ⟨rfl, hav, by rcases hb_uw with rfl | rfl; exact Or.inl hab.symm; exact Or.inr hab.symm⟩
      · simp only [proj, dif_neg ha, dif_pos hb]
        by_cases hbv : b = v
        · left; exact Subtype.ext hbv.symm
        · right; right; left
          have ha_uw : a = u ∨ a = w := by
            simp only [S, Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_not] at ha; exact ha
          exact ⟨rfl, hbv, by rcases ha_uw with rfl | rfl; exact Or.inl hab; exact Or.inr hab⟩
      · simp [proj, dif_neg ha, dif_neg hb]
    refine ⟨fun x y => ?_⟩
    obtain ⟨p⟩ := hconn x.1 y.1
    have hreach : ∀ {a b : V} (r : G.Walk a b), H.Reachable (proj a) (proj b) := by
      intro a b r; induction r with
      | nil => exact Reachable.refl _
      | @cons a c _ hac _ ih =>
        rcases hproj_step hac with heq | hadj
        · exact heq ▸ ih
        · exact (Adj.reachable hadj).trans ih
    have hx_eq : proj x.1 = x := by simp [proj, dif_pos x.2]
    have hy_eq : proj y.1 = y := by simp [proj, dif_pos y.2]
    exact hx_eq ▸ hy_eq ▸ hreach p
  -- 2. Cardinality `|S| = |V| - 2`
  have hS_card : Fintype.card S = Fintype.card V - 2 := by
    have h1 : Fintype.card S = (Finset.univ \ ({u, w} : Finset V)).card := by
      rw [Fintype.card_subtype]; congr 1; ext z; simp [S]
    rw [h1, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Finset.card_pair hwu.ne.symm]
  -- 3. Degrees in `H`
  have ht_nb : H.neighborFinset t = {⟨b₁, hb1S⟩, ⟨b₂, hb2S⟩, ⟨c₁, hc1S⟩, ⟨c₂, hc2S⟩} := by
    ext ⟨z, hz⟩
    simp only [mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton, Subtype.mk.injEq]
    constructor
    · intro htz
      rcases htz with ⟨h1, _, _⟩ | ⟨_, hzv, huw⟩ | ⟨_, h2, _⟩
      · exact absurd rfl h1
      · rcases huw with huz | hwz
        · rcases hu_nadj z huz with rfl | rfl | rfl | rfl
          · exact absurd rfl hzv
          · exact absurd (by simp) hz
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
        · rcases hw_nadj z hwz with rfl | rfl | rfl | rfl
          · exact absurd (by simp) hz
          · exact absurd rfl hzv
          · exact Or.inr (Or.inr (Or.inl rfl))
          · exact Or.inr (Or.inr (Or.inr rfl))
      · exact absurd rfl h2
    · rintro (rfl | rfl | rfl | rfl)
      · exact Or.inr (Or.inl ⟨rfl, hb1_out.2.1, Or.inl hu_b1⟩)
      · exact Or.inr (Or.inl ⟨rfl, hb2_out.2.1, Or.inl hu_b2⟩)
      · exact Or.inr (Or.inl ⟨rfl, hc1_out.2.1, Or.inr hw_c1⟩)
      · exact Or.inr (Or.inl ⟨rfl, hc2_out.2.1, Or.inr hw_c2⟩)
  have hdeg_t_cl : H.degree t = 4 := by
    rw [← card_neighborFinset_eq_degree, ht_nb]
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair]
    · intro h; exact hc12 (congrArg Subtype.val h)
    · simp [Subtype.mk.injEq, hb2c1, hb2c2]
    · simp [Subtype.mk.injEq, hb12, hb1c1, hb1c2]
  have hdeg_other_cl : ∀ z : S, z.1 ≠ v → H.degree z = G.degree z.1 := by
    intro ⟨z, hz⟩ hzv
    have hzu : z ≠ u := fun h => hz (by simp [h])
    have hzw : z ≠ w := fun h => hz (by simp [h])
    have hznv : ¬G.Adj v z := fun h => by rcases hno_v z h with rfl | rfl <;> exact hz (by simp)
    by_cases huz : G.Adj u z
    · have hnwz : ¬G.Adj w z := fun hwz => hdisj_uw z hzu hzv hzw ⟨huz, hwz⟩
      have hmap : (H.neighborFinset ⟨z, hz⟩).image (fun q : S => if q.1 = v then u else q.1) = G.neighborFinset z := by
        ext p; simp only [Finset.mem_image, mem_neighborFinset]
        constructor
        · rintro ⟨q, hzq, rfl⟩
          split_ifs with hqv
          · exact huz.symm
          · rcases hzq with ⟨_, _, hG⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩
            · exact hG
            · exact absurd h hzv
            · exact absurd h hqv
        · intro hzp
          by_cases hpu : p = u
          · subst p; exact ⟨t, Or.inr (Or.inr ⟨rfl, hzv, Or.inl huz⟩), by simp [t]⟩
          · have hpw : p ≠ w := fun h => hnwz (h ▸ hzp.symm)
            have hpv : p ≠ v := fun h => hznv (h ▸ hzp.symm)
            have hpS : p ∈ S := by simp [S, hpu, hpw]
            exact ⟨⟨p, hpS⟩, Or.inl ⟨hzv, hpv, hzp⟩, by simp [hpv]⟩
      rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree, ← hmap]
      symm; refine Finset.card_image_of_injOn (fun q₁ _ q₂ _ heq => ?_)
      split_ifs at heq with h1 h2
      · exact Subtype.ext (h1.trans h2.symm)
      · exfalso; exact q₂.2 (by simp [heq.symm])
      · exfalso; exact q₁.2 (by simp [heq])
      · exact Subtype.ext heq
    · by_cases hwz : G.Adj w z
      · have hmap : (H.neighborFinset ⟨z, hz⟩).image (fun q : S => if q.1 = v then w else q.1) = G.neighborFinset z := by
          ext p; simp only [Finset.mem_image, mem_neighborFinset]
          constructor
          · rintro ⟨q, hzq, rfl⟩
            split_ifs with hqv
            · exact hwz.symm
            · rcases hzq with ⟨_, _, hG⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩
              · exact hG
              · exact absurd h hzv
              · exact absurd h hqv
          · intro hzp
            by_cases hpw : p = w
            · subst p; exact ⟨t, Or.inr (Or.inr ⟨rfl, hzv, Or.inr hwz⟩), by simp [t]⟩
            · have hpu : p ≠ u := fun h => huz (h ▸ hzp.symm)
              have hpv : p ≠ v := fun h => hznv (h ▸ hzp.symm)
              have hpS : p ∈ S := by simp [S, hpu, hpw]
              exact ⟨⟨p, hpS⟩, Or.inl ⟨hzv, hpv, hzp⟩, by simp [hpv]⟩
        rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree, ← hmap]
        symm; refine Finset.card_image_of_injOn (fun q₁ _ q₂ _ heq => ?_)
        split_ifs at heq with h1 h2
        · exact Subtype.ext (h1.trans h2.symm)
        · exfalso; exact q₂.2 (by simp [heq.symm])
        · exfalso; exact q₁.2 (by simp [heq])
        · exact Subtype.ext heq
      · have hmap : (H.neighborFinset ⟨z, hz⟩).image Subtype.val = G.neighborFinset z := by
          ext p; simp only [Finset.mem_image, mem_neighborFinset]
          constructor
          · rintro ⟨q, hzq, rfl⟩
            rcases hzq with ⟨_, _, hG⟩ | ⟨h, _, _⟩ | ⟨_, _, huw⟩
            · exact hG
            · exact absurd h hzv
            · rcases huw with h | h; exact absurd h huz; exact absurd h hwz
          · intro hzp
            have hpu : p ≠ u := fun h => huz (h ▸ hzp.symm)
            have hpw : p ≠ w := fun h => hwz (h ▸ hzp.symm)
            have hpv : p ≠ v := fun h => hznv (h ▸ hzp.symm)
            have hpS : p ∈ S := by simp [S, hpu, hpw]
            exact ⟨⟨p, hpS⟩, Or.inl ⟨hzv, hpv, hzp⟩, rfl⟩
        rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree, ← hmap,
          Finset.card_image_of_injective _ Subtype.val_injective]
  -- 4. Exception check on `H`
  have hexc_G : IsBPException H →
      ∃ L : List (PathPiece G), IsPathListDecomp G L ∧ L.length ≤ Fintype.card V / 2 := by
    intro hH_exc
    have hcard7 : Fintype.card V = 7 := by
      rcases hH_exc with hK3 | hK5 | hK5me
      · exfalso
        have hlt : H.degree t < Fintype.card S := H.degree_lt_card_verts t
        have := hK3.1; omega
      · have h5 := hK5.1; omega
      · have h5 := hK5me.1; omega
    obtain ⟨L, hL, hlen⟩ := bp_C5b_exception_lift G huv hvw hwu hv2 hNu hNw hcard7
      hb12 hc12 hb1c1 hb1c2 hb2c1 hb2c2 hb1_out hb2_out hc1_out hc2_out hH_exc
    exact ⟨L, hL, by omega⟩
  -- 5. General lift via `bpC5b_lift_decomp`!
  have ht_nb' : ∀ z : ({u, w}ᶜ : Set V), (bpC5bGraph G u v w).Adj ⟨v, by simp [huv.ne.symm, hvw.ne]⟩ z →
      z = ⟨b₁, by simp [hb1_out.1, hb1_out.2.2]⟩ ∨ z = ⟨b₂, by simp [hb2_out.1, hb2_out.2.2]⟩ ∨
      z = ⟨c₁, by simp [hc1_out.1, hc1_out.2.2]⟩ ∨ z = ⟨c₂, by simp [hc2_out.1, hc2_out.2.2]⟩ := by
    intro z htz
    have hm : z ∈ H.neighborFinset t := (mem_neighborFinset H t z).mpr htz
    rw [ht_nb] at hm
    simpa only [Finset.mem_insert, Finset.mem_singleton] using hm
  refine ⟨hH_conn, hS_card, fun {instH} => ⟨by convert hdeg_t_cl, fun z hz => by convert hdeg_other_cl z hz⟩,
    hexc_G, fun L' hL' => bpC5b_lift_decomp G huv hvw hwu hno_v hu_b1 hu_b2 hw_c1 hw_c2 hdisj_uw
      hb12 hc12 hb1c1 hb1c2 hb2c1 hb2c2 hb1_out hb2_out hc1_out hc2_out ht_nb' L' hL'⟩



/-! ## Section 6 Helpers: Universal Block-Gluing & Virtual-Edge Graphs -/

/-- Add a single virtual edge `s(x, y)` to `G.induce S` (when `x ≠ y`). -/
def bpAddVirtualEdge {V : Type*} (G : SimpleGraph V) (S : Set V) (x y : S) : SimpleGraph S where
  Adj a b := G.Adj a.1 b.1 ∨ (a ≠ b ∧ s(a, b) = s(x, y))
  symm := ⟨fun _ _ h => by
    rcases h with hG | ⟨hne, heq⟩
    · exact Or.inl hG.symm
    · exact Or.inr ⟨hne.symm, by rwa [Sym2.eq_swap]⟩⟩
  loopless := ⟨fun a h => by
    rcases h with hG | ⟨hne, _⟩
    · exact G.loopless.irrefl _ hG
    · exact hne rfl⟩

/-- Replace ONE path `P` in `L = L₁ ++ P :: L₂` by a list `M` of pairwise edge-disjoint paths
covering `P.edgeSet ∪ E` (with `E` disjoint from `edgeUnion L`). -/
private lemma splice_one_path {V : Type*} {G : SimpleGraph V}
    (L : List (PathPiece G)) (P : PathPiece G) (M : List (PathPiece G)) (E : Set (Sym2 V))
    (hL : PairwiseEdgeDisj L) (hPL : P ∈ L)
    (hE_disj : Disjoint (edgeUnion L) E)
    (hM_pd : PairwiseEdgeDisj M)
    (hM_cov : edgeUnion M = P.walk.toSubgraph.edgeSet ∪ E) :
    ∃ L' : List (PathPiece G),
      PairwiseEdgeDisj L' ∧
      edgeUnion L' = edgeUnion L ∪ E ∧
      L'.length + 1 = L.length + M.length := by
  obtain ⟨L₁, L₂, hLeq⟩ := List.append_of_mem hPL
  have hL_split := List.pairwise_append.mp (hLeq ▸ hL)
  have hP_L₂ := (List.pairwise_cons.mp hL_split.2.1).1
  have hL₂_pd := (List.pairwise_cons.mp hL_split.2.1).2
  have hL₁_P := fun Q hQ => hL_split.2.2 Q hQ P (List.mem_cons_self ..)
  have hL₁_L₂ := fun Q₁ hQ₁ Q₂ hQ₂ => hL_split.2.2 Q₁ hQ₁ Q₂ (List.mem_cons_of_mem _ hQ₂)
  have hQ_disj_E : ∀ Q ∈ L, Disjoint Q.walk.toSubgraph.edgeSet E :=
    fun Q hQ => Disjoint.mono_left (fun e he => (mem_edgeUnion_iff'' L e).mpr ⟨Q, hQ, he⟩) hE_disj
  have hM_sub : ∀ R ∈ M, R.walk.toSubgraph.edgeSet ⊆ P.walk.toSubgraph.edgeSet ∪ E := by
    intro R hR e he; rw [← hM_cov, mem_edgeUnion_iff'']; exact ⟨R, hR, he⟩
  have hpd : PairwiseEdgeDisj (L₁ ++ M ++ L₂) := by
    rw [PairwiseEdgeDisj, List.pairwise_append, List.pairwise_append]
    refine ⟨⟨hL_split.1, hM_pd, fun Q hQ R hR => Disjoint.mono_right (hM_sub R hR)
      (Set.disjoint_union_right.mpr ⟨hL₁_P Q hQ, hQ_disj_E Q (hLeq ▸ List.mem_append_left _ hQ)⟩)⟩,
      hL₂_pd, fun Q hQ R hR => ?_⟩
    rw [List.mem_append] at hQ
    rcases hQ with hQ1 | hQM
    · exact hL₁_L₂ Q hQ1 R hR
    · exact Disjoint.mono_left (hM_sub Q hQM)
        (Set.disjoint_union_left.mpr ⟨hP_L₂ R hR, (hQ_disj_E R (hLeq ▸ List.mem_append_right _ (List.mem_cons_of_mem _ hR))).symm⟩)
  have hu : edgeUnion (L₁ ++ M ++ L₂) = edgeUnion L ∪ E := by
    rw [hLeq]; ext e
    simp only [Set.mem_union, mem_edgeUnion_iff'', List.mem_append]
    constructor
    · rintro ⟨Q, (hQ1 | hQM) | hQ2, heQ⟩
      · exact Or.inl ⟨Q, Or.inl hQ1, heQ⟩
      · rcases hM_sub Q hQM heQ with h1 | h2
        · exact Or.inl ⟨P, Or.inr (List.mem_cons_self ..), h1⟩
        · exact Or.inr h2
      · exact Or.inl ⟨Q, Or.inr (List.mem_cons_of_mem _ hQ2), heQ⟩
    · rintro (⟨Q, hQ1 | hQ2, heQ⟩ | hE)
      · exact ⟨Q, Or.inl (Or.inl hQ1), heQ⟩
      · rcases List.mem_cons.mp hQ2 with rfl | hQ2'
        · obtain ⟨R, hRM, heR⟩ := (mem_edgeUnion_iff'' M e).mp (hM_cov ▸ Or.inl heQ)
          exact ⟨R, Or.inl (Or.inr hRM), heR⟩
        · exact ⟨Q, Or.inr hQ2', heQ⟩
      · obtain ⟨R, hRM, heR⟩ := (mem_edgeUnion_iff'' M e).mp (hM_cov ▸ Or.inr hE)
        exact ⟨R, Or.inl (Or.inr hRM), heR⟩
  refine ⟨L₁ ++ M ++ L₂, hpd, hu, ?_⟩
  have hlenL : L.length = L₁.length + 1 + L₂.length := by rw [hLeq]; simp; omega
  simp; omega

/-- Helper: build `PairwiseEdgeDisj [A, B, C]` from the 3 pairwise disjointness facts. -/
private lemma pairwiseEdgeDisj_three {V : Type*} {G : SimpleGraph V} {A B C : PathPiece G}
    (h12 : Disjoint A.walk.toSubgraph.edgeSet B.walk.toSubgraph.edgeSet)
    (h13 : Disjoint A.walk.toSubgraph.edgeSet C.walk.toSubgraph.edgeSet)
    (h23 : Disjoint B.walk.toSubgraph.edgeSet C.walk.toSubgraph.edgeSet) :
    PairwiseEdgeDisj [A, B, C] := by
  rw [PairwiseEdgeDisj, List.pairwise_cons, List.pairwise_cons]
  refine ⟨?_, ?_, List.pairwise_singleton _ _⟩
  · intro Q hQ; simp only [List.mem_cons, List.not_mem_nil, or_false] at hQ
    rcases hQ with rfl | rfl; exact h12; exact h13
  · intro Q hQ; rw [List.mem_singleton.mp hQ]; exact h23

/-- **Universal Block-Gluing Lemma at Any Vertex (`block_glue_at_vertex`):**
Given `S : Set V`, a subgraph `H : SimpleGraph S` whose edges all lift into `G` (`∀ a b, H.Adj a b → G.Adj a.1 b.1`),
a vertex `y : S`, and 3 pairwise edge-disjoint paths `Q₁, Q₂, Q₃ : PathPiece G` whose edge union `E_blk`
is disjoint from `H`'s lifted edges and completes `G.edgeSet`, such that:
- `Q₁.fst = y.1`, `Q₂.fst = y.1`,
- `Q₁` and `Q₂` only intersect `S` at `y.1`:
Then ANY `L'` of `H` having some path `P' ∈ L'` touching `y` lifts to `L` of `G` with **`L.length = L'.length + 2`**! -/
private lemma block_glue_at_vertex {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {S : Set V} {H : SimpleGraph S}
    (hH_sub : ∀ {a b : S}, H.Adj a b → G.Adj a.1 b.1)
    {y : S} (Q₁ Q₂ Q₃ : PathPiece G)
    (hQ1_fst : Q₁.fst = y.1) (hQ2_fst : Q₂.fst = y.1)
    (hQ1_S : ∀ z ∈ Q₁.walk.support, z ∈ S → z = y.1)
    (hQ2_S : ∀ z ∈ Q₂.walk.support, z ∈ S → z = y.1)
    (hQ12 : Disjoint Q₁.walk.toSubgraph.edgeSet Q₂.walk.toSubgraph.edgeSet)
    (hQ13 : Disjoint Q₁.walk.toSubgraph.edgeSet Q₃.walk.toSubgraph.edgeSet)
    (hQ23 : Disjoint Q₂.walk.toSubgraph.edgeSet Q₃.walk.toSubgraph.edgeSet)
    (hdisj_blk : Disjoint ((Sym2.map Subtype.val) '' H.edgeSet) (edgeUnion [Q₁, Q₂, Q₃]))
    (hcov_G : ((Sym2.map Subtype.val) '' H.edgeSet) ∪ edgeUnion [Q₁, Q₂, Q₃] = G.edgeSet)
    (L' : List (PathPiece H)) (hL' : IsPathListDecomp H L')
    (P' : PathPiece H) (hP'L : P' ∈ L') (hyP' : y ∈ P'.walk.support) :
    ∃ L : List (PathPiece G), IsPathListDecomp G L ∧ L.length = L'.length + 2 := by
  let emb : H →g G := ⟨Subtype.val, fun h => hH_sub h⟩
  let L_G : List (PathPiece G) := L'.map (PathPiece.map emb Subtype.val_injective)
  have hLG_pd : PairwiseEdgeDisj L_G := hL'.1.map emb Subtype.val_injective
  have hLG_u : edgeUnion L_G = (Sym2.map Subtype.val) '' H.edgeSet := by
    rw [edgeUnion_map, hL'.2]; rfl
  let P : PathPiece G := PathPiece.map emb Subtype.val_injective P'
  have hPL : P ∈ L_G := List.mem_map.mpr ⟨P', hP'L, rfl⟩
  have hP_in_S : ∀ z ∈ P.walk.support, z ∈ S := by
    intro z hz; rw [PathPiece.map_support, List.mem_map] at hz
    rcases hz with ⟨q, _, rfl⟩; exact q.2
  have hyP : y.1 ∈ P.walk.support := by
    rw [PathPiece.map_support, List.mem_map]; exact ⟨y, hyP', rfl⟩
  have hP_disj_blk : Disjoint P.walk.toSubgraph.edgeSet (edgeUnion [Q₁, Q₂, Q₃]) :=
    Disjoint.mono_left (fun e he => hLG_u ▸ (mem_edgeUnion_iff'' L_G e).mpr ⟨P, hPL, he⟩) hdisj_blk
  have hP_disj_Q1 : Disjoint P.walk.toSubgraph.edgeSet Q₁.walk.toSubgraph.edgeSet :=
    Disjoint.mono_right (fun e he => (mem_edgeUnion_iff'' [Q₁, Q₂, Q₃] e).mpr ⟨Q₁, by simp, he⟩) hP_disj_blk
  have hP_disj_Q2 : Disjoint P.walk.toSubgraph.edgeSet Q₂.walk.toSubgraph.edgeSet :=
    Disjoint.mono_right (fun e he => (mem_edgeUnion_iff'' [Q₁, Q₂, Q₃] e).mpr ⟨Q₂, by simp, he⟩) hP_disj_blk
  have hP_disj_Q3 : Disjoint P.walk.toSubgraph.edgeSet Q₃.walk.toSubgraph.edgeSet :=
    Disjoint.mono_right (fun e he => (mem_edgeUnion_iff'' [Q₁, Q₂, Q₃] e).mpr ⟨Q₃, by simp, he⟩) hP_disj_blk
  have hblk_u : edgeUnion [Q₁, Q₂, Q₃] =
      Q₁.walk.toSubgraph.edgeSet ∪ Q₂.walk.toSubgraph.edgeSet ∪ Q₃.walk.toSubgraph.edgeSet := by
    ext e; simp only [mem_edgeUnion_iff'', List.mem_cons, List.not_mem_nil, or_false, Set.mem_union]
    constructor
    · rintro ⟨Q, rfl | rfl | rfl, hQ⟩
      · exact Or.inl (Or.inl hQ)
      · exact Or.inl (Or.inr hQ)
      · exact Or.inr hQ
    · rintro ((h | h) | h)
      · exact ⟨Q₁, Or.inl rfl, h⟩
      · exact ⟨Q₂, Or.inr (Or.inl rfl), h⟩
      · exact ⟨Q₃, Or.inr (Or.inr rfl), h⟩
  by_cases hy_end : y.1 = P.fst ∨ y.1 = P.snd
  · -- Endpoint merge: orient `P` at `y.1`, merge `P` with `Q₁` → `[R₁, Q₂, Q₃]`!
    obtain ⟨P0, hP0_fst, hP0_e, hP0_supp⟩ := orient_fst P hy_end
    obtain ⟨R₁, hR1_e, _, _, _⟩ := merge_fst P0 Q₁ hP0_fst hQ1_fst
      (fun z hz1 hz2 => hQ1_S z hz2 (hP_in_S z ((hP0_supp z).mp hz1)))
    have hR1_e' : R₁.walk.toSubgraph.edgeSet = P.walk.toSubgraph.edgeSet ∪ Q₁.walk.toSubgraph.edgeSet := by
      rw [hR1_e, hP0_e]
    have hM_pd : PairwiseEdgeDisj [R₁, Q₂, Q₃] := pairwiseEdgeDisj_three
      (by rw [hR1_e', Set.disjoint_union_left]; exact ⟨hP_disj_Q2, hQ12⟩)
      (by rw [hR1_e', Set.disjoint_union_left]; exact ⟨hP_disj_Q3, hQ13⟩)
      hQ23
    have hM_cov : edgeUnion [R₁, Q₂, Q₃] = P.walk.toSubgraph.edgeSet ∪ edgeUnion [Q₁, Q₂, Q₃] := by
      rw [hblk_u]; ext e
      simp only [mem_edgeUnion_iff'', List.mem_cons, List.not_mem_nil, or_false, Set.mem_union]
      constructor
      · rintro ⟨Q, rfl | rfl | rfl, hQ⟩
        · rw [hR1_e'] at hQ; rcases hQ with h | h
          · exact Or.inl h
          · exact Or.inr (Or.inl (Or.inl h))
        · exact Or.inr (Or.inl (Or.inr hQ))
        · exact Or.inr (Or.inr hQ)
      · rintro (hP | ((h1 | h2) | h3))
        · exact ⟨R₁, Or.inl rfl, hR1_e' ▸ Or.inl hP⟩
        · exact ⟨R₁, Or.inl rfl, hR1_e' ▸ Or.inr h1⟩
        · exact ⟨Q₂, Or.inr (Or.inl rfl), h2⟩
        · exact ⟨Q₃, Or.inr (Or.inr rfl), h3⟩
    obtain ⟨L, hL_pd, hL_u, hL_len⟩ :=
      splice_one_path L_G P [R₁, Q₂, Q₃] (edgeUnion [Q₁, Q₂, Q₃]) hLG_pd hPL (hLG_u.symm ▸ hdisj_blk) hM_pd hM_cov
    refine ⟨L, ⟨hL_pd, ?_⟩, ?_⟩
    · rw [hL_u, hLG_u, hcov_G]
    · have h1 : L_G.length = L'.length := List.length_map _
      simp only [List.length_cons, List.length_nil] at hL_len; omega
  · -- Internal split: split `P` at `y.1` into `P₁, P₂`, merge `(P₁, Q₁)` and `(P₂, Q₂)` → `[R₁, R₂, Q₃]`!
    push Not at hy_end
    obtain ⟨P₁, P₂, hP1_fst, hP2_fst, hP12_disj, hP12_cov, _, hP12_supp⟩ :=
      split_internal P hyP hy_end.1 hy_end.2
    have hP1_sub : P₁.walk.toSubgraph.edgeSet ⊆ P.walk.toSubgraph.edgeSet := fun e he => hP12_cov ▸ Or.inl he
    have hP2_sub : P₂.walk.toSubgraph.edgeSet ⊆ P.walk.toSubgraph.edgeSet := fun e he => hP12_cov ▸ Or.inr he
    obtain ⟨R₁, hR1_e, _, _, _⟩ := merge_fst P₁ Q₁ hP1_fst hQ1_fst
      (fun z hz1 hz2 => hQ1_S z hz2 (hP_in_S z ((hP12_supp z).mp (Or.inl hz1))))
    obtain ⟨R₂, hR2_e, _, _, _⟩ := merge_fst P₂ Q₂ hP2_fst hQ2_fst
      (fun z hz1 hz2 => hQ2_S z hz2 (hP_in_S z ((hP12_supp z).mp (Or.inr hz1))))
    have hM_pd : PairwiseEdgeDisj [R₁, R₂, Q₃] := pairwiseEdgeDisj_three
      (by
        rw [hR1_e, hR2_e, Set.disjoint_union_left, Set.disjoint_union_right, Set.disjoint_union_right]
        exact ⟨⟨hP12_disj, Disjoint.mono_left hP1_sub hP_disj_Q2⟩,
          ⟨(Disjoint.mono_left hP2_sub hP_disj_Q1).symm, hQ12⟩⟩)
      (by rw [hR1_e, Set.disjoint_union_left]; exact ⟨Disjoint.mono_left hP1_sub hP_disj_Q3, hQ13⟩)
      (by rw [hR2_e, Set.disjoint_union_left]; exact ⟨Disjoint.mono_left hP2_sub hP_disj_Q3, hQ23⟩)
    have hM_cov : edgeUnion [R₁, R₂, Q₃] = P.walk.toSubgraph.edgeSet ∪ edgeUnion [Q₁, Q₂, Q₃] := by
      rw [hblk_u, ← hP12_cov]; ext e
      simp only [mem_edgeUnion_iff'', List.mem_cons, List.not_mem_nil, or_false, Set.mem_union]
      constructor
      · rintro ⟨Q, rfl | rfl | rfl, hQ⟩
        · rw [hR1_e] at hQ; rcases hQ with h | h
          · exact Or.inl (Or.inl h)
          · exact Or.inr (Or.inl (Or.inl h))
        · rw [hR2_e] at hQ; rcases hQ with h | h
          · exact Or.inl (Or.inr h)
          · exact Or.inr (Or.inl (Or.inr h))
        · exact Or.inr (Or.inr hQ)
      · rintro ((hP1 | hP2) | ((h1 | h2) | h3))
        · exact ⟨R₁, Or.inl rfl, hR1_e ▸ Or.inl hP1⟩
        · exact ⟨R₂, Or.inr (Or.inl rfl), hR2_e ▸ Or.inl hP2⟩
        · exact ⟨R₁, Or.inl rfl, hR1_e ▸ Or.inr h1⟩
        · exact ⟨R₂, Or.inr (Or.inl rfl), hR2_e ▸ Or.inr h2⟩
        · exact ⟨Q₃, Or.inr (Or.inr rfl), h3⟩
    obtain ⟨L, hL_pd, hL_u, hL_len⟩ :=
      splice_one_path L_G P [R₁, R₂, Q₃] (edgeUnion [Q₁, Q₂, Q₃]) hLG_pd hPL (hLG_u.symm ▸ hdisj_blk) hM_pd hM_cov
    refine ⟨L, ⟨hL_pd, ?_⟩, ?_⟩
    · rw [hL_u, hLG_u, hcov_G]
    · have h1 : L_G.length = L'.length := List.length_map _
      simp only [List.length_cons, List.length_nil] at hL_len; omega

/-- **Endpoint-Only Block-Gluing Lemma (`block_glue_at_endpoint`):**
Same as `block_glue_at_vertex`, except ONLY `Q₁` needs to start at `y.1` and avoid `S \ {y.1}`,
given a path `P' ∈ L'` that has `y` as an ENDPOINT! (Covers `bp_C5c_k5_two_exits_adj_lift` A & B!) -/
private lemma block_glue_at_endpoint {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {S : Set V} {H : SimpleGraph S}
    (hH_sub : ∀ {a b : S}, H.Adj a b → G.Adj a.1 b.1)
    {y : S} (Q₁ Q₂ Q₃ : PathPiece G)
    (hQ1_fst : Q₁.fst = y.1)
    (hQ1_S : ∀ z ∈ Q₁.walk.support, z ∈ S → z = y.1)
    (hQ12 : Disjoint Q₁.walk.toSubgraph.edgeSet Q₂.walk.toSubgraph.edgeSet)
    (hQ13 : Disjoint Q₁.walk.toSubgraph.edgeSet Q₃.walk.toSubgraph.edgeSet)
    (hQ23 : Disjoint Q₂.walk.toSubgraph.edgeSet Q₃.walk.toSubgraph.edgeSet)
    (hdisj_blk : Disjoint ((Sym2.map Subtype.val) '' H.edgeSet) (edgeUnion [Q₁, Q₂, Q₃]))
    (hcov_G : ((Sym2.map Subtype.val) '' H.edgeSet) ∪ edgeUnion [Q₁, Q₂, Q₃] = G.edgeSet)
    (L' : List (PathPiece H)) (hL' : IsPathListDecomp H L')
    (P' : PathPiece H) (hP'L : P' ∈ L') (hy_end : y = P'.fst ∨ y = P'.snd) :
    ∃ L : List (PathPiece G), IsPathListDecomp G L ∧ L.length = L'.length + 2 := by
  let emb : H →g G := ⟨Subtype.val, fun h => hH_sub h⟩
  let L_G : List (PathPiece G) := L'.map (PathPiece.map emb Subtype.val_injective)
  have hLG_pd : PairwiseEdgeDisj L_G := hL'.1.map emb Subtype.val_injective
  have hLG_u : edgeUnion L_G = (Sym2.map Subtype.val) '' H.edgeSet := by
    rw [edgeUnion_map, hL'.2]; rfl
  let P : PathPiece G := PathPiece.map emb Subtype.val_injective P'
  have hPL : P ∈ L_G := List.mem_map.mpr ⟨P', hP'L, rfl⟩
  have hP_in_S : ∀ z ∈ P.walk.support, z ∈ S := by
    intro z hz; rw [PathPiece.map_support, List.mem_map] at hz
    rcases hz with ⟨q, _, rfl⟩; exact q.2
  have hy_end_G : y.1 = P.fst ∨ y.1 = P.snd := by
    rcases hy_end with h | h; exact Or.inl (congrArg Subtype.val h); exact Or.inr (congrArg Subtype.val h)
  have hP_disj_blk : Disjoint P.walk.toSubgraph.edgeSet (edgeUnion [Q₁, Q₂, Q₃]) :=
    Disjoint.mono_left (fun e he => hLG_u ▸ (mem_edgeUnion_iff'' L_G e).mpr ⟨P, hPL, he⟩) hdisj_blk
  have hP_disj_Q2 : Disjoint P.walk.toSubgraph.edgeSet Q₂.walk.toSubgraph.edgeSet :=
    Disjoint.mono_right (fun e he => (mem_edgeUnion_iff'' [Q₁, Q₂, Q₃] e).mpr ⟨Q₂, by simp, he⟩) hP_disj_blk
  have hP_disj_Q3 : Disjoint P.walk.toSubgraph.edgeSet Q₃.walk.toSubgraph.edgeSet :=
    Disjoint.mono_right (fun e he => (mem_edgeUnion_iff'' [Q₁, Q₂, Q₃] e).mpr ⟨Q₃, by simp, he⟩) hP_disj_blk
  have hblk_u : edgeUnion [Q₁, Q₂, Q₃] =
      Q₁.walk.toSubgraph.edgeSet ∪ Q₂.walk.toSubgraph.edgeSet ∪ Q₃.walk.toSubgraph.edgeSet := by
    ext e; simp only [mem_edgeUnion_iff'', List.mem_cons, List.not_mem_nil, or_false, Set.mem_union]
    constructor
    · rintro ⟨Q, rfl | rfl | rfl, hQ⟩
      · exact Or.inl (Or.inl hQ)
      · exact Or.inl (Or.inr hQ)
      · exact Or.inr hQ
    · rintro ((h | h) | h)
      · exact ⟨Q₁, Or.inl rfl, h⟩
      · exact ⟨Q₂, Or.inr (Or.inl rfl), h⟩
      · exact ⟨Q₃, Or.inr (Or.inr rfl), h⟩
  obtain ⟨P0, hP0_fst, hP0_e, hP0_supp⟩ := orient_fst P hy_end_G
  obtain ⟨R₁, hR1_e, _, _, _⟩ := merge_fst P0 Q₁ hP0_fst hQ1_fst
    (fun z hz1 hz2 => hQ1_S z hz2 (hP_in_S z ((hP0_supp z).mp hz1)))
  have hR1_e' : R₁.walk.toSubgraph.edgeSet = P.walk.toSubgraph.edgeSet ∪ Q₁.walk.toSubgraph.edgeSet := by
    rw [hR1_e, hP0_e]
  have hM_pd : PairwiseEdgeDisj [R₁, Q₂, Q₃] := pairwiseEdgeDisj_three
    (by rw [hR1_e', Set.disjoint_union_left]; exact ⟨hP_disj_Q2, hQ12⟩)
    (by rw [hR1_e', Set.disjoint_union_left]; exact ⟨hP_disj_Q3, hQ13⟩)
    hQ23
  have hM_cov : edgeUnion [R₁, Q₂, Q₃] = P.walk.toSubgraph.edgeSet ∪ edgeUnion [Q₁, Q₂, Q₃] := by
    rw [hblk_u]; ext e
    simp only [mem_edgeUnion_iff'', List.mem_cons, List.not_mem_nil, or_false, Set.mem_union]
    constructor
    · rintro ⟨Q, rfl | rfl | rfl, hQ⟩
      · rw [hR1_e'] at hQ; rcases hQ with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl (Or.inl h))
      · exact Or.inr (Or.inl (Or.inr hQ))
      · exact Or.inr (Or.inr hQ)
    · rintro (hP | ((h1 | h2) | h3))
      · exact ⟨R₁, Or.inl rfl, hR1_e' ▸ Or.inl hP⟩
      · exact ⟨R₁, Or.inl rfl, hR1_e' ▸ Or.inr h1⟩
      · exact ⟨Q₂, Or.inr (Or.inl rfl), h2⟩
      · exact ⟨Q₃, Or.inr (Or.inr rfl), h3⟩
  obtain ⟨L, hL_pd, hL_u, hL_len⟩ :=
    splice_one_path L_G P [R₁, Q₂, Q₃] (edgeUnion [Q₁, Q₂, Q₃]) hLG_pd hPL (hLG_u.symm ▸ hdisj_blk) hM_pd hM_cov
  refine ⟨L, ⟨hL_pd, ?_⟩, ?_⟩
  · rw [hL_u, hLG_u, hcov_G]
  · have h1 : L_G.length = L'.length := List.length_map _
    simp only [List.length_cons, List.length_nil] at hL_len; omega

/-! ## 6.1 `bp_C5c_k5me_deg3_lift` (`K₅ - e` Block with `deg x = 3`) -/

/-- Explicit 3-path decomposition of `K₅ - e` (`{u, v, w, x, y}`) attached to `K₃` (`{y, a, b}`) (`n = 7`!). -/
private lemma bp_C5c_k5me_deg3_k3 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {u v w x y a b : V}
    (huv : G.Adj u v) (hvw : G.Adj v w) (hwu : G.Adj w u)
    (hxu : G.Adj x u) (hxv : G.Adj x v) (hxw : G.Adj x w)
    (hyu : G.Adj y u) (hyv : G.Adj y v) (hyw : G.Adj y w)
    (hya : G.Adj y a) (hyb : G.Adj y b) (hab : G.Adj a b)
    (hxy : x ≠ y) (hxa : x ≠ a) (hxb : x ≠ b)
    (hua : u ≠ a) (hub : u ≠ b) (hva : v ≠ a) (hvb : v ≠ b) (hwa : w ≠ a) (hwb : w ≠ b)
    (hall_e : ∀ p q : V, G.Adj p q →
      s(p, q) ∈ ({s(u, v), s(v, w), s(w, u), s(x, u), s(x, v), s(x, w),
        s(y, u), s(y, v), s(y, w), s(y, a), s(y, b), s(a, b)} : Set (Sym2 V))) :
    ∃ L : List (PathPiece G), IsPathListDecomp G L ∧ L.length ≤ 3 := by
  -- `P₁ = [a, y, u, v, w, x]`, `P₂ = [a, b, y, v, x, u, w]`, `P₃ = [y, w]`!
  let P₁ : PathPiece G := ⟨a, x,
    Walk.cons hya.symm (Walk.cons hyu (Walk.cons huv (Walk.cons hvw (Walk.cons hxw.symm Walk.nil)))),
    by rw [Walk.isPath_def]; simp [hya.ne.symm, hua.symm, hva.symm, hwa.symm, hxa.symm,
      hyu.ne, hyv.ne, hyw.ne, hxy.symm, huv.ne, hwu.ne.symm, hxu.ne.symm, hvw.ne, hxv.ne.symm, hxw.ne.symm], hxa.symm⟩
  let P₂ : PathPiece G := ⟨a, w,
    Walk.cons hab (Walk.cons hyb.symm (Walk.cons hyv (Walk.cons hxv.symm (Walk.cons hxu (Walk.cons hwu.symm Walk.nil))))),
    by rw [Walk.isPath_def]; simp [hab.ne, hya.ne.symm, hva.symm, hxa.symm, hua.symm, hwa.symm,
      hyb.ne.symm, hvb.symm, hxb.symm, hub.symm, hwb.symm, hyv.ne, hxy.symm, hyu.ne, hyw.ne,
      hxv.ne.symm, huv.ne.symm, hvw.ne, hxu.ne, hxw.ne, hwu.ne.symm], hwa.symm⟩
  let P₃ : PathPiece G := ⟨y, w, Walk.cons hyw Walk.nil, by rw [Walk.isPath_def]; simp [hyw.ne], hyw.ne⟩
  have h12 : Disjoint P₁.walk.toSubgraph.edgeSet P₂.walk.toSubgraph.edgeSet := by
    rw [Set.disjoint_left]; intro s h1 h2
    simp only [P₁, P₂, Walk.mem_edges_toSubgraph, Walk.edges_cons, Walk.edges_nil,
      List.mem_cons, List.not_mem_nil, or_false] at h1 h2
    rcases h1 with rfl | rfl | rfl | rfl | rfl <;> rcases h2 with h | h | h | h | h | h <;>
    rcases Sym2.eq_iff.mp h with ⟨l, r⟩ | ⟨l, r⟩ <;>
    first | exact hya.ne l | exact hya.ne r | exact hya.ne l.symm | exact hya.ne r.symm
          | exact hyb.ne l | exact hyb.ne r | exact hyb.ne l.symm | exact hyb.ne r.symm
          | exact hab.ne l | exact hab.ne r | exact hab.ne l.symm | exact hab.ne r.symm
          | exact hua l | exact hua r | exact hua l.symm | exact hua r.symm
          | exact hub l | exact hub r | exact hub l.symm | exact hub r.symm
          | exact hva l | exact hva r | exact hva l.symm | exact hva r.symm
          | exact hvb l | exact hvb r | exact hvb l.symm | exact hvb r.symm
          | exact hwa l | exact hwa r | exact hwa l.symm | exact hwa r.symm
          | exact hwb l | exact hwb r | exact hwb l.symm | exact hwb r.symm
          | exact hxa l | exact hxa r | exact hxa l.symm | exact hxa r.symm
          | exact hxb l | exact hxb r | exact hxb l.symm | exact hxb r.symm
          | exact hxy l | exact hxy r | exact hxy l.symm | exact hxy r.symm
          | exact huv.ne l | exact huv.ne r | exact huv.ne l.symm | exact huv.ne r.symm
          | exact hvw.ne l | exact hvw.ne r | exact hvw.ne l.symm | exact hvw.ne r.symm
          | exact hwu.ne l | exact hwu.ne r | exact hwu.ne l.symm | exact hwu.ne r.symm
          | exact hxu.ne l | exact hxu.ne r | exact hxu.ne l.symm | exact hxu.ne r.symm
          | exact hxv.ne l | exact hxv.ne r | exact hxv.ne l.symm | exact hxv.ne r.symm
          | exact hxw.ne l | exact hxw.ne r | exact hxw.ne l.symm | exact hxw.ne r.symm
          | exact hyu.ne l | exact hyu.ne r | exact hyu.ne l.symm | exact hyu.ne r.symm
          | exact hyv.ne l | exact hyv.ne r | exact hyv.ne l.symm | exact hyv.ne r.symm
          | exact hyw.ne l | exact hyw.ne r | exact hyw.ne l.symm | exact hyw.ne r.symm
  have h13 : Disjoint P₁.walk.toSubgraph.edgeSet P₃.walk.toSubgraph.edgeSet := by
    rw [Set.disjoint_left]; intro s h1 h2
    simp only [P₁, P₃, Walk.mem_edges_toSubgraph, Walk.edges_cons, Walk.edges_nil,
      List.mem_cons, List.not_mem_nil, or_false] at h1 h2
    rcases h1 with rfl | rfl | rfl | rfl | rfl <;>
    rcases Sym2.eq_iff.mp h2 with ⟨l, r⟩ | ⟨l, r⟩ <;>
    first | exact hya.ne l | exact hya.ne r | exact hya.ne l.symm | exact hya.ne r.symm
          | exact hwa l | exact hwa r | exact hwa l.symm | exact hwa r.symm
          | exact hxy l | exact hxy r | exact hxy l.symm | exact hxy r.symm
          | exact huv.ne l | exact huv.ne r | exact huv.ne l.symm | exact huv.ne r.symm
          | exact hvw.ne l | exact hvw.ne r | exact hvw.ne l.symm | exact hvw.ne r.symm
          | exact hwu.ne l | exact hwu.ne r | exact hwu.ne l.symm | exact hwu.ne r.symm
          | exact hxu.ne l | exact hxu.ne r | exact hxu.ne l.symm | exact hxu.ne r.symm
          | exact hxv.ne l | exact hxv.ne r | exact hxv.ne l.symm | exact hxv.ne r.symm
          | exact hxw.ne l | exact hxw.ne r | exact hxw.ne l.symm | exact hxw.ne r.symm
          | exact hyu.ne l | exact hyu.ne r | exact hyu.ne l.symm | exact hyu.ne r.symm
          | exact hyv.ne l | exact hyv.ne r | exact hyv.ne l.symm
  have h23 : Disjoint P₂.walk.toSubgraph.edgeSet P₃.walk.toSubgraph.edgeSet := by
    rw [Set.disjoint_left]; intro s h1 h2
    simp only [P₂, P₃, Walk.mem_edges_toSubgraph, Walk.edges_cons, Walk.edges_nil,
      List.mem_cons, List.not_mem_nil, or_false] at h1 h2
    rcases h1 with rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases Sym2.eq_iff.mp h2 with ⟨l, r⟩ | ⟨l, r⟩ <;>
    first | exact hya.ne l | exact hya.ne r | exact hya.ne l.symm | exact hya.ne r.symm
          | exact hyb.ne l | exact hyb.ne r | exact hyb.ne l.symm | exact hyb.ne r.symm
          | exact hwa l | exact hwa r | exact hwa l.symm | exact hwa r.symm
          | exact hwb l | exact hwb r | exact hwb l.symm | exact hwb r.symm
          | exact hxy l | exact hxy r | exact hxy l.symm | exact hxy r.symm
          | exact huv.ne l | exact huv.ne r | exact huv.ne l.symm | exact huv.ne r.symm
          | exact hvw.ne l | exact hvw.ne r | exact hvw.ne l.symm | exact hvw.ne r.symm
          | exact hwu.ne l | exact hwu.ne r | exact hwu.ne l.symm | exact hwu.ne r.symm
          | exact hxu.ne l | exact hxu.ne r | exact hxu.ne l.symm | exact hxu.ne r.symm
          | exact hxv.ne l | exact hxv.ne r | exact hxv.ne l.symm | exact hxv.ne r.symm
          | exact hxw.ne l | exact hxw.ne r | exact hxw.ne l.symm | exact hxw.ne r.symm
          | exact hyu.ne l | exact hyu.ne r | exact hyu.ne l.symm | exact hyu.ne r.symm
          | exact hyv.ne l | exact hyv.ne r | exact hyv.ne l.symm | exact hyv.ne r.symm
  have hcov : edgeUnion [P₁, P₂, P₃] = G.edgeSet := by
    ext s; constructor
    · intro hs; simp only [edgeUnion, Set.mem_iUnion, exists_prop, List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with ⟨Q, rfl | rfl | rfl, hQ⟩
      · exact P₁.walk.toSubgraph.edgeSet_subset hQ
      · exact P₂.walk.toSubgraph.edgeSet_subset hQ
      · exact P₃.walk.toSubgraph.edgeSet_subset hQ
    · induction s using Sym2.ind with | _ p q =>
      intro hpq
      have hmem := hall_e p q hpq
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
      simp only [mem_edgeUnion_iff'', List.mem_cons, List.not_mem_nil, or_false]
      rcases hmem with h | h | h | h | h | h | h | h | h | h | h | h
      · exact ⟨P₁, Or.inl rfl, by rw [h]; simp [P₁]⟩
      · exact ⟨P₁, Or.inl rfl, by rw [h]; simp [P₁]⟩
      · exact ⟨P₂, Or.inr (Or.inl rfl), by rw [h, Sym2.eq_swap]; simp [P₂]⟩
      · exact ⟨P₂, Or.inr (Or.inl rfl), by rw [h]; simp [P₂]⟩
      · exact ⟨P₂, Or.inr (Or.inl rfl), by rw [h, Sym2.eq_swap]; simp [P₂]⟩
      · exact ⟨P₁, Or.inl rfl, by rw [h, Sym2.eq_swap]; simp [P₁]⟩
      · exact ⟨P₁, Or.inl rfl, by rw [h]; simp [P₁]⟩
      · exact ⟨P₂, Or.inr (Or.inl rfl), by rw [h]; simp [P₂]⟩
      · exact ⟨P₃, Or.inr (Or.inr rfl), by rw [h]; simp [P₃]⟩
      · exact ⟨P₁, Or.inl rfl, by rw [h, Sym2.eq_swap]; simp [P₁]⟩
      · exact ⟨P₂, Or.inr (Or.inl rfl), by rw [h, Sym2.eq_swap]; simp [P₂]⟩
      · exact ⟨P₂, Or.inr (Or.inl rfl), by rw [h]; simp [P₂]⟩
  exact ⟨[P₁, P₂, P₃], ⟨pairwiseEdgeDisj_three h12 h13 h23, hcov⟩, by simp⟩

/-- **`C5c` `K₅ - e` (`deg x = 3`) Lift (`bp_C5c_k5me_deg3_lift`):**
Given a `K₅ - e` block `{u, v, w, x, y}` (`deg u = deg v = deg w = 4`, `deg x = 3`, `¬G.Adj x y`):
Let `S := ({u, v, w, x}ᶜ : Set V)` (`|S| = |V| - 4`) and `H := G.induce S`. Then:
1. `Fintype.card S = Fintype.card V - 4`.
2. If `IsK3 H` (`|V| = 7`), `G` decomposes into `≤ 3 = ⌊7/2⌋` paths!
3. Given ANY `IsPathListDecomp H L'` and `0 < H.degree ⟨y, hyS⟩`, `G` decomposes into `L` with **`L.length = L'.length + 2`**! -/
theorem bp_C5c_k5me_deg3_lift {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {u v w x y : V}
    (huv : G.Adj u v) (hvw : G.Adj v w) (hwu : G.Adj w u)
    (hxu : G.Adj x u) (hxv : G.Adj x v) (hxw : G.Adj x w)
    (hyu : G.Adj y u) (hyv : G.Adj y v) (hyw : G.Adj y w)
    (hxy : x ≠ y)
    (hu4 : G.degree u = 4) (hv4 : G.degree v = 4) (hw4 : G.degree w = 4) (hx3 : G.degree x = 3) :
    let S : Set V := ({u, v, w, x}ᶜ : Set V)
    let H : SimpleGraph S := G.induce S
    have hyS : y ∈ S := by simp [S, hyu.ne, hyv.ne, hyw.ne, hxy.symm]
    Fintype.card S = Fintype.card V - 4 ∧
    (IsK3 H → ∃ L : List (PathPiece G), IsPathListDecomp G L ∧ L.length ≤ 3) ∧
    (∀ [DecidableRel H.Adj], 0 < H.degree ⟨y, hyS⟩ →
      ∀ L' : List (PathPiece H), IsPathListDecomp H L' →
        ∃ L : List (PathPiece G), IsPathListDecomp G L ∧ L.length = L'.length + 2) := by
  classical
  intro S H hyS
  have hS_card : Fintype.card S = Fintype.card V - 4 := by
    have h1 : Fintype.card S = (Finset.univ \ ({u, v, w, x} : Finset V)).card := by
      rw [Fintype.card_subtype]; congr 1; ext z; simp [S]
    rw [h1, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
      Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair hxw.ne.symm]
    · simp [hvw.ne, hxv.ne.symm]
    · simp [huv.ne, hwu.ne.symm, hxu.ne.symm]
  -- Exact neighborhoods of `u, v, w, x`: NO edges leave `{u, v, w, x}` except to `y`!
  have hNu : ∀ z, G.Adj u z → z = v ∨ z = w ∨ z = x ∨ z = y := by
    have heq : G.neighborFinset u = {v, w, x, y} := by
      symm; refine Finset.eq_of_subset_of_card_le ?_ ?_
      · intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rw [mem_neighborFinset]; rcases hz with rfl | rfl | rfl | rfl; exact huv; exact hwu.symm; exact hxu.symm; exact hyu.symm
      · rw [card_neighborFinset_eq_degree, hu4, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair hxy]
        · simp [hxw.ne.symm, hyw.ne.symm]
        · simp [hvw.ne, hxv.ne.symm, hyv.ne.symm]
    intro z hz; have hm : z ∈ ({v, w, x, y} : Finset V) := heq ▸ (mem_neighborFinset G u z).mpr hz
    simpa only [Finset.mem_insert, Finset.mem_singleton] using hm
  have hNv : ∀ z, G.Adj v z → z = u ∨ z = w ∨ z = x ∨ z = y := by
    have heq : G.neighborFinset v = {u, w, x, y} := by
      symm; refine Finset.eq_of_subset_of_card_le ?_ ?_
      · intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rw [mem_neighborFinset]; rcases hz with rfl | rfl | rfl | rfl; exact huv.symm; exact hvw; exact hxv.symm; exact hyv.symm
      · rw [card_neighborFinset_eq_degree, hv4, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair hxy]
        · simp [hxw.ne.symm, hyw.ne.symm]
        · simp [hwu.ne.symm, hxu.ne.symm, hyu.ne.symm]
    intro z hz; have hm : z ∈ ({u, w, x, y} : Finset V) := heq ▸ (mem_neighborFinset G v z).mpr hz
    simpa only [Finset.mem_insert, Finset.mem_singleton] using hm
  have hNw : ∀ z, G.Adj w z → z = u ∨ z = v ∨ z = x ∨ z = y := by
    have heq : G.neighborFinset w = {u, v, x, y} := by
      symm; refine Finset.eq_of_subset_of_card_le ?_ ?_
      · intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rw [mem_neighborFinset]; rcases hz with rfl | rfl | rfl | rfl; exact hwu; exact hvw.symm; exact hxw.symm; exact hyw.symm
      · rw [card_neighborFinset_eq_degree, hw4, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair hxy]
        · simp [hxv.ne.symm, hyv.ne.symm]
        · simp [huv.ne, hxu.ne.symm, hyu.ne.symm]
    intro z hz; have hm : z ∈ ({u, v, x, y} : Finset V) := heq ▸ (mem_neighborFinset G w z).mpr hz
    simpa only [Finset.mem_insert, Finset.mem_singleton] using hm
  have hNx : ∀ z, G.Adj x z → z = u ∨ z = v ∨ z = w := by
    have heq : G.neighborFinset x = {u, v, w} := by
      symm; refine Finset.eq_of_subset_of_card_le ?_ ?_
      · intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rw [mem_neighborFinset]; rcases hz with rfl | rfl | rfl; exact hxu; exact hxv; exact hxw
      · rw [card_neighborFinset_eq_degree, hx3, Finset.card_insert_of_notMem, Finset.card_pair hvw.ne]
        simp [huv.ne, hwu.ne.symm]
    intro z hz; have hm : z ∈ ({u, v, w} : Finset V) := heq ▸ (mem_neighborFinset G x z).mpr hz
    simpa only [Finset.mem_insert, Finset.mem_singleton] using hm
  -- 3-path decomposition of the 9-edge block `K₅ - e` starting at `y`:
  -- `Q₁ = [y, u, v, w]`, `Q₂ = [y, v, x, u, w]`, `Q₃ = [x, w, y]`!
  let Q₁ : PathPiece G := ⟨y, w, Walk.cons hyu (Walk.cons huv (Walk.cons hvw Walk.nil)),
    by rw [Walk.isPath_def]; simp [hyu.ne, hyv.ne, hyw.ne, huv.ne, hwu.ne.symm, hvw.ne], hyw.ne⟩
  let Q₂ : PathPiece G := ⟨y, w, Walk.cons hyv (Walk.cons hxv.symm (Walk.cons hxu (Walk.cons hwu.symm Walk.nil))),
    by rw [Walk.isPath_def]; simp [hyv.ne, hxy.symm, hyu.ne, hyw.ne, hxv.ne.symm, huv.ne.symm, hvw.ne, hxu.ne, hxw.ne, hwu.ne.symm], hyw.ne⟩
  let Q₃ : PathPiece G := ⟨x, y, Walk.cons hxw (Walk.cons hyw.symm Walk.nil),
    by rw [Walk.isPath_def]; simp [hxw.ne, hxy, hyw.ne.symm], hxy⟩
  have hQ12 : Disjoint Q₁.walk.toSubgraph.edgeSet Q₂.walk.toSubgraph.edgeSet := by
    rw [Set.disjoint_left]; intro s h1 h2
    simp only [Q₁, Q₂, Walk.mem_edges_toSubgraph, Walk.edges_cons, Walk.edges_nil, List.mem_cons, List.not_mem_nil, or_false] at h1 h2
    rcases h1 with rfl | rfl | rfl <;> rcases h2 with h | h | h | h <;>
    rcases Sym2.eq_iff.mp h with ⟨l, r⟩ | ⟨l, r⟩ <;>
    first | exact huv.ne l | exact huv.ne r | exact huv.ne l.symm | exact huv.ne r.symm
          | exact hvw.ne l | exact hvw.ne r | exact hvw.ne l.symm | exact hvw.ne r.symm
          | exact hwu.ne l | exact hwu.ne r | exact hwu.ne l.symm | exact hwu.ne r.symm
          | exact hxu.ne l | exact hxu.ne r | exact hxu.ne l.symm | exact hxu.ne r.symm
          | exact hxv.ne l | exact hxv.ne r | exact hxv.ne l.symm | exact hxv.ne r.symm
          | exact hxw.ne l | exact hxw.ne r | exact hxw.ne l.symm | exact hxw.ne r.symm
          | exact hyu.ne l | exact hyu.ne r | exact hyu.ne l.symm | exact hyu.ne r.symm
          | exact hyv.ne l | exact hyv.ne r | exact hyv.ne l.symm | exact hyv.ne r.symm
          | exact hyw.ne l | exact hyw.ne r | exact hyw.ne l.symm | exact hyw.ne r.symm
          | exact hxy l | exact hxy r | exact hxy l.symm
  have hQ13 : Disjoint Q₁.walk.toSubgraph.edgeSet Q₃.walk.toSubgraph.edgeSet := by
    rw [Set.disjoint_left]; intro s h1 h2
    simp only [Q₁, Q₃, Walk.mem_edges_toSubgraph, Walk.edges_cons, Walk.edges_nil, List.mem_cons, List.not_mem_nil, or_false] at h1 h2
    rcases h1 with rfl | rfl | rfl <;> rcases h2 with h | h <;>
    rcases Sym2.eq_iff.mp h with ⟨l, r⟩ | ⟨l, r⟩ <;>
    first | exact hxy l | exact hxy r | exact hxy l.symm | exact hxy r.symm
          | exact huv.ne l | exact huv.ne r | exact huv.ne l.symm | exact huv.ne r.symm
          | exact hvw.ne l | exact hvw.ne r | exact hvw.ne l.symm | exact hvw.ne r.symm
          | exact hwu.ne l | exact hwu.ne r | exact hwu.ne l.symm | exact hwu.ne r.symm
          | exact hxu.ne l | exact hxu.ne r | exact hxu.ne l.symm | exact hxu.ne r.symm
          | exact hxv.ne l | exact hxv.ne r | exact hxv.ne l.symm | exact hxv.ne r.symm
          | exact hxw.ne l | exact hxw.ne r | exact hxw.ne l.symm | exact hxw.ne r.symm
          | exact hyu.ne l | exact hyu.ne r | exact hyu.ne l.symm | exact hyu.ne r.symm
          | exact hyv.ne l | exact hyv.ne r | exact hyv.ne l.symm
  have hQ23 : Disjoint Q₂.walk.toSubgraph.edgeSet Q₃.walk.toSubgraph.edgeSet := by
    rw [Set.disjoint_left]; intro s h1 h2
    simp only [Q₂, Q₃, Walk.mem_edges_toSubgraph, Walk.edges_cons, Walk.edges_nil, List.mem_cons, List.not_mem_nil, or_false] at h1 h2
    rcases h1 with rfl | rfl | rfl | rfl <;> rcases h2 with h | h <;>
    rcases Sym2.eq_iff.mp h with ⟨l, r⟩ | ⟨l, r⟩ <;>
    first | exact hxy l | exact hxy r | exact hxy l.symm | exact hxy r.symm
          | exact huv.ne l | exact huv.ne r | exact huv.ne l.symm | exact huv.ne r.symm
          | exact hvw.ne l | exact hvw.ne r | exact hvw.ne l.symm | exact hvw.ne r.symm
          | exact hwu.ne l | exact hwu.ne r | exact hwu.ne l.symm | exact hwu.ne r.symm
          | exact hxu.ne l | exact hxu.ne r | exact hxu.ne l.symm | exact hxu.ne r.symm
          | exact hxv.ne l | exact hxv.ne r | exact hxv.ne l.symm | exact hxv.ne r.symm
          | exact hxw.ne l | exact hxw.ne r | exact hxw.ne l.symm | exact hxw.ne r.symm
          | exact hyu.ne l | exact hyu.ne r | exact hyu.ne l.symm | exact hyu.ne r.symm
          | exact hyv.ne l | exact hyv.ne r | exact hyv.ne l.symm | exact hyv.ne r.symm
  have hQ_blk_e : edgeUnion [Q₁, Q₂, Q₃] =
      {s(u, v), s(v, w), s(w, u), s(x, u), s(x, v), s(x, w), s(y, u), s(y, v), s(y, w)} := by
    ext e
    simp only [mem_edgeUnion_iff'', List.mem_cons, List.not_mem_nil, or_false,
      Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨Q, rfl | rfl | rfl, hQ⟩
      · simp only [Q₁, Walk.mem_edges_toSubgraph, Walk.edges_cons, Walk.edges_nil, List.mem_cons, List.not_mem_nil, or_false] at hQ
        rcases hQ with rfl | rfl | rfl <;> simp
      · simp only [Q₂, Walk.mem_edges_toSubgraph, Walk.edges_cons, Walk.edges_nil, List.mem_cons, List.not_mem_nil, or_false] at hQ
        rcases hQ with rfl | rfl | rfl | rfl
        · simp
        · rw [Sym2.eq_swap]; simp
        · simp
        · rw [Sym2.eq_swap]; simp
      · simp only [Q₃, Walk.mem_edges_toSubgraph, Walk.edges_cons, Walk.edges_nil, List.mem_cons, List.not_mem_nil, or_false] at hQ
        rcases hQ with rfl | rfl
        · simp
        · rw [Sym2.eq_swap]; simp
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      · exact ⟨Q₁, Or.inl rfl, by simp [Q₁]⟩
      · exact ⟨Q₁, Or.inl rfl, by simp [Q₁]⟩
      · exact ⟨Q₂, Or.inr (Or.inl rfl), by rw [Sym2.eq_swap]; simp [Q₂]⟩
      · exact ⟨Q₂, Or.inr (Or.inl rfl), by simp [Q₂]⟩
      · exact ⟨Q₂, Or.inr (Or.inl rfl), by rw [Sym2.eq_swap]; simp [Q₂]⟩
      · exact ⟨Q₃, Or.inr (Or.inr rfl), by simp [Q₃]⟩
      · exact ⟨Q₁, Or.inl rfl, by simp [Q₁]⟩
      · exact ⟨Q₂, Or.inr (Or.inl rfl), by simp [Q₂]⟩
      · exact ⟨Q₃, Or.inr (Or.inr rfl), by rw [Sym2.eq_swap]; simp [Q₃]⟩
  -- Every edge of `G` is EITHER inside `H` (`S`) OR in `edgeUnion [Q₁, Q₂, Q₃]`!
  have hpart_G : Disjoint ((Sym2.map Subtype.val) '' H.edgeSet) (edgeUnion [Q₁, Q₂, Q₃]) ∧
      ((Sym2.map Subtype.val) '' H.edgeSet) ∪ edgeUnion [Q₁, Q₂, Q₃] = G.edgeSet := by
    rw [hQ_blk_e]
    constructor
    · rw [Set.disjoint_left]
      rintro e ⟨e₀, _, rfl⟩ heB
      induction e₀ using Sym2.ind with | _ p q =>
      simp only [Sym2.map_mk, Set.mem_insert_iff, Set.mem_singleton_iff] at heB
      rcases heB with h | h | h | h | h | h | h | h | h <;>
      rcases Sym2.eq_iff.mp h with ⟨l, r⟩ | ⟨l, r⟩ <;>
      solve | (apply p.2; simp [l]) | (apply q.2; simp [r])
    · ext e; induction e using Sym2.ind with | _ p q =>
      simp only [Set.mem_union, Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro (⟨e₀, he₀, heq⟩ | h | h | h | h | h | h | h | h | h)
        · induction e₀ using Sym2.ind with | _ a b =>
          rw [← heq]; exact he₀
        · rw [h]; exact huv
        · rw [h]; exact hvw
        · rw [h]; exact hwu
        · rw [h]; exact hxu
        · rw [h]; exact hxv
        · rw [h]; exact hxw
        · rw [h]; exact hyu
        · rw [h]; exact hyv
        · rw [h]; exact hyw
      · intro hpq
        change G.Adj p q at hpq
        by_cases hp : p ∈ S
        · by_cases hq : q ∈ S
          · exact Or.inl ⟨s(⟨p, hp⟩, ⟨q, hq⟩), hpq, rfl⟩
          · simp only [S, Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_not] at hq
            rcases hq with hq | hq | hq | hq <;> subst q
            · rcases hNu p hpq.symm with h | h | h | h
              · exact absurd (by simp [h]) hp
              · exact absurd (by simp [h]) hp
              · exact absurd (by simp [h]) hp
              · subst p; right; simp
            · rcases hNv p hpq.symm with h | h | h | h
              · exact absurd (by simp [h]) hp
              · exact absurd (by simp [h]) hp
              · exact absurd (by simp [h]) hp
              · subst p; right; simp
            · rcases hNw p hpq.symm with h | h | h | h
              · exact absurd (by simp [h]) hp
              · exact absurd (by simp [h]) hp
              · exact absurd (by simp [h]) hp
              · subst p; right; simp
            · rcases hNx p hpq.symm with h | h | h <;> exact absurd (by simp [h]) hp
        · simp only [S, Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_not] at hp
          rcases hp with hp | hp | hp | hp <;> subst p
          · rcases hNu q hpq with h | h | h | h <;> subst q <;> (right; simp)
          · rcases hNv q hpq with h | h | h | h <;> subst q <;> (right; simp)
          · rcases hNw q hpq with h | h | h | h <;> subst q <;> (right; simp)
          · rcases hNx q hpq with h | h | h <;> subst q <;> (right; simp)
  -- Part 2: `IsK3 H` → `bp_C5c_k5me_deg3_k3`!
  have hk3_case : IsK3 H → ∃ L : List (PathPiece G), IsPathListDecomp G L ∧ L.length ≤ 3 := by
    intro hK3
    have hcard_er : (Finset.univ.erase (⟨y, hyS⟩ : S)).card = 2 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hK3.1]
    obtain ⟨aS, bS, habS, her⟩ := Finset.card_eq_two.mp hcard_er
    have ha_ne_y : aS ≠ ⟨y, hyS⟩ := (Finset.mem_erase.mp (her ▸ (by simp : aS ∈ ({aS, bS} : Finset S)))).1
    have hb_ne_y : bS ≠ ⟨y, hyS⟩ := (Finset.mem_erase.mp (her ▸ (by simp : bS ∈ ({aS, bS} : Finset S)))).1
    have hya : G.Adj y aS.1 := hK3.2 ⟨y, hyS⟩ aS ha_ne_y.symm
    have hyb : G.Adj y bS.1 := hK3.2 ⟨y, hyS⟩ bS hb_ne_y.symm
    have hab : G.Adj aS.1 bS.1 := hK3.2 aS bS habS
    have ha_out : aS.1 ≠ u ∧ aS.1 ≠ v ∧ aS.1 ≠ w ∧ aS.1 ≠ x := by
      have := aS.2; simp only [S, Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at this; exact this
    have hb_out : bS.1 ≠ u ∧ bS.1 ≠ v ∧ bS.1 ≠ w ∧ bS.1 ≠ x := by
      have := bS.2; simp only [S, Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at this; exact this
    have hall_S : ∀ q : S, q = ⟨y, hyS⟩ ∨ q = aS ∨ q = bS := by
      intro q
      by_cases hqy : q = ⟨y, hyS⟩
      · exact Or.inl hqy
      · have hm : q ∈ ({aS, bS} : Finset S) := her ▸ Finset.mem_erase.mpr ⟨hqy, Finset.mem_univ q⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm; exact Or.inr hm
    refine bp_C5c_k5me_deg3_k3 G huv hvw hwu hxu hxv hxw hyu hyv hyw hya hyb hab
      hxy ha_out.2.2.2.symm hb_out.2.2.2.symm ha_out.1.symm hb_out.1.symm
      ha_out.2.1.symm hb_out.2.1.symm ha_out.2.2.1.symm hb_out.2.2.1.symm ?_
    intro p q hpq
    have hm : s(p, q) ∈ ((Sym2.map Subtype.val) '' H.edgeSet) ∪ edgeUnion [Q₁, Q₂, Q₃] := hpart_G.2.symm ▸ hpq
    rcases hm with ⟨e₀, he₀, heq⟩ | hB
    · induction e₀ using Sym2.ind with | _ r s =>
      rw [← heq]; simp only [Sym2.map_mk]
      rcases hall_S r with rfl | rfl | rfl <;> rcases hall_S s with rfl | rfl | rfl
      · exact absurd he₀ (H.loopless.irrefl _)
      · simp
      · simp
      · rw [Sym2.eq_swap]; simp
      · exact absurd he₀ (H.loopless.irrefl _)
      · simp
      · rw [Sym2.eq_swap]; simp
      · rw [Sym2.eq_swap]; simp
      · exact absurd he₀ (H.loopless.irrefl _)
    · rw [hQ_blk_e] at hB
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hB ⊢
      rcases hB with h | h | h | h | h | h | h | h | h <;> simp [h]
  -- Part 3: General lift via `block_glue_at_vertex`!
  refine ⟨hS_card, hk3_case, fun {instH} hdeg_pos L' hL' => ?_⟩
  have hpos' : 0 < (H.neighborFinset ⟨y, hyS⟩).card := by
    rw [card_neighborFinset_eq_degree]; convert hdeg_pos
  obtain ⟨z₀, hz₀⟩ := Finset.card_pos.mp hpos'
  have hyz₀ : H.Adj ⟨y, hyS⟩ z₀ := (mem_neighborFinset H _ _).mp hz₀
  obtain ⟨P', hP'L, heP'⟩ := (mem_edgeUnion_iff'' L' s(⟨y, hyS⟩, z₀)).mp (hL'.2.symm ▸ hyz₀)
  have hyP' : ⟨y, hyS⟩ ∈ P'.walk.support :=
    Walk.fst_mem_support_of_mem_edges P'.walk ((Walk.mem_edges_toSubgraph _).mp heP')
  exact block_glue_at_vertex (fun h => h) Q₁ Q₂ Q₃ rfl rfl
    (fun z hz hzS => by
      simp only [Q₁, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl | rfl | rfl
      · rfl
      · exact absurd (by simp) hzS
      · exact absurd (by simp) hzS
      · exact absurd (by simp) hzS)
    (fun z hz hzS => by
      simp only [Q₂, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl | rfl | rfl | rfl
      · rfl
      · exact absurd (by simp) hzS
      · exact absurd (by simp) hzS
      · exact absurd (by simp) hzS
      · exact absurd (by simp) hzS)
    hQ12 hQ13 hQ23 hpart_G.1 hpart_G.2 L' hL' P' hP'L hyP'

/-! ## 6.2 `bp_C5c_k5me_deg5_lift` (`K₅ - e` Block with `deg x = 5` → `+1` Path Lift!) -/

/-- Helper: a simple path `P : PathPiece H` CANNOT contain 3 distinct edges incident to `t`! -/
private lemma path_no_three_edges_at' {V : Type*} [DecidableEq V] {H : SimpleGraph V}
    (P : PathPiece H) {t a b c : V} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha : s(t, a) ∈ P.walk.edges) (hb : s(t, b) ∈ P.walk.edges) (hc : s(t, c) ∈ P.walk.edges) :
    False := by
  have ht_in : t ∈ P.walk.support := Walk.fst_mem_support_of_mem_edges P.walk ha
  have ht1 : t ≠ P.fst := fun h => by
    obtain ⟨z, hz⟩ := path_fst_unique_edge P h.symm
    exact hab ((hz a ha).trans (hz b hb).symm)
  have ht2 : t ≠ P.snd := fun h => by
    obtain ⟨z, hz⟩ := path_fst_unique_edge P.reverse h.symm
    exact hab ((hz a (by simp [PathPiece.reverse, ha])).trans (hz b (by simp [PathPiece.reverse, hb])).symm)
  obtain ⟨Q₁, Q₂, hQ1, hQ2, _, hQcov, _, _⟩ := split_internal P ht_in ht1 ht2
  obtain ⟨z1, hz1⟩ := path_fst_unique_edge Q₁ hQ1
  obtain ⟨z2, hz2⟩ := path_fst_unique_edge Q₂ hQ2
  have hin : ∀ q, s(t, q) ∈ P.walk.edges → q = z1 ∨ q = z2 := fun q hq => by
    have hm : s(t, q) ∈ Q₁.walk.toSubgraph.edgeSet ∪ Q₂.walk.toSubgraph.edgeSet :=
      hQcov ▸ (Walk.mem_edges_toSubgraph _).mpr hq
    rcases hm with hm1 | hm2
    · exact Or.inl (hz1 q ((Walk.mem_edges_toSubgraph _).mp hm1))
    · exact Or.inr (hz2 q ((Walk.mem_edges_toSubgraph _).mp hm2))
  rcases hin a ha with ea | ea <;> rcases hin b hb with eb | eb <;> rcases hin c hc with ec | ec
  · exact hab (ea.trans eb.symm)
  · exact hab (ea.trans eb.symm)
  · exact hac (ea.trans ec.symm)
  · exact hbc (eb.trans ec.symm)
  · exact hbc (eb.trans ec.symm)
  · exact hac (ea.trans ec.symm)
  · exact hab (ea.trans eb.symm)
  · exact hab (ea.trans eb.symm)

/-- Helper: drop the first edge `s(x, y)` of a `PathPiece H` starting at `x` with first step `x → y`.
Either `P` is the single edge `[x, y]`, or dropping `s(x, y)` yields a `PathPiece H` starting at `y`,
avoiding `x`, with edge set `P.edgeSet \ {s(x, y)}`! -/
private lemma drop_first_edge_of_path {V : Type*} [DecidableEq V] {H : SimpleGraph V}
    (P : PathPiece H) {x y : V} (hx : P.fst = x) (he : s(x, y) ∈ P.walk.edges) :
    (P.walk.toSubgraph.edgeSet = {s(x, y)}) ∨
    (∃ P' : PathPiece H,
      P'.fst = y ∧
      x ∉ P'.walk.support ∧
      P'.walk.toSubgraph.edgeSet = P.walk.toSubgraph.edgeSet \ {s(x, y)}) := by
  rcases P with ⟨p1, p2, wp, hwp, hnep⟩
  dsimp only at hx he ⊢; subst p1
  cases wp with
  | nil => exact absurd rfl hnep
  | @cons _ z _ hxz r' =>
    have hnd := hwp.support_nodup
    rw [Walk.support_cons, List.nodup_cons] at hnd
    have hyz : y = z := by
      simp only [Walk.edges_cons, List.mem_cons] at he
      rcases he with h1 | h2
      · rcases Sym2.eq_iff.mp h1 with ⟨_, r⟩ | ⟨l, _⟩
        · exact r
        · exact absurd l hxz.ne
      · exact absurd (Walk.fst_mem_support_of_mem_edges r' h2) hnd.1
    subst hyz
    cases r' with
    | nil => left; ext e; simp
    | @cons _ z2 _ hzz2 r'' =>
      right
      have hne_zp2 : y ≠ p2 := by
        intro h; subst h
        have hnd2 := hwp.of_cons.support_nodup
        rw [Walk.support_cons, List.nodup_cons] at hnd2
        exact hnd2.1 (Walk.end_mem_support r'')
      refine ⟨⟨y, p2, Walk.cons hzz2 r'', hwp.of_cons, hne_zp2⟩, rfl, hnd.1, ?_⟩
      ext e
      simp only [Set.mem_sdiff, Set.mem_singleton_iff, Walk.mem_edges_toSubgraph, Walk.edges_cons, List.mem_cons]
      constructor
      · intro h
        refine ⟨Or.inr h, fun heq => ?_⟩
        rw [heq] at h
        exact hnd.1 (Walk.fst_mem_support_of_mem_edges (Walk.cons hzz2 r'') (List.mem_cons.mpr h))
      · rintro ⟨rfl | h, hne⟩
        · exact absurd rfl hne
        · exact h

/-- **`C5c` `K₅ - e` (`deg x = 5`) Lift (`bp_C5c_k5me_deg5_lift`):**
Given a `K₅ - e` block `{u, v, w, x, y}` (`deg u = deg v = deg w = 4`, `¬G.Adj x y`, `deg x = 5`):
Let `S := ({u, v, w}ᶜ : Set V)` (`|S| = |V| - 3`) and `H := bpAddVirtualEdge G S ⟨x, hxS⟩ ⟨y, hyS⟩`.
Then:
1. `Fintype.card S = Fintype.card V - 3`, `H.degree ⟨x, hxS⟩ = 3` (ODD!), and `∀ z : S, H.degree z ≤ G.degree z.1`.
2. Given ANY `IsPathListDecomp H L'`, `G` decomposes into `L` with **`L.length = L'.length + 1`**!
   (Note: `⌊(n - 3)/2⌋ + 1 ≤ ⌊n/2⌋` for ALL `n`, AND even if `H = K₅ - e` (`n = 8`), `3 + 1 = 4 = ⌊8/2⌋`!) -/
theorem bp_C5c_k5me_deg5_lift {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {u v w x y : V}
    (huv : G.Adj u v) (hvw : G.Adj v w) (hwu : G.Adj w u)
    (hxu : G.Adj x u) (hxv : G.Adj x v) (hxw : G.Adj x w)
    (hyu : G.Adj y u) (hyv : G.Adj y v) (hyw : G.Adj y w)
    (hxy : x ≠ y) (hnxy : ¬G.Adj x y)
    (hu4 : G.degree u = 4) (hv4 : G.degree v = 4) (hw4 : G.degree w = 4) (hx5 : G.degree x = 5) :
    let S : Set V := ({u, v, w}ᶜ : Set V)
    have hxS : x ∈ S := by simp [S, hxu.ne, hxv.ne, hxw.ne]
    have hyS : y ∈ S := by simp [S, hyu.ne, hyv.ne, hyw.ne]
    let H : SimpleGraph S := bpAddVirtualEdge G S ⟨x, hxS⟩ ⟨y, hyS⟩
    Fintype.card S = Fintype.card V - 3 ∧
    (∀ [DecidableRel H.Adj], H.degree ⟨x, hxS⟩ = 3) ∧
    (∀ L' : List (PathPiece H), IsPathListDecomp H L' →
      ∃ L : List (PathPiece G), IsPathListDecomp G L ∧ L.length = L'.length + 1) := by
  classical
  intro S hxS hyS H
  let xS : S := ⟨x, hxS⟩
  let yS : S := ⟨y, hyS⟩
  have hxyS : xS ≠ yS := fun h => hxy (congrArg Subtype.val h)
  have hS_card : Fintype.card S = Fintype.card V - 3 := by
    have h1 : Fintype.card S = (Finset.univ \ ({u, v, w} : Finset V)).card := by
      rw [Fintype.card_subtype]; congr 1; ext z; simp [S]
    rw [h1, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
      Finset.card_insert_of_notMem, Finset.card_pair hvw.ne]
    simp [huv.ne, hwu.ne.symm]
  -- Exact neighborhoods of `u, v, w`: NO edges leave `{u, v, w}` except to `x, y`!
  have hNu : ∀ z, G.Adj u z → z = v ∨ z = w ∨ z = x ∨ z = y := by
    have heq : G.neighborFinset u = {v, w, x, y} := by
      symm; refine Finset.eq_of_subset_of_card_le ?_ ?_
      · intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rw [mem_neighborFinset]; rcases hz with rfl | rfl | rfl | rfl; exact huv; exact hwu.symm; exact hxu.symm; exact hyu.symm
      · rw [card_neighborFinset_eq_degree, hu4, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair hxy]
        · simp [hxw.ne.symm, hyw.ne.symm]
        · simp [hvw.ne, hxv.ne.symm, hyv.ne.symm]
    intro z hz; have hm : z ∈ ({v, w, x, y} : Finset V) := heq ▸ (mem_neighborFinset G u z).mpr hz
    simpa only [Finset.mem_insert, Finset.mem_singleton] using hm
  have hNv : ∀ z, G.Adj v z → z = u ∨ z = w ∨ z = x ∨ z = y := by
    have heq : G.neighborFinset v = {u, w, x, y} := by
      symm; refine Finset.eq_of_subset_of_card_le ?_ ?_
      · intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rw [mem_neighborFinset]; rcases hz with rfl | rfl | rfl | rfl; exact huv.symm; exact hvw; exact hxv.symm; exact hyv.symm
      · rw [card_neighborFinset_eq_degree, hv4, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair hxy]
        · simp [hxw.ne.symm, hyw.ne.symm]
        · simp [hwu.ne.symm, hxu.ne.symm, hyu.ne.symm]
    intro z hz; have hm : z ∈ ({u, w, x, y} : Finset V) := heq ▸ (mem_neighborFinset G v z).mpr hz
    simpa only [Finset.mem_insert, Finset.mem_singleton] using hm
  have hNw : ∀ z, G.Adj w z → z = u ∨ z = v ∨ z = x ∨ z = y := by
    have heq : G.neighborFinset w = {u, v, x, y} := by
      symm; refine Finset.eq_of_subset_of_card_le ?_ ?_
      · intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rw [mem_neighborFinset]; rcases hz with rfl | rfl | rfl | rfl; exact hwu; exact hvw.symm; exact hxw.symm; exact hyw.symm
      · rw [card_neighborFinset_eq_degree, hw4, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair hxy]
        · simp [hxv.ne.symm, hyv.ne.symm]
        · simp [huv.ne, hxu.ne.symm, hyu.ne.symm]
    intro z hz; have hm : z ∈ ({u, v, x, y} : Finset V) := heq ▸ (mem_neighborFinset G w z).mpr hz
    simpa only [Finset.mem_insert, Finset.mem_singleton] using hm
  -- `H.degree xS = 3` (since `G.degree x = 5`, losing `{u, v, w}` = `-3` and gaining `yS` = `+1`!)
  have hdeg_xS : H.degree xS = 3 := by
    have hnb_eq : insert y (G.neighborFinset x) = insert u (insert v (insert w ((H.neighborFinset xS).image Subtype.val))) := by
      ext z; simp only [Finset.mem_insert, mem_neighborFinset, Finset.mem_image, Subtype.exists]
      constructor
      · rintro (hzy | hxz)
        · subst z; exact Or.inr (Or.inr (Or.inr ⟨y, hyS, Or.inr ⟨hxyS, rfl⟩, rfl⟩))
        · by_cases hzu : z = u
          · exact Or.inl hzu
          · by_cases hzv : z = v
            · exact Or.inr (Or.inl hzv)
            · by_cases hzw : z = w
              · exact Or.inr (Or.inr (Or.inl hzw))
              · exact Or.inr (Or.inr (Or.inr ⟨z, by simp [S, hzu, hzv, hzw], Or.inl hxz, rfl⟩))
      · rintro (rfl | rfl | rfl | ⟨z, hzS, hxzH, rfl⟩)
        · exact Or.inr hxu
        · exact Or.inr hxv
        · exact Or.inr hxw
        · rcases hxzH with hG | ⟨_, heq⟩
          · exact Or.inr hG
          · rcases Sym2.eq_iff.mp heq with ⟨_, r⟩ | ⟨l, _⟩
            · exact Or.inl (congrArg Subtype.val r)
            · exact absurd (congrArg Subtype.val l) hxy
    have hy_not : y ∉ G.neighborFinset x := by rw [mem_neighborFinset]; exact hnxy
    have hu_not : u ∉ insert v (insert w ((H.neighborFinset xS).image Subtype.val)) := by
      simp only [Finset.mem_insert, Finset.mem_image, not_or, not_exists, not_and]
      exact ⟨huv.ne, hwu.ne.symm, fun q _ hq => q.2 (by simp [S, hq])⟩
    have hv_not : v ∉ insert w ((H.neighborFinset xS).image Subtype.val) := by
      simp only [Finset.mem_insert, Finset.mem_image, not_or, not_exists, not_and]
      exact ⟨hvw.ne, fun q _ hq => q.2 (by simp [S, hq])⟩
    have hw_not : w ∉ (H.neighborFinset xS).image Subtype.val := by
      simp only [Finset.mem_image, not_exists, not_and]
      exact fun q _ hq => q.2 (by simp [S, hq])
    have hc := congrArg Finset.card hnb_eq
    rw [Finset.card_insert_of_notMem hy_not, Finset.card_insert_of_notMem hu_not,
      Finset.card_insert_of_notMem hv_not, Finset.card_insert_of_notMem hw_not,
      Finset.card_image_of_injective _ Subtype.val_injective,
      card_neighborFinset_eq_degree, card_neighborFinset_eq_degree, hx5] at hc
    omega
  -- Edge partition: `G.edgeSet = ((Sym2.map Subtype.val) '' (H.edgeSet \ {s(xS, yS)})) ∪ K5me_edges`!
  let E_blk : Set (Sym2 V) := {s(u, v), s(v, w), s(w, u), s(x, u), s(x, v), s(x, w), s(y, u), s(y, v), s(y, w)}
  have hother : ∀ {a b : S}, H.Adj a b → s(a, b) ≠ s(xS, yS) → G.Adj a.1 b.1 := by
    intro a b hab hne; rcases hab with hG | ⟨_, heq⟩; exact hG; exact absurd heq hne
  have hH_real_disj_blk : Disjoint ((Sym2.map Subtype.val) '' (H.edgeSet \ {s(xS, yS)})) E_blk := by
    rw [Set.disjoint_left]; rintro e ⟨e₀, _, rfl⟩ heB
    induction e₀ using Sym2.ind with | _ a b =>
    simp only [Sym2.map_mk, E_blk, Set.mem_insert_iff, Set.mem_singleton_iff] at heB
    rcases heB with h | h | h | h | h | h | h | h | h <;>
    rcases Sym2.eq_iff.mp h with ⟨l, r⟩ | ⟨l, r⟩ <;>
    solve | (apply a.2; simp [S, l]) | (apply b.2; simp [S, r])
  have hH_real_cov_G : ((Sym2.map Subtype.val) '' (H.edgeSet \ {s(xS, yS)})) ∪ E_blk = G.edgeSet := by
    ext e; induction e using Sym2.ind with | _ p q =>
    simp only [Set.mem_union, Set.mem_image, Set.mem_sdiff, Set.mem_singleton_iff, E_blk,
      Set.mem_insert_iff]
    constructor
    · rintro (⟨e₀, ⟨he₀, hne⟩, heq⟩ | h | h | h | h | h | h | h | h | h)
      · induction e₀ using Sym2.ind with | _ a b =>
        rw [← heq]; exact hother he₀ hne
      · rw [h]; exact huv
      · rw [h]; exact hvw
      · rw [h]; exact hwu
      · rw [h]; exact hxu
      · rw [h]; exact hxv
      · rw [h]; exact hxw
      · rw [h]; exact hyu
      · rw [h]; exact hyv
      · rw [h]; exact hyw
    · intro hpq
      change G.Adj p q at hpq
      by_cases hp : p ∈ S
      · by_cases hq : q ∈ S
        · left
          refine ⟨s(⟨p, hp⟩, ⟨q, hq⟩), ⟨Or.inl hpq, fun heq => ?_⟩, rfl⟩
          rcases Sym2.eq_iff.mp heq with ⟨l, r⟩ | ⟨l, r⟩
          · have hl : p = x := congrArg Subtype.val l
            have hr : q = y := congrArg Subtype.val r
            rw [hl, hr] at hpq; exact hnxy hpq
          · have hl : p = y := congrArg Subtype.val l
            have hr : q = x := congrArg Subtype.val r
            rw [hl, hr] at hpq; exact hnxy hpq.symm
        · simp only [S, Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_not] at hq
          rcases hq with rfl | rfl | rfl
          · rcases hNu p hpq.symm with rfl | rfl | rfl | rfl
            · exact absurd (by simp) hp
            · exact absurd (by simp) hp
            · right; simp
            · right; simp
          · rcases hNv p hpq.symm with rfl | rfl | rfl | rfl
            · exact absurd (by simp) hp
            · exact absurd (by simp) hp
            · right; simp
            · right; simp
          · rcases hNw p hpq.symm with rfl | rfl | rfl | rfl
            · exact absurd (by simp) hp
            · exact absurd (by simp) hp
            · right; simp
            · right; simp
      · simp only [S, Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_not] at hp
        rcases hp with rfl | rfl | rfl
        · rcases hNu q hpq with rfl | rfl | rfl | rfl <;> (right; simp)
        · rcases hNv q hpq with rfl | rfl | rfl | rfl <;> (right; simp)
        · rcases hNw q hpq with rfl | rfl | rfl | rfl <;> (right; simp)
  -- Lift ANY `IsPathListDecomp H L'` to `L` with `L.length = L'.length + 1`!
  refine ⟨hS_card, fun {instH} => by convert hdeg_xS, fun L' ⟨hpd', hu'⟩ => ?_⟩
  have hxyH : H.Adj xS yS := Or.inr ⟨hxyS, rfl⟩
  obtain ⟨P₁, hP1L, hP1_xy⟩ := (mem_edgeUnion_iff'' L' s(xS, yS)).mp (hu'.symm ▸ hxyH)
  have hdisj_L' := pairwiseEdgeDisj_forall hpd'
  -- Every `Q ∈ L'` with `Q ≠ P₁` avoids `s(xS, yS)`, so lifts cleanly via `liftPathToG`!
  have hQ_no_xy : ∀ Q ∈ L', Q ≠ P₁ → s(xS, yS) ∉ Q.walk.edges := fun Q hQL hQP1 h =>
    Set.disjoint_left.mp (hdisj_L' Q hQL P₁ hP1L hQP1) ((Walk.mem_edges_toSubgraph _).mpr h) hP1_xy
  have hQ_all_G : ∀ Q ∈ L', Q ≠ P₁ → ∀ e ∈ Q.walk.edges, e.map Subtype.val ∈ G.edgeSet := by
    intro Q hQL hQP1 e he
    induction e using Sym2.ind with | _ a b =>
    simpa only [Sym2.map_mk, SimpleGraph.mem_edgeSet] using
      hother (Walk.adj_of_mem_edges Q.walk he) (fun h => hQ_no_xy Q hQL hQP1 (h ▸ he))
  have hmap_inj : Function.Injective (Sym2.map (Subtype.val : S → V)) := Sym2.map.injective Subtype.val_injective
  -- Helper: given a replacement list `M` of length `3` replacing TWO distinct paths `P₁, P_x ∈ L'`
  -- covering `(map '' ((P₁ ∪ P_x) \ {s(xS, yS)})) ∪ E_blk`, build the full `IsPathListDecomp G` of length `L'.length + 1`!
  have hreplace_two : ∀ (P_x : PathPiece H) (hPxL : P_x ∈ L') (hPx_ne : P_x ≠ P₁)
      (M : List (PathPiece G)) (hM_len : M.length = 3) (hM_pd : PairwiseEdgeDisj M)
      (hM_cov : edgeUnion M =
        ((Sym2.map Subtype.val) '' ((P₁.walk.toSubgraph.edgeSet ∪ P_x.walk.toSubgraph.edgeSet) \ {s(xS, yS)})) ∪ E_blk),
      ∃ L : List (PathPiece G), IsPathListDecomp G L ∧ L.length = L'.length + 1 := by
    intro P_x hPxL hPx_ne M hM_len hM_pd hM_cov
    let L_keep_H : List (PathPiece H) := L'.filter (fun Q => decide (Q ≠ P₁ ∧ Q ≠ P_x))
    have hkeep_len : L_keep_H.length + 2 = L'.length := by
      have hnd_L' : L'.Nodup := by
        -- `PairwiseEdgeDisj` implies `Nodup` since every `PathPiece` has ≥ 1 edge!
        have : ∀ l : List (PathPiece H), PairwiseEdgeDisj l → l.Nodup := by
          intro l hl; induction l with
          | nil => exact List.nodup_nil
          | cons A tl ih =>
            rw [PairwiseEdgeDisj, List.pairwise_cons] at hl
            rw [List.nodup_cons]
            refine ⟨fun hAm => ?_, ih hl.2⟩
            have hAA := hl.1 A hAm
            rcases A with ⟨a1, a2, wa, _, hnea⟩; dsimp only at hAA
            cases wa with
            | nil => exact hnea rfl
            | @cons _ z _ haz w' =>
              have hm : s(a1, z) ∈ (Walk.cons haz w').toSubgraph.edgeSet := by simp
              exact Set.disjoint_left.mp hAA hm hm
        exact this L' hpd'
      have hnd_keep : L_keep_H.Nodup := hnd_L'.filter _
      have hfin : L_keep_H.toFinset = L'.toFinset \ {P₁, P_x} := by
        ext Q; simp [L_keep_H, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
      have hsub : ({P₁, P_x} : Finset (PathPiece H)) ⊆ L'.toFinset := by
        intro Q hQ; simp only [Finset.mem_insert, Finset.mem_singleton] at hQ
        rcases hQ with rfl | rfl; exact List.mem_toFinset.mpr hP1L; exact List.mem_toFinset.mpr hPxL
      have hc := congrArg Finset.card hfin
      rw [List.toFinset_card_of_nodup hnd_keep, Finset.card_sdiff_of_subset hsub,
        List.toFinset_card_of_nodup hnd_L', Finset.card_pair hPx_ne.symm] at hc
      have hge2 : 2 ≤ L'.length := by
        have := Finset.card_le_card hsub
        rw [Finset.card_pair hPx_ne.symm, List.toFinset_card_of_nodup hnd_L'] at this; exact this
      omega
    -- Lift `L_keep_H` into `G` via `liftPathToG`!
    let liftK : PathPiece H → PathPiece G := fun Q =>
      if h : Q ∈ L' ∧ Q ≠ P₁ then liftPathToG Q (hQ_all_G Q h.1 h.2)
      else ⟨u, v, Walk.cons huv Walk.nil, by rw [Walk.isPath_def]; simp [huv.ne], huv.ne⟩
    have hliftK_e : ∀ Q ∈ L_keep_H, (liftK Q).walk.toSubgraph.edgeSet = (Sym2.map Subtype.val) '' Q.walk.toSubgraph.edgeSet := by
      intro Q hQ
      have hm := List.mem_filter.mp hQ
      have hne1 : Q ≠ P₁ := (of_decide_eq_true hm.2).1
      dsimp only [liftK]; rw [dif_pos ⟨hm.1, hne1⟩, liftPathToG_edgeSet]
    let L_keep_G := L_keep_H.map liftK
    have hkeep_pd : PairwiseEdgeDisj L_keep_G := by
      rw [PairwiseEdgeDisj, List.pairwise_map]
      refine List.Pairwise.imp_of_mem (fun {A B} hA hB hAB => ?_) (hpd'.filter _)
      rw [hliftK_e A hA, hliftK_e B hB]
      exact Set.disjoint_image_of_injective hmap_inj hAB
    have hpd_all : PairwiseEdgeDisj (L_keep_G ++ M) := by
      rw [PairwiseEdgeDisj, List.pairwise_append]
      refine ⟨hkeep_pd, hM_pd, fun Q hQ R hR => ?_⟩
      rcases List.mem_map.mp hQ with ⟨Q', hQ'k, rfl⟩
      have hQ'm := List.mem_filter.mp hQ'k
      have hQ'ne := of_decide_eq_true hQ'm.2
      rw [Set.disjoint_left]; intro e heQ heR
      rw [hliftK_e Q' hQ'k] at heQ
      have heM : e ∈ edgeUnion M := (mem_edgeUnion_iff'' M e).mpr ⟨R, hR, heR⟩
      rw [hM_cov] at heM
      rcases heQ with ⟨e₀, he₀, rfl⟩
      rcases heM with ⟨e₁, ⟨he₁, _⟩, heq⟩ | heB
      · have h01 : e₁ = e₀ := hmap_inj heq
        rw [h01] at he₁
        rcases he₁ with h1 | h2
        · exact Set.disjoint_left.mp (hdisj_L' Q' hQ'm.1 P₁ hP1L hQ'ne.1) he₀ h1
        · exact Set.disjoint_left.mp (hdisj_L' Q' hQ'm.1 P_x hPxL hQ'ne.2) he₀ h2
      · have he₀_H : e₀ ∈ H.edgeSet \ {s(xS, yS)} :=
          ⟨Q'.walk.toSubgraph.edgeSet_subset he₀, fun h => hQ_no_xy Q' hQ'm.1 hQ'ne.1 (h ▸ (Walk.mem_edges_toSubgraph _).mp he₀)⟩
        exact Set.disjoint_left.mp hH_real_disj_blk ⟨e₀, he₀_H, rfl⟩ heB
    have hu_all : edgeUnion (L_keep_G ++ M) = G.edgeSet := by
      rw [← hH_real_cov_G]; ext e
      simp only [L_keep_G, mem_edgeUnion_iff'', List.mem_append, List.mem_map, Set.mem_union]
      constructor
      · rintro ⟨R, ⟨Q', hQ'k, rfl⟩ | hRM, heR⟩
        · have hQ'm := List.mem_filter.mp hQ'k
          have hQ'ne := of_decide_eq_true hQ'm.2
          rw [hliftK_e Q' hQ'k] at heR
          rcases heR with ⟨e₀, he₀, rfl⟩
          exact Or.inl ⟨e₀, ⟨Q'.walk.toSubgraph.edgeSet_subset he₀, fun h => hQ_no_xy Q' hQ'm.1 hQ'ne.1 (h ▸ (Walk.mem_edges_toSubgraph _).mp he₀)⟩, rfl⟩
        · have heM : e ∈ edgeUnion M := (mem_edgeUnion_iff'' M e).mpr ⟨R, hRM, heR⟩
          rw [hM_cov] at heM
          rcases heM with ⟨e₀, ⟨he₀, hne⟩, rfl⟩ | heB
          · exact Or.inl ⟨e₀, ⟨by rcases he₀ with h | h; exact P₁.walk.toSubgraph.edgeSet_subset h; exact P_x.walk.toSubgraph.edgeSet_subset h, hne⟩, rfl⟩
          · exact Or.inr heB
      · rintro (⟨e₀, ⟨he₀H, hne⟩, rfl⟩ | heB)
        · obtain ⟨Q', hQ'L, heQ'⟩ := (mem_edgeUnion_iff'' L' e₀).mp (hu'.symm ▸ he₀H)
          by_cases h1 : Q' = P₁
          · subst h1
            have hm : e₀.map Subtype.val ∈ edgeUnion M := by rw [hM_cov]; exact Or.inl ⟨e₀, ⟨Or.inl heQ', hne⟩, rfl⟩
            obtain ⟨R, hRM, heR⟩ := (mem_edgeUnion_iff'' M _).mp hm
            exact ⟨R, Or.inr hRM, heR⟩
          · by_cases h2 : Q' = P_x
            · subst h2
              have hm : e₀.map Subtype.val ∈ edgeUnion M := by rw [hM_cov]; exact Or.inl ⟨e₀, ⟨Or.inr heQ', hne⟩, rfl⟩
              obtain ⟨R, hRM, heR⟩ := (mem_edgeUnion_iff'' M _).mp hm
              exact ⟨R, Or.inr hRM, heR⟩
            · have hQ'k : Q' ∈ L_keep_H := List.mem_filter.mpr ⟨hQ'L, decide_eq_true ⟨h1, h2⟩⟩
              exact ⟨liftK Q', Or.inl ⟨Q', hQ'k, rfl⟩, by rw [hliftK_e Q' hQ'k]; exact ⟨e₀, heQ', rfl⟩⟩
        · have hm : e ∈ edgeUnion M := by rw [hM_cov]; exact Or.inr heB
          obtain ⟨R, hRM, heR⟩ := (mem_edgeUnion_iff'' M e).mp hm
          exact ⟨R, Or.inr hRM, heR⟩
    refine ⟨L_keep_G ++ M, ⟨hpd_all, hu_all⟩, ?_⟩
    rw [List.length_append, List.length_map]; omega
  -- Now Case A (`∃ P_x ∈ L', P_x ≠ P₁ ∧ (xS = P_x.fst ∨ xS = P_x.snd)`) vs Case B (no such `P_x`)!
  by_cases hcaseA : ∃ P_x ∈ L', P_x ≠ P₁ ∧ (xS = P_x.fst ∨ xS = P_x.snd)
  · -- **CASE A:** Subdivide `s(xS, yS)` in `P₁` by `[x, u, v, y]`, extend `P_x` by `[x, w, u]`, add `[x, v, w, y, u]`!
    obtain ⟨P_x, hPxL, hPx_ne, hPx_end⟩ := hcaseA
    let B1 : G.Walk x y := Walk.cons hxu (Walk.cons huv (Walk.cons hyv.symm Walk.nil))
    have hB1_path : B1.IsPath := by rw [Walk.isPath_def]; simp [B1, hxu.ne, hxv.ne, hxy, huv.ne, hyu.ne.symm, hyv.ne.symm]
    obtain ⟨R₁, hR1_e, _⟩ := subdivide_virtual_edge hxyS hother B1 hB1_path
      (fun z hz hzS => by
        simp only [B1, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases hz with rfl | rfl | rfl | rfl
        · exact Or.inl rfl
        · exact absurd (by simp) hzS
        · exact absurd (by simp) hzS
        · exact Or.inr rfl)
      P₁ ((Walk.mem_edges_toSubgraph _).mp hP1_xy)
    have hR1_e' : R₁.walk.toSubgraph.edgeSet =
        ((Sym2.map Subtype.val) '' (P₁.walk.toSubgraph.edgeSet \ {s(xS, yS)})) ∪ {s(x, u), s(u, v), s(v, y)} := by
      rw [hR1_e, Set.image_sdiff hmap_inj, Set.image_singleton, Sym2.map_mk]
      congr 1; ext e
      simp only [B1, Walk.mem_edges_toSubgraph, Walk.edges_cons, Walk.edges_nil, List.mem_cons,
        List.not_mem_nil, or_false, Set.mem_insert_iff, Set.mem_singleton_iff]
      rfl
    -- Lift `P_x` into `G`, orient at `x`, merge with `[x, w, u]`!
    let P_xG : PathPiece G := liftPathToG P_x (hQ_all_G P_x hPxL hPx_ne)
    have hPxG_end : x = P_xG.fst ∨ x = P_xG.snd := by
      rcases hPx_end with h | h; exact Or.inl (congrArg Subtype.val h); exact Or.inr (congrArg Subtype.val h)
    obtain ⟨Px0, hPx0_fst, hPx0_e, hPx0_supp⟩ := orient_fst P_xG hPxG_end
    let Exwu : PathPiece G := ⟨x, u, Walk.cons hxw (Walk.cons hwu Walk.nil),
      by rw [Walk.isPath_def]; simp [hxw.ne, hxu.ne, hwu.ne], hxu.ne⟩
    obtain ⟨R₂, hR2_e, _, _, _⟩ := merge_fst Px0 Exwu hPx0_fst rfl (fun z hz1 hz2 => by
      have hzS : z ∈ S := by
        have h1 := (hPx0_supp z).mp hz1
        rw [liftPathToG_support, List.mem_map] at h1
        rcases h1 with ⟨q, _, rfl⟩; exact q.2
      simp only [Exwu, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hz2
      rcases hz2 with rfl | rfl | rfl
      · rfl
      · exact absurd (by simp) hzS
      · exact absurd (by simp) hzS)
    have hR2_e' : R₂.walk.toSubgraph.edgeSet =
        ((Sym2.map Subtype.val) '' P_x.walk.toSubgraph.edgeSet) ∪ {s(x, w), s(w, u)} := by
      rw [hR2_e, hPx0_e, liftPathToG_edgeSet]; congr 1; ext e
      simp only [Exwu, Walk.mem_edges_toSubgraph, Walk.edges_cons, Walk.edges_nil, List.mem_cons,
        List.not_mem_nil, or_false, Set.mem_insert_iff, Set.mem_singleton_iff]
    let R₃ : PathPiece G := ⟨x, u, Walk.cons hxv (Walk.cons hvw (Walk.cons hyw.symm (Walk.cons hyu Walk.nil))),
      by rw [Walk.isPath_def]; simp [hxv.ne, hxw.ne, hxy, hxu.ne, hvw.ne, hyv.ne.symm, huv.ne.symm, hyw.ne.symm, hwu.ne, hyu.ne], hxu.ne⟩
    have hR3_e : R₃.walk.toSubgraph.edgeSet = {s(x, v), s(v, w), s(w, y), s(y, u)} := by
      ext e
      simp only [R₃, Walk.mem_edges_toSubgraph, Walk.edges_cons, Walk.edges_nil, List.mem_cons,
        List.not_mem_nil, or_false, Set.mem_insert_iff, Set.mem_singleton_iff]
    -- Check pairwise disjointness of `[R₁, R₂, R₃]`!
    have hP1_sub : ((Sym2.map Subtype.val) '' (P₁.walk.toSubgraph.edgeSet \ {s(xS, yS)})) ⊆ (Sym2.map Subtype.val) '' (H.edgeSet \ {s(xS, yS)}) :=
      Set.image_mono (Set.sdiff_subset_sdiff_left P₁.walk.toSubgraph.edgeSet_subset)
    have hPx_sub : ((Sym2.map Subtype.val) '' P_x.walk.toSubgraph.edgeSet) ⊆ (Sym2.map Subtype.val) '' (H.edgeSet \ {s(xS, yS)}) :=
      Set.image_mono (fun e he => ⟨P_x.walk.toSubgraph.edgeSet_subset he, fun h => hQ_no_xy P_x hPxL hPx_ne (h ▸ (Walk.mem_edges_toSubgraph _).mp he)⟩)
    have hB1_sub : ({s(x, u), s(u, v), s(v, y)} : Set (Sym2 V)) ⊆ E_blk := by
      intro e he; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at he
      rcases he with rfl | rfl | rfl <;> simp [E_blk]
    have hB2_sub : ({s(x, w), s(w, u)} : Set (Sym2 V)) ⊆ E_blk := by
      intro e he; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at he
      rcases he with rfl | rfl <;> simp [E_blk]
    have hB3_sub : ({s(x, v), s(v, w), s(w, y), s(y, u)} : Set (Sym2 V)) ⊆ E_blk := by
      intro e he; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at he
      rcases he with rfl | rfl | rfl | rfl <;> simp [E_blk]
    have hB12_disj : Disjoint ({s(x, u), s(u, v), s(v, y)} : Set (Sym2 V)) {s(x, w), s(w, u)} := by
      rw [Set.disjoint_left]; intro e h1 h2
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h1 h2
      rcases h1 with rfl | rfl | rfl <;> rcases h2 with h | h <;>
      rcases Sym2.eq_iff.mp h with ⟨l, r⟩ | ⟨l, r⟩ <;>
      first | exact hwu.ne r.symm | exact hxw.ne l | exact hxu.ne r.symm | exact hxv.ne l.symm
            | exact hvw.ne r | exact hvw.ne l | exact hvw.ne l.symm | exact huv.ne r | exact huv.ne l.symm | exact hwu.ne l.symm
    have hB13_disj : Disjoint ({s(x, u), s(u, v), s(v, y)} : Set (Sym2 V)) {s(x, v), s(v, w), s(w, y), s(y, u)} := by
      rw [Set.disjoint_left]; intro e h1 h2
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h1 h2
      rcases h1 with rfl | rfl | rfl <;> rcases h2 with h | h | h | h <;>
      rcases Sym2.eq_iff.mp h with ⟨l, r⟩ | ⟨l, r⟩ <;>
      first | exact huv.ne r | exact huv.ne l | exact hvw.ne r | exact hvw.ne l | exact hwu.ne l | exact hwu.ne r
            | exact hxu.ne l | exact hxu.ne r | exact hxv.ne l | exact hxv.ne r | exact hxw.ne l | exact hxw.ne r
            | exact hyu.ne l | exact hyu.ne r | exact hyv.ne l | exact hyv.ne r | exact hyw.ne l | exact hyw.ne r
            | exact hxy l | exact hxy r | exact hxy l.symm | exact hxy r.symm
            | exact huv.ne r.symm | exact huv.ne l.symm | exact hvw.ne r.symm | exact hvw.ne l.symm
            | exact hwu.ne r.symm | exact hwu.ne l.symm | exact hxu.ne r.symm | exact hxu.ne l.symm
            | exact hxv.ne r.symm | exact hxv.ne l.symm | exact hxw.ne r.symm | exact hxw.ne l.symm
            | exact hyu.ne r.symm | exact hyu.ne l.symm | exact hyv.ne r.symm
    have hB23_disj : Disjoint ({s(x, w), s(w, u)} : Set (Sym2 V)) {s(x, v), s(v, w), s(w, y), s(y, u)} := by
      rw [Set.disjoint_left]; intro e h1 h2
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h1 h2
      rcases h1 with rfl | rfl <;> rcases h2 with h | h | h | h <;>
      rcases Sym2.eq_iff.mp h with ⟨l, r⟩ | ⟨l, r⟩ <;>
      first | exact huv.ne r | exact huv.ne l | exact hvw.ne r | exact hvw.ne l | exact hwu.ne l | exact hwu.ne r
            | exact hxu.ne l | exact hxu.ne r | exact hxv.ne l | exact hxv.ne r | exact hxw.ne l | exact hxw.ne r
            | exact hyu.ne l | exact hyu.ne r | exact hyv.ne l | exact hyv.ne r | exact hyw.ne l | exact hyw.ne r
            | exact hxy l | exact hxy r | exact hxy l.symm | exact hxy r.symm
            | exact huv.ne r.symm | exact huv.ne l.symm | exact hvw.ne r.symm | exact hvw.ne l.symm
            | exact hwu.ne r.symm | exact hwu.ne l.symm | exact hxu.ne r.symm | exact hxu.ne l.symm
            | exact hxv.ne r.symm | exact hxv.ne l.symm | exact hxw.ne r.symm | exact hxw.ne l.symm
            | exact hyu.ne r.symm | exact hyu.ne l.symm | exact hyv.ne r.symm | exact hyv.ne l.symm
            | exact hyw.ne r.symm | exact hyw.ne l.symm
    have hM_pd : PairwiseEdgeDisj [R₁, R₂, R₃] := pairwiseEdgeDisj_three
      (by
        rw [hR1_e', hR2_e', Set.disjoint_union_left, Set.disjoint_union_right, Set.disjoint_union_right]
        exact ⟨⟨Set.disjoint_image_of_injective hmap_inj (Disjoint.mono_left Set.sdiff_subset (hdisj_L' P₁ hP1L P_x hPxL hPx_ne.symm)),
          Disjoint.mono hP1_sub hB2_sub hH_real_disj_blk⟩,
          ⟨(Disjoint.mono hPx_sub hB1_sub hH_real_disj_blk).symm, hB12_disj⟩⟩)
      (by
        rw [hR1_e', hR3_e, Set.disjoint_union_left]
        exact ⟨Disjoint.mono hP1_sub hB3_sub hH_real_disj_blk, hB13_disj⟩)
      (by
        rw [hR2_e', hR3_e, Set.disjoint_union_left]
        exact ⟨Disjoint.mono hPx_sub hB3_sub hH_real_disj_blk, hB23_disj⟩)
    have hM_cov : edgeUnion [R₁, R₂, R₃] =
        ((Sym2.map Subtype.val) '' ((P₁.walk.toSubgraph.edgeSet ∪ P_x.walk.toSubgraph.edgeSet) \ {s(xS, yS)})) ∪ E_blk := by
      have hPx_diff : P_x.walk.toSubgraph.edgeSet \ {s(xS, yS)} = P_x.walk.toSubgraph.edgeSet :=
        Disjoint.sdiff_eq_left (Set.disjoint_singleton_right.mpr
          (fun h => hQ_no_xy P_x hPxL hPx_ne ((Walk.mem_edges_toSubgraph _).mp h)))
      have hblk_split : ({s(x, u), s(u, v), s(v, y)} : Set (Sym2 V)) ∪ {s(x, w), s(w, u)} ∪ {s(x, v), s(v, w), s(w, y), s(y, u)} = E_blk := by
        ext e; simp only [E_blk, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
        constructor
        · rintro (((rfl | rfl | rfl) | (rfl | rfl)) | (rfl | rfl | rfl | rfl)) <;> simp
        · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> simp
      rw [Set.union_sdiff_distrib, Set.image_union, hPx_diff, ← hblk_split]
      ext e; simp only [mem_edgeUnion_iff'', List.mem_cons, List.not_mem_nil, or_false, Set.mem_union]
      constructor
      · rintro ⟨Q, rfl | rfl | rfl, hQ⟩
        · rw [hR1_e'] at hQ; rcases hQ with h | h; exact Or.inl (Or.inl h); exact Or.inr (Or.inl (Or.inl h))
        · rw [hR2_e'] at hQ; rcases hQ with h | h; exact Or.inl (Or.inr h); exact Or.inr (Or.inl (Or.inr h))
        · rw [hR3_e] at hQ; exact Or.inr (Or.inr hQ)
      · rintro ((h1 | h2) | ((h3 | h4) | h5))
        · exact ⟨R₁, Or.inl rfl, hR1_e' ▸ Or.inl h1⟩
        · exact ⟨R₂, Or.inr (Or.inl rfl), hR2_e' ▸ Or.inl h2⟩
        · exact ⟨R₁, Or.inl rfl, hR1_e' ▸ Or.inr h3⟩
        · exact ⟨R₂, Or.inr (Or.inl rfl), hR2_e' ▸ Or.inr h4⟩
        · exact ⟨R₃, Or.inr (Or.inr rfl), hR3_e ▸ h5⟩
    exact hreplace_two P_x hPxL hPx_ne [R₁, R₂, R₃] rfl hM_pd hM_cov
  · -- **CASE B:** NO `P_x ≠ P₁` ends at `xS`!
    -- Since `H.degree xS = 3` (neighbors `{yS, z₁, z₂}`), `xS` MUST be an endpoint of `P₁` AND internal to ONE `P_x ≠ P₁`!
    push Not at hcaseA
    have hcard_er : ((H.neighborFinset xS).erase yS).card = 2 := by
      rw [Finset.card_erase_of_mem ((mem_neighborFinset H xS yS).mpr hxyH),
        card_neighborFinset_eq_degree, hdeg_xS]
    obtain ⟨z₁, z₂, hz12, herz⟩ := Finset.card_eq_two.mp hcard_er
    have hz1_er : z₁ ∈ (H.neighborFinset xS).erase yS := by rw [herz]; simp
    have hz2_er : z₂ ∈ (H.neighborFinset xS).erase yS := by rw [herz]; simp
    have hz1_adj : H.Adj xS z₁ := (mem_neighborFinset H xS z₁).mp (Finset.mem_erase.mp hz1_er).2
    have hz2_adj : H.Adj xS z₂ := (mem_neighborFinset H xS z₂).mp (Finset.mem_erase.mp hz2_er).2
    have hz1_ne_y : z₁ ≠ yS := (Finset.mem_erase.mp hz1_er).1
    have hz2_ne_y : z₂ ≠ yS := (Finset.mem_erase.mp hz2_er).1
    obtain ⟨Qz1, hQz1L, hQz1_e⟩ := (mem_edgeUnion_iff'' L' s(xS, z₁)).mp (hu'.symm ▸ hz1_adj)
    obtain ⟨Qz2, hQz2L, hQz2_e⟩ := (mem_edgeUnion_iff'' L' s(xS, z₂)).mp (hu'.symm ▸ hz2_adj)
    -- Neither `Qz1` nor `Qz2` can be `P₁`! (If `Qz1 = P₁`, then `Qz2 ≠ P₁` has only 1 edge at `xS`, so `xS` is an endpoint of `Qz2`, contradicting `hcaseA`!)
    have hx_only_three : ∀ z : S, H.Adj xS z → z = yS ∨ z = z₁ ∨ z = z₂ := by
      intro z hz
      by_cases hzy : z = yS
      · exact Or.inl hzy
      · have hm : z ∈ ({z₁, z₂} : Finset S) := herz ▸ Finset.mem_erase.mpr ⟨hzy, (mem_neighborFinset H xS z).mpr hz⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm; exact Or.inr hm
    have hQz1_ne_P1 : Qz1 ≠ P₁ := by
      intro h; subst Qz1
      have hQz2_ne : Qz2 ≠ P₁ := fun h2 => by
        subst Qz2
        exact path_no_three_edges_at' P₁ hz1_ne_y.symm hz2_ne_y.symm hz12
          ((Walk.mem_edges_toSubgraph _).mp hP1_xy) ((Walk.mem_edges_toSubgraph _).mp hQz1_e) ((Walk.mem_edges_toSubgraph _).mp hQz2_e)
      have huniq : ∀ z, s(xS, z) ∈ Qz2.walk.edges → z = z₂ := by
        intro z hz
        have hz' : s(xS, z) ∈ Qz2.walk.toSubgraph.edgeSet := (Walk.mem_edges_toSubgraph _).mpr hz
        rcases hx_only_three z (Walk.adj_of_mem_edges Qz2.walk hz) with rfl | rfl | rfl
        · exact absurd hP1_xy (Set.disjoint_left.mp (hdisj_L' Qz2 hQz2L P₁ hP1L hQz2_ne) hz')
        · exact absurd hQz1_e (Set.disjoint_left.mp (hdisj_L' Qz2 hQz2L P₁ hP1L hQz2_ne) hz')
        · rfl
      have hend := path_end_of_unique_edge Qz2 (Walk.fst_mem_support_of_mem_edges Qz2.walk ((Walk.mem_edges_toSubgraph _).mp hQz2_e)) huniq
      rcases hend with h1 | h2
      · exact (hcaseA Qz2 hQz2L hQz2_ne).1 h1
      · exact (hcaseA Qz2 hQz2L hQz2_ne).2 h2
    have hQz1_eq_Qz2 : Qz1 = Qz2 := by
      by_contra h12
      have huniq : ∀ z, s(xS, z) ∈ Qz1.walk.edges → z = z₁ := by
        intro z hz
        have hz' : s(xS, z) ∈ Qz1.walk.toSubgraph.edgeSet := (Walk.mem_edges_toSubgraph _).mpr hz
        rcases hx_only_three z (Walk.adj_of_mem_edges Qz1.walk hz) with rfl | rfl | rfl
        · exact absurd hP1_xy (Set.disjoint_left.mp (hdisj_L' Qz1 hQz1L P₁ hP1L hQz1_ne_P1) hz')
        · rfl
        · exact absurd hQz2_e (Set.disjoint_left.mp (hdisj_L' Qz1 hQz1L Qz2 hQz2L h12) hz')
      have hend := path_end_of_unique_edge Qz1 (Walk.fst_mem_support_of_mem_edges Qz1.walk ((Walk.mem_edges_toSubgraph _).mp hQz1_e)) huniq
      rcases hend with h1 | h2
      · exact (hcaseA Qz1 hQz1L hQz1_ne_P1).1 h1
      · exact (hcaseA Qz1 hQz1L hQz1_ne_P1).2 h2
    subst hQz1_eq_Qz2
    -- `P₁` has ONLY `s(xS, yS)` at `xS`, so `xS` is an endpoint of `P₁`!
    have hP1_only : ∀ z, s(xS, z) ∈ P₁.walk.edges → z = yS := by
      intro z hz
      have hz' : s(xS, z) ∈ P₁.walk.toSubgraph.edgeSet := (Walk.mem_edges_toSubgraph _).mpr hz
      rcases hx_only_three z (Walk.adj_of_mem_edges P₁.walk hz) with rfl | rfl | rfl
      · rfl
      · exact absurd hQz1_e (Set.disjoint_left.mp (hdisj_L' P₁ hP1L Qz1 hQz1L hQz1_ne_P1.symm) hz')
      · exact absurd hQz2_e (Set.disjoint_left.mp (hdisj_L' P₁ hP1L Qz1 hQz1L hQz1_ne_P1.symm) hz')
    have hP1_end : xS = P₁.fst ∨ xS = P₁.snd :=
      path_end_of_unique_edge P₁ (Walk.fst_mem_support_of_mem_edges P₁.walk ((Walk.mem_edges_toSubgraph _).mp hP1_xy)) hP1_only
    -- Split `P_x := Qz1` (lifted into `G`!) at internal `x` into `PL, PR` (meeting ONLY at `x`, so WLOG `y ∉ PR`)!
    let PxG : PathPiece G := liftPathToG Qz1 (hQ_all_G Qz1 hQz1L hQz1_ne_P1)
    have hx_in_PxG : x ∈ PxG.walk.support := by
      rw [liftPathToG_support, List.mem_map]
      exact ⟨xS, Walk.fst_mem_support_of_mem_edges Qz1.walk ((Walk.mem_edges_toSubgraph _).mp hQz1_e), rfl⟩
    have hx_int_PxG : x ≠ PxG.fst ∧ x ≠ PxG.snd :=
      ⟨fun h => (hcaseA Qz1 hQz1L hQz1_ne_P1).1 (Subtype.ext h),
       fun h => (hcaseA Qz1 hQz1L hQz1_ne_P1).2 (Subtype.ext h)⟩
    obtain ⟨PL0, PR0, hPL0_fst, hPR0_fst, hPLR0_disj, hPLR0_cov, hPLR0_meet, hPLR0_supp⟩ :=
      split_internal PxG hx_in_PxG hx_int_PxG.1 hx_int_PxG.2
    -- WLOG `y ∉ PR.walk.support` (swap `PL0, PR0` if `y ∈ PR0.walk.support`!)
    have hsplit_y : ∃ PL PR : PathPiece G,
        PL.fst = x ∧ PR.fst = x ∧ y ∉ PR.walk.support ∧
        Disjoint PL.walk.toSubgraph.edgeSet PR.walk.toSubgraph.edgeSet ∧
        PL.walk.toSubgraph.edgeSet ∪ PR.walk.toSubgraph.edgeSet = PxG.walk.toSubgraph.edgeSet ∧
        (∀ z ∈ PL.walk.support, z ∈ S) ∧ (∀ z ∈ PR.walk.support, z ∈ S) := by
      have hinS : ∀ z ∈ PxG.walk.support, z ∈ S := by
        intro z hz; rw [liftPathToG_support, List.mem_map] at hz; rcases hz with ⟨q, _, rfl⟩; exact q.2
      by_cases hyR : y ∈ PR0.walk.support
      · have hnyL : y ∉ PL0.walk.support := fun hyL => hxy (hPLR0_meet y hyL hyR).symm
        exact ⟨PR0, PL0, hPR0_fst, hPL0_fst, hnyL, hPLR0_disj.symm, by rw [Set.union_comm]; exact hPLR0_cov,
          fun z hz => hinS z ((hPLR0_supp z).mp (Or.inr hz)),
          fun z hz => hinS z ((hPLR0_supp z).mp (Or.inl hz))⟩
      · exact ⟨PL0, PR0, hPL0_fst, hPR0_fst, hyR, hPLR0_disj, hPLR0_cov,
          fun z hz => hinS z ((hPLR0_supp z).mp (Or.inl hz)),
          fun z hz => hinS z ((hPLR0_supp z).mp (Or.inr hz))⟩
    obtain ⟨PL, PR, hPL_fst, hPR_fst, hnyR, hPLR_disj, hPLR_cov, hPL_S, hPR_S⟩ := hsplit_y
    -- The 3 explicit `K₅ - e` paths `Q₁ = [x, u, v, w]` (avoids `y`!), `Q₂ = [x, v, y, u, w]`, `Q₃ = [y, w, x]`!
    let Q₁ : PathPiece G := ⟨x, w, Walk.cons hxu (Walk.cons huv (Walk.cons hvw Walk.nil)),
      by rw [Walk.isPath_def]; simp [hxu.ne, hxv.ne, hxw.ne, huv.ne, hwu.ne.symm, hvw.ne], hxw.ne⟩
    let Q₂ : PathPiece G := ⟨x, w, Walk.cons hxv (Walk.cons hyv.symm (Walk.cons hyu (Walk.cons hwu.symm Walk.nil))),
      by rw [Walk.isPath_def]; simp [hxv.ne, hxy, hxu.ne, hxw.ne, hyv.ne.symm, huv.ne.symm, hvw.ne, hyu.ne, hyw.ne, hwu.ne.symm], hxw.ne⟩
    let Q₃ : PathPiece G := ⟨y, x, Walk.cons hyw (Walk.cons hxw.symm Walk.nil),
      by rw [Walk.isPath_def]; simp [hyw.ne, hxy.symm, hxw.ne.symm], hxy.symm⟩
    have hQ12 : Disjoint Q₁.walk.toSubgraph.edgeSet Q₂.walk.toSubgraph.edgeSet := by
      rw [Set.disjoint_left]; intro e h1 h2
      simp only [Q₁, Q₂, Walk.mem_edges_toSubgraph, Walk.edges_cons, Walk.edges_nil, List.mem_cons, List.not_mem_nil, or_false] at h1 h2
      rcases h1 with rfl | rfl | rfl <;> rcases h2 with h | h | h | h <;>
      rcases Sym2.eq_iff.mp h with ⟨l, r⟩ | ⟨l, r⟩ <;>
      first | exact huv.ne l | exact huv.ne r | exact huv.ne l.symm | exact huv.ne r.symm
            | exact hvw.ne l | exact hvw.ne r | exact hvw.ne l.symm | exact hvw.ne r.symm
            | exact hwu.ne l | exact hwu.ne r | exact hwu.ne l.symm | exact hwu.ne r.symm
            | exact hxu.ne l | exact hxu.ne r | exact hxu.ne l.symm | exact hxu.ne r.symm
            | exact hxv.ne l | exact hxv.ne r | exact hxv.ne l.symm | exact hxv.ne r.symm
            | exact hxw.ne l | exact hxw.ne r | exact hxw.ne l.symm | exact hxw.ne r.symm
            | exact hyu.ne l | exact hyu.ne r | exact hyu.ne l.symm | exact hyu.ne r.symm
            | exact hyv.ne l | exact hyv.ne r | exact hyv.ne l.symm | exact hyv.ne r.symm
            | exact hyw.ne l | exact hyw.ne r | exact hyw.ne l.symm | exact hyw.ne r.symm
            | exact hxy l
    have hQ13 : Disjoint Q₁.walk.toSubgraph.edgeSet Q₃.walk.toSubgraph.edgeSet := by
      rw [Set.disjoint_left]; intro e h1 h2
      simp only [Q₁, Q₃, Walk.mem_edges_toSubgraph, Walk.edges_cons, Walk.edges_nil, List.mem_cons, List.not_mem_nil, or_false] at h1 h2
      rcases h1 with rfl | rfl | rfl <;> rcases h2 with h | h <;>
      rcases Sym2.eq_iff.mp h with ⟨l, r⟩ | ⟨l, r⟩ <;>
      first | exact hxy l | exact hxy r | exact hxy l.symm | exact hxy r.symm
            | exact hwu.ne l | exact hwu.ne r | exact hwu.ne l.symm | exact hwu.ne r.symm
            | exact hxu.ne l | exact hxu.ne r | exact hxu.ne l.symm | exact hxu.ne r.symm
            | exact hxv.ne l | exact hxv.ne r | exact hxv.ne l.symm | exact hxv.ne r.symm
            | exact hyu.ne l | exact hyu.ne r | exact hyu.ne l.symm | exact hyu.ne r.symm
            | exact hyv.ne l | exact hyv.ne r | exact hyv.ne l.symm | exact hyv.ne r.symm
            | exact hvw.ne l
    have hQ23 : Disjoint Q₂.walk.toSubgraph.edgeSet Q₃.walk.toSubgraph.edgeSet := by
      rw [Set.disjoint_left]; intro e h1 h2
      simp only [Q₂, Q₃, Walk.mem_edges_toSubgraph, Walk.edges_cons, Walk.edges_nil, List.mem_cons, List.not_mem_nil, or_false] at h1 h2
      rcases h1 with rfl | rfl | rfl | rfl <;> rcases h2 with h | h <;>
      rcases Sym2.eq_iff.mp h with ⟨l, r⟩ | ⟨l, r⟩ <;>
      first | exact hxy l | exact hxy r | exact hxy l.symm | exact hxy r.symm
            | exact huv.ne l | exact huv.ne r | exact huv.ne l.symm | exact huv.ne r.symm
            | exact hvw.ne l | exact hvw.ne r | exact hvw.ne l.symm | exact hvw.ne r.symm
            | exact hwu.ne l | exact hwu.ne r | exact hwu.ne l.symm | exact hwu.ne r.symm
            | exact hxu.ne l | exact hxu.ne r | exact hxu.ne l.symm | exact hxu.ne r.symm
            | exact hxv.ne l | exact hxv.ne r | exact hxv.ne l.symm | exact hxv.ne r.symm
            | exact hxw.ne l | exact hxw.ne r | exact hxw.ne l.symm | exact hxw.ne r.symm
            | exact hyu.ne l | exact hyu.ne r | exact hyu.ne l.symm | exact hyu.ne r.symm
            | exact hyv.ne l | exact hyv.ne r | exact hyv.ne l.symm
    have hQ_u : Q₁.walk.toSubgraph.edgeSet ∪ Q₂.walk.toSubgraph.edgeSet ∪ Q₃.walk.toSubgraph.edgeSet = E_blk := by
      ext e; simp only [Q₁, Q₂, Q₃, E_blk, Set.mem_union, Walk.mem_edges_toSubgraph, Walk.edges_cons,
        Walk.edges_nil, List.mem_cons, List.not_mem_nil, or_false, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro (((rfl | rfl | rfl) | (rfl | rfl | rfl | rfl)) | (rfl | rfl)) <;> simp
      · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> simp
    have hQ1_sub : Q₁.walk.toSubgraph.edgeSet ⊆ E_blk := fun e he => hQ_u ▸ Or.inl (Or.inl he)
    have hQ2_sub : Q₂.walk.toSubgraph.edgeSet ⊆ E_blk := fun e he => hQ_u ▸ Or.inl (Or.inr he)
    have hQ3_sub : Q₃.walk.toSubgraph.edgeSet ⊆ E_blk := fun e he => hQ_u ▸ Or.inr he
    -- Merge `(PL, Q₁)` → `R₁` and `(PR, Q₂)` → `R₂`!
    obtain ⟨R₁, hR1_e, _, _, _⟩ := merge_fst PL Q₁ hPL_fst rfl (fun z hz1 hz2 => by
      have hzS := hPL_S z hz1
      simp only [Q₁, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hz2
      rcases hz2 with rfl | rfl | rfl | rfl
      · rfl
      · exact absurd (by simp) hzS
      · exact absurd (by simp) hzS
      · exact absurd (by simp) hzS)
    obtain ⟨R₂, hR2_e, _, _, _⟩ := merge_fst PR Q₂ hPR_fst rfl (fun z hz1 hz2 => by
      have hzS := hPR_S z hz1
      simp only [Q₂, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hz2
      rcases hz2 with rfl | rfl | rfl | rfl | rfl
      · rfl
      · exact absurd (by simp) hzS
      · exact absurd hz1 hnyR
      · exact absurd (by simp) hzS
      · exact absurd (by simp) hzS)
    have hPx_sub : PxG.walk.toSubgraph.edgeSet ⊆ (Sym2.map Subtype.val) '' (H.edgeSet \ {s(xS, yS)}) := by
      rw [liftPathToG_edgeSet]
      exact Set.image_mono (fun e he => ⟨Qz1.walk.toSubgraph.edgeSet_subset he, fun h => hQ_no_xy Qz1 hQz1L hQz1_ne_P1 (h ▸ (Walk.mem_edges_toSubgraph _).mp he)⟩)
    have hPL_sub : PL.walk.toSubgraph.edgeSet ⊆ (Sym2.map Subtype.val) '' (H.edgeSet \ {s(xS, yS)}) :=
      fun e he => hPx_sub (hPLR_cov ▸ Or.inl he)
    have hPR_sub : PR.walk.toSubgraph.edgeSet ⊆ (Sym2.map Subtype.val) '' (H.edgeSet \ {s(xS, yS)}) :=
      fun e he => hPx_sub (hPLR_cov ▸ Or.inr he)
    have hR12_disj : Disjoint R₁.walk.toSubgraph.edgeSet R₂.walk.toSubgraph.edgeSet := by
      rw [hR1_e, hR2_e, Set.disjoint_union_left, Set.disjoint_union_right, Set.disjoint_union_right]
      exact ⟨⟨hPLR_disj, Disjoint.mono hPL_sub hQ2_sub hH_real_disj_blk⟩,
        ⟨(Disjoint.mono hPR_sub hQ1_sub hH_real_disj_blk).symm, hQ12⟩⟩
    -- Orient `P₁` at `xS` and drop `s(xS, yS)`: either `P₁ = [xS, yS]` (use `Q₃`), or `P₁'` starts at `yS` avoiding `xS` (merge `P₁'` with `Q₃`)!
    obtain ⟨P10, hP10_fst, hP10_e, _⟩ := orient_fst P₁ hP1_end
    have hP10_xy : s(xS, yS) ∈ P10.walk.edges := (Walk.mem_edges_toSubgraph _).mp (hP10_e ▸ hP1_xy)
    have hPx_diff : Qz1.walk.toSubgraph.edgeSet \ {s(xS, yS)} = Qz1.walk.toSubgraph.edgeSet :=
      Disjoint.sdiff_eq_left (Set.disjoint_singleton_right.mpr
        (fun h => hQ_no_xy Qz1 hQz1L hQz1_ne_P1 ((Walk.mem_edges_toSubgraph _).mp h)))
    rcases drop_first_edge_of_path P10 hP10_fst hP10_xy with hP1_single | ⟨P1', hP1'_fst, hnx_P1', hP1'_e⟩
    · -- `P₁ = [xS, yS]` → `M = [R₁, R₂, Q₃]`!
      have hM_pd : PairwiseEdgeDisj [R₁, R₂, Q₃] := pairwiseEdgeDisj_three hR12_disj
        (by rw [hR1_e, Set.disjoint_union_left]; exact ⟨Disjoint.mono hPL_sub hQ3_sub hH_real_disj_blk, hQ13⟩)
        (by rw [hR2_e, Set.disjoint_union_left]; exact ⟨Disjoint.mono hPR_sub hQ3_sub hH_real_disj_blk, hQ23⟩)
      have hM_cov : edgeUnion [R₁, R₂, Q₃] =
          ((Sym2.map Subtype.val) '' ((P₁.walk.toSubgraph.edgeSet ∪ Qz1.walk.toSubgraph.edgeSet) \ {s(xS, yS)})) ∪ E_blk := by
        have hP1_empty : P₁.walk.toSubgraph.edgeSet \ {s(xS, yS)} = ∅ := by rw [← hP10_e, hP1_single]; simp
        rw [Set.union_sdiff_distrib, hP1_empty, Set.empty_union, hPx_diff, ← liftPathToG_edgeSet Qz1 (hQ_all_G Qz1 hQz1L hQz1_ne_P1),
          ← hPLR_cov, ← hQ_u]
        ext e; simp only [mem_edgeUnion_iff'', List.mem_cons, List.not_mem_nil, or_false, Set.mem_union]
        constructor
        · rintro ⟨Q, rfl | rfl | rfl, hQ⟩
          · rw [hR1_e] at hQ; rcases hQ with h | h; exact Or.inl (Or.inl h); exact Or.inr (Or.inl (Or.inl h))
          · rw [hR2_e] at hQ; rcases hQ with h | h; exact Or.inl (Or.inr h); exact Or.inr (Or.inl (Or.inr h))
          · exact Or.inr (Or.inr hQ)
        · rintro ((h1 | h2) | ((h3 | h4) | h5))
          · exact ⟨R₁, Or.inl rfl, hR1_e ▸ Or.inl h1⟩
          · exact ⟨R₂, Or.inr (Or.inl rfl), hR2_e ▸ Or.inl h2⟩
          · exact ⟨R₁, Or.inl rfl, hR1_e ▸ Or.inr h3⟩
          · exact ⟨R₂, Or.inr (Or.inl rfl), hR2_e ▸ Or.inr h4⟩
          · exact ⟨Q₃, Or.inr (Or.inr rfl), h5⟩
      exact hreplace_two Qz1 hQz1L hQz1_ne_P1 [R₁, R₂, Q₃] rfl hM_pd hM_cov
    · -- `P₁'` non-empty starting at `yS` avoiding `xS` → lift `P₁'` into `G`, merge with `Q₃` → `R₃`!
      have hP1'_allG : ∀ e ∈ P1'.walk.edges, e.map Subtype.val ∈ G.edgeSet := by
        intro e he
        induction e using Sym2.ind with | _ a b =>
        have he' : s(a, b) ∈ P10.walk.toSubgraph.edgeSet \ {s(xS, yS)} := hP1'_e ▸ (Walk.mem_edges_toSubgraph _).mpr he
        simpa only [Sym2.map_mk, SimpleGraph.mem_edgeSet] using hother (Walk.adj_of_mem_edges P1'.walk he) he'.2
      let P1'G : PathPiece G := liftPathToG P1' hP1'_allG
      obtain ⟨R₃, hR3_e, _, _, _⟩ := merge_fst P1'G Q₃ (congrArg Subtype.val hP1'_fst) rfl (fun z hz1 hz2 => by
        rw [liftPathToG_support, List.mem_map] at hz1
        rcases hz1 with ⟨q, hq, rfl⟩
        simp only [Q₃, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hz2
        rcases hz2 with h | h | h
        · exact h
        · exact absurd (by simp [S, h]) q.2
        · have hqx : q = xS := Subtype.ext h
          exact absurd (hqx ▸ hq) hnx_P1')
      have hP1'G_e : P1'G.walk.toSubgraph.edgeSet = (Sym2.map Subtype.val) '' (P₁.walk.toSubgraph.edgeSet \ {s(xS, yS)}) := by
        rw [liftPathToG_edgeSet, hP1'_e, hP10_e]
      have hP1'G_sub : P1'G.walk.toSubgraph.edgeSet ⊆ (Sym2.map Subtype.val) '' (H.edgeSet \ {s(xS, yS)}) := by
        rw [hP1'G_e]; exact Set.image_mono (Set.sdiff_subset_sdiff_left P₁.walk.toSubgraph.edgeSet_subset)
      have hP1'_disj_Px : Disjoint P1'G.walk.toSubgraph.edgeSet PxG.walk.toSubgraph.edgeSet := by
        rw [hP1'G_e, liftPathToG_edgeSet]
        exact Set.disjoint_image_of_injective hmap_inj (Disjoint.mono_left Set.sdiff_subset (hdisj_L' P₁ hP1L Qz1 hQz1L hQz1_ne_P1.symm))
      have hM_pd : PairwiseEdgeDisj [R₁, R₂, R₃] := pairwiseEdgeDisj_three hR12_disj
        (by
          rw [hR1_e, hR3_e, Set.disjoint_union_left, Set.disjoint_union_right, Set.disjoint_union_right]
          exact ⟨⟨(Disjoint.mono_right (fun e he => hPLR_cov ▸ Or.inl he) hP1'_disj_Px).symm,
            Disjoint.mono hPL_sub hQ3_sub hH_real_disj_blk⟩,
            ⟨(Disjoint.mono hP1'G_sub hQ1_sub hH_real_disj_blk).symm, hQ13⟩⟩)
        (by
          rw [hR2_e, hR3_e, Set.disjoint_union_left, Set.disjoint_union_right, Set.disjoint_union_right]
          exact ⟨⟨(Disjoint.mono_right (fun e he => hPLR_cov ▸ Or.inr he) hP1'_disj_Px).symm,
            Disjoint.mono hPR_sub hQ3_sub hH_real_disj_blk⟩,
            ⟨(Disjoint.mono hP1'G_sub hQ2_sub hH_real_disj_blk).symm, hQ23⟩⟩)
      have hM_cov : edgeUnion [R₁, R₂, R₃] =
          ((Sym2.map Subtype.val) '' ((P₁.walk.toSubgraph.edgeSet ∪ Qz1.walk.toSubgraph.edgeSet) \ {s(xS, yS)})) ∪ E_blk := by
        rw [Set.union_sdiff_distrib, Set.image_union, hPx_diff, ← hP1'G_e,
          ← liftPathToG_edgeSet Qz1 (hQ_all_G Qz1 hQz1L hQz1_ne_P1), ← hPLR_cov, ← hQ_u]
        ext e; simp only [mem_edgeUnion_iff'', List.mem_cons, List.not_mem_nil, or_false, Set.mem_union]
        constructor
        · rintro ⟨Q, rfl | rfl | rfl, hQ⟩
          · rw [hR1_e] at hQ; rcases hQ with h | h; exact Or.inl (Or.inr (Or.inl h)); exact Or.inr (Or.inl (Or.inl h))
          · rw [hR2_e] at hQ; rcases hQ with h | h; exact Or.inl (Or.inr (Or.inr h)); exact Or.inr (Or.inl (Or.inr h))
          · rw [hR3_e] at hQ; rcases hQ with h | h; exact Or.inl (Or.inl h); exact Or.inr (Or.inr h)
        · rintro ((h0 | (h1 | h2)) | ((h3 | h4) | h5))
          · exact ⟨R₃, Or.inr (Or.inr rfl), hR3_e ▸ Or.inl h0⟩
          · exact ⟨R₁, Or.inl rfl, hR1_e ▸ Or.inl h1⟩
          · exact ⟨R₂, Or.inr (Or.inl rfl), hR2_e ▸ Or.inl h2⟩
          · exact ⟨R₁, Or.inl rfl, hR1_e ▸ Or.inr h3⟩
          · exact ⟨R₂, Or.inr (Or.inl rfl), hR2_e ▸ Or.inr h4⟩
          · exact ⟨R₃, Or.inr (Or.inr rfl), hR3_e ▸ Or.inr h5⟩
      exact hreplace_two Qz1 hQz1L hQz1_ne_P1 [R₁, R₂, R₃] rfl hM_pd hM_cov

/-! ## 6.3–6.6 `K₅` Block Lifts (`one_exit`, `shared_exit`, `two_exits_nonadj`, `two_exits_adj`) -/

/-- **`C5c` `K₅` Block with 1 Exit (`bp_C5c_k5_one_exit_lift`):**
Given a `K₅` block `{u, v, w, x, y}` (`deg u = deg v = deg w = deg y = 4`, `deg x = 5`):
Let `S := ({u, v, w, y}ᶜ : Set V)` (`|S| = |V| - 4`) and `H := G.induce S`.
Then `Fintype.card S = Fintype.card V - 4`, `H.degree ⟨x, hxS⟩ = 1` (leaf!), and ANY
`IsPathListDecomp H L'` lifts to `L` of `G` with **`L.length = L'.length + 2`**! -/
theorem bp_C5c_k5_one_exit_lift {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {u v w x y : V}
    (huv : G.Adj u v) (hvw : G.Adj v w) (hwu : G.Adj w u)
    (hxu : G.Adj x u) (hxv : G.Adj x v) (hxw : G.Adj x w)
    (hyu : G.Adj y u) (hyv : G.Adj y v) (hyw : G.Adj y w) (hxy : G.Adj x y)
    (hu4 : G.degree u = 4) (hv4 : G.degree v = 4) (hw4 : G.degree w = 4)
    (hy4 : G.degree y = 4) (hx5 : G.degree x = 5) :
    let S : Set V := ({u, v, w, y}ᶜ : Set V)
    let H : SimpleGraph S := G.induce S
    have hxS : x ∈ S := by simp [S, hxu.ne, hxv.ne, hxw.ne, hxy.ne]
    Fintype.card S = Fintype.card V - 4 ∧
    (∀ [DecidableRel H.Adj], H.degree ⟨x, hxS⟩ = 1) ∧
    (∀ L' : List (PathPiece H), IsPathListDecomp H L' →
      ∃ L : List (PathPiece G), IsPathListDecomp G L ∧ L.length = L'.length + 2) := by
  classical
  intro S H hxS
  have hS_card : Fintype.card S = Fintype.card V - 4 := by
    have h1 : Fintype.card S = (Finset.univ \ ({u, v, w, y} : Finset V)).card := by
      rw [Fintype.card_subtype]; congr 1; ext z; simp [S]
    rw [h1, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
      Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair hyw.ne.symm]
    · simp [hvw.ne, hyv.ne.symm]
    · simp [huv.ne, hwu.ne.symm, hyu.ne.symm]
  have hNu : ∀ z, G.Adj u z → z = v ∨ z = w ∨ z = x ∨ z = y := by
    have heq : G.neighborFinset u = {v, w, x, y} := by
      symm; refine Finset.eq_of_subset_of_card_le ?_ ?_
      · intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rw [mem_neighborFinset]; rcases hz with rfl | rfl | rfl | rfl; exact huv; exact hwu.symm; exact hxu.symm; exact hyu.symm
      · rw [card_neighborFinset_eq_degree, hu4, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair hxy.ne]
        · simp [hxw.ne.symm, hyw.ne.symm]
        · simp [hvw.ne, hxv.ne.symm, hyv.ne.symm]
    intro z hz; have hm : z ∈ ({v, w, x, y} : Finset V) := heq ▸ (mem_neighborFinset G u z).mpr hz
    simpa only [Finset.mem_insert, Finset.mem_singleton] using hm
  have hNv : ∀ z, G.Adj v z → z = u ∨ z = w ∨ z = x ∨ z = y := by
    have heq : G.neighborFinset v = {u, w, x, y} := by
      symm; refine Finset.eq_of_subset_of_card_le ?_ ?_
      · intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rw [mem_neighborFinset]; rcases hz with rfl | rfl | rfl | rfl; exact huv.symm; exact hvw; exact hxv.symm; exact hyv.symm
      · rw [card_neighborFinset_eq_degree, hv4, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair hxy.ne]
        · simp [hxw.ne.symm, hyw.ne.symm]
        · simp [hwu.ne.symm, hxu.ne.symm, hyu.ne.symm]
    intro z hz; have hm : z ∈ ({u, w, x, y} : Finset V) := heq ▸ (mem_neighborFinset G v z).mpr hz
    simpa only [Finset.mem_insert, Finset.mem_singleton] using hm
  have hNw : ∀ z, G.Adj w z → z = u ∨ z = v ∨ z = x ∨ z = y := by
    have heq : G.neighborFinset w = {u, v, x, y} := by
      symm; refine Finset.eq_of_subset_of_card_le ?_ ?_
      · intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rw [mem_neighborFinset]; rcases hz with rfl | rfl | rfl | rfl; exact hwu; exact hvw.symm; exact hxw.symm; exact hyw.symm
      · rw [card_neighborFinset_eq_degree, hw4, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair hxy.ne]
        · simp [hxv.ne.symm, hyv.ne.symm]
        · simp [huv.ne, hxu.ne.symm, hyu.ne.symm]
    intro z hz; have hm : z ∈ ({u, v, x, y} : Finset V) := heq ▸ (mem_neighborFinset G w z).mpr hz
    simpa only [Finset.mem_insert, Finset.mem_singleton] using hm
  have hNy : ∀ z, G.Adj y z → z = u ∨ z = v ∨ z = w ∨ z = x := by
    have heq : G.neighborFinset y = {u, v, w, x} := by
      symm; refine Finset.eq_of_subset_of_card_le ?_ ?_
      · intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rw [mem_neighborFinset]; rcases hz with rfl | rfl | rfl | rfl; exact hyu; exact hyv; exact hyw; exact hxy.symm
      · rw [card_neighborFinset_eq_degree, hy4, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair hxw.ne.symm]
        · simp [hvw.ne, hxv.ne.symm]
        · simp [huv.ne, hwu.ne.symm, hxu.ne.symm]
    intro z hz; have hm : z ∈ ({u, v, w, x} : Finset V) := heq ▸ (mem_neighborFinset G y z).mpr hz
    simpa only [Finset.mem_insert, Finset.mem_singleton] using hm
  have hdeg_xS : H.degree ⟨x, hxS⟩ = 1 := by
    have hnb : G.neighborFinset x = insert u (insert v (insert w (insert y ((H.neighborFinset ⟨x, hxS⟩).image Subtype.val)))) := by
      ext z; simp only [Finset.mem_insert, mem_neighborFinset, Finset.mem_image, Subtype.exists]
      constructor
      · intro hxz
        by_cases h1 : z = u; · exact Or.inl h1
        by_cases h2 : z = v; · exact Or.inr (Or.inl h2)
        by_cases h3 : z = w; · exact Or.inr (Or.inr (Or.inl h3))
        by_cases h4 : z = y; · exact Or.inr (Or.inr (Or.inr (Or.inl h4)))
        exact Or.inr (Or.inr (Or.inr (Or.inr ⟨z, by simp [S, h1, h2, h3, h4], hxz, rfl⟩)))
      · rintro (rfl | rfl | rfl | rfl | ⟨z, _, hxz, rfl⟩)
        · exact hxu
        · exact hxv
        · exact hxw
        · exact hxy
        · exact hxz
    have hc := congrArg Finset.card hnb
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_image_of_injective _ Subtype.val_injective,
      card_neighborFinset_eq_degree, card_neighborFinset_eq_degree, hx5] at hc
    · omega
    · simp only [Finset.mem_image, not_exists, not_and]; exact fun q _ hq => q.2 (by simp [S, hq])
    · simp only [Finset.mem_insert, Finset.mem_image, not_or, not_exists, not_and]
      exact ⟨hyw.ne.symm, fun q _ hq => q.2 (by simp [S, hq])⟩
    · simp only [Finset.mem_insert, Finset.mem_image, not_or, not_exists, not_and]
      exact ⟨hvw.ne, hyv.ne.symm, fun q _ hq => q.2 (by simp [S, hq])⟩
    · simp only [Finset.mem_insert, Finset.mem_image, not_or, not_exists, not_and]
      exact ⟨huv.ne, hwu.ne.symm, hyu.ne.symm, fun q _ hq => q.2 (by simp [S, hq])⟩
  -- 3-path decomposition of `K₅` starting at `x`: `Q₁ = [x, u, v, w, y]`, `Q₂ = [x, v, y, u, w]`, `Q₃ = [w, x, y]`!
  let Q₁ : PathPiece G := ⟨x, y, Walk.cons hxu (Walk.cons huv (Walk.cons hvw (Walk.cons hyw.symm Walk.nil))),
    by rw [Walk.isPath_def]; simp [hxu.ne, hxv.ne, hxw.ne, hxy.ne, huv.ne, hwu.ne.symm, hyu.ne.symm, hvw.ne, hyv.ne.symm, hyw.ne.symm], hxy.ne⟩
  let Q₂ : PathPiece G := ⟨x, w, Walk.cons hxv (Walk.cons hyv.symm (Walk.cons hyu (Walk.cons hwu.symm Walk.nil))),
    by rw [Walk.isPath_def]; simp [hxv.ne, hxy.ne, hxu.ne, hxw.ne, hyv.ne.symm, huv.ne.symm, hvw.ne, hyu.ne, hyw.ne, hwu.ne.symm], hxw.ne⟩
  let Q₃ : PathPiece G := ⟨w, y, Walk.cons hxw.symm (Walk.cons hxy Walk.nil),
    by rw [Walk.isPath_def]; simp [hxw.ne.symm, hyw.ne.symm, hxy.ne], hyw.ne.symm⟩
  have hQ12 : Disjoint Q₁.walk.toSubgraph.edgeSet Q₂.walk.toSubgraph.edgeSet := by
    rw [Set.disjoint_left]; intro e h1 h2
    simp only [Q₁, Q₂, Walk.mem_edges_toSubgraph, Walk.edges_cons, Walk.edges_nil, List.mem_cons, List.not_mem_nil, or_false] at h1 h2
    rcases h1 with rfl | rfl | rfl | rfl <;> rcases h2 with h | h | h | h <;>
    rcases Sym2.eq_iff.mp h with ⟨l, r⟩ | ⟨l, r⟩ <;>
    first | exact huv.ne l | exact huv.ne r | exact huv.ne l.symm | exact huv.ne r.symm
          | exact hvw.ne l | exact hvw.ne r | exact hvw.ne l.symm | exact hvw.ne r.symm
          | exact hwu.ne l | exact hwu.ne r | exact hwu.ne l.symm | exact hwu.ne r.symm
          | exact hxu.ne l | exact hxu.ne r | exact hxu.ne l.symm | exact hxu.ne r.symm
          | exact hxv.ne l | exact hxv.ne r | exact hxv.ne l.symm | exact hxv.ne r.symm
          | exact hxw.ne l | exact hxw.ne r | exact hxw.ne l.symm | exact hxw.ne r.symm
          | exact hyu.ne l | exact hyu.ne r | exact hyu.ne l.symm | exact hyu.ne r.symm
          | exact hyv.ne l | exact hyv.ne r | exact hyv.ne l.symm | exact hyv.ne r.symm
          | exact hyw.ne l | exact hyw.ne r | exact hyw.ne l.symm | exact hyw.ne r.symm
          | exact hxy.ne l
  have hQ13 : Disjoint Q₁.walk.toSubgraph.edgeSet Q₃.walk.toSubgraph.edgeSet := by
    rw [Set.disjoint_left]; intro e h1 h2
    simp only [Q₁, Q₃, Walk.mem_edges_toSubgraph, Walk.edges_cons, Walk.edges_nil, List.mem_cons, List.not_mem_nil, or_false] at h1 h2
    rcases h1 with rfl | rfl | rfl | rfl <;> rcases h2 with h | h <;>
    rcases Sym2.eq_iff.mp h with ⟨l, r⟩ | ⟨l, r⟩ <;>
    first | exact huv.ne l | exact huv.ne r | exact huv.ne l.symm | exact huv.ne r.symm
          | exact hvw.ne l | exact hvw.ne r | exact hvw.ne l.symm | exact hvw.ne r.symm
          | exact hwu.ne l | exact hwu.ne r | exact hwu.ne l.symm | exact hwu.ne r.symm
          | exact hxu.ne l | exact hxu.ne r | exact hxu.ne l.symm | exact hxu.ne r.symm
          | exact hxv.ne l | exact hxv.ne r | exact hxv.ne l.symm | exact hxv.ne r.symm
          | exact hxw.ne l | exact hxw.ne r | exact hxw.ne l.symm | exact hxw.ne r.symm
          | exact hyu.ne l | exact hyu.ne r | exact hyu.ne l.symm | exact hyu.ne r.symm
          | exact hyv.ne l | exact hyv.ne r | exact hyv.ne l.symm | exact hyv.ne r.symm
          | exact hyw.ne l | exact hyw.ne r | exact hyw.ne l.symm | exact hyw.ne r.symm
          | exact hxy.ne l | exact hxy.ne r | exact hxy.ne l.symm | exact hxy.ne r.symm
  have hQ23 : Disjoint Q₂.walk.toSubgraph.edgeSet Q₃.walk.toSubgraph.edgeSet := by
    rw [Set.disjoint_left]; intro e h1 h2
    simp only [Q₂, Q₃, Walk.mem_edges_toSubgraph, Walk.edges_cons, Walk.edges_nil, List.mem_cons, List.not_mem_nil, or_false] at h1 h2
    rcases h1 with rfl | rfl | rfl | rfl <;> rcases h2 with h | h <;>
    rcases Sym2.eq_iff.mp h with ⟨l, r⟩ | ⟨l, r⟩ <;>
    first | exact huv.ne l | exact huv.ne r | exact huv.ne l.symm | exact huv.ne r.symm
          | exact hvw.ne l | exact hvw.ne r | exact hvw.ne l.symm | exact hvw.ne r.symm
          | exact hwu.ne l | exact hwu.ne r | exact hwu.ne l.symm | exact hwu.ne r.symm
          | exact hxu.ne l | exact hxu.ne r | exact hxu.ne l.symm | exact hxu.ne r.symm
          | exact hxv.ne l | exact hxv.ne r | exact hxv.ne l.symm | exact hxv.ne r.symm
          | exact hxw.ne l | exact hxw.ne r | exact hxw.ne l.symm | exact hxw.ne r.symm
          | exact hyu.ne l | exact hyu.ne r | exact hyu.ne l.symm | exact hyu.ne r.symm
          | exact hyv.ne l | exact hyv.ne r | exact hyv.ne l.symm | exact hyv.ne r.symm
  have hQ_blk_e : edgeUnion [Q₁, Q₂, Q₃] =
      {s(u, v), s(v, w), s(w, u), s(x, u), s(x, v), s(x, w), s(y, u), s(y, v), s(y, w), s(x, y)} := by
    ext e; simp only [mem_edgeUnion_iff'', List.mem_cons, List.not_mem_nil, or_false,
      Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨Q, rfl | rfl | rfl, hQ⟩
      · simp only [Q₁, Walk.mem_edges_toSubgraph, Walk.edges_cons, Walk.edges_nil, List.mem_cons, List.not_mem_nil, or_false] at hQ
        rcases hQ with rfl | rfl | rfl | rfl <;> simp
      · simp only [Q₂, Walk.mem_edges_toSubgraph, Walk.edges_cons, Walk.edges_nil, List.mem_cons, List.not_mem_nil, or_false] at hQ
        rcases hQ with rfl | rfl | rfl | rfl <;> simp
      · simp only [Q₃, Walk.mem_edges_toSubgraph, Walk.edges_cons, Walk.edges_nil, List.mem_cons, List.not_mem_nil, or_false] at hQ
        rcases hQ with rfl | rfl <;> simp
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      · exact ⟨Q₁, Or.inl rfl, by simp [Q₁]⟩
      · exact ⟨Q₁, Or.inl rfl, by simp [Q₁]⟩
      · exact ⟨Q₂, Or.inr (Or.inl rfl), by rw [Sym2.eq_swap]; simp [Q₂]⟩
      · exact ⟨Q₁, Or.inl rfl, by simp [Q₁]⟩
      · exact ⟨Q₂, Or.inr (Or.inl rfl), by simp [Q₂]⟩
      · exact ⟨Q₃, Or.inr (Or.inr rfl), by rw [Sym2.eq_swap]; simp [Q₃]⟩
      · exact ⟨Q₂, Or.inr (Or.inl rfl), by simp [Q₂]⟩
      · exact ⟨Q₂, Or.inr (Or.inl rfl), by rw [Sym2.eq_swap]; simp [Q₂]⟩
      · exact ⟨Q₁, Or.inl rfl, by rw [Sym2.eq_swap]; simp [Q₁]⟩
      · exact ⟨Q₃, Or.inr (Or.inr rfl), by simp [Q₃]⟩
  have hpart_G : Disjoint ((Sym2.map Subtype.val) '' H.edgeSet) (edgeUnion [Q₁, Q₂, Q₃]) ∧
      ((Sym2.map Subtype.val) '' H.edgeSet) ∪ edgeUnion [Q₁, Q₂, Q₃] = G.edgeSet := by
    rw [hQ_blk_e]; constructor
    · rw [Set.disjoint_left]; rintro e ⟨e₀, _, rfl⟩ heB
      induction e₀ using Sym2.ind with | _ a b =>
      simp only [Sym2.map_mk, Set.mem_insert_iff, Set.mem_singleton_iff] at heB
      rcases heB with h | h | h | h | h | h | h | h | h | h <;>
      rcases Sym2.eq_iff.mp h with ⟨l, r⟩ | ⟨l, r⟩ <;>
      solve | (apply a.2; simp [S, l]) | (apply b.2; simp [S, r])
    · ext e; induction e using Sym2.ind with | _ p q =>
      simp only [Set.mem_union, Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro (⟨e₀, he₀, heq⟩ | h | h | h | h | h | h | h | h | h | h)
        · induction e₀ using Sym2.ind with | _ a b => rw [← heq]; exact he₀
        · rw [h]; exact huv
        · rw [h]; exact hvw
        · rw [h]; exact hwu
        · rw [h]; exact hxu
        · rw [h]; exact hxv
        · rw [h]; exact hxw
        · rw [h]; exact hyu
        · rw [h]; exact hyv
        · rw [h]; exact hyw
        · rw [h]; exact hxy
      · intro hpq; change G.Adj p q at hpq
        by_cases hp : p ∈ S
        · by_cases hq : q ∈ S
          · exact Or.inl ⟨s(⟨p, hp⟩, ⟨q, hq⟩), hpq, rfl⟩
          · simp only [S, Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_not] at hq
            rcases hq with rfl | rfl | rfl | rfl
            · rcases hNu p hpq.symm with rfl | rfl | rfl | rfl
              · exact absurd (by simp) hp
              · exact absurd (by simp) hp
              · right; simp
              · exact absurd (by simp) hp
            · rcases hNv p hpq.symm with rfl | rfl | rfl | rfl
              · exact absurd (by simp) hp
              · exact absurd (by simp) hp
              · right; simp
              · exact absurd (by simp) hp
            · rcases hNw p hpq.symm with rfl | rfl | rfl | rfl
              · exact absurd (by simp) hp
              · exact absurd (by simp) hp
              · right; simp
              · exact absurd (by simp) hp
            · rcases hNy p hpq.symm with rfl | rfl | rfl | rfl
              · exact absurd (by simp) hp
              · exact absurd (by simp) hp
              · exact absurd (by simp) hp
              · right; simp
        · simp only [S, Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_not] at hp
          rcases hp with rfl | rfl | rfl | rfl
          · rcases hNu q hpq with rfl | rfl | rfl | rfl <;> (right; simp)
          · rcases hNv q hpq with rfl | rfl | rfl | rfl <;> (right; simp)
          · rcases hNw q hpq with rfl | rfl | rfl | rfl <;> (right; simp)
          · rcases hNy q hpq with rfl | rfl | rfl | rfl <;> (right; simp)
  refine ⟨hS_card, fun {instH} => by convert hdeg_xS, fun L' hL' => ?_⟩
  have hpos : 0 < (H.neighborFinset ⟨x, hxS⟩).card := by rw [card_neighborFinset_eq_degree, hdeg_xS]; omega
  obtain ⟨z₀, hz₀⟩ := Finset.card_pos.mp hpos
  obtain ⟨P', hP'L, heP'⟩ := (mem_edgeUnion_iff'' L' s(⟨x, hxS⟩, z₀)).mp (hL'.2.symm ▸ (mem_neighborFinset H _ _).mp hz₀)
  have hxP' : ⟨x, hxS⟩ ∈ P'.walk.support := Walk.fst_mem_support_of_mem_edges P'.walk ((Walk.mem_edges_toSubgraph _).mp heP')
  exact block_glue_at_vertex (fun h => h) Q₁ Q₂ Q₃ rfl rfl
    (fun z hz hzS => by
      simp only [Q₁, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl | rfl | rfl | rfl
      · rfl
      · exact absurd (by simp) hzS
      · exact absurd (by simp) hzS
      · exact absurd (by simp) hzS
      · exact absurd (by simp) hzS)
    (fun z hz hzS => by
      simp only [Q₂, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl | rfl | rfl | rfl
      · rfl
      · exact absurd (by simp) hzS
      · exact absurd (by simp) hzS
      · exact absurd (by simp) hzS
      · exact absurd (by simp) hzS)
    hQ12 hQ13 hQ23 hpart_G.1 hpart_G.2 L' hL' P' hP'L hxP'

/-- **`C5c` `K₅` Block with Shared Exit `z` (`bp_C5c_k5_shared_exit_lift`):**
Given a `K₅` block `{u, v, w, x, y}` (`deg u = deg v = deg w = 4`, `deg x = deg y = 5`) where
`x` and `y` share the SAME outside neighbor `z ∉ {u, v, w, x, y}`:
Let `S := ({u, v, w, x, y}ᶜ : Set V)` (`|S| = |V| - 5`) and `H := G.induce S`.
Then:
1. `Fintype.card S = Fintype.card V - 5`.
2. If `H.edgeSet = ∅` (`|V| = 6`), `G` decomposes into `3 = ⌊6/2⌋` paths!
3. Given ANY `IsPathListDecomp H L'` and `0 < H.degree ⟨z, hzS⟩`, `G` decomposes into `L` with **`L.length = L'.length + 2`**!
   (Even if `H ∈ {K₃, K₅, K₅ - e}`, `⌊(n-5)/2⌋ + 1 + 2 = ⌊(n+1)/2⌋`, wait: for `K₃`: `2 + 2 = 4 = ⌊8/2⌋`! For `K₅/K₅-e`: `3 + 2 = 5 = ⌊10/2⌋`!!) -/
theorem bp_C5c_k5_shared_exit_lift {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {u v w x y z : V}
    (huv : G.Adj u v) (hvw : G.Adj v w) (hwu : G.Adj w u)
    (hxu : G.Adj x u) (hxv : G.Adj x v) (hxw : G.Adj x w)
    (hyu : G.Adj y u) (hyv : G.Adj y v) (hyw : G.Adj y w) (hxy : G.Adj x y)
    (hxz : G.Adj x z) (hyz : G.Adj y z)
    (hz_out : z ≠ u ∧ z ≠ v ∧ z ≠ w ∧ z ≠ x ∧ z ≠ y)
    (hu4 : G.degree u = 4) (hv4 : G.degree v = 4) (hw4 : G.degree w = 4)
    (hx5 : G.degree x = 5) (hy5 : G.degree y = 5) :
    let S : Set V := ({u, v, w, x, y}ᶜ : Set V)
    let H : SimpleGraph S := G.induce S
    have hzS : z ∈ S := by simp [S, hz_out]
    Fintype.card S = Fintype.card V - 5 ∧
    (H.edgeSet = ∅ → ∃ L : List (PathPiece G), IsPathListDecomp G L ∧ L.length = 3) ∧
    (∀ [DecidableRel H.Adj], 0 < H.degree ⟨z, hzS⟩ →
      ∀ L' : List (PathPiece H), IsPathListDecomp H L' →
        ∃ L : List (PathPiece G), IsPathListDecomp G L ∧ L.length = L'.length + 2) := by
  classical
  intro S H hzS
  have hS_card : Fintype.card S = Fintype.card V - 5 := by
    have h1 : Fintype.card S = (Finset.univ \ ({u, v, w, x, y} : Finset V)).card := by
      rw [Fintype.card_subtype]; congr 1; ext q; simp [S]
    rw [h1, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
      Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair hxy.ne]
    · simp [hxw.ne.symm, hyw.ne.symm]
    · simp [hvw.ne, hxv.ne.symm, hyv.ne.symm]
    · simp [huv.ne, hwu.ne.symm, hxu.ne.symm, hyu.ne.symm]
  have hNu : ∀ q, G.Adj u q → q = v ∨ q = w ∨ q = x ∨ q = y := by
    have heq : G.neighborFinset u = {v, w, x, y} := by
      symm; refine Finset.eq_of_subset_of_card_le ?_ ?_
      · intro q hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq
        rw [mem_neighborFinset]; rcases hq with rfl | rfl | rfl | rfl; exact huv; exact hwu.symm; exact hxu.symm; exact hyu.symm
      · rw [card_neighborFinset_eq_degree, hu4, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair hxy.ne]
        · simp [hxw.ne.symm, hyw.ne.symm]
        · simp [hvw.ne, hxv.ne.symm, hyv.ne.symm]
    intro q hq; have hm : q ∈ ({v, w, x, y} : Finset V) := heq ▸ (mem_neighborFinset G u q).mpr hq
    simpa only [Finset.mem_insert, Finset.mem_singleton] using hm
  have hNv : ∀ q, G.Adj v q → q = u ∨ q = w ∨ q = x ∨ q = y := by
    have heq : G.neighborFinset v = {u, w, x, y} := by
      symm; refine Finset.eq_of_subset_of_card_le ?_ ?_
      · intro q hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq
        rw [mem_neighborFinset]; rcases hq with rfl | rfl | rfl | rfl; exact huv.symm; exact hvw; exact hxv.symm; exact hyv.symm
      · rw [card_neighborFinset_eq_degree, hv4, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair hxy.ne]
        · simp [hxw.ne.symm, hyw.ne.symm]
        · simp [hwu.ne.symm, hxu.ne.symm, hyu.ne.symm]
    intro q hq; have hm : q ∈ ({u, w, x, y} : Finset V) := heq ▸ (mem_neighborFinset G v q).mpr hq
    simpa only [Finset.mem_insert, Finset.mem_singleton] using hm
  have hNw : ∀ q, G.Adj w q → q = u ∨ q = v ∨ q = x ∨ q = y := by
    have heq : G.neighborFinset w = {u, v, x, y} := by
      symm; refine Finset.eq_of_subset_of_card_le ?_ ?_
      · intro q hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq
        rw [mem_neighborFinset]; rcases hq with rfl | rfl | rfl | rfl; exact hwu; exact hvw.symm; exact hxw.symm; exact hyw.symm
      · rw [card_neighborFinset_eq_degree, hw4, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair hxy.ne]
        · simp [hxv.ne.symm, hyv.ne.symm]
        · simp [huv.ne, hxu.ne.symm, hyu.ne.symm]
    intro q hq; have hm : q ∈ ({u, v, x, y} : Finset V) := heq ▸ (mem_neighborFinset G w q).mpr hq
    simpa only [Finset.mem_insert, Finset.mem_singleton] using hm
  have hNx : ∀ q, G.Adj x q → q = u ∨ q = v ∨ q = w ∨ q = y ∨ q = z := by
    have heq : G.neighborFinset x = {u, v, w, y, z} := by
      symm; refine Finset.eq_of_subset_of_card_le ?_ ?_
      · intro q hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq
        rw [mem_neighborFinset]; rcases hq with rfl | rfl | rfl | rfl | rfl; exact hxu; exact hxv; exact hxw; exact hxy; exact hxz
      · rw [card_neighborFinset_eq_degree, hx5, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
          Finset.card_insert_of_notMem, Finset.card_pair hyz.ne]
        · simp [hyw.ne.symm, hz_out.2.2.1.symm]
        · simp [hvw.ne, hyv.ne.symm, hz_out.2.1.symm]
        · simp [huv.ne, hwu.ne.symm, hyu.ne.symm, hz_out.1.symm]
    intro q hq; have hm : q ∈ ({u, v, w, y, z} : Finset V) := heq ▸ (mem_neighborFinset G x q).mpr hq
    simpa only [Finset.mem_insert, Finset.mem_singleton] using hm
  have hNy : ∀ q, G.Adj y q → q = u ∨ q = v ∨ q = w ∨ q = x ∨ q = z := by
    have heq : G.neighborFinset y = {u, v, w, x, z} := by
      symm; refine Finset.eq_of_subset_of_card_le ?_ ?_
      · intro q hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq
        rw [mem_neighborFinset]; rcases hq with rfl | rfl | rfl | rfl | rfl; exact hyu; exact hyv; exact hyw; exact hxy.symm; exact hyz
      · rw [card_neighborFinset_eq_degree, hy5, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
          Finset.card_insert_of_notMem, Finset.card_pair hxz.ne]
        · simp [hxw.ne.symm, hz_out.2.2.1.symm]
        · simp [hvw.ne, hxv.ne.symm, hz_out.2.1.symm]
        · simp [huv.ne, hwu.ne.symm, hxu.ne.symm, hz_out.1.symm]
    intro q hq; have hm : q ∈ ({u, v, w, x, z} : Finset V) := heq ▸ (mem_neighborFinset G y q).mpr hq
    simpa only [Finset.mem_insert, Finset.mem_singleton] using hm
  -- 3-path decomposition of `K₅ + {xz, yz}` starting at `z`:
  -- `Q₁ = [z, x, v, y]`, `Q₂ = [z, y, x, u, w, v]`, `Q₃ = [x, w, y, u, v]`!
  let Q₁ : PathPiece G := ⟨z, y, Walk.cons hxz.symm (Walk.cons hxv (Walk.cons hyv.symm Walk.nil)),
    by rw [Walk.isPath_def]; simp [hz_out.2.2.2.1, hz_out.2.1, hz_out.2.2.2.2, hxv.ne, hxy.ne, hyv.ne.symm], hz_out.2.2.2.2⟩
  let Q₂ : PathPiece G := ⟨z, v, Walk.cons hyz.symm (Walk.cons hxy.symm (Walk.cons hxu (Walk.cons hwu.symm (Walk.cons hvw.symm Walk.nil)))),
    by rw [Walk.isPath_def]; simp [hz_out.2.2.2.2, hz_out.2.2.2.1, hz_out.1, hz_out.2.2.1, hz_out.2.1,
      hxy.ne.symm, hyu.ne, hyw.ne, hyv.ne, hxu.ne, hxw.ne, hxv.ne, hwu.ne.symm, huv.ne, hvw.ne.symm], hz_out.2.1⟩
  let Q₃ : PathPiece G := ⟨x, v, Walk.cons hxw (Walk.cons hyw.symm (Walk.cons hyu (Walk.cons huv Walk.nil))),
    by rw [Walk.isPath_def]; simp [hxw.ne, hxy.ne, hxu.ne, hxv.ne, hyw.ne.symm, hwu.ne, hvw.ne.symm, hyu.ne, hyv.ne, huv.ne], hxv.ne⟩
  have hQ12 : Disjoint Q₁.walk.toSubgraph.edgeSet Q₂.walk.toSubgraph.edgeSet := by
    rw [Set.disjoint_left]; intro e h1 h2
    simp only [Q₁, Q₂, Walk.mem_edges_toSubgraph, Walk.edges_cons, Walk.edges_nil, List.mem_cons, List.not_mem_nil, or_false] at h1 h2
    rcases h1 with rfl | rfl | rfl <;> rcases h2 with h | h | h | h | h <;>
    rcases Sym2.eq_iff.mp h with ⟨l, r⟩ | ⟨l, r⟩ <;>
    first | exact huv.ne l | exact huv.ne r | exact huv.ne l.symm | exact huv.ne r.symm
          | exact hvw.ne l | exact hvw.ne r | exact hvw.ne l.symm | exact hvw.ne r.symm
          | exact hwu.ne l | exact hwu.ne r | exact hwu.ne l.symm | exact hwu.ne r.symm
          | exact hxu.ne l | exact hxu.ne r | exact hxu.ne l.symm | exact hxu.ne r.symm
          | exact hxv.ne l | exact hxv.ne r | exact hxv.ne l.symm | exact hxv.ne r.symm
          | exact hxw.ne l | exact hxw.ne r | exact hxw.ne l.symm | exact hxw.ne r.symm
          | exact hyu.ne l | exact hyu.ne r | exact hyu.ne l.symm | exact hyu.ne r.symm
          | exact hyv.ne l | exact hyv.ne r | exact hyv.ne l.symm | exact hyv.ne r.symm
          | exact hyw.ne l | exact hyw.ne r | exact hyw.ne l.symm | exact hyw.ne r.symm
          | exact hxy.ne l | exact hxy.ne r | exact hxy.ne l.symm | exact hxy.ne r.symm
          | exact hz_out.1 l | exact hz_out.1 r | exact hz_out.1 l.symm | exact hz_out.1 r.symm
          | exact hz_out.2.1 l | exact hz_out.2.1 r | exact hz_out.2.1 l.symm | exact hz_out.2.1 r.symm
          | exact hz_out.2.2.1 l | exact hz_out.2.2.1 r | exact hz_out.2.2.1 l.symm | exact hz_out.2.2.1 r.symm
          | exact hz_out.2.2.2.1 l | exact hz_out.2.2.2.1 r | exact hz_out.2.2.2.1 l.symm | exact hz_out.2.2.2.1 r.symm
          | exact hz_out.2.2.2.2 l
  have hQ13 : Disjoint Q₁.walk.toSubgraph.edgeSet Q₃.walk.toSubgraph.edgeSet := by
    rw [Set.disjoint_left]; intro e h1 h2
    simp only [Q₁, Q₃, Walk.mem_edges_toSubgraph, Walk.edges_cons, Walk.edges_nil, List.mem_cons, List.not_mem_nil, or_false] at h1 h2
    rcases h1 with rfl | rfl | rfl <;> rcases h2 with h | h | h | h <;>
    rcases Sym2.eq_iff.mp h with ⟨l, r⟩ | ⟨l, r⟩ <;>
    first | exact huv.ne l | exact huv.ne r | exact huv.ne l.symm | exact huv.ne r.symm
          | exact hvw.ne l | exact hvw.ne r | exact hvw.ne l.symm | exact hvw.ne r.symm
          | exact hwu.ne l | exact hwu.ne r | exact hwu.ne l.symm | exact hwu.ne r.symm
          | exact hxu.ne l | exact hxu.ne r | exact hxu.ne l.symm | exact hxu.ne r.symm
          | exact hxv.ne l | exact hxv.ne r | exact hxv.ne l.symm | exact hxv.ne r.symm
          | exact hxw.ne l | exact hxw.ne r | exact hxw.ne l.symm | exact hxw.ne r.symm
          | exact hyu.ne l | exact hyu.ne r | exact hyu.ne l.symm | exact hyu.ne r.symm
          | exact hyv.ne l | exact hyv.ne r | exact hyv.ne l.symm | exact hyv.ne r.symm
          | exact hyw.ne l | exact hyw.ne r | exact hyw.ne l.symm | exact hyw.ne r.symm
          | exact hxy.ne l | exact hxy.ne r | exact hxy.ne l.symm | exact hxy.ne r.symm
          | exact hz_out.1 l | exact hz_out.1 r | exact hz_out.1 l.symm | exact hz_out.1 r.symm
          | exact hz_out.2.1 l | exact hz_out.2.1 r | exact hz_out.2.1 l.symm | exact hz_out.2.1 r.symm
          | exact hz_out.2.2.1 l
  have hQ23 : Disjoint Q₂.walk.toSubgraph.edgeSet Q₃.walk.toSubgraph.edgeSet := by
    rw [Set.disjoint_left]; intro e h1 h2
    simp only [Q₂, Q₃, Walk.mem_edges_toSubgraph, Walk.edges_cons, Walk.edges_nil, List.mem_cons, List.not_mem_nil, or_false] at h1 h2
    rcases h1 with rfl | rfl | rfl | rfl | rfl <;> rcases h2 with h | h | h | h <;>
    rcases Sym2.eq_iff.mp h with ⟨l, r⟩ | ⟨l, r⟩ <;>
    first | exact huv.ne l | exact huv.ne r | exact huv.ne l.symm | exact huv.ne r.symm
          | exact hvw.ne l | exact hvw.ne r | exact hvw.ne l.symm | exact hvw.ne r.symm
          | exact hwu.ne l | exact hwu.ne r | exact hwu.ne l.symm | exact hwu.ne r.symm
          | exact hxu.ne l | exact hxu.ne r | exact hxu.ne l.symm | exact hxu.ne r.symm
          | exact hxv.ne l | exact hxv.ne r | exact hxv.ne l.symm | exact hxv.ne r.symm
          | exact hxw.ne l | exact hxw.ne r | exact hxw.ne l.symm | exact hxw.ne r.symm
          | exact hyu.ne l | exact hyu.ne r | exact hyu.ne l.symm | exact hyu.ne r.symm
          | exact hyv.ne l | exact hyv.ne r | exact hyv.ne l.symm | exact hyv.ne r.symm
          | exact hyw.ne l | exact hyw.ne r | exact hyw.ne l.symm | exact hyw.ne r.symm
          | exact hxy.ne l | exact hxy.ne r | exact hxy.ne l.symm | exact hxy.ne r.symm
          | exact hz_out.1 l | exact hz_out.1 r | exact hz_out.1 l.symm | exact hz_out.1 r.symm
          | exact hz_out.2.1 l | exact hz_out.2.1 r | exact hz_out.2.1 l.symm | exact hz_out.2.1 r.symm
          | exact hz_out.2.2.1 l
  have hQ_blk_e : edgeUnion [Q₁, Q₂, Q₃] =
      {s(u, v), s(v, w), s(w, u), s(x, u), s(x, v), s(x, w), s(y, u), s(y, v), s(y, w), s(x, y), s(x, z), s(y, z)} := by
    ext e; simp only [mem_edgeUnion_iff'', List.mem_cons, List.not_mem_nil, or_false,
      Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨Q, rfl | rfl | rfl, hQ⟩
      · simp only [Q₁, Walk.mem_edges_toSubgraph, Walk.edges_cons, Walk.edges_nil, List.mem_cons, List.not_mem_nil, or_false] at hQ
        rcases hQ with rfl | rfl | rfl <;> simp
      · simp only [Q₂, Walk.mem_edges_toSubgraph, Walk.edges_cons, Walk.edges_nil, List.mem_cons, List.not_mem_nil, or_false] at hQ
        rcases hQ with rfl | rfl | rfl | rfl | rfl <;> simp
      · simp only [Q₃, Walk.mem_edges_toSubgraph, Walk.edges_cons, Walk.edges_nil, List.mem_cons, List.not_mem_nil, or_false] at hQ
        rcases hQ with rfl | rfl | rfl | rfl <;> simp
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      · exact ⟨Q₃, Or.inr (Or.inr rfl), by simp [Q₃]⟩
      · exact ⟨Q₂, Or.inr (Or.inl rfl), by rw [Sym2.eq_swap]; simp [Q₂]⟩
      · exact ⟨Q₂, Or.inr (Or.inl rfl), by rw [Sym2.eq_swap]; simp [Q₂]⟩
      · exact ⟨Q₂, Or.inr (Or.inl rfl), by simp [Q₂]⟩
      · exact ⟨Q₁, Or.inl rfl, by simp [Q₁]⟩
      · exact ⟨Q₃, Or.inr (Or.inr rfl), by simp [Q₃]⟩
      · exact ⟨Q₃, Or.inr (Or.inr rfl), by simp [Q₃]⟩
      · exact ⟨Q₁, Or.inl rfl, by rw [Sym2.eq_swap]; simp [Q₁]⟩
      · exact ⟨Q₃, Or.inr (Or.inr rfl), by rw [Sym2.eq_swap]; simp [Q₃]⟩
      · exact ⟨Q₂, Or.inr (Or.inl rfl), by rw [Sym2.eq_swap]; simp [Q₂]⟩
      · exact ⟨Q₁, Or.inl rfl, by rw [Sym2.eq_swap]; simp [Q₁]⟩
      · exact ⟨Q₂, Or.inr (Or.inl rfl), by rw [Sym2.eq_swap]; simp [Q₂]⟩
  have hpart_G : Disjoint ((Sym2.map Subtype.val) '' H.edgeSet) (edgeUnion [Q₁, Q₂, Q₃]) ∧
      ((Sym2.map Subtype.val) '' H.edgeSet) ∪ edgeUnion [Q₁, Q₂, Q₃] = G.edgeSet := by
    rw [hQ_blk_e]; constructor
    · rw [Set.disjoint_left]; rintro e ⟨e₀, _, rfl⟩ heB
      induction e₀ using Sym2.ind with | _ a b =>
      simp only [Sym2.map_mk, Set.mem_insert_iff, Set.mem_singleton_iff] at heB
      rcases heB with h | h | h | h | h | h | h | h | h | h | h | h <;>
      rcases Sym2.eq_iff.mp h with ⟨l, r⟩ | ⟨l, r⟩ <;>
      solve | (apply a.2; simp [S, l]) | (apply b.2; simp [S, r])
    · ext e; induction e using Sym2.ind with | _ p q =>
      simp only [Set.mem_union, Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro (⟨e₀, he₀, heq⟩ | h | h | h | h | h | h | h | h | h | h | h | h)
        · induction e₀ using Sym2.ind with | _ a b => rw [← heq]; exact he₀
        · rw [h]; exact huv
        · rw [h]; exact hvw
        · rw [h]; exact hwu
        · rw [h]; exact hxu
        · rw [h]; exact hxv
        · rw [h]; exact hxw
        · rw [h]; exact hyu
        · rw [h]; exact hyv
        · rw [h]; exact hyw
        · rw [h]; exact hxy
        · rw [h]; exact hxz
        · rw [h]; exact hyz
      · intro hpq; change G.Adj p q at hpq
        by_cases hp : p ∈ S
        · by_cases hq : q ∈ S
          · exact Or.inl ⟨s(⟨p, hp⟩, ⟨q, hq⟩), hpq, rfl⟩
          · simp only [S, Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_not] at hq
            rcases hq with rfl | rfl | rfl | rfl | rfl
            · rcases hNu p hpq.symm with rfl | rfl | rfl | rfl <;> exact absurd (by simp) hp
            · rcases hNv p hpq.symm with rfl | rfl | rfl | rfl <;> exact absurd (by simp) hp
            · rcases hNw p hpq.symm with rfl | rfl | rfl | rfl <;> exact absurd (by simp) hp
            · rcases hNx p hpq.symm with rfl | rfl | rfl | rfl | rfl
              · exact absurd (by simp) hp
              · exact absurd (by simp) hp
              · exact absurd (by simp) hp
              · exact absurd (by simp) hp
              · right; rw [Sym2.eq_swap]; simp
            · rcases hNy p hpq.symm with rfl | rfl | rfl | rfl | rfl
              · exact absurd (by simp) hp
              · exact absurd (by simp) hp
              · exact absurd (by simp) hp
              · exact absurd (by simp) hp
              · right; rw [Sym2.eq_swap]; simp
        · simp only [S, Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_not] at hp
          rcases hp with rfl | rfl | rfl | rfl | rfl
          · rcases hNu q hpq with rfl | rfl | rfl | rfl <;> (right; simp)
          · rcases hNv q hpq with rfl | rfl | rfl | rfl <;> (right; simp)
          · rcases hNw q hpq with rfl | rfl | rfl | rfl <;> (right; simp)
          · rcases hNx q hpq with rfl | rfl | rfl | rfl | rfl <;> (right; simp)
          · rcases hNy q hpq with rfl | rfl | rfl | rfl | rfl <;> (right; simp)
  refine ⟨hS_card, ?_, fun {instH} hdeg_pos L' hL' => ?_⟩
  · intro hH_emp
    refine ⟨[Q₁, Q₂, Q₃], ⟨pairwiseEdgeDisj_three hQ12 hQ13 hQ23, ?_⟩, rfl⟩
    have hcov := hpart_G.2
    rw [hH_emp, Set.image_empty, Set.empty_union] at hcov
    exact hcov
  · have hpos : 0 < (H.neighborFinset ⟨z, hzS⟩).card := by rw [card_neighborFinset_eq_degree]; convert hdeg_pos
    obtain ⟨z₀, hz₀⟩ := Finset.card_pos.mp hpos
    obtain ⟨P', hP'L, heP'⟩ := (mem_edgeUnion_iff'' L' s(⟨z, hzS⟩, z₀)).mp (hL'.2.symm ▸ (mem_neighborFinset H _ _).mp hz₀)
    have hzP' : ⟨z, hzS⟩ ∈ P'.walk.support := Walk.fst_mem_support_of_mem_edges P'.walk ((Walk.mem_edges_toSubgraph _).mp heP')
    exact block_glue_at_vertex (fun h => h) Q₁ Q₂ Q₃ rfl rfl
      (fun q hq hqS => by
        simp only [Q₁, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl | rfl | rfl
        · rfl
        · exact absurd (by simp) hqS
        · exact absurd (by simp) hqS
        · exact absurd (by simp) hqS)
      (fun q hq hqS => by
        simp only [Q₂, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
        · rfl
        · exact absurd (by simp) hqS
        · exact absurd (by simp) hqS
        · exact absurd (by simp) hqS
        · exact absurd (by simp) hqS
        · exact absurd (by simp) hqS)
      hQ12 hQ13 hQ23 hpart_G.1 hpart_G.2 L' hL' P' hP'L hzP'

/-- **`C5c` `K₅` Block with Two Non-Adjacent Exits `x', y'` (`bp_C5c_k5_two_exits_nonadj_lift`):**
Given a `K₅` block `{u, v, w, x, y}` (`deg u = deg v = deg w = 4`, `deg x = deg y = 5`) with
distinct outside exits `x' ≠ y'` (`G.Adj x x'`, `G.Adj y y'`, `¬G.Adj x' y'`):
Let `S := ({u, v, w, x, y}ᶜ : Set V)` (`|S| = |V| - 5`) and `H := bpAddVirtualEdge G S ⟨x', hx'S⟩ ⟨y', hy'S⟩`.
Then `Fintype.card S = Fintype.card V - 5`, `∀ z : S, H.degree z = G.degree z.1`, and ANY
`IsPathListDecomp H L'` lifts to `L` of `G` with **`L.length = L'.length + 2`**! -/
theorem bp_C5c_k5_two_exits_nonadj_lift {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {u v w x y x' y' : V}
    (huv : G.Adj u v) (hvw : G.Adj v w) (hwu : G.Adj w u)
    (hxu : G.Adj x u) (hxv : G.Adj x v) (hxw : G.Adj x w)
    (hyu : G.Adj y u) (hyv : G.Adj y v) (hyw : G.Adj y w) (hxy : G.Adj x y)
    (hxx' : G.Adj x x') (hyy' : G.Adj y y')
    (hx'y' : x' ≠ y') (hnx'y' : ¬G.Adj x' y')
    (hx'_out : x' ≠ u ∧ x' ≠ v ∧ x' ≠ w ∧ x' ≠ x ∧ x' ≠ y)
    (hy'_out : y' ≠ u ∧ y' ≠ v ∧ y' ≠ w ∧ y' ≠ x ∧ y' ≠ y)
    (hu4 : G.degree u = 4) (hv4 : G.degree v = 4) (hw4 : G.degree w = 4)
    (hx5 : G.degree x = 5) (hy5 : G.degree y = 5) :
    let S : Set V := ({u, v, w, x, y}ᶜ : Set V)
    have hx'S : x' ∈ S := by simp [S, hx'_out]
    have hy'S : y' ∈ S := by simp [S, hy'_out]
    let H : SimpleGraph S := bpAddVirtualEdge G S ⟨x', hx'S⟩ ⟨y', hy'S⟩
    Fintype.card S = Fintype.card V - 5 ∧
    (∀ L' : List (PathPiece H), IsPathListDecomp H L' →
      ∃ L : List (PathPiece G), IsPathListDecomp G L ∧ L.length = L'.length + 2) := by
  classical
  intro S hx'S hy'S H
  let x'S : S := ⟨x', hx'S⟩
  let y'S : S := ⟨y', hy'S⟩
  have hx'y'S : x'S ≠ y'S := fun h => hx'y' (congrArg Subtype.val h)
  have hS_card : Fintype.card S = Fintype.card V - 5 := by
    have h1 : Fintype.card S = (Finset.univ \ ({u, v, w, x, y} : Finset V)).card := by
      rw [Fintype.card_subtype]; congr 1; ext q; simp [S]
    rw [h1, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
      Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair hxy.ne]
    · simp [hxw.ne.symm, hyw.ne.symm]
    · simp [hvw.ne, hxv.ne.symm, hyv.ne.symm]
    · simp [huv.ne, hwu.ne.symm, hxu.ne.symm, hyu.ne.symm]
  have hNu : ∀ q, G.Adj u q → q = v ∨ q = w ∨ q = x ∨ q = y := by
    have heq : G.neighborFinset u = {v, w, x, y} := by
      symm; refine Finset.eq_of_subset_of_card_le ?_ ?_
      · intro q hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq
        rw [mem_neighborFinset]; rcases hq with rfl | rfl | rfl | rfl; exact huv; exact hwu.symm; exact hxu.symm; exact hyu.symm
      · rw [card_neighborFinset_eq_degree, hu4, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair hxy.ne]
        · simp [hxw.ne.symm, hyw.ne.symm]
        · simp [hvw.ne, hxv.ne.symm, hyv.ne.symm]
    intro q hq; have hm : q ∈ ({v, w, x, y} : Finset V) := heq ▸ (mem_neighborFinset G u q).mpr hq
    simpa only [Finset.mem_insert, Finset.mem_singleton] using hm
  have hNv : ∀ q, G.Adj v q → q = u ∨ q = w ∨ q = x ∨ q = y := by
    have heq : G.neighborFinset v = {u, w, x, y} := by
      symm; refine Finset.eq_of_subset_of_card_le ?_ ?_
      · intro q hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq
        rw [mem_neighborFinset]; rcases hq with rfl | rfl | rfl | rfl; exact huv.symm; exact hvw; exact hxv.symm; exact hyv.symm
      · rw [card_neighborFinset_eq_degree, hv4, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair hxy.ne]
        · simp [hxw.ne.symm, hyw.ne.symm]
        · simp [hwu.ne.symm, hxu.ne.symm, hyu.ne.symm]
    intro q hq; have hm : q ∈ ({u, w, x, y} : Finset V) := heq ▸ (mem_neighborFinset G v q).mpr hq
    simpa only [Finset.mem_insert, Finset.mem_singleton] using hm
  have hNw : ∀ q, G.Adj w q → q = u ∨ q = v ∨ q = x ∨ q = y := by
    have heq : G.neighborFinset w = {u, v, x, y} := by
      symm; refine Finset.eq_of_subset_of_card_le ?_ ?_
      · intro q hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq
        rw [mem_neighborFinset]; rcases hq with rfl | rfl | rfl | rfl; exact hwu; exact hvw.symm; exact hxw.symm; exact hyw.symm
      · rw [card_neighborFinset_eq_degree, hw4, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair hxy.ne]
        · simp [hxv.ne.symm, hyv.ne.symm]
        · simp [huv.ne, hxu.ne.symm, hyu.ne.symm]
    intro q hq; have hm : q ∈ ({u, v, x, y} : Finset V) := heq ▸ (mem_neighborFinset G w q).mpr hq
    simpa only [Finset.mem_insert, Finset.mem_singleton] using hm
  have hNx : ∀ q, G.Adj x q → q = u ∨ q = v ∨ q = w ∨ q = y ∨ q = x' := by
    have heq : G.neighborFinset x = {u, v, w, y, x'} := by
      symm; refine Finset.eq_of_subset_of_card_le ?_ ?_
      · intro q hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq
        rw [mem_neighborFinset]; rcases hq with rfl | rfl | rfl | rfl | rfl; exact hxu; exact hxv; exact hxw; exact hxy; exact hxx'
      · rw [card_neighborFinset_eq_degree, hx5, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
          Finset.card_insert_of_notMem, Finset.card_pair hx'_out.2.2.2.2.symm]
        · simp [hyw.ne.symm, hx'_out.2.2.1.symm]
        · simp [hvw.ne, hyv.ne.symm, hx'_out.2.1.symm]
        · simp [huv.ne, hwu.ne.symm, hyu.ne.symm, hx'_out.1.symm]
    intro q hq; have hm : q ∈ ({u, v, w, y, x'} : Finset V) := heq ▸ (mem_neighborFinset G x q).mpr hq
    simpa only [Finset.mem_insert, Finset.mem_singleton] using hm
  have hNy : ∀ q, G.Adj y q → q = u ∨ q = v ∨ q = w ∨ q = x ∨ q = y' := by
    have heq : G.neighborFinset y = {u, v, w, x, y'} := by
      symm; refine Finset.eq_of_subset_of_card_le ?_ ?_
      · intro q hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq
        rw [mem_neighborFinset]; rcases hq with rfl | rfl | rfl | rfl | rfl; exact hyu; exact hyv; exact hyw; exact hxy.symm; exact hyy'
      · rw [card_neighborFinset_eq_degree, hy5, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
          Finset.card_insert_of_notMem, Finset.card_pair hy'_out.2.2.2.1.symm]
        · simp [hxw.ne.symm, hy'_out.2.2.1.symm]
        · simp [hvw.ne, hxv.ne.symm, hy'_out.2.1.symm]
        · simp [huv.ne, hwu.ne.symm, hxu.ne.symm, hy'_out.1.symm]
    intro q hq; have hm : q ∈ ({u, v, w, x, y'} : Finset V) := heq ▸ (mem_neighborFinset G y q).mpr hq
    simpa only [Finset.mem_insert, Finset.mem_singleton] using hm
  refine ⟨hS_card, fun L' ⟨hpd', hu'⟩ => ?_⟩
  have hother : ∀ {a b : S}, H.Adj a b → s(a, b) ≠ s(x'S, y'S) → G.Adj a.1 b.1 := by
    intro a b hab hne; rcases hab with hG | ⟨_, heq⟩; exact hG; exact absurd heq hne
  have hmap_inj : Function.Injective (Sym2.map (Subtype.val : S → V)) := Sym2.map.injective Subtype.val_injective
  have hx'y'H : H.Adj x'S y'S := Or.inr ⟨hx'y'S, rfl⟩
  obtain ⟨P₁, hP1L, hP1_e⟩ := (mem_edgeUnion_iff'' L' s(x'S, y'S)).mp (hu'.symm ▸ hx'y'H)
  have hdisj_L' := pairwiseEdgeDisj_forall hpd'
  -- Bridge `B = [x', x, u, v, y, y']`, plus `Q₂ = [v, x, w, u, y]`, `Q₃ = [x, y, w, v]`!
  let B : G.Walk x' y' := Walk.cons hxx'.symm (Walk.cons hxu (Walk.cons huv (Walk.cons hyv.symm (Walk.cons hyy' Walk.nil))))
  have hB_path : B.IsPath := by
    rw [Walk.isPath_def]; simp [B, hx'_out.2.2.2.1, hx'_out.1, hx'_out.2.1, hx'_out.2.2.2.2, hx'y',
      hxu.ne, hxv.ne, hxy.ne, hy'_out.2.2.2.1.symm, huv.ne, hyu.ne.symm, hy'_out.1.symm, hyv.ne.symm, hy'_out.2.1.symm, hy'_out.2.2.2.2.symm]
  obtain ⟨R₁, hR1_e, _⟩ := subdivide_virtual_edge hx'y'S hother B hB_path
    (fun z hz hzS => by
      simp only [B, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl | rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · exact absurd (by simp) hzS
      · exact absurd (by simp) hzS
      · exact absurd (by simp) hzS
      · exact absurd (by simp) hzS
      · exact Or.inr rfl)
    P₁ ((Walk.mem_edges_toSubgraph _).mp hP1_e)
  let Q₂ : PathPiece G := ⟨v, y, Walk.cons hxv.symm (Walk.cons hxw (Walk.cons hwu (Walk.cons hyu.symm Walk.nil))),
    by rw [Walk.isPath_def]; simp [hxv.ne.symm, hvw.ne, huv.ne.symm, hyv.ne.symm, hxw.ne, hxu.ne, hxy.ne, hwu.ne, hyw.ne.symm, hyu.ne.symm], hyv.ne.symm⟩
  let Q₃ : PathPiece G := ⟨x, v, Walk.cons hxy (Walk.cons hyw (Walk.cons hvw.symm Walk.nil)),
    by rw [Walk.isPath_def]; simp [hxy.ne, hxw.ne, hxv.ne, hyw.ne, hyv.ne, hvw.ne.symm], hxv.ne⟩
  let E_blk : Set (Sym2 V) :=
    {s(u, v), s(v, w), s(w, u), s(x, u), s(x, v), s(x, w), s(y, u), s(y, v), s(y, w), s(x, y), s(x, x'), s(y, y')}
  have hB_e : B.toSubgraph.edgeSet = {s(x', x), s(x, u), s(u, v), s(v, y), s(y, y')} := by
    ext e; simp only [B, Walk.mem_edges_toSubgraph, Walk.edges_cons, Walk.edges_nil, List.mem_cons,
      List.not_mem_nil, or_false, Set.mem_insert_iff, Set.mem_singleton_iff]
  have hQ2_e : Q₂.walk.toSubgraph.edgeSet = {s(v, x), s(x, w), s(w, u), s(u, y)} := by
    ext e; simp only [Q₂, Walk.mem_edges_toSubgraph, Walk.edges_cons, Walk.edges_nil, List.mem_cons,
      List.not_mem_nil, or_false, Set.mem_insert_iff, Set.mem_singleton_iff]
  have hQ3_e : Q₃.walk.toSubgraph.edgeSet = {s(x, y), s(y, w), s(w, v)} := by
    ext e; simp only [Q₃, Walk.mem_edges_toSubgraph, Walk.edges_cons, Walk.edges_nil, List.mem_cons,
      List.not_mem_nil, or_false, Set.mem_insert_iff, Set.mem_singleton_iff]
  have hblk_disj_H : Disjoint ((Sym2.map Subtype.val) '' (H.edgeSet \ {s(x'S, y'S)})) E_blk := by
    rw [Set.disjoint_left]; rintro e ⟨e₀, _, rfl⟩ heB
    induction e₀ using Sym2.ind with | _ a b =>
    simp only [Sym2.map_mk, E_blk, Set.mem_insert_iff, Set.mem_singleton_iff] at heB
    rcases heB with h | h | h | h | h | h | h | h | h | h | h | h <;>
    rcases Sym2.eq_iff.mp h with ⟨l, r⟩ | ⟨l, r⟩ <;>
    solve | (apply a.2; simp [S, l]) | (apply b.2; simp [S, r])
  have hblk_cov_G : ((Sym2.map Subtype.val) '' (H.edgeSet \ {s(x'S, y'S)})) ∪ E_blk = G.edgeSet := by
    ext e; induction e using Sym2.ind with | _ p q =>
    simp only [Set.mem_union, Set.mem_image, Set.mem_sdiff, Set.mem_singleton_iff, E_blk, Set.mem_insert_iff]
    constructor
    · rintro (⟨e₀, ⟨he₀, hne⟩, heq⟩ | h | h | h | h | h | h | h | h | h | h | h | h)
      · induction e₀ using Sym2.ind with | _ a b => rw [← heq]; exact hother he₀ hne
      · rw [h]; exact huv
      · rw [h]; exact hvw
      · rw [h]; exact hwu
      · rw [h]; exact hxu
      · rw [h]; exact hxv
      · rw [h]; exact hxw
      · rw [h]; exact hyu
      · rw [h]; exact hyv
      · rw [h]; exact hyw
      · rw [h]; exact hxy
      · rw [h]; exact hxx'
      · rw [h]; exact hyy'
    · intro hpq; change G.Adj p q at hpq
      by_cases hp : p ∈ S
      · by_cases hq : q ∈ S
        · left; refine ⟨s(⟨p, hp⟩, ⟨q, hq⟩), ⟨Or.inl hpq, fun heq => ?_⟩, rfl⟩
          rcases Sym2.eq_iff.mp heq with ⟨l, r⟩ | ⟨l, r⟩
          · have hl : p = x' := congrArg Subtype.val l
            have hr : q = y' := congrArg Subtype.val r
            rw [hl, hr] at hpq; exact hnx'y' hpq
          · have hl : p = y' := congrArg Subtype.val l
            have hr : q = x' := congrArg Subtype.val r
            rw [hl, hr] at hpq; exact hnx'y' hpq.symm
        · simp only [S, Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_not] at hq
          rcases hq with rfl | rfl | rfl | rfl | rfl
          · rcases hNu p hpq.symm with rfl | rfl | rfl | rfl <;> exact absurd (by simp) hp
          · rcases hNv p hpq.symm with rfl | rfl | rfl | rfl <;> exact absurd (by simp) hp
          · rcases hNw p hpq.symm with rfl | rfl | rfl | rfl <;> exact absurd (by simp) hp
          · rcases hNx p hpq.symm with rfl | rfl | rfl | rfl | rfl
            · exact absurd (by simp) hp
            · exact absurd (by simp) hp
            · exact absurd (by simp) hp
            · exact absurd (by simp) hp
            · right; rw [Sym2.eq_swap]; simp
          · rcases hNy p hpq.symm with rfl | rfl | rfl | rfl | rfl
            · exact absurd (by simp) hp
            · exact absurd (by simp) hp
            · exact absurd (by simp) hp
            · exact absurd (by simp) hp
            · right; rw [Sym2.eq_swap]; simp
      · simp only [S, Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_not] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl
        · rcases hNu q hpq with rfl | rfl | rfl | rfl <;> (right; simp)
        · rcases hNv q hpq with rfl | rfl | rfl | rfl <;> (right; simp)
        · rcases hNw q hpq with rfl | rfl | rfl | rfl <;> (right; simp)
        · rcases hNx q hpq with rfl | rfl | rfl | rfl | rfl <;> (right; simp)
        · rcases hNy q hpq with rfl | rfl | rfl | rfl | rfl <;> (right; simp)
  -- Disjointness of `B, Q₂, Q₃`:
  have hBQ2 : Disjoint B.toSubgraph.edgeSet Q₂.walk.toSubgraph.edgeSet := by
    rw [hB_e, hQ2_e, Set.disjoint_left]; intro e h1 h2
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h1 h2
    rcases h1 with rfl | rfl | rfl | rfl | rfl <;> rcases h2 with h | h | h | h <;>
    rcases Sym2.eq_iff.mp h with ⟨l, r⟩ | ⟨l, r⟩ <;>
    first | exact huv.ne l | exact huv.ne r | exact huv.ne l.symm | exact huv.ne r.symm
          | exact hvw.ne l | exact hvw.ne r | exact hvw.ne l.symm | exact hvw.ne r.symm
          | exact hwu.ne l | exact hwu.ne r | exact hwu.ne l.symm | exact hwu.ne r.symm
          | exact hxu.ne l | exact hxu.ne r | exact hxu.ne l.symm | exact hxu.ne r.symm
          | exact hxv.ne l | exact hxv.ne r | exact hxv.ne l.symm | exact hxv.ne r.symm
          | exact hxw.ne l | exact hxw.ne r | exact hxw.ne l.symm | exact hxw.ne r.symm
          | exact hyu.ne l | exact hyu.ne r | exact hyu.ne l.symm | exact hyu.ne r.symm
          | exact hyv.ne l | exact hyv.ne r | exact hyv.ne l.symm | exact hyv.ne r.symm
          | exact hyw.ne l | exact hyw.ne r | exact hyw.ne l.symm | exact hyw.ne r.symm
          | exact hxy.ne l | exact hxy.ne r | exact hxy.ne l.symm | exact hxy.ne r.symm
          | exact hx'_out.1 l | exact hx'_out.1 r | exact hx'_out.2.1 l | exact hx'_out.2.1 r
          | exact hx'_out.2.2.1 l | exact hx'_out.2.2.1 r | exact hx'_out.2.2.2.2 l | exact hx'_out.2.2.2.2 r
          | exact hy'_out.1 l | exact hy'_out.1 r
  have hBQ3 : Disjoint B.toSubgraph.edgeSet Q₃.walk.toSubgraph.edgeSet := by
    rw [hB_e, hQ3_e, Set.disjoint_left]; intro e h1 h2
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h1 h2
    rcases h1 with rfl | rfl | rfl | rfl | rfl <;> rcases h2 with h | h | h <;>
    rcases Sym2.eq_iff.mp h with ⟨l, r⟩ | ⟨l, r⟩ <;>
    first | exact huv.ne l | exact huv.ne r | exact huv.ne l.symm | exact huv.ne r.symm
          | exact hvw.ne l | exact hvw.ne r | exact hvw.ne l.symm | exact hvw.ne r.symm
          | exact hwu.ne l | exact hwu.ne r | exact hwu.ne l.symm | exact hwu.ne r.symm
          | exact hxu.ne l | exact hxu.ne r | exact hxu.ne l.symm | exact hxu.ne r.symm
          | exact hxv.ne l | exact hxv.ne r | exact hxv.ne l.symm | exact hxv.ne r.symm
          | exact hxw.ne l | exact hxw.ne r | exact hxw.ne l.symm | exact hxw.ne r.symm
          | exact hyu.ne l | exact hyu.ne r | exact hyu.ne l.symm | exact hyu.ne r.symm
          | exact hyv.ne l | exact hyv.ne r | exact hyv.ne l.symm | exact hyv.ne r.symm
          | exact hyw.ne l | exact hyw.ne r | exact hyw.ne l.symm | exact hyw.ne r.symm
          | exact hxy.ne l | exact hxy.ne r | exact hxy.ne l.symm | exact hxy.ne r.symm
          | exact hx'_out.1 l | exact hx'_out.1 r | exact hx'_out.2.1 l | exact hx'_out.2.1 r
          | exact hx'_out.2.2.1 l | exact hx'_out.2.2.1 r | exact hx'_out.2.2.2.2 l | exact hx'_out.2.2.2.2 r
          | exact hy'_out.1 l | exact hy'_out.1 r | exact hy'_out.2.1 l | exact hy'_out.2.1 r
          | exact hy'_out.2.2.1 l | exact hy'_out.2.2.1 r | exact hy'_out.2.2.2.1 l | exact hy'_out.2.2.2.1 r
  have hQ23 : Disjoint Q₂.walk.toSubgraph.edgeSet Q₃.walk.toSubgraph.edgeSet := by
    rw [hQ2_e, hQ3_e, Set.disjoint_left]; intro e h1 h2
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h1 h2
    rcases h1 with rfl | rfl | rfl | rfl <;> rcases h2 with h | h | h <;>
    rcases Sym2.eq_iff.mp h with ⟨l, r⟩ | ⟨l, r⟩ <;>
    first | exact huv.ne l | exact huv.ne r | exact huv.ne l.symm | exact huv.ne r.symm
          | exact hvw.ne l | exact hvw.ne r | exact hvw.ne l.symm | exact hvw.ne r.symm
          | exact hwu.ne l | exact hwu.ne r | exact hwu.ne l.symm | exact hwu.ne r.symm
          | exact hxu.ne l | exact hxu.ne r | exact hxu.ne l.symm | exact hxu.ne r.symm
          | exact hxv.ne l | exact hxv.ne r | exact hxv.ne l.symm | exact hxv.ne r.symm
          | exact hxw.ne l | exact hxw.ne r | exact hxw.ne l.symm | exact hxw.ne r.symm
          | exact hyu.ne l | exact hyu.ne r | exact hyu.ne l.symm | exact hyu.ne r.symm
          | exact hyv.ne l | exact hyv.ne r | exact hyv.ne l.symm | exact hyv.ne r.symm
          | exact hyw.ne l | exact hyw.ne r | exact hyw.ne l.symm | exact hyw.ne r.symm
          | exact hxy.ne l
  have hQ2_sub : Q₂.walk.toSubgraph.edgeSet ⊆ E_blk := by
    rw [hQ2_e]; intro e he; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at he
    simp only [E_blk, Set.mem_insert_iff, Set.mem_singleton_iff]
    rcases he with rfl | rfl | rfl | rfl <;>
    solve | simp only [true_or, or_true] | (rw [Sym2.eq_swap]; simp only [true_or, or_true])
  have hQ3_sub : Q₃.walk.toSubgraph.edgeSet ⊆ E_blk := by
    rw [hQ3_e]; intro e he; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at he
    simp only [E_blk, Set.mem_insert_iff, Set.mem_singleton_iff]
    rcases he with rfl | rfl | rfl <;>
    solve | simp only [true_or, or_true] | (rw [Sym2.eq_swap]; simp only [true_or, or_true])
  have hB_sub : B.toSubgraph.edgeSet ⊆ E_blk := by
    rw [hB_e]; intro e he; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at he
    simp only [E_blk, Set.mem_insert_iff, Set.mem_singleton_iff]
    rcases he with rfl | rfl | rfl | rfl | rfl <;>
    solve | simp only [true_or, or_true] | (rw [Sym2.eq_swap]; simp only [true_or, or_true])
  have hblk_eq : B.toSubgraph.edgeSet ∪ Q₂.walk.toSubgraph.edgeSet ∪ Q₃.walk.toSubgraph.edgeSet = E_blk := by
    rw [hB_e, hQ2_e, hQ3_e]; ext e; simp only [E_blk, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro (((rfl | rfl | rfl | rfl | rfl) | (rfl | rfl | rfl | rfl)) | (rfl | rfl | rfl)) <;>
      solve | simp only [true_or, or_true] | (rw [Sym2.eq_swap]; simp only [true_or, or_true])
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;>
      solve | simp only [true_or, or_true] | (rw [Sym2.eq_swap]; simp only [true_or, or_true])
  -- Map `L'` via `P₁ ↦ R₁`, every other `Q ↦ liftPathToG Q`, then prepend `[Q₂, Q₃]`!
  have hQ_allG : ∀ Q ∈ L', Q ≠ P₁ → ∀ e ∈ Q.walk.edges, e.map Subtype.val ∈ G.edgeSet := by
    intro Q hQL hQP1 e he
    induction e using Sym2.ind with | _ a b =>
    have hne : s(a, b) ≠ s(x'S, y'S) := fun h =>
      Set.disjoint_left.mp (hdisj_L' Q hQL P₁ hP1L hQP1) ((Walk.mem_edges_toSubgraph _).mpr he) (h ▸ hP1_e)
    simpa only [Sym2.map_mk, SimpleGraph.mem_edgeSet] using hother (Walk.adj_of_mem_edges Q.walk he) hne
  let g : PathPiece H → PathPiece G := fun Q =>
    if h : Q = P₁ then R₁
    else if hL : Q ∈ L' then liftPathToG Q (hQ_allG Q hL h)
    else R₁
  have hg_P1 : g P₁ = R₁ := by simp [g]
  have hg_other : ∀ Q (hQL : Q ∈ L') (hne : Q ≠ P₁),
      (g Q).walk.toSubgraph.edgeSet = (Sym2.map Subtype.val) '' Q.walk.toSubgraph.edgeSet := by
    intro Q hQL hne; dsimp only [g]; rw [dif_neg hne, dif_pos hQL, liftPathToG_edgeSet]
  have hR1_e' : R₁.walk.toSubgraph.edgeSet =
      ((Sym2.map Subtype.val) '' (P₁.walk.toSubgraph.edgeSet \ {s(x'S, y'S)})) ∪ B.toSubgraph.edgeSet := by
    rw [hR1_e, Set.image_sdiff hmap_inj, Set.image_singleton, Sym2.map_mk]
  have hpd_map : PairwiseEdgeDisj (L'.map g) := by
    rw [PairwiseEdgeDisj, List.pairwise_map]
    refine List.Pairwise.imp_of_mem (fun {A B'} hAL hBL hAB => ?_) hpd'
    have hAB_ne : A ≠ B' := by
      intro h; subst h; rcases A with ⟨a1, a2, wa, _, hnea⟩; dsimp only at hAB
      cases wa with
      | nil => exact hnea rfl
      | @cons _ z _ haz w' =>
        have hm : s(a1, z) ∈ (Walk.cons haz w').toSubgraph.edgeSet := by simp
        exact Set.disjoint_left.mp hAB hm hm
    by_cases hA1 : A = P₁
    · subst hA1; rw [hg_P1, hR1_e', hg_other B' hBL hAB_ne.symm, Set.disjoint_union_left]
      refine ⟨Set.disjoint_image_of_injective hmap_inj (Disjoint.mono_left Set.sdiff_subset hAB), ?_⟩
      refine (Disjoint.mono ?_ hB_sub hblk_disj_H).symm
      exact Set.image_mono (fun e he => ⟨B'.walk.toSubgraph.edgeSet_subset he, fun h =>
        Set.disjoint_left.mp hAB (h ▸ hP1_e) he⟩)
    · by_cases hB1 : B' = P₁
      · subst hB1; rw [hg_P1, hR1_e', hg_other A hAL hA1, Set.disjoint_union_right]
        refine ⟨Set.disjoint_image_of_injective hmap_inj (Disjoint.mono_right Set.sdiff_subset hAB), ?_⟩
        refine Disjoint.mono ?_ hB_sub hblk_disj_H
        exact Set.image_mono (fun e he => ⟨A.walk.toSubgraph.edgeSet_subset he, fun h =>
          Set.disjoint_left.mp hAB he (h ▸ hP1_e)⟩)
      · rw [hg_other A hAL hA1, hg_other B' hBL hB1]
        exact Set.disjoint_image_of_injective hmap_inj hAB
  have hQ_disj_map : ∀ R ∈ ([Q₂, Q₃] : List (PathPiece G)), ∀ Q ∈ L'.map g,
      Disjoint R.walk.toSubgraph.edgeSet Q.walk.toSubgraph.edgeSet := by
    intro R hR Q hQ
    rcases List.mem_map.mp hQ with ⟨Q', hQ'L, rfl⟩
    have hR_sub : R.walk.toSubgraph.edgeSet ⊆ E_blk := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hR
      rcases hR with rfl | rfl; exact hQ2_sub; exact hQ3_sub
    have hR_disj_B : Disjoint R.walk.toSubgraph.edgeSet B.toSubgraph.edgeSet := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hR
      rcases hR with rfl | rfl; exact hBQ2.symm; exact hBQ3.symm
    by_cases h1 : Q' = P₁
    · subst Q'; rw [hg_P1, hR1_e', Set.disjoint_union_right]
      exact ⟨(Disjoint.mono (Set.image_mono (Set.sdiff_subset_sdiff_left P₁.walk.toSubgraph.edgeSet_subset)) hR_sub hblk_disj_H).symm, hR_disj_B⟩
    · rw [hg_other Q' hQ'L h1]
      refine (Disjoint.mono ?_ hR_sub hblk_disj_H).symm
      exact Set.image_mono (fun e he => ⟨Q'.walk.toSubgraph.edgeSet_subset he, fun h =>
        Set.disjoint_left.mp (hdisj_L' Q' hQ'L P₁ hP1L h1) he (h ▸ hP1_e)⟩)
  have hpd_final : PairwiseEdgeDisj (Q₂ :: Q₃ :: L'.map g) := by
    rw [PairwiseEdgeDisj, List.pairwise_cons, List.pairwise_cons]
    refine ⟨fun Q hQ => ?_, fun Q hQ => hQ_disj_map Q₃ (by simp) Q hQ, hpd_map⟩
    rcases List.mem_cons.mp hQ with rfl | hQm
    · exact hQ23
    · exact hQ_disj_map Q₂ (by simp) Q hQm
  have hu_final : edgeUnion (Q₂ :: Q₃ :: L'.map g) = G.edgeSet := by
    rw [← hblk_cov_G, ← hblk_eq]; ext e
    simp only [mem_edgeUnion_iff'', List.mem_cons, List.mem_map, Set.mem_union]
    constructor
    · rintro ⟨R, rfl | rfl | ⟨Q', hQ'L, rfl⟩, heR⟩
      · exact Or.inr (Or.inl (Or.inr heR))
      · exact Or.inr (Or.inr heR)
      · by_cases h1 : Q' = P₁
        · subst Q'; rw [hg_P1, hR1_e'] at heR
          rcases heR with ⟨e₀, ⟨he₀, hne⟩, rfl⟩ | hB
          · exact Or.inl ⟨e₀, ⟨P₁.walk.toSubgraph.edgeSet_subset he₀, hne⟩, rfl⟩
          · exact Or.inr (Or.inl (Or.inl hB))
        · rw [hg_other Q' hQ'L h1] at heR
          rcases heR with ⟨e₀, he₀, rfl⟩
          exact Or.inl ⟨e₀, ⟨Q'.walk.toSubgraph.edgeSet_subset he₀, fun h =>
            Set.disjoint_left.mp (hdisj_L' Q' hQ'L P₁ hP1L h1) he₀ (h ▸ hP1_e)⟩, rfl⟩
    · rintro (⟨e₀, ⟨he₀H, hne⟩, rfl⟩ | ((hB | h2) | h3))
      · obtain ⟨Q', hQ'L, heQ'⟩ := (mem_edgeUnion_iff'' L' e₀).mp (hu'.symm ▸ he₀H)
        by_cases h1 : Q' = P₁
        · subst Q'; exact ⟨g P₁, Or.inr (Or.inr ⟨P₁, hP1L, rfl⟩), by rw [hg_P1, hR1_e']; exact Or.inl ⟨e₀, ⟨heQ', hne⟩, rfl⟩⟩
        · exact ⟨g Q', Or.inr (Or.inr ⟨Q', hQ'L, rfl⟩), by rw [hg_other Q' hQ'L h1]; exact ⟨e₀, heQ', rfl⟩⟩
      · exact ⟨g P₁, Or.inr (Or.inr ⟨P₁, hP1L, rfl⟩), by rw [hg_P1, hR1_e']; exact Or.inr hB⟩
      · exact ⟨Q₂, Or.inl rfl, h2⟩
      · exact ⟨Q₃, Or.inr (Or.inl rfl), h3⟩
  exact ⟨Q₂ :: Q₃ :: L'.map g, ⟨hpd_final, hu_final⟩, by simp⟩

/-- **`C5c` `K₅` Block with Two Adjacent Exits `x', y'` (`bp_C5c_k5_two_exits_adj_lift`):**
Given a `K₅` block `{u, v, w, x, y}` (`deg u = deg v = deg w = 4`, `deg x = deg y = 5`) with
distinct adjacent outside exits `x' ≠ y'` (`G.Adj x x'`, `G.Adj y y'`, `G.Adj x' y'`):
Let `S := ({u, v, w, x, y}ᶜ : Set V)` (`|S| = |V| - 5`), `H := G.induce S`, and
`H' := H.deleteEdges {s(⟨x', hx'S⟩, ⟨y', hy'S⟩)}`. Then:
1. `Fintype.card S = Fintype.card V - 5`.
2. **Version A (on `H`):** Given ANY `IsPathListDecomp H L'` having a path `P' ∈ L'` with endpoint `⟨x', hx'S⟩`,
   `G` decomposes into `L` with **`L.length = L'.length + 2`**!
3. **Version B (on `H' = H - s(x', y')`):** Given ANY `IsPathListDecomp H' L'` having a path `P' ∈ L'` with endpoint `⟨x', hx'S⟩`,
   `G` decomposes into `L` with **`L.length = L'.length + 2`** (absorbing the deleted edge `s(x', y')` into `Q₂`!)! -/
theorem bp_C5c_k5_two_exits_adj_lift {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {u v w x y x' y' : V}
    (huv : G.Adj u v) (hvw : G.Adj v w) (hwu : G.Adj w u)
    (hxu : G.Adj x u) (hxv : G.Adj x v) (hxw : G.Adj x w)
    (hyu : G.Adj y u) (hyv : G.Adj y v) (hyw : G.Adj y w) (hxy : G.Adj x y)
    (hxx' : G.Adj x x') (hyy' : G.Adj y y') (hx'y' : G.Adj x' y')
    (hx'_out : x' ≠ u ∧ x' ≠ v ∧ x' ≠ w ∧ x' ≠ x ∧ x' ≠ y)
    (hy'_out : y' ≠ u ∧ y' ≠ v ∧ y' ≠ w ∧ y' ≠ x ∧ y' ≠ y)
    (hu4 : G.degree u = 4) (hv4 : G.degree v = 4) (hw4 : G.degree w = 4)
    (hx5 : G.degree x = 5) (hy5 : G.degree y = 5) :
    let S : Set V := ({u, v, w, x, y}ᶜ : Set V)
    have hx'S : x' ∈ S := by simp [S, hx'_out]
    have hy'S : y' ∈ S := by simp [S, hy'_out]
    let H : SimpleGraph S := G.induce S
    let H' : SimpleGraph S := H.deleteEdges {s(⟨x', hx'S⟩, ⟨y', hy'S⟩)}
    Fintype.card S = Fintype.card V - 5 ∧
    (∀ L' : List (PathPiece H), IsPathListDecomp H L' →
      (∃ P' ∈ L', (⟨x', hx'S⟩ : S) = P'.fst ∨ (⟨x', hx'S⟩ : S) = P'.snd) →
      ∃ L : List (PathPiece G), IsPathListDecomp G L ∧ L.length = L'.length + 2) ∧
    (∀ L' : List (PathPiece H'), IsPathListDecomp H' L' →
      (∃ P' ∈ L', (⟨x', hx'S⟩ : S) = P'.fst ∨ (⟨x', hx'S⟩ : S) = P'.snd) →
      ∃ L : List (PathPiece G), IsPathListDecomp G L ∧ L.length = L'.length + 2) := by
  classical
  intro S hx'S hy'S H H'
  have hS_card : Fintype.card S = Fintype.card V - 5 := by
    have h1 : Fintype.card S = (Finset.univ \ ({u, v, w, x, y} : Finset V)).card := by
      rw [Fintype.card_subtype]; congr 1; ext q; simp [S]
    rw [h1, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
      Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair hxy.ne]
    · simp [hxw.ne.symm, hyw.ne.symm]
    · simp [hvw.ne, hxv.ne.symm, hyv.ne.symm]
    · simp [huv.ne, hwu.ne.symm, hxu.ne.symm, hyu.ne.symm]
  have hNu : ∀ q, G.Adj u q → q = v ∨ q = w ∨ q = x ∨ q = y := by
    have heq : G.neighborFinset u = {v, w, x, y} := by
      symm; refine Finset.eq_of_subset_of_card_le ?_ ?_
      · intro q hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq
        rw [mem_neighborFinset]; rcases hq with rfl | rfl | rfl | rfl; exact huv; exact hwu.symm; exact hxu.symm; exact hyu.symm
      · rw [card_neighborFinset_eq_degree, hu4, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair hxy.ne]
        · simp [hxw.ne.symm, hyw.ne.symm]
        · simp [hvw.ne, hxv.ne.symm, hyv.ne.symm]
    intro q hq; have hm : q ∈ ({v, w, x, y} : Finset V) := heq ▸ (mem_neighborFinset G u q).mpr hq
    simpa only [Finset.mem_insert, Finset.mem_singleton] using hm
  have hNv : ∀ q, G.Adj v q → q = u ∨ q = w ∨ q = x ∨ q = y := by
    have heq : G.neighborFinset v = {u, w, x, y} := by
      symm; refine Finset.eq_of_subset_of_card_le ?_ ?_
      · intro q hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq
        rw [mem_neighborFinset]; rcases hq with rfl | rfl | rfl | rfl; exact huv.symm; exact hvw; exact hxv.symm; exact hyv.symm
      · rw [card_neighborFinset_eq_degree, hv4, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair hxy.ne]
        · simp [hxw.ne.symm, hyw.ne.symm]
        · simp [hwu.ne.symm, hxu.ne.symm, hyu.ne.symm]
    intro q hq; have hm : q ∈ ({u, w, x, y} : Finset V) := heq ▸ (mem_neighborFinset G v q).mpr hq
    simpa only [Finset.mem_insert, Finset.mem_singleton] using hm
  have hNw : ∀ q, G.Adj w q → q = u ∨ q = v ∨ q = x ∨ q = y := by
    have heq : G.neighborFinset w = {u, v, x, y} := by
      symm; refine Finset.eq_of_subset_of_card_le ?_ ?_
      · intro q hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq
        rw [mem_neighborFinset]; rcases hq with rfl | rfl | rfl | rfl; exact hwu; exact hvw.symm; exact hxw.symm; exact hyw.symm
      · rw [card_neighborFinset_eq_degree, hw4, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair hxy.ne]
        · simp [hxv.ne.symm, hyv.ne.symm]
        · simp [huv.ne, hxu.ne.symm, hyu.ne.symm]
    intro q hq; have hm : q ∈ ({u, v, x, y} : Finset V) := heq ▸ (mem_neighborFinset G w q).mpr hq
    simpa only [Finset.mem_insert, Finset.mem_singleton] using hm
  have hNx : ∀ q, G.Adj x q → q = u ∨ q = v ∨ q = w ∨ q = y ∨ q = x' := by
    have heq : G.neighborFinset x = {u, v, w, y, x'} := by
      symm; refine Finset.eq_of_subset_of_card_le ?_ ?_
      · intro q hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq
        rw [mem_neighborFinset]; rcases hq with rfl | rfl | rfl | rfl | rfl; exact hxu; exact hxv; exact hxw; exact hxy; exact hxx'
      · rw [card_neighborFinset_eq_degree, hx5, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
          Finset.card_insert_of_notMem, Finset.card_pair hx'_out.2.2.2.2.symm]
        · simp [hyw.ne.symm, hx'_out.2.2.1.symm]
        · simp [hvw.ne, hyv.ne.symm, hx'_out.2.1.symm]
        · simp [huv.ne, hwu.ne.symm, hyu.ne.symm, hx'_out.1.symm]
    intro q hq; have hm : q ∈ ({u, v, w, y, x'} : Finset V) := heq ▸ (mem_neighborFinset G x q).mpr hq
    simpa only [Finset.mem_insert, Finset.mem_singleton] using hm
  have hNy : ∀ q, G.Adj y q → q = u ∨ q = v ∨ q = w ∨ q = x ∨ q = y' := by
    have heq : G.neighborFinset y = {u, v, w, x, y'} := by
      symm; refine Finset.eq_of_subset_of_card_le ?_ ?_
      · intro q hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq
        rw [mem_neighborFinset]; rcases hq with rfl | rfl | rfl | rfl | rfl; exact hyu; exact hyv; exact hyw; exact hxy.symm; exact hyy'
      · rw [card_neighborFinset_eq_degree, hy5, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
          Finset.card_insert_of_notMem, Finset.card_pair hy'_out.2.2.2.1.symm]
        · simp [hxw.ne.symm, hy'_out.2.2.1.symm]
        · simp [hvw.ne, hxv.ne.symm, hy'_out.2.1.symm]
        · simp [huv.ne, hwu.ne.symm, hxu.ne.symm, hy'_out.1.symm]
    intro q hq; have hm : q ∈ ({u, v, w, x, y'} : Finset V) := heq ▸ (mem_neighborFinset G y q).mpr hq
    simpa only [Finset.mem_insert, Finset.mem_singleton] using hm
  -- Common `Q₁ = [x', x, v, y]` (avoids `y'`!) and `Q₃ = [x, w, y, u, v]`!
  let Q₁ : PathPiece G := ⟨x', y, Walk.cons hxx'.symm (Walk.cons hxv (Walk.cons hyv.symm Walk.nil)),
    by rw [Walk.isPath_def]; simp [hx'_out.2.2.2.1, hx'_out.2.1, hx'_out.2.2.2.2, hxv.ne, hxy.ne, hyv.ne.symm], hx'_out.2.2.2.2⟩
  let Q₃ : PathPiece G := ⟨x, v, Walk.cons hxw (Walk.cons hyw.symm (Walk.cons hyu (Walk.cons huv Walk.nil))),
    by rw [Walk.isPath_def]; simp [hxw.ne, hxy.ne, hxu.ne, hxv.ne, hyw.ne.symm, hwu.ne, hvw.ne.symm, hyu.ne, hyv.ne, huv.ne], hxv.ne⟩
  -- `Q₂A = [v, w, u, x, y, y']` (Version A) and `Q₂B = [v, w, u, x, y, y', x']` (Version B)!
  let Q₂A : PathPiece G := ⟨v, y', Walk.cons hvw (Walk.cons hwu (Walk.cons hxu.symm (Walk.cons hxy (Walk.cons hyy' Walk.nil)))),
    by rw [Walk.isPath_def]; simp [hvw.ne, huv.ne.symm, hxv.ne.symm, hyv.ne.symm, hy'_out.2.1.symm,
      hwu.ne, hxw.ne.symm, hyw.ne.symm, hy'_out.2.2.1.symm, hxu.ne.symm, hyu.ne.symm, hy'_out.1.symm,
      hxy.ne, hy'_out.2.2.2.1.symm, hy'_out.2.2.2.2.symm], hy'_out.2.1.symm⟩
  let Q₂B : PathPiece G := ⟨v, x', Walk.cons hvw (Walk.cons hwu (Walk.cons hxu.symm (Walk.cons hxy (Walk.cons hyy' (Walk.cons hx'y'.symm Walk.nil))))),
    by rw [Walk.isPath_def]; simp [hvw.ne, huv.ne.symm, hxv.ne.symm, hyv.ne.symm, hy'_out.2.1.symm, hx'_out.2.1.symm,
      hwu.ne, hxw.ne.symm, hyw.ne.symm, hy'_out.2.2.1.symm, hx'_out.2.2.1.symm, hxu.ne.symm, hyu.ne.symm, hy'_out.1.symm, hx'_out.1.symm,
      hxy.ne, hy'_out.2.2.2.1.symm, hx'_out.2.2.2.1.symm, hy'_out.2.2.2.2.symm, hx'_out.2.2.2.2.symm, hx'y'.ne.symm], hx'_out.2.1.symm⟩
  have hQ1_S : ∀ q ∈ Q₁.walk.support, q ∈ S → q = x' := by
    intro q hq hqS
    simp only [Q₁, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · rfl
    · exact absurd (by simp) hqS
    · exact absurd (by simp) hqS
    · exact absurd (by simp) hqS
  have hQ13 : Disjoint Q₁.walk.toSubgraph.edgeSet Q₃.walk.toSubgraph.edgeSet := by
    rw [Set.disjoint_left]; intro e h1 h2
    simp only [Q₁, Q₃, Walk.mem_edges_toSubgraph, Walk.edges_cons, Walk.edges_nil, List.mem_cons, List.not_mem_nil, or_false] at h1 h2
    rcases h1 with rfl | rfl | rfl <;> rcases h2 with h | h | h | h <;>
    rcases Sym2.eq_iff.mp h with ⟨l, r⟩ | ⟨l, r⟩ <;>
    first | exact huv.ne l | exact huv.ne r | exact huv.ne l.symm | exact huv.ne r.symm
          | exact hvw.ne l | exact hvw.ne r | exact hvw.ne l.symm | exact hvw.ne r.symm
          | exact hwu.ne l | exact hwu.ne r | exact hwu.ne l.symm | exact hwu.ne r.symm
          | exact hxu.ne l | exact hxu.ne r | exact hxu.ne l.symm | exact hxu.ne r.symm
          | exact hxv.ne l | exact hxv.ne r | exact hxv.ne l.symm | exact hxv.ne r.symm
          | exact hxw.ne l | exact hxw.ne r | exact hxw.ne l.symm | exact hxw.ne r.symm
          | exact hyu.ne l | exact hyu.ne r | exact hyu.ne l.symm | exact hyu.ne r.symm
          | exact hyv.ne l | exact hyv.ne r | exact hyv.ne l.symm | exact hyv.ne r.symm
          | exact hyw.ne l | exact hyw.ne r | exact hyw.ne l.symm | exact hyw.ne r.symm
          | exact hxy.ne l | exact hxy.ne r | exact hxy.ne l.symm | exact hxy.ne r.symm
          | exact hx'_out.1 l | exact hx'_out.1 r | exact hx'_out.2.1 l | exact hx'_out.2.1 r
          | exact hx'_out.2.2.1 l
  have hQ12B : Disjoint Q₁.walk.toSubgraph.edgeSet Q₂B.walk.toSubgraph.edgeSet := by
    rw [Set.disjoint_left]; intro e h1 h2
    simp only [Q₁, Q₂B, Walk.mem_edges_toSubgraph, Walk.edges_cons, Walk.edges_nil, List.mem_cons, List.not_mem_nil, or_false] at h1 h2
    rcases h1 with rfl | rfl | rfl <;> rcases h2 with h | h | h | h | h | h <;>
    rcases Sym2.eq_iff.mp h with ⟨l, r⟩ | ⟨l, r⟩ <;>
    first | exact huv.ne l | exact huv.ne r | exact huv.ne l.symm | exact huv.ne r.symm
          | exact hvw.ne l | exact hvw.ne r | exact hvw.ne l.symm | exact hvw.ne r.symm
          | exact hwu.ne l | exact hwu.ne r | exact hwu.ne l.symm | exact hwu.ne r.symm
          | exact hxu.ne l | exact hxu.ne r | exact hxu.ne l.symm | exact hxu.ne r.symm
          | exact hxv.ne l | exact hxv.ne r | exact hxv.ne l.symm | exact hxv.ne r.symm
          | exact hxw.ne l | exact hxw.ne r | exact hxw.ne l.symm | exact hxw.ne r.symm
          | exact hyu.ne l | exact hyu.ne r | exact hyu.ne l.symm | exact hyu.ne r.symm
          | exact hyv.ne l | exact hyv.ne r | exact hyv.ne l.symm | exact hyv.ne r.symm
          | exact hyw.ne l | exact hyw.ne r | exact hyw.ne l.symm | exact hyw.ne r.symm
          | exact hxy.ne l | exact hxy.ne r | exact hxy.ne l.symm | exact hxy.ne r.symm
          | exact hx'_out.1 l | exact hx'_out.1 r | exact hx'_out.2.1 l | exact hx'_out.2.1 r
          | exact hx'_out.2.2.1 l | exact hx'_out.2.2.1 r | exact hx'_out.2.2.2.1 l | exact hx'_out.2.2.2.1 r
          | exact hx'_out.2.2.2.2 l | exact hx'_out.2.2.2.2 r
          | exact hy'_out.1 l | exact hy'_out.1 r | exact hy'_out.2.1 l | exact hy'_out.2.1 r
          | exact hy'_out.2.2.1 l | exact hy'_out.2.2.1 r | exact hy'_out.2.2.2.1 l | exact hy'_out.2.2.2.1 r
          | exact hy'_out.2.2.2.2 l | exact hy'_out.2.2.2.2 r
          | exact hx'_out.1 l.symm | exact hx'_out.2.1 l.symm | exact hx'_out.2.2.1 l.symm
          | exact hx'_out.2.2.2.1 l.symm | exact hx'_out.2.2.2.2 l.symm
          | exact hy'_out.1 l.symm | exact hy'_out.2.1 l.symm | exact hy'_out.2.2.1 l.symm
          | exact hy'_out.2.2.2.1 l.symm | exact hy'_out.2.2.2.2 l.symm
          | exact hx'_out.1 r.symm | exact hx'_out.2.1 r.symm | exact hx'_out.2.2.1 r.symm
          | exact hx'_out.2.2.2.1 r.symm | exact hx'_out.2.2.2.2 r.symm
          | exact hy'_out.1 r.symm | exact hy'_out.2.1 r.symm | exact hy'_out.2.2.1 r.symm
          | exact hy'_out.2.2.2.1 r.symm
  have hQ2B3 : Disjoint Q₂B.walk.toSubgraph.edgeSet Q₃.walk.toSubgraph.edgeSet := by
    rw [Set.disjoint_left]; intro e h1 h2
    simp only [Q₂B, Q₃, Walk.mem_edges_toSubgraph, Walk.edges_cons, Walk.edges_nil, List.mem_cons, List.not_mem_nil, or_false] at h1 h2
    rcases h1 with rfl | rfl | rfl | rfl | rfl | rfl <;> rcases h2 with h | h | h | h <;>
    rcases Sym2.eq_iff.mp h with ⟨l, r⟩ | ⟨l, r⟩ <;>
    first | exact huv.ne l | exact huv.ne r | exact huv.ne l.symm | exact huv.ne r.symm
          | exact hvw.ne l | exact hvw.ne r | exact hvw.ne l.symm | exact hvw.ne r.symm
          | exact hwu.ne l | exact hwu.ne r | exact hwu.ne l.symm | exact hwu.ne r.symm
          | exact hxu.ne l | exact hxu.ne r | exact hxu.ne l.symm | exact hxu.ne r.symm
          | exact hxv.ne l | exact hxv.ne r | exact hxv.ne l.symm | exact hxv.ne r.symm
          | exact hxw.ne l | exact hxw.ne r | exact hxw.ne l.symm | exact hxw.ne r.symm
          | exact hyu.ne l | exact hyu.ne r | exact hyu.ne l.symm | exact hyu.ne r.symm
          | exact hyv.ne l | exact hyv.ne r | exact hyv.ne l.symm | exact hyv.ne r.symm
          | exact hyw.ne l | exact hyw.ne r | exact hyw.ne l.symm | exact hyw.ne r.symm
          | exact hxy.ne l | exact hxy.ne r | exact hxy.ne l.symm | exact hxy.ne r.symm
          | exact hx'_out.1 l | exact hx'_out.1 r | exact hx'_out.2.1 l | exact hx'_out.2.1 r
          | exact hx'_out.2.2.1 l | exact hx'_out.2.2.1 r | exact hx'_out.2.2.2.1 l | exact hx'_out.2.2.2.1 r
          | exact hx'_out.2.2.2.2 l | exact hx'_out.2.2.2.2 r
          | exact hy'_out.1 l | exact hy'_out.1 r | exact hy'_out.2.1 l | exact hy'_out.2.1 r
          | exact hy'_out.2.2.1 l | exact hy'_out.2.2.1 r
  have hQ2A_sub_B : Q₂A.walk.toSubgraph.edgeSet ⊆ Q₂B.walk.toSubgraph.edgeSet := by
    intro e he; simp only [Q₂A, Q₂B, Walk.mem_edges_toSubgraph, Walk.edges_cons, Walk.edges_nil,
      List.mem_cons, List.not_mem_nil, or_false] at he ⊢
    rcases he with rfl | rfl | rfl | rfl | rfl <;> simp
  have hQ12A : Disjoint Q₁.walk.toSubgraph.edgeSet Q₂A.walk.toSubgraph.edgeSet :=
    Disjoint.mono_right hQ2A_sub_B hQ12B
  have hQ2A3 : Disjoint Q₂A.walk.toSubgraph.edgeSet Q₃.walk.toSubgraph.edgeSet :=
    Disjoint.mono_left hQ2A_sub_B hQ2B3
  have hblkA_e : edgeUnion [Q₁, Q₂A, Q₃] =
      {s(u, v), s(v, w), s(w, u), s(x, u), s(x, v), s(x, w), s(y, u), s(y, v), s(y, w), s(x, y), s(x, x'), s(y, y')} := by
    ext e; simp only [mem_edgeUnion_iff'', List.mem_cons, List.not_mem_nil, or_false,
      Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨Q, rfl | rfl | rfl, hQ⟩
      · simp only [Q₁, Walk.mem_edges_toSubgraph, Walk.edges_cons, Walk.edges_nil, List.mem_cons, List.not_mem_nil, or_false] at hQ
        rcases hQ with rfl | rfl | rfl <;> simp
      · simp only [Q₂A, Walk.mem_edges_toSubgraph, Walk.edges_cons, Walk.edges_nil, List.mem_cons, List.not_mem_nil, or_false] at hQ
        rcases hQ with rfl | rfl | rfl | rfl | rfl <;> simp
      · simp only [Q₃, Walk.mem_edges_toSubgraph, Walk.edges_cons, Walk.edges_nil, List.mem_cons, List.not_mem_nil, or_false] at hQ
        rcases hQ with rfl | rfl | rfl | rfl <;> simp
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      · exact ⟨Q₃, Or.inr (Or.inr rfl), by simp [Q₃]⟩
      · exact ⟨Q₂A, Or.inr (Or.inl rfl), by simp [Q₂A]⟩
      · exact ⟨Q₂A, Or.inr (Or.inl rfl), by simp [Q₂A]⟩
      · exact ⟨Q₂A, Or.inr (Or.inl rfl), by rw [Sym2.eq_swap]; simp [Q₂A]⟩
      · exact ⟨Q₁, Or.inl rfl, by simp [Q₁]⟩
      · exact ⟨Q₃, Or.inr (Or.inr rfl), by simp [Q₃]⟩
      · exact ⟨Q₃, Or.inr (Or.inr rfl), by simp [Q₃]⟩
      · exact ⟨Q₁, Or.inl rfl, by rw [Sym2.eq_swap]; simp [Q₁]⟩
      · exact ⟨Q₃, Or.inr (Or.inr rfl), by rw [Sym2.eq_swap]; simp [Q₃]⟩
      · exact ⟨Q₂A, Or.inr (Or.inl rfl), by simp [Q₂A]⟩
      · exact ⟨Q₁, Or.inl rfl, by rw [Sym2.eq_swap]; simp [Q₁]⟩
      · exact ⟨Q₂A, Or.inr (Or.inl rfl), by simp [Q₂A]⟩
  have hblkB_e : edgeUnion [Q₁, Q₂B, Q₃] = insert s(x', y') (edgeUnion [Q₁, Q₂A, Q₃]) := by
    ext e; simp only [mem_edgeUnion_iff'', List.mem_cons, List.not_mem_nil, or_false, Set.mem_insert_iff]
    constructor
    · rintro ⟨Q, rfl | rfl | rfl, hQ⟩
      · exact Or.inr ⟨Q₁, Or.inl rfl, hQ⟩
      · simp only [Q₂B, Walk.mem_edges_toSubgraph, Walk.edges_cons, Walk.edges_nil, List.mem_cons, List.not_mem_nil, or_false] at hQ
        rcases hQ with rfl | rfl | rfl | rfl | rfl | rfl
        · exact Or.inr ⟨Q₂A, Or.inr (Or.inl rfl), by simp [Q₂A]⟩
        · exact Or.inr ⟨Q₂A, Or.inr (Or.inl rfl), by simp [Q₂A]⟩
        · exact Or.inr ⟨Q₂A, Or.inr (Or.inl rfl), by simp [Q₂A]⟩
        · exact Or.inr ⟨Q₂A, Or.inr (Or.inl rfl), by simp [Q₂A]⟩
        · exact Or.inr ⟨Q₂A, Or.inr (Or.inl rfl), by simp [Q₂A]⟩
        · exact Or.inl Sym2.eq_swap
      · exact Or.inr ⟨Q₃, Or.inr (Or.inr rfl), hQ⟩
    · rintro (rfl | ⟨Q, rfl | rfl | rfl, hQ⟩)
      · exact ⟨Q₂B, Or.inr (Or.inl rfl), by rw [Sym2.eq_swap]; simp [Q₂B]⟩
      · exact ⟨Q₁, Or.inl rfl, hQ⟩
      · exact ⟨Q₂B, Or.inr (Or.inl rfl), hQ2A_sub_B hQ⟩
      · exact ⟨Q₃, Or.inr (Or.inr rfl), hQ⟩
  have hpartA : Disjoint ((Sym2.map Subtype.val) '' H.edgeSet) (edgeUnion [Q₁, Q₂A, Q₃]) ∧
      ((Sym2.map Subtype.val) '' H.edgeSet) ∪ edgeUnion [Q₁, Q₂A, Q₃] = G.edgeSet := by
    rw [hblkA_e]; constructor
    · rw [Set.disjoint_left]; rintro e ⟨e₀, _, rfl⟩ heB
      induction e₀ using Sym2.ind with | _ a b =>
      simp only [Sym2.map_mk, Set.mem_insert_iff, Set.mem_singleton_iff] at heB
      rcases heB with h | h | h | h | h | h | h | h | h | h | h | h <;>
      rcases Sym2.eq_iff.mp h with ⟨l, r⟩ | ⟨l, r⟩ <;>
      solve | (apply a.2; simp [S, l]) | (apply b.2; simp [S, r])
    · ext e; induction e using Sym2.ind with | _ p q =>
      simp only [Set.mem_union, Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro (⟨e₀, he₀, heq⟩ | h | h | h | h | h | h | h | h | h | h | h | h)
        · induction e₀ using Sym2.ind with | _ a b => rw [← heq]; exact he₀
        · rw [h]; exact huv
        · rw [h]; exact hvw
        · rw [h]; exact hwu
        · rw [h]; exact hxu
        · rw [h]; exact hxv
        · rw [h]; exact hxw
        · rw [h]; exact hyu
        · rw [h]; exact hyv
        · rw [h]; exact hyw
        · rw [h]; exact hxy
        · rw [h]; exact hxx'
        · rw [h]; exact hyy'
      · intro hpq; change G.Adj p q at hpq
        by_cases hp : p ∈ S
        · by_cases hq : q ∈ S
          · exact Or.inl ⟨s(⟨p, hp⟩, ⟨q, hq⟩), hpq, rfl⟩
          · simp only [S, Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_not] at hq
            rcases hq with rfl | rfl | rfl | rfl | rfl
            · rcases hNu p hpq.symm with rfl | rfl | rfl | rfl <;> exact absurd (by simp) hp
            · rcases hNv p hpq.symm with rfl | rfl | rfl | rfl <;> exact absurd (by simp) hp
            · rcases hNw p hpq.symm with rfl | rfl | rfl | rfl <;> exact absurd (by simp) hp
            · rcases hNx p hpq.symm with rfl | rfl | rfl | rfl | rfl
              · exact absurd (by simp) hp
              · exact absurd (by simp) hp
              · exact absurd (by simp) hp
              · exact absurd (by simp) hp
              · right; rw [Sym2.eq_swap]; simp
            · rcases hNy p hpq.symm with rfl | rfl | rfl | rfl | rfl
              · exact absurd (by simp) hp
              · exact absurd (by simp) hp
              · exact absurd (by simp) hp
              · exact absurd (by simp) hp
              · right; rw [Sym2.eq_swap]; simp
        · simp only [S, Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_not] at hp
          rcases hp with rfl | rfl | rfl | rfl | rfl
          · rcases hNu q hpq with rfl | rfl | rfl | rfl <;> (right; simp)
          · rcases hNv q hpq with rfl | rfl | rfl | rfl <;> (right; simp)
          · rcases hNw q hpq with rfl | rfl | rfl | rfl <;> (right; simp)
          · rcases hNx q hpq with rfl | rfl | rfl | rfl | rfl <;> (right; simp)
          · rcases hNy q hpq with rfl | rfl | rfl | rfl | rfl <;> (right; simp)
  have hpartB : Disjoint ((Sym2.map Subtype.val) '' H'.edgeSet) (edgeUnion [Q₁, Q₂B, Q₃]) ∧
      ((Sym2.map Subtype.val) '' H'.edgeSet) ∪ edgeUnion [Q₁, Q₂B, Q₃] = G.edgeSet := by
    have hH'_e : H'.edgeSet = H.edgeSet \ {s(⟨x', hx'S⟩, ⟨y', hy'S⟩)} := by simp [H', SimpleGraph.edgeSet_deleteEdges]
    have hmap_inj : Function.Injective (Sym2.map (Subtype.val : S → V)) := Sym2.map.injective Subtype.val_injective
    have hH'_img : (Sym2.map Subtype.val) '' H'.edgeSet = ((Sym2.map Subtype.val) '' H.edgeSet) \ {s(x', y')} := by
      rw [hH'_e, Set.image_sdiff hmap_inj, Set.image_singleton, Sym2.map_mk]
    rw [hH'_img, hblkB_e]
    constructor
    · rw [Set.disjoint_insert_right]
      exact ⟨fun h => h.2 rfl, Disjoint.mono_left Set.sdiff_subset hpartA.1⟩
    · have hmem : s(x', y') ∈ (Sym2.map Subtype.val) '' H.edgeSet :=
        ⟨s(⟨x', hx'S⟩, ⟨y', hy'S⟩), hx'y', rfl⟩
      rw [← hpartA.2]
      ext e; simp only [Set.mem_union, Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro (⟨h1, _⟩ | rfl | h2); exact Or.inl h1; exact Or.inl hmem; exact Or.inr h2
      · rintro (h1 | h2)
        · by_cases heq : e = s(x', y')
          · exact Or.inr (Or.inl heq)
          · exact Or.inl ⟨h1, heq⟩
        · exact Or.inr (Or.inr h2)
  refine ⟨hS_card, ?_, ?_⟩
  · intro L' hL' ⟨P', hP'L, hx'end⟩
    exact block_glue_at_endpoint (fun h => h) Q₁ Q₂A Q₃ rfl hQ1_S hQ12A hQ13 hQ2A3
      hpartA.1 hpartA.2 L' hL' P' hP'L hx'end
  · intro L' hL' ⟨P', hP'L, hx'end⟩
    exact block_glue_at_endpoint (fun h => (SimpleGraph.deleteEdges_adj.mp h).1) Q₁ Q₂B Q₃ rfl hQ1_S hQ12B hQ13 hQ2B3
      hpartB.1 hpartB.2 L' hL' P' hP'L hx'end

end Erdos583.C2BPExceptionsAndC5
