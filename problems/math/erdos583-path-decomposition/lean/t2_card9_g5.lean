import T2Card8HalfClean

/-!
# Extended H2/Small-Block Reduction (Module 2): `T2Card9G5` — General `n = 9` Infrastructure & Unconditional `|V_E(B)| = 5` `PTree`

Exports (all strictly `[propext, Classical.choice, Quot.sound]`, zero `sorry`):
1. `halfCleanAt_of_odd_g5_proper`: For EVERY connected odd-order graph `B` (ALL `n`, ALL `Δ`!) with
   `|V_E(B)| = 5` and EVERY proper subset `B₀ ⊂ V_E(B)`, `B` satisfies `HalfCleanAt B B₀` (via
   1-vertex pendant augmentation `pendantGraph B z` reducing to `|V_E(B')| = 4` in `T2Card8HalfClean`).
2. `pTree_at_of_odd_g5_proper_or_slack`: Kills ALL `y ∈ V_E(B)`, ALL `B₀ ≠ V_E(B)`, and ALL slack
   targets on EVERY 2-connected odd-order `|V_E(B)| = 5` graph (ALL `n`, ALL `Δ`!).
3. General reusable `n = 9` `del-y` infrastructure for `T2Card9G5`, `T2Card9G7`, and `T2Card9AllEven`:
   - `min_deg_ge_two_of_twoConnected`
   - `halfClean_induce_erase_of_twoConnected_card9`
   - `del_y_phi_eq_gen` (general `Fintype.card W - 1` `Φ`-identity)
   - `exists_two_avoiding_in_matching` (for `2`-cont)
4. `pTree_of_card_nine_g5`: **UNCONDITIONAL `PTree B`** for EVERY 2-connected 9-vertex graph `B`
   with `|V_E(B)| = 5` (ALL `Δ`)!
-/

namespace Erdos583.T2Card9G5

open SimpleGraph
open Erdos583.C5BlockReduction
open Erdos583.C5CleanPair
open Erdos583.C5ForestCleanPair
open Erdos583.C5HalfCleanCore
open Erdos583.C5TriFreeCactusPTree
open Erdos583.C3HalfCleanMasterSkeleton
open Erdos583.C3H2BookProofs7And8
open Erdos583.C4FullPTreeCard7
open Erdos583.T2Card7PTree
open Erdos583.T2Card8HalfClean

/- ## 1. All-`n`, All-`Δ` Pendant Reduction for `|V_E(B)| = 5` -/

/-- 1-vertex pendant augmentation of `B` at `z`: adds `none` adjacent solely to `some z`. -/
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

/-- **Peel-Pendant Clean Projection (`clean_project_pendant_even`):**
Given a clean decomposition `L'` of `pendantGraph B z` where `Even (B.degree z)`, peeling
the pendant edge `s(none, some z)` produces a **clean** decomposition `L` of `B` with
`endCount L v = endCount L' (some v)` for EVERY `v ≠ z`! -/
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

/-- **ALL-`n`, ALL-`Δ` Proper-Subset `HalfCleanAt` for `|V_E(B)| = 5` (`halfCleanAt_of_odd_g5_proper`):**
For EVERY connected odd-order graph `B` with `|V_E(B)| = 5`, EVERY `B₀ ⊆ V_E(B)`, and ANY
`z ∈ V_E(B) \ B₀`, `B` admits a clean decomposition `L` with `2 * |B₀ ∩ S(L)| ≤ |B₀|`! -/
theorem halfCleanAt_of_odd_g5_proper {W : Type*} [Fintype W] [DecidableEq W]
    (B : SimpleGraph W) [DecidableRel B.Adj]
    (hodd : Odd (Fintype.card W)) (hconn : B.Connected)
    (hg5 : (C1OrderedEvenMatching.evenVerts B).card = 5)
    {B₀ : Finset W} (hB₀_sub : B₀ ⊆ C1OrderedEvenMatching.evenVerts B)
    {z : W} (hzE : z ∈ C1OrderedEvenMatching.evenVerts B) (hz_not : z ∉ B₀) :
    ∃ L : List (PathPiece B),
      IsCleanDecomp B L ∧ 2 * (B₀ ∩ evenSupport B L).card ≤ B₀.card := by
  classical
  let B' := pendantGraph B z
  have hz_ev : Even (B.degree z) := (Finset.mem_filter.mp hzE).2
  have heven' : Even (Fintype.card (Option W)) := by
    rw [Fintype.card_option]; rcases hodd with ⟨k, hk⟩; exact ⟨k + 1, by omega⟩
  have hconn' : B'.Connected := pendantGraph_connected hconn z
  have hVE' : evenVerts B' = ((C1OrderedEvenMatching.evenVerts B).erase z).image Option.some := by
    ext u
    simp only [evenVerts, C1OrderedEvenMatching.evenVerts, Finset.mem_filter, Finset.mem_univ,
      true_and, Finset.mem_image, Finset.mem_erase]
    cases u with
    | none =>
      have h1 : B'.degree none = 1 := pendantGraph_degree_none B z
      simp [h1]
    | some v =>
      by_cases hvz : v = z
      · subst v
        have hodd_z : ¬ Even (B'.degree (some z)) := by
          rw [pendantGraph_degree_some_z B z]; rcases hz_ev with ⟨k, hk⟩; intro ⟨m, hm⟩; omega
        simp [hodd_z]
      · rw [pendantGraph_degree_some_ne B hvz]
        simp [hvz]
  have hcard_VE' : (evenVerts B').card ≤ 4 := by
    rw [hVE', Finset.card_image_of_injective _ (Option.some_injective W),
      Finset.card_erase_of_mem hzE, hg5]
  have hHC' : HalfClean B' := halfClean_of_connected_even_g_le_four B' hconn' heven' hcard_VE'
  let B₀' : Finset (Option W) := B₀.image Option.some
  have hB₀'_ev : ∀ u ∈ B₀', Even (B'.degree u) := by
    intro u hu
    rcases Finset.mem_image.mp hu with ⟨v, hvB, rfl⟩
    have hvz : v ≠ z := fun h => hz_not (h ▸ hvB)
    rw [pendantGraph_degree_some_ne B hvz]
    exact (Finset.mem_filter.mp (hB₀_sub hvB)).2
  obtain ⟨L', hclean', hhalf'⟩ := hHC' B₀' hB₀'_ev
  obtain ⟨L, hclean, hec_ne⟩ := clean_project_pendant_even B hz_ev L' hclean'
  have hcard_inter : (B₀ ∩ evenSupport B L).card = (B₀' ∩ evenSupport B' L').card := by
    refine Finset.card_bij (fun v _ => some v) ?_ (fun _ _ _ _ h => Option.some.inj h) ?_
    · intro v hv
      rcases Finset.mem_inter.mp hv with ⟨hvB, hvS⟩
      have hvz : v ≠ z := fun h => hz_not (h ▸ hvB)
      rcases mem_evenSupport.mp hvS with ⟨hv_ev, hv2⟩
      refine Finset.mem_inter.mpr ⟨Finset.mem_image_of_mem _ hvB, mem_evenSupport.mpr ⟨?_, ?_⟩⟩
      · rw [pendantGraph_degree_some_ne B hvz]; exact hv_ev
      · rw [← hec_ne v hvz]; exact hv2
    · intro u hu
      rcases Finset.mem_inter.mp hu with ⟨huB', huS'⟩
      rcases Finset.mem_image.mp huB' with ⟨v, hvB, rfl⟩
      have hvz : v ≠ z := fun h => hz_not (h ▸ hvB)
      rcases mem_evenSupport.mp huS' with ⟨hv_ev', hv2'⟩
      refine ⟨v, Finset.mem_inter.mpr ⟨hvB, mem_evenSupport.mpr ⟨?_, ?_⟩⟩, rfl⟩
      · rwa [pendantGraph_degree_some_ne B hvz] at hv_ev'
      · rw [hec_ne v hvz]; exact hv2'
  have hcard_B₀' : B₀'.card = B₀.card := Finset.card_image_of_injective B₀ (Option.some_injective W)
  exact ⟨L, hclean, by omega⟩

/-- Every vertex of a 2-connected finite graph has degree `≥ 2`. -/
theorem min_deg_ge_two_of_twoConnected {W : Type*} [Fintype W] [DecidableEq W]
    {B : SimpleGraph W} [DecidableRel B.Adj] (h2c : IsTwoConnected B) (v : W) :
    2 ≤ B.degree v := by
  by_contra hlt
  have hle1 : (B.neighborFinset v).card ≤ 1 := by
    rw [B.card_neighborFinset_eq_degree]; omega
  have hge3 : 3 ≤ Fintype.card W := h2c.1
  have hex_w : ∃ w : W, w ≠ v ∧ ∀ u : W, B.Adj v u → u = w := by
    by_cases hne : (B.neighborFinset v).Nonempty
    · obtain ⟨w, hw⟩ := Finset.card_eq_one.mp (le_antisymm hle1 (Finset.card_pos.mpr hne))
      have hwv : w ≠ v := ((mem_neighborFinset B v w).mp (hw ▸ Finset.mem_singleton_self w)).ne.symm
      refine ⟨w, hwv, fun u hu => ?_⟩
      have := (mem_neighborFinset B v u).mpr hu; rw [hw, Finset.mem_singleton] at this; exact this
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      have hpos : 0 < (Finset.univ.erase v).card := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ]; omega
      obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos
      refine ⟨w, (Finset.mem_erase.mp hw).1, fun u hu => ?_⟩
      have := (mem_neighborFinset B v u).mpr hu; rw [hne] at this; exact absurd this (Finset.notMem_empty u)
  rcases hex_w with ⟨w, hwv, huniq⟩
  have hz_ex : ∃ z : W, z ≠ v ∧ z ≠ w := by
    have hcard_er : ((Finset.univ.erase v).erase w).card = Fintype.card W - 2 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hwv, Finset.mem_univ w⟩),
        Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ]; omega
    obtain ⟨z, hz⟩ := Finset.card_pos.mp (by omega : 0 < ((Finset.univ.erase v).erase w).card)
    exact ⟨z, (Finset.mem_erase.mp (Finset.mem_of_mem_erase hz)).1, (Finset.mem_erase.mp hz).1⟩
  rcases hz_ex with ⟨z, hzv, hzw⟩
  obtain ⟨p⟩ := (h2c.2.2 w) ⟨v, hwv.symm⟩ ⟨z, hzw⟩
  cases p with
  | nil => exact hzv rfl
  | @cons _ u _ hadj _ => exact u.2 (huniq u.1 hadj)

/-- **ALL-`n`, ALL-`Δ` Proper/Slack `PTree` Theorem for `|V_E(B)| = 5` (`pTree_at_of_odd_g5_proper_or_slack`):**
For EVERY 2-connected odd-order graph `B` with `|V_E(B)| = 5`, EVERY root `y`, and EVERY target `t`,
if EITHER `B₀ ≠ V_E(B)` (which automatically covers ALL `Even (B.degree y)`!) OR there exists a
slack vertex `v₀ ≠ y`, then `PTree` holds at `(y, t)`! -/
theorem pTree_at_of_odd_g5_proper_or_slack {W : Type*} [Fintype W] [DecidableEq W]
    (B : SimpleGraph W) [DecidableRel B.Adj]
    (hodd : Odd (Fintype.card W)) (h2c : IsTwoConnected B)
    (hg5 : (C1OrderedEvenMatching.evenVerts B).card = 5)
    (y : W) (t : W → ℕ) (ht : ∀ v : W, v ≠ y → t v ≤ 2)
    (hcase :
      ((Finset.univ.erase y).filter (fun v => Even (B.degree v) ∧ t v = 0) ≠
          C1OrderedEvenMatching.evenVerts B) ∨
      (∃ v₀ ∈ Finset.univ.erase y,
        (Even (B.degree v₀) ∧ t v₀ = 2) ∨ (Odd (B.degree v₀) ∧ t v₀ = 1))) :
    ∃ L : List (PathPiece B),
      IsPathListDecomp B L ∧
      (∑ v ∈ Finset.univ.erase y, Nat.dist (endCount L v) (t v)) + 1 ≤ Fintype.card W ∧
      endCount L y + ∑ v ∈ Finset.univ.erase y, Nat.dist (endCount L v) (t v) ≤ Fintype.card W + 1 := by
  classical
  let B₀ := (Finset.univ.erase y).filter (fun v => Even (B.degree v) ∧ t v = 0)
  have hB₀_sub : B₀ ⊆ C1OrderedEvenMatching.evenVerts B := fun v hv =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ v, (Finset.mem_filter.mp hv).2.1⟩
  have hpos_ev : ∀ v : W, Even (B.degree v) → ∃ u : W, B.Adj v u := fun v _ => by
    have hge2 : 2 ≤ B.degree v := min_deg_ge_two_of_twoConnected h2c v
    rw [← B.card_neighborFinset_eq_degree] at hge2
    obtain ⟨u, hu⟩ := Finset.card_pos.mp (by omega : 0 < (B.neighborFinset v).card)
    exact ⟨u, (mem_neighborFinset B v u).mp hu⟩
  have hcard_er : (Finset.univ.erase y).card + 1 = Fintype.card W := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ y), Finset.card_univ]
    have := h2c.1; omega
  rcases hcase with hne | ⟨v₀, hv₀, hslack⟩
  · have hlt : B₀.card < (C1OrderedEvenMatching.evenVerts B).card :=
      Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hB₀_sub, hne⟩)
    have hsdiff_pos : 0 < (C1OrderedEvenMatching.evenVerts B \ B₀).card := by
      rw [Finset.card_sdiff_of_subset hB₀_sub]; omega
    obtain ⟨z, hz⟩ := Finset.card_pos.mp hsdiff_pos
    rcases Finset.mem_sdiff.mp hz with ⟨hzE, hz_not⟩
    obtain ⟨L₀, hclean, hhalf⟩ := halfCleanAt_of_odd_g5_proper B hodd h2c.2.1 hg5 hB₀_sub hzE hz_not
    obtain ⟨L, hdec, hec_y, hbound⟩ := clean_split_bound_pub hpos_ev hclean y t ht
    change (∑ v ∈ Finset.univ.erase y, Nat.dist (endCount L v) (t v)) + B₀.card ≤
      (Finset.univ.erase y).card + 2 * (B₀ ∩ evenSupport B L₀).card at hbound
    have hec_y_le2 : endCount L₀ y ≤ 2 := by
      rcases Nat.even_or_odd (B.degree y) with hev | hodd_y
      · rcases hclean.2.2 y hev with h0 | h2 <;> omega
      · rw [hclean.2.1 y hodd_y]; omega
    exact ⟨L, hdec, by omega, by omega⟩
  · by_cases hne : B₀ ≠ C1OrderedEvenMatching.evenVerts B
    · have hlt : B₀.card < (C1OrderedEvenMatching.evenVerts B).card :=
        Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hB₀_sub, hne⟩)
      have hsdiff_pos : 0 < (C1OrderedEvenMatching.evenVerts B \ B₀).card := by
        rw [Finset.card_sdiff_of_subset hB₀_sub]; omega
      obtain ⟨z, hz⟩ := Finset.card_pos.mp hsdiff_pos
      rcases Finset.mem_sdiff.mp hz with ⟨hzE, hz_not⟩
      obtain ⟨L₀, hclean, hhalf⟩ := halfCleanAt_of_odd_g5_proper B hodd h2c.2.1 hg5 hB₀_sub hzE hz_not
      obtain ⟨L, hdec, hec_y, hbound⟩ := clean_split_bound_pub hpos_ev hclean y t ht
      change (∑ v ∈ Finset.univ.erase y, Nat.dist (endCount L v) (t v)) + B₀.card ≤
        (Finset.univ.erase y).card + 2 * (B₀ ∩ evenSupport B L₀).card at hbound
      have hec_y_le2 : endCount L₀ y ≤ 2 := by
        rcases Nat.even_or_odd (B.degree y) with hev | hodd_y
        · rcases hclean.2.2 y hev with h0 | h2 <;> omega
        · rw [hclean.2.1 y hodd_y]; omega
      exact ⟨L, hdec, by omega, by omega⟩
    · push Not at hne
      have hB5 : B₀.card = 5 := hne ▸ hg5
      obtain ⟨z, hzB0⟩ := Finset.card_pos.mp (by omega : 0 < B₀.card)
      obtain ⟨L₀, hclean, hhalf_er⟩ :=
        halfCleanAt_of_odd_g5_proper B hodd h2c.2.1 hg5
          ((Finset.erase_subset z B₀).trans hB₀_sub) (hB₀_sub hzB0) (Finset.notMem_erase z B₀)
      have hsub : B₀ ∩ evenSupport B L₀ ⊆ insert z (B₀.erase z ∩ evenSupport B L₀) := by
        intro w hw; rcases Finset.mem_inter.mp hw with ⟨hwB, hwS⟩
        by_cases hwz : w = z
        · exact Finset.mem_insert.mpr (Or.inl hwz)
        · exact Finset.mem_insert_of_mem (Finset.mem_inter.mpr ⟨Finset.mem_erase.mpr ⟨hwz, hwB⟩, hwS⟩)
      have hle : (B₀ ∩ evenSupport B L₀).card ≤ (B₀.erase z ∩ evenSupport B L₀).card + 1 :=
        (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
      have her : (B₀.erase z).card + 1 = B₀.card := Finset.card_erase_add_one hzB0
      obtain ⟨L, hdec, hec_y, hbound⟩ := clean_split_bound_with_slack hpos_ev hclean y t ht v₀ hv₀ hslack
      change (∑ v ∈ Finset.univ.erase y, Nat.dist (endCount L v) (t v)) + B₀.card + 1 ≤
        (Finset.univ.erase y).card + 2 * (B₀ ∩ evenSupport B L₀).card at hbound
      have hec_y_le2 : endCount L₀ y ≤ 2 := by
        rcases Nat.even_or_odd (B.degree y) with hev | hodd_y
        · rcases hclean.2.2 y hev with h0 | h2 <;> omega
        · rw [hclean.2.1 y hodd_y]; omega
      exact ⟨L, hdec, by omega, by omega⟩

/- ## 2. General Reusable `n = 9` `del-y` Infrastructure -/

/-- For any 2-connected `9`-vertex graph `B` and any vertex `v`, `B.induce {z | z ≠ v}` is a
connected `8`-vertex graph, hence unconditionally satisfies `HalfClean` by `T2Card8HalfClean`! -/
theorem halfClean_induce_erase_of_twoConnected_card9
    {W : Type*} [Fintype W] [DecidableEq W]
    {B : SimpleGraph W} [DecidableRel B.Adj]
    (h2c : IsTwoConnected B) (hcard : Fintype.card W = 9) (v : W)
    [DecidableRel (B.induce {z : W | z ≠ v}).Adj] :
    HalfClean (B.induce {z : W | z ≠ v}) := by
  have hcard8 : Fintype.card {z : W | z ≠ v} = 8 := by
    have h1 : Fintype.card {z : W // z = v} = 1 := Fintype.card_unique
    change Fintype.card {z : W // z ≠ v} = 8
    rw [Fintype.card_subtype_compl, h1, hcard]
  exact halfClean_of_connected_card_eight (B.induce {z : W | z ≠ v}) hcard8 (h2c.2.2 v)

/-- **General `del-y` `Φ`-Identity (ALL `n`!):**
When there are no slack vertices (`Even deg → t ∈ {0, 1}`, `Odd deg → t ∈ {0, 2}`), lifting a
clean decomposition `L_H` of `H = deleteVertexEdges B y` by extending `R_ext ∪ Q_hit` satisfies:
`Φ + 2 * R_ext.card + B₀'.card = (Fintype.card W - 1) + R.card + 2 * B_hit.card`! -/
theorem del_y_phi_eq_gen {W : Type*} [Fintype W] [DecidableEq W]
    {B : SimpleGraph W} [DecidableRel B.Adj]
    (y : W) (t : W → ℕ)
    (ht_ev : ∀ v : W, v ≠ y → Even (B.degree v) → t v = 0 ∨ t v = 1)
    (ht_odd : ∀ v : W, v ≠ y → Odd (B.degree v) → t v = 0 ∨ t v = 2)
    {L_H : List (PathPiece (deleteVertexEdges B y))}
    (hclean_H : IsCleanDecomp (deleteVertexEdges B y) L_H)
    {R_ext : Finset W}
    (hR_ext_sub : R_ext ⊆ (B.neighborFinset y).filter (fun v => Even (B.degree v) ∧ t v = 0))
    {L : List (PathPiece B)}
    (hec_nbr : ∀ w ∈ B.neighborFinset y,
      endCount L w =
        if w ∈ R_ext ∪ ((B.neighborFinset y).filter (fun v => Odd (B.degree v) ∧ t v = 0) ∩
            evenSupport (deleteVertexEdges B y) L_H)
        then endCount L_H w - 1 else endCount L_H w + 1)
    (hec_out : ∀ w : W, w ≠ y → w ∉ B.neighborFinset y → endCount L w = endCount L_H w) :
    let H := deleteVertexEdges B y
    let N := B.neighborFinset y
    let M := (Finset.univ.erase y) \ N
    let R := N.filter (fun v => Even (B.degree v) ∧ t v = 0)
    let B₀' := M.filter (fun v => Even (B.degree v) ∧ t v = 0)
    let B_hit := B₀' ∩ evenSupport H L_H
    (∑ v ∈ Finset.univ.erase y, Nat.dist (endCount L v) (t v)) + 2 * R_ext.card + B₀'.card =
      (Fintype.card W - 1) + R.card + 2 * B_hit.card := by
  classical
  dsimp only
  let H := deleteVertexEdges B y
  let N := B.neighborFinset y
  let M := (Finset.univ.erase y) \ N
  let R := N.filter (fun v => Even (B.degree v) ∧ t v = 0)
  let Q₀ := N.filter (fun v => Odd (B.degree v) ∧ t v = 0)
  let Q_hit := Q₀ ∩ evenSupport H L_H
  let B₀' := M.filter (fun v => Even (B.degree v) ∧ t v = 0)
  let B_hit := B₀' ∩ evenSupport H L_H
  have hpt : ∀ v ∈ Finset.univ.erase y,
      Nat.dist (endCount L v) (t v) + (if v ∈ R_ext then 2 else 0) + (if v ∈ B₀' then 1 else 0) =
        1 + (if v ∈ R then 1 else 0) + (if v ∈ B_hit then 2 else 0) := by
    intro v hv
    have hvy : v ≠ y := (Finset.mem_erase.mp hv).1
    by_cases hvN : v ∈ N
    · have hv_notM : v ∉ M := fun h => (Finset.mem_sdiff.mp h).2 hvN
      have hv_notB0' : v ∉ B₀' := fun h => hv_notM (Finset.mem_filter.mp h).1
      have hv_notBhit : v ∉ B_hit := fun h => hv_notB0' (Finset.mem_inter.mp h).1
      rw [if_neg hv_notB0', if_neg hv_notBhit]
      have hyadj : B.Adj y v := (mem_neighborFinset B y v).mp hvN
      have hdegH : H.degree v + 1 = B.degree v := deleteVertexEdges_degree_adj B hyadj
      have hposB : 0 < B.degree v := by
        rw [← B.card_neighborFinset_eq_degree]
        exact Finset.card_pos.mpr ⟨y, (mem_neighborFinset B v y).mpr hyadj.symm⟩
      rw [hec_nbr v hvN]
      by_cases hevB : Even (B.degree v)
      · have hoddH : Odd (H.degree v) := by rcases hevB with ⟨m, hm⟩; exact ⟨m - 1, by omega⟩
        have hecH1 : endCount L_H v = 1 := hclean_H.2.1 v hoddH
        have hv_notQhit : v ∉ Q_hit := fun h =>
          Nat.not_even_iff_odd.mpr (Finset.mem_filter.mp (Finset.mem_inter.mp h).1).2.1 hevB
        rcases ht_ev v hvy hevB with ht0 | ht1
        · have hvR : v ∈ R := Finset.mem_filter.mpr ⟨hvN, hevB, ht0⟩
          rw [if_pos hvR, ht0, hecH1]
          by_cases hvRe : v ∈ R_ext
          · rw [if_pos (Finset.mem_union_left _ hvRe), if_pos hvRe]; simp [Nat.dist]
          · have hv_notU : v ∉ R_ext ∪ Q_hit := Finset.notMem_union.mpr ⟨hvRe, hv_notQhit⟩
            rw [if_neg hv_notU, if_neg hvRe]; simp [Nat.dist]
        · have hv_notR : v ∉ R := fun h => by have := (Finset.mem_filter.mp h).2.2; omega
          have hv_notRe : v ∉ R_ext := fun h => hv_notR (hR_ext_sub h)
          have hv_notU : v ∉ R_ext ∪ Q_hit := Finset.notMem_union.mpr ⟨hv_notRe, hv_notQhit⟩
          rw [if_neg hv_notR, if_neg hv_notRe, if_neg hv_notU, ht1, hecH1]; simp [Nat.dist]
      · have hoddB : Odd (B.degree v) := Nat.not_even_iff_odd.mp hevB
        have hevH : Even (H.degree v) := by rcases hoddB with ⟨m, hm⟩; exact ⟨m, by omega⟩
        have hv_notR : v ∉ R := fun h => hevB (Finset.mem_filter.mp h).2.1
        have hv_notRe : v ∉ R_ext := fun h => hv_notR (hR_ext_sub h)
        rw [if_neg hv_notR, if_neg hv_notRe]
        rcases ht_odd v hvy hoddB with ht0 | ht2
        · have hvQ0 : v ∈ Q₀ := Finset.mem_filter.mpr ⟨hvN, hoddB, ht0⟩
          rw [ht0]
          by_cases hvQh : v ∈ Q_hit
          · have hecH2 : endCount L_H v = 2 := (mem_evenSupport.mp (Finset.mem_inter.mp hvQh).2).2
            rw [if_pos (Finset.mem_union_right _ hvQh), hecH2]; simp [Nat.dist]
          · have hv_notU : v ∉ R_ext ∪ Q_hit := Finset.notMem_union.mpr ⟨hv_notRe, hvQh⟩
            rcases hclean_H.2.2 v hevH with h0 | h2
            · rw [if_neg hv_notU, h0]; simp [Nat.dist]
            · exact absurd (Finset.mem_inter.mpr ⟨hvQ0, mem_evenSupport.mpr ⟨hevH, h2⟩⟩) hvQh
        · have hv_notQ0 : v ∉ Q₀ := fun h => by have := (Finset.mem_filter.mp h).2.2; omega
          have hv_notQh : v ∉ Q_hit := fun h => hv_notQ0 (Finset.mem_inter.mp h).1
          have hv_notU : v ∉ R_ext ∪ Q_hit := Finset.notMem_union.mpr ⟨hv_notRe, hv_notQh⟩
          rw [if_neg hv_notU, ht2]
          rcases hclean_H.2.2 v hevH with h0 | h2
          · rw [h0]; simp [Nat.dist]
          · rw [h2]; simp [Nat.dist]
    · have hvM : v ∈ M := Finset.mem_sdiff.mpr ⟨hv, hvN⟩
      have hv_notR : v ∉ R := fun h => hvN (Finset.mem_filter.mp h).1
      have hv_notRe : v ∉ R_ext := fun h => hv_notR (hR_ext_sub h)
      rw [if_neg hv_notR, if_neg hv_notRe, hec_out v hvy hvN]
      have hdegH : H.degree v = B.degree v :=
        deleteVertexEdges_degree_not_adj B hvy (fun h => hvN ((mem_neighborFinset B y v).mpr h))
      by_cases hevB : Even (B.degree v)
      · have hevH : Even (H.degree v) := hdegH.symm ▸ hevB
        rcases ht_ev v hvy hevB with ht0 | ht1
        · have hvB0' : v ∈ B₀' := Finset.mem_filter.mpr ⟨hvM, hevB, ht0⟩
          rw [if_pos hvB0', ht0]
          by_cases hvBh : v ∈ B_hit
          · have hecH2 : endCount L_H v = 2 := (mem_evenSupport.mp (Finset.mem_inter.mp hvBh).2).2
            rw [if_pos hvBh, hecH2]; simp [Nat.dist]
          · rcases hclean_H.2.2 v hevH with h0 | h2
            · rw [if_neg hvBh, h0]; simp [Nat.dist]
            · exact absurd (Finset.mem_inter.mpr ⟨hvB0', mem_evenSupport.mpr ⟨hevH, h2⟩⟩) hvBh
        · have hv_notB0' : v ∉ B₀' := fun h => by have := (Finset.mem_filter.mp h).2.2; omega
          have hv_notBh : v ∉ B_hit := fun h => hv_notB0' (Finset.mem_inter.mp h).1
          rw [if_neg hv_notB0', if_neg hv_notBh, ht1]
          rcases hclean_H.2.2 v hevH with h0 | h2
          · rw [h0]; simp [Nat.dist]
          · rw [h2]; simp [Nat.dist]
      · have hoddB : Odd (B.degree v) := Nat.not_even_iff_odd.mp hevB
        have hoddH : Odd (H.degree v) := hdegH.symm ▸ hoddB
        have hv_notB0' : v ∉ B₀' := fun h => hevB (Finset.mem_filter.mp h).2.1
        have hv_notBh : v ∉ B_hit := fun h => hv_notB0' (Finset.mem_inter.mp h).1
        rw [if_neg hv_notB0', if_neg hv_notBh, hclean_H.2.1 v hoddH]
        rcases ht_odd v hvy hoddB with ht0 | ht2
        · rw [ht0]; simp [Nat.dist]
        · rw [ht2]; simp [Nat.dist]
  have hsum := Finset.sum_congr rfl hpt
  simp only [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one] at hsum
  have hcard_er : (Finset.univ.erase y).card = Fintype.card W - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ y), Finset.card_univ]
  have hN_sub : N ⊆ Finset.univ.erase y := fun v hv =>
    Finset.mem_erase.mpr ⟨((mem_neighborFinset B y v).mp hv).ne.symm, Finset.mem_univ v⟩
  have hR_sub : R ⊆ Finset.univ.erase y := (Finset.filter_subset _ _).trans hN_sub
  have hRe_sub : R_ext ⊆ Finset.univ.erase y := hR_ext_sub.trans hR_sub
  have hB0'_sub : B₀' ⊆ Finset.univ.erase y := (Finset.filter_subset _ _).trans Finset.sdiff_subset
  have hBhit_sub : B_hit ⊆ Finset.univ.erase y := Finset.inter_subset_left.trans hB0'_sub
  have hsum_ind : ∀ (S : Finset W) (c : ℕ), S ⊆ Finset.univ.erase y →
      ∑ v ∈ Finset.univ.erase y, (if v ∈ S then c else 0) = c * S.card := by
    intro S c hS
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hS,
      Finset.sum_const, smul_eq_mul, mul_comm]
  rw [hsum_ind R_ext 2 hRe_sub, hsum_ind B₀' 1 hB0'_sub, hsum_ind R 1 hR_sub,
    hsum_ind B_hit 2 hBhit_sub, hcard_er, one_mul, one_mul] at hsum
  exact hsum

/-- **Two-Avoiding Matching Extractor (`exists_two_avoiding_in_matching`):**
Given a matching `ext` in `L_H`, if `x₀` avoids at least 1 path in `ext`
(`H.degree x₀ + endCount L_H x₀ < 2 * ext.length`) and `x₁` avoids at least 2 paths in `ext`
(`H.degree x₁ + endCount L_H x₁ + 2 < 2 * ext.length`), then we can split `ext` into two
distinct entries `(w₀, i₀), (w₁, i₁)` plus `ext_rest` with `x₀ ∉ supp(L_H[i₀])` and
`x₁ ∉ supp(L_H[i₁])`! -/
theorem exists_two_avoiding_in_matching {W : Type*} [Fintype W] [DecidableEq W]
    {H : SimpleGraph W} [DecidableRel H.Adj]
    {L_H : List (PathPiece H)} (hpd : PairwiseEdgeDisj L_H)
    (ext : List (W × Fin L_H.length))
    (hnd_v : (ext.map Prod.fst).Nodup) (hnd_i : (ext.map Prod.snd).Nodup)
    (x₀ x₁ : W)
    (hdeg0 : H.degree x₀ + endCount L_H x₀ < 2 * ext.length)
    (hdeg1 : H.degree x₁ + endCount L_H x₁ + 2 < 2 * ext.length) :
    ∃ (w₀ w₁ : W) (i₀ i₁ : Fin L_H.length) (ext_rest : List (W × Fin L_H.length)),
      (w₀, i₀) ∈ ext ∧ (w₁, i₁) ∈ ext ∧
      x₀ ∉ (L_H[i₀]).walk.support ∧ x₁ ∉ (L_H[i₁]).walk.support ∧
      (∀ p ∈ ext_rest, p ∈ ext) ∧
      (w₀ :: w₁ :: ext_rest.map Prod.fst).Nodup ∧
      (i₀ :: i₁ :: ext_rest.map Prod.snd).Nodup ∧
      (w₀ :: w₁ :: ext_rest.map Prod.fst).toFinset = (ext.map Prod.fst).toFinset ∧
      ext_rest.length + 2 = ext.length := by
  obtain ⟨w₀, i₀, rest1, hp0, hx0_not, hrest1_sub, hnd_v1, hnd_i1, hset1, hlen1⟩ :=
    exists_avoiding_in_matching hpd ext hnd_v hnd_i x₀ hdeg0
  have hnd_v1_tail : (rest1.map Prod.fst).Nodup := (List.nodup_cons.mp hnd_v1).2
  have hnd_i1_tail : (rest1.map Prod.snd).Nodup := (List.nodup_cons.mp hnd_i1).2
  have hdeg1' : H.degree x₁ + endCount L_H x₁ < 2 * rest1.length := by omega
  obtain ⟨w₁, i₁, ext_rest, hp1, hx1_not, hrest2_sub, hnd_v2, hnd_i2, hset2, hlen2⟩ :=
    exists_avoiding_in_matching hpd rest1 hnd_v1_tail hnd_i1_tail x₁ hdeg1'
  have hw0_not : w₀ ∉ w₁ :: ext_rest.map Prod.fst := by
    intro hm
    have hm1 : w₀ ∈ (rest1.map Prod.fst).toFinset := hset2 ▸ List.mem_toFinset.mpr hm
    exact (List.nodup_cons.mp hnd_v1).1 (List.mem_toFinset.mp hm1)
  have hi0_not : i₀ ∉ i₁ :: ext_rest.map Prod.snd := by
    intro hm
    have hi0_in : i₀ ∈ rest1.map Prod.snd := by
      simp only [List.mem_cons, List.mem_map] at hm ⊢
      rcases hm with h | ⟨p, hp, rfl⟩
      · exact ⟨(w₁, i₁), hp1, h.symm⟩
      · exact ⟨p, hrest2_sub p hp, rfl⟩
    exact (List.nodup_cons.mp hnd_i1).1 hi0_in
  refine ⟨w₀, w₁, i₀, i₁, ext_rest, hp0, hrest1_sub _ hp1, hx0_not, hx1_not,
    fun p hp => hrest1_sub p (hrest2_sub p hp),
    List.nodup_cons.mpr ⟨hw0_not, hnd_v2⟩, List.nodup_cons.mpr ⟨hi0_not, hnd_i2⟩, ?_, by omega⟩
  rw [← hset1]
  simp only [List.toFinset_cons]
  rw [← List.toFinset_cons, hset2]

/- ## 3. Generic `Fin 9` Path-Extension Template Engine & 2-Universal `|V_E| = 5` Theorem -/

/-- Consecutive edges of a vertex list. -/
private def listEdges {α : Type*} : List α → List (Sym2 α)
  | [] => []
  | [_] => []
  | a :: b :: rest => s(a, b) :: listEdges (b :: rest)

/-- Build a simple `G.Walk` starting at `a` from a vertex list `a :: tl`. -/
private def walkOfCons {α : Type*} {G : SimpleGraph α} :
    (a : α) → (tl : List α) →
    (hadj : ∀ e ∈ listEdges (a :: tl), e ∈ G.edgeSet) →
    G.Walk a ((a :: tl).getLast (List.cons_ne_nil a tl))
  | _, [], _ => Walk.nil
  | a, b :: rest, hadj =>
    have hab : G.Adj a b := hadj s(a, b) List.mem_cons_self
    Walk.cons hab (walkOfCons b rest (fun e he => hadj e (List.mem_cons_of_mem _ he)))

private lemma walkOfCons_support {α : Type*} {G : SimpleGraph α} :
    ∀ (a : α) (tl : List α) (hadj : ∀ e ∈ listEdges (a :: tl), e ∈ G.edgeSet),
      (walkOfCons a tl hadj).support = a :: tl
  | _, [], _ => rfl
  | a, b :: rest, hadj =>
    congrArg (List.cons a) (walkOfCons_support b rest (fun e he => hadj e (List.mem_cons_of_mem _ he)))

private lemma walkOfCons_edges {α : Type*} {G : SimpleGraph α} :
    ∀ (a : α) (tl : List α) (hadj : ∀ e ∈ listEdges (a :: tl), e ∈ G.edgeSet),
      (walkOfCons a tl hadj).edges = listEdges (a :: tl)
  | _, [], _ => rfl
  | a, b :: rest, hadj =>
    congrArg (List.cons s(a, b)) (walkOfCons_edges b rest (fun e he => hadj e (List.mem_cons_of_mem _ he)))

private lemma walkOfCons_isPath {α : Type*} {G : SimpleGraph α}
    (a : α) (tl : List α) (hnd : (a :: tl).Nodup)
    (hadj : ∀ e ∈ listEdges (a :: tl), e ∈ G.edgeSet) :
    (walkOfCons a tl hadj).IsPath := by
  rw [Walk.isPath_def, walkOfCons_support]; exact hnd

private lemma listEdges_reverse {α : Type*} [DecidableEq α] :
    ∀ (vs : List α), (listEdges vs.reverse).toFinset = (listEdges vs).toFinset := by
  intro vs; induction vs with
  | nil => simp
  | cons a tl ih =>
    cases tl with
    | nil => simp
    | cons b rest =>
      have haux : ∀ (l : List α) (x : α),
          (listEdges (l ++ [x])).toFinset =
            (listEdges l).toFinset ∪ (if h : l = [] then ∅ else {s(l.getLast h, x)}) := by
        intro l x; induction l with
        | nil => simp [listEdges]
        | cons u tl' ih' =>
          cases tl' with
          | nil => simp [listEdges]
          | cons v r' =>
            simp only [List.cons_append, listEdges, List.toFinset_cons, List.cons_ne_nil,
              ↓reduceDIte, List.getLast_cons (List.cons_ne_nil v r')]
            rw [← List.cons_append, ih']; simp [Finset.insert_union]
      rw [List.reverse_cons, haux, ih]
      simp only [List.reverse_eq_nil_iff, List.cons_ne_nil, ↓reduceDIte, List.getLast_reverse,
        List.head_cons, listEdges, List.toFinset_cons]
      ext e; simp [Sym2.eq_swap]

/-- Build a `PathPiece G` from a `Nodup` list of length `≥ 2`. -/
private def pieceOfList {α : Type*} [DecidableEq α] {G : SimpleGraph α} :
    (vs : List α) → (hlen : 2 ≤ vs.length) → (hnd : vs.Nodup) →
    (hadj : ∀ e ∈ listEdges vs, e ∈ G.edgeSet) → PathPiece G
  | [], hlen, _, _ => False.elim (by simp at hlen)
  | a :: tl, hlen, hnd, hadj =>
    have hne_ends : a ≠ (a :: tl).getLast (List.cons_ne_nil a tl) := by
      cases tl with
      | nil => simp at hlen
      | cons b rest =>
        simp only [List.getLast_cons (List.cons_ne_nil b rest)]
        intro heq
        have hmem : (b :: rest).getLast (List.cons_ne_nil b rest) ∈ b :: rest :=
          List.getLast_mem (List.cons_ne_nil b rest)
        rw [← heq] at hmem
        exact (List.nodup_cons.mp hnd).1 hmem
    { fst := a
      snd := (a :: tl).getLast (List.cons_ne_nil a tl)
      walk := walkOfCons a tl hadj
      isPath := walkOfCons_isPath a tl hnd hadj
      ne_ends := hne_ends }

private lemma pieceOfList_ends {α : Type*} [DecidableEq α] {G : SimpleGraph α}
    (vs : List α) (hlen : 2 ≤ vs.length) (hnd : vs.Nodup)
    (hadj : ∀ e ∈ listEdges vs, e ∈ G.edgeSet) :
    (pieceOfList vs hlen hnd hadj).fst = vs.head (by intro h; rw [h] at hlen; simp at hlen) ∧
    (pieceOfList vs hlen hnd hadj).snd = vs.getLast (by intro h; rw [h] at hlen; simp at hlen) := by
  cases vs with
  | nil => simp at hlen
  | cons a tl => exact ⟨rfl, rfl⟩

private lemma pieceOfList_edgeSet {α : Type*} [DecidableEq α] {G : SimpleGraph α}
    (vs : List α) (hlen : 2 ≤ vs.length) (hnd : vs.Nodup)
    (hadj : ∀ e ∈ listEdges vs, e ∈ G.edgeSet) (e : Sym2 α) :
    e ∈ (pieceOfList vs hlen hnd hadj).walk.toSubgraph.edgeSet ↔ e ∈ listEdges vs := by
  cases vs with
  | nil => simp at hlen
  | cons a tl => simp only [pieceOfList, Walk.mem_edges_toSubgraph, walkOfCons_edges]

/-- Reverse a `PathPiece G`. -/
private def reversePiece {α : Type*} {G : SimpleGraph α} (P : PathPiece G) : PathPiece G :=
  { fst := P.snd, snd := P.fst, walk := P.walk.reverse, isPath := P.isPath.reverse, ne_ends := P.ne_ends.symm }

private lemma reversePiece_edgeSet {α : Type*} {G : SimpleGraph α} (P : PathPiece G) :
    (reversePiece P).walk.toSubgraph.edgeSet = P.walk.toSubgraph.edgeSet := by
  ext e; simp [reversePiece]

private lemma reversePiece_support {α : Type*} {G : SimpleGraph α} (P : PathPiece G) (v : α) :
    v ∈ (reversePiece P).walk.support ↔ v ∈ P.walk.support := by
  simp [reversePiece]

/-- Append a vertex list `suf` after `P.snd` to extend a `PathPiece G` at its `snd` endpoint. -/
private def appendListPiece {α : Type*} [DecidableEq α] {G : SimpleGraph α}
    (P : PathPiece G) (suf : List α) (hnd : suf.Nodup)
    (hdisj : ∀ x ∈ suf, x ∉ P.walk.support)
    (hadj : ∀ e ∈ listEdges (P.snd :: suf), e ∈ G.edgeSet) : PathPiece G :=
  let tail := walkOfCons P.snd suf hadj
  have htail_supp : tail.support = P.snd :: suf := walkOfCons_support P.snd suf hadj
  have hw_path : (P.walk.append tail).IsPath := by
    rw [Walk.isPath_def, Walk.support_append, htail_supp]
    simp only [List.tail_cons]
    exact List.nodup_append.mpr ⟨P.isPath.support_nodup, hnd, fun x hx y hy hxy => hdisj y hy (hxy ▸ hx)⟩
  have hne_ends : P.fst ≠ (P.snd :: suf).getLast (List.cons_ne_nil _ _) := by
    cases suf with
    | nil => exact P.ne_ends
    | cons u tl =>
      simp only [List.getLast_cons (List.cons_ne_nil u tl)]
      intro h; exact hdisj _ (List.getLast_mem (List.cons_ne_nil u tl)) (h ▸ P.walk.start_mem_support)
  { fst := P.fst, snd := (P.snd :: suf).getLast (List.cons_ne_nil _ _),
    walk := P.walk.append tail, isPath := hw_path, ne_ends := hne_ends }

private lemma appendListPiece_edgeSet {α : Type*} [DecidableEq α] {G : SimpleGraph α}
    (P : PathPiece G) (suf : List α) (hnd : suf.Nodup)
    (hdisj : ∀ x ∈ suf, x ∉ P.walk.support)
    (hadj : ∀ e ∈ listEdges (P.snd :: suf), e ∈ G.edgeSet) (e : Sym2 α) :
    e ∈ (appendListPiece P suf hnd hdisj hadj).walk.toSubgraph.edgeSet ↔
      e ∈ P.walk.toSubgraph.edgeSet ∨ e ∈ listEdges (P.snd :: suf) := by
  simp only [appendListPiece, Walk.mem_edges_toSubgraph, Walk.edges_append, List.mem_append,
    walkOfCons_edges]

private lemma appendListPiece_support {α : Type*} [DecidableEq α] {G : SimpleGraph α}
    (P : PathPiece G) (suf : List α) (hnd : suf.Nodup)
    (hdisj : ∀ x ∈ suf, x ∉ P.walk.support)
    (hadj : ∀ e ∈ listEdges (P.snd :: suf), e ∈ G.edgeSet) (v : α) :
    v ∈ (appendListPiece P suf hnd hdisj hadj).walk.support ↔ v ∈ P.walk.support ∨ v ∈ suf := by
  simp only [appendListPiece, Walk.support_append, walkOfCons_support, List.tail_cons, List.mem_append]

/-- Prepend a vertex list `pre` before `P.fst` AND append `suf` after `P.snd`! -/
private def extendBothEnds {α : Type*} [DecidableEq α] {G : SimpleGraph α}
    (P : PathPiece G) (pre suf : List α)
    (hnd_pre : pre.Nodup) (hnd_suf : suf.Nodup)
    (hdisj_pre : ∀ x ∈ pre, x ∉ P.walk.support)
    (hdisj_suf : ∀ x ∈ suf, x ∉ P.walk.support)
    (hdisj_ps : ∀ x ∈ pre, x ∉ suf)
    (hadj_pre : ∀ e ∈ listEdges (pre ++ [P.fst]), e ∈ G.edgeSet)
    (hadj_suf : ∀ e ∈ listEdges (P.snd :: suf), e ∈ G.edgeSet) : PathPiece G :=
  let P1 := appendListPiece P suf hnd_suf hdisj_suf hadj_suf
  have hdisj_rev : ∀ x ∈ pre.reverse, x ∉ (reversePiece P1).walk.support := by
    intro x hx hm
    have hx' : x ∈ pre := List.mem_reverse.mp hx
    rw [reversePiece_support, appendListPiece_support] at hm
    rcases hm with h1 | h2
    · exact hdisj_pre x hx' h1
    · exact hdisj_ps x hx' h2
  have hadj_rev : ∀ e ∈ listEdges ((reversePiece P1).snd :: pre.reverse), e ∈ G.edgeSet := by
    intro e he
    have hrev_eq : ((reversePiece P1).snd :: pre.reverse) = (pre ++ [P.fst]).reverse := by
      simp [reversePiece, P1, appendListPiece]
    rw [hrev_eq] at he
    have he' : e ∈ (listEdges (pre ++ [P.fst]).reverse).toFinset := List.mem_toFinset.mpr he
    rw [listEdges_reverse] at he'
    exact hadj_pre e (List.mem_toFinset.mp he')
  reversePiece (appendListPiece (reversePiece P1) pre.reverse (List.nodup_reverse.mpr hnd_pre) hdisj_rev hadj_rev)

private lemma extendBothEnds_ends {α : Type*} [DecidableEq α] {G : SimpleGraph α}
    (P : PathPiece G) (pre suf : List α)
    (hnd_pre : pre.Nodup) (hnd_suf : suf.Nodup)
    (hdisj_pre : ∀ x ∈ pre, x ∉ P.walk.support)
    (hdisj_suf : ∀ x ∈ suf, x ∉ P.walk.support)
    (hdisj_ps : ∀ x ∈ pre, x ∉ suf)
    (hadj_pre : ∀ e ∈ listEdges (pre ++ [P.fst]), e ∈ G.edgeSet)
    (hadj_suf : ∀ e ∈ listEdges (P.snd :: suf), e ∈ G.edgeSet) :
    (extendBothEnds P pre suf hnd_pre hnd_suf hdisj_pre hdisj_suf hdisj_ps hadj_pre hadj_suf).fst =
      (pre ++ [P.fst]).head (by simp) ∧
    (extendBothEnds P pre suf hnd_pre hnd_suf hdisj_pre hdisj_suf hdisj_ps hadj_pre hadj_suf).snd =
      (P.snd :: suf).getLast (List.cons_ne_nil _ _) := by
  constructor
  · simp only [extendBothEnds, reversePiece, appendListPiece]
    cases pre with
    | nil => simp
    | cons a tl =>
      simp only [List.reverse_cons, List.cons_append, List.head_cons]
      have hne : (tl.reverse ++ [a]) ≠ [] := by simp
      rw [List.getLast_cons hne, List.getLast_append_singleton]
  · simp [extendBothEnds, reversePiece, appendListPiece]

private lemma extendBothEnds_edgeSet {α : Type*} [DecidableEq α] {G : SimpleGraph α}
    (P : PathPiece G) (pre suf : List α)
    (hnd_pre : pre.Nodup) (hnd_suf : suf.Nodup)
    (hdisj_pre : ∀ x ∈ pre, x ∉ P.walk.support)
    (hdisj_suf : ∀ x ∈ suf, x ∉ P.walk.support)
    (hdisj_ps : ∀ x ∈ pre, x ∉ suf)
    (hadj_pre : ∀ e ∈ listEdges (pre ++ [P.fst]), e ∈ G.edgeSet)
    (hadj_suf : ∀ e ∈ listEdges (P.snd :: suf), e ∈ G.edgeSet) (e : Sym2 α) :
    e ∈ (extendBothEnds P pre suf hnd_pre hnd_suf hdisj_pre hdisj_suf hdisj_ps hadj_pre hadj_suf).walk.toSubgraph.edgeSet ↔
      e ∈ P.walk.toSubgraph.edgeSet ∨ e ∈ listEdges (pre ++ [P.fst]) ∨ e ∈ listEdges (P.snd :: suf) := by
  simp only [extendBothEnds, reversePiece_edgeSet, appendListPiece_edgeSet]
  have hrev_eq : ((reversePiece (appendListPiece P suf hnd_suf hdisj_suf hadj_suf)).snd :: pre.reverse) =
      (pre ++ [P.fst]).reverse := by
    simp [reversePiece, appendListPiece]
  rw [hrev_eq]
  have hiff : e ∈ listEdges (pre ++ [P.fst]).reverse ↔ e ∈ listEdges (pre ++ [P.fst]) := by
    rw [← List.mem_toFinset, listEdges_reverse, List.mem_toFinset]
  rw [hiff]; tauto

/-- Helper: when `t v = 0` for all `v ≠ y` on `|W| = 9`, ANY 5-path decomposition `L` with
`2 ≤ endCount L y` satisfies FULL `PTree` at `(y, t)`! -/
private lemma pTree_of_five_paths_all_t0 {W : Type*} [Fintype W] [DecidableEq W]
    {B : SimpleGraph W}
    (y : W) (t : W → ℕ) (ht0 : ∀ v : W, v ≠ y → t v = 0)
    (L : List (PathPiece B)) (hdec : IsPathListDecomp B L)
    (hlen : L.length = 5) (hy2 : 2 ≤ endCount L y) :
    IsPathListDecomp B L ∧
      (∑ v ∈ Finset.univ.erase y, Nat.dist (endCount L v) (t v)) + 1 ≤ 9 ∧
      endCount L y + ∑ v ∈ Finset.univ.erase y, Nat.dist (endCount L v) (t v) ≤ 10 := by
  have hsum_all := C5BlockReduction.sum_endCount_eq_two_mul_length L
  have hsplit : endCount L y + ∑ v ∈ Finset.univ.erase y, endCount L v = 2 * L.length := by
    rw [Finset.add_sum_erase _ _ (Finset.mem_univ y)]; exact hsum_all
  have hdist_eq : ∑ v ∈ Finset.univ.erase y, Nat.dist (endCount L v) (t v) =
      ∑ v ∈ Finset.univ.erase y, endCount L v := by
    refine Finset.sum_congr rfl (fun v hv => ?_)
    rw [ht0 v (Finset.mem_erase.mp hv).1]; simp [Nat.dist]
  rw [hdist_eq]; exact ⟨hdec, by omega, by omega⟩

/-- Generic `Fin 9` 2-base-path + 3-new-path 5-path template applier (`Templates 1, 3, 4`). -/
private lemma apply_template_2base {G : SimpleGraph (Fin 9)}
    (P1 P2 : PathPiece G) (hpd12 : Disjoint P1.walk.toSubgraph.edgeSet P2.walk.toSubgraph.edgeSet)
    (pre1 suf1 pre2 suf2 q1 q2 q3 : List (Fin 9)) (y : Fin 9)
    (hnd_p1 : pre1.Nodup) (hnd_s1 : suf1.Nodup) (hnd_p2 : pre2.Nodup) (hnd_s2 : suf2.Nodup)
    (hdisj_p1 : ∀ x ∈ pre1, x ∉ P1.walk.support) (hdisj_s1 : ∀ x ∈ suf1, x ∉ P1.walk.support)
    (hdisj_ps1 : ∀ x ∈ pre1, x ∉ suf1)
    (hdisj_p2 : ∀ x ∈ pre2, x ∉ P2.walk.support) (hdisj_s2 : ∀ x ∈ suf2, x ∉ P2.walk.support)
    (hdisj_ps2 : ∀ x ∈ pre2, x ∉ suf2)
    (hq1_len : 2 ≤ q1.length) (hq1_nd : q1.Nodup)
    (hq2_len : 2 ≤ q2.length) (hq2_nd : q2.Nodup)
    (hq3_len : 2 ≤ q3.length) (hq3_nd : q3.Nodup)
    (hrem_nd : (listEdges (pre1 ++ [P1.fst]) ++ listEdges (P1.snd :: suf1) ++
      listEdges (pre2 ++ [P2.fst]) ++ listEdges (P2.snd :: suf2) ++
      listEdges q1 ++ listEdges q2 ++ listEdges q3).Nodup)
    (hrem_inG : ∀ e ∈ listEdges (pre1 ++ [P1.fst]) ++ listEdges (P1.snd :: suf1) ++
      listEdges (pre2 ++ [P2.fst]) ++ listEdges (P2.snd :: suf2) ++
      listEdges q1 ++ listEdges q2 ++ listEdges q3, e ∈ G.edgeSet)
    (hrem_disj_base : ∀ e ∈ listEdges (pre1 ++ [P1.fst]) ++ listEdges (P1.snd :: suf1) ++
      listEdges (pre2 ++ [P2.fst]) ++ listEdges (P2.snd :: suf2) ++
      listEdges q1 ++ listEdges q2 ++ listEdges q3,
      e ∉ P1.walk.toSubgraph.edgeSet ∧ e ∉ P2.walk.toSubgraph.edgeSet)
    (hcover : ∀ e ∈ G.edgeSet, e ∈ P1.walk.toSubgraph.edgeSet ∨ e ∈ P2.walk.toSubgraph.edgeSet ∨
      e ∈ listEdges (pre1 ++ [P1.fst]) ++ listEdges (P1.snd :: suf1) ++
        listEdges (pre2 ++ [P2.fst]) ++ listEdges (P2.snd :: suf2) ++
        listEdges q1 ++ listEdges q2 ++ listEdges q3)
    (hy_cnt : 2 ≤ ([(pre1 ++ [P1.fst]).head (by simp), (P1.snd :: suf1).getLast (List.cons_ne_nil _ _),
        (pre2 ++ [P2.fst]).head (by simp), (P2.snd :: suf2).getLast (List.cons_ne_nil _ _),
        q1.head (by intro h; rw [h] at hq1_len; simp at hq1_len),
        q1.getLast (by intro h; rw [h] at hq1_len; simp at hq1_len),
        q2.head (by intro h; rw [h] at hq2_len; simp at hq2_len),
        q2.getLast (by intro h; rw [h] at hq2_len; simp at hq2_len),
        q3.head (by intro h; rw [h] at hq3_len; simp at hq3_len),
        q3.getLast (by intro h; rw [h] at hq3_len; simp at hq3_len)].countP (· == y)) ∧
      (∀ a b : Fin 9, (a, b) ∈ [((pre1 ++ [P1.fst]).head (by simp), (P1.snd :: suf1).getLast (List.cons_ne_nil _ _)),
        ((pre2 ++ [P2.fst]).head (by simp), (P2.snd :: suf2).getLast (List.cons_ne_nil _ _)),
        (q1.head (by intro h; rw [h] at hq1_len; simp at hq1_len), q1.getLast (by intro h; rw [h] at hq1_len; simp at hq1_len)),
        (q2.head (by intro h; rw [h] at hq2_len; simp at hq2_len), q2.getLast (by intro h; rw [h] at hq2_len; simp at hq2_len)),
        (q3.head (by intro h; rw [h] at hq3_len; simp at hq3_len), q3.getLast (by intro h; rw [h] at hq3_len; simp at hq3_len))] →
        a ≠ b)) :
    ∃ L : List (PathPiece G), IsPathListDecomp G L ∧ L.length = 5 ∧ 2 ≤ endCount L y := by
  have hadj_p1 : ∀ e ∈ listEdges (pre1 ++ [P1.fst]), e ∈ G.edgeSet := fun e he => hrem_inG e (by simp [he])
  have hadj_s1 : ∀ e ∈ listEdges (P1.snd :: suf1), e ∈ G.edgeSet := fun e he => hrem_inG e (by simp [he])
  have hadj_p2 : ∀ e ∈ listEdges (pre2 ++ [P2.fst]), e ∈ G.edgeSet := fun e he => hrem_inG e (by simp [he])
  have hadj_s2 : ∀ e ∈ listEdges (P2.snd :: suf2), e ∈ G.edgeSet := fun e he => hrem_inG e (by simp [he])
  have hadj_q1 : ∀ e ∈ listEdges q1, e ∈ G.edgeSet := fun e he => hrem_inG e (by simp [he])
  have hadj_q2 : ∀ e ∈ listEdges q2, e ∈ G.edgeSet := fun e he => hrem_inG e (by simp [he])
  have hadj_q3 : ∀ e ∈ listEdges q3, e ∈ G.edgeSet := fun e he => hrem_inG e (by simp [he])
  let A1 := extendBothEnds P1 pre1 suf1 hnd_p1 hnd_s1 hdisj_p1 hdisj_s1 hdisj_ps1 hadj_p1 hadj_s1
  let A2 := extendBothEnds P2 pre2 suf2 hnd_p2 hnd_s2 hdisj_p2 hdisj_s2 hdisj_ps2 hadj_p2 hadj_s2
  let Q1 := pieceOfList q1 hq1_len hq1_nd hadj_q1
  let Q2 := pieceOfList q2 hq2_len hq2_nd hadj_q2
  let Q3 := pieceOfList q3 hq3_len hq3_nd hadj_q3
  let E1 := listEdges (pre1 ++ [P1.fst]) ++ listEdges (P1.snd :: suf1)
  let E2 := listEdges (pre2 ++ [P2.fst]) ++ listEdges (P2.snd :: suf2)
  have hnd_blocks : (E1 ++ E2 ++ listEdges q1 ++ listEdges q2 ++ listEdges q3).Nodup := by
    simpa only [E1, E2, List.append_assoc] using hrem_nd
  have hdisj_blocks : ∀ (X Y : List (Sym2 (Fin 9))), (X ++ Y).Nodup → ∀ e, e ∈ X → e ∉ Y := by
    intro X Y hnd e heX heY; exact (List.nodup_append.mp hnd).2.2 e heX e heY rfl
  have h12 : ∀ e, e ∈ E1 → e ∉ E2 := fun e h1 h2 =>
    hdisj_blocks E1 E2 (List.nodup_append.mp (List.nodup_append.mp (List.nodup_append.mp hnd_blocks).1).1).1 e h1 h2
  have h1q1 : ∀ e, e ∈ E1 → e ∉ listEdges q1 := fun e h1 h2 =>
    hdisj_blocks (E1 ++ E2) (listEdges q1) (List.nodup_append.mp (List.nodup_append.mp hnd_blocks).1).1 e (List.mem_append_left _ h1) h2
  have h1q2 : ∀ e, e ∈ E1 → e ∉ listEdges q2 := fun e h1 h2 =>
    hdisj_blocks (E1 ++ E2 ++ listEdges q1) (listEdges q2) (List.nodup_append.mp hnd_blocks).1 e (List.mem_append_left _ (List.mem_append_left _ h1)) h2
  have h1q3 : ∀ e, e ∈ E1 → e ∉ listEdges q3 := fun e h1 h2 =>
    hdisj_blocks (E1 ++ E2 ++ listEdges q1 ++ listEdges q2) (listEdges q3) hnd_blocks e (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ h1))) h2
  have h2q1 : ∀ e, e ∈ E2 → e ∉ listEdges q1 := fun e h1 h2 =>
    hdisj_blocks (E1 ++ E2) (listEdges q1) (List.nodup_append.mp (List.nodup_append.mp hnd_blocks).1).1 e (List.mem_append_right _ h1) h2
  have h2q2 : ∀ e, e ∈ E2 → e ∉ listEdges q2 := fun e h1 h2 =>
    hdisj_blocks (E1 ++ E2 ++ listEdges q1) (listEdges q2) (List.nodup_append.mp hnd_blocks).1 e (List.mem_append_left _ (List.mem_append_right _ h1)) h2
  have h2q3 : ∀ e, e ∈ E2 → e ∉ listEdges q3 := fun e h1 h2 =>
    hdisj_blocks (E1 ++ E2 ++ listEdges q1 ++ listEdges q2) (listEdges q3) hnd_blocks e (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ h1))) h2
  have hq12 : ∀ e, e ∈ listEdges q1 → e ∉ listEdges q2 := fun e h1 h2 =>
    hdisj_blocks (E1 ++ E2 ++ listEdges q1) (listEdges q2) (List.nodup_append.mp hnd_blocks).1 e (List.mem_append_right _ h1) h2
  have hq13 : ∀ e, e ∈ listEdges q1 → e ∉ listEdges q3 := fun e h1 h2 =>
    hdisj_blocks (E1 ++ E2 ++ listEdges q1 ++ listEdges q2) (listEdges q3) hnd_blocks e (List.mem_append_left _ (List.mem_append_right _ h1)) h2
  have hq23 : ∀ e, e ∈ listEdges q2 → e ∉ listEdges q3 := fun e h1 h2 =>
    hdisj_blocks (E1 ++ E2 ++ listEdges q1 ++ listEdges q2) (listEdges q3) hnd_blocks e (List.mem_append_right _ h1) h2
  have hA1_e : ∀ e, e ∈ A1.walk.toSubgraph.edgeSet ↔ e ∈ P1.walk.toSubgraph.edgeSet ∨ e ∈ E1 := fun e => by
    simp only [A1, extendBothEnds_edgeSet, E1, List.mem_append]
  have hA2_e : ∀ e, e ∈ A2.walk.toSubgraph.edgeSet ↔ e ∈ P2.walk.toSubgraph.edgeSet ∨ e ∈ E2 := fun e => by
    simp only [A2, extendBothEnds_edgeSet, E2, List.mem_append]
  have hpd : PairwiseEdgeDisj [A1, A2, Q1, Q2, Q3] := by
    rw [PairwiseEdgeDisj]
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, List.Pairwise.nil, and_true]
    refine ⟨?_, ?_, ?_, ?_, fun _ h => False.elim h⟩
    · intro X hX; rw [Set.disjoint_left]; intro e he1 heX
      rw [hA1_e] at he1
      rcases hX with rfl | rfl | rfl | rfl
      · rw [hA2_e] at heX
        rcases he1 with h1 | h1 <;> rcases heX with h2 | h2
        · exact Set.disjoint_left.mp hpd12 h1 h2
        · exact (hrem_disj_base e (by simp [E2, List.mem_append] at h2 ⊢; tauto)).1 h1
        · exact (hrem_disj_base e (by simp [E1, List.mem_append] at h1 ⊢; tauto)).2 h2
        · exact h12 e h1 h2
      · rw [pieceOfList_edgeSet] at heX
        rcases he1 with h1 | h1
        · exact (hrem_disj_base e (by simp [heX])).1 h1
        · exact h1q1 e h1 heX
      · rw [pieceOfList_edgeSet] at heX
        rcases he1 with h1 | h1
        · exact (hrem_disj_base e (by simp [heX])).1 h1
        · exact h1q2 e h1 heX
      · rw [pieceOfList_edgeSet] at heX
        rcases he1 with h1 | h1
        · exact (hrem_disj_base e (by simp [heX])).1 h1
        · exact h1q3 e h1 heX
    · intro X hX; rw [Set.disjoint_left]; intro e he2 heX
      rw [hA2_e] at he2
      rcases hX with rfl | rfl | rfl
      · rw [pieceOfList_edgeSet] at heX
        rcases he2 with h2 | h2
        · exact (hrem_disj_base e (by simp [heX])).2 h2
        · exact h2q1 e h2 heX
      · rw [pieceOfList_edgeSet] at heX
        rcases he2 with h2 | h2
        · exact (hrem_disj_base e (by simp [heX])).2 h2
        · exact h2q2 e h2 heX
      · rw [pieceOfList_edgeSet] at heX
        rcases he2 with h2 | h2
        · exact (hrem_disj_base e (by simp [heX])).2 h2
        · exact h2q3 e h2 heX
    · intro X hX; rw [Set.disjoint_left]; intro e he1 heX
      rw [pieceOfList_edgeSet] at he1
      rcases hX with rfl | rfl
      · rw [pieceOfList_edgeSet] at heX; exact hq12 e he1 heX
      · rw [pieceOfList_edgeSet] at heX; exact hq13 e he1 heX
    · intro X hX; rw [Set.disjoint_left]; intro e he2 heX
      rcases hX with rfl
      rw [pieceOfList_edgeSet] at he2 heX; exact hq23 e he2 heX
  have hu : edgeUnion [A1, A2, Q1, Q2, Q3] = G.edgeSet := by
    ext e
    simp only [edgeUnion, Set.mem_iUnion, List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro ⟨X, rfl | rfl | rfl | rfl | rfl, he⟩
      · exact (A1.walk.toSubgraph.edgeSet_subset he)
      · exact (A2.walk.toSubgraph.edgeSet_subset he)
      · exact (Q1.walk.toSubgraph.edgeSet_subset he)
      · exact (Q2.walk.toSubgraph.edgeSet_subset he)
      · exact (Q3.walk.toSubgraph.edgeSet_subset he)
    · intro he
      rcases hcover e he with h1 | h2 | hrem
      · exact ⟨A1, Or.inl rfl, (hA1_e e).mpr (Or.inl h1)⟩
      · exact ⟨A2, Or.inr (Or.inl rfl), (hA2_e e).mpr (Or.inl h2)⟩
      · simp only [List.mem_append] at hrem
        rcases hrem with (((((h | h) | h) | h) | h) | h) | h
        · exact ⟨A1, Or.inl rfl, (hA1_e e).mpr (Or.inr (List.mem_append_left _ h))⟩
        · exact ⟨A1, Or.inl rfl, (hA1_e e).mpr (Or.inr (List.mem_append_right _ h))⟩
        · exact ⟨A2, Or.inr (Or.inl rfl), (hA2_e e).mpr (Or.inr (List.mem_append_left _ h))⟩
        · exact ⟨A2, Or.inr (Or.inl rfl), (hA2_e e).mpr (Or.inr (List.mem_append_right _ h))⟩
        · exact ⟨Q1, Or.inr (Or.inr (Or.inl rfl)), (pieceOfList_edgeSet q1 hq1_len hq1_nd hadj_q1 e).mpr h⟩
        · exact ⟨Q2, Or.inr (Or.inr (Or.inr (Or.inl rfl))), (pieceOfList_edgeSet q2 hq2_len hq2_nd hadj_q2 e).mpr h⟩
        · exact ⟨Q3, Or.inr (Or.inr (Or.inr (Or.inr rfl))), (pieceOfList_edgeSet q3 hq3_len hq3_nd hadj_q3 e).mpr h⟩
  have hA1f : A1.fst = (pre1 ++ [P1.fst]).head (by simp) :=
    (extendBothEnds_ends P1 pre1 suf1 hnd_p1 hnd_s1 hdisj_p1 hdisj_s1 hdisj_ps1 hadj_p1 hadj_s1).1
  have hA1s : A1.snd = (P1.snd :: suf1).getLast (List.cons_ne_nil _ _) :=
    (extendBothEnds_ends P1 pre1 suf1 hnd_p1 hnd_s1 hdisj_p1 hdisj_s1 hdisj_ps1 hadj_p1 hadj_s1).2
  have hA2f : A2.fst = (pre2 ++ [P2.fst]).head (by simp) :=
    (extendBothEnds_ends P2 pre2 suf2 hnd_p2 hnd_s2 hdisj_p2 hdisj_s2 hdisj_ps2 hadj_p2 hadj_s2).1
  have hA2s : A2.snd = (P2.snd :: suf2).getLast (List.cons_ne_nil _ _) :=
    (extendBothEnds_ends P2 pre2 suf2 hnd_p2 hnd_s2 hdisj_p2 hdisj_s2 hdisj_ps2 hadj_p2 hadj_s2).2
  have hQ1e := pieceOfList_ends q1 hq1_len hq1_nd hadj_q1
  have hQ2e := pieceOfList_ends q2 hq2_len hq2_nd hadj_q2
  have hQ3e := pieceOfList_ends q3 hq3_len hq3_nd hadj_q3
  have hec_y : 2 ≤ endCount [A1, A2, Q1, Q2, Q3] y := by
    have hpair : ∀ (a b : Fin 9), a ≠ b →
        (if y = a ∨ y = b then 1 else 0) = (if (a == y) then 1 else 0) + (if (b == y) then 1 else 0) := by
      intro a b hab
      by_cases ha : y = a <;> by_cases hb : y = b
      · exact absurd (ha.symm.trans hb) hab
      · subst a; simp [hb, Ne.symm hb]
      · subst b; simp [ha, Ne.symm ha]
      · simp [ha, hb, Ne.symm ha, Ne.symm hb]
    have h1 := hy_cnt.1
    have h2 := hy_cnt.2
    simp only [List.countP_cons, List.countP_nil] at h1
    simp only [endCount, List.countP_cons, List.countP_nil, decide_eq_true_eq,
      hA1f, hA1s, hA2f, hA2s, show Q1.fst = _ from hQ1e.1, show Q1.snd = _ from hQ1e.2,
      show Q2.fst = _ from hQ2e.1, show Q2.snd = _ from hQ2e.2,
      show Q3.fst = _ from hQ3e.1, show Q3.snd = _ from hQ3e.2]
    rw [hpair _ _ (h2 _ _ (by simp)), hpair _ _ (h2 _ _ (by simp)),
      hpair _ _ (h2 _ _ (by simp)), hpair _ _ (h2 _ _ (by simp)),
      hpair _ _ (h2 _ _ (by simp))]
    omega
  exact ⟨[A1, A2, Q1, Q2, Q3], ⟨hpd, hu⟩, rfl, hec_y⟩

/-- Generic `Fin 9` 3-base-path + 2-new-path 5-path template applier (`Template 2`). -/
private lemma apply_template_3base {G : SimpleGraph (Fin 9)}
    (P1 P2 P3 : PathPiece G)
    (hpd12 : Disjoint P1.walk.toSubgraph.edgeSet P2.walk.toSubgraph.edgeSet)
    (hpd13 : Disjoint P1.walk.toSubgraph.edgeSet P3.walk.toSubgraph.edgeSet)
    (hpd23 : Disjoint P2.walk.toSubgraph.edgeSet P3.walk.toSubgraph.edgeSet)
    (pre1 suf1 pre2 suf2 pre3 suf3 q1 q2 : List (Fin 9)) (y : Fin 9)
    (hnd_p1 : pre1.Nodup) (hnd_s1 : suf1.Nodup)
    (hnd_p2 : pre2.Nodup) (hnd_s2 : suf2.Nodup)
    (hnd_p3 : pre3.Nodup) (hnd_s3 : suf3.Nodup)
    (hdisj_p1 : ∀ x ∈ pre1, x ∉ P1.walk.support) (hdisj_s1 : ∀ x ∈ suf1, x ∉ P1.walk.support)
    (hdisj_ps1 : ∀ x ∈ pre1, x ∉ suf1)
    (hdisj_p2 : ∀ x ∈ pre2, x ∉ P2.walk.support) (hdisj_s2 : ∀ x ∈ suf2, x ∉ P2.walk.support)
    (hdisj_ps2 : ∀ x ∈ pre2, x ∉ suf2)
    (hdisj_p3 : ∀ x ∈ pre3, x ∉ P3.walk.support) (hdisj_s3 : ∀ x ∈ suf3, x ∉ P3.walk.support)
    (hdisj_ps3 : ∀ x ∈ pre3, x ∉ suf3)
    (hq1_len : 2 ≤ q1.length) (hq1_nd : q1.Nodup)
    (hq2_len : 2 ≤ q2.length) (hq2_nd : q2.Nodup)
    (hrem_nd : (listEdges (pre1 ++ [P1.fst]) ++ listEdges (P1.snd :: suf1) ++
      listEdges (pre2 ++ [P2.fst]) ++ listEdges (P2.snd :: suf2) ++
      listEdges (pre3 ++ [P3.fst]) ++ listEdges (P3.snd :: suf3) ++
      listEdges q1 ++ listEdges q2).Nodup)
    (hrem_inG : ∀ e ∈ listEdges (pre1 ++ [P1.fst]) ++ listEdges (P1.snd :: suf1) ++
      listEdges (pre2 ++ [P2.fst]) ++ listEdges (P2.snd :: suf2) ++
      listEdges (pre3 ++ [P3.fst]) ++ listEdges (P3.snd :: suf3) ++
      listEdges q1 ++ listEdges q2, e ∈ G.edgeSet)
    (hrem_disj_base : ∀ e ∈ listEdges (pre1 ++ [P1.fst]) ++ listEdges (P1.snd :: suf1) ++
      listEdges (pre2 ++ [P2.fst]) ++ listEdges (P2.snd :: suf2) ++
      listEdges (pre3 ++ [P3.fst]) ++ listEdges (P3.snd :: suf3) ++
      listEdges q1 ++ listEdges q2,
      e ∉ P1.walk.toSubgraph.edgeSet ∧ e ∉ P2.walk.toSubgraph.edgeSet ∧ e ∉ P3.walk.toSubgraph.edgeSet)
    (hcover : ∀ e ∈ G.edgeSet, e ∈ P1.walk.toSubgraph.edgeSet ∨ e ∈ P2.walk.toSubgraph.edgeSet ∨
      e ∈ P3.walk.toSubgraph.edgeSet ∨
      e ∈ listEdges (pre1 ++ [P1.fst]) ++ listEdges (P1.snd :: suf1) ++
        listEdges (pre2 ++ [P2.fst]) ++ listEdges (P2.snd :: suf2) ++
        listEdges (pre3 ++ [P3.fst]) ++ listEdges (P3.snd :: suf3) ++
        listEdges q1 ++ listEdges q2)
    (hy_cnt : 2 ≤ ([(pre1 ++ [P1.fst]).head (by simp), (P1.snd :: suf1).getLast (List.cons_ne_nil _ _),
        (pre2 ++ [P2.fst]).head (by simp), (P2.snd :: suf2).getLast (List.cons_ne_nil _ _),
        (pre3 ++ [P3.fst]).head (by simp), (P3.snd :: suf3).getLast (List.cons_ne_nil _ _),
        q1.head (by intro h; rw [h] at hq1_len; simp at hq1_len),
        q1.getLast (by intro h; rw [h] at hq1_len; simp at hq1_len),
        q2.head (by intro h; rw [h] at hq2_len; simp at hq2_len),
        q2.getLast (by intro h; rw [h] at hq2_len; simp at hq2_len)].countP (· == y)) ∧
      (∀ a b : Fin 9, (a, b) ∈ [((pre1 ++ [P1.fst]).head (by simp), (P1.snd :: suf1).getLast (List.cons_ne_nil _ _)),
        ((pre2 ++ [P2.fst]).head (by simp), (P2.snd :: suf2).getLast (List.cons_ne_nil _ _)),
        ((pre3 ++ [P3.fst]).head (by simp), (P3.snd :: suf3).getLast (List.cons_ne_nil _ _)),
        (q1.head (by intro h; rw [h] at hq1_len; simp at hq1_len), q1.getLast (by intro h; rw [h] at hq1_len; simp at hq1_len)),
        (q2.head (by intro h; rw [h] at hq2_len; simp at hq2_len), q2.getLast (by intro h; rw [h] at hq2_len; simp at hq2_len))] →
        a ≠ b)) :
    ∃ L : List (PathPiece G), IsPathListDecomp G L ∧ L.length = 5 ∧ 2 ≤ endCount L y := by
  have hadj_p1 : ∀ e ∈ listEdges (pre1 ++ [P1.fst]), e ∈ G.edgeSet := fun e he => hrem_inG e (by simp [he])
  have hadj_s1 : ∀ e ∈ listEdges (P1.snd :: suf1), e ∈ G.edgeSet := fun e he => hrem_inG e (by simp [he])
  have hadj_p2 : ∀ e ∈ listEdges (pre2 ++ [P2.fst]), e ∈ G.edgeSet := fun e he => hrem_inG e (by simp [he])
  have hadj_s2 : ∀ e ∈ listEdges (P2.snd :: suf2), e ∈ G.edgeSet := fun e he => hrem_inG e (by simp [he])
  have hadj_p3 : ∀ e ∈ listEdges (pre3 ++ [P3.fst]), e ∈ G.edgeSet := fun e he => hrem_inG e (by simp [he])
  have hadj_s3 : ∀ e ∈ listEdges (P3.snd :: suf3), e ∈ G.edgeSet := fun e he => hrem_inG e (by simp [he])
  have hadj_q1 : ∀ e ∈ listEdges q1, e ∈ G.edgeSet := fun e he => hrem_inG e (by simp [he])
  have hadj_q2 : ∀ e ∈ listEdges q2, e ∈ G.edgeSet := fun e he => hrem_inG e (by simp [he])
  let A1 := extendBothEnds P1 pre1 suf1 hnd_p1 hnd_s1 hdisj_p1 hdisj_s1 hdisj_ps1 hadj_p1 hadj_s1
  let A2 := extendBothEnds P2 pre2 suf2 hnd_p2 hnd_s2 hdisj_p2 hdisj_s2 hdisj_ps2 hadj_p2 hadj_s2
  let A3 := extendBothEnds P3 pre3 suf3 hnd_p3 hnd_s3 hdisj_p3 hdisj_s3 hdisj_ps3 hadj_p3 hadj_s3
  let Q1 := pieceOfList q1 hq1_len hq1_nd hadj_q1
  let Q2 := pieceOfList q2 hq2_len hq2_nd hadj_q2
  let E1 := listEdges (pre1 ++ [P1.fst]) ++ listEdges (P1.snd :: suf1)
  let E2 := listEdges (pre2 ++ [P2.fst]) ++ listEdges (P2.snd :: suf2)
  let E3 := listEdges (pre3 ++ [P3.fst]) ++ listEdges (P3.snd :: suf3)
  have hnd_blocks : (E1 ++ E2 ++ E3 ++ listEdges q1 ++ listEdges q2).Nodup := by
    simpa only [E1, E2, E3, List.append_assoc] using hrem_nd
  have hdisj_blocks : ∀ (X Y : List (Sym2 (Fin 9))), (X ++ Y).Nodup → ∀ e, e ∈ X → e ∉ Y := by
    intro X Y hnd e heX heY; exact (List.nodup_append.mp hnd).2.2 e heX e heY rfl
  have h12 : ∀ e, e ∈ E1 → e ∉ E2 := fun e h1 h2 =>
    hdisj_blocks E1 E2 (List.nodup_append.mp (List.nodup_append.mp (List.nodup_append.mp hnd_blocks).1).1).1 e h1 h2
  have h13 : ∀ e, e ∈ E1 → e ∉ E3 := fun e h1 h2 =>
    hdisj_blocks (E1 ++ E2) E3 (List.nodup_append.mp (List.nodup_append.mp hnd_blocks).1).1 e (List.mem_append_left _ h1) h2
  have h1q1 : ∀ e, e ∈ E1 → e ∉ listEdges q1 := fun e h1 h2 =>
    hdisj_blocks (E1 ++ E2 ++ E3) (listEdges q1) (List.nodup_append.mp hnd_blocks).1 e (List.mem_append_left _ (List.mem_append_left _ h1)) h2
  have h1q2 : ∀ e, e ∈ E1 → e ∉ listEdges q2 := fun e h1 h2 =>
    hdisj_blocks (E1 ++ E2 ++ E3 ++ listEdges q1) (listEdges q2) hnd_blocks e (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ h1))) h2
  have h23 : ∀ e, e ∈ E2 → e ∉ E3 := fun e h1 h2 =>
    hdisj_blocks (E1 ++ E2) E3 (List.nodup_append.mp (List.nodup_append.mp hnd_blocks).1).1 e (List.mem_append_right _ h1) h2
  have h2q1 : ∀ e, e ∈ E2 → e ∉ listEdges q1 := fun e h1 h2 =>
    hdisj_blocks (E1 ++ E2 ++ E3) (listEdges q1) (List.nodup_append.mp hnd_blocks).1 e (List.mem_append_left _ (List.mem_append_right _ h1)) h2
  have h2q2 : ∀ e, e ∈ E2 → e ∉ listEdges q2 := fun e h1 h2 =>
    hdisj_blocks (E1 ++ E2 ++ E3 ++ listEdges q1) (listEdges q2) hnd_blocks e (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ h1))) h2
  have h3q1 : ∀ e, e ∈ E3 → e ∉ listEdges q1 := fun e h1 h2 =>
    hdisj_blocks (E1 ++ E2 ++ E3) (listEdges q1) (List.nodup_append.mp hnd_blocks).1 e (List.mem_append_right _ h1) h2
  have h3q2 : ∀ e, e ∈ E3 → e ∉ listEdges q2 := fun e h1 h2 =>
    hdisj_blocks (E1 ++ E2 ++ E3 ++ listEdges q1) (listEdges q2) hnd_blocks e (List.mem_append_left _ (List.mem_append_right _ h1)) h2
  have hq12 : ∀ e, e ∈ listEdges q1 → e ∉ listEdges q2 := fun e h1 h2 =>
    hdisj_blocks (E1 ++ E2 ++ E3 ++ listEdges q1) (listEdges q2) hnd_blocks e (List.mem_append_right _ h1) h2
  have hA1_e : ∀ e, e ∈ A1.walk.toSubgraph.edgeSet ↔ e ∈ P1.walk.toSubgraph.edgeSet ∨ e ∈ E1 := fun e => by
    simp only [A1, extendBothEnds_edgeSet, E1, List.mem_append]
  have hA2_e : ∀ e, e ∈ A2.walk.toSubgraph.edgeSet ↔ e ∈ P2.walk.toSubgraph.edgeSet ∨ e ∈ E2 := fun e => by
    simp only [A2, extendBothEnds_edgeSet, E2, List.mem_append]
  have hA3_e : ∀ e, e ∈ A3.walk.toSubgraph.edgeSet ↔ e ∈ P3.walk.toSubgraph.edgeSet ∨ e ∈ E3 := fun e => by
    simp only [A3, extendBothEnds_edgeSet, E3, List.mem_append]
  have hpd : PairwiseEdgeDisj [A1, A2, A3, Q1, Q2] := by
    rw [PairwiseEdgeDisj]
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, List.Pairwise.nil, and_true]
    refine ⟨?_, ?_, ?_, ?_, fun _ h => False.elim h⟩
    · intro X hX; rw [Set.disjoint_left]; intro e he1 heX
      rw [hA1_e] at he1
      rcases hX with rfl | rfl | rfl | rfl
      · rw [hA2_e] at heX
        rcases he1 with h1 | h1 <;> rcases heX with h2 | h2
        · exact Set.disjoint_left.mp hpd12 h1 h2
        · exact (hrem_disj_base e (by simp [E2, List.mem_append] at h2 ⊢; tauto)).1 h1
        · exact (hrem_disj_base e (by simp [E1, List.mem_append] at h1 ⊢; tauto)).2.1 h2
        · exact h12 e h1 h2
      · rw [hA3_e] at heX
        rcases he1 with h1 | h1 <;> rcases heX with h3 | h3
        · exact Set.disjoint_left.mp hpd13 h1 h3
        · exact (hrem_disj_base e (by simp [E3, List.mem_append] at h3 ⊢; tauto)).1 h1
        · exact (hrem_disj_base e (by simp [E1, List.mem_append] at h1 ⊢; tauto)).2.2 h3
        · exact h13 e h1 h3
      · rw [pieceOfList_edgeSet] at heX
        rcases he1 with h1 | h1
        · exact (hrem_disj_base e (by simp [heX])).1 h1
        · exact h1q1 e h1 heX
      · rw [pieceOfList_edgeSet] at heX
        rcases he1 with h1 | h1
        · exact (hrem_disj_base e (by simp [heX])).1 h1
        · exact h1q2 e h1 heX
    · intro X hX; rw [Set.disjoint_left]; intro e he2 heX
      rw [hA2_e] at he2
      rcases hX with rfl | rfl | rfl
      · rw [hA3_e] at heX
        rcases he2 with h2 | h2 <;> rcases heX with h3 | h3
        · exact Set.disjoint_left.mp hpd23 h2 h3
        · exact (hrem_disj_base e (by simp [E3, List.mem_append] at h3 ⊢; tauto)).2.1 h2
        · exact (hrem_disj_base e (by simp [E2, List.mem_append] at h2 ⊢; tauto)).2.2 h3
        · exact h23 e h2 h3
      · rw [pieceOfList_edgeSet] at heX
        rcases he2 with h2 | h2
        · exact (hrem_disj_base e (by simp [heX])).2.1 h2
        · exact h2q1 e h2 heX
      · rw [pieceOfList_edgeSet] at heX
        rcases he2 with h2 | h2
        · exact (hrem_disj_base e (by simp [heX])).2.1 h2
        · exact h2q2 e h2 heX
    · intro X hX; rw [Set.disjoint_left]; intro e he3 heX
      rw [hA3_e] at he3
      rcases hX with rfl | rfl
      · rw [pieceOfList_edgeSet] at heX
        rcases he3 with h3 | h3
        · exact (hrem_disj_base e (by simp [heX])).2.2 h3
        · exact h3q1 e h3 heX
      · rw [pieceOfList_edgeSet] at heX
        rcases he3 with h3 | h3
        · exact (hrem_disj_base e (by simp [heX])).2.2 h3
        · exact h3q2 e h3 heX
    · intro X hX; rw [Set.disjoint_left]; intro e he1 heX
      rcases hX with rfl
      rw [pieceOfList_edgeSet] at he1 heX; exact hq12 e he1 heX
  have hu : edgeUnion [A1, A2, A3, Q1, Q2] = G.edgeSet := by
    ext e
    simp only [edgeUnion, Set.mem_iUnion, List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro ⟨X, rfl | rfl | rfl | rfl | rfl, he⟩
      · exact (A1.walk.toSubgraph.edgeSet_subset he)
      · exact (A2.walk.toSubgraph.edgeSet_subset he)
      · exact (A3.walk.toSubgraph.edgeSet_subset he)
      · exact (Q1.walk.toSubgraph.edgeSet_subset he)
      · exact (Q2.walk.toSubgraph.edgeSet_subset he)
    · intro he
      rcases hcover e he with h1 | h2 | h3 | hrem
      · exact ⟨A1, Or.inl rfl, (hA1_e e).mpr (Or.inl h1)⟩
      · exact ⟨A2, Or.inr (Or.inl rfl), (hA2_e e).mpr (Or.inl h2)⟩
      · exact ⟨A3, Or.inr (Or.inr (Or.inl rfl)), (hA3_e e).mpr (Or.inl h3)⟩
      · simp only [List.mem_append] at hrem
        rcases hrem with ((((((h | h) | h) | h) | h) | h) | h) | h
        · exact ⟨A1, Or.inl rfl, (hA1_e e).mpr (Or.inr (List.mem_append_left _ h))⟩
        · exact ⟨A1, Or.inl rfl, (hA1_e e).mpr (Or.inr (List.mem_append_right _ h))⟩
        · exact ⟨A2, Or.inr (Or.inl rfl), (hA2_e e).mpr (Or.inr (List.mem_append_left _ h))⟩
        · exact ⟨A2, Or.inr (Or.inl rfl), (hA2_e e).mpr (Or.inr (List.mem_append_right _ h))⟩
        · exact ⟨A3, Or.inr (Or.inr (Or.inl rfl)), (hA3_e e).mpr (Or.inr (List.mem_append_left _ h))⟩
        · exact ⟨A3, Or.inr (Or.inr (Or.inl rfl)), (hA3_e e).mpr (Or.inr (List.mem_append_right _ h))⟩
        · exact ⟨Q1, Or.inr (Or.inr (Or.inr (Or.inl rfl))), (pieceOfList_edgeSet q1 hq1_len hq1_nd hadj_q1 e).mpr h⟩
        · exact ⟨Q2, Or.inr (Or.inr (Or.inr (Or.inr rfl))), (pieceOfList_edgeSet q2 hq2_len hq2_nd hadj_q2 e).mpr h⟩
  have hA1f : A1.fst = (pre1 ++ [P1.fst]).head (by simp) :=
    (extendBothEnds_ends P1 pre1 suf1 hnd_p1 hnd_s1 hdisj_p1 hdisj_s1 hdisj_ps1 hadj_p1 hadj_s1).1
  have hA1s : A1.snd = (P1.snd :: suf1).getLast (List.cons_ne_nil _ _) :=
    (extendBothEnds_ends P1 pre1 suf1 hnd_p1 hnd_s1 hdisj_p1 hdisj_s1 hdisj_ps1 hadj_p1 hadj_s1).2
  have hA2f : A2.fst = (pre2 ++ [P2.fst]).head (by simp) :=
    (extendBothEnds_ends P2 pre2 suf2 hnd_p2 hnd_s2 hdisj_p2 hdisj_s2 hdisj_ps2 hadj_p2 hadj_s2).1
  have hA2s : A2.snd = (P2.snd :: suf2).getLast (List.cons_ne_nil _ _) :=
    (extendBothEnds_ends P2 pre2 suf2 hnd_p2 hnd_s2 hdisj_p2 hdisj_s2 hdisj_ps2 hadj_p2 hadj_s2).2
  have hA3f : A3.fst = (pre3 ++ [P3.fst]).head (by simp) :=
    (extendBothEnds_ends P3 pre3 suf3 hnd_p3 hnd_s3 hdisj_p3 hdisj_s3 hdisj_ps3 hadj_p3 hadj_s3).1
  have hA3s : A3.snd = (P3.snd :: suf3).getLast (List.cons_ne_nil _ _) :=
    (extendBothEnds_ends P3 pre3 suf3 hnd_p3 hnd_s3 hdisj_p3 hdisj_s3 hdisj_ps3 hadj_p3 hadj_s3).2
  have hQ1e := pieceOfList_ends q1 hq1_len hq1_nd hadj_q1
  have hQ2e := pieceOfList_ends q2 hq2_len hq2_nd hadj_q2
  have hec_y : 2 ≤ endCount [A1, A2, A3, Q1, Q2] y := by
    have hpair : ∀ (a b : Fin 9), a ≠ b →
        (if y = a ∨ y = b then 1 else 0) = (if (a == y) then 1 else 0) + (if (b == y) then 1 else 0) := by
      intro a b hab
      by_cases ha : y = a <;> by_cases hb : y = b
      · exact absurd (ha.symm.trans hb) hab
      · subst a; simp [hb, Ne.symm hb]
      · subst b; simp [ha, Ne.symm ha]
      · simp [ha, hb, Ne.symm ha, Ne.symm hb]
    have h1 := hy_cnt.1
    have h2 := hy_cnt.2
    simp only [List.countP_cons, List.countP_nil] at h1
    simp only [endCount, List.countP_cons, List.countP_nil, decide_eq_true_eq,
      hA1f, hA1s, hA2f, hA2s, hA3f, hA3s,
      show Q1.fst = _ from hQ1e.1, show Q1.snd = _ from hQ1e.2,
      show Q2.fst = _ from hQ2e.1, show Q2.snd = _ from hQ2e.2]
    rw [hpair _ _ (h2 _ _ (by simp)), hpair _ _ (h2 _ _ (by simp)),
      hpair _ _ (h2 _ _ (by simp)), hpair _ _ (h2 _ _ (by simp)),
      hpair _ _ (h2 _ _ (by simp))]
    omega
  exact ⟨[A1, A2, A3, Q1, Q2], ⟨hpd, hu⟩, rfl, hec_y⟩

/-- Helper: if `v ∉ P.walk.support`, then no edge `e` containing `v` lies in `P.walk.toSubgraph.edgeSet`. -/
private lemma not_mem_edgeSet_of_not_mem_support {α : Type*} {G : SimpleGraph α}
    (P : PathPiece G) {v : α} (hv : v ∉ P.walk.support) {e : Sym2 α} (hve : v ∈ e) :
    e ∉ P.walk.toSubgraph.edgeSet := by
  intro he
  rw [Walk.mem_edges_toSubgraph] at he
  induction e using Sym2.ind with | _ a b =>
  rcases Sym2.mem_iff.mp hve with rfl | rfl
  · exact hv (Walk.fst_mem_support_of_mem_edges P.walk he)
  · exact hv (Walk.snd_mem_support_of_mem_edges P.walk he)

/-- **Template 1 on `Fin 9` (`|S(L7)| = 0`):**
`7, 8` universal; `P1` (`0..1`) and `P2` (`2..3`) decompose `G - {7, 8}` → 5-path decomp with `2 ≤ ec(0)`. -/
private lemma template1_fin9 {G : SimpleGraph (Fin 9)}
    (hu7 : ∀ v : Fin 9, v ≠ 7 → G.Adj 7 v) (hu8 : ∀ v : Fin 9, v ≠ 8 → G.Adj 8 v)
    (P1 P2 : PathPiece G)
    (h1f : P1.fst = 0) (h1s : P1.snd = 1) (h2f : P2.fst = 2) (h2s : P2.snd = 3)
    (hpd12 : Disjoint P1.walk.toSubgraph.edgeSet P2.walk.toSubgraph.edgeSet)
    (h1_no7 : (7 : Fin 9) ∉ P1.walk.support) (h1_no8 : (8 : Fin 9) ∉ P1.walk.support)
    (h2_no7 : (7 : Fin 9) ∉ P2.walk.support) (h2_no8 : (8 : Fin 9) ∉ P2.walk.support)
    (hcov : ∀ e ∈ G.edgeSet, (7 : Fin 9) ∉ e → (8 : Fin 9) ∉ e →
      e ∈ P1.walk.toSubgraph.edgeSet ∨ e ∈ P2.walk.toSubgraph.edgeSet) :
    ∃ L : List (PathPiece G), IsPathListDecomp G L ∧ L.length = 5 ∧ 2 ≤ endCount L 0 := by
  have hrem_spec :
      ∀ e : Sym2 (Fin 9),
        (e ∈ listEdges ([] ++ [(0 : Fin 9)]) ++ listEdges ((1 : Fin 9) :: [7, 8]) ++
          listEdges ([] ++ [(2 : Fin 9)]) ++ listEdges ((3 : Fin 9) :: [8]) ++
          listEdges [3, 7, 5, 8, 1] ++ listEdges [0, 7, 2, 8, 4] ++ listEdges [0, 8, 6, 7, 4]) ↔
        (((7 : Fin 9) ∈ e ∨ (8 : Fin 9) ∈ e) ∧ ¬ e.IsDiag) := by decide
  refine apply_template_2base P1 P2 hpd12 [] [7, 8] [] [8]
    [3, 7, 5, 8, 1] [0, 7, 2, 8, 4] [0, 8, 6, 7, 4] 0
    (by decide) (by decide) (by decide) (by decide)
    (by simp) (by intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption) (by decide)
    (by simp) (by intro x hx; simp at hx; subst x; exact h2_no8) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by rw [h1f, h1s, h2f, h2s]; decide)
    (fun e he => by
      rw [h1f, h1s, h2f, h2s, hrem_spec] at he
      induction e using Sym2.ind with | _ a b =>
      simp only [Sym2.mem_iff, Sym2.mk_isDiag_iff] at he
      rcases he.1 with (rfl | rfl) | (rfl | rfl)
      · exact hu7 b (Ne.symm he.2)
      · exact (hu7 a he.2).symm
      · exact hu8 b (Ne.symm he.2)
      · exact (hu8 a he.2).symm)
    (fun e he => by
      rw [h1f, h1s, h2f, h2s, hrem_spec] at he
      rcases he.1 with h7 | h8
      · exact ⟨not_mem_edgeSet_of_not_mem_support P1 h1_no7 h7,
               not_mem_edgeSet_of_not_mem_support P2 h2_no7 h7⟩
      · exact ⟨not_mem_edgeSet_of_not_mem_support P1 h1_no8 h8,
               not_mem_edgeSet_of_not_mem_support P2 h2_no8 h8⟩)
    (fun e he => by
      by_cases h78 : (7 : Fin 9) ∈ e ∨ (8 : Fin 9) ∈ e
      · right; right; rw [h1f, h1s, h2f, h2s, hrem_spec]; exact ⟨h78, G.not_isDiag_of_mem_edgeSet he⟩
      · push Not at h78
        rcases hcov e he h78.1 h78.2 with h1 | h2
        · exact Or.inl h1
        · exact Or.inr (Or.inl h2))
    (by rw [h1f, h1s, h2f, h2s]; decide)

/-- **Template 2 on `Fin 9` (`|S(L7)| = 1`):**
`7, 8` universal; `P1` (`0..4`), `P2` (`1..4`), `P3` (`2..3`) decompose `G - {7, 8}`;
either (`5 ∉ P1` and `y ∈ {0, 1, 2}`) OR (`5 ∉ P3` and `y ∈ {1, 2}`) → 5-path decomp with `2 ≤ ec(y)`. -/
private lemma template2_fin9 {G : SimpleGraph (Fin 9)}
    (hu7 : ∀ v : Fin 9, v ≠ 7 → G.Adj 7 v) (hu8 : ∀ v : Fin 9, v ≠ 8 → G.Adj 8 v)
    (P1 P2 P3 : PathPiece G)
    (h1f : P1.fst = 0) (h1s : P1.snd = 4)
    (h2f : P2.fst = 1) (h2s : P2.snd = 4)
    (h3f : P3.fst = 2) (h3s : P3.snd = 3)
    (hpd12 : Disjoint P1.walk.toSubgraph.edgeSet P2.walk.toSubgraph.edgeSet)
    (hpd13 : Disjoint P1.walk.toSubgraph.edgeSet P3.walk.toSubgraph.edgeSet)
    (hpd23 : Disjoint P2.walk.toSubgraph.edgeSet P3.walk.toSubgraph.edgeSet)
    (h1_no7 : (7 : Fin 9) ∉ P1.walk.support) (h1_no8 : (8 : Fin 9) ∉ P1.walk.support)
    (h2_no7 : (7 : Fin 9) ∉ P2.walk.support) (h2_no8 : (8 : Fin 9) ∉ P2.walk.support)
    (h3_no7 : (7 : Fin 9) ∉ P3.walk.support) (h3_no8 : (8 : Fin 9) ∉ P3.walk.support)
    (hcov : ∀ e ∈ G.edgeSet, (7 : Fin 9) ∉ e → (8 : Fin 9) ∉ e →
      e ∈ P1.walk.toSubgraph.edgeSet ∨ e ∈ P2.walk.toSubgraph.edgeSet ∨ e ∈ P3.walk.toSubgraph.edgeSet)
    {y : Fin 9}
    (hcase : ((5 : Fin 9) ∉ P1.walk.support ∧ (y = 0 ∨ y = 1 ∨ y = 2)) ∨
             ((5 : Fin 9) ∉ P3.walk.support ∧ (y = 1 ∨ y = 2))) :
    ∃ L : List (PathPiece G), IsPathListDecomp G L ∧ L.length = 5 ∧ 2 ≤ endCount L y := by
  have h78_inG : ∀ e : Sym2 (Fin 9), (((7 : Fin 9) ∈ e ∨ (8 : Fin 9) ∈ e) ∧ ¬ e.IsDiag) → e ∈ G.edgeSet := by
    intro e he; induction e using Sym2.ind with | _ a b =>
    simp only [Sym2.mem_iff, Sym2.mk_isDiag_iff] at he
    rcases he.1 with (rfl | rfl) | (rfl | rfl)
    · exact hu7 b (Ne.symm he.2)
    · exact (hu7 a he.2).symm
    · exact hu8 b (Ne.symm he.2)
    · exact (hu8 a he.2).symm
  have h78_disj : ∀ e : Sym2 (Fin 9), ((7 : Fin 9) ∈ e ∨ (8 : Fin 9) ∈ e) →
      e ∉ P1.walk.toSubgraph.edgeSet ∧ e ∉ P2.walk.toSubgraph.edgeSet ∧ e ∉ P3.walk.toSubgraph.edgeSet := by
    intro e h78; rcases h78 with h7 | h8
    · exact ⟨not_mem_edgeSet_of_not_mem_support P1 h1_no7 h7,
             not_mem_edgeSet_of_not_mem_support P2 h2_no7 h7,
             not_mem_edgeSet_of_not_mem_support P3 h3_no7 h7⟩
    · exact ⟨not_mem_edgeSet_of_not_mem_support P1 h1_no8 h8,
             not_mem_edgeSet_of_not_mem_support P2 h2_no8 h8,
             not_mem_edgeSet_of_not_mem_support P3 h3_no8 h8⟩
  rcases hcase with ⟨h1_no5, hy0 | hy1 | hy2⟩ | ⟨h3_no5, hy1 | hy2⟩
  · subst y
    have hrem : ∀ e : Sym2 (Fin 9),
        (e ∈ listEdges ([] ++ [(0 : Fin 9)]) ++ listEdges ((4 : Fin 9) :: [7, 5, 8]) ++
          listEdges ([7] ++ [(1 : Fin 9)]) ++ listEdges ((4 : Fin 9) :: [8]) ++
          listEdges ([] ++ [(2 : Fin 9)]) ++ listEdges ((3 : Fin 9) :: [8, 7]) ++
          listEdges [0, 7, 2, 8, 1] ++ listEdges [0, 8, 6, 7, 3]) ↔
        (((7 : Fin 9) ∈ e ∨ (8 : Fin 9) ∈ e) ∧ ¬ e.IsDiag) := by decide
    refine apply_template_3base P1 P2 P3 hpd12 hpd13 hpd23
      [] [7, 5, 8] [7] [8] [] [8, 7] [0, 7, 2, 8, 1] [0, 8, 6, 7, 3] 0
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by simp) (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl <;> assumption) (by decide)
      (by intro x hx; simp at hx; subst x; exact h2_no7) (by intro x hx; simp at hx; subst x; exact h2_no8) (by decide)
      (by simp) (by intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption) (by decide)
      (by decide) (by decide) (by decide) (by decide)
      (by rw [h1f, h1s, h2f, h2s, h3f, h3s]; decide)
      (fun e he => by rw [h1f, h1s, h2f, h2s, h3f, h3s, hrem] at he; exact h78_inG e he)
      (fun e he => by rw [h1f, h1s, h2f, h2s, h3f, h3s, hrem] at he; exact h78_disj e he.1)
      (fun e he => by
        by_cases h78 : (7 : Fin 9) ∈ e ∨ (8 : Fin 9) ∈ e
        · right; right; right; rw [h1f, h1s, h2f, h2s, h3f, h3s, hrem]; exact ⟨h78, G.not_isDiag_of_mem_edgeSet he⟩
        · push Not at h78; rcases hcov e he h78.1 h78.2 with h | h | h
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr (Or.inl h)))
      (by rw [h1f, h1s, h2f, h2s, h3f, h3s]; decide)
  · subst y
    have hrem : ∀ e : Sym2 (Fin 9),
        (e ∈ listEdges ([] ++ [(0 : Fin 9)]) ++ listEdges ((4 : Fin 9) :: [7, 5, 8]) ++
          listEdges ([] ++ [(1 : Fin 9)]) ++ listEdges ((4 : Fin 9) :: [8, 7]) ++
          listEdges ([7] ++ [(2 : Fin 9)]) ++ listEdges ((3 : Fin 9) :: [8]) ++
          listEdges [1, 7, 0, 8, 2] ++ listEdges [1, 8, 6, 7, 3]) ↔
        (((7 : Fin 9) ∈ e ∨ (8 : Fin 9) ∈ e) ∧ ¬ e.IsDiag) := by decide
    refine apply_template_3base P1 P2 P3 hpd12 hpd13 hpd23
      [] [7, 5, 8] [] [8, 7] [7] [8] [1, 7, 0, 8, 2] [1, 8, 6, 7, 3] 1
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by simp) (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl <;> assumption) (by decide)
      (by simp) (by intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption) (by decide)
      (by intro x hx; simp at hx; subst x; exact h3_no7) (by intro x hx; simp at hx; subst x; exact h3_no8) (by decide)
      (by decide) (by decide) (by decide) (by decide)
      (by rw [h1f, h1s, h2f, h2s, h3f, h3s]; decide)
      (fun e he => by rw [h1f, h1s, h2f, h2s, h3f, h3s, hrem] at he; exact h78_inG e he)
      (fun e he => by rw [h1f, h1s, h2f, h2s, h3f, h3s, hrem] at he; exact h78_disj e he.1)
      (fun e he => by
        by_cases h78 : (7 : Fin 9) ∈ e ∨ (8 : Fin 9) ∈ e
        · right; right; right; rw [h1f, h1s, h2f, h2s, h3f, h3s, hrem]; exact ⟨h78, G.not_isDiag_of_mem_edgeSet he⟩
        · push Not at h78; rcases hcov e he h78.1 h78.2 with h | h | h
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr (Or.inl h)))
      (by rw [h1f, h1s, h2f, h2s, h3f, h3s]; decide)
  · subst y
    have hrem : ∀ e : Sym2 (Fin 9),
        (e ∈ listEdges ([] ++ [(0 : Fin 9)]) ++ listEdges ((4 : Fin 9) :: [7, 5, 8]) ++
          listEdges ([7] ++ [(1 : Fin 9)]) ++ listEdges ((4 : Fin 9) :: [8]) ++
          listEdges ([] ++ [(2 : Fin 9)]) ++ listEdges ((3 : Fin 9) :: [8, 7]) ++
          listEdges [2, 7, 0, 8, 1] ++ listEdges [2, 8, 6, 7, 3]) ↔
        (((7 : Fin 9) ∈ e ∨ (8 : Fin 9) ∈ e) ∧ ¬ e.IsDiag) := by decide
    refine apply_template_3base P1 P2 P3 hpd12 hpd13 hpd23
      [] [7, 5, 8] [7] [8] [] [8, 7] [2, 7, 0, 8, 1] [2, 8, 6, 7, 3] 2
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by simp) (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl <;> assumption) (by decide)
      (by intro x hx; simp at hx; subst x; exact h2_no7) (by intro x hx; simp at hx; subst x; exact h2_no8) (by decide)
      (by simp) (by intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption) (by decide)
      (by decide) (by decide) (by decide) (by decide)
      (by rw [h1f, h1s, h2f, h2s, h3f, h3s]; decide)
      (fun e he => by rw [h1f, h1s, h2f, h2s, h3f, h3s, hrem] at he; exact h78_inG e he)
      (fun e he => by rw [h1f, h1s, h2f, h2s, h3f, h3s, hrem] at he; exact h78_disj e he.1)
      (fun e he => by
        by_cases h78 : (7 : Fin 9) ∈ e ∨ (8 : Fin 9) ∈ e
        · right; right; right; rw [h1f, h1s, h2f, h2s, h3f, h3s, hrem]; exact ⟨h78, G.not_isDiag_of_mem_edgeSet he⟩
        · push Not at h78; rcases hcov e he h78.1 h78.2 with h | h | h
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr (Or.inl h)))
      (by rw [h1f, h1s, h2f, h2s, h3f, h3s]; decide)
  · subst y
    have hrem : ∀ e : Sym2 (Fin 9),
        (e ∈ listEdges ([7] ++ [(0 : Fin 9)]) ++ listEdges ((4 : Fin 9) :: [8]) ++
          listEdges ([] ++ [(1 : Fin 9)]) ++ listEdges ((4 : Fin 9) :: [7, 8]) ++
          listEdges ([] ++ [(2 : Fin 9)]) ++ listEdges ((3 : Fin 9) :: [8, 5, 7]) ++
          listEdges [1, 7, 2, 8, 0] ++ listEdges [1, 8, 6, 7, 3]) ↔
        (((7 : Fin 9) ∈ e ∨ (8 : Fin 9) ∈ e) ∧ ¬ e.IsDiag) := by decide
    refine apply_template_3base P1 P2 P3 hpd12 hpd13 hpd23
      [7] [8] [] [7, 8] [] [8, 5, 7] [1, 7, 2, 8, 0] [1, 8, 6, 7, 3] 1
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by intro x hx; simp at hx; subst x; exact h1_no7) (by intro x hx; simp at hx; subst x; exact h1_no8) (by decide)
      (by simp) (by intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption) (by decide)
      (by simp) (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl <;> assumption) (by decide)
      (by decide) (by decide) (by decide) (by decide)
      (by rw [h1f, h1s, h2f, h2s, h3f, h3s]; decide)
      (fun e he => by rw [h1f, h1s, h2f, h2s, h3f, h3s, hrem] at he; exact h78_inG e he)
      (fun e he => by rw [h1f, h1s, h2f, h2s, h3f, h3s, hrem] at he; exact h78_disj e he.1)
      (fun e he => by
        by_cases h78 : (7 : Fin 9) ∈ e ∨ (8 : Fin 9) ∈ e
        · right; right; right; rw [h1f, h1s, h2f, h2s, h3f, h3s, hrem]; exact ⟨h78, G.not_isDiag_of_mem_edgeSet he⟩
        · push Not at h78; rcases hcov e he h78.1 h78.2 with h | h | h
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr (Or.inl h)))
      (by rw [h1f, h1s, h2f, h2s, h3f, h3s]; decide)
  · subst y
    have hrem : ∀ e : Sym2 (Fin 9),
        (e ∈ listEdges ([7] ++ [(0 : Fin 9)]) ++ listEdges ((4 : Fin 9) :: [8]) ++
          listEdges ([] ++ [(1 : Fin 9)]) ++ listEdges ((4 : Fin 9) :: [7, 8]) ++
          listEdges ([] ++ [(2 : Fin 9)]) ++ listEdges ((3 : Fin 9) :: [8, 5, 7]) ++
          listEdges [2, 7, 1, 8, 0] ++ listEdges [2, 8, 6, 7, 3]) ↔
        (((7 : Fin 9) ∈ e ∨ (8 : Fin 9) ∈ e) ∧ ¬ e.IsDiag) := by decide
    refine apply_template_3base P1 P2 P3 hpd12 hpd13 hpd23
      [7] [8] [] [7, 8] [] [8, 5, 7] [2, 7, 1, 8, 0] [2, 8, 6, 7, 3] 2
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by intro x hx; simp at hx; subst x; exact h1_no7) (by intro x hx; simp at hx; subst x; exact h1_no8) (by decide)
      (by simp) (by intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption) (by decide)
      (by simp) (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl <;> assumption) (by decide)
      (by decide) (by decide) (by decide) (by decide)
      (by rw [h1f, h1s, h2f, h2s, h3f, h3s]; decide)
      (fun e he => by rw [h1f, h1s, h2f, h2s, h3f, h3s, hrem] at he; exact h78_inG e he)
      (fun e he => by rw [h1f, h1s, h2f, h2s, h3f, h3s, hrem] at he; exact h78_disj e he.1)
      (fun e he => by
        by_cases h78 : (7 : Fin 9) ∈ e ∨ (8 : Fin 9) ∈ e
        · right; right; right; rw [h1f, h1s, h2f, h2s, h3f, h3s, hrem]; exact ⟨h78, G.not_isDiag_of_mem_edgeSet he⟩
        · push Not at h78; rcases hcov e he h78.1 h78.2 with h | h | h
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr (Or.inl h)))
      (by rw [h1f, h1s, h2f, h2s, h3f, h3s]; decide)

/-- **Template 3 on `Fin 9` (Disjoint `K₃` on `{4, 5, 6}`):**
`7, 8` universal; `{4, 5, 6}` is a triangle; `P1` (`0..1`) and `P2` (`2..3`) lie in `{0, 1, 2, 3}`
and cover all remaining edges → 5-path decomp with `2 ≤ ec(0)`. -/
private lemma template3_fin9 {G : SimpleGraph (Fin 9)}
    (hu7 : ∀ v : Fin 9, v ≠ 7 → G.Adj 7 v) (hu8 : ∀ v : Fin 9, v ≠ 8 → G.Adj 8 v)
    (h45 : G.Adj 4 5) (h56 : G.Adj 5 6) (h46 : G.Adj 4 6)
    (P1 P2 : PathPiece G)
    (h1f : P1.fst = 0) (h1s : P1.snd = 1) (h2f : P2.fst = 2) (h2s : P2.snd = 3)
    (hpd12 : Disjoint P1.walk.toSubgraph.edgeSet P2.walk.toSubgraph.edgeSet)
    (h1_supp : ∀ x : Fin 9, x ∈ ([4, 5, 6, 7, 8] : List (Fin 9)) → x ∉ P1.walk.support)
    (h2_supp : ∀ x : Fin 9, x ∈ ([4, 5, 6, 7, 8] : List (Fin 9)) → x ∉ P2.walk.support)
    (hcov : ∀ e ∈ G.edgeSet, (7 : Fin 9) ∉ e → (8 : Fin 9) ∉ e →
      e ≠ s(4, 5) → e ≠ s(5, 6) → e ≠ s(4, 6) →
      e ∈ P1.walk.toSubgraph.edgeSet ∨ e ∈ P2.walk.toSubgraph.edgeSet) :
    ∃ L : List (PathPiece G), IsPathListDecomp G L ∧ L.length = 5 ∧ 2 ≤ endCount L 0 := by
  have hrem : ∀ e : Sym2 (Fin 9),
      (e ∈ listEdges ([] ++ [(0 : Fin 9)]) ++ listEdges ((1 : Fin 9) :: [7, 4, 5, 8]) ++
        listEdges ([] ++ [(2 : Fin 9)]) ++ listEdges ((3 : Fin 9) :: [8, 7, 6, 4]) ++
        listEdges [8, 2, 7, 0] ++ listEdges [0, 8, 4] ++ listEdges [1, 8, 6, 5, 7, 3]) ↔
      (((7 : Fin 9) ∈ e ∨ (8 : Fin 9) ∈ e ∨ e = s(4, 5) ∨ e = s(5, 6) ∨ e = s(4, 6)) ∧ ¬ e.IsDiag) := by
    decide
  refine apply_template_2base P1 P2 hpd12 [] [7, 4, 5, 8] [] [8, 7, 6, 4]
    [8, 2, 7, 0] [0, 8, 4] [1, 8, 6, 5, 7, 3] 0
    (by decide) (by decide) (by decide) (by decide)
    (by simp) (fun x hx => h1_supp x (by simp at hx ⊢; tauto)) (by decide)
    (by simp) (fun x hx => h2_supp x (by simp at hx ⊢; tauto)) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by rw [h1f, h1s, h2f, h2s]; decide)
    (fun e he => by
      rw [h1f, h1s, h2f, h2s, hrem] at he
      rcases he.1 with h7 | h8 | rfl | rfl | rfl
      · induction e using Sym2.ind with | _ a b =>
        simp only [Sym2.mem_iff, Sym2.mk_isDiag_iff] at h7 he
        rcases h7 with rfl | rfl; exact hu7 b (Ne.symm he.2); exact (hu7 a he.2).symm
      · induction e using Sym2.ind with | _ a b =>
        simp only [Sym2.mem_iff, Sym2.mk_isDiag_iff] at h8 he
        rcases h8 with rfl | rfl; exact hu8 b (Ne.symm he.2); exact (hu8 a he.2).symm
      · exact h45
      · exact h56
      · exact h46)
    (fun e he => by
      rw [h1f, h1s, h2f, h2s, hrem] at he
      rcases he.1 with h7 | h8 | rfl | rfl | rfl
      · exact ⟨not_mem_edgeSet_of_not_mem_support P1 (h1_supp 7 (by simp)) h7,
               not_mem_edgeSet_of_not_mem_support P2 (h2_supp 7 (by simp)) h7⟩
      · exact ⟨not_mem_edgeSet_of_not_mem_support P1 (h1_supp 8 (by simp)) h8,
               not_mem_edgeSet_of_not_mem_support P2 (h2_supp 8 (by simp)) h8⟩
      · exact ⟨not_mem_edgeSet_of_not_mem_support P1 (h1_supp 4 (by simp)) (by simp),
               not_mem_edgeSet_of_not_mem_support P2 (h2_supp 4 (by simp)) (by simp)⟩
      · exact ⟨not_mem_edgeSet_of_not_mem_support P1 (h1_supp 5 (by simp)) (by simp),
               not_mem_edgeSet_of_not_mem_support P2 (h2_supp 5 (by simp)) (by simp)⟩
      · exact ⟨not_mem_edgeSet_of_not_mem_support P1 (h1_supp 4 (by simp)) (by simp),
               not_mem_edgeSet_of_not_mem_support P2 (h2_supp 4 (by simp)) (by simp)⟩)
    (fun e he => by
      by_cases hr : (7 : Fin 9) ∈ e ∨ (8 : Fin 9) ∈ e ∨ e = s(4, 5) ∨ e = s(5, 6) ∨ e = s(4, 6)
      · right; right; rw [h1f, h1s, h2f, h2s, hrem]; exact ⟨hr, G.not_isDiag_of_mem_edgeSet he⟩
      · push Not at hr
        rcases hcov e he hr.1 hr.2.1 hr.2.2.1 hr.2.2.2.1 hr.2.2.2.2 with h1 | h2
        · exact Or.inl h1
        · exact Or.inr (Or.inl h2))
    (by rw [h1f, h1s, h2f, h2s]; decide)

/-- **Template 4 on `Fin 9` (Three Universal Vertices `{6, 7, 8}`):**
`6, 7, 8` universal; `0` adjacent to `1, 2, 3, 5` (not `4`); `P1` (`4..1`) and `P2` (`2..3`)
decompose `G[{1, 2, 3, 4, 5}]` → 5-path decomp with `2 ≤ ec(0)`. -/
private lemma template4_fin9 {G : SimpleGraph (Fin 9)}
    (hu6 : ∀ v : Fin 9, v ≠ 6 → G.Adj 6 v)
    (hu7 : ∀ v : Fin 9, v ≠ 7 → G.Adj 7 v)
    (hu8 : ∀ v : Fin 9, v ≠ 8 → G.Adj 8 v)
    (h01 : G.Adj 0 1) (h02 : G.Adj 0 2) (h03 : G.Adj 0 3) (h05 : G.Adj 0 5)
    (P1 P2 : PathPiece G)
    (h1f : P1.fst = 4) (h1s : P1.snd = 1) (h2f : P2.fst = 2) (h2s : P2.snd = 3)
    (hpd12 : Disjoint P1.walk.toSubgraph.edgeSet P2.walk.toSubgraph.edgeSet)
    (h1_supp : ∀ x : Fin 9, x ∈ ([0, 6, 7, 8] : List (Fin 9)) → x ∉ P1.walk.support)
    (h2_supp : ∀ x : Fin 9, x ∈ ([0, 6, 7, 8] : List (Fin 9)) → x ∉ P2.walk.support)
    (hcov : ∀ e ∈ G.edgeSet, (6 : Fin 9) ∉ e → (7 : Fin 9) ∉ e → (8 : Fin 9) ∉ e →
      e ≠ s(0, 1) → e ≠ s(0, 2) → e ≠ s(0, 3) → e ≠ s(0, 5) →
      e ∈ P1.walk.toSubgraph.edgeSet ∨ e ∈ P2.walk.toSubgraph.edgeSet) :
    ∃ L : List (PathPiece G), IsPathListDecomp G L ∧ L.length = 5 ∧ 2 ≤ endCount L 0 := by
  have hrem : ∀ e : Sym2 (Fin 9),
      (e ∈ listEdges ([0, 7] ++ [(4 : Fin 9)]) ++ listEdges ((1 : Fin 9) :: [6, 8]) ++
        listEdges ([6, 7, 8] ++ [(2 : Fin 9)]) ++ listEdges ((3 : Fin 9) :: [0]) ++
        listEdges [8, 1, 0, 5, 6] ++ listEdges [0, 6, 4, 8, 3, 7, 2] ++
        listEdges [1, 7, 5, 8, 0, 2, 6, 3]) ↔
      (((6 : Fin 9) ∈ e ∨ (7 : Fin 9) ∈ e ∨ (8 : Fin 9) ∈ e ∨
        e = s(0, 1) ∨ e = s(0, 2) ∨ e = s(0, 3) ∨ e = s(0, 5)) ∧ ¬ e.IsDiag) := by
    decide
  refine apply_template_2base P1 P2 hpd12 [0, 7] [6, 8] [6, 7, 8] [0]
    [8, 1, 0, 5, 6] [0, 6, 4, 8, 3, 7, 2] [1, 7, 5, 8, 0, 2, 6, 3] 0
    (by decide) (by decide) (by decide) (by decide)
    (fun x hx => h1_supp x (by simp at hx ⊢; tauto))
    (fun x hx => h1_supp x (by simp at hx ⊢; tauto)) (by decide)
    (fun x hx => h2_supp x (by simp at hx ⊢; tauto))
    (fun x hx => h2_supp x (by simp at hx ⊢; tauto)) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by rw [h1f, h1s, h2f, h2s]; decide)
    (fun e he => by
      rw [h1f, h1s, h2f, h2s, hrem] at he
      rcases he.1 with h6 | h7 | h8 | rfl | rfl | rfl | rfl
      · induction e using Sym2.ind with | _ a b =>
        simp only [Sym2.mem_iff, Sym2.mk_isDiag_iff] at h6 he
        rcases h6 with rfl | rfl; exact hu6 b (Ne.symm he.2); exact (hu6 a he.2).symm
      · induction e using Sym2.ind with | _ a b =>
        simp only [Sym2.mem_iff, Sym2.mk_isDiag_iff] at h7 he
        rcases h7 with rfl | rfl; exact hu7 b (Ne.symm he.2); exact (hu7 a he.2).symm
      · induction e using Sym2.ind with | _ a b =>
        simp only [Sym2.mem_iff, Sym2.mk_isDiag_iff] at h8 he
        rcases h8 with rfl | rfl; exact hu8 b (Ne.symm he.2); exact (hu8 a he.2).symm
      · exact h01
      · exact h02
      · exact h03
      · exact h05)
    (fun e he => by
      rw [h1f, h1s, h2f, h2s, hrem] at he
      rcases he.1 with h6 | h7 | h8 | rfl | rfl | rfl | rfl
      · exact ⟨not_mem_edgeSet_of_not_mem_support P1 (h1_supp 6 (by simp)) h6,
               not_mem_edgeSet_of_not_mem_support P2 (h2_supp 6 (by simp)) h6⟩
      · exact ⟨not_mem_edgeSet_of_not_mem_support P1 (h1_supp 7 (by simp)) h7,
               not_mem_edgeSet_of_not_mem_support P2 (h2_supp 7 (by simp)) h7⟩
      · exact ⟨not_mem_edgeSet_of_not_mem_support P1 (h1_supp 8 (by simp)) h8,
               not_mem_edgeSet_of_not_mem_support P2 (h2_supp 8 (by simp)) h8⟩
      · exact ⟨not_mem_edgeSet_of_not_mem_support P1 (h1_supp 0 (by simp)) (by simp),
               not_mem_edgeSet_of_not_mem_support P2 (h2_supp 0 (by simp)) (by simp)⟩
      · exact ⟨not_mem_edgeSet_of_not_mem_support P1 (h1_supp 0 (by simp)) (by simp),
               not_mem_edgeSet_of_not_mem_support P2 (h2_supp 0 (by simp)) (by simp)⟩
      · exact ⟨not_mem_edgeSet_of_not_mem_support P1 (h1_supp 0 (by simp)) (by simp),
               not_mem_edgeSet_of_not_mem_support P2 (h2_supp 0 (by simp)) (by simp)⟩
      · exact ⟨not_mem_edgeSet_of_not_mem_support P1 (h1_supp 0 (by simp)) (by simp),
               not_mem_edgeSet_of_not_mem_support P2 (h2_supp 0 (by simp)) (by simp)⟩)
    (fun e he => by
      by_cases hr : (6 : Fin 9) ∈ e ∨ (7 : Fin 9) ∈ e ∨ (8 : Fin 9) ∈ e ∨
          e = s(0, 1) ∨ e = s(0, 2) ∨ e = s(0, 3) ∨ e = s(0, 5)
      · right; right; rw [h1f, h1s, h2f, h2s, hrem]; exact ⟨hr, G.not_isDiag_of_mem_edgeSet he⟩
      · push Not at hr
        rcases hcov e he hr.1 hr.2.1 hr.2.2.1 hr.2.2.2.1 hr.2.2.2.2.1 hr.2.2.2.2.2.1 hr.2.2.2.2.2.2 with h1 | h2
        · exact Or.inl h1
        · exact Or.inr (Or.inl h2))
    (by rw [h1f, h1s, h2f, h2s]; decide)

/-- Build `Fin 9 ≃ W` from a `Nodup` list of length 9 when `Fintype.card W = 9`. -/
private noncomputable def fin9EquivOfList {W : Type*} [Fintype W]
    (hcard : Fintype.card W = 9) (ls : List W) (hlen : ls.length = 9) (hnd : ls.Nodup) :
    Fin 9 ≃ W :=
  let f : Fin 9 → W := fun i => ls[i.val]'(by omega)
  have hf_inj : Function.Injective f := by
    intro a b hab
    rw [List.nodup_iff_injective_getElem] at hnd
    have := @hnd ⟨a.val, by omega⟩ ⟨b.val, by omega⟩ hab
    exact Fin.ext (Fin.mk.inj this)
  Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, by rw [Fintype.card_fin, hcard]⟩)

/-- Transport a 5-path decomposition of `B.comap eqv` with `2 ≤ endCount L0 y0` back to `PTree` on `B`. -/
private lemma lift_fin9_five_paths {W : Type*} [Fintype W] [DecidableEq W]
    {B : SimpleGraph W} (y : W) (t : W → ℕ) (ht0 : ∀ v : W, v ≠ y → t v = 0)
    (eqv : Fin 9 ≃ W) (y0 : Fin 9) (hy0 : eqv y0 = y)
    (L0 : List (PathPiece (B.comap eqv))) (hdec0 : IsPathListDecomp (B.comap eqv) L0)
    (hlen0 : L0.length = 5) (hy2 : 2 ≤ endCount L0 y0) :
    ∃ L : List (PathPiece B),
      IsPathListDecomp B L ∧
      (∑ v ∈ Finset.univ.erase y, Nat.dist (endCount L v) (t v)) + 1 ≤ 9 ∧
      endCount L y + ∑ v ∈ Finset.univ.erase y, Nat.dist (endCount L v) (t v) ≤ 10 := by
  let iso : B.comap eqv ≃g B := { toEquiv := eqv, map_rel_iff' := Iff.rfl }
  let L : List (PathPiece B) := L0.map (PathPiece.map iso.toHom iso.injective)
  have hpd : PairwiseEdgeDisj L := hdec0.1.map iso.toHom iso.injective
  have hu : edgeUnion L = B.edgeSet := by
    rw [edgeUnion_map iso.toHom iso.injective, hdec0.2]
    ext e; simp only [Set.mem_image]
    constructor
    · rintro ⟨e', he', rfl⟩
      induction e' using Sym2.ind with | _ a b => exact he'
    · intro he
      induction e using Sym2.ind with | _ a b =>
      refine ⟨s(eqv.symm a, eqv.symm b), ?_, by simp [iso]⟩
      change B.Adj (eqv (eqv.symm a)) (eqv (eqv.symm b))
      simpa using he
  have hlen : L.length = 5 := by simp [L, hlen0]
  have hec_y : endCount L y = endCount L0 y0 := by
    rw [← hy0]; exact endCount_map_apply iso.toHom iso.injective L0 y0
  exact ⟨L, pTree_of_five_paths_all_t0 y t ht0 L ⟨hpd, hu⟩ hlen (by omega)⟩

/-- Four elements whose `Finset` has cardinality 4 form a `Nodup` list. -/
private lemma nodup_four_of_card_eq {α : Type*} [DecidableEq α] {a b c d : α}
    (h4 : ({a, b, c, d} : Finset α).card = 4) : [a, b, c, d].Nodup := by
  have hne : ∀ (x : α) (s : Finset α), x ∈ s → (insert x s).card = s.card := fun x s hx => by
    rw [Finset.insert_eq_of_mem hx]
  have hle3 : ∀ (x y z : α), ({x, y, z} : Finset α).card ≤ 3 := fun x y z => by
    calc ({x, y, z} : Finset α).card ≤ ({y, z} : Finset α).card + 1 := Finset.card_insert_le _ _
      _ ≤ ({z} : Finset α).card + 2 := by have := Finset.card_insert_le y {z}; omega
      _ = 3 := by simp
  have ha : a ∉ ({b, c, d} : Finset α) := fun h => by
    rw [hne a {b, c, d} h] at h4; have := hle3 b c d; omega
  have h3 : ({b, c, d} : Finset α).card = 3 := by rw [Finset.card_insert_of_notMem ha] at h4; omega
  have hb : b ∉ ({c, d} : Finset α) := fun h => by
    rw [hne b {c, d} h] at h3; have := Finset.card_insert_le c {d}; simp at this; omega
  have h2 : ({c, d} : Finset α).card = 2 := by rw [Finset.card_insert_of_notMem hb] at h3; omega
  have hc : c ≠ d := fun h => by subst h; simp at h2
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil, not_or, and_true]
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ha hb
  exact ⟨ha, hb, ⟨hc, not_false⟩⟩

/-- Helper: given a 2-piece list `[P, Q]` with `endCount [P, Q] x = 1` for all `x ∈ {x0, x1, x2, x3}`
(4 distinct vertices), orient them as `A` (`fst = x0`) and `B` so `[A.fst, A.snd, B.fst, B.snd]` is
a permutation of `{x0, x1, x2, x3}`! -/
private lemma orient_two_pieces_four_ends {α : Type*} [DecidableEq α] {G : SimpleGraph α}
    (L : List (PathPiece G)) (hlen : L.length = 2)
    {x0 x1 x2 x3 : α} (hnd4 : [x0, x1, x2, x3].Nodup)
    (hec1 : ∀ x ∈ ({x0, x1, x2, x3} : Finset α), endCount L x = 1)
    (hpd : PairwiseEdgeDisj L) :
    ∃ (A B : PathPiece G),
      A.fst = x0 ∧
      [A.fst, A.snd, B.fst, B.snd].Nodup ∧
      ({A.fst, A.snd, B.fst, B.snd} : Finset α) = {x0, x1, x2, x3} ∧
      Disjoint A.walk.toSubgraph.edgeSet B.walk.toSubgraph.edgeSet ∧
      (∀ e, e ∈ edgeUnion L ↔ e ∈ A.walk.toSubgraph.edgeSet ∨ e ∈ B.walk.toSubgraph.edgeSet) := by
  rcases L with _ | ⟨P, _ | ⟨Q, _ | _⟩⟩ <;> simp at hlen
  have hdisjPQ : Disjoint P.walk.toSubgraph.edgeSet Q.walk.toSubgraph.edgeSet :=
    (List.pairwise_cons.mp hpd).1 Q List.mem_cons_self
  have hmem_ends : ∀ x ∈ ({x0, x1, x2, x3} : Finset α),
      x = P.fst ∨ x = P.snd ∨ x = Q.fst ∨ x = Q.snd := by
    intro x hx
    have hpos : 0 < endCount [P, Q] x := by rw [hec1 x hx]; omega
    simp only [endCount, List.countP_cons, List.countP_nil, decide_eq_true_eq] at hpos
    by_contra hnot; push Not at hnot
    simp [hnot.1, hnot.2.1, hnot.2.2.1, hnot.2.2.2] at hpos
  have hsub : ({x0, x1, x2, x3} : Finset α) ⊆ {P.fst, P.snd, Q.fst, Q.snd} := fun x hx => by
    have := hmem_ends x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢; tauto
  have hcard4 : ({x0, x1, x2, x3} : Finset α).card = 4 := by
    have := List.toFinset_card_of_nodup hnd4; simpa using this
  have hcard_le4 : ({P.fst, P.snd, Q.fst, Q.snd} : Finset α).card ≤ 4 := by
    calc ({P.fst, P.snd, Q.fst, Q.snd} : Finset α).card
      _ ≤ ({P.snd, Q.fst, Q.snd} : Finset α).card + 1 := Finset.card_insert_le _ _
      _ ≤ ({Q.fst, Q.snd} : Finset α).card + 2 := by have := Finset.card_insert_le P.snd {Q.fst, Q.snd}; omega
      _ ≤ ({Q.snd} : Finset α).card + 3 := by have := Finset.card_insert_le Q.fst {Q.snd}; omega
      _ = 4 := by simp
  have heq_set : ({P.fst, P.snd, Q.fst, Q.snd} : Finset α) = {x0, x1, x2, x3} :=
    (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
  have hnd_PQ : [P.fst, P.snd, Q.fst, Q.snd].Nodup := nodup_four_of_card_eq (heq_set ▸ hcard4)
  have heu_PQ : ∀ e, e ∈ edgeUnion [P, Q] ↔ e ∈ P.walk.toSubgraph.edgeSet ∨ e ∈ Q.walk.toSubgraph.edgeSet := fun e => by
    simp only [edgeUnion, Set.mem_iUnion, List.mem_cons, List.not_mem_nil, or_false]
    exact ⟨by rintro ⟨X, rfl | rfl, hX⟩; exact Or.inl hX; exact Or.inr hX,
           by rintro (h | h); exact ⟨P, Or.inl rfl, h⟩; exact ⟨Q, Or.inr rfl, h⟩⟩
  have hx0_in := hmem_ends x0 (by simp)
  rcases hx0_in with h1 | h2 | h3 | h4
  · exact ⟨P, Q, h1.symm, hnd_PQ, heq_set, hdisjPQ, heu_PQ⟩
  · refine ⟨reversePiece P, Q, h2.symm, ?_, ?_, ?_, fun e => by rw [heu_PQ e, reversePiece_edgeSet]⟩
    · simp only [reversePiece, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false] at hnd_PQ ⊢; tauto
    · simp only [reversePiece]; rw [← heq_set]; ext u; simp [or_left_comm]
    · rw [reversePiece_edgeSet]; exact hdisjPQ
  · refine ⟨Q, P, h3.symm, ?_, ?_, hdisjPQ.symm, fun e => by rw [heu_PQ e, or_comm]⟩
    · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false] at hnd_PQ ⊢; tauto
    · rw [← heq_set]; ext u; simp [or_comm, or_left_comm]
  · refine ⟨reversePiece Q, P, h4.symm, ?_, ?_, ?_, fun e => by rw [heu_PQ e, reversePiece_edgeSet, or_comm]⟩
    · simp only [reversePiece, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false] at hnd_PQ ⊢; tauto
    · simp only [reversePiece]; rw [← heq_set]; ext u; simp [or_comm, or_left_comm]
    · rw [reversePiece_edgeSet]; exact hdisjPQ.symm

/-- Helper: given a 3-piece list `L` with `endCount L a = 2` and `endCount L x = 1` for 4 distinct
vertices `{x0, x1, x2, x3}` (`a ∉ {x0, x1, x2, x3}`), orient them as `A1` (`snd = a`), `A2`
(`snd = a`), and `A3` so `[A1.fst, A2.fst, A3.fst, A3.snd]` is a permutation of `{x0, x1, x2, x3}`! -/
private lemma orient_three_pieces_s1 {α : Type*} [DecidableEq α] {G : SimpleGraph α}
    (L : List (PathPiece G)) (hlen : L.length = 3)
    {a x0 x1 x2 x3 : α} (hnd5 : [a, x0, x1, x2, x3].Nodup)
    (heca : endCount L a = 2)
    (hec1 : ∀ x ∈ ({x0, x1, x2, x3} : Finset α), endCount L x = 1)
    (hpd : PairwiseEdgeDisj L) :
    ∃ (A1 A2 A3 : PathPiece G),
      A1.snd = a ∧ A2.snd = a ∧
      [A1.fst, A2.fst, A3.fst, A3.snd].Nodup ∧
      ({A1.fst, A2.fst, A3.fst, A3.snd} : Finset α) = {x0, x1, x2, x3} ∧
      Disjoint A1.walk.toSubgraph.edgeSet A2.walk.toSubgraph.edgeSet ∧
      Disjoint A1.walk.toSubgraph.edgeSet A3.walk.toSubgraph.edgeSet ∧
      Disjoint A2.walk.toSubgraph.edgeSet A3.walk.toSubgraph.edgeSet ∧
      (∀ e, e ∈ edgeUnion L ↔ e ∈ A1.walk.toSubgraph.edgeSet ∨ e ∈ A2.walk.toSubgraph.edgeSet ∨
        e ∈ A3.walk.toSubgraph.edgeSet) ∧
      (∀ (v : α), (∃ i : Fin L.length, v ∉ (L.get i).walk.support) →
        v ∉ A1.walk.support ∨ v ∉ A2.walk.support ∨ v ∉ A3.walk.support) := by
  rcases L with _ | ⟨P, _ | ⟨Q, _ | ⟨R, _ | _⟩⟩⟩ <;> simp at hlen
  have hpd' : Disjoint P.walk.toSubgraph.edgeSet Q.walk.toSubgraph.edgeSet ∧
      Disjoint P.walk.toSubgraph.edgeSet R.walk.toSubgraph.edgeSet ∧
      Disjoint Q.walk.toSubgraph.edgeSet R.walk.toSubgraph.edgeSet := by
    have h1 := List.pairwise_cons.mp hpd
    have h2 := List.pairwise_cons.mp h1.2
    exact ⟨h1.1 Q List.mem_cons_self, h1.1 R (List.mem_cons_of_mem _ List.mem_cons_self), h2.1 R List.mem_cons_self⟩
  have hpa : (a = P.fst ∨ a = P.snd) ∧ (a = Q.fst ∨ a = Q.snd) ∨
      (a = P.fst ∨ a = P.snd) ∧ (a = R.fst ∨ a = R.snd) ∨
      (a = Q.fst ∨ a = Q.snd) ∧ (a = R.fst ∨ a = R.snd) := by
    simp only [endCount, List.countP_cons, List.countP_nil, decide_eq_true_eq] at heca
    by_cases hp : a = P.fst ∨ a = P.snd <;> by_cases hq : a = Q.fst ∨ a = Q.snd <;>
      by_cases hr : a = R.fst ∨ a = R.snd <;> simp_all
  have hfinish : ∀ (X1 X2 X3 : PathPiece G),
      (a = X1.fst ∨ a = X1.snd) → (a = X2.fst ∨ a = X2.snd) →
      Disjoint X1.walk.toSubgraph.edgeSet X2.walk.toSubgraph.edgeSet →
      Disjoint X1.walk.toSubgraph.edgeSet X3.walk.toSubgraph.edgeSet →
      Disjoint X2.walk.toSubgraph.edgeSet X3.walk.toSubgraph.edgeSet →
      (∀ e, e ∈ edgeUnion [P, Q, R] ↔ e ∈ X1.walk.toSubgraph.edgeSet ∨ e ∈ X2.walk.toSubgraph.edgeSet ∨ e ∈ X3.walk.toSubgraph.edgeSet) →
      (∀ x, endCount [X1, X2, X3] x = endCount [P, Q, R] x) →
      (∀ v, (∃ i : Fin ([P, Q, R] : List (PathPiece G)).length, v ∉ ([P, Q, R].get i).walk.support) →
        v ∉ X1.walk.support ∨ v ∉ X2.walk.support ∨ v ∉ X3.walk.support) →
      ∃ (A1 A2 A3 : PathPiece G),
        A1.snd = a ∧ A2.snd = a ∧
        [A1.fst, A2.fst, A3.fst, A3.snd].Nodup ∧
        ({A1.fst, A2.fst, A3.fst, A3.snd} : Finset α) = {x0, x1, x2, x3} ∧
        Disjoint A1.walk.toSubgraph.edgeSet A2.walk.toSubgraph.edgeSet ∧
        Disjoint A1.walk.toSubgraph.edgeSet A3.walk.toSubgraph.edgeSet ∧
        Disjoint A2.walk.toSubgraph.edgeSet A3.walk.toSubgraph.edgeSet ∧
        (∀ e, e ∈ edgeUnion [P, Q, R] ↔ e ∈ A1.walk.toSubgraph.edgeSet ∨ e ∈ A2.walk.toSubgraph.edgeSet ∨ e ∈ A3.walk.toSubgraph.edgeSet) ∧
        (∀ (v : α), (∃ i : Fin ([P, Q, R] : List (PathPiece G)).length, v ∉ ([P, Q, R].get i).walk.support) →
          v ∉ A1.walk.support ∨ v ∉ A2.walk.support ∨ v ∉ A3.walk.support) := by
    intro X1 X2 X3 ha1 ha2 hd12 hd13 hd23 heu hec_eq hmiss
    let A1 : PathPiece G := if X1.snd = a then X1 else reversePiece X1
    let A2 : PathPiece G := if X2.snd = a then X2 else reversePiece X2
    have hA1s : A1.snd = a := by
      dsimp only [A1]; split_ifs with h; exact h
      rcases ha1 with h1 | h2; exact h1.symm; exact absurd h2.symm h
    have hA2s : A2.snd = a := by
      dsimp only [A2]; split_ifs with h; exact h
      rcases ha2 with h1 | h2; exact h1.symm; exact absurd h2.symm h
    have hA1e : A1.walk.toSubgraph.edgeSet = X1.walk.toSubgraph.edgeSet := by
      by_cases h : X1.snd = a
      · have h1 : A1 = X1 := if_pos h; rw [h1]
      · have h1 : A1 = reversePiece X1 := if_neg h; rw [h1]; exact reversePiece_edgeSet X1
    have hA2e : A2.walk.toSubgraph.edgeSet = X2.walk.toSubgraph.edgeSet := by
      by_cases h : X2.snd = a
      · have h2 : A2 = X2 := if_pos h; rw [h2]
      · have h2 : A2 = reversePiece X2 := if_neg h; rw [h2]; exact reversePiece_edgeSet X2
    have hA1supp : ∀ v, v ∈ A1.walk.support ↔ v ∈ X1.walk.support := fun v => by
      by_cases h : X1.snd = a
      · have h1 : A1 = X1 := if_pos h; rw [h1]
      · have h1 : A1 = reversePiece X1 := if_neg h; rw [h1]; exact reversePiece_support X1 v
    have hA2supp : ∀ v, v ∈ A2.walk.support ↔ v ∈ X2.walk.support := fun v => by
      by_cases h : X2.snd = a
      · have h2 : A2 = X2 := if_pos h; rw [h2]
      · have h2 : A2 = reversePiece X2 := if_neg h; rw [h2]; exact reversePiece_support X2 v
    have hec_A : ∀ x, endCount [A1, A2, X3] x = endCount [P, Q, R] x := fun x => by
      rw [← hec_eq x]
      have h1 : (x = A1.fst ∨ x = A1.snd) ↔ (x = X1.fst ∨ x = X1.snd) := by
        by_cases h : X1.snd = a <;> simp [A1, h, reversePiece, or_comm]
      have h2 : (x = A2.fst ∨ x = A2.snd) ↔ (x = X2.fst ∨ x = X2.snd) := by
        by_cases h : X2.snd = a <;> simp [A2, h, reversePiece, or_comm]
      simp only [endCount, List.countP_cons, List.countP_nil, decide_eq_true_eq]
      rw [if_congr h1 rfl rfl, if_congr h2 rfl rfl]
    have ha_not4 : a ∉ ({x0, x1, x2, x3} : Finset α) := by
      have := (List.nodup_cons.mp hnd5).1; simpa using this
    have hsub : ({x0, x1, x2, x3} : Finset α) ⊆ {A1.fst, A2.fst, X3.fst, X3.snd} := by
      intro x hx
      have hxa : x ≠ a := fun h => ha_not4 (h ▸ hx)
      have hpos : 0 < endCount [A1, A2, X3] x := by rw [hec_A x, hec1 x hx]; omega
      simp only [endCount, List.countP_cons, List.countP_nil, decide_eq_true_eq, hA1s, hA2s] at hpos
      simp only [Finset.mem_insert, Finset.mem_singleton]
      by_contra hnot; push Not at hnot
      simp [hxa, hnot.1, hnot.2.1, hnot.2.2.1, hnot.2.2.2] at hpos
    have hcard4 : ({x0, x1, x2, x3} : Finset α).card = 4 := by
      have := List.toFinset_card_of_nodup (List.nodup_cons.mp hnd5).2; simpa using this
    have hcard_le4 : ({A1.fst, A2.fst, X3.fst, X3.snd} : Finset α).card ≤ 4 := by
      calc ({A1.fst, A2.fst, X3.fst, X3.snd} : Finset α).card
        _ ≤ ({A2.fst, X3.fst, X3.snd} : Finset α).card + 1 := Finset.card_insert_le _ _
        _ ≤ ({X3.fst, X3.snd} : Finset α).card + 2 := by have := Finset.card_insert_le A2.fst {X3.fst, X3.snd}; omega
        _ ≤ ({X3.snd} : Finset α).card + 3 := by have := Finset.card_insert_le X3.fst {X3.snd}; omega
        _ = 4 := by simp
    have heq_set : ({A1.fst, A2.fst, X3.fst, X3.snd} : Finset α) = {x0, x1, x2, x3} :=
      (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
    have hnd4 : [A1.fst, A2.fst, X3.fst, X3.snd].Nodup := nodup_four_of_card_eq (heq_set ▸ hcard4)
    refine ⟨A1, A2, X3, hA1s, hA2s, hnd4, heq_set, by rw [hA1e, hA2e]; exact hd12,
      by rw [hA1e]; exact hd13, by rw [hA2e]; exact hd23,
      fun e => by rw [hA1e, hA2e]; exact heu e,
      fun v hv => by
        rcases hmiss v hv with h | h | h
        · exact Or.inl (fun hm => h ((hA1supp v).mp hm))
        · exact Or.inr (Or.inl (fun hm => h ((hA2supp v).mp hm)))
        · exact Or.inr (Or.inr h)⟩
  rcases hpa with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact hfinish P Q R h1 h2 hpd'.1 hpd'.2.1 hpd'.2.2
      (fun e => by simp [edgeUnion]) (fun _ => rfl)
      (fun v ⟨i, hi⟩ => by
        fin_cases i
        · exact Or.inl hi
        · exact Or.inr (Or.inl hi)
        · exact Or.inr (Or.inr hi))
  · exact hfinish P R Q h1 h2 hpd'.2.1 hpd'.1 hpd'.2.2.symm
      (fun e => by simp [edgeUnion]; tauto)
      (fun x => by simp only [endCount, List.countP_cons, List.countP_nil]; omega)
      (fun v ⟨i, hi⟩ => by
        fin_cases i
        · exact Or.inl hi
        · exact Or.inr (Or.inr hi)
        · exact Or.inr (Or.inl hi))
  · exact hfinish Q R P h1 h2 hpd'.2.2 hpd'.1.symm hpd'.2.1.symm
      (fun e => by simp [edgeUnion]; tauto)
      (fun x => by simp only [endCount, List.countP_cons, List.countP_nil]; omega)
      (fun v ⟨i, hi⟩ => by
        fin_cases i
        · exact Or.inr (Or.inr hi)
        · exact Or.inl hi
        · exact Or.inr (Or.inl hi))

/-- Case 1 of `pTree_at_two_univ_g5_card9`: three universal vertices `{u₁, u₂, r₃}` → `Template 4`. -/
private lemma pTree_two_univ_three_univ {W : Type*} [Fintype W] [DecidableEq W]
    (B : SimpleGraph W) [DecidableRel B.Adj]
    (hcard : Fintype.card W = 9) (y : W) (hy_odd : Odd (B.degree y))
    (t : W → ℕ) (ht0 : ∀ v : W, v ≠ y → t v = 0)
    (u₁ u₂ r₃ w₀ r₄ o₁ o₂ o₃ : W)
    (hu12 : u₁ ≠ u₂) (hu1y : u₁ ≠ y) (hu2y : u₂ ≠ y)
    (hu1_adj : ∀ v : W, v ≠ u₁ → B.Adj u₁ v)
    (hu2_adj : ∀ v : W, v ≠ u₂ → B.Adj u₂ v)
    (hr3_adj : ∀ v : W, v ≠ r₃ → B.Adj r₃ v)
    (hu1E : u₁ ∈ C1OrderedEvenMatching.evenVerts B)
    (hu2E : u₂ ∈ C1OrderedEvenMatching.evenVerts B)
    (hr3E : r₃ ∈ C1OrderedEvenMatching.evenVerts B)
    (hw0E : w₀ ∈ C1OrderedEvenMatching.evenVerts B)
    (hr4E : r₄ ∈ C1OrderedEvenMatching.evenVerts B)
    (hE3_eq : ((C1OrderedEvenMatching.evenVerts B).erase u₁).erase u₂ = {w₀, r₄, r₃})
    (hO4_eq : Finset.univ \ C1OrderedEvenMatching.evenVerts B = {y, o₁, o₂, o₃})
    (ho12 : o₁ ≠ o₂) (ho13 : o₁ ≠ o₃) (ho23 : o₂ ≠ o₃)
    (ho_ney : o₁ ≠ y ∧ o₂ ≠ y ∧ o₃ ≠ y)
    (ho_odd : Odd (B.degree o₁) ∧ Odd (B.degree o₂) ∧ Odd (B.degree o₃))
    (hy_adj_odd : ∀ v : W, v ≠ y → Odd (B.degree v) → B.Adj y v)
    (hw0_ev : Even (B.degree w₀)) (hw0_nadj : ¬ B.Adj y w₀)
    (hw0_r4 : w₀ ≠ r₄) (hr3_ne_w0 : r₃ ≠ w₀) (hr4_r3 : r₄ ≠ r₃)
    (hr3_u1 : r₃ ≠ u₁) (hr3_u2 : r₃ ≠ u₂)
    (hw0_u1 : w₀ ≠ u₁) (hw0_u2 : w₀ ≠ u₂)
    (hr4_u1 : r₄ ≠ u₁) (hr4_u2 : r₄ ≠ u₂) :
    ∃ L : List (PathPiece B),
      IsPathListDecomp B L ∧
      (∑ v ∈ Finset.univ.erase y, Nat.dist (endCount L v) (t v)) + 1 ≤ 9 ∧
      endCount L y + ∑ v ∈ Finset.univ.erase y, Nat.dist (endCount L v) (t v) ≤ 10 := by
  classical
  let E3 := ((C1OrderedEvenMatching.evenVerts B).erase u₁).erase u₂
  let O4 := Finset.univ \ C1OrderedEvenMatching.evenVerts B
  have hE3_eq' : E3 = {w₀, r₄, r₃} := hE3_eq
  have hO4_eq' : O4 = {y, o₁, o₂, o₃} := hO4_eq
  have hyO4 : y ∈ O4 := by rw [hO4_eq']; simp
  have ho1O4 : o₁ ∈ O4 := by rw [hO4_eq']; simp
  have ho2O4 : o₂ ∈ O4 := by rw [hO4_eq']; simp
  have ho3O4 : o₃ ∈ O4 := by rw [hO4_eq']; simp
  have hO_odd : ∀ v ∈ O4, Odd (B.degree v) := fun v hv => by
    have hne : ¬ Even (B.degree v) := fun h => (Finset.mem_sdiff.mp hv).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ v, h⟩)
    exact Nat.not_even_iff_odd.mp hne
  have hdisj_EO : ∀ a ∈ C1OrderedEvenMatching.evenVerts B, ∀ b ∈ O4, a ≠ b :=
    fun a ha b hb h => (Finset.mem_sdiff.mp hb).2 (h ▸ ha)
  have hr3_y : r₃ ≠ y := hdisj_EO _ hr3E _ hyO4
  have hy_r4 : B.Adj y r₄ := by
    by_contra hnr4
    have hsub : B.neighborFinset y ⊆ {u₁, u₂, r₃, o₁, o₂, o₃} := by
      intro v hv
      have hyv : B.Adj y v := (mem_neighborFinset B y v).mp hv
      have hvy : v ≠ y := hyv.ne.symm
      by_cases hvE : v ∈ C1OrderedEvenMatching.evenVerts B
      · by_cases h1 : v = u₁; · simp [h1]
        by_cases h2 : v = u₂; · simp [h2]
        have hvE3 : v ∈ E3 := Finset.mem_erase.mpr ⟨h2, Finset.mem_erase.mpr ⟨h1, hvE⟩⟩
        rw [hE3_eq'] at hvE3; simp only [Finset.mem_insert, Finset.mem_singleton] at hvE3
        rcases hvE3 with rfl | rfl | rfl
        · exact absurd hyv hw0_nadj
        · exact absurd hyv hnr4
        · simp
      · have hvO : v ∈ O4 := Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hvE⟩
        rw [hO4_eq'] at hvO; simp only [Finset.mem_insert, Finset.mem_singleton] at hvO
        rcases hvO with rfl | rfl | rfl | rfl
        · exact absurd rfl hvy
        · simp
        · simp
        · simp
    have hge6 : ({u₁, u₂, r₃, o₁, o₂, o₃} : Finset W) ⊆ B.neighborFinset y := by
      intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rw [mem_neighborFinset]
      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
      · exact (hu1_adj y hu1y.symm).symm
      · exact (hu2_adj y hu2y.symm).symm
      · exact (hr3_adj y hr3_y.symm).symm
      · exact hy_adj_odd v ho_ney.1 ho_odd.1
      · exact hy_adj_odd v ho_ney.2.1 ho_odd.2.1
      · exact hy_adj_odd v ho_ney.2.2 ho_odd.2.2
    have hEq6 : B.neighborFinset y = {u₁, u₂, r₃, o₁, o₂, o₃} := Finset.Subset.antisymm hsub hge6
    have h6_nd : [u₁, u₂, r₃, o₁, o₂, o₃].Nodup := by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil, not_or, and_true]
      refine ⟨⟨hu12, hr3_u1.symm, hdisj_EO _ hu1E _ ho1O4,
          hdisj_EO _ hu1E _ ho2O4, hdisj_EO _ hu1E _ ho3O4⟩,
        ⟨hr3_u2.symm, hdisj_EO _ hu2E _ ho1O4,
          hdisj_EO _ hu2E _ ho2O4, hdisj_EO _ hu2E _ ho3O4⟩,
        ⟨hdisj_EO _ hr3E _ ho1O4,
          hdisj_EO _ hr3E _ ho2O4, hdisj_EO _ hr3E _ ho3O4⟩,
        ⟨ho12, ho13⟩, ⟨ho23, not_false⟩⟩
    have hd6 : B.degree y = 6 := by
      rw [← B.card_neighborFinset_eq_degree, hEq6]
      have := List.toFinset_card_of_nodup h6_nd; simpa using this
    rcases hy_odd with ⟨m, hm⟩; omega
  let S5 : Finset W := {o₁, o₂, o₃, w₀, r₄}
  let G5 := B.induce (S5 : Set W)
  have hS5_not : ∀ x ∈ S5, x ≠ y ∧ x ≠ r₃ ∧ x ≠ u₁ ∧ x ≠ u₂ := by
    intro x hx; simp only [S5, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact ⟨ho_ney.1, (hdisj_EO _ hr3E _ ho1O4).symm,
             (hdisj_EO _ hu1E _ ho1O4).symm, (hdisj_EO _ hu2E _ ho1O4).symm⟩
    · exact ⟨ho_ney.2.1, (hdisj_EO _ hr3E _ ho2O4).symm,
             (hdisj_EO _ hu1E _ ho2O4).symm, (hdisj_EO _ hu2E _ ho2O4).symm⟩
    · exact ⟨ho_ney.2.2, (hdisj_EO _ hr3E _ ho3O4).symm,
             (hdisj_EO _ hu1E _ ho3O4).symm, (hdisj_EO _ hu2E _ ho3O4).symm⟩
    · exact ⟨hdisj_EO _ hw0E _ hyO4, hr3_ne_w0.symm, hw0_u1, hw0_u2⟩
    · exact ⟨hdisj_EO _ hr4E _ hyO4, hr4_r3, hr4_u1, hr4_u2⟩
  have hG5_deg : ∀ (v : {x : W // x ∈ (S5 : Set W)}),
      G5.degree v + (if v.1 = w₀ then 3 else 4) = B.degree v.1 := by
    intro v
    have hv5_mem : v.1 ∈ S5 := Finset.mem_coe.mp v.2
    have hv_ne := hS5_not v.1 hv5_mem
    rw [← G5.card_neighborFinset_eq_degree, ← B.card_neighborFinset_eq_degree]
    have hnb_split : (G5.neighborFinset v).card = ((B.neighborFinset v.1) ∩ S5).card := by
      refine Finset.card_bij (fun x _ => x.1) ?_ (fun _ _ _ _ h => Subtype.ext h) ?_
      · intro x hx; exact Finset.mem_inter.mpr ⟨(mem_neighborFinset B v.1 x.1).mpr ((mem_neighborFinset G5 v x).mp hx), Finset.mem_coe.mp x.2⟩
      · intro z hz; rcases Finset.mem_inter.mp hz with ⟨hzN, hzS⟩
        exact ⟨⟨z, Finset.mem_coe.mpr hzS⟩, (mem_neighborFinset G5 v ⟨z, Finset.mem_coe.mpr hzS⟩).mpr ((mem_neighborFinset B v.1 z).mp hzN), rfl⟩
    have hcomp_eq : (B.neighborFinset v.1) \ S5 = if v.1 = w₀ then {r₃, u₁, u₂} else {y, r₃, u₁, u₂} := by
      ext z; simp only [Finset.mem_sdiff, mem_neighborFinset]
      have hcomp_univ : ∀ a : W, a ∉ S5 ↔ a = y ∨ a = r₃ ∨ a = u₁ ∨ a = u₂ := fun a => by
        constructor
        · intro ha
          by_cases haE : a ∈ C1OrderedEvenMatching.evenVerts B
          · by_cases h1 : a = u₁; · exact Or.inr (Or.inr (Or.inl h1))
            by_cases h2 : a = u₂; · exact Or.inr (Or.inr (Or.inr h2))
            have haE3 : a ∈ E3 := Finset.mem_erase.mpr ⟨h2, Finset.mem_erase.mpr ⟨h1, haE⟩⟩
            rw [hE3_eq'] at haE3; simp only [Finset.mem_insert, Finset.mem_singleton] at haE3
            rcases haE3 with rfl | rfl | rfl
            · exact absurd (by simp [S5]) ha
            · exact absurd (by simp [S5]) ha
            · exact Or.inr (Or.inl rfl)
          · have haO : a ∈ O4 := Finset.mem_sdiff.mpr ⟨Finset.mem_univ a, haE⟩
            rw [hO4_eq'] at haO; simp only [Finset.mem_insert, Finset.mem_singleton] at haO
            rcases haO with rfl | rfl | rfl | rfl
            · exact Or.inl rfl
            · exact absurd (by simp [S5]) ha
            · exact absurd (by simp [S5]) ha
            · exact absurd (by simp [S5]) ha
        · rintro (rfl | rfl | rfl | rfl) hm
          · exact (hS5_not a hm).1 rfl
          · exact (hS5_not a hm).2.1 rfl
          · exact (hS5_not a hm).2.2.1 rfl
          · exact (hS5_not a hm).2.2.2 rfl
      rw [hcomp_univ z]
      split_ifs with hvw
      · simp only [Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨hadj, rfl | rfl | rfl | rfl⟩
          · exact absurd (hvw ▸ hadj.symm) hw0_nadj
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr rfl)
        · rintro (rfl | rfl | rfl)
          · exact ⟨(hr3_adj v.1 hv_ne.2.1).symm, Or.inr (Or.inl rfl)⟩
          · exact ⟨(hu1_adj v.1 hv_ne.2.2.1).symm, Or.inr (Or.inr (Or.inl rfl))⟩
          · exact ⟨(hu2_adj v.1 hv_ne.2.2.2).symm, Or.inr (Or.inr (Or.inr rfl))⟩
      · simp only [Finset.mem_insert, Finset.mem_singleton]
        constructor
        · exact And.right
        · rintro (rfl | rfl | rfl | rfl)
          · refine ⟨?_, Or.inl rfl⟩
            simp only [S5, Finset.mem_insert, Finset.mem_singleton] at hv5_mem
            rcases hv5_mem with h | h | h | h | h
            · exact (h ▸ hy_adj_odd o₁ ho_ney.1 ho_odd.1).symm
            · exact (h ▸ hy_adj_odd o₂ ho_ney.2.1 ho_odd.2.1).symm
            · exact (h ▸ hy_adj_odd o₃ ho_ney.2.2 ho_odd.2.2).symm
            · exact absurd h hvw
            · exact (h ▸ hy_r4).symm
          · exact ⟨(hr3_adj v.1 hv_ne.2.1).symm, Or.inr (Or.inl rfl)⟩
          · exact ⟨(hu1_adj v.1 hv_ne.2.2.1).symm, Or.inr (Or.inr (Or.inl rfl))⟩
          · exact ⟨(hu2_adj v.1 hv_ne.2.2.2).symm, Or.inr (Or.inr (Or.inr rfl))⟩
    have hcard_part := Finset.card_sdiff_add_card_inter (B.neighborFinset v.1) S5
    rw [hnb_split, ← hcard_part, hcomp_eq]
    split_ifs
    · rw [Finset.card_insert_of_notMem (by simp [hr3_u1, hr3_u2]), Finset.card_pair hu12]; omega
    · rw [Finset.card_insert_of_notMem (by simp [hr3_y.symm, hu1y.symm, hu2y.symm]),
        Finset.card_insert_of_notMem (by simp [hr3_u1, hr3_u2]), Finset.card_pair hu12]; omega
  let vr4 : {x : W // x ∈ (S5 : Set W)} := ⟨r₄, Finset.mem_coe.mpr (by simp [S5])⟩
  let vw0 : {x : W // x ∈ (S5 : Set W)} := ⟨w₀, Finset.mem_coe.mpr (by simp [S5])⟩
  let vo1 : {x : W // x ∈ (S5 : Set W)} := ⟨o₁, Finset.mem_coe.mpr (by simp [S5])⟩
  let vo2 : {x : W // x ∈ (S5 : Set W)} := ⟨o₂, Finset.mem_coe.mpr (by simp [S5])⟩
  let vo3 : {x : W // x ∈ (S5 : Set W)} := ⟨o₃, Finset.mem_coe.mpr (by simp [S5])⟩
  have hG5_odd : ∀ v ∈ ({vw0, vo1, vo2, vo3} : Finset {x : W // x ∈ (S5 : Set W)}), Odd (G5.degree v) := by
    intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    have hd := hG5_deg v
    rcases hv with rfl | rfl | rfl | rfl
    · have hd' : G5.degree vw0 + 3 = B.degree w₀ := by
        simpa [vw0] using hd
      rcases hw0_ev with ⟨k, hk⟩; exact ⟨k - 2, by omega⟩
    · have hne : o₁ ≠ w₀ := (hdisj_EO _ hw0E _ ho1O4).symm
      have hd' : G5.degree vo1 + 4 = B.degree o₁ := by
        simpa [vo1, hne] using hd
      rcases ho_odd.1 with ⟨k, hk⟩; exact ⟨k - 2, by omega⟩
    · have hne : o₂ ≠ w₀ := (hdisj_EO _ hw0E _ ho2O4).symm
      have hd' : G5.degree vo2 + 4 = B.degree o₂ := by
        simpa [vo2, hne] using hd
      rcases ho_odd.2.1 with ⟨k, hk⟩; exact ⟨k - 2, by omega⟩
    · have hne : o₃ ≠ w₀ := (hdisj_EO _ hw0E _ ho3O4).symm
      have hd' : G5.degree vo3 + 4 = B.degree o₃ := by
        simpa [vo3, hne] using hd
      rcases ho_odd.2.2 with ⟨k, hk⟩; exact ⟨k - 2, by omega⟩
  have hG5_r4_ev : Even (G5.degree vr4) := by
    have hd' : G5.degree vr4 + 4 = B.degree r₄ := by
      simpa [vr4, hw0_r4.symm] using hG5_deg vr4
    rcases (Finset.mem_filter.mp hr4E).2 with ⟨k, hk⟩; exact ⟨k - 2, by omega⟩
  have hG5_ev_sub : C1OrderedEvenMatching.evenVerts G5 ⊆ {vr4} := by
    intro v hv
    have hve := (Finset.mem_filter.mp hv).2
    have hv5 : v.1 ∈ S5 := Finset.mem_coe.mp v.2
    simp only [S5, Finset.mem_insert, Finset.mem_singleton] at hv5
    rcases hv5 with h | h | h | h | h
    · have heq : v = vo1 := Subtype.ext h
      exact absurd (heq ▸ hve) (Nat.not_even_iff_odd.mpr (hG5_odd vo1 (by simp)))
    · have heq : v = vo2 := Subtype.ext h
      exact absurd (heq ▸ hve) (Nat.not_even_iff_odd.mpr (hG5_odd vo2 (by simp)))
    · have heq : v = vo3 := Subtype.ext h
      exact absurd (heq ▸ hve) (Nat.not_even_iff_odd.mpr (hG5_odd vo3 (by simp)))
    · have heq : v = vw0 := Subtype.ext h
      exact absurd (heq ▸ hve) (Nat.not_even_iff_odd.mpr (hG5_odd vw0 (by simp)))
    · exact Finset.mem_singleton.mpr (Subtype.ext h)
  have hHC5 : HalfClean G5 :=
    Erdos583.T2EvenG4PTree.halfClean_of_evenVerts_card_le_two G5
      ((Finset.card_le_card hG5_ev_sub).trans (by simp))
  obtain ⟨L5, hcl5, hhalf5⟩ := hHC5 {vr4} (fun v hv => (Finset.mem_singleton.mp hv) ▸ hG5_r4_ev)
  have hec5_r4 : endCount L5 vr4 = 0 := by
    rcases hcl5.2.2 vr4 hG5_r4_ev with h0 | h2
    · exact h0
    · exfalso
      have hm : vr4 ∈ ({vr4} : Finset _) ∩ evenSupport G5 L5 :=
        Finset.mem_inter.mpr ⟨Finset.mem_singleton_self _, mem_evenSupport.mpr ⟨hG5_r4_ev, h2⟩⟩
      have h1 : 1 ≤ (({vr4} : Finset _) ∩ evenSupport G5 L5).card := Finset.card_pos.mpr ⟨vr4, hm⟩
      rw [Finset.card_singleton] at hhalf5; omega
  have hnd4_G5 : [vw0, vo1, vo2, vo3].Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil, not_or,
      Subtype.ext_iff, vw0, vo1, vo2, vo3, and_true]
    exact ⟨⟨hdisj_EO _ hw0E _ ho1O4, hdisj_EO _ hw0E _ ho2O4,
            hdisj_EO _ hw0E _ ho3O4⟩, ⟨ho12, ho13⟩, ⟨ho23, not_false⟩⟩
  have hL5_len : L5.length = 2 := by
    have hsum := C5BlockReduction.sum_endCount_eq_two_mul_length L5
    have huniv5 : (Finset.univ : Finset {x : W // x ∈ (S5 : Set W)}) = {vr4, vw0, vo1, vo2, vo3} := by
      ext v; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff, Subtype.ext_iff,
        vr4, vw0, vo1, vo2, vo3]
      have hv5 : v.1 ∈ S5 := Finset.mem_coe.mp v.2
      simp only [S5, Finset.mem_insert, Finset.mem_singleton] at hv5
      rcases hv5 with h | h | h | h | h <;> simp [h]
    have h4 : ∑ v ∈ ({vw0, vo1, vo2, vo3} : Finset _), endCount L5 v = 4 := by
      rw [Finset.sum_congr rfl (fun v hv => hcl5.2.1 v (hG5_odd v hv)), Finset.sum_const, smul_eq_mul, mul_one]
      have := List.toFinset_card_of_nodup hnd4_G5; simpa using this
    have hr4_not4 : vr4 ∉ ({vw0, vo1, vo2, vo3} : Finset _) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff, vr4, vw0, vo1, vo2, vo3, not_or]
      exact ⟨hw0_r4.symm, hdisj_EO _ hr4E _ ho1O4, hdisj_EO _ hr4E _ ho2O4, hdisj_EO _ hr4E _ ho3O4⟩
    rw [huniv5, Finset.sum_insert hr4_not4, hec5_r4, zero_add, h4] at hsum; omega
  obtain ⟨A5, B5, hA5f, hnd_AB, hset_AB, hdisj_AB, heu_AB⟩ :=
    orient_two_pieces_four_ends L5 hL5_len hnd4_G5 (fun v hv => hcl5.2.1 v (hG5_odd v hv)) hcl5.1.1
  let p1 := A5.snd.1; let p2 := B5.fst.1; let p3 := B5.snd.1
  have hp_in_O3 : p1 ∈ ({o₁, o₂, o₃} : Finset W) ∧ p2 ∈ ({o₁, o₂, o₃} : Finset W) ∧ p3 ∈ ({o₁, o₂, o₃} : Finset W) := by
    have hmem_s : ∀ u : {x : W // x ∈ (S5 : Set W)}, u ∈ ({A5.fst, A5.snd, B5.fst, B5.snd} : Finset _) →
        u ≠ vw0 → u.1 ∈ ({o₁, o₂, o₃} : Finset W) := fun u hu hne => by
      rw [hset_AB] at hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl | rfl | rfl
      · exact absurd rfl hne
      · simp [vo1]
      · simp [vo2]
      · simp [vo3]
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd_AB
    rw [hA5f] at hnd_AB
    exact ⟨hmem_s A5.snd (by simp) (fun h => hnd_AB.1.1 h.symm),
      hmem_s B5.fst (by simp) (fun h => hnd_AB.1.2.1 h.symm),
      hmem_s B5.snd (by simp) (fun h => hnd_AB.1.2.2 h.symm)⟩
  have hp_O4 : p1 ∈ O4 ∧ p2 ∈ O4 ∧ p3 ∈ O4 :=
    ⟨by rw [hO4_eq']; simp [hp_in_O3.1], by rw [hO4_eq']; simp [hp_in_O3.2.1], by rw [hO4_eq']; simp [hp_in_O3.2.2]⟩
  have hp_ney : p1 ≠ y ∧ p2 ≠ y ∧ p3 ≠ y := by
    have h1 := hp_in_O3.1; have h2 := hp_in_O3.2.1; have h3 := hp_in_O3.2.2
    simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2 h3
    exact ⟨by rcases h1 with h | h | h <;> rw [h] <;> [exact ho_ney.1; exact ho_ney.2.1; exact ho_ney.2.2],
           by rcases h2 with h | h | h <;> rw [h] <;> [exact ho_ney.1; exact ho_ney.2.1; exact ho_ney.2.2],
           by rcases h3 with h | h | h <;> rw [h] <;> [exact ho_ney.1; exact ho_ney.2.1; exact ho_ney.2.2]⟩
  have hnd9 : [y, p1, p2, p3, w₀, r₄, r₃, u₁, u₂].Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, Subtype.ext_iff] at hnd_AB
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil, not_or, and_true]
    refine ⟨⟨hp_ney.1.symm, hp_ney.2.1.symm, hp_ney.2.2.symm, (hdisj_EO _ hw0E _ hyO4).symm,
        (hdisj_EO _ hr4E _ hyO4).symm, hr3_y.symm, hu1y.symm, hu2y.symm⟩,
      ⟨hnd_AB.2.1.1, hnd_AB.2.1.2, (hdisj_EO _ hw0E _ hp_O4.1).symm, (hdisj_EO _ hr4E _ hp_O4.1).symm,
        (hdisj_EO _ hr3E _ hp_O4.1).symm, (hdisj_EO _ hu1E _ hp_O4.1).symm, (hdisj_EO _ hu2E _ hp_O4.1).symm⟩,
      ⟨hnd_AB.2.2.1, (hdisj_EO _ hw0E _ hp_O4.2.1).symm, (hdisj_EO _ hr4E _ hp_O4.2.1).symm,
        (hdisj_EO _ hr3E _ hp_O4.2.1).symm, (hdisj_EO _ hu1E _ hp_O4.2.1).symm, (hdisj_EO _ hu2E _ hp_O4.2.1).symm⟩,
      ⟨(hdisj_EO _ hw0E _ hp_O4.2.2).symm, (hdisj_EO _ hr4E _ hp_O4.2.2).symm,
        (hdisj_EO _ hr3E _ hp_O4.2.2).symm, (hdisj_EO _ hu1E _ hp_O4.2.2).symm, (hdisj_EO _ hu2E _ hp_O4.2.2).symm⟩,
      ⟨hw0_r4, hr3_ne_w0.symm, hw0_u1, hw0_u2⟩, ⟨hr4_r3, hr4_u1, hr4_u2⟩, ⟨hr3_u1, hr3_u2⟩, ⟨hu12, not_false⟩⟩
  let eqv : Fin 9 ≃ W := fin9EquivOfList hcard [y, p1, p2, p3, w₀, r₄, r₃, u₁, u₂] rfl hnd9
  let G := B.comap eqv
  let emb : G5 →g G :=
    { toFun := fun v => eqv.symm v.1
      map_rel' := fun {a b} hab => by change B.Adj (eqv (eqv.symm a.1)) (eqv (eqv.symm b.1)); simpa [G5] using hab }
  have hemb_inj : Function.Injective emb := fun a b hab => Subtype.ext (eqv.symm.injective hab)
  let P1 : PathPiece G := PathPiece.map emb hemb_inj A5
  let P2 : PathPiece G := PathPiece.map emb hemb_inj B5
  have hP12_disj : Disjoint P1.walk.toSubgraph.edgeSet P2.walk.toSubgraph.edgeSet := by
    rw [Set.disjoint_left]; intro e he1 he2
    rcases (by simpa [P1, PathPiece.map] using he1 : e ∈ Sym2.map emb '' A5.walk.toSubgraph.edgeSet) with ⟨e1, h1', rfl⟩
    rcases (by simpa [P2, PathPiece.map] using he2 : Sym2.map emb e1 ∈ Sym2.map emb '' B5.walk.toSubgraph.edgeSet) with ⟨e2, h2', heq⟩
    have := Sym2.map.injective hemb_inj heq; subst e2
    exact Set.disjoint_left.mp hdisj_AB h1' h2'
  have hsupp_avoid : ∀ (Q : PathPiece G5) (x : Fin 9), x ∈ ([0, 6, 7, 8] : List (Fin 9)) →
      x ∉ (PathPiece.map emb hemb_inj Q).walk.support := by
    intro Q x hx hm
    simp only [PathPiece.map, Walk.support_map, List.mem_map] at hm
    rcases hm with ⟨v, _, hvx⟩
    have hv_ne := hS5_not v.1 (Finset.mem_coe.mp v.2)
    have hv_eq : eqv x = v.1 := by rw [← hvx]; exact eqv.apply_symm_apply v.1
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact hv_ne.1 hv_eq.symm
    · exact hv_ne.2.1 hv_eq.symm
    · exact hv_ne.2.2.1 hv_eq.symm
    · exact hv_ne.2.2.2 hv_eq.symm
  have hcov : ∀ e ∈ G.edgeSet, (6 : Fin 9) ∉ e → (7 : Fin 9) ∉ e → (8 : Fin 9) ∉ e →
      e ≠ s(0, 1) → e ≠ s(0, 2) → e ≠ s(0, 3) → e ≠ s(0, 5) →
      e ∈ P1.walk.toSubgraph.edgeSet ∨ e ∈ P2.walk.toSubgraph.edgeSet := by
    intro e he h6 h7 h8 h01 h02 h03 h05
    induction e using Sym2.ind with | _ i j =>
    have hab : B.Adj (eqv i) (eqv j) := he
    have h0not : (0 : Fin 9) ∉ s(i, j) := by
      intro h0
      have hbad : ∀ k : Fin 9, k ≠ 0 → B.Adj y (eqv k) → (6 : Fin 9) ∉ s(0, k) → (7 : Fin 9) ∉ s(0, k) →
          (8 : Fin 9) ∉ s(0, k) → s(0, k) ≠ s(0, 1) → s(0, k) ≠ s(0, 2) → s(0, k) ≠ s(0, 3) → s(0, k) ≠ s(0, 5) → False := by
        intro k hk hadj hk6 hk7 hk8 hk1 hk2 hk3 hk5
        fin_cases k
        · exact hk rfl
        · exact hk1 rfl
        · exact hk2 rfl
        · exact hk3 rfl
        · exact hw0_nadj hadj
        · exact hk5 rfl
        · exact hk6 (by simp)
        · exact hk7 (by simp)
        · exact hk8 (by simp)
      rcases Sym2.mem_iff.mp h0 with rfl | rfl
      · exact hbad j (fun h => hab.ne (congrArg eqv h.symm)) hab h6 h7 h8 h01 h02 h03 h05
      · rw [Sym2.eq_swap] at h6 h7 h8 h01 h02 h03 h05
        exact hbad i (fun h => hab.ne (congrArg eqv h)) hab.symm h6 h7 h8 h01 h02 h03 h05
    have hinS5 : ∀ k : Fin 9, k ∈ s(i, j) → eqv k ∈ S5 := by
      intro k hk; fin_cases k
      · exact absurd hk h0not
      · exact Finset.mem_coe.mp A5.snd.2
      · exact Finset.mem_coe.mp B5.fst.2
      · exact Finset.mem_coe.mp B5.snd.2
      · exact Finset.mem_coe.mp vw0.2
      · exact Finset.mem_coe.mp vr4.2
      · exact absurd hk h6
      · exact absurd hk h7
      · exact absurd hk h8
    let vi : {x : W // x ∈ (S5 : Set W)} := ⟨eqv i, Finset.mem_coe.mpr (hinS5 i (by simp))⟩
    let vj : {x : W // x ∈ (S5 : Set W)} := ⟨eqv j, Finset.mem_coe.mpr (hinS5 j (by simp))⟩
    have he5 : s(vi, vj) ∈ G5.edgeSet := hab
    rw [← hcl5.1.2, heu_AB] at he5
    have hmap_eq : Sym2.map emb s(vi, vj) = s(i, j) := by simp [emb, vi, vj]
    rcases he5 with hA | hB
    · left; rw [← hmap_eq]; simp only [P1, PathPiece.map, Walk.mem_edges_toSubgraph, Walk.edges_map, List.mem_map]
      exact ⟨s(vi, vj), (Walk.mem_edges_toSubgraph _).mp hA, rfl⟩
    · right; rw [← hmap_eq]; simp only [P2, PathPiece.map, Walk.mem_edges_toSubgraph, Walk.edges_map, List.mem_map]
      exact ⟨s(vi, vj), (Walk.mem_edges_toSubgraph _).mp hB, rfl⟩
  obtain ⟨L0, hdec0, hlen0, hy2⟩ := template4_fin9
    (fun v hv => hr3_adj (eqv v) (fun h => hv (eqv.injective h)))
    (fun v hv => hu1_adj (eqv v) (fun h => hv (eqv.injective h)))
    (fun v hv => hu2_adj (eqv v) (fun h => hv (eqv.injective h)))
    (hy_adj_odd p1 hp_ney.1 (hO_odd p1 hp_O4.1))
    (hy_adj_odd p2 hp_ney.2.1 (hO_odd p2 hp_O4.2.1))
    (hy_adj_odd p3 hp_ney.2.2 (hO_odd p3 hp_O4.2.2))
    hy_r4 P1 P2 (by change eqv.symm A5.fst.1 = 4; rw [hA5f]; exact eqv.symm_apply_eq.mpr rfl)
    (eqv.symm_apply_eq.mpr rfl) (eqv.symm_apply_eq.mpr rfl) (eqv.symm_apply_eq.mpr rfl)
    hP12_disj (hsupp_avoid A5) (hsupp_avoid B5) hcov
  exact lift_fin9_five_paths y t ht0 eqv 0 rfl L0 hdec0 hlen0 hy2

/-- Non-classical wrapper around `C3H2Deg6Lifts.card_paths_containing_le_two`: if `L.length = 3`,
`G.degree x ≤ 4`, and `endCount L x = 0`, then some piece of `L` avoids `x`. -/
private lemma exists_miss_of_len3_ec0 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {L : List (PathPiece G)} (hpd : PairwiseEdgeDisj L) (hlen : L.length = 3)
    {x : V} (hd : G.degree x ≤ 4) (hec : endCount L x = 0) :
    ∃ i : Fin L.length, x ∉ (L.get i).walk.support := by
  have hle2 := C3H2Deg6Lifts.card_paths_containing_le_two hpd (x := x) (Or.inr ⟨hd, hec⟩)
  by_contra hall
  push Not at hall
  have h3 : (Finset.univ.filter (fun i : Fin L.length => x ∈ (L[i.val]).walk.support)).card = 3 := by
    have heq : Finset.univ.filter (fun i : Fin L.length => x ∈ (L[i.val]).walk.support) = Finset.univ := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact hall i
    rw [heq, Finset.card_univ, Fintype.card_fin, hlen]
  omega

/-- Subcase 2a helper: `|S(L7)| = 0` (`L7.length = 2`) → `Template 1`. -/
private lemma pTree_two_univ_L7_s0 {W : Type*} [Fintype W] [DecidableEq W]
    (B : SimpleGraph W) [DecidableRel B.Adj]
    (hcard : Fintype.card W = 9)
    (y : W) (t : W → ℕ) (ht0 : ∀ v : W, v ≠ y → t v = 0)
    (u₁ u₂ : W) (hu12 : u₁ ≠ u₂) (hu1y : u₁ ≠ y) (hu2y : u₂ ≠ y)
    (hu1_adj : ∀ v : W, v ≠ u₁ → B.Adj u₁ v)
    (hu2_adj : ∀ v : W, v ≠ u₂ → B.Adj u₂ v)
    (hu1E : u₁ ∈ C1OrderedEvenMatching.evenVerts B)
    (hu2E : u₂ ∈ C1OrderedEvenMatching.evenVerts B)
    (E3 O4 : Finset W) (hE3_card : E3.card = 3)
    (hE3_sub : E3 ⊆ C1OrderedEvenMatching.evenVerts B)
    (hE3_in7 : ∀ x ∈ E3, x ≠ u₁ ∧ x ≠ u₂)
    (hdisj_EO : ∀ a ∈ C1OrderedEvenMatching.evenVerts B, ∀ b ∈ O4, a ≠ b)
    (hyO4 : y ∈ O4) (o₁ o₂ o₃ : W) (hO4_eq : O4 = {y, o₁, o₂, o₃})
    (vy vo1 vo2 vo3 : {x : W // x ∈ ({x : W | x ≠ u₁ ∧ x ≠ u₂} : Set W)})
    (hvy : vy.1 = y) (hvo1 : vo1.1 = o₁) (hvo2 : vo2.1 = o₂) (hvo3 : vo3.1 = o₃)
    (hnd4_O : [vy, vo1, vo2, vo3].Nodup)
    (hO_odd7 : ∀ v ∈ ({vy, vo1, vo2, vo3} : Finset _), Odd ((B.induce {x : W | x ≠ u₁ ∧ x ≠ u₂}).degree v))
    (L7 : List (PathPiece (B.induce {x : W | x ≠ u₁ ∧ x ≠ u₂})))
    (hcl7 : IsCleanDecomp (B.induce {x : W | x ≠ u₁ ∧ x ≠ u₂}) L7)
    (hlen2 : L7.length = 2) :
    ∃ L : List (PathPiece B),
      IsPathListDecomp B L ∧
      (∑ v ∈ Finset.univ.erase y, Nat.dist (endCount L v) (t v)) + 1 ≤ 9 ∧
      endCount L y + ∑ v ∈ Finset.univ.erase y, Nat.dist (endCount L v) (t v) ≤ 10 := by
  classical
  let S7 : Set W := {x : W | x ≠ u₁ ∧ x ≠ u₂}
  let G7 := B.induce S7
  obtain ⟨A7, B7, hA7f, hnd_AB, hset_AB, hdisj_AB, heu_AB⟩ :=
    orient_two_pieces_four_ends L7 hlen2 hnd4_O (fun v hv => hcl7.2.1 v (hO_odd7 v hv)) hcl7.1.1
  obtain ⟨a, b, c, hab, hac, hbc, hE3_eq⟩ := Finset.card_eq_three.mp hE3_card
  have haE : a ∈ C1OrderedEvenMatching.evenVerts B := hE3_sub (hE3_eq.symm ▸ by simp)
  have hbE : b ∈ C1OrderedEvenMatching.evenVerts B := hE3_sub (hE3_eq.symm ▸ by simp)
  have hcE : c ∈ C1OrderedEvenMatching.evenVerts B := hE3_sub (hE3_eq.symm ▸ by simp)
  have habc_u : a ≠ u₁ ∧ a ≠ u₂ ∧ b ≠ u₁ ∧ b ≠ u₂ ∧ c ≠ u₁ ∧ c ≠ u₂ :=
    ⟨(hE3_in7 a (hE3_eq.symm ▸ by simp)).1, (hE3_in7 a (hE3_eq.symm ▸ by simp)).2,
     (hE3_in7 b (hE3_eq.symm ▸ by simp)).1, (hE3_in7 b (hE3_eq.symm ▸ by simp)).2,
     (hE3_in7 c (hE3_eq.symm ▸ by simp)).1, (hE3_in7 c (hE3_eq.symm ▸ by simp)).2⟩
  have hO_mem : ∀ u : {x : W // x ∈ S7}, u ∈ ({A7.fst, A7.snd, B7.fst, B7.snd} : Finset _) → u.1 ∈ O4 := by
    intro u hu; rw [hset_AB] at hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl | rfl
    · rw [hvy]; exact hyO4
    · rw [hvo1, hO4_eq]; simp
    · rw [hvo2, hO4_eq]; simp
    · rw [hvo3, hO4_eq]; simp
  have hnd9 : [y, A7.snd.1, B7.fst.1, B7.snd.1, a, b, c, u₁, u₂].Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, Subtype.ext_iff, hA7f, hvy] at hnd_AB
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil, not_or, and_true]
    refine ⟨⟨hnd_AB.1.1, hnd_AB.1.2.1, hnd_AB.1.2.2, (hdisj_EO _ haE _ hyO4).symm, (hdisj_EO _ hbE _ hyO4).symm,
        (hdisj_EO _ hcE _ hyO4).symm, hu1y.symm, hu2y.symm⟩,
      ⟨hnd_AB.2.1.1, hnd_AB.2.1.2, (hdisj_EO _ haE _ (hO_mem A7.snd (by simp))).symm,
        (hdisj_EO _ hbE _ (hO_mem A7.snd (by simp))).symm, (hdisj_EO _ hcE _ (hO_mem A7.snd (by simp))).symm,
        (hdisj_EO _ hu1E _ (hO_mem A7.snd (by simp))).symm, (hdisj_EO _ hu2E _ (hO_mem A7.snd (by simp))).symm⟩,
      ⟨hnd_AB.2.2.1, (hdisj_EO _ haE _ (hO_mem B7.fst (by simp))).symm,
        (hdisj_EO _ hbE _ (hO_mem B7.fst (by simp))).symm, (hdisj_EO _ hcE _ (hO_mem B7.fst (by simp))).symm,
        (hdisj_EO _ hu1E _ (hO_mem B7.fst (by simp))).symm, (hdisj_EO _ hu2E _ (hO_mem B7.fst (by simp))).symm⟩,
      ⟨(hdisj_EO _ haE _ (hO_mem B7.snd (by simp))).symm,
        (hdisj_EO _ hbE _ (hO_mem B7.snd (by simp))).symm, (hdisj_EO _ hcE _ (hO_mem B7.snd (by simp))).symm,
        (hdisj_EO _ hu1E _ (hO_mem B7.snd (by simp))).symm, (hdisj_EO _ hu2E _ (hO_mem B7.snd (by simp))).symm⟩,
      ⟨hab, hac, habc_u.1, habc_u.2.1⟩, ⟨hbc, habc_u.2.2.1, habc_u.2.2.2.1⟩, ⟨habc_u.2.2.2.2.1, habc_u.2.2.2.2.2⟩, ⟨hu12, not_false⟩⟩
  let eqv : Fin 9 ≃ W := fin9EquivOfList hcard [y, A7.snd.1, B7.fst.1, B7.snd.1, a, b, c, u₁, u₂] rfl hnd9
  let G := B.comap eqv
  let emb : G7 →g G :=
    { toFun := fun v => eqv.symm v.1
      map_rel' := fun {p q} hpq => by change B.Adj (eqv (eqv.symm p.1)) (eqv (eqv.symm q.1)); simpa [G7] using hpq }
  have hemb_inj : Function.Injective emb := fun p q hpq => Subtype.ext (eqv.symm.injective hpq)
  let P1 := PathPiece.map emb hemb_inj A7
  let P2 := PathPiece.map emb hemb_inj B7
  have hP12_disj : Disjoint P1.walk.toSubgraph.edgeSet P2.walk.toSubgraph.edgeSet := by
    rw [Set.disjoint_left]; intro e he1 he2
    rcases (by simpa [P1, PathPiece.map] using he1 : e ∈ Sym2.map emb '' A7.walk.toSubgraph.edgeSet) with ⟨e1, h1', rfl⟩
    rcases (by simpa [P2, PathPiece.map] using he2 : Sym2.map emb e1 ∈ Sym2.map emb '' B7.walk.toSubgraph.edgeSet) with ⟨e2, h2', heq⟩
    have := Sym2.map.injective hemb_inj heq; subst e2
    exact Set.disjoint_left.mp hdisj_AB h1' h2'
  have hno78 : ∀ (Q : PathPiece G7), (7 : Fin 9) ∉ (PathPiece.map emb hemb_inj Q).walk.support ∧
      (8 : Fin 9) ∉ (PathPiece.map emb hemb_inj Q).walk.support := fun Q => by
    constructor
    · intro hm
      simp only [PathPiece.map, Walk.support_map, List.mem_map] at hm
      rcases hm with ⟨v, _, hv⟩
      have heq : eqv 7 = v.1 := by rw [← hv]; exact eqv.apply_symm_apply v.1
      exact v.2.1 heq.symm
    · intro hm
      simp only [PathPiece.map, Walk.support_map, List.mem_map] at hm
      rcases hm with ⟨v, _, hv⟩
      have heq : eqv 8 = v.1 := by rw [← hv]; exact eqv.apply_symm_apply v.1
      exact v.2.2 heq.symm
  have hcov : ∀ e ∈ G.edgeSet, (7 : Fin 9) ∉ e → (8 : Fin 9) ∉ e →
      e ∈ P1.walk.toSubgraph.edgeSet ∨ e ∈ P2.walk.toSubgraph.edgeSet := by
    intro e he h7 h8; induction e using Sym2.ind with | _ i j =>
    have hi7 : eqv i ∈ S7 := ⟨fun h => h7 (by have : i = 7 := eqv.injective h; simp [this]),
                              fun h => h8 (by have : i = 8 := eqv.injective h; simp [this])⟩
    have hj7 : eqv j ∈ S7 := ⟨fun h => h7 (by have : j = 7 := eqv.injective h; simp [this]),
                              fun h => h8 (by have : j = 8 := eqv.injective h; simp [this])⟩
    have he7 : s((⟨eqv i, hi7⟩ : {x : W // x ∈ S7}), ⟨eqv j, hj7⟩) ∈ G7.edgeSet := he
    rw [← hcl7.1.2, heu_AB] at he7
    have hm : Sym2.map emb s((⟨eqv i, hi7⟩ : {x : W // x ∈ S7}), ⟨eqv j, hj7⟩) = s(i, j) := by simp [emb]
    rcases he7 with h1 | h2
    · left; rw [← hm]; simp only [P1, PathPiece.map, Walk.mem_edges_toSubgraph, Walk.edges_map, List.mem_map]
      exact ⟨_, (Walk.mem_edges_toSubgraph _).mp h1, rfl⟩
    · right; rw [← hm]; simp only [P2, PathPiece.map, Walk.mem_edges_toSubgraph, Walk.edges_map, List.mem_map]
      exact ⟨_, (Walk.mem_edges_toSubgraph _).mp h2, rfl⟩
  obtain ⟨L0, hdec0, hlen0, hy2⟩ := template1_fin9
    (fun v hv => hu1_adj (eqv v) (fun h => hv (eqv.injective h)))
    (fun v hv => hu2_adj (eqv v) (fun h => hv (eqv.injective h)))
    P1 P2 (by change eqv.symm A7.fst.1 = 0; rw [hA7f, hvy]; exact eqv.symm_apply_eq.mpr rfl)
    (eqv.symm_apply_eq.mpr rfl) (eqv.symm_apply_eq.mpr rfl) (eqv.symm_apply_eq.mpr rfl)
    hP12_disj (hno78 A7).1 (hno78 A7).2 (hno78 B7).1 (hno78 B7).2 hcov
  exact lift_fin9_five_paths y t ht0 eqv 0 rfl L0 hdec0 hlen0 hy2

/-- Subcase 2b inner runner: applies `template2_fin9` to an oriented triple `(X1, X2, X3)`. -/
private lemma pTree_two_univ_L7_s1_run {W : Type*} [Fintype W] [DecidableEq W]
    (B : SimpleGraph W) [DecidableRel B.Adj]
    (hcard : Fintype.card W = 9)
    (y : W) (t : W → ℕ) (ht0 : ∀ v : W, v ≠ y → t v = 0)
    (u₁ u₂ : W) (hu12 : u₁ ≠ u₂)
    (hu1_adj : ∀ v : W, v ≠ u₁ → B.Adj u₁ v)
    (hu2_adj : ∀ v : W, v ≠ u₂ → B.Adj u₂ v)
    (hu1E : u₁ ∈ C1OrderedEvenMatching.evenVerts B)
    (hu2E : u₂ ∈ C1OrderedEvenMatching.evenVerts B)
    (O4 : Finset W)
    (hdisj_EO : ∀ a ∈ C1OrderedEvenMatching.evenVerts B, ∀ b ∈ O4, a ≠ b)
    (hyO4 : y ∈ O4) (o₁ o₂ o₃ : W) (hO4_eq : O4 = {y, o₁, o₂, o₃})
    (vy vo1 vo2 vo3 va vb : {x : W // x ∈ ({x : W | x ≠ u₁ ∧ x ≠ u₂} : Set W)})
    (hvy : vy.1 = y) (hvo1 : vo1.1 = o₁) (hvo2 : vo2.1 = o₂) (hvo3 : vo3.1 = o₃)
    (c : W) (hc_in7 : c ≠ u₁ ∧ c ≠ u₂)
    (haE : va.1 ∈ C1OrderedEvenMatching.evenVerts B)
    (hbE : vb.1 ∈ C1OrderedEvenMatching.evenVerts B)
    (hcE : c ∈ C1OrderedEvenMatching.evenVerts B)
    (hb_nea : vb.1 ≠ va.1) (hc_nea : c ≠ va.1) (hbc : vb.1 ≠ c)
    (L7 : List (PathPiece (B.induce {x : W | x ≠ u₁ ∧ x ≠ u₂})))
    (hu7 : edgeUnion L7 = (B.induce {x : W | x ≠ u₁ ∧ x ≠ u₂}).edgeSet)
    (X1 X2 X3 : PathPiece (B.induce {x : W | x ≠ u₁ ∧ x ≠ u₂}))
    (hX1s : X1.snd = va) (hX2s : X2.snd = va)
    (hndX : [X1.fst, X2.fst, X3.fst, X3.snd].Nodup)
    (hsetX : ({X1.fst, X2.fst, X3.fst, X3.snd} : Finset _) = {vy, vo1, vo2, vo3})
    (hxd12 : Disjoint X1.walk.toSubgraph.edgeSet X2.walk.toSubgraph.edgeSet)
    (hxd13 : Disjoint X1.walk.toSubgraph.edgeSet X3.walk.toSubgraph.edgeSet)
    (hxd23 : Disjoint X2.walk.toSubgraph.edgeSet X3.walk.toSubgraph.edgeSet)
    (hxeu : ∀ e, e ∈ edgeUnion L7 ↔ e ∈ X1.walk.toSubgraph.edgeSet ∨ e ∈ X2.walk.toSubgraph.edgeSet ∨ e ∈ X3.walk.toSubgraph.edgeSet)
    (hcond : (vb ∉ X1.walk.support ∧ (vy = X1.fst ∨ vy = X2.fst ∨ vy = X3.fst)) ∨
             (vb ∉ X3.walk.support ∧ (vy = X2.fst ∨ vy = X3.fst))) :
    ∃ L : List (PathPiece B),
      IsPathListDecomp B L ∧
      (∑ v ∈ Finset.univ.erase y, Nat.dist (endCount L v) (t v)) + 1 ≤ 9 ∧
      endCount L y + ∑ v ∈ Finset.univ.erase y, Nat.dist (endCount L v) (t v) ≤ 10 := by
  classical
  let S7 : Set W := {x : W | x ≠ u₁ ∧ x ≠ u₂}
  let G7 := B.induce S7
  have hO_memX : ∀ u : {x : W // x ∈ S7}, u ∈ ({X1.fst, X2.fst, X3.fst, X3.snd} : Finset _) → u.1 ∈ O4 := by
    intro u hu; rw [hsetX] at hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl | rfl
    · rw [hvy]; exact hyO4
    · rw [hvo1, hO4_eq]; simp
    · rw [hvo2, hO4_eq]; simp
    · rw [hvo3, hO4_eq]; simp
  have hnd9 : [X1.fst.1, X2.fst.1, X3.fst.1, X3.snd.1, va.1, vb.1, c, u₁, u₂].Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, Subtype.ext_iff] at hndX
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil, not_or, and_true]
    refine ⟨⟨hndX.1.1, hndX.1.2.1, hndX.1.2.2, (hdisj_EO _ haE _ (hO_memX X1.fst (by simp))).symm,
        (hdisj_EO _ hbE _ (hO_memX X1.fst (by simp))).symm, (hdisj_EO _ hcE _ (hO_memX X1.fst (by simp))).symm,
        (hdisj_EO _ hu1E _ (hO_memX X1.fst (by simp))).symm, (hdisj_EO _ hu2E _ (hO_memX X1.fst (by simp))).symm⟩,
      ⟨hndX.2.1.1, hndX.2.1.2, (hdisj_EO _ haE _ (hO_memX X2.fst (by simp))).symm,
        (hdisj_EO _ hbE _ (hO_memX X2.fst (by simp))).symm, (hdisj_EO _ hcE _ (hO_memX X2.fst (by simp))).symm,
        (hdisj_EO _ hu1E _ (hO_memX X2.fst (by simp))).symm, (hdisj_EO _ hu2E _ (hO_memX X2.fst (by simp))).symm⟩,
      ⟨hndX.2.2.1, (hdisj_EO _ haE _ (hO_memX X3.fst (by simp))).symm,
        (hdisj_EO _ hbE _ (hO_memX X3.fst (by simp))).symm, (hdisj_EO _ hcE _ (hO_memX X3.fst (by simp))).symm,
        (hdisj_EO _ hu1E _ (hO_memX X3.fst (by simp))).symm, (hdisj_EO _ hu2E _ (hO_memX X3.fst (by simp))).symm⟩,
      ⟨(hdisj_EO _ haE _ (hO_memX X3.snd (by simp))).symm,
        (hdisj_EO _ hbE _ (hO_memX X3.snd (by simp))).symm, (hdisj_EO _ hcE _ (hO_memX X3.snd (by simp))).symm,
        (hdisj_EO _ hu1E _ (hO_memX X3.snd (by simp))).symm, (hdisj_EO _ hu2E _ (hO_memX X3.snd (by simp))).symm⟩,
      ⟨hb_nea.symm, hc_nea.symm, va.2.1, va.2.2⟩,
      ⟨hbc, vb.2.1, vb.2.2⟩,
      ⟨hc_in7.1, hc_in7.2⟩, ⟨hu12, not_false⟩⟩
  let eqv : Fin 9 ≃ W := fin9EquivOfList hcard [X1.fst.1, X2.fst.1, X3.fst.1, X3.snd.1, va.1, vb.1, c, u₁, u₂] rfl hnd9
  let G := B.comap eqv
  let emb : G7 →g G :=
    { toFun := fun v => eqv.symm v.1
      map_rel' := fun {p q} hpq => by change B.Adj (eqv (eqv.symm p.1)) (eqv (eqv.symm q.1)); simpa [G7] using hpq }
  have hemb_inj : Function.Injective emb := fun p q hpq => Subtype.ext (eqv.symm.injective hpq)
  let P1 := PathPiece.map emb hemb_inj X1
  let P2 := PathPiece.map emb hemb_inj X2
  let P3 := PathPiece.map emb hemb_inj X3
  have hdisj_map : ∀ {U V : PathPiece G7}, Disjoint U.walk.toSubgraph.edgeSet V.walk.toSubgraph.edgeSet →
      Disjoint (PathPiece.map emb hemb_inj U).walk.toSubgraph.edgeSet (PathPiece.map emb hemb_inj V).walk.toSubgraph.edgeSet := by
    intro U V hUV; rw [Set.disjoint_left]; intro e he1 he2
    rcases (by simpa [PathPiece.map] using he1 : e ∈ Sym2.map emb '' U.walk.toSubgraph.edgeSet) with ⟨e1, h1', rfl⟩
    rcases (by simpa [PathPiece.map] using he2 : Sym2.map emb e1 ∈ Sym2.map emb '' V.walk.toSubgraph.edgeSet) with ⟨e2, h2', heq⟩
    have := Sym2.map.injective hemb_inj heq; subst e2
    exact Set.disjoint_left.mp hUV h1' h2'
  have hno78 : ∀ (Q : PathPiece G7), (7 : Fin 9) ∉ (PathPiece.map emb hemb_inj Q).walk.support ∧
      (8 : Fin 9) ∉ (PathPiece.map emb hemb_inj Q).walk.support := fun Q => by
    constructor
    · intro hm
      simp only [PathPiece.map, Walk.support_map, List.mem_map] at hm
      rcases hm with ⟨v, _, hv⟩
      have heq : eqv 7 = v.1 := by rw [← hv]; exact eqv.apply_symm_apply v.1
      exact v.2.1 heq.symm
    · intro hm
      simp only [PathPiece.map, Walk.support_map, List.mem_map] at hm
      rcases hm with ⟨v, _, hv⟩
      have heq : eqv 8 = v.1 := by rw [← hv]; exact eqv.apply_symm_apply v.1
      exact v.2.2 heq.symm
  have hno5_of : ∀ (Q : PathPiece G7), vb ∉ Q.walk.support → (5 : Fin 9) ∉ (PathPiece.map emb hemb_inj Q).walk.support := by
    intro Q hnot hm
    simp only [PathPiece.map, Walk.support_map, List.mem_map] at hm
    rcases hm with ⟨v, hvQ, hv5⟩
    have heq : v = vb := Subtype.ext (by
      have : eqv 5 = v.1 := by rw [← hv5]; exact eqv.apply_symm_apply v.1
      exact this.symm)
    exact hnot (heq ▸ hvQ)
  have hcov : ∀ e ∈ G.edgeSet, (7 : Fin 9) ∉ e → (8 : Fin 9) ∉ e →
      e ∈ P1.walk.toSubgraph.edgeSet ∨ e ∈ P2.walk.toSubgraph.edgeSet ∨ e ∈ P3.walk.toSubgraph.edgeSet := by
    intro e he h7 h8; induction e using Sym2.ind with | _ i j =>
    have hi7 : eqv i ∈ S7 := ⟨fun h => h7 (by have : i = 7 := eqv.injective h; simp [this]),
                              fun h => h8 (by have : i = 8 := eqv.injective h; simp [this])⟩
    have hj7 : eqv j ∈ S7 := ⟨fun h => h7 (by have : j = 7 := eqv.injective h; simp [this]),
                              fun h => h8 (by have : j = 8 := eqv.injective h; simp [this])⟩
    have he7 : s((⟨eqv i, hi7⟩ : {x : W // x ∈ S7}), ⟨eqv j, hj7⟩) ∈ G7.edgeSet := he
    rw [← hu7, hxeu] at he7
    have hm : Sym2.map emb s((⟨eqv i, hi7⟩ : {x : W // x ∈ S7}), ⟨eqv j, hj7⟩) = s(i, j) := by simp [emb]
    rcases he7 with h1 | h2 | h3
    · left; rw [← hm]; simp only [P1, PathPiece.map, Walk.mem_edges_toSubgraph, Walk.edges_map, List.mem_map]
      exact ⟨_, (Walk.mem_edges_toSubgraph _).mp h1, rfl⟩
    · right; left; rw [← hm]; simp only [P2, PathPiece.map, Walk.mem_edges_toSubgraph, Walk.edges_map, List.mem_map]
      exact ⟨_, (Walk.mem_edges_toSubgraph _).mp h2, rfl⟩
    · right; right; rw [← hm]; simp only [P3, PathPiece.map, Walk.mem_edges_toSubgraph, Walk.edges_map, List.mem_map]
      exact ⟨_, (Walk.mem_edges_toSubgraph _).mp h3, rfl⟩
  let y0 : Fin 9 := eqv.symm y
  have hy0_eq : eqv y0 = y := eqv.apply_symm_apply y
  have hcase0 : ((5 : Fin 9) ∉ P1.walk.support ∧ (y0 = 0 ∨ y0 = 1 ∨ y0 = 2)) ∨
      ((5 : Fin 9) ∉ P3.walk.support ∧ (y0 = 1 ∨ y0 = 2)) := by
    rcases hcond with ⟨h1, hy_c⟩ | ⟨h3, hy_c⟩
    · refine Or.inl ⟨hno5_of X1 h1, ?_⟩
      rcases hy_c with h | h | h
      · left; exact eqv.symm_apply_eq.mpr (by rw [← hvy]; exact congrArg Subtype.val h)
      · right; left; exact eqv.symm_apply_eq.mpr (by rw [← hvy]; exact congrArg Subtype.val h)
      · right; right; exact eqv.symm_apply_eq.mpr (by rw [← hvy]; exact congrArg Subtype.val h)
    · refine Or.inr ⟨hno5_of X3 h3, ?_⟩
      rcases hy_c with h | h
      · left; exact eqv.symm_apply_eq.mpr (by rw [← hvy]; exact congrArg Subtype.val h)
      · right; exact eqv.symm_apply_eq.mpr (by rw [← hvy]; exact congrArg Subtype.val h)
  obtain ⟨L0, hdec0, hlen0, hy2⟩ := template2_fin9
    (fun v hv => hu1_adj (eqv v) (fun h => hv (eqv.injective h)))
    (fun v hv => hu2_adj (eqv v) (fun h => hv (eqv.injective h)))
    P1 P2 P3 (eqv.symm_apply_eq.mpr rfl) (by change eqv.symm X1.snd.1 = 4; rw [hX1s]; exact eqv.symm_apply_eq.mpr rfl)
    (eqv.symm_apply_eq.mpr rfl) (by change eqv.symm X2.snd.1 = 4; rw [hX2s]; exact eqv.symm_apply_eq.mpr rfl)
    (eqv.symm_apply_eq.mpr rfl) (eqv.symm_apply_eq.mpr rfl)
    (hdisj_map hxd12) (hdisj_map hxd13) (hdisj_map hxd23)
    (hno78 X1).1 (hno78 X1).2 (hno78 X2).1 (hno78 X2).2 (hno78 X3).1 (hno78 X3).2 hcov hcase0
  exact lift_fin9_five_paths y t ht0 eqv y0 hy0_eq L0 hdec0 hlen0 hy2

/-- Subcase 2b helper: `|S(L7)| = 1` (`L7.length = 3`) → `Template 2`. -/
private lemma pTree_two_univ_L7_s1 {W : Type*} [Fintype W] [DecidableEq W]
    (B : SimpleGraph W) [DecidableRel B.Adj]
    (hcard : Fintype.card W = 9)
    (y : W) (t : W → ℕ) (ht0 : ∀ v : W, v ≠ y → t v = 0)
    (u₁ u₂ : W) (hu12 : u₁ ≠ u₂)
    (hu1_adj : ∀ v : W, v ≠ u₁ → B.Adj u₁ v)
    (hu2_adj : ∀ v : W, v ≠ u₂ → B.Adj u₂ v)
    (hu1E : u₁ ∈ C1OrderedEvenMatching.evenVerts B)
    (hu2E : u₂ ∈ C1OrderedEvenMatching.evenVerts B)
    (E3 O4 : Finset W) (hE3_card : E3.card = 3)
    (hE3_sub : E3 ⊆ C1OrderedEvenMatching.evenVerts B)
    (hE3_in7 : ∀ x ∈ E3, x ≠ u₁ ∧ x ≠ u₂)
    (hdisj_EO : ∀ a ∈ C1OrderedEvenMatching.evenVerts B, ∀ b ∈ O4, a ≠ b)
    (hyO4 : y ∈ O4) (o₁ o₂ o₃ : W) (hO4_eq : O4 = {y, o₁, o₂, o₃})
    (vy vo1 vo2 vo3 : {x : W // x ∈ ({x : W | x ≠ u₁ ∧ x ≠ u₂} : Set W)})
    (hvy : vy.1 = y) (hvo1 : vo1.1 = o₁) (hvo2 : vo2.1 = o₂) (hvo3 : vo3.1 = o₃)
    (hnd4_O : [vy, vo1, vo2, vo3].Nodup)
    (hG7_ev_iff : ∀ v : {x : W // x ∈ ({x : W | x ≠ u₁ ∧ x ≠ u₂} : Set W)},
      Even ((B.induce {x : W | x ≠ u₁ ∧ x ≠ u₂}).degree v) ↔ v.1 ∈ E3)
    (hG7_ev_le4 : ∀ v : {x : W // x ∈ ({x : W | x ≠ u₁ ∧ x ≠ u₂} : Set W)},
      Even ((B.induce {x : W | x ≠ u₁ ∧ x ≠ u₂}).degree v) → (B.induce {x : W | x ≠ u₁ ∧ x ≠ u₂}).degree v ≤ 4)
    (hO_odd7 : ∀ v ∈ ({vy, vo1, vo2, vo3} : Finset _), Odd ((B.induce {x : W | x ≠ u₁ ∧ x ≠ u₂}).degree v))
    (L7 : List (PathPiece (B.induce {x : W | x ≠ u₁ ∧ x ≠ u₂})))
    (hcl7 : IsCleanDecomp (B.induce {x : W | x ≠ u₁ ∧ x ≠ u₂}) L7)
    (hS1 : (evenSupport (B.induce {x : W | x ≠ u₁ ∧ x ≠ u₂}) L7).card = 1)
    (hlen3 : L7.length = 3) :
    ∃ L : List (PathPiece B),
      IsPathListDecomp B L ∧
      (∑ v ∈ Finset.univ.erase y, Nat.dist (endCount L v) (t v)) + 1 ≤ 9 ∧
      endCount L y + ∑ v ∈ Finset.univ.erase y, Nat.dist (endCount L v) (t v) ≤ 10 := by
  let S7 : Set W := {x : W | x ≠ u₁ ∧ x ≠ u₂}
  let G7 := B.induce S7
  obtain ⟨va, hva_eq⟩ := Finset.card_eq_one.mp hS1
  have hvaS : va ∈ evenSupport G7 L7 := hva_eq ▸ Finset.mem_singleton_self va
  have hva_ev : Even (G7.degree va) := (mem_evenSupport.mp hvaS).1
  have hva_ec2 : endCount L7 va = 2 := (mem_evenSupport.mp hvaS).2
  have hvaE3 : va.1 ∈ E3 := (hG7_ev_iff va).mp hva_ev
  have hE2_card : (E3.erase va.1).card = 2 := by rw [Finset.card_erase_of_mem hvaE3, hE3_card]
  obtain ⟨b, c, hbc, hE2_eq⟩ := Finset.card_eq_two.mp hE2_card
  have hbE3 : b ∈ E3 := Finset.erase_subset _ _ (hE2_eq.symm ▸ Finset.mem_insert_self _ _)
  have hcE3 : c ∈ E3 := Finset.erase_subset _ _ (hE2_eq.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  have hb_nea : b ≠ va.1 := (Finset.mem_erase.mp (hE2_eq.symm ▸ Finset.mem_insert_self _ _)).1
  have hc_nea : c ≠ va.1 := (Finset.mem_erase.mp (hE2_eq.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))).1
  let vb : {x : W // x ∈ S7} := ⟨b, hE3_in7 b hbE3⟩
  have hvb_ev : Even (G7.degree vb) := (hG7_ev_iff vb).mpr hbE3
  have hvb_ec0 : endCount L7 vb = 0 := by
    rcases hcl7.2.2 vb hvb_ev with h0 | h2
    · exact h0
    · exfalso
      have hm : vb ∈ evenSupport G7 L7 := mem_evenSupport.mpr ⟨hvb_ev, h2⟩
      rw [hva_eq, Finset.mem_singleton] at hm
      exact hb_nea (congrArg Subtype.val hm)
  have hvb_miss : ∃ i : Fin L7.length, vb ∉ (L7.get i).walk.support :=
    exists_miss_of_len3_ec0 hcl7.1.1 hlen3 (hG7_ev_le4 vb hvb_ev) hvb_ec0
  have haE : va.1 ∈ C1OrderedEvenMatching.evenVerts B := hE3_sub hvaE3
  have hbE : vb.1 ∈ C1OrderedEvenMatching.evenVerts B := hE3_sub hbE3
  have hcE : c ∈ C1OrderedEvenMatching.evenVerts B := hE3_sub hcE3
  have hnd5_O : [va, vy, vo1, vo2, vo3].Nodup := by
    refine List.nodup_cons.mpr ⟨?_, hnd4_O⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false, Subtype.ext_iff, hvy, hvo1, hvo2, hvo3, not_or]
    exact ⟨hdisj_EO _ haE _ hyO4, hdisj_EO _ haE _ (by rw [hO4_eq]; simp),
           hdisj_EO _ haE _ (by rw [hO4_eq]; simp), hdisj_EO _ haE _ (by rw [hO4_eq]; simp)⟩
  obtain ⟨A1, A2, A3, hA1s, hA2s, hnd_A, hset_A, hd12, hd13, hd23, heu_A, hmiss_A⟩ :=
    orient_three_pieces_s1 L7 hlen3 hnd5_O hva_ec2 (fun v hv => hcl7.2.1 v (hO_odd7 v hv)) hcl7.1.1
  have hvb_miss3 := hmiss_A vb hvb_miss
  have hrun := pTree_two_univ_L7_s1_run B hcard y t ht0 u₁ u₂ hu12 hu1_adj hu2_adj hu1E hu2E
    O4 hdisj_EO hyO4 o₁ o₂ o₃ hO4_eq vy vo1 vo2 vo3 va vb hvy hvo1 hvo2 hvo3 c (hE3_in7 c hcE3)
    haE hbE hcE hb_nea hc_nea hbc L7 hcl7.1.2
  have hvy_in4 : vy = A1.fst ∨ vy = A2.fst ∨ vy = A3.fst ∨ vy = A3.snd := by
    have : vy ∈ ({A1.fst, A2.fst, A3.fst, A3.snd} : Finset _) := by rw [hset_A]; simp
    simpa using this
  have hnd_rev3 : [A1.fst, A2.fst, (reversePiece A3).fst, (reversePiece A3).snd].Nodup := by
    simp only [reversePiece, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true] at hnd_A ⊢
    exact ⟨⟨hnd_A.1.1, hnd_A.1.2.2, hnd_A.1.2.1⟩, ⟨hnd_A.2.1.2, hnd_A.2.1.1⟩, ⟨fun h => hnd_A.2.2.1 h.symm, not_false⟩⟩
  have hset_rev3 : ({A1.fst, A2.fst, (reversePiece A3).fst, (reversePiece A3).snd} : Finset _) = {vy, vo1, vo2, vo3} := by
    simp only [reversePiece]; rw [← hset_A]; ext u; simp [or_comm]
  have hnd_sw : [A2.fst, A1.fst, A3.fst, A3.snd].Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true] at hnd_A ⊢
    exact ⟨⟨fun h => hnd_A.1.1 h.symm, hnd_A.2.1.1, hnd_A.2.1.2⟩, ⟨hnd_A.1.2.1, hnd_A.1.2.2⟩, hnd_A.2.2⟩
  have hset_sw : ({A2.fst, A1.fst, A3.fst, A3.snd} : Finset _) = {vy, vo1, vo2, vo3} := by
    rw [← hset_A]; ext u; simp [or_left_comm]
  have hnd_sw_rev3 : [A2.fst, A1.fst, (reversePiece A3).fst, (reversePiece A3).snd].Nodup := by
    simp only [reversePiece, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true] at hnd_A ⊢
    exact ⟨⟨fun h => hnd_A.1.1 h.symm, hnd_A.2.1.2, hnd_A.2.1.1⟩, ⟨hnd_A.1.2.2, hnd_A.1.2.1⟩, ⟨fun h => hnd_A.2.2.1 h.symm, not_false⟩⟩
  have hset_sw_rev3 : ({A2.fst, A1.fst, (reversePiece A3).fst, (reversePiece A3).snd} : Finset _) = {vy, vo1, vo2, vo3} := by
    simp only [reversePiece]; rw [← hset_A]; ext u; simp [or_comm, or_left_comm]
  have hd13_r : Disjoint A1.walk.toSubgraph.edgeSet (reversePiece A3).walk.toSubgraph.edgeSet := by
    rw [reversePiece_edgeSet]; exact hd13
  have hd23_r : Disjoint A2.walk.toSubgraph.edgeSet (reversePiece A3).walk.toSubgraph.edgeSet := by
    rw [reversePiece_edgeSet]; exact hd23
  have heu_rev3 : ∀ e, e ∈ edgeUnion L7 ↔ e ∈ A1.walk.toSubgraph.edgeSet ∨ e ∈ A2.walk.toSubgraph.edgeSet ∨
      e ∈ (reversePiece A3).walk.toSubgraph.edgeSet := fun e => by rw [reversePiece_edgeSet]; exact heu_A e
  have heu_sw : ∀ e, e ∈ edgeUnion L7 ↔ e ∈ A2.walk.toSubgraph.edgeSet ∨ e ∈ A1.walk.toSubgraph.edgeSet ∨
      e ∈ A3.walk.toSubgraph.edgeSet := fun e => by rw [heu_A e, or_left_comm]
  have heu_sw_rev3 : ∀ e, e ∈ edgeUnion L7 ↔ e ∈ A2.walk.toSubgraph.edgeSet ∨ e ∈ A1.walk.toSubgraph.edgeSet ∨
      e ∈ (reversePiece A3).walk.toSubgraph.edgeSet := fun e => by rw [reversePiece_edgeSet, heu_A e, or_left_comm]
  rcases hvb_miss3 with h1 | h2 | h3
  · rcases hvy_in4 with hy1 | hy2 | hy3 | hy4
    · exact hrun A1 A2 A3 hA1s hA2s hnd_A hset_A hd12 hd13 hd23 heu_A (Or.inl ⟨h1, Or.inl hy1⟩)
    · exact hrun A1 A2 A3 hA1s hA2s hnd_A hset_A hd12 hd13 hd23 heu_A (Or.inl ⟨h1, Or.inr (Or.inl hy2)⟩)
    · exact hrun A1 A2 A3 hA1s hA2s hnd_A hset_A hd12 hd13 hd23 heu_A (Or.inl ⟨h1, Or.inr (Or.inr hy3)⟩)
    · exact hrun A1 A2 (reversePiece A3) hA1s hA2s hnd_rev3 hset_rev3 hd12 hd13_r hd23_r heu_rev3 (Or.inl ⟨h1, Or.inr (Or.inr hy4)⟩)
  · rcases hvy_in4 with hy1 | hy2 | hy3 | hy4
    · exact hrun A2 A1 A3 hA2s hA1s hnd_sw hset_sw hd12.symm hd23 hd13 heu_sw (Or.inl ⟨h2, Or.inr (Or.inl hy1)⟩)
    · exact hrun A2 A1 A3 hA2s hA1s hnd_sw hset_sw hd12.symm hd23 hd13 heu_sw (Or.inl ⟨h2, Or.inl hy2⟩)
    · exact hrun A2 A1 A3 hA2s hA1s hnd_sw hset_sw hd12.symm hd23 hd13 heu_sw (Or.inl ⟨h2, Or.inr (Or.inr hy3)⟩)
    · exact hrun A2 A1 (reversePiece A3) hA2s hA1s hnd_sw_rev3 hset_sw_rev3 hd12.symm hd23_r hd13_r heu_sw_rev3 (Or.inl ⟨h2, Or.inr (Or.inr hy4)⟩)
  · rcases hvy_in4 with hy1 | hy2 | hy3 | hy4
    · exact hrun A2 A1 A3 hA2s hA1s hnd_sw hset_sw hd12.symm hd23 hd13 heu_sw (Or.inr ⟨h3, Or.inl hy1⟩)
    · exact hrun A1 A2 A3 hA1s hA2s hnd_A hset_A hd12 hd13 hd23 heu_A (Or.inr ⟨h3, Or.inl hy2⟩)
    · exact hrun A1 A2 A3 hA1s hA2s hnd_A hset_A hd12 hd13 hd23 heu_A (Or.inr ⟨h3, Or.inr hy3⟩)
    · exact hrun A1 A2 (reversePiece A3) hA1s hA2s hnd_rev3 hset_rev3 hd12 hd13_r hd23_r heu_rev3
        (Or.inr ⟨fun hm => h3 ((reversePiece_support A3 vb).mp hm), Or.inr hy4⟩)

/-- Subcase 2c helper: disjoint `K₃` on `E3 = {a, b, c}` and zero cross-edges to `O4` → `Template 3`. -/
private lemma pTree_two_univ_disjoint_K3 {W : Type*} [Fintype W] [DecidableEq W]
    (B : SimpleGraph W) [DecidableRel B.Adj]
    (hcard : Fintype.card W = 9)
    (y : W) (t : W → ℕ) (ht0 : ∀ v : W, v ≠ y → t v = 0)
    (u₁ u₂ : W) (hu12 : u₁ ≠ u₂) (hu1y : u₁ ≠ y) (hu2y : u₂ ≠ y)
    (hu1_adj : ∀ v : W, v ≠ u₁ → B.Adj u₁ v)
    (hu2_adj : ∀ v : W, v ≠ u₂ → B.Adj u₂ v)
    (hu1E : u₁ ∈ C1OrderedEvenMatching.evenVerts B)
    (hu2E : u₂ ∈ C1OrderedEvenMatching.evenVerts B)
    (E3 O4 : Finset W)
    (hE3_sub : E3 ⊆ C1OrderedEvenMatching.evenVerts B)
    (hE3_in7 : ∀ x ∈ E3, x ≠ u₁ ∧ x ≠ u₂)
    (hdisj_EO : ∀ a ∈ C1OrderedEvenMatching.evenVerts B, ∀ b ∈ O4, a ≠ b)
    (hO4_inS7 : ∀ x ∈ O4, x ≠ u₁ ∧ x ≠ u₂)
    (hO4_card : O4.card = 4) (hyO4 : y ∈ O4)
    (o₁ o₂ o₃ : W) (ho12 : o₁ ≠ o₂) (ho13 : o₁ ≠ o₃) (ho23 : o₂ ≠ o₃)
    (ho_ney : o₁ ≠ y ∧ o₂ ≠ y ∧ o₃ ≠ y) (hO4_eq : O4 = {y, o₁, o₂, o₃})
    (hO_odd : ∀ v ∈ O4, Odd (B.degree v))
    (hO4_def : O4 = Finset.univ \ C1OrderedEvenMatching.evenVerts B)
    (hE3_def : E3 = ((C1OrderedEvenMatching.evenVerts B).erase u₁).erase u₂)
    (a b c : W) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (hE3_eq : E3 = {a, b, c})
    (hno_cross : ∀ x ∈ E3, ∀ z ∈ O4, ¬ B.Adj x z)
    (hK3_adj : B.Adj a b ∧ B.Adj b c ∧ B.Adj a c) :
    ∃ L : List (PathPiece B),
      IsPathListDecomp B L ∧
      (∑ v ∈ Finset.univ.erase y, Nat.dist (endCount L v) (t v)) + 1 ≤ 9 ∧
      endCount L y + ∑ v ∈ Finset.univ.erase y, Nat.dist (endCount L v) (t v) ≤ 10 := by
  classical
  let G4 := B.induce (O4 : Set W)
  have hG4_odd : ∀ v : {x : W // x ∈ (O4 : Set W)}, Odd (G4.degree v) := fun v => by
    have hvO4 : v.1 ∈ O4 := Finset.mem_coe.mp v.2
    have hdeg : G4.degree v + 2 = B.degree v.1 := by
      rw [← G4.card_neighborFinset_eq_degree, ← B.card_neighborFinset_eq_degree]
      have hbij : (G4.neighborFinset v).card = (((B.neighborFinset v.1).erase u₁).erase u₂).card := by
        refine Finset.card_bij (fun x _ => x.1) ?_ (fun _ _ _ _ h => Subtype.ext h) ?_
        · intro x hx
          have hx7 := hO4_inS7 x.1 (Finset.mem_coe.mp x.2)
          exact Finset.mem_erase.mpr ⟨hx7.2, Finset.mem_erase.mpr ⟨hx7.1, (mem_neighborFinset B v.1 x.1).mpr ((mem_neighborFinset G4 v x).mp hx)⟩⟩
        · intro z hz
          have hz2 : z ≠ u₂ := (Finset.mem_erase.mp hz).1
          have hz1 : z ≠ u₁ := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hz)).1
          have hadj := (mem_neighborFinset B v.1 z).mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hz))
          have hzO4 : z ∈ O4 := by
            by_contra hnot
            have hzE : z ∈ C1OrderedEvenMatching.evenVerts B := by
              by_contra hne; exact hnot (hO4_def ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hne⟩)
            exact hno_cross z (hE3_def ▸ Finset.mem_erase.mpr ⟨hz2, Finset.mem_erase.mpr ⟨hz1, hzE⟩⟩) v.1 hvO4 hadj.symm
          exact ⟨⟨z, Finset.mem_coe.mpr hzO4⟩, (mem_neighborFinset G4 v ⟨z, Finset.mem_coe.mpr hzO4⟩).mpr hadj, rfl⟩
      have hu1N : u₁ ∈ B.neighborFinset v.1 := (mem_neighborFinset B v.1 u₁).mpr (hu1_adj v.1 (hO4_inS7 v.1 hvO4).1).symm
      have hu2N : u₂ ∈ (B.neighborFinset v.1).erase u₁ :=
        Finset.mem_erase.mpr ⟨hu12.symm, (mem_neighborFinset B v.1 u₂).mpr (hu2_adj v.1 (hO4_inS7 v.1 hvO4).2).symm⟩
      rw [hbij, Finset.card_erase_of_mem hu2N, Finset.card_erase_of_mem hu1N]
      have hge2 : 2 ≤ (B.neighborFinset v.1).card := by
        have hsub : ({u₁, u₂} : Finset W) ⊆ B.neighborFinset v.1 := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl; exact hu1N; exact Finset.mem_of_mem_erase hu2N
        exact (Finset.card_pair hu12) ▸ Finset.card_le_card hsub
      omega
    rcases hO_odd v.1 hvO4 with ⟨k, hk⟩; exact ⟨k - 1, by omega⟩
  have hG4_ev0 : (C1OrderedEvenMatching.evenVerts G4).card = 0 := by
    rw [Finset.card_eq_zero]; ext v
    simp only [C1OrderedEvenMatching.evenVerts, Finset.mem_filter, Finset.mem_univ,
      true_and, Finset.notMem_empty, iff_false]
    exact Nat.not_even_iff_odd.mpr (hG4_odd v)
  obtain ⟨L4, hcl4, _⟩ := Erdos583.T2EvenG4PTree.halfClean_of_evenVerts_card_le_two G4 (by omega) ∅ (by simp)
  let wy : {x : W // x ∈ (O4 : Set W)} := ⟨y, Finset.mem_coe.mpr hyO4⟩
  let wo1 : {x : W // x ∈ (O4 : Set W)} := ⟨o₁, Finset.mem_coe.mpr (by rw [hO4_eq]; simp)⟩
  let wo2 : {x : W // x ∈ (O4 : Set W)} := ⟨o₂, Finset.mem_coe.mpr (by rw [hO4_eq]; simp)⟩
  let wo3 : {x : W // x ∈ (O4 : Set W)} := ⟨o₃, Finset.mem_coe.mpr (by rw [hO4_eq]; simp)⟩
  have hnd4_G4 : [wy, wo1, wo2, wo3].Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil, not_or,
      Subtype.ext_iff, wy, wo1, wo2, wo3, and_true]
    exact ⟨⟨ho_ney.1.symm, ho_ney.2.1.symm, ho_ney.2.2.symm⟩, ⟨ho12, ho13⟩, ⟨ho23, not_false⟩⟩
  have hL4_len : L4.length = 2 := by
    have hsum := C5BlockReduction.sum_endCount_eq_two_mul_length L4
    have hcard_u : (Finset.univ : Finset {x : W // x ∈ (O4 : Set W)}).card = 4 := by
      rw [← hO4_card]
      exact Finset.card_bij (fun v _ => v.1) (fun v _ => Finset.mem_coe.mp v.2)
        (fun _ _ _ _ h => Subtype.ext h) (fun x hx => ⟨⟨x, Finset.mem_coe.mpr hx⟩, Finset.mem_univ _, rfl⟩)
    have h4 : ∑ v : {x : W // x ∈ (O4 : Set W)}, endCount L4 v = 4 := by
      rw [Finset.sum_congr rfl (fun v _ => hcl4.2.1 v (hG4_odd v)), Finset.sum_const, smul_eq_mul, mul_one, hcard_u]
    rw [h4] at hsum; omega
  obtain ⟨A4, B4, hA4f, hnd_AB4, _, hdisj_AB4, heu_AB4⟩ :=
    orient_two_pieces_four_ends L4 hL4_len hnd4_G4 (fun v _ => hcl4.2.1 v (hG4_odd v)) hcl4.1.1
  have haE : a ∈ C1OrderedEvenMatching.evenVerts B := hE3_sub (hE3_eq.symm ▸ by simp)
  have hbE : b ∈ C1OrderedEvenMatching.evenVerts B := hE3_sub (hE3_eq.symm ▸ by simp)
  have hcE : c ∈ C1OrderedEvenMatching.evenVerts B := hE3_sub (hE3_eq.symm ▸ by simp)
  have habc_u : a ≠ u₁ ∧ a ≠ u₂ ∧ b ≠ u₁ ∧ b ≠ u₂ ∧ c ≠ u₁ ∧ c ≠ u₂ :=
    ⟨(hE3_in7 a (hE3_eq.symm ▸ by simp)).1, (hE3_in7 a (hE3_eq.symm ▸ by simp)).2,
     (hE3_in7 b (hE3_eq.symm ▸ by simp)).1, (hE3_in7 b (hE3_eq.symm ▸ by simp)).2,
     (hE3_in7 c (hE3_eq.symm ▸ by simp)).1, (hE3_in7 c (hE3_eq.symm ▸ by simp)).2⟩
  have hnd9 : [y, A4.snd.1, B4.fst.1, B4.snd.1, a, b, c, u₁, u₂].Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, Subtype.ext_iff, hA4f, wy] at hnd_AB4
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil, not_or, and_true]
    refine ⟨⟨hnd_AB4.1.1, hnd_AB4.1.2.1, hnd_AB4.1.2.2, (hdisj_EO _ haE _ hyO4).symm, (hdisj_EO _ hbE _ hyO4).symm,
        (hdisj_EO _ hcE _ hyO4).symm, hu1y.symm, hu2y.symm⟩,
      ⟨hnd_AB4.2.1.1, hnd_AB4.2.1.2, (hdisj_EO _ haE _ (Finset.mem_coe.mp A4.snd.2)).symm, (hdisj_EO _ hbE _ (Finset.mem_coe.mp A4.snd.2)).symm,
        (hdisj_EO _ hcE _ (Finset.mem_coe.mp A4.snd.2)).symm, (hdisj_EO _ hu1E _ (Finset.mem_coe.mp A4.snd.2)).symm, (hdisj_EO _ hu2E _ (Finset.mem_coe.mp A4.snd.2)).symm⟩,
      ⟨hnd_AB4.2.2.1, (hdisj_EO _ haE _ (Finset.mem_coe.mp B4.fst.2)).symm, (hdisj_EO _ hbE _ (Finset.mem_coe.mp B4.fst.2)).symm,
        (hdisj_EO _ hcE _ (Finset.mem_coe.mp B4.fst.2)).symm, (hdisj_EO _ hu1E _ (Finset.mem_coe.mp B4.fst.2)).symm, (hdisj_EO _ hu2E _ (Finset.mem_coe.mp B4.fst.2)).symm⟩,
      ⟨(hdisj_EO _ haE _ (Finset.mem_coe.mp B4.snd.2)).symm, (hdisj_EO _ hbE _ (Finset.mem_coe.mp B4.snd.2)).symm,
        (hdisj_EO _ hcE _ (Finset.mem_coe.mp B4.snd.2)).symm, (hdisj_EO _ hu1E _ (Finset.mem_coe.mp B4.snd.2)).symm, (hdisj_EO _ hu2E _ (Finset.mem_coe.mp B4.snd.2)).symm⟩,
      ⟨hab, hac, habc_u.1, habc_u.2.1⟩, ⟨hbc, habc_u.2.2.1, habc_u.2.2.2.1⟩, ⟨habc_u.2.2.2.2.1, habc_u.2.2.2.2.2⟩, ⟨hu12, not_false⟩⟩
  let eqv : Fin 9 ≃ W := fin9EquivOfList hcard [y, A4.snd.1, B4.fst.1, B4.snd.1, a, b, c, u₁, u₂] rfl hnd9
  let G := B.comap eqv
  let emb : G4 →g G :=
    { toFun := fun v => eqv.symm v.1
      map_rel' := fun {p q} hpq => by change B.Adj (eqv (eqv.symm p.1)) (eqv (eqv.symm q.1)); simpa [G4] using hpq }
  have hemb_inj : Function.Injective emb := fun p q hpq => Subtype.ext (eqv.symm.injective hpq)
  let P1 := PathPiece.map emb hemb_inj A4
  let P2 := PathPiece.map emb hemb_inj B4
  have hP12_disj : Disjoint P1.walk.toSubgraph.edgeSet P2.walk.toSubgraph.edgeSet := by
    rw [Set.disjoint_left]; intro e he1 he2
    rcases (by simpa [P1, PathPiece.map] using he1 : e ∈ Sym2.map emb '' A4.walk.toSubgraph.edgeSet) with ⟨e1, h1', rfl⟩
    rcases (by simpa [P2, PathPiece.map] using he2 : Sym2.map emb e1 ∈ Sym2.map emb '' B4.walk.toSubgraph.edgeSet) with ⟨e2, h2', heq⟩
    have := Sym2.map.injective hemb_inj heq; subst e2
    exact Set.disjoint_left.mp hdisj_AB4 h1' h2'
  have hsupp_avoid : ∀ (Q : PathPiece G4) (x : Fin 9), x ∈ ([4, 5, 6, 7, 8] : List (Fin 9)) →
      x ∉ (PathPiece.map emb hemb_inj Q).walk.support := by
    intro Q x hx hm
    simp only [PathPiece.map, Walk.support_map, List.mem_map] at hm
    rcases hm with ⟨v, _, hvx⟩
    have hv_eq : eqv x = v.1 := by rw [← hvx]; exact eqv.apply_symm_apply v.1
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact hdisj_EO _ haE _ (Finset.mem_coe.mp v.2) hv_eq
    · exact hdisj_EO _ hbE _ (Finset.mem_coe.mp v.2) hv_eq
    · exact hdisj_EO _ hcE _ (Finset.mem_coe.mp v.2) hv_eq
    · exact hdisj_EO _ hu1E _ (Finset.mem_coe.mp v.2) hv_eq
    · exact hdisj_EO _ hu2E _ (Finset.mem_coe.mp v.2) hv_eq
  have hcov : ∀ e ∈ G.edgeSet, (7 : Fin 9) ∉ e → (8 : Fin 9) ∉ e →
      e ≠ s(4, 5) → e ≠ s(5, 6) → e ≠ s(4, 6) →
      e ∈ P1.walk.toSubgraph.edgeSet ∨ e ∈ P2.walk.toSubgraph.edgeSet := by
    intro e he h7 h8 h45 h56 h46; induction e using Sym2.ind with | _ i j =>
    have hab' : B.Adj (eqv i) (eqv j) := he
    have hi_O4 : eqv i ∈ O4 ∧ eqv j ∈ O4 := by
      have hle3 : ∀ k : Fin 9, k.val ≤ 3 → eqv k ∈ O4 := fun k hk => by
        fin_cases k
        · exact hyO4
        · exact Finset.mem_coe.mp A4.snd.2
        · exact Finset.mem_coe.mp B4.fst.2
        · exact Finset.mem_coe.mp B4.snd.2
        all_goals (dsimp at hk; omega)
      have hge4 : ∀ k : Fin 9, k = 4 ∨ k = 5 ∨ k = 6 → eqv k ∈ E3 := fun k hk => by
        rcases hk with rfl | rfl | rfl <;> [change a ∈ E3; change b ∈ E3; change c ∈ E3] <;> rw [hE3_eq] <;> simp
      have hi7 : i ≠ 7 := fun h => h7 (by simp [h])
      have hi8 : i ≠ 8 := fun h => h8 (by simp [h])
      have hj7 : j ≠ 7 := fun h => h7 (by simp [h])
      have hj8 : j ≠ 8 := fun h => h8 (by simp [h])
      by_cases hi3 : i.val ≤ 3 <;> by_cases hj3 : j.val ≤ 3
      · exact ⟨hle3 i hi3, hle3 j hj3⟩
      · exfalso; exact hno_cross (eqv j) (hge4 j (by omega)) (eqv i) (hle3 i hi3) hab'.symm
      · exfalso; exact hno_cross (eqv i) (hge4 i (by omega)) (eqv j) (hle3 j hj3) hab'
      · exfalso
        have hi456 : i = 4 ∨ i = 5 ∨ i = 6 := by omega
        have hj456 : j = 4 ∨ j = 5 ∨ j = 6 := by omega
        rcases hi456 with rfl | rfl | rfl <;> rcases hj456 with rfl | rfl | rfl
        · exact hab'.ne rfl
        · exact h45 rfl
        · exact h46 rfl
        · exact h45 Sym2.eq_swap
        · exact hab'.ne rfl
        · exact h56 rfl
        · exact h46 Sym2.eq_swap
        · exact h56 Sym2.eq_swap
        · exact hab'.ne rfl
    have he4 : s((⟨eqv i, Finset.mem_coe.mpr hi_O4.1⟩ : {x : W // x ∈ (O4 : Set W)}),
        ⟨eqv j, Finset.mem_coe.mpr hi_O4.2⟩) ∈ G4.edgeSet := hab'
    rw [← hcl4.1.2, heu_AB4] at he4
    have hm : Sym2.map emb s((⟨eqv i, Finset.mem_coe.mpr hi_O4.1⟩ : {x : W // x ∈ (O4 : Set W)}),
        ⟨eqv j, Finset.mem_coe.mpr hi_O4.2⟩) = s(i, j) := by simp [emb]
    rcases he4 with h1 | h2
    · left; rw [← hm]; simp only [P1, PathPiece.map, Walk.mem_edges_toSubgraph, Walk.edges_map, List.mem_map]
      exact ⟨_, (Walk.mem_edges_toSubgraph _).mp h1, rfl⟩
    · right; rw [← hm]; simp only [P2, PathPiece.map, Walk.mem_edges_toSubgraph, Walk.edges_map, List.mem_map]
      exact ⟨_, (Walk.mem_edges_toSubgraph _).mp h2, rfl⟩
  obtain ⟨L0, hdec0, hlen0, hy2⟩ := template3_fin9
    (fun v hv => hu1_adj (eqv v) (fun h => hv (eqv.injective h)))
    (fun v hv => hu2_adj (eqv v) (fun h => hv (eqv.injective h)))
    hK3_adj.1 hK3_adj.2.1 hK3_adj.2.2
    P1 P2 (by change eqv.symm A4.fst.1 = 0; rw [hA4f]; exact eqv.symm_apply_eq.mpr rfl)
    (eqv.symm_apply_eq.mpr rfl) (eqv.symm_apply_eq.mpr rfl) (eqv.symm_apply_eq.mpr rfl)
    hP12_disj (hsupp_avoid A4) (hsupp_avoid B4) hcov
  exact lift_fin9_five_paths y t ht0 eqv 0 rfl L0 hdec0 hlen0 hy2

/-- **2-Universal `|V_E(B)| = 5` `t ≡ 0` Theorem (`pTree_at_two_univ_g5_card9`):**
If `|W| = 9`, `|V_E(B)| = 5`, `Odd (B.degree y)`, `t v = 0` for all `v ≠ y`, `u₁ ≠ u₂` are
both universal (`B.degree = 8`), `y` is adjacent to all 3 other odd vertices, and some
`w₀ ∈ V_E(B)` is NOT adjacent to `y`, then `PTree` holds at `(y, t)`! -/
private lemma pTree_at_two_univ_g5_card9 {W : Type*} [Fintype W] [DecidableEq W]
    (B : SimpleGraph W) [DecidableRel B.Adj]
    (hcard : Fintype.card W = 9)
    (hg5 : (C1OrderedEvenMatching.evenVerts B).card = 5)
    (y : W) (hy_odd : Odd (B.degree y))
    (t : W → ℕ) (ht0 : ∀ v : W, v ≠ y → t v = 0)
    (u₁ u₂ : W) (hu12 : u₁ ≠ u₂) (hdu1 : B.degree u₁ = 8) (hdu2 : B.degree u₂ = 8)
    (hy_adj_odd : ∀ v : W, v ≠ y → Odd (B.degree v) → B.Adj y v)
    (w₀ : W) (hw0_ev : Even (B.degree w₀)) (hw0_nadj : ¬ B.Adj y w₀) :
    ∃ L : List (PathPiece B),
      IsPathListDecomp B L ∧
      (∑ v ∈ Finset.univ.erase y, Nat.dist (endCount L v) (t v)) + 1 ≤ 9 ∧
      endCount L y + ∑ v ∈ Finset.univ.erase y, Nat.dist (endCount L v) (t v) ≤ 10 := by
  classical
  have hadj_univ : ∀ (u : W), B.degree u = 8 → ∀ v : W, v ≠ u → B.Adj u v := by
    intro u hdu v hvu
    have hNu : B.neighborFinset u = Finset.univ.erase u :=
      Finset.eq_of_subset_of_card_le
        (fun x hx => Finset.mem_erase.mpr ⟨((mem_neighborFinset B u x).mp hx).ne.symm, Finset.mem_univ x⟩)
        (by rw [Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, hcard,
          B.card_neighborFinset_eq_degree, hdu])
    exact (mem_neighborFinset B u v).mp (hNu ▸ Finset.mem_erase.mpr ⟨hvu, Finset.mem_univ v⟩)
  have hu1_adj := hadj_univ u₁ hdu1
  have hu2_adj := hadj_univ u₂ hdu2
  have hu1_ev : Even (B.degree u₁) := ⟨4, by omega⟩
  have hu2_ev : Even (B.degree u₂) := ⟨4, by omega⟩
  have hu1E : u₁ ∈ C1OrderedEvenMatching.evenVerts B := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu1_ev⟩
  have hu2E : u₂ ∈ C1OrderedEvenMatching.evenVerts B := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu2_ev⟩
  have hu1y : u₁ ≠ y := fun h => Nat.not_even_iff_odd.mpr hy_odd (h ▸ hu1_ev)
  have hu2y : u₂ ≠ y := fun h => Nat.not_even_iff_odd.mpr hy_odd (h ▸ hu2_ev)
  let E3 := ((C1OrderedEvenMatching.evenVerts B).erase u₁).erase u₂
  have hE3_card : E3.card = 3 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hu12.symm, hu2E⟩),
      Finset.card_erase_of_mem hu1E, hg5]
  let O4 := Finset.univ \ C1OrderedEvenMatching.evenVerts B
  have hO4_card : O4.card = 4 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hcard, hg5]
  have hyO4 : y ∈ O4 := Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, fun h =>
    Nat.not_even_iff_odd.mpr hy_odd (Finset.mem_filter.mp h).2⟩
  have hO3_card : (O4.erase y).card = 3 := by rw [Finset.card_erase_of_mem hyO4, hO4_card]
  obtain ⟨o₁, o₂, o₃, ho12, ho13, ho23, hO3_eq⟩ := Finset.card_eq_three.mp hO3_card
  have hO4_eq : O4 = {y, o₁, o₂, o₃} := by rw [← Finset.insert_erase hyO4, hO3_eq]
  have hO_odd : ∀ v ∈ O4, Odd (B.degree v) := fun v hv => by
    have hne : ¬ Even (B.degree v) := fun h => (Finset.mem_sdiff.mp hv).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ v, h⟩)
    exact Nat.not_even_iff_odd.mp hne
  have ho_ney : o₁ ≠ y ∧ o₂ ≠ y ∧ o₃ ≠ y := by
    have h1 : o₁ ∈ O4.erase y := hO3_eq.symm ▸ by simp
    have h2 : o₂ ∈ O4.erase y := hO3_eq.symm ▸ by simp
    have h3 : o₃ ∈ O4.erase y := hO3_eq.symm ▸ by simp
    exact ⟨(Finset.mem_erase.mp h1).1, (Finset.mem_erase.mp h2).1, (Finset.mem_erase.mp h3).1⟩
  have ho_odd : Odd (B.degree o₁) ∧ Odd (B.degree o₂) ∧ Odd (B.degree o₃) :=
    ⟨hO_odd o₁ (by rw [hO4_eq]; simp), hO_odd o₂ (by rw [hO4_eq]; simp), hO_odd o₃ (by rw [hO4_eq]; simp)⟩
  have hw0E3 : w₀ ∈ E3 := by
    have hw0_u1 : w₀ ≠ u₁ := fun h => hw0_nadj (h ▸ (hu1_adj y hu1y.symm).symm)
    have hw0_u2 : w₀ ≠ u₂ := fun h => hw0_nadj (h ▸ (hu2_adj y hu2y.symm).symm)
    exact Finset.mem_erase.mpr ⟨hw0_u2, Finset.mem_erase.mpr ⟨hw0_u1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw0_ev⟩⟩⟩
  -- Split on whether there exists a THIRD universal vertex `r₃ ∈ E3` (`B.degree r₃ = 8`)!
  by_cases h3univ : ∃ r₃ ∈ E3, B.degree r₃ = 8
  · -- **CASE 1: Three universal vertices `{u₁, u₂, r₃}` → `Template 4`!**
    rcases h3univ with ⟨r₃, hr3E3, hdr3⟩
    have hr3_adj := hadj_univ r₃ hdr3
    have hr3_y : r₃ ≠ y := fun hy => Nat.not_even_iff_odd.mpr hy_odd
      (hy ▸ (Finset.mem_filter.mp (Finset.erase_subset _ _ (Finset.erase_subset _ _ hr3E3))).2)
    have hr3_ne_w0 : r₃ ≠ w₀ := fun h => hw0_nadj (h ▸ (hr3_adj y hr3_y.symm).symm)
    have hE1_card : ((E3.erase r₃).erase w₀).card = 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hr3_ne_w0.symm, hw0E3⟩),
        Finset.card_erase_of_mem hr3E3, hE3_card]
    obtain ⟨r₄, hr4_eq⟩ := Finset.card_eq_one.mp hE1_card
    have hr4_in : r₄ ∈ (E3.erase r₃).erase w₀ := hr4_eq ▸ Finset.mem_singleton_self r₄
    have hr4E3 : r₄ ∈ E3 := Finset.erase_subset _ _ (Finset.erase_subset _ _ hr4_in)
    have hE3_eq : E3 = {w₀, r₄, r₃} := by
      rw [← Finset.insert_erase hr3E3, ← Finset.insert_erase (Finset.mem_erase.mpr ⟨hr3_ne_w0.symm, hw0E3⟩), hr4_eq]
      ext x; simp [or_comm, or_left_comm]
    exact pTree_two_univ_three_univ B hcard y hy_odd t ht0 u₁ u₂ r₃ w₀ r₄ o₁ o₂ o₃
      hu12 hu1y hu2y hu1_adj hu2_adj hr3_adj hu1E hu2E
      (Finset.erase_subset _ _ (Finset.erase_subset _ _ hr3E3))
      (Finset.erase_subset _ _ (Finset.erase_subset _ _ hw0E3))
      (Finset.erase_subset _ _ (Finset.erase_subset _ _ hr4E3))
      hE3_eq hO4_eq ho12 ho13 ho23 ho_ney ho_odd hy_adj_odd hw0_ev hw0_nadj
      (Finset.mem_erase.mp hr4_in).1.symm hr3_ne_w0
      (Finset.mem_erase.mp (Finset.mem_of_mem_erase hr4_in)).1
      (Finset.mem_erase.mp (Finset.mem_of_mem_erase hr3E3)).1 (Finset.mem_erase.mp hr3E3).1
      (Finset.mem_erase.mp (Finset.mem_of_mem_erase hw0E3)).1 (Finset.mem_erase.mp hw0E3).1
      (Finset.mem_erase.mp (Finset.mem_of_mem_erase hr4E3)).1 (Finset.mem_erase.mp hr4E3).1
  · -- **CASE 2: No 3rd universal vertex (`∀ v ∈ E3, B.degree v ≤ 6`) → `G7 = B - {u₁, u₂}` has `Δ(G7) ≤ 5`!**
    push Not at h3univ
    let S7 : Set W := {x : W | x ≠ u₁ ∧ x ≠ u₂}
    let G7 := B.induce S7
    have hcard7 : Fintype.card {x : W // x ∈ S7} = 7 := by
      have h1 : (Finset.univ.filter (fun x : W => x ≠ u₁ ∧ x ≠ u₂)) = (Finset.univ.erase u₁).erase u₂ := by
        ext x; simp [and_comm]
      change Fintype.card {x : W // x ≠ u₁ ∧ x ≠ u₂} = 7
      rw [Fintype.card_subtype, h1, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hu12.symm, Finset.mem_univ u₂⟩),
        Finset.card_erase_of_mem (Finset.mem_univ u₁), Finset.card_univ, hcard]
    have hG7_deg : ∀ v : {x : W // x ∈ S7}, G7.degree v + 2 = B.degree v.1 := by
      intro v
      rw [← G7.card_neighborFinset_eq_degree, ← B.card_neighborFinset_eq_degree]
      have hbij : (G7.neighborFinset v).card = (((B.neighborFinset v.1).erase u₁).erase u₂).card := by
        refine Finset.card_bij (fun x _ => x.1) ?_ (fun _ _ _ _ h => Subtype.ext h) ?_
        · intro x hx
          exact Finset.mem_erase.mpr ⟨x.2.2, Finset.mem_erase.mpr ⟨x.2.1, (mem_neighborFinset B v.1 x.1).mpr ((mem_neighborFinset G7 v x).mp hx)⟩⟩
        · intro z hz
          have hz2 : z ≠ u₂ := (Finset.mem_erase.mp hz).1
          have hz1 : z ≠ u₁ := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hz)).1
          have hzN := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hz)
          exact ⟨⟨z, hz1, hz2⟩, (mem_neighborFinset G7 v ⟨z, hz1, hz2⟩).mpr ((mem_neighborFinset B v.1 z).mp hzN), rfl⟩
      have hu1N : u₁ ∈ B.neighborFinset v.1 := (mem_neighborFinset B v.1 u₁).mpr (hu1_adj v.1 v.2.1).symm
      have hu2N : u₂ ∈ (B.neighborFinset v.1).erase u₁ :=
        Finset.mem_erase.mpr ⟨hu12.symm, (mem_neighborFinset B v.1 u₂).mpr (hu2_adj v.1 v.2.2).symm⟩
      rw [hbij, Finset.card_erase_of_mem hu2N, Finset.card_erase_of_mem hu1N]
      have hge2 : 2 ≤ (B.neighborFinset v.1).card := by
        have hsub : ({u₁, u₂} : Finset W) ⊆ B.neighborFinset v.1 := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl; exact hu1N; exact Finset.mem_of_mem_erase hu2N
        exact (Finset.card_pair hu12) ▸ Finset.card_le_card hsub
      omega
    have hG7_ev_iff : ∀ v : {x : W // x ∈ S7}, Even (G7.degree v) ↔ v.1 ∈ E3 := fun v => by
      have hd := hG7_deg v
      constructor
      · intro hev
        have hBv : Even (B.degree v.1) := by rcases hev with ⟨k, hk⟩; exact ⟨k + 1, by omega⟩
        exact Finset.mem_erase.mpr ⟨v.2.2, Finset.mem_erase.mpr ⟨v.2.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hBv⟩⟩⟩
      · intro hvE3
        have hBv : Even (B.degree v.1) := (Finset.mem_filter.mp (Finset.erase_subset _ _ (Finset.erase_subset _ _ hvE3))).2
        rcases hBv with ⟨k, hk⟩; exact ⟨k - 1, by omega⟩
    have hG7_ev_le4 : ∀ v : {x : W // x ∈ S7}, Even (G7.degree v) → G7.degree v ≤ 4 := fun v hv => by
      have hvE3 := (hG7_ev_iff v).mp hv
      have hne8 := h3univ v.1 hvE3
      have hlt9 : B.degree v.1 < 9 := hcard ▸ B.degree_lt_card_verts v.1
      have hBv : Even (B.degree v.1) := (Finset.mem_filter.mp (Finset.erase_subset _ _ (Finset.erase_subset _ _ hvE3))).2
      have hd := hG7_deg v
      rcases hBv with ⟨k, hk⟩; omega
    have hG7_Δ5 : ∀ v : {x : W // x ∈ S7}, G7.degree v ≤ 5 := fun v => by
      rcases Nat.even_or_odd (G7.degree v) with hev | hodd
      · have := hG7_ev_le4 v hev; omega
      · have hlt7 : G7.degree v < 7 := hcard7 ▸ G7.degree_lt_card_verts v
        rcases hodd with ⟨k, hk⟩; omega
    have hdisj_EO : ∀ a ∈ C1OrderedEvenMatching.evenVerts B, ∀ b ∈ O4, a ≠ b :=
      fun a ha b hb h => (Finset.mem_sdiff.mp hb).2 (h ▸ ha)
    have hO4_inS7 : ∀ x ∈ O4, x ∈ S7 := fun x hx =>
      ⟨(hdisj_EO _ hu1E _ hx).symm, (hdisj_EO _ hu2E _ hx).symm⟩
    let vy : {x : W // x ∈ S7} := ⟨y, hO4_inS7 y hyO4⟩
    let vo1 : {x : W // x ∈ S7} := ⟨o₁, hO4_inS7 o₁ (by rw [hO4_eq]; simp)⟩
    let vo2 : {x : W // x ∈ S7} := ⟨o₂, hO4_inS7 o₂ (by rw [hO4_eq]; simp)⟩
    let vo3 : {x : W // x ∈ S7} := ⟨o₃, hO4_inS7 o₃ (by rw [hO4_eq]; simp)⟩
    have hnd4_O : [vy, vo1, vo2, vo3].Nodup := by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil, not_or,
        Subtype.ext_iff, vy, vo1, vo2, vo3, and_true]
      exact ⟨⟨ho_ney.1.symm, ho_ney.2.1.symm, ho_ney.2.2.symm⟩, ⟨ho12, ho13⟩, ⟨ho23, not_false⟩⟩
    have hO_odd7 : ∀ v ∈ ({vy, vo1, vo2, vo3} : Finset {x : W // x ∈ S7}), Odd (G7.degree v) := by
      intro v hv
      rw [← Nat.not_even_iff_odd]; intro hev
      have hvE3 := (hG7_ev_iff v).mp hev
      have hvE : v.1 ∈ C1OrderedEvenMatching.evenVerts B := Finset.erase_subset _ _ (Finset.erase_subset _ _ hvE3)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl | rfl
      · exact hdisj_EO _ hvE _ hyO4 rfl
      · exact hdisj_EO _ hvE _ (by rw [hO4_eq]; simp [vo1]) rfl
      · exact hdisj_EO _ hvE _ (by rw [hO4_eq]; simp [vo2]) rfl
      · exact hdisj_EO _ hvE _ (by rw [hO4_eq]; simp [vo3]) rfl
    have hE3_sub : E3 ⊆ C1OrderedEvenMatching.evenVerts B := fun x hx =>
      Finset.erase_subset _ _ (Finset.erase_subset _ _ hx)
    have hE3_in7 : ∀ x ∈ E3, x ≠ u₁ ∧ x ≠ u₂ := fun x hx =>
      ⟨(Finset.mem_erase.mp (Finset.mem_of_mem_erase hx)).1, (Finset.mem_erase.mp hx).1⟩
    -- Helper: from ANY clean decomposition `L7` of `G7` with `(evenSupport G7 L7).card ≤ 1`, conclude via Template 1 or 2!
    have hfrom_L7 : ∀ (L7 : List (PathPiece G7)), IsCleanDecomp G7 L7 → (evenSupport G7 L7).card ≤ 1 →
        ∃ L : List (PathPiece B),
          IsPathListDecomp B L ∧
          (∑ v ∈ Finset.univ.erase y, Nat.dist (endCount L v) (t v)) + 1 ≤ 9 ∧
          endCount L y + ∑ v ∈ Finset.univ.erase y, Nat.dist (endCount L v) (t v) ≤ 10 := by
      intro L7 hcl7 hS_le1
      have hsum_L7 : ∑ v : {x : W // x ∈ S7}, endCount L7 v = 4 + 2 * (evenSupport G7 L7).card := by
        have hpart := Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset {x : W // x ∈ S7}))
          (p := fun v => Even (G7.degree v)) (f := fun v => endCount L7 v)
        have hodd_f : Finset.univ.filter (fun v : {x : W // x ∈ S7} => ¬ Even (G7.degree v)) = {vy, vo1, vo2, vo3} := by
          ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_singleton, Subtype.ext_iff, vy, vo1, vo2, vo3, hG7_ev_iff]
          constructor
          · intro hnot
            have hvO : v.1 ∈ O4 := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h =>
              hnot (Finset.mem_erase.mpr ⟨v.2.2, Finset.mem_erase.mpr ⟨v.2.1, h⟩⟩)⟩
            rw [hO4_eq] at hvO; simpa using hvO
          · rintro (h | h | h | h) hm
            · exact hdisj_EO _ (hE3_sub hm) _ hyO4 h
            · exact hdisj_EO _ (hE3_sub hm) _ (by rw [hO4_eq]; simp) h
            · exact hdisj_EO _ (hE3_sub hm) _ (by rw [hO4_eq]; simp) h
            · exact hdisj_EO _ (hE3_sub hm) _ (by rw [hO4_eq]; simp) h
        have hsum_odd : ∑ v ∈ Finset.univ.filter (fun v : {x : W // x ∈ S7} => ¬ Even (G7.degree v)), endCount L7 v = 4 := by
          rw [hodd_f, Finset.sum_congr rfl (fun v hv => hcl7.2.1 v (hO_odd7 v hv)), Finset.sum_const, smul_eq_mul, mul_one]
          have := List.toFinset_card_of_nodup hnd4_O; simpa using this
        have hsum_ev : ∑ v ∈ Finset.univ.filter (fun v : {x : W // x ∈ S7} => Even (G7.degree v)), endCount L7 v =
            2 * (evenSupport G7 L7).card := by
          have hsub : evenSupport G7 L7 ⊆ Finset.univ.filter (fun v : {x : W // x ∈ S7} => Even (G7.degree v)) :=
            fun v hv => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (mem_evenSupport.mp hv).1⟩
          rw [← Finset.sum_sdiff hsub]
          have h0 : ∑ v ∈ (Finset.univ.filter (fun v : {x : W // x ∈ S7} => Even (G7.degree v))) \ evenSupport G7 L7,
              endCount L7 v = 0 := Finset.sum_eq_zero (fun v hv => by
            rcases Finset.mem_sdiff.mp hv with ⟨hv1, hv2⟩
            have hve := (Finset.mem_filter.mp hv1).2
            rcases hcl7.2.2 v hve with h0 | h2
            · exact h0
            · exact absurd (mem_evenSupport.mpr ⟨hve, h2⟩) hv2)
          rw [h0, zero_add, Finset.sum_congr rfl (fun v hv => (mem_evenSupport.mp hv).2),
            Finset.sum_const, smul_eq_mul, mul_comm]
        rw [← hpart, hsum_ev, hsum_odd]; omega
      have hlen_eq : 2 * L7.length = 4 + 2 * (evenSupport G7 L7).card := by
        rw [← C5BlockReduction.sum_endCount_eq_two_mul_length L7, hsum_L7]
      by_cases hS0 : (evenSupport G7 L7).card = 0
      · have hlen2 : L7.length = 2 := by omega
        exact pTree_two_univ_L7_s0 B hcard y t ht0 u₁ u₂ hu12 hu1y hu2y hu1_adj hu2_adj hu1E hu2E
          E3 O4 hE3_card hE3_sub hE3_in7 hdisj_EO hyO4 o₁ o₂ o₃ hO4_eq
          vy vo1 vo2 vo3 rfl rfl rfl rfl hnd4_O hO_odd7 L7 hcl7 hlen2
      · have hS1 : (evenSupport G7 L7).card = 1 := by omega
        have hlen3 : L7.length = 3 := by omega
        exact pTree_two_univ_L7_s1 B hcard y t ht0 u₁ u₂ hu12 hu1_adj hu2_adj hu1E hu2E
          E3 O4 hE3_card hE3_sub hE3_in7 hdisj_EO hyO4 o₁ o₂ o₃ hO4_eq
          vy vo1 vo2 vo3 rfl rfl rfl rfl hnd4_O hG7_ev_iff hG7_ev_le4 hO_odd7 L7 hcl7 hS1 hlen3
    -- Now dispatch on `G7.Connected`, isolated vertex in `G7`, or disjoint `K₃`!
    by_cases hconn7 : G7.Connected
    · have hcard7_ge6 : 6 ≤ Fintype.card {x : W // x ∈ S7} := by omega
      have hHC7 : HalfClean G7 := halfClean_of_connected_card_ge_six_deg_le_five G7 hconn7 hcard7_ge6 hG7_Δ5
      obtain ⟨L7, hcl7, hhalf7⟩ := hHC7 (C1OrderedEvenMatching.evenVerts G7) (fun v hv => (Finset.mem_filter.mp hv).2)
      have hcard_ev7 : (C1OrderedEvenMatching.evenVerts G7).card = 3 := by
        have hbij : (C1OrderedEvenMatching.evenVerts G7).card = E3.card := by
          refine Finset.card_bij (fun v _ => v.1) (fun v hv => (hG7_ev_iff v).mp (Finset.mem_filter.mp hv).2)
            (fun _ _ _ _ h => Subtype.ext h) (fun x hx => ?_)
          exact ⟨⟨x, (Finset.mem_erase.mp (Finset.mem_of_mem_erase hx)).1, (Finset.mem_erase.mp hx).1⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hG7_ev_iff _).mpr hx⟩, rfl⟩
        rw [hbij, hE3_card]
      have hS_eq : C1OrderedEvenMatching.evenVerts G7 ∩ evenSupport G7 L7 = evenSupport G7 L7 :=
        Finset.inter_eq_right.mpr (fun v hv => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (mem_evenSupport.mp hv).1⟩)
      rw [hS_eq, hcard_ev7] at hhalf7
      exact hfrom_L7 L7 hcl7 (by omega)
    · by_cases hiso : ∃ z : {x : W // x ∈ S7}, G7.degree z = 0
      · -- Isolated vertex `z` in `G7`: `G7 - z` has `|V_E| = 2` → `HalfClean` → clean `L7` with `|S(L7)| ≤ 1`!
        rcases hiso with ⟨z, hdz0⟩
        let G6 := G7.induce {v : {x : W // x ∈ S7} | v ≠ z}
        have hz_nadj : ∀ v : {x : W // x ∈ S7}, ¬ G7.Adj z v := fun v hv => by
          have : 0 < (G7.neighborFinset z).card := Finset.card_pos.mpr ⟨v, (mem_neighborFinset G7 z v).mpr hv⟩
          rw [G7.card_neighborFinset_eq_degree, hdz0] at this; omega
        have hG6_deg : ∀ v : {v : {x : W // x ∈ S7} // v ≠ z}, G6.degree v = G7.degree v.1 := fun v => by
          rw [← G6.card_neighborFinset_eq_degree, ← G7.card_neighborFinset_eq_degree]
          refine Finset.card_bij (fun x _ => x.1) (fun x hx => (mem_neighborFinset G7 v.1 x.1).mpr ((mem_neighborFinset G6 v x).mp hx))
            (fun _ _ _ _ h => Subtype.ext h) (fun w hw => ?_)
          have hwz : w ≠ z := fun h => hz_nadj v.1 (h ▸ ((mem_neighborFinset G7 v.1 w).mp hw).symm)
          exact ⟨⟨w, hwz⟩, (mem_neighborFinset G6 v ⟨w, hwz⟩).mpr ((mem_neighborFinset G7 v.1 w).mp hw), rfl⟩
        have hzE3 : z.1 ∈ E3 := (hG7_ev_iff z).mp (by rw [hdz0]; exact ⟨0, rfl⟩)
        have hcard_ev6 : (C1OrderedEvenMatching.evenVerts G6).card = 2 := by
          have hbij : (C1OrderedEvenMatching.evenVerts G6).card = (E3.erase z.1).card := by
            refine Finset.card_bij (fun v _ => v.1.1) ?_ (fun _ _ _ _ h => Subtype.ext (Subtype.ext h)) ?_
            · intro v hv
              have hve : Even (G7.degree v.1) := hG6_deg v ▸ (Finset.mem_filter.mp hv).2
              exact Finset.mem_erase.mpr ⟨fun h => v.2 (Subtype.ext h), (hG7_ev_iff v.1).mp hve⟩
            · intro x hx
              have hxE3 := Finset.erase_subset _ _ hx
              have hx7 : x ∈ S7 := hE3_in7 x hxE3
              have hxz : (⟨x, hx7⟩ : {x : W // x ∈ S7}) ≠ z := fun h => (Finset.mem_erase.mp hx).1 (congrArg Subtype.val h)
              exact ⟨⟨⟨x, hx7⟩, hxz⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hG6_deg]; exact (hG7_ev_iff _).mpr hxE3⟩, rfl⟩
          rw [hbij, Finset.card_erase_of_mem hzE3, hE3_card]
        obtain ⟨L6, hcl6, hhalf6⟩ := Erdos583.T2EvenG4PTree.halfClean_of_evenVerts_card_le_two G6 (by omega)
          (C1OrderedEvenMatching.evenVerts G6) (fun v hv => (Finset.mem_filter.mp hv).2)
        have hS6_le1 : (evenSupport G6 L6).card ≤ 1 := by
          have hseq : C1OrderedEvenMatching.evenVerts G6 ∩ evenSupport G6 L6 = evenSupport G6 L6 :=
            Finset.inter_eq_right.mpr (fun v hv => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (mem_evenSupport.mp hv).1⟩)
          rw [hseq, hcard_ev6] at hhalf6; omega
        let emb6 : G6 →g G7 := { toFun := Subtype.val, map_rel' := id }
        let L7 := L6.map (PathPiece.map emb6 Subtype.val_injective)
        have hpd7 : PairwiseEdgeDisj L7 := hcl6.1.1.map emb6 Subtype.val_injective
        have hu7 : edgeUnion L7 = G7.edgeSet := by
          rw [edgeUnion_map emb6 Subtype.val_injective, hcl6.1.2]
          ext e; simp only [Set.mem_image]
          constructor
          · rintro ⟨e', he', rfl⟩; induction e' using Sym2.ind with | _ a b => exact he'
          · intro he; induction e using Sym2.ind with | _ a b =>
            have haz : a ≠ z := fun h => hz_nadj b (h ▸ he)
            have hbz : b ≠ z := fun h => hz_nadj a (h ▸ he.symm)
            exact ⟨s(⟨a, haz⟩, ⟨b, hbz⟩), he, rfl⟩
        have hec7_z : endCount L7 z = 0 := by
          rw [endCount, List.countP_eq_zero]; intro P hP
          rcases List.mem_map.mp hP with ⟨Q, _, rfl⟩
          intro h; rw [decide_eq_true_eq] at h
          rcases h with h | h
          · exact Q.fst.2 h.symm
          · exact Q.snd.2 h.symm
        have hec7_ne : ∀ v : {x : W // x ∈ S7}, (hv : v ≠ z) → endCount L7 v = endCount L6 ⟨v, hv⟩ := fun v hv =>
          endCount_map_apply emb6 Subtype.val_injective L6 ⟨v, hv⟩
        have hcl7 : IsCleanDecomp G7 L7 := by
          refine ⟨⟨hpd7, hu7⟩, ?_, ?_⟩
          · intro v hv_odd
            have hvz : v ≠ z := fun h => by subst v; rw [hdz0] at hv_odd; rcases hv_odd with ⟨k, hk⟩; omega
            rw [hec7_ne v hvz]; exact hcl6.2.1 ⟨v, hvz⟩ (by rw [hG6_deg]; exact hv_odd)
          · intro v hv_ev
            by_cases hvz : v = z
            · subst v; exact Or.inl hec7_z
            · rw [hec7_ne v hvz]; exact hcl6.2.2 ⟨v, hvz⟩ (by rw [hG6_deg]; exact hv_ev)
        have hS7_le1 : (evenSupport G7 L7).card ≤ 1 := by
          have hcard_eq : (evenSupport G7 L7).card = (evenSupport G6 L6).card := by
            refine Finset.card_bij (fun v hv => ⟨v, fun h => by subst v; have := (mem_evenSupport.mp hv).2; omega⟩) ?_
              (fun _ _ _ _ h => congrArg Subtype.val h) ?_
            · intro v hv
              have hvz : v ≠ z := fun h => by subst v; have := (mem_evenSupport.mp hv).2; omega
              rcases mem_evenSupport.mp hv with ⟨hve, hv2⟩
              exact mem_evenSupport.mpr ⟨by rw [hG6_deg]; exact hve, by rw [← hec7_ne v hvz]; exact hv2⟩
            · intro v hv
              rcases mem_evenSupport.mp hv with ⟨hve, hv2⟩
              exact ⟨v.1, mem_evenSupport.mpr ⟨by rwa [hG6_deg] at hve, by rw [hec7_ne v.1 v.2]; exact hv2⟩, Subtype.ext rfl⟩
          omega
        exact hfrom_L7 L7 hcl7 hS7_le1
      · -- **Subcase 2c (`G7` disconnected and min degree `≥ 2` on `E3`) → Disjoint `K₃` on `E3` (`Template 3`)!!**
        push Not at hiso
        have hge2_E3 : ∀ v : {x : W // x ∈ S7}, Even (G7.degree v) → 2 ≤ G7.degree v := fun v hv => by
          have hne0 := hiso v; rcases hv with ⟨k, hk⟩; omega
        have hy_reach_O : ∀ v ∈ ({vy, vo1, vo2, vo3} : Finset {x : W // x ∈ S7}), G7.Reachable vy v := by
          intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
          rcases hv with rfl | rfl | rfl | rfl
          · exact Reachable.refl _
          · exact Adj.reachable (hy_adj_odd o₁ ho_ney.1 ho_odd.1)
          · exact Adj.reachable (hy_adj_odd o₂ ho_ney.2.1 ho_odd.2.1)
          · exact Adj.reachable (hy_adj_odd o₃ ho_ney.2.2 ho_odd.2.2)
        have hnot_reach_ex : ∃ v : {x : W // x ∈ S7}, ¬ G7.Reachable vy v := by
          by_contra hall; push Not at hall
          have : Nonempty {x : W // x ∈ S7} := ⟨vy⟩
          exact hconn7 ⟨fun a b => (hall a).symm.trans (hall b)⟩
        rcases hnot_reach_ex with ⟨v0, hv0_nr⟩
        have hnr_ev : ∀ v : {x : W // x ∈ S7}, ¬ G7.Reachable vy v → Even (G7.degree v) := fun v hnr => by
          by_contra hnot
          have hvO : v ∈ ({vy, vo1, vo2, vo3} : Finset _) := by
            have hvE3 : v.1 ∉ E3 := fun h => hnot ((hG7_ev_iff v).mpr h)
            have hvO4 : v.1 ∈ O4 := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h =>
              hvE3 (Finset.mem_erase.mpr ⟨v.2.2, Finset.mem_erase.mpr ⟨v.2.1, h⟩⟩)⟩
            rw [hO4_eq] at hvO4; simp only [Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff, vy, vo1, vo2, vo3] at hvO4 ⊢; exact hvO4
          exact hnr (hy_reach_O v hvO)
        -- Every non-reachable vertex lies in `E3` and its neighbors are ALSO non-reachable!
        have hnr_sub : Finset.univ.filter (fun v : {x : W // x ∈ S7} => ¬ G7.Reachable vy v) ⊆ C1OrderedEvenMatching.evenVerts G7 :=
          fun v hv => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnr_ev v (Finset.mem_filter.mp hv).2⟩
        have hnr_ge3 : 3 ≤ (Finset.univ.filter (fun v : {x : W // x ∈ S7} => ¬ G7.Reachable vy v)).card := by
          have hsub : insert v0 (G7.neighborFinset v0) ⊆ Finset.univ.filter (fun v : {x : W // x ∈ S7} => ¬ G7.Reachable vy v) := by
            intro x hx; rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
            rcases Finset.mem_insert.mp hx with rfl | hxN
            · exact hv0_nr
            · exact fun hr => hv0_nr (hr.trans (Adj.reachable ((mem_neighborFinset G7 v0 x).mp hxN).symm))
          have h3 : 3 ≤ (insert v0 (G7.neighborFinset v0)).card := by
            rw [Finset.card_insert_of_notMem (by simp [mem_neighborFinset]), G7.card_neighborFinset_eq_degree]
            have := hge2_E3 v0 (hnr_ev v0 hv0_nr); omega
          exact h3.trans (Finset.card_le_card hsub)
        have hcard_ev7 : (C1OrderedEvenMatching.evenVerts G7).card = 3 := by
          have hbij : (C1OrderedEvenMatching.evenVerts G7).card = E3.card := by
            refine Finset.card_bij (fun v _ => v.1) (fun v hv => (hG7_ev_iff v).mp (Finset.mem_filter.mp hv).2)
              (fun _ _ _ _ h => Subtype.ext h) (fun x hx => ?_)
            exact ⟨⟨x, (Finset.mem_erase.mp (Finset.mem_of_mem_erase hx)).1, (Finset.mem_erase.mp hx).1⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hG7_ev_iff _).mpr hx⟩, rfl⟩
          rw [hbij, hE3_card]
        have hnr_eq_ev : Finset.univ.filter (fun v : {x : W // x ∈ S7} => ¬ G7.Reachable vy v) = C1OrderedEvenMatching.evenVerts G7 :=
          Finset.eq_of_subset_of_card_le hnr_sub (by omega)
        -- So EVERY vertex of `E3` is non-reachable from `vy`, has NO edge to `O4`, and has degree `≥ 2` inside `E3` (size 3) → `E3` is `K₃`!
        obtain ⟨a, b, c, hab, hac, hbc, hE3_eq⟩ := Finset.card_eq_three.mp hE3_card
        let va : {x : W // x ∈ S7} := ⟨a, hE3_in7 a (hE3_eq.symm ▸ by simp)⟩
        let vb : {x : W // x ∈ S7} := ⟨b, hE3_in7 b (hE3_eq.symm ▸ by simp)⟩
        let vc : {x : W // x ∈ S7} := ⟨c, hE3_in7 c (hE3_eq.symm ▸ by simp)⟩
        have hno_cross : ∀ x ∈ E3, ∀ z ∈ O4, ¬ B.Adj x z := by
          intro x hx z hz hadj
          let vx : {w : W // w ∈ S7} := ⟨x, hE3_in7 x hx⟩
          let vz : {w : W // w ∈ S7} := ⟨z, hO4_inS7 z hz⟩
          have hnr_x : ¬ G7.Reachable vy vx := by
            have hmem : vx ∈ Finset.univ.filter (fun v : {x : W // x ∈ S7} => ¬ G7.Reachable vy v) := by
              rw [hnr_eq_ev]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ vx, (hG7_ev_iff vx).mpr hx⟩
            exact (Finset.mem_filter.mp hmem).2
          have hr_z : G7.Reachable vy vz := by
            apply hy_reach_O vz
            rw [hO4_eq] at hz; simp only [Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff, vz, vy, vo1, vo2, vo3] at hz ⊢; exact hz
          exact hnr_x (hr_z.trans (Adj.reachable hadj.symm))
        have hK3_adj : B.Adj a b ∧ B.Adj b c ∧ B.Adj a c := by
          have hall_K3 : ∀ u v : {x : W // x ∈ S7}, u ∈ ({va, vb, vc} : Finset _) → v ∈ ({va, vb, vc} : Finset _) →
              u ≠ v → G7.Adj u v := by
            intro u v hu hv huv
            have hsub : G7.neighborFinset u ⊆ ({va, vb, vc} : Finset _).erase u := by
              intro w hw
              have hnr_u : ¬ G7.Reachable vy u := by
                have huE : u.1 ∈ E3 := by rw [hE3_eq]; simp only [Finset.mem_insert, Finset.mem_singleton] at hu ⊢; rcases hu with rfl | rfl | rfl <;> simp [va, vb, vc]
                have hmem : u ∈ Finset.univ.filter (fun v : {x : W // x ∈ S7} => ¬ G7.Reachable vy v) := by
                  rw [hnr_eq_ev]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ u, (hG7_ev_iff u).mpr huE⟩
                exact (Finset.mem_filter.mp hmem).2
              have hnr_w : ¬ G7.Reachable vy w := fun hr => hnr_u (hr.trans (Adj.reachable ((mem_neighborFinset G7 u w).mp hw).symm))
              have hwE3 : w.1 ∈ E3 := (hG7_ev_iff w).mp (hnr_ev w hnr_w)
              refine Finset.mem_erase.mpr ⟨((mem_neighborFinset G7 u w).mp hw).ne.symm, ?_⟩
              rw [hE3_eq] at hwE3; simp only [Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff, va, vb, vc] at hwE3 ⊢; exact hwE3
            have hge2 : 2 ≤ (G7.neighborFinset u).card := by
              rw [G7.card_neighborFinset_eq_degree]
              have huE : u.1 ∈ E3 := by rw [hE3_eq]; simp only [Finset.mem_insert, Finset.mem_singleton] at hu ⊢; rcases hu with rfl | rfl | rfl <;> simp [va, vb, vc]
              exact hge2_E3 u ((hG7_ev_iff u).mpr huE)
            have hcard_er : (({va, vb, vc} : Finset _).erase u).card = 2 := by
              rw [Finset.card_erase_of_mem hu, Finset.card_insert_of_notMem (by simp [Subtype.ext_iff, va, vb, vc, hab, hac]),
                Finset.card_pair (by simp [Subtype.ext_iff, vb, vc, hbc])]
            have heq := Finset.eq_of_subset_of_card_le hsub (by omega)
            exact (mem_neighborFinset G7 u v).mp (heq.symm ▸ Finset.mem_erase.mpr ⟨huv.symm, hv⟩)
          exact ⟨hall_K3 va vb (by simp) (by simp) (by simp [Subtype.ext_iff, va, vb, hab]),
                 hall_K3 vb vc (by simp) (by simp) (by simp [Subtype.ext_iff, vb, vc, hbc]),
                 hall_K3 va vc (by simp) (by simp) (by simp [Subtype.ext_iff, va, vc, hac])⟩
        exact pTree_two_univ_disjoint_K3 B hcard y t ht0 u₁ u₂ hu12 hu1y hu2y hu1_adj hu2_adj hu1E hu2E
          E3 O4 hE3_sub hE3_in7 hdisj_EO hO4_inS7 hO4_card hyO4 o₁ o₂ o₃ ho12 ho13 ho23 ho_ney hO4_eq
          hO_odd rfl rfl a b c hab hac hbc hE3_eq hno_cross hK3_adj

/- ## 4. Parity Transfer, Reusable `n = 9` `del-y` Runners, & Main Theorem `pTree_of_card_nine_g5` -/

/-- Exact walk incidence parity: for any walk `p` from `u` to `w` and any vertex `v`, the number of
edges of `p` incident to `v` has the same parity as `[v = u] + [v = w]`. -/
private lemma walk_inc_edges_parity {α : Type*} [DecidableEq α] {G : SimpleGraph α}
    {u w : α} (p : G.Walk u w) (v : α) :
    Even (p.edges.countP (fun e => decide (v ∈ e)) + (if v = u then 1 else 0) + (if v = w then 1 else 0)) := by
  induction p with
  | nil => by_cases h : v = u <;> simp [h]
  | @cons a b c hab q ih =>
    rw [Walk.edges_cons, List.countP_cons]
    have hab_ne : a ≠ b := hab.ne
    by_cases hva : v = a <;> by_cases hvb : v = b
    · exact absurd (hva.symm.trans hvb) hab_ne
    · subst hva
      have h1 : decide (v ∈ s(v, b)) = true := decide_eq_true (by simp)
      rw [if_pos h1, if_pos rfl]
      rw [if_neg hab_ne] at ih
      rcases ih with ⟨k, hk⟩; exact ⟨k + 1, by omega⟩
    · subst hvb
      have h1 : decide (v ∈ s(a, v)) = true := decide_eq_true (by simp)
      rw [if_pos h1, if_neg (Ne.symm hab_ne)]
      rw [if_pos rfl] at ih
      rcases ih with ⟨k, hk⟩; exact ⟨k, by omega⟩
    · rw [if_neg (by simp [hva, hvb]), if_neg hva]
      rw [if_neg hvb] at ih
      exact ih

/-- Every odd-degree vertex has `1 ≤ endCount L v` in ANY path decomposition `L` of `G`! -/
theorem odd_deg_implies_endCount_pos {W : Type*} [Fintype W] [DecidableEq W]
    {G : SimpleGraph W} [DecidableRel G.Adj]
    {L : List (PathPiece G)} (hdec : IsPathListDecomp G L)
    {v : W} (hodd : Odd (G.degree v)) :
    1 ≤ endCount L v := by
  classical
  by_contra hlt
  have hec0 : endCount L v = 0 := by omega
  have hnot_end : ∀ P ∈ L, v ≠ P.fst ∧ v ≠ P.snd := by
    intro P hP
    rw [endCount, List.countP_eq_zero] at hec0
    have h := hec0 P hP
    rw [decide_eq_true_eq, not_or] at h
    exact h
  have hpiece_even : ∀ P ∈ L, Even (P.walk.edges.toFinset.filter (fun e : Sym2 W => v ∈ e)).card := by
    intro P hP
    have hpar := walk_inc_edges_parity P.walk v
    have hne := hnot_end P hP
    rw [if_neg hne.1, if_neg hne.2, add_zero, add_zero] at hpar
    have hnd : P.walk.edges.Nodup := P.isPath.edges_nodup
    have hcard_eq : (P.walk.edges.toFinset.filter (fun e : Sym2 W => v ∈ e)).card =
        P.walk.edges.countP (fun e => decide (v ∈ e)) := by
      rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup (hnd.filter _)]
      congr 1; ext e; simp
    rw [hcard_eq]; exact hpar
  -- Partition `G.incidenceFinset v` across the edge-disjoint pieces of `L`!
  have hdeg_eq : ∀ (M : List (PathPiece G)), PairwiseEdgeDisj M →
      (∀ P ∈ M, Even (P.walk.edges.toFinset.filter (fun e : Sym2 W => v ∈ e)).card) →
      Even (M.foldr (fun (P : PathPiece G) acc => (P.walk.edges.toFinset.filter (fun e : Sym2 W => v ∈ e)) ∪ acc) ∅).card := by
    intro M hpd hevM
    induction M with
    | nil => simp
    | cons P rest ih =>
      have hcons := List.pairwise_cons.mp hpd
      have hdisj : Disjoint (P.walk.edges.toFinset.filter (fun e : Sym2 W => v ∈ e))
          (rest.foldr (fun (Q : PathPiece G) acc => (Q.walk.edges.toFinset.filter (fun e : Sym2 W => v ∈ e)) ∪ acc) ∅) := by
        rw [Finset.disjoint_left]; intro e heP heR
        have heP' : e ∈ P.walk.toSubgraph.edgeSet :=
          (Walk.mem_edges_toSubgraph _).mpr (List.mem_toFinset.mp (Finset.mem_filter.mp heP).1)
        have hmem_fold : ∀ (N : List (PathPiece G)),
            e ∈ N.foldr (fun (Q : PathPiece G) acc => (Q.walk.edges.toFinset.filter (fun e : Sym2 W => v ∈ e)) ∪ acc) ∅ →
            ∃ Q ∈ N, e ∈ Q.walk.toSubgraph.edgeSet := by
          intro N hN; induction N with
          | nil => simp at hN
          | cons Q tl ihN =>
            rcases Finset.mem_union.mp hN with hQ | htl
            · exact ⟨Q, List.mem_cons_self, (Walk.mem_edges_toSubgraph _).mpr (List.mem_toFinset.mp (Finset.mem_filter.mp hQ).1)⟩
            · rcases ihN htl with ⟨Q', hQ', heQ'⟩; exact ⟨Q', List.mem_cons_of_mem _ hQ', heQ'⟩
        rcases hmem_fold rest heR with ⟨Q, hQ, heQ⟩
        exact Set.disjoint_left.mp (hcons.1 Q hQ) heP' heQ
      simp only [List.foldr_cons]
      rw [Finset.card_union_of_disjoint hdisj]
      exact (hevM P List.mem_cons_self).add (ih hcons.2 (fun Q hQ => hevM Q (List.mem_cons_of_mem _ hQ)))
  have hev_fold := hdeg_eq L hdec.1 hpiece_even
  have hfold_eq : L.foldr (fun (P : PathPiece G) acc => (P.walk.edges.toFinset.filter (fun e : Sym2 W => v ∈ e)) ∪ acc) ∅ =
      G.incidenceFinset v := by
    ext e
    have hmem_fold : ∀ (N : List (PathPiece G)),
        e ∈ N.foldr (fun (Q : PathPiece G) acc => (Q.walk.edges.toFinset.filter (fun e : Sym2 W => v ∈ e)) ∪ acc) ∅ ↔
        (∃ Q ∈ N, e ∈ Q.walk.toSubgraph.edgeSet) ∧ v ∈ e := by
      intro N; induction N with
      | nil => simp
      | cons Q tl ihN =>
        simp only [List.foldr_cons, Finset.mem_union, Finset.mem_filter, List.mem_toFinset,
          ← Walk.mem_edges_toSubgraph, ihN, List.mem_cons]
        constructor
        · rintro (⟨h1, h2⟩ | ⟨⟨Q', hQ', h1⟩, h2⟩)
          · exact ⟨⟨Q, Or.inl rfl, h1⟩, h2⟩
          · exact ⟨⟨Q', Or.inr hQ', h1⟩, h2⟩
        · rintro ⟨⟨Q', rfl | hQ', h1⟩, h2⟩
          · exact Or.inl ⟨h1, h2⟩
          · exact Or.inr ⟨⟨Q', hQ', h1⟩, h2⟩
    rw [hmem_fold L, mem_incidenceFinset, SimpleGraph.incidenceSet, Set.mem_ofPred_eq, ← hdec.2]
    simp only [edgeUnion, Set.mem_iUnion, exists_prop, and_comm]
  rw [hfold_eq, G.card_incidenceFinset_eq_degree] at hev_fold
  exact Nat.not_even_iff_odd.mpr hodd hev_fold

/-- **Universal Parity Transfer:** Any `PTree` solution for `t₀ ≡ 0` automatically works for ANY
target `t` with `t v = 0` on all even vertices `v ≠ y` and `t v ∈ {0, 2}` on all odd vertices `v ≠ y`! -/
theorem ptree_of_t0_when_ev0_odd02 {W : Type*} [Fintype W] [DecidableEq W]
    {B : SimpleGraph W} [DecidableRel B.Adj]
    (y : W) (t : W → ℕ)
    (ht_ev : ∀ v : W, v ≠ y → Even (B.degree v) → t v = 0)
    (ht_odd : ∀ v : W, v ≠ y → Odd (B.degree v) → t v = 0 ∨ t v = 2)
    (L : List (PathPiece B)) (hdec : IsPathListDecomp B L)
    (h1 : (∑ v ∈ Finset.univ.erase y, Nat.dist (endCount L v) 0) + 1 ≤ Fintype.card W)
    (h2 : endCount L y + ∑ v ∈ Finset.univ.erase y, Nat.dist (endCount L v) 0 ≤ Fintype.card W + 1) :
    ∃ L' : List (PathPiece B),
      IsPathListDecomp B L' ∧
      (∑ v ∈ Finset.univ.erase y, Nat.dist (endCount L' v) (t v)) + 1 ≤ Fintype.card W ∧
      endCount L' y + ∑ v ∈ Finset.univ.erase y, Nat.dist (endCount L' v) (t v) ≤ Fintype.card W + 1 := by
  have hle : ∑ v ∈ Finset.univ.erase y, Nat.dist (endCount L v) (t v) ≤
      ∑ v ∈ Finset.univ.erase y, Nat.dist (endCount L v) 0 := by
    refine Finset.sum_le_sum (fun v hv => ?_)
    have hvy : v ≠ y := (Finset.mem_erase.mp hv).1
    rcases Nat.even_or_odd (B.degree v) with hev | hodd
    · rw [ht_ev v hvy hev]
    · have hpos := odd_deg_implies_endCount_pos hdec hodd
      rcases ht_odd v hvy hodd with ht0 | ht2
      · rw [ht0]
      · rw [ht2]; simp only [Nat.dist]; omega
  exact ⟨L, hdec, by omega, by omega⟩

/-- **Reusable `n = 9` `del-y` `0`-continuation runner:** lifts a clean decomposition `L_H` of
`H = deleteVertexEdges B y` via `insert_vertex_zero_cont` and discharges `PTree` directly from
the two integer inequalities! -/
theorem del_y_zero_cont_ptree {W : Type*} [Fintype W] [DecidableEq W]
    {B : SimpleGraph W} [DecidableRel B.Adj]
    (hcard : Fintype.card W = 9) (y : W) (t : W → ℕ)
    (ht_ev : ∀ v : W, v ≠ y → Even (B.degree v) → t v = 0 ∨ t v = 1)
    (ht_odd : ∀ v : W, v ≠ y → Odd (B.degree v) → t v = 0 ∨ t v = 2)
    {L_H : List (PathPiece (deleteVertexEdges B y))}
    (hclean_H : IsCleanDecomp (deleteVertexEdges B y) L_H)
    {R_ext : Finset W}
    (hR_ext_sub : R_ext ⊆ (B.neighborFinset y).filter (fun v => Even (B.degree v) ∧ t v = 0))
    (ext : List (W × Fin L_H.length))
    (hnd_v : (ext.map Prod.fst).Nodup) (hnd_i : (ext.map Prod.snd).Nodup)
    (hset : (ext.map Prod.fst).toFinset = R_ext ∪
      ((B.neighborFinset y).filter (fun v => Odd (B.degree v) ∧ t v = 0) ∩
        evenSupport (deleteVertexEdges B y) L_H))
    (hend : ∀ p ∈ ext, (L_H[p.2]).fst = p.1 ∨ (L_H[p.2]).snd = p.1)
    (hphi_le : ((B.neighborFinset y).filter (fun v => Even (B.degree v) ∧ t v = 0)).card +
      2 * ((((Finset.univ.erase y) \ B.neighborFinset y).filter (fun v => Even (B.degree v) ∧ t v = 0)) ∩
        evenSupport (deleteVertexEdges B y) L_H).card ≤
      2 * R_ext.card +
      (((Finset.univ.erase y) \ B.neighborFinset y).filter (fun v => Even (B.degree v) ∧ t v = 0)).card)
    (hsum_le : ((B.neighborFinset y).filter (fun v => Even (B.degree v) ∧ t v = 0)).card +
      2 * ((((Finset.univ.erase y) \ B.neighborFinset y).filter (fun v => Even (B.degree v) ∧ t v = 0)) ∩
        evenSupport (deleteVertexEdges B y) L_H).card +
      ext.length + (B.degree y - ext.length) % 2 ≤
      2 + 2 * R_ext.card +
      (((Finset.univ.erase y) \ B.neighborFinset y).filter (fun v => Even (B.degree v) ∧ t v = 0)).card) :
    ∃ L : List (PathPiece B),
      IsPathListDecomp B L ∧
      (∑ v ∈ Finset.univ.erase y, Nat.dist (endCount L v) (t v)) + 1 ≤ Fintype.card W ∧
      endCount L y + ∑ v ∈ Finset.univ.erase y, Nat.dist (endCount L v) (t v) ≤ Fintype.card W + 1 := by
  classical
  have hadj : ∀ p ∈ ext, B.Adj y p.1 := by
    intro p hp
    have hmem : p.1 ∈ (ext.map Prod.fst).toFinset := List.mem_toFinset.mpr (List.mem_map_of_mem hp)
    rw [hset] at hmem
    rcases Finset.mem_union.mp hmem with hR | hQ
    · exact (mem_neighborFinset B y p.1).mp (Finset.mem_filter.mp (hR_ext_sub hR)).1
    · exact (mem_neighborFinset B y p.1).mp (Finset.mem_filter.mp (Finset.mem_inter.mp hQ).1).1
  obtain ⟨L, hdec, hec_y, hec_nbr, hec_out⟩ :=
    insert_vertex_zero_cont y L_H hclean_H.1 ext hnd_v hnd_i hadj hend
  have hec_nbr' : ∀ w ∈ B.neighborFinset y,
      endCount L w =
        if w ∈ R_ext ∪ ((B.neighborFinset y).filter (fun v => Odd (B.degree v) ∧ t v = 0) ∩
            evenSupport (deleteVertexEdges B y) L_H)
        then endCount L_H w - 1 else endCount L_H w + 1 := by
    intro w hw; rw [hec_nbr w hw, ← hset]; simp [List.mem_toFinset]
  have hphi := del_y_phi_eq_gen y t ht_ev ht_odd hclean_H hR_ext_sub hec_nbr' hec_out
  dsimp only at hphi
  rw [hcard] at hphi ⊢
  exact ⟨L, hdec, by omega, by omega⟩

/-- **Reusable `n = 9` `del-y` `1`-continuation runner:** picks an avoiding path in `ext` for a
neighbor `x ∈ N \ (R_ext ∪ Q_hit)` via `exists_avoiding_in_matching` + `insert_vertex_one_cont`! -/
theorem del_y_one_cont_ptree {W : Type*} [Fintype W] [DecidableEq W]
    {B : SimpleGraph W} [DecidableRel B.Adj]
    (hcard : Fintype.card W = 9) (y : W) (t : W → ℕ)
    (ht_ev : ∀ v : W, v ≠ y → Even (B.degree v) → t v = 0 ∨ t v = 1)
    (ht_odd : ∀ v : W, v ≠ y → Odd (B.degree v) → t v = 0 ∨ t v = 2)
    {L_H : List (PathPiece (deleteVertexEdges B y))}
    (hclean_H : IsCleanDecomp (deleteVertexEdges B y) L_H)
    {R_ext : Finset W}
    (hR_ext_sub : R_ext ⊆ (B.neighborFinset y).filter (fun v => Even (B.degree v) ∧ t v = 0))
    (ext : List (W × Fin L_H.length))
    (hnd_v : (ext.map Prod.fst).Nodup) (hnd_i : (ext.map Prod.snd).Nodup)
    (hset : (ext.map Prod.fst).toFinset = R_ext ∪
      ((B.neighborFinset y).filter (fun v => Odd (B.degree v) ∧ t v = 0) ∩
        evenSupport (deleteVertexEdges B y) L_H))
    (hend : ∀ p ∈ ext, (L_H[p.2]).fst = p.1 ∨ (L_H[p.2]).snd = p.1)
    (x : W) (hxN : x ∈ B.neighborFinset y)
    (hx_not : x ∉ R_ext ∪ ((B.neighborFinset y).filter (fun v => Odd (B.degree v) ∧ t v = 0) ∩
      evenSupport (deleteVertexEdges B y) L_H))
    (hdeg_x : (deleteVertexEdges B y).degree x + endCount L_H x < 2 * ext.length)
    (hphi_le : ((B.neighborFinset y).filter (fun v => Even (B.degree v) ∧ t v = 0)).card +
      2 * ((((Finset.univ.erase y) \ B.neighborFinset y).filter (fun v => Even (B.degree v) ∧ t v = 0)) ∩
        evenSupport (deleteVertexEdges B y) L_H).card ≤
      2 * R_ext.card +
      (((Finset.univ.erase y) \ B.neighborFinset y).filter (fun v => Even (B.degree v) ∧ t v = 0)).card)
    (hsum_le : ((B.neighborFinset y).filter (fun v => Even (B.degree v) ∧ t v = 0)).card +
      2 * ((((Finset.univ.erase y) \ B.neighborFinset y).filter (fun v => Even (B.degree v) ∧ t v = 0)) ∩
        evenSupport (deleteVertexEdges B y) L_H).card +
      (ext.length - 1) + (B.degree y - (ext.length + 1)) % 2 ≤
      2 + 2 * R_ext.card +
      (((Finset.univ.erase y) \ B.neighborFinset y).filter (fun v => Even (B.degree v) ∧ t v = 0)).card) :
    ∃ L : List (PathPiece B),
      IsPathListDecomp B L ∧
      (∑ v ∈ Finset.univ.erase y, Nat.dist (endCount L v) (t v)) + 1 ≤ Fintype.card W ∧
      endCount L y + ∑ v ∈ Finset.univ.erase y, Nat.dist (endCount L v) (t v) ≤ Fintype.card W + 1 := by
  classical
  have hadj : ∀ p ∈ ext, B.Adj y p.1 := by
    intro p hp
    have hmem : p.1 ∈ (ext.map Prod.fst).toFinset := List.mem_toFinset.mpr (List.mem_map_of_mem hp)
    rw [hset] at hmem
    rcases Finset.mem_union.mp hmem with hR | hQ
    · exact (mem_neighborFinset B y p.1).mp (Finset.mem_filter.mp (hR_ext_sub hR)).1
    · exact (mem_neighborFinset B y p.1).mp (Finset.mem_filter.mp (Finset.mem_inter.mp hQ).1).1
  obtain ⟨w₀, i₀, ext_rest, hp0, hx_nsupp, hrest_sub, hnd_v', hnd_i', hset', hlen'⟩ :=
    exists_avoiding_in_matching hclean_H.1.1 ext hnd_v hnd_i x hdeg_x
  have hx_not' : x ∉ w₀ :: ext_rest.map Prod.fst := by
    intro hm
    have : x ∈ (ext.map Prod.fst).toFinset := hset' ▸ List.mem_toFinset.mpr hm
    exact hx_not (hset ▸ this)
  obtain ⟨L, hdec, hec_y, hec_nbr, hec_out⟩ :=
    insert_vertex_one_cont y L_H hclean_H.1 w₀ i₀ ext_rest x hnd_v' hnd_i'
      (hadj _ hp0) ((mem_neighborFinset B y x).mp hxN) (fun p hp => hadj p (hrest_sub p hp))
      (hend _ hp0) (fun p hp => hend p (hrest_sub p hp)) hx_not' hx_nsupp
  have hec_nbr' : ∀ w ∈ B.neighborFinset y,
      endCount L w =
        if w ∈ R_ext ∪ ((B.neighborFinset y).filter (fun v => Odd (B.degree v) ∧ t v = 0) ∩
            evenSupport (deleteVertexEdges B y) L_H)
        then endCount L_H w - 1 else endCount L_H w + 1 := by
    intro w hw; rw [hec_nbr w hw, ← hset, ← hset']; simp [List.mem_toFinset]
  have hphi := del_y_phi_eq_gen y t ht_ev ht_odd hclean_H hR_ext_sub hec_nbr' hec_out
  dsimp only at hphi
  rw [hcard] at hphi ⊢
  have hlen_sub : ext_rest.length = ext.length - 1 := by omega
  have hlen_add : ext_rest.length + 2 = ext.length + 1 := by omega
  rw [hlen_add, hlen_sub] at hec_y
  exact ⟨L, hdec, by omega, by omega⟩

/-- **Reusable `n = 9` `del-y` `2`-continuation runner:** extracts two distinct avoiding paths in
`ext` for `x₀ ≠ x₁ ∈ N \ (R_ext ∪ Q_hit)` via `exists_two_avoiding_in_matching` +
`insert_vertex_two_cont`! -/
theorem del_y_two_cont_ptree {W : Type*} [Fintype W] [DecidableEq W]
    {B : SimpleGraph W} [DecidableRel B.Adj]
    (hcard : Fintype.card W = 9) (y : W) (t : W → ℕ)
    (ht_ev : ∀ v : W, v ≠ y → Even (B.degree v) → t v = 0 ∨ t v = 1)
    (ht_odd : ∀ v : W, v ≠ y → Odd (B.degree v) → t v = 0 ∨ t v = 2)
    {L_H : List (PathPiece (deleteVertexEdges B y))}
    (hclean_H : IsCleanDecomp (deleteVertexEdges B y) L_H)
    {R_ext : Finset W}
    (hR_ext_sub : R_ext ⊆ (B.neighborFinset y).filter (fun v => Even (B.degree v) ∧ t v = 0))
    (ext : List (W × Fin L_H.length))
    (hnd_v : (ext.map Prod.fst).Nodup) (hnd_i : (ext.map Prod.snd).Nodup)
    (hset : (ext.map Prod.fst).toFinset = R_ext ∪
      ((B.neighborFinset y).filter (fun v => Odd (B.degree v) ∧ t v = 0) ∩
        evenSupport (deleteVertexEdges B y) L_H))
    (hend : ∀ p ∈ ext, (L_H[p.2]).fst = p.1 ∨ (L_H[p.2]).snd = p.1)
    (x₀ x₁ : W) (hx01 : x₀ ≠ x₁)
    (hx0N : x₀ ∈ B.neighborFinset y) (hx1N : x₁ ∈ B.neighborFinset y)
    (hx0_not : x₀ ∉ R_ext ∪ ((B.neighborFinset y).filter (fun v => Odd (B.degree v) ∧ t v = 0) ∩
      evenSupport (deleteVertexEdges B y) L_H))
    (hx1_not : x₁ ∉ R_ext ∪ ((B.neighborFinset y).filter (fun v => Odd (B.degree v) ∧ t v = 0) ∩
      evenSupport (deleteVertexEdges B y) L_H))
    (hdeg0 : (deleteVertexEdges B y).degree x₀ + endCount L_H x₀ < 2 * ext.length)
    (hdeg1 : (deleteVertexEdges B y).degree x₁ + endCount L_H x₁ + 2 < 2 * ext.length)
    (hphi_le : ((B.neighborFinset y).filter (fun v => Even (B.degree v) ∧ t v = 0)).card +
      2 * ((((Finset.univ.erase y) \ B.neighborFinset y).filter (fun v => Even (B.degree v) ∧ t v = 0)) ∩
        evenSupport (deleteVertexEdges B y) L_H).card ≤
      2 * R_ext.card +
      (((Finset.univ.erase y) \ B.neighborFinset y).filter (fun v => Even (B.degree v) ∧ t v = 0)).card)
    (hsum_le : ((B.neighborFinset y).filter (fun v => Even (B.degree v) ∧ t v = 0)).card +
      2 * ((((Finset.univ.erase y) \ B.neighborFinset y).filter (fun v => Even (B.degree v) ∧ t v = 0)) ∩
        evenSupport (deleteVertexEdges B y) L_H).card +
      (ext.length - 2) + (B.degree y - (ext.length + 2)) % 2 ≤
      2 + 2 * R_ext.card +
      (((Finset.univ.erase y) \ B.neighborFinset y).filter (fun v => Even (B.degree v) ∧ t v = 0)).card) :
    ∃ L : List (PathPiece B),
      IsPathListDecomp B L ∧
      (∑ v ∈ Finset.univ.erase y, Nat.dist (endCount L v) (t v)) + 1 ≤ Fintype.card W ∧
      endCount L y + ∑ v ∈ Finset.univ.erase y, Nat.dist (endCount L v) (t v) ≤ Fintype.card W + 1 := by
  classical
  have hadj : ∀ p ∈ ext, B.Adj y p.1 := by
    intro p hp
    have hmem : p.1 ∈ (ext.map Prod.fst).toFinset := List.mem_toFinset.mpr (List.mem_map_of_mem hp)
    rw [hset] at hmem
    rcases Finset.mem_union.mp hmem with hR | hQ
    · exact (mem_neighborFinset B y p.1).mp (Finset.mem_filter.mp (hR_ext_sub hR)).1
    · exact (mem_neighborFinset B y p.1).mp (Finset.mem_filter.mp (Finset.mem_inter.mp hQ).1).1
  obtain ⟨w₀, w₁, i₀, i₁, ext_rest, hp0, hp1, hx0_ns, hx1_ns, hrest_sub, hnd_v', hnd_i', hset', hlen'⟩ :=
    exists_two_avoiding_in_matching hclean_H.1.1 ext hnd_v hnd_i x₀ x₁ hdeg0 hdeg1
  have hx0_not' : x₀ ∉ w₀ :: w₁ :: ext_rest.map Prod.fst := fun hm =>
    hx0_not (hset ▸ hset' ▸ List.mem_toFinset.mpr hm)
  have hx1_not' : x₁ ∉ w₀ :: w₁ :: ext_rest.map Prod.fst := fun hm =>
    hx1_not (hset ▸ hset' ▸ List.mem_toFinset.mpr hm)
  have hnd_all : (x₀ :: x₁ :: w₀ :: w₁ :: ext_rest.map Prod.fst).Nodup :=
    List.nodup_cons.mpr ⟨by simp [hx01, hx0_not'], List.nodup_cons.mpr ⟨hx1_not', hnd_v'⟩⟩
  obtain ⟨L, hdec, hec_y, hec_nbr, hec_out⟩ :=
    T2Card8AllEvenBase.insert_vertex_two_cont y L_H hclean_H.1 w₀ w₁ i₀ i₁ ext_rest x₀ x₁ hnd_all hnd_i'
      (hadj _ hp0) (hadj _ hp1) ((mem_neighborFinset B y x₀).mp hx0N) ((mem_neighborFinset B y x₁).mp hx1N)
      (fun p hp => hadj p (hrest_sub p hp)) (hend _ hp0) (hend _ hp1) (fun p hp => hend p (hrest_sub p hp))
      hx0_ns hx1_ns
  have hec_nbr' : ∀ w ∈ B.neighborFinset y,
      endCount L w =
        if w ∈ R_ext ∪ ((B.neighborFinset y).filter (fun v => Odd (B.degree v) ∧ t v = 0) ∩
            evenSupport (deleteVertexEdges B y) L_H)
        then endCount L_H w - 1 else endCount L_H w + 1 := by
    intro w hw; rw [hec_nbr w hw, ← hset, ← hset']; simp [List.mem_toFinset]
  have hphi := del_y_phi_eq_gen y t ht_ev ht_odd hclean_H hR_ext_sub hec_nbr' hec_out
  dsimp only at hphi
  rw [hcard] at hphi ⊢
  have hlen_sub : ext_rest.length = ext.length - 2 := by omega
  have hlen_add : ext_rest.length + 4 = ext.length + 2 := by omega
  rw [hlen_add, hlen_sub] at hec_y
  exact ⟨L, hdec, by omega, by omega⟩

/-- Helper: obtain a `HalfClean` decomposition `L_H` of `H = deleteVertexEdges B y` for any target
set `T ⊆ evenVerts H` of vertices `≠ y`! -/
theorem halfClean_del_y_card9 {W : Type*} [Fintype W] [DecidableEq W]
    {B : SimpleGraph W} [DecidableRel B.Adj]
    (h2c : IsTwoConnected B) (hcard : Fintype.card W = 9) (y : W)
    (T : Finset W) (hT_ney : ∀ v ∈ T, v ≠ y)
    (hT_ev : ∀ v ∈ T, Even ((deleteVertexEdges B y).degree v)) :
    ∃ L_H : List (PathPiece (deleteVertexEdges B y)),
      IsCleanDecomp (deleteVertexEdges B y) L_H ∧
      2 * (T ∩ evenSupport (deleteVertexEdges B y) L_H).card ≤ T.card := by
  classical
  exact lift_induce_clean y (halfClean_induce_erase_of_twoConnected_card9 h2c hcard y)
    T (fun hy => hT_ney y hy rfl) hT_ev

/-- Case `d ∈ {3, 5}` of `pTree_of_card_nine_g5` (`B₀ = V_E(B)`, no slack, `Odd (B.degree y)`). -/
private lemma pTree_card9_g5_d3_d5 {W : Type*} [Fintype W] [DecidableEq W]
    (B : SimpleGraph W) [DecidableRel B.Adj]
    (h2c : IsTwoConnected B) (hcard : Fintype.card W = 9)
    (hg5 : (C1OrderedEvenMatching.evenVerts B).card = 5)
    (y : W) (hy_odd : Odd (B.degree y)) (hd35 : B.degree y = 3 ∨ B.degree y = 5)
    (t : W → ℕ)
    (ht_ev0 : ∀ v : W, v ≠ y → Even (B.degree v) → t v = 0)
    (ht_odd02 : ∀ v : W, v ≠ y → Odd (B.degree v) → t v = 0 ∨ t v = 2) :
    ∃ L : List (PathPiece B),
      IsPathListDecomp B L ∧
      (∑ v ∈ Finset.univ.erase y, Nat.dist (endCount L v) (t v)) + 1 ≤ Fintype.card W ∧
      endCount L y + ∑ v ∈ Finset.univ.erase y, Nat.dist (endCount L v) (t v) ≤ Fintype.card W + 1 := by
  classical
  let H := deleteVertexEdges B y
  let N := B.neighborFinset y
  let M := (Finset.univ.erase y) \ N
  let R := N.filter (fun v => Even (B.degree v) ∧ t v = 0)
  let Q₀ := N.filter (fun v => Odd (B.degree v) ∧ t v = 0)
  let B₀' := M.filter (fun v => Even (B.degree v) ∧ t v = 0)
  have ht_ev : ∀ v : W, v ≠ y → Even (B.degree v) → t v = 0 ∨ t v = 1 := fun v hv hev => Or.inl (ht_ev0 v hv hev)
  have hN_card : N.card = B.degree y := B.card_neighborFinset_eq_degree y
  have hdisj_RQ0 : Disjoint R Q₀ := Finset.disjoint_left.mpr (fun v h1 h2 =>
    Nat.not_even_iff_odd.mpr (Finset.mem_filter.mp h2).2.1 (Finset.mem_filter.mp h1).2.1)
  have hRQ_sub : R ∪ Q₀ ⊆ N := Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have hRQ_le_d : R.card + Q₀.card ≤ B.degree y := by
    rw [← Finset.card_union_of_disjoint hdisj_RQ0, ← hN_card]; exact Finset.card_le_card hRQ_sub
  have hRB_eq5 : R.card + B₀'.card = 5 := by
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
    rw [← Finset.card_union_of_disjoint hdisj_RB, hunion, hg5]
  have hQ0_le3 : Q₀.card ≤ 3 := by
    have hsub : Q₀ ⊆ (Finset.univ \ C1OrderedEvenMatching.evenVerts B).erase y := by
      intro v hv
      rcases Finset.mem_filter.mp hv with ⟨hvN, hodd, _⟩
      exact Finset.mem_erase.mpr ⟨((mem_neighborFinset B y v).mp hvN).ne.symm,
        Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h => Nat.not_even_iff_odd.mpr hodd (Finset.mem_filter.mp h).2⟩⟩
    have hyO : y ∈ Finset.univ \ C1OrderedEvenMatching.evenVerts B :=
      Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h => Nat.not_even_iff_odd.mpr hy_odd (Finset.mem_filter.mp h).2⟩
    have hcard3 : ((Finset.univ \ C1OrderedEvenMatching.evenVerts B).erase y).card = 3 := by
      rw [Finset.card_erase_of_mem hyO, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hcard, hg5]
    exact (Finset.card_le_card hsub).trans hcard3.le
  have hd_le_R3 : B.degree y ≤ R.card + 3 := by
    have hsub : N \ R ⊆ (Finset.univ \ C1OrderedEvenMatching.evenVerts B).erase y := by
      intro v hv
      rcases Finset.mem_sdiff.mp hv with ⟨hvN, hv_notR⟩
      have hvy : v ≠ y := ((mem_neighborFinset B y v).mp hvN).ne.symm
      refine Finset.mem_erase.mpr ⟨hvy, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hvE => ?_⟩⟩
      have hev : Even (B.degree v) := (Finset.mem_filter.mp hvE).2
      exact hv_notR (Finset.mem_filter.mpr ⟨hvN, hev, ht_ev0 v hvy hev⟩)
    have hyO : y ∈ Finset.univ \ C1OrderedEvenMatching.evenVerts B :=
      Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h => Nat.not_even_iff_odd.mpr hy_odd (Finset.mem_filter.mp h).2⟩
    have hcard3 : ((Finset.univ \ C1OrderedEvenMatching.evenVerts B).erase y).card = 3 := by
      rw [Finset.card_erase_of_mem hyO, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hcard, hg5]
    have hR_subN : R ⊆ N := Finset.filter_subset _ _
    have hle := (Finset.card_le_card hsub).trans hcard3.le
    rw [Finset.card_sdiff_of_subset hR_subN, hN_card] at hle
    omega
  have hH_odd_R : ∀ v ∈ R, Odd (H.degree v) := fun v hv => by
    rcases Finset.mem_filter.mp hv with ⟨hvN, hev, _⟩
    have hd : H.degree v + 1 = B.degree v := deleteVertexEdges_degree_adj B ((mem_neighborFinset B y v).mp hvN)
    rcases hev with ⟨m, hm⟩
    have hpos : 0 < B.degree v := by
      rw [← B.card_neighborFinset_eq_degree]
      exact Finset.card_pos.mpr ⟨y, (mem_neighborFinset B v y).mpr ((mem_neighborFinset B y v).mp hvN).symm⟩
    exact ⟨m - 1, by omega⟩
  have hH_ev_Q0 : ∀ v ∈ Q₀, Even (H.degree v) := fun v hv => by
    rcases Finset.mem_filter.mp hv with ⟨hvN, hodd, _⟩
    have hd : H.degree v + 1 = B.degree v := deleteVertexEdges_degree_adj B ((mem_neighborFinset B y v).mp hvN)
    rcases hodd with ⟨m, hm⟩; exact ⟨m, by omega⟩
  have hH_ev_B0' : ∀ v ∈ B₀', Even (H.degree v) := fun v hv => by
    rcases Finset.mem_filter.mp hv with ⟨hvM, hev, _⟩
    rcases Finset.mem_sdiff.mp hvM with ⟨hvy, hvN⟩
    have hd := deleteVertexEdges_degree_not_adj B (Finset.mem_erase.mp hvy).1 (fun h => hvN ((mem_neighborFinset B y v).mpr h))
    exact hd.symm ▸ hev
  -- Special subcase: `d = 5, r = 3, b' = 2, q₀ = 2` → choose `T = B₀' ∪ {q₁}` (`|T| = 3`, `0`-cont always!).
  by_cases h532 : B.degree y = 5 ∧ R.card = 3 ∧ Q₀.card = 2
  · rcases h532 with ⟨hd5, hr3, hq2⟩
    obtain ⟨q₁, hq1_mem⟩ := Finset.card_pos.mp (by omega : 0 < Q₀.card)
    let T := insert q₁ B₀'
    have hq1_notB : q₁ ∉ B₀' := fun h =>
      (Finset.mem_sdiff.mp (Finset.mem_filter.mp h).1).2 (Finset.mem_filter.mp hq1_mem).1
    have hT_card : T.card = 3 := by rw [Finset.card_insert_of_notMem hq1_notB]; omega
    obtain ⟨L_H, hcl_H, hhalf_T⟩ := halfClean_del_y_card9 h2c hcard y T
      (fun v hv => by
        rcases Finset.mem_insert.mp hv with rfl | hvB
        · exact ((mem_neighborFinset B y v).mp (Finset.mem_filter.mp hq1_mem).1).ne.symm
        · exact (Finset.mem_erase.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp hvB).1).1).1)
      (fun v hv => by
        rcases Finset.mem_insert.mp hv with rfl | hvB
        · exact hH_ev_Q0 v hq1_mem
        · exact hH_ev_B0' v hvB)
    let Q_hit := Q₀ ∩ evenSupport H L_H
    let B_hit := B₀' ∩ evenSupport H L_H
    have hhalf_T' : 2 * (T ∩ evenSupport H L_H).card ≤ T.card := hhalf_T
    have hdisj_RQh : Disjoint R Q_hit := Disjoint.mono_right Finset.inter_subset_left hdisj_RQ0
    obtain ⟨R_ext, ext, hR_sub, hR_half, hnd_v, hnd_i, hset, hend⟩ :=
      exists_endpoint_matching L_H R Q_hit hdisj_RQh
        (fun u hu => hcl_H.2.1 u (hH_odd_R u hu)) (fun o ho => (mem_evenSupport.mp (Finset.mem_inter.mp ho).2).2)
    have hlen_ext : ext.length = R_ext.card + Q_hit.card := by
      rw [← List.length_map Prod.fst, ← List.toFinset_card_of_nodup hnd_v, hset,
        Finset.card_union_of_disjoint (Disjoint.mono_left hR_sub hdisj_RQh)]
    have hbh_le : B_hit.card ≤ 1 := by
      have hsub : B_hit ⊆ T ∩ evenSupport H L_H :=
        Finset.inter_subset_inter_right (Finset.subset_insert _ _)
      have := Finset.card_le_card hsub; omega
    have hqh_le : Q_hit.card ≤ 2 := (Finset.card_le_card Finset.inter_subset_left).trans hq2.le
    have hbh_qh : B_hit.card = 1 → Q_hit.card ≤ 1 := by
      intro hbh1
      have hq1_notS : q₁ ∉ evenSupport H L_H := by
        intro hS
        have hq1_notBh : q₁ ∉ B_hit := fun h => hq1_notB (Finset.mem_inter.mp h).1
        have hsub : insert q₁ B_hit ⊆ T ∩ evenSupport H L_H := by
          intro v hv; rcases Finset.mem_insert.mp hv with rfl | hvB
          · exact Finset.mem_inter.mpr ⟨Finset.mem_insert_self _ _, hS⟩
          · exact Finset.mem_inter.mpr ⟨Finset.mem_insert_of_mem (Finset.mem_inter.mp hvB).1, (Finset.mem_inter.mp hvB).2⟩
        have h2 := Finset.card_le_card hsub
        rw [Finset.card_insert_of_notMem hq1_notBh, hbh1] at h2; omega
      have hsub : Q_hit ⊆ Q₀.erase q₁ := fun v hv =>
        Finset.mem_erase.mpr ⟨fun h => hq1_notS (h ▸ (Finset.mem_inter.mp hv).2), (Finset.mem_inter.mp hv).1⟩
      have := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem hq1_mem, hq2] at this; exact this
    have hre_le : R_ext.card ≤ 3 := (Finset.card_le_card hR_sub).trans hr3.le
    exact del_y_zero_cont_ptree hcard y t ht_ev ht_odd02 hcl_H hR_sub ext hnd_v hnd_i hset hend
      (by change R.card + 2 * B_hit.card ≤ 2 * R_ext.card + B₀'.card; omega)
      (by
        change R.card + 2 * B_hit.card + ext.length + (B.degree y - ext.length) % 2 ≤
          2 + 2 * R_ext.card + B₀'.card
        by_cases hbh1 : B_hit.card = 1
        · have := hbh_qh hbh1; omega
        · omega)
  · -- All other `d ∈ {3, 5}` subcases: take `T = B₀'`!
    obtain ⟨L_H, hcl_H, hhalf_B⟩ := halfClean_del_y_card9 h2c hcard y B₀'
      (fun v hv => (Finset.mem_erase.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp hv).1).1).1) hH_ev_B0'
    let Q_hit := Q₀ ∩ evenSupport H L_H
    let B_hit := B₀' ∩ evenSupport H L_H
    have hhalf_B' : 2 * B_hit.card ≤ B₀'.card := hhalf_B
    have hdisj_RQh : Disjoint R Q_hit := Disjoint.mono_right Finset.inter_subset_left hdisj_RQ0
    obtain ⟨R_ext, ext, hR_sub, hR_half, hnd_v, hnd_i, hset, hend⟩ :=
      exists_endpoint_matching L_H R Q_hit hdisj_RQh
        (fun u hu => hcl_H.2.1 u (hH_odd_R u hu)) (fun o ho => (mem_evenSupport.mp (Finset.mem_inter.mp ho).2).2)
    have hlen_ext : ext.length = R_ext.card + Q_hit.card := by
      rw [← List.length_map Prod.fst, ← List.toFinset_card_of_nodup hnd_v, hset,
        Finset.card_union_of_disjoint (Disjoint.mono_left hR_sub hdisj_RQh)]
    have hre_le : R_ext.card ≤ R.card := Finset.card_le_card hR_sub
    have hqh_le : Q_hit.card ≤ Q₀.card := Finset.card_le_card Finset.inter_subset_left
    -- Check if `0`-cont already works!
    by_cases h0ok : R.card + 2 * B_hit.card + ext.length + (B.degree y - ext.length) % 2 ≤
        2 + 2 * R_ext.card + B₀'.card
    · exact del_y_zero_cont_ptree hcard y t ht_ev ht_odd02 hcl_H hR_sub ext hnd_v hnd_i hset hend
        (by change R.card + 2 * B_hit.card ≤ 2 * R_ext.card + B₀'.card; omega) h0ok
    · -- Only remaining possibility: `d = 5, r = 2, b' = 3, bh = 1, re = 1, qh = 3 (q₀ = 3)`!
      have htight : B.degree y = 5 ∧ R.card = 2 ∧ B₀'.card = 3 ∧ B_hit.card = 1 ∧
          R_ext.card = 1 ∧ Q_hit.card = 3 ∧ Q₀.card = 3 := by
        rcases hd35 with hd3 | hd5 <;> omega
      rcases htight with ⟨hd5, hr2, hb3, hbh1, _, hqh3, hq03⟩
      obtain ⟨u₁, u₂, hu12, hR_eq⟩ := Finset.card_eq_two.mp hr2
      have hu1R : u₁ ∈ R := hR_eq.symm ▸ Finset.mem_insert_self _ _
      have hu2R : u₂ ∈ R := hR_eq.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      by_cases hex_le6 : ∃ u ∈ R, B.degree u ≤ 6
      · -- `∃ u ∈ R, B.degree u ≤ 6`: force the OTHER vertex of `R` into `ext'` + `1`-cont at `u`!
        rcases hex_le6 with ⟨u, huR, hdu_le6⟩
        have hR_er : (R.erase u).card = 1 := by rw [Finset.card_erase_of_mem huR, hr2]
        obtain ⟨u', hu'_eq⟩ := Finset.card_eq_one.mp hR_er
        have hu'R : u' ∈ R := Finset.erase_subset _ _ (hu'_eq.symm ▸ Finset.mem_singleton_self u')
        have hu_ne : u ≠ u' := (Finset.mem_erase.mp (hu'_eq.symm ▸ Finset.mem_singleton_self u')).1.symm
        have hu'_notQh : u' ∉ Q_hit := Finset.disjoint_left.mp hdisj_RQh hu'R
        obtain ⟨ext', hnd_v', hnd_i', hset', hend'⟩ :=
          exists_endpoint_matching_singleton_forced L_H u' Q_hit hu'_notQh
            (hcl_H.2.1 u' (hH_odd_R u' hu'R)) (fun o ho => (mem_evenSupport.mp (Finset.mem_inter.mp ho).2).2)
        have hset'' : (ext'.map Prod.fst).toFinset = {u'} ∪ Q_hit := by simpa using hset'
        have hlen' : ext'.length = 4 := by
          rw [← List.length_map Prod.fst, ← List.toFinset_card_of_nodup hnd_v', hset',
            Finset.card_insert_of_notMem hu'_notQh, hqh3]
        have huN : u ∈ N := (Finset.mem_filter.mp huR).1
        have hu_not : u ∉ ({u'} : Finset W) ∪ Q_hit := by
          simp only [Finset.mem_union, Finset.mem_singleton, not_or]
          exact ⟨hu_ne, Finset.disjoint_left.mp hdisj_RQh huR⟩
        have hdeg_u : H.degree u + endCount L_H u < 2 * ext'.length := by
          have hdH : H.degree u + 1 = B.degree u := deleteVertexEdges_degree_adj B ((mem_neighborFinset B y u).mp huN)
          have hec1 := hcl_H.2.1 u (hH_odd_R u huR)
          omega
        exact del_y_one_cont_ptree hcard y t ht_ev ht_odd02 hcl_H (Finset.singleton_subset_iff.mpr hu'R)
          ext' hnd_v' hnd_i' hset'' hend' u huN hu_not hdeg_u
          (by change R.card + 2 * B_hit.card ≤ 2 * ({u'} : Finset W).card + B₀'.card; simp; omega)
          (by change R.card + 2 * B_hit.card + (ext'.length - 1) + (B.degree y - (ext'.length + 1)) % 2 ≤
                2 + 2 * ({u'} : Finset W).card + B₀'.card; simp; omega)
      · -- Both `u₁, u₂ ∈ R` have `B.degree = 8` → `pTree_at_two_univ_g5_card9` + parity transfer!
        push Not at hex_le6
        have hdu_eq8 : ∀ u ∈ R, B.degree u = 8 := fun u hu => by
          have hgt6 := hex_le6 u hu
          have hlt9 : B.degree u < 9 := hcard ▸ B.degree_lt_card_verts u
          rcases (Finset.mem_filter.mp hu).2.1 with ⟨k, hk⟩; omega
        have hy_adj_odd : ∀ v : W, v ≠ y → Odd (B.degree v) → B.Adj y v := by
          have hO3 : ((Finset.univ \ C1OrderedEvenMatching.evenVerts B).erase y).card = 3 := by
            have hyO : y ∈ Finset.univ \ C1OrderedEvenMatching.evenVerts B :=
              Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h => Nat.not_even_iff_odd.mpr hy_odd (Finset.mem_filter.mp h).2⟩
            rw [Finset.card_erase_of_mem hyO, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hcard, hg5]
          have hsub : Q₀ ⊆ (Finset.univ \ C1OrderedEvenMatching.evenVerts B).erase y := fun v hv => by
            rcases Finset.mem_filter.mp hv with ⟨hvN, hodd, _⟩
            exact Finset.mem_erase.mpr ⟨((mem_neighborFinset B y v).mp hvN).ne.symm,
              Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h => Nat.not_even_iff_odd.mpr hodd (Finset.mem_filter.mp h).2⟩⟩
          have hQ0_eq := Finset.eq_of_subset_of_card_le hsub (by omega)
          intro v hvy hodd
          have hvQ : v ∈ Q₀ := hQ0_eq.symm ▸ Finset.mem_erase.mpr ⟨hvy, Finset.mem_sdiff.mpr
            ⟨Finset.mem_univ _, fun h => Nat.not_even_iff_odd.mpr hodd (Finset.mem_filter.mp h).2⟩⟩
          exact (mem_neighborFinset B y v).mp (Finset.mem_filter.mp hvQ).1
        obtain ⟨w₀, hw0⟩ := Finset.card_pos.mp (by omega : 0 < B₀'.card)
        have hw0_ev : Even (B.degree w₀) := (Finset.mem_filter.mp hw0).2.1
        have hw0_nadj : ¬ B.Adj y w₀ := fun h =>
          (Finset.mem_sdiff.mp (Finset.mem_filter.mp hw0).1).2 ((mem_neighborFinset B y w₀).mpr h)
        obtain ⟨L0, hdec0, h1, h2⟩ := pTree_at_two_univ_g5_card9 B hcard hg5 y hy_odd (fun _ => 0) (fun _ _ => rfl)
          u₁ u₂ hu12 (hdu_eq8 u₁ hu1R) (hdu_eq8 u₂ hu2R) hy_adj_odd w₀ hw0_ev hw0_nadj
        exact ptree_of_t0_when_ev0_odd02 y t ht_ev0 ht_odd02 L0 hdec0 (by omega) (by omega)

/-- Case `d = 7` of `pTree_of_card_nine_g5` (`B₀ = V_E(B)`, no slack, `Odd (B.degree y)`). -/
private lemma pTree_card9_g5_d7 {W : Type*} [Fintype W] [DecidableEq W]
    (B : SimpleGraph W) [DecidableRel B.Adj]
    (h2c : IsTwoConnected B) (hcard : Fintype.card W = 9)
    (hg5 : (C1OrderedEvenMatching.evenVerts B).card = 5)
    (y : W) (hy_odd : Odd (B.degree y)) (hd7 : B.degree y = 7)
    (t : W → ℕ)
    (ht_ev0 : ∀ v : W, v ≠ y → Even (B.degree v) → t v = 0)
    (ht_odd02 : ∀ v : W, v ≠ y → Odd (B.degree v) → t v = 0 ∨ t v = 2) :
    ∃ L : List (PathPiece B),
      IsPathListDecomp B L ∧
      (∑ v ∈ Finset.univ.erase y, Nat.dist (endCount L v) (t v)) + 1 ≤ Fintype.card W ∧
      endCount L y + ∑ v ∈ Finset.univ.erase y, Nat.dist (endCount L v) (t v) ≤ Fintype.card W + 1 := by
  classical
  let H := deleteVertexEdges B y
  let N := B.neighborFinset y
  let M := (Finset.univ.erase y) \ N
  let R := N.filter (fun v => Even (B.degree v) ∧ t v = 0)
  let Q₀ := N.filter (fun v => Odd (B.degree v) ∧ t v = 0)
  let B₀' := M.filter (fun v => Even (B.degree v) ∧ t v = 0)
  have ht_ev : ∀ v : W, v ≠ y → Even (B.degree v) → t v = 0 ∨ t v = 1 := fun v hv hev => Or.inl (ht_ev0 v hv hev)
  have hN_card : N.card = 7 := (B.card_neighborFinset_eq_degree y).trans hd7
  have hdisj_RQ0 : Disjoint R Q₀ := Finset.disjoint_left.mpr (fun v h1 h2 =>
    Nat.not_even_iff_odd.mpr (Finset.mem_filter.mp h2).2.1 (Finset.mem_filter.mp h1).2.1)
  have hRQ_le7 : R.card + Q₀.card ≤ 7 := by
    rw [← Finset.card_union_of_disjoint hdisj_RQ0, ← hN_card]
    exact Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
  have hRB_eq5 : R.card + B₀'.card = 5 := by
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
    rw [← Finset.card_union_of_disjoint hdisj_RB, hunion, hg5]
  have hM_card : M.card = 1 := by
    have hN_sub : N ⊆ Finset.univ.erase y := fun v hv =>
      Finset.mem_erase.mpr ⟨((mem_neighborFinset B y v).mp hv).ne.symm, Finset.mem_univ _⟩
    rw [Finset.card_sdiff_of_subset hN_sub, Finset.card_erase_of_mem (Finset.mem_univ y), Finset.card_univ, hcard, hN_card]
  have hb'_le1 : B₀'.card ≤ 1 := (Finset.card_le_card (Finset.filter_subset _ _)).trans hM_card.le
  have hH_odd_R : ∀ v ∈ R, Odd (H.degree v) := fun v hv => by
    rcases Finset.mem_filter.mp hv with ⟨hvN, hev, _⟩
    have hd : H.degree v + 1 = B.degree v := deleteVertexEdges_degree_adj B ((mem_neighborFinset B y v).mp hvN)
    rcases hev with ⟨m, hm⟩
    have hpos : 0 < B.degree v := by
      rw [← B.card_neighborFinset_eq_degree]
      exact Finset.card_pos.mpr ⟨y, (mem_neighborFinset B v y).mpr ((mem_neighborFinset B y v).mp hvN).symm⟩
    exact ⟨m - 1, by omega⟩
  have hH_ev_Q0 : ∀ v ∈ Q₀, Even (H.degree v) := fun v hv => by
    rcases Finset.mem_filter.mp hv with ⟨hvN, hodd, _⟩
    have hd : H.degree v + 1 = B.degree v := deleteVertexEdges_degree_adj B ((mem_neighborFinset B y v).mp hvN)
    rcases hodd with ⟨m, hm⟩; exact ⟨m, by omega⟩
  have hH_ev_B0' : ∀ v ∈ B₀', Even (H.degree v) := fun v hv => by
    rcases Finset.mem_filter.mp hv with ⟨hvM, hev, _⟩
    rcases Finset.mem_sdiff.mp hvM with ⟨hvy, hvN⟩
    have hd := deleteVertexEdges_degree_not_adj B (Finset.mem_erase.mp hvy).1 (fun h => hvN ((mem_neighborFinset B y v).mpr h))
    exact hd.symm ▸ hev
  by_cases hr5 : R.card = 5
  · -- **Subcase `r = 5, b' = 0, q₀ ≤ 2`:** take `T = Q₀` (`qh ≤ 1`)!
    have hb0 : B₀'.card = 0 := by omega
    obtain ⟨L_H, hcl_H, hhalf_Q⟩ := halfClean_del_y_card9 h2c hcard y Q₀
      (fun v hv => ((mem_neighborFinset B y v).mp (Finset.mem_filter.mp hv).1).ne.symm) hH_ev_Q0
    let Q_hit := Q₀ ∩ evenSupport H L_H
    let B_hit := B₀' ∩ evenSupport H L_H
    have hhalf_Q' : 2 * Q_hit.card ≤ Q₀.card := hhalf_Q
    have hbh0 : B_hit.card = 0 := by
      have hle : B_hit.card ≤ B₀'.card := Finset.card_le_card Finset.inter_subset_left
      omega
    have hdisj_RQh : Disjoint R Q_hit := Disjoint.mono_right Finset.inter_subset_left hdisj_RQ0
    obtain ⟨R_ext, ext, hR_sub, hR_half, hnd_v, hnd_i, hset, hend⟩ :=
      exists_endpoint_matching L_H R Q_hit hdisj_RQh
        (fun u hu => hcl_H.2.1 u (hH_odd_R u hu)) (fun o ho => (mem_evenSupport.mp (Finset.mem_inter.mp ho).2).2)
    have hlen_ext : ext.length = R_ext.card + Q_hit.card := by
      rw [← List.length_map Prod.fst, ← List.toFinset_card_of_nodup hnd_v, hset,
        Finset.card_union_of_disjoint (Disjoint.mono_left hR_sub hdisj_RQh)]
    have hre_le : R_ext.card ≤ 5 := (Finset.card_le_card hR_sub).trans hr5.le
    by_cases h0ok : R.card + 2 * B_hit.card + ext.length + (B.degree y - ext.length) % 2 ≤
        2 + 2 * R_ext.card + B₀'.card
    · exact del_y_zero_cont_ptree hcard y t ht_ev ht_odd02 hcl_H hR_sub ext hnd_v hnd_i hset hend
        (by change R.card + 2 * B_hit.card ≤ 2 * R_ext.card + B₀'.card; omega) h0ok
    · -- Only remaining possibility: `re = 3, qh = 1, q₀ = 2` → `1`-cont at `x ∈ Q₀ \ Q_hit` (`6 < 8`)!
      have htight : R_ext.card = 3 ∧ Q_hit.card = 1 ∧ Q₀.card = 2 := by omega
      rcases htight with ⟨hre3, hqh1, hq02⟩
      have hQh_sub : Q_hit ⊆ Q₀ := Finset.inter_subset_left
      have hsdiff_pos : 0 < (Q₀ \ Q_hit).card := by
        rw [Finset.card_sdiff_of_subset hQh_sub]; omega
      obtain ⟨x, hx⟩ := Finset.card_pos.mp hsdiff_pos
      rcases Finset.mem_sdiff.mp hx with ⟨hxQ0, hx_notQh⟩
      have hxN : x ∈ N := (Finset.mem_filter.mp hxQ0).1
      have hx_not : x ∉ R_ext ∪ Q_hit := Finset.notMem_union.mpr
        ⟨fun h => Finset.disjoint_left.mp hdisj_RQ0 (hR_sub h) hxQ0, hx_notQh⟩
      have hx_ec0 : endCount L_H x = 0 := by
        rcases hcl_H.2.2 x (hH_ev_Q0 x hxQ0) with h0 | h2
        · exact h0
        · exact absurd (Finset.mem_inter.mpr ⟨hxQ0, mem_evenSupport.mpr ⟨hH_ev_Q0 x hxQ0, h2⟩⟩) hx_notQh
      have hdeg_x : H.degree x + endCount L_H x < 2 * ext.length := by
        have hdH : H.degree x + 1 = B.degree x := deleteVertexEdges_degree_adj B ((mem_neighborFinset B y x).mp hxN)
        have hlt9 : B.degree x < 9 := hcard ▸ B.degree_lt_card_verts x
        rcases (Finset.mem_filter.mp hxQ0).2.1 with ⟨k, hk⟩
        omega
      exact del_y_one_cont_ptree hcard y t ht_ev ht_odd02 hcl_H hR_sub ext hnd_v hnd_i hset hend
        x hxN hx_not hdeg_x
        (by change R.card + 2 * B_hit.card ≤ 2 * R_ext.card + B₀'.card; omega)
        (by change R.card + 2 * B_hit.card + (ext.length - 1) + (B.degree y - (ext.length + 1)) % 2 ≤
              2 + 2 * R_ext.card + B₀'.card; omega)
  · -- **Subcase `r = 4, b' = 1, q₀ ≤ 3`:** take `T = B₀'` (`bh = 0`!)!
    have hr4 : R.card = 4 := by omega
    have hb1 : B₀'.card = 1 := by omega
    obtain ⟨L_H, hcl_H, hhalf_B⟩ := halfClean_del_y_card9 h2c hcard y B₀'
      (fun v hv => (Finset.mem_erase.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp hv).1).1).1) hH_ev_B0'
    let Q_hit := Q₀ ∩ evenSupport H L_H
    let B_hit := B₀' ∩ evenSupport H L_H
    have hhalf_B' : 2 * B_hit.card ≤ B₀'.card := hhalf_B
    have hbh0 : B_hit.card = 0 := by omega
    have hdisj_RQh : Disjoint R Q_hit := Disjoint.mono_right Finset.inter_subset_left hdisj_RQ0
    obtain ⟨R_ext, ext, hR_sub, hR_half, hnd_v, hnd_i, hset, hend⟩ :=
      exists_endpoint_matching L_H R Q_hit hdisj_RQh
        (fun u hu => hcl_H.2.1 u (hH_odd_R u hu)) (fun o ho => (mem_evenSupport.mp (Finset.mem_inter.mp ho).2).2)
    have hlen_ext : ext.length = R_ext.card + Q_hit.card := by
      rw [← List.length_map Prod.fst, ← List.toFinset_card_of_nodup hnd_v, hset,
        Finset.card_union_of_disjoint (Disjoint.mono_left hR_sub hdisj_RQh)]
    have hre_le : R_ext.card ≤ 4 := (Finset.card_le_card hR_sub).trans hr4.le
    have hqh_le : Q_hit.card ≤ 3 := (Finset.card_le_card Finset.inter_subset_left).trans (by omega)
    by_cases h0ok : R.card + 2 * B_hit.card + ext.length + (B.degree y - ext.length) % 2 ≤
        2 + 2 * R_ext.card + B₀'.card
    · exact del_y_zero_cont_ptree hcard y t ht_ev ht_odd02 hcl_H hR_sub ext hnd_v hnd_i hset hend
        (by change R.card + 2 * B_hit.card ≤ 2 * R_ext.card + B₀'.card; omega) h0ok
    · by_cases hre3 : R_ext.card = 3
      · -- `re = 3, qh = 3` (`ext.length = 6`): `1`-cont at ANY `x ∈ R \ R_ext` (`8 < 12`)!
        have hqh3 : Q_hit.card = 3 := by omega
        have hsdiff_pos : 0 < (R \ R_ext).card := by rw [Finset.card_sdiff_of_subset hR_sub]; omega
        obtain ⟨x, hx⟩ := Finset.card_pos.mp hsdiff_pos
        rcases Finset.mem_sdiff.mp hx with ⟨hxR, hx_notRe⟩
        have hxN : x ∈ N := (Finset.mem_filter.mp hxR).1
        have hx_not : x ∉ R_ext ∪ Q_hit := Finset.notMem_union.mpr ⟨hx_notRe, Finset.disjoint_left.mp hdisj_RQh hxR⟩
        have hdeg_x : H.degree x + endCount L_H x < 2 * ext.length := by
          have hdH : H.degree x + 1 = B.degree x := deleteVertexEdges_degree_adj B ((mem_neighborFinset B y x).mp hxN)
          have hlt9 : B.degree x < 9 := hcard ▸ B.degree_lt_card_verts x
          have hec1 := hcl_H.2.1 x (hH_odd_R x hxR)
          omega
        exact del_y_one_cont_ptree hcard y t ht_ev ht_odd02 hcl_H hR_sub ext hnd_v hnd_i hset hend
          x hxN hx_not hdeg_x
          (by change R.card + 2 * B_hit.card ≤ 2 * R_ext.card + B₀'.card; omega)
          (by change R.card + 2 * B_hit.card + (ext.length - 1) + (B.degree y - (ext.length + 1)) % 2 ≤
                2 + 2 * R_ext.card + B₀'.card; omega)
      · -- `re = 2, qh ∈ {2, 3}`, `|R \ R_ext| = 2`: split on whether `∃ u ∈ R \ R_ext, B.degree u ≤ 6`!
        have hre2 : R_ext.card = 2 := by omega
        have hqh23 : Q_hit.card = 2 ∨ Q_hit.card = 3 := by omega
        have hsdiff2 : (R \ R_ext).card = 2 := by rw [Finset.card_sdiff_of_subset hR_sub]; omega
        obtain ⟨u₁, u₂, hu12, hdiff_eq⟩ := Finset.card_eq_two.mp hsdiff2
        have hu1_in : u₁ ∈ R \ R_ext := hdiff_eq.symm ▸ Finset.mem_insert_self _ _
        have hu2_in : u₂ ∈ R \ R_ext := hdiff_eq.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
        have hu1R : u₁ ∈ R := (Finset.mem_sdiff.mp hu1_in).1
        have hu2R : u₂ ∈ R := (Finset.mem_sdiff.mp hu2_in).1
        by_cases hex_le6 : ∃ u ∈ R \ R_ext, B.degree u ≤ 6
        · rcases hex_le6 with ⟨u, hu_in, hdu_le6⟩
          rcases Finset.mem_sdiff.mp hu_in with ⟨huR, hu_notRe⟩
          have huN : u ∈ N := (Finset.mem_filter.mp huR).1
          have hu_not : u ∉ R_ext ∪ Q_hit := Finset.notMem_union.mpr ⟨hu_notRe, Finset.disjoint_left.mp hdisj_RQh huR⟩
          have hdeg_u : H.degree u + endCount L_H u ≤ 6 := by
            have hdH : H.degree u + 1 = B.degree u := deleteVertexEdges_degree_adj B ((mem_neighborFinset B y u).mp huN)
            have hec1 := hcl_H.2.1 u (hH_odd_R u huR)
            omega
          rcases hqh23 with hqh2 | hqh3
          · -- `qh = 2` (`ext.length = 4`): `1`-cont at `u` (`6 < 8`)!
            exact del_y_one_cont_ptree hcard y t ht_ev ht_odd02 hcl_H hR_sub ext hnd_v hnd_i hset hend
              u huN hu_not (by change H.degree u + endCount L_H u < 2 * ext.length; omega)
              (by change R.card + 2 * B_hit.card ≤ 2 * R_ext.card + B₀'.card; omega)
              (by change R.card + 2 * B_hit.card + (ext.length - 1) + (B.degree y - (ext.length + 1)) % 2 ≤
                    2 + 2 * R_ext.card + B₀'.card; omega)
          · -- `qh = 3` (`ext.length = 5`): `2`-cont at `(u', u)` (`8 < 10` and `6 + 2 < 10`)!
            have hrem1 : ((R \ R_ext).erase u).card = 1 := by rw [Finset.card_erase_of_mem hu_in, hsdiff2]
            obtain ⟨u', hu'_eq⟩ := Finset.card_eq_one.mp hrem1
            have hu'_in : u' ∈ R \ R_ext := Finset.erase_subset _ _ (hu'_eq.symm ▸ Finset.mem_singleton_self u')
            have hu'_ne : u' ≠ u := (Finset.mem_erase.mp (hu'_eq.symm ▸ Finset.mem_singleton_self u')).1
            rcases Finset.mem_sdiff.mp hu'_in with ⟨hu'R, hu'_notRe⟩
            have hu'N : u' ∈ N := (Finset.mem_filter.mp hu'R).1
            have hu'_not : u' ∉ R_ext ∪ Q_hit := Finset.notMem_union.mpr ⟨hu'_notRe, Finset.disjoint_left.mp hdisj_RQh hu'R⟩
            have hdeg_u' : H.degree u' + endCount L_H u' < 2 * ext.length := by
              have hdH : H.degree u' + 1 = B.degree u' := deleteVertexEdges_degree_adj B ((mem_neighborFinset B y u').mp hu'N)
              have hlt9 : B.degree u' < 9 := hcard ▸ B.degree_lt_card_verts u'
              have hec1 := hcl_H.2.1 u' (hH_odd_R u' hu'R)
              omega
            exact del_y_two_cont_ptree hcard y t ht_ev ht_odd02 hcl_H hR_sub ext hnd_v hnd_i hset hend
              u' u hu'_ne hu'N huN hu'_not hu_not hdeg_u'
              (by change H.degree u + endCount L_H u + 2 < 2 * ext.length; omega)
              (by change R.card + 2 * B_hit.card ≤ 2 * R_ext.card + B₀'.card; omega)
              (by change R.card + 2 * B_hit.card + (ext.length - 2) + (B.degree y - (ext.length + 2)) % 2 ≤
                    2 + 2 * R_ext.card + B₀'.card; omega)
        · -- Both `u₁, u₂ ∈ R \ R_ext` have `B.degree = 8` → `pTree_at_two_univ_g5_card9` + parity transfer!
          push Not at hex_le6
          have hdu_eq8 : ∀ u ∈ R \ R_ext, B.degree u = 8 := fun u hu => by
            have hgt6 := hex_le6 u hu
            have hlt9 : B.degree u < 9 := hcard ▸ B.degree_lt_card_verts u
            rcases (Finset.mem_filter.mp (Finset.mem_sdiff.mp hu).1).2.1 with ⟨k, hk⟩; omega
          -- Since `|M| = 1` and `B₀' ⊆ M` has `|B₀'| = 1`, `M = B₀'`, so EVERY odd vertex `≠ y` lies in `N`!
          have hM_eq_B0' : B₀' = M := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by omega)
          have hy_adj_odd : ∀ v : W, v ≠ y → Odd (B.degree v) → B.Adj y v := fun v hvy hodd => by
            by_contra hnadj
            have hvM : v ∈ M := Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hvy, Finset.mem_univ _⟩,
              fun h => hnadj ((mem_neighborFinset B y v).mp h)⟩
            rw [← hM_eq_B0'] at hvM
            exact Nat.not_even_iff_odd.mpr hodd (Finset.mem_filter.mp hvM).2.1
          obtain ⟨w₀, hw0⟩ := Finset.card_pos.mp (by omega : 0 < B₀'.card)
          have hw0_ev : Even (B.degree w₀) := (Finset.mem_filter.mp hw0).2.1
          have hw0_nadj : ¬ B.Adj y w₀ := fun h =>
            (Finset.mem_sdiff.mp (Finset.mem_filter.mp hw0).1).2 ((mem_neighborFinset B y w₀).mpr h)
          obtain ⟨L0, hdec0, h1, h2⟩ := pTree_at_two_univ_g5_card9 B hcard hg5 y hy_odd (fun _ => 0) (fun _ _ => rfl)
            u₁ u₂ hu12 (hdu_eq8 u₁ hu1_in) (hdu_eq8 u₂ hu2_in) hy_adj_odd w₀ hw0_ev hw0_nadj
          exact ptree_of_t0_when_ev0_odd02 y t ht_ev0 ht_odd02 L0 hdec0 (by omega) (by omega)

/-- **MAIN THEOREM (`pTree_of_card_nine_g5`):**
Every 2-connected `9`-vertex graph `B` with `|V_E(B)| = 5` (ALL `Δ`) satisfies `PTree B`! -/
theorem pTree_of_card_nine_g5 {W : Type*} [Fintype W] [DecidableEq W]
    (B : SimpleGraph W) [DecidableRel B.Adj]
    (h2c : IsTwoConnected B) (hcard : Fintype.card W = 9)
    (hg5 : (C1OrderedEvenMatching.evenVerts B).card = 5) :
    PTree B := by
  classical
  intro y t ht
  let B₀ := (Finset.univ.erase y).filter (fun v => Even (B.degree v) ∧ t v = 0)
  by_cases hcase : B₀ ≠ C1OrderedEvenMatching.evenVerts B ∨
      ∃ v₀ ∈ Finset.univ.erase y, (Even (B.degree v₀) ∧ t v₀ = 2) ∨ (Odd (B.degree v₀) ∧ t v₀ = 1)
  · exact pTree_at_of_odd_g5_proper_or_slack B ⟨4, by omega⟩ h2c hg5 y t ht hcase
  · push Not at hcase
    rcases hcase with ⟨hB0_eq, hno_slack⟩
    have hy_odd : Odd (B.degree y) := by
      rw [← Nat.not_even_iff_odd]; intro hy_ev
      have hy_in : y ∈ C1OrderedEvenMatching.evenVerts B := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy_ev⟩
      rw [← hB0_eq] at hy_in
      exact (Finset.mem_erase.mp (Finset.mem_filter.mp hy_in).1).1 rfl
    have ht_ev0 : ∀ v : W, v ≠ y → Even (B.degree v) → t v = 0 := fun v _ hev => by
      have hv_in : v ∈ B₀ := hB0_eq.symm ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hev⟩
      exact (Finset.mem_filter.mp hv_in).2.2
    have ht_odd02 : ∀ v : W, v ≠ y → Odd (B.degree v) → t v = 0 ∨ t v = 2 := fun v hvy hodd => by
      have hle2 := ht v hvy
      have hne1 : t v ≠ 1 := fun h1 => (hno_slack v (Finset.mem_erase.mpr ⟨hvy, Finset.mem_univ _⟩)).2 hodd h1
      omega
    have hge2 : 2 ≤ B.degree y := min_deg_ge_two_of_twoConnected h2c y
    have hlt9 : B.degree y < 9 := hcard ▸ B.degree_lt_card_verts y
    have hd_cases : B.degree y = 3 ∨ B.degree y = 5 ∨ B.degree y = 7 := by
      rcases hy_odd with ⟨k, hk⟩; omega
    rcases hd_cases with hd3 | hd5 | hd7
    · exact pTree_card9_g5_d3_d5 B h2c hcard hg5 y hy_odd (Or.inl hd3) t ht_ev0 ht_odd02
    · exact pTree_card9_g5_d3_d5 B h2c hcard hg5 y hy_odd (Or.inr hd5) t ht_ev0 ht_odd02
    · exact pTree_card9_g5_d7 B h2c hcard hg5 y hy_odd hd7 t ht_ev0 ht_odd02

end Erdos583.T2Card9G5
