import T2AllG4PTree

/-!
# Erdős Problem 583 — Extended H2/Small-Block Reduction`|V_E(B)| = 5` ALL-`n`, ALL-`Δ` `PTree` Core Engine (`T2DAllG5OddBase`)

Zero `sorry`, zero `axiom`, zero `native_decide`, zero `maxHeartbeats`, strictly
`[propext, Classical.choice, Quot.sound]`.

Proves ALL the universal ALL-`n`, ALL-`Δ` building blocks for 2-connected odd-order graphs `B`
with `|V_E(B)| = 5`:
1. **Generic 1-Vertex Pendant Projection (`pendantGraph_project_decomp`):**
   Projects ANY path decomposition `L'` of `pendantGraph B y` (on `Option W`) down to `B` with
   `endCount L v = endCount L' (some v)` for all `v ≠ y` and
   `endCount L y + 1 = endCount L' (some y) ∨ endCount L y = endCount L' (some y) + 1`.
2. **Unconditional `|B₀| ≤ 4` `HalfCleanAt` (`halfCleanAt_of_evenVerts_card_five_le_four`):**
   Attaching a pendant at `d ∈ V_E(B) \ B₀` drops `|V_E|` from `5` to `4` on `Option W` (even
   order), invoking `T2AllG4PTree.clean_even_g4_at_v_of_connected` to prove `HalfCleanAt B B₀`
   for EVERY `B₀ ⊆ V_E(B)` of cardinality `≤ 4` (ZERO case splits!), sealing:
   - `pTree_at_card5_of_B0_le_four` (ALL `y ∈ V_E(B)` AND ALL `∃ v ∈ V_E(B), t v ≠ 0`),
   - `pTree_at_card5_of_exists_odd_t_eq_one` (ALL `∃ w ∈ V_O(B) \ {y}, t w = 1`).
3. **Unconditional `|N_E(u)| ≥ 1` Odd-Vertex Absorption (`decomp_card5_at_odd_with_even_nbr`):**
   For ANY 2-connected `B` with `|V_E(B)| = 5` and ANY odd vertex `u ∈ V_O(B)` having at least
   ONE even neighbor (`|N_E(u)| ∈ {1, 2, 3, 4, 5}` — ALL 5 cases!), constructs a decomposition `L`
   of `B` with `endCount L u ≤ 3`, `endCount L w = 1` on `V_O \ {u}`, and
   `∑ v ∈ evenVerts B, endCount L v ≤ 4`, sealing BOTH:
   - ALL `|N_E(y)| ≥ 1` (taking `u = y`, including `K_n - M`!), AND
   - ALL `∃ w₀ ∈ V_O(B) \ {y}, t w₀ = 2 ∧ |N_E(w₀)| ≥ 1` (taking `u = w₀`!).
4. **3-Line `(n - 1) / 2` Closer & Leaf-in-`V_E` Closer:**
   - `pTree_at_card5_of_len_le_half`: ANY path decomposition `L` (no cleanliness needed!) with
     `2 * L.length ≤ Fintype.card W - 1` proves `PTree B` at `(y, t)` when `y ∈ V_O(B)` and `t|_{V_E} = 0`!
   - `decomp_card5_at_odd_of_leaf_in_VE`: closes EVERY `|V_E(B)| = 5` graph whose `B[V_E]` has a
     degree-1 vertex (including `K₃ ⊔ K₂`!) when `|N_E(y)| = 0`!
-/

namespace Erdos583.T2DAllG5OddBase

open SimpleGraph
open Erdos583.C6Api
open Erdos583.C6Lovasz
open Erdos583.C5BlockReduction
open Erdos583.C5CleanPair
open Erdos583.C5ForestCleanPair
open Erdos583.C5HalfCleanCore
open Erdos583.C5TriFreeCactusPTree
open Erdos583.C6AllOdd
open Erdos583.C1LocalPivot
open Erdos583.C1OrderedEvenMatching
open Erdos583.C6UncondG4AndTriangles
open Erdos583.C6OddStarAndG7
open Erdos583.C6UncondG6
open Erdos583.T2Card7PTree
open Erdos583.T2EvenG4PTree
open Erdos583.T2AllG4PTree

/- ## Section 1: Generic 1-Vertex Pendant Graph & Projection Engine -/

/-- The 1-vertex pendant augmentation `pendantGraph B y` on `Option W`: attaches a single
degree-1 vertex `none` to `some y`. -/
def pendantGraph {W : Type*} (B : SimpleGraph W) (y : W) : SimpleGraph (Option W) where
  Adj u v := match u, v with
    | some a, some b => B.Adj a b
    | none, some b => b = y
    | some a, none => a = y
    | none, none => False
  symm := ⟨fun u v h => by cases u <;> cases v <;> simp_all [SimpleGraph.adj_comm]⟩
  loopless := ⟨fun u => by cases u <;> simp⟩

instance pendantGraphDecidableRel {W : Type*} [DecidableEq W]
    (B : SimpleGraph W) [DecidableRel B.Adj] (y : W) :
    DecidableRel (pendantGraph B y).Adj := fun u v => by
  cases u <;> cases v <;> unfold pendantGraph <;> dsimp only <;> infer_instance

lemma pendantGraph_degree_none {W : Type*} [Fintype W] [DecidableEq W]
    (B : SimpleGraph W) [DecidableRel B.Adj] (y : W) :
    (pendantGraph B y).degree none = 1 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have heq : (pendantGraph B y).neighborFinset none = {some y} := by
    ext u; rw [SimpleGraph.mem_neighborFinset]
    cases u <;> simp [pendantGraph]
  rw [heq, Finset.card_singleton]

lemma pendantGraph_degree_some_y {W : Type*} [Fintype W] [DecidableEq W]
    (B : SimpleGraph W) [DecidableRel B.Adj] (y : W) :
    (pendantGraph B y).degree (some y) = B.degree y + 1 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← B.card_neighborFinset_eq_degree]
  have heq : (pendantGraph B y).neighborFinset (some y) =
      insert none ((B.neighborFinset y).image Option.some) := by
    ext u; rw [SimpleGraph.mem_neighborFinset]
    cases u <;> simp [pendantGraph, SimpleGraph.mem_neighborFinset]
  rw [heq, Finset.card_insert_of_notMem (by simp),
    Finset.card_image_of_injective _ (Option.some_injective W)]

lemma pendantGraph_degree_some_ne {W : Type*} [Fintype W] [DecidableEq W]
    (B : SimpleGraph W) [DecidableRel B.Adj] {y v : W} (hvy : v ≠ y) :
    (pendantGraph B y).degree (some v) = B.degree v := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← B.card_neighborFinset_eq_degree]
  have heq : (pendantGraph B y).neighborFinset (some v) =
      (B.neighborFinset v).image Option.some := by
    ext u; rw [SimpleGraph.mem_neighborFinset]
    cases u <;> simp [pendantGraph, SimpleGraph.mem_neighborFinset, hvy]
  rw [heq, Finset.card_image_of_injective _ (Option.some_injective W)]

lemma pendantGraph_connected {W : Type*} {B : SimpleGraph W} (hconn : B.Connected) (y : W) :
    (pendantGraph B y).Connected := by
  have hlift : ∀ {a b : W}, B.Walk a b → (pendantGraph B y).Walk (some a) (some b) := by
    intro a b p; induction p with
    | nil => exact Walk.nil
    | cons h _ ih => exact Walk.cons (show (pendantGraph B y).Adj (some _) (some _) from h) ih
  have hreach_some : ∀ v : W, (pendantGraph B y).Reachable (some y) (some v) := fun v => by
    obtain ⟨p⟩ := hconn y v; exact ⟨hlift p⟩
  have hny : (pendantGraph B y).Adj none (some y) := rfl
  refine ⟨fun u v => ?_⟩
  cases u with
  | none =>
    cases v with
    | none => exact Reachable.refl _
    | some b => exact (Adj.reachable hny).trans (hreach_some b)
  | some a =>
    cases v with
    | none => exact (hreach_some a).symm.trans (Adj.reachable hny.symm)
    | some b => exact (hreach_some a).symm.trans (hreach_some b)

private def projectWalk {W : Type*} {B : SimpleGraph W} {y : W} :
    ∀ {a b : W} (p : (pendantGraph B y).Walk (some a) (some b)), none ∉ p.support → B.Walk a b
  | _, _, Walk.nil, _ => Walk.nil
  | _, _, @Walk.cons _ _ _ none _ _ rest, hnot =>
    False.elim (hnot (by simp [Walk.support_cons, rest.start_mem_support]))
  | _, _, @Walk.cons _ _ _ (some _) _ hadj rest, hnot =>
    Walk.cons (show B.Adj _ _ from hadj) (projectWalk rest (fun h => hnot (by simp [h])))

private lemma projectWalk_support {W : Type*} {B : SimpleGraph W} {y : W} :
    ∀ {a b : W} (p : (pendantGraph B y).Walk (some a) (some b)) (hnot : none ∉ p.support),
      (projectWalk p hnot).support.map Option.some = p.support
  | _, _, Walk.nil, _ => by simp [projectWalk]
  | _, _, @Walk.cons _ _ _ none _ _ rest, hnot =>
    False.elim (hnot (by simp [Walk.support_cons, rest.start_mem_support]))
  | _, _, @Walk.cons _ _ _ (some _) _ hadj rest, hnot => by
    simp only [projectWalk, Walk.support_cons, List.map_cons,
      projectWalk_support rest (fun h => hnot (by simp [h]))]

private lemma projectWalk_isPath {W : Type*} {B : SimpleGraph W} {y : W}
    {a b : W} (p : (pendantGraph B y).Walk (some a) (some b)) (hnot : none ∉ p.support)
    (hp : p.IsPath) : (projectWalk p hnot).IsPath := by
  rw [Walk.isPath_def]
  have hnd : ((projectWalk p hnot).support.map Option.some).Nodup := by
    rw [projectWalk_support p hnot]; exact hp.support_nodup
  exact List.Nodup.of_map Option.some hnd

private lemma projectWalk_edges {W : Type*} {B : SimpleGraph W} {y : W} :
    ∀ {a b : W} (p : (pendantGraph B y).Walk (some a) (some b)) (hnot : none ∉ p.support),
      (projectWalk p hnot).edges.map (Sym2.map Option.some) = p.edges
  | _, _, Walk.nil, _ => by simp [projectWalk]
  | _, _, @Walk.cons _ _ _ none _ _ rest, hnot =>
    False.elim (hnot (by simp [Walk.support_cons, rest.start_mem_support]))
  | _, _, @Walk.cons _ _ _ (some _) _ hadj rest, hnot => by
    simp only [projectWalk, Walk.edges_cons, List.map_cons, Sym2.map_mk,
      projectWalk_edges rest (fun h => hnot (by simp [h]))]

private lemma projectWalk_edgeSet {W : Type*} {B : SimpleGraph W} {y : W}
    {a b : W} (p : (pendantGraph B y).Walk (some a) (some b)) (hnot : none ∉ p.support)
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

private lemma none_not_mem_support_of_edge_not_mem {W : Type*} {B : SimpleGraph W} {y : W}
    (P : PathPiece (pendantGraph B y))
    (hnot : s(none, some y) ∉ P.walk.toSubgraph.edgeSet) :
    none ∉ P.walk.support := by
  rcases P with ⟨pf, ps, pw, php, phne⟩
  dsimp only at hnot ⊢
  intro hmem
  have hlen : 0 < pw.length := by
    cases pw with
    | nil => exact absurd rfl phne
    | cons _ _ => simp
  have hex : ∃ u, s(none, u) ∈ pw.edges := by
    have haux : ∀ {a b : Option W} (p : (pendantGraph B y).Walk a b),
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
  have hadj : (pendantGraph B y).Adj none u := pw.adj_of_mem_edges hu
  cases u with
  | none => exact hadj
  | some b =>
    have hby : b = y := hadj
    subst hby
    exact hnot (by rw [Walk.mem_edges_toSubgraph]; exact hu)

private def projectPiece {W : Type*} {B : SimpleGraph W} {y : W} :
    (P : PathPiece (pendantGraph B y)) →
    (s(none, some y) ∉ P.walk.toSubgraph.edgeSet) →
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

private lemma projectPiece_ends {W : Type*} {B : SimpleGraph W} {y : W}
    (P : PathPiece (pendantGraph B y))
    (hnot : s(none, some y) ∉ P.walk.toSubgraph.edgeSet) :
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

private lemma projectPiece_edgeSet {W : Type*} {B : SimpleGraph W} {y : W}
    (P : PathPiece (pendantGraph B y))
    (hnot : s(none, some y) ∉ P.walk.toSubgraph.edgeSet) (e : Sym2 W) :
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

/-- **Generic 1-Vertex Pendant Projection (`pendantGraph_project_decomp`):**
Projects ANY path decomposition `L'` of `pendantGraph B y` down to a path decomposition `L` of `B`
preserving `endCount` at every `v ≠ y`, while shifting `endCount` at `y` by `±1`! -/
theorem pendantGraph_project_decomp {W : Type*} [DecidableEq W]
    (B : SimpleGraph W) (y : W)
    {L' : List (PathPiece (pendantGraph B y))}
    (hdec' : IsPathListDecomp (pendantGraph B y) L') :
    ∃ L : List (PathPiece B),
      IsPathListDecomp B L ∧
      (endCount L y + 1 = endCount L' (some y) ∨ endCount L y = endCount L' (some y) + 1) ∧
      (∀ v : W, v ≠ y → endCount L v = endCount L' (some v)) := by
  classical
  let B' := pendantGraph B y
  have hpend_mem : s(none, some y) ∈ edgeUnion L' := by
    rw [hdec'.2]; exact (show B'.Adj none (some y) from rfl)
  rcases Set.mem_iUnion₂.mp hpend_mem with ⟨P, hPL', hP_pend⟩
  obtain ⟨l₁, l₂, hL'_eq⟩ := List.append_of_mem hPL'
  let rest' := l₁ ++ l₂
  have hrest'_disj : PairwiseEdgeDisj rest' := by
    have hpd := hdec'.1; rw [hL'_eq] at hpd
    rw [PairwiseEdgeDisj, List.pairwise_append] at hpd ⊢
    exact ⟨hpd.1, (List.pairwise_cons.mp hpd.2.1).2,
      fun a ha b hb => hpd.2.2 a ha b (List.mem_cons_of_mem P hb)⟩
  have hrest'_no_pend : ∀ Q ∈ rest', s(none, some y) ∉ Q.walk.toSubgraph.edgeSet := by
    intro Q hQ hQp
    have hpd := hdec'.1; rw [hL'_eq] at hpd
    rw [PairwiseEdgeDisj, List.pairwise_append] at hpd
    rcases List.mem_append.mp hQ with h1 | h2
    · exact Set.disjoint_left.mp (hpd.2.2 Q h1 P List.mem_cons_self) hQp hP_pend
    · exact Set.disjoint_left.mp ((List.pairwise_cons.mp hpd.2.1).1 Q h2) hP_pend hQp
  have hrest'_disj_P : ∀ Q ∈ rest', Disjoint Q.walk.toSubgraph.edgeSet P.walk.toSubgraph.edgeSet := by
    intro Q hQ
    have hpd := hdec'.1; rw [hL'_eq] at hpd
    rw [PairwiseEdgeDisj, List.pairwise_append] at hpd
    rcases List.mem_append.mp hQ with h1 | h2
    · exact hpd.2.2 Q h1 P List.mem_cons_self
    · exact ((List.pairwise_cons.mp hpd.2.1).1 Q h2).symm
  let rest : List (PathPiece B) := rest'.pmap projectPiece hrest'_no_pend
  have hrest_ec : ∀ v : W, endCount rest v = endCount rest' (some v) := by
    intro v
    have haux : ∀ (l : List (PathPiece B'))
        (hl : ∀ Q ∈ l, s(none, some y) ∉ Q.walk.toSubgraph.edgeSet),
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
        (hl : ∀ Q ∈ l, s(none, some y) ∉ Q.walk.toSubgraph.edgeSet),
        PairwiseEdgeDisj l →
        PairwiseEdgeDisj (l.pmap projectPiece hl) := by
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
  have hrest_edge : ∀ e : Sym2 W,
      e ∈ edgeUnion rest ↔ Sym2.map Option.some e ∈ edgeUnion rest' := by
    intro e
    simp only [edgeUnion, Set.mem_iUnion, rest, List.mem_pmap]
    constructor
    · rintro ⟨_, ⟨Q, hQ, rfl⟩, he⟩
      exact ⟨Q, hQ, (projectPiece_edgeSet Q (hrest'_no_pend Q hQ) e).mp he⟩
    · rintro ⟨Q, hQ, he⟩
      exact ⟨projectPiece Q (hrest'_no_pend Q hQ), ⟨Q, hQ, rfl⟩,
        (projectPiece_edgeSet Q (hrest'_no_pend Q hQ) e).mpr he⟩
  have hL'_ec_split : ∀ u : Option W,
      endCount L' u = (if u = P.fst ∨ u = P.snd then 1 else 0) + endCount rest' u := fun u => by
    have h1 : ∀ (a b : List (PathPiece B')), endCount (a ++ b) u = endCount a u + endCount b u := fun a b => by
      simp [endCount, List.countP_append]
    rw [hL'_eq, h1, endCount_cons, h1]; omega
  have hL'_u_split : ∀ e : Sym2 (Option W),
      e ∈ B'.edgeSet ↔ e ∈ P.walk.toSubgraph.edgeSet ∨ e ∈ edgeUnion rest' := fun e => by
    rw [← hdec'.2, hL'_eq]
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
      have hed : s(none, some y) ∈ P.walk.edges := by rwa [← Walk.mem_edges_toSubgraph]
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
                    have h1 : a' = y := hadj
                    have h2 : w' = y := hadj2
                    rw [h1, h2]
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
    have hmid_eq : mid = some y := by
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
      by_cases hty : t_end = y
      · have htail_nil : tail.edges = [] := by
          subst hty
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
        refine ⟨rest, ⟨hrest_disj, hrest_u⟩, Or.inl ?_, ?_⟩
        · rw [hrest_ec y]
          have h1 := hL'_ec_split (some y)
          have hcond : some y = P.fst ∨ some y = P.snd :=
            (hwP_ends (some y)).mp (Or.inr (congrArg Option.some hty.symm))
          rw [if_pos hcond] at h1; omega
        · intro v hvy
          rw [hrest_ec v]
          have h1 := hL'_ec_split (some v)
          have hcond : ¬(some v = P.fst ∨ some v = P.snd) := by
            rw [← hwP_ends (some v)]; simp [hty, hvy]
          rw [if_neg hcond, zero_add] at h1; exact h1.symm
      · let P_trim : PathPiece B :=
          { fst := y, snd := t_end
            walk := projectWalk tail hnone_not_tail
            isPath := projectWalk_isPath tail hnone_not_tail hwP_path.of_cons
            ne_ends := fun h => hty h.symm }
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
          rw [hP_trim_e] at he1
          rw [projectPiece_edgeSet] at he2
          exact Set.disjoint_left.mp (hrest'_disj_P Q' hQ') he2 he1
        have hu : edgeUnion (P_trim :: rest) = B.edgeSet := by
          ext e; rw [edgeUnion_cons, Set.mem_union, hP_trim_e e, hrest_edge e]
          have hBe : e ∈ B.edgeSet ↔ Sym2.map Option.some e ∈ B'.edgeSet := by
            induction e using Sym2.ind with | _ a b => rfl
          rw [hBe, hL'_u_split]
        refine ⟨P_trim :: rest, ⟨hpd, hu⟩, Or.inr ?_, ?_⟩
        · rw [endCount_cons, if_pos (Or.inl rfl), hrest_ec y]
          have h1 := hL'_ec_split (some y)
          have hcond : ¬(some y = P.fst ∨ some y = P.snd) := by
            rw [← hwP_ends (some y)]; simp [Ne.symm hty]
          rw [if_neg hcond, zero_add] at h1; omega
        · intro v hvy
          rw [endCount_cons, hrest_ec v]
          have h1 := hL'_ec_split (some v)
          have hiff : (v = y ∨ v = t_end) ↔ (some v = P.fst ∨ some v = P.snd) := by
            rw [← hwP_ends (some v)]; simp [hvy]
          rw [if_congr hiff rfl rfl]; exact h1.symm

/- ## Section 2: Unconditional `|V_E(B)| = 5`, `|B₀| ≤ 4` `HalfCleanAt` & `∃ w, t w = 1` -/

/-- Parity helper: any graph with `|V_E(B)| = 5` has ODD order `Fintype.card W`. -/
lemma odd_card_of_evenVerts_card_five {W : Type*} [Fintype W] [DecidableEq W]
    (B : SimpleGraph W) [DecidableRel B.Adj]
    (hg5 : (C1OrderedEvenMatching.evenVerts B).card = 5) :
    Odd (Fintype.card W) := by
  rcases Nat.even_or_odd (Fintype.card W) with hev | hodd
  · exfalso
    have hodd_ev : Even (Finset.univ.filter (fun v : W => Odd (B.degree v))).card :=
      C3H2BookProofs7And8.even_card_oddVerts B
    have hpart : (C1OrderedEvenMatching.evenVerts B).card +
        (Finset.univ.filter (fun v : W => Odd (B.degree v))).card = Fintype.card W := by
      have hdisj : Disjoint (C1OrderedEvenMatching.evenVerts B)
          (Finset.univ.filter (fun v : W => Odd (B.degree v))) := by
        rw [Finset.disjoint_left]; intro v hv1 hv2; exact (Nat.not_even_iff_odd.mpr (Finset.mem_filter.mp hv2).2) (Finset.mem_filter.mp hv1).2
      have hu : C1OrderedEvenMatching.evenVerts B ∪
          Finset.univ.filter (fun v : W => Odd (B.degree v)) = Finset.univ := by
        ext v; simp only [C1OrderedEvenMatching.evenVerts, Finset.mem_union, Finset.mem_filter,
          Finset.mem_univ, true_and, iff_true]; exact Nat.even_or_odd (B.degree v)
      rw [← Finset.card_union_of_disjoint hdisj, hu, Finset.card_univ]
    rcases hev with ⟨a, ha⟩; rcases hodd_ev with ⟨b, hb⟩; omega
  · exact hodd

/-- **Core 20-Line Nuclear Lemma (`clean_card5_choose_three`):**
For EVERY connected graph `B` (ALL `n`, ALL `Δ`) with `evenVerts B = {a, b, c, d, e}`
(5 distinct vertices), attaching a pendant at `d` drops `|V_E|` from `5` to `4` on `Option W`,
invoking `T2AllG4PTree.clean_even_g4_at_v_of_connected` at `some e` to yield a 100% CLEAN
decomposition `L` of `B` with:
- `({a, b, c} ∩ evenSupport B L).card ≤ 1`, AND
- `(evenSupport B L).card ≤ 3`! -/
theorem clean_card5_choose_three {W : Type*} [Fintype W] [DecidableEq W]
    (B : SimpleGraph W) [DecidableRel B.Adj]
    (hconn : B.Connected)
    {a b c d e : W}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hae : a ≠ e)
    (hbc : b ≠ c) (hbd : b ≠ d) (hbe : b ≠ e)
    (hcd : c ≠ d) (hce : c ≠ e) (hde : d ≠ e)
    (hVE : C1OrderedEvenMatching.evenVerts B = {a, b, c, d, e}) :
    ∃ L : List (PathPiece B),
      IsCleanDecomp B L ∧
      (({a, b, c} : Finset W) ∩ evenSupport B L).card ≤ 1 ∧
      (evenSupport B L).card ≤ 3 := by
  classical
  have hg5 : (C1OrderedEvenMatching.evenVerts B).card = 5 := by
    rw [hVE, Finset.card_insert_of_notMem (by simp [hab, hac, had, hae]),
      Finset.card_insert_of_notMem (by simp [hbc, hbd, hbe]),
      Finset.card_insert_of_notMem (by simp [hcd, hce]),
      Finset.card_pair hde]
  have hodd : Odd (Fintype.card W) := odd_card_of_evenVerts_card_five B hg5
  have hd_ev : Even (B.degree d) :=
    (Finset.mem_filter.mp (show d ∈ C1OrderedEvenMatching.evenVerts B by rw [hVE]; simp)).2
  have he_ev : Even (B.degree e) :=
    (Finset.mem_filter.mp (show e ∈ C1OrderedEvenMatching.evenVerts B by rw [hVE]; simp)).2
  let B' := pendantGraph B d
  have hcard' : Fintype.card (Option W) = Fintype.card W + 1 := Fintype.card_option
  have heven' : Even (Fintype.card (Option W)) := by
    rcases hodd with ⟨k, hk⟩; exact ⟨k + 1, by omega⟩
  have hconn' : B'.Connected := pendantGraph_connected hconn d
  have hd_odd' : Odd (B'.degree (some d)) := by
    rw [pendantGraph_degree_some_y B d]; rcases hd_ev with ⟨k, hk⟩; exact ⟨k, by omega⟩
  have hVE' : C1OrderedEvenMatching.evenVerts B' = {some e, some a, some b, some c} := by
    ext u
    simp only [C1OrderedEvenMatching.evenVerts, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_singleton]
    cases u with
    | none =>
      have h1 : B'.degree none = 1 := pendantGraph_degree_none B d
      simp [h1]
    | some v =>
      by_cases hvd : v = d
      · subst v; simp [Nat.not_even_iff_odd.mpr hd_odd', hde, had.symm, hbd.symm, hcd.symm]
      · rw [pendantGraph_degree_some_ne B hvd]
        have hEv : Even (B.degree v) ↔ v ∈ C1OrderedEvenMatching.evenVerts B := by
          simp [C1OrderedEvenMatching.evenVerts]
        rw [hEv, hVE]; simp [hvd]; tauto
  obtain ⟨L', hclean', hlen', hec'_e⟩ :=
    clean_even_g4_at_v_of_connected B' heven' hconn'
      (by simp [hae.symm]) (by simp [hbe.symm]) (by simp [hce.symm])
      (by simp [hab]) (by simp [hac]) (by simp [hbc]) hVE'
  have hS'_le2 : 2 * (evenSupport B' L').card ≤ 4 := by
    have h4 : (C1OrderedEvenMatching.evenVerts B').card = 4 := by
      rw [hVE', Finset.card_insert_of_notMem (by simp [hae.symm, hbe.symm, hce.symm]),
        Finset.card_insert_of_notMem (by simp [hab, hac]), Finset.card_pair (by simp [hbc])]
    exact h4 ▸ two_mul_evenSupport_le_of_clean_len heven' hclean' hlen'
  have he_ev' : Even (B'.degree (some e)) := by rw [pendantGraph_degree_some_ne B hde.symm]; exact he_ev
  have heS' : some e ∈ evenSupport B' L' := mem_evenSupport.mpr ⟨he_ev', hec'_e⟩
  obtain ⟨L, hdecL, hecd, hec_ne⟩ := pendantGraph_project_decomp B d hclean'.1
  have hec'_d : endCount L' (some d) = 1 := hclean'.2.1 (some d) hd_odd'
  have hcleanL : IsCleanDecomp B L := by
    refine ⟨hdecL, ?_, ?_⟩
    · intro v hv_odd
      have hvd : v ≠ d := fun h => (Nat.not_even_iff_odd.mpr hv_odd) (h ▸ hd_ev)
      rw [hec_ne v hvd]
      exact hclean'.2.1 (some v) (by rw [pendantGraph_degree_some_ne B hvd]; exact hv_odd)
    · intro v hv_ev
      by_cases hvd : v = d
      · subst v; omega
      · rw [hec_ne v hvd]
        exact hclean'.2.2 (some v) (by rw [pendantGraph_degree_some_ne B hvd]; exact hv_ev)
  have hsub3 : (({a, b, c} : Finset W) ∩ evenSupport B L).image Option.some ⊆
      (evenSupport B' L').erase (some e) := by
    intro u hu
    rcases Finset.mem_image.mp hu with ⟨v, hv, rfl⟩
    obtain ⟨hv3, hvS⟩ := Finset.mem_inter.mp hv
    have hvd : v ≠ d := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv3
      rcases hv3 with rfl | rfl | rfl; exact had; exact hbd; exact hcd
    have hve : v ≠ e := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv3
      rcases hv3 with rfl | rfl | rfl; exact hae; exact hbe; exact hce
    refine Finset.mem_erase.mpr ⟨by simp [hve], mem_evenSupport.mpr ⟨?_, ?_⟩⟩
    · rw [pendantGraph_degree_some_ne B hvd]; exact (mem_evenSupport.mp hvS).1
    · rw [← hec_ne v hvd]; exact (mem_evenSupport.mp hvS).2
  have hc3 : (({a, b, c} : Finset W) ∩ evenSupport B L).card ≤ 1 := by
    have h1 := Finset.card_le_card hsub3
    rw [Finset.card_image_of_injective _ (Option.some_injective W),
      Finset.card_erase_of_mem heS'] at h1
    omega
  have hsub_all : evenSupport B L ⊆ ({d, e} : Finset W) ∪ (({a, b, c} : Finset W) ∩ evenSupport B L) := by
    intro v hv
    have hvVE : v ∈ ({a, b, c, d, e} : Finset W) :=
      hVE ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ v, (mem_evenSupport.mp hv).1⟩
    simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at hvVE ⊢
    rcases hvVE with rfl | rfl | rfl | rfl | rfl
    · exact Or.inr ⟨Or.inl rfl, hv⟩
    · exact Or.inr ⟨Or.inr (Or.inl rfl), hv⟩
    · exact Or.inr ⟨Or.inr (Or.inr rfl), hv⟩
    · exact Or.inl (Or.inl rfl)
    · exact Or.inl (Or.inr rfl)
  have hc_all : (evenSupport B L).card ≤ 3 := by
    have h1 := Finset.card_le_card hsub_all
    have h2 := Finset.card_union_le ({d, e} : Finset W) (({a, b, c} : Finset W) ∩ evenSupport B L)
    have h3 : ({d, e} : Finset W).card = 2 := Finset.card_pair hde
    omega
  exact ⟨L, hcleanL, hc3, hc_all⟩

/-- **Unconditional `|B₀| ≤ 4` `HalfCleanAt` for ALL `|V_E(B)| = 5` (`ALL n`, `ALL Δ`):**
Every connected graph `B` with `|V_E(B)| = 5` satisfies `HalfCleanAt B B₀` for EVERY subset
`B₀ ⊆ V_E(B)` of cardinality `≤ 4`! -/
theorem halfCleanAt_of_evenVerts_card_five_le_four {W : Type*} [Fintype W] [DecidableEq W]
    (B : SimpleGraph W) [DecidableRel B.Adj]
    (hconn : B.Connected)
    (hg5 : (C1OrderedEvenMatching.evenVerts B).card = 5)
    {B₀ : Finset W} (hB₀_sub : B₀ ⊆ C1OrderedEvenMatching.evenVerts B)
    (hB₀_le4 : B₀.card ≤ 4) :
    ∃ L : List (PathPiece B),
      IsCleanDecomp B L ∧ 2 * (B₀ ∩ evenSupport B L).card ≤ B₀.card := by
  classical
  have h5_decomp : ∀ (S : Finset W), S.card = 5 →
      ∃ a b c d e : W, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ a ≠ e ∧ b ≠ c ∧ b ≠ d ∧ b ≠ e ∧
        c ≠ d ∧ c ≠ e ∧ d ≠ e ∧ S = {a, b, c, d, e} := by
    intro S hS
    obtain ⟨a, ha⟩ := Finset.card_pos.mp (show 0 < S.card by omega)
    have h4 : (S.erase a).card = 4 := by rw [Finset.card_erase_of_mem ha, hS]
    obtain ⟨b, hb⟩ := Finset.card_pos.mp (show 0 < (S.erase a).card by omega)
    have h3 : ((S.erase a).erase b).card = 3 := by rw [Finset.card_erase_of_mem hb, h4]
    obtain ⟨c, d, e, hcd, hce, hde, h3eq⟩ := Finset.card_eq_three.mp h3
    have hba : b ≠ a := (Finset.mem_erase.mp hb).1
    have hc_m : c ∈ (S.erase a).erase b := by rw [h3eq]; simp
    have hd_m : d ∈ (S.erase a).erase b := by rw [h3eq]; simp
    have he_m : e ∈ (S.erase a).erase b := by rw [h3eq]; simp
    have hcb : c ≠ b := (Finset.mem_erase.mp hc_m).1
    have hca : c ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hc_m).2).1
    have hdb : d ≠ b := (Finset.mem_erase.mp hd_m).1
    have hda : d ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hd_m).2).1
    have heb : e ≠ b := (Finset.mem_erase.mp he_m).1
    have hea : e ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp he_m).2).1
    refine ⟨a, b, c, d, e, hba.symm, hca.symm, hda.symm, hea.symm, hcb.symm, hdb.symm, heb.symm,
      hcd, hce, hde, ?_⟩
    rw [← Finset.insert_erase ha, ← Finset.insert_erase hb, h3eq]
  have hcard_le4_cases : B₀.card = 0 ∨ B₀.card = 1 ∨ B₀.card = 2 ∨ B₀.card = 3 ∨ B₀.card = 4 := by omega
  rcases hcard_le4_cases with h0 | h1 | h2 | h3 | h4
  · -- `|B₀| = 0`
    obtain ⟨a, b, c, d, e, hab, hac, had, hae, hbc, hbd, hbe, hcd, hce, hde, hVE⟩ := h5_decomp _ hg5
    obtain ⟨L, hclean, _, _⟩ :=
      clean_card5_choose_three B hconn hab hac had hae hbc hbd hbe hcd hce hde hVE
    have hB0e : B₀ = ∅ := Finset.card_eq_zero.mp h0
    exact ⟨L, hclean, by simp [hB0e]⟩
  · -- `|B₀| = 1`: `B₀ = {a}` — need `endCount L a = 0`!
    obtain ⟨a, hB0_eq⟩ := Finset.card_eq_one.mp h1
    have ha_VE : a ∈ C1OrderedEvenMatching.evenVerts B := hB₀_sub (by rw [hB0_eq]; simp)
    -- If `B[V_E \ {a}]` has an edge `s(d, e)`, delete it; if remaining `{a, b, c}` is `K₃`, delete `s(b, c)` too!
    let R := (C1OrderedEvenMatching.evenVerts B).erase a
    have hR4 : R.card = 4 := by rw [Finset.card_erase_of_mem ha_VE, hg5]
    by_cases hR_edge : ∃ d ∈ R, ∃ e ∈ R, B.Adj d e
    · obtain ⟨d, hdR, e, heR, hde_adj⟩ := hR_edge
      have had : a ≠ d := (Finset.mem_erase.mp hdR).1.symm
      have hae : a ≠ e := (Finset.mem_erase.mp heR).1.symm
      have hd_ev : Even (B.degree d) := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hdR)).2
      have he_ev : Even (B.degree e) := (Finset.mem_filter.mp (Finset.mem_of_mem_erase heR)).2
      have ha_ev : Even (B.degree a) := (Finset.mem_filter.mp ha_VE).2
      let H := delEdges B {s(d, e)}
      obtain ⟨hdd, hde_deg, hdo⟩ := degree_delSingle B hde_adj
      change H.degree d + 1 = B.degree d at hdd
      change H.degree e + 1 = B.degree e at hde_deg
      change ∀ z : W, z ≠ d → z ≠ e → H.degree z = B.degree z at hdo
      have hd_oddH : Odd (H.degree d) := by rcases hd_ev with ⟨k, hk⟩; exact ⟨k - 1, by omega⟩
      have he_oddH : Odd (H.degree e) := by rcases he_ev with ⟨k, hk⟩; exact ⟨k - 1, by omega⟩
      have hVE_H : C1OrderedEvenMatching.evenVerts H = ((C1OrderedEvenMatching.evenVerts B).erase d).erase e := by
        ext z; simp only [C1OrderedEvenMatching.evenVerts, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_erase]
        by_cases hzd : z = d
        · subst z; simp [Nat.not_even_iff_odd.mpr hd_oddH]
        · by_cases hze : z = e
          · subst z; simp [Nat.not_even_iff_odd.mpr he_oddH]
          · rw [hdo z hzd hze]; simp [hzd, hze]
      have hH3 : (C1OrderedEvenMatching.evenVerts H).card = 3 := by
        rw [hVE_H, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hde_adj.ne.symm, Finset.mem_of_mem_erase heR⟩),
          Finset.card_erase_of_mem (Finset.mem_of_mem_erase hdR), hg5]
      have ha_H : a ∈ C1OrderedEvenMatching.evenVerts H := by
        rw [hVE_H]; exact Finset.mem_erase.mpr ⟨hae, Finset.mem_erase.mpr ⟨had, ha_VE⟩⟩
      have hbc2 : ((C1OrderedEvenMatching.evenVerts H).erase a).card = 2 := by
        rw [Finset.card_erase_of_mem ha_H, hH3]
      obtain ⟨b, c, hbc, hbc_eq⟩ := Finset.card_eq_two.mp hbc2
      have hb_m : b ∈ (C1OrderedEvenMatching.evenVerts H).erase a := by rw [hbc_eq]; simp
      have hc_m : c ∈ (C1OrderedEvenMatching.evenVerts H).erase a := by rw [hbc_eq]; simp
      have hab : a ≠ b := (Finset.mem_erase.mp hb_m).1.symm
      have hac : a ≠ c := (Finset.mem_erase.mp hc_m).1.symm
      have hVE_H_eq : C1OrderedEvenMatching.evenVerts H = {a, b, c} := by
        rw [← Finset.insert_erase ha_H, hbc_eq]
      -- Get clean `L_H` of `H` with `endCount L_H a = 0`!
      have hLH_exists : ∃ L_H : List (PathPiece H), IsCleanDecomp H L_H ∧ endCount L_H a = 0 := by
        by_cases hbc_adj : H.Adj b c
        · -- Delete `s(b, c)` from `H` → `|V_E| = 1` (`{a}`), `HalfClean` gives `e(a) = 0`, prepend `[s(b, c)]`!
          have hb_evH : Even (H.degree b) := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hb_m)).2
          have hc_evH : Even (H.degree c) := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hc_m)).2
          let H₂ := delEdges H {s(b, c)}
          obtain ⟨hdb2, hdc2, hdo2⟩ := degree_delSingle H hbc_adj
          change H₂.degree b + 1 = H.degree b at hdb2
          change H₂.degree c + 1 = H.degree c at hdc2
          change ∀ z : W, z ≠ b → z ≠ c → H₂.degree z = H.degree z at hdo2
          have hb_odd2 : Odd (H₂.degree b) := by rcases hb_evH with ⟨k, hk⟩; exact ⟨k - 1, by omega⟩
          have hc_odd2 : Odd (H₂.degree c) := by rcases hc_evH with ⟨k, hk⟩; exact ⟨k - 1, by omega⟩
          have hVE_H2 : C1OrderedEvenMatching.evenVerts H₂ = {a} := by
            ext z; simp only [C1OrderedEvenMatching.evenVerts, Finset.mem_filter, Finset.mem_univ, true_and,
              Finset.mem_singleton]
            by_cases hzb : z = b
            · subst z; simp [Nat.not_even_iff_odd.mpr hb_odd2, hab.symm]
            · by_cases hzc : z = c
              · subst z; simp [Nat.not_even_iff_odd.mpr hc_odd2, hac.symm]
              · rw [hdo2 z hzb hzc]
                have hEv : Even (H.degree z) ↔ z ∈ C1OrderedEvenMatching.evenVerts H := by
                  simp [C1OrderedEvenMatching.evenVerts]
                rw [hEv, hVE_H_eq]; simp [hzb, hzc]
          have hle2 : (C1OrderedEvenMatching.evenVerts H₂).card ≤ 2 := by rw [hVE_H2]; simp
          have ha_evH2 : Even (H₂.degree a) := by rw [hdo2 a hab hac, hdo a had hae]; exact ha_ev
          obtain ⟨L₂, hcl2, hhalf2⟩ := halfClean_of_evenVerts_card_le_two H₂ hle2 {a} (fun u hu => by
            rw [Finset.mem_singleton] at hu; subst u; exact ha_evH2)
          have heca2 : endCount L₂ a = 0 := by
            rcases hcl2.2.2 a ha_evH2 with h0' | h2'
            · exact h0'
            · exfalso
              have haS : a ∈ evenSupport H₂ L₂ := mem_evenSupport.mpr ⟨ha_evH2, h2'⟩
              have heq1 : ({a} ∩ evenSupport H₂ L₂) = {a} := by
                ext u; simp only [Finset.mem_inter, Finset.mem_singleton]
                exact ⟨fun h => h.1, fun h => ⟨h, h ▸ haS⟩⟩
              rw [heq1, Finset.card_singleton] at hhalf2; omega
          have hleH : H₂ ≤ H := delEdges_le H _
          let L₂m : List (PathPiece H) := L₂.map (PathPiece.map (homLe hleH) (homLe_injective hleH))
          let Pbc : PathPiece H := ⟨b, c, Walk.cons hbc_adj Walk.nil,
            Walk.IsPath.cons Walk.IsPath.nil (by simp [hbc]), hbc⟩
          have hPbc_e : Pbc.walk.toSubgraph.edgeSet = {s(b, c)} := by ext u; simp [Pbc]
          have hL2m_u : edgeUnion L₂m = H.edgeSet \ {s(b, c)} := by
            rw [edgeUnion_map, hcl2.1.2, delEdges_edgeSet]
            ext u; simp only [Set.mem_image]
            constructor
            · rintro ⟨e', he', rfl⟩; induction e' using Sym2.ind with | _ x1 x2 => exact he'
            · intro hu; induction u using Sym2.ind with | _ x1 x2 => exact ⟨s(x1, x2), hu, rfl⟩
          have hL2m_ec : ∀ z, endCount L₂m z = endCount L₂ z :=
            fun z => endCount_map_apply (homLe hleH) (homLe_injective hleH) L₂ z
          refine ⟨Pbc :: L₂m, ⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_⟩
          · rw [PairwiseEdgeDisj, List.pairwise_cons]
            refine ⟨fun Q hQ => Set.disjoint_left.mpr (fun u hu1 hu2 => ?_), hcl2.1.1.map _ _⟩
            rw [hPbc_e, Set.mem_singleton_iff] at hu1
            have hm : u ∈ edgeUnion L₂m := Set.mem_biUnion hQ hu2
            rw [hL2m_u, Set.mem_sdiff, Set.mem_singleton_iff] at hm; exact hm.2 hu1
          · rw [edgeUnion_cons, hPbc_e, hL2m_u]; ext u
            simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_sdiff]
            constructor
            · rintro (rfl | ⟨hu, _⟩); exact hbc_adj; exact hu
            · intro hu; by_cases h : u = s(b, c); exact Or.inl h; exact Or.inr ⟨hu, h⟩
          · intro z hz_odd
            have hzb : z ≠ b := fun h => (Nat.not_even_iff_odd.mpr hz_odd) (h ▸ hb_evH)
            have hzc : z ≠ c := fun h => (Nat.not_even_iff_odd.mpr hz_odd) (h ▸ hc_evH)
            rw [endCount_cons, if_neg (not_or.mpr ⟨hzb, hzc⟩), zero_add, hL2m_ec]
            exact hcl2.2.1 z (by rwa [hdo2 z hzb hzc])
          · intro z hz_ev
            rw [endCount_cons, hL2m_ec]
            by_cases hzb : z = b
            · subst z; rw [if_pos (Or.inl rfl), hcl2.2.1 b hb_odd2]; exact Or.inr rfl
            · by_cases hzc : z = c
              · subst z; rw [if_pos (Or.inr rfl), hcl2.2.1 c hc_odd2]; exact Or.inr rfl
              · rw [if_neg (not_or.mpr ⟨hzb, hzc⟩), zero_add]
                exact hcl2.2.2 z (by rwa [hdo2 z hzb hzc])
          · rw [endCount_cons, if_neg (not_or.mpr ⟨hab, hac⟩), zero_add, hL2m_ec, heca2]
        · -- `¬ H.Adj b c` ⇒ `IsEvenForest H` ⇒ `HalfClean H` on `{a}`!
          have hforH : IsEvenForest H := by
            have hedge_a : ∀ u v : W, (evenSubgraph H).Adj u v → u = a ∨ v = a := by
              intro u v huv
              have hu : u ∈ ({a, b, c} : Finset W) := hVE_H_eq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ u, huv.2.1⟩
              have hv : v ∈ ({a, b, c} : Finset W) := hVE_H_eq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ v, huv.2.2⟩
              simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
              rcases hu with rfl | rfl | rfl
              · exact Or.inl rfl
              · rcases hv with rfl | rfl | rfl
                · exact Or.inr rfl
                · exact absurd huv.1 (H.loopless.irrefl _)
                · exact absurd huv.1 hbc_adj
              · rcases hv with rfl | rfl | rfl
                · exact Or.inr rfl
                · exact absurd huv.1.symm hbc_adj
                · exact absurd huv.1 (H.loopless.irrefl _)
            intro v p hp
            have hge3 : 3 ≤ p.length := hp.three_le_length
            have hadj01 := p.adj_getVert_succ (show 0 < p.length by omega)
            have hadj12 := p.adj_getVert_succ (show 1 < p.length by omega)
            have hadj23 := p.adj_getVert_succ (show 2 < p.length by omega)
            have hnd := hp.support_nodup
            have htail_get : ∀ i : ℕ, (hi : i < p.length) →
                p.support.tail[i]'(by rw [List.length_tail, Walk.length_support]; omega) = p.getVert (i + 1) := by
              intro i hi; rw [List.getElem_tail, Walk.getVert_eq_support_getElem p (by omega)]
            have hne_get : ∀ i j : ℕ, i < p.length → j < p.length → i ≠ j → p.getVert (i + 1) ≠ p.getVert (j + 1) := by
              intro i j hi hj hij heqv
              have hlt1 : i < p.support.tail.length := by rw [List.length_tail, Walk.length_support]; omega
              have hlt2 : j < p.support.tail.length := by rw [List.length_tail, Walk.length_support]; omega
              exact hij (Fin.mk.inj ((List.nodup_iff_injective_getElem.mp hnd) (a₁ := ⟨i, hlt1⟩) (a₂ := ⟨j, hlt2⟩)
                (by simpa only [htail_get i hi, htail_get j hj] using heqv)))
            have hget0 : p.getVert 0 = p.getVert p.length := by rw [Walk.getVert_zero, Walk.getVert_length]
            rcases hedge_a _ _ hadj01 with h0' | h1'
            · have h1ne : p.getVert 1 ≠ a := fun h => hadj01.1.ne (h0'.trans h.symm)
              rcases hedge_a _ _ hadj12 with h1'' | h2''
              · exact h1ne h1''
              · exact hne_get 1 (p.length - 1) (by omega) (by omega) (by omega)
                  (by simpa [show p.length - 1 + 1 = p.length by omega] using h2''.trans (h0'.symm.trans hget0))
            · have h2ne : p.getVert 2 ≠ a := fun h => hadj12.1.ne (h1'.trans h.symm)
              rcases hedge_a _ _ hadj23 with h2'' | h3'
              · exact h2ne h2''
              · by_cases hlen3 : p.length = 3
                · exact hadj01.1.ne ((hlen3 ▸ hget0).trans (h1'.trans h3'.symm).symm)
                · exact hne_get 0 2 (by omega) (by omega) (by omega) (h1'.trans h3'.symm)
          have ha_evH : Even (H.degree a) := by rw [hdo a had hae]; exact ha_ev
          obtain ⟨L_H, hclH, hhalfH⟩ := halfClean_of_evenForest H hforH {a} (fun u hu => by
            rw [Finset.mem_singleton] at hu; subst u; exact ha_evH)
          have heca : endCount L_H a = 0 := by
            rcases hclH.2.2 a ha_evH with h0' | h2'
            · exact h0'
            · exfalso
              have haS : a ∈ evenSupport H L_H := mem_evenSupport.mpr ⟨ha_evH, h2'⟩
              have heq1 : ({a} ∩ evenSupport H L_H) = {a} := by
                ext u; simp only [Finset.mem_inter, Finset.mem_singleton]
                exact ⟨fun h => h.1, fun h => ⟨h, h ▸ haS⟩⟩
              rw [heq1, Finset.card_singleton] at hhalfH; omega
          exact ⟨L_H, hclH, heca⟩
      obtain ⟨L_H, hclH, heca⟩ := hLH_exists
      -- Prepend `[d, e]` to `L_H` mapped into `B`!
      have hle : H ≤ B := delEdges_le B _
      let Lm : List (PathPiece B) := L_H.map (PathPiece.map (homLe hle) (homLe_injective hle))
      let Pde : PathPiece B := ⟨d, e, Walk.cons hde_adj Walk.nil,
        Walk.IsPath.cons Walk.IsPath.nil (by simp [hde_adj.ne]), hde_adj.ne⟩
      have hPde_e : Pde.walk.toSubgraph.edgeSet = {s(d, e)} := by ext u; simp [Pde]
      have hLm_u : edgeUnion Lm = B.edgeSet \ {s(d, e)} := by
        rw [edgeUnion_map, hclH.1.2, delEdges_edgeSet]
        ext u; simp only [Set.mem_image]
        constructor
        · rintro ⟨e', he', rfl⟩; induction e' using Sym2.ind with | _ x1 x2 => exact he'
        · intro hu; induction u using Sym2.ind with | _ x1 x2 => exact ⟨s(x1, x2), hu, rfl⟩
      have hLm_ec : ∀ z, endCount Lm z = endCount L_H z :=
        fun z => endCount_map_apply (homLe hle) (homLe_injective hle) L_H z
      refine ⟨Pde :: Lm, ⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_⟩
      · rw [PairwiseEdgeDisj, List.pairwise_cons]
        refine ⟨fun Q hQ => Set.disjoint_left.mpr (fun u hu1 hu2 => ?_), hclH.1.1.map _ _⟩
        rw [hPde_e, Set.mem_singleton_iff] at hu1
        have hm : u ∈ edgeUnion Lm := Set.mem_biUnion hQ hu2
        rw [hLm_u, Set.mem_sdiff, Set.mem_singleton_iff] at hm; exact hm.2 hu1
      · rw [edgeUnion_cons, hPde_e, hLm_u]; ext u
        simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_sdiff]
        constructor
        · rintro (rfl | ⟨hu, _⟩); exact hde_adj; exact hu
        · intro hu; by_cases h : u = s(d, e); exact Or.inl h; exact Or.inr ⟨hu, h⟩
      · intro z hz_odd
        have hzd : z ≠ d := fun h => (Nat.not_even_iff_odd.mpr hz_odd) (h ▸ hd_ev)
        have hze : z ≠ e := fun h => (Nat.not_even_iff_odd.mpr hz_odd) (h ▸ he_ev)
        rw [endCount_cons, if_neg (not_or.mpr ⟨hzd, hze⟩), zero_add, hLm_ec]
        exact hclH.2.1 z (by rwa [hdo z hzd hze])
      · intro z hz_ev
        rw [endCount_cons, hLm_ec]
        by_cases hzd : z = d
        · subst z; rw [if_pos (Or.inl rfl), hclH.2.1 d hd_oddH]; exact Or.inr rfl
        · by_cases hze : z = e
          · subst z; rw [if_pos (Or.inr rfl), hclH.2.1 e he_oddH]; exact Or.inr rfl
          · rw [if_neg (not_or.mpr ⟨hzd, hze⟩), zero_add]
            exact hclH.2.2 z (by rwa [hdo z hzd hze])
      · have heca_B : endCount (Pde :: Lm) a = 0 := by
          rw [endCount_cons, if_neg (not_or.mpr ⟨had, hae⟩), zero_add, hLm_ec, heca]
        have hemp : B₀ ∩ evenSupport B (Pde :: Lm) = ∅ := by
          ext z; simp only [hB0_eq, Finset.mem_inter, Finset.mem_singleton, mem_evenSupport,
            Finset.notMem_empty, iff_false]
          rintro ⟨rfl, _, h2'⟩; omega
        rw [hemp, Finset.card_empty]; omega
    · -- `B[V_E \ {a}]` has NO edges ⇒ `B[V_E]` is a star at `a` ⇒ `IsEvenForest B` ⇒ `HalfClean B`!
      push Not at hR_edge
      have hforB : IsEvenForest B := by
        have hedge_a : ∀ u v : W, (evenSubgraph B).Adj u v → u = a ∨ v = a := by
          intro u v huv
          by_contra hnot; push Not at hnot
          have huR : u ∈ R := Finset.mem_erase.mpr ⟨hnot.1, Finset.mem_filter.mpr ⟨Finset.mem_univ u, huv.2.1⟩⟩
          have hvR : v ∈ R := Finset.mem_erase.mpr ⟨hnot.2, Finset.mem_filter.mpr ⟨Finset.mem_univ v, huv.2.2⟩⟩
          exact hR_edge u huR v hvR huv.1
        intro v p hp
        have hge3 : 3 ≤ p.length := hp.three_le_length
        have hadj01 := p.adj_getVert_succ (show 0 < p.length by omega)
        have hadj12 := p.adj_getVert_succ (show 1 < p.length by omega)
        have hadj23 := p.adj_getVert_succ (show 2 < p.length by omega)
        have hnd := hp.support_nodup
        have htail_get : ∀ i : ℕ, (hi : i < p.length) →
            p.support.tail[i]'(by rw [List.length_tail, Walk.length_support]; omega) = p.getVert (i + 1) := by
          intro i hi; rw [List.getElem_tail, Walk.getVert_eq_support_getElem p (by omega)]
        have hne_get : ∀ i j : ℕ, i < p.length → j < p.length → i ≠ j → p.getVert (i + 1) ≠ p.getVert (j + 1) := by
          intro i j hi hj hij heqv
          have hlt1 : i < p.support.tail.length := by rw [List.length_tail, Walk.length_support]; omega
          have hlt2 : j < p.support.tail.length := by rw [List.length_tail, Walk.length_support]; omega
          exact hij (Fin.mk.inj ((List.nodup_iff_injective_getElem.mp hnd) (a₁ := ⟨i, hlt1⟩) (a₂ := ⟨j, hlt2⟩)
            (by simpa only [htail_get i hi, htail_get j hj] using heqv)))
        have hget0 : p.getVert 0 = p.getVert p.length := by rw [Walk.getVert_zero, Walk.getVert_length]
        rcases hedge_a _ _ hadj01 with h0' | h1'
        · have h1ne : p.getVert 1 ≠ a := fun h => hadj01.1.ne (h0'.trans h.symm)
          rcases hedge_a _ _ hadj12 with h1'' | h2''
          · exact h1ne h1''
          · exact hne_get 1 (p.length - 1) (by omega) (by omega) (by omega)
              (by simpa [show p.length - 1 + 1 = p.length by omega] using h2''.trans (h0'.symm.trans hget0))
        · have h2ne : p.getVert 2 ≠ a := fun h => hadj12.1.ne (h1'.trans h.symm)
          rcases hedge_a _ _ hadj23 with h2'' | h3'
          · exact h2ne h2''
          · by_cases hlen3 : p.length = 3
            · exact hadj01.1.ne ((hlen3 ▸ hget0).trans (h1'.trans h3'.symm).symm)
            · exact hne_get 0 2 (by omega) (by omega) (by omega) (h1'.trans h3'.symm)
      exact halfClean_of_evenForest B hforB B₀ (fun u hu => (Finset.mem_filter.mp (hB₀_sub hu)).2)
  · -- `|B₀| = 2`: `B₀ = {a, b}`, extend to 3-subset `{a, b, c} ⊆ V_E` and apply `clean_card5_choose_three`!
    obtain ⟨a, b, hab, hB0_eq⟩ := Finset.card_eq_two.mp h2
    have hrem : (C1OrderedEvenMatching.evenVerts B \ B₀).card = 3 := by
      rw [Finset.card_sdiff_of_subset hB₀_sub, hg5, h2]
    obtain ⟨c, d, e, hcd, hce, hde, hrem_eq⟩ := Finset.card_eq_three.mp hrem
    have hdisj : Disjoint B₀ (C1OrderedEvenMatching.evenVerts B \ B₀) := Finset.disjoint_sdiff
    have haB : a ∈ B₀ := by rw [hB0_eq]; simp
    have hbB : b ∈ B₀ := by rw [hB0_eq]; simp
    have hcR : c ∈ C1OrderedEvenMatching.evenVerts B \ B₀ := by rw [hrem_eq]; simp
    have hdR : d ∈ C1OrderedEvenMatching.evenVerts B \ B₀ := by rw [hrem_eq]; simp
    have heR : e ∈ C1OrderedEvenMatching.evenVerts B \ B₀ := by rw [hrem_eq]; simp
    have hne : ∀ x ∈ B₀, ∀ y ∈ C1OrderedEvenMatching.evenVerts B \ B₀, x ≠ y := fun x hx y hy hxy =>
      Finset.disjoint_left.mp hdisj hx (hxy ▸ hy)
    have hVE : C1OrderedEvenMatching.evenVerts B = {a, b, c, d, e} := by
      rw [← Finset.union_sdiff_of_subset hB₀_sub, hrem_eq, hB0_eq]
      ext u; simp; tauto
    obtain ⟨L, hclean, hc3, _⟩ := clean_card5_choose_three B hconn hab (hne a haB c hcR)
      (hne a haB d hdR) (hne a haB e heR) (hne b hbB c hcR) (hne b hbB d hdR) (hne b hbB e heR)
      hcd hce hde hVE
    have hsub : B₀ ∩ evenSupport B L ⊆ ({a, b, c} : Finset W) ∩ evenSupport B L := by
      intro u hu; rw [Finset.mem_inter] at hu ⊢
      refine ⟨?_, hu.2⟩
      rw [hB0_eq] at hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu ⊢
      rcases hu.1 with rfl | rfl; exact Or.inl rfl; exact Or.inr (Or.inl rfl)
    have := Finset.card_le_card hsub
    exact ⟨L, hclean, by omega⟩
  · -- `|B₀| = 3`: `B₀ = {a, b, c}`, apply `clean_card5_choose_three` directly!
    obtain ⟨a, b, c, hab, hac, hbc, hB0_eq⟩ := Finset.card_eq_three.mp h3
    have hrem : (C1OrderedEvenMatching.evenVerts B \ B₀).card = 2 := by
      rw [Finset.card_sdiff_of_subset hB₀_sub, hg5, h3]
    obtain ⟨d, e, hde, hrem_eq⟩ := Finset.card_eq_two.mp hrem
    have hdisj : Disjoint B₀ (C1OrderedEvenMatching.evenVerts B \ B₀) := Finset.disjoint_sdiff
    have haB : a ∈ B₀ := by rw [hB0_eq]; simp
    have hbB : b ∈ B₀ := by rw [hB0_eq]; simp
    have hcB : c ∈ B₀ := by rw [hB0_eq]; simp
    have hdR : d ∈ C1OrderedEvenMatching.evenVerts B \ B₀ := by rw [hrem_eq]; simp
    have heR : e ∈ C1OrderedEvenMatching.evenVerts B \ B₀ := by rw [hrem_eq]; simp
    have hne : ∀ x ∈ B₀, ∀ y ∈ C1OrderedEvenMatching.evenVerts B \ B₀, x ≠ y := fun x hx y hy hxy =>
      Finset.disjoint_left.mp hdisj hx (hxy ▸ hy)
    have hVE : C1OrderedEvenMatching.evenVerts B = {a, b, c, d, e} := by
      rw [← Finset.union_sdiff_of_subset hB₀_sub, hrem_eq, hB0_eq]
      ext u; simp; tauto
    obtain ⟨L, hclean, hc3, _⟩ := clean_card5_choose_three B hconn hab hac
      (hne a haB d hdR) (hne a haB e heR) hbc (hne b hbB d hdR) (hne b hbB e heR)
      (hne c hcB d hdR) (hne c hcB e heR) hde hVE
    exact ⟨L, hclean, by rw [hB0_eq]; rw [hB0_eq] at h3; omega⟩
  · -- `|B₀| = 4`: pick `e ∈ B₀` and `d ∈ V_E \ B₀`, apply `clean_card5_choose_three` to `B₀ \ {e}`!
    have hrem : (C1OrderedEvenMatching.evenVerts B \ B₀).card = 1 := by
      rw [Finset.card_sdiff_of_subset hB₀_sub, hg5, h4]
    obtain ⟨d, hrem_eq⟩ := Finset.card_eq_one.mp hrem
    obtain ⟨e, heB⟩ := Finset.card_pos.mp (show 0 < B₀.card by omega)
    have h3 : (B₀.erase e).card = 3 := by rw [Finset.card_erase_of_mem heB, h4]
    obtain ⟨a, b, c, hab, hac, hbc, h3_eq⟩ := Finset.card_eq_three.mp h3
    have hdR : d ∈ C1OrderedEvenMatching.evenVerts B \ B₀ := by rw [hrem_eq]; simp
    have hdisj : Disjoint B₀ (C1OrderedEvenMatching.evenVerts B \ B₀) := Finset.disjoint_sdiff
    have haB' : a ∈ B₀.erase e := by rw [h3_eq]; simp
    have hbB' : b ∈ B₀.erase e := by rw [h3_eq]; simp
    have hcB' : c ∈ B₀.erase e := by rw [h3_eq]; simp
    have hae : a ≠ e := (Finset.mem_erase.mp haB').1
    have hbe : b ≠ e := (Finset.mem_erase.mp hbB').1
    have hce : c ≠ e := (Finset.mem_erase.mp hcB').1
    have hne_d : ∀ x ∈ B₀, x ≠ d := fun x hx hxd => Finset.disjoint_left.mp hdisj hx (hxd ▸ hdR)
    have hVE : C1OrderedEvenMatching.evenVerts B = {a, b, c, d, e} := by
      rw [← Finset.union_sdiff_of_subset hB₀_sub, hrem_eq, ← Finset.insert_erase heB, h3_eq]
      ext u; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto
    obtain ⟨L, hclean, hc3, _⟩ := clean_card5_choose_three B hconn hab hac
      (hne_d a (Finset.mem_of_mem_erase haB')) hae hbc
      (hne_d b (Finset.mem_of_mem_erase hbB')) hbe
      (hne_d c (Finset.mem_of_mem_erase hcB')) hce (hne_d e heB).symm hVE
    have hsub : B₀ ∩ evenSupport B L ⊆ insert e (({a, b, c} : Finset W) ∩ evenSupport B L) := by
      intro u hu
      obtain ⟨huB, huS⟩ := Finset.mem_inter.mp hu
      by_cases hue : u = e
      · subst u; exact Finset.mem_insert_self _ _
      · refine Finset.mem_insert_of_mem (Finset.mem_inter.mpr ⟨?_, huS⟩)
        have hm : u ∈ B₀.erase e := Finset.mem_erase.mpr ⟨hue, huB⟩
        rwa [h3_eq] at hm
    have hc1 := Finset.card_le_card hsub
    have hc2 := Finset.card_insert_le e (({a, b, c} : Finset W) ∩ evenSupport B L)
    exact ⟨L, hclean, by omega⟩

/-- **Unconditional `PTree` Closer for `|B₀| ≤ 4` (ALL `y ∈ V_E(B)` AND ALL `∃ v ∈ V_E(B), t v ≠ 0`):** -/
theorem pTree_at_card5_of_B0_le_four {W : Type*} [Fintype W] [DecidableEq W]
    (B : SimpleGraph W) [DecidableRel B.Adj]
    (h2c : IsTwoConnected B)
    (hg5 : (C1OrderedEvenMatching.evenVerts B).card = 5)
    (y : W) (t : W → ℕ) (ht : ∀ v : W, v ≠ y → t v ≤ 2)
    (hB0_le4 : ((Finset.univ.erase y).filter (fun v => Even (B.degree v) ∧ t v = 0)).card ≤ 4) :
    ∃ L : List (PathPiece B),
      IsPathListDecomp B L ∧
      (∑ v ∈ Finset.univ.erase y, Nat.dist (endCount L v) (t v)) + 1 ≤ Fintype.card W ∧
      endCount L y + ∑ v ∈ Finset.univ.erase y, Nat.dist (endCount L v) (t v) ≤ Fintype.card W + 1 := by
  classical
  have hpos_ev : ∀ v : W, Even (B.degree v) → ∃ u : W, B.Adj v u := by
    intro v _
    have hge2 := min_deg_ge_two h2c v
    rw [← B.card_neighborFinset_eq_degree] at hge2
    obtain ⟨u, hu⟩ := Finset.card_pos.mp (by omega : 0 < (B.neighborFinset v).card)
    exact ⟨u, (mem_neighborFinset B v u).mp hu⟩
  let B₀ := (Finset.univ.erase y).filter (fun v => Even (B.degree v) ∧ t v = 0)
  have hB₀_sub : B₀ ⊆ C1OrderedEvenMatching.evenVerts B := fun v hv =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ v, (Finset.mem_filter.mp hv).2.1⟩
  obtain ⟨L₀, hclean, hhalf⟩ :=
    halfCleanAt_of_evenVerts_card_five_le_four B h2c.2.1 hg5 hB₀_sub hB0_le4
  obtain ⟨L, hdec, hec_y, hbound⟩ := clean_split_bound_pub hpos_ev hclean y t ht
  change (∑ v ∈ Finset.univ.erase y, Nat.dist (endCount L v) (t v)) + B₀.card ≤
    (Finset.univ.erase y).card + 2 * (B₀ ∩ evenSupport B L₀).card at hbound
  have hec_y_le2 : endCount L₀ y ≤ 2 := by
    rcases Nat.even_or_odd (B.degree y) with hev | hodd
    · rcases hclean.2.2 y hev with h0 | h2 <;> omega
    · have := hclean.2.1 y hodd; omega
  have hcard_er : (Finset.univ.erase y).card + 1 = Fintype.card W := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ y), Finset.card_univ]
    have hpos : 0 < Fintype.card W := Fintype.card_pos_iff.mpr ⟨y⟩
    omega
  exact ⟨L, hdec, by omega, by omega⟩

/-- **Unconditional `PTree` Closer when `∃ w₀ ∈ V_O(B) \ {y}, t w₀ = 1`:** -/
theorem pTree_at_card5_of_exists_odd_t_eq_one {W : Type*} [Fintype W] [DecidableEq W]
    (B : SimpleGraph W) [DecidableRel B.Adj]
    (hconn : B.Connected)
    (hg5 : (C1OrderedEvenMatching.evenVerts B).card = 5)
    (y : W) (hy_odd : Odd (B.degree y))
    (t : W → ℕ) (ht : ∀ v : W, v ≠ y → t v ≤ 2)
    (ht_ev0 : ∀ v : W, Even (B.degree v) → t v = 0)
    {w₀ : W} (hw0_ne : w₀ ≠ y) (hw0_odd : Odd (B.degree w₀)) (hw0_t1 : t w₀ = 1) :
    ∃ L : List (PathPiece B),
      IsPathListDecomp B L ∧
      (∑ v ∈ Finset.univ.erase y, Nat.dist (endCount L v) (t v)) + 1 ≤ Fintype.card W ∧
      endCount L y + ∑ v ∈ Finset.univ.erase y, Nat.dist (endCount L v) (t v) ≤ Fintype.card W + 1 := by
  classical
  -- Get a clean decomposition `L` with `(evenSupport B L).card ≤ 3`!
  obtain ⟨a, ha⟩ := Finset.card_pos.mp (show 0 < (C1OrderedEvenMatching.evenVerts B).card by omega)
  have h4 : ((C1OrderedEvenMatching.evenVerts B).erase a).card = 4 := by rw [Finset.card_erase_of_mem ha, hg5]
  obtain ⟨b, hb⟩ := Finset.card_pos.mp (show 0 < ((C1OrderedEvenMatching.evenVerts B).erase a).card by omega)
  have h3 : (((C1OrderedEvenMatching.evenVerts B).erase a).erase b).card = 3 := by
    rw [Finset.card_erase_of_mem hb, h4]
  obtain ⟨c, d, e, hcd, hce, hde, h3eq⟩ := Finset.card_eq_three.mp h3
  have hba : b ≠ a := (Finset.mem_erase.mp hb).1
  have hc_m : c ∈ ((C1OrderedEvenMatching.evenVerts B).erase a).erase b := by rw [h3eq]; simp
  have hd_m : d ∈ ((C1OrderedEvenMatching.evenVerts B).erase a).erase b := by rw [h3eq]; simp
  have he_m : e ∈ ((C1OrderedEvenMatching.evenVerts B).erase a).erase b := by rw [h3eq]; simp
  have hVE : C1OrderedEvenMatching.evenVerts B = {a, b, c, d, e} := by
    rw [← Finset.insert_erase ha, ← Finset.insert_erase hb, h3eq]
  obtain ⟨L, hclean, _, hS_le3⟩ := clean_card5_choose_three B hconn
    hba.symm (Finset.mem_erase.mp (Finset.mem_erase.mp hc_m).2).1.symm
    (Finset.mem_erase.mp (Finset.mem_erase.mp hd_m).2).1.symm
    (Finset.mem_erase.mp (Finset.mem_erase.mp he_m).2).1.symm
    (Finset.mem_erase.mp hc_m).1.symm (Finset.mem_erase.mp hd_m).1.symm
    (Finset.mem_erase.mp he_m).1.symm hcd hce hde hVE
  let VE := C1OrderedEvenMatching.evenVerts B
  have hy_notVE : y ∉ VE := by simp [VE, C1OrderedEvenMatching.evenVerts, Nat.not_even_iff_odd.mpr hy_odd]
  have hVE_sub : VE ⊆ Finset.univ.erase y := fun v hv =>
    Finset.mem_erase.mpr ⟨fun h => hy_notVE (h ▸ hv), Finset.mem_univ v⟩
  let R := (Finset.univ.erase y) \ VE
  have hsplit : ∑ v ∈ Finset.univ.erase y, Nat.dist (endCount L v) (t v) =
      (∑ v ∈ VE, Nat.dist (endCount L v) (t v)) + (∑ v ∈ R, Nat.dist (endCount L v) (t v)) := by
    rw [← Finset.sum_sdiff hVE_sub, add_comm]
  have hVE_sum : ∑ v ∈ VE, Nat.dist (endCount L v) (t v) ≤ 6 := by
    have heq : ∑ v ∈ VE, Nat.dist (endCount L v) (t v) = ∑ v ∈ VE, endCount L v := by
      refine Finset.sum_congr rfl (fun v hv => ?_)
      rw [ht_ev0 v (Finset.mem_filter.mp hv).2]; simp [Nat.dist]
    rw [heq]
    have hsubS : evenSupport B L ⊆ VE := fun v hv =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ v, (mem_evenSupport.mp hv).1⟩
    rw [← Finset.sum_sdiff hsubS]
    have hz : ∑ v ∈ VE \ evenSupport B L, endCount L v = 0 := by
      refine Finset.sum_eq_zero (fun v hv => ?_)
      have hv_ev : Even (B.degree v) := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hv).1).2
      rcases hclean.2.2 v hv_ev with h0 | h2
      · exact h0
      · exact absurd (mem_evenSupport.mpr ⟨hv_ev, h2⟩) (Finset.mem_sdiff.mp hv).2
    have h2s : ∑ v ∈ evenSupport B L, endCount L v = 2 * (evenSupport B L).card := by
      rw [Finset.sum_congr rfl (fun v hv => (mem_evenSupport.mp hv).2), Finset.sum_const, smul_eq_mul, mul_comm]
    omega
  have hw0_R : w₀ ∈ R := Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hw0_ne, Finset.mem_univ w₀⟩,
    by simp [VE, C1OrderedEvenMatching.evenVerts, Nat.not_even_iff_odd.mpr hw0_odd]⟩
  have hR_sum : ∑ v ∈ R, Nat.dist (endCount L v) (t v) ≤ R.card - 1 := by
    rw [← Finset.add_sum_erase _ _ hw0_R]
    have hw0_term : Nat.dist (endCount L w₀) (t w₀) = 0 := by
      rw [hclean.2.1 w₀ hw0_odd, hw0_t1]; simp [Nat.dist]
    have hrest_le : ∑ v ∈ R.erase w₀, Nat.dist (endCount L v) (t v) ≤ (R.erase w₀).card := by
      calc ∑ v ∈ R.erase w₀, Nat.dist (endCount L v) (t v)
        _ ≤ ∑ _v ∈ R.erase w₀, 1 := by
            refine Finset.sum_le_sum (fun v hv => ?_)
            have hvR := Finset.mem_of_mem_erase hv
            have hv_odd : Odd (B.degree v) := by
              rw [← Nat.not_even_iff_odd]; intro hev
              exact (Finset.mem_sdiff.mp hvR).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hev⟩)
            rw [hclean.2.1 v hv_odd]
            have htv := ht v (Finset.mem_erase.mp (Finset.mem_sdiff.mp hvR).1).1
            rw [Nat.dist]; omega
        _ = (R.erase w₀).card := by simp
    rw [Finset.card_erase_of_mem hw0_R] at hrest_le; omega
  have hR_card : R.card = Fintype.card W - 6 := by
    rw [Finset.card_sdiff_of_subset hVE_sub, Finset.card_erase_of_mem (Finset.mem_univ y),
      Finset.card_univ, hg5]; omega
  have hcard_ge7 : 7 ≤ Fintype.card W := by
    have hsub : insert w₀ (insert y VE) ⊆ Finset.univ := Finset.subset_univ _
    have hle := Finset.card_le_card hsub
    have hw0_not : w₀ ∉ insert y VE := by
      simp only [Finset.mem_insert, not_or]
      exact ⟨hw0_ne, by simp [VE, C1OrderedEvenMatching.evenVerts, Nat.not_even_iff_odd.mpr hw0_odd]⟩
    rw [Finset.card_insert_of_notMem hw0_not, Finset.card_insert_of_notMem hy_notVE,
      Finset.card_univ, hg5] at hle
    exact hle
  have hey1 : endCount L y = 1 := hclean.2.1 y hy_odd
  exact ⟨L, hclean.1, by omega, by omega⟩

/- ## Section 3: Universal `|N_E(u)| ≥ 1` Odd-Vertex Decomposition & 3-Line `(n - 1) / 2` Closer -/

/-- **3-Line `(n - 1) / 2` Super-Lemma (`pTree_at_card5_of_len_le_half`):**
For ANY graph `B`, ANY odd vertex `y`, and ANY `t` with `t|_{V_E} = 0`, EVERY path decomposition
`L` of `B` (NO cleanliness needed!) with `2 * L.length ≤ Fintype.card W - 1` proves `PTree B` at `(y, t)`! -/
theorem pTree_at_card5_of_len_le_half {W : Type*} [Fintype W] [DecidableEq W]
    (B : SimpleGraph W) [DecidableRel B.Adj]
    (y : W) (hy_odd : Odd (B.degree y))
    (t : W → ℕ) (ht : ∀ v : W, v ≠ y → t v ≤ 2)
    (ht_ev0 : ∀ v : W, Even (B.degree v) → t v = 0)
    {L : List (PathPiece B)} (hdec : IsPathListDecomp B L)
    (hlen : 2 * L.length ≤ Fintype.card W - 1) :
    IsPathListDecomp B L ∧
      (∑ v ∈ Finset.univ.erase y, Nat.dist (endCount L v) (t v)) + 1 ≤ Fintype.card W ∧
      endCount L y + ∑ v ∈ Finset.univ.erase y, Nat.dist (endCount L v) (t v) ≤ Fintype.card W + 1 := by
  have hle_ec : ∀ v ∈ Finset.univ.erase y, Nat.dist (endCount L v) (t v) ≤ endCount L v := by
    intro v hv
    have hvy : v ≠ y := (Finset.mem_erase.mp hv).1
    rcases Nat.even_or_odd (B.degree v) with hev | hodd
    · rw [ht_ev0 v hev]; simp [Nat.dist]
    · have h1 : 1 ≤ endCount L v := one_le_endCount_of_odd_degree hdec hodd
      have h2 := ht v hvy
      rw [Nat.dist]; omega
  have hS_le : ∑ v ∈ Finset.univ.erase y, Nat.dist (endCount L v) (t v) ≤
      ∑ v ∈ Finset.univ.erase y, endCount L v := Finset.sum_le_sum hle_ec
  have hsum_all : endCount L y + ∑ v ∈ Finset.univ.erase y, endCount L v = 2 * L.length := by
    rw [Finset.add_sum_erase _ _ (Finset.mem_univ y), C5BlockReduction.sum_endCount_eq_two_mul_length]
  have hey1 : 1 ≤ endCount L y := one_le_endCount_of_odd_degree hdec hy_odd
  exact ⟨hdec, by omega, by omega⟩

/-- **Generic `PTree` Closer from an Odd-Vertex `≤ 3, ≤ 4` Decomposition:**
Given a decomposition `L` of `B` (`|V_E(B)| = 5`) with `endCount L u ≤ 3`, `endCount L w = 1` on
`V_O \ {u}`, and `∑ v ∈ evenVerts B, endCount L v ≤ 4`, proves `PTree B` at `(y, t)` whenever
`u = y` OR (`u ≠ y ∧ t u = 2`)! -/
theorem pTree_at_card5_of_odd_decomp {W : Type*} [Fintype W] [DecidableEq W]
    (B : SimpleGraph W) [DecidableRel B.Adj]
    (hg5 : (C1OrderedEvenMatching.evenVerts B).card = 5)
    (y : W) (hy_odd : Odd (B.degree y))
    (t : W → ℕ) (ht : ∀ v : W, v ≠ y → t v ≤ 2)
    (ht_ev0 : ∀ v : W, Even (B.degree v) → t v = 0)
    {u : W} (hu_odd : Odd (B.degree u)) (hu_ok : u = y ∨ t u = 2)
    {L : List (PathPiece B)} (hdec : IsPathListDecomp B L)
    (heu_le3 : endCount L u ≤ 3)
    (hodd_ec : ∀ w : W, Odd (B.degree w) → w ≠ u → endCount L w = 1)
    (hVE_sum : ∑ v ∈ C1OrderedEvenMatching.evenVerts B, endCount L v ≤ 4) :
    IsPathListDecomp B L ∧
      (∑ v ∈ Finset.univ.erase y, Nat.dist (endCount L v) (t v)) + 1 ≤ Fintype.card W ∧
      endCount L y + ∑ v ∈ Finset.univ.erase y, Nat.dist (endCount L v) (t v) ≤ Fintype.card W + 1 := by
  let VE := C1OrderedEvenMatching.evenVerts B
  have hy_notVE : y ∉ VE := by simp [VE, C1OrderedEvenMatching.evenVerts, Nat.not_even_iff_odd.mpr hy_odd]
  have hVE_sub : VE ⊆ Finset.univ.erase y := fun v hv =>
    Finset.mem_erase.mpr ⟨fun h => hy_notVE (h ▸ hv), Finset.mem_univ v⟩
  let R := (Finset.univ.erase y) \ VE
  have hsplit : ∑ v ∈ Finset.univ.erase y, Nat.dist (endCount L v) (t v) =
      (∑ v ∈ VE, Nat.dist (endCount L v) (t v)) + (∑ v ∈ R, Nat.dist (endCount L v) (t v)) := by
    rw [← Finset.sum_sdiff hVE_sub, add_comm]
  have hVE_dist : ∑ v ∈ VE, Nat.dist (endCount L v) (t v) ≤ 4 := by
    have heq : ∑ v ∈ VE, Nat.dist (endCount L v) (t v) = ∑ v ∈ VE, endCount L v := by
      refine Finset.sum_congr rfl (fun v hv => ?_)
      rw [ht_ev0 v (Finset.mem_filter.mp hv).2]; simp [Nat.dist]
    rw [heq]; exact hVE_sum
  have hR_sum : ∑ v ∈ R, Nat.dist (endCount L v) (t v) ≤ R.card := by
    calc ∑ v ∈ R, Nat.dist (endCount L v) (t v)
      _ ≤ ∑ _v ∈ R, 1 := by
          refine Finset.sum_le_sum (fun v hv => ?_)
          have hv_odd : Odd (B.degree v) := by
            rw [← Nat.not_even_iff_odd]; intro hev
            exact (Finset.mem_sdiff.mp hv).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hev⟩)
          have hvy : v ≠ y := (Finset.mem_erase.mp (Finset.mem_sdiff.mp hv).1).1
          have htv := ht v hvy
          by_cases hvu : v = u
          · subst v
            have htu2 : t u = 2 := hu_ok.resolve_left hvy
            have h1 : 1 ≤ endCount L u := one_le_endCount_of_odd_degree hdec hu_odd
            rw [htu2, Nat.dist]; omega
          · rw [hodd_ec v hv_odd hvu, Nat.dist]; omega
      _ = R.card := by simp
  have hcard_ge6 : 6 ≤ Fintype.card W := by
    have hsub : insert y VE ⊆ Finset.univ := Finset.subset_univ _
    have hle := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem hy_notVE, Finset.card_univ, hg5] at hle; exact hle
  have hR_card : R.card = Fintype.card W - 6 := by
    rw [Finset.card_sdiff_of_subset hVE_sub, Finset.card_erase_of_mem (Finset.mem_univ y),
      Finset.card_univ, hg5]; omega
  have hey_le3 : endCount L y ≤ 3 := by
    by_cases huy : u = y
    · subst u; exact heu_le3
    · rw [hodd_ec y hy_odd (Ne.symm huy)]; omega
  exact ⟨hdec, by omega, by omega⟩

/-- Helper: deleting a single edge `s(a, b)` from a 2-connected graph preserves connectivity! -/
lemma connected_delSingleEdge_of_twoConnected {W : Type*} [Fintype W] [DecidableEq W]
    {B : SimpleGraph W} [DecidableRel B.Adj] (h2c : IsTwoConnected B)
    {a b : W} (hab : B.Adj a b) :
    (delEdges B {s(a, b)}).Connected := by
  let H := delEdges B {s(a, b)}
  have hlift_avoid : ∀ (c : W) {u v : W} (hu : u ≠ c) (hv : v ≠ c),
      (c = a ∨ c = b) → H.Reachable u v := by
    intro c u v hu hv hc
    obtain ⟨p⟩ := h2c.2.2 c ⟨u, hu⟩ ⟨v, hv⟩
    have hrec : ∀ {x y : {z : W | z ≠ c}}, (B.induce {z : W | z ≠ c}).Walk x y → H.Reachable x.1 y.1 := by
      intro x y q; induction q with
      | nil => exact SimpleGraph.Reachable.refl _
      | @cons x1 x2 _ h12 _ ih =>
        have hne : s(x1.1, x2.1) ≠ s(a, b) := by
          intro heq; rw [Sym2.eq_iff] at heq
          rcases hc with rfl | rfl
          · rcases heq with ⟨h1, _⟩ | ⟨_, h2⟩; exact x1.2 h1; exact x2.2 h2
          · rcases heq with ⟨_, h2⟩ | ⟨h1, _⟩; exact x2.2 h2; exact x1.2 h1
        exact (show H.Adj x1.1 x2.1 from ⟨h12, hne⟩).reachable.trans ih
    exact hrec p
  -- Pick a third vertex `c₀ ∉ {a, b}` (exists since `3 ≤ Fintype.card W`)!
  have h3 : 3 ≤ Fintype.card W := h2c.1
  have hne_c0 : ((Finset.univ.erase a).erase b).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hab.ne.symm, Finset.mem_univ b⟩),
      Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ]; omega
  obtain ⟨c₀, hc0⟩ := hne_c0
  have hc0_b : c₀ ≠ b := (Finset.mem_erase.mp hc0).1
  have hc0_a : c₀ ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hc0).2).1
  have hreach_c0 : ∀ x : W, H.Reachable x c₀ := by
    intro x
    by_cases hxa : x = a
    · subst hxa; exact hlift_avoid b hab.ne hc0_b (Or.inr rfl)
    · exact hlift_avoid a hxa hc0_a (Or.inl rfl)
  refine @SimpleGraph.Connected.mk _ _ ?_ ⟨c₀⟩
  intro x y; exact (hreach_c0 x).trans (hreach_c0 y).symm

/-- Helper: prepend a single edge `s(p, y)` to a mapped edge-disjoint path list. -/
private lemma prepend_edge_step {W : Type*} [DecidableEq W] {B : SimpleGraph W}
    (L : List (PathPiece B)) (hpd : PairwiseEdgeDisj L)
    {p y : W} (hpy : B.Adj p y) (hnot : s(p, y) ∉ edgeUnion L) :
    let P : PathPiece B := ⟨p, y, Walk.cons hpy Walk.nil,
      Walk.IsPath.cons Walk.IsPath.nil (by simp [hpy.ne]), hpy.ne⟩
    PairwiseEdgeDisj (P :: L) ∧
    edgeUnion (P :: L) = insert s(p, y) (edgeUnion L) ∧
    (∀ z : W, endCount (P :: L) z = (if z = p ∨ z = y then 1 else 0) + endCount L z) := by
  let P : PathPiece B := ⟨p, y, Walk.cons hpy Walk.nil,
    Walk.IsPath.cons Walk.IsPath.nil (by simp [hpy.ne]), hpy.ne⟩
  have hPe : P.walk.toSubgraph.edgeSet = {s(p, y)} := by ext e; simp [P]
  refine ⟨?_, ?_, fun z => by rw [endCount_cons]⟩
  · rw [PairwiseEdgeDisj, List.pairwise_cons]
    refine ⟨fun Q hQ => Set.disjoint_left.mpr (fun e he1 he2 => ?_), hpd⟩
    rw [hPe, Set.mem_singleton_iff] at he1; subst he1
    exact hnot (Set.mem_biUnion hQ he2)
  · rw [edgeUnion_cons, hPe]; ext e; simp

/-- Helper: prepend a 2-edge path `v₁ — u — v₂` (`v₁ ≠ v₂`) to an edge-disjoint path list. -/
private lemma prepend_P3_step {W : Type*} [DecidableEq W] {B : SimpleGraph W}
    (L : List (PathPiece B)) (hpd : PairwiseEdgeDisj L)
    {u v₁ v₂ : W} (hv12 : v₁ ≠ v₂) (h1 : B.Adj u v₁) (h2 : B.Adj u v₂)
    (hnot1 : s(u, v₁) ∉ edgeUnion L) (hnot2 : s(u, v₂) ∉ edgeUnion L) :
    ∃ L' : List (PathPiece B),
      PairwiseEdgeDisj L' ∧
      edgeUnion L' = insert s(u, v₁) (insert s(u, v₂) (edgeUnion L)) ∧
      (∀ z : W, endCount L' z = (if z = v₁ ∨ z = v₂ then 1 else 0) + endCount L z) := by
  let w : B.Walk v₁ v₂ := Walk.cons h1.symm (Walk.cons h2 Walk.nil)
  have hw_path : w.IsPath :=
    Walk.IsPath.cons (Walk.IsPath.cons Walk.IsPath.nil (by simp [h2.ne]))
      (by simp [h1.ne.symm, hv12])
  let P : PathPiece B := ⟨v₁, v₂, w, hw_path, hv12⟩
  have hPe : P.walk.toSubgraph.edgeSet = {s(u, v₁), s(u, v₂)} := by
    ext e; simp [P, w, Sym2.eq_swap]; tauto
  refine ⟨P :: L, ?_, ?_, fun z => by rw [endCount_cons]⟩
  · rw [PairwiseEdgeDisj, List.pairwise_cons]
    refine ⟨fun Q hQ => Set.disjoint_left.mpr (fun e he1 he2 => ?_), hpd⟩
    rw [hPe] at he1; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at he1
    rcases he1 with rfl | rfl
    · exact hnot1 (Set.mem_biUnion hQ he2)
    · exact hnot2 (Set.mem_biUnion hQ he2)
  · rw [edgeUnion_cons, hPe]; ext e; simp; tauto

/-- Helper: exact degree-1 or degree-2 `pendantGraph B u` absorption when `u ∈ V_O(B)` has `1 ≤ |N_E(u)| ≤ 2`! -/
private theorem decomp_card5_at_odd_k12 {W : Type*} [Fintype W] [DecidableEq W]
    (B : SimpleGraph W) [DecidableRel B.Adj]
    (h2c : IsTwoConnected B)
    (hg5 : (C1OrderedEvenMatching.evenVerts B).card = 5)
    {u : W} (hu_odd : Odd (B.degree u))
    (hNE_pos : 1 ≤ ((B.neighborFinset u).filter (fun v => Even (B.degree v))).card)
    (hNE_le2 : ((B.neighborFinset u).filter (fun v => Even (B.degree v))).card ≤ 2) :
    ∃ L : List (PathPiece B),
      IsPathListDecomp B L ∧
      endCount L u ≤ 3 ∧
      (∀ w : W, Odd (B.degree w) → w ≠ u → endCount L w = 1) ∧
      ∑ v ∈ C1OrderedEvenMatching.evenVerts B, endCount L v ≤ 4 := by
  classical
  have hodd : Odd (Fintype.card W) := odd_card_of_evenVerts_card_five B hg5
  let NE := (B.neighborFinset u).filter (fun v => Even (B.degree v))
  obtain ⟨v₁, hv1_NE⟩ := Finset.card_pos.mp (show 0 < NE.card by dsimp only [NE]; omega)
  have huv1 : B.Adj u v₁ := (mem_neighborFinset B u v₁).mp (Finset.mem_filter.mp hv1_NE).1
  have hv1_ev : Even (B.degree v₁) := (Finset.mem_filter.mp hv1_NE).2
  have hv1_VE : v₁ ∈ C1OrderedEvenMatching.evenVerts B := Finset.mem_filter.mpr ⟨Finset.mem_univ v₁, hv1_ev⟩
  have h4_VE : ((C1OrderedEvenMatching.evenVerts B).erase v₁).card = 4 := by
    rw [Finset.card_erase_of_mem hv1_VE, hg5]
  -- Pick `v₂ ∈ VE \ {v₁}` to be the second even neighbor of `u` if `NE.card = 2`, else any vertex of `VE \ {v₁}`!
  have hex_v2 : ∃ v₂ ∈ (C1OrderedEvenMatching.evenVerts B).erase v₁,
      ∀ w ∈ NE, w = v₁ ∨ w = v₂ := by
    by_cases h1 : NE.card = 1
    · obtain ⟨z, hz⟩ := Finset.card_pos.mp (show 0 < ((C1OrderedEvenMatching.evenVerts B).erase v₁).card by omega)
      refine ⟨z, hz, fun w hw => Or.inl ?_⟩
      obtain ⟨x, hx⟩ := Finset.card_eq_one.mp h1
      have h1' : w = x := Finset.mem_singleton.mp (hx ▸ hw)
      have h2' : v₁ = x := Finset.mem_singleton.mp (hx ▸ hv1_NE)
      exact h1'.trans h2'.symm
    · have hNE2 : NE.card = 2 := by
        have hpos : 1 ≤ NE.card := hNE_pos
        have hle2 : NE.card ≤ 2 := hNE_le2
        omega
      have her1 : (NE.erase v₁).card = 1 := by rw [Finset.card_erase_of_mem hv1_NE, hNE2]
      obtain ⟨v₂, hv2_eq⟩ := Finset.card_eq_one.mp her1
      have hv2_m : v₂ ∈ NE.erase v₁ := by rw [hv2_eq]; simp
      have hv2_ne1 : v₂ ≠ v₁ := (Finset.mem_erase.mp hv2_m).1
      have hv2_NE : v₂ ∈ NE := Finset.mem_of_mem_erase hv2_m
      have hv2_er : v₂ ∈ (C1OrderedEvenMatching.evenVerts B).erase v₁ :=
        Finset.mem_erase.mpr ⟨hv2_ne1, Finset.mem_filter.mpr ⟨Finset.mem_univ v₂, (Finset.mem_filter.mp hv2_NE).2⟩⟩
      refine ⟨v₂, hv2_er, fun w hw => ?_⟩
      by_cases hw1 : w = v₁
      · exact Or.inl hw1
      · right; exact Finset.mem_singleton.mp (hv2_eq ▸ Finset.mem_erase.mpr ⟨hw1, hw⟩)
  obtain ⟨v₂, hv2_er, hNE_sub12⟩ := hex_v2
  have h3_VE : (((C1OrderedEvenMatching.evenVerts B).erase v₁).erase v₂).card = 3 := by
    rw [Finset.card_erase_of_mem hv2_er, h4_VE]
  obtain ⟨v₃, v₄, v₅, h34, h35, h45, h3_eq⟩ := Finset.card_eq_three.mp h3_VE
  have hv21 : v₂ ≠ v₁ := (Finset.mem_erase.mp hv2_er).1
  have hv3_m : v₃ ∈ ((C1OrderedEvenMatching.evenVerts B).erase v₁).erase v₂ := by rw [h3_eq]; simp
  have hv4_m : v₄ ∈ ((C1OrderedEvenMatching.evenVerts B).erase v₁).erase v₂ := by rw [h3_eq]; simp
  have hv5_m : v₅ ∈ ((C1OrderedEvenMatching.evenVerts B).erase v₁).erase v₂ := by rw [h3_eq]; simp
  have h23 : v₂ ≠ v₃ := (Finset.mem_erase.mp hv3_m).1.symm
  have h24 : v₂ ≠ v₄ := (Finset.mem_erase.mp hv4_m).1.symm
  have h25 : v₂ ≠ v₅ := (Finset.mem_erase.mp hv5_m).1.symm
  have h13 : v₁ ≠ v₃ := (Finset.mem_erase.mp (Finset.mem_erase.mp hv3_m).2).1.symm
  have h14 : v₁ ≠ v₄ := (Finset.mem_erase.mp (Finset.mem_erase.mp hv4_m).2).1.symm
  have h15 : v₁ ≠ v₅ := (Finset.mem_erase.mp (Finset.mem_erase.mp hv5_m).2).1.symm
  have hVE_eq : C1OrderedEvenMatching.evenVerts B = {v₁, v₂, v₃, v₄, v₅} := by
    rw [← Finset.insert_erase hv1_VE, ← Finset.insert_erase hv2_er, h3_eq]
  -- Form `B' := pendantGraph B u` and `H' := delEdges B' {s(some u, some v₁)}`!
  let B' := pendantGraph B u
  have hB1_conn : (delEdges B {s(u, v₁)}).Connected := connected_delSingleEdge_of_twoConnected h2c huv1
  let H' := delEdges B' {s(some u, some v₁)}
  have hH'_eq : H' = pendantGraph (delEdges B {s(u, v₁)}) u := by
    ext x y; cases x <;> cases y <;> simp [H', B', pendantGraph, delEdges]
  have hH'_conn : H'.Connected := by rw [hH'_eq]; exact pendantGraph_connected hB1_conn u
  have heven' : Even (Fintype.card (Option W)) := by
    rw [Fintype.card_option]; rcases hodd with ⟨k, hk⟩; exact ⟨k + 1, by omega⟩
  have hB'adj : B'.Adj (some u) (some v₁) := huv1
  obtain ⟨hdH'u, hdH'1, hdH'o⟩ := degree_delSingle B' hB'adj
  change H'.degree (some u) + 1 = B'.degree (some u) at hdH'u
  change H'.degree (some v₁) + 1 = B'.degree (some v₁) at hdH'1
  change ∀ z : Option W, z ≠ some u → z ≠ some v₁ → H'.degree z = B'.degree z at hdH'o
  have hu_oddH' : Odd (H'.degree (some u)) := by
    rw [pendantGraph_degree_some_y B u] at hdH'u; rcases hu_odd with ⟨k, hk⟩; exact ⟨k, by omega⟩
  have hv1_oddH' : Odd (H'.degree (some v₁)) := by
    rw [pendantGraph_degree_some_ne B huv1.ne.symm] at hdH'1; rcases hv1_ev with ⟨k, hk⟩; exact ⟨k - 1, by omega⟩
  have hnone_oddH' : Odd (H'.degree none) := by
    rw [hdH'o none (by simp) (by simp), pendantGraph_degree_none B u]; exact ⟨0, rfl⟩
  have hVE_H' : C1OrderedEvenMatching.evenVerts H' = {some v₂, some v₃, some v₄, some v₅} := by
    ext z
    simp only [C1OrderedEvenMatching.evenVerts, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_singleton]
    cases z with
    | none => simp [Nat.not_even_iff_odd.mpr hnone_oddH']
    | some w =>
      by_cases hwu : w = u
      · subst w
        have hu_notVE : u ∉ ({v₁, v₂, v₃, v₄, v₅} : Finset W) := by
          rw [← hVE_eq]; simp [C1OrderedEvenMatching.evenVerts, Nat.not_even_iff_odd.mpr hu_odd]
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hu_notVE
        simp [Nat.not_even_iff_odd.mpr hu_oddH', hu_notVE.2.1, hu_notVE.2.2.1, hu_notVE.2.2.2.1, hu_notVE.2.2.2.2]
      · by_cases hw1 : w = v₁
        · subst w; simp [Nat.not_even_iff_odd.mpr hv1_oddH', hv21.symm, h13, h14, h15]
        · rw [hdH'o (some w) (by simp [hwu]) (by simp [hw1]), pendantGraph_degree_some_ne B hwu]
          have hEv : Even (B.degree w) ↔ w ∈ C1OrderedEvenMatching.evenVerts B := by
            simp [C1OrderedEvenMatching.evenVerts]
          rw [hEv, hVE_eq]; simp [hw1]
  -- Apply `clean_even_g4_at_v_of_connected` to `H'` at `v = some v₂`!
  obtain ⟨L_H', hclH', hlenH', hecH'_2⟩ := clean_even_g4_at_v_of_connected H' heven' hH'_conn
    (by simp [h23]) (by simp [h24]) (by simp [h25]) (by simp [h34]) (by simp [h35]) (by simp [h45]) hVE_H'
  have hS'_le2 : 2 * (evenSupport H' L_H').card ≤ 4 := by
    have h4 : (C1OrderedEvenMatching.evenVerts H').card = 4 := by
      rw [hVE_H', Finset.card_insert_of_notMem (by simp [h23, h24, h25]),
        Finset.card_insert_of_notMem (by simp [h34, h35]), Finset.card_pair (by simp [h45])]
    exact h4 ▸ two_mul_evenSupport_le_of_clean_len heven' hclH' hlenH'
  -- Map `L_H'` into `B'` and absorb `s(some u, some v₁)` at `(p = some u, y = some v₁)`!
  have hle' : H' ≤ B' := delEdges_le B' _
  let Lm' : List (PathPiece B') := L_H'.map (PathPiece.map (homLe hle') (homLe_injective hle'))
  have hLm'_pd : PairwiseEdgeDisj Lm' := hclH'.1.1.map _ _
  have hLm'_ec : ∀ z, endCount Lm' z = endCount L_H' z :=
    fun z => endCount_map_apply (homLe hle') (homLe_injective hle') L_H' z
  have hLm'_u : edgeUnion Lm' = H'.edgeSet := by
    rw [edgeUnion_map, hclH'.1.2]
    ext e; simp only [Set.mem_image]
    constructor
    · rintro ⟨e₀, he₀, rfl⟩; induction e₀ using Sym2.ind with | _ a b => exact he₀
    · intro he; induction e using Sym2.ind with | _ a b => exact ⟨s(a, b), he, rfl⟩
  have hnb_pos : ∀ z : Option W, H'.Adj (some u) z → 1 ≤ endCount Lm' z := by
    intro z hz
    rw [hLm'_ec z]
    cases z with
    | none => rw [hclH'.2.1 none hnone_oddH']
    | some w =>
      have hw_ne_u : w ≠ u := fun h => hz.1.ne (congrArg Option.some h.symm)
      have hw_ne_1 : w ≠ v₁ := fun h => hz.2 (by subst h; rfl)
      by_cases hw_odd : Odd (B.degree w)
      · have hw_oddH' : Odd (H'.degree (some w)) := by
          rw [hdH'o (some w) (by simp [hw_ne_u]) (by simp [hw_ne_1]),
            pendantGraph_degree_some_ne B hw_ne_u]; exact hw_odd
        rw [hclH'.2.1 (some w) hw_oddH']
      · have hw_ev : Even (B.degree w) := Nat.not_odd_iff_even.mp hw_odd
        have hw_NE : w ∈ NE := Finset.mem_filter.mpr ⟨(mem_neighborFinset B u w).mpr hz.1, hw_ev⟩
        have hw_eq2 : w = v₂ := (hNE_sub12 w hw_NE).resolve_left hw_ne_1
        subst hw_eq2; omega
  obtain ⟨L', _, hL'_pd, hL'_u, hL'_u_ec, hL'_v1_ec, hL'_other⟩ :=
    local_absorb_uncovered_edge_of_sub Lm' hLm'_pd hLm'_u (some u) (some v₁) hB'adj
      (fun h => h.2 rfl) (by rw [hLm'_ec, hclH'.2.1 (some v₁) hv1_oddH']) hnb_pos
  have hL'_u_B' : edgeUnion L' = B'.edgeSet := by
    rw [hL'_u, delEdges_edgeSet]
    ext e; simp only [Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff]
    constructor
    · rintro (rfl | ⟨he, _⟩); exact hB'adj; exact he
    · intro he; by_cases h : e = s(some u, some v₁); exact Or.inl h; exact Or.inr ⟨he, h⟩
  have hL'_ec_u : endCount L' (some u) = 2 := by
    rw [hL'_u_ec, hLm'_ec, hclH'.2.1 (some u) hu_oddH']
  have hL'_ec_v1 : endCount L' (some v₁) = 0 := by
    rw [hLm'_ec, hclH'.2.1 (some v₁) hv1_oddH'] at hL'_v1_ec; omega
  -- Project `L'` down to `B`!
  obtain ⟨L, hdecL, hecu_shift, hec_ne⟩ := pendantGraph_project_decomp B u ⟨hL'_pd, hL'_u_B'⟩
  have hu_notVE : u ∉ C1OrderedEvenMatching.evenVerts B := by
    simp [C1OrderedEvenMatching.evenVerts, Nat.not_even_iff_odd.mpr hu_odd]
  refine ⟨L, hdecL, by omega, ?_, ?_⟩
  · intro w hw_odd hwu
    have hw1 : w ≠ v₁ := fun h => (Nat.not_even_iff_odd.mpr hw_odd) (h ▸ hv1_ev)
    rw [hec_ne w hwu, hL'_other (some w) (by simp [hwu]) (by simp [hw1]), hLm'_ec]
    exact hclH'.2.1 (some w) (by rw [hdH'o (some w) (by simp [hwu]) (by simp [hw1]),
      pendantGraph_degree_some_ne B hwu]; exact hw_odd)
  · have hsum_eq : ∑ v ∈ C1OrderedEvenMatching.evenVerts B, endCount L v =
        endCount L v₁ + ∑ v ∈ ({v₂, v₃, v₄, v₅} : Finset W), endCount L v := by
      rw [hVE_eq, Finset.sum_insert (by simp [hv21.symm, h13, h14, h15])]
    rw [hsum_eq, hec_ne v₁ huv1.ne.symm, hL'_ec_v1, zero_add]
    have h4_eq : ∑ v ∈ ({v₂, v₃, v₄, v₅} : Finset W), endCount L v =
        ∑ z ∈ C1OrderedEvenMatching.evenVerts H', endCount L_H' z := by
      rw [hVE_H']
      have himg : ({some v₂, some v₃, some v₄, some v₅} : Finset (Option W)) =
          ({v₂, v₃, v₄, v₅} : Finset W).image Option.some := by ext z; simp
      rw [himg, Finset.sum_image (fun _ _ _ _ h => Option.some.inj h)]
      refine Finset.sum_congr rfl (fun v hv => ?_)
      have hvu : v ≠ u := fun h => hu_notVE (by
        rw [hVE_eq, ← h]; simp only [Finset.mem_insert, Finset.mem_singleton] at hv ⊢; exact Or.inr hv)
      have hv1' : v ≠ v₁ := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl | rfl | rfl; exact hv21; exact h13.symm; exact h14.symm; exact h15.symm
      rw [hec_ne v hvu, hL'_other (some v) (by simp [hvu]) (by simp [hv1']), hLm'_ec]
    rw [h4_eq]
    have hsubS : evenSupport H' L_H' ⊆ C1OrderedEvenMatching.evenVerts H' := fun z hz =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ z, (mem_evenSupport.mp hz).1⟩
    rw [← Finset.sum_sdiff hsubS]
    have hz : ∑ z ∈ C1OrderedEvenMatching.evenVerts H' \ evenSupport H' L_H', endCount L_H' z = 0 := by
      refine Finset.sum_eq_zero (fun z hz => ?_)
      have hz_ev : Even (H'.degree z) := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hz).1).2
      rcases hclH'.2.2 z hz_ev with h0 | h2
      · exact h0
      · exact absurd (mem_evenSupport.mpr ⟨hz_ev, h2⟩) (Finset.mem_sdiff.mp hz).2
    have h2s : ∑ z ∈ evenSupport H' L_H', endCount L_H' z = 2 * (evenSupport H' L_H').card := by
      rw [Finset.sum_congr rfl (fun z hz => (mem_evenSupport.mp hz).2), Finset.sum_const, smul_eq_mul, mul_comm]
    omega

/-- Helper: exact star-deletion + surplus absorption when `u ∈ V_O(B)` has `3 ≤ |N_E(u)| ≤ 5`! -/
private theorem decomp_card5_at_odd_k345 {W : Type*} [Fintype W] [DecidableEq W]
    (B : SimpleGraph W) [DecidableRel B.Adj]
    (hg5 : (C1OrderedEvenMatching.evenVerts B).card = 5)
    {u : W} (hu_odd : Odd (B.degree u))
    (hNE_ge3 : 3 ≤ ((B.neighborFinset u).filter (fun v => Even (B.degree v))).card) :
    ∃ L : List (PathPiece B),
      IsPathListDecomp B L ∧
      endCount L u ≤ 3 ∧
      (∀ w : W, Odd (B.degree w) → w ≠ u → endCount L w = 1) ∧
      ∑ v ∈ C1OrderedEvenMatching.evenVerts B, endCount L v ≤ 4 := by
  classical
  let NE := (B.neighborFinset u).filter (fun v => Even (B.degree v))
  have hNE_sub_VE : NE ⊆ C1OrderedEvenMatching.evenVerts B := fun v hv =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ v, (Finset.mem_filter.mp hv).2⟩
  have hNE_le5 : NE.card ≤ 5 := (Finset.card_le_card hNE_sub_VE).trans (le_of_eq hg5)
  have hNE_adj : ∀ v ∈ NE, B.Adj u v := fun v hv => (mem_neighborFinset B u v).mp (Finset.mem_filter.mp hv).1
  have hu_notNE : u ∉ NE := fun hm => (hNE_adj u hm).ne rfl
  let S := starEdges u NE
  let H := delEdges B S
  obtain ⟨hdu, hdv, hdo⟩ := degree_delStar_finset B u NE hNE_adj
  change H.degree u + NE.card = B.degree u at hdu
  change ∀ v ∈ NE, H.degree v + 1 = B.degree v at hdv
  change ∀ z : W, z ≠ u → z ∉ NE → H.degree z = B.degree z at hdo
  have hNE_oddH : ∀ v ∈ NE, Odd (H.degree v) := fun v hv => by
    have hv_ev : Even (B.degree v) := (Finset.mem_filter.mp hv).2
    have h1 := hdv v hv; rcases hv_ev with ⟨k, hk⟩; exact ⟨k - 1, by omega⟩
  have hother_oddH : ∀ w : W, Odd (B.degree w) → w ≠ u → Odd (H.degree w) := fun w hw hwu => by
    have hw_notNE : w ∉ NE := fun hm => (Nat.not_even_iff_odd.mpr hw) (Finset.mem_filter.mp hm).2
    rw [hdo w hwu hw_notNE]; exact hw
  have hH_nb_odd : ∀ z : W, H.Adj u z → Odd (H.degree z) := by
    intro z hz
    have hzu : z ≠ u := hz.1.ne.symm
    have hz_notNE : z ∉ NE := fun hm => hz.2 ⟨z, hm, rfl⟩
    have hz_oddB : Odd (B.degree z) := by
      rw [← Nat.not_even_iff_odd]; intro hev
      exact hz_notNE (Finset.mem_filter.mpr ⟨(mem_neighborFinset B u z).mpr hz.1, hev⟩)
    exact hother_oddH z hz_oddB hzu
  -- Common absorption step: starting from a clean `L₀` of `H` with `e(z) = 1` on `NE` and `Z_u = ∅`!
  have habsorb_step : ∀ (L : List (PathPiece B)) (T : Finset W),
      PairwiseEdgeDisj L →
      T ⊆ NE →
      edgeUnion L = B.edgeSet \ starEdges u T →
      (∀ v ∈ T, endCount L v = 1) →
      (∀ v ∈ NE \ T, endCount L v = 0) →
      (∀ w : W, Odd (B.degree w) → w ≠ u → endCount L w = 1) →
      (NE \ T).card < T.card →
      ∃ v ∈ T, ∃ L' : List (PathPiece B),
        PairwiseEdgeDisj L' ∧
        edgeUnion L' = B.edgeSet \ starEdges u (T.erase v) ∧
        endCount L' u = endCount L u + 1 ∧
        endCount L' v = 0 ∧
        (∀ z : W, z ≠ u → z ≠ v → endCount L' z = endCount L z) := by
    intro L T hpd hT_sub huL hT1 hNT0 hO1 hlt
    have hZ_sub : Finset.univ.filter (fun z : W => B.Adj u z ∧ endCount L z = 0) ⊆ NE \ T := by
      intro z hz
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
      have hzu : z ≠ u := hz.1.ne.symm
      by_cases hzNE : z ∈ NE
      · refine Finset.mem_sdiff.mpr ⟨hzNE, fun hzT => ?_⟩
        have := hT1 z hzT; omega
      · exfalso
        have hz_odd : Odd (B.degree z) := by
          rw [← Nat.not_even_iff_odd]; intro hev
          exact hzNE (Finset.mem_filter.mpr ⟨(mem_neighborFinset B u z).mpr hz.1, hev⟩)
        have := hO1 z hz_odd hzu; omega
    have hsurp : (Finset.univ.filter (fun z : W => B.Adj u z ∧ endCount L z = 0)).card <
        ∑ y ∈ T, endCount L y := by
      have h1 := Finset.card_le_card hZ_sub
      have h2 : ∑ y ∈ T, endCount L y = T.card := by
        rw [Finset.sum_congr rfl hT1, Finset.sum_const, smul_eq_mul, mul_one]
      omega
    obtain ⟨v, hvT, L', _, hpd', huL', hecu', hecv', heco'⟩ :=
      absorb_one_of_set_of_nb_surplus L hpd u T (fun y hy => hNE_adj y (hT_sub hy))
        (fun y hy => by rw [huL, Set.mem_sdiff]; intro h; exact h.2 ⟨y, hy, rfl⟩) hsurp
    have hv_ec1 : endCount L v = 1 := hT1 v hvT
    refine ⟨v, hvT, L', hpd', ?_, hecu', by omega, heco'⟩
    rw [huL', huL]
    ext e; simp only [Set.mem_insert_iff, Set.mem_sdiff, starEdges, Set.mem_ofPred_eq, Finset.mem_erase]
    constructor
    · rintro (rfl | ⟨heB, hnotT⟩)
      · refine ⟨hNE_adj v (hT_sub hvT), ?_⟩
        rintro ⟨w, ⟨hwv, hwT⟩, heq⟩
        rw [Sym2.eq_iff] at heq
        rcases heq with ⟨_, h2⟩ | ⟨h1, _⟩
        · exact hwv h2.symm
        · exact (hNE_adj w (hT_sub hwT)).ne h1
      · exact ⟨heB, fun ⟨w, ⟨_, hwT⟩, heq⟩ => hnotT ⟨w, hwT, heq⟩⟩
    · rintro ⟨heB, hnotE⟩
      by_cases hev : e = s(u, v)
      · exact Or.inl hev
      · refine Or.inr ⟨heB, ?_⟩
        rintro ⟨w, hwT, rfl⟩
        have hwv : w ≠ v := fun h => hev (by subst h; rfl)
        exact hnotE ⟨w, ⟨hwv, hwT⟩, rfl⟩
  -- Helper: map clean `L_H` of `H` to `B`
  have hmap_H : ∀ (L_H : List (PathPiece H)), IsCleanDecomp H L_H →
      ∃ L₀ : List (PathPiece B), PairwiseEdgeDisj L₀ ∧ edgeUnion L₀ = B.edgeSet \ starEdges u NE ∧
        (∀ z, endCount L₀ z = endCount L_H z) := by
    intro L_H hclH
    have hle : H ≤ B := delEdges_le B S
    let L₀ := L_H.map (PathPiece.map (homLe hle) (homLe_injective hle))
    refine ⟨L₀, hclH.1.1.map _ _, ?_, fun z => endCount_map_apply (homLe hle) (homLe_injective hle) L_H z⟩
    rw [edgeUnion_map, hclH.1.2, delEdges_edgeSet]
    ext e; simp only [Set.mem_image]
    constructor
    · rintro ⟨e₀, he₀, rfl⟩; induction e₀ using Sym2.ind with | _ a b => exact he₀
    · intro he; induction e using Sym2.ind with | _ a b => exact ⟨s(a, b), he, rfl⟩
  -- Split on `NE.card = 3 ∨ NE.card = 4 ∨ NE.card = 5`!
  have hcases : NE.card = 3 ∨ NE.card = 4 ∨ NE.card = 5 := by dsimp only [NE] at hNE_ge3 hNE_le5 ⊢; omega
  rcases hcases with h3 | h4 | h5
  · -- **Case `|NE| = 3`:** `V_E(H) = {u, v₄, v₅}` (`u ≁ v₄, v₅` ⇒ `IsEvenForest H`), absorb 2, prepend 1!
    have hrem2 : (C1OrderedEvenMatching.evenVerts B \ NE).card = 2 := by
      rw [Finset.card_sdiff_of_subset hNE_sub_VE, hg5, h3]
    obtain ⟨v₄, v₅, h45, hrem_eq⟩ := Finset.card_eq_two.mp hrem2
    have hu_evH : Even (H.degree u) := by rcases hu_odd with ⟨k, hk⟩; exact ⟨k - 1, by omega⟩
    have hv4_m : v₄ ∈ C1OrderedEvenMatching.evenVerts B \ NE := by rw [hrem_eq]; simp
    have hv5_m : v₅ ∈ C1OrderedEvenMatching.evenVerts B \ NE := by rw [hrem_eq]; simp
    have hu4 : u ≠ v₄ := fun h => (Nat.not_even_iff_odd.mpr hu_odd) (h ▸ (Finset.mem_filter.mp (Finset.mem_sdiff.mp hv4_m).1).2)
    have hu5 : u ≠ v₅ := fun h => (Nat.not_even_iff_odd.mpr hu_odd) (h ▸ (Finset.mem_filter.mp (Finset.mem_sdiff.mp hv5_m).1).2)
    have hVE_H : C1OrderedEvenMatching.evenVerts H = {u, v₄, v₅} := by
      ext z; simp only [C1OrderedEvenMatching.evenVerts, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_insert, Finset.mem_singleton]
      by_cases hzu : z = u
      · subst z; simp [hu_evH]
      · by_cases hzNE : z ∈ NE
        · have hz4 : z ≠ v₄ := fun h => (Finset.mem_sdiff.mp hv4_m).2 (h ▸ hzNE)
          have hz5 : z ≠ v₅ := fun h => (Finset.mem_sdiff.mp hv5_m).2 (h ▸ hzNE)
          simp [Nat.not_even_iff_odd.mpr (hNE_oddH z hzNE), hzu, hz4, hz5]
        · rw [hdo z hzu hzNE]
          constructor
          · intro hz_ev
            have hm : z ∈ C1OrderedEvenMatching.evenVerts B \ NE :=
              Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ z, hz_ev⟩, hzNE⟩
            rw [hrem_eq] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
            exact Or.inr hm
          · rintro (rfl | rfl | rfl)
            · exact absurd rfl hzu
            · exact (Finset.mem_filter.mp (Finset.mem_sdiff.mp hv4_m).1).2
            · exact (Finset.mem_filter.mp (Finset.mem_sdiff.mp hv5_m).1).2
    -- `u` is isolated in `H[V_E(H)]` ⇒ `IsEvenForest H`!
    have hforH : IsEvenForest H := by
      have hedge45 : ∀ x y : W, (evenSubgraph H).Adj x y → (x = v₄ ∧ y = v₅) ∨ (x = v₅ ∧ y = v₄) := by
        intro x y hxy
        have hx : x ∈ ({u, v₄, v₅} : Finset W) := hVE_H ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ x, hxy.2.1⟩
        have hy : y ∈ ({u, v₄, v₅} : Finset W) := hVE_H ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ y, hxy.2.2⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
        rcases hx with rfl | rfl | rfl
        · exact absurd hxy.2.2 (Nat.not_even_iff_odd.mpr (hH_nb_odd y hxy.1))
        · rcases hy with rfl | rfl | rfl
          · exact absurd hxy.2.1 (Nat.not_even_iff_odd.mpr (hH_nb_odd x hxy.1.symm))
          · exact absurd hxy.1 (H.loopless.irrefl _)
          · exact Or.inl ⟨rfl, rfl⟩
        · rcases hy with rfl | rfl | rfl
          · exact absurd hxy.2.1 (Nat.not_even_iff_odd.mpr (hH_nb_odd x hxy.1.symm))
          · exact Or.inr ⟨rfl, rfl⟩
          · exact absurd hxy.1 (H.loopless.irrefl _)
      intro v p hp
      have hge3 : 3 ≤ p.length := hp.three_le_length
      have h01 := hedge45 _ _ (p.adj_getVert_succ (show 0 < p.length by omega))
      have h12 := hedge45 _ _ (p.adj_getVert_succ (show 1 < p.length by omega))
      have hnd := hp.support_nodup
      have h02 : p.getVert 0 = p.getVert 2 := by
        rcases h01 with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> rcases h12 with ⟨h1', h2⟩ | ⟨h1', h2⟩ <;>
          first | exact absurd (h1.symm.trans h1') h45 | exact absurd (h1.symm.trans h1') h45.symm | exact h0.trans h2.symm
      have htail_get : ∀ i : ℕ, (hi : i < p.length) →
          p.support.tail[i]'(by rw [List.length_tail, Walk.length_support]; omega) = p.getVert (i + 1) := by
        intro i hi; rw [List.getElem_tail, Walk.getVert_eq_support_getElem p (by omega)]
      have hget0 : p.getVert 0 = p.getVert p.length := by rw [Walk.getVert_zero, Walk.getVert_length]
      have heq : p.getVert (1 + 1) = p.getVert ((p.length - 1) + 1) := by
        rw [show p.length - 1 + 1 = p.length by omega, ← hget0, ← h02]
      have hne : (1 : ℕ) ≠ p.length - 1 := by omega
      have hlt1 : 1 < p.support.tail.length := by rw [List.length_tail, Walk.length_support]; omega
      have hlt2 : p.length - 1 < p.support.tail.length := by rw [List.length_tail, Walk.length_support]; omega
      exact hne (Fin.mk.inj ((List.nodup_iff_injective_getElem.mp hnd) (a₁ := ⟨1, hlt1⟩) (a₂ := ⟨p.length - 1, hlt2⟩)
        (by simpa only [htail_get 1 (by omega), htail_get (p.length - 1) (by omega)] using heq)))
    obtain ⟨L_H, hclH, hhalfH⟩ := halfClean_of_evenForest H hforH {u, v₄, v₅} (fun z hz => by
      have hm : z ∈ C1OrderedEvenMatching.evenVerts H := by rw [hVE_H]; exact hz
      exact (Finset.mem_filter.mp hm).2)
    have hcard3 : ({u, v₄, v₅} : Finset W).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hu4, hu5]), Finset.card_pair h45]
    -- Either `u ∉ evenSupport H L_H` (`e(u) = 0`, `e(v₄) + e(v₅) ≤ 2`), OR `u ∈ evenSupport` (`e(u) = 2`, `e(v₄) = e(v₅) = 0`)!
    -- Wait: in EITHER case, let's check both!
    have hS3_le1 : (({u, v₄, v₅} : Finset W) ∩ evenSupport H L_H).card ≤ 1 := by omega
    obtain ⟨L₀, hpd0, hu0, hec0⟩ := hmap_H L_H hclH
    -- Absorb step 1 from `T₀ = NE` (`|NE \ NE| = 0 < 3`):
    obtain ⟨a₁, ha1, L₁, hpd1, hu1, hecu1, heca1, heco1⟩ :=
      habsorb_step L₀ NE hpd0 (Finset.Subset.refl _) hu0
        (fun v hv => by rw [hec0, hclH.2.1 v (hNE_oddH v hv)]) (by simp)
        (fun w hw hwu => by rw [hec0, hclH.2.1 w (hother_oddH w hw hwu)]) (by simp [h3])
    -- Absorb step 2 from `T₁ = NE.erase a₁` (`|NE \ T₁| = 1 < 2`):
    have hT1_card : (NE.erase a₁).card = 2 := by rw [Finset.card_erase_of_mem ha1, h3]
    have hNT1_eq : NE \ (NE.erase a₁) = {a₁} := by
      ext z; simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_singleton]
      constructor
      · rintro ⟨hz, hnot⟩; by_contra hne; exact hnot ⟨hne, hz⟩
      · rintro rfl; exact ⟨ha1, fun h => h.1 rfl⟩
    obtain ⟨a₂, ha2, L₂, hpd2, hu2, hecu2, heca2, heco2⟩ :=
      habsorb_step L₁ (NE.erase a₁) hpd1 (Finset.erase_subset a₁ NE) hu1
        (fun v hv => by rw [heco1 v (fun h => hu_notNE (h ▸ Finset.mem_of_mem_erase hv)) (Finset.ne_of_mem_erase hv),
          hec0, hclH.2.1 v (hNE_oddH v (Finset.mem_of_mem_erase hv))])
        (fun v hv => by rw [hNT1_eq, Finset.mem_singleton] at hv; subst v; exact heca1)
        (fun w hw hwu => by
          have hwa1 : w ≠ a₁ := fun h => (Nat.not_even_iff_odd.mpr hw) (h ▸ (Finset.mem_filter.mp ha1).2)
          rw [heco1 w hwu hwa1, hec0, hclH.2.1 w (hother_oddH w hw hwu)])
        (by rw [hNT1_eq, Finset.card_singleton, hT1_card]; omega)
    have hT2_card : ((NE.erase a₁).erase a₂).card = 1 := by rw [Finset.card_erase_of_mem ha2, hT1_card]
    obtain ⟨a₃, ha3_eq⟩ := Finset.card_eq_one.mp hT2_card
    have ha3_m : a₃ ∈ (NE.erase a₁).erase a₂ := by rw [ha3_eq]; simp
    have ha3_ne2 : a₃ ≠ a₂ := (Finset.mem_erase.mp ha3_m).1
    have ha3_ne1 : a₃ ≠ a₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp ha3_m).2).1
    have ha3_NE : a₃ ∈ NE := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase ha3_m)
    have ha2_ne1 : a₂ ≠ a₁ := (Finset.mem_erase.mp ha2).1
    have ha2_NE : a₂ ∈ NE := Finset.mem_of_mem_erase ha2
    have hNE_eq3 : NE = {a₁, a₂, a₃} := by rw [← Finset.insert_erase ha1, ← Finset.insert_erase ha2, ha3_eq]
    -- Wait: check if `endCount L_H u = 0` vs `endCount L_H u = 2`!
    rcases hclH.2.2 u hu_evH with hecu0 | hecu0
    · -- `endCount L_H u = 0`! Prepend `[u, a₃]` to `L₂` → `e(u) = 3, e(a₁)=e(a₂)=0, e(a₃)=2, e(v₄)+e(v₅) ≤ 2`!
      have hnot3 : s(u, a₃) ∉ edgeUnion L₂ := by rw [hu2]; simp [starEdges, ha3_eq]
      let P₃ : PathPiece B := ⟨u, a₃, Walk.cons (hNE_adj a₃ ha3_NE) Walk.nil,
        Walk.IsPath.cons Walk.IsPath.nil (by simp [(hNE_adj a₃ ha3_NE).ne]), (hNE_adj a₃ ha3_NE).ne⟩
      obtain ⟨hpd3, hu3, hec3⟩ := prepend_edge_step L₂ hpd2 (hNE_adj a₃ ha3_NE) hnot3
      refine ⟨P₃ :: L₂, ⟨hpd3, ?_⟩, ?_, ?_, ?_⟩
      · rw [hu3, hu2]; ext e; simp only [Set.mem_insert_iff, Set.mem_sdiff, starEdges, Set.mem_ofPred_eq, ha3_eq,
          Finset.mem_singleton, exists_eq_left]
        constructor
        · rintro (rfl | ⟨heB, _⟩); exact hNE_adj a₃ ha3_NE; exact heB
        · intro heB; by_cases h : e = s(u, a₃); exact Or.inl h; exact Or.inr ⟨heB, h⟩
      · rw [hec3 u, if_pos (Or.inl rfl), hecu2, hecu1, hec0, hecu0]
      · intro w hw hwu
        have hwa3 : w ≠ a₃ := fun h => (Nat.not_even_iff_odd.mpr hw) (h ▸ (Finset.mem_filter.mp ha3_NE).2)
        have hwa2 : w ≠ a₂ := fun h => (Nat.not_even_iff_odd.mpr hw) (h ▸ (Finset.mem_filter.mp ha2_NE).2)
        have hwa1 : w ≠ a₁ := fun h => (Nat.not_even_iff_odd.mpr hw) (h ▸ (Finset.mem_filter.mp ha1).2)
        rw [hec3 w, if_neg (not_or.mpr ⟨hwu, hwa3⟩), zero_add, heco2 w hwu hwa2, heco1 w hwu hwa1, hec0,
          hclH.2.1 w (hother_oddH w hw hwu)]
      · have hVE_split : C1OrderedEvenMatching.evenVerts B = {a₁, a₂, a₃} ∪ {v₄, v₅} := by
          rw [← hNE_eq3, ← hrem_eq, Finset.union_sdiff_of_subset hNE_sub_VE]
        have hdisj : Disjoint ({a₁, a₂, a₃} : Finset W) ({v₄, v₅} : Finset W) := by
          rw [← hNE_eq3, ← hrem_eq]; exact Finset.disjoint_sdiff
        rw [hVE_split, Finset.sum_union hdisj,
          Finset.sum_insert (by simp [ha2_ne1.symm, ha3_ne1.symm]), Finset.sum_pair ha3_ne2.symm,
          Finset.sum_pair h45]
        have he1 : endCount (P₃ :: L₂) a₁ = 0 := by
          rw [hec3 a₁, if_neg (not_or.mpr ⟨(hNE_adj a₁ ha1).ne.symm, ha3_ne1.symm⟩), zero_add,
            heco2 a₁ (hNE_adj a₁ ha1).ne.symm ha2_ne1.symm, heca1]
        have he2 : endCount (P₃ :: L₂) a₂ = 0 := by
          rw [hec3 a₂, if_neg (not_or.mpr ⟨(hNE_adj a₂ ha2_NE).ne.symm, ha3_ne2.symm⟩), zero_add, heca2]
        have he3 : endCount (P₃ :: L₂) a₃ = 2 := by
          rw [hec3 a₃, if_pos (Or.inr rfl), heco2 a₃ (hNE_adj a₃ ha3_NE).ne.symm ha3_ne2,
            heco1 a₃ (hNE_adj a₃ ha3_NE).ne.symm ha3_ne1, hec0, hclH.2.1 a₃ (hNE_oddH a₃ ha3_NE)]
        have hv4_notNE : v₄ ∉ NE := (Finset.mem_sdiff.mp hv4_m).2
        have hv5_notNE : v₅ ∉ NE := (Finset.mem_sdiff.mp hv5_m).2
        have he4 : endCount (P₃ :: L₂) v₄ = endCount L_H v₄ := by
          rw [hec3 v₄, if_neg (not_or.mpr ⟨hu4.symm, fun (h : v₄ = a₃) => hv4_notNE (h ▸ ha3_NE)⟩), zero_add,
            heco2 v₄ hu4.symm (fun (h : v₄ = a₂) => hv4_notNE (h ▸ ha2_NE)),
            heco1 v₄ hu4.symm (fun (h : v₄ = a₁) => hv4_notNE (h ▸ ha1)), hec0]
        have he5 : endCount (P₃ :: L₂) v₅ = endCount L_H v₅ := by
          rw [hec3 v₅, if_neg (not_or.mpr ⟨hu5.symm, fun (h : v₅ = a₃) => hv5_notNE (h ▸ ha3_NE)⟩), zero_add,
            heco2 v₅ hu5.symm (fun (h : v₅ = a₂) => hv5_notNE (h ▸ ha2_NE)),
            heco1 v₅ hu5.symm (fun (h : v₅ = a₁) => hv5_notNE (h ▸ ha1)), hec0]
        have hv4_evH : Even (H.degree v₄) := by
          rw [hdo v₄ hu4.symm hv4_notNE]; exact (Finset.mem_filter.mp (Finset.mem_sdiff.mp hv4_m).1).2
        have hv5_evH : Even (H.degree v₅) := by
          rw [hdo v₅ hu5.symm hv5_notNE]; exact (Finset.mem_filter.mp (Finset.mem_sdiff.mp hv5_m).1).2
        have h45_le2 : endCount L_H v₄ + endCount L_H v₅ ≤ 2 := by
          rcases hclH.2.2 v₄ hv4_evH with h40 | h42 <;> rcases hclH.2.2 v₅ hv5_evH with h50 | h52
          · omega
          · omega
          · omega
          · exfalso
            have hsub2 : ({v₄, v₅} : Finset W) ⊆ ({u, v₄, v₅} : Finset W) ∩ evenSupport H L_H := by
              intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz with rfl | rfl
              · exact Finset.mem_inter.mpr ⟨by simp, mem_evenSupport.mpr ⟨hv4_evH, h42⟩⟩
              · exact Finset.mem_inter.mpr ⟨by simp, mem_evenSupport.mpr ⟨hv5_evH, h52⟩⟩
            have hc2 := Finset.card_le_card hsub2
            rw [Finset.card_pair h45] at hc2; omega
        omega
    · -- `endCount L_H u = 2`! Then `e(v₄) = 0, e(v₅) = 0`! Prepend `P₃ = (a₂ — u — a₃)` to `L₁`!
      -- Wait: in `L₁`, `e(u) = 2 + 1 = 3`, `e(a₁) = 0`, `e(a₂) = 1`, `e(a₃) = 1`, `e(v₄) = e(v₅) = 0`!
      -- Prepending `P₃ = (a₂ — u — a₃)` gives `e(u) = 3, e(a₁) = 0, e(a₂) = 2, e(a₃) = 2, e(v₄) = e(v₅) = 0`!
      have hv4_notNE : v₄ ∉ NE := (Finset.mem_sdiff.mp hv4_m).2
      have hv5_notNE : v₅ ∉ NE := (Finset.mem_sdiff.mp hv5_m).2
      have hv4_evH : Even (H.degree v₄) := by
        rw [hdo v₄ hu4.symm hv4_notNE]; exact (Finset.mem_filter.mp (Finset.mem_sdiff.mp hv4_m).1).2
      have hv5_evH : Even (H.degree v₅) := by
        rw [hdo v₅ hu5.symm hv5_notNE]; exact (Finset.mem_filter.mp (Finset.mem_sdiff.mp hv5_m).1).2
      have he4_0 : endCount L_H v₄ = 0 := by
        rcases hclH.2.2 v₄ hv4_evH with h0 | h2
        · exact h0
        · exfalso
          have hsub2 : ({u, v₄} : Finset W) ⊆ ({u, v₄, v₅} : Finset W) ∩ evenSupport H L_H := by
            intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl
            · exact Finset.mem_inter.mpr ⟨by simp, mem_evenSupport.mpr ⟨hu_evH, hecu0⟩⟩
            · exact Finset.mem_inter.mpr ⟨by simp, mem_evenSupport.mpr ⟨hv4_evH, h2⟩⟩
          have hc2 := Finset.card_le_card hsub2; rw [Finset.card_pair hu4] at hc2; omega
      have he5_0 : endCount L_H v₅ = 0 := by
        rcases hclH.2.2 v₅ hv5_evH with h0 | h2
        · exact h0
        · exfalso
          have hsub2 : ({u, v₅} : Finset W) ⊆ ({u, v₄, v₅} : Finset W) ∩ evenSupport H L_H := by
            intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl
            · exact Finset.mem_inter.mpr ⟨by simp, mem_evenSupport.mpr ⟨hu_evH, hecu0⟩⟩
            · exact Finset.mem_inter.mpr ⟨by simp, mem_evenSupport.mpr ⟨hv5_evH, h2⟩⟩
          have hc2 := Finset.card_le_card hsub2; rw [Finset.card_pair hu5] at hc2; omega
      have hT1_eq2 : NE.erase a₁ = {a₂, a₃} := by rw [← Finset.insert_erase ha2, ha3_eq]
      have hnot2 : s(u, a₂) ∉ edgeUnion L₁ := by rw [hu1]; simp [starEdges, hT1_eq2]
      have hnot3 : s(u, a₃) ∉ edgeUnion L₁ := by rw [hu1]; simp [starEdges, hT1_eq2]
      obtain ⟨L_fin, hpd_f, hu_f, hec_f⟩ := prepend_P3_step L₁ hpd1 ha3_ne2.symm
        (hNE_adj a₂ ha2_NE) (hNE_adj a₃ ha3_NE) hnot2 hnot3
      refine ⟨L_fin, ⟨hpd_f, ?_⟩, ?_, ?_, ?_⟩
      · rw [hu_f, hu1]; ext e; simp only [Set.mem_insert_iff, Set.mem_sdiff, starEdges, Set.mem_ofPred_eq, hT1_eq2,
          Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro (rfl | rfl | ⟨heB, _⟩); exact hNE_adj a₂ ha2_NE; exact hNE_adj a₃ ha3_NE; exact heB
        · intro heB
          by_cases h2' : e = s(u, a₂); exact Or.inl h2'
          by_cases h3' : e = s(u, a₃); exact Or.inr (Or.inl h3')
          refine Or.inr (Or.inr ⟨heB, ?_⟩)
          rintro ⟨w, rfl | rfl, rfl⟩; exact h2' rfl; exact h3' rfl
      · rw [hec_f u, if_neg (not_or.mpr ⟨(hNE_adj a₂ ha2_NE).ne, (hNE_adj a₃ ha3_NE).ne⟩), zero_add,
          hecu1, hec0, hecu0]
      · intro w hw hwu
        have hwa1 : w ≠ a₁ := fun h => (Nat.not_even_iff_odd.mpr hw) (h ▸ (Finset.mem_filter.mp ha1).2)
        have hwa2 : w ≠ a₂ := fun h => (Nat.not_even_iff_odd.mpr hw) (h ▸ (Finset.mem_filter.mp ha2_NE).2)
        have hwa3 : w ≠ a₃ := fun h => (Nat.not_even_iff_odd.mpr hw) (h ▸ (Finset.mem_filter.mp ha3_NE).2)
        rw [hec_f w, if_neg (not_or.mpr ⟨hwa2, hwa3⟩), zero_add, heco1 w hwu hwa1, hec0,
          hclH.2.1 w (hother_oddH w hw hwu)]
      · have hVE_split : C1OrderedEvenMatching.evenVerts B = {a₁, a₂, a₃} ∪ {v₄, v₅} := by
          rw [← hNE_eq3, ← hrem_eq, Finset.union_sdiff_of_subset hNE_sub_VE]
        have hdisj : Disjoint ({a₁, a₂, a₃} : Finset W) ({v₄, v₅} : Finset W) := by
          rw [← hNE_eq3, ← hrem_eq]; exact Finset.disjoint_sdiff
        rw [hVE_split, Finset.sum_union hdisj,
          Finset.sum_insert (by simp [ha2_ne1.symm, ha3_ne1.symm]), Finset.sum_pair ha3_ne2.symm,
          Finset.sum_pair h45]
        have he1 : endCount L_fin a₁ = 0 := by
          rw [hec_f a₁, if_neg (not_or.mpr ⟨ha2_ne1.symm, ha3_ne1.symm⟩), zero_add, heca1]
        have he2 : endCount L_fin a₂ = 2 := by
          rw [hec_f a₂, if_pos (Or.inl rfl), heco1 a₂ (hNE_adj a₂ ha2_NE).ne.symm ha2_ne1, hec0,
            hclH.2.1 a₂ (hNE_oddH a₂ ha2_NE)]
        have he3 : endCount L_fin a₃ = 2 := by
          rw [hec_f a₃, if_pos (Or.inr rfl), heco1 a₃ (hNE_adj a₃ ha3_NE).ne.symm ha3_ne1, hec0,
            hclH.2.1 a₃ (hNE_oddH a₃ ha3_NE)]
        have he4 : endCount L_fin v₄ = 0 := by
          rw [hec_f v₄, if_neg (not_or.mpr ⟨fun (h : v₄ = a₂) => hv4_notNE (h ▸ ha2_NE), fun (h : v₄ = a₃) => hv4_notNE (h ▸ ha3_NE)⟩),
            zero_add, heco1 v₄ hu4.symm (fun h => hv4_notNE (h ▸ ha1)), hec0, he4_0]
        have he5 : endCount L_fin v₅ = 0 := by
          rw [hec_f v₅, if_neg (not_or.mpr ⟨fun (h : v₅ = a₂) => hv5_notNE (h ▸ ha2_NE), fun (h : v₅ = a₃) => hv5_notNE (h ▸ ha3_NE)⟩),
            zero_add, heco1 v₅ hu5.symm (fun h => hv5_notNE (h ▸ ha1)), hec0, he5_0]
        omega
  · -- **Case `|NE| = 4`:** `V_E(H) = {v₅}`, `e(v₅) = 0, e(u) = 1`, absorb 2 (`0<4, 1<3`), prepend `P₃`!
    have hrem1 : (C1OrderedEvenMatching.evenVerts B \ NE).card = 1 := by
      rw [Finset.card_sdiff_of_subset hNE_sub_VE, hg5, h4]
    obtain ⟨v₅, hrem_eq⟩ := Finset.card_eq_one.mp hrem1
    have hv5_m : v₅ ∈ C1OrderedEvenMatching.evenVerts B \ NE := by rw [hrem_eq]; simp
    have hv5_notNE : v₅ ∉ NE := (Finset.mem_sdiff.mp hv5_m).2
    have hv5_evB : Even (B.degree v₅) := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hv5_m).1).2
    have hu5 : u ≠ v₅ := fun h => (Nat.not_even_iff_odd.mpr hu_odd) (h ▸ hv5_evB)
    have hu_oddH : Odd (H.degree u) := by rcases hu_odd with ⟨k, hk⟩; exact ⟨k - 2, by omega⟩
    have hv5_evH : Even (H.degree v₅) := by rw [hdo v₅ hu5.symm hv5_notNE]; exact hv5_evB
    have hVE_H : C1OrderedEvenMatching.evenVerts H = {v₅} := by
      ext z; simp only [C1OrderedEvenMatching.evenVerts, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_singleton]
      by_cases hzu : z = u
      · subst z; simp [Nat.not_even_iff_odd.mpr hu_oddH, hu5]
      · by_cases hzNE : z ∈ NE
        · have hz5 : z ≠ v₅ := fun h => hv5_notNE (h ▸ hzNE)
          simp [Nat.not_even_iff_odd.mpr (hNE_oddH z hzNE), hz5]
        · rw [hdo z hzu hzNE]
          constructor
          · intro hz_ev
            have hm : z ∈ C1OrderedEvenMatching.evenVerts B \ NE :=
              Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ z, hz_ev⟩, hzNE⟩
            rw [hrem_eq, Finset.mem_singleton] at hm; exact hm
          · rintro rfl; exact hv5_evB
    have hle2 : (C1OrderedEvenMatching.evenVerts H).card ≤ 2 := by rw [hVE_H]; simp
    obtain ⟨L_H, hclH, hhalfH⟩ := halfClean_of_evenVerts_card_le_two H hle2 {v₅} (fun z hz => by
      rw [Finset.mem_singleton] at hz; subst z; exact hv5_evH)
    have he5_0 : endCount L_H v₅ = 0 := by
      rcases hclH.2.2 v₅ hv5_evH with h0 | h2
      · exact h0
      · exfalso
        have heq1 : ({v₅} ∩ evenSupport H L_H) = {v₅} := by
          ext z; simp only [Finset.mem_inter, Finset.mem_singleton]
          exact ⟨fun h => h.1, fun h => ⟨h, h ▸ mem_evenSupport.mpr ⟨hv5_evH, h2⟩⟩⟩
        rw [heq1, Finset.card_singleton] at hhalfH; omega
    obtain ⟨L₀, hpd0, hu0, hec0⟩ := hmap_H L_H hclH
    -- Absorb step 1 (`0 < 4`):
    obtain ⟨a₁, ha1, L₁, hpd1, hu1, hecu1, heca1, heco1⟩ :=
      habsorb_step L₀ NE hpd0 (Finset.Subset.refl _) hu0
        (fun v hv => by rw [hec0, hclH.2.1 v (hNE_oddH v hv)]) (by simp)
        (fun w hw hwu => by rw [hec0, hclH.2.1 w (hother_oddH w hw hwu)]) (by simp [h4])
    -- Absorb step 2 (`1 < 3`):
    have hT1_card : (NE.erase a₁).card = 3 := by rw [Finset.card_erase_of_mem ha1, h4]
    have hNT1_eq : NE \ (NE.erase a₁) = {a₁} := by
      ext z; simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_singleton]
      exact ⟨fun ⟨hz, hnot⟩ => by by_contra hne; exact hnot ⟨hne, hz⟩, fun h => by subst h; exact ⟨ha1, fun h => h.1 rfl⟩⟩
    obtain ⟨a₂, ha2, L₂, hpd2, hu2, hecu2, heca2, heco2⟩ :=
      habsorb_step L₁ (NE.erase a₁) hpd1 (Finset.erase_subset a₁ NE) hu1
        (fun v hv => by rw [heco1 v (fun h => hu_notNE (h ▸ Finset.mem_of_mem_erase hv)) (Finset.ne_of_mem_erase hv),
          hec0, hclH.2.1 v (hNE_oddH v (Finset.mem_of_mem_erase hv))])
        (fun v hv => by rw [hNT1_eq, Finset.mem_singleton] at hv; subst v; exact heca1)
        (fun w hw hwu => by
          have hwa1 : w ≠ a₁ := fun h => (Nat.not_even_iff_odd.mpr hw) (h ▸ (Finset.mem_filter.mp ha1).2)
          rw [heco1 w hwu hwa1, hec0, hclH.2.1 w (hother_oddH w hw hwu)])
        (by rw [hNT1_eq, Finset.card_singleton, hT1_card]; omega)
    have hT2_card : ((NE.erase a₁).erase a₂).card = 2 := by rw [Finset.card_erase_of_mem ha2, hT1_card]
    obtain ⟨a₃, a₄, h34, hT2_eq⟩ := Finset.card_eq_two.mp hT2_card
    have ha3_m : a₃ ∈ (NE.erase a₁).erase a₂ := by rw [hT2_eq]; simp
    have ha4_m : a₄ ∈ (NE.erase a₁).erase a₂ := by rw [hT2_eq]; simp
    have ha2_ne1 : a₂ ≠ a₁ := (Finset.mem_erase.mp ha2).1
    have ha3_ne2 : a₃ ≠ a₂ := (Finset.mem_erase.mp ha3_m).1
    have ha3_ne1 : a₃ ≠ a₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp ha3_m).2).1
    have ha4_ne2 : a₄ ≠ a₂ := (Finset.mem_erase.mp ha4_m).1
    have ha4_ne1 : a₄ ≠ a₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp ha4_m).2).1
    have ha2_NE : a₂ ∈ NE := Finset.mem_of_mem_erase ha2
    have ha3_NE : a₃ ∈ NE := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase ha3_m)
    have ha4_NE : a₄ ∈ NE := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase ha4_m)
    have hnot3 : s(u, a₃) ∉ edgeUnion L₂ := by rw [hu2]; simp [starEdges, hT2_eq]
    have hnot4 : s(u, a₄) ∉ edgeUnion L₂ := by rw [hu2]; simp [starEdges, hT2_eq]
    obtain ⟨L_fin, hpd_f, hu_f, hec_f⟩ := prepend_P3_step L₂ hpd2 h34
      (hNE_adj a₃ ha3_NE) (hNE_adj a₄ ha4_NE) hnot3 hnot4
    refine ⟨L_fin, ⟨hpd_f, ?_⟩, ?_, ?_, ?_⟩
    · rw [hu_f, hu2]; ext e; simp only [Set.mem_insert_iff, Set.mem_sdiff, starEdges, Set.mem_ofPred_eq, hT2_eq,
        Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro (rfl | rfl | ⟨heB, _⟩); exact hNE_adj a₃ ha3_NE; exact hNE_adj a₄ ha4_NE; exact heB
      · intro heB
        by_cases h3' : e = s(u, a₃); exact Or.inl h3'
        by_cases h4' : e = s(u, a₄); exact Or.inr (Or.inl h4')
        refine Or.inr (Or.inr ⟨heB, ?_⟩)
        rintro ⟨w, rfl | rfl, rfl⟩; exact h3' rfl; exact h4' rfl
    · rw [hec_f u, if_neg (not_or.mpr ⟨(hNE_adj a₃ ha3_NE).ne, (hNE_adj a₄ ha4_NE).ne⟩), zero_add,
        hecu2, hecu1, hec0, hclH.2.1 u hu_oddH]
    · intro w hw hwu
      have hwa1 : w ≠ a₁ := fun h => (Nat.not_even_iff_odd.mpr hw) (h ▸ (Finset.mem_filter.mp ha1).2)
      have hwa2 : w ≠ a₂ := fun h => (Nat.not_even_iff_odd.mpr hw) (h ▸ (Finset.mem_filter.mp ha2_NE).2)
      have hwa3 : w ≠ a₃ := fun h => (Nat.not_even_iff_odd.mpr hw) (h ▸ (Finset.mem_filter.mp ha3_NE).2)
      have hwa4 : w ≠ a₄ := fun h => (Nat.not_even_iff_odd.mpr hw) (h ▸ (Finset.mem_filter.mp ha4_NE).2)
      rw [hec_f w, if_neg (not_or.mpr ⟨hwa3, hwa4⟩), zero_add, heco2 w hwu hwa2, heco1 w hwu hwa1, hec0,
        hclH.2.1 w (hother_oddH w hw hwu)]
    · have hNE_eq4 : NE = {a₁, a₂, a₃, a₄} := by rw [← Finset.insert_erase ha1, ← Finset.insert_erase ha2, hT2_eq]
      have hVE_split : C1OrderedEvenMatching.evenVerts B = {a₁, a₂, a₃, a₄} ∪ {v₅} := by
        rw [← hNE_eq4, ← hrem_eq, Finset.union_sdiff_of_subset hNE_sub_VE]
      have hdisj : Disjoint ({a₁, a₂, a₃, a₄} : Finset W) ({v₅} : Finset W) := by
        rw [← hNE_eq4, ← hrem_eq]; exact Finset.disjoint_sdiff
      rw [hVE_split, Finset.sum_union hdisj, Finset.sum_singleton,
        Finset.sum_insert (by simp [ha2_ne1.symm, ha3_ne1.symm, ha4_ne1.symm]),
        Finset.sum_insert (by simp [ha3_ne2.symm, ha4_ne2.symm]), Finset.sum_pair h34]
      have he1 : endCount L_fin a₁ = 0 := by
        rw [hec_f a₁, if_neg (not_or.mpr ⟨ha3_ne1.symm, ha4_ne1.symm⟩), zero_add,
          heco2 a₁ (hNE_adj a₁ ha1).ne.symm ha2_ne1.symm, heca1]
      have he2 : endCount L_fin a₂ = 0 := by
        rw [hec_f a₂, if_neg (not_or.mpr ⟨ha3_ne2.symm, ha4_ne2.symm⟩), zero_add, heca2]
      have he3 : endCount L_fin a₃ = 2 := by
        rw [hec_f a₃, if_pos (Or.inl rfl), heco2 a₃ (hNE_adj a₃ ha3_NE).ne.symm ha3_ne2,
          heco1 a₃ (hNE_adj a₃ ha3_NE).ne.symm ha3_ne1, hec0, hclH.2.1 a₃ (hNE_oddH a₃ ha3_NE)]
      have he4 : endCount L_fin a₄ = 2 := by
        rw [hec_f a₄, if_pos (Or.inr rfl), heco2 a₄ (hNE_adj a₄ ha4_NE).ne.symm ha4_ne2,
          heco1 a₄ (hNE_adj a₄ ha4_NE).ne.symm ha4_ne1, hec0, hclH.2.1 a₄ (hNE_oddH a₄ ha4_NE)]
      have he5 : endCount L_fin v₅ = 0 := by
        rw [hec_f v₅, if_neg (not_or.mpr ⟨fun (h : v₅ = a₃) => hv5_notNE (h ▸ ha3_NE), fun (h : v₅ = a₄) => hv5_notNE (h ▸ ha4_NE)⟩),
          zero_add, heco2 v₅ hu5.symm (fun h => hv5_notNE (h ▸ ha2_NE)),
          heco1 v₅ hu5.symm (fun h => hv5_notNE (h ▸ ha1)), hec0, he5_0]
      omega
  · -- **Case `|NE| = 5`:** `NE = VE`, `V_E(H) = {u}`, `e(u) = 0`, absorb 3 (`0<5, 1<4, 2<3`), prepend `P₃`!
    have hNE_eq_VE : NE = C1OrderedEvenMatching.evenVerts B :=
      Finset.eq_of_subset_of_card_le hNE_sub_VE (by omega)
    have hu_evH : Even (H.degree u) := by rcases hu_odd with ⟨k, hk⟩; exact ⟨k - 2, by omega⟩
    have hVE_H : C1OrderedEvenMatching.evenVerts H = {u} := by
      ext z; simp only [C1OrderedEvenMatching.evenVerts, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_singleton]
      by_cases hzu : z = u
      · subst z; simp [hu_evH]
      · by_cases hzNE : z ∈ NE
        · simp [Nat.not_even_iff_odd.mpr (hNE_oddH z hzNE), hzu]
        · rw [hdo z hzu hzNE]
          have hnotEv : ¬ Even (B.degree z) := fun hev =>
            hzNE (hNE_eq_VE.symm ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ z, hev⟩)
          simp [hnotEv, hzu]
    have hle2 : (C1OrderedEvenMatching.evenVerts H).card ≤ 2 := by rw [hVE_H]; simp
    obtain ⟨L_H, hclH, hhalfH⟩ := halfClean_of_evenVerts_card_le_two H hle2 {u} (fun z hz => by
      rw [Finset.mem_singleton] at hz; subst z; exact hu_evH)
    have heu_0 : endCount L_H u = 0 := by
      rcases hclH.2.2 u hu_evH with h0 | h2
      · exact h0
      · exfalso
        have heq1 : ({u} ∩ evenSupport H L_H) = {u} := by
          ext z; simp only [Finset.mem_inter, Finset.mem_singleton]
          exact ⟨fun h => h.1, fun h => ⟨h, h ▸ mem_evenSupport.mpr ⟨hu_evH, h2⟩⟩⟩
        rw [heq1, Finset.card_singleton] at hhalfH; omega
    obtain ⟨L₀, hpd0, hu0, hec0⟩ := hmap_H L_H hclH
    -- Absorb step 1 (`0 < 5`):
    obtain ⟨a₁, ha1, L₁, hpd1, hu1, hecu1, heca1, heco1⟩ :=
      habsorb_step L₀ NE hpd0 (Finset.Subset.refl _) hu0
        (fun v hv => by rw [hec0, hclH.2.1 v (hNE_oddH v hv)]) (by simp)
        (fun w hw hwu => by rw [hec0, hclH.2.1 w (hother_oddH w hw hwu)]) (by simp [h5])
    -- Absorb step 2 (`1 < 4`):
    have hT1_card : (NE.erase a₁).card = 4 := by rw [Finset.card_erase_of_mem ha1, h5]
    have hNT1_eq : NE \ (NE.erase a₁) = {a₁} := by
      ext z; simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_singleton]
      exact ⟨fun ⟨hz, hnot⟩ => by by_contra hne; exact hnot ⟨hne, hz⟩, fun h => by subst h; exact ⟨ha1, fun h => h.1 rfl⟩⟩
    obtain ⟨a₂, ha2, L₂, hpd2, hu2, hecu2, heca2, heco2⟩ :=
      habsorb_step L₁ (NE.erase a₁) hpd1 (Finset.erase_subset a₁ NE) hu1
        (fun v hv => by rw [heco1 v (fun h => hu_notNE (h ▸ Finset.mem_of_mem_erase hv)) (Finset.ne_of_mem_erase hv),
          hec0, hclH.2.1 v (hNE_oddH v (Finset.mem_of_mem_erase hv))])
        (fun v hv => by rw [hNT1_eq, Finset.mem_singleton] at hv; subst v; exact heca1)
        (fun w hw hwu => by
          have hwa1 : w ≠ a₁ := fun h => (Nat.not_even_iff_odd.mpr hw) (h ▸ (Finset.mem_filter.mp ha1).2)
          rw [heco1 w hwu hwa1, hec0, hclH.2.1 w (hother_oddH w hw hwu)])
        (by rw [hNT1_eq, Finset.card_singleton, hT1_card]; omega)
    -- Absorb step 3 (`2 < 3`):
    have hT2_card : ((NE.erase a₁).erase a₂).card = 3 := by rw [Finset.card_erase_of_mem ha2, hT1_card]
    have ha2_ne1 : a₂ ≠ a₁ := (Finset.mem_erase.mp ha2).1
    have ha2_NE : a₂ ∈ NE := Finset.mem_of_mem_erase ha2
    have hNT2_eq : NE \ ((NE.erase a₁).erase a₂) = {a₁, a₂} := by
      ext z; simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hz, hnot⟩; by_cases h1 : z = a₁; exact Or.inl h1; by_cases h2 : z = a₂; exact Or.inr h2
        exact absurd ⟨h2, h1, hz⟩ hnot
      · rintro (rfl | rfl)
        · exact ⟨ha1, fun h => h.2.1 rfl⟩
        · exact ⟨ha2_NE, fun h => h.1 rfl⟩
    obtain ⟨a₃, ha3, L₃, hpd3, hu3, hecu3, heca3, heco3⟩ :=
      habsorb_step L₂ ((NE.erase a₁).erase a₂) hpd2
        ((Finset.erase_subset a₂ _).trans (Finset.erase_subset a₁ NE)) hu2
        (fun v hv => by
          have hv2 : v ≠ a₂ := Finset.ne_of_mem_erase hv
          have hv1 : v ≠ a₁ := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hv)
          have hvNE : v ∈ NE := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hv)
          rw [heco2 v (fun h => hu_notNE (h ▸ hvNE)) hv2, heco1 v (fun h => hu_notNE (h ▸ hvNE)) hv1,
            hec0, hclH.2.1 v (hNE_oddH v hvNE)])
        (fun v hv => by
          rw [hNT2_eq] at hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
          rcases hv with rfl | rfl
          · rw [heco2 v (hNE_adj v ha1).ne.symm ha2_ne1.symm, heca1]
          · exact heca2)
        (fun w hw hwu => by
          have hwa1 : w ≠ a₁ := fun h => (Nat.not_even_iff_odd.mpr hw) (h ▸ (Finset.mem_filter.mp ha1).2)
          have hwa2 : w ≠ a₂ := fun h => (Nat.not_even_iff_odd.mpr hw) (h ▸ (Finset.mem_filter.mp ha2_NE).2)
          rw [heco2 w hwu hwa2, heco1 w hwu hwa1, hec0, hclH.2.1 w (hother_oddH w hw hwu)])
        (by rw [hNT2_eq, Finset.card_pair ha2_ne1.symm, hT2_card]; omega)
    have hT3_card : (((NE.erase a₁).erase a₂).erase a₃).card = 2 := by rw [Finset.card_erase_of_mem ha3, hT2_card]
    obtain ⟨a₄, a₅, h45, hT3_eq⟩ := Finset.card_eq_two.mp hT3_card
    have ha3_ne2 : a₃ ≠ a₂ := (Finset.mem_erase.mp ha3).1
    have ha3_ne1 : a₃ ≠ a₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp ha3).2).1
    have ha3_NE : a₃ ∈ NE := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase ha3)
    have ha4_m : a₄ ∈ ((NE.erase a₁).erase a₂).erase a₃ := by rw [hT3_eq]; simp
    have ha5_m : a₅ ∈ ((NE.erase a₁).erase a₂).erase a₃ := by rw [hT3_eq]; simp
    have ha4_ne3 : a₄ ≠ a₃ := (Finset.mem_erase.mp ha4_m).1
    have ha4_ne2 : a₄ ≠ a₂ := (Finset.mem_erase.mp (Finset.mem_erase.mp ha4_m).2).1
    have ha4_ne1 : a₄ ≠ a₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp ha4_m).2).2).1
    have ha5_ne3 : a₅ ≠ a₃ := (Finset.mem_erase.mp ha5_m).1
    have ha5_ne2 : a₅ ≠ a₂ := (Finset.mem_erase.mp (Finset.mem_erase.mp ha5_m).2).1
    have ha5_ne1 : a₅ ≠ a₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp ha5_m).2).2).1
    have ha4_NE : a₄ ∈ NE := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase ha4_m))
    have ha5_NE : a₅ ∈ NE := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase ha5_m))
    have hnot4 : s(u, a₄) ∉ edgeUnion L₃ := by rw [hu3]; simp [starEdges, hT3_eq]
    have hnot5 : s(u, a₅) ∉ edgeUnion L₃ := by rw [hu3]; simp [starEdges, hT3_eq]
    obtain ⟨L_fin, hpd_f, hu_f, hec_f⟩ := prepend_P3_step L₃ hpd3 h45
      (hNE_adj a₄ ha4_NE) (hNE_adj a₅ ha5_NE) hnot4 hnot5
    refine ⟨L_fin, ⟨hpd_f, ?_⟩, ?_, ?_, ?_⟩
    · rw [hu_f, hu3]; ext e; simp only [Set.mem_insert_iff, Set.mem_sdiff, starEdges, Set.mem_ofPred_eq, hT3_eq,
        Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro (rfl | rfl | ⟨heB, _⟩); exact hNE_adj a₄ ha4_NE; exact hNE_adj a₅ ha5_NE; exact heB
      · intro heB
        by_cases h4' : e = s(u, a₄); exact Or.inl h4'
        by_cases h5' : e = s(u, a₅); exact Or.inr (Or.inl h5')
        refine Or.inr (Or.inr ⟨heB, ?_⟩)
        rintro ⟨w, rfl | rfl, rfl⟩; exact h4' rfl; exact h5' rfl
    · rw [hec_f u, if_neg (not_or.mpr ⟨(hNE_adj a₄ ha4_NE).ne, (hNE_adj a₅ ha5_NE).ne⟩), zero_add,
        hecu3, hecu2, hecu1, hec0, heu_0]
    · intro w hw hwu
      have hwa1 : w ≠ a₁ := fun h => (Nat.not_even_iff_odd.mpr hw) (h ▸ (Finset.mem_filter.mp ha1).2)
      have hwa2 : w ≠ a₂ := fun h => (Nat.not_even_iff_odd.mpr hw) (h ▸ (Finset.mem_filter.mp ha2_NE).2)
      have hwa3 : w ≠ a₃ := fun h => (Nat.not_even_iff_odd.mpr hw) (h ▸ (Finset.mem_filter.mp ha3_NE).2)
      have hwa4 : w ≠ a₄ := fun h => (Nat.not_even_iff_odd.mpr hw) (h ▸ (Finset.mem_filter.mp ha4_NE).2)
      have hwa5 : w ≠ a₅ := fun h => (Nat.not_even_iff_odd.mpr hw) (h ▸ (Finset.mem_filter.mp ha5_NE).2)
      rw [hec_f w, if_neg (not_or.mpr ⟨hwa4, hwa5⟩), zero_add, heco3 w hwu hwa3, heco2 w hwu hwa2,
        heco1 w hwu hwa1, hec0, hclH.2.1 w (hother_oddH w hw hwu)]
    · have hVE_eq5 : C1OrderedEvenMatching.evenVerts B = {a₁, a₂, a₃, a₄, a₅} := by
        rw [← hNE_eq_VE, ← Finset.insert_erase ha1, ← Finset.insert_erase ha2, ← Finset.insert_erase ha3, hT3_eq]
      rw [hVE_eq5,
        Finset.sum_insert (by simp [ha2_ne1.symm, ha3_ne1.symm, ha4_ne1.symm, ha5_ne1.symm]),
        Finset.sum_insert (by simp [ha3_ne2.symm, ha4_ne2.symm, ha5_ne2.symm]),
        Finset.sum_insert (by simp [ha4_ne3.symm, ha5_ne3.symm]), Finset.sum_pair h45]
      have he1 : endCount L_fin a₁ = 0 := by
        rw [hec_f a₁, if_neg (not_or.mpr ⟨ha4_ne1.symm, ha5_ne1.symm⟩), zero_add,
          heco3 a₁ (hNE_adj a₁ ha1).ne.symm ha3_ne1.symm,
          heco2 a₁ (hNE_adj a₁ ha1).ne.symm ha2_ne1.symm, heca1]
      have he2 : endCount L_fin a₂ = 0 := by
        rw [hec_f a₂, if_neg (not_or.mpr ⟨ha4_ne2.symm, ha5_ne2.symm⟩), zero_add,
          heco3 a₂ (hNE_adj a₂ ha2_NE).ne.symm ha3_ne2.symm, heca2]
      have he3 : endCount L_fin a₃ = 0 := by
        rw [hec_f a₃, if_neg (not_or.mpr ⟨ha4_ne3.symm, ha5_ne3.symm⟩), zero_add, heca3]
      have he4 : endCount L_fin a₄ = 2 := by
        rw [hec_f a₄, if_pos (Or.inl rfl), heco3 a₄ (hNE_adj a₄ ha4_NE).ne.symm ha4_ne3,
          heco2 a₄ (hNE_adj a₄ ha4_NE).ne.symm ha4_ne2,
          heco1 a₄ (hNE_adj a₄ ha4_NE).ne.symm ha4_ne1, hec0, hclH.2.1 a₄ (hNE_oddH a₄ ha4_NE)]
      have he5 : endCount L_fin a₅ = 2 := by
        rw [hec_f a₅, if_pos (Or.inr rfl), heco3 a₅ (hNE_adj a₅ ha5_NE).ne.symm ha5_ne3,
          heco2 a₅ (hNE_adj a₅ ha5_NE).ne.symm ha5_ne2,
          heco1 a₅ (hNE_adj a₅ ha5_NE).ne.symm ha5_ne1, hec0, hclH.2.1 a₅ (hNE_oddH a₅ ha5_NE)]
      omega

/-- **Master `|N_E(u)| ≥ 1` Decomposition Theorem (`decomp_card5_at_odd_with_even_nbr`):**
For EVERY 2-connected graph `B` (ALL `n`, ALL `Δ`) with `|V_E(B)| = 5` and EVERY odd vertex
`u ∈ V_O(B)` having at least ONE even neighbor (`1 ≤ |N_E(u)|`), produces a decomposition `L`
with `endCount L u ≤ 3`, `endCount L w = 1` for all `w ∈ V_O(B) \ {u}`, and
`∑ v ∈ evenVerts B, endCount L v ≤ 4`! -/
theorem decomp_card5_at_odd_with_even_nbr {W : Type*} [Fintype W] [DecidableEq W]
    (B : SimpleGraph W) [DecidableRel B.Adj]
    (h2c : IsTwoConnected B)
    (hg5 : (C1OrderedEvenMatching.evenVerts B).card = 5)
    {u : W} (hu_odd : Odd (B.degree u))
    (hNE_pos : 1 ≤ ((B.neighborFinset u).filter (fun v => Even (B.degree v))).card) :
    ∃ L : List (PathPiece B),
      IsPathListDecomp B L ∧
      endCount L u ≤ 3 ∧
      (∀ w : W, Odd (B.degree w) → w ≠ u → endCount L w = 1) ∧
      ∑ v ∈ C1OrderedEvenMatching.evenVerts B, endCount L v ≤ 4 := by
  by_cases hle2 : ((B.neighborFinset u).filter (fun v => Even (B.degree v))).card ≤ 2
  · exact decomp_card5_at_odd_k12 B h2c hg5 hu_odd hNE_pos hle2
  · exact decomp_card5_at_odd_k345 B hg5 hu_odd (by omega)

/- ## Section 4: Leaf-in-`B[V_E]` Closer (Seals `K₃ ⊔ K₂` and ALL 8 Leaf Topologies!) -/

/-- **Unconditional Leaf-in-`B[V_E]` Closer (`decomp_card5_at_odd_of_leaf_in_VE`):**
For EVERY 2-connected graph `B` (ALL `n`, ALL `Δ`) with `|V_E(B)| = 5`, `y ∈ V_O(B)` with
`∀ v ∈ V_E(B), ¬ B.Adj y v`, and ANY leaf `v₄ ∈ V_E(B)` having unique even neighbor `v₅ ∈ V_E(B)`
(covering `K₃ ⊔ K₂`, `Diamond + pendant`, `K₄ + pendant`, and all 8 leaf topologies!), produces
a decomposition `L` with `endCount L y ≤ 3`, `endCount L w = 1` on `V_O \ {y}`, and
`∑ v ∈ evenVerts B, endCount L v ≤ 4`! -/
theorem decomp_card5_at_odd_of_leaf_in_VE {W : Type*} [Fintype W] [DecidableEq W]
    (B : SimpleGraph W) [DecidableRel B.Adj]
    (h2c : IsTwoConnected B)
    (hg5 : (C1OrderedEvenMatching.evenVerts B).card = 5)
    {y : W} (hy_odd : Odd (B.degree y))
    (hy_noE : ∀ v : W, Even (B.degree v) → ¬ B.Adj y v)
    {v₄ v₅ : W} (hv4_ev : Even (B.degree v₄)) (hv5_ev : Even (B.degree v₅))
    (h45_adj : B.Adj v₄ v₅)
    (hleaf : ∀ z : W, Even (B.degree z) → B.Adj v₄ z → z = v₅) :
    ∃ L : List (PathPiece B),
      IsPathListDecomp B L ∧
      endCount L y ≤ 3 ∧
      (∀ w : W, Odd (B.degree w) → w ≠ y → endCount L w = 1) ∧
      ∑ v ∈ C1OrderedEvenMatching.evenVerts B, endCount L v ≤ 4 := by
  classical
  have hodd : Odd (Fintype.card W) := odd_card_of_evenVerts_card_five B hg5
  have hv4_VE : v₄ ∈ C1OrderedEvenMatching.evenVerts B := Finset.mem_filter.mpr ⟨Finset.mem_univ v₄, hv4_ev⟩
  have hv5_VE : v₅ ∈ C1OrderedEvenMatching.evenVerts B := Finset.mem_filter.mpr ⟨Finset.mem_univ v₅, hv5_ev⟩
  have h3_VE : (((C1OrderedEvenMatching.evenVerts B).erase v₄).erase v₅).card = 3 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨h45_adj.ne.symm, hv5_VE⟩),
      Finset.card_erase_of_mem hv4_VE, hg5]
  obtain ⟨v₁, v₂, v₃, h12, h13, h23, h3_eq⟩ := Finset.card_eq_three.mp h3_VE
  have hv1_m : v₁ ∈ ((C1OrderedEvenMatching.evenVerts B).erase v₄).erase v₅ := by rw [h3_eq]; simp
  have hv2_m : v₂ ∈ ((C1OrderedEvenMatching.evenVerts B).erase v₄).erase v₅ := by rw [h3_eq]; simp
  have hv3_m : v₃ ∈ ((C1OrderedEvenMatching.evenVerts B).erase v₄).erase v₅ := by rw [h3_eq]; simp
  have h15 : v₁ ≠ v₅ := (Finset.mem_erase.mp hv1_m).1
  have h25 : v₂ ≠ v₅ := (Finset.mem_erase.mp hv2_m).1
  have h35 : v₃ ≠ v₅ := (Finset.mem_erase.mp hv3_m).1
  have h14 : v₁ ≠ v₄ := (Finset.mem_erase.mp (Finset.mem_erase.mp hv1_m).2).1
  have h24 : v₂ ≠ v₄ := (Finset.mem_erase.mp (Finset.mem_erase.mp hv2_m).2).1
  have h34 : v₃ ≠ v₄ := (Finset.mem_erase.mp (Finset.mem_erase.mp hv3_m).2).1
  have hVE_eq : C1OrderedEvenMatching.evenVerts B = {v₄, v₅, v₁, v₂, v₃} := by
    rw [← Finset.insert_erase hv4_VE, ← Finset.insert_erase (Finset.mem_erase.mpr ⟨h45_adj.ne.symm, hv5_VE⟩), h3_eq]
  have hy_notVE : y ∉ C1OrderedEvenMatching.evenVerts B := by
    simp [C1OrderedEvenMatching.evenVerts, Nat.not_even_iff_odd.mpr hy_odd]
  have hy4 : y ≠ v₄ := fun h => hy_notVE (h ▸ hv4_VE)
  have hy5 : y ≠ v₅ := fun h => hy_notVE (h ▸ hv5_VE)
  have hy1 : y ≠ v₁ := fun h => hy_notVE (by rw [hVE_eq, h]; simp)
  have hy2 : y ≠ v₂ := fun h => hy_notVE (by rw [hVE_eq, h]; simp)
  have hy3 : y ≠ v₃ := fun h => hy_notVE (by rw [hVE_eq, h]; simp)
  let B' := pendantGraph B y
  let H' := delEdges B' {s(some v₄, some v₅)}
  have hB1_conn : (delEdges B {s(v₄, v₅)}).Connected := connected_delSingleEdge_of_twoConnected h2c h45_adj
  have hH'_eq : H' = pendantGraph (delEdges B {s(v₄, v₅)}) y := by
    ext x z; cases x <;> cases z <;> simp [H', B', pendantGraph, delEdges]
  have hH'_conn : H'.Connected := by rw [hH'_eq]; exact pendantGraph_connected hB1_conn y
  have heven' : Even (Fintype.card (Option W)) := by
    rw [Fintype.card_option]; rcases hodd with ⟨k, hk⟩; exact ⟨k + 1, by omega⟩
  have hB'adj : B'.Adj (some v₄) (some v₅) := h45_adj
  obtain ⟨hdH'4, hdH'5, hdH'o⟩ := degree_delSingle B' hB'adj
  change H'.degree (some v₄) + 1 = B'.degree (some v₄) at hdH'4
  change H'.degree (some v₅) + 1 = B'.degree (some v₅) at hdH'5
  change ∀ z : Option W, z ≠ some v₄ → z ≠ some v₅ → H'.degree z = B'.degree z at hdH'o
  have hv4_oddH' : Odd (H'.degree (some v₄)) := by
    rw [pendantGraph_degree_some_ne B hy4.symm] at hdH'4; rcases hv4_ev with ⟨k, hk⟩; exact ⟨k - 1, by omega⟩
  have hv5_oddH' : Odd (H'.degree (some v₅)) := by
    rw [pendantGraph_degree_some_ne B hy5.symm] at hdH'5; rcases hv5_ev with ⟨k, hk⟩; exact ⟨k - 1, by omega⟩
  have hy_evH' : Even (H'.degree (some y)) := by
    rw [hdH'o (some y) (by simp [hy4]) (by simp [hy5]), pendantGraph_degree_some_y B y]
    rcases hy_odd with ⟨k, hk⟩; exact ⟨k + 1, by omega⟩
  have hnone_oddH' : Odd (H'.degree none) := by
    rw [hdH'o none (by simp) (by simp), pendantGraph_degree_none B y]; exact ⟨0, rfl⟩
  have hVE_H' : C1OrderedEvenMatching.evenVerts H' = {some y, some v₁, some v₂, some v₃} := by
    ext z; simp only [C1OrderedEvenMatching.evenVerts, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_singleton]
    cases z with
    | none => simp [Nat.not_even_iff_odd.mpr hnone_oddH']
    | some w =>
      by_cases hw4 : w = v₄
      · subst w; simp [Nat.not_even_iff_odd.mpr hv4_oddH', hy4.symm, h14.symm, h24.symm, h34.symm]
      · by_cases hw5 : w = v₅
        · subst w; simp [Nat.not_even_iff_odd.mpr hv5_oddH', hy5.symm, h15.symm, h25.symm, h35.symm]
        · by_cases hwy : w = y
          · subst w; simp [hy_evH']
          · rw [hdH'o (some w) (by simp [hw4]) (by simp [hw5]), pendantGraph_degree_some_ne B hwy]
            have hEv : Even (B.degree w) ↔ w ∈ C1OrderedEvenMatching.evenVerts B := by
              simp [C1OrderedEvenMatching.evenVerts]
            rw [hEv, hVE_eq]; simp [hwy, hw4, hw5]
  obtain ⟨L_H', hclH', hlenH', hecH'_y⟩ := clean_even_g4_at_v_of_connected H' heven' hH'_conn
    (by simp [hy1]) (by simp [hy2]) (by simp [hy3]) (by simp [h12]) (by simp [h13]) (by simp [h23]) hVE_H'
  have hS'_le2 : 2 * (evenSupport H' L_H').card ≤ 4 := by
    have h4 : (C1OrderedEvenMatching.evenVerts H').card = 4 := by
      rw [hVE_H', Finset.card_insert_of_notMem (by simp [hy1, hy2, hy3]),
        Finset.card_insert_of_notMem (by simp [h12, h13]), Finset.card_pair (by simp [h23])]
    exact h4 ▸ two_mul_evenSupport_le_of_clean_len heven' hclH' hlenH'
  have hyS' : some y ∈ evenSupport H' L_H' := mem_evenSupport.mpr ⟨hy_evH', hecH'_y⟩
  have hle' : H' ≤ B' := delEdges_le B' _
  let Lm' : List (PathPiece B') := L_H'.map (PathPiece.map (homLe hle') (homLe_injective hle'))
  have hLm'_pd : PairwiseEdgeDisj Lm' := hclH'.1.1.map _ _
  have hLm'_ec : ∀ z, endCount Lm' z = endCount L_H' z :=
    fun z => endCount_map_apply (homLe hle') (homLe_injective hle') L_H' z
  have hLm'_u : edgeUnion Lm' = H'.edgeSet := by
    rw [edgeUnion_map, hclH'.1.2]
    ext e; simp only [Set.mem_image]
    constructor
    · rintro ⟨e₀, he₀, rfl⟩; induction e₀ using Sym2.ind with | _ a b => exact he₀
    · intro he; induction e using Sym2.ind with | _ a b => exact ⟨s(a, b), he, rfl⟩
  have hnb_pos : ∀ z : Option W, H'.Adj (some v₄) z → 1 ≤ endCount Lm' z := by
    intro z hz
    rw [hLm'_ec z]
    cases z with
    | none => exact absurd hz.1 (by simp [B', pendantGraph, hy4.symm])
    | some w =>
      have hw5 : w ≠ v₅ := fun h => hz.2 (by subst h; rfl)
      have hw4 : w ≠ v₄ := fun h => hz.1.ne (congrArg Option.some h.symm)
      have hw_oddB : Odd (B.degree w) := by
        rw [← Nat.not_even_iff_odd]; intro hev
        exact hw5 (hleaf w hev hz.1)
      have hwy : w ≠ y := fun h => hy_noE v₄ hv4_ev (h ▸ hz.1.symm)
      have hw_oddH' : Odd (H'.degree (some w)) := by
        rw [hdH'o (some w) (by simp [hw4]) (by simp [hw5]), pendantGraph_degree_some_ne B hwy]; exact hw_oddB
      rw [hclH'.2.1 (some w) hw_oddH']
  obtain ⟨L', _, hL'_pd, hL'_u, hL'_4_ec, hL'_5_ec, hL'_other⟩ :=
    local_absorb_uncovered_edge_of_sub Lm' hLm'_pd hLm'_u (some v₄) (some v₅) hB'adj
      (fun h => h.2 rfl) (by rw [hLm'_ec, hclH'.2.1 (some v₅) hv5_oddH']) hnb_pos
  have hL'_u_B' : edgeUnion L' = B'.edgeSet := by
    rw [hL'_u, delEdges_edgeSet]
    ext e; simp only [Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff]
    constructor
    · rintro (rfl | ⟨he, _⟩); exact hB'adj; exact he
    · intro he; by_cases h : e = s(some v₄, some v₅); exact Or.inl h; exact Or.inr ⟨he, h⟩
  have hL'_ec_y : endCount L' (some y) = 2 := by
    rw [hL'_other (some y) (by simp [hy4]) (by simp [hy5]), hLm'_ec, hecH'_y]
  have hL'_ec_4 : endCount L' (some v₄) = 2 := by
    rw [hL'_4_ec, hLm'_ec, hclH'.2.1 (some v₄) hv4_oddH']
  have hL'_ec_5 : endCount L' (some v₅) = 0 := by
    rw [hLm'_ec, hclH'.2.1 (some v₅) hv5_oddH'] at hL'_5_ec; omega
  obtain ⟨L, hdecL, hecy_shift, hec_ne⟩ := pendantGraph_project_decomp B y ⟨hL'_pd, hL'_u_B'⟩
  refine ⟨L, hdecL, by omega, ?_, ?_⟩
  · intro w hw_odd hwy
    have hw4 : w ≠ v₄ := fun h => (Nat.not_even_iff_odd.mpr hw_odd) (h ▸ hv4_ev)
    have hw5 : w ≠ v₅ := fun h => (Nat.not_even_iff_odd.mpr hw_odd) (h ▸ hv5_ev)
    rw [hec_ne w hwy, hL'_other (some w) (by simp [hw4]) (by simp [hw5]), hLm'_ec]
    exact hclH'.2.1 (some w) (by rw [hdH'o (some w) (by simp [hw4]) (by simp [hw5]),
      pendantGraph_degree_some_ne B hwy]; exact hw_odd)
  · rw [hVE_eq, Finset.sum_insert (by simp [h45_adj.ne, h14.symm, h24.symm, h34.symm]),
      Finset.sum_insert (by simp [h15.symm, h25.symm, h35.symm]),
      Finset.sum_insert (by simp [h12, h13]), Finset.sum_pair h23]
    rw [hec_ne v₄ hy4.symm, hL'_ec_4, hec_ne v₅ hy5.symm, hL'_ec_5,
      hec_ne v₁ hy1.symm, hL'_other (some v₁) (by simp [h14]) (by simp [h15]), hLm'_ec,
      hec_ne v₂ hy2.symm, hL'_other (some v₂) (by simp [h24]) (by simp [h25]), hLm'_ec,
      hec_ne v₃ hy3.symm, hL'_other (some v₃) (by simp [h34]) (by simp [h35]), hLm'_ec]
    have hsum3_le2 : endCount L_H' (some v₁) + endCount L_H' (some v₂) + endCount L_H' (some v₃) ≤ 2 := by
      have h123 : ∑ z ∈ ({some v₁, some v₂, some v₃} : Finset (Option W)), endCount L_H' z =
          endCount L_H' (some v₁) + endCount L_H' (some v₂) + endCount L_H' (some v₃) := by
        rw [Finset.sum_insert (by simp [h12, h13]), Finset.sum_pair (by simp [h23]), add_assoc]
      rw [← h123]
      have hsub : ({some v₁, some v₂, some v₃} : Finset (Option W)) =
          (C1OrderedEvenMatching.evenVerts H').erase (some y) := by
        rw [hVE_H', Finset.erase_insert (by simp [hy1, hy2, hy3])]
      rw [hsub]
      have hsubS : (evenSupport H' L_H').erase (some y) ⊆
          (C1OrderedEvenMatching.evenVerts H').erase (some y) :=
        Finset.erase_subset_erase _ (fun z hz => Finset.mem_filter.mpr ⟨Finset.mem_univ z, (mem_evenSupport.mp hz).1⟩)
      rw [← Finset.sum_sdiff hsubS]
      have hz : ∑ z ∈ ((C1OrderedEvenMatching.evenVerts H').erase (some y)) \
          ((evenSupport H' L_H').erase (some y)), endCount L_H' z = 0 := by
        refine Finset.sum_eq_zero (fun z hz => ?_)
        have hzE := Finset.mem_of_mem_erase (Finset.mem_sdiff.mp hz).1
        have hzy := Finset.ne_of_mem_erase (Finset.mem_sdiff.mp hz).1
        have hz_ev : Even (H'.degree z) := (Finset.mem_filter.mp hzE).2
        rcases hclH'.2.2 z hz_ev with h0 | h2
        · exact h0
        · exact absurd (Finset.mem_erase.mpr ⟨hzy, mem_evenSupport.mpr ⟨hz_ev, h2⟩⟩) (Finset.mem_sdiff.mp hz).2
      have h2s : ∑ z ∈ (evenSupport H' L_H').erase (some y), endCount L_H' z =
          2 * ((evenSupport H' L_H').erase (some y)).card := by
        rw [Finset.sum_congr rfl (fun z hz => (mem_evenSupport.mp (Finset.mem_of_mem_erase hz)).2),
          Finset.sum_const, smul_eq_mul, mul_comm]
      rw [hz, zero_add, h2s, Finset.card_erase_of_mem hyS']; omega
    omega

end Erdos583.T2DAllG5OddBase
