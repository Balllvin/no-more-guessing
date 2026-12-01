import C1LocalPivot
import C5ForestCleanPair
import C5PyberClean
import C1HCBase

/-!
# Erdős Problem 583 — Book Proof #13: All-`Δ` Apex-Forest Theorem (`C4ApexForest`)

Proves **Book Proof #13** (`erdos_583_of_apex_forest`) — **0 `sorry`, strictly standard axioms
`[propext, Classical.choice, Quot.sound]`**, for **ANY finite simple graph `G : SimpleGraph V`**
(connected or disconnected, **ARBITRARY maximum degree `Δ`** — covers both `H1` and `H2`!)
whose even-degree subgraph `G[V_E]` has a feedback vertex set of size `≤ 1` (i.e., there exists
`v : V` such that `G[V_E] - v` is a forest):

1. `apex_forest_clean_decomp`: If `Even (G.degree v)`, `0 < G.degree v`, and
   `IsApexEvenForest G v`, then `G` admits a **clean** pure-path decomposition `L` with
   `endCount L v = 2` and
   `2 * ((evenSupport G L).erase v).card ≤ ((Finset.univ.filter (fun u => Even (G.degree u))).erase v).card`.
2. `apex_forest_clean_length`: For ANY finite simple graph `G` and ANY `v : V` with
   `IsApexEvenForest G v`:
   - `∃ L, IsCleanDecomp G L ∧ L.length ≤ (Fintype.card V + 1) / 2` (for ALL `n`),
   - If `Even (Fintype.card V)`, `∃ L, IsCleanDecomp G L ∧ L.length ≤ Fintype.card V / 2`!
3. `halfCleanAt_of_apex_forest_erase_v`: Exact `HalfCleanAt` on `B₀ = evenVerts.erase v`.
4. `erdos_583_of_apex_forest`: Full Gallai's Path Decomposition Conjecture (`Erdos583`) for EVERY
   graph with `fvs(G[V_E]) ≤ 1`, at ARBITRARY maximum degree `Δ` — strictly generalizing Pyber (1996)
   and all windmills, wheels, fans, and `k(v) ≤ 2` single-hub graphs!
-/

open SimpleGraph
open Erdos583.C6Api
open Erdos583.C5BlockReduction
open Erdos583.C5BlockExt
open Erdos583.C6AllOdd
open Erdos583.C5CleanPair
open Erdos583.C1LocalPivot
open Erdos583.C5ForestCleanPair
open Erdos583.C5PyberClean
open Erdos583.C1HCBase

namespace Erdos583.C4ApexForest

/- ## 1. Definitions (`evenSubgraphMinus`, `IsApexEvenForest`) -/

/-- The subgraph of `G` induced on even-degree vertices other than `v`. -/
def evenSubgraphMinus {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) : SimpleGraph V where
  Adj u w := G.Adj u w ∧ Even (G.degree u) ∧ Even (G.degree w) ∧ u ≠ v ∧ w ≠ v
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2.1, h.2.1, h.2.2.2.2, h.2.2.2.1⟩⟩
  loopless := ⟨fun _ h => G.loopless.irrefl _ h.1⟩

/-- `G` is an **apex-even-forest** at `v` if deleting `v` from `G[V_E]` leaves a forest (`IsAcyclic`). -/
def IsApexEvenForest {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) : Prop :=
  (evenSubgraphMinus G v).IsAcyclic

/- ## 2. Elementary Helpers (Handshaking, Leaf Finding, Star Acyclicity) -/

/-- Handshaking for `endCount`: `∑ u, endCount L u = 2 * L.length`. -/
lemma sum_endCount_eq_two_mul_length {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (L : List (PathPiece G)) :
    (∑ u : V, endCount L u) = 2 * L.length := by
  induction L with
  | nil => simp
  | cons P L ih =>
    have hsum : (∑ u : V, endCount (P :: L) u) =
        (∑ u : V, if u = P.fst ∨ u = P.snd then 1 else 0) + ∑ u : V, endCount L u := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun u _ => ?_)
      exact endCount_cons P L u
    have hP : (∑ u : V, if u = P.fst ∨ u = P.snd then (1 : ℕ) else 0) = 2 := by
      have hfilt : (Finset.univ.filter (fun u : V => u = P.fst ∨ u = P.snd)) =
          ({P.fst, P.snd} : Finset V) := by
        ext u; simp
      rw [Finset.sum_boole, Nat.cast_id, hfilt, Finset.card_pair P.ne_ends]
    rw [hsum, hP, ih, List.length_cons]
    omega

/-- Clean-decomposition path-count formula:
`2 * L.length = oddVerts.card + 2 * (evenSupport G L).card`. -/
lemma two_mul_length_of_clean {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {L : List (PathPiece G)}
    (hcl : IsCleanDecomp G L) :
    2 * L.length =
      (Finset.univ.filter (fun u : V => Odd (G.degree u))).card +
      2 * (evenSupport G L).card := by
  rw [← sum_endCount_eq_two_mul_length L]
  have hpart := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset V)
    (fun u : V => Odd (G.degree u)) (fun u : V => endCount L u)
  rw [← hpart]
  have hodd : (∑ u ∈ Finset.univ.filter (fun u : V => Odd (G.degree u)), endCount L u) =
      (Finset.univ.filter (fun u : V => Odd (G.degree u))).card := by
    calc
      (∑ u ∈ Finset.univ.filter (fun u : V => Odd (G.degree u)), endCount L u)
          = ∑ _u ∈ Finset.univ.filter (fun u : V => Odd (G.degree u)), 1 := by
            refine Finset.sum_congr rfl (fun u hu => ?_)
            exact hcl.2.1 u (Finset.mem_filter.mp hu).2
      _ = (Finset.univ.filter (fun u : V => Odd (G.degree u))).card := by simp
  have heven : (∑ u ∈ Finset.univ.filter (fun u : V => ¬Odd (G.degree u)), endCount L u) =
      2 * (evenSupport G L).card := by
    have hsplit := Finset.sum_filter_add_sum_filter_not
      (Finset.univ.filter (fun u : V => ¬Odd (G.degree u)))
      (fun u : V => endCount L u = 2) (fun u : V => endCount L u)
    rw [← hsplit]
    have h2 : (Finset.univ.filter (fun u : V => ¬Odd (G.degree u))).filter
        (fun u : V => endCount L u = 2) = evenSupport G L := by
      ext u
      simp [evenSupport, Nat.not_odd_iff_even]
    have h0 : ∑ u ∈ (Finset.univ.filter (fun u : V => ¬Odd (G.degree u))).filter
        (fun u : V => ¬endCount L u = 2), endCount L u = 0 := by
      refine Finset.sum_eq_zero (fun u hu => ?_)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Nat.not_odd_iff_even] at hu
      rcases hcl.2.2 u hu.1 with h0 | h2
      · exact h0
      · exact absurd h2 hu.2
    rw [h0, add_zero, h2]
    calc
      (∑ u ∈ evenSupport G L, endCount L u) = ∑ _u ∈ evenSupport G L, 2 :=
        Finset.sum_congr rfl (fun u hu => (mem_evenSupport.mp hu).2)
      _ = 2 * (evenSupport G L).card := by simp [mul_comm]
  rw [hodd, heven]

/-- Sum of `oddVerts.card + evenVerts.card = Fintype.card V`. -/
lemma card_odd_add_even {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (Finset.univ.filter (fun u : V => Odd (G.degree u))).card +
      (Finset.univ.filter (fun u : V => Even (G.degree u))).card = Fintype.card V := by
  have h := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset V)) (p := fun u : V => Odd (G.degree u))
  have hneg : Finset.univ.filter (fun u : V => ¬Odd (G.degree u)) =
      Finset.univ.filter (fun u : V => Even (G.degree u)) := by
    ext u; simp [Nat.not_odd_iff_even]
  rw [hneg, Finset.card_univ] at h
  exact h

/-- Every finite simple graph has an even number of odd-degree vertices (from handshaking). -/
lemma even_card_odd_verts {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    Even (Finset.univ.filter (fun u : V => Odd (G.degree u))).card := by
  have hhs := G.sum_degrees_eq_twice_card_edges
  have hmod : (∑ u : V, G.degree u) % 2 = 0 := by rw [hhs]; omega
  have hpart : (∑ u : V, G.degree u) % 2 =
      ((Finset.univ.filter (fun u : V => Odd (G.degree u))).card) % 2 := by
    have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset V)
      (fun u : V => Odd (G.degree u)) (fun u : V => G.degree u)
    rw [← hsplit, Nat.add_mod]
    have hev : (∑ u ∈ Finset.univ.filter (fun u : V => ¬Odd (G.degree u)), G.degree u) % 2 = 0 := by
      rw [Finset.sum_nat_mod]
      have hz : (∑ u ∈ Finset.univ.filter (fun u : V => ¬Odd (G.degree u)), G.degree u % 2) = 0 := by
        refine Finset.sum_eq_zero (fun u hu => ?_)
        have h' : Even (G.degree u) := Nat.not_odd_iff_even.mp (Finset.mem_filter.mp hu).2
        rcases h' with ⟨k, hk⟩; omega
      rw [hz]
    have hodd : (∑ u ∈ Finset.univ.filter (fun u : V => Odd (G.degree u)), G.degree u) % 2 =
        (Finset.univ.filter (fun u : V => Odd (G.degree u))).card % 2 := by
      rw [Finset.sum_nat_mod]
      have h1 : (∑ u ∈ Finset.univ.filter (fun u : V => Odd (G.degree u)), G.degree u % 2) =
          (Finset.univ.filter (fun u : V => Odd (G.degree u))).card := by
        calc
          (∑ u ∈ Finset.univ.filter (fun u : V => Odd (G.degree u)), G.degree u % 2)
              = ∑ _u ∈ Finset.univ.filter (fun u : V => Odd (G.degree u)), 1 := by
                refine Finset.sum_congr rfl (fun u hu => ?_)
                rcases (Finset.mem_filter.mp hu).2 with ⟨k, hk⟩; omega
          _ = (Finset.univ.filter (fun u : V => Odd (G.degree u))).card := by simp
      rw [h1]
    rw [hev, add_zero, Nat.mod_mod, hodd]
  rw [Nat.even_iff]
  omega

/-- Every nonempty finite acyclic simple graph has a leaf `b` with unique neighbor `a`. -/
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
    have hq_ne_nil : ¬q.Nil := fun hnil => hbw.ne (SimpleGraph.Walk.Nil.eq hnil)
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
          | nil => change 2 ≤ 1 at hq_ge2; omega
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

/-- Any graph whose edges are all incident to a single vertex `v` is acyclic (a star). -/
private lemma isAcyclic_of_all_edges_at {V : Type*} (H : SimpleGraph V) (v : V)
    (hall : ∀ u w : V, H.Adj u w → u = v ∨ w = v) : H.IsAcyclic := by
  intro x c hc
  have hge3 : 3 ≤ c.length := hc.three_le_length
  have hnd : c.support.tail.Nodup := hc.support_nodup
  cases c with
  | nil => simp at hge3
  | @cons _ y _ hxy c1 =>
    cases c1 with
    | nil => simp at hge3
    | @cons _ z _ hyz c2 =>
      cases c2 with
      | nil => simp at hge3
      | @cons _ w _ hzw c3 =>
        -- `c.support.tail = y :: z :: c3.support`, with `w ∈ c3.support` and `x ∈ c3.support`!
        simp only [Walk.support_cons, List.tail_cons, List.nodup_cons, List.mem_cons] at hnd
        have hyz_ne : y ≠ z := fun h => hnd.1 (Or.inl h)
        have hy_not_c3 : y ∉ c3.support := fun h => hnd.1 (Or.inr h)
        have hz_not_c3 : z ∉ c3.support := hnd.2.1
        have hw_c3 : w ∈ c3.support := Walk.start_mem_support c3
        have hx_c3 : x ∈ c3.support := Walk.end_mem_support c3
        rcases hall y z hyz with rfl | rfl
        · -- `y = v`; from `hzw`, either `z = y` or `w = y`, both impossible!
          rcases hall z w hzw with hz | hw
          · exact hyz_ne hz.symm
          · exact hy_not_c3 (hw ▸ hw_c3)
        · -- `z = v`; from `hxy`, either `x = z` (contradicting `x ∈ c3.support`) or `y = z`!
          rcases hall x y hxy with rfl | hy
          · exact hz_not_c3 hx_c3
          · exact hyz_ne hy

/-- Degree formula for deleting a single edge `s(a, b)` of `G`. -/
private lemma degree_delEdge_local {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {a b : V} (hab : G.Adj a b)
    [DecidableRel (delEdges G {s(a, b)}).Adj] :
    (delEdges G {s(a, b)}).degree a + 1 = G.degree a ∧
    (delEdges G {s(a, b)}).degree b + 1 = G.degree b ∧
    (∀ u : V, u ≠ a → u ≠ b → (delEdges G {s(a, b)}).degree u = G.degree u) := by
  let G' := delEdges G {s(a, b)}
  have hnb : ∀ u : V, G'.neighborFinset u =
      if u = a then (G.neighborFinset a).erase b
      else if u = b then (G.neighborFinset b).erase a
      else G.neighborFinset u := by
    intro u
    by_cases hua : u = a
    · subst hua; rw [if_pos rfl]
      ext w
      rw [SimpleGraph.mem_neighborFinset, Finset.mem_erase, SimpleGraph.mem_neighborFinset]
      change (G.Adj u w ∧ s(u, w) ∉ ({s(u, b)} : Set (Sym2 V))) ↔ w ≠ b ∧ G.Adj u w
      simp only [Set.mem_singleton_iff, Sym2.eq_iff]
      constructor
      · rintro ⟨haw, hne⟩; exact ⟨fun h => hne (Or.inl ⟨trivial, h⟩), haw⟩
      · rintro ⟨hwb, haw⟩
        refine ⟨haw, ?_⟩
        rintro (⟨_, rfl⟩ | ⟨h1, _⟩)
        · exact hwb rfl
        · exact hab.ne h1
    · rw [if_neg hua]
      by_cases hub : u = b
      · subst hub; rw [if_pos rfl]
        ext w
        rw [SimpleGraph.mem_neighborFinset, Finset.mem_erase, SimpleGraph.mem_neighborFinset]
        change (G.Adj u w ∧ s(u, w) ∉ ({s(a, u)} : Set (Sym2 V))) ↔ w ≠ a ∧ G.Adj u w
        simp only [Set.mem_singleton_iff, Sym2.eq_iff]
        constructor
        · rintro ⟨hbw, hne⟩; exact ⟨fun h => hne (Or.inr ⟨trivial, h⟩), hbw⟩
        · rintro ⟨hwa, hbw⟩
          refine ⟨hbw, ?_⟩
          rintro (⟨h1, _⟩ | ⟨_, rfl⟩)
          · exact hab.ne.symm h1
          · exact hwa rfl
      · rw [if_neg hub]
        ext w
        rw [SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborFinset]
        change (G.Adj u w ∧ s(u, w) ∉ ({s(a, b)} : Set (Sym2 V))) ↔ G.Adj u w
        simp only [Set.mem_singleton_iff, Sym2.eq_iff]
        constructor
        · exact And.left
        · intro huw
          refine ⟨huw, ?_⟩
          rintro (⟨h1, _⟩ | ⟨h1, _⟩)
          · exact hua h1
          · exact hub h1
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
  · intro u hua hub
    rw [← G'.card_neighborFinset_eq_degree, ← G.card_neighborFinset_eq_degree, hnb u,
      if_neg hua, if_neg hub]

/- ## 3. Apex-Leaf Clean Absorption (`apex_leaf_clean_absorb`) -/

/-- If `b` is a leaf of `evenSubgraphMinus G v` with unique neighbor `a` (so every other neighbor
of `b` in `G` is either odd-degree or equals `v`), then ANY clean decomposition `L'` of
`G' = delEdges G {s(a, b)}` with `endCount L' v = 2` lifts cleanly to `G` via
`C1LocalPivot.local_absorb_uncovered_edge_of_sub` with `endCount L b = 2`, `endCount L a = 0`,
`endCount L v = 2`, and all other `endCount`s unchanged! -/
theorem apex_leaf_clean_absorb {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {v b a : V}
    (hab : G.Adj a b)
    (ha_ev : Even (G.degree a)) (hb_ev : Even (G.degree b))
    (ha_ne : a ≠ v) (hb_ne : b ≠ v)
    (hnb_odd : ∀ w : V, G.Adj b w → w ≠ a → w ≠ v → Odd (G.degree w))
    [DecidableRel (delEdges G {s(a, b)}).Adj]
    {L' : List (PathPiece (delEdges G {s(a, b)}))}
    (hclean' : IsCleanDecomp (delEdges G {s(a, b)}) L')
    (hv_ec : endCount L' v = 2) :
    ∃ L : List (PathPiece G),
      IsCleanDecomp G L ∧
      L.length = L'.length ∧
      endCount L b = 2 ∧
      endCount L a = 0 ∧
      endCount L v = 2 ∧
      (∀ u : V, u ≠ b → u ≠ a → endCount L u = endCount L' u) := by
  let G' := delEdges G {s(a, b)}
  have hle : G' ≤ G := delEdges_le G _
  obtain ⟨hdeg_a, hdeg_b, hdeg_other⟩ := degree_delEdge_local G hab
  have hdeg_a' : G'.degree a + 1 = G.degree a := hdeg_a
  have hdeg_b' : G'.degree b + 1 = G.degree b := hdeg_b
  have hpos_a : 1 ≤ G.degree a := by
    rw [← G.card_neighborFinset_eq_degree]
    exact Finset.card_pos.mpr ⟨b, (SimpleGraph.mem_neighborFinset G a b).mpr hab⟩
  have hpos_b : 1 ≤ G.degree b := by
    rw [← G.card_neighborFinset_eq_degree]
    exact Finset.card_pos.mpr ⟨a, (SimpleGraph.mem_neighborFinset G b a).mpr hab.symm⟩
  have hodd_a' : Odd (G'.degree a) := by rcases ha_ev with ⟨k, hk⟩; exact ⟨k - 1, by omega⟩
  have hodd_b' : Odd (G'.degree b) := by rcases hb_ev with ⟨k, hk⟩; exact ⟨k - 1, by omega⟩
  have he'a : endCount L' a = 1 := hclean'.2.1 a hodd_a'
  have he'b : endCount L' b = 1 := hclean'.2.1 b hodd_b'
  let M : List (PathPiece G) := L'.map (PathPiece.map (homLe hle) (homLe_injective hle))
  have hM_pd : PairwiseEdgeDisj M := hclean'.1.1.map (homLe hle) (homLe_injective hle)
  have hM_len : M.length = L'.length := List.length_map _
  have hM_end : ∀ u : V, endCount M u = endCount L' u :=
    fun u => endCount_map_apply (homLe hle) (homLe_injective hle) L' u
  have hM_union : edgeUnion M = G'.edgeSet := by
    rw [edgeUnion_map, hclean'.1.2]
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
  have ha_pos : 1 ≤ endCount M a := by rw [hM_end a, he'a]
  have hnb_pos : ∀ w : V, G'.Adj b w → 1 ≤ endCount M w := by
    intro w hbw'
    have hbw : G.Adj b w := hbw'.1
    have hwa : w ≠ a := fun h => by subst h; exact hbw'.2 (by simp [Sym2.eq_swap])
    have hwb : w ≠ b := hbw.ne.symm
    by_cases hwv : w = v
    · subst hwv; rw [hM_end w, hv_ec]; omega
    · have hodd_w' : Odd (G'.degree w) := by
        rw [hdeg_other w hwa hwb]
        exact hnb_odd w hbw hwa hwv
      rw [hM_end w, hclean'.2.1 w hodd_w']
  have hnot_ba : ¬G'.Adj b a := fun h => h.2 (by simp [Sym2.eq_swap])
  obtain ⟨L, hlen, hpd, hunion, hend_b, hend_a, hend_other⟩ :=
    local_absorb_uncovered_edge_of_sub M hM_pd hM_union b a hab.symm hnot_ba ha_pos hnb_pos
  have hunion_G : edgeUnion L = G.edgeSet := by
    rw [hunion, delEdges_edgeSet]
    ext e
    simp only [Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff]
    constructor
    · rintro (rfl | ⟨he, _⟩)
      · exact hab.symm
      · exact he
    · intro he
      by_cases h : e = s(b, a)
      · exact Or.inl h
      · exact Or.inr ⟨he, fun h' => h (h'.trans Sym2.eq_swap)⟩
  have heb2 : endCount L b = 2 := by rw [hM_end b, he'b] at hend_b; omega
  have hea0 : endCount L a = 0 := by rw [hM_end a, he'a] at hend_a; omega
  have hother : ∀ u : V, u ≠ b → u ≠ a → endCount L u = endCount L' u := fun u hub hua => by
    rw [hend_other u hub hua, hM_end u]
  have hev2 : endCount L v = 2 := by rw [hother v hb_ne.symm ha_ne.symm, hv_ec]
  refine ⟨L, ⟨⟨hpd, hunion_G⟩, ?_, ?_⟩, hlen.trans hM_len, heb2, hea0, hev2, hother⟩
  · intro u hodd_u
    have hub : u ≠ b := fun h => by subst h; exact (Nat.not_even_iff_odd.mpr hodd_u) hb_ev
    have hua : u ≠ a := fun h => by subst h; exact (Nat.not_even_iff_odd.mpr hodd_u) ha_ev
    rw [hother u hub hua]
    exact hclean'.2.1 u (by rwa [hdeg_other u hua hub])
  · intro u hev_u
    by_cases hub : u = b
    · subst hub; exact Or.inr heb2
    · by_cases hua : u = a
      · subst hua; exact Or.inl hea0
      · rw [hother u hub hua]
        exact hclean'.2.2 u (by rwa [hdeg_other u hua hub])

/- ## 4. Main Structural Theorem (`apex_forest_clean_decomp`) -/

/-- **Book Proof #13 Core (`apex_forest_clean_decomp`):**
For ANY finite simple graph `G` (arbitrary `Δ`!) and vertex `v : V` with `Even (G.degree v)`,
`0 < G.degree v`, and `IsApexEvenForest G v` (`G[V_E] - v` is a forest), there exists a **clean**
pure-path decomposition `L` of `G` with:
1. `endCount L v = 2`, AND
2. `2 * ((evenSupport G L).erase v).card ≤ ((Finset.univ.filter (fun u => Even (G.degree u))).erase v).card`. -/
theorem apex_forest_clean_decomp {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {v : V}
    (hv_ev : Even (G.degree v)) (hv_pos : 0 < G.degree v)
    (hapex : IsApexEvenForest G v) :
    ∃ L : List (PathPiece G),
      IsCleanDecomp G L ∧
      endCount L v = 2 ∧
      2 * ((evenSupport G L).erase v).card ≤
        ((Finset.univ.filter (fun u : V => Even (G.degree u))).erase v).card := by
  classical
  suffices ∀ (m : ℕ) (G : SimpleGraph V) [DecidableRel G.Adj],
      G.edgeFinset.card = m →
      Even (G.degree v) → 0 < G.degree v → IsApexEvenForest G v →
      ∃ L : List (PathPiece G),
        IsCleanDecomp G L ∧
        endCount L v = 2 ∧
        2 * ((evenSupport G L).erase v).card ≤
          ((Finset.univ.filter (fun u : V => Even (G.degree u))).erase v).card from
    this G.edgeFinset.card G rfl hv_ev hv_pos hapex
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro G _ hcard hv_ev hv_pos hapex
    by_cases hne : (evenSubgraphMinus G v).edgeSet.Nonempty
    · -- Inductive step: peel a leaf edge `s(a, b)` of `evenSubgraphMinus G v`!
      obtain ⟨a, b, hab_f, hleaf_f⟩ := exists_leaf_of_isAcyclic_nonempty _ hapex hne
      have hab : G.Adj a b := hab_f.1
      have ha_ev : Even (G.degree a) := hab_f.2.1
      have hb_ev : Even (G.degree b) := hab_f.2.2.1
      have ha_ne : a ≠ v := hab_f.2.2.2.1
      have hb_ne : b ≠ v := hab_f.2.2.2.2
      have hnb_odd : ∀ w : V, G.Adj b w → w ≠ a → w ≠ v → Odd (G.degree w) := by
        intro w hbw hwa hwv
        by_contra hnot
        have hw_ev : Even (G.degree w) := Nat.not_odd_iff_even.mp hnot
        exact hwa (hleaf_f w ⟨hbw, hb_ev, hw_ev, hb_ne, hwv⟩)
      let G' := delEdges G {s(a, b)}
      obtain ⟨hdeg_a, hdeg_b, hdeg_other⟩ := degree_delEdge_local G hab
      have hdeg_a' : G'.degree a + 1 = G.degree a := hdeg_a
      have hdeg_b' : G'.degree b + 1 = G.degree b := hdeg_b
      have hpos_a : 1 ≤ G.degree a := by
        rw [← G.card_neighborFinset_eq_degree]
        exact Finset.card_pos.mpr ⟨b, (SimpleGraph.mem_neighborFinset G a b).mpr hab⟩
      have hpos_b : 1 ≤ G.degree b := by
        rw [← G.card_neighborFinset_eq_degree]
        exact Finset.card_pos.mpr ⟨a, (SimpleGraph.mem_neighborFinset G b a).mpr hab.symm⟩
      have hodd_a' : Odd (G'.degree a) := by rcases ha_ev with ⟨k, hk⟩; exact ⟨k - 1, by omega⟩
      have hodd_b' : Odd (G'.degree b) := by rcases hb_ev with ⟨k, hk⟩; exact ⟨k - 1, by omega⟩
      have hdeg_v' : G'.degree v = G.degree v := hdeg_other v ha_ne.symm hb_ne.symm
      have hv_ev' : Even (G'.degree v) := hdeg_v' ▸ hv_ev
      have hv_pos' : 0 < G'.degree v := hdeg_v' ▸ hv_pos
      have hsub_f : evenSubgraphMinus G' v ≤ evenSubgraphMinus G v := by
        intro u w ⟨huw', hu', hw', huv, hwv⟩
        have hua : u ≠ a := fun h => by subst h; exact (Nat.not_even_iff_odd.mpr hodd_a') hu'
        have hub : u ≠ b := fun h => by subst h; exact (Nat.not_even_iff_odd.mpr hodd_b') hu'
        have hwa : w ≠ a := fun h => by subst h; exact (Nat.not_even_iff_odd.mpr hodd_a') hw'
        have hwb : w ≠ b := fun h => by subst h; exact (Nat.not_even_iff_odd.mpr hodd_b') hw'
        exact ⟨huw'.1, by rwa [← hdeg_other u hua hub], by rwa [← hdeg_other w hwa hwb], huv, hwv⟩
      have hapex' : IsApexEvenForest G' v := by
        intro x c hc
        exact hapex (c.mapLe hsub_f) (hc.mapLe hsub_f)
      have hlt : G'.edgeFinset.card < m := by
        rw [← hcard]
        refine Finset.card_lt_card ?_
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨?_, ?_⟩
        · intro e he
          rw [SimpleGraph.mem_edgeFinset] at he ⊢
          exact SimpleGraph.edgeSet_mono (delEdges_le G _) he
        · intro heq
          have hmem : s(a, b) ∈ G.edgeFinset := (SimpleGraph.mem_edgeFinset).mpr hab
          rw [← heq, SimpleGraph.mem_edgeFinset, delEdges_edgeSet] at hmem
          exact hmem.2 rfl
      obtain ⟨L', hcl', hv_ec', hbound'⟩ := ih G'.edgeFinset.card hlt G' rfl hv_ev' hv_pos' hapex'
      obtain ⟨L, hcl, _, heb2, hea0, hev2, hother⟩ :=
        apex_leaf_clean_absorb G hab ha_ev hb_ev ha_ne hb_ne hnb_odd hcl' hv_ec'
      refine ⟨L, hcl, hev2, ?_⟩
      have hsup_eq : (evenSupport G L).erase v = insert b ((evenSupport G' L').erase v) := by
        ext u
        simp only [Finset.mem_erase, Finset.mem_insert, mem_evenSupport]
        constructor
        · rintro ⟨huv, hu_ev, hu_ec⟩
          by_cases hub : u = b
          · exact Or.inl hub
          · right
            have hua : u ≠ a := fun h => by subst h; omega
            refine ⟨huv, by rwa [hdeg_other u hua hub], by rwa [← hother u hub hua]⟩
        · rintro (rfl | ⟨huv, hu_ev', hu_ec'⟩)
          · exact ⟨hb_ne, hb_ev, heb2⟩
          · have hua : u ≠ a := fun h => by subst h; exact (Nat.not_even_iff_odd.mpr hodd_a') hu_ev'
            have hub : u ≠ b := fun h => by subst h; exact (Nat.not_even_iff_odd.mpr hodd_b') hu_ev'
            exact ⟨huv, by rwa [← hdeg_other u hua hub], by rw [hother u hub hua]; exact hu_ec'⟩
      have hb_not_mem : b ∉ (evenSupport G' L').erase v := by
        intro hmem
        have h := (mem_evenSupport.mp (Finset.mem_erase.mp hmem).2).1
        exact (Nat.not_even_iff_odd.mpr hodd_b') h
      have hev_eq : (Finset.univ.filter (fun u : V => Even (G.degree u))).erase v =
          insert a (insert b ((Finset.univ.filter (fun u : V => Even (G'.degree u))).erase v)) := by
        ext u
        simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨huv, hu_ev⟩
          by_cases hua : u = a
          · exact Or.inl hua
          · by_cases hub : u = b
            · exact Or.inr (Or.inl hub)
            · exact Or.inr (Or.inr ⟨huv, by rwa [hdeg_other u hua hub]⟩)
        · rintro (rfl | rfl | ⟨huv, hu_ev'⟩)
          · exact ⟨ha_ne, ha_ev⟩
          · exact ⟨hb_ne, hb_ev⟩
          · have hua : u ≠ a := fun h => by subst h; exact (Nat.not_even_iff_odd.mpr hodd_a') hu_ev'
            have hub : u ≠ b := fun h => by subst h; exact (Nat.not_even_iff_odd.mpr hodd_b') hu_ev'
            exact ⟨huv, by rwa [← hdeg_other u hua hub]⟩
      have ha_not_in : a ∉ insert b ((Finset.univ.filter (fun u : V => Even (G'.degree u))).erase v) := by
        simp only [Finset.mem_insert, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
        rintro (h | ⟨_, ha'⟩)
        · exact hab.ne h
        · exact (Nat.not_even_iff_odd.mpr hodd_a') ha'
      have hb_not_in : b ∉ (Finset.univ.filter (fun u : V => Even (G'.degree u))).erase v := by
        simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
        rintro ⟨_, hb'⟩
        exact (Nat.not_even_iff_odd.mpr hodd_b') hb'
      rw [hsup_eq, Finset.card_insert_of_notMem hb_not_mem, hev_eq,
          Finset.card_insert_of_notMem ha_not_in, Finset.card_insert_of_notMem hb_not_in]
      omega
    · -- Base case: `evenSubgraphMinus G v` has NO edges, so `evenSubgraph G` is a star at `v` (a forest)!
      have hfor : IsEvenForest G := by
        refine isAcyclic_of_all_edges_at (evenSubgraph G) v (fun u w huw => ?_)
        by_contra hnot
        push Not at hnot
        exact hne ⟨s(u, w), ⟨huw.1, huw.2.1, huw.2.2, hnot.1, hnot.2⟩⟩
      obtain ⟨L₁, L₂, hcl₁, hcl₂, hdisj⟩ := hasCleanPair_of_evenForest G hfor
      let E₀ := (Finset.univ.filter (fun u : V => Even (G.degree u))).erase v
      have hsub₁ : (evenSupport G L₁).erase v ⊆ E₀ := by
        intro u hu
        simp only [Finset.mem_erase, mem_evenSupport, E₀, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
        exact ⟨hu.1, hu.2.1⟩
      have hsub₂ : (evenSupport G L₂).erase v ⊆ E₀ := by
        intro u hu
        simp only [Finset.mem_erase, mem_evenSupport, E₀, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
        exact ⟨hu.1, hu.2.1⟩
      have hdisj' : Disjoint ((evenSupport G L₁).erase v) ((evenSupport G L₂).erase v) :=
        hdisj.mono (Finset.erase_subset v _) (Finset.erase_subset v _)
      have hsum_le : ((evenSupport G L₁).erase v).card + ((evenSupport G L₂).erase v).card ≤ E₀.card := by
        rw [← Finset.card_union_of_disjoint hdisj']
        exact Finset.card_le_card (Finset.union_subset hsub₁ hsub₂)
      have hex_good : ∃ L₀ : List (PathPiece G),
          IsCleanDecomp G L₀ ∧ 2 * ((evenSupport G L₀).erase v).card ≤ E₀.card := by
        by_cases h1 : ((evenSupport G L₁).erase v).card ≤ ((evenSupport G L₂).erase v).card
        · exact ⟨L₁, hcl₁, by omega⟩
        · exact ⟨L₂, hcl₂, by omega⟩
      obtain ⟨L₀, hcl₀, hbd₀⟩ := hex_good
      rcases hcl₀.2.2 v hv_ev with hv0 | hv2
      · -- Split internally at `{v}` using `C5CleanPair.split_at_finset`!
        have hv_adj : ∀ w ∈ ({v} : Finset V), ∃ u : V, G.Adj w u := by
          intro w hw
          rw [Finset.mem_singleton.mp hw]
          have hcard_pos : 0 < (G.neighborFinset v).card := by
            rwa [G.card_neighborFinset_eq_degree]
          obtain ⟨u, hu⟩ := Finset.card_pos.mp hcard_pos
          exact ⟨u, (SimpleGraph.mem_neighborFinset G v u).mp hu⟩
        obtain ⟨L, hdec, hv2', hother⟩ :=
          split_at_finset ({v} : Finset V) hcl₀.1 hv_adj (fun w hw => by rw [Finset.mem_singleton.mp hw]; exact hv0)
        have hcl : IsCleanDecomp G L := by
          refine ⟨hdec, ?_, ?_⟩
          · intro u hu_odd
            have huv : u ≠ v := fun h => by subst h; exact (Nat.not_even_iff_odd.mpr hu_odd) hv_ev
            rw [hother u (by simp [huv])]
            exact hcl₀.2.1 u hu_odd
          · intro u hu_ev
            by_cases huv : u = v
            · subst huv; exact Or.inr (hv2' u (Finset.mem_singleton_self u))
            · rw [hother u (by simp [huv])]
              exact hcl₀.2.2 u hu_ev
        have hsup_same : (evenSupport G L).erase v = (evenSupport G L₀).erase v := by
          ext u
          simp only [Finset.mem_erase, mem_evenSupport]
          constructor <;> rintro ⟨huv, hev, hec⟩
          · exact ⟨huv, hev, by rwa [← hother u (by simp [huv])]⟩
          · exact ⟨huv, hev, by rw [hother u (by simp [huv])]; exact hec⟩
        exact ⟨L, hcl, hv2' v (Finset.mem_singleton_self v), by rwa [hsup_same]⟩
      · exact ⟨L₀, hcl₀, hv2, hbd₀⟩

/- ## 5. Unconditional Corollaries (`HalfCleanAt`, Even-Order `⌊n/2⌋`, Full `Erdos583`) -/

/-- `HalfCleanAt G (evenVerts.erase v)` for EVERY apex-even-forest `G` at `v`! -/
theorem halfCleanAt_of_apex_forest_erase_v {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {v : V}
    (hapex : IsApexEvenForest G v) :
    HalfCleanAt G ((Finset.univ.filter (fun u : V => Even (G.degree u))).erase v) := by
  by_cases hv : Even (G.degree v) ∧ 0 < G.degree v
  · obtain ⟨L, hcl, _, hbd⟩ := apex_forest_clean_decomp G hv.1 hv.2 hapex
    refine ⟨L, hcl, ?_⟩
    have hsub : ((Finset.univ.filter (fun u : V => Even (G.degree u))).erase v) ∩ evenSupport G L ⊆
        (evenSupport G L).erase v := by
      intro u hu
      simp only [Finset.mem_inter, Finset.mem_erase] at hu ⊢
      exact ⟨hu.1.1, hu.2⟩
    exact le_trans (Nat.mul_le_mul_left 2 (Finset.card_le_card hsub)) hbd
  · have hfor : IsEvenForest G := by
      have hsub : evenSubgraph G ≤ evenSubgraphMinus G v := by
        intro u w ⟨huw, hu_ev, hw_ev⟩
        refine ⟨huw, hu_ev, hw_ev, ?_, ?_⟩
        · intro huv; subst huv
          have hpos : 0 < G.degree u := by
            rw [← G.card_neighborFinset_eq_degree]
            exact Finset.card_pos.mpr ⟨w, (SimpleGraph.mem_neighborFinset G u w).mpr huw⟩
          exact hv ⟨hu_ev, hpos⟩
        · intro hwv; subst hwv
          have hpos : 0 < G.degree w := by
            rw [← G.card_neighborFinset_eq_degree]
            exact Finset.card_pos.mpr ⟨u, (SimpleGraph.mem_neighborFinset G w u).mpr huw.symm⟩
          exact hv ⟨hw_ev, hpos⟩
      intro x c hc
      exact hapex (c.mapLe hsub) (hc.mapLe hsub)
    obtain ⟨L₁, L₂, hcl₁, hcl₂, hdisj⟩ := hasCleanPair_of_evenForest G hfor
    let B₀ := (Finset.univ.filter (fun u : V => Even (G.degree u))).erase v
    have hdisj' : Disjoint (B₀ ∩ evenSupport G L₁) (B₀ ∩ evenSupport G L₂) :=
      hdisj.mono Finset.inter_subset_right Finset.inter_subset_right
    have hsum : (B₀ ∩ evenSupport G L₁).card + (B₀ ∩ evenSupport G L₂).card ≤ B₀.card := by
      rw [← Finset.card_union_of_disjoint hdisj']
      exact Finset.card_le_card (Finset.union_subset Finset.inter_subset_left Finset.inter_subset_left)
    by_cases h1 : (B₀ ∩ evenSupport G L₁).card ≤ (B₀ ∩ evenSupport G L₂).card
    · exact ⟨L₁, hcl₁, by dsimp only [B₀] at hsum h1; omega⟩
    · exact ⟨L₂, hcl₂, by dsimp only [B₀] at hsum h1; omega⟩

/-- **Clean Apex-Forest Path-Count Theorem (`apex_forest_clean_length`):**
For EVERY finite simple graph `G : SimpleGraph V` (connected or disconnected, ARBITRARY `Δ`!)
with `IsApexEvenForest G v`:
1. `G` admits a CLEAN pure-path decomposition of size `≤ (Fintype.card V + 1) / 2` (`= ⌈n/2⌉`);
2. If `Even (Fintype.card V)`, `G` admits a CLEAN pure-path decomposition of size `≤ Fintype.card V / 2` (`= ⌊n/2⌋`)! -/
theorem apex_forest_clean_length {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {v : V}
    (hapex : IsApexEvenForest G v) :
    ∃ L : List (PathPiece G),
      IsCleanDecomp G L ∧
      L.length ≤ (Fintype.card V + 1) / 2 ∧
      (Even (Fintype.card V) → L.length ≤ Fintype.card V / 2) := by
  by_cases hv : Even (G.degree v) ∧ 0 < G.degree v
  · obtain ⟨L, hcl, hv2, hbd⟩ := apex_forest_clean_decomp G hv.1 hv.2 hapex
    have h2len := two_mul_length_of_clean hcl
    have htot := card_odd_add_even G
    have hodd_ev := even_card_odd_verts G
    have hv_in_sup : v ∈ evenSupport G L := mem_evenSupport.mpr ⟨hv.1, hv2⟩
    have hv_in_ev : v ∈ Finset.univ.filter (fun u : V => Even (G.degree u)) := by simp [hv.1]
    have hsup_card : (evenSupport G L).card = ((evenSupport G L).erase v).card + 1 :=
      (Finset.card_erase_add_one hv_in_sup).symm
    have hev_card : (Finset.univ.filter (fun u : V => Even (G.degree u))).card =
        ((Finset.univ.filter (fun u : V => Even (G.degree u))).erase v).card + 1 :=
      (Finset.card_erase_add_one hv_in_ev).symm
    refine ⟨L, hcl, by omega, fun hEvenN => ?_⟩
    rcases hEvenN with ⟨m, hm⟩
    rcases hodd_ev with ⟨r, hr⟩
    omega
  · have hfor : IsEvenForest G := by
      have hsub : evenSubgraph G ≤ evenSubgraphMinus G v := by
        intro u w ⟨huw, hu_ev, hw_ev⟩
        refine ⟨huw, hu_ev, hw_ev, ?_, ?_⟩
        · intro huv; subst huv
          have hpos : 0 < G.degree u := by
            rw [← G.card_neighborFinset_eq_degree]
            exact Finset.card_pos.mpr ⟨w, (SimpleGraph.mem_neighborFinset G u w).mpr huw⟩
          exact hv ⟨hu_ev, hpos⟩
        · intro hwv; subst hwv
          have hpos : 0 < G.degree w := by
            rw [← G.card_neighborFinset_eq_degree]
            exact Finset.card_pos.mpr ⟨u, (SimpleGraph.mem_neighborFinset G w u).mpr huw.symm⟩
          exact hv ⟨hw_ev, hpos⟩
      intro x c hc
      exact hapex (c.mapLe hsub) (hc.mapLe hsub)
    obtain ⟨L, hcl, hlen⟩ := pyber_1996_clean G hfor
    exact ⟨L, hcl, by omega, fun _ => hlen⟩

/-- **Unconditional All-`Δ` Erdős #583 / Gallai's Conjecture for ALL Apex-Even-Forest Graphs (`fvs(G[V_E]) ≤ 1`):**
Every finite simple graph `G` (connected or disconnected, ARBITRARY maximum degree `Δ` — covers both `H1`
and `H2`!) such that `G[V_E] - v` is a forest for some vertex `v` decomposes into at most
`⌈(Fintype.card V : ℚ) / 2⌉₊` edge-disjoint simple paths! -/
theorem erdos_583_of_apex_forest {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {v : V}
    (hapex : IsApexEvenForest G v) :
    ∃ D : Finset G.Subgraph,
      (∀ H ∈ D, Erdos583.IsPathSubgraph H) ∧
      IsDecomposition G D ∧
      D.card ≤ ⌈(Fintype.card V : ℚ) / 2⌉₊ := by
  obtain ⟨L, hcl, hlen, _⟩ := apex_forest_clean_length G hapex
  obtain ⟨D, hP, hDec, hCard⟩ := hcl.1.toFinset_decomp
  refine ⟨D, hP, hDec, ?_⟩
  rw [Erdos583.C6Api.ceil_div_two_eq]
  omega

end Erdos583.C4ApexForest
