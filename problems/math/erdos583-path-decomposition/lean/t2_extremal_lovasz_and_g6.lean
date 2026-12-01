import C6UncondG6
import C6LovaszExtremal

/-!
# Erdős Problem 583 — Extended H2/Small-Block ReductionExtremal Lovász Engine & `g ≤ 6` Stack (`T2ExtremalLovaszAndG6`)

Zero `sorry`, zero custom `axiom`, zero `native_decide`, zero `maxHeartbeats`, strictly standard
axioms `[propext, Classical.choice, Quot.sound]`.

## Contents
1. **Universal ALL-`Δ` Extremal `(L_P, L_C)` Cycle-Merging Primitives (100% Unconditional):**
   - `two_cycles_sharing_vertex_to_three_paths`: Any two edge-disjoint cycles sharing a vertex
     decompose into 3 edge-disjoint simple paths.
   - `two_cycles_arc_kill` (**`S3_arc`**): Generalized `S3` replacing two edge-disjoint cycles
     `C₁, C₂` sharing `u` (whose `C₂`-neighbors `a, b` avoid `V(C₁)` and whose last hit `v` on
     `V(C₁)` is `C₁`-adjacent to `u`) by **2 edge-disjoint simple paths**.
   - `triangle_cycle_kill`: Any 3-cycle `C₁` sharing a vertex with ANY edge-disjoint cycle `C₂`
     decomposes into **2 edge-disjoint simple paths**.
   - `minimal_no_S3_arc` & `minimal_no_triangle_cycle_touch`: Direct bans in `IsMinCycleDecomp`.
2. **Unconditional `K₆ - e` Deg-4 Closer (100% Unconditional, ALL `n`, ALL `Δ`):**
   - `erdos_583_of_K6MinusEEven_deg4`: If `IsK6MinusEEven G` with non-adjacent `{u₀, v₀}` and
     `G.degree u₀ = 4`, then `G` satisfies Gallai's conjecture.
3. **Complete 156/156 ALL-`Δ` `g ≤ 6` Reduction Theorem (`erdos_583_of_g_le_six_of_split`):**
   - Isolates the final 2/156 topologies (`IsK6Even`, `IsK6MinusEEven`, ALL `n`, ALL `Δ`) solely
     to the two local Nash-Williams-tight 2-piece splitting predicates `PCSplitHyp` & `CCSplitHyp`.
-/

set_option linter.style.moduleDocstring false

open SimpleGraph
open Erdos583.C6Api
open Erdos583.C6Lovasz
open Erdos583.C6LovaszFull
open Erdos583.C6LovaszExtremal
open Erdos583.C3CycleKill
open Erdos583.C5BlockReduction
open Erdos583.C5PyberClean
open Erdos583.C6UncondG4AndTriangles
open Erdos583.C6UncondG6

namespace Erdos583.T2ExtremalLovaszAndG6

/-! ## Section 1. Universal ALL-`Δ` Extremal `(L_P, L_C)` Cycle-Merging Primitives -/

/-- Helper: decomposing a simple cycle `c` rotated at `u ∈ c.support` into its two incident
edges `s(u, a)`, `s(u, b)` (`a ≠ b`) and an internal path `q : G.Walk a b` avoiding `u`. -/
lemma cycle_decompose_at_vertex {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {v₀ u : V} (c : G.Walk v₀ v₀) (hc : c.IsCycle) (hu : u ∈ c.support) :
    ∃ (a b : V) (_h_ua : G.Adj u a) (_h_ub : G.Adj u b) (q : G.Walk a b),
      a ≠ b ∧
      q.IsPath ∧
      u ∉ q.support ∧
      s(u, a) ∈ c.edges ∧
      s(u, b) ∈ c.edges ∧
      s(u, a) ∉ q.edges ∧
      s(u, b) ∉ q.edges ∧
      c.toSubgraph.edgeSet = {s(u, a), s(u, b)} ∪ q.toSubgraph.edgeSet ∧
      (∀ w : V, w ∈ c.support ↔ w = u ∨ w ∈ q.support) := by
  let c₁ : G.Walk u u := c.rotate u hu
  have hc₁ : c₁.IsCycle := hc.rotate hu
  have hc₁_edge : c₁.toSubgraph.edgeSet = c.toSubgraph.edgeSet :=
    congrArg Subgraph.edgeSet (Walk.toSubgraph_rotate c hu)
  have hc₁_supp : ∀ w, w ∈ c₁.support ↔ w ∈ c.support :=
    fun w => Walk.mem_support_rotate_iff c u hu
  have hc₁_len : 3 ≤ c₁.length := hc₁.three_le_length
  cases hcons : c₁ with
  | nil => exact absurd (hcons ▸ hc₁) Walk.not_isCycle_nil
  | @cons _ a _ h_ua p =>
    have hiff := (Walk.cons_isCycle_iff p h_ua).mp (hcons ▸ hc₁)
    have hp : p.IsPath := hiff.1
    have hua_not_p : s(u, a) ∉ p.edges := hiff.2
    have hp_len : 2 ≤ p.length := by rw [hcons] at hc₁_len; simp at hc₁_len; omega
    have hprev_len : 2 ≤ p.reverse.length := by rwa [Walk.length_reverse]
    cases hprev : p.reverse with
    | nil => rw [hprev] at hprev_len; simp at hprev_len
    | @cons _ b _ h_ub qrev =>
      have hprev_path : (Walk.cons h_ub qrev).IsPath := hprev ▸ hp.reverse
      have hnd_prev := hprev_path.support_nodup
      rw [Walk.support_cons, List.nodup_cons] at hnd_prev
      have hqrev_path : qrev.IsPath := Walk.IsPath.mk' hnd_prev.2
      let q : G.Walk a b := qrev.reverse
      have hq_path : q.IsPath := hqrev_path.reverse
      have hu_not_q : u ∉ q.support := by
        intro hm
        exact hnd_prev.1 (by rwa [Walk.support_reverse, List.mem_reverse] at hm)
      have hab : a ≠ b := by
        intro hEq
        have hqrev_len : 1 ≤ qrev.length := by rw [hprev] at hprev_len; simp at hprev_len; omega
        cases hqrev_c : qrev with
        | nil => rw [hqrev_c] at hqrev_len; simp at hqrev_len
        | cons _ q' =>
          have hnd2 := hqrev_path.support_nodup
          rw [hqrev_c, Walk.support_cons, List.nodup_cons] at hnd2
          exact hnd2.1 (hEq ▸ Walk.end_mem_support q')
      have hp_eq : p = q.concat h_ub.symm := by
        have h1 : p.reverse.reverse = (Walk.cons h_ub qrev).reverse := congrArg Walk.reverse hprev
        rw [Walk.reverse_reverse, Walk.reverse_cons] at h1
        exact h1
      have hp_edges : ∀ e, e ∈ p.edges ↔ e = s(u, b) ∨ e ∈ q.edges := by
        intro e
        rw [← List.mem_reverse, ← Walk.edges_reverse, hprev, Walk.edges_cons, List.mem_cons]
        simp only [q, Walk.edges_reverse, List.mem_reverse]
      have hp_supp : ∀ w, w ∈ p.support ↔ w = u ∨ w ∈ q.support := by
        intro w
        rw [← List.mem_reverse, ← Walk.support_reverse, hprev, Walk.support_cons, List.mem_cons]
        simp only [q, Walk.support_reverse, List.mem_reverse]
      have hua_in_c : s(u, a) ∈ c.edges := by
        rw [← Walk.mem_edges_toSubgraph, ← hc₁_edge, hcons, Walk.mem_edges_toSubgraph, Walk.edges_cons]
        exact List.mem_cons_self
      have hub_in_c : s(u, b) ∈ c.edges := by
        rw [← Walk.mem_edges_toSubgraph, ← hc₁_edge, hcons, Walk.mem_edges_toSubgraph, Walk.edges_cons]
        exact List.mem_cons_of_mem _ ((hp_edges _).mpr (Or.inl rfl))
      have hua_not_q : s(u, a) ∉ q.edges := fun hm => hua_not_p ((hp_edges _).mpr (Or.inr hm))
      have hub_not_q : s(u, b) ∉ q.edges := fun hm =>
        hu_not_q (Walk.fst_mem_support_of_mem_edges q hm)
      refine ⟨a, b, h_ua, h_ub, q, hab, hq_path, hu_not_q, hua_in_c, hub_in_c, hua_not_q,
        hub_not_q, ?_, ?_⟩
      · rw [← hc₁_edge, hcons]
        ext e
        simp only [Walk.mem_edges_toSubgraph, Walk.edges_cons, List.mem_cons, Set.mem_union,
          Set.mem_insert_iff, Set.mem_singleton_iff, hp_edges]
        tauto
      · intro w
        rw [← hc₁_supp w, hcons, Walk.support_cons, List.mem_cons, hp_supp]
        tauto

/-- **Two Cycles Sharing a Vertex → Three Simple Paths (`two_cycles_sharing_vertex_to_three_paths`):**
Any two edge-disjoint simple cycles `C₁, C₂` sharing a vertex `u` decompose into **3 edge-disjoint
simple paths** `P₁, P₂, P₃` covering `C₁.edgeSet ∪ C₂.edgeSet` (splitting one incident edge at `u`
from each cycle into the 2-edge path `a - u - x`). -/
theorem two_cycles_sharing_vertex_to_three_paths {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (C₁ C₂ : CyclePiece G)
    (hdisj : Disjoint C₁.walk.toSubgraph.edgeSet C₂.walk.toSubgraph.edgeSet)
    {u : V} (hu₁ : u ∈ C₁.walk.support) (hu₂ : u ∈ C₂.walk.support) :
    ∃ P₁ P₂ P₃ : PathPiece G,
      PairwiseEdgeDisj [P₁, P₂, P₃] ∧
      edgeUnion [P₁, P₂, P₃] = C₁.walk.toSubgraph.edgeSet ∪ C₂.walk.toSubgraph.edgeSet := by
  obtain ⟨a₁, _, h_ua₁, _, _, _, _, _, he₁, _, _, _, _, _⟩ :=
    cycle_decompose_at_vertex C₁.walk C₁.isCycle hu₁
  obtain ⟨a₂, _, h_ua₂, _, _, _, _, _, he₂, _, _, _, _, _⟩ :=
    cycle_decompose_at_vertex C₂.walk C₂.isCycle hu₂
  obtain ⟨_, q₁, hq₁_path, he₁_not_q₁, hq₁_edge, _⟩ :=
    cycle_split_edge C₁.walk C₁.isCycle he₁
  obtain ⟨_, q₂, hq₂_path, he₂_not_q₂, hq₂_edge, _⟩ :=
    cycle_split_edge C₂.walk C₂.isCycle he₂
  have ha₁_ne_a₂ : a₁ ≠ a₂ := by
    intro hEq; subst hEq
    exact Set.disjoint_left.mp hdisj ((Walk.mem_edges_toSubgraph _).mpr he₁)
      ((Walk.mem_edges_toSubgraph _).mpr he₂)
  let w₃ : G.Walk a₁ a₂ := Walk.cons h_ua₁.symm (Walk.cons h_ua₂ Walk.nil)
  have hw₃_path : w₃.IsPath := by
    refine Walk.IsPath.mk' ?_
    simp [w₃, ha₁_ne_a₂, h_ua₁.ne.symm, h_ua₂.ne]
  let P₁ : PathPiece G := ⟨a₁, u, q₁, hq₁_path, h_ua₁.ne.symm⟩
  let P₂ : PathPiece G := ⟨a₂, u, q₂, hq₂_path, h_ua₂.ne.symm⟩
  let P₃ : PathPiece G := ⟨a₁, a₂, w₃, hw₃_path, ha₁_ne_a₂⟩
  have hP₃_edge : P₃.walk.toSubgraph.edgeSet = {s(u, a₁), s(u, a₂)} := by
    ext e
    change e ∈ w₃.toSubgraph.edgeSet ↔ _
    simp only [Walk.mem_edges_toSubgraph, w₃, Walk.edges_cons, Walk.edges_nil, List.mem_cons,
      List.not_mem_nil, or_false, Set.mem_insert_iff, Set.mem_singleton_iff, Sym2.eq_swap]
  have h12 : Disjoint P₁.walk.toSubgraph.edgeSet P₂.walk.toSubgraph.edgeSet := by
    rw [Set.disjoint_left]; intro e h1 h2
    change e ∈ q₁.toSubgraph.edgeSet at h1; change e ∈ q₂.toSubgraph.edgeSet at h2
    rw [hq₁_edge] at h1; rw [hq₂_edge] at h2
    exact Set.disjoint_left.mp hdisj h1.1 h2.1
  have h13 : Disjoint P₁.walk.toSubgraph.edgeSet P₃.walk.toSubgraph.edgeSet := by
    rw [hP₃_edge, Set.disjoint_left]; intro e h1 h3
    change e ∈ q₁.toSubgraph.edgeSet at h1; rw [hq₁_edge] at h1
    rcases h3 with rfl | rfl
    · exact h1.2 rfl
    · exact Set.disjoint_left.mp hdisj h1.1 ((Walk.mem_edges_toSubgraph _).mpr he₂)
  have h23 : Disjoint P₂.walk.toSubgraph.edgeSet P₃.walk.toSubgraph.edgeSet := by
    rw [hP₃_edge, Set.disjoint_left]; intro e h2 h3
    change e ∈ q₂.toSubgraph.edgeSet at h2; rw [hq₂_edge] at h2
    rcases h3 with rfl | rfl
    · exact Set.disjoint_left.mp hdisj ((Walk.mem_edges_toSubgraph _).mpr he₁) h2.1
    · exact h2.2 rfl
  refine ⟨P₁, P₂, P₃, ?_, ?_⟩
  · rw [PairwiseEdgeDisj]
    refine List.pairwise_cons.mpr ⟨?_, List.pairwise_cons.mpr ⟨?_, List.pairwise_singleton _ _⟩⟩
    · intro P hP
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hP
      rcases hP with rfl | rfl
      · exact h12
      · exact h13
    · intro P hP
      simp only [List.mem_singleton] at hP
      subst hP; exact h23
  · ext e
    simp only [edgeUnion, Set.mem_iUnion, List.mem_cons, List.not_mem_nil, or_false, exists_prop,
      Set.mem_union]
    constructor
    · rintro ⟨P, rfl | rfl | rfl, he⟩
      · change e ∈ q₁.toSubgraph.edgeSet at he; rw [hq₁_edge] at he; exact Or.inl he.1
      · change e ∈ q₂.toSubgraph.edgeSet at he; rw [hq₂_edge] at he; exact Or.inr he.1
      · rw [hP₃_edge] at he
        rcases he with rfl | rfl
        · exact Or.inl ((Walk.mem_edges_toSubgraph _).mpr he₁)
        · exact Or.inr ((Walk.mem_edges_toSubgraph _).mpr he₂)
    · rintro (h1 | h2)
      · by_cases heq : e = s(u, a₁)
        · exact ⟨P₃, Or.inr (Or.inr rfl), by rw [hP₃_edge]; exact Or.inl heq⟩
        · exact ⟨P₁, Or.inl rfl, by change e ∈ q₁.toSubgraph.edgeSet; rw [hq₁_edge]; exact ⟨h1, heq⟩⟩
      · by_cases heq : e = s(u, a₂)
        · exact ⟨P₃, Or.inr (Or.inr rfl), by rw [hP₃_edge]; exact Or.inr heq⟩
        · exact ⟨P₂, Or.inr (Or.inl rfl), by change e ∈ q₂.toSubgraph.edgeSet; rw [hq₂_edge]; exact ⟨h2, heq⟩⟩

/-- Helper: appending two simple paths meeting only at the join vertex gives a simple path. -/
private lemma isPath_append_of_only_join {V : Type*} {G : SimpleGraph V}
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

/-- **Generalized `S3` (`two_cycles_arc_kill` — `S3_arc`):**
Given edge-disjoint cycles `C₁, C₂` sharing `u`, decompose `C₂` at `u` into `u - a - q - b - u`.
If `a ∉ V(C₁)`, `b ∉ V(C₁)`, and EVERY vertex `v ∈ q.support ∩ V(C₁)` that is the LAST hit of `q`
on `V(C₁)` satisfies `s(u, v) ∈ C₁.walk.edges`, then `C₁ ∪ C₂` decomposes into **TWO edge-disjoint
simple paths** `Q₁, Q₂`! -/
theorem two_cycles_arc_kill {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (C₁ C₂ : CyclePiece G)
    (hdisj : Disjoint C₁.walk.toSubgraph.edgeSet C₂.walk.toSubgraph.edgeSet)
    {u a b : V} (hu₁ : u ∈ C₁.walk.support)
    (h_ua : G.Adj u a) (h_ub : G.Adj u b) (q : G.Walk a b)
    (hab : a ≠ b) (hq_path : q.IsPath) (hu_not_q : u ∉ q.support)
    (hua_C₂ : s(u, a) ∈ C₂.walk.edges)
    (hC₂_edge : C₂.walk.toSubgraph.edgeSet = {s(u, a), s(u, b)} ∪ q.toSubgraph.edgeSet)
    (hC₂_supp : ∀ w : V, w ∈ C₂.walk.support ↔ w = u ∨ w ∈ q.support)
    (ha_not : a ∉ C₁.walk.support) (hb_not : b ∉ C₁.walk.support)
    (harc : ∀ v (hvq : v ∈ q.support), v ∈ C₁.walk.support →
      (∀ w ∈ (q.dropUntil v hvq).support, w ∈ C₁.walk.support → w = v) →
      s(u, v) ∈ C₁.walk.edges) :
    ∃ Q₁ Q₂ : PathPiece G,
      Disjoint Q₁.walk.toSubgraph.edgeSet Q₂.walk.toSubgraph.edgeSet ∧
      Q₁.walk.toSubgraph.edgeSet ∪ Q₂.walk.toSubgraph.edgeSet =
        C₁.walk.toSubgraph.edgeSet ∪ C₂.walk.toSubgraph.edgeSet := by
  by_cases hhit : ∃ v ∈ q.support, v ∈ C₁.walk.support
  · -- Take the FIRST hit of `q.reverse : G.Walk b a` on `C₁.walk.support` (= LAST hit of `q`!).
    have hhit_rev : ∃ v ∈ q.reverse.support, v ∈ C₁.walk.support := by
      rcases hhit with ⟨v, hvq, hvc⟩
      exact ⟨v, by rwa [Walk.support_reverse, List.mem_reverse], hvc⟩
    obtain ⟨v, hv_rev, hv_C₁, hfirst_rev⟩ :=
      exists_first_hit q.reverse (fun w => w ∈ C₁.walk.support) hhit_rev
    have hv_q : v ∈ q.support := by rwa [Walk.support_reverse, List.mem_reverse] at hv_rev
    let W_L : G.Walk a v := q.takeUntil v hv_q
    let W_R : G.Walk v b := q.dropUntil v hv_q
    have hq_split : W_L.append W_R = q := Walk.take_spec q hv_q
    have hWL_path : W_L.IsPath := hq_path.takeUntil hv_q
    have hWR_path : W_R.IsPath := hq_path.dropUntil hv_q
    have hWR_sub_rev : ∀ w ∈ W_R.support, w ∈ (q.reverse.takeUntil v hv_rev).support := by
      have hqrev_eq : q.reverse = W_R.reverse.append W_L.reverse := by
        rw [← Walk.reverse_append, hq_split]
      have hnd_qrev := hq_path.reverse.support_nodup
      have htake_eq : ∀ {y z : V} (w₁ : G.Walk y z) (w₂ : G.Walk z a)
          (hnd : (w₁.append w₂).support.Nodup) (hz_m : z ∈ (w₁.append w₂).support),
          ∀ x ∈ w₁.support, x ∈ ((w₁.append w₂).takeUntil z hz_m).support := by
        intro y z w₁ w₂
        induction w₁ with
        | nil =>
          intro _ _ x hx
          simp only [Walk.support_nil, List.mem_singleton] at hx; subst hx
          exact Walk.start_mem_support _
        | @cons y₁ y₂ z' hy w₁' ih =>
          intro hnd hz_m x hx
          have hne_yz : y₁ ≠ z' := by
            intro hEq; subst hEq
            rw [Walk.cons_append, Walk.support_cons, List.nodup_cons] at hnd
            have hzm : y₁ ∈ (w₁'.append w₂).support := by
              rw [Walk.support_append, List.mem_append]; left; exact Walk.end_mem_support w₁'
            exact hnd.1 hzm
          have hz_m' : z' ∈ (w₁'.append w₂).support := by
            rw [Walk.support_append, List.mem_append]; left; exact Walk.end_mem_support w₁'
          have hsupp_eq : ((Walk.cons hy w₁').append w₂).takeUntil z' hz_m =
              Walk.cons hy ((w₁'.append w₂).takeUntil z' hz_m') := by
            change (Walk.cons hy (w₁'.append w₂)).takeUntil z' hz_m = _
            dsimp [Walk.takeUntil]
            rw [dif_neg hne_yz]
          rw [hsupp_eq, Walk.support_cons, List.mem_cons]
          rw [Walk.support_cons, List.mem_cons] at hx
          rcases hx with rfl | hx'
          · exact Or.inl rfl
          · right
            rw [Walk.cons_append, Walk.support_cons, List.nodup_cons] at hnd
            exact ih w₂ hnd.2 hz_m' x hx'
      intro w hw
      have hw_rev : w ∈ W_R.reverse.support := by rwa [Walk.support_reverse, List.mem_reverse]
      have h1 := htake_eq W_R.reverse W_L.reverse (hqrev_eq ▸ hnd_qrev) (hqrev_eq ▸ hv_rev) w hw_rev
      have heq_t : ∀ (p₁ p₂ : G.Walk b a) (h : p₁ = p₂) (hm₁ : v ∈ p₁.support) (hm₂ : v ∈ p₂.support),
          (p₁.takeUntil v hm₁).support = (p₂.takeUntil v hm₂).support := by
        rintro p₁ _ rfl _ _; rfl
      rwa [heq_t (W_R.reverse.append W_L.reverse) q.reverse hqrev_eq.symm _ hv_rev] at h1
    have hWR_only : ∀ w ∈ W_R.support, w ∈ C₁.walk.support → w = v :=
      fun w hw hwc => hfirst_rev w (hWR_sub_rev w hw) hwc
    have huv_C₁ : s(u, v) ∈ C₁.walk.edges := harc v hv_q hv_C₁ hWR_only
    obtain ⟨h_uv, R, hR_path, huv_not_R, hR_edge, hR_supp⟩ :=
      cycle_split_edge C₁.walk C₁.isCycle huv_C₁
    have hWLR_only : ∀ w ∈ W_L.support, w ∈ W_R.support → w = v := by
      intro w hwL hwR
      have hnd := hq_path.support_nodup
      rw [← hq_split, Walk.support_append, List.nodup_append] at hnd
      by_contra hne
      have hwR_tail : w ∈ W_R.support.tail := by
        rw [← Walk.cons_tail_support] at hwR
        rcases List.mem_cons.mp hwR with rfl | htl
        · exact (hne rfl).elim
        · exact htl
      exact hnd.2.2 w hwL w hwR_tail rfl
    have hWL_sub_q : ∀ w ∈ W_L.support, w ∈ q.support := fun w hw => by
      rw [← hq_split, Walk.support_append, List.mem_append]; exact Or.inl hw
    have hWR_sub_q : ∀ w ∈ W_R.support, w ∈ q.support := fun w hw => by
      rw [← hq_split, Walk.support_append, List.mem_append]
      by_cases hEq : w = v
      · left; exact hEq ▸ Walk.end_mem_support W_L
      · right
        rw [← Walk.cons_tail_support] at hw
        rcases List.mem_cons.mp hw with rfl | htl
        · exact (hEq rfl).elim
        · exact htl
    let pre₁ : G.Walk a v := Walk.cons h_ua.symm R.reverse
    have hpre₁_path : pre₁.IsPath := by
      refine Walk.IsPath.mk' ?_
      rw [Walk.support_cons, List.nodup_cons]
      refine ⟨?_, hR_path.reverse.support_nodup⟩
      intro hm; rw [Walk.support_reverse, List.mem_reverse, hR_supp] at hm
      exact ha_not hm
    have hQ₁_path : (pre₁.append W_R).IsPath := by
      refine isPath_append_of_only_join hpre₁_path hWR_path (fun w hw1 hw2 => ?_)
      rw [Walk.support_cons, List.mem_cons] at hw1
      rcases hw1 with hwa | hmR
      · exfalso
        rw [hwa] at hw2
        have hav : a = v := hWLR_only a (Walk.start_mem_support W_L) hw2
        exact ha_not (hav ▸ hv_C₁)
      · rw [Walk.support_reverse, List.mem_reverse, hR_supp] at hmR
        exact hWR_only w hw2 hmR
    let suf₂ : G.Walk v b := Walk.cons h_uv.symm (Walk.cons h_ub Walk.nil)
    have hsuf₂_path : suf₂.IsPath := by
      refine Walk.IsPath.mk' ?_
      have hvb : v ≠ b := fun h => hb_not (h ▸ hv_C₁)
      simp [suf₂, hvb, h_uv.ne.symm, h_ub.ne]
    have hQ₂_path : (W_L.append suf₂).IsPath := by
      refine isPath_append_of_only_join hWL_path hsuf₂_path (fun w hw1 hw2 => ?_)
      simp only [suf₂, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
        or_false] at hw2
      rcases hw2 with hwv | hwu | hwb
      · exact hwv
      · rw [hwu] at hw1; exact (hu_not_q (hWL_sub_q u hw1)).elim
      · rw [hwb] at hw1
        have hbv : b = v := hWLR_only b hw1 (Walk.end_mem_support W_R)
        exact (hb_not (hbv ▸ hv_C₁)).elim
    let Q₁ : PathPiece G := ⟨a, b, pre₁.append W_R, hQ₁_path, hab⟩
    let Q₂ : PathPiece G := ⟨a, b, W_L.append suf₂, hQ₂_path, hab⟩
    have hWLR_disj : Disjoint W_L.toSubgraph.edgeSet W_R.toSubgraph.edgeSet := by
      rw [Set.disjoint_left]; intro e h1 h2
      have hnd_e := hq_path.isTrail.edges_nodup
      rw [← hq_split, Walk.edges_append, List.nodup_append] at hnd_e
      exact hnd_e.2.2 e ((Walk.mem_edges_toSubgraph _).mp h1) e ((Walk.mem_edges_toSubgraph _).mp h2) rfl
    have hq_edge_union : q.toSubgraph.edgeSet = W_L.toSubgraph.edgeSet ∪ W_R.toSubgraph.edgeSet := by
      rw [← hq_split]; ext e
      simp only [Walk.mem_edges_toSubgraph, Walk.edges_append, List.mem_append, Set.mem_union]
    have hQ₁_edge : Q₁.walk.toSubgraph.edgeSet =
        {s(u, a)} ∪ (C₁.walk.toSubgraph.edgeSet \ {s(u, v)}) ∪ W_R.toSubgraph.edgeSet := by
      ext e
      change e ∈ (pre₁.append W_R).toSubgraph.edgeSet ↔ _
      rw [Walk.mem_edges_toSubgraph, Walk.edges_append, List.mem_append,
        show pre₁.edges = s(a, u) :: R.reverse.edges from rfl, List.mem_cons,
        Walk.edges_reverse, List.mem_reverse, ← Walk.mem_edges_toSubgraph, hR_edge,
        ← Walk.mem_edges_toSubgraph, Sym2.eq_swap]
      simp only [Set.mem_union, Set.mem_singleton_iff]
    have hQ₂_edge : Q₂.walk.toSubgraph.edgeSet =
        W_L.toSubgraph.edgeSet ∪ {s(u, v), s(u, b)} := by
      ext e
      change e ∈ (W_L.append suf₂).toSubgraph.edgeSet ↔ _
      rw [Walk.mem_edges_toSubgraph, Walk.edges_append, List.mem_append,
        show suf₂.edges = [s(v, u), s(u, b)] from rfl, List.mem_cons, List.mem_singleton,
        ← Walk.mem_edges_toSubgraph, Sym2.eq_swap (a := v) (b := u)]
      simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
    have hua_C₂ : s(u, a) ∈ C₂.walk.toSubgraph.edgeSet := by rw [hC₂_edge]; simp
    have hub_C₂ : s(u, b) ∈ C₂.walk.toSubgraph.edgeSet := by rw [hC₂_edge]; simp
    have hWL_C₂ : ∀ e ∈ W_L.toSubgraph.edgeSet, e ∈ C₂.walk.toSubgraph.edgeSet := fun e he => by
      rw [hC₂_edge, hq_edge_union]; exact Or.inr (Or.inl he)
    have hWR_C₂ : ∀ e ∈ W_R.toSubgraph.edgeSet, e ∈ C₂.walk.toSubgraph.edgeSet := fun e he => by
      rw [hC₂_edge, hq_edge_union]; exact Or.inr (Or.inr he)
    have huv_C₁_set : s(u, v) ∈ C₁.walk.toSubgraph.edgeSet :=
      (Walk.mem_edges_toSubgraph _).mpr huv_C₁
    refine ⟨Q₁, Q₂, ?_, ?_⟩
    · rw [hQ₁_edge, hQ₂_edge, Set.disjoint_left]
      rintro e ((he1 | hR) | hWR) (hWL | he2 | he3)
      · rw [Set.mem_singleton_iff] at he1; subst he1
        exact hu_not_q (hWL_sub_q u (Walk.fst_mem_support_of_mem_edges W_L ((Walk.mem_edges_toSubgraph _).mp hWL)))
      · rw [Set.mem_singleton_iff] at he1; subst he1
        exact Set.disjoint_left.mp hdisj (he2 ▸ huv_C₁_set) hua_C₂
      · rw [Set.mem_singleton_iff] at he1; rw [Set.mem_singleton_iff] at he3
        have hEq : s(u, a) = s(u, b) := he1.symm.trans he3
        rw [Sym2.eq_iff] at hEq
        rcases hEq with ⟨_, hEq2⟩ | ⟨hEq1, _⟩
        · exact hab hEq2
        · exact h_ub.ne hEq1
      · exact Set.disjoint_left.mp hdisj hR.1 (hWL_C₂ _ hWL)
      · exact hR.2 he2
      · rw [Set.mem_singleton_iff] at he3; subst he3
        exact Set.disjoint_left.mp hdisj hR.1 hub_C₂
      · exact Set.disjoint_left.mp hWLR_disj hWL hWR
      · subst he2
        exact Set.disjoint_left.mp hdisj huv_C₁_set (hWR_C₂ _ hWR)
      · rw [Set.mem_singleton_iff] at he3; subst he3
        exact hu_not_q (hWR_sub_q u (Walk.fst_mem_support_of_mem_edges W_R ((Walk.mem_edges_toSubgraph _).mp hWR)))
    · rw [hQ₁_edge, hQ₂_edge, hC₂_edge, hq_edge_union]
      ext e
      simp only [Set.mem_union, Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro (((rfl | ⟨h1, _⟩) | hWR) | (hWL | rfl | rfl))
        · exact Or.inr (Or.inl (Or.inl rfl))
        · exact Or.inl h1
        · exact Or.inr (Or.inr (Or.inr hWR))
        · exact Or.inr (Or.inr (Or.inl hWL))
        · exact Or.inl huv_C₁_set
        · exact Or.inr (Or.inl (Or.inr rfl))
      · rintro (h1 | ((rfl | rfl) | (hWL | hWR)))
        · by_cases heq : e = s(u, v)
          · exact Or.inr (Or.inr (Or.inl heq))
          · exact Or.inl (Or.inl (Or.inr ⟨h1, heq⟩))
        · exact Or.inl (Or.inl (Or.inl rfl))
        · exact Or.inr (Or.inr (Or.inr rfl))
        · exact Or.inr (Or.inl hWL)
        · exact Or.inl (Or.inr hWR)
  · -- `q` avoids `V(C₁)` completely ⇒ `C₁` and `C₂` meet ONLY at `u`!
    push Not at hhit
    obtain ⟨v₁, _, hv₁_adj, _, _, _, _, _, he₁, _, _, _, _, _⟩ :=
      cycle_decompose_at_vertex C₁.walk C₁.isCycle hu₁
    have hv₁_C₁ : v₁ ∈ C₁.walk.support := Walk.snd_mem_support_of_mem_edges C₁.walk he₁
    have hv₁_not_C₂ : v₁ ∉ C₂.walk.support := by
      rw [hC₂_supp]; rintro (rfl | hv₁_q)
      · exact hv₁_adj.ne rfl
      · exact hhit v₁ hv₁_q hv₁_C₁
    obtain ⟨P₁, P₂, h12, hcov, _⟩ :=
      two_cycles_touch_split C₁.walk C₁.isCycle C₂.walk C₂.isCycle hdisj he₁ hv₁_not_C₂ hua_C₂ ha_not
    exact ⟨P₁, P₂, h12, hcov⟩

/-- Helper: in a 3-cycle `c`, every vertex `v ∈ c.support` with `v ≠ u` satisfies `s(u, v) ∈ c.edges`. -/
lemma mem_edges_of_triangle_cycle {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {v₀ u : V} (c : G.Walk v₀ v₀) (_hc : c.IsCycle) (hlen : c.length = 3)
    (hu : u ∈ c.support) {v : V} (hv : v ∈ c.support) (hvu : v ≠ u) :
    s(u, v) ∈ c.edges := by
  let c₁ : G.Walk u u := c.rotate u hu
  have hc₁_len : c₁.length = 3 := by rw [Walk.length_rotate]; exact hlen
  have hc₁_edge : c₁.toSubgraph.edgeSet = c.toSubgraph.edgeSet :=
    congrArg Subgraph.edgeSet (Walk.toSubgraph_rotate c hu)
  have hv₁ : v ∈ c₁.support := (Walk.mem_support_rotate_iff c u hu).mpr hv
  rw [← Walk.mem_edges_toSubgraph, ← hc₁_edge, Walk.mem_edges_toSubgraph]
  cases hc₁_eq : c₁ with
  | nil => rw [hc₁_eq] at hc₁_len; simp at hc₁_len
  | cons h1 w1 =>
    cases hw1 : w1 with
    | nil => rw [hc₁_eq, hw1] at hc₁_len; simp at hc₁_len
    | cons h2 w2 =>
      cases hw2 : w2 with
      | nil => rw [hc₁_eq, hw1, hw2] at hc₁_len; simp at hc₁_len
      | cons h3 w3 =>
        cases hw3 : w3 with
        | cons _ _ => rw [hc₁_eq, hw1, hw2, hw3] at hc₁_len; simp at hc₁_len
        | nil =>
          rw [hc₁_eq, hw1, hw2, hw3] at hv₁
          simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
            or_false] at hv₁
          simp only [Walk.edges_cons, Walk.edges_nil, List.mem_cons, List.not_mem_nil, or_false]
          rcases hv₁ with rfl | rfl | rfl | rfl
          · exact absurd rfl hvu
          · exact Or.inl rfl
          · exact Or.inr (Or.inr Sym2.eq_swap)
          · exact absurd rfl hvu

/-- **Triangle-Cycle Kill (`triangle_cycle_kill`):**
ANY 3-cycle `C₁` (`C₁.walk.length = 3`) sharing a vertex `u` with ANY edge-disjoint cycle `C₂`
decomposes into **TWO edge-disjoint simple paths** `Q₁, Q₂` partitioning `C₁.edgeSet ∪ C₂.edgeSet`! -/
theorem triangle_cycle_kill {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (C₁ C₂ : CyclePiece G)
    (hdisj : Disjoint C₁.walk.toSubgraph.edgeSet C₂.walk.toSubgraph.edgeSet)
    (htri : C₁.walk.length = 3)
    {u : V} (hu₁ : u ∈ C₁.walk.support) (hu₂ : u ∈ C₂.walk.support) :
    ∃ Q₁ Q₂ : PathPiece G,
      Disjoint Q₁.walk.toSubgraph.edgeSet Q₂.walk.toSubgraph.edgeSet ∧
      Q₁.walk.toSubgraph.edgeSet ∪ Q₂.walk.toSubgraph.edgeSet =
        C₁.walk.toSubgraph.edgeSet ∪ C₂.walk.toSubgraph.edgeSet := by
  obtain ⟨a, b, h_ua, h_ub, q, hab, hq_path, hu_not_q, hua_C₂, hub_C₂, _, _, hC₂_edge, hC₂_supp⟩ :=
    cycle_decompose_at_vertex C₂.walk C₂.isCycle hu₂
  have ha_not : a ∉ C₁.walk.support := by
    intro hm
    have he₁ := mem_edges_of_triangle_cycle C₁.walk C₁.isCycle htri hu₁ hm h_ua.ne.symm
    exact Set.disjoint_left.mp hdisj ((Walk.mem_edges_toSubgraph _).mpr he₁)
      ((Walk.mem_edges_toSubgraph _).mpr hua_C₂)
  have hb_not : b ∉ C₁.walk.support := by
    intro hm
    have he₁ := mem_edges_of_triangle_cycle C₁.walk C₁.isCycle htri hu₁ hm h_ub.ne.symm
    exact Set.disjoint_left.mp hdisj ((Walk.mem_edges_toSubgraph _).mpr he₁)
      ((Walk.mem_edges_toSubgraph _).mpr hub_C₂)
  refine two_cycles_arc_kill C₁ C₂ hdisj hu₁ h_ua h_ub q hab hq_path hu_not_q hua_C₂ hC₂_edge
    hC₂_supp ha_not hb_not (fun v hvq hvC₁ _ => ?_)
  have hvu : v ≠ u := fun h => hu_not_q (h ▸ hvq)
  exact mem_edges_of_triangle_cycle C₁.walk C₁.isCycle htri hu₁ hvC₁ hvu

/-- **No `S3_arc` in Minimal-Cycle Decompositions (`minimal_no_S3_arc`).** -/
theorem minimal_no_S3_arc {V : Type*} [DecidableEq V] {G : SimpleGraph V} {B : ℕ}
    {D : List (Piece G)} (hmin : IsMinCycleDecomp G B D)
    {i j : Fin D.length} (hij : i ≠ j) {C₁ C₂ : CyclePiece G}
    (hi : D[i.val] = Piece.cycle C₁) (hj : D[j.val] = Piece.cycle C₂)
    {u a b : V} (hu₁ : u ∈ C₁.walk.support)
    (h_ua : G.Adj u a) (h_ub : G.Adj u b) (q : G.Walk a b)
    (hab : a ≠ b) (hq_path : q.IsPath) (hu_not_q : u ∉ q.support)
    (hua_C₂ : s(u, a) ∈ C₂.walk.edges)
    (hC₂_edge : C₂.walk.toSubgraph.edgeSet = {s(u, a), s(u, b)} ∪ q.toSubgraph.edgeSet)
    (hC₂_supp : ∀ w : V, w ∈ C₂.walk.support ↔ w = u ∨ w ∈ q.support)
    (ha_not : a ∉ C₁.walk.support) (hb_not : b ∉ C₁.walk.support)
    (harc : ∀ v (hvq : v ∈ q.support), v ∈ C₁.walk.support →
      (∀ w ∈ (q.dropUntil v hvq).support, w ∈ C₁.walk.support → w = v) →
      s(u, v) ∈ C₁.walk.edges) : False := by
  have hdisj : Disjoint C₁.walk.toSubgraph.edgeSet C₂.walk.toSubgraph.edgeSet := by
    have := piecePairwiseDisj_getElem_disjoint hmin.decomp.1 hij
    rwa [hi, hj] at this
  obtain ⟨Q₁, Q₂, h12, hcov⟩ :=
    two_cycles_arc_kill C₁ C₂ hdisj hu₁ h_ua h_ub q hab hq_path hu_not_q hua_C₂ hC₂_edge
      hC₂_supp ha_not hb_not harc
  obtain ⟨D', hD', hlen', hcyc'⟩ :=
    replace_two_with_two hmin.decomp hij (Piece.path Q₁) (Piece.path Q₂) h12
      (by rw [hi, hj]; exact hcov)
  rw [hi, hj] at hcyc'
  simp only [cycleCount_cons_path, cycleCount_cons_cycle, cycleCount_nil] at hcyc'
  have hle := hmin.min_cycles D' hD' (hlen'.symm ▸ hmin.len_le)
  omega

/-- **No Triangle-Cycle Touch in Minimal-Cycle Decompositions (`minimal_no_triangle_cycle_touch`):**
In any `IsMinCycleDecomp G B D`, no 3-cycle can share a vertex with any other cycle! -/
theorem minimal_no_triangle_cycle_touch {V : Type*} [DecidableEq V] {G : SimpleGraph V} {B : ℕ}
    {D : List (Piece G)} (hmin : IsMinCycleDecomp G B D)
    {i j : Fin D.length} (hij : i ≠ j) {C₁ C₂ : CyclePiece G}
    (hi : D[i.val] = Piece.cycle C₁) (hj : D[j.val] = Piece.cycle C₂)
    (htri : C₁.walk.length = 3)
    {u : V} (hu₁ : u ∈ C₁.walk.support) (hu₂ : u ∈ C₂.walk.support) : False := by
  have hdisj : Disjoint C₁.walk.toSubgraph.edgeSet C₂.walk.toSubgraph.edgeSet := by
    have := piecePairwiseDisj_getElem_disjoint hmin.decomp.1 hij
    rwa [hi, hj] at this
  obtain ⟨Q₁, Q₂, h12, hcov⟩ := triangle_cycle_kill C₁ C₂ hdisj htri hu₁ hu₂
  obtain ⟨D', hD', hlen', hcyc'⟩ :=
    replace_two_with_two hmin.decomp hij (Piece.path Q₁) (Piece.path Q₂) h12
      (by rw [hi, hj]; exact hcov)
  rw [hi, hj] at hcyc'
  simp only [cycleCount_cons_path, cycleCount_cons_cycle, cycleCount_nil] at hcyc'
  have hle := hmin.min_cycles D' hD' (hlen'.symm ▸ hmin.len_le)
  omega

/-! ## Section 2. Unconditional `K₆ - e` Deg-4 Closer (ALL `n`, ALL `Δ`) -/

/-- Helper: extend a `PathPiece G` at one of its endpoints `x` by a fresh vertex `u₀ ∉ P.walk.support`. -/
private noncomputable def extendPathPieceAtFresh {V : Type*} {G : SimpleGraph V}
    (P : PathPiece G) {x u₀ : V} (hx : x = P.fst ∨ x = P.snd)
    (hadj : G.Adj x u₀) (hu₀ : u₀ ∉ P.walk.support) :
    { Q : PathPiece G // Q.walk.toSubgraph.edgeSet = P.walk.toSubgraph.edgeSet ∪ {s(x, u₀)} ∧
      ∀ v : V, v ∈ Q.walk.support ↔ v = u₀ ∨ v ∈ P.walk.support } := by
  by_cases hxf : x = P.fst
  · subst hxf
    let w : G.Walk u₀ P.snd := Walk.cons hadj.symm P.walk
    have hw_path : w.IsPath := by
      refine Walk.IsPath.mk' ?_
      rw [Walk.support_cons, List.nodup_cons]
      exact ⟨hu₀, P.isPath.support_nodup⟩
    have hne : u₀ ≠ P.snd := fun h => hu₀ (h ▸ Walk.end_mem_support P.walk)
    refine ⟨⟨u₀, P.snd, w, hw_path, hne⟩, ?_, ?_⟩
    · ext e
      change e ∈ w.toSubgraph.edgeSet ↔ _
      rw [Walk.mem_edges_toSubgraph, show w.edges = s(u₀, P.fst) :: P.walk.edges from rfl,
        List.mem_cons, Sym2.eq_swap, ← Walk.mem_edges_toSubgraph]
      simp only [Set.mem_union, Set.mem_singleton_iff, or_comm]
    · intro v; change v ∈ w.support ↔ _; simp [w]
  · have hxs : x = P.snd := hx.resolve_left hxf
    subst hxs
    let w : G.Walk u₀ P.fst := Walk.cons hadj.symm P.walk.reverse
    have hw_path : w.IsPath := by
      refine Walk.IsPath.mk' ?_
      rw [Walk.support_cons, List.nodup_cons]
      refine ⟨?_, P.isPath.reverse.support_nodup⟩
      rwa [Walk.support_reverse, List.mem_reverse]
    have hne : u₀ ≠ P.fst := fun h => hu₀ (h ▸ Walk.start_mem_support P.walk)
    refine ⟨⟨u₀, P.fst, w, hw_path, hne⟩, ?_, ?_⟩
    · ext e
      change e ∈ w.toSubgraph.edgeSet ↔ _
      rw [Walk.mem_edges_toSubgraph, show w.edges = s(u₀, P.snd) :: P.walk.reverse.edges from rfl,
        List.mem_cons, Sym2.eq_swap, Walk.edges_reverse, List.mem_reverse, ← Walk.mem_edges_toSubgraph]
      simp only [Set.mem_union, Set.mem_singleton_iff, or_comm]
    · intro v; change v ∈ w.support ↔ _; simp [w, Walk.support_reverse]

/-- Helper: if `1 ≤ endCount L x`, there is an index `i : Fin L.length` with `x = (L[i]).fst ∨ x = (L[i]).snd`. -/
private lemma exists_idx_of_endCount_pos {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (L : List (PathPiece G)) (x : V) (hpos : 1 ≤ endCount L x) :
    ∃ i : Fin L.length, x = (L[i.val]).fst ∨ x = (L[i.val]).snd := by
  induction L with
  | nil => simp [endCount] at hpos
  | cons P tl ih =>
    simp only [endCount, List.countP_cons] at hpos
    by_cases hP : x = P.fst ∨ x = P.snd
    · exact ⟨⟨0, Nat.zero_lt_succ _⟩, hP⟩
    · have hdec : decide (x = P.fst ∨ x = P.snd) = false := decide_eq_false hP
      rw [hdec] at hpos
      have htl : 1 ≤ endCount tl x := by simpa [endCount] using hpos
      obtain ⟨j, hj⟩ := ih htl
      exact ⟨⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩, hj⟩

/-- **Unconditional `K₆ - e` Deg-4 Closer (`erdos_583_of_K6MinusEEven_deg4`):**
For EVERY graph `G` (ALL `n`, ALL `Δ`) with `IsK6MinusEEven G` whose non-adjacent pair `{u₀, v₀}`
has `G.degree u₀ = 4` (no `V_O`-neighbors), `G` decomposes into at most `⌈n / 2⌉₊` simple paths! -/
theorem erdos_583_of_K6MinusEEven_deg4 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hg6 : (C1OrderedEvenMatching.evenVerts G).card = 6)
    {u₀ v₀ : V} (hu₀ : u₀ ∈ C1OrderedEvenMatching.evenVerts G)
    (hv₀ : v₀ ∈ C1OrderedEvenMatching.evenVerts G)
    (huv : u₀ ≠ v₀) (_hnadj : ¬G.Adj u₀ v₀)
    (hall : ∀ u ∈ C1OrderedEvenMatching.evenVerts G, ∀ v ∈ C1OrderedEvenMatching.evenVerts G,
      u ≠ v → ({u, v} : Finset V) ≠ {u₀, v₀} → G.Adj u v)
    (hdeg4 : G.degree u₀ = 4) :
    ∃ D : Finset G.Subgraph,
      (∀ H ∈ D, Erdos583.IsPathSubgraph H) ∧
      IsDecomposition G D ∧
      D.card ≤ ⌈(Fintype.card V : ℚ) / 2⌉₊ := by
  classical
  let S : Finset V := C1OrderedEvenMatching.evenVerts G
  have hS_card : S.card = 6 := hg6
  have heven : Even (Fintype.card V) := by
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
    change S.card + (Finset.univ.filter (fun v : V => Odd (G.degree v))).card = Fintype.card V at hsplit
    rcases hodd_ev with ⟨r, hr⟩
    exact ⟨r + 3, by omega⟩
  let N4 : Finset V := (S.erase u₀).erase v₀
  have hN4_card : N4.card = 4 := by
    have h1 := Finset.card_erase_add_one hu₀
    have hv₀_er : v₀ ∈ S.erase u₀ := Finset.mem_erase.mpr ⟨huv.symm, hv₀⟩
    have h2 := Finset.card_erase_add_one hv₀_er
    change N4.card + 1 = (S.erase u₀).card at h2
    change (S.erase u₀).card + 1 = S.card at h1
    omega
  have hN4_adj : ∀ w ∈ N4, G.Adj u₀ w := by
    intro w hw
    have hw1 : w ≠ v₀ ∧ w ≠ u₀ ∧ w ∈ S := by
      simp only [N4, Finset.mem_erase] at hw; exact ⟨hw.1, hw.2.1, hw.2.2⟩
    refine hall u₀ hu₀ w hw1.2.2 hw1.2.1.symm ?_
    intro hEq
    have : v₀ ∈ ({u₀, w} : Finset V) := by rw [hEq]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with h | h
    · exact huv h.symm
    · exact hw1.1 h.symm
  have hnb_eq : N4 = G.neighborFinset u₀ := by
    refine Finset.eq_of_subset_of_card_le (fun w hw => (mem_neighborFinset G u₀ w).mpr (hN4_adj w hw)) ?_
    rw [G.card_neighborFinset_eq_degree, hdeg4, hN4_card]
  have hu₀_adj_iff : ∀ w : V, G.Adj u₀ w ↔ w ∈ N4 := fun w => by
    rw [← mem_neighborFinset, ← hnb_eq]
  -- Delete `u₀` to form `H := G.induce ({u₀}ᶜ : Set V)` (`|V(H)| = n - 1`, `evenVerts H = {v₀}`!).
  let T : Set V := {u₀}ᶜ
  let H : SimpleGraph T := G.induce T
  have hcard_T : Fintype.card T = Fintype.card V - 1 := by
    change Fintype.card {x : V // x ∉ ({u₀} : Set V)} = Fintype.card V - 1
    rw [Fintype.card_subtype_compl]
    have h1 : Fintype.card {x : V // x ∈ ({u₀} : Set V)} = 1 := by simp
    omega
  have hdeg_H : ∀ x : T, H.degree x + (if G.Adj u₀ x.1 then 1 else 0) = G.degree x.1 := by
    intro x
    have hbij : (G.neighborFinset x.1).filter (fun w => w ≠ u₀) =
        (H.neighborFinset x).map ⟨Subtype.val, Subtype.val_injective⟩ := by
      ext w
      simp only [Finset.mem_filter, mem_neighborFinset, Finset.mem_map, Function.Embedding.coeFn_mk]
      constructor
      · rintro ⟨hadj, hne⟩
        exact ⟨⟨w, hne⟩, hadj, rfl⟩
      · rintro ⟨⟨w', hw'⟩, hadj, rfl⟩
        exact ⟨hadj, hw'⟩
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
  have hH_ev_sub : ∀ x : T, Even (H.degree x) → x.1 = v₀ := by
    intro x hx_ev
    have hd := hdeg_H x
    by_cases hN : x.1 ∈ N4
    · exfalso
      have hadj : G.Adj u₀ x.1 := (hu₀_adj_iff x.1).mpr hN
      rw [if_pos hadj] at hd
      have hxS : x.1 ∈ S := by simp only [N4, Finset.mem_erase] at hN; exact hN.2.2
      have hxG_ev : Even (G.degree x.1) := (Finset.mem_filter.mp hxS).2
      rcases hx_ev with ⟨a, ha⟩; rcases hxG_ev with ⟨b, hb⟩; omega
    · have hnadj_x : ¬G.Adj u₀ x.1 := fun h => hN ((hu₀_adj_iff x.1).mp h)
      rw [if_neg hnadj_x, add_zero] at hd
      have hxG_ev : Even (G.degree x.1) := hd ▸ hx_ev
      have hxS : x.1 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxG_ev⟩
      by_contra hne
      exact hN (Finset.mem_erase.mpr ⟨hne, Finset.mem_erase.mpr ⟨x.2, hxS⟩⟩)
  have hH_forest : C1LocalPivot.IsEvenForest H := by
    intro x c hc
    have hlen : 3 ≤ c.length := hc.three_le_length
    cases hc_eq : c with
    | nil => rw [hc_eq] at hlen; simp at hlen
    | @cons _ y _ hxy p =>
      have hx1 : x.1 = v₀ := hH_ev_sub x hxy.2.1
      have hy1 : y.1 = v₀ := hH_ev_sub y hxy.2.2
      exact hxy.1.ne (Subtype.ext (hx1.trans hy1.symm))
  obtain ⟨L₀, hcl₀, hlen₀⟩ := pyber_1996_clean H hH_forest
  let emb : H ↪g G := Embedding.induce T
  let L₁ : List (PathPiece G) := L₀.map (PathPiece.map emb.toHom emb.injective)
  have hV6 : 6 ≤ Fintype.card V := by
    have hle := Finset.card_le_univ S
    omega
  have hL₁_len : L₁.length ≤ Fintype.card V / 2 - 1 := by
    rw [List.length_map]
    have h0 : L₀.length ≤ (Fintype.card V - 1) / 2 := hcard_T ▸ hlen₀
    rcases heven with ⟨k, hk⟩
    omega
  have hL₁_disj : PairwiseEdgeDisj L₁ := hcl₀.1.1.map emb.toHom emb.injective
  have hL₁_no_u₀ : ∀ P ∈ L₁, u₀ ∉ P.walk.support := by
    intro P hP
    rw [List.mem_map] at hP
    rcases hP with ⟨P₀, _, rfl⟩
    intro hm
    simp only [PathPiece.map, Walk.support_map, List.mem_map] at hm
    rcases hm with ⟨x, _, hx_eq⟩
    exact x.2 hx_eq
  have hL₁_edge : edgeUnion L₁ = { e ∈ G.edgeSet | u₀ ∉ e } := by
    rw [edgeUnion_map emb.toHom emb.injective, hcl₀.1.2]
    ext e
    induction e using Sym2.ind with
    | _ x y =>
      simp only [Set.mem_image, Set.mem_ofPred_eq, SimpleGraph.mem_edgeSet]
      constructor
      · rintro ⟨e', he', heq⟩
        induction e' using Sym2.ind with
        | _ a b =>
          simp only [Sym2.map_mk, Sym2.eq_iff] at heq
          rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · refine ⟨he', ?_⟩
            simp only [Sym2.mem_iff, not_or]; exact ⟨Ne.symm a.2, Ne.symm b.2⟩
          · refine ⟨he'.symm, ?_⟩
            simp only [Sym2.mem_iff, not_or]; exact ⟨Ne.symm b.2, Ne.symm a.2⟩
      · rintro ⟨hxy, hu₀_not⟩
        simp only [Sym2.mem_iff, not_or] at hu₀_not
        refine ⟨s(⟨x, Ne.symm hu₀_not.1⟩, ⟨y, Ne.symm hu₀_not.2⟩), hxy, ?_⟩
        simp only [Sym2.map_mk, Sym2.eq_iff]
        exact Or.inl ⟨rfl, rfl⟩
  have hL₁_ec_N4 : ∀ w ∈ N4, 1 ≤ endCount L₁ w := by
    intro w hw
    have hw_ne : w ≠ u₀ := by simp only [N4, Finset.mem_erase] at hw; exact hw.2.1
    have h1 := endCount_map_apply emb.toHom emb.injective L₀ ⟨w, hw_ne⟩
    have hw_odd : Odd (H.degree ⟨w, hw_ne⟩) := by
      rw [← Nat.not_even_iff_odd]; intro hev
      have hwv := hH_ev_sub ⟨w, hw_ne⟩ hev
      simp only [N4, Finset.mem_erase] at hw; exact hw.1 hwv
    have hec := hcl₀.2.1 ⟨w, hw_ne⟩ hw_odd
    change endCount L₁ w = endCount L₀ ⟨w, hw_ne⟩ at h1
    omega
  obtain ⟨a, haN⟩ := Finset.card_pos.mp (by omega : 0 < N4.card)
  have hN3_card : (N4.erase a).card = 3 := by have := Finset.card_erase_add_one haN; omega
  obtain ⟨b, hbN⟩ := Finset.card_pos.mp (by omega : 0 < (N4.erase a).card)
  have hN2_card : ((N4.erase a).erase b).card = 2 := by have := Finset.card_erase_add_one hbN; omega
  obtain ⟨c, hcN⟩ := Finset.card_pos.mp (by omega : 0 < ((N4.erase a).erase b).card)
  have hN1_card : (((N4.erase a).erase b).erase c).card = 1 := by
    have := Finset.card_erase_add_one hcN; omega
  obtain ⟨d, hd_eq⟩ := Finset.card_eq_one.mp hN1_card
  have hdN : d ∈ ((N4.erase a).erase b).erase c := by rw [hd_eq]; simp
  have hab : a ≠ b := (Finset.mem_erase.mp hbN).1.symm
  have hac : a ≠ c := (Finset.mem_erase.mp (Finset.mem_erase.mp hcN).2).1.symm
  have hbc : b ≠ c := (Finset.mem_erase.mp hcN).1.symm
  have had : a ≠ d := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hdN).2).2).1.symm
  have hbd : b ≠ d := (Finset.mem_erase.mp (Finset.mem_erase.mp hdN).2).1.symm
  have hcd : c ≠ d := (Finset.mem_erase.mp hdN).1.symm
  have hb_in : b ∈ N4 := (Finset.mem_erase.mp hbN).2
  have hc_in : c ∈ N4 := (Finset.mem_erase.mp (Finset.mem_erase.mp hcN).2).2
  have hd_in : d ∈ N4 := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hdN).2).2).2
  have hN4_eq : N4 = {a, b, c, d} := by
    refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
    · intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> assumption
    · rw [hN4_card]
      simp [Finset.card_insert_of_notMem, hab, hac, had, hbc, hbd, hcd]
  obtain ⟨ia, hia⟩ := exists_idx_of_endCount_pos L₁ a (hL₁_ec_N4 a haN)
  obtain ⟨ib, hib⟩ := exists_idx_of_endCount_pos L₁ b (hL₁_ec_N4 b hb_in)
  obtain ⟨ic, hic⟩ := exists_idx_of_endCount_pos L₁ c (hL₁_ec_N4 c hc_in)
  have hex_pair : ∃ (x₁ x₂ y₁ y₂ : V) (i₁ i₂ : Fin L₁.length),
      i₁ ≠ i₂ ∧ x₁ ≠ x₂ ∧ y₁ ≠ y₂ ∧
      (x₁ ≠ y₁ ∧ x₁ ≠ y₂ ∧ x₂ ≠ y₁ ∧ x₂ ≠ y₂) ∧
      N4 = {x₁, x₂, y₁, y₂} ∧
      (x₁ = (L₁[i₁.val]).fst ∨ x₁ = (L₁[i₁.val]).snd) ∧
      (x₂ = (L₁[i₂.val]).fst ∨ x₂ = (L₁[i₂.val]).snd) := by
    by_cases h1 : ia ≠ ib
    · exact ⟨a, b, c, d, ia, ib, h1, hab, hcd, ⟨hac, had, hbc, hbd⟩, hN4_eq, hia, hib⟩
    · push Not at h1
      have h2 : ia ≠ ic := by
        intro hEq
        subst h1; subst hEq
        rcases hia with h1a | h1a <;> rcases hib with h1b | h1b <;> rcases hic with h1c | h1c
        · exact hab (h1a.trans h1b.symm)
        · exact hab (h1a.trans h1b.symm)
        · exact hac (h1a.trans h1c.symm)
        · exact hbc (h1b.trans h1c.symm)
        · exact hbc (h1b.trans h1c.symm)
        · exact hac (h1a.trans h1c.symm)
        · exact hab (h1a.trans h1b.symm)
        · exact hab (h1a.trans h1b.symm)
      refine ⟨a, c, b, d, ia, ic, h2, hac, hbd, ⟨hab, had, hbc.symm, hcd⟩, ?_, hia, hic⟩
      rw [hN4_eq]; ext x; simp [or_left_comm]
  obtain ⟨x₁, x₂, y₁, y₂, i₁, i₂, hi12, hx12, hy12, hall_ne, hN4_4, hx1_end, hx2_end⟩ := hex_pair
  have hx1_adj : G.Adj x₁ u₀ := ((hu₀_adj_iff x₁).mpr (by rw [hN4_4]; simp)).symm
  have hx2_adj : G.Adj x₂ u₀ := ((hu₀_adj_iff x₂).mpr (by rw [hN4_4]; simp)).symm
  have hy1_adj : G.Adj y₁ u₀ := ((hu₀_adj_iff y₁).mpr (by rw [hN4_4]; simp)).symm
  have hy2_adj : G.Adj y₂ u₀ := ((hu₀_adj_iff y₂).mpr (by rw [hN4_4]; simp)).symm
  -- Extend `L₁[i₁]` by `s(x₁, u₀)`, extend `L₁[i₂]` by `s(x₂, u₀)`, and add `y₁ - u₀ - y₂`!
  let Q₁s := extendPathPieceAtFresh (L₁[i₁.val]) hx1_end hx1_adj (hL₁_no_u₀ _ (List.getElem_mem i₁.isLt))
  let Q₂s := extendPathPieceAtFresh (L₁[i₂.val]) hx2_end hx2_adj (hL₁_no_u₀ _ (List.getElem_mem i₂.isLt))
  let Q₁ : PathPiece G := Q₁s.1
  let Q₂ : PathPiece G := Q₂s.1
  let w₃ : G.Walk y₁ y₂ := Walk.cons hy1_adj (Walk.cons hy2_adj.symm Walk.nil)
  have hw₃_path : w₃.IsPath := by
    refine Walk.IsPath.mk' ?_
    simp [w₃, hy12, hy1_adj.ne, hy2_adj.ne.symm]
  let Q₃ : PathPiece G := ⟨y₁, y₂, w₃, hw₃_path, hy12⟩
  have hQ₃_edge : Q₃.walk.toSubgraph.edgeSet = {s(y₁, u₀), s(y₂, u₀)} := by
    ext e; change e ∈ w₃.toSubgraph.edgeSet ↔ _
    simp only [Walk.mem_edges_toSubgraph, w₃, Walk.edges_cons, Walk.edges_nil, List.mem_cons,
      List.not_mem_nil, or_false, Set.mem_insert_iff, Set.mem_singleton_iff, Sym2.eq_swap (a := u₀)]
  let L₂ : List (PathPiece G) := (L₁.set i₁.val Q₁).set i₂.val Q₂
  let L₃ : List (PathPiece G) := Q₃ :: L₂
  have hi12_val : i₁.val ≠ i₂.val := Fin.val_ne_of_ne hi12
  have hL₂_len : L₂.length = L₁.length := by simp [L₂]
  have hL₂_get : ∀ (k : ℕ) (hk : k < L₁.length),
      L₂[k]'(by omega) = if k = i₂.val then Q₂ else if k = i₁.val then Q₁ else L₁[k] := by
    intro k hk
    dsimp only [L₂]
    by_cases hk2 : k = i₂.val
    · subst hk2; simp
    · rw [List.getElem_set_ne (Ne.symm hk2), if_neg hk2]
      by_cases hk1 : k = i₁.val
      · subst hk1; simp
      · rw [List.getElem_set_ne (Ne.symm hk1), if_neg hk1]
  have hnot_u₀_edge : ∀ (k : ℕ) (hk : k < L₁.length) (e : Sym2 V),
      e ∈ (L₁[k]).walk.toSubgraph.edgeSet → u₀ ∉ e := by
    intro k hk e he
    have hm : e ∈ edgeUnion L₁ := Set.mem_iUnion₂.mpr ⟨L₁[k], List.getElem_mem hk, he⟩
    rw [hL₁_edge] at hm; exact hm.2
  have hL₁_pair : ∀ (a b : ℕ) (ha : a < L₁.length) (hb : b < L₁.length), a ≠ b →
      Disjoint (L₁[a]).walk.toSubgraph.edgeSet (L₁[b]).walk.toSubgraph.edgeSet := by
    intro a b ha hb hab'
    rw [PairwiseEdgeDisj, List.pairwise_iff_getElem] at hL₁_disj
    rcases lt_or_gt_of_ne hab' with hlt | hgt
    · exact hL₁_disj a b ha hb hlt
    · exact (hL₁_disj b a hb ha hgt).symm
  have hL₂_disj : PairwiseEdgeDisj L₂ := by
    rw [PairwiseEdgeDisj, List.pairwise_iff_getElem]
    intro p q hp hq hpq
    have hp' : p < L₁.length := by omega
    have hq' : q < L₁.length := by omega
    rw [hL₂_get p hp', hL₂_get q hq']
    have hne_pq : p ≠ q := Nat.ne_of_lt hpq
    have hsym_ne : ∀ {u v : V}, u ≠ v → u ≠ u₀ → s(u, u₀) ≠ s(v, u₀) := fun huv hu hEq => by
      rw [Sym2.eq_iff] at hEq
      rcases hEq with ⟨h, _⟩ | ⟨h, _⟩
      · exact huv h
      · exact hu h
    have hQ1e : Q₁.walk.toSubgraph.edgeSet = (L₁[i₁.val]).walk.toSubgraph.edgeSet ∪ {s(x₁, u₀)} :=
      Q₁s.2.1
    have hQ2e : Q₂.walk.toSubgraph.edgeSet = (L₁[i₂.val]).walk.toSubgraph.edgeSet ∪ {s(x₂, u₀)} :=
      Q₂s.2.1
    have hdisj_e : ∀ (k : ℕ) (hk : k < L₁.length) (x : V),
        Disjoint (L₁[k]).walk.toSubgraph.edgeSet {s(x, u₀)} := fun k hk x => by
      rw [Set.disjoint_singleton_right]; intro hm
      exact hnot_u₀_edge k hk _ hm (by simp)
    by_cases hp2 : p = i₂.val
    · rw [if_pos hp2]
      by_cases hq2 : q = i₂.val
      · exact (hne_pq (hp2.trans hq2.symm)).elim
      · rw [if_neg hq2]
        by_cases hq1 : q = i₁.val
        · rw [if_pos hq1, hQ2e, hQ1e, Set.disjoint_union_left, Set.disjoint_union_right,
            Set.disjoint_union_right]
          exact ⟨⟨hL₁_pair i₂.val i₁.val i₂.isLt i₁.isLt hi12_val.symm, hdisj_e i₂.val i₂.isLt x₁⟩,
            ⟨(hdisj_e i₁.val i₁.isLt x₂).symm, Set.disjoint_singleton.mpr (hsym_ne hx12.symm hx2_adj.ne)⟩⟩
        · rw [if_neg hq1, hQ2e, Set.disjoint_union_left]
          exact ⟨hL₁_pair i₂.val q i₂.isLt hq' (fun h => hq2 h.symm), (hdisj_e q hq' x₂).symm⟩
    · rw [if_neg hp2]
      by_cases hp1 : p = i₁.val
      · rw [if_pos hp1]
        by_cases hq2 : q = i₂.val
        · rw [if_pos hq2, hQ1e, hQ2e, Set.disjoint_union_left, Set.disjoint_union_right,
            Set.disjoint_union_right]
          exact ⟨⟨hL₁_pair i₁.val i₂.val i₁.isLt i₂.isLt hi12_val, hdisj_e i₁.val i₁.isLt x₂⟩,
            ⟨(hdisj_e i₂.val i₂.isLt x₁).symm, Set.disjoint_singleton.mpr (hsym_ne hx12 hx1_adj.ne)⟩⟩
        · rw [if_neg hq2]
          by_cases hq1 : q = i₁.val
          · exact (hne_pq (hp1.trans hq1.symm)).elim
          · rw [if_neg hq1, hQ1e, Set.disjoint_union_left]
            exact ⟨hL₁_pair i₁.val q i₁.isLt hq' (fun h => hq1 h.symm), (hdisj_e q hq' x₁).symm⟩
      · rw [if_neg hp1]
        by_cases hq2 : q = i₂.val
        · rw [if_pos hq2, hQ2e, Set.disjoint_union_right]
          exact ⟨hL₁_pair p i₂.val hp' i₂.isLt hp2, hdisj_e p hp' x₂⟩
        · rw [if_neg hq2]
          by_cases hq1 : q = i₁.val
          · rw [if_pos hq1, hQ1e, Set.disjoint_union_right]
            exact ⟨hL₁_pair p i₁.val hp' i₁.isLt hp1, hdisj_e p hp' x₁⟩
          · rw [if_neg hq1]
            exact hL₁_pair p q hp' hq' hne_pq
  have hQ3_disj_L₂ : ∀ P ∈ L₂, Disjoint Q₃.walk.toSubgraph.edgeSet P.walk.toSubgraph.edgeSet := by
    intro P hP
    rw [List.mem_iff_getElem] at hP
    rcases hP with ⟨k, hk, rfl⟩
    have hk' : k < L₁.length := by omega
    rw [hL₂_get k hk', hQ₃_edge]
    have hdisj_base : ∀ (m : ℕ) (hm : m < L₁.length),
        Disjoint ({s(y₁, u₀), s(y₂, u₀)} : Set (Sym2 V)) (L₁[m]).walk.toSubgraph.edgeSet := by
      intro m hm; rw [Set.disjoint_left]
      rintro e (rfl | rfl) h2
      · exact hnot_u₀_edge m hm _ h2 (by simp)
      · exact hnot_u₀_edge m hm _ h2 (by simp)
    have hsym_ne : ∀ {u v : V}, u ≠ v → u ≠ u₀ → s(u, u₀) ≠ s(v, u₀) := fun huv hu hEq => by
      rw [Sym2.eq_iff] at hEq
      rcases hEq with ⟨h, _⟩ | ⟨h, _⟩
      · exact huv h
      · exact hu h
    by_cases hk2 : k = i₂.val
    · rw [if_pos hk2, Q₂s.2.1, Set.disjoint_union_right]
      refine ⟨hdisj_base i₂.val i₂.isLt, ?_⟩
      rw [Set.disjoint_singleton_right]
      rintro (h1 | h2)
      · exact hsym_ne hall_ne.2.2.1.symm hy1_adj.ne h1.symm
      · exact hsym_ne hall_ne.2.2.2.symm hy2_adj.ne (Set.mem_singleton_iff.mp h2).symm
    · rw [if_neg hk2]
      by_cases hk1 : k = i₁.val
      · rw [if_pos hk1, Q₁s.2.1, Set.disjoint_union_right]
        refine ⟨hdisj_base i₁.val i₁.isLt, ?_⟩
        rw [Set.disjoint_singleton_right]
        rintro (h1 | h2)
        · exact hsym_ne hall_ne.1.symm hy1_adj.ne h1.symm
        · exact hsym_ne hall_ne.2.1.symm hy2_adj.ne (Set.mem_singleton_iff.mp h2).symm
      · rw [if_neg hk1]
        exact hdisj_base k hk'
  have hL₃_disj : PairwiseEdgeDisj L₃ := List.pairwise_cons.mpr ⟨hQ3_disj_L₂, hL₂_disj⟩
  have hL₃_edge : edgeUnion L₃ = G.edgeSet := by
    ext e
    simp only [L₃, edgeUnion, Set.mem_iUnion, List.mem_cons, exists_prop]
    constructor
    · rintro ⟨P, rfl | hP, he⟩
      · rw [hQ₃_edge] at he
        rcases he with rfl | rfl
        · exact hy1_adj
        · exact hy2_adj
      · rw [List.mem_iff_getElem] at hP
        rcases hP with ⟨k, hk, rfl⟩
        have hk' : k < L₁.length := by omega
        rw [hL₂_get k hk'] at he
        by_cases hk2 : k = i₂.val
        · rw [if_pos hk2, Q₂s.2.1] at he
          rcases he with h1 | rfl
          · have hm : e ∈ edgeUnion L₁ := Set.mem_iUnion₂.mpr ⟨L₁[i₂.val], List.getElem_mem i₂.isLt, h1⟩
            rw [hL₁_edge] at hm; exact hm.1
          · exact hx2_adj
        · rw [if_neg hk2] at he
          by_cases hk1 : k = i₁.val
          · rw [if_pos hk1, Q₁s.2.1] at he
            rcases he with h1 | rfl
            · have hm : e ∈ edgeUnion L₁ := Set.mem_iUnion₂.mpr ⟨L₁[i₁.val], List.getElem_mem i₁.isLt, h1⟩
              rw [hL₁_edge] at hm; exact hm.1
            · exact hx1_adj
          · rw [if_neg hk1] at he
            have hm : e ∈ edgeUnion L₁ := Set.mem_iUnion₂.mpr ⟨L₁[k], List.getElem_mem hk', he⟩
            rw [hL₁_edge] at hm; exact hm.1
    · intro he
      by_cases hu₀_in : u₀ ∈ e
      · induction e using Sym2.ind with
        | _ p q =>
          simp only [Sym2.mem_iff] at hu₀_in
          have hex_w : ∃ w ∈ N4, s(p, q) = s(w, u₀) := by
            rcases hu₀_in with rfl | rfl
            · exact ⟨q, (hu₀_adj_iff q).mp he, Sym2.eq_swap⟩
            · exact ⟨p, (hu₀_adj_iff p).mp he.symm, rfl⟩
          obtain ⟨w, hwN, hEq⟩ := hex_w
          rw [hN4_4] at hwN
          simp only [Finset.mem_insert, Finset.mem_singleton] at hwN
          rcases hwN with rfl | rfl | rfl | rfl
          · refine ⟨Q₁, Or.inr ?_, by rw [Q₁s.2.1, hEq]; exact Or.inr rfl⟩
            have hmem : L₂[i₁.val]'(by omega) ∈ L₂ := List.getElem_mem (by omega)
            rwa [hL₂_get i₁.val i₁.isLt, if_neg hi12_val, if_pos rfl] at hmem
          · refine ⟨Q₂, Or.inr ?_, by rw [Q₂s.2.1, hEq]; exact Or.inr rfl⟩
            have hmem : L₂[i₂.val]'(by omega) ∈ L₂ := List.getElem_mem (by omega)
            rwa [hL₂_get i₂.val i₂.isLt, if_pos rfl] at hmem
          · exact ⟨Q₃, Or.inl rfl, by rw [hQ₃_edge, hEq]; exact Or.inl rfl⟩
          · exact ⟨Q₃, Or.inl rfl, by rw [hQ₃_edge, hEq]; exact Or.inr rfl⟩
      · have hm : e ∈ edgeUnion L₁ := by rw [hL₁_edge]; exact ⟨he, hu₀_in⟩
        rcases Set.mem_iUnion₂.mp hm with ⟨P, hP, hPe⟩
        rw [List.mem_iff_getElem] at hP
        rcases hP with ⟨k, hk, rfl⟩
        refine ⟨L₂[k]'(by omega), Or.inr (List.getElem_mem (by omega)), ?_⟩
        rw [hL₂_get k hk]
        by_cases hk2 : k = i₂.val
        · rw [if_pos hk2, Q₂s.2.1]; subst hk2; exact Or.inl hPe
        · rw [if_neg hk2]
          by_cases hk1 : k = i₁.val
          · rw [if_pos hk1, Q₁s.2.1]; subst hk1; exact Or.inl hPe
          · rw [if_neg hk1]; exact hPe
  have hdec : IsPathListDecomp G L₃ := ⟨hL₃_disj, hL₃_edge⟩
  obtain ⟨D, hP, hD, hcard⟩ := hdec.toFinset_decomp
  refine ⟨D, hP, hD, ?_⟩
  rw [ceil_div_two_eq]
  have hL₃_len : L₃.length = L₁.length + 1 := by simp [L₃, hL₂_len]
  rcases heven with ⟨r, hr⟩
  omega

/-! ## Section 3. Complete ALL-`Δ` `K₆ / K₆ - e` Reduction to Local 2-Piece Splitting (`156/156` `g ≤ 6`) -/

section Section3
open scoped Classical

/-! ### 3.1 Contiguous Subpath / Arc Predicates and Local 2-Piece Splitting Hypotheses -/

/-- Support vertex list of a `Piece G`. -/
def pieceSupport {V : Type*} {G : SimpleGraph V} : Piece G → List V
  | Piece.path P => P.walk.support
  | Piece.cycle C => C.walk.support

/-- `V(C)` is a contiguous subpath of simple path `P`. -/
def IsContigSubpath {V : Type*} {G : SimpleGraph V}
    (P : PathPiece G) (S : Finset V) : Prop :=
  ∃ (a b : V) (_ : a ∈ S) (_ : b ∈ S)
    (pL : G.Walk P.fst a) (pM : G.Walk a b) (pR : G.Walk b P.snd),
    P.walk = (pL.append pM).append pR ∧
    (∀ w : V, w ∈ pM.support ↔ w ∈ S) ∧
    (∀ w ∈ pL.support, w ≠ a → w ∉ S) ∧
    (∀ w ∈ pR.support, w ≠ b → w ∉ S)

/-- `S` is a contiguous arc of simple cycle `C` (including `V(C) = S`). -/
def IsContigArc {V : Type*} {G : SimpleGraph V}
    (C : CyclePiece G) (S : Finset V) : Prop :=
  (∀ w : V, w ∈ C.walk.support ↔ w ∈ S) ∨
  ∃ (a b : V) (_ : a ∈ S) (_ : b ∈ S)
    (pM : G.Walk a b) (pO : G.Walk b a),
    pM.IsPath ∧ pO.IsPath ∧
    Disjoint pM.toSubgraph.edgeSet pO.toSubgraph.edgeSet ∧
    C.walk.toSubgraph.edgeSet = pM.toSubgraph.edgeSet ∪ pO.toSubgraph.edgeSet ∧
    (∀ w : V, w ∈ pM.support ↔ w ∈ S) ∧
    (∀ w ∈ pO.support, w ≠ a → w ≠ b → w ∉ S)

/-- Local 2-piece splitting hypothesis for `(Path, Cycle)` when `V(C)` is NOT a contiguous subpath of `P`. -/
def PCSplitHyp {V : Type*} [DecidableEq V] (G : SimpleGraph V) : Prop :=
  ∀ (P : PathPiece G) (C : CyclePiece G),
    Disjoint P.walk.toSubgraph.edgeSet C.walk.toSubgraph.edgeSet →
    (∃ v : V, v ∈ P.walk.support ∧ v ∈ C.walk.support) →
    ¬IsContigSubpath P C.walk.support.toFinset →
    ∃ Q₁ Q₂ : PathPiece G,
      Disjoint Q₁.walk.toSubgraph.edgeSet Q₂.walk.toSubgraph.edgeSet ∧
      Q₁.walk.toSubgraph.edgeSet ∪ Q₂.walk.toSubgraph.edgeSet =
        P.walk.toSubgraph.edgeSet ∪ C.walk.toSubgraph.edgeSet

/-- Local 2-piece splitting hypothesis for `(Cycle, Cycle)` when `V(C₁)` is NOT a contiguous arc of `C₂`. -/
def CCSplitHyp {V : Type*} [DecidableEq V] (G : SimpleGraph V) : Prop :=
  ∀ (C₁ C₂ : CyclePiece G),
    Disjoint C₁.walk.toSubgraph.edgeSet C₂.walk.toSubgraph.edgeSet →
    (∃ v : V, v ∈ C₁.walk.support ∧ v ∈ C₂.walk.support) →
    C₁.walk.support.toFinset.card ≤ C₂.walk.support.toFinset.card →
    ¬IsContigArc C₂ C₁.walk.support.toFinset →
    ∃ Q₁ Q₂ : PathPiece G,
      Disjoint Q₁.walk.toSubgraph.edgeSet Q₂.walk.toSubgraph.edgeSet ∧
      Q₁.walk.toSubgraph.edgeSet ∪ Q₂.walk.toSubgraph.edgeSet =
        C₁.walk.toSubgraph.edgeSet ∪ C₂.walk.toSubgraph.edgeSet

/-! ### 3.2 Inside-Edge & Cut-Edge Counting Helpers -/

/-- Edges in `E` with both endpoints in `S`. -/
noncomputable def insideEdges {V : Type*} [Fintype V] (S : Finset V) (E : Set (Sym2 V)) :
    Finset (Sym2 V) :=
  Finset.univ.filter (fun e : Sym2 V => e ∈ E ∧ ∀ u ∈ e, u ∈ S)

/-- Edges in `E` crossing between `S` and `Sᶜ`. -/
noncomputable def crossEdges {V : Type*} [Fintype V] (S : Finset V) (E : Set (Sym2 V)) :
    Finset (Sym2 V) :=
  Finset.univ.filter (fun e : Sym2 V => e ∈ E ∧ (∃ u ∈ e, u ∈ S) ∧ (∃ v ∈ e, v ∉ S))

/-- Upper bound `2 * |insideEdges S G.edgeSet| ≤ |S| * (|S| - 1)` for any simple graph `G`. -/
lemma two_mul_insideEdges_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (S : Finset V) :
    2 * (insideEdges S G.edgeSet).card ≤ S.card * (S.card - 1) := by
  let f : Sym2 V → Finset (V × V) := fun e => S.offDiag.filter (fun p => s(p.1, p.2) = e)
  have hf_sub : (insideEdges S G.edgeSet).biUnion f ⊆ S.offDiag := by
    intro p hp; simp only [Finset.mem_biUnion, f, Finset.mem_filter] at hp
    rcases hp with ⟨_, _, hp1, _⟩; exact hp1
  have hf_disj : Set.PairwiseDisjoint (insideEdges S G.edgeSet : Set (Sym2 V)) f := by
    intro e₁ _ e₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]; intro p hp1 hp2
    simp only [f, Finset.mem_filter] at hp1 hp2
    exact hne (hp1.2.symm.trans hp2.2)
  have hf_card : ∀ e ∈ insideEdges S G.edgeSet, 2 ≤ (f e).card := by
    intro e he
    simp only [insideEdges, Finset.mem_filter, Finset.mem_univ, true_and] at he
    induction e using Sym2.ind with
    | _ x y =>
      have hxy : x ≠ y := G.ne_of_adj he.1
      have hxS : x ∈ S := he.2 x (by simp)
      have hyS : y ∈ S := he.2 y (by simp)
      have h1 : (x, y) ∈ f s(x, y) := by
        simp only [f, Finset.mem_filter, Finset.mem_offDiag]; exact ⟨⟨hxS, hyS, hxy⟩, trivial⟩
      have h2 : (y, x) ∈ f s(x, y) := by
        simp only [f, Finset.mem_filter, Finset.mem_offDiag]
        exact ⟨⟨hyS, hxS, hxy.symm⟩, Sym2.eq_swap⟩
      have hne_pair : (x, y) ≠ (y, x) := fun h => hxy (Prod.mk.inj h).1
      have hsub : ({(x, y), (y, x)} : Finset (V × V)) ⊆ f s(x, y) := by
        intro p hp; simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl <;> assumption
      calc 2 = ({(x, y), (y, x)} : Finset (V × V)).card := by simp [hne_pair]
        _ ≤ (f s(x, y)).card := Finset.card_le_card hsub
  have hsum : 2 * (insideEdges S G.edgeSet).card ≤ S.offDiag.card := by
    calc 2 * (insideEdges S G.edgeSet).card
        = ∑ _e ∈ insideEdges S G.edgeSet, 2 := by simp [mul_comm]
      _ ≤ ∑ e ∈ insideEdges S G.edgeSet, (f e).card := Finset.sum_le_sum hf_card
      _ = ((insideEdges S G.edgeSet).biUnion f).card := (Finset.card_biUnion hf_disj).symm
      _ ≤ S.offDiag.card := Finset.card_le_card hf_sub
  rw [Finset.offDiag_card] at hsum
  have : S.card * S.card - S.card = S.card * (S.card - 1) := by
    cases h : S.card with
    | zero => simp
    | succ k => simp [Nat.mul_succ]
  omega

/-- Pure arithmetic: `2 * m + 2 * r * (m - 1) ≤ m * (m - 1)` (for `m ≥ 3`) forces `2 * r ≤ m - 3`. -/
lemma two_mul_touch_le_sub_three {m r : ℕ} (hm : 3 ≤ m)
    (h : 2 * m + 2 * r * (m - 1) ≤ m * (m - 1)) : 2 * r ≤ m - 3 := by
  by_contra hgt
  push Not at hgt
  have hge : m - 2 ≤ 2 * r := by omega
  have h1 : (m - 2) * (m - 1) ≤ 2 * r * (m - 1) := Nat.mul_le_mul_right (m - 1) hge
  have h2 : 2 * m + (m - 2) * (m - 1) ≤ m * (m - 1) := le_trans (Nat.add_le_add_left h1 (2 * m)) h
  have h3 : (m - 2) * (m - 1) + 2 * (m - 1) = m * (m - 1) := by
    rw [← Nat.add_mul]; congr 1; omega
  omega

/-- For any simple path `p` with `p.support ↔ S`, `p` has `S.card - 1` edges inside `S`. -/
lemma path_insideEdges_card {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {a b : V} (p : G.Walk a b) (hp : p.IsPath) (S : Finset V)
    (hS : ∀ w : V, w ∈ p.support ↔ w ∈ S) :
    S.card - 1 ≤ (insideEdges S p.toSubgraph.edgeSet).card := by
  have hsupp_eq : p.support.toFinset = S := by ext w; simp [hS]
  have hlen_supp : p.support.length = S.card := by
    rw [← hsupp_eq, List.toFinset_card_of_nodup hp.support_nodup]
  have hp_len : p.length = S.card - 1 := by
    have := Walk.length_support p; omega
  have hedge_card : p.edges.toFinset.card = S.card - 1 := by
    rw [List.toFinset_card_of_nodup hp.isTrail.edges_nodup, Walk.length_edges, hp_len]
  rw [← hedge_card]
  refine Finset.card_le_card (fun e he => ?_)
  rw [List.mem_toFinset] at he
  simp only [insideEdges, Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨(Walk.mem_edges_toSubgraph p).mpr he, fun u hu => (hS u).mp ?_⟩
  exact Walk.mem_support_of_mem_edges he hu

/-- For any simple cycle `c` with `S = c.support.toFinset`, `c` has `S.card` edges inside `S`
and `3 ≤ S.card`. -/
lemma cycle_insideEdges_card {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (C : CyclePiece G) :
    3 ≤ C.walk.support.toFinset.card ∧
    C.walk.support.toFinset.card ≤ (insideEdges C.walk.support.toFinset C.walk.toSubgraph.edgeSet).card := by
  let S := C.walk.support.toFinset
  have hnd_tail : C.walk.support.tail.Nodup := C.isCycle.support_nodup
  have hsupp_tail : C.walk.support.tail.toFinset = S := by
    ext w; simp only [S, List.mem_toFinset]
    constructor
    · exact List.mem_of_mem_tail
    · intro hw
      rw [← Walk.cons_tail_support] at hw
      rcases List.mem_cons.mp hw with rfl | htl
      · cases hc_eq : C.walk with
        | nil => exact absurd (hc_eq ▸ C.isCycle) Walk.not_isCycle_nil
        | cons _ p' =>
          rw [Walk.support_cons, List.tail_cons]; exact Walk.end_mem_support p'
      · exact htl
  have hS_len : S.card = C.walk.length := by
    rw [← hsupp_tail, List.toFinset_card_of_nodup hnd_tail, List.length_tail, Walk.length_support]
    omega
  have h3 : 3 ≤ S.card := by rw [hS_len]; exact C.isCycle.three_le_length
  refine ⟨h3, ?_⟩
  have hedge_card : C.walk.edges.toFinset.card = S.card := by
    rw [List.toFinset_card_of_nodup C.isCycle.isTrail.edges_nodup, Walk.length_edges, hS_len]
  rw [← hedge_card]
  refine Finset.card_le_card (fun e he => ?_)
  rw [List.mem_toFinset] at he
  simp only [insideEdges, Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨(Walk.mem_edges_toSubgraph _).mpr he, fun u hu => ?_⟩
  rw [List.mem_toFinset]; exact Walk.mem_support_of_mem_edges he hu

/-- Tail crossing-edge lemma: a path `w : G.Walk u a` with `a ∈ S` and `∀ x ∈ w.support, x ≠ a → x ∉ S`
satisfies `(if u ∈ S then 1 else 0) + (crossEdges S w.toSubgraph.edgeSet).card ≤ 1`,
and if `u ∈ S` then `w.Nil` (`u = a`, 0 crossing edges). -/
lemma tail_boundary_le_one {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {S : Finset V} {u a : V} (ha : a ∈ S) (w : G.Walk u a) (hw : w.IsPath)
    (hout : ∀ x ∈ w.support, x ≠ a → x ∉ S) :
    (if u ∈ S then 1 else 0) + (crossEdges S w.toSubgraph.edgeSet).card ≤ 1 := by
  by_cases hu : u ∈ S
  · have hua : u = a := by by_contra hne; exact hout u (Walk.start_mem_support w) hne hu
    subst hua
    have hnil : w = Walk.nil := by
      cases w with
      | nil => rfl
      | cons h p' =>
        exfalso
        have hnd := hw.support_nodup
        rw [Walk.support_cons, List.nodup_cons] at hnd
        exact hnd.1 (Walk.end_mem_support p')
    subst hnil
    have h0 : crossEdges S (Walk.nil : G.Walk u u).toSubgraph.edgeSet = ∅ := by
      ext e; simp [crossEdges]
    rw [if_pos hu, h0]; simp
  · rw [if_neg hu, zero_add]
    cases hrev : w.reverse with
    | nil =>
      exfalso; exact hu (by simpa using ha)
    | @cons _ y _ h_ay qrev =>
      have hnd := (hrev ▸ hw.reverse).support_nodup
      rw [Walk.support_cons, List.nodup_cons] at hnd
      have hsub : crossEdges S w.toSubgraph.edgeSet ⊆ {s(a, y)} := by
        intro e he
        simp only [crossEdges, Finset.mem_filter, Finset.mem_univ, true_and] at he
        rw [Walk.mem_edges_toSubgraph, ← List.mem_reverse, ← Walk.edges_reverse, hrev,
          Walk.edges_cons, List.mem_cons] at he
        rcases he.1 with rfl | hmq
        · simp
        · exfalso
          rcases he.2.1 with ⟨x, hxe, hxS⟩
          have hx_q : x ∈ qrev.support := Walk.mem_support_of_mem_edges hmq hxe
          have hxa : x ≠ a := fun hEq => hnd.1 (hEq ▸ hx_q)
          have hx_w : x ∈ w.support := by
            rw [← List.mem_reverse, ← Walk.support_reverse, hrev, Walk.support_cons]
            exact List.mem_cons_of_mem _ hx_q
          exact hout x hx_w hxa hxS
      exact le_trans (Finset.card_le_card hsub) (by simp)

/-- For `IsContigSubpath P S`: `S.card - 1 ≤ |insideEdges S P.edgeSet|` and
`(if P.fst ∈ S then 1 else 0) + (if P.snd ∈ S then 1 else 0) + |crossEdges S P.edgeSet| ≤ 2`. -/
lemma contigSubpath_counts {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {P : PathPiece G} {S : Finset V} (hc : IsContigSubpath P S) :
    S.card - 1 ≤ (insideEdges S P.walk.toSubgraph.edgeSet).card ∧
    (if P.fst ∈ S then 1 else 0) + (if P.snd ∈ S then 1 else 0) +
      (crossEdges S P.walk.toSubgraph.edgeSet).card ≤ 2 := by
  rcases hc with ⟨a, b, haS, hbS, pL, pM, pR, hPeq, hpM_S, hpL_out, hpR_out⟩
  have hpLM_path : (pL.append pM).IsPath := by
    have hnd := P.isPath.support_nodup
    rw [hPeq, Walk.support_append, List.nodup_append] at hnd
    exact Walk.IsPath.mk' hnd.1
  have hpL_path : pL.IsPath := by
    have hnd := hpLM_path.support_nodup
    rw [Walk.support_append, List.nodup_append] at hnd
    exact Walk.IsPath.mk' hnd.1
  have hpM_path : pM.IsPath := by
    have hnd := hpLM_path.support_nodup
    rw [Walk.support_append] at hnd
    have hnd2 := (List.nodup_append.mp hnd).2.1
    refine Walk.IsPath.mk' ?_
    rw [← Walk.cons_tail_support]
    refine List.nodup_cons.mpr ⟨?_, hnd2⟩
    intro hm
    exact (List.nodup_append.mp hnd).2.2 a (Walk.end_mem_support pL) a hm rfl
  have hpR_path : pR.IsPath := by
    have hnd := P.isPath.support_nodup
    rw [hPeq, Walk.support_append] at hnd
    have hnd2 := (List.nodup_append.mp hnd).2.1
    refine Walk.IsPath.mk' ?_
    rw [← Walk.cons_tail_support]
    refine List.nodup_cons.mpr ⟨?_, hnd2⟩
    intro hm
    exact (List.nodup_append.mp hnd).2.2 b (Walk.end_mem_support (pL.append pM)) b hm rfl
  have hP_edges : P.walk.toSubgraph.edgeSet =
      pL.toSubgraph.edgeSet ∪ pM.toSubgraph.edgeSet ∪ pR.toSubgraph.edgeSet := by
    rw [hPeq]; ext e
    simp only [Walk.mem_edges_toSubgraph, Walk.edges_append, List.mem_append, Set.mem_union]
  constructor
  · refine le_trans (path_insideEdges_card pM hpM_path S hpM_S) (Finset.card_le_card ?_)
    intro e he
    simp only [insideEdges, Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
    exact ⟨by rw [hP_edges]; exact Or.inl (Or.inr he.1), he.2⟩
  · have hL := tail_boundary_le_one haS pL hpL_path hpL_out
    have hR := tail_boundary_le_one hbS pR.reverse hpR_path.reverse (fun x hx hxb =>
      hpR_out x (by rwa [Walk.support_reverse, List.mem_reverse] at hx) hxb)
    have hM_cross : crossEdges S pM.toSubgraph.edgeSet = ∅ := by
      ext e; simp only [crossEdges, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
        iff_false, not_and]
      rintro he ⟨_, _, _⟩ ⟨v, hve, hv_not⟩
      exact hv_not ((hpM_S v).mp (Walk.mem_support_of_mem_edges ((Walk.mem_edges_toSubgraph _).mp he) hve))
    have hcross_sub : crossEdges S P.walk.toSubgraph.edgeSet ⊆
        crossEdges S pL.toSubgraph.edgeSet ∪ crossEdges S pR.reverse.toSubgraph.edgeSet := by
      intro e he
      simp only [crossEdges, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at he ⊢
      rw [hP_edges] at he
      rcases he.1 with (h1 | h2) | h3
      · exact Or.inl ⟨h1, he.2⟩
      · exfalso
        have : e ∈ crossEdges S pM.toSubgraph.edgeSet := by
          simp only [crossEdges, Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨h2, he.2⟩
        rw [hM_cross] at this; exact Finset.notMem_empty _ this
      · refine Or.inr ⟨?_, he.2⟩
        rwa [Walk.mem_edges_toSubgraph, Walk.edges_reverse, List.mem_reverse, ← Walk.mem_edges_toSubgraph]
    have hcard_le : (crossEdges S P.walk.toSubgraph.edgeSet).card ≤
        (crossEdges S pL.toSubgraph.edgeSet).card + (crossEdges S pR.reverse.toSubgraph.edgeSet).card :=
      le_trans (Finset.card_le_card hcross_sub) (Finset.card_union_le _ _)
    omega

/-- For `IsContigArc C S`: `S.card - 1 ≤ |insideEdges S C.edgeSet|` and `|crossEdges S C.edgeSet| ≤ 2`. -/
lemma contigArc_counts {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {C : CyclePiece G} {S : Finset V} (hc : IsContigArc C S) :
    S.card - 1 ≤ (insideEdges S C.walk.toSubgraph.edgeSet).card ∧
    (crossEdges S C.walk.toSubgraph.edgeSet).card ≤ 2 := by
  rcases hc with hsame | ⟨a, b, haS, hbS, pM, pO, hpM, hpO, _, hC_edge, hpM_S, hpO_out⟩
  · have hEqS : C.walk.support.toFinset = S := by ext w; simp [hsame]
    have hci := cycle_insideEdges_card C
    rw [hEqS] at hci
    have h0 : crossEdges S C.walk.toSubgraph.edgeSet = ∅ := by
      ext e; simp only [crossEdges, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
        iff_false, not_and]
      rintro he _ ⟨v, hve, hv_not⟩
      exact hv_not ((hsame v).mp (Walk.mem_support_of_mem_edges ((Walk.mem_edges_toSubgraph _).mp he) hve))
    rw [h0]
    exact ⟨Nat.le_trans (Nat.sub_le _ _) hci.2, by simp⟩
  · constructor
    · refine le_trans (path_insideEdges_card pM hpM S hpM_S) (Finset.card_le_card ?_)
      intro e he
      simp only [insideEdges, Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
      exact ⟨by rw [hC_edge]; exact Or.inl he.1, he.2⟩
    · have hM_cross : crossEdges S pM.toSubgraph.edgeSet = ∅ := by
        ext e; simp only [crossEdges, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false, not_and]
        rintro he _ ⟨v, hve, hv_not⟩
        exact hv_not ((hpM_S v).mp (Walk.mem_support_of_mem_edges ((Walk.mem_edges_toSubgraph _).mp he) hve))
      have hsub_O : crossEdges S C.walk.toSubgraph.edgeSet ⊆ crossEdges S pO.toSubgraph.edgeSet := by
        intro e he
        simp only [crossEdges, Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
        rw [hC_edge] at he
        rcases he.1 with h1 | h2
        · exfalso
          have : e ∈ crossEdges S pM.toSubgraph.edgeSet := by
            simp only [crossEdges, Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨h1, he.2⟩
          rw [hM_cross] at this; exact Finset.notMem_empty _ this
        · exact ⟨h2, he.2⟩
      refine le_trans (Finset.card_le_card hsub_O) ?_
      cases pO with
      | nil =>
        have : crossEdges S (Walk.nil : G.Walk a a).toSubgraph.edgeSet = ∅ := by
          ext e; simp [crossEdges]
        rw [this]; simp
      | @cons _ z₁ _ h_bz1 q1 =>
        cases hq1_rev : q1.reverse with
        | nil =>
          have h0 : crossEdges S (Walk.cons h_bz1 q1).toSubgraph.edgeSet = ∅ := by
            ext e
            simp only [crossEdges, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
              iff_false, not_and]
            rintro he _ ⟨v, hve, hv_not⟩
            have hq1_nil : q1 = Walk.nil := by
              have := congrArg Walk.reverse hq1_rev
              rw [Walk.reverse_reverse] at this; exact this
            have hmem : e = s(b, a) := by
              rw [Walk.mem_edges_toSubgraph] at he
              subst hq1_nil; simp at he; exact he
            rw [hmem, Sym2.mem_iff] at hve
            rcases hve with rfl | rfl
            · exact hv_not hbS
            · exact hv_not haS
          rw [h0]; simp
        | @cons _ z₂ _ h_az2 q2rev =>
          have hnd_pO := hpO.support_nodup
          rw [Walk.support_cons, List.nodup_cons] at hnd_pO
          have hnd_q1rev := (hq1_rev ▸ (Walk.IsPath.mk' hnd_pO.2).reverse).support_nodup
          rw [Walk.support_cons, List.nodup_cons] at hnd_q1rev
          have hsub2 : crossEdges S (Walk.cons h_bz1 q1).toSubgraph.edgeSet ⊆ {s(b, z₁), s(a, z₂)} := by
            intro e he
            simp only [crossEdges, Finset.mem_filter, Finset.mem_univ, true_and,
              Finset.mem_insert, Finset.mem_singleton] at he ⊢
            rw [Walk.mem_edges_toSubgraph, Walk.edges_cons, List.mem_cons] at he
            rcases he.1 with rfl | hmq1
            · exact Or.inl rfl
            · rw [← List.mem_reverse, ← Walk.edges_reverse, hq1_rev, Walk.edges_cons, List.mem_cons] at hmq1
              rcases hmq1 with rfl | hmq2
              · exact Or.inr rfl
              · exfalso
                rcases he.2.1 with ⟨x, hxe, hxS⟩
                have hx_q2 : x ∈ q2rev.support := Walk.mem_support_of_mem_edges hmq2 hxe
                have hxa : x ≠ a := fun h => hnd_q1rev.1 (h ▸ hx_q2)
                have hx_q1 : x ∈ q1.support := by
                  rw [← List.mem_reverse, ← Walk.support_reverse, hq1_rev, Walk.support_cons]
                  exact List.mem_cons_of_mem _ hx_q2
                have hxb : x ≠ b := fun h => hnd_pO.1 (h ▸ hx_q1)
                have hx_pO : x ∈ (Walk.cons h_bz1 q1).support := by
                  rw [Walk.support_cons]; exact List.mem_cons_of_mem _ hx_q1
                exact hpO_out x hx_pO hxa hxb hxS
          exact le_trans (Finset.card_le_card hsub2) (by
            calc ({s(b, z₁), s(a, z₂)} : Finset (Sym2 V)).card ≤ ({s(a, z₂)} : Finset (Sym2 V)).card + 1 :=
                  Finset.card_insert_le _ _
              _ = 2 := by simp)

/-- **Key `K₆ / K₆ - e` Cut-Force Lemma (`eout_forces_VE_subset`):**
If `IsK6Even G ∨ IsK6MinusEEven G` and `(crossEdges S G.edgeSet).card + 3 ≤ (S ∩ V_E).card`,
then `V_E ⊆ S` AND `(crossEdges S G.edgeSet).card ≤ 3`! -/
lemma eout_forces_VE_subset {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hK6 : IsK6Even G ∨ IsK6MinusEEven G)
    (S : Finset V)
    (heout : (crossEdges S G.edgeSet).card + 3 ≤ (S ∩ C1OrderedEvenMatching.evenVerts G).card) :
    C1OrderedEvenMatching.evenVerts G ⊆ S ∧ (crossEdges S G.edgeSet).card ≤ 3 := by
  let VE := C1OrderedEvenMatching.evenVerts G
  have hVE_card : VE.card = 6 := by rcases hK6 with ⟨h, _⟩ | ⟨h, _⟩ <;> exact h
  have hsub_le : (S ∩ VE).card ≤ 6 := by
    calc (S ∩ VE).card ≤ VE.card := Finset.card_le_card Finset.inter_subset_right
      _ = 6 := hVE_card
  have heout' : (crossEdges S G.edgeSet).card + 3 ≤ (S ∩ VE).card := heout
  have hVE_sub : VE ⊆ S := by
    by_contra hnot
    let A := S ∩ VE
    let B := VE \ S
    have hAB_card : A.card + B.card = 6 := by
      have h1 := Finset.card_sdiff_add_card_inter VE S
      rw [Finset.inter_comm] at h1
      change B.card + A.card = VE.card at h1
      omega
    have hB_pos : 1 ≤ B.card := by
      have : B.Nonempty := Finset.sdiff_nonempty.mpr hnot
      exact Finset.card_pos.mpr this
    have hA_le5 : A.card ≤ 5 := by omega
    have hA_ge3 : 3 ≤ A.card := by change (crossEdges S G.edgeSet).card + 3 ≤ A.card at heout'; omega
    -- Count pairs `(u, v) ∈ A ×ˢ B` that are adjacent in `G`!
    -- At most ONE pair in `A ×ˢ B` can be non-adjacent (only `{u₀, v₀}` in `K₆ - e`)!
    have hnonadj_le1 : ((A ×ˢ B).filter (fun p => ¬G.Adj p.1 p.2)).card ≤ 1 := by
      rcases hK6 with ⟨_, hall⟩ | ⟨_, u₀, hu₀, v₀, hv₀, huv, _, hall⟩
      · have hempty : (A ×ˢ B).filter (fun p => ¬G.Adj p.1 p.2) = ∅ := by
          ext ⟨u, v⟩; simp only [Finset.mem_filter, Finset.mem_product, Finset.notMem_empty,
            iff_false, not_and, not_not, A, B, Finset.mem_inter, Finset.mem_sdiff]
          rintro ⟨⟨huS, huV⟩, ⟨hvV, hvS⟩⟩
          exact hall u huV v hvV (fun h => hvS (h ▸ huS))
        rw [hempty]; simp
      · have hsub : (A ×ˢ B).filter (fun p => ¬G.Adj p.1 p.2) ⊆
            if u₀ ∈ S then {(u₀, v₀)} else {(v₀, u₀)} := by
          intro ⟨u, v⟩ hp
          simp only [Finset.mem_filter, Finset.mem_product, A, B, Finset.mem_inter,
            Finset.mem_sdiff] at hp
          rcases hp with ⟨⟨⟨huS, huV⟩, ⟨hvV, hvS⟩⟩, hnadj⟩
          have hne : u ≠ v := fun h => hvS (h ▸ huS)
          have hpair : ({u, v} : Finset V) = {u₀, v₀} := by
            by_contra hne_p; exact hnadj (hall u huV v hvV hne hne_p)
          have hu_in : u ∈ ({u₀, v₀} : Finset V) := by rw [← hpair]; simp
          have hv_in : v ∈ ({u₀, v₀} : Finset V) := by rw [← hpair]; simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hu_in hv_in
          split_ifs with hu₀S
          · simp only [Finset.mem_singleton, Prod.mk.injEq]
            rcases hu_in with rfl | rfl
            · rcases hv_in with rfl | rfl
              · exact (hne rfl).elim
              · exact ⟨rfl, rfl⟩
            · rcases hv_in with rfl | rfl
              · exact (hvS hu₀S).elim
              · exact (hne rfl).elim
          · simp only [Finset.mem_singleton, Prod.mk.injEq]
            rcases hu_in with rfl | rfl
            · exact (hu₀S huS).elim
            · rcases hv_in with rfl | rfl
              · exact ⟨rfl, rfl⟩
              · exact (hne rfl).elim
        refine le_trans (Finset.card_le_card hsub) ?_
        split_ifs <;> simp
    have hadj_card : A.card * B.card ≤ ((A ×ˢ B).filter (fun p => G.Adj p.1 p.2)).card + 1 := by
      have htot := Finset.card_filter_add_card_filter_not (s := A ×ˢ B) (p := fun p => G.Adj p.1 p.2)
      rw [Finset.card_product] at htot
      omega
    -- Map `(u, v) ↦ s(u, v)` injectively into `crossEdges S G.edgeSet`!
    have hinj : Set.InjOn (fun p : V × V => s(p.1, p.2))
        (((A ×ˢ B).filter (fun p => G.Adj p.1 p.2) : Finset (V × V)) : Set (V × V)) := by
      rintro ⟨u₁, v₁⟩ h1 ⟨u₂, v₂⟩ h2 hEq
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, A, B,
        Finset.mem_inter, Finset.mem_sdiff] at h1 h2
      rw [Sym2.eq_iff] at hEq
      rcases hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · exact (h1.1.2.2 h2.1.1.1).elim
    have himg_sub : ((A ×ˢ B).filter (fun p => G.Adj p.1 p.2)).image (fun p => s(p.1, p.2)) ⊆
        crossEdges S G.edgeSet := by
      intro e he
      rw [Finset.mem_image] at he
      rcases he with ⟨⟨u, v⟩, hp, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_product, A, B, Finset.mem_inter,
        Finset.mem_sdiff] at hp
      simp only [crossEdges, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hp.2, ⟨u, by simp, hp.1.1.1⟩, ⟨v, by simp, hp.1.2.2⟩⟩
    have hcross_ge : A.card * B.card ≤ (crossEdges S G.edgeSet).card + 1 := by
      calc A.card * B.card ≤ ((A ×ˢ B).filter (fun p => G.Adj p.1 p.2)).card + 1 := hadj_card
        _ = (((A ×ˢ B).filter (fun p => G.Adj p.1 p.2)).image (fun p => s(p.1, p.2))).card + 1 := by
            rw [Finset.card_image_of_injOn hinj]
        _ ≤ (crossEdges S G.edgeSet).card + 1 := Nat.add_le_add_right (Finset.card_le_card himg_sub) 1
    -- `3 ≤ A.card ≤ 5`, `B.card = 6 - A.card` ⇒ `A.card * B.card ≥ 5` while `e_out + 1 ≤ A.card - 2 ≤ 3`!
    have hA_cases : A.card = 3 ∨ A.card = 4 ∨ A.card = 5 := by omega
    rcases hA_cases with h3 | h4 | h5 <;> nlinarith
  exact ⟨hVE_sub, by omega⟩

/-! ### 3.3 Piece Degree-Parity, Sublist Replacement, and Complete `K₆ / K₆ - e` Closure -/

/-- Number of edges of `E` incident to vertex `v`. -/
noncomputable def incDeg {V : Type*} [Fintype V] [DecidableEq V] (E : Set (Sym2 V)) (v : V) : ℕ :=
  (Finset.univ.filter (fun e : Sym2 V => e ∈ E ∧ v ∈ e)).card

lemma incDeg_graph_eq_degree {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    incDeg G.edgeSet v = G.degree v := by
  rw [incDeg, ← G.card_neighborFinset_eq_degree]
  symm
  refine Finset.card_bij (fun w _ => s(v, w)) ?_ ?_ ?_
  · intro w hw
    simp only [mem_neighborFinset] at hw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, SimpleGraph.mem_edgeSet]
    exact ⟨hw, by simp⟩
  · intro w₁ hw₁ w₂ hw₂ hEq
    simp only [mem_neighborFinset] at hw₁ hw₂
    rw [Sym2.eq_iff] at hEq
    rcases hEq with ⟨_, rfl⟩ | ⟨h1, _⟩
    · rfl
    · exact absurd h1 hw₂.ne
  · intro e he
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
    induction e using Sym2.ind with
    | _ x y =>
      simp only [Sym2.mem_iff] at he
      rcases he.2 with rfl | rfl
      · exact ⟨y, (mem_neighborFinset G v y).mpr he.1, rfl⟩
      · exact ⟨x, (mem_neighborFinset G v x).mpr he.1.symm, Sym2.eq_swap⟩

lemma incDeg_union_disj {V : Type*} [Fintype V] [DecidableEq V] {E₁ E₂ : Set (Sym2 V)}
    (hdisj : Disjoint E₁ E₂) (v : V) :
    incDeg (E₁ ∪ E₂) v = incDeg E₁ v + incDeg E₂ v := by
  simp only [incDeg]
  rw [← Finset.card_union_of_disjoint]
  · congr 1; ext e; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      Set.mem_union]; tauto
  · rw [Finset.disjoint_left]; intro e h1 h2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    exact Set.disjoint_left.mp hdisj h1.1 h2.1

lemma incDeg_pieceList_eq_sum {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (L : List (Piece G)) (hL : PiecePairwiseDisj L) (v : V) :
    incDeg (pieceEdgeUnion L) v = (L.map (fun a => incDeg a.edgeSet v)).sum := by
  induction L with
  | nil =>
    simp only [pieceEdgeUnion, incDeg, List.not_mem_nil, Set.iUnion_of_empty, Set.iUnion_empty,
      Set.mem_empty_iff_false, false_and, Finset.filter_false, Finset.card_empty,
      List.map_nil, List.sum_nil]
  | cons a tl ih =>
    rw [PiecePairwiseDisj, List.pairwise_cons] at hL
    have hdisj : Disjoint a.edgeSet (pieceEdgeUnion tl) := by
      rw [Set.disjoint_left]; intro e he1 he2
      rcases Set.mem_iUnion₂.mp he2 with ⟨b, hb, heb⟩
      exact Set.disjoint_left.mp (hL.1 b hb) he1 heb
    have hunion : pieceEdgeUnion (a :: tl) = a.edgeSet ∪ pieceEdgeUnion tl := by
      ext e; simp [pieceEdgeUnion]
    rw [hunion, incDeg_union_disj hdisj, ih hL.2, List.map_cons, List.sum_cons]

/-- Helper: for any simple path `w : G.Walk x y`, `incDeg w.edgeSet v` is `1` if `v ∈ {x, y}` (`x ≠ y`),
and even (`0` or `2`) otherwise! -/
lemma incDeg_path_eq {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {x y : V} (w : G.Walk x y) (hw : w.IsPath) (v : V) :
    incDeg w.toSubgraph.edgeSet v =
      if x = y then 0
      else if v = x ∨ v = y then 1
      else if v ∈ w.support then 2 else 0 := by
  induction w with
  | nil =>
    simp only [ite_true, incDeg, Walk.mem_edges_toSubgraph, Walk.edges_nil, List.not_mem_nil,
      false_and, Finset.filter_false, Finset.card_empty]
  | @cons a b c hab w' ih =>
    have hnd := hw.support_nodup
    rw [Walk.support_cons, List.nodup_cons] at hnd
    have hw'_path : w'.IsPath := Walk.IsPath.mk' hnd.2
    have hac : a ≠ c := fun h => hnd.1 (h ▸ Walk.end_mem_support w')
    have hdisj : Disjoint ({s(a, b)} : Set (Sym2 V)) w'.toSubgraph.edgeSet := by
      rw [Set.disjoint_singleton_left, Walk.mem_edges_toSubgraph]
      intro hm; exact hnd.1 (Walk.fst_mem_support_of_mem_edges w' hm)
    have hunion : (Walk.cons hab w').toSubgraph.edgeSet = {s(a, b)} ∪ w'.toSubgraph.edgeSet := by
      ext e; simp only [Walk.mem_edges_toSubgraph, Walk.edges_cons, List.mem_cons, Set.mem_union,
        Set.mem_singleton_iff]
    have hsingle : incDeg ({s(a, b)} : Set (Sym2 V)) v = if v = a ∨ v = b then 1 else 0 := by
      simp only [incDeg, Set.mem_singleton_iff]
      by_cases hv : v = a ∨ v = b
      · rw [if_pos hv]
        have hfilt : Finset.univ.filter (fun e : Sym2 V => e = s(a, b) ∧ v ∈ e) = {s(a, b)} := by
          ext e; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          constructor
          · exact And.left
          · rintro rfl; exact ⟨rfl, by simp [hv]⟩
        rw [hfilt]; simp
      · rw [if_neg hv]
        have hfilt : Finset.univ.filter (fun e : Sym2 V => e = s(a, b) ∧ v ∈ e) = ∅ := by
          ext e; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
            iff_false, not_and]
          rintro rfl hmem; simp only [Sym2.mem_iff] at hmem; exact hv hmem
        rw [hfilt]; simp
    rw [hunion, incDeg_union_disj hdisj, hsingle, ih hw'_path, if_neg hac]
    by_cases hbc : b = c
    · subst hbc
      have hnil : w' = Walk.nil := by
        cases w' with
        | nil => rfl
        | cons _ q =>
          exfalso; have h2 := hw'_path.support_nodup
          rw [Walk.support_cons, List.nodup_cons] at h2
          exact h2.1 (Walk.end_mem_support q)
      subst hnil
      simp only [ite_true, add_zero, Walk.support_cons, Walk.support_nil, List.mem_cons,
        List.not_mem_nil, or_false]
      split_ifs <;> rfl
    · rw [if_neg hbc]
      have hba : b ≠ a := hab.ne.symm
      by_cases hva : v = a
      · subst hva
        simp only [true_or, ite_true, hba.symm, hac, or_self, ite_false, hnd.1]
      · by_cases hvb : v = b
        · subst hvb
          simp only [or_true, ite_true, true_or, hva, hbc, or_self, ite_false,
            Walk.support_cons, List.mem_cons, Walk.start_mem_support]
        · by_cases hvc : v = c
          · subst hvc
            simp only [hva, hvb, or_self, ite_false, or_true, ite_true, zero_add]
          · simp only [hva, hvb, hvc, or_self, ite_false, zero_add, Walk.support_cons, List.mem_cons,
              false_or]

/-- For any simple cycle `C`, `incDeg C.edgeSet v` is `2` if `v ∈ C.walk.support` and `0` otherwise (always EVEN!). -/
lemma incDeg_cycle_even {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (C : CyclePiece G) (v : V) : Even (incDeg C.walk.toSubgraph.edgeSet v) := by
  cases hc : C.walk with
  | nil => exact absurd (hc ▸ C.isCycle) Walk.not_isCycle_nil
  | @cons _ a _ h_ba p =>
    have hiff := (Walk.cons_isCycle_iff p h_ba).mp (hc ▸ C.isCycle)
    have hp : p.IsPath := hiff.1
    have hdisj : Disjoint ({s(C.base, a)} : Set (Sym2 V)) p.toSubgraph.edgeSet := by
      rw [Set.disjoint_singleton_left, Walk.mem_edges_toSubgraph]; exact hiff.2
    have hunion : (Walk.cons h_ba p).toSubgraph.edgeSet = {s(C.base, a)} ∪ p.toSubgraph.edgeSet := by
      ext e; simp only [Walk.mem_edges_toSubgraph, Walk.edges_cons, List.mem_cons, Set.mem_union,
        Set.mem_singleton_iff]
    rw [hunion, incDeg_union_disj hdisj, incDeg_path_eq p hp v, if_neg h_ba.ne.symm]
    have hsingle : incDeg ({s(C.base, a)} : Set (Sym2 V)) v = if v = C.base ∨ v = a then 1 else 0 := by
      simp only [incDeg, Set.mem_singleton_iff]
      by_cases hv : v = C.base ∨ v = a
      · rw [if_pos hv]
        have hfilt : Finset.univ.filter (fun e : Sym2 V => e = s(C.base, a) ∧ v ∈ e) = {s(C.base, a)} := by
          ext e; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          constructor; · exact And.left
          · rintro rfl; exact ⟨rfl, by simp [hv]⟩
        rw [hfilt]; simp
      · rw [if_neg hv]
        have hfilt : Finset.univ.filter (fun e : Sym2 V => e = s(C.base, a) ∧ v ∈ e) = ∅ := by
          ext e; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
            iff_false, not_and]
          rintro rfl hmem; simp only [Sym2.mem_iff] at hmem; exact hv hmem
        rw [hfilt]; simp
    rw [hsingle]
    by_cases hv : v = C.base ∨ v = a
    · have hv' : v = a ∨ v = C.base := hv.symm
      rw [if_pos hv, if_pos hv']; exact ⟨1, rfl⟩
    · have hv' : ¬(v = a ∨ v = C.base) := fun h => hv h.symm
      rw [if_neg hv, if_neg hv', zero_add]
      split_ifs
      · exact ⟨1, rfl⟩
      · exact ⟨0, rfl⟩

/-- Parity characterization of `incDeg a.edgeSet v` for a single `Piece G`:
it is odd iff `a` is a path with `v` as one of its endpoints! -/
lemma odd_incDeg_piece_iff {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (a : Piece G) (v : V) :
    Odd (incDeg a.edgeSet v) ↔ ∃ P : PathPiece G, a = Piece.path P ∧ (v = P.fst ∨ v = P.snd) := by
  cases a with
  | cycle C =>
    simp only [Piece.edgeSet, Piece.toSubgraph, reduceCtorEq, false_and, exists_false, iff_false]
    rw [← Nat.not_even_iff_odd, not_not]
    exact incDeg_cycle_even C v
  | path P =>
    simp only [Piece.edgeSet, Piece.toSubgraph, Piece.path.injEq, exists_eq_left']
    rw [incDeg_path_eq P.walk P.isPath v, if_neg P.ne_ends]
    by_cases hv : v = P.fst ∨ v = P.snd
    · rw [if_pos hv]; simp [hv]
    · rw [if_neg hv]; simp only [hv, iff_false]
      rw [← Nat.not_even_iff_odd, not_not]
      split_ifs
      · exact ⟨1, rfl⟩
      · exact ⟨0, rfl⟩

/-- If `Odd (incDeg (pieceEdgeUnion L) v)` for pairwise edge-disjoint `L`, some path in `L` ends at `v`. -/
lemma exists_path_end_of_odd_incDeg {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (L : List (Piece G)) (hL : PiecePairwiseDisj L) (v : V)
    (hodd : Odd (incDeg (pieceEdgeUnion L) v)) :
    ∃ P : PathPiece G, Piece.path P ∈ L ∧ (v = P.fst ∨ v = P.snd) := by
  rw [incDeg_pieceList_eq_sum L hL v] at hodd
  induction L with
  | nil => simp at hodd
  | cons a tl ih =>
    rw [PiecePairwiseDisj, List.pairwise_cons] at hL
    rw [List.map_cons, List.sum_cons] at hodd
    by_cases ha : Odd (incDeg a.edgeSet v)
    · obtain ⟨P, rfl, hPv⟩ := (odd_incDeg_piece_iff a v).mp ha
      exact ⟨P, List.mem_cons_self, hPv⟩
    · have ha_ev : Even (incDeg a.edgeSet v) := by rwa [← Nat.not_odd_iff_even]
      have htl_odd : Odd (tl.map (fun b => incDeg b.edgeSet v)).sum := by
        rcases ha_ev with ⟨k, hk⟩; rcases hodd with ⟨m, hm⟩
        exact ⟨m - k, by omega⟩
      obtain ⟨P, hP_tl, hPv⟩ := ih hL.2 htl_odd
      exact ⟨P, List.mem_cons_of_mem _ hP_tl, hPv⟩

/-- **Spare-Slot Cycle Killer:** In `IsMinCycleDecomp G B D` with `0 < cycleCount D`,
NO valid piece decomposition `D'` of `G` can simultaneously satisfy `D'.length < B`
and `cycleCount D' ≤ cycleCount D`! -/
lemma min_cycle_no_strictly_shorter_same_cycles {V : Type*} {G : SimpleGraph V} {B : ℕ}
    {D : List (Piece G)} (hmin : IsMinCycleDecomp G B D) (hpos : 0 < cycleCount D)
    {D' : List (Piece G)} (hD' : IsPieceDecomp G D')
    (hlen' : D'.length < B) (hcyc' : cycleCount D' ≤ cycleCount D) : False := by
  by_cases hpos' : 0 < cycleCount D'
  · obtain ⟨k, C, hDk⟩ := (cycleCount_pos_iff D').mp hpos'
    obtain ⟨Q₁, Q₂, h12, hcov⟩ := split_cycle_into_two_paths C
    obtain ⟨D'', hD'', hlen'', hcyc''⟩ :=
      replace_one_with_two hD' k (Piece.path Q₁) (Piece.path Q₂) h12 (by rw [hDk]; exact hcov)
    rw [hDk] at hcyc''
    simp only [cycleCount_cons_path, cycleCount_cons_cycle, cycleCount_nil] at hcyc''
    have hle := hmin.min_cycles D'' hD'' (by omega)
    omega
  · have hle := hmin.min_cycles D' hD' (le_of_lt hlen')
    omega

lemma insideEdges_union_disj {V : Type*} [Fintype V] (S : Finset V) {E₁ E₂ : Set (Sym2 V)}
    (hdisj : Disjoint E₁ E₂) :
    (insideEdges S (E₁ ∪ E₂)).card = (insideEdges S E₁).card + (insideEdges S E₂).card := by
  simp only [insideEdges]
  rw [← Finset.card_union_of_disjoint]
  · congr 1; ext e; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      Set.mem_union]; tauto
  · rw [Finset.disjoint_left]; intro e h1 h2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    exact Set.disjoint_left.mp hdisj h1.1 h2.1

lemma crossEdges_union_disj {V : Type*} [Fintype V] (S : Finset V) {E₁ E₂ : Set (Sym2 V)}
    (hdisj : Disjoint E₁ E₂) :
    (crossEdges S (E₁ ∪ E₂)).card = (crossEdges S E₁).card + (crossEdges S E₂).card := by
  simp only [crossEdges]
  rw [← Finset.card_union_of_disjoint]
  · congr 1; ext e
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_union,
      or_and_right]
  · rw [Finset.disjoint_left]; intro e h1 h2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    exact Set.disjoint_left.mp hdisj h1.1 h2.1

lemma insideEdges_pieceList_eq_sum {V : Type*} [Fintype V] {G : SimpleGraph V}
    (S : Finset V) (L : List (Piece G)) (hL : PiecePairwiseDisj L) :
    (insideEdges S (pieceEdgeUnion L)).card =
      (L.map (fun a => (insideEdges S a.edgeSet).card)).sum := by
  induction L with
  | nil =>
    simp only [pieceEdgeUnion, insideEdges, List.not_mem_nil, Set.iUnion_of_empty, Set.iUnion_empty,
      Set.mem_empty_iff_false, false_and, Finset.filter_false, Finset.card_empty,
      List.map_nil, List.sum_nil]
  | cons a tl ih =>
    rw [PiecePairwiseDisj, List.pairwise_cons] at hL
    have hdisj : Disjoint a.edgeSet (pieceEdgeUnion tl) := by
      rw [Set.disjoint_left]; intro e he1 he2
      rcases Set.mem_iUnion₂.mp he2 with ⟨b, hb, heb⟩
      exact Set.disjoint_left.mp (hL.1 b hb) he1 heb
    have hunion : pieceEdgeUnion (a :: tl) = a.edgeSet ∪ pieceEdgeUnion tl := by
      ext e; simp [pieceEdgeUnion]
    rw [hunion, insideEdges_union_disj S hdisj, ih hL.2, List.map_cons, List.sum_cons]

lemma crossEdges_pieceList_eq_sum {V : Type*} [Fintype V] {G : SimpleGraph V}
    (S : Finset V) (L : List (Piece G)) (hL : PiecePairwiseDisj L) :
    (crossEdges S (pieceEdgeUnion L)).card =
      (L.map (fun a => (crossEdges S a.edgeSet).card)).sum := by
  induction L with
  | nil =>
    simp only [pieceEdgeUnion, crossEdges, List.not_mem_nil, Set.iUnion_of_empty, Set.iUnion_empty,
      Set.mem_empty_iff_false, false_and, Finset.filter_false, Finset.card_empty,
      List.map_nil, List.sum_nil]
  | cons a tl ih =>
    rw [PiecePairwiseDisj, List.pairwise_cons] at hL
    have hdisj : Disjoint a.edgeSet (pieceEdgeUnion tl) := by
      rw [Set.disjoint_left]; intro e he1 he2
      rcases Set.mem_iUnion₂.mp he2 with ⟨b, hb, heb⟩
      exact Set.disjoint_left.mp (hL.1 b hb) he1 heb
    have hunion : pieceEdgeUnion (a :: tl) = a.edgeSet ∪ pieceEdgeUnion tl := by
      ext e; simp [pieceEdgeUnion]
    rw [hunion, crossEdges_union_disj S hdisj, ih hL.2, List.map_cons, List.sum_cons]

/-- Tail-cut lemma for `IsContigSubpath P S`: if `y₂ ∈ P.walk.support` lies outside `S` and is not an
endpoint of `P`, we can split off a `T`-internal tail `R : G.Walk z y₂` (with `z ∈ {P.fst, P.snd}`,
`z ∉ S`, `z ≠ y₂`, `∀ w ∈ R.support, w ∉ S`) leaving a nonempty simple path `P'`! -/
lemma contigSubpath_cut_tail_in_T {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {P : PathPiece G} {S : Finset V} (hc : IsContigSubpath P S)
    {y₂ : V} (hy₂_mem : y₂ ∈ P.walk.support) (hy₂_notS : y₂ ∉ S)
    (hy₂_fst : y₂ ≠ P.fst) (hy₂_snd : y₂ ≠ P.snd) :
    ∃ (z : V) (P' : PathPiece G) (R : G.Walk z y₂),
      (z = P.fst ∨ z = P.snd) ∧ z ∉ S ∧ z ≠ y₂ ∧
      R.IsPath ∧ (∀ w ∈ R.support, w ∉ S) ∧
      Disjoint P'.walk.toSubgraph.edgeSet R.toSubgraph.edgeSet ∧
      P'.walk.toSubgraph.edgeSet ∪ R.toSubgraph.edgeSet = P.walk.toSubgraph.edgeSet := by
  rcases hc with ⟨a, b, haS, hbS, pL, pM, pR, hPeq, hpM_S, hpL_out, hpR_out⟩
  have hmem_or : y₂ ∈ pL.support ∨ y₂ ∈ pR.support := by
    rw [hPeq, Walk.support_append, List.mem_append, Walk.support_append, List.mem_append] at hy₂_mem
    rcases hy₂_mem with (h1 | h2) | h3
    · exact Or.inl h1
    · exfalso; exact hy₂_notS ((hpM_S y₂).mp (List.mem_of_mem_tail h2))
    · exact Or.inr (List.mem_of_mem_tail h3)
  have hpLM_path : (pL.append pM).IsPath := by
    have hnd := P.isPath.support_nodup
    rw [hPeq, Walk.support_append, List.nodup_append] at hnd
    exact Walk.IsPath.mk' hnd.1
  have hpL_path : pL.IsPath := by
    have hnd := hpLM_path.support_nodup
    rw [Walk.support_append, List.nodup_append] at hnd
    exact Walk.IsPath.mk' hnd.1
  have hpR_path : pR.IsPath := by
    have hnd := P.isPath.support_nodup
    rw [hPeq, Walk.support_append] at hnd
    have hnd2 := (List.nodup_append.mp hnd).2.1
    refine Walk.IsPath.mk' ?_
    rw [← Walk.cons_tail_support]
    refine List.nodup_cons.mpr ⟨?_, hnd2⟩
    intro hm
    exact (List.nodup_append.mp hnd).2.2 b (Walk.end_mem_support (pL.append pM)) b hm rfl
  rcases hmem_or with hyL | hyR
  · -- `y₂ ∈ pL.support`: cut `P.walk` at `y₂` via `R = P.walk.takeUntil y₂`, `P' = P.walk.dropUntil y₂`!
    let R : G.Walk P.fst y₂ := pL.takeUntil y₂ hyL
    let pL₂ : G.Walk y₂ a := pL.dropUntil y₂ hyL
    have hpL_split : R.append pL₂ = pL := Walk.take_spec pL hyL
    have hR_path : R.IsPath := hpL_path.takeUntil hyL
    have ha_not_R : a ∉ R.support := by
      intro hm
      have hnd := hpL_path.support_nodup
      rw [← hpL_split, Walk.support_append, List.nodup_append] at hnd
      have ha_tail : a ∈ pL₂.support.tail := by
        have hya : y₂ ≠ a := fun h => hy₂_notS (h ▸ haS)
        have ha_m : a ∈ pL₂.support := Walk.end_mem_support pL₂
        rw [← Walk.cons_tail_support] at ha_m
        exact (List.mem_cons.mp ha_m).resolve_left hya.symm
      exact hnd.2.2 a hm a ha_tail rfl
    have hR_notS : ∀ w ∈ R.support, w ∉ S := fun w hw => by
      have hwL : w ∈ pL.support := by
        rw [← hpL_split, Walk.support_append, List.mem_append]; exact Or.inl hw
      exact hpL_out w hwL (fun h => ha_not_R (h ▸ hw))
    let w' : G.Walk y₂ P.snd := (pL₂.append pM).append pR
    have hP_split : R.append w' = P.walk := by
      rw [hPeq, ← hpL_split]; simp [w', Walk.append_assoc]
    have hw'_path : w'.IsPath := by
      have hnd := P.isPath.support_nodup
      rw [← hP_split, Walk.support_append] at hnd
      have hnd2 := (List.nodup_append.mp hnd).2.1
      refine Walk.IsPath.mk' ?_
      rw [← Walk.cons_tail_support]
      refine List.nodup_cons.mpr ⟨?_, hnd2⟩
      intro hm
      exact (List.nodup_append.mp hnd).2.2 y₂ (Walk.end_mem_support R) y₂ hm rfl
    let P' : PathPiece G := ⟨y₂, P.snd, w', hw'_path, hy₂_snd⟩
    have hdisj : Disjoint P'.walk.toSubgraph.edgeSet R.toSubgraph.edgeSet := by
      rw [Set.disjoint_left]; intro e h1 h2
      have hnd_e := P.isPath.isTrail.edges_nodup
      rw [← hP_split, Walk.edges_append, List.nodup_append] at hnd_e
      exact hnd_e.2.2 e ((Walk.mem_edges_toSubgraph _).mp h2) e ((Walk.mem_edges_toSubgraph _).mp h1) rfl
    have hcov : P'.walk.toSubgraph.edgeSet ∪ R.toSubgraph.edgeSet = P.walk.toSubgraph.edgeSet := by
      rw [← hP_split]; ext e
      simp only [P', Walk.mem_edges_toSubgraph, Walk.edges_append, List.mem_append, Set.mem_union, or_comm]
    exact ⟨P.fst, P', R, Or.inl rfl, hR_notS P.fst (Walk.start_mem_support R), hy₂_fst.symm,
      hR_path, hR_notS, hdisj, hcov⟩
  · -- `y₂ ∈ pR.support`: cut `pR` at `y₂` via `pR₁ = pR.takeUntil y₂`, `R = (pR.dropUntil y₂).reverse`!
    let pR₁ : G.Walk b y₂ := pR.takeUntil y₂ hyR
    let pR₂ : G.Walk y₂ P.snd := pR.dropUntil y₂ hyR
    have hpR_split : pR₁.append pR₂ = pR := Walk.take_spec pR hyR
    let R : G.Walk P.snd y₂ := pR₂.reverse
    have hR_path : R.IsPath := (hpR_path.dropUntil hyR).reverse
    have hb_not_R : b ∉ R.support := by
      intro hm
      rw [Walk.support_reverse, List.mem_reverse] at hm
      have hnd := hpR_path.support_nodup
      rw [← hpR_split, Walk.support_append, List.nodup_append] at hnd
      have hyb : y₂ ≠ b := fun h => hy₂_notS (h ▸ hbS)
      have hb_tail : b ∈ pR₂.support.tail := by
        rw [← Walk.cons_tail_support] at hm
        exact (List.mem_cons.mp hm).resolve_left hyb.symm
      exact hnd.2.2 b (Walk.start_mem_support pR₁) b hb_tail rfl
    have hR_notS : ∀ w ∈ R.support, w ∉ S := fun w hw => by
      have hw2 : w ∈ pR₂.support := by rwa [Walk.support_reverse, List.mem_reverse] at hw
      have hwR : w ∈ pR.support := by
        rw [← hpR_split, Walk.support_append, List.mem_append]
        by_cases hwy : w = y₂
        · left; exact hwy ▸ Walk.end_mem_support pR₁
        · right; rw [← Walk.cons_tail_support] at hw2
          exact (List.mem_cons.mp hw2).resolve_left hwy
      exact hpR_out w hwR (fun h => hb_not_R (h ▸ hw))
    let w' : G.Walk P.fst y₂ := (pL.append pM).append pR₁
    have hP_split : w'.append pR₂ = P.walk := by
      rw [hPeq, ← hpR_split]; simp [w', Walk.append_assoc]
    have hw'_path : w'.IsPath := by
      have hnd := P.isPath.support_nodup
      rw [← hP_split, Walk.support_append, List.nodup_append] at hnd
      exact Walk.IsPath.mk' hnd.1
    let P' : PathPiece G := ⟨P.fst, y₂, w', hw'_path, hy₂_fst.symm⟩
    have hR_edge : R.toSubgraph.edgeSet = pR₂.toSubgraph.edgeSet := by
      ext e; simp only [R, Walk.mem_edges_toSubgraph, Walk.edges_reverse, List.mem_reverse]
    have hdisj : Disjoint P'.walk.toSubgraph.edgeSet R.toSubgraph.edgeSet := by
      rw [hR_edge, Set.disjoint_left]; intro e h1 h2
      have hnd_e := P.isPath.isTrail.edges_nodup
      rw [← hP_split, Walk.edges_append, List.nodup_append] at hnd_e
      exact hnd_e.2.2 e ((Walk.mem_edges_toSubgraph _).mp h1) e ((Walk.mem_edges_toSubgraph _).mp h2) rfl
    have hcov : P'.walk.toSubgraph.edgeSet ∪ R.toSubgraph.edgeSet = P.walk.toSubgraph.edgeSet := by
      rw [hR_edge, ← hP_split]; ext e
      simp only [P', Walk.mem_edges_toSubgraph, Walk.edges_append, List.mem_append, Set.mem_union]
    exact ⟨P.snd, P', R, Or.inr rfl, hR_notS P.snd (Walk.start_mem_support R), hy₂_snd.symm,
      hR_path, hR_notS, hdisj, hcov⟩

/-- Helper: a non-forest simple graph on `≤ 3` even vertices has exactly 3 even vertices forming a `K₃`! -/
lemma non_evenForest_card_le_three {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj]
    (hle : (C1OrderedEvenMatching.evenVerts H).card ≤ 3)
    (hnf : ¬C1LocalPivot.IsEvenForest H) :
    ∃ y₁ y₂ y₃ : W, y₁ ≠ y₂ ∧ y₁ ≠ y₃ ∧ y₂ ≠ y₃ ∧
      C1OrderedEvenMatching.evenVerts H = {y₁, y₂, y₃} ∧
      H.Adj y₁ y₂ ∧ H.Adj y₂ y₃ ∧ H.Adj y₁ y₃ := by
  simp only [C1LocalPivot.IsEvenForest, SimpleGraph.IsAcyclic, not_forall, not_not] at hnf
  rcases hnf with ⟨y₁, c, hc⟩
  have hlen : 3 ≤ c.length := hc.three_le_length
  cases hc_eq : c with
  | nil => rw [hc_eq] at hlen; simp at hlen
  | @cons _ y₂ _ h12 w1 =>
    cases hw1 : w1 with
    | nil => rw [hc_eq, hw1] at hlen; simp at hlen
    | @cons _ y₃ _ h23 w2 =>
      cases hw2 : w2 with
      | nil => rw [hc_eq, hw1, hw2] at hlen; simp at hlen
      | @cons _ y₄ _ h34 w3 =>
        have hnd := (hc_eq ▸ hc).support_nodup
        rw [hw1, hw2, Walk.support_cons, List.tail_cons, Walk.support_cons, Walk.support_cons,
          List.nodup_cons, List.nodup_cons] at hnd
        have hy1_ev : y₁ ∈ C1OrderedEvenMatching.evenVerts H :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, h12.2.1⟩
        have hy2_ev : y₂ ∈ C1OrderedEvenMatching.evenVerts H :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, h12.2.2⟩
        have hy3_ev : y₃ ∈ C1OrderedEvenMatching.evenVerts H :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, h23.2.2⟩
        have hne12 : y₁ ≠ y₂ := h12.1.ne
        have hne23 : y₂ ≠ y₃ := h23.1.ne
        have hne13 : y₁ ≠ y₃ := by
          intro hEq; subst hEq
          exact hnd.2.1 (Walk.end_mem_support w3)
        have hsub : ({y₁, y₂, y₃} : Finset W) ⊆ C1OrderedEvenMatching.evenVerts H := by
          intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
          rcases hw with rfl | rfl | rfl <;> assumption
        have hcard3 : ({y₁, y₂, y₃} : Finset W).card = 3 := by
          simp [Finset.card_insert_of_notMem, hne12, hne13, hne23]
        have hEq_ev : C1OrderedEvenMatching.evenVerts H = {y₁, y₂, y₃} :=
          (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
        have hy4_eq : y₄ = y₁ := by
          have hy4_ev : y₄ ∈ C1OrderedEvenMatching.evenVerts H :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, h34.2.2⟩
          rw [hEq_ev] at hy4_ev
          simp only [Finset.mem_insert, Finset.mem_singleton] at hy4_ev
          rcases hy4_ev with h41 | h42 | h43
          · exact h41
          · exfalso; exact hnd.1 (List.mem_cons_of_mem _ (h42 ▸ Walk.start_mem_support w3))
          · exact (h34.1.ne h43.symm).elim
        rw [hy4_eq] at h34
        exact ⟨y₁, y₂, y₃, hne12, hne13, hne23, hEq_ev, h12.1, h23.1, h34.1.symm⟩

/-- Helper: `cycleCount` of an append equals the sum of `cycleCount`s. -/
lemma cycleCount_append {V : Type*} {G : SimpleGraph V} (L₁ L₂ : List (Piece G)) :
    cycleCount (L₁ ++ L₂) = cycleCount L₁ + cycleCount L₂ := by
  induction L₁ with
  | nil => simp [cycleCount_nil]
  | cons a tl ih =>
    rw [List.cons_append, cycleCount_cons, cycleCount_cons, ih]; omega

/-- Helper: `cycleCount` of a list of paths (`L.map Piece.path`) is 0. -/
lemma cycleCount_map_path {V : Type*} {G : SimpleGraph V} (L : List (PathPiece G)) :
    cycleCount (L.map Piece.path) = 0 := by
  induction L with
  | nil => simp [cycleCount_nil]
  | cons P tl ih => rw [List.map_cons, cycleCount_cons_path, ih]

/-- Helper: `PiecePairwiseDisj (L₁ ++ L₂)` from pairwise disjointness of `L₁`, `L₂`, and disjoint unions. -/
lemma piecePairwiseDisj_append {V : Type*} {G : SimpleGraph V} {L₁ L₂ : List (Piece G)}
    (h1 : PiecePairwiseDisj L₁) (h2 : PiecePairwiseDisj L₂)
    (h12 : Disjoint (pieceEdgeUnion L₁) (pieceEdgeUnion L₂)) :
    PiecePairwiseDisj (L₁ ++ L₂) := by
  rw [PiecePairwiseDisj, List.pairwise_append]
  refine ⟨h1, h2, fun a ha b hb => ?_⟩
  rw [Set.disjoint_left]; intro e hea heb
  exact Set.disjoint_left.mp h12 (Set.mem_iUnion₂.mpr ⟨a, ha, hea⟩) (Set.mem_iUnion₂.mpr ⟨b, hb, heb⟩)

lemma pieceEdgeUnion_append {V : Type*} {G : SimpleGraph V} (L₁ L₂ : List (Piece G)) :
    pieceEdgeUnion (L₁ ++ L₂) = pieceEdgeUnion L₁ ∪ pieceEdgeUnion L₂ := by
  ext e; simp [pieceEdgeUnion, or_and_right, exists_or]

lemma piecePairwiseDisj_map_path {V : Type*} {G : SimpleGraph V} {L : List (PathPiece G)}
    (hL : PairwiseEdgeDisj L) : PiecePairwiseDisj (L.map Piece.path) := by
  rw [PiecePairwiseDisj, List.pairwise_map]; exact hL

lemma pieceEdgeUnion_map_path {V : Type*} {G : SimpleGraph V} (L : List (PathPiece G)) :
    pieceEdgeUnion (L.map Piece.path) = edgeUnion L := by
  ext e; simp [pieceEdgeUnion, edgeUnion, Piece.edgeSet, Piece.toSubgraph]

/-- Helper: `PiecePairwiseDisj` and `pieceEdgeUnion` are preserved under `List.filter` partition. -/
lemma pieceList_partition {V : Type*} {G : SimpleGraph V} (L : List (Piece G))
    (hL : PiecePairwiseDisj L) (p : Piece G → Bool) :
    PiecePairwiseDisj (L.filter p) ∧
    PiecePairwiseDisj (L.filter (fun x => !p x)) ∧
    Disjoint (pieceEdgeUnion (L.filter p)) (pieceEdgeUnion (L.filter (fun x => !p x))) ∧
    pieceEdgeUnion (L.filter p) ∪ pieceEdgeUnion (L.filter (fun x => !p x)) = pieceEdgeUnion L ∧
    (L.filter p).length + (L.filter (fun x => !p x)).length = L.length ∧
    cycleCount (L.filter p) + cycleCount (L.filter (fun x => !p x)) = cycleCount L := by
  induction L with
  | nil =>
    simp [PiecePairwiseDisj, pieceEdgeUnion, cycleCount_nil]
  | cons a tl ih =>
    rw [PiecePairwiseDisj, List.pairwise_cons] at hL
    obtain ⟨hp_d, hnp_d, hdisj_tl, hun_tl, hlen_tl, hcyc_tl⟩ := ih hL.2
    have ha_disj_tl : Disjoint a.edgeSet (pieceEdgeUnion tl) := by
      rw [Set.disjoint_left]; intro e h1 h2
      rcases Set.mem_iUnion₂.mp h2 with ⟨b, hb, heb⟩
      exact Set.disjoint_left.mp (hL.1 b hb) h1 heb
    have hsub_p : pieceEdgeUnion (tl.filter p) ⊆ pieceEdgeUnion tl := fun e he => by
      rcases Set.mem_iUnion₂.mp he with ⟨b, hb, heb⟩
      exact Set.mem_iUnion₂.mpr ⟨b, (List.mem_filter.mp hb).1, heb⟩
    have hsub_np : pieceEdgeUnion (tl.filter (fun x => !p x)) ⊆ pieceEdgeUnion tl := fun e he => by
      rcases Set.mem_iUnion₂.mp he with ⟨b, hb, heb⟩
      exact Set.mem_iUnion₂.mpr ⟨b, (List.mem_filter.mp hb).1, heb⟩
    cases hpa : p a
    · simp only [List.filter_cons, hpa, Bool.not_false, Bool.false_eq_true, ↓reduceIte,
        List.length_cons, cycleCount_cons]
      refine ⟨hp_d, List.pairwise_cons.mpr ⟨fun b hb => hL.1 b (List.mem_filter.mp hb).1, hnp_d⟩, ?_, ?_, by omega, by omega⟩
      · have : pieceEdgeUnion (a :: tl.filter (fun x => !p x)) = a.edgeSet ∪ pieceEdgeUnion (tl.filter (fun x => !p x)) := by
          ext e; simp [pieceEdgeUnion]
        rw [this, Set.disjoint_union_right]
        exact ⟨Disjoint.mono_left hsub_p ha_disj_tl.symm, hdisj_tl⟩
      · ext e; simp only [pieceEdgeUnion, List.mem_cons, Set.mem_union, Set.mem_iUnion, exists_prop]
        constructor
        · rintro (⟨b, hb, heb⟩ | ⟨b, rfl | hb, heb⟩)
          · exact ⟨b, Or.inr (List.mem_filter.mp hb).1, heb⟩
          · exact ⟨b, Or.inl rfl, heb⟩
          · exact ⟨b, Or.inr (List.mem_filter.mp hb).1, heb⟩
        · rintro ⟨b, rfl | hb, heb⟩
          · exact Or.inr ⟨b, Or.inl rfl, heb⟩
          · have hmem : e ∈ pieceEdgeUnion tl := Set.mem_iUnion₂.mpr ⟨b, hb, heb⟩
            rw [← hun_tl] at hmem
            rcases hmem with h1 | h2
            · rcases Set.mem_iUnion₂.mp h1 with ⟨c, hc, hec⟩; exact Or.inl ⟨c, hc, hec⟩
            · rcases Set.mem_iUnion₂.mp h2 with ⟨c, hc, hec⟩; exact Or.inr ⟨c, Or.inr hc, hec⟩
    · simp only [List.filter_cons, hpa, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        List.length_cons, cycleCount_cons]
      refine ⟨List.pairwise_cons.mpr ⟨fun b hb => hL.1 b (List.mem_filter.mp hb).1, hp_d⟩, hnp_d, ?_, ?_, by omega, by omega⟩
      · have : pieceEdgeUnion (a :: tl.filter p) = a.edgeSet ∪ pieceEdgeUnion (tl.filter p) := by
          ext e; simp [pieceEdgeUnion]
        rw [this, Set.disjoint_union_left]
        exact ⟨Disjoint.mono_right hsub_np ha_disj_tl, hdisj_tl⟩
      · ext e; simp only [pieceEdgeUnion, List.mem_cons, Set.mem_union, Set.mem_iUnion, exists_prop]
        constructor
        · rintro (⟨b, rfl | hb, heb⟩ | ⟨b, hb, heb⟩)
          · exact ⟨b, Or.inl rfl, heb⟩
          · exact ⟨b, Or.inr (List.mem_filter.mp hb).1, heb⟩
          · exact ⟨b, Or.inr (List.mem_filter.mp hb).1, heb⟩
        · rintro ⟨b, rfl | hb, heb⟩
          · exact Or.inl ⟨b, Or.inl rfl, heb⟩
          · have hmem : e ∈ pieceEdgeUnion tl := Set.mem_iUnion₂.mpr ⟨b, hb, heb⟩
            rw [← hun_tl] at hmem
            rcases hmem with h1 | h2
            · rcases Set.mem_iUnion₂.mp h1 with ⟨c, hc, hec⟩; exact Or.inl ⟨c, Or.inr hc, hec⟩
            · rcases Set.mem_iUnion₂.mp h2 with ⟨c, hc, hec⟩; exact Or.inr ⟨c, hc, hec⟩

/-- Helper: every `Piece G` contains at least one edge whose two endpoints lie in `pieceSupport a` and are distinct. -/
lemma piece_exists_edge_in_support {V : Type*} {G : SimpleGraph V} (a : Piece G) :
    ∃ u v : V, u ≠ v ∧ u ∈ pieceSupport a ∧ v ∈ pieceSupport a ∧ s(u, v) ∈ a.edgeSet := by
  cases a with
  | path P =>
    rcases P with ⟨x, y, w, hw, hne⟩
    cases w with
    | nil => exact absurd rfl hne
    | @cons _ b _ hab p' =>
      refine ⟨x, b, hab.ne, ?_, ?_, ?_⟩
      · simp [pieceSupport]
      · simp [pieceSupport]
      · change s(x, b) ∈ (Walk.cons hab p').toSubgraph.edgeSet
        rw [Walk.mem_edges_toSubgraph, Walk.edges_cons]; exact List.mem_cons_self
  | cycle C =>
    rcases C with ⟨x, w, hc⟩
    cases w with
    | nil => exact absurd hc Walk.not_isCycle_nil
    | @cons _ b _ hab p' =>
      refine ⟨x, b, hab.ne, ?_, ?_, ?_⟩
      · simp [pieceSupport]
      · simp [pieceSupport]
      · change s(x, b) ∈ (Walk.cons hab p').toSubgraph.edgeSet
        rw [Walk.mem_edges_toSubgraph, Walk.edges_cons]; exact List.mem_cons_self

/-- Helper: if `e ∈ a.edgeSet` and `v ∈ e`, then `v ∈ pieceSupport a`. -/
lemma mem_support_of_mem_piece_edge {V : Type*} {G : SimpleGraph V} {a : Piece G} {e : Sym2 V}
    {v : V} (he : e ∈ a.edgeSet) (hv : v ∈ e) : v ∈ pieceSupport a := by
  cases a with
  | path P => exact Walk.mem_support_of_mem_edges ((Walk.mem_edges_toSubgraph _).mp he) hv
  | cycle C => exact Walk.mem_support_of_mem_edges ((Walk.mem_edges_toSubgraph _).mp he) hv

/-- Helper: for any `P` with `IsContigSubpath P S`, the number of endpoints of `P` OUTSIDE `S`
is at most `(crossEdges S P.edgeSet).card`! -/
lemma contigSubpath_out_ends_le_cross {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {P : PathPiece G} {S : Finset V} (hc : IsContigSubpath P S) :
    (if P.fst ∉ S then 1 else 0) + (if P.snd ∉ S then 1 else 0) ≤
      (crossEdges S P.walk.toSubgraph.edgeSet).card := by
  rcases hc with ⟨a, b, haS, hbS, pL, pM, pR, hPeq, _, hpL_out, hpR_out⟩
  have hL_cross : P.fst ∉ S → ∃ e ∈ crossEdges S pL.toSubgraph.edgeSet, True := by
    intro hnot
    cases hrev : pL.reverse with
    | nil => exfalso; exact hnot (by simpa using haS)
    | @cons _ y _ h_ay qrev =>
      have hy_notS : y ∉ S := by
        have hy_pL : y ∈ pL.support := by
          rw [← List.mem_reverse, ← Walk.support_reverse, hrev]; simp
        exact hpL_out y hy_pL h_ay.ne.symm
      refine ⟨s(a, y), ?_, trivial⟩
      simp only [crossEdges, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨?_, ⟨a, by simp, haS⟩, ⟨y, by simp, hy_notS⟩⟩
      rw [Walk.mem_edges_toSubgraph, ← List.mem_reverse, ← Walk.edges_reverse, hrev, Walk.edges_cons]
      exact List.mem_cons_self
  have hR_cross : P.snd ∉ S → ∃ e ∈ crossEdges S pR.toSubgraph.edgeSet, True := by
    intro hnot
    cases pR with
    | nil => exfalso; exact hnot (by simpa using hbS)
    | @cons _ y _ h_by q =>
      have hy_notS : y ∉ S := hpR_out y (by simp) h_by.ne.symm
      refine ⟨s(b, y), ?_, trivial⟩
      simp only [crossEdges, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨?_, ⟨b, by simp, hbS⟩, ⟨y, by simp, hy_notS⟩⟩
      rw [Walk.mem_edges_toSubgraph, Walk.edges_cons]
      exact List.mem_cons_self
  have hLR_disj : Disjoint pL.toSubgraph.edgeSet pR.toSubgraph.edgeSet := by
    rw [Set.disjoint_left]; intro e h1 h2
    have hnd := P.isPath.isTrail.edges_nodup
    rw [hPeq, Walk.edges_append, List.nodup_append, Walk.edges_append, List.nodup_append] at hnd
    exact hnd.2.2 e (List.mem_append_left _ ((Walk.mem_edges_toSubgraph _).mp h1)) e
      ((Walk.mem_edges_toSubgraph _).mp h2) rfl
  have hL_sub : crossEdges S pL.toSubgraph.edgeSet ⊆ crossEdges S P.walk.toSubgraph.edgeSet := by
    intro e he
    simp only [crossEdges, Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
    refine ⟨?_, he.2⟩
    rw [hPeq, Walk.mem_edges_toSubgraph, Walk.edges_append, Walk.edges_append]
    exact List.mem_append_left _ (List.mem_append_left _ ((Walk.mem_edges_toSubgraph _).mp he.1))
  have hR_sub : crossEdges S pR.toSubgraph.edgeSet ⊆ crossEdges S P.walk.toSubgraph.edgeSet := by
    intro e he
    simp only [crossEdges, Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
    refine ⟨?_, he.2⟩
    rw [hPeq, Walk.mem_edges_toSubgraph, Walk.edges_append]
    exact List.mem_append_right _ ((Walk.mem_edges_toSubgraph _).mp he.1)
  have hdisj_c : Disjoint (crossEdges S pL.toSubgraph.edgeSet) (crossEdges S pR.toSubgraph.edgeSet) := by
    rw [Finset.disjoint_left]; intro e h1 h2
    simp only [crossEdges, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    exact Set.disjoint_left.mp hLR_disj h1.1 h2.1
  have hcard : (crossEdges S pL.toSubgraph.edgeSet).card + (crossEdges S pR.toSubgraph.edgeSet).card ≤
      (crossEdges S P.walk.toSubgraph.edgeSet).card := by
    rw [← Finset.card_union_of_disjoint hdisj_c]
    exact Finset.card_le_card (Finset.union_subset hL_sub hR_sub)
  have h1 : (if P.fst ∉ S then 1 else 0) ≤ (crossEdges S pL.toSubgraph.edgeSet).card := by
    by_cases h : P.fst ∉ S
    · rw [if_pos h]; obtain ⟨e, he, _⟩ := hL_cross h; exact Finset.card_pos.mpr ⟨e, he⟩
    · rw [if_neg h]; exact Nat.zero_le _
  have h2 : (if P.snd ∉ S then 1 else 0) ≤ (crossEdges S pR.toSubgraph.edgeSet).card := by
    by_cases h : P.snd ∉ S
    · rw [if_pos h]; obtain ⟨e, he, _⟩ := hR_cross h; exact Finset.card_pos.mpr ⟨e, he⟩
    · rw [if_neg h]; exact Nat.zero_le _
  omega

/-- Helper: lift a `List (PathPiece H)` on a subtype graph `H : SimpleGraph {v : V // P v}`
(with `∀ u v, H.Adj u v → G.Adj u.1 v.1`) into `List (PathPiece G)`. -/
private noncomputable def liftPathsFromSub {V : Type*} {G : SimpleGraph V} {P : V → Prop}
    {H : SimpleGraph {v : V // P v}} (hle : ∀ u v, H.Adj u v → G.Adj u.1 v.1)
    (L : List (PathPiece H)) : List (PathPiece G) :=
  L.map (PathPiece.map ⟨Subtype.val, fun h => hle _ _ h⟩ Subtype.val_injective)

private lemma liftPathsFromSub_props {V : Type*} {G : SimpleGraph V} {P : V → Prop}
    {H : SimpleGraph {v : V // P v}} (hle : ∀ u v, H.Adj u v → G.Adj u.1 v.1)
    (L : List (PathPiece H)) (hL : IsPathListDecomp H L) :
    (liftPathsFromSub hle L).length = L.length ∧
    PairwiseEdgeDisj (liftPathsFromSub hle L) ∧
    edgeUnion (liftPathsFromSub hle L) =
      { e : Sym2 V | ∃ u v : {x : V // P x}, H.Adj u v ∧ e = s(u.1, v.1) } := by
  let f : H →g G := ⟨Subtype.val, fun h => hle _ _ h⟩
  refine ⟨List.length_map _, hL.1.map f Subtype.val_injective, ?_⟩
  rw [liftPathsFromSub, edgeUnion_map f Subtype.val_injective, hL.2]
  ext e
  simp only [Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨e', he', rfl⟩
    induction e' using Sym2.ind with
    | _ u v => exact ⟨u, v, he', rfl⟩
  · rintro ⟨u, v, huv, rfl⟩
    exact ⟨s(u, v), huv, rfl⟩

/-- Helper: endpoint count of a piece list `L` at vertex `v` (counting only path pieces!). -/
def pieceEndCount {V : Type*} [DecidableEq V] {G : SimpleGraph V} (L : List (Piece G)) (v : V) : ℕ :=
  (L.map (fun a => match a with
    | Piece.path P => (if v = P.fst then 1 else 0) + (if v = P.snd then 1 else 0)
    | Piece.cycle _ => 0)).sum

lemma pieceEndCount_pos_of_mem {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (L : List (Piece G)) (v : V) {P : PathPiece G}
    (hP_mem : Piece.path P ∈ L) (hPv : v = P.fst ∨ v = P.snd) : 1 ≤ pieceEndCount L v := by
  induction L with
  | nil => simp at hP_mem
  | cons a tl ih =>
    simp only [pieceEndCount, List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp hP_mem with rfl | htl
    · rcases hPv with rfl | rfl <;> simp <;> omega
    · have := ih htl; simp only [pieceEndCount] at this; omega

lemma pieceEndCount_pos_of_odd_incDeg {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (L : List (Piece G)) (hL : PiecePairwiseDisj L) (v : V)
    (hodd : Odd (incDeg (pieceEdgeUnion L) v)) : 1 ≤ pieceEndCount L v := by
  obtain ⟨P, hP_mem, hPv⟩ := exists_path_end_of_odd_incDeg L hL v hodd
  exact pieceEndCount_pos_of_mem L v hP_mem hPv

lemma sum_pieceEndCount_eq {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (L : List (Piece G)) (U : Finset V) :
    ∑ v ∈ U, pieceEndCount L v =
      (L.map (fun a => match a with
        | Piece.path P => (if P.fst ∈ U then 1 else 0) + (if P.snd ∈ U then 1 else 0)
        | Piece.cycle _ => 0)).sum := by
  induction L with
  | nil => simp [pieceEndCount]
  | cons a tl ih =>
    simp only [pieceEndCount, List.map_cons, List.sum_cons, Finset.sum_add_distrib]
    rw [← ih]
    congr 1
    cases a with
    | cycle C => simp
    | path P =>
      rw [Finset.sum_add_distrib]
      have h1 : (∑ v ∈ U, if v = P.fst then 1 else 0) = if P.fst ∈ U then 1 else 0 := by
        rw [Finset.sum_ite_eq']
      have h2 : (∑ v ∈ U, if v = P.snd then 1 else 0) = if P.snd ∈ U then 1 else 0 := by
        rw [Finset.sum_ite_eq']
      rw [h1, h2]

/-- Helper: extend a `PathPiece G` at one of its endpoints `x` by a fresh vertex `u₀ ∉ P.walk.support`. -/
private noncomputable def extendPathPieceAtFresh' {V : Type*} {G : SimpleGraph V}
    (P : PathPiece G) {x u₀ : V} (hx : x = P.fst ∨ x = P.snd)
    (hadj : G.Adj x u₀) (hu₀ : u₀ ∉ P.walk.support) :
    { Q : PathPiece G // Q.walk.toSubgraph.edgeSet = P.walk.toSubgraph.edgeSet ∪ {s(x, u₀)} } := by
  by_cases hxf : x = P.fst
  · subst hxf
    let w : G.Walk u₀ P.snd := Walk.cons hadj.symm P.walk
    have hw_path : w.IsPath := by
      refine Walk.IsPath.mk' ?_; rw [Walk.support_cons, List.nodup_cons]; exact ⟨hu₀, P.isPath.support_nodup⟩
    refine ⟨⟨u₀, P.snd, w, hw_path, fun h => hu₀ (h ▸ Walk.end_mem_support P.walk)⟩, ?_⟩
    ext e; change e ∈ w.toSubgraph.edgeSet ↔ _
    rw [Walk.mem_edges_toSubgraph, show w.edges = s(u₀, P.fst) :: P.walk.edges from rfl,
      List.mem_cons, Sym2.eq_swap, ← Walk.mem_edges_toSubgraph]
    simp only [Set.mem_union, Set.mem_singleton_iff, or_comm]
  · have hxs : x = P.snd := hx.resolve_left hxf
    subst hxs
    let w : G.Walk u₀ P.fst := Walk.cons hadj.symm P.walk.reverse
    have hw_path : w.IsPath := by
      refine Walk.IsPath.mk' ?_; rw [Walk.support_cons, List.nodup_cons]
      exact ⟨by rwa [Walk.support_reverse, List.mem_reverse], P.isPath.reverse.support_nodup⟩
    refine ⟨⟨u₀, P.fst, w, hw_path, fun h => hu₀ (h ▸ Walk.start_mem_support P.walk)⟩, ?_⟩
    ext e; change e ∈ w.toSubgraph.edgeSet ↔ _
    rw [Walk.mem_edges_toSubgraph, show w.edges = s(u₀, P.snd) :: P.walk.reverse.edges from rfl,
      List.mem_cons, Sym2.eq_swap, Walk.edges_reverse, List.mem_reverse, ← Walk.mem_edges_toSubgraph]
    simp only [Set.mem_union, Set.mem_singleton_iff, or_comm]

/-- Helper: `G_T` odd-`t` `K₃` killer (Subcase 3b of `min_cycle_K6_K6e_contradiction`). -/
private lemma kill_odd_T_K3 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {D : List (Piece G)} (hmin : IsMinCycleDecomp G (Fintype.card V / 2) D)
    (hpos : 0 < cycleCount D)
    (C₀ : CyclePiece G) (D_touch D_T : List (Piece G))
    (hC₀_disj_touch : Disjoint C₀.walk.toSubgraph.edgeSet (pieceEdgeUnion D_touch))
    (hC₀_disj_T : Disjoint C₀.walk.toSubgraph.edgeSet (pieceEdgeUnion D_T))
    (htouch_disj_T : Disjoint (pieceEdgeUnion D_touch) (pieceEdgeUnion D_T))
    (htouch_pw : PiecePairwiseDisj D_touch)
    (hcov_all : C₀.walk.toSubgraph.edgeSet ∪ pieceEdgeUnion D_touch ∪ pieceEdgeUnion D_T = G.edgeSet)
    (hlen_all : 1 + D_touch.length + D_T.length ≤ Fintype.card V / 2)
    (hcyc_all : 1 + cycleCount D_touch ≤ cycleCount D)
    (S : Finset V) (_hS_eq : S = C₀.walk.support.toFinset)
    (hD_T_out : ∀ a ∈ D_T, ∀ v ∈ pieceSupport a, v ∉ S)
    (hcontig : ∀ P : PathPiece G, Piece.path P ∈ D_touch → IsContigSubpath P S)
    (G_T : SimpleGraph {v : V // v ∉ S}) [DecidableRel G_T.Adj]
    (hGT_adj : ∀ u v : {x : V // x ∉ S}, G_T.Adj u v ↔ s(u.1, v.1) ∈ pieceEdgeUnion D_T)
    (hDT_card : Fintype.card {v : V // v ∉ S} / 2 + 1 = D_T.length)
    (y₁ y₂ y₃ : {v : V // v ∉ S}) (h12 : y₁ ≠ y₂) (h13 : y₁ ≠ y₃) (h23 : y₂ ≠ y₃)
    (hev_GT : C1OrderedEvenMatching.evenVerts G_T = {y₁, y₂, y₃})
    (hadj12 : G_T.Adj y₁ y₂) (hadj13 : G_T.Adj y₁ y₃)
    (hall_ends : ∀ P : PathPiece G, Piece.path P ∈ D_touch →
      (P.fst ∉ S → P.fst ∈ ({y₁.1, y₂.1, y₃.1} : Finset V)) ∧
      (P.snd ∉ S → P.snd ∈ ({y₁.1, y₂.1, y₃.1} : Finset V)))
    (hex_Q₁ : ∃ idx : Fin D_touch.length, ∃ Q₁ : PathPiece G,
      D_touch[idx.val] = Piece.path Q₁ ∧ (y₁.1 = Q₁.fst ∨ y₁.1 = Q₁.snd)) : False := by
  obtain ⟨idx, Q₁, hQ₁_get, hy1_end⟩ := hex_Q₁
  have hQ₁_mem : Piece.path Q₁ ∈ D_touch := hQ₁_get ▸ List.getElem_mem idx.isLt
  have hQ₁_contig : IsContigSubpath Q₁ S := hcontig Q₁ hQ₁_mem
  -- Pick `yb ∈ {y₂, y₃}` such that `yb.1 ∉ {Q₁.fst, Q₁.snd}` (and `yc` the other of `{y₂, y₃}`)!
  have hex_yb : ∃ yb yc : {v : V // v ∉ S},
      y₁ ≠ yb ∧ y₁ ≠ yc ∧ yb ≠ yc ∧
      ({y₁, y₂, y₃} : Finset {v : V // v ∉ S}) = {y₁, yb, yc} ∧
      G_T.Adj y₁ yb ∧ yb.1 ≠ Q₁.fst ∧ yb.1 ≠ Q₁.snd := by
    by_cases h2f : y₂.1 ≠ Q₁.fst ∧ y₂.1 ≠ Q₁.snd
    · exact ⟨y₂, y₃, h12, h13, h23, rfl, hadj12, h2f.1, h2f.2⟩
    · have h3f : y₃.1 ≠ Q₁.fst ∧ y₃.1 ≠ Q₁.snd := by
        have h2e : y₂.1 = Q₁.fst ∨ y₂.1 = Q₁.snd := by tauto
        have h12v : y₁.1 ≠ y₂.1 := fun h => h12 (Subtype.ext h)
        have h13v : y₁.1 ≠ y₃.1 := fun h => h13 (Subtype.ext h)
        have h23v : y₂.1 ≠ y₃.1 := fun h => h23 (Subtype.ext h)
        rcases hy1_end with h1 | h1 <;> rcases h2e with h2 | h2
        · exact (h12v (h1.trans h2.symm)).elim
        · exact ⟨fun h => h13v (h1.trans h.symm), fun h => h23v (h2.trans h.symm)⟩
        · exact ⟨fun h => h23v (h2.trans h.symm), fun h => h13v (h1.trans h.symm)⟩
        · exact (h12v (h1.trans h2.symm)).elim
      refine ⟨y₃, y₂, h13, h12, h23.symm, ?_, hadj13, h3f.1, h3f.2⟩
      ext x; simp [or_comm]
  obtain ⟨yb, yc, h1b, h1c, hbc, htriple_eq, hadj1b, hyb_fst, hyb_snd⟩ := hex_yb
  have hQ₁_disj_rest : ∀ j : Fin D_touch.length, j ≠ idx →
      Disjoint Q₁.walk.toSubgraph.edgeSet (D_touch[j.val]).edgeSet := fun j hj => by
    have := piecePairwiseDisj_getElem_disjoint htouch_pw hj.symm
    rwa [hQ₁_get] at this
  have hQ₁_sub_touch : Q₁.walk.toSubgraph.edgeSet ⊆ pieceEdgeUnion D_touch := fun e he =>
    Set.mem_iUnion₂.mpr ⟨Piece.path Q₁, hQ₁_mem, he⟩
  have hGT_sub_G : ∀ u v : {x : V // x ∉ S}, G_T.Adj u v → G.Adj u.1 v.1 := fun u v huv => by
    have hm : s(u.1, v.1) ∈ G.edgeSet := by
      rw [← hcov_all]; exact Or.inr ((hGT_adj u v).mp huv)
    exact hm
  have hGT_edge_eq : ∀ e : Sym2 V, e ∈ pieceEdgeUnion D_T ↔
      ∃ u v : {x : V // x ∉ S}, G_T.Adj u v ∧ e = s(u.1, v.1) := by
    intro e
    constructor
    · intro he
      rcases Set.mem_iUnion₂.mp he with ⟨a, ha, hea⟩
      induction e using Sym2.ind with
      | _ p q =>
        have hp : p ∉ S := hD_T_out a ha p (mem_support_of_mem_piece_edge hea (by simp))
        have hq : q ∉ S := hD_T_out a ha q (mem_support_of_mem_piece_edge hea (by simp))
        exact ⟨⟨p, hp⟩, ⟨q, hq⟩, (hGT_adj _ _).mpr he, rfl⟩
    · rintro ⟨u, v, huv, rfl⟩
      exact (hGT_adj u v).mp huv
  -- Helper: finish contradiction once we have `(Q₁', H')` with `H'` a forest of even vertices on `{v // v ∉ S}`
  -- whose edge union with `Q₁'` equals `Q₁ ∪ D_T`!
  have hfinish : ∀ (Q₁' : PathPiece G) (H' : SimpleGraph {v : V // v ∉ S}) [DecidableRel H'.Adj],
      (∀ u v, H'.Adj u v → G.Adj u.1 v.1) →
      C1LocalPivot.IsEvenForest H' →
      Disjoint Q₁'.walk.toSubgraph.edgeSet { e : Sym2 V | ∃ u v, H'.Adj u v ∧ e = s(u.1, v.1) } →
      (Q₁'.walk.toSubgraph.edgeSet ∪ { e : Sym2 V | ∃ u v, H'.Adj u v ∧ e = s(u.1, v.1) } =
        Q₁.walk.toSubgraph.edgeSet ∪ pieceEdgeUnion D_T) → False := by
    intro Q₁' H' _ hH'_le hH'_forest hdisj_QH hcov_QH
    obtain ⟨L₀, hcl₀, hlen₀⟩ := pyber_1996_clean H' hH'_forest
    let L_G := liftPathsFromSub hH'_le L₀
    obtain ⟨hLG_len, hLG_disj, hLG_edge⟩ := liftPathsFromSub_props hH'_le L₀ hcl₀.1
    let D_touch' := D_touch.set idx.val (Piece.path Q₁')
    let D' := (Piece.cycle C₀ :: D_touch') ++ L_G.map Piece.path
    -- Check `Q₁'` is disjoint from `C₀` and from every other piece of `D_touch`!
    have hQ₁'_sub : Q₁'.walk.toSubgraph.edgeSet ⊆ Q₁.walk.toSubgraph.edgeSet ∪ pieceEdgeUnion D_T := by
      rw [← hcov_QH]; exact Set.subset_union_left
    have hLG_sub : edgeUnion L_G ⊆ Q₁.walk.toSubgraph.edgeSet ∪ pieceEdgeUnion D_T := by
      rw [hLG_edge, ← hcov_QH]; exact Set.subset_union_right
    have hQ₁'_disj_rest : ∀ j : Fin D_touch.length, j ≠ idx →
        Disjoint (Piece.path Q₁').edgeSet (D_touch[j.val]).edgeSet := fun j hj => by
      refine Disjoint.mono_left hQ₁'_sub (Set.disjoint_union_left.mpr ⟨hQ₁_disj_rest j hj, ?_⟩)
      exact Disjoint.mono_right (fun e he => Set.mem_iUnion₂.mpr ⟨D_touch[j.val], List.getElem_mem j.isLt, he⟩)
        htouch_disj_T.symm
    have htouch'_pw : PiecePairwiseDisj D_touch' :=
      piecePairwiseDisj_set htouch_pw idx (Piece.path Q₁') hQ₁'_disj_rest
    have htouch'_union : pieceEdgeUnion D_touch' ∪ edgeUnion L_G = pieceEdgeUnion D_touch ∪ pieceEdgeUnion D_T := by
      -- Express `pieceEdgeUnion D_touch` and `pieceEdgeUnion D_touch'` via `idx` and `≠ idx`!
      have hdecomp_list : ∀ (L : List (Piece G)) (k : Fin L.length) (x : Piece G),
          pieceEdgeUnion (L.set k.val x) =
            x.edgeSet ∪ ⋃ (j : Fin L.length) (_ : j ≠ k), (L[j.val]).edgeSet := by
        intro L k x; ext e
        simp only [pieceEdgeUnion, Set.mem_union, Set.mem_iUnion, exists_prop]
        constructor
        · rintro ⟨a, ha, hea⟩
          rw [List.mem_iff_getElem] at ha; rcases ha with ⟨m, hm, rfl⟩
          rw [List.length_set] at hm
          by_cases hmk : m = k.val
          · subst hmk; rw [List.getElem_set_self] at hea; exact Or.inl hea
          · rw [List.getElem_set_ne (Ne.symm hmk)] at hea
            exact Or.inr ⟨⟨m, hm⟩, fun h => hmk (congrArg Fin.val h), hea⟩
        · rintro (he | ⟨j, hjk, hej⟩)
          · refine ⟨x, ?_, he⟩
            rw [List.mem_iff_getElem]
            exact ⟨k.val, by simp [k.isLt], List.getElem_set_self (by simp [k.isLt])⟩
          · refine ⟨L[j.val], ?_, hej⟩
            rw [List.mem_iff_getElem]
            exact ⟨j.val, by simp [j.isLt], List.getElem_set_ne (Fin.val_ne_of_ne hjk).symm (by simp [j.isLt])⟩
      have hdecomp_orig : pieceEdgeUnion D_touch =
          Q₁.walk.toSubgraph.edgeSet ∪ ⋃ (j : Fin D_touch.length) (_ : j ≠ idx), (D_touch[j.val]).edgeSet := by
        have h1 := hdecomp_list D_touch idx (D_touch[idx.val])
        rw [List.set_getElem_self, hQ₁_get] at h1; exact h1
      rw [hdecomp_list D_touch idx (Piece.path Q₁'), hdecomp_orig]
      change (Q₁'.walk.toSubgraph.edgeSet ∪ _) ∪ edgeUnion L_G = _
      rw [Set.union_right_comm, hLG_edge, hcov_QH, Set.union_right_comm]
    have hLG_disj_touch' : Disjoint (pieceEdgeUnion D_touch') (edgeUnion L_G) := by
      rw [Set.disjoint_left]; intro e h1 h2
      rcases Set.mem_iUnion₂.mp h1 with ⟨a, ha, hea⟩
      rw [List.mem_iff_getElem] at ha; rcases ha with ⟨m, hm, rfl⟩
      rw [List.length_set] at hm
      by_cases hmk : m = idx.val
      · subst hmk; rw [List.getElem_set_self] at hea
        rw [hLG_edge] at h2; exact Set.disjoint_left.mp hdisj_QH hea h2
      · rw [List.getElem_set_ne (Ne.symm hmk)] at hea
        have hmem := hLG_sub h2
        rcases hmem with hQ | hT
        · exact Set.disjoint_left.mp (hQ₁_disj_rest ⟨m, hm⟩ (fun h => hmk (congrArg Fin.val h))) hQ hea
        · exact Set.disjoint_left.mp htouch_disj_T
            (Set.mem_iUnion₂.mpr ⟨D_touch[m], List.getElem_mem hm, hea⟩) hT
    have hC₀_disj_touch' : Disjoint C₀.walk.toSubgraph.edgeSet (pieceEdgeUnion D_touch') := by
      refine Disjoint.mono_right (fun e he => ?_) (Set.disjoint_union_right.mpr ⟨hC₀_disj_touch, hC₀_disj_T⟩)
      rw [← htouch'_union]; exact Or.inl he
    have hC₀_disj_LG : Disjoint C₀.walk.toSubgraph.edgeSet (edgeUnion L_G) := by
      refine Disjoint.mono_right (fun e he => ?_) (Set.disjoint_union_right.mpr ⟨hC₀_disj_touch, hC₀_disj_T⟩)
      rw [← htouch'_union]; exact Or.inr he
    have hD'_pw : PiecePairwiseDisj D' := by
      refine piecePairwiseDisj_append ?_ (piecePairwiseDisj_map_path hLG_disj) ?_
      · rw [PiecePairwiseDisj, List.pairwise_cons]
        exact ⟨fun a ha => Disjoint.mono_right (fun e he => Set.mem_iUnion₂.mpr ⟨a, ha, he⟩) hC₀_disj_touch',
          htouch'_pw⟩
      · rw [pieceEdgeUnion_map_path]
        have hun : pieceEdgeUnion (Piece.cycle C₀ :: D_touch') =
            C₀.walk.toSubgraph.edgeSet ∪ pieceEdgeUnion D_touch' := by
          ext e; simp [pieceEdgeUnion, Piece.edgeSet, Piece.toSubgraph]
        rw [hun, Set.disjoint_union_left]
        exact ⟨hC₀_disj_LG, hLG_disj_touch'⟩
    have hD'_union : pieceEdgeUnion D' = G.edgeSet := by
      rw [pieceEdgeUnion_append, pieceEdgeUnion_map_path]
      have hun : pieceEdgeUnion (Piece.cycle C₀ :: D_touch') =
          C₀.walk.toSubgraph.edgeSet ∪ pieceEdgeUnion D_touch' := by
        ext e; simp [pieceEdgeUnion, Piece.edgeSet, Piece.toSubgraph]
      rw [hun, Set.union_assoc, htouch'_union, ← Set.union_assoc, hcov_all]
    have hD'_len : D'.length < Fintype.card V / 2 := by
      change ((Piece.cycle C₀ :: D_touch') ++ L_G.map Piece.path).length < Fintype.card V / 2
      rw [List.length_append, List.length_cons, List.length_map]
      have h1 : D_touch'.length = D_touch.length := List.length_set
      change L_G.length = L₀.length at hLG_len
      omega
    have hD'_cyc : cycleCount D' ≤ cycleCount D := by
      rw [cycleCount_append, cycleCount_map_path, add_zero, cycleCount_cons_cycle]
      have hcs := cycleCount_set D_touch idx (Piece.path Q₁')
      rw [hQ₁_get] at hcs
      change cycleCount D_touch' + cycleCount [Piece.path Q₁] = cycleCount [Piece.path Q₁'] + cycleCount D_touch at hcs
      simp only [cycleCount_cons_path, cycleCount_nil] at hcs
      omega
    exact min_cycle_no_strictly_shorter_same_cycles hmin hpos ⟨hD'_pw, hD'_union⟩ hD'_len hD'_cyc
  -- Now split on `yb.1 ∈ Q₁.walk.support`!
  by_cases hyb_supp : yb.1 ∈ Q₁.walk.support
  · -- Subcase 3b-ii: cut `T`-tail `R : G.Walk z yb.1` off `Q₁` and merge `R` into `G_T`!
    obtain ⟨z, Q₁', R, hz_end, hz_notS, hzy, hR_path, hR_notS, hQ₁'_disj_R, hQ₁'_cov⟩ :=
      contigSubpath_cut_tail_in_T hQ₁_contig hyb_supp yb.2 hyb_fst hyb_snd
    have hz_in3 : z ∈ ({y₁.1, y₂.1, y₃.1} : Finset V) := by
      rcases hz_end with rfl | rfl
      · exact (hall_ends Q₁ hQ₁_mem).1 hz_notS
      · exact (hall_ends Q₁ hQ₁_mem).2 hz_notS
    let zT : {v : V // v ∉ S} := ⟨z, hz_notS⟩
    have hzT_ne_yb : zT ≠ yb := fun h => hzy (congrArg Subtype.val h)
    have hzT_in : zT = y₁ ∨ zT = yc := by
      have hm : zT ∈ ({y₁, y₂, y₃} : Finset {v : V // v ∉ S}) := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz_in3 ⊢
        rcases hz_in3 with h | h | h
        · exact Or.inl (Subtype.ext h)
        · exact Or.inr (Or.inl (Subtype.ext h))
        · exact Or.inr (Or.inr (Subtype.ext h))
      rw [htriple_eq] at hm
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with h | h | h
      · exact Or.inl h
      · exact (hzT_ne_yb h).elim
      · exact Or.inr h
    let H' : SimpleGraph {v : V // v ∉ S} :=
      { Adj := fun u v => G_T.Adj u v ∨ s(u.1, v.1) ∈ R.toSubgraph.edgeSet
        symm := ⟨fun u v h => Or.elim h (fun h1 => Or.inl h1.symm)
          (fun h2 => Or.inr (by rwa [Sym2.eq_swap]))⟩
        loopless := ⟨fun u h => Or.elim h (G_T.loopless.irrefl u) (fun h2 =>
          G.loopless.irrefl u.1 (Walk.adj_of_mem_edges R ((Walk.mem_edges_toSubgraph R).mp h2)))⟩ }
    have hR_sub_Q₁ : R.toSubgraph.edgeSet ⊆ Q₁.walk.toSubgraph.edgeSet := by
      rw [← hQ₁'_cov]; exact Set.subset_union_right
    have hR_disj_T : Disjoint R.toSubgraph.edgeSet (pieceEdgeUnion D_T) :=
      Disjoint.mono_left (Set.Subset.trans hR_sub_Q₁ hQ₁_sub_touch) htouch_disj_T
    have hH'_edge_eq : { e : Sym2 V | ∃ u v, H'.Adj u v ∧ e = s(u.1, v.1) } =
        pieceEdgeUnion D_T ∪ R.toSubgraph.edgeSet := by
      ext e
      simp only [Set.mem_ofPred_eq, Set.mem_union]
      constructor
      · rintro ⟨u, v, h1 | h2, rfl⟩
        · exact Or.inl ((hGT_adj u v).mp h1)
        · exact Or.inr h2
      · rintro (h1 | h2)
        · obtain ⟨u, v, huv, rfl⟩ := (hGT_edge_eq e).mp h1
          exact ⟨u, v, Or.inl huv, rfl⟩
        · induction e using Sym2.ind with
          | _ p q =>
            have hp : p ∉ S := hR_notS p (Walk.mem_support_of_mem_edges ((Walk.mem_edges_toSubgraph _).mp h2) (by simp))
            have hq : q ∉ S := hR_notS q (Walk.mem_support_of_mem_edges ((Walk.mem_edges_toSubgraph _).mp h2) (by simp))
            exact ⟨⟨p, hp⟩, ⟨q, hq⟩, Or.inr h2, rfl⟩
    -- Compute `H'.degree u = G_T.degree u + incDeg R.toSubgraph.edgeSet u.1`!
    have hH'_deg : ∀ u : {v : V // v ∉ S}, H'.degree u = G_T.degree u + incDeg R.toSubgraph.edgeSet u.1 := by
      intro u
      rw [← incDeg_graph_eq_degree H', ← incDeg_graph_eq_degree G_T]
      -- Pull back `incDeg` on `{v // v ∉ S}` to `Sym2 V`!
      have hGT_inc : incDeg G_T.edgeSet u = incDeg (pieceEdgeUnion D_T) u.1 := by
        simp only [incDeg]
        refine Finset.card_bij (fun e _ => Sym2.map Subtype.val e) ?_ ?_ ?_
        · intro e he
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
          induction e using Sym2.ind with
          | _ a b =>
            simp only [Sym2.map_mk]
            exact ⟨(hGT_adj a b).mp he.1, by simp only [Sym2.mem_iff] at he ⊢; rcases he.2 with rfl | rfl <;> simp⟩
        · intro e₁ _ e₂ _ hEq
          exact Sym2.map.injective Subtype.val_injective hEq
        · intro e he
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
          obtain ⟨a, b, hab, rfl⟩ := (hGT_edge_eq e).mp he.1
          refine ⟨s(a, b), ?_, by simp⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, SimpleGraph.mem_edgeSet]
          refine ⟨hab, ?_⟩
          simp only [Sym2.mem_iff] at he ⊢
          rcases he.2 with h | h
          · exact Or.inl (Subtype.ext h)
          · exact Or.inr (Subtype.ext h)
      have hH'_inc : incDeg H'.edgeSet u = incDeg (pieceEdgeUnion D_T ∪ R.toSubgraph.edgeSet) u.1 := by
        simp only [incDeg]
        refine Finset.card_bij (fun e _ => Sym2.map Subtype.val e) ?_ ?_ ?_
        · intro e he
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
          induction e using Sym2.ind with
          | _ a b =>
            simp only [Sym2.map_mk, Set.mem_union]
            refine ⟨he.1.elim (fun h1 => Or.inl ((hGT_adj a b).mp h1)) Or.inr, ?_⟩
            simp only [Sym2.mem_iff] at he ⊢; rcases he.2 with rfl | rfl <;> simp
        · intro e₁ _ e₂ _ hEq
          exact Sym2.map.injective Subtype.val_injective hEq
        · intro e he
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
          have he' : e ∈ { e' : Sym2 V | ∃ a b, H'.Adj a b ∧ e' = s(a.1, b.1) } := by
            rw [hH'_edge_eq]; exact he.1
          rcases he' with ⟨a, b, hab, rfl⟩
          refine ⟨s(a, b), ?_, by simp⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, SimpleGraph.mem_edgeSet]
          refine ⟨hab, ?_⟩
          simp only [Sym2.mem_iff] at he ⊢
          rcases he.2 with h | h
          · exact Or.inl (Subtype.ext h)
          · exact Or.inr (Subtype.ext h)
      rw [hH'_inc, hGT_inc, incDeg_union_disj hR_disj_T.symm]
    -- Show `H'` has at most ONE even-degree vertex (`y₁` or `yc`), hence `IsEvenForest H'`!
    let w_rem : {v : V // v ∉ S} := if zT = y₁ then yc else y₁
    have hH'_ev_sub : ∀ u : {v : V // v ∉ S}, Even (H'.degree u) → u = w_rem := by
      intro u hu_ev
      rw [hH'_deg u, incDeg_path_eq R hR_path u.1, if_neg hzy] at hu_ev
      by_cases hu_end : u.1 = z ∨ u.1 = yb.1
      · exfalso
        rw [if_pos hu_end] at hu_ev
        have hu_in_GT : u ∈ ({y₁, yb, yc} : Finset {v : V // v ∉ S}) := by
          rcases hu_end with h1 | h2
          · have : u = zT := Subtype.ext h1
            subst this; rcases hzT_in with rfl | rfl <;> simp
          · have : u = yb := Subtype.ext h2; subst this; simp
        have hu_GT_ev : Even (G_T.degree u) := by
          have : u ∈ C1OrderedEvenMatching.evenVerts G_T := by rw [hev_GT, htriple_eq]; exact hu_in_GT
          exact (Finset.mem_filter.mp this).2
        rcases hu_ev with ⟨a, ha⟩; rcases hu_GT_ev with ⟨b, hb⟩; omega
      · rw [if_neg hu_end] at hu_ev
        have hu_GT_ev : Even (G_T.degree u) := by
          split_ifs at hu_ev
          · rcases hu_ev with ⟨a, ha⟩; exact ⟨a - 1, by omega⟩
          · simpa using hu_ev
        have hu_mem : u ∈ ({y₁, yb, yc} : Finset {v : V // v ∉ S}) := by
          rw [← htriple_eq, ← hev_GT]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu_GT_ev⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu_mem
        have hu_ne_z : u ≠ zT := fun h => hu_end (Or.inl (congrArg Subtype.val h))
        have hu_ne_yb : u ≠ yb := fun h => hu_end (Or.inr (congrArg Subtype.val h))
        dsimp only [w_rem]
        rcases hzT_in with hzy1 | hzyc
        · rw [if_pos hzy1]
          rcases hu_mem with rfl | rfl | rfl
          · exact (hu_ne_z hzy1.symm).elim
          · exact (hu_ne_yb rfl).elim
          · rfl
        · rw [if_neg (by rw [hzyc]; exact h1c.symm)]
          rcases hu_mem with rfl | rfl | rfl
          · rfl
          · exact (hu_ne_yb rfl).elim
          · exact (hu_ne_z hzyc.symm).elim
    have hH'_forest : C1LocalPivot.IsEvenForest H' := by
      intro x c hc
      have hlen : 3 ≤ c.length := hc.three_le_length
      cases hc_eq : c with
      | nil => rw [hc_eq] at hlen; simp at hlen
      | @cons _ y _ hxy p =>
        exact hxy.1.ne ((hH'_ev_sub x hxy.2.1).trans (hH'_ev_sub y hxy.2.2).symm)
    refine hfinish Q₁' H' (fun u v h => h.elim (hGT_sub_G u v) (fun hR =>
      Walk.adj_of_mem_edges R ((Walk.mem_edges_toSubgraph R).mp hR))) hH'_forest ?_ ?_
    · rw [hH'_edge_eq, Set.disjoint_union_right]
      exact ⟨Disjoint.mono_left (by rw [← hQ₁'_cov]; exact Set.subset_union_left)
        (Disjoint.mono_left hQ₁_sub_touch htouch_disj_T), hQ₁'_disj_R⟩
    · rw [hH'_edge_eq, Set.union_comm (pieceEdgeUnion D_T), ← Set.union_assoc, hQ₁'_cov]
  · -- Subcase 3b-i: `yb.1 ∉ Q₁.walk.support` — extend `Q₁` by `s(y₁.1, yb.1)` and delete it from `G_T`!
    have hadj_G : G.Adj y₁.1 yb.1 := hGT_sub_G y₁ yb hadj1b
    let Q₁s := extendPathPieceAtFresh' Q₁ hy1_end hadj_G hyb_supp
    let Q₁' : PathPiece G := Q₁s.1
    let H' : SimpleGraph {v : V // v ∉ S} := C6AllOdd.delEdges G_T {s(y₁, yb)}
    obtain ⟨hd1, hdb, hdo⟩ := degree_delSingle G_T hadj1b
    have hH'_ev_sub : ∀ u : {v : V // v ∉ S}, Even (H'.degree u) → u = yc := by
      intro u hu_ev
      by_cases hu1 : u = y₁
      · subst hu1
        have h1ev : Even (G_T.degree u) := by
          have : u ∈ C1OrderedEvenMatching.evenVerts G_T := by rw [hev_GT, htriple_eq]; simp
          exact (Finset.mem_filter.mp this).2
        change H'.degree u + 1 = G_T.degree u at hd1
        rcases hu_ev with ⟨a, ha⟩; rcases h1ev with ⟨b, hb⟩; omega
      · by_cases hub : u = yb
        · subst hub
          have hbev : Even (G_T.degree u) := by
            have : u ∈ C1OrderedEvenMatching.evenVerts G_T := by rw [hev_GT, htriple_eq]; simp
            exact (Finset.mem_filter.mp this).2
          change H'.degree u + 1 = G_T.degree u at hdb
          rcases hu_ev with ⟨a, ha⟩; rcases hbev with ⟨b, hb⟩; omega
        · have hdeq : H'.degree u = G_T.degree u := hdo u hu1 hub
          have hu_GT_ev : Even (G_T.degree u) := hdeq ▸ hu_ev
          have hu_mem : u ∈ ({y₁, yb, yc} : Finset {v : V // v ∉ S}) := by
            rw [← htriple_eq, ← hev_GT]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu_GT_ev⟩
          simp only [Finset.mem_insert, Finset.mem_singleton] at hu_mem
          rcases hu_mem with rfl | rfl | rfl
          · exact (hu1 rfl).elim
          · exact (hub rfl).elim
          · rfl
    have hH'_forest : C1LocalPivot.IsEvenForest H' := by
      intro x c hc
      have hlen : 3 ≤ c.length := hc.three_le_length
      cases hc_eq : c with
      | nil => rw [hc_eq] at hlen; simp at hlen
      | @cons _ y _ hxy p =>
        exact hxy.1.ne ((hH'_ev_sub x hxy.2.1).trans (hH'_ev_sub y hxy.2.2).symm)
    have hH'_edge_eq : { e : Sym2 V | ∃ u v, H'.Adj u v ∧ e = s(u.1, v.1) } =
        pieceEdgeUnion D_T \ {s(y₁.1, yb.1)} := by
      ext e
      simp only [Set.mem_ofPred_eq, Set.mem_sdiff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨u, v, huv, rfl⟩
        refine ⟨(hGT_adj u v).mp huv.1, ?_⟩
        intro hEq; apply huv.2
        rw [Set.mem_singleton_iff, Sym2.eq_iff]
        rw [Sym2.eq_iff] at hEq
        rcases hEq with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl ⟨Subtype.ext h1, Subtype.ext h2⟩
        · exact Or.inr ⟨Subtype.ext h1, Subtype.ext h2⟩
      · rintro ⟨h1, hne⟩
        obtain ⟨u, v, huv, rfl⟩ := (hGT_edge_eq e).mp h1
        refine ⟨u, v, ⟨huv, ?_⟩, rfl⟩
        intro hm; apply hne
        rw [Set.mem_singleton_iff, Sym2.eq_iff] at hm
        rw [Sym2.eq_iff]
        rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inl ⟨rfl, rfl⟩
        · exact Or.inr ⟨rfl, rfl⟩
    have he1b_in_T : s(y₁.1, yb.1) ∈ pieceEdgeUnion D_T := (hGT_adj y₁ yb).mp hadj1b
    refine hfinish Q₁' H' (fun u v h => hGT_sub_G u v h.1) hH'_forest ?_ ?_
    · rw [hH'_edge_eq, Q₁s.2, Set.disjoint_union_left]
      exact ⟨Disjoint.mono_right Set.sdiff_subset (Disjoint.mono_left hQ₁_sub_touch htouch_disj_T),
        by rw [Set.disjoint_singleton_left]; intro h; exact h.2 rfl⟩
    · rw [hH'_edge_eq, Q₁s.2]
      ext e; simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_sdiff]
      by_cases heq : e = s(y₁.1, yb.1)
      · subst heq; simp [he1b_in_T]
      · tauto

/-- **Main `K₆ / K₆ - e` Minimal-Cycle Contradiction (`min_cycle_K6_K6e_contradiction`):**
Given `IsK6Even G ∨ IsK6MinusEEven G` and local 2-piece splitting (`PCSplitHyp G`, `CCSplitHyp G`),
any `IsMinCycleDecomp G (Fintype.card V / 2) D` MUST have `cycleCount D = 0`! -/
theorem min_cycle_K6_K6e_contradiction {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hK6 : IsK6Even G ∨ IsK6MinusEEven G)
    (hPC : PCSplitHyp G) (hCC : CCSplitHyp G)
    {D : List (Piece G)} (hmin : IsMinCycleDecomp G (Fintype.card V / 2) D)
    (hpos : 0 < cycleCount D) : False := by
  -- 0. `Fintype.card V` is even (since `|V_E| = 6`)!
  have hVE_card : (C1OrderedEvenMatching.evenVerts G).card = 6 := by
    rcases hK6 with ⟨h, _⟩ | ⟨h, _⟩ <;> exact h
  have heven : Even (Fintype.card V) := by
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
  have hD_len : D.length = Fintype.card V / 2 := minimal_no_spare_slot hmin hpos
  -- 1. Pick a MINIMUM-LENGTH cycle `C₀` (at index `i₀ : Fin D.length`) in `D`!
  have hex_k : ∃ k : ℕ, ∃ i : Fin D.length, ∃ C : CyclePiece G,
      D[i.val] = Piece.cycle C ∧ C.walk.support.toFinset.card = k := by
    obtain ⟨i, C, hi⟩ := (cycleCount_pos_iff D).mp hpos
    exact ⟨C.walk.support.toFinset.card, i, C, hi, rfl⟩
  let m : ℕ := Nat.find hex_k
  obtain ⟨i₀, C₀, hi₀, hm_eq⟩ := Nat.find_spec hex_k
  have hm_min : ∀ (j : Fin D.length) (C : CyclePiece G),
      D[j.val] = Piece.cycle C → m ≤ C.walk.support.toFinset.card := fun j C hj =>
    Nat.find_min' hex_k ⟨j, C, hj, rfl⟩
  let S : Finset V := C₀.walk.support.toFinset
  have hS_card : S.card = m := hm_eq
  have hC₀_in := cycle_insideEdges_card C₀
  have hm3 : 3 ≤ m := by rw [← hS_card]; exact hC₀_in.1
  -- 2. Erase `i₀` from `D` and partition `D_rem` into `D_touch` (meets `S`) and `D_T` (disjoint from `S`).
  let D_rem := D.eraseIdx i₀.val
  have hD_rem_pw : PiecePairwiseDisj D_rem := piecePairwiseDisj_eraseIdx hmin.decomp.1 i₀
  have hD_rem_len : D_rem.length + 1 = D.length := by
    dsimp only [D_rem]; rw [List.length_eraseIdx_of_lt i₀.isLt]; have := i₀.isLt; omega
  have hC₀_disj_rem : Disjoint C₀.walk.toSubgraph.edgeSet (pieceEdgeUnion D_rem) := by
    rw [Set.disjoint_left]; intro e h1 h2
    rcases Set.mem_iUnion₂.mp h2 with ⟨a, ha, hea⟩
    rw [List.mem_iff_getElem] at ha; rcases ha with ⟨k, hk, rfl⟩
    have hget : D_rem[k] = D[if k < i₀.val then k else k + 1]'(by
        have := i₀.isLt; dsimp only [D_rem] at hk; rw [List.length_eraseIdx_of_lt i₀.isLt] at hk
        split_ifs <;> omega) := by
      dsimp only [D_rem]; rw [List.getElem_eraseIdx]; split_ifs <;> rfl
    rw [hget] at hea
    have hne : (⟨if k < i₀.val then k else k + 1, by
        have := i₀.isLt; dsimp only [D_rem] at hk; rw [List.length_eraseIdx_of_lt i₀.isLt] at hk
        split_ifs <;> omega⟩ : Fin D.length) ≠ i₀ := by
      intro hEq; have hv := congrArg Fin.val hEq; dsimp at hv; split_ifs at hv <;> omega
    have hd := piecePairwiseDisj_getElem_disjoint hmin.decomp.1 hne.symm
    rw [hi₀] at hd
    exact Set.disjoint_left.mp hd h1 hea
  have hC₀_rem_union : C₀.walk.toSubgraph.edgeSet ∪ pieceEdgeUnion D_rem = G.edgeSet := by
    have h1 := pieceEdgeUnion_eraseIdx D i₀ hmin.decomp.1
    rw [hi₀] at h1
    change C₀.walk.toSubgraph.edgeSet ∪ pieceEdgeUnion D_rem = _
    rw [h1, hmin.decomp.2]
    ext e; simp only [Set.mem_union, Set.mem_sdiff]
    constructor
    · rintro (h | h); · rw [← hmin.decomp.2]; exact Set.mem_iUnion₂.mpr ⟨Piece.cycle C₀, hi₀ ▸ List.getElem_mem i₀.isLt, h⟩
      · exact h.1
    · intro he; by_cases hc : e ∈ C₀.walk.toSubgraph.edgeSet; exact Or.inl hc; exact Or.inr ⟨he, hc⟩
  have hcyc_rem : 1 + cycleCount D_rem = cycleCount D := by
    have h1 := cycleCount_eraseIdx D i₀
    rw [hi₀] at h1
    change cycleCount D_rem + cycleCount [Piece.cycle C₀] = cycleCount D at h1
    simp only [cycleCount_cons_cycle, cycleCount_nil] at h1
    omega
  -- Map each element of `D_rem` back to a distinct index `j ≠ i₀` in `D`!
  have hrem_orig : ∀ a ∈ D_rem, ∃ j : Fin D.length, j ≠ i₀ ∧ D[j.val] = a := by
    intro a ha
    rw [List.mem_iff_getElem] at ha; rcases ha with ⟨k, hk, rfl⟩
    have hk' : k < D.length - 1 := by
      dsimp only [D_rem] at hk; rw [List.length_eraseIdx_of_lt i₀.isLt] at hk; omega
    refine ⟨⟨if k < i₀.val then k else k + 1, by split_ifs <;> omega⟩, ?_, ?_⟩
    · intro hEq; have hv := congrArg Fin.val hEq; dsimp at hv; split_ifs at hv <;> omega
    · dsimp only [D_rem]; rw [List.getElem_eraseIdx]; split_ifs <;> rfl
  let touchesS : Piece G → Bool := fun a => decide (∃ v ∈ pieceSupport a, v ∈ S)
  let D_touch := D_rem.filter touchesS
  let D_T := D_rem.filter (fun a => !touchesS a)
  obtain ⟨htouch_pw, hDT_pw, htouch_disj_T, htouch_T_un, hlen_part, hcyc_part⟩ :=
    pieceList_partition D_rem hD_rem_pw touchesS
  change D_touch.length + D_T.length = D_rem.length at hlen_part
  change cycleCount D_touch + cycleCount D_T = cycleCount D_rem at hcyc_part
  have htouch_sub_rem : pieceEdgeUnion D_touch ⊆ pieceEdgeUnion D_rem := by
    rw [← htouch_T_un]; exact Set.subset_union_left
  have hDT_sub_rem : pieceEdgeUnion D_T ⊆ pieceEdgeUnion D_rem := by
    rw [← htouch_T_un]; exact Set.subset_union_right
  have hC₀_disj_touch : Disjoint C₀.walk.toSubgraph.edgeSet (pieceEdgeUnion D_touch) :=
    Disjoint.mono_right htouch_sub_rem hC₀_disj_rem
  have hC₀_disj_T : Disjoint C₀.walk.toSubgraph.edgeSet (pieceEdgeUnion D_T) :=
    Disjoint.mono_right hDT_sub_rem hC₀_disj_rem
  have hcov_all : C₀.walk.toSubgraph.edgeSet ∪ pieceEdgeUnion D_touch ∪ pieceEdgeUnion D_T = G.edgeSet := by
    rw [Set.union_assoc, htouch_T_un, hC₀_rem_union]
  -- 3. Every piece in `D_touch` is `IsContigSubpath` or `IsContigArc`!
  have htouch_path_contig : ∀ P : PathPiece G, Piece.path P ∈ D_touch → IsContigSubpath P S := by
    intro P hP
    have hP_rem : Piece.path P ∈ D_rem := (List.mem_filter.mp hP).1
    have hP_hit : ∃ v ∈ P.walk.support, v ∈ C₀.walk.support := by
      have ht := of_decide_eq_true (List.mem_filter.mp hP).2
      rcases ht with ⟨v, hv1, hv2⟩; exact ⟨v, hv1, List.mem_toFinset.mp hv2⟩
    obtain ⟨j, hji, hj_eq⟩ := hrem_orig _ hP_rem
    by_contra hnc
    have hdisj_PC : Disjoint P.walk.toSubgraph.edgeSet C₀.walk.toSubgraph.edgeSet := by
      have := piecePairwiseDisj_getElem_disjoint hmin.decomp.1 hji
      rwa [hj_eq, hi₀] at this
    obtain ⟨Q₁, Q₂, h12, hcov⟩ := hPC P C₀ hdisj_PC hP_hit hnc
    obtain ⟨D', hD', hlen', hcyc'⟩ :=
      replace_two_with_two hmin.decomp hji (Piece.path Q₁) (Piece.path Q₂) h12
        (by rw [hj_eq, hi₀]; exact hcov)
    rw [hj_eq, hi₀] at hcyc'
    simp only [cycleCount_cons_path, cycleCount_cons_cycle, cycleCount_nil] at hcyc'
    have hle := hmin.min_cycles D' hD' (hlen'.symm ▸ hmin.len_le)
    omega
  have htouch_cyc_contig : ∀ C : CyclePiece G, Piece.cycle C ∈ D_touch → IsContigArc C S := by
    intro C hC
    have hC_rem : Piece.cycle C ∈ D_rem := (List.mem_filter.mp hC).1
    have hC_hit : ∃ v ∈ C₀.walk.support, v ∈ C.walk.support := by
      have ht := of_decide_eq_true (List.mem_filter.mp hC).2
      rcases ht with ⟨v, hv1, hv2⟩; exact ⟨v, List.mem_toFinset.mp hv2, hv1⟩
    obtain ⟨j, hji, hj_eq⟩ := hrem_orig _ hC_rem
    by_contra hnc
    have hdisj_CC : Disjoint C₀.walk.toSubgraph.edgeSet C.walk.toSubgraph.edgeSet := by
      have := piecePairwiseDisj_getElem_disjoint hmin.decomp.1 hji.symm
      rwa [hi₀, hj_eq] at this
    have hle_m : C₀.walk.support.toFinset.card ≤ C.walk.support.toFinset.card := by
      rw [hm_eq]; exact hm_min j C hj_eq
    obtain ⟨Q₁, Q₂, h12, hcov⟩ := hCC C₀ C hdisj_CC hC_hit hle_m hnc
    obtain ⟨D', hD', hlen', hcyc'⟩ :=
      replace_two_with_two hmin.decomp hji.symm (Piece.path Q₁) (Piece.path Q₂) h12
        (by rw [hi₀, hj_eq]; exact hcov)
    rw [hi₀, hj_eq] at hcyc'
    simp only [cycleCount_cons_path, cycleCount_cons_cycle, cycleCount_nil] at hcyc'
    have hle := hmin.min_cycles D' hD' (hlen'.symm ▸ hmin.len_le)
    omega
  -- 4. Inside-edge count ⇒ `2 * D_touch.length ≤ m - 3`!
  have htouch_in_ge : D_touch.length * (m - 1) ≤ (insideEdges S (pieceEdgeUnion D_touch)).card := by
    rw [insideEdges_pieceList_eq_sum S D_touch htouch_pw]
    have hstep : ∀ L : List (Piece G),
        (∀ a ∈ L, m - 1 ≤ (insideEdges S a.edgeSet).card) →
        L.length * (m - 1) ≤ (L.map (fun a => (insideEdges S a.edgeSet).card)).sum := by
      intro L; induction L with
      | nil => intro _; simp
      | cons a tl ih =>
        intro hall
        rw [List.length_cons, Nat.succ_mul, List.map_cons, List.sum_cons]
        have h1 := hall a List.mem_cons_self
        have h2 := ih (fun b hb => hall b (List.mem_cons_of_mem _ hb))
        omega
    refine hstep D_touch (fun a ha => ?_)
    cases a with
    | path P => rw [← hS_card]; exact (contigSubpath_counts (htouch_path_contig P ha)).1
    | cycle C => rw [← hS_card]; exact (contigArc_counts (htouch_cyc_contig C ha)).1
  have hin_all_ge : m + D_touch.length * (m - 1) ≤ (insideEdges S G.edgeSet).card := by
    have h1 : (insideEdges S (C₀.walk.toSubgraph.edgeSet ∪ pieceEdgeUnion D_touch)).card =
        (insideEdges S C₀.walk.toSubgraph.edgeSet).card + (insideEdges S (pieceEdgeUnion D_touch)).card :=
      insideEdges_union_disj S hC₀_disj_touch
    have h2 : (insideEdges S (C₀.walk.toSubgraph.edgeSet ∪ pieceEdgeUnion D_touch)).card ≤
        (insideEdges S G.edgeSet).card := by
      refine Finset.card_le_card (fun e he => ?_)
      simp only [insideEdges, Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
      exact ⟨by rw [← hcov_all]; exact Or.inl he.1, he.2⟩
    have h3 : m ≤ (insideEdges S C₀.walk.toSubgraph.edgeSet).card := by rw [← hS_card]; exact hC₀_in.2
    omega
  have h2r_le : 2 * D_touch.length ≤ m - 3 := by
    have hup := two_mul_insideEdges_le G S
    rw [hS_card] at hup
    have hmul : 2 * D_touch.length * (m - 1) = 2 * (D_touch.length * (m - 1)) := Nat.mul_assoc _ _ _
    exact two_mul_touch_le_sub_three hm3 (by omega)
  -- 5. Boundary count ⇒ `(crossEdges S G.edgeSet).card + 3 ≤ (S ∩ V_E).card` ⇒ `V_E ⊆ S` and `e_out ≤ 3`!
  have hD_T_out : ∀ a ∈ D_T, ∀ v ∈ pieceSupport a, v ∉ S := by
    intro a ha v hv hvS
    have hnt := (List.mem_filter.mp ha).2
    have hfalse : touchesS a = false := by simpa using hnt
    have htrue : touchesS a = true := decide_eq_true ⟨v, hv, hvS⟩
    rw [hfalse] at htrue; exact Bool.false_ne_true htrue
  have hcross_eq_touch : crossEdges S G.edgeSet = crossEdges S (pieceEdgeUnion D_touch) := by
    ext e
    simp only [crossEdges, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨heG, ⟨u, hue, huS⟩, ⟨v, hve, hv_notS⟩⟩
      rw [← hcov_all] at heG
      rcases heG with (hC₀ | ht) | hT
      · exfalso
        exact hv_notS (List.mem_toFinset.mpr (Walk.mem_support_of_mem_edges ((Walk.mem_edges_toSubgraph _).mp hC₀) hve))
      · exact ⟨ht, ⟨u, hue, huS⟩, ⟨v, hve, hv_notS⟩⟩
      · exfalso
        rcases Set.mem_iUnion₂.mp hT with ⟨a, ha, hea⟩
        exact hD_T_out a ha u (mem_support_of_mem_piece_edge hea hue) huS
    · rintro ⟨ht, h1, h2⟩
      exact ⟨by rw [← hcov_all]; exact Or.inl (Or.inr ht), h1, h2⟩
  have hbd_sum : (∑ v ∈ S, pieceEndCount D_touch v) + (crossEdges S G.edgeSet).card ≤ 2 * D_touch.length := by
    rw [sum_pieceEndCount_eq D_touch S, hcross_eq_touch, crossEdges_pieceList_eq_sum S D_touch htouch_pw]
    have hstep : ∀ L : List (Piece G),
        (∀ a ∈ L, (match a with
          | Piece.path P => (if P.fst ∈ S then 1 else 0) + (if P.snd ∈ S then 1 else 0)
          | Piece.cycle _ => 0) + (crossEdges S a.edgeSet).card ≤ 2) →
        (L.map (fun a => match a with
          | Piece.path P => (if P.fst ∈ S then 1 else 0) + (if P.snd ∈ S then 1 else 0)
          | Piece.cycle _ => 0)).sum +
        (L.map (fun a => (crossEdges S a.edgeSet).card)).sum ≤ 2 * L.length := by
      intro L; induction L with
      | nil => intro _; simp
      | cons a tl ih =>
        intro hall
        simp only [List.map_cons, List.sum_cons, List.length_cons]
        have h1 := hall a List.mem_cons_self
        have h2 := ih (fun b hb => hall b (List.mem_cons_of_mem _ hb))
        omega
    refine hstep D_touch (fun a ha => ?_)
    cases a with
    | path P => exact (contigSubpath_counts (htouch_path_contig P ha)).2
    | cycle C => simp only [zero_add]; exact (contigArc_counts (htouch_cyc_contig C ha)).2
  -- Every `v ∈ S` with `Odd (G.degree v)` has `1 ≤ pieceEndCount D_touch v`!
  have hodd_in_S_end : ∀ v ∈ S, Odd (G.degree v) → 1 ≤ pieceEndCount D_touch v := by
    intro v hvS hv_odd
    rw [← incDeg_graph_eq_degree G v, ← hcov_all,
      incDeg_union_disj (Set.disjoint_union_left.mpr ⟨hC₀_disj_T, htouch_disj_T⟩),
      incDeg_union_disj hC₀_disj_touch] at hv_odd
    have hDT_zero : incDeg (pieceEdgeUnion D_T) v = 0 := by
      rw [incDeg, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro e _ ⟨heT, hve⟩
      rcases Set.mem_iUnion₂.mp heT with ⟨a, ha, hea⟩
      exact hD_T_out a ha v (mem_support_of_mem_piece_edge hea hve) hvS
    have hC₀_ev : Even (incDeg C₀.walk.toSubgraph.edgeSet v) := incDeg_cycle_even C₀ v
    have htouch_odd : Odd (incDeg (pieceEdgeUnion D_touch) v) := by
      rw [hDT_zero, add_zero] at hv_odd
      rcases hC₀_ev with ⟨a, ha⟩; rcases hv_odd with ⟨b, hb⟩
      exact ⟨b - a, by omega⟩
    exact pieceEndCount_pos_of_odd_incDeg D_touch htouch_pw v htouch_odd
  have hSO_le : (S.filter (fun v => Odd (G.degree v))).card ≤ ∑ v ∈ S, pieceEndCount D_touch v := by
    calc (S.filter (fun v => Odd (G.degree v))).card
        = ∑ _v ∈ S.filter (fun v => Odd (G.degree v)), 1 := by simp
      _ ≤ ∑ v ∈ S.filter (fun v => Odd (G.degree v)), pieceEndCount D_touch v :=
          Finset.sum_le_sum (fun v hv => hodd_in_S_end v (Finset.mem_filter.mp hv).1 (Finset.mem_filter.mp hv).2)
      _ ≤ ∑ v ∈ S, pieceEndCount D_touch v :=
          Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
  have hSE_add_SO : (S ∩ C1OrderedEvenMatching.evenVerts G).card +
      (S.filter (fun v => Odd (G.degree v))).card = m := by
    have h1 := Finset.card_filter_add_card_filter_not (s := S) (p := fun v => Even (G.degree v))
    have hEq1 : S.filter (fun v => Even (G.degree v)) = S ∩ C1OrderedEvenMatching.evenVerts G := by
      ext v; simp [C1OrderedEvenMatching.evenVerts]
    have hEq2 : S.filter (fun v => ¬Even (G.degree v)) = S.filter (fun v => Odd (G.degree v)) := by
      ext v; simp [Nat.not_even_iff_odd]
    rw [hEq1, hEq2, hS_card] at h1; exact h1
  have heout_ineq : (crossEdges S G.edgeSet).card + 3 ≤ (S ∩ C1OrderedEvenMatching.evenVerts G).card := by
    omega
  obtain ⟨hVE_sub_S, heout_le3⟩ := eout_forces_VE_subset G hK6 S heout_ineq
  -- 6. Complement `T := Sᶜ` has `t = n - m`, `T ⊆ V_O`, and `2 * D_T.length ≥ t + 1`!
  let Tsub := {v : V // v ∉ S}
  have ht_card : Fintype.card Tsub + m = Fintype.card V := by
    have h1 : Fintype.card Tsub = Sᶜ.card := by
      change Fintype.card {v : V // v ∉ S} = Sᶜ.card
      rw [← Fintype.card_coe]; exact Fintype.card_congr (Equiv.subtypeEquivRight (fun v => by simp))
    rw [h1, Finset.card_compl, hS_card]
    have hm_le : m ≤ Fintype.card V := by rw [← hS_card]; exact Finset.card_le_univ S
    omega
  have hDT_ge : Fintype.card Tsub + 1 ≤ 2 * D_T.length := by
    change D_touch.length + D_T.length = D_rem.length at hlen_part
    rcases heven with ⟨r, hr⟩
    omega
  -- 7. Define `G_T` on `Tsub` and bound `(evenVerts G_T).card ≤ e_out ≤ 3`!
  let G_T : SimpleGraph Tsub :=
    { Adj := fun u v => s(u.1, v.1) ∈ pieceEdgeUnion D_T
      symm := ⟨fun u v h => by rwa [Sym2.eq_swap]⟩
      loopless := ⟨fun u h => G.loopless.irrefl u.1 (show s(u.1, u.1) ∈ G.edgeSet by
        rw [← hcov_all]; exact Or.inr h)⟩ }
  have hGT_adj : ∀ u v : Tsub, G_T.Adj u v ↔ s(u.1, v.1) ∈ pieceEdgeUnion D_T := fun _ _ => Iff.rfl
  have hGT_sub_G : ∀ u v : Tsub, G_T.Adj u v → G.Adj u.1 v.1 := fun u v h =>
    show s(u.1, v.1) ∈ G.edgeSet by rw [← hcov_all]; exact Or.inr h
  have hGT_edge_eq : ∀ e : Sym2 V, e ∈ pieceEdgeUnion D_T ↔
      ∃ u v : Tsub, G_T.Adj u v ∧ e = s(u.1, v.1) := by
    intro e; constructor
    · intro he; rcases Set.mem_iUnion₂.mp he with ⟨a, ha, hea⟩
      induction e using Sym2.ind with
      | _ p q =>
        exact ⟨⟨p, hD_T_out a ha p (mem_support_of_mem_piece_edge hea (by simp))⟩,
          ⟨q, hD_T_out a ha q (mem_support_of_mem_piece_edge hea (by simp))⟩, he, rfl⟩
    · rintro ⟨u, v, huv, rfl⟩; exact huv
  have hGT_deg_eq : ∀ u : Tsub, G_T.degree u = incDeg (pieceEdgeUnion D_T) u.1 := by
    intro u; rw [← incDeg_graph_eq_degree G_T u]
    simp only [incDeg]
    refine Finset.card_bij (fun e _ => Sym2.map Subtype.val e) ?_ ?_ ?_
    · intro e he; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
      induction e using Sym2.ind with
      | _ a b =>
        simp only [Sym2.map_mk]
        exact ⟨he.1, by simp only [Sym2.mem_iff] at he ⊢; rcases he.2 with rfl | rfl <;> simp⟩
    · intro e₁ _ e₂ _ hEq; exact Sym2.map.injective Subtype.val_injective hEq
    · intro e he; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
      obtain ⟨a, b, hab, rfl⟩ := (hGT_edge_eq e).mp he.1
      refine ⟨s(a, b), ?_, by simp⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, SimpleGraph.mem_edgeSet]
      refine ⟨hab, ?_⟩; simp only [Sym2.mem_iff] at he ⊢
      rcases he.2 with h | h; exact Or.inl (Subtype.ext h); exact Or.inr (Subtype.ext h)
  -- For every `u : Tsub`, `Odd (G.degree u.1)`, so `Even (G_T.degree u)` ⇒ `1 ≤ pieceEndCount D_touch u.1`!
  have hGT_ev_end : ∀ u : Tsub, Even (G_T.degree u) → 1 ≤ pieceEndCount D_touch u.1 := by
    intro u hu_ev
    have hu_odd_G : Odd (G.degree u.1) := by
      rw [← Nat.not_even_iff_odd]; intro hev
      exact u.2 (hVE_sub_S (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hev⟩))
    rw [← incDeg_graph_eq_degree G u.1, ← hcov_all,
      incDeg_union_disj (Set.disjoint_union_left.mpr ⟨hC₀_disj_T, htouch_disj_T⟩),
      incDeg_union_disj hC₀_disj_touch] at hu_odd_G
    have hC₀_ev : Even (incDeg C₀.walk.toSubgraph.edgeSet u.1) := incDeg_cycle_even C₀ u.1
    rw [hGT_deg_eq u] at hu_ev
    have htouch_odd : Odd (incDeg (pieceEdgeUnion D_touch) u.1) := by
      rcases hC₀_ev with ⟨a, ha⟩; rcases hu_ev with ⟨b, hb⟩; rcases hu_odd_G with ⟨c, hc⟩
      exact ⟨c - a - b, by omega⟩
    exact pieceEndCount_pos_of_odd_incDeg D_touch htouch_pw u.1 htouch_odd
  -- Total endpoints of `D_touch` in `Sᶜ` is at most `(crossEdges S G.edgeSet).card ≤ 3`!
  have hout_ends_le_eout : ∑ v ∈ Sᶜ, pieceEndCount D_touch v ≤ (crossEdges S G.edgeSet).card := by
    rw [sum_pieceEndCount_eq D_touch Sᶜ, hcross_eq_touch, crossEdges_pieceList_eq_sum S D_touch htouch_pw]
    have hstep : ∀ L : List (Piece G),
        (∀ a ∈ L, (match a with
          | Piece.path P => (if P.fst ∈ Sᶜ then 1 else 0) + (if P.snd ∈ Sᶜ then 1 else 0)
          | Piece.cycle _ => 0) ≤ (crossEdges S a.edgeSet).card) →
        (L.map (fun a => match a with
          | Piece.path P => (if P.fst ∈ Sᶜ then 1 else 0) + (if P.snd ∈ Sᶜ then 1 else 0)
          | Piece.cycle _ => 0)).sum ≤ (L.map (fun a => (crossEdges S a.edgeSet).card)).sum := by
      intro L; induction L with
      | nil => intro _; simp
      | cons a tl ih =>
        intro hall; simp only [List.map_cons, List.sum_cons]
        have h1 := hall a List.mem_cons_self
        have h2 := ih (fun b hb => hall b (List.mem_cons_of_mem _ hb))
        omega
    refine hstep D_touch (fun a ha => ?_)
    cases a with
    | cycle C => simp
    | path P =>
      simpa only [Finset.mem_compl, Piece.edgeSet, Piece.toSubgraph] using
        contigSubpath_out_ends_le_cross (htouch_path_contig P ha)
  have hGT_ev_le : (C1OrderedEvenMatching.evenVerts G_T).card ≤ (crossEdges S G.edgeSet).card := by
    have h1 : (C1OrderedEvenMatching.evenVerts G_T).card ≤
        ∑ u ∈ C1OrderedEvenMatching.evenVerts G_T, pieceEndCount D_touch u.1 := by
      calc (C1OrderedEvenMatching.evenVerts G_T).card
          = ∑ _u ∈ C1OrderedEvenMatching.evenVerts G_T, 1 := by simp
        _ ≤ ∑ u ∈ C1OrderedEvenMatching.evenVerts G_T, pieceEndCount D_touch u.1 :=
            Finset.sum_le_sum (fun u hu => hGT_ev_end u (Finset.mem_filter.mp hu).2)
    have h2 : ∑ u ∈ C1OrderedEvenMatching.evenVerts G_T, pieceEndCount D_touch u.1 ≤
        ∑ v ∈ Sᶜ, pieceEndCount D_touch v := by
      let f : Tsub → V := Subtype.val
      have himg : (C1OrderedEvenMatching.evenVerts G_T).image f ⊆ Sᶜ := by
        intro v hv; rw [Finset.mem_image] at hv; rcases hv with ⟨u, _, rfl⟩
        exact Finset.mem_compl.mpr u.2
      calc ∑ u ∈ C1OrderedEvenMatching.evenVerts G_T, pieceEndCount D_touch (f u)
          = ∑ v ∈ (C1OrderedEvenMatching.evenVerts G_T).image f, pieceEndCount D_touch v :=
            (Finset.sum_image (fun a _ b _ h => Subtype.val_injective h)).symm
        _ ≤ ∑ v ∈ Sᶜ, pieceEndCount D_touch v := Finset.sum_le_sum_of_subset himg
    omega
  -- Helper: replace `D_T` by any shorter path list `L₀` covering `G_T` ⇒ instant contradiction!
  have hkill_DT : ∀ (L₀ : List (PathPiece G_T)),
      IsPathListDecomp G_T L₀ → L₀.length < D_T.length → False := by
    intro L₀ hL₀ hlt
    let L_G := liftPathsFromSub hGT_sub_G L₀
    obtain ⟨hLG_len, hLG_disj, hLG_edge⟩ := liftPathsFromSub_props hGT_sub_G L₀ hL₀
    have hLG_eq : edgeUnion L_G = pieceEdgeUnion D_T := by
      rw [hLG_edge]; ext e; exact (hGT_edge_eq e).symm
    let D' := (Piece.cycle C₀ :: D_touch) ++ L_G.map Piece.path
    have hD'_pw : PiecePairwiseDisj D' := by
      refine piecePairwiseDisj_append ?_ (piecePairwiseDisj_map_path hLG_disj) ?_
      · rw [PiecePairwiseDisj, List.pairwise_cons]
        exact ⟨fun a ha => Disjoint.mono_right (fun e he => Set.mem_iUnion₂.mpr ⟨a, ha, he⟩) hC₀_disj_touch,
          htouch_pw⟩
      · rw [pieceEdgeUnion_map_path, hLG_eq]
        have hun : pieceEdgeUnion (Piece.cycle C₀ :: D_touch) =
            C₀.walk.toSubgraph.edgeSet ∪ pieceEdgeUnion D_touch := by
          ext e; simp [pieceEdgeUnion, Piece.edgeSet, Piece.toSubgraph]
        rw [hun, Set.disjoint_union_left]
        exact ⟨hC₀_disj_T, htouch_disj_T⟩
    have hD'_un : pieceEdgeUnion D' = G.edgeSet := by
      rw [pieceEdgeUnion_append, pieceEdgeUnion_map_path, hLG_eq]
      have hun : pieceEdgeUnion (Piece.cycle C₀ :: D_touch) =
          C₀.walk.toSubgraph.edgeSet ∪ pieceEdgeUnion D_touch := by
        ext e; simp [pieceEdgeUnion, Piece.edgeSet, Piece.toSubgraph]
      rw [hun, hcov_all]
    have hD'_len : D'.length < Fintype.card V / 2 := by
      change ((Piece.cycle C₀ :: D_touch) ++ L_G.map Piece.path).length < Fintype.card V / 2
      rw [List.length_append, List.length_cons, List.length_map]
      change L_G.length = L₀.length at hLG_len
      omega
    have hD'_cyc : cycleCount D' ≤ cycleCount D := by
      rw [cycleCount_append, cycleCount_map_path, add_zero, cycleCount_cons_cycle]; omega
    exact min_cycle_no_strictly_shorter_same_cycles hmin hpos ⟨hD'_pw, hD'_un⟩ hD'_len hD'_cyc
  -- 8. Case split on `(Fintype.card Tsub + 1) / 2 < D_T.length` vs `D_T.length = q + 1` (odd `t`)!
  by_cases hgt : (Fintype.card Tsub + 1) / 2 < D_T.length
  · obtain ⟨L₀, hcl₀, hlen₀⟩ := clean_of_g_le_five_uncond G_T (by omega)
    exact hkill_DT L₀ hcl₀.1 (lt_of_le_of_lt hlen₀ hgt)
  · -- Here `2 * D_T.length ≥ t + 1` AND `D_T.length ≤ (t + 1) / 2` ⇒ `t` is ODD and `D_T.length = t / 2 + 1`!
    have hDT_eq : Fintype.card Tsub / 2 + 1 = D_T.length := by omega
    by_cases hfor : C1LocalPivot.IsEvenForest G_T
    · obtain ⟨L₀, hcl₀, hlen₀⟩ := pyber_1996_clean G_T hfor
      exact hkill_DT L₀ hcl₀.1 (by omega)
    · -- `¬IsEvenForest G_T` and `(evenVerts G_T).card ≤ 3` ⇒ `G_T[V_E] = K₃` on `{y₁, y₂, y₃}`!
      obtain ⟨y₁, y₂, y₃, h12, h13, h23, hev_GT, hadj12, _, hadj13⟩ :=
        non_evenForest_card_le_three G_T (by omega) hfor
      have hcard3_GT : (C1OrderedEvenMatching.evenVerts G_T).card = 3 := by
        rw [hev_GT]; simp [Finset.card_insert_of_notMem, h12, h13, h23]
      -- Equality in `3 = |evenVerts G_T| ≤ ∑_{v ∈ Sᶜ} pieceEndCount D_touch v ≤ e_out ≤ 3`
      -- forces `pieceEndCount D_touch v = 0` for every `v ∈ Sᶜ \ {y₁.1, y₂.1, y₃.1}`!
      have h12v : y₁.1 ≠ y₂.1 := fun h => h12 (Subtype.ext h)
      have h13v : y₁.1 ≠ y₃.1 := fun h => h13 (Subtype.ext h)
      have h23v : y₂.1 ≠ y₃.1 := fun h => h23 (Subtype.ext h)
      have h3_sub : ({y₁.1, y₂.1, y₃.1} : Finset V) ⊆ Sᶜ := by
        intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl | rfl <;> simp [y₁.2, y₂.2, y₃.2]
      have hsum3_ge : 3 ≤ ∑ v ∈ ({y₁.1, y₂.1, y₃.1} : Finset V), pieceEndCount D_touch v := by
        have h1 := hGT_ev_end y₁ (by have : y₁ ∈ C1OrderedEvenMatching.evenVerts G_T := by rw [hev_GT]; simp
                                     exact (Finset.mem_filter.mp this).2)
        have h2 := hGT_ev_end y₂ (by have : y₂ ∈ C1OrderedEvenMatching.evenVerts G_T := by rw [hev_GT]; simp
                                     exact (Finset.mem_filter.mp this).2)
        have h3 := hGT_ev_end y₃ (by have : y₃ ∈ C1OrderedEvenMatching.evenVerts G_T := by rw [hev_GT]; simp
                                     exact (Finset.mem_filter.mp this).2)
        rw [Finset.sum_insert (by simp [h12v, h13v]), Finset.sum_insert (by simp [h23v]),
          Finset.sum_singleton]
        omega
      have hall_ends : ∀ P : PathPiece G, Piece.path P ∈ D_touch →
          (P.fst ∉ S → P.fst ∈ ({y₁.1, y₂.1, y₃.1} : Finset V)) ∧
          (P.snd ∉ S → P.snd ∈ ({y₁.1, y₂.1, y₃.1} : Finset V)) := by
        have hzero_out : ∀ v ∈ Sᶜ, v ∉ ({y₁.1, y₂.1, y₃.1} : Finset V) → pieceEndCount D_touch v = 0 := by
          intro v hvS hv3
          have hsub_add : insert v ({y₁.1, y₂.1, y₃.1} : Finset V) ⊆ Sᶜ :=
            Finset.insert_subset_iff.mpr ⟨hvS, h3_sub⟩
          have hle_sum : ∑ w ∈ insert v ({y₁.1, y₂.1, y₃.1} : Finset V), pieceEndCount D_touch w ≤
              ∑ w ∈ Sᶜ, pieceEndCount D_touch w := Finset.sum_le_sum_of_subset hsub_add
          rw [Finset.sum_insert hv3] at hle_sum
          omega
        intro P hP
        refine ⟨fun hf => ?_, fun hs => ?_⟩
        · by_contra hnot
          have hpos_v := pieceEndCount_pos_of_mem D_touch P.fst hP (Or.inl rfl)
          have hz := hzero_out P.fst (Finset.mem_compl.mpr hf) hnot; omega
        · by_contra hnot
          have hpos_v := pieceEndCount_pos_of_mem D_touch P.snd hP (Or.inr rfl)
          have hz := hzero_out P.snd (Finset.mem_compl.mpr hs) hnot; omega
      have hex_Q₁ : ∃ idx : Fin D_touch.length, ∃ Q₁ : PathPiece G,
          D_touch[idx.val] = Piece.path Q₁ ∧ (y₁.1 = Q₁.fst ∨ y₁.1 = Q₁.snd) := by
        have hy1_odd : Odd (incDeg (pieceEdgeUnion D_touch) y₁.1) := by
          have hy1_ev_GT : Even (G_T.degree y₁) := by
            have : y₁ ∈ C1OrderedEvenMatching.evenVerts G_T := by rw [hev_GT]; simp
            exact (Finset.mem_filter.mp this).2
          have hy1_odd_G : Odd (G.degree y₁.1) := by
            rw [← Nat.not_even_iff_odd]; intro hev
            exact y₁.2 (hVE_sub_S (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hev⟩))
          rw [← incDeg_graph_eq_degree G y₁.1, ← hcov_all,
            incDeg_union_disj (Set.disjoint_union_left.mpr ⟨hC₀_disj_T, htouch_disj_T⟩),
            incDeg_union_disj hC₀_disj_touch] at hy1_odd_G
          have hC₀_ev := incDeg_cycle_even C₀ y₁.1
          rw [hGT_deg_eq y₁] at hy1_ev_GT
          rcases hC₀_ev with ⟨a, ha⟩; rcases hy1_ev_GT with ⟨b, hb⟩; rcases hy1_odd_G with ⟨c, hc⟩
          exact ⟨c - a - b, by omega⟩
        obtain ⟨Q₁, hQ₁_mem, hy1_end⟩ := exists_path_end_of_odd_incDeg D_touch htouch_pw y₁.1 hy1_odd
        rw [List.mem_iff_getElem] at hQ₁_mem
        rcases hQ₁_mem with ⟨k, hk, hget⟩
        exact ⟨⟨k, hk⟩, Q₁, hget, hy1_end⟩
      exact kill_odd_T_K3 G hmin hpos C₀ D_touch D_T hC₀_disj_touch hC₀_disj_T htouch_disj_T
        htouch_pw hcov_all (by omega) (by omega) S rfl hD_T_out htouch_path_contig G_T hGT_adj
        hDT_eq y₁ y₂ y₃ h12 h13 h23 hev_GT hadj12 hadj13 hall_ends hex_Q₁

/-- **Complete `K₆ / K₆ - e` Closure Under Local 2-Piece Splitting (`erdos_583_of_K6_or_K6e_of_split`):**
For EVERY graph `G` (ALL `n`, ALL `Δ`) with `IsK6Even G ∨ IsK6MinusEEven G`, if `PCSplitHyp G` and
`CCSplitHyp G` hold, then `G` decomposes into at most `⌈n / 2⌉₊` simple paths! -/
theorem erdos_583_of_K6_or_K6e_of_split {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hK6 : IsK6Even G ∨ IsK6MinusEEven G)
    (hPC : PCSplitHyp G) (hCC : CCSplitHyp G) :
    ∃ D : Finset G.Subgraph,
      (∀ H ∈ D, Erdos583.IsPathSubgraph H) ∧
      IsDecomposition G D ∧
      D.card ≤ ⌈(Fintype.card V : ℚ) / 2⌉₊ := by
  obtain ⟨D, hmin⟩ := exists_min_cycle_lovasz_decomp G (Fintype.card V / 2) le_rfl
  have hcyc0 : cycleCount D = 0 := by
    by_contra hne
    exact min_cycle_K6_K6e_contradiction G hK6 hPC hCC hmin (Nat.pos_of_ne_zero hne)
  -- Convert zero-cycle `List (Piece G)` into `List (PathPiece G)`!
  have htoPaths : ∀ (L : List (Piece G)), PiecePairwiseDisj L → cycleCount L = 0 →
      ∃ LP : List (PathPiece G), PairwiseEdgeDisj LP ∧ edgeUnion LP = pieceEdgeUnion L ∧
        LP.length = L.length := by
    intro L; induction L with
    | nil =>
      intro _ _
      exact ⟨[], List.Pairwise.nil, by ext e; simp [edgeUnion, pieceEdgeUnion], rfl⟩
    | cons a tl ih =>
      intro hL hcyc
      cases a with
      | cycle C => rw [cycleCount_cons_cycle] at hcyc; omega
      | path P =>
        rw [PiecePairwiseDisj, List.pairwise_cons] at hL
        rw [cycleCount_cons_path] at hcyc
        obtain ⟨LP, hLP_disj, hLP_un, hLP_len⟩ := ih hL.2 hcyc
        refine ⟨P :: LP, ?_, ?_, by simp [hLP_len]⟩
        · rw [PairwiseEdgeDisj, List.pairwise_cons]
          refine ⟨fun Q hQ => ?_, hLP_disj⟩
          rw [Set.disjoint_left]; intro e h1 h2
          have hm : e ∈ pieceEdgeUnion tl := by
            rw [← hLP_un]; exact Set.mem_iUnion₂.mpr ⟨Q, hQ, h2⟩
          rcases Set.mem_iUnion₂.mp hm with ⟨b, hb, heb⟩
          exact Set.disjoint_left.mp (hL.1 b hb) h1 heb
        · ext e; simp only [edgeUnion, pieceEdgeUnion, List.mem_cons, Set.mem_iUnion, exists_prop]
          constructor
          · rintro ⟨Q, rfl | hQ, heQ⟩
            · exact ⟨Piece.path Q, Or.inl rfl, heQ⟩
            · have hm : e ∈ pieceEdgeUnion tl := by
                rw [← hLP_un]; exact Set.mem_iUnion₂.mpr ⟨Q, hQ, heQ⟩
              rcases Set.mem_iUnion₂.mp hm with ⟨b, hb, heb⟩
              exact ⟨b, Or.inr hb, heb⟩
          · rintro ⟨b, rfl | hb, heb⟩
            · exact ⟨P, Or.inl rfl, heb⟩
            · have hm : e ∈ edgeUnion LP := by
                rw [hLP_un]; exact Set.mem_iUnion₂.mpr ⟨b, hb, heb⟩
              rcases Set.mem_iUnion₂.mp hm with ⟨Q, hQ, heQ⟩
              exact ⟨Q, Or.inr hQ, heQ⟩
  obtain ⟨LP, hLP_disj, hLP_un, hLP_len⟩ := htoPaths D hmin.decomp.1 hcyc0
  have hdec : IsPathListDecomp G LP := ⟨hLP_disj, hLP_un.trans hmin.decomp.2⟩
  obtain ⟨Dfin, hP, hD, hcard⟩ := hdec.toFinset_decomp
  refine ⟨Dfin, hP, hD, ?_⟩
  rw [ceil_div_two_eq]
  have := hmin.len_le
  omega

/-- **Complete 156/156 ALL-`Δ` `g ≤ 6` Reduction Theorem (`erdos_583_of_g_le_six_of_split`):**
Snaps our `K₆ / K₆ - e` closure directly onto `C6UncondG6.erdos_583_of_g_le_six_except_K6_K6e`
(which unconditionally closes 154/156 topologies for ALL `n`, ALL `Δ`), isolating ALL remaining
`g ≤ 6` graphs solely to the two local 2-piece splitting properties (`PCSplitHyp G`, `CCSplitHyp G`)! -/
theorem erdos_583_of_g_le_six_of_split {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hconn : G.Connected)
    (hg6 : (C1OrderedEvenMatching.evenVerts G).card ≤ 6)
    (hPC : PCSplitHyp G) (hCC : CCSplitHyp G) :
    ∃ D : Finset G.Subgraph,
      (∀ H ∈ D, Erdos583.IsPathSubgraph H) ∧
      IsDecomposition G D ∧
      D.card ≤ ⌈(Fintype.card V : ℚ) / 2⌉₊ := by
  by_cases hK6 : IsK6Even G
  · exact erdos_583_of_K6_or_K6e_of_split G (Or.inl hK6) hPC hCC
  · by_cases hK6e : IsK6MinusEEven G
    · exact erdos_583_of_K6_or_K6e_of_split G (Or.inr hK6e) hPC hCC
    · exact erdos_583_of_g_le_six_except_K6_K6e G hconn hg6 hK6 hK6e

end Section3

end Erdos583.T2ExtremalLovaszAndG6
