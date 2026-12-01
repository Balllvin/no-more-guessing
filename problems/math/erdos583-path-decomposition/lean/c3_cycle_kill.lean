import C5BlockReduction
import C6LovaszBase

/-!
# Erdős Problem 583 — Local Cycle-Killing Switches (`S1, S3, S4, S5`) with Exact `endCount` Tracking (Coworker 3)

Proves (zero `sorry`, zero warnings, standard axioms `[propext, Classical.choice, Quot.sound]`):
1. `cycle_split_edge`: Opening a simple cycle `c` at any edge `s(x, x₁) ∈ c.edges` produces a
   simple path `q : G.Walk x₁ x` with `q.toSubgraph.edgeSet = c.toSubgraph.edgeSet \ {s(x, x₁)}`
   and `q.support ↔ c.support`.
2. `exists_first_hit`: Whenever a walk `p` intersects a set `S`, there is a first vertex
   `x ∈ p.support ∩ S` such that `(p.takeUntil x hx).support ∩ S = {x}`.
3. **`S1` (`cycle_path_first_hit_split`)**: Given a simple path `P : a ⇝ b`, edge-disjoint cycle
   `c`, first hit `x ∈ P.walk.support ∩ c.support`, and `s(x, x₁) ∈ c.edges` with
   `x₁ ∉ (P.walk.dropUntil x hx).support`, replaces `{P, c}` by two edge-disjoint simple paths
   `P₁, P₂` with `edgeUnion [P₁, P₂] = P.edgeSet ∪ c.edgeSet` and
   `endCount [P₁, P₂] v = endCount [P] v + (if v = x₁ then 2 else 0)`.
4. **`S3` (`two_cycles_touch_split`)**: Given two edge-disjoint cycles `c₁, c₂` sharing `u` with
   `s(u, v₁) ∈ c₁.edges`, `v₁ ∉ c₂.support`, and `s(u, v₂) ∈ c₂.edges`, `v₂ ∉ c₁.support`,
   replaces `{c₁, c₂}` by two edge-disjoint simple paths `P₁, P₂` with
   `edgeUnion [P₁, P₂] = c₁.edgeSet ∪ c₂.edgeSet` and
   `endCount [P₁, P₂] v = (if v = v₁ then 2 else 0) + (if v = v₂ then 2 else 0)`.
5. **`S4` (`cycle_path_endpoint_posa`)**: Given `P : a ⇝ b`, edge-disjoint cycle `c`,
   `a ∈ c.support`, `s(a, v₁) ∈ c.edges`, `v₁ ∈ P.walk.support`, where the neighbor `w` of `v₁`
   toward `a` on `P` satisfies `w ∉ c.support`, replaces `{P, c}` by two edge-disjoint simple
   paths `P₁, P₂` with `edgeUnion [P₁, P₂] = P.edgeSet ∪ c.edgeSet` and
   `endCount [P₁, P₂] v = endCount [P] v + (if v = w then 2 else 0)`.
-/

set_option linter.style.moduleDocstring false

open SimpleGraph Erdos583.C6Api Erdos583.C6Lovasz Erdos583.C5BlockReduction

namespace Erdos583.C3CycleKill

/-! ## 0. Core Walk & Cycle Opening Helpers -/

/-- In a simple path `Walk.cons h p'` starting at `a`, the unique edge of the path incident to `a`
is `s(a, b)`. -/
private lemma eq_of_mem_edges_cons_isPath {V : Type*} {G : SimpleGraph V}
    {a b c : V} {h : G.Adj a b} {p' : G.Walk b c}
    (hp : (Walk.cons h p').IsPath) {z : V} (hz : s(a, z) ∈ (Walk.cons h p').edges) :
    z = b := by
  rw [Walk.edges_cons, List.mem_cons] at hz
  rcases hz with heq | hmem
  · simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at heq
    rcases heq with ⟨_, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact absurd rfl h.ne
  · exfalso
    have ha_supp : a ∈ p'.support := Walk.fst_mem_support_of_mem_edges p' hmem
    have hnd := hp.support_nodup
    rw [Walk.support_cons, List.nodup_cons] at hnd
    exact hnd.1 ha_supp

/-- Helper: concat of a simple path `p : a ⇝ u` with edge `u - v` where `v ∉ p.support` is a simple path. -/
private lemma isPath_concat_of_notMem {V : Type*} {G : SimpleGraph V} {a u v : V}
    {p : G.Walk a u} (hp : p.IsPath) (huv : G.Adj u v) (hv : v ∉ p.support) :
    (p.concat huv).IsPath := by
  refine Walk.IsPath.mk' ?_
  rw [Walk.support_concat, List.nodup_append]
  refine ⟨hp.support_nodup, List.nodup_singleton _, fun x hx y hy hxy => ?_⟩
  simp only [List.mem_singleton] at hy
  subst hy; subst hxy
  exact hv hx

/-- **Cycle Edge-Opening Lemma:** Given any simple cycle `c : G.Walk v₀ v₀` and any edge
`s(x, x₁) ∈ c.edges`, removing `s(x, x₁)` from `c` leaves a simple path `q : G.Walk x₁ x` with
`G.Adj x x₁`, `s(x, x₁) ∉ q.edges`, `q.toSubgraph.edgeSet = c.toSubgraph.edgeSet \ {s(x, x₁)}`,
and `∀ u, u ∈ q.support ↔ u ∈ c.support`. -/
theorem cycle_split_edge {V : Type*} [DecidableEq V] {G : SimpleGraph V} {v₀ x x₁ : V}
    (c : G.Walk v₀ v₀) (hc : c.IsCycle) (he : s(x, x₁) ∈ c.edges) :
    ∃ (_h_adj : G.Adj x x₁) (q : G.Walk x₁ x),
      q.IsPath ∧
      s(x, x₁) ∉ q.edges ∧
      q.toSubgraph.edgeSet = c.toSubgraph.edgeSet \ {s(x, x₁)} ∧
      (∀ u : V, u ∈ q.support ↔ u ∈ c.support) := by
  have hx_supp : x ∈ c.support := Walk.fst_mem_support_of_mem_edges c he
  let c₁ : G.Walk x x := c.rotate x hx_supp
  have hc₁ : c₁.IsCycle := hc.rotate hx_supp
  have hc₁_edge_eq : c₁.toSubgraph.edgeSet = c.toSubgraph.edgeSet :=
    congrArg Subgraph.edgeSet (Walk.toSubgraph_rotate c hx_supp)
  have hc₁_supp_iff : ∀ u : V, u ∈ c₁.support ↔ u ∈ c.support :=
    fun u => Walk.mem_support_rotate_iff c x hx_supp
  have he₁ : s(x, x₁) ∈ c₁.edges := by
    rw [← Walk.mem_edges_toSubgraph, hc₁_edge_eq, Walk.mem_edges_toSubgraph]; exact he
  cases hcons : c₁ with
  | nil => exact absurd (hcons ▸ hc₁) Walk.not_isCycle_nil
  | @cons _ y _ hxy p =>
    have hiff := (Walk.cons_isCycle_iff p hxy).mp (hcons ▸ hc₁)
    have hp : p.IsPath := hiff.1
    have hxy_not_p : s(x, y) ∉ p.edges := hiff.2
    rw [hcons, Walk.edges_cons, List.mem_cons] at he₁
    rcases he₁ with h_eq | h_in_p
    · -- `s(x, x₁) = s(x, y)` ⇒ `x₁ = y`!
      have hx₁y : x₁ = y := by
        simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at h_eq
        rcases h_eq with ⟨_, rfl⟩ | ⟨rfl, rfl⟩
        · rfl
        · exact absurd rfl hxy.ne
      subst hx₁y
      refine ⟨hxy, p, hp, hxy_not_p, ?_, ?_⟩
      · rw [← hc₁_edge_eq, hcons]
        ext e
        simp only [Walk.mem_edges_toSubgraph, Walk.edges_cons, List.mem_cons, Set.mem_sdiff,
          Set.mem_singleton_iff]
        constructor
        · intro hm
          exact ⟨Or.inr hm, fun h => hxy_not_p (h ▸ hm)⟩
        · rintro ⟨rfl | hm, hne⟩
          · exact absurd rfl hne
          · exact hm
      · intro u
        rw [← hc₁_supp_iff u, hcons, Walk.support_cons, List.mem_cons]
        exact ⟨Or.inr, fun h => h.elim (fun hux => hux ▸ Walk.end_mem_support p) id⟩
    · -- `s(x, x₁) ∈ p.edges`: open `c₁.reverse` instead!
      have hrev_cyc : c₁.reverse.IsCycle := hc₁.reverse
      cases hrev : c₁.reverse with
      | nil => exact absurd (hrev ▸ hrev_cyc) Walk.not_isCycle_nil
      | @cons _ z _ hxz q =>
        have hrev_iff := (Walk.cons_isCycle_iff q hxz).mp (hrev ▸ hrev_cyc)
        have hq : q.IsPath := hrev_iff.1
        have hxz_not_q : s(x, z) ∉ q.edges := hrev_iff.2
        -- Notice `p.reverse` starts with edge `s(x, z)`, so `s(x, x₁) ∈ p.edges` forces `x₁ = z`!
        have hp_rev : p.reverse.IsPath := hp.reverse
        have h_in_prev : s(x, x₁) ∈ p.reverse.edges := by
          rw [Walk.edges_reverse, List.mem_reverse]; exact h_in_p
        have hlen_p : 1 ≤ p.length := by
          cases hp0 : p with
          | nil => rw [hp0, Walk.edges_nil] at h_in_p; simp at h_in_p
          | cons _ _ => simp
        cases hprev : p.reverse with
        | nil =>
          have := congrArg Walk.length hprev
          simp only [Walk.length_reverse, Walk.length_nil] at this; omega
        | @cons _ z' _ hxz' p' =>
          have hx₁z' : x₁ = z' := eq_of_mem_edges_cons_isPath (hprev ▸ hp_rev) (hprev ▸ h_in_prev)
          -- Also `z' = z`: `c₁.reverse = (Walk.cons hxy p).reverse = p.reverse.concat hxy.symm`!
          have hz'z : z' = z := by
            have h1 : c₁.reverse = (Walk.cons hxy p).reverse := congrArg Walk.reverse hcons
            rw [Walk.reverse_cons, hprev, Walk.cons_append] at h1
            rw [hrev] at h1
            have := congrArg (fun w => w.support[1]?) h1
            simp at this
            exact this.symm
          subst hx₁z'; subst hz'z
          have hc₁_rev_edge : c₁.reverse.toSubgraph.edgeSet = c.toSubgraph.edgeSet := by
            rw [Walk.toSubgraph_reverse, hc₁_edge_eq]
          have hc₁_rev_supp : ∀ u, u ∈ c₁.reverse.support ↔ u ∈ c.support := fun u => by
            rw [Walk.support_reverse, List.mem_reverse, hc₁_supp_iff]
          refine ⟨hxz, q, hq, hxz_not_q, ?_, ?_⟩
          · rw [← hc₁_rev_edge, hrev]
            ext e
            simp only [Walk.mem_edges_toSubgraph, Walk.edges_cons, List.mem_cons, Set.mem_sdiff,
              Set.mem_singleton_iff]
            constructor
            · intro hm
              exact ⟨Or.inr hm, fun h => hxz_not_q (h ▸ hm)⟩
            · rintro ⟨rfl | hm, hne⟩
              · exact absurd rfl hne
              · exact hm
          · intro u
            rw [← hc₁_rev_supp u, hrev, Walk.support_cons, List.mem_cons]
            exact ⟨Or.inr, fun h => h.elim (fun hux => hux ▸ Walk.end_mem_support q) id⟩

/-- **First-Hit Lemma:** If a walk `p : G.Walk a b` meets a set `S : Set V`, there is a first
vertex `x ∈ p.support ∩ S` such that `(p.takeUntil x hx).support ∩ S = {x}`. -/
theorem exists_first_hit {V : Type*} [DecidableEq V] {G : SimpleGraph V} :
    ∀ {a b : V} (p : G.Walk a b) (S : Set V),
      (∃ u ∈ p.support, u ∈ S) →
      ∃ (x : V) (hx : x ∈ p.support),
        x ∈ S ∧ ∀ u ∈ (p.takeUntil x hx).support, u ∈ S → u = x
  | a, _, Walk.nil, S, ⟨u, hu, huS⟩ => by
    simp only [Walk.support_nil, List.mem_singleton] at hu
    subst hu
    refine ⟨u, Walk.start_mem_support _, huS, fun v hv _ => ?_⟩
    simp only [Walk.takeUntil_nil, Walk.support_nil, List.mem_singleton] at hv
    exact hv
  | a, _, Walk.cons h p', S, ⟨u, hu, huS⟩ => by
    by_cases haS : a ∈ S
    · refine ⟨a, Walk.start_mem_support _, haS, fun v hv _ => ?_⟩
      simp [Walk.takeUntil] at hv
      exact hv
    · rw [Walk.support_cons, List.mem_cons] at hu
      have hu' : u ∈ p'.support := hu.resolve_left (fun h' => haS (h' ▸ huS))
      obtain ⟨x, hx', hxS, hfirst⟩ := exists_first_hit p' S ⟨u, hu', huS⟩
      have hxa : x ≠ a := fun h' => haS (h' ▸ hxS)
      have hx : x ∈ (Walk.cons h p').support := List.mem_cons_of_mem _ hx'
      refine ⟨x, hx, hxS, fun v hv hvS => ?_⟩
      rw [Walk.takeUntil_cons (h := hxa.symm) (hwp := hx'), Walk.support_cons, List.mem_cons] at hv
      exact hfirst v (hv.resolve_left (fun h' => haS (h' ▸ hvS))) hvS

/-! ## 1. Switch `S1`: First-Hit Cycle + Path Split (`|C| -= 1`, `e(x₁) += 2`) -/

/-- **Switch `S1` (`cycle_path_first_hit_split`):**
Given a simple path `P : a ⇝ b`, an edge-disjoint simple cycle `c`, a first hit `x` of `P` on `c`
(`∀ u ∈ (P.walk.takeUntil x hx).support, u ∈ c.support → u = x`), and an edge `s(x, x₁) ∈ c.edges`
such that `x₁ ∉ (P.walk.dropUntil x hx).support`:
replaces `{P, c}` by two edge-disjoint simple paths `P₁, P₂` with:
- `P₁.walk.toSubgraph.edgeSet ∪ P₂.walk.toSubgraph.edgeSet = P.walk.toSubgraph.edgeSet ∪ c.toSubgraph.edgeSet`
- `endCount [P₁, P₂] v = endCount [P] v + (if v = x₁ then 2 else 0)` for EVERY vertex `v`! -/
theorem cycle_path_first_hit_split {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (P : PathPiece G) {v₀ x x₁ : V} (c : G.Walk v₀ v₀) (hc : c.IsCycle)
    (hdisj : Disjoint P.walk.toSubgraph.edgeSet c.toSubgraph.edgeSet)
    (hx : x ∈ P.walk.support)
    (hfirst : ∀ u ∈ (P.walk.takeUntil x hx).support, u ∈ c.support → u = x)
    (he : s(x, x₁) ∈ c.edges)
    (hx₁_not_drop : x₁ ∉ (P.walk.dropUntil x hx).support) :
    ∃ (P₁ P₂ : PathPiece G),
      Disjoint P₁.walk.toSubgraph.edgeSet P₂.walk.toSubgraph.edgeSet ∧
      P₁.walk.toSubgraph.edgeSet ∪ P₂.walk.toSubgraph.edgeSet =
        P.walk.toSubgraph.edgeSet ∪ c.toSubgraph.edgeSet ∧
      ∀ v : V, endCount [P₁, P₂] v = endCount [P] v + (if v = x₁ then 2 else 0) := by
  obtain ⟨h_xx₁, q, hq_path, hxx₁_not_q, hq_edge, hq_supp⟩ := cycle_split_edge c hc he
  obtain ⟨hpL, hpR, hdisj_LR, hunion_LR⟩ := path_split_at_vertex P.walk P.isPath hx
  let pL := P.walk.takeUntil x hx
  let pR := P.walk.dropUntil x hx
  -- Build `P₁ := pL.append q.reverse : G.Walk P.fst x₁`
  have hdisj_supp₁ : pL.support.Disjoint q.reverse.support.tail := by
    intro u huL huQ
    have hqrev_nd : q.reverse.support.Nodup := hq_path.reverse.support_nodup
    have hqrev_cons : q.reverse.support = x :: q.reverse.support.tail := by
      cases hq' : q.reverse with
      | nil => exact absurd rfl h_xx₁.ne
      | cons _ _ => rfl
    rw [hqrev_cons, List.nodup_cons] at hqrev_nd
    have hux : u ≠ x := fun h => hqrev_nd.1 (h ▸ huQ)
    have hu_in_q : u ∈ q.support := by
      rw [← List.mem_reverse, ← Walk.support_reverse, hqrev_cons]
      exact List.mem_cons_of_mem _ huQ
    exact hux (hfirst u huL ((hq_supp u).mp hu_in_q))
  have hw₁_path : (pL.append q.reverse).IsPath :=
    isPath_append_of_disjoint hpL hq_path.reverse hdisj_supp₁
  have hne₁ : P.fst ≠ x₁ := by
    intro h
    have hfst_c : P.fst ∈ c.support := h ▸ Walk.snd_mem_support_of_mem_edges c he
    have hfst_x : P.fst = x := hfirst P.fst (Walk.start_mem_support pL) hfst_c
    exact h_xx₁.ne (hfst_x.symm.trans h)
  let P₁ : PathPiece G := ⟨P.fst, x₁, pL.append q.reverse, hw₁_path, hne₁⟩
  -- Build `P₂ := Walk.cons h_xx₁.symm pR : G.Walk x₁ P.snd`
  have hw₂_path : (Walk.cons h_xx₁.symm pR).IsPath :=
    (Walk.cons_isPath_iff h_xx₁.symm pR).mpr ⟨hpR, hx₁_not_drop⟩
  have hne₂ : x₁ ≠ P.snd := fun h => hx₁_not_drop (h.symm ▸ Walk.end_mem_support pR)
  let P₂ : PathPiece G := ⟨x₁, P.snd, Walk.cons h_xx₁.symm pR, hw₂_path, hne₂⟩
  -- Edge sets
  have hP₁_edge : P₁.walk.toSubgraph.edgeSet = pL.toSubgraph.edgeSet ∪ (c.toSubgraph.edgeSet \ {s(x, x₁)}) := by
    ext e
    simp only [P₁, Walk.mem_edges_toSubgraph, Walk.edges_append, Walk.edges_reverse,
      List.mem_append, List.mem_reverse, Set.mem_union]
    rw [← Walk.mem_edges_toSubgraph pL, ← Walk.mem_edges_toSubgraph q, hq_edge]
  have hP₂_edge : P₂.walk.toSubgraph.edgeSet = insert s(x, x₁) pR.toSubgraph.edgeSet := by
    ext e
    simp only [P₂, Walk.mem_edges_toSubgraph, Walk.edges_cons, List.mem_cons, Set.mem_insert_iff]
    rw [Sym2.eq_swap (a := x₁) (b := x)]
  have hpL_sub : pL.toSubgraph.edgeSet ⊆ P.walk.toSubgraph.edgeSet := by
    rw [← hunion_LR]; exact Set.subset_union_left
  have hpR_sub : pR.toSubgraph.edgeSet ⊆ P.walk.toSubgraph.edgeSet := by
    rw [← hunion_LR]; exact Set.subset_union_right
  have he_in_c : s(x, x₁) ∈ c.toSubgraph.edgeSet := (Walk.mem_edges_toSubgraph c).mpr he
  refine ⟨P₁, P₂, ?_, ?_, ?_⟩
  · rw [hP₁_edge, hP₂_edge, Set.disjoint_left]
    rintro e (heL | ⟨heC, hne⟩) (rfl | heR)
    · exact Set.disjoint_left.mp hdisj (hpL_sub heL) he_in_c
    · exact Set.disjoint_left.mp hdisj_LR heL heR
    · exact hne rfl
    · exact Set.disjoint_left.mp hdisj (hpR_sub heR) heC
  · rw [hP₁_edge, hP₂_edge, ← hunion_LR]
    ext e
    simp only [Set.mem_union, Set.mem_sdiff, Set.mem_singleton_iff, Set.mem_insert_iff]
    constructor
    · rintro ((hL | ⟨hC, _⟩) | (rfl | hR))
      · exact Or.inl (Or.inl hL)
      · exact Or.inr hC
      · exact Or.inr he_in_c
      · exact Or.inl (Or.inr hR)
    · rintro ((hL | hR) | hC)
      · exact Or.inl (Or.inl hL)
      · exact Or.inr (Or.inr hR)
      · by_cases h : e = s(x, x₁)
        · exact Or.inr (Or.inl h)
        · exact Or.inl (Or.inr ⟨hC, h⟩)
  · intro v
    simp only [endCount_cons, endCount_nil, add_zero, P₁, P₂]
    by_cases h1 : v = P.fst
    · subst h1; simp [P.ne_ends, hne₁]
    · by_cases h2 : v = P.snd
      · subst h2; simp [P.ne_ends.symm, hne₂.symm]
      · by_cases h3 : v = x₁
        · subst h3; simp [h1, h2]
        · simp [h1, h2, h3]

/-! ## 2. Switch `S3`: Two Touching Cycles Split (`|C| -= 2`, `e(v₁) += 2, e(v₂) += 2`) -/

/-- **Switch `S3` (`two_cycles_touch_split`):**
Given two edge-disjoint simple cycles `c₁, c₂` sharing vertex `u`, with `s(u, v₁) ∈ c₁.edges`
(`v₁ ∉ c₂.support`) and `s(u, v₂) ∈ c₂.edges` (`v₂ ∉ c₁.support`):
replaces `{c₁, c₂}` by two edge-disjoint simple paths `P₁, P₂` with:
- `P₁.walk.toSubgraph.edgeSet ∪ P₂.walk.toSubgraph.edgeSet = c₁.toSubgraph.edgeSet ∪ c₂.toSubgraph.edgeSet`
- `endCount [P₁, P₂] v = (if v = v₁ then 2 else 0) + (if v = v₂ then 2 else 0)`! -/
theorem two_cycles_touch_split {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {a₁ a₂ u v₁ v₂ : V} (c₁ : G.Walk a₁ a₁) (hc₁ : c₁.IsCycle)
    (c₂ : G.Walk a₂ a₂) (hc₂ : c₂.IsCycle)
    (hdisj : Disjoint c₁.toSubgraph.edgeSet c₂.toSubgraph.edgeSet)
    (he₁ : s(u, v₁) ∈ c₁.edges) (hv₁_not : v₁ ∉ c₂.support)
    (he₂ : s(u, v₂) ∈ c₂.edges) (hv₂_not : v₂ ∉ c₁.support) :
    ∃ (P₁ P₂ : PathPiece G),
      Disjoint P₁.walk.toSubgraph.edgeSet P₂.walk.toSubgraph.edgeSet ∧
      P₁.walk.toSubgraph.edgeSet ∪ P₂.walk.toSubgraph.edgeSet =
        c₁.toSubgraph.edgeSet ∪ c₂.toSubgraph.edgeSet ∧
      ∀ v : V, endCount [P₁, P₂] v = (if v = v₁ then 2 else 0) + (if v = v₂ then 2 else 0) := by
  obtain ⟨h_uv₁, q₁, hq₁_path, _, hq₁_edge, hq₁_supp⟩ := cycle_split_edge c₁ hc₁ he₁
  obtain ⟨h_uv₂, q₂, hq₂_path, _, hq₂_edge, hq₂_supp⟩ := cycle_split_edge c₂ hc₂ he₂
  have hv₁₂ : v₁ ≠ v₂ := fun h => hv₂_not (h ▸ Walk.snd_mem_support_of_mem_edges c₁ he₁)
  have hw₁_path : (q₁.concat h_uv₂).IsPath :=
    isPath_concat_of_notMem hq₁_path h_uv₂ (fun h => hv₂_not ((hq₁_supp v₂).mp h))
  have hw₂_path : (q₂.concat h_uv₁).IsPath :=
    isPath_concat_of_notMem hq₂_path h_uv₁ (fun h => hv₁_not ((hq₂_supp v₁).mp h))
  let P₁ : PathPiece G := ⟨v₁, v₂, q₁.concat h_uv₂, hw₁_path, hv₁₂⟩
  let P₂ : PathPiece G := ⟨v₂, v₁, q₂.concat h_uv₁, hw₂_path, hv₁₂.symm⟩
  have hP₁_edge : P₁.walk.toSubgraph.edgeSet = insert s(u, v₂) (c₁.toSubgraph.edgeSet \ {s(u, v₁)}) := by
    ext e
    simp only [P₁, Walk.mem_edges_toSubgraph, Walk.edges_concat, List.concat_eq_append,
      List.mem_append, List.mem_singleton, Set.mem_insert_iff]
    rw [← Walk.mem_edges_toSubgraph q₁, hq₁_edge]
    tauto
  have hP₂_edge : P₂.walk.toSubgraph.edgeSet = insert s(u, v₁) (c₂.toSubgraph.edgeSet \ {s(u, v₂)}) := by
    ext e
    simp only [P₂, Walk.mem_edges_toSubgraph, Walk.edges_concat, List.concat_eq_append,
      List.mem_append, List.mem_singleton, Set.mem_insert_iff]
    rw [← Walk.mem_edges_toSubgraph q₂, hq₂_edge]
    tauto
  have he₁_c₁ : s(u, v₁) ∈ c₁.toSubgraph.edgeSet := (Walk.mem_edges_toSubgraph c₁).mpr he₁
  have he₂_c₂ : s(u, v₂) ∈ c₂.toSubgraph.edgeSet := (Walk.mem_edges_toSubgraph c₂).mpr he₂
  have he₁₂_ne : s(u, v₁) ≠ s(u, v₂) := fun h => Set.disjoint_left.mp hdisj he₁_c₁ (h ▸ he₂_c₂)
  refine ⟨P₁, P₂, ?_, ?_, ?_⟩
  · rw [hP₁_edge, hP₂_edge, Set.disjoint_left]
    rintro e (rfl | ⟨hC₁, hne₁⟩) (h_eq | ⟨hC₂, hne₂⟩)
    · exact he₁₂_ne h_eq.symm
    · exact hne₂ rfl
    · exact hne₁ h_eq
    · exact Set.disjoint_left.mp hdisj hC₁ hC₂
  · rw [hP₁_edge, hP₂_edge]
    ext e
    simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff]
    constructor
    · rintro ((rfl | ⟨hC₁, _⟩) | (rfl | ⟨hC₂, _⟩))
      · exact Or.inr he₂_c₂
      · exact Or.inl hC₁
      · exact Or.inl he₁_c₁
      · exact Or.inr hC₂
    · rintro (hC₁ | hC₂)
      · by_cases h : e = s(u, v₁)
        · exact Or.inr (Or.inl h)
        · exact Or.inl (Or.inr ⟨hC₁, h⟩)
      · by_cases h : e = s(u, v₂)
        · exact Or.inl (Or.inl h)
        · exact Or.inr (Or.inr ⟨hC₂, h⟩)
  · intro v
    simp only [endCount_cons, endCount_nil, add_zero, P₁, P₂]
    by_cases h1 : v = v₁
    · subst h1; simp [hv₁₂]
    · by_cases h2 : v = v₂
      · subst h2; simp [hv₁₂.symm]
      · simp [h1, h2]

/-! ## 3. Switch `S4`: Endpoint Pósa-Cycle Switch (`|C| -= 1`, `e(w) += 2`) -/

/-- **Switch `S4` (`cycle_path_endpoint_posa`):**
Given a simple path `P : a ⇝ b` split at an internal edge `w - v₁` (i.e., `P.walk = pL.append (Walk.cons h_wv₁ pR)`
where `pL : G.Walk a w`, `pR : G.Walk v₁ b`), an edge-disjoint simple cycle `c`, an edge
`s(a, v₁) ∈ c.edges`, and `w ∉ c.support`:
replaces `{P, c}` by two edge-disjoint simple paths `P₁ : w ⇝ b` and `P₂ : w ⇝ a` with:
- `P₁.walk.toSubgraph.edgeSet ∪ P₂.walk.toSubgraph.edgeSet = P.walk.toSubgraph.edgeSet ∪ c.toSubgraph.edgeSet`
- `endCount [P₁, P₂] v = endCount [P] v + (if v = w then 2 else 0)` for EVERY vertex `v`! -/
theorem cycle_path_endpoint_posa {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (P : PathPiece G) {v₀ w v₁ : V}
    (pL : G.Walk P.fst w) (h_wv₁ : G.Adj w v₁) (pR : G.Walk v₁ P.snd)
    (hP_eq : P.walk = pL.append (Walk.cons h_wv₁ pR))
    (c : G.Walk v₀ v₀) (hc : c.IsCycle)
    (hdisj : Disjoint P.walk.toSubgraph.edgeSet c.toSubgraph.edgeSet)
    (he : s(P.fst, v₁) ∈ c.edges) (hw_not : w ∉ c.support) :
    ∃ (P₁ P₂ : PathPiece G),
      Disjoint P₁.walk.toSubgraph.edgeSet P₂.walk.toSubgraph.edgeSet ∧
      P₁.walk.toSubgraph.edgeSet ∪ P₂.walk.toSubgraph.edgeSet =
        P.walk.toSubgraph.edgeSet ∪ c.toSubgraph.edgeSet ∧
      ∀ v : V, endCount [P₁, P₂] v = endCount [P] v + (if v = w then 2 else 0) := by
  obtain ⟨h_av₁, q, hq_path, _, hq_edge, hq_supp⟩ := cycle_split_edge c hc he
  have hP_path : (pL.append (Walk.cons h_wv₁ pR)).IsPath := hP_eq ▸ P.isPath
  have hpL_path : pL.IsPath := hP_path.of_append_left
  have hpR_cons_path : (Walk.cons h_wv₁ pR).IsPath := hP_path.of_append_right
  have hpR_path : pR.IsPath := hpR_cons_path.of_cons
  -- `pL.support` and `pR.support` are COMPLETELY disjoint!
  have hdisj_LR_supp : pL.support.Disjoint pR.support := by
    have hnd := hP_path.support_nodup
    rw [Walk.support_append, Walk.support_cons, List.tail_cons, List.nodup_append] at hnd
    exact fun u huL huR => hnd.2.2 u huL u huR rfl
  -- Edge set of `P` decomposes disjointly into `pL`, `s(w, v₁)`, and `pR`!
  have hP_edges : P.walk.toSubgraph.edgeSet =
      pL.toSubgraph.edgeSet ∪ insert s(w, v₁) pR.toSubgraph.edgeSet := by
    ext e
    rw [Walk.mem_edges_toSubgraph, hP_eq, Walk.edges_append, Walk.edges_cons,
      List.mem_append, List.mem_cons]
    simp only [Set.mem_union, Set.mem_insert_iff, Walk.mem_edges_toSubgraph]
  have hP_edges_nodup : (pL.edges ++ s(w, v₁) :: pR.edges).Nodup := by
    have := hP_path.isTrail.edges_nodup
    rwa [Walk.edges_append, Walk.edges_cons] at this
  have hdisj_pL_pR : Disjoint pL.toSubgraph.edgeSet pR.toSubgraph.edgeSet := by
    rw [Set.disjoint_left]
    intro e heL heR
    rw [List.nodup_append] at hP_edges_nodup
    exact hP_edges_nodup.2.2 e ((Walk.mem_edges_toSubgraph pL).mp heL)
      e (List.mem_cons_of_mem _ ((Walk.mem_edges_toSubgraph pR).mp heR)) rfl
  have hwv₁_not_pL : s(w, v₁) ∉ pL.toSubgraph.edgeSet := by
    intro hm
    rw [List.nodup_append] at hP_edges_nodup
    exact hP_edges_nodup.2.2 s(w, v₁) ((Walk.mem_edges_toSubgraph pL).mp hm)
      s(w, v₁) List.mem_cons_self rfl
  have hwv₁_not_pR : s(w, v₁) ∉ pR.toSubgraph.edgeSet := by
    intro hm
    have hnd2 := (List.nodup_append.mp hP_edges_nodup).2.1
    rw [List.nodup_cons] at hnd2
    exact hnd2.1 ((Walk.mem_edges_toSubgraph pR).mp hm)
  -- Build `P₁ := pL.reverse.append (Walk.cons h_av₁ pR) : G.Walk w P.snd`!
  have hP₁_cons_path : (Walk.cons h_av₁ pR).IsPath :=
    (Walk.cons_isPath_iff h_av₁ pR).mpr ⟨hpR_path, fun haR => hdisj_LR_supp (Walk.start_mem_support pL) haR⟩
  have hP₁_disj_supp : pL.reverse.support.Disjoint (Walk.cons h_av₁ pR).support.tail := by
    intro u huL huR
    rw [Walk.support_reverse, List.mem_reverse] at huL
    rw [Walk.support_cons, List.tail_cons] at huR
    exact hdisj_LR_supp huL huR
  have hw₁_path : (pL.reverse.append (Walk.cons h_av₁ pR)).IsPath :=
    isPath_append_of_disjoint hpL_path.reverse hP₁_cons_path hP₁_disj_supp
  have hne₁ : w ≠ P.snd := fun h => hdisj_LR_supp (Walk.end_mem_support pL) (h ▸ Walk.end_mem_support pR)
  let P₁ : PathPiece G := ⟨w, P.snd, pL.reverse.append (Walk.cons h_av₁ pR), hw₁_path, hne₁⟩
  -- Build `P₂ := Walk.cons h_wv₁ q : G.Walk w P.fst`!
  have hw₂_path : (Walk.cons h_wv₁ q).IsPath :=
    (Walk.cons_isPath_iff h_wv₁ q).mpr ⟨hq_path, fun hwq => hw_not ((hq_supp w).mp hwq)⟩
  have hne₂ : w ≠ P.fst := fun h => hw_not (h ▸ Walk.fst_mem_support_of_mem_edges c he)
  let P₂ : PathPiece G := ⟨w, P.fst, Walk.cons h_wv₁ q, hw₂_path, hne₂⟩
  -- Edge sets
  have hP₁_edge : P₁.walk.toSubgraph.edgeSet =
      insert s(P.fst, v₁) (pL.toSubgraph.edgeSet ∪ pR.toSubgraph.edgeSet) := by
    ext e
    simp only [P₁, Walk.mem_edges_toSubgraph, Walk.edges_append, Walk.edges_reverse,
      Walk.edges_cons, List.mem_append, List.mem_reverse, List.mem_cons, Set.mem_insert_iff,
      Set.mem_union]
    tauto
  have hP₂_edge : P₂.walk.toSubgraph.edgeSet =
      insert s(w, v₁) (c.toSubgraph.edgeSet \ {s(P.fst, v₁)}) := by
    ext e
    simp only [P₂, Walk.mem_edges_toSubgraph, Walk.edges_cons, List.mem_cons, Set.mem_insert_iff]
    rw [← Walk.mem_edges_toSubgraph q, hq_edge]
  have hpL_sub : pL.toSubgraph.edgeSet ⊆ P.walk.toSubgraph.edgeSet := by
    rw [hP_edges]; exact Set.subset_union_left
  have hpR_sub : pR.toSubgraph.edgeSet ⊆ P.walk.toSubgraph.edgeSet := by
    rw [hP_edges]; intro e heR; exact Or.inr (Set.mem_insert_of_mem _ heR)
  have hwv₁_in_P : s(w, v₁) ∈ P.walk.toSubgraph.edgeSet := by
    rw [hP_edges]; exact Or.inr (Set.mem_insert _ _)
  have he_in_c : s(P.fst, v₁) ∈ c.toSubgraph.edgeSet := (Walk.mem_edges_toSubgraph c).mpr he
  refine ⟨P₁, P₂, ?_, ?_, ?_⟩
  · rw [hP₁_edge, hP₂_edge, Set.disjoint_left]
    rintro e (rfl | hL | hR) (h_eq | ⟨hC, hne⟩)
    · exact Set.disjoint_left.mp hdisj (h_eq ▸ hwv₁_in_P) he_in_c
    · exact hne rfl
    · exact hwv₁_not_pL (h_eq ▸ hL)
    · exact Set.disjoint_left.mp hdisj (hpL_sub hL) hC
    · exact hwv₁_not_pR (h_eq ▸ hR)
    · exact Set.disjoint_left.mp hdisj (hpR_sub hR) hC
  · rw [hP₁_edge, hP₂_edge, hP_edges]
    ext e
    simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff]
    constructor
    · rintro ((rfl | hL | hR) | (rfl | ⟨hC, _⟩))
      · exact Or.inr he_in_c
      · exact Or.inl (Or.inl hL)
      · exact Or.inl (Or.inr (Or.inr hR))
      · exact Or.inl (Or.inr (Or.inl rfl))
      · exact Or.inr hC
    · rintro ((hL | (rfl | hR)) | hC)
      · exact Or.inl (Or.inr (Or.inl hL))
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl (Or.inr (Or.inr hR))
      · by_cases h : e = s(P.fst, v₁)
        · exact Or.inl (Or.inl h)
        · exact Or.inr (Or.inr ⟨hC, h⟩)
  · intro v
    simp only [endCount_cons, endCount_nil, add_zero, P₁, P₂]
    by_cases h1 : v = P.fst
    · subst h1; simp [P.ne_ends, hne₂.symm]
    · by_cases h2 : v = P.snd
      · subst h2; simp [P.ne_ends.symm, hne₁.symm]
      · by_cases h3 : v = w
        · subst h3; simp [h1, h2]
        · simp [h1, h2, h3]

end Erdos583.C3CycleKill
