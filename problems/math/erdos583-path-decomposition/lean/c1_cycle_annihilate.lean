import C3MinCycleStruct

/-!
# Universal Cycle-Annihilation & `Δ ≤ 4` Minimal-Cycle Structural Theorems (`C1CycleAnnihilate`)

Imports `C3MinCycleStruct` (and transitively `C6LovaszExtremal`, `C3CycleKillExt`, `C3CycleKill`,
`C6LovaszFull`, `C5BlockReduction`).

Main exported theorems (0 `sorry`, strictly standard axioms):
1. **`two_cycles_same_orient_split`** (Universal Dart-Orientation Cycle-Pair Killer, ALL `k ≥ 3`, ALL `Δ`!):
   Given edge-disjoint simple cycles `c₁, c₂` with `c₁.support ⊆ c₂.support`, an edge `s(u, v) ∈ c₁.edges`,
   and incoming `c₂`-darts `x → u` and `y → v` with `x ∉ c₁.support` and `y ∉ c₁.support`,
   `c₁ ∪ c₂` decomposes into TWO edge-disjoint simple paths!
2. **`C3_kill_cycle` & `minimal_four_le_all_cycles`** (ALL `Δ`!):
   Any triangle `C₃` + ANY edge-disjoint touching cycle `c₂` splits into 2 simple paths; hence in ANY
   connected graph (`4 ≤ |V|`), EVERY cycle in `IsMinCycleDecomp G B D` has **`4 ≤ C.walk.length`**!
3. **`C4_kill_cycle` & `minimal_five_le_all_cycles`** (ALL `Δ`!):
   Any 4-cycle `C₄` + ANY edge-disjoint touching cycle `c₂` splits into 2 simple paths (using the
   `K_{2,2}` bipartition of `C₄` + no-2-cycle dart lemma — zero ordering casework!); hence in ANY
   connected graph (`5 ≤ |V|`), EVERY cycle in `IsMinCycleDecomp G B D` has **`5 ≤ C.walk.length`**!
4. **`minimal_pos_pathCount_of_delta_le_four`**:
   In ANY connected `Δ(G) ≤ 4` graph (`6 ≤ |V|`), ANY `IsMinCycleDecomp G B D` (`|V| / 2 ≤ B`)
   with `0 < cycleCount D` satisfies **`1 ≤ pathCount D`**!
5. **`shared_endpoint_kills_cycle_delta4`**:
   In ANY `Δ(G) ≤ 4` graph with `IsMinCycleDecomp G B D`, NO two distinct paths `P₁, P₂ ∈ D` can
   share an endpoint `x` lying on ANY cycle `C ∈ D`!
-/

namespace Erdos583.C1CycleAnnihilate

open SimpleGraph Erdos583.C6Api Erdos583.C6Lovasz Erdos583.C5BlockReduction
  Erdos583.C6LovaszFull Erdos583.C6LovaszExtremal
  Erdos583.C3CycleKill Erdos583.C3CycleKillExt Erdos583.C3MinCycleStruct

/- ## 1. Dart & Path-Splitting Helpers for Simple Cycles -/

/-- For any simple walk `p : G.Walk a b` and dart `d ∈ p.darts`, `d.snd ∈ p.support.tail`. -/
private lemma dart_snd_mem_support_tail {V : Type*} {G : SimpleGraph V} {a b : V}
    (p : G.Walk a b) {d : G.Dart} (hd : d ∈ p.darts) : d.snd ∈ p.support.tail := by
  induction p with
  | nil => simp at hd
  | @cons u v w huv q ih =>
    rw [Walk.darts_cons, List.mem_cons] at hd
    rw [Walk.support_cons, List.tail_cons]
    rcases hd with rfl | hq
    · exact Walk.start_mem_support q
    · exact List.mem_of_mem_tail (ih hq)

/-- In a simple path `p : G.Walk a b`, every dart `d ∈ p.darts` has `d.snd ≠ a`. -/
private lemma dart_snd_ne_start_of_isPath {V : Type*} {G : SimpleGraph V} {a b : V}
    {p : G.Walk a b} (hp : p.IsPath) {d : G.Dart} (hd : d ∈ p.darts) : d.snd ≠ a := by
  intro heq
  have hmem : a ∈ p.support.tail := heq ▸ dart_snd_mem_support_tail p hd
  have hnd := hp.support_nodup
  cases p with
  | nil => simp at hd
  | cons _ q =>
    rw [Walk.support_cons, List.nodup_cons] at hnd
    rw [Walk.support_cons, List.tail_cons] at hmem
    exact hnd.1 hmem

/-- In a simple path `p : G.Walk a b`, two darts with the same `snd` are equal! -/
private lemma dart_eq_of_snd_eq_of_isPath {V : Type*} {G : SimpleGraph V} {a b : V}
    {p : G.Walk a b} (hp : p.IsPath) {d₁ d₂ : G.Dart}
    (h1 : d₁ ∈ p.darts) (h2 : d₂ ∈ p.darts) (hsnd : d₁.snd = d₂.snd) : d₁ = d₂ := by
  induction p with
  | nil => simp at h1
  | @cons u v w huv q ih =>
    have hq : q.IsPath := hp.of_cons
    rw [Walk.darts_cons, List.mem_cons] at h1 h2
    rcases h1 with rfl | hq1 <;> rcases h2 with rfl | hq2
    · rfl
    · exact absurd hsnd.symm (dart_snd_ne_start_of_isPath hq hq2)
    · exact absurd hsnd (dart_snd_ne_start_of_isPath hq hq1)
    · exact ih hq hq1 hq2

private lemma dart_edge_mem_edges {V : Type*} {G : SimpleGraph V} {a b : V}
    {p : G.Walk a b} {d : G.Dart} (hd : d ∈ p.darts) : d.edge ∈ p.edges := by
  change d.edge ∈ p.darts.map Dart.edge
  exact List.mem_map.mpr ⟨d, hd, rfl⟩

private lemma split_walk_before_vertex' {V : Type*} {G : SimpleGraph V} {a b v : V}
    (p : G.Walk a b) (hv : v ∈ p.support) (hva : v ≠ a) :
    ∃ (w : V) (pL : G.Walk a w) (h_wv : G.Adj w v) (pR : G.Walk v b),
      p = pL.append (Walk.cons h_wv pR) := by
  induction p with
  | nil =>
    simp only [Walk.support_nil, List.mem_singleton] at hv
    exact absurd hv hva
  | @cons x y z hxy q ih =>
    by_cases hvy : v = y
    · subst hvy
      exact ⟨x, Walk.nil, hxy, q, rfl⟩
    · have hvq : v ∈ q.support := by
        rw [Walk.support_cons, List.mem_cons] at hv
        exact hv.resolve_left hva
      obtain ⟨w, qL, h_wv, qR, hq⟩ := ih hvq hvy
      exact ⟨w, Walk.cons hxy qL, h_wv, qR, by rw [hq]; rfl⟩

private lemma takeUntil_start {V : Type*} [DecidableEq V] {G : SimpleGraph V} {a b : V}
    (p : G.Walk a b) (ha : a ∈ p.support) : p.takeUntil a ha = Walk.nil := by
  cases p with
  | nil => rfl
  | cons _ _ => simp [Walk.takeUntil]

/-- In any simple cycle `c`, no dart and its reverse BOTH appear in `c.darts`! -/
private lemma symm_dart_not_mem_of_isCycle {V : Type*} {G : SimpleGraph V} {a : V}
    {c : G.Walk a a} (hc : c.IsCycle) {d : G.Dart} (hd : d ∈ c.darts) :
    d.symm ∉ c.darts := by
  intro hsymm
  have hnodup : (c.darts.map Dart.edge).Nodup := hc.isTrail.edges_nodup
  have hne : d ≠ d.symm := fun h =>
    G.loopless.irrefl d.fst (by
      have h1 : d.fst = d.snd := congrArg (fun x : G.Dart => x.fst) h
      simpa [h1] using d.adj)
  have hedge : d.edge = d.symm.edge := Sym2.eq_swap
  exact hne ((List.nodup_map_iff_inj_on (List.Nodup.of_map Dart.edge hnodup)).mp hnodup d hd d.symm hsymm hedge)

/-- Every vertex `w ∈ c.support` of a simple cycle `c` has an incoming dart `d ∈ c.darts` (`d.snd = w`). -/
private lemma exists_incoming_dart_of_isCycle {V : Type*} [DecidableEq V] {G : SimpleGraph V} {a : V}
    {c : G.Walk a a} (hc : c.IsCycle) {w : V} (hw : w ∈ c.support) :
    ∃ d : G.Dart, d ∈ c.darts ∧ d.snd = w := by
  let c' := c.rotate w hw
  have hc' : c'.IsCycle := hc.rotate hw
  cases hrev : c'.reverse with
  | nil =>
    have := congrArg Walk.reverse hrev
    rw [Walk.reverse_reverse] at this
    exact absurd (this ▸ hc') Walk.not_isCycle_nil
  | @cons _ x _ hwx q =>
    have hc'_eq : c' = q.reverse.concat hwx.symm := by
      have := congrArg Walk.reverse hrev
      rw [Walk.reverse_reverse, Walk.reverse_cons, ← Walk.concat_eq_append] at this
      exact this
    let d : G.Dart := ⟨(x, w), hwx.symm⟩
    have hd_in' : d ∈ c'.darts := by
      rw [hc'_eq, Walk.darts_concat, List.concat_eq_append, List.mem_append, List.mem_singleton]
      exact Or.inr rfl
    exact ⟨d, (c.rotate_darts w hw).mem_iff.mp hd_in', rfl⟩

/-- Every vertex `w ∈ c.support` of a simple cycle `c` has TWO distinct `c`-neighbors! -/
private lemma exists_two_cycle_neighbors {V : Type*} [DecidableEq V] {G : SimpleGraph V} {a : V}
    {c : G.Walk a a} (hc : c.IsCycle) {w : V} (hw : w ∈ c.support) :
    ∃ v₁ v₂ : V, v₁ ≠ v₂ ∧ s(w, v₁) ∈ c.edges ∧ s(w, v₂) ∈ c.edges := by
  let c' := c.rotate w hw
  have hc' : c'.IsCycle := hc.rotate hw
  cases hcons : c' with
  | nil => exact absurd (hcons ▸ hc') Walk.not_isCycle_nil
  | @cons _ v₁ _ hwv₁ p =>
    have hp_path : p.IsPath := ((Walk.cons_isCycle_iff p hwv₁).mp (hcons ▸ hc')).1
    have hwv₁_not_p : s(w, v₁) ∉ p.edges := ((Walk.cons_isCycle_iff p hwv₁).mp (hcons ▸ hc')).2
    cases hrev : p.reverse with
    | nil =>
      have hlen := congrArg Walk.length hrev
      rw [Walk.length_reverse] at hlen
      cases p with
      | nil => exact absurd rfl hwv₁.ne
      | cons _ _ => simp at hlen
    | @cons _ v₂ _ hwv₂ q =>
      have hp_eq : p = q.reverse.concat hwv₂.symm := by
        have := congrArg Walk.reverse hrev
        rw [Walk.reverse_reverse, Walk.reverse_cons, ← Walk.concat_eq_append] at this
        exact this
      have he1 : s(w, v₁) ∈ c.edges := by
        have : s(w, v₁) ∈ c'.edges := by rw [hcons, Walk.edges_cons]; simp
        exact (c.rotate_edges w hw).mem_iff.mp this
      have he2_p : s(w, v₂) ∈ p.edges := by
        rw [hp_eq, Walk.edges_concat, List.concat_eq_append, List.mem_append, List.mem_singleton]
        exact Or.inr Sym2.eq_swap
      have he2 : s(w, v₂) ∈ c.edges := by
        have : s(w, v₂) ∈ c'.edges := by rw [hcons, Walk.edges_cons]; exact List.mem_cons_of_mem _ he2_p
        exact (c.rotate_edges w hw).mem_iff.mp this
      have hne : v₁ ≠ v₂ := fun h => hwv₁_not_p (h ▸ he2_p)
      exact ⟨v₁, v₂, hne, he1, he2⟩

/-- If `c₁` and `c₂` touch (`¬Disjoint`) and `¬(c₁.support ⊆ c₂.support)`, there is an edge
`s(u, v₁) ∈ c₁.edges` with `u ∈ c₂.support` and `v₁ ∉ c₂.support`! -/
private lemma exists_leaving_edge_of_not_subset {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {a₁ a₂ : V} {c₁ : G.Walk a₁ a₁} {c₂ : G.Walk a₂ a₂}
    (htouch : ¬c₁.support.Disjoint c₂.support)
    (hnsub : ¬∀ w ∈ c₁.support, w ∈ c₂.support) :
    ∃ u v₁ : V, s(u, v₁) ∈ c₁.edges ∧ u ∈ c₂.support ∧ v₁ ∉ c₂.support := by
  push Not at hnsub
  rcases hnsub with ⟨z, hz1, hz2⟩
  have hex_in : ∃ y, y ∈ c₁.support ∧ y ∈ c₂.support := by
    by_contra hnone; push Not at hnone
    exact htouch hnone
  rcases hex_in with ⟨y, hy1, hy2⟩
  let c₁' := c₁.rotate y hy1
  have hz1' : z ∈ c₁'.support := (Walk.mem_support_rotate_iff c₁ y hy1).mpr hz1
  let p := c₁'.takeUntil z hz1'
  have hp_sub : ∀ e ∈ p.edges, e ∈ c₁.edges := by
    intro e he
    have hspec := Walk.take_spec c₁' hz1'
    have h1 : e ∈ c₁'.edges := by rw [← hspec, Walk.edges_append, List.mem_append]; exact Or.inl he
    exact (c₁.rotate_edges y hy1).mem_iff.mp h1
  -- Walk along `p` from `y ∈ c₂.support` to `z ∉ c₂.support` to find the first edge leaving `c₂.support`!
  suffices ∀ {s t : V} (q : G.Walk s t), s ∈ c₂.support → t ∉ c₂.support →
      ∃ u v₁ : V, s(u, v₁) ∈ q.edges ∧ u ∈ c₂.support ∧ v₁ ∉ c₂.support by
    obtain ⟨u, v₁, huv, hu2, hv2⟩ := this p hy2 hz2
    exact ⟨u, v₁, hp_sub _ huv, hu2, hv2⟩
  intro s t q hs ht
  induction q with
  | nil => exact absurd hs ht
  | @cons a b c hab q' ih =>
    by_cases hb : b ∈ c₂.support
    · obtain ⟨u, v₁, huv, hu2, hv2⟩ := ih hb ht
      exact ⟨u, v₁, List.mem_cons_of_mem _ huv, hu2, hv2⟩
    · exact ⟨a, b, List.mem_cons_self, hs, hb⟩

/- ## 2. Universal Same-Orientation Dart Cycle-Pair Killer (ALL `k ≥ 3`, ALL `Δ`!) -/

/-- **Theorem 1 (`two_cycles_same_orient_split`):**
Given edge-disjoint simple cycles `c₁, c₂` with `c₁.support ⊆ c₂.support`, an edge `s(u, v) ∈ c₁.edges`,
and incoming `c₂`-darts `d_u = (x → u) ∈ c₂.darts` and `d_v = (y → v) ∈ c₂.darts` with
`x ∉ c₁.support` and `y ∉ c₁.support`:
`c₁ ∪ c₂` decomposes into TWO edge-disjoint simple paths `P₁, P₂`! -/
theorem two_cycles_same_orient_split {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {a₁ a₂ u v : V} (c₁ : G.Walk a₁ a₁) (hc₁ : c₁.IsCycle)
    (c₂ : G.Walk a₂ a₂) (hc₂ : c₂.IsCycle)
    (hdisj : Disjoint c₁.toSubgraph.edgeSet c₂.toSubgraph.edgeSet)
    (hsub : ∀ w ∈ c₁.support, w ∈ c₂.support)
    (he_uv : s(u, v) ∈ c₁.edges)
    {d_u d_v : G.Dart} (hdu : d_u ∈ c₂.darts) (hdu_snd : d_u.snd = u) (hdu_fst : d_u.fst ∉ c₁.support)
    (hdv : d_v ∈ c₂.darts) (hdv_snd : d_v.snd = v) (hdv_fst : d_v.fst ∉ c₁.support) :
    ∃ (P₁ P₂ : PathPiece G),
      Disjoint P₁.walk.toSubgraph.edgeSet P₂.walk.toSubgraph.edgeSet ∧
      P₁.walk.toSubgraph.edgeSet ∪ P₂.walk.toSubgraph.edgeSet =
        c₁.toSubgraph.edgeSet ∪ c₂.toSubgraph.edgeSet := by
  -- Open `c₁` at `s(u, v)` -> simple path `q₁ : v → u` covering `c₁ \ {s(u, v)}`!
  obtain ⟨h_uv, q₁, hq₁_path, h_uv_not_q₁, hq₁_edge, hq₁_supp⟩ := cycle_split_edge c₁ hc₁ he_uv
  have huv_ne : u ≠ v := h_uv.ne
  have hu_c₂ : u ∈ c₂.support := hsub u (Walk.fst_mem_support_of_mem_edges c₁ he_uv)
  have hv_c₂ : v ∈ c₂.support := hsub v (Walk.snd_mem_support_of_mem_edges c₁ he_uv)
  -- Rotate `c₂` to start at `u` and open at its LAST dart `x' → u`!
  let c₂' := c₂.rotate u hu_c₂
  have hc₂' : c₂'.IsCycle := hc₂.rotate hu_c₂
  have hc₂'_edge : c₂'.toSubgraph.edgeSet = c₂.toSubgraph.edgeSet :=
    congrArg Subgraph.edgeSet (Walk.toSubgraph_rotate c₂ hu_c₂)
  have hc₂'_supp : ∀ w, w ∈ c₂'.support ↔ w ∈ c₂.support := fun w => Walk.mem_support_rotate_iff c₂ u hu_c₂
  have hdu' : d_u ∈ c₂'.darts := (c₂.rotate_darts u hu_c₂).mem_iff.mpr hdu
  have hdv' : d_v ∈ c₂'.darts := (c₂.rotate_darts u hu_c₂).mem_iff.mpr hdv
  cases hrev : c₂'.reverse with
  | nil =>
    have := congrArg Walk.reverse hrev
    rw [Walk.reverse_reverse] at this
    exact absurd (this ▸ hc₂') Walk.not_isCycle_nil
  | @cons _ x _ hux r =>
    have hiff_rev := (Walk.cons_isCycle_iff r hux).mp (hrev ▸ hc₂'.reverse)
    have hr_path : r.IsPath := hiff_rev.1
    have hux_not_r : s(u, x) ∉ r.edges := hiff_rev.2
    let p₂ : G.Walk u x := r.reverse
    have hp₂_path : p₂.IsPath := hr_path.reverse
    have hc₂'_eq : c₂' = p₂.concat hux.symm := by
      have := congrArg Walk.reverse hrev
      rw [Walk.reverse_reverse, Walk.reverse_cons, ← Walk.concat_eq_append] at this
      exact this
    have hux_not_p₂ : s(x, u) ∉ p₂.edges := by
      simpa [p₂, Walk.edges_reverse, Sym2.eq_swap] using hux_not_r
    -- Identify `d_u = ⟨(x, u), hux.symm⟩` (so `x = d_u.fst ∉ c₁.support`)!
    have hdu_eq : d_u = ⟨(x, u), hux.symm⟩ := by
      rw [hc₂'_eq, Walk.darts_concat, List.concat_eq_append, List.mem_append, List.mem_singleton] at hdu'
      rcases hdu' with h_in_p₂ | h_eq
      · exact absurd hdu_snd (dart_snd_ne_start_of_isPath hp₂_path h_in_p₂)
      · exact h_eq
    have hx_not_c₁ : x ∉ c₁.support := by
      have : d_u.fst = x := congrArg (fun d : G.Dart => d.fst) hdu_eq
      rwa [← this]
    -- `v ∈ p₂.support` and `v ≠ u`, so split `p₂` right before `v`: `p₂ = arc₁ ++ cons h_yv arc₂`!
    have hv_p₂ : v ∈ p₂.support := by
      have hv1 : v ∈ c₂'.support := (hc₂'_supp v).mpr hv_c₂
      rw [hc₂'_eq, Walk.support_concat, List.mem_append, List.mem_singleton] at hv1
      exact hv1.elim id (fun h => absurd h.symm huv_ne)
    obtain ⟨y, arc₁, h_yv, arc₂, hp₂_eq⟩ := split_walk_before_vertex' p₂ hv_p₂ huv_ne.symm
    -- Identify `d_v = ⟨(y, v), h_yv⟩` (so `y = d_v.fst ∉ c₁.support`)!
    have hdv_in_p₂ : d_v ∈ p₂.darts := by
      rw [hc₂'_eq, Walk.darts_concat, List.concat_eq_append, List.mem_append, List.mem_singleton] at hdv'
      rcases hdv' with h_in_p₂ | h_eq
      · exact h_in_p₂
      · exfalso
        have : d_v.snd = u := congrArg (fun d : G.Dart => d.snd) h_eq
        exact huv_ne (this.symm.trans hdv_snd)
    have hyv_in_p₂ : (⟨(y, v), h_yv⟩ : G.Dart) ∈ p₂.darts := by
      rw [hp₂_eq, Walk.darts_append, Walk.darts_cons]; simp
    have hdv_eq : d_v = ⟨(y, v), h_yv⟩ :=
      dart_eq_of_snd_eq_of_isPath hp₂_path hdv_in_p₂ hyv_in_p₂ hdv_snd
    have hy_not_c₁ : y ∉ c₁.support := by
      have : d_v.fst = y := congrArg (fun d : G.Dart => d.fst) hdv_eq
      rwa [← this]
    -- `arc₁` and `arc₂` are vertex-disjoint simple paths (`y ∈ arc₁.support`, `x ∈ arc₂.support`, so `y ≠ x`)!
    have hnd_p₂ : p₂.support.Nodup := hp₂_path.support_nodup
    have hsupp_split : p₂.support = arc₁.support ++ arc₂.support := by
      rw [hp₂_eq, Walk.support_append, Walk.support_cons, List.tail_cons]
    rw [hsupp_split, List.nodup_append] at hnd_p₂
    have harc₁_path : arc₁.IsPath := by rw [Walk.isPath_def]; exact hnd_p₂.1
    have harc₂_path : arc₂.IsPath := by rw [Walk.isPath_def]; exact hnd_p₂.2.1
    have harc_disj : ∀ a ∈ arc₁.support, ∀ b ∈ arc₂.support, a ≠ b := hnd_p₂.2.2
    have hyx_ne : y ≠ x := harc_disj y (Walk.end_mem_support arc₁) x (Walk.end_mem_support arc₂)
    -- Construct `P₁ : y → x` = `(Walk.cons h_yv q₁).concat hux`!
    have hy_not_q₁ : y ∉ q₁.support := fun h => hy_not_c₁ ((hq₁_supp y).mp h)
    have hP1a_path : (Walk.cons h_yv q₁).IsPath := Walk.IsPath.cons hq₁_path hy_not_q₁
    have hx_not_P1a : x ∉ (Walk.cons h_yv q₁).support := by
      rw [Walk.support_cons, List.mem_cons]
      rintro (rfl | hq)
      · exact hyx_ne rfl
      · exact hx_not_c₁ ((hq₁_supp x).mp hq)
    have hP1_path : ((Walk.cons h_yv q₁).concat hux).IsPath :=
      isPath_concat_of_notMem hP1a_path hux hx_not_P1a
    let P₁ : PathPiece G := ⟨y, x, (Walk.cons h_yv q₁).concat hux, hP1_path, hyx_ne⟩
    -- Construct `P₂ : y → x` = `arc₁.reverse.append (Walk.cons h_uv arc₂)`!
    have hP2_path : (arc₁.reverse.append (Walk.cons h_uv arc₂)).IsPath := by
      rw [Walk.isPath_def, Walk.support_append, Walk.support_cons, List.tail_cons, List.nodup_append]
      refine ⟨harc₁_path.reverse.support_nodup, harc₂_path.support_nodup, ?_⟩
      intro a ha b hb
      rw [Walk.support_reverse, List.mem_reverse] at ha
      exact harc_disj a ha b hb
    let P₂ : PathPiece G := ⟨y, x, arc₁.reverse.append (Walk.cons h_uv arc₂), hP2_path, hyx_ne⟩
    -- Exact edge-set equations for `c₂`, `p₂`, `P₁`, `P₂`!
    have hc₂_edges_eq : c₂.toSubgraph.edgeSet = insert s(x, u) p₂.toSubgraph.edgeSet := by
      rw [← hc₂'_edge, hc₂'_eq]
      ext e
      simp only [Walk.mem_edges_toSubgraph, Walk.edges_concat, List.concat_eq_append,
        List.mem_append, List.mem_singleton, Set.mem_insert_iff]
      tauto
    have hp₂_edges_eq : p₂.toSubgraph.edgeSet =
        insert s(y, v) (arc₁.toSubgraph.edgeSet ∪ arc₂.toSubgraph.edgeSet) := by
      rw [hp₂_eq]
      ext e
      simp only [Walk.mem_edges_toSubgraph, Walk.edges_append, Walk.edges_cons, List.mem_append,
        List.mem_cons, Set.mem_insert_iff, Set.mem_union]
      tauto
    have hP₁_edges : P₁.walk.toSubgraph.edgeSet =
        insert s(u, x) (insert s(y, v) (c₁.toSubgraph.edgeSet \ {s(u, v)})) := by
      ext e
      simp only [P₁, Walk.mem_edges_toSubgraph, Walk.edges_concat, Walk.edges_cons,
        List.concat_eq_append, List.mem_append, List.mem_cons, Set.mem_insert_iff]
      rw [← Walk.mem_edges_toSubgraph q₁, hq₁_edge]
      tauto
    have hP₂_edges : P₂.walk.toSubgraph.edgeSet =
        insert s(u, v) (arc₁.toSubgraph.edgeSet ∪ arc₂.toSubgraph.edgeSet) := by
      ext e
      simp only [P₂, Walk.mem_edges_toSubgraph, Walk.edges_append, Walk.edges_cons,
        Walk.edges_reverse, List.mem_append, List.mem_cons, List.mem_reverse,
        Set.mem_insert_iff, Set.mem_union]
      tauto
    -- Key edge-membership facts for disjointness!
    have huv_c₁ : s(u, v) ∈ c₁.toSubgraph.edgeSet := (Walk.mem_edges_toSubgraph c₁).mpr he_uv
    have hxu_c₂ : s(x, u) ∈ c₂.toSubgraph.edgeSet := by rw [hc₂_edges_eq]; exact Set.mem_insert _ _
    have hyv_p₂ : s(y, v) ∈ p₂.toSubgraph.edgeSet := by rw [hp₂_edges_eq]; exact Set.mem_insert _ _
    have hyv_c₂ : s(y, v) ∈ c₂.toSubgraph.edgeSet := by rw [hc₂_edges_eq]; exact Set.mem_insert_of_mem _ hyv_p₂
    have harc_sub_p₂ : arc₁.toSubgraph.edgeSet ∪ arc₂.toSubgraph.edgeSet ⊆ p₂.toSubgraph.edgeSet := by
      intro e he; rw [hp₂_edges_eq]; exact Set.mem_insert_of_mem _ he
    have harc_sub_c₂ : arc₁.toSubgraph.edgeSet ∪ arc₂.toSubgraph.edgeSet ⊆ c₂.toSubgraph.edgeSet :=
      fun e he => by rw [hc₂_edges_eq]; exact Set.mem_insert_of_mem _ (harc_sub_p₂ he)
    have hyv_not_arc : s(y, v) ∉ arc₁.toSubgraph.edgeSet ∪ arc₂.toSubgraph.edgeSet := by
      have hnd_e : p₂.edges.Nodup := hp₂_path.isTrail.edges_nodup
      rw [hp₂_eq, Walk.edges_append, Walk.edges_cons, List.nodup_append] at hnd_e
      rintro (h1 | h2)
      · rw [Walk.mem_edges_toSubgraph] at h1
        exact hnd_e.2.2 _ h1 _ List.mem_cons_self rfl
      · rw [Walk.mem_edges_toSubgraph] at h2
        exact (List.nodup_cons.mp hnd_e.2.1).1 h2
    refine ⟨P₁, P₂, ?_, ?_⟩
    · rw [hP₁_edges, hP₂_edges, Set.disjoint_left]
      rintro e (rfl | rfl | ⟨he1, hne1⟩) (heq | he_arc)
      · exact Set.disjoint_left.mp hdisj huv_c₁ (heq ▸ (by simpa [Sym2.eq_swap] using hxu_c₂))
      · exact hux_not_p₂ ((Walk.mem_edges_toSubgraph p₂).mp (by simpa [Sym2.eq_swap] using harc_sub_p₂ he_arc))
      · exact Set.disjoint_left.mp hdisj huv_c₁ (heq ▸ hyv_c₂)
      · exact hyv_not_arc he_arc
      · exact hne1 heq
      · exact Set.disjoint_left.mp hdisj he1 (harc_sub_c₂ he_arc)
    · rw [hP₁_edges, hP₂_edges, hc₂_edges_eq, hp₂_edges_eq]
      ext e
      simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff]
      constructor
      · rintro ((rfl | rfl | ⟨he1, _⟩) | (rfl | he_arc))
        · exact Or.inr (Or.inl Sym2.eq_swap)
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inl he1
        · exact Or.inl huv_c₁
        · exact Or.inr (Or.inr (Or.inr he_arc))
      · rintro (he1 | (rfl | rfl | he_arc))
        · by_cases h : e = s(u, v)
          · exact Or.inr (Or.inl h)
          · exact Or.inl (Or.inr (Or.inr ⟨he1, h⟩))
        · exact Or.inl (Or.inl Sym2.eq_swap)
        · exact Or.inl (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inr he_arc)

/- ## 3. `C₃` & `C₄` Cycle-Pair Killers and Universal Girth ≥ 5 in `IsMinCycleDecomp` (ALL `Δ`!) -/

/-- Helper: in a 3-cycle `c₁`, ANY two distinct vertices of `c₁.support` are adjacent in `c₁.edges`! -/
private lemma mem_edges_of_length_three {V : Type*} [DecidableEq V] {G : SimpleGraph V} {a : V}
    {c : G.Walk a a} (hc : c.IsCycle) (hlen : c.length = 3)
    {x y : V} (hx : x ∈ c.support) (hy : y ∈ c.support) (hxy : x ≠ y) :
    s(x, y) ∈ c.edges := by
  let c' := c.rotate x hx
  have hc' : c'.IsCycle := hc.rotate hx
  have hlen' : c'.length = 3 := by simpa [c', Walk.length_rotate] using hlen
  have hy' : y ∈ c'.support := (Walk.mem_support_rotate_iff c x hx).mpr hy
  cases h1 : c' with
  | nil => simp [h1] at hlen'
  | @cons _ v₁ _ hxv₁ w1 =>
    cases h2 : w1 with
    | nil => simp [h1, h2] at hlen'
    | @cons _ v₂ _ hv₁v₂ w2 =>
      cases h3 : w2 with
      | nil => simp [h1, h2, h3] at hlen'
      | @cons _ v₃ _ hv₂v₃ w3 =>
        cases h4 : w3 with
        | cons _ _ => simp [h1, h2, h3, h4] at hlen'
        | nil =>
          -- `v₃ = x`, so `c' = x - v₁ - v₂ - x`!
          rw [h1, h2, h3, h4] at hy'
          simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
            or_false] at hy'
          rcases hy' with rfl | rfl | rfl | rfl
          · exact absurd rfl hxy
          · have : s(x, y) ∈ c'.edges := by rw [h1, Walk.edges_cons]; simp
            exact (c.rotate_edges x hx).mem_iff.mp this
          · have : s(x, y) ∈ c'.edges := by
              rw [h1, h2, h3, h4]; simp [Sym2.eq_swap]
            exact (c.rotate_edges x hx).mem_iff.mp this
          · exact absurd rfl hxy

/-- **Theorem 2 (`C3_kill_cycle`):**
ANY triangle `c₁` (`c₁.length = 3`) and ANY edge-disjoint touching simple cycle `c₂` decompose
into TWO edge-disjoint simple paths! (ALL `Δ`!) -/
theorem C3_kill_cycle {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {a₁ a₂ : V} (c₁ : G.Walk a₁ a₁) (hc₁ : c₁.IsCycle) (hlen : c₁.length = 3)
    (c₂ : G.Walk a₂ a₂) (hc₂ : c₂.IsCycle)
    (hdisj : Disjoint c₁.toSubgraph.edgeSet c₂.toSubgraph.edgeSet)
    (htouch : ¬c₁.support.Disjoint c₂.support) :
    ∃ (P₁ P₂ : PathPiece G),
      Disjoint P₁.walk.toSubgraph.edgeSet P₂.walk.toSubgraph.edgeSet ∧
      P₁.walk.toSubgraph.edgeSet ∪ P₂.walk.toSubgraph.edgeSet =
        c₁.toSubgraph.edgeSet ∪ c₂.toSubgraph.edgeSet := by
  by_cases hsub : ∀ w ∈ c₁.support, w ∈ c₂.support
  · -- `c₁.support ⊆ c₂.support`: pick ANY edge `s(u, v) ∈ c₁.edges`!
    obtain ⟨v₁, _, _, he_uv, _⟩ := exists_two_cycle_neighbors hc₁ (Walk.start_mem_support c₁)
    have hu : a₁ ∈ c₁.support := Walk.start_mem_support c₁
    have hv : v₁ ∈ c₁.support := Walk.snd_mem_support_of_mem_edges c₁ he_uv
    obtain ⟨d_u, hdu, hdu_snd⟩ := exists_incoming_dart_of_isCycle hc₂ (hsub a₁ hu)
    obtain ⟨d_v, hdv, hdv_snd⟩ := exists_incoming_dart_of_isCycle hc₂ (hsub v₁ hv)
    have hnot_c₁ : ∀ {d : G.Dart}, d ∈ c₂.darts → d.snd ∈ c₁.support → d.fst ∉ c₁.support := by
      intro d hd hsnd hfst
      have hne : d.fst ≠ d.snd := d.adj.ne
      have he1 : d.edge ∈ c₁.toSubgraph.edgeSet :=
        (Walk.mem_edges_toSubgraph c₁).mpr (mem_edges_of_length_three hc₁ hlen hfst hsnd hne)
      have he2 : d.edge ∈ c₂.toSubgraph.edgeSet :=
        (Walk.mem_edges_toSubgraph c₂).mpr (dart_edge_mem_edges hd)
      exact Set.disjoint_left.mp hdisj he1 he2
    exact two_cycles_same_orient_split c₁ hc₁ c₂ hc₂ hdisj hsub he_uv
      hdu hdu_snd (hnot_c₁ hdu (hdu_snd ▸ hu))
      hdv hdv_snd (hnot_c₁ hdv (hdv_snd ▸ hv))
  · -- `¬(c₁.support ⊆ c₂.support)`: `S3` (`two_cycles_touch_split`) fires immediately!
    obtain ⟨u, v₁, he₁, hu2, hv₁_not⟩ := exists_leaving_edge_of_not_subset htouch hsub
    obtain ⟨v₂, _, _, he₂, _⟩ := exists_two_cycle_neighbors hc₂ hu2
    have hu1 : u ∈ c₁.support := Walk.fst_mem_support_of_mem_edges c₁ he₁
    have hv₂_not : v₂ ∉ c₁.support := by
      intro hv₂_in
      have huv₂_ne : u ≠ v₂ := (Walk.adj_of_mem_edges c₂ he₂).ne
      have he_c1 : s(u, v₂) ∈ c₁.toSubgraph.edgeSet :=
        (Walk.mem_edges_toSubgraph c₁).mpr (mem_edges_of_length_three hc₁ hlen hu1 hv₂_in huv₂_ne)
      have he_c2 : s(u, v₂) ∈ c₂.toSubgraph.edgeSet := (Walk.mem_edges_toSubgraph c₂).mpr he₂
      exact Set.disjoint_left.mp hdisj he_c1 he_c2
    obtain ⟨P₁, P₂, h12, hcov, _⟩ := two_cycles_touch_split c₁ hc₁ c₂ hc₂ hdisj he₁ hv₁_not he₂ hv₂_not
    exact ⟨P₁, P₂, h12, hcov⟩

/-- Helper: decompose any 4-cycle `c` into its 4 distinct vertices `v₀, v₁, v₂, v₃` with exact
`K_{2,2}` edges `{v₀, v₂} × {v₁, v₃}`! -/
private lemma cycle_length_four_structure {V : Type*} [DecidableEq V] {G : SimpleGraph V} {a : V}
    {c : G.Walk a a} (hc : c.IsCycle) (hlen : c.length = 4) :
    ∃ v₀ v₁ v₂ v₃ : V,
      v₀ ≠ v₁ ∧ v₀ ≠ v₂ ∧ v₀ ≠ v₃ ∧ v₁ ≠ v₂ ∧ v₁ ≠ v₃ ∧ v₂ ≠ v₃ ∧
      (∀ w : V, w ∈ c.support ↔ w = v₀ ∨ w = v₁ ∨ w = v₂ ∨ w = v₃) ∧
      s(v₀, v₁) ∈ c.edges ∧ s(v₁, v₂) ∈ c.edges ∧ s(v₂, v₃) ∈ c.edges ∧ s(v₃, v₀) ∈ c.edges := by
  cases h1 : c with
  | nil => simp [h1] at hlen
  | @cons _ v₁ _ h01 w1 =>
    cases h2 : w1 with
    | nil => simp [h1, h2] at hlen
    | @cons _ v₂ _ h12 w2 =>
      cases h3 : w2 with
      | nil => simp [h1, h2, h3] at hlen
      | @cons _ v₃ _ h23 w3 =>
        cases h4 : w3 with
        | nil => simp [h1, h2, h3, h4] at hlen
        | @cons _ v₄ _ h34 w4 =>
          cases h5 : w4 with
          | cons _ _ => simp [h1, h2, h3, h4, h5] at hlen
          | nil =>
            have hnd : c.support.tail.Nodup := hc.support_nodup
            rw [h1, h2, h3, h4, h5] at hnd
            simp only [Walk.support_cons, Walk.support_nil, List.tail_cons, List.nodup_cons,
              List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
            refine ⟨a, v₁, v₂, v₃,
              Ne.symm hnd.1.2.2, Ne.symm hnd.2.1.2, Ne.symm hnd.2.2.1,
              hnd.1.1, hnd.1.2.1, hnd.2.1.1, ?_, ?_, ?_, ?_, ?_⟩
            · intro w
              simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false]
              tauto
            · rw [Walk.edges_cons]; exact List.mem_cons_self
            · rw [Walk.edges_cons, Walk.edges_cons]; exact List.mem_cons_of_mem _ List.mem_cons_self
            · rw [Walk.edges_cons, Walk.edges_cons, Walk.edges_cons]
              exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
            · simp

/-- **Theorem 3 (`C4_kill_cycle`):**
ANY 4-cycle `c₁` (`c₁.length = 4`) and ANY edge-disjoint touching simple cycle `c₂` decompose
into TWO edge-disjoint simple paths! (ALL `Δ` — zero ordering casework via `K_{2,2}`!) -/
theorem C4_kill_cycle {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {a₁ a₂ : V} (c₁ : G.Walk a₁ a₁) (hc₁ : c₁.IsCycle) (hlen : c₁.length = 4)
    (c₂ : G.Walk a₂ a₂) (hc₂ : c₂.IsCycle)
    (hdisj : Disjoint c₁.toSubgraph.edgeSet c₂.toSubgraph.edgeSet)
    (htouch : ¬c₁.support.Disjoint c₂.support) :
    ∃ (P₁ P₂ : PathPiece G),
      Disjoint P₁.walk.toSubgraph.edgeSet P₂.walk.toSubgraph.edgeSet ∧
      P₁.walk.toSubgraph.edgeSet ∪ P₂.walk.toSubgraph.edgeSet =
        c₁.toSubgraph.edgeSet ∪ c₂.toSubgraph.edgeSet := by
  obtain ⟨v₀, v₁, v₂, v₃, h01, h02, h03, h12, h13, h23, hsupp, he01, he12, he23, he30⟩ :=
    cycle_length_four_structure hc₁ hlen
  -- Helper: any edge of `c₂` incident to `x ∈ c₁` cannot connect `x` to a `c₁`-neighbor of `x`!
  have hnot_c₁_edge : ∀ {x y : V}, s(x, y) ∈ c₁.edges → s(x, y) ∉ c₂.edges := fun h1 h2 =>
    Set.disjoint_left.mp hdisj ((Walk.mem_edges_toSubgraph c₁).mpr h1)
      ((Walk.mem_edges_toSubgraph c₂).mpr h2)
  by_cases hsub : ∀ w ∈ c₁.support, w ∈ c₂.support
  · -- `c₁.support ⊆ c₂.support`! Obtain incoming darts of `v₀, v₁, v₂, v₃` in `c₂.darts`!
    obtain ⟨d₀, hd₀, hd₀_snd⟩ := exists_incoming_dart_of_isCycle hc₂ (hsub v₀ ((hsupp v₀).mpr (Or.inl rfl)))
    obtain ⟨d₁, hd₁, hd₁_snd⟩ := exists_incoming_dart_of_isCycle hc₂ (hsub v₁ ((hsupp v₁).mpr (Or.inr (Or.inl rfl))))
    obtain ⟨d₂, hd₂, hd₂_snd⟩ := exists_incoming_dart_of_isCycle hc₂ (hsub v₂ ((hsupp v₂).mpr (Or.inr (Or.inr (Or.inl rfl)))))
    obtain ⟨d₃, hd₃, hd₃_snd⟩ := exists_incoming_dart_of_isCycle hc₂ (hsub v₃ ((hsupp v₃).mpr (Or.inr (Or.inr (Or.inr rfl)))))
    -- In `{v₀, v₂}`, AT LEAST ONE has `d.fst ∉ c₁.support` (otherwise `d₀ = (v₂ → v₀)` and `d₂ = (v₀ → v₂)` = 2-cycle!)
    have hex_even : (d₀.fst ∉ c₁.support) ∨ (d₂.fst ∉ c₁.support) := by
      by_contra hboth; push Not at hboth
      have h0_eq : d₀.fst = v₂ := by
        have he : s(d₀.fst, v₀) ∈ c₂.edges := hd₀_snd ▸ dart_edge_mem_edges hd₀
        rcases (hsupp d₀.fst).mp hboth.1 with h | h | h | h
        · exact absurd (h.trans hd₀_snd.symm) d₀.adj.ne
        · exact absurd (by simpa [h, Sym2.eq_swap] using he) (hnot_c₁_edge he01)
        · exact h
        · exact absurd (by simpa [h] using he) (hnot_c₁_edge he30)
      have h2_eq : d₂.fst = v₀ := by
        have he : s(d₂.fst, v₂) ∈ c₂.edges := hd₂_snd ▸ dart_edge_mem_edges hd₂
        rcases (hsupp d₂.fst).mp hboth.2 with h | h | h | h
        · exact h
        · exact absurd (by simpa [h] using he) (hnot_c₁_edge he12)
        · exact absurd (h.trans hd₂_snd.symm) d₂.adj.ne
        · exact absurd (by simpa [h, Sym2.eq_swap] using he) (hnot_c₁_edge he23)
      have hsymm : d₂ = d₀.symm := Dart.ext _ _ (Prod.ext (h2_eq.trans hd₀_snd.symm) (hd₂_snd.trans h0_eq.symm))
      exact symm_dart_not_mem_of_isCycle hc₂ hd₀ (hsymm ▸ hd₂)
    -- Symmetrically, in `{v₁, v₃}`, AT LEAST ONE has `d.fst ∉ c₁.support`!
    have hex_odd : (d₁.fst ∉ c₁.support) ∨ (d₃.fst ∉ c₁.support) := by
      by_contra hboth; push Not at hboth
      have h1_eq : d₁.fst = v₃ := by
        have he : s(d₁.fst, v₁) ∈ c₂.edges := hd₁_snd ▸ dart_edge_mem_edges hd₁
        rcases (hsupp d₁.fst).mp hboth.1 with h | h | h | h
        · exact absurd (by simpa [h] using he) (hnot_c₁_edge he01)
        · exact absurd (h.trans hd₁_snd.symm) d₁.adj.ne
        · exact absurd (by simpa [h, Sym2.eq_swap] using he) (hnot_c₁_edge he12)
        · exact h
      have h3_eq : d₃.fst = v₁ := by
        have he : s(d₃.fst, v₃) ∈ c₂.edges := hd₃_snd ▸ dart_edge_mem_edges hd₃
        rcases (hsupp d₃.fst).mp hboth.2 with h | h | h | h
        · exact absurd (by simpa [h, Sym2.eq_swap] using he) (hnot_c₁_edge he30)
        · exact h
        · exact absurd (by simpa [h] using he) (hnot_c₁_edge he23)
        · exact absurd (h.trans hd₃_snd.symm) d₃.adj.ne
      have hsymm : d₃ = d₁.symm := Dart.ext _ _ (Prod.ext (h3_eq.trans hd₁_snd.symm) (hd₃_snd.trans h1_eq.symm))
      exact symm_dart_not_mem_of_isCycle hc₂ hd₁ (hsymm ▸ hd₃)
    -- Every pair `{v₀, v₂} × {v₁, v₃}` is an edge of `c₁`!
    rcases hex_even with h0 | h2 <;> rcases hex_odd with h1 | h3
    · exact two_cycles_same_orient_split c₁ hc₁ c₂ hc₂ hdisj hsub he01 hd₀ hd₀_snd h0 hd₁ hd₁_snd h1
    · exact two_cycles_same_orient_split c₁ hc₁ c₂ hc₂ hdisj hsub (by simpa [Sym2.eq_swap] using he30)
        hd₀ hd₀_snd h0 hd₃ hd₃_snd h3
    · exact two_cycles_same_orient_split c₁ hc₁ c₂ hc₂ hdisj hsub (by simpa [Sym2.eq_swap] using he12)
        hd₂ hd₂_snd h2 hd₁ hd₁_snd h1
    · exact two_cycles_same_orient_split c₁ hc₁ c₂ hc₂ hdisj hsub he23 hd₂ hd₂_snd h2 hd₃ hd₃_snd h3
  · -- `¬(c₁.support ⊆ c₂.support)`: `u ∈ c₁ ∩ c₂` has `v₁' ∉ c₂`, AND at most 1 of `u`'s 2 distinct
    -- `c₂`-neighbors can be `opp(u) ∈ c₁`, so at least one `c₂`-neighbor lies outside `c₁` -> `S3`!
    obtain ⟨u, w₁, he₁, hu2, hw₁_not⟩ := exists_leaving_edge_of_not_subset htouch hsub
    obtain ⟨x₁, x₂, hx12, hex1, hex2⟩ := exists_two_cycle_neighbors hc₂ hu2
    have hu1 : u ∈ c₁.support := Walk.fst_mem_support_of_mem_edges c₁ he₁
    have hex_out : ∃ v₂ : V, s(u, v₂) ∈ c₂.edges ∧ v₂ ∉ c₁.support := by
      by_cases hx1_in : x₁ ∉ c₁.support
      · exact ⟨x₁, hex1, hx1_in⟩
      · by_cases hx2_in : x₂ ∉ c₁.support
        · exact ⟨x₂, hex2, hx2_in⟩
        · exfalso
          push Not at hx1_in hx2_in
          have hux1 : u ≠ x₁ := (Walk.adj_of_mem_edges c₂ hex1).ne
          have hux2 : u ≠ x₂ := (Walk.adj_of_mem_edges c₂ hex2).ne
          -- Both `x₁, x₂ ∈ c₁.support \ {u}` are non-`c₁`-neighbors of `u`, so BOTH must equal `opp(u)`!
          rcases (hsupp u).mp hu1 with rfl | rfl | rfl | rfl
          · have h1 : x₁ = v₂ := by
              rcases (hsupp x₁).mp hx1_in with rfl | rfl | rfl | rfl
              · exact absurd rfl hux1
              · exact absurd hex1 (hnot_c₁_edge he01)
              · rfl
              · exact absurd (by simpa [Sym2.eq_swap] using hex1) (hnot_c₁_edge he30)
            have h2 : x₂ = v₂ := by
              rcases (hsupp x₂).mp hx2_in with rfl | rfl | rfl | rfl
              · exact absurd rfl hux2
              · exact absurd hex2 (hnot_c₁_edge he01)
              · rfl
              · exact absurd (by simpa [Sym2.eq_swap] using hex2) (hnot_c₁_edge he30)
            exact hx12 (h1.trans h2.symm)
          · have h1 : x₁ = v₃ := by
              rcases (hsupp x₁).mp hx1_in with rfl | rfl | rfl | rfl
              · exact absurd (by simpa [Sym2.eq_swap] using hex1) (hnot_c₁_edge he01)
              · exact absurd rfl hux1
              · exact absurd hex1 (hnot_c₁_edge he12)
              · rfl
            have h2 : x₂ = v₃ := by
              rcases (hsupp x₂).mp hx2_in with rfl | rfl | rfl | rfl
              · exact absurd (by simpa [Sym2.eq_swap] using hex2) (hnot_c₁_edge he01)
              · exact absurd rfl hux2
              · exact absurd hex2 (hnot_c₁_edge he12)
              · rfl
            exact hx12 (h1.trans h2.symm)
          · have h1 : x₁ = v₀ := by
              rcases (hsupp x₁).mp hx1_in with rfl | rfl | rfl | rfl
              · rfl
              · exact absurd (by simpa [Sym2.eq_swap] using hex1) (hnot_c₁_edge he12)
              · exact absurd rfl hux1
              · exact absurd hex1 (hnot_c₁_edge he23)
            have h2 : x₂ = v₀ := by
              rcases (hsupp x₂).mp hx2_in with rfl | rfl | rfl | rfl
              · rfl
              · exact absurd (by simpa [Sym2.eq_swap] using hex2) (hnot_c₁_edge he12)
              · exact absurd rfl hux2
              · exact absurd hex2 (hnot_c₁_edge he23)
            exact hx12 (h1.trans h2.symm)
          · have h1 : x₁ = v₁ := by
              rcases (hsupp x₁).mp hx1_in with rfl | rfl | rfl | rfl
              · exact absurd hex1 (hnot_c₁_edge he30)
              · rfl
              · exact absurd (by simpa [Sym2.eq_swap] using hex1) (hnot_c₁_edge he23)
              · exact absurd rfl hux1
            have h2 : x₂ = v₁ := by
              rcases (hsupp x₂).mp hx2_in with rfl | rfl | rfl | rfl
              · exact absurd hex2 (hnot_c₁_edge he30)
              · rfl
              · exact absurd (by simpa [Sym2.eq_swap] using hex2) (hnot_c₁_edge he23)
              · exact absurd rfl hux2
            exact hx12 (h1.trans h2.symm)
    obtain ⟨v₂, he₂, hv₂_not⟩ := hex_out
    obtain ⟨P₁, P₂, h12, hcov, _⟩ := two_cycles_touch_split c₁ hc₁ c₂ hc₂ hdisj he₁ hw₁_not he₂ hv₂_not
    exact ⟨P₁, P₂, h12, hcov⟩

/-- Helper: in any connected graph `G`, if a cycle `C` has `C.walk.length < Fintype.card V`, then
`G` has an edge outside `C` with an endpoint in `C.walk.support`! -/
private lemma exists_edge_leaving_cycle_of_connected {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hconn : G.Connected) {a : V} (c : G.Walk a a) (hc : c.IsCycle)
    (hlt : c.length < Fintype.card V) :
    ∃ u v : V, G.Adj u v ∧ u ∈ c.support ∧ v ∉ c.support := by
  have hcard : c.support.toFinset.card ≤ c.length := by
    have htail : c.support.toFinset = c.support.tail.toFinset := by
      ext x
      simp only [List.mem_toFinset]
      cases hc_eq : c with
      | nil => exact absurd (hc_eq ▸ hc) Walk.not_isCycle_nil
      | cons _ q =>
        simp only [Walk.support_cons, List.tail_cons, List.mem_cons]
        exact ⟨fun h => h.elim (fun h' => h' ▸ Walk.end_mem_support q) id, Or.inr⟩
    rw [htail]
    calc c.support.tail.toFinset.card
        ≤ c.support.tail.length := List.toFinset_card_le _
      _ = c.length := by rw [List.length_tail, c.length_support]; omega
  have hex_out : ∃ z : V, z ∉ c.support := by
    by_contra hall; push Not at hall
    have huniv : c.support.toFinset = Finset.univ := by
      ext x; simp [hall x]
    have h1 := congrArg Finset.card huniv
    rw [Finset.card_univ] at h1
    omega
  rcases hex_out with ⟨z, hz⟩
  obtain ⟨w⟩ := hconn a z
  suffices ∀ {s t : V} (q : G.Walk s t), s ∈ c.support → t ∉ c.support →
      ∃ u v : V, G.Adj u v ∧ u ∈ c.support ∧ v ∉ c.support from
    this w (Walk.start_mem_support c) hz
  intro s t q hs ht
  induction q with
  | nil => exact absurd hs ht
  | @cons x y _ hxy q' ih =>
    by_cases hy : y ∈ c.support
    · exact ih hy ht
    · exact ⟨x, y, hxy, hs, hy⟩

/-- Helper: in `IsMinCycleDecomp G B D`, no two distinct cycles `C₁, C₂` can split into 2 paths! -/
private lemma minimal_no_cycle_pair_split {V : Type*} {G : SimpleGraph V} {B : ℕ}
    {D : List (Piece G)} (hmin : IsMinCycleDecomp G B D)
    {i j : Fin D.length} (hij : i ≠ j) {C₁ C₂ : CyclePiece G}
    (hi : D[i.val] = Piece.cycle C₁) (hj : D[j.val] = Piece.cycle C₂) :
    ¬∃ (P₁ P₂ : PathPiece G),
      Disjoint P₁.walk.toSubgraph.edgeSet P₂.walk.toSubgraph.edgeSet ∧
      P₁.walk.toSubgraph.edgeSet ∪ P₂.walk.toSubgraph.edgeSet =
        C₁.walk.toSubgraph.edgeSet ∪ C₂.walk.toSubgraph.edgeSet := by
  rintro ⟨P₁, P₂, h12, hcov⟩
  obtain ⟨D', hD', hlen', hcyc'⟩ :=
    replace_two_with_two hmin.decomp hij (Piece.path P₁) (Piece.path P₂) h12
      (by rw [hi, hj]; exact hcov)
  rw [hi, hj] at hcyc'
  simp only [cycleCount_cons_path, cycleCount_cons_cycle, cycleCount_nil] at hcyc'
  have hle := hmin.min_cycles D' hD' (hlen'.symm ▸ hmin.len_le)
  omega

/-- **Theorem 4 (`minimal_four_le_all_cycles`):**
In ANY connected graph `G` with `4 ≤ Fintype.card V` and ANY `IsMinCycleDecomp G B D` (ALL `Δ`!),
EVERY cycle in `D` has length **`≥ 4`**! -/
theorem minimal_four_le_all_cycles {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hconn : G.Connected) (hcard : 4 ≤ Fintype.card V)
    {B : ℕ} {D : List (Piece G)} (hmin : IsMinCycleDecomp G B D)
    {i : Fin D.length} {C : CyclePiece G} (hi : D[i.val] = Piece.cycle C) :
    4 ≤ C.walk.length := by
  have hge3 : 3 ≤ C.walk.length := C.isCycle.three_le_length
  by_contra hlt4
  have hlen3 : C.walk.length = 3 := by omega
  obtain ⟨u, v, huv, huC, hvC⟩ :=
    exists_edge_leaving_cycle_of_connected hconn C.walk C.isCycle (by omega)
  have heG : s(u, v) ∈ G.edgeSet := huv
  rw [← hmin.decomp.2] at heG
  rcases Set.mem_iUnion₂.mp heG with ⟨piece, hmem, he_piece⟩
  rw [List.mem_iff_getElem] at hmem
  rcases hmem with ⟨j, hj, rfl⟩
  have hji : (⟨j, hj⟩ : Fin D.length) ≠ i := by
    intro heq
    have hval : j = i.val := congrArg Fin.val heq
    subst hval
    rw [hi] at he_piece
    exact hvC (Walk.snd_mem_support_of_mem_edges C.walk ((Walk.mem_edges_toSubgraph C.walk).mp he_piece))
  cases hp : D[j] with
  | path P =>
    rw [hp] at he_piece
    have huP : u ∈ P.walk.support :=
      Walk.fst_mem_support_of_mem_edges P.walk ((Walk.mem_edges_toSubgraph P.walk).mp he_piece)
    exact minimal_no_path_touches_C3 hmin hji hp hi hlen3 huP huC
  | cycle C₂ =>
    rw [hp] at he_piece
    have huC₂ : u ∈ C₂.walk.support :=
      Walk.fst_mem_support_of_mem_edges C₂.walk ((Walk.mem_edges_toSubgraph C₂.walk).mp he_piece)
    have hdisj : Disjoint C.walk.toSubgraph.edgeSet C₂.walk.toSubgraph.edgeSet := by
      have := piecePairwiseDisj_getElem_disjoint hmin.decomp.1 hji.symm
      rwa [hi, hp] at this
    have htouch : ¬C.walk.support.Disjoint C₂.walk.support := fun hd => hd huC huC₂
    exact minimal_no_cycle_pair_split hmin hji.symm hi hp
      (C3_kill_cycle C.walk C.isCycle hlen3 C₂.walk C₂.isCycle hdisj htouch)

/-- **Theorem 5 (`minimal_five_le_all_cycles`):**
In ANY connected graph `G` with `5 ≤ Fintype.card V` and ANY `IsMinCycleDecomp G B D` (ALL `Δ`!),
EVERY cycle in `D` has length **`≥ 5`**! -/
theorem minimal_five_le_all_cycles {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hconn : G.Connected) (hcard : 5 ≤ Fintype.card V)
    {B : ℕ} {D : List (Piece G)} (hmin : IsMinCycleDecomp G B D)
    {i : Fin D.length} {C : CyclePiece G} (hi : D[i.val] = Piece.cycle C) :
    5 ≤ C.walk.length := by
  have hge4 : 4 ≤ C.walk.length := minimal_four_le_all_cycles hconn (by omega) hmin hi
  by_contra hlt5
  have hlen4 : C.walk.length = 4 := by omega
  obtain ⟨u, v, huv, huC, hvC⟩ :=
    exists_edge_leaving_cycle_of_connected hconn C.walk C.isCycle (by omega)
  have heG : s(u, v) ∈ G.edgeSet := huv
  rw [← hmin.decomp.2] at heG
  rcases Set.mem_iUnion₂.mp heG with ⟨piece, hmem, he_piece⟩
  rw [List.mem_iff_getElem] at hmem
  rcases hmem with ⟨j, hj, rfl⟩
  have hji : (⟨j, hj⟩ : Fin D.length) ≠ i := by
    intro heq
    have hval : j = i.val := congrArg Fin.val heq
    subst hval
    rw [hi] at he_piece
    exact hvC (Walk.snd_mem_support_of_mem_edges C.walk ((Walk.mem_edges_toSubgraph C.walk).mp he_piece))
  cases hp : D[j] with
  | path P =>
    rw [hp] at he_piece
    have huP : u ∈ P.walk.support :=
      Walk.fst_mem_support_of_mem_edges P.walk ((Walk.mem_edges_toSubgraph P.walk).mp he_piece)
    exact minimal_no_path_touches_C4 hmin hji hp hi hlen4 huP huC
  | cycle C₂ =>
    rw [hp] at he_piece
    have huC₂ : u ∈ C₂.walk.support :=
      Walk.fst_mem_support_of_mem_edges C₂.walk ((Walk.mem_edges_toSubgraph C₂.walk).mp he_piece)
    have hdisj : Disjoint C.walk.toSubgraph.edgeSet C₂.walk.toSubgraph.edgeSet := by
      have := piecePairwiseDisj_getElem_disjoint hmin.decomp.1 hji.symm
      rwa [hi, hp] at this
    have htouch : ¬C.walk.support.Disjoint C₂.walk.support := fun hd => hd huC huC₂
    exact minimal_no_cycle_pair_split hmin hji.symm hi hp
      (C4_kill_cycle C.walk C.isCycle hlen4 C₂.walk C₂.isCycle hdisj htouch)

/- ## 4. Zero Pure-Cycle Theorem (`minimal_pos_pathCount_of_delta_le_four`) -/

private def pieceEdges {V : Type*} [DecidableEq V] {G : SimpleGraph V} : Piece G → Finset (Sym2 V)
  | Piece.path P => P.walk.edges.toFinset
  | Piece.cycle C => C.walk.edges.toFinset

private lemma mem_pieceEdges_iff {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (P : Piece G) (e : Sym2 V) : e ∈ pieceEdges P ↔ e ∈ P.edgeSet := by
  cases P with
  | path Q => simp [pieceEdges, Piece.edgeSet, Piece.toSubgraph]
  | cycle C => simp [pieceEdges, Piece.edgeSet, Piece.toSubgraph]

/-- Helper: edge-count of a pairwise edge-disjoint list of `Piece G` is at most `G.edgeFinset.card`! -/
private lemma sum_pieceEdges_le_card_edgeFinset {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (D : List (Piece G)) (hdisj : PiecePairwiseDisj D)
    (hsub : ∀ P ∈ D, P.edgeSet ⊆ G.edgeSet) :
    (D.map (fun P => (pieceEdges P).card)).sum ≤ G.edgeFinset.card := by
  have hsum_eq : ∀ (L : List (Piece G)), PiecePairwiseDisj L →
      (L.map (fun P => (pieceEdges P).card)).sum =
      (L.foldr (fun P acc => pieceEdges P ∪ acc) ∅).card := by
    intro L hL
    induction L with
    | nil => simp
    | cons b L' ihL =>
      have hb := List.pairwise_cons.mp hL
      have hdisj_b : Disjoint (pieceEdges b) (L'.foldr (fun P acc => pieceEdges P ∪ acc) ∅) := by
        rw [Finset.disjoint_left]
        intro e he1 he2
        have hex : ∃ P ∈ L', e ∈ pieceEdges P := by
          clear ihL hb hL
          induction L' with
          | nil => simp at he2
          | cons q qs ihq =>
            simp only [List.foldr_cons, Finset.mem_union] at he2
            rcases he2 with hq | hqs
            · exact ⟨q, List.mem_cons_self, hq⟩
            · obtain ⟨P, hP, heP⟩ := ihq hqs
              exact ⟨P, List.mem_cons_of_mem _ hP, heP⟩
        rcases hex with ⟨P, hP, heP⟩
        exact Set.disjoint_left.mp (hb.1 P hP)
          ((mem_pieceEdges_iff b e).mp he1) ((mem_pieceEdges_iff P e).mp heP)
      simp only [List.map_cons, List.sum_cons, List.foldr_cons]
      rw [Finset.card_union_of_disjoint hdisj_b, ihL hb.2]
  rw [hsum_eq D hdisj]
  apply Finset.card_le_card
  intro e he
  have hex : ∃ P ∈ D, e ∈ pieceEdges P := by
    clear hdisj hsum_eq hsub
    induction D with
    | nil => simp at he
    | cons q qs ihq =>
      simp only [List.foldr_cons, Finset.mem_union] at he
      rcases he with hq | hqs
      · exact ⟨q, List.mem_cons_self, hq⟩
      · obtain ⟨P, hP, heP⟩ := ihq hqs
        exact ⟨P, List.mem_cons_of_mem _ hP, heP⟩
  rcases hex with ⟨P, hP, heP⟩
  exact SimpleGraph.mem_edgeFinset.mpr (hsub P hP ((mem_pieceEdges_iff P e).mp heP))

/-- **Theorem 6 (`minimal_pos_pathCount_of_delta_le_four`):**
For ANY connected graph `G` with `6 ≤ Fintype.card V` and `∀ v, G.degree v ≤ 4`, in ANY
`IsMinCycleDecomp G B D` with `Fintype.card V / 2 ≤ B` and `0 < cycleCount D`, we MUST have
**`1 ≤ pathCount D`**! -/
theorem minimal_pos_pathCount_of_delta_le_four {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hcard : 6 ≤ Fintype.card V)
    (hdeg4 : ∀ v : V, G.degree v ≤ 4)
    {B : ℕ} (hB : Fintype.card V / 2 ≤ B)
    {D : List (Piece G)} (hmin : IsMinCycleDecomp G B D)
    (hpos : 0 < cycleCount D) :
    1 ≤ pathCount D := by
  by_contra h0
  have hpc0 : pathCount D = 0 := by omega
  have hD_len_eq_B : D.length = B := minimal_no_spare_slot hmin hpos
  -- Every piece in `D` is a cycle, hence has `≥ 5` edges!
  have hall_ge5 : ∀ P ∈ D, 5 ≤ (pieceEdges P).card := by
    intro P hP
    rw [List.mem_iff_getElem] at hP
    rcases hP with ⟨i, hi, rfl⟩
    cases hDi : D[i] with
    | path Q =>
      exfalso
      have hpos_p : 0 < pathCount D := by
        unfold pathCount
        rw [List.countP_pos_iff]
        exact ⟨Piece.path Q, hDi ▸ List.getElem_mem hi, rfl⟩
      omega
    | cycle C =>
      have hlen5 : 5 ≤ C.walk.length :=
        minimal_five_le_all_cycles hconn (by omega) hmin (i := ⟨i, hi⟩) hDi
      have hcard_eq : (pieceEdges (Piece.cycle C)).card = C.walk.length := by
        simp only [pieceEdges, List.toFinset_card_of_nodup C.isCycle.isTrail.edges_nodup, Walk.length_edges]
      omega
  -- Sum of piece edge counts ≥ 5 * D.length!
  have hsum_ge_aux : ∀ L : List (Piece G), (∀ P ∈ L, 5 ≤ (pieceEdges P).card) →
      5 * L.length ≤ (L.map (fun P => (pieceEdges P).card)).sum := by
    intro L hL
    induction L with
    | nil => simp
    | cons a L' ih =>
      simp only [List.length_cons, List.map_cons, List.sum_cons]
      have ha := hL a List.mem_cons_self
      have hL' := ih (fun P hP => hL P (List.mem_cons_of_mem _ hP))
      omega
  have hsum_ge : 5 * D.length ≤ (D.map (fun P => (pieceEdges P).card)).sum := hsum_ge_aux D hall_ge5
  have hsub : ∀ P ∈ D, P.edgeSet ⊆ G.edgeSet := fun P hP e he => by
    rw [← hmin.decomp.2]
    exact Set.mem_iUnion₂.mpr ⟨P, hP, he⟩
  have hsum_le_m : (D.map (fun P => (pieceEdges P).card)).sum ≤ G.edgeFinset.card :=
    sum_pieceEdges_le_card_edgeFinset D hmin.decomp.1 hsub
  -- Handshaking lemma: `2 * G.edgeFinset.card = ∑ v, G.degree v ≤ 4 * Fintype.card V`!
  have hshake : 2 * G.edgeFinset.card ≤ 4 * Fintype.card V := by
    rw [← SimpleGraph.sum_degrees_eq_twice_card_edges]
    calc ∑ v : V, G.degree v ≤ ∑ _v : V, 4 := Finset.sum_le_sum (fun v _ => hdeg4 v)
      _ = 4 * Fintype.card V := by simp [mul_comm]
  omega

/- ## 5. Shared-Endpoint Exclusion on Cycles in `Δ ≤ 4` (`shared_endpoint_kills_cycle_delta4`) -/

/-- Helper: in `IsMinCycleDecomp G B D`, if a path `P` has endpoint `x ∈ C.walk.support` (for a
cycle `C` in `D`), then EVERY `C`-neighbor `y` of `x` lies in `P.walk.support`! -/
private lemma cycle_neighbor_mem_path_of_endpoint {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {B : ℕ} {D : List (Piece G)} (hmin : IsMinCycleDecomp G B D)
    {i k : Fin D.length} (hik : i ≠ k) {P : PathPiece G} {C : CyclePiece G}
    (hi : D[i.val] = Piece.path P) (hk : D[k.val] = Piece.cycle C)
    {x y : V} (hx_end : x = P.fst ∨ x = P.snd) (hxy : s(x, y) ∈ C.walk.edges) :
    y ∈ P.walk.support := by
  have hdisj : Disjoint P.walk.toSubgraph.edgeSet C.walk.toSubgraph.edgeSet := by
    have := piecePairwiseDisj_getElem_disjoint hmin.decomp.1 hik
    rwa [hi, hk] at this
  have hns : NotTwoPathSplittable P C.walk := minimal_notTwoPathSplittable hmin hik hi hk
  rcases hx_end with rfl | rfl
  · by_contra hy_not
    have hx_mem : P.fst ∈ P.walk.support := Walk.start_mem_support P.walk
    have hfirst : ∀ u ∈ (P.walk.takeUntil P.fst hx_mem).support, u ∈ C.walk.support → u = P.fst := by
      intro u hu _
      rw [takeUntil_start P.walk hx_mem] at hu; simpa using hu
    have hy_not_drop : y ∉ (P.walk.dropUntil P.fst hx_mem).support := by
      intro hy_d
      exact hy_not (Walk.support_dropUntil_subset_support P.walk hx_mem hy_d)
    obtain ⟨P₁, P₂, h12, hcov, _⟩ :=
      cycle_path_first_hit_split P C.walk C.isCycle hdisj hx_mem hfirst hxy hy_not_drop
    exact hns ⟨P₁, P₂, h12, hcov⟩
  · -- Reverse `P` so `P.snd` becomes the start vertex!
    let Prev : PathPiece G := ⟨P.snd, P.fst, P.walk.reverse, P.isPath.reverse, P.ne_ends.symm⟩
    have hPrev_edge : Prev.walk.toSubgraph.edgeSet = P.walk.toSubgraph.edgeSet := by
      ext e; simp [Prev]
    have hdisj' : Disjoint Prev.walk.toSubgraph.edgeSet C.walk.toSubgraph.edgeSet := by
      rwa [hPrev_edge]
    by_contra hy_not
    have hx_mem : Prev.fst ∈ Prev.walk.support := Walk.start_mem_support Prev.walk
    have hfirst : ∀ u ∈ (Prev.walk.takeUntil Prev.fst hx_mem).support, u ∈ C.walk.support → u = Prev.fst := by
      intro u hu _
      rw [takeUntil_start Prev.walk hx_mem] at hu; simpa using hu
    have hy_not_drop : y ∉ (Prev.walk.dropUntil Prev.fst hx_mem).support := by
      intro hy_d
      have : y ∈ Prev.walk.support := Walk.support_dropUntil_subset_support Prev.walk hx_mem hy_d
      exact hy_not (by simpa [Prev] using this)
    obtain ⟨P₁, P₂, h12, hcov, _⟩ :=
      cycle_path_first_hit_split Prev C.walk C.isCycle hdisj' hx_mem hfirst hxy hy_not_drop
    rw [hPrev_edge] at hcov
    exact hns ⟨P₁, P₂, h12, hcov⟩

/-- Helper: if `y ∈ P.walk.support`, then `P` contributes `≥ 1` incident edge at `y`! -/
private lemma one_le_card_incEdges_of_mem_path {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {P : PathPiece G} {y : V} (hy : y ∈ P.walk.support) :
    1 ≤ (incEdges P.walk.toSubgraph y).card := by
  classical
  by_cases hy1 : y = P.fst
  · subst hy1
    rcases P with ⟨a, b, w, _, hne⟩
    cases w with
    | nil => exact absurd rfl hne
    | @cons _ z _ haz _ =>
      exact Finset.card_pos.mpr ⟨s(a, z), by simp [incEdges]⟩
  · obtain ⟨w, _, h_wy, _, hP_eq⟩ := split_walk_before_vertex' P.walk hy hy1
    have he : s(w, y) ∈ P.walk.edges := by rw [hP_eq, Walk.edges_append, Walk.edges_cons]; simp
    exact Finset.card_pos.mpr ⟨s(w, y), by simp [incEdges, he]⟩

/-- **Theorem 7 (`shared_endpoint_kills_cycle_delta4`):**
For ANY graph `G` with `∀ v, G.degree v ≤ 4` and ANY `IsMinCycleDecomp G B D`, NO two distinct
paths `P₁, P₂ ∈ D` (`D[i] = Piece.path P₁`, `D[j] = Piece.path P₂`, `i ≠ j`) can share an
endpoint `x` lying on ANY cycle `C ∈ D` (`D[k] = Piece.cycle C`, `x ∈ C.walk.support`)! -/
theorem shared_endpoint_kills_cycle_delta4 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hdeg4 : ∀ v : V, G.degree v ≤ 4)
    {B : ℕ} {D : List (Piece G)} (hmin : IsMinCycleDecomp G B D)
    {i j k : Fin D.length} (hij : i ≠ j)
    {P₁ P₂ : PathPiece G} {C : CyclePiece G}
    (hi : D[i.val] = Piece.path P₁) (hj : D[j.val] = Piece.path P₂) (hk : D[k.val] = Piece.cycle C)
    {x : V} (hx1 : x = P₁.fst ∨ x = P₁.snd) (hx2 : x = P₂.fst ∨ x = P₂.snd)
    (hxC : x ∈ C.walk.support) :
    False := by
  classical
  have hik : i ≠ k := fun h => by subst h; rw [hi] at hk; cases hk
  have hjk : j ≠ k := fun h => by subst h; rw [hj] at hk; cases hk
  -- `x` has TWO distinct `C`-neighbors `y₁ ≠ y₂`, both ≠ `x`!
  obtain ⟨y₁, y₂, hy12, hxy1, hxy2⟩ := exists_two_cycle_neighbors C.isCycle hxC
  have hxy1_ne : y₁ ≠ x := (Walk.adj_of_mem_edges C.walk hxy1).ne.symm
  have hxy2_ne : y₂ ≠ x := (Walk.adj_of_mem_edges C.walk hxy2).ne.symm
  -- By `S1`, BOTH `y₁` and `y₂` lie in BOTH `P₁.walk.support` AND `P₂.walk.support`!
  have hy1_P1 : y₁ ∈ P₁.walk.support := cycle_neighbor_mem_path_of_endpoint hmin hik hi hk hx1 hxy1
  have hy2_P1 : y₂ ∈ P₁.walk.support := cycle_neighbor_mem_path_of_endpoint hmin hik hi hk hx1 hxy2
  have hy1_P2 : y₁ ∈ P₂.walk.support := cycle_neighbor_mem_path_of_endpoint hmin hjk hj hk hx2 hxy1
  have hy2_P2 : y₂ ∈ P₂.walk.support := cycle_neighbor_mem_path_of_endpoint hmin hjk hj hk hx2 hxy2
  -- Neither `y₁` nor `y₂` can be INTERNAL to `P₁`: otherwise `deg_C(y) + deg_{P₁}(y) + deg_{P₂}(y) ≥ 2 + 2 + 1 = 5 > 4`!
  have hnot_internal : ∀ y : V, y ∈ C.walk.support → y ∈ P₁.walk.support → y ∈ P₂.walk.support →
      y = P₁.fst ∨ y = P₁.snd := by
    intro y hyC hyP1 hyP2
    by_contra hnot
    push Not at hnot
    have hdisj1C : Disjoint P₁.walk.toSubgraph.edgeSet C.walk.toSubgraph.edgeSet := by
      have := piecePairwiseDisj_getElem_disjoint hmin.decomp.1 hik
      rwa [hi, hk] at this
    have hdisj12 : Disjoint P₁.walk.toSubgraph.edgeSet P₂.walk.toSubgraph.edgeSet := by
      have := piecePairwiseDisj_getElem_disjoint hmin.decomp.1 hij
      rwa [hi, hj] at this
    have hdisj2C : Disjoint P₂.walk.toSubgraph.edgeSet C.walk.toSubgraph.edgeSet := by
      have := piecePairwiseDisj_getElem_disjoint hmin.decomp.1 hjk
      rwa [hj, hk] at this
    -- By `internal_hit_edges_in_union_of_deg_le_four`, EVERY edge incident to `y` lies in `P₁ ∪ C`!
    have hall := internal_hit_edges_in_union_of_deg_le_four P₁ C.walk C.isCycle hdisj1C
      hyP1 hnot.1 hnot.2 hyC (hdeg4 y)
    -- Yet `P₂` has an edge incident to `y`, disjoint from BOTH `P₁` AND `C` — contradiction!
    have hpos2 : 0 < (incEdges P₂.walk.toSubgraph y).card :=
      Nat.lt_of_lt_of_le Nat.zero_lt_one (one_le_card_incEdges_of_mem_path hyP2)
    obtain ⟨e, he⟩ := Finset.card_pos.mp hpos2
    simp only [incEdges, Finset.mem_filter, Finset.mem_univ, true_and] at he
    induction e using Sym2.ind with
    | _ a b =>
      rcases Sym2.mem_iff.mp he.2 with rfl | rfl
      · have hadj : G.Adj y b := Walk.adj_of_mem_edges P₂.walk ((Walk.mem_edges_toSubgraph P₂.walk).mp he.1)
        rcases hall b hadj with h1 | hC
        · exact Set.disjoint_left.mp hdisj12 h1 he.1
        · exact Set.disjoint_left.mp hdisj2C he.1 hC
      · have hadj : G.Adj y a := (Walk.adj_of_mem_edges P₂.walk ((Walk.mem_edges_toSubgraph P₂.walk).mp he.1)).symm
        rcases hall a hadj with h1 | hC
        · exact Set.disjoint_left.mp hdisj12 h1 (by simpa [Sym2.eq_swap] using he.1)
        · exact Set.disjoint_left.mp hdisj2C (by simpa [Sym2.eq_swap] using he.1) hC
  have hy1_end := hnot_internal y₁ (Walk.snd_mem_support_of_mem_edges C.walk hxy1) hy1_P1 hy1_P2
  have hy2_end := hnot_internal y₂ (Walk.snd_mem_support_of_mem_edges C.walk hxy2) hy2_P1 hy2_P2
  -- Both `y₁` and `y₂` are endpoints of `P₁` distinct from `x` (also an endpoint of `P₁`), contradicting `y₁ ≠ y₂`!
  rcases hx1 with rfl | rfl
  · rcases hy1_end with h1 | h1
    · exact hxy1_ne h1
    · rcases hy2_end with h2 | h2
      · exact hxy2_ne h2
      · exact hy12 (h1.trans h2.symm)
  · rcases hy1_end with h1 | h1
    · rcases hy2_end with h2 | h2
      · exact hy12 (h1.trans h2.symm)
      · exact hxy2_ne h2
    · exact hxy1_ne h1

end Erdos583.C1CycleAnnihilate
