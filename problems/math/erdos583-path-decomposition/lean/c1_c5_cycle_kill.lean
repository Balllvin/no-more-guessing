import C1Delta4VertexLock
import C3Delta4Close

/-!
# Complete `C₅` Cycle-Pair Annihilation & `Δ ≤ 4` 2-Connected `C₅` Structural Lock (`C1C5CycleKill`)

Imports `C1Delta4VertexLock` and `C3Delta4Close` (zero overlap!).

Main exported theorems (0 `sorry`, strictly `[propext, Classical.choice, Quot.sound]`):
1. **`C5_kill_cycle_of_not_subset`** (ALL `Δ`!):
   ANY 5-cycle `c₁` + ANY edge-disjoint touching simple cycle `c₂` with `¬(c₁.support ⊆ c₂.support)`
   decomposes into TWO edge-disjoint simple paths!
2. **`C5_kill_cycle_or_single_outside_arc`** (ALL `Δ`!):
   ANY 5-cycle `c₁` + ANY edge-disjoint simple cycle `c₂` with `c₁.support ⊆ c₂.support` EITHER
   decomposes into TWO edge-disjoint simple paths, OR `c₂` has at most ONE outside arc:
   - either `∀ w, w ∈ c₂.support ↔ w ∈ c₁.support` (`K₅ = C₅ ∪ C₅`), OR
   - `c₂` splits into a 4-edge simple chord path `pIn : x₀ ⇝ x₁` inside `c₁.support` (visiting all 5
     vertices of `c₁`) plus a single outside arc `pOut : x₁ ⇝ x₀` of length `≥ 2` whose internal
     vertices ALL lie outside `c₁.support`!
3. **`C5_cycle_touch_sealed_block_of_two_connected_delta4`** (`Δ ≤ 4`, 2-connected `n ≥ 6`, `3 ≤ B`):
   In ANY 2-connected `Δ ≤ 4` graph (`6 ≤ |V|`) with `IsMinCycleDecomp G B D` (`3 ≤ B`), NO other
   cycle `C₂ ∈ D` can touch a 5-cycle `C₁ ∈ D` EXCEPT via a sealed 2-edge-cut `K₅ - e` block
   `S = C₁.walk.support.toFinset` attached at TWO distinct outside vertices `a ≠ b` (eliminating
   `K₅` via `no_spanning_cycle_cycle_pair_delta4` and 1-subdivided `K₅` via spare-slot / cut-vertex
   contradiction — and directly instantiating `C3Delta4Close.IsSealedCycleBlock G S a b x₀ x₁`
   whenever `¬G.Adj a b`)!
4. **`unique_path_touches_C5_of_no_cycle_touch_delta4`**:
   In ANY connected `Δ ≤ 4` graph (`6 ≤ |V|`) with `IsMinCycleDecomp G B D`, if a 5-cycle `C₁ ∈ D`
   touches no other cycle of `D`, then there is a **UNIQUE** piece touching `C₁` — a single path
   `P ∈ D` with `C₁.walk.support ⊆ P.walk.support` (via `C3Delta4Close.minimal_C5_subset_P`),
   ZERO third pieces touching `C₁`, and EVERY edge incident to `C₁` lying in `P ∪ C₁`!
-/

namespace Erdos583.C1C5CycleKill

open SimpleGraph Erdos583.C6Api Erdos583.C6Lovasz Erdos583.C5BlockReduction
  Erdos583.C6LovaszFull Erdos583.C6LovaszExtremal
  Erdos583.C3CycleKill Erdos583.C3CycleKillExt Erdos583.C3MinCycleStruct
  Erdos583.C1CycleAnnihilate Erdos583.C1Delta4VertexLock Erdos583.C3Delta4Close

/- ## 1. 5-Cycle Representation & Dart/Path Helpers -/

private structure C5Data {V : Type*} {G : SimpleGraph V} {a : V} (c : G.Walk a a) where
  v₀ : V
  v₁ : V
  v₂ : V
  v₃ : V
  v₄ : V
  h01 : v₀ ≠ v₁
  h02 : v₀ ≠ v₂
  h03 : v₀ ≠ v₃
  h04 : v₀ ≠ v₄
  h12 : v₁ ≠ v₂
  h13 : v₁ ≠ v₃
  h14 : v₁ ≠ v₄
  h23 : v₂ ≠ v₃
  h24 : v₂ ≠ v₄
  h34 : v₃ ≠ v₄
  hsupp : ∀ w : V, w ∈ c.support ↔ w = v₀ ∨ w = v₁ ∨ w = v₂ ∨ w = v₃ ∨ w = v₄
  hadj01 : G.Adj v₀ v₁
  hadj12 : G.Adj v₁ v₂
  hadj23 : G.Adj v₂ v₃
  hadj34 : G.Adj v₃ v₄
  hadj40 : G.Adj v₄ v₀
  hedges : c.toSubgraph.edgeSet = {s(v₀, v₁), s(v₁, v₂), s(v₂, v₃), s(v₃, v₄), s(v₄, v₀)}

private lemma dart_edge_mem_edges' {V : Type*} {G : SimpleGraph V} {a b : V}
    {p : G.Walk a b} {d : G.Dart} (hd : d ∈ p.darts) : d.edge ∈ p.edges := by
  change d.edge ∈ p.darts.map Dart.edge
  exact List.mem_map.mpr ⟨d, hd, rfl⟩

private lemma split_walk_before_vertex'' {V : Type*} {G : SimpleGraph V} {a b v : V}
    (p : G.Walk a b) (hv : v ∈ p.support) (hva : v ≠ a) :
    ∃ (w : V) (pL : G.Walk a w) (h_wv : G.Adj w v) (pR : G.Walk v b),
      p = pL.append (Walk.cons h_wv pR) := by
  induction p with
  | nil =>
    simp only [Walk.support_nil, List.mem_singleton] at hv
    exact absurd hv hva
  | @cons x y z hxy q ih =>
    by_cases hvy : v = y
    · subst hvy; exact ⟨x, Walk.nil, hxy, q, rfl⟩
    · rw [Walk.support_cons, List.mem_cons] at hv
      obtain ⟨w, qL, h_wv, qR, hq⟩ := ih (hv.resolve_left hva) hvy
      exact ⟨w, Walk.cons hxy qL, h_wv, qR, by rw [hq]; rfl⟩

private lemma dart_snd_ne_start' {V : Type*} {G : SimpleGraph V} {a b : V}
    {p : G.Walk a b} (hp : p.IsPath) {d : G.Dart} (hd : d ∈ p.darts) : d.snd ≠ a := by
  intro heq
  cases p with
  | nil => simp at hd
  | @cons u v w huv q =>
    have hnd := hp.support_nodup
    rw [Walk.support_cons, List.nodup_cons] at hnd
    rw [Walk.darts_cons, List.mem_cons] at hd
    rcases hd with rfl | hq
    · exact hnd.1 (heq ▸ Walk.start_mem_support q)
    · have : ∀ {x y : V} (r : G.Walk x y) {d' : G.Dart}, d' ∈ r.darts → d'.snd ∈ r.support := by
        intro x y r d' hd'
        induction r with
        | nil => simp at hd'
        | cons _ r' ihr =>
          rw [Walk.darts_cons, List.mem_cons] at hd'
          rcases hd' with rfl | hr'
          · exact List.mem_cons_of_mem _ (Walk.start_mem_support r')
          · exact List.mem_cons_of_mem _ (ihr hr')
      exact hnd.1 (heq ▸ this q hq)

private lemma dart_eq_of_snd_eq' {V : Type*} {G : SimpleGraph V} {a b : V}
    {p : G.Walk a b} (hp : p.IsPath) {d₁ d₂ : G.Dart}
    (h1 : d₁ ∈ p.darts) (h2 : d₂ ∈ p.darts) (hsnd : d₁.snd = d₂.snd) : d₁ = d₂ := by
  induction p with
  | nil => simp at h1
  | @cons u v w huv q ih =>
    have hq : q.IsPath := hp.of_cons
    rw [Walk.darts_cons, List.mem_cons] at h1 h2
    rcases h1 with rfl | hq1 <;> rcases h2 with rfl | hq2
    · rfl
    · exact absurd hsnd.symm (dart_snd_ne_start' hq hq2)
    · exact absurd hsnd (dart_snd_ne_start' hq hq1)
    · exact ih hq hq1 hq2

private lemma symm_dart_not_mem' {V : Type*} {G : SimpleGraph V} {a : V}
    {c : G.Walk a a} (hc : c.IsCycle) {d : G.Dart} (hd : d ∈ c.darts) : d.symm ∉ c.darts := by
  intro hsymm
  have hnodup : (c.darts.map Dart.edge).Nodup := hc.isTrail.edges_nodup
  have hne : d ≠ d.symm := fun h =>
    G.loopless.irrefl d.fst (by
      have h1 : d.fst = d.snd := congrArg (fun x : G.Dart => x.fst) h
      simpa [h1] using d.adj)
  exact hne ((List.nodup_map_iff_inj_on (List.Nodup.of_map Dart.edge hnodup)).mp hnodup
    d hd d.symm hsymm Sym2.eq_swap)

private lemma exists_incoming_dart' {V : Type*} [DecidableEq V] {G : SimpleGraph V} {a : V}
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

private lemma walk_cons_of_ne {V : Type*} {G : SimpleGraph V} {u v : V}
    (w : G.Walk u v) (hne : u ≠ v) :
    ∃ (y : V) (h : G.Adj u y) (r : G.Walk y v), w = Walk.cons h r := by
  cases w with
  | nil => exact absurd rfl hne
  | cons h r => exact ⟨_, h, r, rfl⟩

private lemma split_walk_at_vertex {V : Type*} {G : SimpleGraph V} {a b v : V}
    (q : G.Walk a b) (hv : v ∈ q.support) :
    ∃ (pL : G.Walk a v) (pR : G.Walk v b), q = pL.append pR := by
  induction q with
  | nil =>
    simp only [Walk.support_nil, List.mem_singleton] at hv
    subst hv
    exact ⟨Walk.nil, Walk.nil, rfl⟩
  | @cons u y b' h_uy rest ih =>
    by_cases hvu : v = u
    · subst hvu
      exact ⟨Walk.nil, Walk.cons h_uy rest, rfl⟩
    · rw [Walk.support_cons, List.mem_cons] at hv
      obtain ⟨pL, pR, hrest⟩ := ih (hv.resolve_left hvu)
      exact ⟨Walk.cons h_uy pL, pR, by rw [Walk.cons_append, ← hrest]⟩

private lemma dart_fst_ne_end' {V : Type*} {G : SimpleGraph V} {a b : V}
    {p : G.Walk a b} (hp : p.IsPath) {d : G.Dart} (hd : d ∈ p.darts) : d.fst ≠ b := by
  induction p with
  | nil => simp at hd
  | @cons u v w huv q ih =>
    rw [Walk.darts_cons, List.mem_cons] at hd
    rcases hd with rfl | hq
    · have hnd := hp.support_nodup
      rw [Walk.support_cons, List.nodup_cons] at hnd
      exact fun h => hnd.1 (h ▸ Walk.end_mem_support q)
    · exact ih hp.of_cons hq

private lemma dart_eq_of_fst_eq' {V : Type*} {G : SimpleGraph V} {a b : V}
    {p : G.Walk a b} (hp : p.IsPath) {d₁ d₂ : G.Dart}
    (h1 : d₁ ∈ p.darts) (h2 : d₂ ∈ p.darts) (hfst : d₁.fst = d₂.fst) : d₁ = d₂ := by
  have hr1 : d₁.symm ∈ p.reverse.darts := by
    rw [Walk.darts_reverse, List.mem_reverse]; exact List.mem_map.mpr ⟨d₁, h1, rfl⟩
  have hr2 : d₂.symm ∈ p.reverse.darts := by
    rw [Walk.darts_reverse, List.mem_reverse]; exact List.mem_map.mpr ⟨d₂, h2, rfl⟩
  have hsymm := dart_eq_of_snd_eq' hp.reverse hr1 hr2 hfst
  simpa using congrArg Dart.symm hsymm

private lemma rotate_starts_with_dart {V : Type*} [DecidableEq V] {G : SimpleGraph V} {a u v : V}
    {c : G.Walk a a} (hc : c.IsCycle) (hu : u ∈ c.support) {d : G.Dart}
    (hd : d ∈ c.darts) (hfst : d.fst = u) (hsnd : d.snd = v) :
    ∃ (h_uv : G.Adj u v) (q : G.Walk v u),
      c.rotate u hu = Walk.cons h_uv q ∧ q.IsPath := by
  let c' := c.rotate u hu
  have hc' : c'.IsCycle := hc.rotate hu
  have hd' : d ∈ c'.darts := (c.rotate_darts u hu).mem_iff.mpr hd
  cases hcons : c' with
  | nil => exact absurd (hcons ▸ hc') Walk.not_isCycle_nil
  | @cons _ y _ huy q =>
    have hq_path : q.IsPath := ((Walk.cons_isCycle_iff q huy).mp (hcons ▸ hc')).1
    rw [hcons, Walk.darts_cons, List.mem_cons] at hd'
    rcases hd' with rfl | hq
    · subst hsnd; exact ⟨huy, q, hcons, hq_path⟩
    · exfalso
      exact dart_fst_ne_end' hq_path hq hfst

private lemma path_starts_with_dart {V : Type*} {G : SimpleGraph V} {u v b : V}
    {p : G.Walk u b} (hp : p.IsPath) {d : G.Dart}
    (hd : d ∈ p.darts) (hfst : d.fst = u) (hsnd : d.snd = v) :
    ∃ (h_uv : G.Adj u v) (q : G.Walk v b), p = Walk.cons h_uv q := by
  cases p with
  | nil => simp at hd
  | @cons _ y _ huy q =>
    rw [Walk.darts_cons, List.mem_cons] at hd
    rcases hd with rfl | hq
    · subst hsnd; exact ⟨huy, q, rfl⟩
    · exfalso
      have hnd := hp.support_nodup
      rw [Walk.support_cons, List.nodup_cons] at hnd
      have hf : ∀ {x z : V} (r : G.Walk x z) {d' : G.Dart}, d' ∈ r.darts → d'.fst ∈ r.support := by
        intro x z r d' hd'
        induction r with
        | nil => simp at hd'
        | cons _ r' ihr =>
          rw [Walk.darts_cons, List.mem_cons] at hd'
          rcases hd' with rfl | hr'
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (ihr hr')
      exact hnd.1 (hfst ▸ hf q hq)

private lemma dart_eq_of_fst_eq_of_isCycle {V : Type*} [DecidableEq V] {G : SimpleGraph V} {a : V}
    {c : G.Walk a a} (hc : c.IsCycle) {d₁ d₂ : G.Dart}
    (h1 : d₁ ∈ c.darts) (h2 : d₂ ∈ c.darts) (hfst : d₁.fst = d₂.fst) : d₁ = d₂ := by
  have hu : d₁.fst ∈ c.support := Walk.fst_mem_support_of_mem_edges c (dart_edge_mem_edges' h1)
  obtain ⟨h1a, q1, hq1, _⟩ := rotate_starts_with_dart hc hu h1 rfl rfl
  obtain ⟨h2a, q2, hq2, _⟩ := rotate_starts_with_dart hc hu h2 hfst.symm rfl
  have heq : Walk.cons h1a q1 = Walk.cons h2a q2 := hq1.symm.trans hq2
  have hsnd : d₁.snd = d₂.snd := by
    have hsup := congrArg (fun w => w.support.tail.head?) heq
    have h1s : q1.support.head? = some d₁.snd := by rw [← Walk.cons_tail_support q1]; rfl
    have h2s : q2.support.head? = some d₂.snd := by rw [← Walk.cons_tail_support q2]; rfl
    simp only [Walk.support_cons, List.tail_cons, h1s, h2s, Option.some.injEq] at hsup
    exact hsup
  exact Dart.ext _ _ (Prod.ext hfst hsnd)

private lemma mem_darts_or_symm_of_mem_edges {V : Type*} {G : SimpleGraph V} {a u v : V}
    {c : G.Walk a a} (he : s(u, v) ∈ c.edges) :
    ∃ h : G.Adj u v, (⟨(u, v), h⟩ : G.Dart) ∈ c.darts ∨ (⟨(v, u), h.symm⟩ : G.Dart) ∈ c.darts := by
  have hmem : s(u, v) ∈ c.darts.map Dart.edge := he
  rcases List.mem_map.mp hmem with ⟨d, hd, hedge⟩
  have hpair : (d.fst = u ∧ d.snd = v) ∨ (d.fst = v ∧ d.snd = u) := by
    change s(d.fst, d.snd) = s(u, v) at hedge
    rwa [Sym2.eq_iff] at hedge
  rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨d.adj, Or.inl (by cases d; exact hd)⟩
  · exact ⟨d.adj.symm, Or.inr (by cases d; exact hd)⟩

private lemma exists_two_cycle_nbrs'' {V : Type*} [DecidableEq V] {G : SimpleGraph V} {a : V}
    {c : G.Walk a a} (hc : c.IsCycle) {u : V} (hu : u ∈ c.support) :
    ∃ y₁ y₂ : V, y₁ ≠ y₂ ∧ s(u, y₁) ∈ c.edges ∧ s(u, y₂) ∈ c.edges := by
  let c' := c.rotate u hu
  have hc' : c'.IsCycle := hc.rotate hu
  cases hcons : c' with
  | nil => exact absurd (hcons ▸ hc') Walk.not_isCycle_nil
  | @cons _ v₁ _ huv₁ p =>
    have huv₁_not_p : s(u, v₁) ∉ p.edges := ((Walk.cons_isCycle_iff p huv₁).mp (hcons ▸ hc')).2
    cases hrev : p.reverse with
    | nil =>
      have hlen := congrArg Walk.length hrev
      rw [Walk.length_reverse] at hlen
      cases p with
      | nil => exact absurd rfl huv₁.ne
      | cons _ _ => simp at hlen
    | @cons _ v₂ _ huv₂ q =>
      have hp_eq : p = q.reverse.concat huv₂.symm := by
        have := congrArg Walk.reverse hrev
        rw [Walk.reverse_reverse, Walk.reverse_cons, ← Walk.concat_eq_append] at this
        exact this
      have he1 : s(u, v₁) ∈ c.edges :=
        (c.rotate_edges u hu).mem_iff.mp (by change s(u, v₁) ∈ c'.edges; rw [hcons, Walk.edges_cons]; exact List.mem_cons_self)
      have he2_p : s(u, v₂) ∈ p.edges := by
        rw [hp_eq, Walk.edges_concat, List.concat_eq_append, List.mem_append, List.mem_singleton]
        exact Or.inr Sym2.eq_swap
      have he2 : s(u, v₂) ∈ c.edges :=
        (c.rotate_edges u hu).mem_iff.mp (by change s(u, v₂) ∈ c'.edges; rw [hcons, Walk.edges_cons]; exact List.mem_cons_of_mem _ he2_p)
      exact ⟨v₁, v₂, fun h => huv₁_not_p (h ▸ he2_p), he1, he2⟩

private lemma exists_leaving_edge' {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {a₁ a₂ : V} {c₁ : G.Walk a₁ a₁} {c₂ : G.Walk a₂ a₂}
    (htouch : ¬c₁.support.Disjoint c₂.support)
    (hnsub : ¬∀ w ∈ c₁.support, w ∈ c₂.support) :
    ∃ u v₁ : V, s(u, v₁) ∈ c₁.edges ∧ u ∈ c₂.support ∧ v₁ ∉ c₂.support := by
  push Not at hnsub
  rcases hnsub with ⟨z, hz1, hz2⟩
  have hex_in : ∃ y, y ∈ c₁.support ∧ y ∈ c₂.support := by
    by_contra hnone; push Not at hnone; exact htouch hnone
  rcases hex_in with ⟨y, hy1, hy2⟩
  let c₁' := c₁.rotate y hy1
  have hz1' : z ∈ c₁'.support := (Walk.mem_support_rotate_iff c₁ y hy1).mpr hz1
  let p := c₁'.takeUntil z hz1'
  have hp_sub : ∀ e ∈ p.edges, e ∈ c₁.edges := by
    intro e he
    have hspec := Walk.take_spec c₁' hz1'
    have h1 : e ∈ c₁'.edges := by rw [← hspec, Walk.edges_append, List.mem_append]; exact Or.inl he
    exact (c₁.rotate_edges y hy1).mem_iff.mp h1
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

/-- Unfold any 5-cycle `c : G.Walk a a` into `C5Data c`. -/
private lemma exists_c5Data {V : Type*} {G : SimpleGraph V} {a : V}
    {c : G.Walk a a} (hc : c.IsCycle) (hlen : c.length = 5) :
    Nonempty (C5Data c) := by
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
          | nil => simp [h1, h2, h3, h4, h5] at hlen
          | @cons _ v₅ _ h45 w5 =>
            cases h6 : w5 with
            | cons _ _ => simp [h1, h2, h3, h4, h5, h6] at hlen
            | nil =>
              have hnd : c.support.tail.Nodup := hc.support_nodup
              rw [h1, h2, h3, h4, h5, h6] at hnd
              simp only [Walk.support_cons, Walk.support_nil, List.tail_cons, List.nodup_cons,
                List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
              refine ⟨⟨a, v₁, v₂, v₃, v₄,
                Ne.symm hnd.1.2.2.2, Ne.symm hnd.2.1.2.2, Ne.symm hnd.2.2.1.2, Ne.symm hnd.2.2.2.1,
                hnd.1.1, hnd.1.2.1, hnd.1.2.2.1,
                hnd.2.1.1, hnd.2.1.2.1, hnd.2.2.1.1,
                ?_, h01, h12, h23, h34, h45, ?_⟩⟩
              · intro w
                simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false]
                tauto
              · ext e
                simp only [Walk.mem_edges_toSubgraph, Walk.edges_cons, Walk.edges_nil,
                  List.mem_cons, List.not_mem_nil, or_false, Set.mem_insert_iff,
                  Set.mem_singleton_iff]

/-- Cyclic shift `(v₀, v₁, v₂, v₃, v₄) ↦ (v₁, v₂, v₃, v₄, v₀)` of `C5Data c`. -/
private def C5Data.shift {V : Type*} {G : SimpleGraph V} {a : V} {c : G.Walk a a}
    (d : C5Data c) : C5Data c where
  v₀ := d.v₁; v₁ := d.v₂; v₂ := d.v₃; v₃ := d.v₄; v₄ := d.v₀
  h01 := d.h12; h02 := d.h13; h03 := d.h14; h04 := d.h01.symm
  h12 := d.h23; h13 := d.h24; h14 := d.h02.symm
  h23 := d.h34; h24 := d.h03.symm; h34 := d.h04.symm
  hsupp w := by rw [d.hsupp w]; tauto
  hadj01 := d.hadj12; hadj12 := d.hadj23; hadj23 := d.hadj34; hadj34 := d.hadj40; hadj40 := d.hadj01
  hedges := by rw [d.hedges]; ext e; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto

/-- Reflection `(v₀, v₁, v₂, v₃, v₄) ↦ (v₀, v₄, v₃, v₂, v₁)` of `C5Data c`. -/
private def C5Data.refl {V : Type*} {G : SimpleGraph V} {a : V} {c : G.Walk a a}
    (d : C5Data c) : C5Data c where
  v₀ := d.v₀; v₁ := d.v₄; v₂ := d.v₃; v₃ := d.v₂; v₄ := d.v₁
  h01 := d.h04; h02 := d.h03; h03 := d.h02; h04 := d.h01
  h12 := d.h34.symm; h13 := d.h24.symm; h14 := d.h14.symm
  h23 := d.h23.symm; h24 := d.h13.symm; h34 := d.h12.symm
  hsupp w := by rw [d.hsupp w]; tauto
  hadj01 := d.hadj40.symm; hadj12 := d.hadj34.symm; hadj23 := d.hadj23.symm
  hadj34 := d.hadj12.symm; hadj40 := d.hadj01.symm
  hedges := by
    rw [d.hedges]; ext e
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Sym2.eq_swap]
    tauto

/- ## 2. Theorem 1: Partial `C₅` + Any Edge-Disjoint Touching Cycle Splits Into 2 Paths (ALL `Δ`!) -/

/-- Helper for `C5_kill_cycle_of_not_subset`: assuming `v₀ ∈ c₂.support`, `v₁ ∉ c₂.support`,
and `S3` blocked, `c₂` MUST contain `v₃ - v₀ - v₂ - v₄ ++ arc(v₄..x) ++ (x-v₃)` and splits cleanly! -/
private lemma C5_partial_blocked_split {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {a₁ a₂ : V} (c₁ : G.Walk a₁ a₁) (d : C5Data c₁)
    (c₂ : G.Walk a₂ a₂) (hc₂ : c₂.IsCycle)
    (hdisj : Disjoint c₁.toSubgraph.edgeSet c₂.toSubgraph.edgeSet)
    (hv0_in : d.v₀ ∈ c₂.support) (hv1_out : d.v₁ ∉ c₂.support)
    (hno_s3 : ∀ u w₁ w₂ : V, s(u, w₁) ∈ c₁.edges → w₁ ∉ c₂.support →
      s(u, w₂) ∈ c₂.edges → w₂ ∈ c₁.support) :
    ∃ (P₁ P₂ : PathPiece G),
      Disjoint P₁.walk.toSubgraph.edgeSet P₂.walk.toSubgraph.edgeSet ∧
      P₁.walk.toSubgraph.edgeSet ∪ P₂.walk.toSubgraph.edgeSet =
        c₁.toSubgraph.edgeSet ∪ c₂.toSubgraph.edgeSet := by
  have hnot_c1 : ∀ {e : Sym2 V}, e ∈ c₁.toSubgraph.edgeSet → e ∉ c₂.edges := fun h1 h2 =>
    Set.disjoint_left.mp hdisj h1 ((Walk.mem_edges_toSubgraph c₂).mpr h2)
  have he01 : s(d.v₀, d.v₁) ∈ c₁.edges := (Walk.mem_edges_toSubgraph c₁).mp (by rw [d.hedges]; simp)
  have he12 : s(d.v₁, d.v₂) ∈ c₁.edges := (Walk.mem_edges_toSubgraph c₁).mp (by rw [d.hedges]; simp)
  have he23 : s(d.v₂, d.v₃) ∈ c₁.edges := (Walk.mem_edges_toSubgraph c₁).mp (by rw [d.hedges]; simp)
  have he34 : s(d.v₃, d.v₄) ∈ c₁.edges := (Walk.mem_edges_toSubgraph c₁).mp (by rw [d.hedges]; simp)
  have he40 : s(d.v₄, d.v₀) ∈ c₁.edges := (Walk.mem_edges_toSubgraph c₁).mp (by rw [d.hedges]; simp)
  -- At `v₀`, both `c₂`-neighbors must lie in `c₁.support` -> MUST be `{v₂, v₃}`!
  obtain ⟨y₁, y₂, hy12, h0y1, h0y2⟩ := exists_two_cycle_nbrs'' hc₂ hv0_in
  have hy_in23 : ∀ y, s(d.v₀, y) ∈ c₂.edges → y = d.v₂ ∨ y = d.v₃ := by
    intro y h0y
    have hyc1 := hno_s3 d.v₀ d.v₁ y he01 hv1_out h0y
    have hne := (Walk.adj_of_mem_edges c₂ h0y).ne
    rcases (d.hsupp y).mp hyc1 with rfl | rfl | rfl | rfl | rfl
    · exact absurd rfl hne
    · exact absurd h0y (hnot_c1 (by rw [d.hedges]; simp))
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact absurd (by simpa [Sym2.eq_swap] using h0y) (hnot_c1 (by rw [d.hedges]; simp))
  have h02_c2 : s(d.v₀, d.v₂) ∈ c₂.edges ∧ s(d.v₀, d.v₃) ∈ c₂.edges := by
    rcases hy_in23 y₁ h0y1 with rfl | rfl <;> rcases hy_in23 y₂ h0y2 with rfl | rfl
    · exact absurd rfl hy12
    · exact ⟨h0y1, h0y2⟩
    · exact ⟨h0y2, h0y1⟩
    · exact absurd rfl hy12
  have hv2_in : d.v₂ ∈ c₂.support := Walk.snd_mem_support_of_mem_edges c₂ h02_c2.1
  have hv3_in : d.v₃ ∈ c₂.support := Walk.snd_mem_support_of_mem_edges c₂ h02_c2.2
  -- At `v₂` (also adjacent in `c₁` to `v₁ ∉ c₂`!), both `c₂`-neighbors must lie in `c₁.support` -> `{v₀, v₄}`!
  obtain ⟨z₁, z₂, hz12, h2z1, h2z2⟩ := exists_two_cycle_nbrs'' hc₂ hv2_in
  have hz_in04 : ∀ z, s(d.v₂, z) ∈ c₂.edges → z = d.v₀ ∨ z = d.v₄ := by
    intro z h2z
    have hzc1 := hno_s3 d.v₂ d.v₁ z (by simpa [Sym2.eq_swap] using he12) hv1_out h2z
    have hne := (Walk.adj_of_mem_edges c₂ h2z).ne
    rcases (d.hsupp z).mp hzc1 with rfl | rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact absurd (by simpa [Sym2.eq_swap] using h2z) (hnot_c1 (by rw [d.hedges]; simp))
    · exact absurd rfl hne
    · exact absurd h2z (hnot_c1 (by rw [d.hedges]; simp))
    · exact Or.inr rfl
  have h24_c2 : s(d.v₂, d.v₄) ∈ c₂.edges := by
    rcases hz_in04 z₁ h2z1 with rfl | rfl <;> rcases hz_in04 z₂ h2z2 with rfl | rfl
    · exact absurd rfl hz12
    · exact h2z2
    · exact h2z1
    · exact absurd rfl hz12
  -- Orient `c₂` (as `c₂_o = c₂` or `c₂.reverse`) so dart `v₃ → v₀` lies in `c₂_o.darts`!
  have h30_e : s(d.v₃, d.v₀) ∈ c₂.edges := by rw [Sym2.eq_swap]; exact h02_c2.2
  obtain ⟨h30, hd30_or⟩ := mem_darts_or_symm_of_mem_edges h30_e
  have hex_orient : ∃ c₂o : G.Walk a₂ a₂, c₂o.IsCycle ∧
      c₂o.toSubgraph.edgeSet = c₂.toSubgraph.edgeSet ∧
      (∀ w, w ∈ c₂o.support ↔ w ∈ c₂.support) ∧
      (⟨(d.v₃, d.v₀), h30⟩ : G.Dart) ∈ c₂o.darts := by
    rcases hd30_or with hfwd | hbwd
    · exact ⟨c₂, hc₂, rfl, fun _ => Iff.rfl, hfwd⟩
    · refine ⟨c₂.reverse, hc₂.reverse, by ext e; simp, fun w => by simp, ?_⟩
      rw [Walk.darts_reverse, List.mem_reverse]
      exact List.mem_map.mpr ⟨⟨(d.v₀, d.v₃), h30.symm⟩, hbwd, rfl⟩
  rcases hex_orient with ⟨c₂o, hc₂o, hc₂o_edge, hc₂o_supp, hd30⟩
  -- Rotate `c₂o` to start at `v₃` -> starts with `v₃ → v₀ → v₂ → v₄`, followed by simple path `q : v₄ → v₃`!
  have hv3_o : d.v₃ ∈ c₂o.support := (hc₂o_supp d.v₃).mpr hv3_in
  obtain ⟨h30', r1, hc2_r1, hr1_path⟩ := rotate_starts_with_dart hc₂o hv3_o hd30 rfl rfl
  have hc2_rot_edge : (c₂o.rotate d.v₃ hv3_o).toSubgraph.edgeSet = c₂.toSubgraph.edgeSet := by
    rw [congrArg Subgraph.edgeSet (Walk.toSubgraph_rotate c₂o hv3_o), hc₂o_edge]
  -- Next dart of `r1 : v₀ → v₃` must be `v₀ → v₂`!
  have h02_in_r1 : s(d.v₀, d.v₂) ∈ r1.edges := by
    have h1 : s(d.v₀, d.v₂) ∈ (c₂o.rotate d.v₃ hv3_o).edges := by
      rw [← Walk.mem_edges_toSubgraph, hc2_rot_edge, Walk.mem_edges_toSubgraph]; exact h02_c2.1
    rw [hc2_r1, Walk.edges_cons, List.mem_cons] at h1
    refine h1.resolve_left (fun heq => ?_)
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨h, _⟩ | ⟨_, h⟩
    · exact d.h03 h
    · exact d.h23 h
  obtain ⟨w₂, h0w2, r2, hr1_eq⟩ := walk_cons_of_ne r1 d.h03
  · -- continue with `w₂, h0w2, r2`
    have hw2_eq : w₂ = d.v₂ := by
      rw [hr1_eq, Walk.edges_cons, List.mem_cons] at h02_in_r1
      rcases h02_in_r1 with heq | hin
      · rw [Sym2.eq_iff] at heq
        rcases heq with ⟨_, h⟩ | ⟨h, _⟩
        · exact h.symm
        · exact absurd h (G.ne_of_adj h0w2)
      · exfalso
        have hnd := hr1_path.support_nodup
        rw [hr1_eq, Walk.support_cons, List.nodup_cons] at hnd
        exact hnd.1 (Walk.fst_mem_support_of_mem_edges r2 hin)
    subst hw2_eq
    have hr2_path : r2.IsPath := (hr1_eq ▸ hr1_path).of_cons
    -- Next dart of `r2 : v₂ → v₃` must be `v₂ → v₄`!
    have h24_in_r2 : s(d.v₂, d.v₄) ∈ r2.edges := by
      have h1 : s(d.v₂, d.v₄) ∈ (c₂o.rotate d.v₃ hv3_o).edges := by
        rw [← Walk.mem_edges_toSubgraph, hc2_rot_edge, Walk.mem_edges_toSubgraph]; exact h24_c2
      rw [hc2_r1, hr1_eq, Walk.edges_cons, Walk.edges_cons, List.mem_cons, List.mem_cons] at h1
      rcases h1 with heq | heq | hin
      · rw [Sym2.eq_iff] at heq; rcases heq with ⟨h, _⟩ | ⟨h, _⟩
        · exact absurd h d.h23
        · exact absurd h d.h02.symm
      · rw [Sym2.eq_iff] at heq; rcases heq with ⟨h, _⟩ | ⟨_, h⟩
        · exact absurd h d.h02.symm
        · exact absurd h d.h04.symm
      · exact hin
    obtain ⟨w₄, h2w4, q, hr2_eq⟩ := walk_cons_of_ne r2 d.h23
    · -- continue with `w₄, h2w4, q`
      have hw4_eq : w₄ = d.v₄ := by
        rw [hr2_eq, Walk.edges_cons, List.mem_cons] at h24_in_r2
        rcases h24_in_r2 with heq | hin
        · rw [Sym2.eq_iff] at heq
          rcases heq with ⟨_, h⟩ | ⟨h, _⟩
          · exact h.symm
          · exact absurd h (G.ne_of_adj h2w4)
        · exfalso
          have hnd := hr2_path.support_nodup
          rw [hr2_eq, Walk.support_cons, List.nodup_cons] at hnd
          exact hnd.1 (Walk.fst_mem_support_of_mem_edges q hin)
      subst hw4_eq
      have hq_path : q.IsPath := (hr2_eq ▸ hr2_path).of_cons
      -- Split `q : v₄ → v₃` right before `v₃`: `q = arc.concat h_x3`!
      obtain ⟨x, arc, hx3, q_nil, hq_split⟩ :=
        split_walk_before_vertex'' q (Walk.end_mem_support q) d.h34
      cases hq_nil_eq : q_nil with
      | cons _ _ =>
        exfalso
        have hnd := hq_path.support_nodup
        rw [hq_split, hq_nil_eq, Walk.support_append, Walk.support_cons, Walk.support_cons,
          List.tail_cons, List.nodup_append] at hnd
        have hnd2 := (List.nodup_cons.mp hnd.2.1).1
        exact hnd2 (Walk.end_mem_support _)
      | nil =>
        -- Extract distinctness of `x` and `arc.support` from `{v₀, v₁, v₂, v₃}`!
        have hc2_rot_eq : c₂o.rotate d.v₃ hv3_o =
            Walk.cons h30' (Walk.cons h0w2 (Walk.cons h2w4 (arc.append (Walk.cons hx3 Walk.nil)))) := by
          rw [hc2_r1, hr1_eq, hr2_eq, hq_split, hq_nil_eq]
        have hnd_r1 : (Walk.cons h0w2 (Walk.cons h2w4 (arc.append (Walk.cons hx3 Walk.nil)))).support.Nodup := by
          rw [← hq_nil_eq, ← hq_split, ← hr2_eq, ← hr1_eq]; exact hr1_path.support_nodup
        simp only [Walk.support_cons, Walk.support_append, Walk.support_nil, List.tail_cons,
          List.nodup_cons, List.mem_cons, List.mem_append, not_or] at hnd_r1
        have harc_nd_all : (arc.support ++ [d.v₃]).Nodup := hnd_r1.2.2
        rw [List.nodup_append] at harc_nd_all
        have harc_path : arc.IsPath := by rw [Walk.isPath_def]; exact harc_nd_all.1
        have hv0_not_arc : d.v₀ ∉ arc.support := hnd_r1.1.2.1
        have hv2_not_arc : d.v₂ ∉ arc.support := hnd_r1.2.1.1
        have hv3_not_arc : d.v₃ ∉ arc.support := fun h => harc_nd_all.2.2 d.v₃ h d.v₃ (by simp) rfl
        have hv1_not_arc : d.v₁ ∉ arc.support := by
          intro h
          have h1 : d.v₁ ∈ (c₂o.rotate d.v₃ hv3_o).support := by
            rw [hc2_rot_eq, Walk.support_cons, Walk.support_cons, Walk.support_cons, Walk.support_append]
            exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ h)))
          exact hv1_out ((hc₂o_supp d.v₁).mp ((Walk.mem_support_rotate_iff c₂o d.v₃ hv3_o).mp h1))
        have hx_in_arc : x ∈ arc.support := Walk.end_mem_support arc
        have hxv0 : x ≠ d.v₀ := fun h => hv0_not_arc (h ▸ hx_in_arc)
        have hxv1 : x ≠ d.v₁ := fun h => hv1_not_arc (h ▸ hx_in_arc)
        have hxv2 : x ≠ d.v₂ := fun h => hv2_not_arc (h ▸ hx_in_arc)
        have hxv3 : x ≠ d.v₃ := fun h => hv3_not_arc (h ▸ hx_in_arc)
        have hxv4 : x ≠ d.v₄ := by
          intro h; subst h
          have h34_c2 : s(d.v₃, d.v₄) ∈ c₂.edges := by
            rw [← Walk.mem_edges_toSubgraph, ← hc2_rot_edge, hc2_rot_eq, Walk.mem_edges_toSubgraph]
            simp [Sym2.eq_swap]
          exact hnot_c1 (by rw [d.hedges]; simp) h34_c2
        -- Build `P₁ : v₁ → x` = `v₁ - v₀ - v₄ - v₂ - v₃ - x`!
        let wP1 : G.Walk d.v₁ x :=
          Walk.cons d.hadj01.symm (Walk.cons d.hadj40.symm (Walk.cons h2w4.symm (Walk.cons d.hadj23 (Walk.cons hx3.symm Walk.nil))))
        have hwP1_path : wP1.IsPath := by
          rw [Walk.isPath_def]
          simp only [wP1, Walk.support_cons, Walk.support_nil, List.nodup_cons, List.mem_cons,
            List.not_mem_nil, or_false, not_or, not_false_eq_true, List.nodup_nil, and_true]
          exact ⟨⟨d.h01.symm, d.h14, d.h12, d.h13, hxv1.symm⟩,
                 ⟨d.h04, d.h02, d.h03, hxv0.symm⟩,
                 ⟨d.h24.symm, d.h34.symm, hxv4.symm⟩,
                 ⟨d.h23, hxv2.symm⟩, hxv3.symm⟩
        let P₁ : PathPiece G := ⟨d.v₁, x, wP1, hwP1_path, hxv1.symm⟩
        -- Build `P₂ : v₁ → x` = `v₁ - v₂ - v₀ - v₃ - v₄ ++ arc`!
        let wP2 : G.Walk d.v₁ x :=
          Walk.cons d.hadj12 (Walk.cons h0w2.symm (Walk.cons h30'.symm (Walk.cons d.hadj34 arc)))
        have hwP2_path : wP2.IsPath := by
          rw [Walk.isPath_def]
          simp only [wP2, Walk.support_cons, List.nodup_cons, List.mem_cons, not_or]
          exact ⟨⟨d.h12, d.h01.symm, d.h13, hv1_not_arc⟩,
                 ⟨d.h02.symm, d.h23, hv2_not_arc⟩,
                 ⟨d.h03, hv0_not_arc⟩,
                 hv3_not_arc, harc_path.support_nodup⟩
        let P₂ : PathPiece G := ⟨d.v₁, x, wP2, hwP2_path, hxv1.symm⟩
        -- Exact edge-set accounting!
        have hc2_edges : c₂.toSubgraph.edgeSet =
            insert s(d.v₃, d.v₀) (insert s(d.v₀, d.v₂) (insert s(d.v₂, d.v₄) (insert s(x, d.v₃) arc.toSubgraph.edgeSet))) := by
          rw [← hc2_rot_edge, hc2_rot_eq]
          ext e
          simp only [Walk.mem_edges_toSubgraph, Walk.edges_cons, Walk.edges_append, Walk.edges_nil,
            List.mem_cons, List.mem_append, List.not_mem_nil, or_false, Set.mem_insert_iff]
          constructor
          · rintro (h | h | h | h | h)
            · exact Or.inl h
            · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr (Or.inl h))
            · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
            · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
          · rintro (h | h | h | h | h)
            · exact Or.inl h
            · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr (Or.inl h))
            · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
            · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
        have hP1_edges : P₁.walk.toSubgraph.edgeSet =
            {s(d.v₀, d.v₁), s(d.v₄, d.v₀), s(d.v₂, d.v₄), s(d.v₂, d.v₃), s(x, d.v₃)} := by
          ext e
          simp only [P₁, wP1, Walk.mem_edges_toSubgraph, Walk.edges_cons, Walk.edges_nil,
            List.mem_cons, List.not_mem_nil, or_false, Set.mem_insert_iff, Set.mem_singleton_iff]
          constructor
          · rintro (rfl | rfl | rfl | rfl | rfl)
            · exact Or.inl Sym2.eq_swap
            · exact Or.inr (Or.inl Sym2.eq_swap)
            · exact Or.inr (Or.inr (Or.inl Sym2.eq_swap))
            · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
            · exact Or.inr (Or.inr (Or.inr (Or.inr Sym2.eq_swap)))
          · rintro (rfl | rfl | rfl | rfl | rfl)
            · exact Or.inl Sym2.eq_swap
            · exact Or.inr (Or.inl Sym2.eq_swap)
            · exact Or.inr (Or.inr (Or.inl Sym2.eq_swap))
            · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
            · exact Or.inr (Or.inr (Or.inr (Or.inr Sym2.eq_swap)))
        have hP2_edges : P₂.walk.toSubgraph.edgeSet =
            insert s(d.v₁, d.v₂) (insert s(d.v₀, d.v₂) (insert s(d.v₃, d.v₀) (insert s(d.v₃, d.v₄) arc.toSubgraph.edgeSet))) := by
          ext e
          simp only [P₂, wP2, Walk.mem_edges_toSubgraph, Walk.edges_cons, List.mem_cons,
            Set.mem_insert_iff]
          constructor
          · rintro (rfl | rfl | rfl | rfl | h)
            · exact Or.inl rfl
            · exact Or.inr (Or.inl Sym2.eq_swap)
            · exact Or.inr (Or.inr (Or.inl Sym2.eq_swap))
            · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
            · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
          · rintro (rfl | rfl | rfl | rfl | h)
            · exact Or.inl rfl
            · exact Or.inr (Or.inl Sym2.eq_swap)
            · exact Or.inr (Or.inr (Or.inl Sym2.eq_swap))
            · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
            · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
        -- Edge nodup in `c₂` guarantees `s(v₂, v₄)` and `s(x, v₃)` are distinct from `{s(v₀,v₂), s(v₃,v₀)} ∪ arc`!
        have hc2_nd : (c₂o.rotate d.v₃ hv3_o).edges.Nodup := (hc₂o.rotate hv3_o).isTrail.edges_nodup
        rw [hc2_rot_eq] at hc2_nd
        simp only [Walk.edges_cons, Walk.edges_append, Walk.edges_nil, List.nodup_cons,
          List.mem_cons, List.mem_append, List.not_mem_nil, or_false, not_or] at hc2_nd
        have harc_nd_e := hc2_nd.2.2.2
        rw [List.nodup_append] at harc_nd_e
        have hx3_not_arc : s(x, d.v₃) ∉ arc.toSubgraph.edgeSet := fun h =>
          harc_nd_e.2.2 _ ((Walk.mem_edges_toSubgraph arc).mp h) _ List.mem_cons_self rfl
        have h24_not_arc : s(d.v₂, d.v₄) ∉ arc.toSubgraph.edgeSet := fun h =>
          hc2_nd.2.2.1.1 ((Walk.mem_edges_toSubgraph arc).mp h)
        have harc_sub_c2 : arc.toSubgraph.edgeSet ⊆ c₂.toSubgraph.edgeSet := fun e he => by
          rw [hc2_edges]; exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ he)))
        have hx3_c2 : s(x, d.v₃) ∈ c₂.edges :=
          (Walk.mem_edges_toSubgraph c₂).mp (by rw [hc2_edges]; simp)
        refine ⟨P₁, P₂, ?_, ?_⟩
        · rw [hP1_edges, hP2_edges, Set.disjoint_left]
          intro e h1 h2
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h1 h2
          rcases h1 with rfl | rfl | rfl | rfl | rfl
          · rcases h2 with heq | heq | heq | heq | harc
            · rw [Sym2.eq_iff] at heq; rcases heq with ⟨h, _⟩ | ⟨h, _⟩ <;> [exact d.h01 h; exact d.h02 h]
            · exact hnot_c1 (by rw [d.hedges]; simp) (heq ▸ h02_c2.1)
            · exact hnot_c1 (by rw [d.hedges]; simp) (heq ▸ h30_e)
            · rw [Sym2.eq_iff] at heq; rcases heq with ⟨h, _⟩ | ⟨h, _⟩ <;> [exact d.h03 h; exact d.h04 h]
            · exact Set.disjoint_left.mp hdisj (by rw [d.hedges]; simp) (harc_sub_c2 harc)
          · rcases h2 with heq | heq | heq | heq | harc
            · rw [Sym2.eq_iff] at heq; rcases heq with ⟨h, _⟩ | ⟨h, _⟩ <;> [exact d.h14 h.symm; exact d.h24 h.symm]
            · exact hnot_c1 (by rw [d.hedges]; simp) (heq ▸ h02_c2.1)
            · exact hnot_c1 (by rw [d.hedges]; simp) (heq ▸ h30_e)
            · rw [Sym2.eq_iff] at heq; rcases heq with ⟨h, _⟩ | ⟨_, h⟩ <;> [exact d.h34 h.symm; exact d.h03 h]
            · exact Set.disjoint_left.mp hdisj (by rw [d.hedges]; simp) (harc_sub_c2 harc)
          · rcases h2 with heq | heq | heq | heq | harc
            · exact hnot_c1 (by rw [d.hedges]; simp) (heq ▸ h24_c2)
            · exact hc2_nd.2.1.1 heq.symm
            · exact hc2_nd.1.2.1 heq.symm
            · exact hnot_c1 (by rw [d.hedges]; simp) (heq ▸ h24_c2)
            · exact h24_not_arc harc
          · rcases h2 with heq | heq | heq | heq | harc
            · rw [Sym2.eq_iff] at heq; rcases heq with ⟨h, _⟩ | ⟨_, h⟩ <;> [exact d.h12 h.symm; exact d.h13 h.symm]
            · exact hnot_c1 (by rw [d.hedges]; simp) (heq ▸ h02_c2.1)
            · exact hnot_c1 (by rw [d.hedges]; simp) (heq ▸ h30_e)
            · rw [Sym2.eq_iff] at heq; rcases heq with ⟨h, _⟩ | ⟨h, _⟩ <;> [exact d.h23 h; exact d.h24 h]
            · exact Set.disjoint_left.mp hdisj (by rw [d.hedges]; simp) (harc_sub_c2 harc)
          · rcases h2 with heq | heq | heq | heq | harc
            · exact hnot_c1 (by rw [d.hedges]; simp) (heq ▸ hx3_c2)
            · exact hc2_nd.2.1.2.2 heq.symm
            · exact hc2_nd.1.2.2.2 heq.symm
            · exact hnot_c1 (by rw [d.hedges]; simp) (heq ▸ hx3_c2)
            · exact hx3_not_arc harc
        · rw [hP1_edges, hP2_edges, d.hedges, hc2_edges]
          ext e
          simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
          constructor
          · rintro ((rfl | rfl | rfl | rfl | rfl) | (rfl | rfl | rfl | rfl | h))
            · exact Or.inl (Or.inl rfl)
            · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
            · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
            · exact Or.inl (Or.inr (Or.inr (Or.inl rfl)))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
            · exact Or.inl (Or.inr (Or.inl rfl))
            · exact Or.inr (Or.inr (Or.inl rfl))
            · exact Or.inr (Or.inl rfl)
            · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))
          · rintro ((rfl | rfl | rfl | rfl | rfl) | (rfl | rfl | rfl | rfl | h))
            · exact Or.inl (Or.inl rfl)
            · exact Or.inr (Or.inl rfl)
            · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
            · exact Or.inl (Or.inr (Or.inl rfl))
            · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
            · exact Or.inr (Or.inr (Or.inl rfl))
            · exact Or.inl (Or.inr (Or.inr (Or.inl rfl)))
            · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))

/-- **Theorem 1 (`C5_kill_cycle_of_not_subset`):**
ANY 5-cycle `c₁` (`c₁.length = 5`) and ANY edge-disjoint touching simple cycle `c₂` with
`¬(c₁.support ⊆ c₂.support)` decompose into TWO edge-disjoint simple paths! (ALL `Δ`!) -/
theorem C5_kill_cycle_of_not_subset {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {a₁ a₂ : V} (c₁ : G.Walk a₁ a₁) (hc₁ : c₁.IsCycle) (hlen : c₁.length = 5)
    (c₂ : G.Walk a₂ a₂) (hc₂ : c₂.IsCycle)
    (hdisj : Disjoint c₁.toSubgraph.edgeSet c₂.toSubgraph.edgeSet)
    (htouch : ¬c₁.support.Disjoint c₂.support)
    (hnsub : ¬∀ w ∈ c₁.support, w ∈ c₂.support) :
    ∃ (P₁ P₂ : PathPiece G),
      Disjoint P₁.walk.toSubgraph.edgeSet P₂.walk.toSubgraph.edgeSet ∧
      P₁.walk.toSubgraph.edgeSet ∪ P₂.walk.toSubgraph.edgeSet =
        c₁.toSubgraph.edgeSet ∪ c₂.toSubgraph.edgeSet := by
  by_cases hs3 : ∃ u v₁ v₂ : V, s(u, v₁) ∈ c₁.edges ∧ v₁ ∉ c₂.support ∧
      s(u, v₂) ∈ c₂.edges ∧ v₂ ∉ c₁.support
  · rcases hs3 with ⟨u, v₁, v₂, he₁, hv₁, he₂, hv₂⟩
    obtain ⟨P₁, P₂, h12, hcov, _⟩ := two_cycles_touch_split c₁ hc₁ c₂ hc₂ hdisj he₁ hv₁ he₂ hv₂
    exact ⟨P₁, P₂, h12, hcov⟩
  push Not at hs3
  obtain ⟨u, w, he_uw, hu2, hw2⟩ := exists_leaving_edge' htouch hnsub
  obtain ⟨d⟩ := exists_c5Data hc₁ hlen
  have hmem : s(u, w) ∈ c₁.toSubgraph.edgeSet := (Walk.mem_edges_toSubgraph c₁).mpr he_uw
  rw [d.hedges] at hmem
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Sym2.eq_iff] at hmem
  -- Dispatch all 10 directed orientations of `s(u, w)` onto `C5_partial_blocked_split` via `shift` & `refl`!
  rcases hmem with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) |
    (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
  · exact C5_partial_blocked_split c₁ d c₂ hc₂ hdisj hu2 hw2 hs3
  · exact C5_partial_blocked_split c₁ d.shift.refl c₂ hc₂ hdisj hu2 hw2 hs3
  · exact C5_partial_blocked_split c₁ d.shift c₂ hc₂ hdisj hu2 hw2 hs3
  · exact C5_partial_blocked_split c₁ d.shift.shift.refl c₂ hc₂ hdisj hu2 hw2 hs3
  · exact C5_partial_blocked_split c₁ d.shift.shift c₂ hc₂ hdisj hu2 hw2 hs3
  · exact C5_partial_blocked_split c₁ d.shift.shift.shift.refl c₂ hc₂ hdisj hu2 hw2 hs3
  · exact C5_partial_blocked_split c₁ d.shift.shift.shift c₂ hc₂ hdisj hu2 hw2 hs3
  · exact C5_partial_blocked_split c₁ d.shift.shift.shift.shift.refl c₂ hc₂ hdisj hu2 hw2 hs3
  · exact C5_partial_blocked_split c₁ d.shift.shift.shift.shift c₂ hc₂ hdisj hu2 hw2 hs3
  · exact C5_partial_blocked_split c₁ d.refl c₂ hc₂ hdisj hu2 hw2 hs3

/- ## 3. Theorem 2: Full `C₅ ⊆ C₂` — Split Into 2 Paths OR Single Outside Arc (ALL `Δ`!) -/

/-- Helper Config #1: `C₅` + edge-disjoint `c₂` (`V(C₅) ⊆ V(c₂)`) having darts `v₄ → v₁ → v₃ → v₀`
and `pred(v₂) ∉ C₅`, `pred(v₄) ∉ C₅` splits into TWO edge-disjoint simple paths! -/
private lemma C5_full_config1_split {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {a₁ a₂ : V} (c₁ : G.Walk a₁ a₁) (d : C5Data c₁)
    (c₂ : G.Walk a₂ a₂) (hc₂ : c₂.IsCycle)
    (hdisj : Disjoint c₁.toSubgraph.edgeSet c₂.toSubgraph.edgeSet)
    (hsub : ∀ w ∈ c₁.support, w ∈ c₂.support)
    {d₄₁ d₁₃ d₃₀ : G.Dart}
    (h41 : d₄₁ ∈ c₂.darts) (h41_f : d₄₁.fst = d.v₄) (h41_s : d₄₁.snd = d.v₁)
    (h13 : d₁₃ ∈ c₂.darts) (h13_f : d₁₃.fst = d.v₁) (h13_s : d₁₃.snd = d.v₃)
    (h30 : d₃₀ ∈ c₂.darts) (h30_f : d₃₀.fst = d.v₃) (h30_s : d₃₀.snd = d.v₀)
    {d₂ d₄ : G.Dart}
    (hd₂ : d₂ ∈ c₂.darts) (hd₂_s : d₂.snd = d.v₂) (hd₂_f : d₂.fst ∉ c₁.support)
    (hd₄ : d₄ ∈ c₂.darts) (hd₄_s : d₄.snd = d.v₄) (hd₄_f : d₄.fst ∉ c₁.support) :
    ∃ (P₁ P₂ : PathPiece G),
      Disjoint P₁.walk.toSubgraph.edgeSet P₂.walk.toSubgraph.edgeSet ∧
      P₁.walk.toSubgraph.edgeSet ∪ P₂.walk.toSubgraph.edgeSet =
        c₁.toSubgraph.edgeSet ∪ c₂.toSubgraph.edgeSet := by
  have hnot_c1 : ∀ {e : Sym2 V}, e ∈ c₁.toSubgraph.edgeSet → e ∉ c₂.toSubgraph.edgeSet := fun h1 h2 =>
    Set.disjoint_left.mp hdisj h1 h2
  have hv4_c2 : d.v₄ ∈ c₂.support := hsub d.v₄ ((d.hsupp d.v₄).mpr (by tauto))
  obtain ⟨h41a, r1, hrot1, hr1_path⟩ := rotate_starts_with_dart hc₂ hv4_c2 h41 h41_f h41_s
  have hrot_edge : (c₂.rotate d.v₄ hv4_c2).toSubgraph.edgeSet = c₂.toSubgraph.edgeSet :=
    congrArg Subgraph.edgeSet (Walk.toSubgraph_rotate c₂ hv4_c2)
  have hd_in_rot : ∀ {e : G.Dart}, e ∈ c₂.darts → e ∈ (c₂.rotate d.v₄ hv4_c2).darts := fun he =>
    (c₂.rotate_darts d.v₄ hv4_c2).mem_iff.mpr he
  -- Extract `d₁₃` at start of `r1`!
  have h13_r1 : d₁₃ ∈ r1.darts := by
    have h := hd_in_rot h13
    rw [hrot1, Walk.darts_cons, List.mem_cons] at h
    exact h.resolve_left (fun heq => d.h14 ((congrArg (fun x : G.Dart => x.fst) heq).symm.trans h13_f).symm)
  obtain ⟨h13a, r2, hr1_eq⟩ := path_starts_with_dart hr1_path h13_r1 h13_f h13_s
  have hr2_path : r2.IsPath := (hr1_eq ▸ hr1_path).of_cons
  -- Extract `d₃₀` at start of `r2`!
  have h30_r2 : d₃₀ ∈ r2.darts := by
    have h := hd_in_rot h30
    rw [hrot1, hr1_eq, Walk.darts_cons, Walk.darts_cons, List.mem_cons, List.mem_cons] at h
    exact (h.resolve_left (fun heq => d.h34 ((congrArg (fun x : G.Dart => x.fst) heq).symm.trans h30_f).symm)).resolve_left
      (fun heq => d.h13 ((congrArg (fun x : G.Dart => x.fst) heq).symm.trans h30_f))
  obtain ⟨h30a, q, hr2_eq⟩ := path_starts_with_dart hr2_path h30_r2 h30_f h30_s
  have hq_path : q.IsPath := (hr2_eq ▸ hr2_path).of_cons
  -- `v₂ ∈ q.support` (and `v₂ ≠ v₀`), so split `q` right before `v₂`: `q = arc₁ ++ cons hx2 q₂`!
  have hv2_q : d.v₂ ∈ q.support := by
    have h := (Walk.mem_support_rotate_iff c₂ d.v₄ hv4_c2).mpr (hsub d.v₂ ((d.hsupp d.v₂).mpr (by tauto)))
    rw [hrot1, hr1_eq, hr2_eq, Walk.support_cons, Walk.support_cons, Walk.support_cons,
      List.mem_cons, List.mem_cons, List.mem_cons] at h
    exact ((h.resolve_left d.h24).resolve_left d.h12.symm).resolve_left d.h23
  obtain ⟨x, arc₁, hx2, q₂, hq_split⟩ := split_walk_before_vertex'' q hv2_q d.h02.symm
  -- Split `q₂ : v₂ → v₄` right before `v₄`: `q₂ = arc₂ ++ cons hy4 Walk.nil`!
  obtain ⟨y, arc₂, hy4, q_nil, hq2_split⟩ := split_walk_before_vertex'' q₂ (Walk.end_mem_support q₂) d.h24.symm
  cases hq_nil_eq : q_nil with
  | cons _ _ =>
    exfalso
    have hnd := hq_path.support_nodup
    rw [hq_split, hq2_split, hq_nil_eq, Walk.support_append, Walk.support_cons,
      Walk.support_append, Walk.support_cons, Walk.support_cons, List.tail_cons, List.tail_cons,
      List.nodup_append, List.nodup_append] at hnd
    exact (List.nodup_cons.mp hnd.2.1.2.1).1 (Walk.end_mem_support _)
  | nil =>
    have hrot_full : c₂.rotate d.v₄ hv4_c2 =
        Walk.cons h41a (Walk.cons h13a (Walk.cons h30a
          (arc₁.append (Walk.cons hx2 (arc₂.append (Walk.cons hy4 Walk.nil)))))) := by
      rw [hrot1, hr1_eq, hr2_eq, hq_split, hq2_split, hq_nil_eq]
    -- Identify `x = d₂.fst ∉ c₁.support` and `y = d₄.fst ∉ c₁.support`!
    have hd₂_q : d₂ ∈ q.darts := by
      have h := hd_in_rot hd₂
      rw [hrot1, hr1_eq, hr2_eq, Walk.darts_cons, Walk.darts_cons, Walk.darts_cons,
        List.mem_cons, List.mem_cons, List.mem_cons] at h
      exact ((h.resolve_left (fun heq => d.h12 ((congrArg (fun x : G.Dart => x.snd) heq).symm.trans hd₂_s))).resolve_left
        (fun heq => d.h23 ((congrArg (fun x : G.Dart => x.snd) heq).symm.trans hd₂_s).symm)).resolve_left
        (fun heq => d.h02 ((congrArg (fun x : G.Dart => x.snd) heq).symm.trans hd₂_s))
    have hx2_q : (⟨(x, d.v₂), hx2⟩ : G.Dart) ∈ q.darts := by
      rw [hq_split, Walk.darts_append, Walk.darts_cons]; simp
    have hx_eq : d₂.fst = x := congrArg (fun x : G.Dart => x.fst) (dart_eq_of_snd_eq' hq_path hd₂_q hx2_q hd₂_s)
    have hx_not_c1 : x ∉ c₁.support := hx_eq ▸ hd₂_f
    have hd₄_q : d₄ ∈ q.darts := by
      have h := hd_in_rot hd₄
      rw [hrot1, hr1_eq, hr2_eq, Walk.darts_cons, Walk.darts_cons, Walk.darts_cons,
        List.mem_cons, List.mem_cons, List.mem_cons] at h
      exact ((h.resolve_left (fun heq => d.h14 ((congrArg (fun x : G.Dart => x.snd) heq).symm.trans hd₄_s))).resolve_left
        (fun heq => d.h34 ((congrArg (fun x : G.Dart => x.snd) heq).symm.trans hd₄_s))).resolve_left
        (fun heq => d.h04 ((congrArg (fun x : G.Dart => x.snd) heq).symm.trans hd₄_s))
    have hy4_q : (⟨(y, d.v₄), hy4⟩ : G.Dart) ∈ q.darts := by
      rw [hq_split, hq2_split, hq_nil_eq, Walk.darts_append, Walk.darts_cons, Walk.darts_append, Walk.darts_cons]; simp
    have hy_eq : d₄.fst = y := congrArg (fun x : G.Dart => x.fst) (dart_eq_of_snd_eq' hq_path hd₄_q hy4_q hd₄_s)
    have hy_not_c1 : y ∉ c₁.support := hy_eq ▸ hd₄_f
    -- Support disjointness from `hr1_path.support_nodup`!
    have hnd_r1 : (d.v₁ :: d.v₃ :: (arc₁.support ++ arc₂.support ++ [d.v₄])).Nodup := by
      have h := hr1_path.support_nodup
      rw [hr1_eq, hr2_eq, hq_split, hq2_split, hq_nil_eq] at h
      simpa [Walk.support_cons, Walk.support_append, Walk.support_nil, List.append_assoc] using h
    rw [List.nodup_cons, List.nodup_cons] at hnd_r1
    have hnd_arcs : (arc₁.support ++ arc₂.support ++ [d.v₄]).Nodup := hnd_r1.2.2
    rw [List.nodup_append, List.nodup_append] at hnd_arcs
    have harc1_path : arc₁.IsPath := by rw [Walk.isPath_def]; exact hnd_arcs.1.1
    have harc2_path : arc₂.IsPath := by rw [Walk.isPath_def]; exact hnd_arcs.1.2.1
    have harc_disj : ∀ a ∈ arc₁.support, ∀ b ∈ arc₂.support, a ≠ b := hnd_arcs.1.2.2
    have hxy_ne : x ≠ y := harc_disj x (Walk.end_mem_support arc₁) y (Walk.end_mem_support arc₂)
    have hx_ne : x ≠ d.v₀ ∧ x ≠ d.v₁ ∧ x ≠ d.v₂ ∧ x ≠ d.v₃ ∧ x ≠ d.v₄ := by
      have := fun h => hx_not_c1 ((d.hsupp x).mpr h); tauto
    have hy_ne : y ≠ d.v₀ ∧ y ≠ d.v₁ ∧ y ≠ d.v₂ ∧ y ≠ d.v₃ ∧ y ≠ d.v₄ := by
      have := fun h => hy_not_c1 ((d.hsupp y).mpr h); tauto
    -- Build `P₁ : x → y` = `x - v₂ - v₁ - v₀ - v₃ - v₄ - y`!
    let wP1 : G.Walk x y :=
      Walk.cons hx2 (Walk.cons d.hadj12.symm (Walk.cons d.hadj01.symm
        (Walk.cons h30a.symm (Walk.cons d.hadj34 (Walk.cons hy4.symm Walk.nil)))))
    have hwP1_path : wP1.IsPath := by
      rw [Walk.isPath_def]
      simp only [wP1, Walk.support_cons, Walk.support_nil, List.nodup_cons, List.mem_cons,
        List.not_mem_nil, or_false, not_or, not_false_eq_true, List.nodup_nil, and_true]
      exact ⟨⟨hx_ne.2.2.1, hx_ne.2.1, hx_ne.1, hx_ne.2.2.2.1, hx_ne.2.2.2.2, hxy_ne⟩,
             ⟨d.h12.symm, d.h02.symm, d.h23, d.h24, hy_ne.2.2.1.symm⟩,
             ⟨d.h01.symm, d.h13, d.h14, hy_ne.2.1.symm⟩,
             ⟨d.h03, d.h04, hy_ne.1.symm⟩,
             ⟨d.h34, hy_ne.2.2.2.1.symm⟩, hy_ne.2.2.2.2.symm⟩
    let P₁ : PathPiece G := ⟨x, y, wP1, hwP1_path, hxy_ne⟩
    -- Build `P₂ : x → y` = `arc₁.reverse ++ (v₀ - v₄ - v₁ - v₃ - v₂) ++ arc₂`!
    let mid : G.Walk d.v₀ y :=
      Walk.cons d.hadj40.symm (Walk.cons h41a (Walk.cons h13a (Walk.cons d.hadj23.symm arc₂)))
    let wP2 : G.Walk x y := arc₁.reverse.append mid
    have hwP2_path : wP2.IsPath := by
      rw [Walk.isPath_def]
      have hmid_nd : mid.support.tail.Nodup := by
        simp only [mid, Walk.support_cons, List.tail_cons, List.nodup_cons, List.mem_cons, not_or]
        have hv4_not2 : d.v₄ ∉ arc₂.support := fun h => hnd_arcs.2.2 d.v₄ (List.mem_append_right _ h) d.v₄ (by simp) rfl
        have hv1_not2 : d.v₁ ∉ arc₂.support := fun h => hnd_r1.1 (List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_right _ h)))
        have hv3_not2 : d.v₃ ∉ arc₂.support := fun h => hnd_r1.2.1 (List.mem_append_left _ (List.mem_append_right _ h))
        exact ⟨⟨d.h14.symm, d.h34.symm, hv4_not2⟩, ⟨d.h13, hv1_not2⟩, hv3_not2, harc2_path.support_nodup⟩
      rw [show wP2.support = arc₁.reverse.support ++ mid.support.tail from Walk.support_append _ _,
        List.nodup_append]
      refine ⟨harc1_path.reverse.support_nodup, hmid_nd, ?_⟩
      intro a ha b hb
      rw [Walk.support_reverse, List.mem_reverse] at ha
      simp only [mid, Walk.support_cons, List.tail_cons, List.mem_cons] at hb
      rcases hb with rfl | rfl | rfl | hb2
      · exact fun heq => hnd_arcs.2.2 d.v₄ (List.mem_append_left _ (heq ▸ ha)) d.v₄ (by simp) rfl
      · exact fun heq => hnd_r1.1 (List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_left _ (heq ▸ ha))))
      · exact fun heq => hnd_r1.2.1 (List.mem_append_left _ (List.mem_append_left _ (heq ▸ ha)))
      · exact harc_disj a ha b hb2
    let P₂ : PathPiece G := ⟨x, y, wP2, hwP2_path, hxy_ne⟩
    -- Edge-set accounting & disjointness!
    have hc2_edges : c₂.toSubgraph.edgeSet =
        insert s(d.v₄, d.v₁) (insert s(d.v₁, d.v₃) (insert s(d.v₃, d.v₀)
          (insert s(x, d.v₂) (insert s(y, d.v₄) (arc₁.toSubgraph.edgeSet ∪ arc₂.toSubgraph.edgeSet))))) := by
      rw [← hrot_edge, hrot_full]
      ext e
      simp only [Walk.mem_edges_toSubgraph, Walk.edges_cons, Walk.edges_append, Walk.edges_nil,
        List.mem_cons, List.mem_append, List.not_mem_nil, or_false, Set.mem_insert_iff, Set.mem_union]
      constructor
      · rintro (h | h | h | h | h | h | h)
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
        · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
      · rintro (h | h | h | h | h | h | h)
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))
        · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
    have hP1_edges : P₁.walk.toSubgraph.edgeSet =
        {s(x, d.v₂), s(d.v₁, d.v₂), s(d.v₀, d.v₁), s(d.v₃, d.v₀), s(d.v₃, d.v₄), s(y, d.v₄)} := by
      ext e
      simp only [P₁, wP1, Walk.mem_edges_toSubgraph, Walk.edges_cons, Walk.edges_nil,
        List.mem_cons, List.not_mem_nil, or_false, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro (rfl | rfl | rfl | rfl | rfl | rfl)
        · exact Or.inl rfl
        · exact Or.inr (Or.inl Sym2.eq_swap)
        · exact Or.inr (Or.inr (Or.inl Sym2.eq_swap))
        · exact Or.inr (Or.inr (Or.inr (Or.inl Sym2.eq_swap)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr Sym2.eq_swap))))
      · rintro (rfl | rfl | rfl | rfl | rfl | rfl)
        · exact Or.inl rfl
        · exact Or.inr (Or.inl Sym2.eq_swap)
        · exact Or.inr (Or.inr (Or.inl Sym2.eq_swap))
        · exact Or.inr (Or.inr (Or.inr (Or.inl Sym2.eq_swap)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr Sym2.eq_swap))))
    have hP2_edges : P₂.walk.toSubgraph.edgeSet =
        insert s(d.v₄, d.v₀) (insert s(d.v₄, d.v₁) (insert s(d.v₁, d.v₃) (insert s(d.v₂, d.v₃)
          (arc₁.toSubgraph.edgeSet ∪ arc₂.toSubgraph.edgeSet)))) := by
      ext e
      simp only [P₂, wP2, mid, Walk.mem_edges_toSubgraph, Walk.edges_append, Walk.edges_cons,
        Walk.edges_reverse, List.mem_append, List.mem_cons, List.mem_reverse, Set.mem_insert_iff,
        Set.mem_union]
      constructor
      · rintro (h | rfl | rfl | rfl | rfl | h)
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
        · exact Or.inl Sym2.eq_swap
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inr (Or.inr (Or.inl Sym2.eq_swap)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))
      · rintro (rfl | rfl | rfl | rfl | h | h)
        · exact Or.inr (Or.inl Sym2.eq_swap)
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl Sym2.eq_swap))))
        · exact Or.inl h
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))
    have hc2_nd : (c₂.rotate d.v₄ hv4_c2).edges.Nodup := (hc₂.rotate hv4_c2).isTrail.edges_nodup
    rw [hrot_full] at hc2_nd
    simp only [Walk.edges_cons, Walk.edges_append, Walk.edges_nil, List.nodup_cons,
      List.mem_cons, List.mem_append, List.not_mem_nil, or_false, not_or] at hc2_nd
    have hq_nd := hc2_nd.2.2.2
    rw [List.nodup_append, List.nodup_cons, List.nodup_append] at hq_nd
    have harcs_sub : arc₁.toSubgraph.edgeSet ∪ arc₂.toSubgraph.edgeSet ⊆ c₂.toSubgraph.edgeSet := fun e he => by
      rw [hc2_edges]; exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ he))))
    have h30_c2 : s(d.v₃, d.v₀) ∈ c₂.toSubgraph.edgeSet := by rw [hc2_edges]; simp
    have h41_c2 : s(d.v₄, d.v₁) ∈ c₂.toSubgraph.edgeSet := by rw [hc2_edges]; simp
    have h13_c2 : s(d.v₁, d.v₃) ∈ c₂.toSubgraph.edgeSet := by rw [hc2_edges]; simp
    have hx2_c2 : s(x, d.v₂) ∈ c₂.toSubgraph.edgeSet := by rw [hc2_edges]; simp
    have hy4_c2 : s(y, d.v₄) ∈ c₂.toSubgraph.edgeSet := by rw [hc2_edges]; simp
    refine ⟨P₁, P₂, ?_, ?_⟩
    · rw [hP1_edges, hP2_edges, Set.disjoint_left]
      intro e h1 h2
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_union] at h1 h2
      rcases h1 with rfl | rfl | rfl | rfl | rfl | rfl
      · rcases h2 with heq | heq | heq | heq | h1a | h2a
        · exact hnot_c1 (by rw [d.hedges]; simp) (heq ▸ hx2_c2)
        · exact hc2_nd.1.2.2.2.1 heq.symm
        · exact hc2_nd.2.1.2.2.1 heq.symm
        · exact hnot_c1 (by rw [d.hedges]; simp) (heq ▸ hx2_c2)
        · exact hq_nd.2.2 _ ((Walk.mem_edges_toSubgraph arc₁).mp h1a) _ List.mem_cons_self rfl
        · exact hq_nd.2.1.1 (List.mem_append_left _ ((Walk.mem_edges_toSubgraph arc₂).mp h2a))
      · rcases h2 with heq | heq | heq | heq | h1a | h2a
        · rw [Sym2.eq_iff] at heq; rcases heq with ⟨h, _⟩ | ⟨h, _⟩ <;> [exact d.h14 h; exact d.h01 h.symm]
        · exact hnot_c1 (by rw [d.hedges]; simp) (heq ▸ h41_c2)
        · exact hnot_c1 (by rw [d.hedges]; simp) (heq ▸ h13_c2)
        · rw [Sym2.eq_iff] at heq; rcases heq with ⟨h, _⟩ | ⟨h, _⟩ <;> [exact d.h12 h; exact d.h13 h]
        · exact hnot_c1 (by rw [d.hedges]; simp) (harcs_sub (Or.inl h1a))
        · exact hnot_c1 (by rw [d.hedges]; simp) (harcs_sub (Or.inr h2a))
      · rcases h2 with heq | heq | heq | heq | h1a | h2a
        · rw [Sym2.eq_iff] at heq; rcases heq with ⟨h, _⟩ | ⟨_, h⟩ <;> [exact d.h04 h; exact d.h14 h]
        · exact hnot_c1 (by rw [d.hedges]; simp) (heq ▸ h41_c2)
        · exact hnot_c1 (by rw [d.hedges]; simp) (heq ▸ h13_c2)
        · rw [Sym2.eq_iff] at heq; rcases heq with ⟨h, _⟩ | ⟨h, _⟩ <;> [exact d.h02 h; exact d.h03 h]
        · exact hnot_c1 (by rw [d.hedges]; simp) (harcs_sub (Or.inl h1a))
        · exact hnot_c1 (by rw [d.hedges]; simp) (harcs_sub (Or.inr h2a))
      · rcases h2 with heq | heq | heq | heq | h1a | h2a
        · exact hnot_c1 (by rw [d.hedges]; simp) (heq ▸ h30_c2)
        · exact hc2_nd.1.2.1 heq.symm
        · exact hc2_nd.2.1.1 heq.symm
        · exact hnot_c1 (by rw [d.hedges]; simp) (heq ▸ h30_c2)
        · exact hc2_nd.2.2.1.1 ((Walk.mem_edges_toSubgraph arc₁).mp h1a)
        · exact hc2_nd.2.2.1.2.2.1 ((Walk.mem_edges_toSubgraph arc₂).mp h2a)
      · rcases h2 with heq | heq | heq | heq | h1a | h2a
        · rw [Sym2.eq_iff] at heq; rcases heq with ⟨h, _⟩ | ⟨h, _⟩ <;> [exact d.h34 h; exact d.h03 h.symm]
        · exact hnot_c1 (by rw [d.hedges]; simp) (heq ▸ h41_c2)
        · exact hnot_c1 (by rw [d.hedges]; simp) (heq ▸ h13_c2)
        · rw [Sym2.eq_iff] at heq; rcases heq with ⟨h, _⟩ | ⟨_, h⟩ <;> [exact d.h23 h.symm; exact d.h24 h.symm]
        · exact hnot_c1 (by rw [d.hedges]; simp) (harcs_sub (Or.inl h1a))
        · exact hnot_c1 (by rw [d.hedges]; simp) (harcs_sub (Or.inr h2a))
      · rcases h2 with heq | heq | heq | heq | h1a | h2a
        · exact hnot_c1 (by rw [d.hedges]; simp) (heq ▸ hy4_c2)
        · exact hc2_nd.1.2.2.2.2.2 heq.symm
        · exact hc2_nd.2.1.2.2.2.2 heq.symm
        · exact hnot_c1 (by rw [d.hedges]; simp) (heq ▸ hy4_c2)
        · exact hq_nd.2.2 _ ((Walk.mem_edges_toSubgraph arc₁).mp h1a) _
            (List.mem_cons_of_mem _ (List.mem_append_right _ List.mem_cons_self)) rfl
        · exact hq_nd.2.1.2.2.2 _ ((Walk.mem_edges_toSubgraph arc₂).mp h2a) _ List.mem_cons_self rfl
    · rw [hP1_edges, hP2_edges, d.hedges, hc2_edges]
      ext e
      simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ((rfl | rfl | rfl | rfl | rfl | rfl) | (rfl | rfl | rfl | rfl | h | h))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
        · exact Or.inl (Or.inr (Or.inl rfl))
        · exact Or.inl (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
        · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
        · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inl (Or.inr (Or.inr (Or.inl rfl)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))))
      · rintro ((rfl | rfl | rfl | rfl | rfl) | (rfl | rfl | rfl | rfl | rfl | h | h))
        · exact Or.inl (Or.inr (Or.inr (Or.inl rfl)))
        · exact Or.inl (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
        · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
        · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
        · exact Or.inl (Or.inl rfl)
        · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))

/-- Helper Config #2: `C₅` + edge-disjoint `c₂` (`V(C₅) ⊆ V(c₂)`) having darts `v₄ → v₁ → v₃` and
`v₂ → v₀`, and `pred(v₂) ∉ C₅`, `pred(v₄) ∉ C₅`, splits into TWO edge-disjoint simple paths! -/
private lemma C5_full_config2_split {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {a₁ a₂ : V} (c₁ : G.Walk a₁ a₁) (d : C5Data c₁)
    (c₂ : G.Walk a₂ a₂) (hc₂ : c₂.IsCycle)
    (hdisj : Disjoint c₁.toSubgraph.edgeSet c₂.toSubgraph.edgeSet)
    (hsub : ∀ w ∈ c₁.support, w ∈ c₂.support)
    {d₄₁ d₁₃ d₂₀ : G.Dart}
    (h41 : d₄₁ ∈ c₂.darts) (h41_f : d₄₁.fst = d.v₄) (h41_s : d₄₁.snd = d.v₁)
    (h13 : d₁₃ ∈ c₂.darts) (h13_f : d₁₃.fst = d.v₁) (h13_s : d₁₃.snd = d.v₃)
    (h20 : d₂₀ ∈ c₂.darts) (h20_f : d₂₀.fst = d.v₂) (h20_s : d₂₀.snd = d.v₀)
    {d₂ d₄ : G.Dart}
    (hd₂ : d₂ ∈ c₂.darts) (hd₂_s : d₂.snd = d.v₂) (hd₂_f : d₂.fst ∉ c₁.support)
    (hd₄ : d₄ ∈ c₂.darts) (hd₄_s : d₄.snd = d.v₄) (hd₄_f : d₄.fst ∉ c₁.support) :
    ∃ (P₁ P₂ : PathPiece G),
      Disjoint P₁.walk.toSubgraph.edgeSet P₂.walk.toSubgraph.edgeSet ∧
      P₁.walk.toSubgraph.edgeSet ∪ P₂.walk.toSubgraph.edgeSet =
        c₁.toSubgraph.edgeSet ∪ c₂.toSubgraph.edgeSet := by
  have hnot_c1 : ∀ {e : Sym2 V}, e ∈ c₁.toSubgraph.edgeSet → e ∉ c₂.toSubgraph.edgeSet := fun h1 h2 =>
    Set.disjoint_left.mp hdisj h1 h2
  have hv4_c2 : d.v₄ ∈ c₂.support := hsub d.v₄ ((d.hsupp d.v₄).mpr (by tauto))
  obtain ⟨h41a, r1, hrot1, hr1_path⟩ := rotate_starts_with_dart hc₂ hv4_c2 h41 h41_f h41_s
  have hrot_edge : (c₂.rotate d.v₄ hv4_c2).toSubgraph.edgeSet = c₂.toSubgraph.edgeSet :=
    congrArg Subgraph.edgeSet (Walk.toSubgraph_rotate c₂ hv4_c2)
  have hd_in_rot : ∀ {e : G.Dart}, e ∈ c₂.darts → e ∈ (c₂.rotate d.v₄ hv4_c2).darts := fun he =>
    (c₂.rotate_darts d.v₄ hv4_c2).mem_iff.mpr he
  have h13_r1 : d₁₃ ∈ r1.darts := by
    have h := hd_in_rot h13
    rw [hrot1, Walk.darts_cons, List.mem_cons] at h
    exact h.resolve_left (fun heq => d.h14 ((congrArg (fun x : G.Dart => x.fst) heq).symm.trans h13_f).symm)
  obtain ⟨h13a, q, hr1_eq⟩ := path_starts_with_dart hr1_path h13_r1 h13_f h13_s
  have hq_path : q.IsPath := (hr1_eq ▸ hr1_path).of_cons
  -- `v₂ ∈ q.support` (and `v₂ ≠ v₃`), so split `q` right before `v₂`: `q = arc₂ ++ cons hy2 q₂`!
  have hv2_q : d.v₂ ∈ q.support := by
    have h := (Walk.mem_support_rotate_iff c₂ d.v₄ hv4_c2).mpr (hsub d.v₂ ((d.hsupp d.v₂).mpr (by tauto)))
    rw [hrot1, hr1_eq, Walk.support_cons, Walk.support_cons, List.mem_cons, List.mem_cons] at h
    exact (h.resolve_left d.h24).resolve_left d.h12.symm
  obtain ⟨y, arc₂, hy2, q₂, hq_split⟩ := split_walk_before_vertex'' q hv2_q d.h23
  -- `d₂₀ ∈ q₂.darts` (with `fst = v₂`), so `q₂ = cons h20a q₃` (`q₃ : v₀ → v₄`)!
  have hnd_q : q.support.Nodup := hq_path.support_nodup
  rw [hq_split, Walk.support_append, Walk.support_cons, List.tail_cons, List.nodup_append] at hnd_q
  have hq₂_path : q₂.IsPath := by rw [Walk.isPath_def]; exact hnd_q.2.1
  have h20_q₂ : d₂₀ ∈ q₂.darts := by
    have h := hd_in_rot h20
    rw [hrot1, hr1_eq, hq_split, Walk.darts_cons, Walk.darts_cons, Walk.darts_append, Walk.darts_cons,
      List.mem_cons, List.mem_cons, List.mem_append, List.mem_cons] at h
    rcases h with heq | heq | harc | heq | hq2_in
    · exact absurd ((congrArg (fun x : G.Dart => x.fst) heq).symm.trans h20_f) d.h24.symm
    · exact absurd ((congrArg (fun x : G.Dart => x.fst) heq).symm.trans h20_f) d.h12
    · exfalso
      have hv2_arc2 : d.v₂ ∈ arc₂.support :=
        h20_f ▸ Walk.fst_mem_support_of_mem_edges arc₂ (dart_edge_mem_edges' harc)
      exact hnd_q.2.2 d.v₂ hv2_arc2 d.v₂ (Walk.start_mem_support q₂) rfl
    · exact absurd ((congrArg (fun x : G.Dart => x.snd) heq).symm.trans h20_s) d.h02.symm
    · exact hq2_in
  obtain ⟨h20a, q₃, hq2_eq⟩ := path_starts_with_dart hq₂_path h20_q₂ h20_f h20_s
  -- Split `q₃ : v₀ → v₄` right before `v₄`: `q₃ = arc₁ ++ cons hx4 Walk.nil`!
  obtain ⟨x, arc₁, hx4, q_nil, hq3_split⟩ := split_walk_before_vertex'' q₃ (Walk.end_mem_support q₃) d.h04.symm
  cases hq_nil_eq : q_nil with
  | cons _ _ =>
    exfalso
    have hnd := hq₂_path.support_nodup
    rw [hq2_eq, hq3_split, hq_nil_eq, Walk.support_cons, Walk.support_append, Walk.support_cons,
      Walk.support_cons, List.tail_cons, List.nodup_cons, List.nodup_append] at hnd
    exact (List.nodup_cons.mp hnd.2.2.1).1 (Walk.end_mem_support _)
  | nil =>
    have hrot_full : c₂.rotate d.v₄ hv4_c2 =
        Walk.cons h41a (Walk.cons h13a
          (arc₂.append (Walk.cons hy2 (Walk.cons h20a (arc₁.append (Walk.cons hx4 Walk.nil)))))) := by
      rw [hrot1, hr1_eq, hq_split, hq2_eq, hq3_split, hq_nil_eq]
    -- Identify `y = d₂.fst ∉ c₁.support` and `x = d₄.fst ∉ c₁.support`!
    have hd₂_q : d₂ ∈ q.darts := by
      have h := hd_in_rot hd₂
      rw [hrot1, hr1_eq, Walk.darts_cons, Walk.darts_cons, List.mem_cons, List.mem_cons] at h
      exact (h.resolve_left (fun heq => d.h12 ((congrArg (fun x : G.Dart => x.snd) heq).symm.trans hd₂_s))).resolve_left
        (fun heq => d.h23 ((congrArg (fun x : G.Dart => x.snd) heq).symm.trans hd₂_s).symm)
    have hy2_q : (⟨(y, d.v₂), hy2⟩ : G.Dart) ∈ q.darts := by
      rw [hq_split, Walk.darts_append, Walk.darts_cons]; simp
    have hy_eq : d₂.fst = y := congrArg (fun x : G.Dart => x.fst) (dart_eq_of_snd_eq' hq_path hd₂_q hy2_q hd₂_s)
    have hy_not_c1 : y ∉ c₁.support := hy_eq ▸ hd₂_f
    have hd₄_q : d₄ ∈ q.darts := by
      have h := hd_in_rot hd₄
      rw [hrot1, hr1_eq, Walk.darts_cons, Walk.darts_cons, List.mem_cons, List.mem_cons] at h
      exact (h.resolve_left (fun heq => d.h14 ((congrArg (fun x : G.Dart => x.snd) heq).symm.trans hd₄_s))).resolve_left
        (fun heq => d.h34 ((congrArg (fun x : G.Dart => x.snd) heq).symm.trans hd₄_s))
    have hx4_q : (⟨(x, d.v₄), hx4⟩ : G.Dart) ∈ q.darts := by
      rw [hq_split, hq2_eq, hq3_split, hq_nil_eq, Walk.darts_append, Walk.darts_cons,
        Walk.darts_cons, Walk.darts_append, Walk.darts_cons]; simp
    have hx_eq : d₄.fst = x := congrArg (fun x : G.Dart => x.fst) (dart_eq_of_snd_eq' hq_path hd₄_q hx4_q hd₄_s)
    have hx_not_c1 : x ∉ c₁.support := hx_eq ▸ hd₄_f
    -- Support disjointness from `hr1_path.support_nodup`!
    have hnd_r1 : (d.v₁ :: (arc₂.support ++ (d.v₂ :: (arc₁.support ++ [d.v₄])))).Nodup := by
      have h := hr1_path.support_nodup
      rw [hr1_eq, hq_split, hq2_eq, hq3_split, hq_nil_eq] at h
      simpa [Walk.support_cons, Walk.support_append, Walk.support_nil, List.append_assoc] using h
    rw [List.nodup_cons, List.nodup_append, List.nodup_cons, List.nodup_append] at hnd_r1
    have harc2_path : arc₂.IsPath := by rw [Walk.isPath_def]; exact hnd_r1.2.1
    have harc1_path : arc₁.IsPath := by rw [Walk.isPath_def]; exact hnd_r1.2.2.1.2.1
    have harc_disj : ∀ a ∈ arc₁.support, ∀ b ∈ arc₂.support, a ≠ b := fun a ha b hb heq =>
      hnd_r1.2.2.2 b hb a (List.mem_cons_of_mem _ (List.mem_append_left _ ha)) heq.symm
    have hxy_ne : x ≠ y := harc_disj x (Walk.end_mem_support arc₁) y (Walk.end_mem_support arc₂)
    have hx_ne : x ≠ d.v₀ ∧ x ≠ d.v₁ ∧ x ≠ d.v₂ ∧ x ≠ d.v₃ ∧ x ≠ d.v₄ := by
      have := fun h => hx_not_c1 ((d.hsupp x).mpr h); tauto
    have hy_ne : y ≠ d.v₀ ∧ y ≠ d.v₁ ∧ y ≠ d.v₂ ∧ y ≠ d.v₃ ∧ y ≠ d.v₄ := by
      have := fun h => hy_not_c1 ((d.hsupp y).mpr h); tauto
    -- Build `P₁ : x → y` = `x - v₄ - v₀ - v₁ - v₃ - v₂ - y`!
    let wP1 : G.Walk x y :=
      Walk.cons hx4 (Walk.cons d.hadj40 (Walk.cons d.hadj01
        (Walk.cons h13a (Walk.cons d.hadj23.symm (Walk.cons hy2.symm Walk.nil)))))
    have hwP1_path : wP1.IsPath := by
      rw [Walk.isPath_def]
      simp only [wP1, Walk.support_cons, Walk.support_nil, List.nodup_cons, List.mem_cons,
        List.not_mem_nil, or_false, not_or, not_false_eq_true, List.nodup_nil, and_true]
      exact ⟨⟨hx_ne.2.2.2.2, hx_ne.1, hx_ne.2.1, hx_ne.2.2.2.1, hx_ne.2.2.1, hxy_ne⟩,
             ⟨d.h04.symm, d.h14.symm, d.h34.symm, d.h24.symm, hy_ne.2.2.2.2.symm⟩,
             ⟨d.h01, d.h03, d.h02, hy_ne.1.symm⟩,
             ⟨d.h13, d.h12, hy_ne.2.1.symm⟩,
             ⟨d.h23.symm, hy_ne.2.2.2.1.symm⟩, hy_ne.2.2.1.symm⟩
    let P₁ : PathPiece G := ⟨x, y, wP1, hwP1_path, hxy_ne⟩
    -- Build `P₂ : x → y` = `arc₁.reverse ++ (v₀ - v₂ - v₁ - v₄ - v₃) ++ arc₂`!
    let mid : G.Walk d.v₀ y :=
      Walk.cons h20a.symm (Walk.cons d.hadj12.symm (Walk.cons h41a.symm (Walk.cons d.hadj34.symm arc₂)))
    let wP2 : G.Walk x y := arc₁.reverse.append mid
    have hwP2_path : wP2.IsPath := by
      rw [Walk.isPath_def]
      have hmid_nd : mid.support.tail.Nodup := by
        simp only [mid, Walk.support_cons, List.tail_cons, List.nodup_cons, List.mem_cons, not_or]
        have hv2_not2 : d.v₂ ∉ arc₂.support := fun h => hnd_r1.2.2.2 d.v₂ h d.v₂ List.mem_cons_self rfl
        have hv1_not2 : d.v₁ ∉ arc₂.support := fun h => hnd_r1.1 (List.mem_append_left _ h)
        have hv4_not2 : d.v₄ ∉ arc₂.support := fun h =>
          hnd_r1.2.2.2 d.v₄ h d.v₄ (List.mem_cons_of_mem _ (List.mem_append_right _ (by simp))) rfl
        exact ⟨⟨d.h12.symm, d.h24, hv2_not2⟩, ⟨d.h14, hv1_not2⟩, hv4_not2, harc2_path.support_nodup⟩
      rw [show wP2.support = arc₁.reverse.support ++ mid.support.tail from Walk.support_append _ _,
        List.nodup_append]
      refine ⟨harc1_path.reverse.support_nodup, hmid_nd, ?_⟩
      intro a ha b hb
      rw [Walk.support_reverse, List.mem_reverse] at ha
      simp only [mid, Walk.support_cons, List.tail_cons, List.mem_cons] at hb
      rcases hb with rfl | rfl | rfl | hb2
      · exact fun heq => hnd_r1.2.2.1.1 (List.mem_append_left _ (heq ▸ ha))
      · exact fun heq => hnd_r1.1 (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_left _ (heq ▸ ha))))
      · exact fun heq => hnd_r1.2.2.1.2.2.2 d.v₄ (heq ▸ ha) d.v₄ (by simp) rfl
      · exact harc_disj a ha b hb2
    let P₂ : PathPiece G := ⟨x, y, wP2, hwP2_path, hxy_ne⟩
    -- Edge-set accounting & disjointness!
    have hc2_edges : c₂.toSubgraph.edgeSet =
        insert s(d.v₄, d.v₁) (insert s(d.v₁, d.v₃) (insert s(y, d.v₂) (insert s(d.v₂, d.v₀)
          (insert s(x, d.v₄) (arc₁.toSubgraph.edgeSet ∪ arc₂.toSubgraph.edgeSet))))) := by
      rw [← hrot_edge, hrot_full]
      ext e
      simp only [Walk.mem_edges_toSubgraph, Walk.edges_cons, Walk.edges_append, Walk.edges_nil,
        List.mem_cons, List.mem_append, List.not_mem_nil, or_false, Set.mem_insert_iff, Set.mem_union]
      constructor
      · rintro (h | h | h | h | h | h | h)
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
      · rintro (h | h | h | h | h | h | h)
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
        · exact Or.inr (Or.inr (Or.inl h))
    have hP1_edges : P₁.walk.toSubgraph.edgeSet =
        {s(x, d.v₄), s(d.v₄, d.v₀), s(d.v₀, d.v₁), s(d.v₁, d.v₃), s(d.v₂, d.v₃), s(y, d.v₂)} := by
      ext e
      simp only [P₁, wP1, Walk.mem_edges_toSubgraph, Walk.edges_cons, Walk.edges_nil,
        List.mem_cons, List.not_mem_nil, or_false, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro (rfl | rfl | rfl | rfl | rfl | rfl)
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl Sym2.eq_swap))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr Sym2.eq_swap))))
      · rintro (rfl | rfl | rfl | rfl | rfl | rfl)
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl Sym2.eq_swap))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr Sym2.eq_swap))))
    have hP2_edges : P₂.walk.toSubgraph.edgeSet =
        insert s(d.v₂, d.v₀) (insert s(d.v₁, d.v₂) (insert s(d.v₄, d.v₁) (insert s(d.v₃, d.v₄)
          (arc₁.toSubgraph.edgeSet ∪ arc₂.toSubgraph.edgeSet)))) := by
      ext e
      simp only [P₂, wP2, mid, Walk.mem_edges_toSubgraph, Walk.edges_append, Walk.edges_cons,
        Walk.edges_reverse, List.mem_append, List.mem_cons, List.mem_reverse, Set.mem_insert_iff,
        Set.mem_union]
      constructor
      · rintro (h | rfl | rfl | rfl | rfl | h)
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
        · exact Or.inl Sym2.eq_swap
        · exact Or.inr (Or.inl Sym2.eq_swap)
        · exact Or.inr (Or.inr (Or.inl Sym2.eq_swap))
        · exact Or.inr (Or.inr (Or.inr (Or.inl Sym2.eq_swap)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))
      · rintro (rfl | rfl | rfl | rfl | h | h)
        · exact Or.inr (Or.inl Sym2.eq_swap)
        · exact Or.inr (Or.inr (Or.inl Sym2.eq_swap))
        · exact Or.inr (Or.inr (Or.inr (Or.inl Sym2.eq_swap)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl Sym2.eq_swap))))
        · exact Or.inl h
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))
    have hc2_nd : (c₂.rotate d.v₄ hv4_c2).edges.Nodup := (hc₂.rotate hv4_c2).isTrail.edges_nodup
    rw [hrot_full] at hc2_nd
    simp only [Walk.edges_cons, Walk.edges_append, Walk.edges_nil, List.nodup_cons,
      List.mem_cons, List.mem_append, List.not_mem_nil, or_false, not_or] at hc2_nd
    have hq_nd := hc2_nd.2.2
    rw [List.nodup_append, List.nodup_cons, List.nodup_cons, List.nodup_append] at hq_nd
    have harcs_sub : arc₁.toSubgraph.edgeSet ∪ arc₂.toSubgraph.edgeSet ⊆ c₂.toSubgraph.edgeSet := fun e he => by
      rw [hc2_edges]; exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ he))))
    have h41_c2 : s(d.v₄, d.v₁) ∈ c₂.toSubgraph.edgeSet := by rw [hc2_edges]; simp
    have h13_c2 : s(d.v₁, d.v₃) ∈ c₂.toSubgraph.edgeSet := by rw [hc2_edges]; simp
    have h20_c2 : s(d.v₂, d.v₀) ∈ c₂.toSubgraph.edgeSet := by rw [hc2_edges]; simp
    have hy2_c2 : s(y, d.v₂) ∈ c₂.toSubgraph.edgeSet := by rw [hc2_edges]; simp
    have hx4_c2 : s(x, d.v₄) ∈ c₂.toSubgraph.edgeSet := by rw [hc2_edges]; simp
    refine ⟨P₁, P₂, ?_, ?_⟩
    · rw [hP1_edges, hP2_edges, Set.disjoint_left]
      intro e h1 h2
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_union] at h1 h2
      rcases h1 with rfl | rfl | rfl | rfl | rfl | rfl
      · rcases h2 with heq | heq | heq | heq | h1a | h2a
        · exact hq_nd.2.1.2.1 (heq ▸ List.mem_append_right _ List.mem_cons_self)
        · exact hnot_c1 (by rw [d.hedges]; simp) (heq ▸ hx4_c2)
        · exact hc2_nd.1.2.2.2.2.2 heq.symm
        · exact hnot_c1 (by rw [d.hedges]; simp) (heq ▸ hx4_c2)
        · exact hq_nd.2.1.2.2.2.2 _ ((Walk.mem_edges_toSubgraph arc₁).mp h1a) _ List.mem_cons_self rfl
        · exact hq_nd.2.2 _ ((Walk.mem_edges_toSubgraph arc₂).mp h2a) _
            (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _ List.mem_cons_self))) rfl
      · rcases h2 with heq | heq | heq | heq | h1a | h2a
        · exact hnot_c1 (by rw [d.hedges]; simp) (heq ▸ h20_c2)
        · rw [Sym2.eq_iff] at heq; rcases heq with ⟨h, _⟩ | ⟨h, _⟩ <;> [exact d.h14 h.symm; exact d.h24 h.symm]
        · exact hnot_c1 (by rw [d.hedges]; simp) (heq ▸ h41_c2)
        · rw [Sym2.eq_iff] at heq; rcases heq with ⟨h, _⟩ | ⟨_, h⟩ <;> [exact d.h34 h.symm; exact d.h03 h]
        · exact hnot_c1 (by rw [d.hedges]; simp) (harcs_sub (Or.inl h1a))
        · exact hnot_c1 (by rw [d.hedges]; simp) (harcs_sub (Or.inr h2a))
      · rcases h2 with heq | heq | heq | heq | h1a | h2a
        · exact hnot_c1 (by rw [d.hedges]; simp) (heq ▸ h20_c2)
        · rw [Sym2.eq_iff] at heq; rcases heq with ⟨h, _⟩ | ⟨h, _⟩ <;> [exact d.h01 h; exact d.h02 h]
        · exact hnot_c1 (by rw [d.hedges]; simp) (heq ▸ h41_c2)
        · rw [Sym2.eq_iff] at heq; rcases heq with ⟨h, _⟩ | ⟨h, _⟩ <;> [exact d.h03 h; exact d.h04 h]
        · exact hnot_c1 (by rw [d.hedges]; simp) (harcs_sub (Or.inl h1a))
        · exact hnot_c1 (by rw [d.hedges]; simp) (harcs_sub (Or.inr h2a))
      · rcases h2 with heq | heq | heq | heq | h1a | h2a
        · exact hc2_nd.2.1.2.2.1 heq
        · exact hnot_c1 (by rw [d.hedges]; simp) (heq ▸ h13_c2)
        · exact hc2_nd.1.1 heq.symm
        · exact hnot_c1 (by rw [d.hedges]; simp) (heq ▸ h13_c2)
        · exact hc2_nd.2.1.2.2.2.1 ((Walk.mem_edges_toSubgraph arc₁).mp h1a)
        · exact hc2_nd.2.1.1 ((Walk.mem_edges_toSubgraph arc₂).mp h2a)
      · rcases h2 with heq | heq | heq | heq | h1a | h2a
        · exact hnot_c1 (by rw [d.hedges]; simp) (heq ▸ h20_c2)
        · rw [Sym2.eq_iff] at heq; rcases heq with ⟨h, _⟩ | ⟨_, h⟩ <;> [exact d.h12 h.symm; exact d.h13 h.symm]
        · exact hnot_c1 (by rw [d.hedges]; simp) (heq ▸ h41_c2)
        · rw [Sym2.eq_iff] at heq; rcases heq with ⟨h, _⟩ | ⟨h, _⟩ <;> [exact d.h23 h; exact d.h24 h]
        · exact hnot_c1 (by rw [d.hedges]; simp) (harcs_sub (Or.inl h1a))
        · exact hnot_c1 (by rw [d.hedges]; simp) (harcs_sub (Or.inr h2a))
      · rcases h2 with heq | heq | heq | heq | h1a | h2a
        · have := hq_nd.2.1.1; simp only [List.mem_cons, not_or] at this; exact this.1 heq
        · exact hnot_c1 (by rw [d.hedges]; simp) (heq ▸ hy2_c2)
        · exact hc2_nd.1.2.2.1 heq.symm
        · exact hnot_c1 (by rw [d.hedges]; simp) (heq ▸ hy2_c2)
        · have := hq_nd.2.1.1; simp only [List.mem_cons, List.mem_append, not_or] at this
          exact this.2.1 ((Walk.mem_edges_toSubgraph arc₁).mp h1a)
        · exact hq_nd.2.2 _ ((Walk.mem_edges_toSubgraph arc₂).mp h2a) _ List.mem_cons_self rfl
    · rw [hP1_edges, hP2_edges, d.hedges, hc2_edges]
      ext e
      simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ((rfl | rfl | rfl | rfl | rfl | rfl) | (rfl | rfl | rfl | rfl | h | h))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
        · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
        · exact Or.inl (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inl (Or.inr (Or.inr (Or.inl rfl)))
        · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
        · exact Or.inl (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))))
      · rintro ((rfl | rfl | rfl | rfl | rfl) | (rfl | rfl | rfl | rfl | rfl | h | h))
        · exact Or.inl (Or.inr (Or.inr (Or.inl rfl)))
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
        · exact Or.inl (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
        · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
        · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))

/-- Helper: when EXACTLY two non-adjacent vertices `v₂, v₄` of `C₅` have `pred ∉ C₅` (and `v₀, v₁, v₃`
have `pred ∈ C₅`), `C₅ ∪ c₂` ALWAYS splits into 2 edge-disjoint simple paths (via Config #1 or #2)! -/
private lemma C5_full_two_nonadj_split {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {a₁ a₂ : V} (c₁ : G.Walk a₁ a₁) (d : C5Data c₁)
    (c₂ : G.Walk a₂ a₂) (hc₂ : c₂.IsCycle)
    (hdisj : Disjoint c₁.toSubgraph.edgeSet c₂.toSubgraph.edgeSet)
    (hsub : ∀ w ∈ c₁.support, w ∈ c₂.support)
    {d₀ d₁ d₂ d₃ d₄ : G.Dart}
    (hd₀ : d₀ ∈ c₂.darts) (hs0 : d₀.snd = d.v₀) (hf0 : d₀.fst ∈ c₁.support)
    (hd₁ : d₁ ∈ c₂.darts) (hs1 : d₁.snd = d.v₁) (hf1 : d₁.fst ∈ c₁.support)
    (hd₂ : d₂ ∈ c₂.darts) (hs2 : d₂.snd = d.v₂) (hf2 : d₂.fst ∉ c₁.support)
    (hd₃ : d₃ ∈ c₂.darts) (hs3 : d₃.snd = d.v₃) (hf3 : d₃.fst ∈ c₁.support)
    (hd₄ : d₄ ∈ c₂.darts) (hs4 : d₄.snd = d.v₄) (hf4 : d₄.fst ∉ c₁.support) :
    ∃ (P₁ P₂ : PathPiece G),
      Disjoint P₁.walk.toSubgraph.edgeSet P₂.walk.toSubgraph.edgeSet ∧
      P₁.walk.toSubgraph.edgeSet ∪ P₂.walk.toSubgraph.edgeSet =
        c₁.toSubgraph.edgeSet ∪ c₂.toSubgraph.edgeSet := by
  have hnot_c1 : ∀ {e : Sym2 V}, e ∈ c₁.toSubgraph.edgeSet → e ∉ c₂.edges := fun h1 h2 =>
    Set.disjoint_left.mp hdisj h1 ((Walk.mem_edges_toSubgraph c₂).mpr h2)
  have hf0_cases : d₀.fst = d.v₂ ∨ d₀.fst = d.v₃ := by
    have he : s(d₀.fst, d.v₀) ∈ c₂.edges := hs0 ▸ dart_edge_mem_edges' hd₀
    rcases (d.hsupp d₀.fst).mp hf0 with h | h | h | h | h
    · exact absurd (h.trans hs0.symm) d₀.adj.ne
    · exact absurd (by simpa [h, Sym2.eq_swap] using he) (hnot_c1 (by rw [d.hedges]; simp))
    · exact Or.inl h
    · exact Or.inr h
    · exact absurd (by simpa [h] using he) (hnot_c1 (by rw [d.hedges]; simp))
  have hf1_cases : d₁.fst = d.v₃ ∨ d₁.fst = d.v₄ := by
    have he : s(d₁.fst, d.v₁) ∈ c₂.edges := hs1 ▸ dart_edge_mem_edges' hd₁
    rcases (d.hsupp d₁.fst).mp hf1 with h | h | h | h | h
    · exact absurd (by simpa [h] using he) (hnot_c1 (by rw [d.hedges]; simp))
    · exact absurd (h.trans hs1.symm) d₁.adj.ne
    · exact absurd (by simpa [h, Sym2.eq_swap] using he) (hnot_c1 (by rw [d.hedges]; simp))
    · exact Or.inl h
    · exact Or.inr h
  have hf3_cases : d₃.fst = d.v₀ ∨ d₃.fst = d.v₁ := by
    have he : s(d₃.fst, d.v₃) ∈ c₂.edges := hs3 ▸ dart_edge_mem_edges' hd₃
    rcases (d.hsupp d₃.fst).mp hf3 with h | h | h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · exact absurd (by simpa [h] using he) (hnot_c1 (by rw [d.hedges]; simp))
    · exact absurd (h.trans hs3.symm) d₃.adj.ne
    · exact absurd (by simpa [h, Sym2.eq_swap] using he) (hnot_c1 (by rw [d.hedges]; simp))
  -- Reflection `d' := d.shift.refl` maps `(v₀,v₁,v₂,v₃,v₄) ↦ (v₁,v₀,v₄,v₃,v₂)`!
  let d' := d.shift.refl
  rcases hf3_cases with h30 | h31
  · -- `d₃ = (v₀ → v₃)`, so `d₀ ≠ (v₃ → v₀)` (no 2-cycle!) -> `d₀ = (v₂ → v₀)`!
    have h02 : d₀.fst = d.v₂ := by
      rcases hf0_cases with h | h
      · exact h
      · exfalso
        have : d₀ = d₃.symm := Dart.ext _ _ (Prod.ext (h.trans hs3.symm) (hs0.trans h30.symm))
        exact symm_dart_not_mem' hc₂ hd₃ (this ▸ hd₀)
    rcases hf1_cases with h13 | h14
    · -- `d₀=(v₂→v₀), d₃=(v₀→v₃), d₁=(v₃→v₁)` -> Config #1 under reflection `d'`!
      exact C5_full_config1_split c₁ d' c₂ hc₂ hdisj hsub
        hd₀ h02 hs0 hd₃ h30 hs3 hd₁ h13 hs1 hd₄ hs4 hf4 hd₂ hs2 hf2
    · -- `d₀=(v₂→v₀), d₃=(v₀→v₃), d₁=(v₄→v₁)` -> Config #2 under reflection `d'`!
      exact C5_full_config2_split c₁ d' c₂ hc₂ hdisj hsub
        hd₀ h02 hs0 hd₃ h30 hs3 hd₁ h14 hs1 hd₄ hs4 hf4 hd₂ hs2 hf2
  · -- `d₃ = (v₁ → v₃)`, so `d₁ ≠ (v₃ → v₁)` (no 2-cycle!) -> `d₁ = (v₄ → v₁)`!
    have h14 : d₁.fst = d.v₄ := by
      rcases hf1_cases with h | h
      · exfalso
        have : d₁ = d₃.symm := Dart.ext _ _ (Prod.ext (h.trans hs3.symm) (hs1.trans h31.symm))
        exact symm_dart_not_mem' hc₂ hd₃ (this ▸ hd₁)
      · exact h
    rcases hf0_cases with h02 | h03
    · -- `d₁=(v₄→v₁), d₃=(v₁→v₃), d₀=(v₂→v₀)` -> Config #2 directly!
      exact C5_full_config2_split c₁ d c₂ hc₂ hdisj hsub
        hd₁ h14 hs1 hd₃ h31 hs3 hd₀ h02 hs0 hd₂ hs2 hf2 hd₄ hs4 hf4
    · -- `d₁=(v₄→v₁), d₃=(v₁→v₃), d₀=(v₃→v₀)` -> Config #1 directly!
      exact C5_full_config1_split c₁ d c₂ hc₂ hdisj hsub
        hd₁ h14 hs1 hd₃ h31 hs3 hd₀ h03 hs0 hd₂ hs2 hf2 hd₄ hs4 hf4

/-- Helper: when AT MOST ONE vertex of `C₅` has its incoming `c₂`-dart starting outside `C₅`,
EITHER `∀ w, w ∈ c₂.support ↔ w ∈ c₁.support` (`K₅ = C₅ ∪ C₅`), OR `c₂` splits into a 4-edge
chord path `pIn : x₀ ⇝ x₁` inside `c₁.support` plus a single outside arc `pOut : x₁ ⇝ x₀` of
length `≥ 2` whose internal vertices all lie outside `c₁.support`! -/
private lemma C5_single_outside_arc_of_at_most_one_outside_pred {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {a₁ a₂ : V} (c₁ : G.Walk a₁ a₁) (d : C5Data c₁)
    (c₂ : G.Walk a₂ a₂) (hc₂ : c₂.IsCycle)
    (hsub : ∀ w ∈ c₁.support, w ∈ c₂.support)
    {d₀ d₁ d₂ d₃ d₄ : G.Dart}
    (hd₀ : d₀ ∈ c₂.darts) (hs0 : d₀.snd = d.v₀)
    (hd₁ : d₁ ∈ c₂.darts) (hs1 : d₁.snd = d.v₁)
    (hd₂ : d₂ ∈ c₂.darts) (hs2 : d₂.snd = d.v₂)
    (hd₃ : d₃ ∈ c₂.darts) (hs3 : d₃.snd = d.v₃)
    (hd₄ : d₄ ∈ c₂.darts) (hs4 : d₄.snd = d.v₄)
    (hf1 : d₁.fst ∈ c₁.support) (hf2 : d₂.fst ∈ c₁.support)
    (hf3 : d₃.fst ∈ c₁.support) (hf4 : d₄.fst ∈ c₁.support) :
    (∀ w : V, w ∈ c₂.support ↔ w ∈ c₁.support) ∨
    ∃ (x₀ x₁ : V) (pIn : G.Walk x₀ x₁) (pOut : G.Walk x₁ x₀),
      x₀ ∈ c₁.support ∧ x₁ ∈ c₁.support ∧ x₀ ≠ x₁ ∧
      pIn.IsPath ∧ pOut.IsPath ∧ 2 ≤ pOut.length ∧
      (∀ w : V, w ∈ pIn.support ↔ w ∈ c₁.support) ∧
      (∀ w ∈ pOut.support, w ∈ c₁.support → w = x₁ ∨ w = x₀) ∧
      Disjoint pIn.toSubgraph.edgeSet pOut.toSubgraph.edgeSet ∧
      c₂.toSubgraph.edgeSet = pIn.toSubgraph.edgeSet ∪ pOut.toSubgraph.edgeSet := by
  -- Rotate `c₂` to start at `v₀`!
  have hv0_c2 : d.v₀ ∈ c₂.support := hsub d.v₀ ((d.hsupp d.v₀).mpr (by tauto))
  let c₂' := c₂.rotate d.v₀ hv0_c2
  have hc₂' : c₂'.IsCycle := hc₂.rotate hv0_c2
  have hc₂'_edge : c₂'.toSubgraph.edgeSet = c₂.toSubgraph.edgeSet :=
    congrArg Subgraph.edgeSet (Walk.toSubgraph_rotate c₂ hv0_c2)
  have hc₂'_supp : ∀ w, w ∈ c₂'.support ↔ w ∈ c₂.support := fun w => Walk.mem_support_rotate_iff c₂ d.v₀ hv0_c2
  have hd_rot : ∀ {e : G.Dart}, e ∈ c₂.darts → e ∈ c₂'.darts := fun he => (c₂.rotate_darts d.v₀ hv0_c2).mem_iff.mpr he
  -- Open `c₂'` at its LAST dart (`d₀`) -> simple path `p_full : v₀ → d₀.fst`!
  cases hrev : c₂'.reverse with
  | nil =>
    have := congrArg Walk.reverse hrev; rw [Walk.reverse_reverse] at this
    exact absurd (this ▸ hc₂') Walk.not_isCycle_nil
  | @cons _ z _ h0z r =>
    have hiff := (Walk.cons_isCycle_iff r h0z).mp (hrev ▸ hc₂'.reverse)
    have hr_path : r.IsPath := hiff.1
    have h0z_not_r : s(d.v₀, z) ∉ r.edges := hiff.2
    let p_full : G.Walk d.v₀ z := r.reverse
    have hp_path : p_full.IsPath := hr_path.reverse
    have hc₂'_eq : c₂' = p_full.concat h0z.symm := by
      have := congrArg Walk.reverse hrev
      rw [Walk.reverse_reverse, Walk.reverse_cons, ← Walk.concat_eq_append] at this
      exact this
    -- Identify `z = d₀.fst`!
    have hd0_eq : d₀ = ⟨(z, d.v₀), h0z.symm⟩ := by
      have h := hd_rot hd₀
      rw [hc₂'_eq, Walk.darts_concat, List.concat_eq_append, List.mem_append, List.mem_singleton] at h
      exact h.resolve_left (fun hin => dart_snd_ne_start' hp_path hin hs0)
    have hz_eq : d₀.fst = z := congrArg (fun x : G.Dart => x.fst) hd0_eq
    -- KEY PROPERTY: EVERY dart `e ∈ p_full.darts` whose `snd ∈ c₁.support` has `fst ∈ c₁.support`!
    have hpred_in : ∀ e ∈ p_full.darts, e.snd ∈ c₁.support → e.fst ∈ c₁.support := by
      intro e he hsnd
      have he_c2 : e ∈ c₂'.darts := by
        rw [hc₂'_eq, Walk.darts_concat, List.concat_eq_append, List.mem_append]; exact Or.inl he
      have hne0 : e.snd ≠ d.v₀ := dart_snd_ne_start' hp_path he
      rcases (d.hsupp e.snd).mp hsnd with h | h | h | h | h
      · exact absurd h hne0
      · have hd1_p : d₁ ∈ p_full.darts := by
          have hd' := hd_rot hd₁
          rw [hc₂'_eq, Walk.darts_concat, List.concat_eq_append, List.mem_append, List.mem_singleton] at hd'
          exact hd'.resolve_right (fun heq => d.h01.symm (hs1.symm.trans (congrArg (fun x : G.Dart => x.snd) heq)))
        have := dart_eq_of_snd_eq' hp_path he hd1_p (h.trans hs1.symm)
        rwa [this]
      · have hd2_p : d₂ ∈ p_full.darts := by
          have hd' := hd_rot hd₂
          rw [hc₂'_eq, Walk.darts_concat, List.concat_eq_append, List.mem_append, List.mem_singleton] at hd'
          exact hd'.resolve_right (fun heq => d.h02.symm (hs2.symm.trans (congrArg (fun x : G.Dart => x.snd) heq)))
        have := dart_eq_of_snd_eq' hp_path he hd2_p (h.trans hs2.symm)
        rwa [this]
      · have hd3_p : d₃ ∈ p_full.darts := by
          have hd' := hd_rot hd₃
          rw [hc₂'_eq, Walk.darts_concat, List.concat_eq_append, List.mem_append, List.mem_singleton] at hd'
          exact hd'.resolve_right (fun heq => d.h03.symm (hs3.symm.trans (congrArg (fun x : G.Dart => x.snd) heq)))
        have := dart_eq_of_snd_eq' hp_path he hd3_p (h.trans hs3.symm)
        rwa [this]
      · have hd4_p : d₄ ∈ p_full.darts := by
          have hd' := hd_rot hd₄
          rw [hc₂'_eq, Walk.darts_concat, List.concat_eq_append, List.mem_append, List.mem_singleton] at hd'
          exact hd'.resolve_right (fun heq => d.h04.symm (hs4.symm.trans (congrArg (fun x : G.Dart => x.snd) heq)))
        have := dart_eq_of_snd_eq' hp_path he hd4_p (h.trans hs4.symm)
        rwa [this]
    -- Therefore, along `p_full`, once you leave `c₁.support` you NEVER return!
    -- Formally: if `p_full = pL ++ pR` and the endpoint of `pL` is in `c₁.support`, then ALL of `pL.support ⊆ c₁.support`!
    have hprefix_in : ∀ {s t : V} (q : G.Walk s t),
        (∀ e ∈ q.darts, e.snd ∈ c₁.support → e.fst ∈ c₁.support) →
        t ∈ c₁.support → ∀ w ∈ q.support, w ∈ c₁.support := by
      intro s t q hq ht
      induction q with
      | nil => intro w hw; simp only [Walk.support_nil, List.mem_singleton] at hw; exact hw ▸ ht
      | @cons x y b hxy q' ih =>
        have hy_in : y ∈ c₁.support := ih (fun e he => hq e (List.mem_cons_of_mem _ he)) ht y (Walk.start_mem_support q')
        have hx_in : x ∈ c₁.support := hq ⟨(x, y), hxy⟩ List.mem_cons_self hy_in
        intro w hw
        rw [Walk.support_cons, List.mem_cons] at hw
        rcases hw with rfl | hw'
        · exact hx_in
        · exact ih (fun e he => hq e (List.mem_cons_of_mem _ he)) ht w hw'
    by_cases hz_in : z ∈ c₁.support
    · -- `z ∈ c₁.support` -> ALL vertices of `p_full` (hence ALL of `c₂`) lie in `c₁.support` (`K₅`)!
      left
      intro w
      constructor
      · intro hw2
        have hw' : w ∈ c₂'.support := (hc₂'_supp w).mpr hw2
        rw [hc₂'_eq, Walk.support_concat, List.mem_append, List.mem_singleton] at hw'
        rcases hw' with hpf | rfl
        · exact hprefix_in p_full hpred_in hz_in w hpf
        · exact (d.hsupp d.v₀).mpr (Or.inl rfl)
      · exact hsub w
    · -- `z ∉ c₁.support`: take the LAST vertex `x₁` of `p_full` in `c₁.support`!
      right
      have hex_last : ∃ (x₁ : V) (pIn : G.Walk d.v₀ x₁) (pTail : G.Walk x₁ z),
          p_full = pIn.append pTail ∧ x₁ ∈ c₁.support ∧
          (∀ w ∈ pTail.support, w ∈ c₁.support → w = x₁) := by
        suffices ∀ {s t : V} (q : G.Walk s t),
            (∀ e ∈ q.darts, e.snd ∈ c₁.support → e.fst ∈ c₁.support) →
            s ∈ c₁.support → t ∉ c₁.support →
            ∃ (x₁ : V) (pIn : G.Walk s x₁) (pTail : G.Walk x₁ t),
              q = pIn.append pTail ∧ x₁ ∈ c₁.support ∧
              (∀ w ∈ pTail.support, w ∈ c₁.support → w = x₁) from
          this p_full hpred_in ((d.hsupp d.v₀).mpr (Or.inl rfl)) hz_in
        intro s t q hq hs ht
        induction q with
        | nil => exact absurd hs ht
        | @cons a b c hab q' ih =>
          have hq' : ∀ e ∈ q'.darts, e.snd ∈ c₁.support → e.fst ∈ c₁.support :=
            fun e he => hq e (List.mem_cons_of_mem _ he)
          by_cases hb : b ∈ c₁.support
          · obtain ⟨x₁, pIn, pTail, hq_eq, hx1, htail⟩ := ih hq' hb ht
            exact ⟨x₁, Walk.cons hab pIn, pTail, by rw [hq_eq]; rfl, hx1, htail⟩
          · refine ⟨a, Walk.nil, Walk.cons hab q', rfl, hs, fun w hw hwc => ?_⟩
            rw [Walk.support_cons, List.mem_cons] at hw
            rcases hw with rfl | hw'
            · rfl
            · exfalso
              obtain ⟨qL, qR, hsplit⟩ := split_walk_at_vertex q' hw'
              have hqL : ∀ e ∈ qL.darts, e.snd ∈ c₁.support → e.fst ∈ c₁.support :=
                fun e he => hq' e (by rw [hsplit, Walk.darts_append]; exact List.mem_append_left _ he)
              exact hb (hprefix_in qL hqL hwc b (Walk.start_mem_support qL))
      obtain ⟨x₁, pIn, pTail, hp_eq, hx1_in, htail_out⟩ := hex_last
      have hnd_pf := hp_path.support_nodup
      rw [hp_eq, Walk.support_append, List.nodup_append] at hnd_pf
      have hpIn_path : pIn.IsPath := by rw [Walk.isPath_def]; exact hnd_pf.1
      have hpTail_path : pTail.IsPath := by
        have hcons : pTail.support = x₁ :: pTail.support.tail := (Walk.cons_tail_support pTail).symm
        rw [Walk.isPath_def, hcons, List.nodup_cons]
        exact ⟨fun hx1_t => hnd_pf.2.2 x₁ (Walk.end_mem_support pIn) x₁ hx1_t rfl, hnd_pf.2.1⟩
      -- `∀ w, w ∈ pIn.support ↔ w ∈ c₁.support`!
      have hpIn_supp : ∀ w : V, w ∈ pIn.support ↔ w ∈ c₁.support := by
        intro w
        constructor
        · intro hw
          have hpIn_pred : ∀ e ∈ pIn.darts, e.snd ∈ c₁.support → e.fst ∈ c₁.support :=
            fun e he => hpred_in e (by rw [hp_eq, Walk.darts_append]; exact List.mem_append_left _ he)
          exact hprefix_in pIn hpIn_pred hx1_in w hw
        · intro hw
          have hw_c2' : w ∈ c₂'.support := (hc₂'_supp w).mpr (hsub w hw)
          rw [hc₂'_eq, Walk.support_concat, List.mem_append, List.mem_singleton] at hw_c2'
          rcases hw_c2' with hpf | rfl
          · rw [hp_eq, Walk.support_append, List.mem_append] at hpf
            rcases hpf with hin | htl
            · exact hin
            · have heq := htail_out w (List.mem_of_mem_tail htl) hw
              exact heq ▸ Walk.end_mem_support pIn
          · exact Walk.start_mem_support pIn
      -- `d.v₀ ≠ x₁` because `d.v₁ ∈ pIn.support` and `pIn` is a path!
      have hx01_ne : d.v₀ ≠ x₁ := by
        intro heq
        subst heq
        have hv1_in : d.v₁ ∈ pIn.support := (hpIn_supp d.v₁).mpr ((d.hsupp d.v₁).mpr (by tauto))
        have hnil : pIn = Walk.nil := by
          cases hpi : pIn with
          | nil => rfl
          | cons hab rest =>
            exfalso
            have hnd := (hpi ▸ hpIn_path).support_nodup
            rw [Walk.support_cons, List.nodup_cons] at hnd
            exact hnd.1 (Walk.end_mem_support rest)
        rw [hnil, Walk.support_nil, List.mem_singleton] at hv1_in
        exact d.h01 hv1_in.symm
      -- Build `pOut : x₁ ⇝ d.v₀ := pTail.concat h0z.symm`!
      let pOut : G.Walk x₁ d.v₀ := pTail.concat h0z.symm
      have hpOut_path : pOut.IsPath := by
        rw [Walk.isPath_def, Walk.support_concat, List.nodup_append]
        refine ⟨hpTail_path.support_nodup, List.nodup_singleton _, fun a ha b hb hab => ?_⟩
        rw [List.mem_singleton] at hb; subst hb; subst hab
        exact hx01_ne (htail_out d.v₀ ha ((d.hsupp d.v₀).mpr (Or.inl rfl)))
      have hpOut_len : 2 ≤ pOut.length := by
        have hne_x1z : x₁ ≠ z := fun h => hz_in (h ▸ hx1_in)
        have hpos : 1 ≤ pTail.length := by
          cases hpt : pTail with
          | nil => exact absurd rfl hne_x1z
          | cons _ _ => simp [Walk.length_cons]
        have hlen_c : pOut.length = pTail.length + 1 := Walk.length_concat pTail h0z.symm
        omega
      have hpOut_int : ∀ w ∈ pOut.support, w ∈ c₁.support → w = x₁ ∨ w = d.v₀ := by
        intro w hw hwc
        rw [Walk.support_concat, List.mem_append, List.mem_singleton] at hw
        rcases hw with ht | rfl
        · exact Or.inl (htail_out w ht hwc)
        · exact Or.inr rfl
      have hdisj_io : Disjoint pIn.toSubgraph.edgeSet pOut.toSubgraph.edgeSet := by
        rw [Set.disjoint_left]
        intro e he1 he2
        rw [Walk.mem_edges_toSubgraph] at he1 he2
        rw [Walk.edges_concat, List.concat_eq_append, List.mem_append, List.mem_singleton] at he2
        rcases he2 with ht | rfl
        · have hnd_e := hp_path.edges_nodup
          rw [hp_eq, Walk.edges_append, List.nodup_append] at hnd_e
          exact hnd_e.2.2 e he1 e ht rfl
        · have hmem_r : s(d.v₀, z) ∈ r.edges := by
            have hmem_pf : s(z, d.v₀) ∈ p_full.edges := by
              rw [hp_eq, Walk.edges_append]; exact List.mem_append_left _ he1
            rw [Sym2.eq_swap] at hmem_pf
            simpa [p_full, Walk.edges_reverse] using hmem_pf
          exact h0z_not_r hmem_r
      have hc2_union : c₂.toSubgraph.edgeSet = pIn.toSubgraph.edgeSet ∪ pOut.toSubgraph.edgeSet := by
        rw [← hc₂'_edge, hc₂'_eq, hp_eq]
        ext e
        simp only [pOut, Walk.mem_edges_toSubgraph, Walk.edges_concat, Walk.edges_append,
          List.concat_eq_append, List.mem_append, List.mem_singleton, Set.mem_union]
        tauto
      exact ⟨d.v₀, x₁, pIn, pOut, (d.hsupp d.v₀).mpr (Or.inl rfl), hx1_in, hx01_ne,
        hpIn_path, hpOut_path, hpOut_len, hpIn_supp, hpOut_int, hdisj_io, hc2_union⟩

/-- **Theorem 2 (`C5_kill_cycle_or_single_outside_arc` — ALL `Δ`!):**
For ANY 5-cycle `c₁` and ANY edge-disjoint simple cycle `c₂` with `c₁.support ⊆ c₂.support`:
EITHER `c₁ ∪ c₂` splits into TWO edge-disjoint simple paths,
OR `∀ w, w ∈ c₂.support ↔ w ∈ c₁.support` (`K₅ = C₅ ∪ C₅`),
OR `c₂` decomposes into a 4-edge chord path `pIn : x₀ ⇝ x₁` spanning `c₁.support` inside `c₁.support`
plus a single outside arc `pOut : x₁ ⇝ x₀` of length `≥ 2` internally disjoint from `c₁.support`! -/
theorem C5_kill_cycle_or_single_outside_arc {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {a₁ a₂ : V} (c₁ : G.Walk a₁ a₁) (hc₁ : c₁.IsCycle) (hlen : c₁.length = 5)
    (c₂ : G.Walk a₂ a₂) (hc₂ : c₂.IsCycle)
    (hdisj : Disjoint c₁.toSubgraph.edgeSet c₂.toSubgraph.edgeSet)
    (hsub : ∀ w ∈ c₁.support, w ∈ c₂.support) :
    (∃ (P₁ P₂ : PathPiece G),
      Disjoint P₁.walk.toSubgraph.edgeSet P₂.walk.toSubgraph.edgeSet ∧
      P₁.walk.toSubgraph.edgeSet ∪ P₂.walk.toSubgraph.edgeSet =
        c₁.toSubgraph.edgeSet ∪ c₂.toSubgraph.edgeSet) ∨
    (∀ w : V, w ∈ c₂.support ↔ w ∈ c₁.support) ∨
    ∃ (x₀ x₁ : V) (pIn : G.Walk x₀ x₁) (pOut : G.Walk x₁ x₀),
      x₀ ∈ c₁.support ∧ x₁ ∈ c₁.support ∧ x₀ ≠ x₁ ∧
      pIn.IsPath ∧ pOut.IsPath ∧ 2 ≤ pOut.length ∧
      (∀ w : V, w ∈ pIn.support ↔ w ∈ c₁.support) ∧
      (∀ w ∈ pOut.support, w ∈ c₁.support → w = x₁ ∨ w = x₀) ∧
      Disjoint pIn.toSubgraph.edgeSet pOut.toSubgraph.edgeSet ∧
      c₂.toSubgraph.edgeSet = pIn.toSubgraph.edgeSet ∪ pOut.toSubgraph.edgeSet := by
  obtain ⟨d⟩ := exists_c5Data hc₁ hlen
  obtain ⟨d₀, hd₀, hs0⟩ := exists_incoming_dart' hc₂ (hsub d.v₀ ((d.hsupp d.v₀).mpr (by tauto)))
  obtain ⟨d₁, hd₁, hs1⟩ := exists_incoming_dart' hc₂ (hsub d.v₁ ((d.hsupp d.v₁).mpr (by tauto)))
  obtain ⟨d₂, hd₂, hs2⟩ := exists_incoming_dart' hc₂ (hsub d.v₂ ((d.hsupp d.v₂).mpr (by tauto)))
  obtain ⟨d₃, hd₃, hs3⟩ := exists_incoming_dart' hc₂ (hsub d.v₃ ((d.hsupp d.v₃).mpr (by tauto)))
  obtain ⟨d₄, hd₄, hs4⟩ := exists_incoming_dart' hc₂ (hsub d.v₄ ((d.hsupp d.v₄).mpr (by tauto)))
  -- Edges of `C₅` for `C1CycleAnnihilate.two_cycles_same_orient_split`!
  have he01 : s(d.v₀, d.v₁) ∈ c₁.edges := (Walk.mem_edges_toSubgraph c₁).mp (by rw [d.hedges]; simp)
  have he12 : s(d.v₁, d.v₂) ∈ c₁.edges := (Walk.mem_edges_toSubgraph c₁).mp (by rw [d.hedges]; simp)
  have he23 : s(d.v₂, d.v₃) ∈ c₁.edges := (Walk.mem_edges_toSubgraph c₁).mp (by rw [d.hedges]; simp)
  have he34 : s(d.v₃, d.v₄) ∈ c₁.edges := (Walk.mem_edges_toSubgraph c₁).mp (by rw [d.hedges]; simp)
  have he40 : s(d.v₄, d.v₀) ∈ c₁.edges := (Walk.mem_edges_toSubgraph c₁).mp (by rw [d.hedges]; simp)
  -- First kill ALL 21 cases where two adjacent `C₅` vertices have outside predecessors (`two_cycles_same_orient_split`)!
  by_cases h01 : d₀.fst ∉ c₁.support ∧ d₁.fst ∉ c₁.support
  · exact Or.inl (two_cycles_same_orient_split c₁ hc₁ c₂ hc₂ hdisj hsub he01 hd₀ hs0 h01.1 hd₁ hs1 h01.2)
  by_cases h12 : d₁.fst ∉ c₁.support ∧ d₂.fst ∉ c₁.support
  · exact Or.inl (two_cycles_same_orient_split c₁ hc₁ c₂ hc₂ hdisj hsub he12 hd₁ hs1 h12.1 hd₂ hs2 h12.2)
  by_cases h23 : d₂.fst ∉ c₁.support ∧ d₃.fst ∉ c₁.support
  · exact Or.inl (two_cycles_same_orient_split c₁ hc₁ c₂ hc₂ hdisj hsub he23 hd₂ hs2 h23.1 hd₃ hs3 h23.2)
  by_cases h34 : d₃.fst ∉ c₁.support ∧ d₄.fst ∉ c₁.support
  · exact Or.inl (two_cycles_same_orient_split c₁ hc₁ c₂ hc₂ hdisj hsub he34 hd₃ hs3 h34.1 hd₄ hs4 h34.2)
  by_cases h40 : d₄.fst ∉ c₁.support ∧ d₀.fst ∉ c₁.support
  · exact Or.inl (two_cycles_same_orient_split c₁ hc₁ c₂ hc₂ hdisj hsub he40 hd₄ hs4 h40.1 hd₀ hs0 h40.2)
  -- Now NO two adjacent vertices of `C₅` have outside predecessors: only 6 (≤ 1) + 5 (non-adjacent pair) cases survive!
  by_cases h0 : d₀.fst ∈ c₁.support <;>
  by_cases h1 : d₁.fst ∈ c₁.support <;>
  by_cases h2 : d₂.fst ∈ c₁.support <;>
  by_cases h3 : d₃.fst ∈ c₁.support <;>
  by_cases h4 : d₄.fst ∈ c₁.support
  all_goals first
    | (exfalso; exact h01 ⟨h0, h1⟩)
    | (exfalso; exact h12 ⟨h1, h2⟩)
    | (exfalso; exact h23 ⟨h2, h3⟩)
    | (exfalso; exact h34 ⟨h3, h4⟩)
    | (exfalso; exact h40 ⟨h4, h0⟩)
    | exact Or.inr (C5_single_outside_arc_of_at_most_one_outside_pred c₁ d c₂ hc₂ hsub
        hd₀ hs0 hd₁ hs1 hd₂ hs2 hd₃ hs3 hd₄ hs4 h1 h2 h3 h4)
    | exact Or.inr (C5_single_outside_arc_of_at_most_one_outside_pred c₁ d.shift.shift.shift.shift c₂ hc₂ hsub
        hd₄ hs4 hd₀ hs0 hd₁ hs1 hd₂ hs2 hd₃ hs3 h0 h1 h2 h3)
    | exact Or.inr (C5_single_outside_arc_of_at_most_one_outside_pred c₁ d.shift.shift.shift c₂ hc₂ hsub
        hd₃ hs3 hd₄ hs4 hd₀ hs0 hd₁ hs1 hd₂ hs2 h4 h0 h1 h2)
    | exact Or.inr (C5_single_outside_arc_of_at_most_one_outside_pred c₁ d.shift.shift c₂ hc₂ hsub
        hd₂ hs2 hd₃ hs3 hd₄ hs4 hd₀ hs0 hd₁ hs1 h3 h4 h0 h1)
    | exact Or.inr (C5_single_outside_arc_of_at_most_one_outside_pred c₁ d.shift c₂ hc₂ hsub
        hd₁ hs1 hd₂ hs2 hd₃ hs3 hd₄ hs4 hd₀ hs0 h2 h3 h4 h0)
    | exact Or.inl (C5_full_two_nonadj_split c₁ d c₂ hc₂ hdisj hsub
        hd₀ hs0 h0 hd₁ hs1 h1 hd₂ hs2 h2 hd₃ hs3 h3 hd₄ hs4 h4)
    | exact Or.inl (C5_full_two_nonadj_split c₁ d.shift c₂ hc₂ hdisj hsub
        hd₁ hs1 h1 hd₂ hs2 h2 hd₃ hs3 h3 hd₄ hs4 h4 hd₀ hs0 h0)
    | exact Or.inl (C5_full_two_nonadj_split c₁ d.shift.shift c₂ hc₂ hdisj hsub
        hd₂ hs2 h2 hd₃ hs3 h3 hd₄ hs4 h4 hd₀ hs0 h0 hd₁ hs1 h1)
    | exact Or.inl (C5_full_two_nonadj_split c₁ d.shift.shift.shift c₂ hc₂ hdisj hsub
        hd₃ hs3 h3 hd₄ hs4 h4 hd₀ hs0 h0 hd₁ hs1 h1 hd₂ hs2 h2)
    | exact Or.inl (C5_full_two_nonadj_split c₁ d.shift.shift.shift.shift c₂ hc₂ hdisj hsub
        hd₄ hs4 h4 hd₀ hs0 h0 hd₁ hs1 h1 hd₂ hs2 h2 hd₃ hs3 h3)

/- ## 4. `Δ ≤ 4` 2-Connected `C₅` Structural Locks (Theorems 3 & 4) -/

/-- Helper: in `IsMinCycleDecomp G B D`, no two distinct cycles `C₁, C₂` can split into 2 paths! -/
theorem minimal_no_cycle_pair_split {V : Type*} {G : SimpleGraph V} {B : ℕ}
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

/-- Helper: any walk starting in a predicate `P` and ending outside `P` crosses an edge from `P` to `¬P`. -/
private lemma exists_exit_edge_of_walk {V : Type*} {G : SimpleGraph V} (P : V → Prop)
    {x y : V} (q : G.Walk x y) (hx : P x) (hy : ¬P y) :
    ∃ s z : V, P s ∧ ¬P z ∧ G.Adj s z := by
  induction q with
  | nil => exact absurd hx hy
  | @cons a b c hab q' ih =>
    by_cases hb : P b
    · exact ih hb hy
    · exact ⟨a, b, hx, hb, hab⟩

/-- Helper: any path `q : u ⇝ v` of length `≥ 2` whose internal vertices all lie outside `S`
has FIRST dart `(u, b)` and LAST dart `(a, v)` (`a, b ∉ S`), and EVERY edge `s(s, z) ∈ q.edges`
with `s ∈ S` is either `(s = u ∧ z = b)` or `(s = v ∧ z = a)`! -/
private lemma path_outside_arc_boundary {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {S : Finset V} {u v : V} (q : G.Walk u v) (hq : q.IsPath) (hlen : 2 ≤ q.length)
    (hu : u ∈ S) (hv : v ∈ S) (huv : u ≠ v)
    (hint : ∀ w ∈ q.support, w ∈ S → w = u ∨ w = v) :
    ∃ (b a : V), b ∉ S ∧ a ∉ S ∧ G.Adj u b ∧ G.Adj v a ∧
      b ∈ q.support ∧ a ∈ q.support ∧
      (∀ s ∈ S, ∀ z : V, s(s, z) ∈ q.toSubgraph.edgeSet →
        (s = u ∧ z = b) ∨ (s = v ∧ z = a)) := by
  obtain ⟨b, hub, rest, hq1⟩ := walk_cons_of_ne q huv
  have hrest_pos : 1 ≤ rest.length := by
    rw [hq1, Walk.length_cons] at hlen; omega
  have hnd := (hq1 ▸ hq).support_nodup
  rw [Walk.support_cons, List.nodup_cons] at hnd
  have hrest_path : rest.IsPath := by rw [Walk.isPath_def]; exact hnd.2
  have hb_ne_u : b ≠ u := G.ne_of_adj hub.symm
  have hb_ne_v : b ≠ v := by
    intro heq; subst heq
    cases hr : rest with
    | nil => simp [hr] at hrest_pos
    | cons hbc rest' =>
      have hnd' := (hr ▸ hrest_path).support_nodup
      rw [Walk.support_cons, List.nodup_cons] at hnd'
      exact hnd'.1 (Walk.end_mem_support rest')
  have hb_supp : b ∈ q.support := by
    rw [hq1, Walk.support_cons]; exact List.mem_cons_of_mem _ (Walk.start_mem_support rest)
  have hb_not : b ∉ S := fun hbS => (hint b hb_supp hbS).elim hb_ne_u hb_ne_v
  -- Also peel the LAST step from `q.reverse`!
  obtain ⟨a, hva, rest_rev, hqr⟩ := walk_cons_of_ne q.reverse huv.symm
  have hq_concat : q = rest_rev.reverse.concat hva.symm := by
    have := congrArg Walk.reverse hqr
    rw [Walk.reverse_reverse, Walk.reverse_cons, ← Walk.concat_eq_append] at this
    exact this
  have hrr_pos : 1 ≤ rest_rev.reverse.length := by
    have hlen_c := Walk.length_concat rest_rev.reverse hva.symm
    rw [← hq_concat] at hlen_c; omega
  have ha_ne_v : a ≠ v := G.ne_of_adj hva.symm
  have ha_ne_u : a ≠ u := by
    intro heq; subst heq
    have hnd_r := (hqr ▸ hq.reverse).support_nodup
    rw [Walk.support_cons, List.nodup_cons] at hnd_r
    have hrr_path : rest_rev.IsPath := by rw [Walk.isPath_def]; exact hnd_r.2
    cases hrr : rest_rev with
    | nil =>
      have : rest_rev.reverse.length = 0 := by rw [hrr]; rfl
      omega
    | cons _ _ =>
      have hnd2 := (hrr ▸ hrr_path).support_nodup
      rw [Walk.support_cons, List.nodup_cons] at hnd2
      exact hnd2.1 (Walk.end_mem_support _)
  have ha_supp : a ∈ q.support := by
    rw [hq_concat, Walk.support_concat]; exact List.mem_append_left _ (Walk.end_mem_support _)
  have ha_not : a ∉ S := fun haS => (hint a ha_supp haS).elim ha_ne_u ha_ne_v
  refine ⟨b, a, hb_not, ha_not, hub, hva, hb_supp, ha_supp, ?_⟩
  intro s hs z he
  rw [Walk.mem_edges_toSubgraph] at he
  rw [Walk.edges, List.mem_map] at he
  obtain ⟨e, he_darts, he_eq⟩ := he
  have hs_or : s = e.fst ∧ z = e.snd ∨ s = e.snd ∧ z = e.fst := (Sym2.eq_iff).mp he_eq.symm
  rcases hs_or with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have he_fst_ne_v : e.fst ≠ v := dart_fst_ne_end' hq he_darts
    have he_fst_eq_u : e.fst = u :=
      (hint e.fst (Walk.fst_mem_support_of_mem_edges q (dart_edge_mem_edges' he_darts)) hs).resolve_right he_fst_ne_v
    have he_is_first : e = ⟨(u, b), hub⟩ := by
      have h1 : (⟨(u, b), hub⟩ : G.Dart) ∈ q.darts := by rw [hq1, Walk.darts_cons]; exact List.mem_cons_self
      exact dart_eq_of_fst_eq' hq he_darts h1 he_fst_eq_u
    exact Or.inl ⟨he_fst_eq_u, congrArg (fun x : G.Dart => x.snd) he_is_first⟩
  · have he_snd_ne_u : e.snd ≠ u := dart_snd_ne_start' hq he_darts
    have he_snd_eq_v : e.snd = v :=
      (hint e.snd (Walk.snd_mem_support_of_mem_edges q (dart_edge_mem_edges' he_darts)) hs).resolve_left he_snd_ne_u
    have he_is_last : e = ⟨(a, v), hva.symm⟩ := by
      have h1 : (⟨(a, v), hva.symm⟩ : G.Dart) ∈ q.darts := by
        rw [hq_concat, Walk.darts_concat, List.concat_eq_append, List.mem_append, List.mem_singleton]
        exact Or.inr rfl
      exact dart_eq_of_snd_eq' hq he_darts h1 he_snd_eq_v
    exact Or.inr ⟨he_snd_eq_v, congrArg (fun x : G.Dart => x.fst) he_is_last⟩

/-- **Theorem 3 (`C5_cycle_touch_sealed_block_of_two_connected_delta4`):**
In ANY 2-connected `Δ ≤ 4` graph (`6 ≤ |V|`) with `IsMinCycleDecomp G B D` (`3 ≤ B`),
NO other cycle `C₂ ∈ D` can touch a 5-cycle `C₁ ∈ D` EXCEPT via an exact 2-edge-cut sealed
`K₅ - e` block `S = C₁.walk.support.toFinset` attached at TWO DISTINCT outside vertices `a ≠ b`
(`a ∉ S, b ∉ S`, `hsealed`, `pIn`, `hcov_in`)! -/
theorem C5_cycle_touch_sealed_block_of_two_connected_delta4
    {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (h2c : IsTwoConnected G) (hcard : 6 ≤ Fintype.card V)
    (hdeg4 : ∀ v : V, G.degree v ≤ 4)
    {B : ℕ} (hB3 : 3 ≤ B)
    {D : List (Piece G)} (hmin : IsMinCycleDecomp G B D)
    {i j : Fin D.length} (hij : i ≠ j) {C₁ C₂ : CyclePiece G}
    (hi : D[i.val] = Piece.cycle C₁) (hj : D[j.val] = Piece.cycle C₂)
    (hlen : C₁.walk.length = 5)
    (htouch : ¬C₁.walk.support.Disjoint C₂.walk.support) :
    let S : Finset V := C₁.walk.support.toFinset
    ∃ (a b x₀ x₁ : V) (pIn : G.Walk x₀ x₁),
      x₀ ∈ S ∧ x₁ ∈ S ∧ x₀ ≠ x₁ ∧
      a ∉ S ∧ b ∉ S ∧ a ≠ b ∧
      G.Adj x₀ a ∧ G.Adj x₁ b ∧
      (∀ s ∈ S, ∀ z ∉ S, G.Adj s z → (s = x₀ ∧ z = a) ∨ (s = x₁ ∧ z = b)) ∧
      pIn.IsPath ∧ (∀ z ∈ pIn.support, z ∈ S) ∧
      Disjoint pIn.toSubgraph.edgeSet C₁.walk.toSubgraph.edgeSet ∧
      (∀ u ∈ S, ∀ v ∈ S, G.Adj u v →
        s(u, v) ∈ pIn.toSubgraph.edgeSet ∨ s(u, v) ∈ C₁.walk.toSubgraph.edgeSet) := by
  intro S
  have hdisj : Disjoint C₁.walk.toSubgraph.edgeSet C₂.walk.toSubgraph.edgeSet := by
    have := piecePairwiseDisj_getElem_disjoint hmin.decomp.1 hij
    rwa [hi, hj] at this
  have hns := minimal_no_cycle_pair_split hmin hij hi hj
  -- Step 1: `C₁.support ⊆ C₂.support` by Theorem 1!
  have hsub : ∀ w ∈ C₁.walk.support, w ∈ C₂.walk.support := by
    by_contra hnot
    exact hns (C5_kill_cycle_of_not_subset C₁.walk C₁.isCycle hlen C₂.walk C₂.isCycle hdisj htouch hnot)
  -- Step 2: Apply Theorem 2; eliminate 2-path split and `K₅` (`no_spanning_cycle_cycle_pair_delta4`)!
  rcases C5_kill_cycle_or_single_outside_arc C₁.walk C₁.isCycle hlen C₂.walk C₂.isCycle hdisj hsub with
    hsplit | hspan | ⟨x₀, x₁, pIn, pOut, hx₀, hx₁, hx₀₁, hpIn_path, hpOut_path, hpOut_len,
      hpIn_supp, hpOut_int, hdisj_io, hc2_union⟩
  · exact absurd hsplit hns
  · exact absurd (no_spanning_cycle_cycle_pair_delta4 h2c.2.1 hdeg4 hB3 hmin hij hi hj (fun w => (hspan w).symm)) id
  -- Step 3: Extract outside boundary neighbors `b` (of `x₁`) and `a` (of `x₀`) along `pOut`!
  have hx0_S : x₀ ∈ S := List.mem_toFinset.mpr hx₀
  have hx1_S : x₁ ∈ S := List.mem_toFinset.mpr hx₁
  obtain ⟨b, a, hb_not, ha_not, h1b, h0a, hb_supp, ha_supp, hpOut_bnd⟩ :=
    path_outside_arc_boundary pOut hpOut_path hpOut_len hx1_S hx0_S hx₀₁.symm
      (fun w hw hwS => hpOut_int w hw (List.mem_toFinset.mp hwS))
  -- Step 4: Sealedness (`hsealed`) and internal coverage (`hcov_in`) from `cycle_on_cycle_deg_four_unique`!
  have hdeg_cov : ∀ s ∈ S, ∀ z : V, G.Adj s z →
      s(s, z) ∈ C₁.walk.toSubgraph.edgeSet ∨ s(s, z) ∈ pIn.toSubgraph.edgeSet ∨ s(s, z) ∈ pOut.toSubgraph.edgeSet := by
    intro s hs z hsz
    have hs1 : s ∈ C₁.walk.support := List.mem_toFinset.mp hs
    rcases (cycle_on_cycle_deg_four_unique hdeg4 hmin hij hi hj hs1 (hsub s hs1)).2.2 z hsz with h1 | h2
    · exact Or.inl h1
    · rw [hc2_union, Set.mem_union] at h2
      exact h2.elim (Or.inr ∘ Or.inl) (Or.inr ∘ Or.inr)
  have hsealed : ∀ s ∈ S, ∀ z ∉ S, G.Adj s z → (s = x₀ ∧ z = a) ∨ (s = x₁ ∧ z = b) := by
    intro s hs z hz hsz
    rcases hdeg_cov s hs z hsz with h1 | h2 | h3
    · exfalso
      exact hz (List.mem_toFinset.mpr (Walk.snd_mem_support_of_mem_edges C₁.walk ((Walk.mem_edges_toSubgraph C₁.walk).mp h1)))
    · exfalso
      exact hz (List.mem_toFinset.mpr ((hpIn_supp z).mp (Walk.snd_mem_support_of_mem_edges pIn ((Walk.mem_edges_toSubgraph pIn).mp h2))))
    · exact (hpOut_bnd s hs z h3).symm
  have hcov_in : ∀ u ∈ S, ∀ v ∈ S, G.Adj u v →
      s(u, v) ∈ pIn.toSubgraph.edgeSet ∨ s(u, v) ∈ C₁.walk.toSubgraph.edgeSet := by
    intro u hu v hv huv
    rcases hdeg_cov u hu v huv with h1 | h2 | h3
    · exact Or.inr h1
    · exact Or.inl h2
    · exfalso
      rcases hpOut_bnd u hu v h3 with ⟨_, rfl⟩ | ⟨_, rfl⟩
      · exact hb_not hv
      · exact ha_not hv
  -- Step 5: `a ≠ b` (eliminates 1-subdivided `K₅` via spare-slot at `n = 6` and 2-connectivity at `n ≥ 7`!)
  have hcard_S : S.card = 5 := by
    have hsub_eq : S = C₁.walk.support.tail.toFinset := by
      ext w
      simp only [S, List.mem_toFinset]
      exact ⟨fun hw => by
        cases hcw : C₁.walk with
        | nil => exact absurd (hcw ▸ C₁.isCycle) Walk.not_isCycle_nil
        | cons hab' rest =>
          rw [hcw, Walk.support_cons, List.mem_cons] at hw
          rw [Walk.support_cons, List.tail_cons]
          rcases hw with rfl | ht
          · exact Walk.end_mem_support rest
          · exact ht,
        fun ht => List.mem_of_mem_tail ht⟩
    rw [hsub_eq, List.toFinset_card_of_nodup C₁.isCycle.support_nodup, List.length_tail,
      Walk.length_support, hlen]
  have hab : a ≠ b := by
    intro heq
    subst heq
    have hcard_ins : (insert a S).card = 6 := by
      rw [Finset.card_insert_of_notMem ha_not, hcard_S]
    by_cases hn6 : Fintype.card V = 6
    · -- `|V| = 6`: `V = insert a S`, so `G.edgeSet = C₁ ∪ C₂`, forcing `D.length = 2 < 3 ≤ B`!
      have huniv : insert a S = Finset.univ :=
        Finset.eq_univ_of_card _ (by rw [hcard_ins, hn6])
      have hall_edges : ∀ e ∈ G.edgeSet, e ∈ C₁.walk.toSubgraph.edgeSet ∨ e ∈ C₂.walk.toSubgraph.edgeSet := by
        intro e he
        induction e using Sym2.ind with
        | _ u v =>
          have huv : G.Adj u v := he
          have hu_mem : u ∈ insert a S := huniv.symm ▸ Finset.mem_univ u
          have hv_mem : v ∈ insert a S := huniv.symm ▸ Finset.mem_univ v
          rw [Finset.mem_insert] at hu_mem hv_mem
          rcases hu_mem with rfl | huS
          · rcases hv_mem with rfl | hvS
            · exact absurd huv (G.loopless.irrefl _)
            · rcases (cycle_on_cycle_deg_four_unique hdeg4 hmin hij hi hj
                (List.mem_toFinset.mp hvS) (hsub v (List.mem_toFinset.mp hvS))).2.2 u huv.symm with h1 | h2
              · exact Or.inl (by rwa [Sym2.eq_swap])
              · exact Or.inr (by rwa [Sym2.eq_swap])
          · exact (cycle_on_cycle_deg_four_unique hdeg4 hmin hij hi hj
              (List.mem_toFinset.mp huS) (hsub u (List.mem_toFinset.mp huS))).2.2 v huv
      -- Therefore NO third piece `D[m]` (`m ≠ i, m ≠ j`) can exist!
      have hno_m : ∀ m : Fin D.length, m = i ∨ m = j := by
        intro m
        by_contra hnot
        push Not at hnot
        have hex_e : ∃ e : Sym2 V, e ∈ D[m.val].toSubgraph.edgeSet := by
          cases hm : D[m.val] with
          | path P =>
            obtain ⟨y, hab', rest', hw⟩ := walk_cons_of_ne P.walk P.ne_ends
            exact ⟨s(P.fst, y), by rw [Piece.toSubgraph, Walk.mem_edges_toSubgraph, hw, Walk.edges_cons]; exact List.mem_cons_self⟩
          | cycle C =>
            cases hw : C.walk with
            | nil => exact absurd (hw ▸ C.isCycle) Walk.not_isCycle_nil
            | cons hab' _ => exact ⟨s(_, _), by rw [Piece.toSubgraph, Walk.mem_edges_toSubgraph, hw, Walk.edges_cons]; exact List.mem_cons_self⟩
        obtain ⟨e, he_m⟩ := hex_e
        have heG : e ∈ G.edgeSet := by
          rw [← hmin.decomp.2]
          exact Set.mem_iUnion₂.mpr ⟨D[m.val], List.getElem_mem m.isLt, he_m⟩
        rcases hall_edges e heG with h1 | h2
        · have hdm := piecePairwiseDisj_getElem_disjoint hmin.decomp.1 hnot.1
          rw [hi] at hdm
          exact Set.disjoint_left.mp hdm he_m h1
        · have hdm := piecePairwiseDisj_getElem_disjoint hmin.decomp.1 hnot.2
          rw [hj] at hdm
          exact Set.disjoint_left.mp hdm he_m h2
      have hlen_le2 : D.length ≤ 2 := by
        have hsub_fin : (Finset.univ : Finset (Fin D.length)) ⊆ {i, j} := by
          intro m _; simp only [Finset.mem_insert, Finset.mem_singleton]; exact hno_m m
        have hc := Finset.card_le_card hsub_fin
        rw [Finset.card_univ, Fintype.card_fin] at hc
        exact hc.trans Finset.card_le_two
      have hpos : 0 < cycleCount D := (cycleCount_pos_iff D).mpr ⟨i, C₁, hi⟩
      have hlenB : D.length = B := minimal_no_spare_slot hmin hpos
      omega
    · -- `7 ≤ |V|`: there exists `w ∉ insert a S`, so `a` is a cut vertex of `G`, contradicting `IsTwoConnected G`!
      have hlt : (insert a S).card < (Finset.univ : Finset V).card := by
        rw [hcard_ins, Finset.card_univ]; omega
      obtain ⟨w, _, hw_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
      rw [Finset.mem_insert, not_or] at hw_not
      have hx0_ne_a : x₀ ≠ a := fun h => ha_not (h ▸ hx0_S)
      have hconn_del := h2c.2.2 a
      obtain ⟨q⟩ := hconn_del ⟨x₀, hx0_ne_a⟩ ⟨w, hw_not.1⟩
      obtain ⟨⟨s, hs_ne⟩, ⟨z, hz_ne⟩, hsS, hzS, hsz⟩ :=
        exists_exit_edge_of_walk (fun u : ({a}ᶜ : Set V) => u.val ∈ S) q hx0_S hw_not.2
      have hszG : G.Adj s z := hsz
      rcases hsealed s hsS z hzS hszG with ⟨_, rfl⟩ | ⟨_, rfl⟩
      · exact hz_ne rfl
      · exact hz_ne rfl
  -- Step 6: Package!
  have hdisj_in : Disjoint pIn.toSubgraph.edgeSet C₁.walk.toSubgraph.edgeSet := by
    rw [Set.disjoint_left]
    intro e he1 he2
    have he_c2 : e ∈ C₂.walk.toSubgraph.edgeSet := by rw [hc2_union]; exact Or.inl he1
    exact Set.disjoint_left.mp hdisj he2 he_c2
  exact ⟨a, b, x₀, x₁, pIn, hx0_S, hx1_S, hx₀₁, ha_not, hb_not, hab, h0a, h1b, hsealed,
    hpIn_path, fun z hz => List.mem_toFinset.mpr ((hpIn_supp z).mp hz), hdisj_in, hcov_in⟩

/-- Direct bridge to `C3Delta4Close.IsSealedCycleBlock`: whenever `¬G.Adj a b`, the sealed `K₅ - e`
block produced by `C5_cycle_touch_sealed_block_of_two_connected_delta4` immediately instantiates
`IsSealedCycleBlock G S a b x₀ x₁` (unlocking `C3Delta4Close.hasCleanPair_ck_block_lift` and
`C3Delta4Close.erdos_583_ck_block_lift` in 1 line)! -/
def isSealedCycleBlock_of_C5_touch
    {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {C₁ : CyclePiece G} (hlen : C₁.walk.length = 5)
    {a b x₀ x₁ : V} {pIn : G.Walk x₀ x₁}
    (hx₀ : x₀ ∈ C₁.walk.support.toFinset) (hx₁ : x₁ ∈ C₁.walk.support.toFinset) (hx₀₁ : x₀ ≠ x₁)
    (ha_not : a ∉ C₁.walk.support.toFinset) (hb_not : b ∉ C₁.walk.support.toFinset)
    (hab : a ≠ b) (hnab : ¬G.Adj a b)
    (h0a : G.Adj x₀ a) (h1b : G.Adj x₁ b)
    (hsealed : ∀ s ∈ C₁.walk.support.toFinset, ∀ z ∉ C₁.walk.support.toFinset,
      G.Adj s z → (s = x₀ ∧ z = a) ∨ (s = x₁ ∧ z = b))
    (hpIn_path : pIn.IsPath) (hpIn_sub : ∀ z ∈ pIn.support, z ∈ C₁.walk.support.toFinset)
    (hdisj_in : Disjoint pIn.toSubgraph.edgeSet C₁.walk.toSubgraph.edgeSet)
    (hcov_in : ∀ u ∈ C₁.walk.support.toFinset, ∀ v ∈ C₁.walk.support.toFinset, G.Adj u v →
      s(u, v) ∈ pIn.toSubgraph.edgeSet ∨ s(u, v) ∈ C₁.walk.toSubgraph.edgeSet) :
    IsSealedCycleBlock G C₁.walk.support.toFinset a b x₀ x₁ where
  hx₀ := hx₀
  hx₁ := hx₁
  hx₀₁ := hx₀₁
  ha_not := ha_not
  hb_not := hb_not
  hab := hab
  hnab := hnab
  h0a := h0a
  h1b := h1b
  hsealed := hsealed
  pIn := pIn
  hpIn_path := hpIn_path
  hpIn_sub := hpIn_sub
  v₀ := C₁.base
  cIn := C₁.walk
  hcIn := C₁.isCycle
  hcIn_len := by omega
  hcIn_sub := fun z hz => List.mem_toFinset.mpr hz
  hdisj_in := hdisj_in
  hcov_in := hcov_in

/-- **Theorem 4 (`unique_path_touches_C5_of_no_cycle_touch_delta4`):**
In ANY connected `Δ ≤ 4` graph (`6 ≤ |V|`) with `IsMinCycleDecomp G B D`, if a 5-cycle `C₁ ∈ D`
touches NO other cycle of `D`, then there is a **UNIQUE** piece touching `C₁`: a single path
`P ∈ D` with **`C₁.walk.support ⊆ P.walk.support`** (via `C3Delta4Close.minimal_C5_subset_P`),
ZERO third pieces touching `C₁`, and EVERY edge of `G` incident to `C₁` lying in `P ∪ C₁`! -/
theorem unique_path_touches_C5_of_no_cycle_touch_delta4
    {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hcard : 6 ≤ Fintype.card V)
    (hdeg4 : ∀ v : V, G.degree v ≤ 4)
    {B : ℕ} {D : List (Piece G)} (hmin : IsMinCycleDecomp G B D)
    {i : Fin D.length} {C₁ : CyclePiece G}
    (hi : D[i.val] = Piece.cycle C₁) (hlen : C₁.walk.length = 5)
    (hno_cyc : ∀ (j : Fin D.length), j ≠ i → ∀ C₂ : CyclePiece G,
      D[j.val] = Piece.cycle C₂ → C₁.walk.support.Disjoint C₂.walk.support) :
    ∃ (p : Fin D.length) (P : PathPiece G),
      p ≠ i ∧ D[p.val] = Piece.path P ∧
      (∀ z ∈ C₁.walk.support, z ∈ P.walk.support) ∧
      (∀ m : Fin D.length, m ≠ i → m ≠ p → C₁.walk.support.Disjoint (pieceSupport D[m.val])) ∧
      (∀ u ∈ C₁.walk.support, ∀ w : V, G.Adj u w →
        s(u, w) ∈ P.walk.toSubgraph.edgeSet ∨ s(u, w) ∈ C₁.walk.toSubgraph.edgeSet) := by
  -- Step 1: Since `G` is connected and `6 ≤ |V|` (`|V(C₁)| = 5`), some edge `s(u, v)` leaves `C₁`!
  have hcard_S : C₁.walk.support.toFinset.card = 5 := by
    have hsub_eq : C₁.walk.support.toFinset = C₁.walk.support.tail.toFinset := by
      ext w
      simp only [List.mem_toFinset]
      exact ⟨fun hw => by
        cases hcw : C₁.walk with
        | nil => exact absurd (hcw ▸ C₁.isCycle) Walk.not_isCycle_nil
        | cons hab' rest =>
          rw [hcw, Walk.support_cons, List.mem_cons] at hw
          rw [Walk.support_cons, List.tail_cons]
          rcases hw with rfl | ht
          · exact Walk.end_mem_support rest
          · exact ht,
        fun ht => List.mem_of_mem_tail ht⟩
    rw [hsub_eq, List.toFinset_card_of_nodup C₁.isCycle.support_nodup, List.length_tail,
      Walk.length_support, hlen]
  have hlt : C₁.walk.support.toFinset.card < (Finset.univ : Finset V).card := by
    rw [hcard_S, Finset.card_univ]; omega
  obtain ⟨y, _, hy_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  obtain ⟨q⟩ := hconn C₁.base y
  obtain ⟨u, v, huS, hvS, huv⟩ :=
    exists_exit_edge_of_walk (fun w => w ∈ C₁.walk.support.toFinset) q
      (List.mem_toFinset.mpr (Walk.start_mem_support C₁.walk)) hy_not
  have huC : u ∈ C₁.walk.support := List.mem_toFinset.mp huS
  have hvC : v ∉ C₁.walk.support := fun h => hvS (List.mem_toFinset.mpr h)
  -- Step 2: Find the piece `D[p]` containing `s(u, v)` (`p ≠ i` since `v ∉ C₁.support`)!
  have heG : s(u, v) ∈ G.edgeSet := huv
  rw [← hmin.decomp.2] at heG
  rcases Set.mem_iUnion₂.mp heG with ⟨piece, hmem, he_piece⟩
  rw [List.mem_iff_getElem] at hmem
  rcases hmem with ⟨pIdx, hpLt, rfl⟩
  let p : Fin D.length := ⟨pIdx, hpLt⟩
  have hpi : p ≠ i := by
    intro heq
    have hval : pIdx = i.val := congrArg Fin.val heq
    subst hval
    rw [hi] at he_piece
    exact hvC (Walk.snd_mem_support_of_mem_edges C₁.walk ((Walk.mem_edges_toSubgraph C₁.walk).mp he_piece))
  -- Step 3: `D[p]` cannot be a cycle (by `hno_cyc`), so `D[p] = Piece.path P`!
  cases hp : D[pIdx] with
  | cycle C₂ =>
    exfalso
    rw [hp] at he_piece
    have huC₂ : u ∈ C₂.walk.support :=
      Walk.fst_mem_support_of_mem_edges C₂.walk ((Walk.mem_edges_toSubgraph C₂.walk).mp he_piece)
    exact hno_cyc p hpi C₂ hp huC huC₂
  | path P =>
    have hp' : D[p.val] = Piece.path P := hp
    rw [hp] at he_piece
    have huP : u ∈ P.walk.support :=
      Walk.fst_mem_support_of_mem_edges P.walk ((Walk.mem_edges_toSubgraph P.walk).mp he_piece)
    have htouch : ¬P.walk.support.Disjoint C₁.walk.support := fun hd => hd huP huC
    -- Step 4: By `C3Delta4Close.minimal_C5_subset_P`, ALL of `C₁` lies in `P`!
    have hsub : ∀ z ∈ C₁.walk.support, z ∈ P.walk.support :=
      minimal_C5_subset_P hmin hpi hp' hi hlen htouch
    -- Step 5: Every vertex of `C₁` is locked exclusively to `{P, C₁}` by `C1Delta4VertexLock`!
    refine ⟨p, P, hpi, hp', hsub, ?_, ?_⟩
    · intro m hmi hmp z hzC hz_m
      have hzP := hsub z hzC
      by_cases hend : z = P.fst ∨ z = P.snd
      · exact (endpoint_on_cycle_deg_three_unique hdeg4 hmin hp' hi hend hzC).2.1 m hmp hmi hz_m
      · push Not at hend
        exact (internal_on_cycle_deg_four_unique hdeg4 hmin hp' hi hzP hend.1 hend.2 hzC).2.1 m hmp hmi hz_m
    · intro z hzC w hzw
      have hzP := hsub z hzC
      by_cases hend : z = P.fst ∨ z = P.snd
      · exact (endpoint_on_cycle_deg_three_unique hdeg4 hmin hp' hi hend hzC).2.2 w hzw
      · push Not at hend
        exact (internal_on_cycle_deg_four_unique hdeg4 hmin hp' hi hzP hend.1 hend.2 hzC).2.2 w hzw

end Erdos583.C1C5CycleKill
