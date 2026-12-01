import C6MinCE2

/-!
# Erdős Problem 583 — Series-Contraction / Non-Triangle Degree-2 Elimination (Coworker 1)

Builds on `C6MinCE2.olean` (`C6Api` + `C6LovaszBase` + `C6MinCE` + `C6MinCE2`) to prove with
ZERO `sorry`:
1. **`contractDeg2` & `connected_contractDeg2`:** Suppressing a degree-2 vertex `w` with non-adjacent
   neighbors `a, b` preserves connectivity.
2. **`subdivide_path_edge` & `split_path_edge`:** Pure walk/path primitives lifting any simple path
   containing the contracted edge `s(a', b')` into either:
   - a single subdivided simple path replacing `a' - b'` with `a - w - b` (`e_w = 0`), or
   - two edge-disjoint simple paths ending at `w` (`e_w = 2`).
3. **`subdivide_deg2_decomp` & `split_deg2_decomp`:** Full `Finset G.Subgraph` decomposition lifts
   with exact cardinality (`D.card = D'.card` / `D.card = D'.card + 1`), exact incident-degree /
   endpoint-count preservation at every `v ≠ w`, and exact incident counts at `w`.
4. **`even_order_non_triangle_deg2_reduces` & `minimal_ce_deg2_in_triangle`:**
   In ANY vertex-minimal counterexample `G` (even OR odd `n`), every degree-2 vertex `w` must lie
   in a triangle (`G.Adj a b`)! Immediate corollaries for triangle-free minimal counterexamples.
5. **`pTree_series_lift` (for `y ≠ w`):**
   100% unconditional closure of Coworker 5's block-cut invariant `PTree` under subdividing any edge
   (`¬B.Adj a b`, `deg_B(w) = 2`, `y ≠ w`).
-/

set_option linter.style.moduleDocstring false

open SimpleGraph Erdos583.C6Api Erdos583.C6Lovasz Erdos583.C6MinCE Erdos583.C6MinCE2

namespace Erdos583.C1Series

/-! ## 1. Contracting a Non-Triangle Degree-2 Vertex -/

/-- Suppress vertex `w` and add edge `s(a', b')` on `{x : V // x ≠ w}`. -/
def contractDeg2 {V : Type*} (G : SimpleGraph V) (w a b : V)
    (haw : a ≠ w) (hbw : b ≠ w) (hab : a ≠ b) : SimpleGraph {x : V // x ≠ w} where
  Adj x y := G.Adj x.val y.val ∨ s(x, y) = s(⟨a, haw⟩, ⟨b, hbw⟩)
  symm := ⟨fun _ _ h => by
    rcases h with h | h
    · exact Or.inl h.symm
    · exact Or.inr (by rwa [Sym2.eq_swap])⟩
  loopless := ⟨fun x h => by
    rcases h with h | h
    · exact G.loopless.irrefl x.val h
    · simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at h
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact hab (congrArg Subtype.val (h1.symm.trans h2))
      · exact hab (congrArg Subtype.val (h2.symm.trans h1))⟩

lemma mem_edgeSet_contractDeg2 {V : Type*} {G : SimpleGraph V} {w a b : V}
    {haw : a ≠ w} {hbw : b ≠ w} {hab : a ≠ b}
    {x y : {z : V // z ≠ w}} :
    s(x, y) ∈ (contractDeg2 G w a b haw hbw hab).edgeSet ↔
      G.Adj x.val y.val ∨ s(x, y) = s(⟨a, haw⟩, ⟨b, hbw⟩) := Iff.rfl

/-- Contracting a degree-2 vertex `w` with neighbors `a, b` preserves connectivity. -/
theorem connected_contractDeg2 {V : Type*} (G : SimpleGraph V) (hG : G.Connected)
    (w a b : V) (haw : a ≠ w) (hbw : b ≠ w) (hab : a ≠ b)
    (hdeg2 : ∀ z : V, G.Adj w z → z = a ∨ z = b) :
    (contractDeg2 G w a b haw hbw hab).Connected := by
  let G' := contractDeg2 G w a b haw hbw hab
  have : Nonempty {x : V // x ≠ w} := ⟨⟨a, haw⟩⟩
  refine SimpleGraph.Connected.mk fun x y => ?_
  obtain ⟨p⟩ := hG x.val y.val
  suffices h : ∀ (k : ℕ) {u v : V} (q : G.Walk u v),
      q.length ≤ k → ∀ (hu : u ≠ w) (hv : v ≠ w), G'.Reachable ⟨u, hu⟩ ⟨v, hv⟩ by
    exact h p.length p le_rfl x.property y.property
  intro k
  induction k with
  | zero =>
    intro u v q hlen hu hv
    cases q with
    | nil => exact Reachable.refl _
    | cons _ _ => simp at hlen
  | succ k ih =>
    intro u v q hlen hu hv
    cases q with
    | nil => exact Reachable.refl _
    | cons h₁ q₁ =>
      rename_i z
      by_cases hzw : z = w
      · subst z
        cases q₁ with
        | nil => exact absurd rfl hv
        | cons h₂ q₂ =>
          rename_i u₂
          have hu₂w : u₂ ≠ w := h₂.ne.symm
          have hlen₂ : q₂.length ≤ k := by simp at hlen; omega
          have hreach₂ : G'.Reachable ⟨u₂, hu₂w⟩ ⟨v, hv⟩ := ih q₂ hlen₂ hu₂w hv
          have hu_ab : u = a ∨ u = b := hdeg2 u h₁.symm
          have hu₂_ab : u₂ = a ∨ u₂ = b := hdeg2 u₂ h₂
          by_cases huu₂ : u = u₂
          · subst u₂
            exact hreach₂
          · have hadj : G'.Adj ⟨u, hu⟩ ⟨u₂, hu₂w⟩ := by
              right
              rcases hu_ab with rfl | rfl <;> rcases hu₂_ab with rfl | rfl
              · exact absurd rfl huu₂
              · rfl
              · exact Sym2.eq_swap
              · exact absurd rfl huu₂
            exact (Adj.reachable hadj).trans hreach₂
      · have hlen₁ : q₁.length ≤ k := by simp at hlen; omega
        have hadj : G'.Adj ⟨u, hu⟩ ⟨z, hzw⟩ := Or.inl h₁
        exact (Adj.reachable hadj).trans (ih q₁ hlen₁ hzw hv)

/-! ## 2. Pure Walk Primitives: Lifting, Edge-Splitting, Subdividing & Splitting -/

/-- Lift a walk in `contractDeg2 G w a b` that avoids edge `s(a', b')` into `G`. -/
def liftWalkAvoiding {V : Type*} {G : SimpleGraph V} {w a b : V}
    {haw : a ≠ w} {hbw : b ≠ w} {hab : a ≠ b}
    {u v : {x : V // x ≠ w}} :
    (p : (contractDeg2 G w a b haw hbw hab).Walk u v) →
    s(⟨a, haw⟩, ⟨b, hbw⟩) ∉ p.edges → G.Walk u.val v.val
  | Walk.nil, _ => Walk.nil
  | @Walk.cons _ _ x y _ hadj q, hav =>
    have hne : s(x, y) ≠ s((⟨a, haw⟩ : {z : V // z ≠ w}), ⟨b, hbw⟩) := by
      intro heq
      exact hav (by rw [Walk.edges_cons, List.mem_cons]; exact Or.inl heq.symm)
    have hadjG : G.Adj x.val y.val := hadj.resolve_right hne
    have hav' : s((⟨a, haw⟩ : {z : V // z ≠ w}), ⟨b, hbw⟩) ∉ q.edges := fun h =>
      hav (by rw [Walk.edges_cons, List.mem_cons]; exact Or.inr h)
    Walk.cons hadjG (liftWalkAvoiding q hav')

lemma liftWalkAvoiding_support {V : Type*} {G : SimpleGraph V} {w a b : V}
    {haw : a ≠ w} {hbw : b ≠ w} {hab : a ≠ b}
    {u v : {x : V // x ≠ w}}
    (p : (contractDeg2 G w a b haw hbw hab).Walk u v)
    (hav : s(⟨a, haw⟩, ⟨b, hbw⟩) ∉ p.edges) :
    (liftWalkAvoiding p hav).support = p.support.map Subtype.val := by
  induction p with
  | nil => rfl
  | cons hadj q ih =>
    simp [liftWalkAvoiding, Walk.support_cons, ih]

lemma liftWalkAvoiding_edges {V : Type*} {G : SimpleGraph V} {w a b : V}
    {haw : a ≠ w} {hbw : b ≠ w} {hab : a ≠ b}
    {u v : {x : V // x ≠ w}}
    (p : (contractDeg2 G w a b haw hbw hab).Walk u v)
    (hav : s(⟨a, haw⟩, ⟨b, hbw⟩) ∉ p.edges) :
    (liftWalkAvoiding p hav).edges = p.edges.map (Sym2.map Subtype.val) := by
  induction p with
  | nil => rfl
  | cons hadj q ih =>
    simp [liftWalkAvoiding, Walk.edges_cons, ih]

lemma liftWalkAvoiding_isPath {V : Type*} {G : SimpleGraph V} {w a b : V}
    {haw : a ≠ w} {hbw : b ≠ w} {hab : a ≠ b}
    {u v : {x : V // x ≠ w}}
    {p : (contractDeg2 G w a b haw hbw hab).Walk u v}
    (hp : p.IsPath) (hav : s(⟨a, haw⟩, ⟨b, hbw⟩) ∉ p.edges) :
    (liftWalkAvoiding p hav).IsPath := by
  rw [Walk.isPath_def, liftWalkAvoiding_support]
  exact hp.support_nodup.map Subtype.val_injective

lemma liftWalkAvoiding_notMem_support {V : Type*} {G : SimpleGraph V} {w a b : V}
    {haw : a ≠ w} {hbw : b ≠ w} {hab : a ≠ b}
    {u v : {x : V // x ≠ w}}
    (p : (contractDeg2 G w a b haw hbw hab).Walk u v)
    (hav : s(⟨a, haw⟩, ⟨b, hbw⟩) ∉ p.edges) :
    w ∉ (liftWalkAvoiding p hav).support := by
  rw [liftWalkAvoiding_support, List.mem_map]
  rintro ⟨x, _, hxw⟩
  exact x.property hxw

lemma liftWalkAvoiding_edgeSet {V : Type*} {G : SimpleGraph V} {w a b : V}
    {haw : a ≠ w} {hbw : b ≠ w} {hab : a ≠ b}
    {u v : {x : V // x ≠ w}}
    (p : (contractDeg2 G w a b haw hbw hab).Walk u v)
    (hav : s(⟨a, haw⟩, ⟨b, hbw⟩) ∉ p.edges) :
    (liftWalkAvoiding p hav).toSubgraph.edgeSet =
      Sym2.map Subtype.val '' p.toSubgraph.edgeSet := by
  ext e
  simp only [Walk.mem_edges_toSubgraph, liftWalkAvoiding_edges, List.mem_map, Set.mem_image]

/-- Any walk containing an edge `e₀` splits at `e₀` as `p₁ ++ (c — d) :: p₂` with `s(c, d) = e₀`. -/
lemma walk_split_at_edge {W : Type*} {H : SimpleGraph W} {u v : W}
    (p : H.Walk u v) {e₀ : Sym2 W} (he : e₀ ∈ p.edges) :
    ∃ (c d : W) (hcd : H.Adj c d) (p₁ : H.Walk u c) (p₂ : H.Walk d v),
      s(c, d) = e₀ ∧ p = p₁.append (Walk.cons hcd p₂) := by
  induction p with
  | nil => simp at he
  | cons hadj q ih =>
    rename_i x y z
    rw [Walk.edges_cons, List.mem_cons] at he
    rcases he with rfl | hq
    · exact ⟨x, y, hadj, Walk.nil, q, rfl, rfl⟩
    · obtain ⟨c, d, hcd, p₁, p₂, hcd_eq, rfl⟩ := ih hq
      exact ⟨c, d, hcd, Walk.cons hadj p₁, p₂, hcd_eq, rfl⟩

/-- **Subdivide a path edge:** Given a simple path `p` in `contractDeg2 G w a b` containing
`s(a', b')`, replace that edge with `a - w - b` to obtain a simple path `q` in `G` with the
same endpoints `u.val, v.val`, exact support `(p.support.map val)` plus interior `w`, and
exact edge set `{s(a, w), s(b, w)} ∪ val '' (E(p) \ {s(a', b')})`. -/
theorem subdivide_path_edge {V : Type*} {G : SimpleGraph V} {w a b : V}
    {haw : a ≠ w} {hbw : b ≠ w} {hab : a ≠ b}
    (hwa : G.Adj w a) (hwb : G.Adj w b)
    {u v : {x : V // x ≠ w}}
    (p : (contractDeg2 G w a b haw hbw hab).Walk u v)
    (hp : p.IsPath)
    (he : s(⟨a, haw⟩, ⟨b, hbw⟩) ∈ p.edges) :
    ∃ q : G.Walk u.val v.val,
      q.IsPath ∧
      w ∈ q.support ∧
      (∀ x : {z : V // z ≠ w}, x.val ∈ q.support ↔ x ∈ p.support) ∧
      q.toSubgraph.edgeSet =
        insert s(a, w) (insert s(b, w)
          (Sym2.map Subtype.val '' (p.toSubgraph.edgeSet \ {s(⟨a, haw⟩, ⟨b, hbw⟩)}))) := by
  let a' : {x : V // x ≠ w} := ⟨a, haw⟩
  let b' : {x : V // x ≠ w} := ⟨b, hbw⟩
  obtain ⟨c, d, hcd, p₁, p₂, hcd_eq, rfl⟩ := walk_split_at_edge p he
  have hsup_eq : (p₁.append (Walk.cons hcd p₂)).support = p₁.support ++ p₂.support := by
    rw [Walk.support_append, Walk.support_cons, List.tail_cons]
  have hsup_nd : (p₁.support ++ p₂.support).Nodup := hsup_eq ▸ hp.support_nodup
  have ⟨hp₁_nd, hp₂_nd, hdisj_sup⟩ := List.nodup_append.mp hsup_nd
  have hp₁ : p₁.IsPath := (Walk.isPath_def _).mpr hp₁_nd
  have hp₂ : p₂.IsPath := (Walk.isPath_def _).mpr hp₂_nd
  have hed_eq : (p₁.append (Walk.cons hcd p₂)).edges = p₁.edges ++ s(c, d) :: p₂.edges := by
    rw [Walk.edges_append, Walk.edges_cons]
  have hed_nd : (p₁.edges ++ s(c, d) :: p₂.edges).Nodup := hed_eq ▸ hp.isTrail.edges_nodup
  have hav₁ : s(a', b') ∉ p₁.edges := by
    rw [← hcd_eq]
    intro hmem
    exact (List.nodup_append.mp hed_nd).2.2 _ hmem _ (List.mem_cons_self ..) rfl
  have hav₂ : s(a', b') ∉ p₂.edges := by
    rw [← hcd_eq]
    exact (List.nodup_cons.mp (List.nodup_append.mp hed_nd).2.1).1
  have hcd_cases : (c = a' ∧ d = b') ∨ (c = b' ∧ d = a') := by
    simpa [Sym2.eq, Sym2.rel_iff'] using hcd_eq
  have hcw : G.Adj c.val w := by
    rcases hcd_cases with ⟨rfl, _⟩ | ⟨rfl, _⟩
    · exact hwa.symm
    · exact hwb.symm
  have hwd : G.Adj w d.val := by
    rcases hcd_cases with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact hwb
    · exact hwa
  let q₁ : G.Walk u.val c.val := liftWalkAvoiding p₁ hav₁
  let q₂ : G.Walk d.val v.val := liftWalkAvoiding p₂ hav₂
  let q : G.Walk u.val v.val := q₁.append (Walk.cons hcw (Walk.cons hwd q₂))
  have hq_sup : q.support = q₁.support ++ w :: q₂.support := by
    simp [q, Walk.support_append, Walk.support_cons]
  have hq₁_nd : q₁.support.Nodup := (liftWalkAvoiding_isPath hp₁ hav₁).support_nodup
  have hq₂_nd : q₂.support.Nodup := (liftWalkAvoiding_isPath hp₂ hav₂).support_nodup
  have hw₁ : w ∉ q₁.support := liftWalkAvoiding_notMem_support p₁ hav₁
  have hw₂ : w ∉ q₂.support := liftWalkAvoiding_notMem_support p₂ hav₂
  have hq_disj : ∀ x ∈ q₁.support, ∀ y ∈ w :: q₂.support, x ≠ y := by
    intro x hx y hy hxy
    subst hxy
    rw [List.mem_cons] at hy
    rcases hy with rfl | hy₂
    · exact hw₁ hx
    · rw [liftWalkAvoiding_support, List.mem_map] at hx hy₂
      rcases hx with ⟨x', hx', rfl⟩
      rcases hy₂ with ⟨y', hy', hyx⟩
      exact hdisj_sup x' hx' y' hy' (Subtype.val_injective hyx.symm)
  have hq_path : q.IsPath := by
    rw [Walk.isPath_def, hq_sup, List.nodup_append]
    exact ⟨hq₁_nd, List.nodup_cons.mpr ⟨hw₂, hq₂_nd⟩, hq_disj⟩
  have hq_edges : q.edges = q₁.edges ++ s(c.val, w) :: s(w, d.val) :: q₂.edges := by
    simp [q, Walk.edges_append, Walk.edges_cons]
  have hpair_iff : ∀ e : Sym2 V, (e = s(c.val, w) ∨ e = s(w, d.val)) ↔ (e = s(a, w) ∨ e = s(b, w)) := by
    intro e
    rcases hcd_cases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · change (e = s(a, w) ∨ e = s(w, b)) ↔ (e = s(a, w) ∨ e = s(b, w))
      rw [show s(w, b) = s(b, w) from Sym2.eq_swap]
    · change (e = s(b, w) ∨ e = s(w, a)) ↔ (e = s(a, w) ∨ e = s(b, w))
      rw [show s(w, a) = s(a, w) from Sym2.eq_swap, or_comm]
  refine ⟨q, hq_path, ?_, ?_, ?_⟩
  · rw [hq_sup]; simp
  · intro x
    rw [hq_sup, hsup_eq, List.mem_append, List.mem_cons, List.mem_append,
        liftWalkAvoiding_support, liftWalkAvoiding_support, List.mem_map, List.mem_map]
    constructor
    · rintro (⟨y, hy, hyx⟩ | hxw | ⟨y, hy, hyx⟩)
      · exact Or.inl (Subtype.val_injective hyx ▸ hy)
      · exact absurd hxw x.property
      · exact Or.inr (Subtype.val_injective hyx ▸ hy)
    · rintro (hx | hx)
      · exact Or.inl ⟨x, hx, rfl⟩
      · exact Or.inr (Or.inr ⟨x, hx, rfl⟩)
  · ext e
    rw [Walk.mem_edges_toSubgraph, hq_edges, List.mem_append, List.mem_cons, List.mem_cons,
        liftWalkAvoiding_edges, liftWalkAvoiding_edges, List.mem_map, List.mem_map]
    simp only [Set.mem_insert_iff, Set.mem_image, Set.mem_sdiff, Set.mem_singleton_iff,
      Walk.mem_edges_toSubgraph, hed_eq, List.mem_append, List.mem_cons]
    constructor
    · rintro (⟨e', he', rfl⟩ | hcw_e | hwd_e | ⟨e', he', rfl⟩)
      · refine Or.inr (Or.inr ⟨e', ⟨Or.inl he', ?_⟩, rfl⟩)
        intro heq; exact hav₁ (heq ▸ he')
      · exact ((hpair_iff e).mp (Or.inl hcw_e)).imp id Or.inl
      · exact ((hpair_iff e).mp (Or.inr hwd_e)).imp id Or.inl
      · refine Or.inr (Or.inr ⟨e', ⟨Or.inr (Or.inr he'), ?_⟩, rfl⟩)
        intro heq; exact hav₂ (heq ▸ he')
    · rintro (rfl | rfl | ⟨e', ⟨he₁ | rfl | he₂, hne⟩, rfl⟩)
      · rcases (hpair_iff _).mpr (Or.inl rfl) with h | h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inl h))
      · rcases (hpair_iff _).mpr (Or.inr rfl) with h | h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inl ⟨e', he₁, rfl⟩
      · exact absurd hcd_eq hne
      · exact Or.inr (Or.inr (Or.inr ⟨e', he₂, rfl⟩))

/-- **Split a path edge:** Given a simple path `p` in `contractDeg2 G w a b` containing `s(a', b')`,
split `p` into TWO edge-disjoint non-empty simple paths `qL : G.Walk u.val w` and
`qR : G.Walk w v.val` ending at `w`, whose edge sets partition
`{s(a, w), s(b, w)} ∪ val '' (E(p) \ {s(a', b')})`. -/
theorem split_path_edge {V : Type*} {G : SimpleGraph V} {w a b : V}
    {haw : a ≠ w} {hbw : b ≠ w} {hab : a ≠ b}
    (hwa : G.Adj w a) (hwb : G.Adj w b)
    {u v : {x : V // x ≠ w}}
    (p : (contractDeg2 G w a b haw hbw hab).Walk u v)
    (hp : p.IsPath)
    (he : s(⟨a, haw⟩, ⟨b, hbw⟩) ∈ p.edges) :
    ∃ (qL : G.Walk u.val w) (qR : G.Walk w v.val),
      qL.IsPath ∧ qR.IsPath ∧
      qL.toSubgraph.edgeSet.Nonempty ∧
      Disjoint qL.toSubgraph.edgeSet qR.toSubgraph.edgeSet ∧
      qL.toSubgraph.edgeSet ∪ qR.toSubgraph.edgeSet =
        insert s(a, w) (insert s(b, w)
          (Sym2.map Subtype.val '' (p.toSubgraph.edgeSet \ {s(⟨a, haw⟩, ⟨b, hbw⟩)}))) := by
  let a' : {x : V // x ≠ w} := ⟨a, haw⟩
  let b' : {x : V // x ≠ w} := ⟨b, hbw⟩
  obtain ⟨c, d, hcd, p₁, p₂, hcd_eq, rfl⟩ := walk_split_at_edge p he
  have hsup_eq : (p₁.append (Walk.cons hcd p₂)).support = p₁.support ++ p₂.support := by
    rw [Walk.support_append, Walk.support_cons, List.tail_cons]
  have hsup_nd : (p₁.support ++ p₂.support).Nodup := hsup_eq ▸ hp.support_nodup
  have ⟨hp₁_nd, hp₂_nd, _⟩ := List.nodup_append.mp hsup_nd
  have hp₁ : p₁.IsPath := (Walk.isPath_def _).mpr hp₁_nd
  have hp₂ : p₂.IsPath := (Walk.isPath_def _).mpr hp₂_nd
  have hed_eq : (p₁.append (Walk.cons hcd p₂)).edges = p₁.edges ++ s(c, d) :: p₂.edges := by
    rw [Walk.edges_append, Walk.edges_cons]
  have hed_nd : (p₁.edges ++ s(c, d) :: p₂.edges).Nodup := hed_eq ▸ hp.isTrail.edges_nodup
  have hav₁ : s(a', b') ∉ p₁.edges := by
    rw [← hcd_eq]
    intro hmem
    exact (List.nodup_append.mp hed_nd).2.2 _ hmem _ (List.mem_cons_self ..) rfl
  have hav₂ : s(a', b') ∉ p₂.edges := by
    rw [← hcd_eq]
    exact (List.nodup_cons.mp (List.nodup_append.mp hed_nd).2.1).1
  have hcd_cases : (c = a' ∧ d = b') ∨ (c = b' ∧ d = a') := by
    simpa [Sym2.eq, Sym2.rel_iff'] using hcd_eq
  have hcw : G.Adj c.val w := by
    rcases hcd_cases with ⟨rfl, _⟩ | ⟨rfl, _⟩
    · exact hwa.symm
    · exact hwb.symm
  have hwd : G.Adj w d.val := by
    rcases hcd_cases with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact hwb
    · exact hwa
  let q₁ : G.Walk u.val c.val := liftWalkAvoiding p₁ hav₁
  let q₂ : G.Walk d.val v.val := liftWalkAvoiding p₂ hav₂
  have hq₁_path : q₁.IsPath := liftWalkAvoiding_isPath hp₁ hav₁
  have hq₂_path : q₂.IsPath := liftWalkAvoiding_isPath hp₂ hav₂
  have hw₁ : w ∉ q₁.support := liftWalkAvoiding_notMem_support p₁ hav₁
  have hw₂ : w ∉ q₂.support := liftWalkAvoiding_notMem_support p₂ hav₂
  let qL : G.Walk u.val w := q₁.concat hcw
  let qR : G.Walk w v.val := Walk.cons hwd q₂
  have hqL_path : qL.IsPath := isPath_concat_of_notMem hq₁_path hcw hw₁
  have hqR_path : qR.IsPath := Walk.IsPath.cons hq₂_path hw₂
  have hqL_edges : qL.edges = q₁.edges ++ [s(c.val, w)] := by
    simp [qL, Walk.edges_concat]
  have hqR_edges : qR.edges = s(w, d.val) :: q₂.edges := by
    simp [qR, Walk.edges_cons]
  have hqL_nonempty : qL.toSubgraph.edgeSet.Nonempty :=
    ⟨s(c.val, w), by rw [Walk.mem_edges_toSubgraph, hqL_edges]; simp⟩
  have hcd_val_ne : c.val ≠ d.val := by
    rcases hcd_cases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hab
    · exact hab.symm
  have hcw_ne_wd : s(c.val, w) ≠ s(w, d.val) := by
    intro h
    simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at h
    rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact c.property h1
    · exact hcd_val_ne h1
  have hdisj : Disjoint qL.toSubgraph.edgeSet qR.toSubgraph.edgeSet := by
    rw [Set.disjoint_left]
    intro e heL heR
    rw [Walk.mem_edges_toSubgraph, hqL_edges, List.mem_append, List.mem_singleton,
        liftWalkAvoiding_edges, List.mem_map] at heL
    rw [Walk.mem_edges_toSubgraph, hqR_edges, List.mem_cons,
        liftWalkAvoiding_edges, List.mem_map] at heR
    rcases heL with ⟨e₁, he₁, rfl⟩ | rfl
    · rcases heR with hwd_e | ⟨e₂, he₂, heq⟩
      · have hw_in : w ∈ Sym2.map Subtype.val e₁ := hwd_e ▸ Sym2.mem_mk_left w d.val
        induction e₁ using Sym2.ind with | _ x₁ y₁ =>
        simp only [Sym2.map_mk, Sym2.mem_iff] at hw_in
        rcases hw_in with h | h
        · exact x₁.property h.symm
        · exact y₁.property h.symm
      · have he12 : e₁ = e₂ := sym2_map_injective Subtype.val_injective heq.symm
        exact (List.nodup_append.mp hed_nd).2.2 e₁ he₁ e₂ (List.mem_cons_of_mem _ he₂) he12
    · rcases heR with hcw_wd | ⟨e₂, _, heq⟩
      · exact hcw_ne_wd hcw_wd
      · have hw_in : w ∈ Sym2.map Subtype.val e₂ := heq ▸ Sym2.mem_mk_right c.val w
        induction e₂ using Sym2.ind with | _ x₂ y₂ =>
        simp only [Sym2.map_mk, Sym2.mem_iff] at hw_in
        rcases hw_in with h | h
        · exact x₂.property h.symm
        · exact y₂.property h.symm
  have hpair_iff : ∀ e : Sym2 V, (e = s(c.val, w) ∨ e = s(w, d.val)) ↔ (e = s(a, w) ∨ e = s(b, w)) := by
    intro e
    rcases hcd_cases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · change (e = s(a, w) ∨ e = s(w, b)) ↔ (e = s(a, w) ∨ e = s(b, w))
      rw [show s(w, b) = s(b, w) from Sym2.eq_swap]
    · change (e = s(b, w) ∨ e = s(w, a)) ↔ (e = s(a, w) ∨ e = s(b, w))
      rw [show s(w, a) = s(a, w) from Sym2.eq_swap, or_comm]
  refine ⟨qL, qR, hqL_path, hqR_path, hqL_nonempty, hdisj, ?_⟩
  ext e
  have hmemL : e ∈ qL.toSubgraph.edgeSet ↔
      (∃ e₁ ∈ p₁.edges, Sym2.map Subtype.val e₁ = e) ∨ e = s(c.val, w) := by
    rw [Walk.mem_edges_toSubgraph, hqL_edges, List.mem_append, List.mem_singleton,
        liftWalkAvoiding_edges, List.mem_map]
  have hmemR : e ∈ qR.toSubgraph.edgeSet ↔
      e = s(w, d.val) ∨ ∃ e₂ ∈ p₂.edges, Sym2.map Subtype.val e₂ = e := by
    rw [Walk.mem_edges_toSubgraph, hqR_edges, List.mem_cons,
        liftWalkAvoiding_edges, List.mem_map]
  rw [Set.mem_union, hmemL, hmemR]
  simp only [Set.mem_insert_iff, Set.mem_image, Set.mem_sdiff, Set.mem_singleton_iff,
    Walk.mem_edges_toSubgraph, hed_eq, List.mem_append, List.mem_cons]
  constructor
  · rintro ((⟨e₁, he₁, rfl⟩ | hcw_e) | (hwd_e | ⟨e₂, he₂, rfl⟩))
    · exact Or.inr (Or.inr ⟨e₁, ⟨Or.inl he₁, fun h => hav₁ (h ▸ he₁)⟩, rfl⟩)
    · exact ((hpair_iff e).mp (Or.inl hcw_e)).imp id Or.inl
    · exact ((hpair_iff e).mp (Or.inr hwd_e)).imp id Or.inl
    · exact Or.inr (Or.inr ⟨e₂, ⟨Or.inr (Or.inr he₂), fun h => hav₂ (h ▸ he₂)⟩, rfl⟩)
  · rintro (rfl | rfl | ⟨e', ⟨he₁ | rfl | he₂, hne⟩, rfl⟩)
    · rcases (hpair_iff _).mpr (Or.inl rfl) with h | h
      · exact Or.inl (Or.inr h)
      · exact Or.inr (Or.inl h)
    · rcases (hpair_iff _).mpr (Or.inr rfl) with h | h
      · exact Or.inl (Or.inr h)
      · exact Or.inr (Or.inl h)
    · exact Or.inl (Or.inl ⟨e', he₁, rfl⟩)
    · exact absurd hcd_eq hne
    · exact Or.inr (Or.inr ⟨e', he₂, rfl⟩)

/-! ## 3. Lifting Subgraphs & `Finset G.Subgraph` Decompositions -/

/-- Lift a subgraph of `contractDeg2 G w a b` avoiding `s(a', b')` into `G`. -/
def liftSubgraphAvoiding {V : Type*} {G : SimpleGraph V} {w a b : V}
    {haw : a ≠ w} {hbw : b ≠ w} {hab : a ≠ b}
    (H' : (contractDeg2 G w a b haw hbw hab).Subgraph)
    (hav : s(⟨a, haw⟩, ⟨b, hbw⟩) ∉ H'.edgeSet) : G.Subgraph where
  verts := Subtype.val '' H'.verts
  Adj u v := ∃ (x y : {z : V // z ≠ w}), H'.Adj x y ∧ x.val = u ∧ y.val = v
  adj_sub := by
    rintro u v ⟨x, y, hxy, rfl, rfl⟩
    exact (H'.adj_sub hxy).resolve_right (fun heq => hav (heq ▸ H'.mem_edgeSet.mpr hxy))
  edge_vert := by
    rintro u v ⟨x, y, hxy, rfl, rfl⟩
    exact ⟨x, H'.edge_vert hxy, rfl⟩
  symm := ⟨fun _ _ h => by
    rcases h with ⟨x, y, hxy, rfl, rfl⟩
    exact ⟨y, x, hxy.symm, rfl, rfl⟩⟩

lemma liftSubgraphAvoiding_edgeSet {V : Type*} {G : SimpleGraph V} {w a b : V}
    {haw : a ≠ w} {hbw : b ≠ w} {hab : a ≠ b}
    (H' : (contractDeg2 G w a b haw hbw hab).Subgraph)
    (hav : s(⟨a, haw⟩, ⟨b, hbw⟩) ∉ H'.edgeSet) :
    (liftSubgraphAvoiding H' hav).edgeSet = Sym2.map Subtype.val '' H'.edgeSet := by
  ext e
  induction e using Sym2.ind with | _ u v =>
  simp only [Subgraph.mem_edgeSet, liftSubgraphAvoiding, Set.mem_image]
  constructor
  · rintro ⟨x, y, hxy, rfl, rfl⟩
    exact ⟨s(x, y), hxy, rfl⟩
  · rintro ⟨e', he', heq⟩
    induction e' using Sym2.ind with | _ x y =>
    simp only [Subgraph.mem_edgeSet] at he'
    simp only [Sym2.map_mk, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at heq
    rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨x, y, he', rfl, rfl⟩
    · exact ⟨y, x, he'.symm, rfl, rfl⟩

lemma liftSubgraphAvoiding_eq_iff {V : Type*} {G : SimpleGraph V} {w a b : V}
    {haw : a ≠ w} {hbw : b ≠ w} {hab : a ≠ b}
    {H₁ H₂ : (contractDeg2 G w a b haw hbw hab).Subgraph}
    (hav₁ : s(⟨a, haw⟩, ⟨b, hbw⟩) ∉ H₁.edgeSet)
    (hav₂ : s(⟨a, haw⟩, ⟨b, hbw⟩) ∉ H₂.edgeSet) :
    liftSubgraphAvoiding H₁ hav₁ = liftSubgraphAvoiding H₂ hav₂ ↔ H₁ = H₂ := by
  constructor
  · intro heq
    ext x y
    · constructor <;> intro hx
      · have : x.val ∈ (liftSubgraphAvoiding H₁ hav₁).verts := ⟨x, hx, rfl⟩
        rw [heq] at this
        rcases this with ⟨x', hx', hxx'⟩
        rwa [← Subtype.val_injective hxx']
      · have : x.val ∈ (liftSubgraphAvoiding H₂ hav₂).verts := ⟨x, hx, rfl⟩
        rw [← heq] at this
        rcases this with ⟨x', hx', hxx'⟩
        rwa [← Subtype.val_injective hxx']
    · constructor <;> intro hxy
      · have : (liftSubgraphAvoiding H₁ hav₁).Adj x.val y.val := ⟨x, y, hxy, rfl, rfl⟩
        rw [heq] at this
        rcases this with ⟨x', y', h', hx', hy'⟩
        rwa [← Subtype.val_injective hx', ← Subtype.val_injective hy']
      · have : (liftSubgraphAvoiding H₂ hav₂).Adj x.val y.val := ⟨x, y, hxy, rfl, rfl⟩
        rw [← heq] at this
        rcases this with ⟨x', y', h', hx', hy'⟩
        rwa [← Subtype.val_injective hx', ← Subtype.val_injective hy']
  · rintro rfl; rfl

lemma liftWalkAvoiding_toSubgraph {V : Type*} {G : SimpleGraph V} {w a b : V}
    {haw : a ≠ w} {hbw : b ≠ w} {hab : a ≠ b}
    {u v : {x : V // x ≠ w}}
    (p : (contractDeg2 G w a b haw hbw hab).Walk u v)
    (hav : s(⟨a, haw⟩, ⟨b, hbw⟩) ∉ p.edges) :
    (liftWalkAvoiding p hav).toSubgraph =
      liftSubgraphAvoiding p.toSubgraph (by rwa [Walk.mem_edges_toSubgraph]) := by
  ext x y
  · simp only [Walk.verts_toSubgraph, Set.mem_ofPred_eq, liftWalkAvoiding_support,
      liftSubgraphAvoiding, Set.mem_image, List.mem_map]
  · constructor
    · intro hxy
      have hm : s(x, y) ∈ (liftWalkAvoiding p hav).toSubgraph.edgeSet := hxy
      rw [liftWalkAvoiding_edgeSet] at hm
      rcases hm with ⟨e', he', heq⟩
      induction e' using Sym2.ind with | _ x' y' =>
      simp only [Sym2.map_mk, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at heq
      rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨x', y', he', rfl, rfl⟩
      · exact ⟨y', x', he'.symm, rfl, rfl⟩
    · rintro ⟨x', y', hxy', rfl, rfl⟩
      have hm : s(x'.val, y'.val) ∈ (liftWalkAvoiding p hav).toSubgraph.edgeSet := by
        rw [liftWalkAvoiding_edgeSet]
        exact ⟨s(x', y'), hxy', rfl⟩
      exact hm

lemma isPathSubgraph_liftSubgraphAvoiding {V : Type*} {G : SimpleGraph V} {w a b : V}
    {haw : a ≠ w} {hbw : b ≠ w} {hab : a ≠ b}
    {H' : (contractDeg2 G w a b haw hbw hab).Subgraph}
    (hP : Erdos583.IsPathSubgraph H')
    (hav : s(⟨a, haw⟩, ⟨b, hbw⟩) ∉ H'.edgeSet) :
    Erdos583.IsPathSubgraph (liftSubgraphAvoiding H' hav) := by
  rcases hP with ⟨u, v, p, hp, rfl⟩
  have hav_p : s(⟨a, haw⟩, ⟨b, hbw⟩) ∉ p.edges := by
    rwa [← Walk.mem_edges_toSubgraph]
  exact ⟨u.val, v.val, liftWalkAvoiding p hav_p, liftWalkAvoiding_isPath hp hav_p,
    (liftWalkAvoiding_toSubgraph p hav_p).symm⟩

lemma incEdges_liftSubgraphAvoiding_eq {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {w a b : V}
    {haw : a ≠ w} {hbw : b ≠ w} {hab : a ≠ b}
    (H' : (contractDeg2 G w a b haw hbw hab).Subgraph)
    (hav : s(⟨a, haw⟩, ⟨b, hbw⟩) ∉ H'.edgeSet) (x : {z : V // z ≠ w}) :
    (incEdges (liftSubgraphAvoiding H' hav) x.val).card = (incEdges H' x).card := by
  classical
  refine (Finset.card_bij (fun e _ => Sym2.map Subtype.val e) ?_ ?_ ?_).symm
  · intro e he
    simp only [incEdges, Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
    rw [liftSubgraphAvoiding_edgeSet]
    exact ⟨⟨e, he.1, rfl⟩, Sym2.mem_map.mpr ⟨x, he.2, rfl⟩⟩
  · intro e₁ _ e₂ _ h
    exact sym2_map_injective Subtype.val_injective h
  · intro e he
    simp only [incEdges, Finset.mem_filter, Finset.mem_univ, true_and,
      liftSubgraphAvoiding_edgeSet, Set.mem_image] at he
    rcases he with ⟨⟨e₀, he₀, rfl⟩, hxe⟩
    refine ⟨e₀, ?_, rfl⟩
    simp only [incEdges, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨he₀, ?_⟩
    induction e₀ using Sym2.ind with | _ u v =>
    simp only [Sym2.map_mk, Sym2.mem_iff] at hxe ⊢
    rcases hxe with h | h
    · exact Or.inl (Subtype.val_injective h)
    · exact Or.inr (Subtype.val_injective h)

lemma incEdges_liftSubgraphAvoiding_w {V : Type*} [Fintype V] {G : SimpleGraph V} {w a b : V}
    {haw : a ≠ w} {hbw : b ≠ w} {hab : a ≠ b}
    (H' : (contractDeg2 G w a b haw hbw hab).Subgraph)
    (hav : s(⟨a, haw⟩, ⟨b, hbw⟩) ∉ H'.edgeSet) :
    (incEdges (liftSubgraphAvoiding H' hav) w).card = 0 := by
  classical
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro e he
  simp only [incEdges, Finset.mem_filter, Finset.mem_univ, true_and,
    liftSubgraphAvoiding_edgeSet, Set.mem_image] at he
  rcases he with ⟨⟨e₀, _, rfl⟩, hwe⟩
  induction e₀ using Sym2.ind with | _ x y =>
  simp only [Sym2.map_mk, Sym2.mem_iff] at hwe
  rcases hwe with h | h
  · exact x.property h.symm
  · exact y.property h.symm

lemma ncard_neighborSet_toSubgraph_start_of_isPath {V : Type*} {G : SimpleGraph V}
    {u v : V} {p : G.Walk u v} (hp : p.IsPath) (huv : u ≠ v) :
    (p.toSubgraph.neighborSet u).ncard = 1 := by
  cases p with
  | nil => exact absurd rfl huv
  | cons hadj p' =>
    rename_i w₁
    have hnot : u ∉ p'.support := ((Walk.cons_isPath_iff hadj p').mp hp).2
    have hset : (Walk.cons hadj p').toSubgraph.neighborSet u = {w₁} := by
      ext y
      simp only [Subgraph.mem_neighborSet, Set.mem_singleton_iff]
      change s(u, y) ∈ (Walk.cons hadj p').toSubgraph.edgeSet ↔ y = w₁
      rw [Walk.mem_edges_toSubgraph, Walk.edges_cons, List.mem_cons]
      constructor
      · rintro (heq | hmem)
        · simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at heq
          rcases heq with ⟨_, rfl⟩ | ⟨rfl, _⟩
          · rfl
          · exact absurd rfl hadj.ne
        · exact absurd (Walk.fst_mem_support_of_mem_edges p' hmem) hnot
      · rintro rfl; exact Or.inl rfl
    rw [hset, Set.ncard_singleton]

lemma card_incEdges_of_isPath_eq {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {u v : V} {p : G.Walk u v} (hp : p.IsPath) (huv : u ≠ v) (z : V) :
    (incEdges p.toSubgraph z).card =
      if z = u ∨ z = v then 1 else if z ∈ p.support then 2 else 0 := by
  classical
  rw [card_incEdges_eq_ncard_neighborSet]
  by_cases hzu : z = u
  · subst hzu
    simp only [true_or, ↓reduceIte]
    exact ncard_neighborSet_toSubgraph_start_of_isPath hp huv
  · by_cases hzv : z = v
    · subst hzv
      simp only [or_true, ↓reduceIte]
      rw [← Walk.toSubgraph_reverse p]
      exact ncard_neighborSet_toSubgraph_start_of_isPath hp.reverse huv.symm
    · simp only [hzu, hzv, or_self, ↓reduceIte]
      by_cases hz : z ∈ p.support
      · simp only [hz, ↓reduceIte]
        rw [Walk.mem_support_iff_exists_getVert] at hz
        rcases hz with ⟨i, rfl, hi⟩
        have hi0 : i ≠ 0 := fun h0 => hzu (by subst h0; simp)
        have hil : i ≠ p.length := fun hl => hzv (by subst hl; simp)
        exact hp.ncard_neighborSet_toSubgraph_internal_eq_two hi0 (lt_of_le_of_ne hi hil)
      · simp only [hz, ↓reduceIte]
        have hemp : p.toSubgraph.neighborSet z = ∅ := by
          ext x
          simp only [Subgraph.mem_neighborSet, Set.mem_empty_iff_false, iff_false]
          intro hadj
          exact hz (Walk.mem_support_of_adj_toSubgraph hadj)
        rw [hemp, Set.ncard_empty]

lemma card_subtype_ne {V : Type*} [Fintype V] [DecidableEq V] (w : V) :
    Fintype.card {x : V // x ≠ w} = Fintype.card V - 1 := by
  have h1 : Fintype.card {x : V // x = w} = 1 := Fintype.card_subtype_eq w
  have h2 := Fintype.card_subtype_compl (fun x : V => x = w)
  have h3 : Fintype.card {x : V // x ≠ w} = Fintype.card {x : V // ¬x = w} := rfl
  omega

/-- **Subdivision Decomposition Lift (`subdivide_deg2_decomp`):**
Given ANY path decomposition `D'` of `G' = contractDeg2 G w a b` (where `¬G.Adj a b` and
`G.Adj w a`, `G.Adj w b`, and `w` has only neighbors `a, b`), subdividing the unique path
containing `s(a', b')` yields a valid path decomposition `D` of `G` with:
- `D.card = D'.card`,
- every `H ∈ D` has `(incEdges H w).card ∈ {0, 2}` (so `e_w(D) = 0`),
- and `D` preserves the degree-1 endpoint count at every `v ≠ w`! -/
theorem subdivide_deg2_decomp {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {w a b : V}
    {haw : a ≠ w} {hbw : b ≠ w} {hab : a ≠ b}
    (hwa : G.Adj w a) (hwb : G.Adj w b) (hnab : ¬G.Adj a b)
    (hdeg2 : ∀ z : V, G.Adj w z → z = a ∨ z = b)
    {D' : Finset (contractDeg2 G w a b haw hbw hab).Subgraph}
    (hP' : ∀ H ∈ D', Erdos583.IsPathSubgraph H)
    (hDec' : IsDecomposition (contractDeg2 G w a b haw hbw hab) D') :
    ∃ D : Finset G.Subgraph,
      (∀ H ∈ D, Erdos583.IsPathSubgraph H) ∧
      IsDecomposition G D ∧
      D.card = D'.card ∧
      (∀ H ∈ D, (incEdges H w).card = 0 ∨ (incEdges H w).card = 2) ∧
      (∀ x : {z : V // z ≠ w},
        (D.filter (fun H => (incEdges H x.val).card = 1)).card =
          (D'.filter (fun H' => (incEdges H' x).card = 1)).card) := by
  classical
  let G' := contractDeg2 G w a b haw hbw hab
  let a' : {x : V // x ≠ w} := ⟨a, haw⟩
  let b' : {x : V // x ≠ w} := ⟨b, hbw⟩
  have he_in_G' : s(a', b') ∈ G'.edgeSet := Or.inr rfl
  rw [← hDec'.2] at he_in_G'
  rcases Set.mem_iUnion₂.mp he_in_G' with ⟨Hstar, hHstar_mem, hHstar_e⟩
  have hav_other : ∀ H' ∈ D'.erase Hstar, s(a', b') ∉ H'.edgeSet := by
    intro H' hH' he'
    have ⟨hne, hmem⟩ := Finset.mem_erase.mp hH'
    exact Set.disjoint_left.mp (hDec'.1 hmem hHstar_mem hne) he' hHstar_e
  rcases hP' Hstar hHstar_mem with ⟨u, v, p, hp, hHstar_eq⟩
  have he_p : s(a', b') ∈ p.edges := by
    rw [← Walk.mem_edges_toSubgraph, ← hHstar_eq]; exact hHstar_e
  have huv : u ≠ v := by
    intro heq; subst heq
    have hnil : p = Walk.nil := by
      cases p with
      | nil => rfl
      | cons h p' => exact absurd (Walk.end_mem_support p') ((Walk.cons_isPath_iff h p').mp hp).2
    subst hnil; simp at he_p
  obtain ⟨q, hq_path, hw_q, hq_sup_iff, hq_edgeSet⟩ := subdivide_path_edge hwa hwb p hp he_p
  have huv_val : u.val ≠ v.val := Subtype.val_injective.ne huv
  let rest : Finset G.Subgraph :=
    (D'.erase Hstar).attach.image (fun H' => liftSubgraphAvoiding H'.val (hav_other H'.val H'.property))
  have hq_not_rest : q.toSubgraph ∉ rest := by
    intro hmem
    rcases Finset.mem_image.mp hmem with ⟨⟨H', hH'⟩, _, hEq⟩
    have haw_in : s(a, w) ∈ q.toSubgraph.edgeSet := by rw [hq_edgeSet]; exact Set.mem_insert _ _
    rw [← hEq, liftSubgraphAvoiding_edgeSet] at haw_in
    rcases haw_in with ⟨e₀, _, he₀⟩
    induction e₀ using Sym2.ind with | _ x y =>
    have hw_in : w ∈ s(x.val, y.val) := by
      have : s(x.val, y.val) = s(a, w) := he₀
      rw [this]; exact Sym2.mem_mk_right a w
    simp only [Sym2.mem_iff] at hw_in
    rcases hw_in with h | h
    · exact x.property h.symm
    · exact y.property h.symm
  let D : Finset G.Subgraph := insert q.toSubgraph rest
  have hrest_card : rest.card = (D'.erase Hstar).card := by
    rw [Finset.card_image_of_injective, Finset.card_attach]
    intro ⟨H₁, h₁⟩ ⟨H₂, h₂⟩ hEq
    exact Subtype.ext ((liftSubgraphAvoiding_eq_iff _ _).mp hEq)
  have hD_card : D.card = D'.card := by
    rw [Finset.card_insert_of_notMem hq_not_rest, hrest_card, Finset.card_erase_add_one hHstar_mem]
  have hq_disj_rest : ∀ H ∈ rest, Disjoint q.toSubgraph.edgeSet H.edgeSet := by
    intro H hH
    rcases Finset.mem_image.mp hH with ⟨⟨H', hH'⟩, _, rfl⟩
    have ⟨hne, hmem⟩ := Finset.mem_erase.mp hH'
    have hdisj' : Disjoint Hstar.edgeSet H'.edgeSet := hDec'.1 hHstar_mem hmem hne.symm
    rw [Set.disjoint_left]
    intro e heq heH
    rw [hq_edgeSet] at heq
    rw [liftSubgraphAvoiding_edgeSet] at heH
    rcases heH with ⟨e₀, he₀, rfl⟩
    rcases heq with h1 | h2 | ⟨e₁, ⟨he₁, _⟩, heq1⟩
    · induction e₀ using Sym2.ind with | _ x y =>
      have hw_in : w ∈ s(x.val, y.val) := by rw [show s(x.val, y.val) = s(a, w) from h1]; simp
      simp only [Sym2.mem_iff] at hw_in
      rcases hw_in with h | h <;> [exact x.property h.symm; exact y.property h.symm]
    · induction e₀ using Sym2.ind with | _ x y =>
      have hw_in : w ∈ s(x.val, y.val) := by rw [show s(x.val, y.val) = s(b, w) from h2]; simp
      simp only [Sym2.mem_iff] at hw_in
      rcases hw_in with h | h <;> [exact x.property h.symm; exact y.property h.symm]
    · have : e₁ = e₀ := sym2_map_injective Subtype.val_injective heq1
      subst this
      exact Set.disjoint_left.mp hdisj' (hHstar_eq ▸ he₁) he₀
  refine ⟨D, ?_, ⟨?_, ?_⟩, hD_card, ?_, ?_⟩
  · intro H hH
    rcases Finset.mem_insert.mp hH with rfl | hR
    · exact ⟨u.val, v.val, q, hq_path, rfl⟩
    · rcases Finset.mem_image.mp hR with ⟨⟨H', hH'⟩, _, rfl⟩
      exact isPathSubgraph_liftSubgraphAvoiding (hP' H' (Finset.mem_of_mem_erase hH')) _
  · intro H₁ hH₁ H₂ hH₂ hne
    simp only [D, Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hH₁ hH₂
    rcases hH₁ with rfl | h1 <;> rcases hH₂ with rfl | h2
    · exact absurd rfl hne
    · exact hq_disj_rest H₂ h2
    · exact (hq_disj_rest H₁ h1).symm
    · rcases Finset.mem_image.mp h1 with ⟨⟨K₁, hK₁⟩, _, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨⟨K₂, hK₂⟩, _, rfl⟩
      have hKne : K₁ ≠ K₂ := fun h => hne ((liftSubgraphAvoiding_eq_iff _ _).mpr h)
      change Disjoint (liftSubgraphAvoiding K₁ _).edgeSet (liftSubgraphAvoiding K₂ _).edgeSet
      rw [liftSubgraphAvoiding_edgeSet, liftSubgraphAvoiding_edgeSet]
      exact Set.disjoint_image_of_injective (sym2_map_injective Subtype.val_injective)
        (hDec'.1 (Finset.mem_of_mem_erase hK₁) (Finset.mem_of_mem_erase hK₂) hKne)
  · ext e
    simp only [D, Set.mem_iUnion, Finset.mem_insert, exists_prop]
    constructor
    · rintro ⟨H, rfl | hR, he⟩
      · induction e using Sym2.ind with | _ x y => exact q.toSubgraph.adj_sub he
      · rcases Finset.mem_image.mp hR with ⟨⟨H', hH'⟩, _, rfl⟩
        induction e using Sym2.ind with | _ x y =>
        exact (liftSubgraphAvoiding H' (hav_other H' hH')).adj_sub he
    · intro heG
      induction e using Sym2.ind with | _ x y =>
      by_cases hxw : x = w
      · subst x
        rcases hdeg2 y heG with rfl | rfl
        · exact ⟨q.toSubgraph, Or.inl rfl, by rw [hq_edgeSet, Sym2.eq_swap]; exact Set.mem_insert _ _⟩
        · exact ⟨q.toSubgraph, Or.inl rfl, by
            rw [hq_edgeSet]; exact Or.inr (Or.inl Sym2.eq_swap)⟩
      · by_cases hyw : y = w
        · subst y
          rcases hdeg2 x heG.symm with rfl | rfl
          · exact ⟨q.toSubgraph, Or.inl rfl, by rw [hq_edgeSet]; exact Set.mem_insert _ _⟩
          · exact ⟨q.toSubgraph, Or.inl rfl, by rw [hq_edgeSet]; exact Or.inr (Or.inl rfl)⟩
        · have heG' : s((⟨x, hxw⟩ : {z : V // z ≠ w}), ⟨y, hyw⟩) ∈ G'.edgeSet := Or.inl heG
          have hne_ab : s((⟨x, hxw⟩ : {z : V // z ≠ w}), ⟨y, hyw⟩) ≠ s(a', b') := by
            intro heq
            simp only [a', b', Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk,
              Subtype.mk.injEq] at heq
            rcases heq with ⟨hx, hy⟩ | ⟨hx, hy⟩
            · subst hx; subst hy; exact hnab heG
            · subst hx; subst hy; exact hnab heG.symm
          rw [← hDec'.2] at heG'
          rcases Set.mem_iUnion₂.mp heG' with ⟨K, hK, heK⟩
          by_cases hKs : K = Hstar
          · subst hKs
            refine ⟨q.toSubgraph, Or.inl rfl, ?_⟩
            rw [hq_edgeSet]
            exact Or.inr (Or.inr ⟨s(⟨x, hxw⟩, ⟨y, hyw⟩), ⟨hHstar_eq ▸ heK, hne_ab⟩, rfl⟩)
          · have hKe : K ∈ D'.erase Hstar := Finset.mem_erase.mpr ⟨hKs, hK⟩
            refine ⟨liftSubgraphAvoiding K (hav_other K hKe), Or.inr ?_, ?_⟩
            · exact Finset.mem_image.mpr ⟨⟨K, hKe⟩, Finset.mem_attach _ _, rfl⟩
            · rw [liftSubgraphAvoiding_edgeSet]
              exact ⟨s(⟨x, hxw⟩, ⟨y, hyw⟩), heK, rfl⟩
  · intro H hH
    rcases Finset.mem_insert.mp hH with rfl | hR
    · right
      rw [card_incEdges_of_isPath_eq hq_path huv_val w]
      have hwu : w ≠ u.val := u.property.symm
      have hwv : w ≠ v.val := v.property.symm
      simp [hwu, hwv, hw_q]
    · left
      rcases Finset.mem_image.mp hR with ⟨⟨H', hH'⟩, _, rfl⟩
      exact incEdges_liftSubgraphAvoiding_w H' (hav_other H' hH')
  · intro x
    have hq_deg : (incEdges q.toSubgraph x.val).card = (incEdges Hstar x).card := by
      rw [hHstar_eq, card_incEdges_of_isPath_eq hq_path huv_val x.val,
          card_incEdges_of_isPath_eq hp huv x]
      simp only [Subtype.val_injective.eq_iff, hq_sup_iff x]
      by_cases h1 : x = u ∨ x = v <;> by_cases h2 : x ∈ p.support <;> simp [h1, h2]
    have hfilt_rest :
        (rest.filter (fun H => (incEdges H x.val).card = 1)).card =
          ((D'.erase Hstar).filter (fun H' => (incEdges H' x).card = 1)).card := by
      refine (Finset.card_bij
        (fun H' hH' => liftSubgraphAvoiding H' (hav_other H' (Finset.mem_filter.mp hH').1))
        ?_ ?_ ?_).symm
      · intro H' hH'
        have ⟨hHe, hdeg1⟩ := Finset.mem_filter.mp hH'
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_image.mpr ⟨⟨H', hHe⟩, Finset.mem_attach _ _, rfl⟩, ?_⟩
        rw [incEdges_liftSubgraphAvoiding_eq]; exact hdeg1
      · intro H₁ _ H₂ _ hEq
        exact (liftSubgraphAvoiding_eq_iff _ _).mp hEq
      · intro H hH
        have ⟨hHR, hdeg1⟩ := Finset.mem_filter.mp hH
        rcases Finset.mem_image.mp hHR with ⟨⟨H', hH'⟩, _, rfl⟩
        refine ⟨H', Finset.mem_filter.mpr ⟨hH', ?_⟩, rfl⟩
        rw [← incEdges_liftSubgraphAvoiding_eq H' (hav_other H' hH') x]; exact hdeg1
    have hfe : (D'.erase Hstar).filter (fun H' => (incEdges H' x).card = 1) =
        (D'.filter (fun H' => (incEdges H' x).card = 1)).erase Hstar := by
      ext H; simp only [Finset.mem_filter, Finset.mem_erase]; tauto
    by_cases h1 : (incEdges Hstar x).card = 1
    · have hq1 : (incEdges q.toSubgraph x.val).card = 1 := hq_deg.trans h1
      rw [Finset.filter_insert, if_pos hq1, Finset.card_insert_of_notMem
        (fun hm => hq_not_rest (Finset.mem_filter.mp hm).1), hfilt_rest, hfe]
      have hmem1 : Hstar ∈ D'.filter (fun H' => (incEdges H' x).card = 1) :=
        Finset.mem_filter.mpr ⟨hHstar_mem, h1⟩
      exact Finset.card_erase_add_one hmem1
    · have hq1 : (incEdges q.toSubgraph x.val).card ≠ 1 := by rwa [hq_deg]
      rw [Finset.filter_insert, if_neg hq1, hfilt_rest, hfe]
      have hnmem1 : Hstar ∉ D'.filter (fun H' => (incEdges H' x).card = 1) :=
        fun hm => h1 (Finset.mem_filter.mp hm).2
      rw [Finset.erase_eq_of_notMem hnmem1]

/-- **Split Decomposition Lift (`split_deg2_decomp`):**
Given ANY path decomposition `D'` of `G' = contractDeg2 G w a b` (where `¬G.Adj a b` and
`w` has degree 2 with neighbors `a, b`), splitting the unique path containing `s(a', b')` at `w`
yields a valid path decomposition `D` of `G` with:
- `D.card = D'.card + 1`,
- exactly 2 paths in `D` have `w` as a degree-1 endpoint (`e_w(D) = 2`),
- and `D` preserves the degree-1 endpoint count at every `v ≠ w`! -/
theorem split_deg2_decomp {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {w a b : V}
    {haw : a ≠ w} {hbw : b ≠ w} {hab : a ≠ b}
    (hwa : G.Adj w a) (hwb : G.Adj w b) (hnab : ¬G.Adj a b)
    (hdeg2 : ∀ z : V, G.Adj w z → z = a ∨ z = b)
    {D' : Finset (contractDeg2 G w a b haw hbw hab).Subgraph}
    (hP' : ∀ H ∈ D', Erdos583.IsPathSubgraph H)
    (hDec' : IsDecomposition (contractDeg2 G w a b haw hbw hab) D') :
    ∃ D : Finset G.Subgraph,
      (∀ H ∈ D, Erdos583.IsPathSubgraph H) ∧
      IsDecomposition G D ∧
      D.card = D'.card + 1 ∧
      (D.filter (fun H => (incEdges H w).card = 1)).card = 2 ∧
      (∀ x : {z : V // z ≠ w},
        (D.filter (fun H => (incEdges H x.val).card = 1)).card =
          (D'.filter (fun H' => (incEdges H' x).card = 1)).card) := by
  classical
  let G' := contractDeg2 G w a b haw hbw hab
  let a' : {x : V // x ≠ w} := ⟨a, haw⟩
  let b' : {x : V // x ≠ w} := ⟨b, hbw⟩
  have he_in_G' : s(a', b') ∈ G'.edgeSet := Or.inr rfl
  rw [← hDec'.2] at he_in_G'
  rcases Set.mem_iUnion₂.mp he_in_G' with ⟨Hstar, hHstar_mem, hHstar_e⟩
  have hav_other : ∀ H' ∈ D'.erase Hstar, s(a', b') ∉ H'.edgeSet := by
    intro H' hH' he'
    have ⟨hne, hmem⟩ := Finset.mem_erase.mp hH'
    exact Set.disjoint_left.mp (hDec'.1 hmem hHstar_mem hne) he' hHstar_e
  rcases hP' Hstar hHstar_mem with ⟨u, v, p, hp, hHstar_eq⟩
  have he_p : s(a', b') ∈ p.edges := by
    rw [← Walk.mem_edges_toSubgraph, ← hHstar_eq]; exact hHstar_e
  have huv : u ≠ v := by
    intro heq; subst heq
    have hnil : p = Walk.nil := by
      cases p with
      | nil => rfl
      | cons h p' => exact absurd (Walk.end_mem_support p') ((Walk.cons_isPath_iff h p').mp hp).2
    subst hnil; simp at he_p
  obtain ⟨qL, qR, hqL_path, hqR_path, hqL_non, hqLR_disj, hqLR_union⟩ :=
    split_path_edge hwa hwb p hp he_p
  have hqL_ne_qR : qL.toSubgraph ≠ qR.toSubgraph := by
    intro heq
    rcases hqL_non with ⟨e, he⟩
    exact Set.disjoint_left.mp hqLR_disj he (heq ▸ he)
  let rest : Finset G.Subgraph :=
    (D'.erase Hstar).attach.image (fun H' => liftSubgraphAvoiding H'.val (hav_other H'.val H'.property))
  have hnot_rest_of_inc_w : ∀ H : G.Subgraph, (incEdges H w).card = 1 → H ∉ rest := by
    intro H h1 hmem
    rcases Finset.mem_image.mp hmem with ⟨⟨H', hH'⟩, _, hEq⟩
    have h0 := incEdges_liftSubgraphAvoiding_w H' (hav_other H' hH')
    rw [hEq, h1] at h0
    exact Nat.one_ne_zero h0
  have hqL_w : (incEdges qL.toSubgraph w).card = 1 := by
    rw [card_incEdges_of_isPath_eq hqL_path u.property w]
    simp
  have hqR_w : (incEdges qR.toSubgraph w).card = 1 := by
    rw [card_incEdges_of_isPath_eq hqR_path v.property.symm w]
    simp
  have hqL_not_rest : qL.toSubgraph ∉ rest := hnot_rest_of_inc_w _ hqL_w
  have hqR_not_rest : qR.toSubgraph ∉ rest := hnot_rest_of_inc_w _ hqR_w
  let D : Finset G.Subgraph := insert qL.toSubgraph (insert qR.toSubgraph rest)
  have hrest_card : rest.card = (D'.erase Hstar).card := by
    rw [Finset.card_image_of_injective, Finset.card_attach]
    intro ⟨H₁, h₁⟩ ⟨H₂, h₂⟩ hEq
    exact Subtype.ext ((liftSubgraphAvoiding_eq_iff _ _).mp hEq)
  have hD_card : D.card = D'.card + 1 := by
    rw [Finset.card_insert_of_notMem (by simp [hqL_ne_qR, hqL_not_rest]),
        Finset.card_insert_of_notMem hqR_not_rest, hrest_card,
        Finset.card_erase_add_one hHstar_mem]
  have hqLR_disj_rest : ∀ H ∈ rest,
      Disjoint (qL.toSubgraph.edgeSet ∪ qR.toSubgraph.edgeSet) H.edgeSet := by
    intro H hH
    rcases Finset.mem_image.mp hH with ⟨⟨H', hH'⟩, _, rfl⟩
    have ⟨hne, hmem⟩ := Finset.mem_erase.mp hH'
    have hdisj' : Disjoint Hstar.edgeSet H'.edgeSet := hDec'.1 hHstar_mem hmem hne.symm
    rw [hqLR_union, liftSubgraphAvoiding_edgeSet, Set.disjoint_left]
    rintro e heq ⟨e₀, he₀, rfl⟩
    rcases heq with h1 | h2 | ⟨e₁, ⟨he₁, _⟩, heq1⟩
    · induction e₀ using Sym2.ind with | _ x y =>
      have hw_in : w ∈ s(x.val, y.val) := by rw [show s(x.val, y.val) = s(a, w) from h1]; simp
      simp only [Sym2.mem_iff] at hw_in
      rcases hw_in with h | h <;> [exact x.property h.symm; exact y.property h.symm]
    · induction e₀ using Sym2.ind with | _ x y =>
      have hw_in : w ∈ s(x.val, y.val) := by rw [show s(x.val, y.val) = s(b, w) from h2]; simp
      simp only [Sym2.mem_iff] at hw_in
      rcases hw_in with h | h <;> [exact x.property h.symm; exact y.property h.symm]
    · have : e₁ = e₀ := sym2_map_injective Subtype.val_injective heq1
      subst this
      exact Set.disjoint_left.mp hdisj' (hHstar_eq ▸ he₁) he₀
  refine ⟨D, ?_, ⟨?_, ?_⟩, hD_card, ?_, ?_⟩
  · intro H hH
    rcases Finset.mem_insert.mp hH with rfl | hH
    · exact ⟨u.val, w, qL, hqL_path, rfl⟩
    · rcases Finset.mem_insert.mp hH with rfl | hR
      · exact ⟨w, v.val, qR, hqR_path, rfl⟩
      · rcases Finset.mem_image.mp hR with ⟨⟨H', hH'⟩, _, rfl⟩
        exact isPathSubgraph_liftSubgraphAvoiding (hP' H' (Finset.mem_of_mem_erase hH')) _
  · intro H₁ hH₁ H₂ hH₂ hne
    simp only [D, Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hH₁ hH₂
    rcases hH₁ with rfl | rfl | h1 <;> rcases hH₂ with rfl | rfl | h2
    · exact absurd rfl hne
    · exact hqLR_disj
    · exact (hqLR_disj_rest H₂ h2).mono_left Set.subset_union_left
    · exact hqLR_disj.symm
    · exact absurd rfl hne
    · exact (hqLR_disj_rest H₂ h2).mono_left Set.subset_union_right
    · exact (hqLR_disj_rest H₁ h1).symm.mono_right Set.subset_union_left
    · exact (hqLR_disj_rest H₁ h1).symm.mono_right Set.subset_union_right
    · rcases Finset.mem_image.mp h1 with ⟨⟨K₁, hK₁⟩, _, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨⟨K₂, hK₂⟩, _, rfl⟩
      have hKne : K₁ ≠ K₂ := fun h => hne ((liftSubgraphAvoiding_eq_iff _ _).mpr h)
      change Disjoint (liftSubgraphAvoiding K₁ _).edgeSet (liftSubgraphAvoiding K₂ _).edgeSet
      rw [liftSubgraphAvoiding_edgeSet, liftSubgraphAvoiding_edgeSet]
      exact Set.disjoint_image_of_injective (sym2_map_injective Subtype.val_injective)
        (hDec'.1 (Finset.mem_of_mem_erase hK₁) (Finset.mem_of_mem_erase hK₂) hKne)
  · ext e
    simp only [D, Set.mem_iUnion, Finset.mem_insert, exists_prop]
    constructor
    · rintro ⟨H, rfl | rfl | hR, he⟩
      · induction e using Sym2.ind with | _ x y => exact qL.toSubgraph.adj_sub he
      · induction e using Sym2.ind with | _ x y => exact qR.toSubgraph.adj_sub he
      · rcases Finset.mem_image.mp hR with ⟨⟨H', hH'⟩, _, rfl⟩
        induction e using Sym2.ind with | _ x y =>
        exact (liftSubgraphAvoiding H' (hav_other H' hH')).adj_sub he
    · intro heG
      have hmemLR : ∀ e', e' ∈ insert s(a, w) (insert s(b, w)
          (Sym2.map Subtype.val '' (p.toSubgraph.edgeSet \ {s(a', b')}))) →
          ∃ H, (H = qL.toSubgraph ∨ H = qR.toSubgraph ∨ H ∈ rest) ∧ e' ∈ H.edgeSet := by
        intro e' he'
        rw [← hqLR_union] at he'
        rcases he' with hL | hR
        · exact ⟨qL.toSubgraph, Or.inl rfl, hL⟩
        · exact ⟨qR.toSubgraph, Or.inr (Or.inl rfl), hR⟩
      induction e using Sym2.ind with | _ x y =>
      by_cases hxw : x = w
      · subst x
        rcases hdeg2 y heG with rfl | rfl
        · exact hmemLR _ (by rw [Sym2.eq_swap]; exact Set.mem_insert _ _)
        · exact hmemLR _ (Or.inr (Or.inl Sym2.eq_swap))
      · by_cases hyw : y = w
        · subst y
          rcases hdeg2 x heG.symm with rfl | rfl
          · exact hmemLR _ (Set.mem_insert _ _)
          · exact hmemLR _ (Or.inr (Or.inl rfl))
        · have heG' : s((⟨x, hxw⟩ : {z : V // z ≠ w}), ⟨y, hyw⟩) ∈ G'.edgeSet := Or.inl heG
          have hne_ab : s((⟨x, hxw⟩ : {z : V // z ≠ w}), ⟨y, hyw⟩) ≠ s(a', b') := by
            intro heq
            simp only [a', b', Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk,
              Subtype.mk.injEq] at heq
            rcases heq with ⟨hx, hy⟩ | ⟨hx, hy⟩
            · subst hx; subst hy; exact hnab heG
            · subst hx; subst hy; exact hnab heG.symm
          rw [← hDec'.2] at heG'
          rcases Set.mem_iUnion₂.mp heG' with ⟨K, hK, heK⟩
          by_cases hKs : K = Hstar
          · subst hKs
            exact hmemLR _ (Or.inr (Or.inr ⟨s(⟨x, hxw⟩, ⟨y, hyw⟩), ⟨hHstar_eq ▸ heK, hne_ab⟩, rfl⟩))
          · have hKe : K ∈ D'.erase Hstar := Finset.mem_erase.mpr ⟨hKs, hK⟩
            refine ⟨liftSubgraphAvoiding K (hav_other K hKe), Or.inr (Or.inr ?_), ?_⟩
            · exact Finset.mem_image.mpr ⟨⟨K, hKe⟩, Finset.mem_attach _ _, rfl⟩
            · rw [liftSubgraphAvoiding_edgeSet]
              exact ⟨s(⟨x, hxw⟩, ⟨y, hyw⟩), heK, rfl⟩
  · have hrest_w0 : rest.filter (fun H => (incEdges H w).card = 1) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro H hH
      have ⟨hHR, h1⟩ := Finset.mem_filter.mp hH
      exact hnot_rest_of_inc_w H h1 hHR
    rw [Finset.filter_insert, if_pos hqL_w, Finset.filter_insert, if_pos hqR_w, hrest_w0]
    simp [hqL_ne_qR]
  · intro x
    have hfilt_rest :
        (rest.filter (fun H => (incEdges H x.val).card = 1)).card =
          ((D'.erase Hstar).filter (fun H' => (incEdges H' x).card = 1)).card := by
      refine (Finset.card_bij
        (fun H' hH' => liftSubgraphAvoiding H' (hav_other H' (Finset.mem_filter.mp hH').1))
        ?_ ?_ ?_).symm
      · intro H' hH'
        have ⟨hHe, hdeg1⟩ := Finset.mem_filter.mp hH'
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_image.mpr ⟨⟨H', hHe⟩, Finset.mem_attach _ _, rfl⟩, ?_⟩
        rw [incEdges_liftSubgraphAvoiding_eq]; exact hdeg1
      · intro H₁ _ H₂ _ hEq
        exact (liftSubgraphAvoiding_eq_iff _ _).mp hEq
      · intro H hH
        have ⟨hHR, hdeg1⟩ := Finset.mem_filter.mp hH
        rcases Finset.mem_image.mp hHR with ⟨⟨H', hH'⟩, _, rfl⟩
        refine ⟨H', Finset.mem_filter.mpr ⟨hH', ?_⟩, rfl⟩
        rw [← incEdges_liftSubgraphAvoiding_eq H' (hav_other H' hH') x]; exact hdeg1
    have hqL_1 : (incEdges qL.toSubgraph x.val).card = 1 ↔ x = u := by
      rw [card_incEdges_of_isPath_eq hqL_path u.property x.val]
      have hxw : x.val ≠ w := x.property
      by_cases hxu : x = u
      · subst hxu; simp
      · have hne : x.val ≠ u.val := Subtype.val_injective.ne hxu
        by_cases hsup : x.val ∈ qL.support <;> simp [hne, hxw, hsup, hxu]
    have hqR_1 : (incEdges qR.toSubgraph x.val).card = 1 ↔ x = v := by
      rw [card_incEdges_of_isPath_eq hqR_path v.property.symm x.val]
      have hxw : x.val ≠ w := x.property
      by_cases hxv : x = v
      · subst hxv; simp
      · have hne : x.val ≠ v.val := Subtype.val_injective.ne hxv
        by_cases hsup : x.val ∈ qR.support <;> simp [hne, hxw, hsup, hxv]
    have hHs_1 : (incEdges Hstar x).card = 1 ↔ x = u ∨ x = v := by
      rw [hHstar_eq, card_incEdges_of_isPath_eq hp huv x]
      by_cases h : x = u ∨ x = v
      · simp [h]
      · by_cases hsup : x ∈ p.support <;> simp [h, hsup]
    have hfe : (D'.erase Hstar).filter (fun H' => (incEdges H' x).card = 1) =
        (D'.filter (fun H' => (incEdges H' x).card = 1)).erase Hstar := by
      ext H; simp only [Finset.mem_filter, Finset.mem_erase]; tauto
    by_cases hxu : x = u
    · have hxv : x ≠ v := hxu ▸ huv
      have h1L : (incEdges qL.toSubgraph x.val).card = 1 := hqL_1.mpr hxu
      have h1R : (incEdges qR.toSubgraph x.val).card ≠ 1 := fun h => hxv (hqR_1.mp h)
      have h1H : (incEdges Hstar x).card = 1 := hHs_1.mpr (Or.inl hxu)
      rw [Finset.filter_insert, if_pos h1L, Finset.filter_insert, if_neg h1R,
          Finset.card_insert_of_notMem (fun hm => hqL_not_rest (Finset.mem_filter.mp hm).1),
          hfilt_rest, hfe]
      exact Finset.card_erase_add_one (Finset.mem_filter.mpr ⟨hHstar_mem, h1H⟩)
    · by_cases hxv : x = v
      · have h1L : (incEdges qL.toSubgraph x.val).card ≠ 1 := fun h => hxu (hqL_1.mp h)
        have h1R : (incEdges qR.toSubgraph x.val).card = 1 := hqR_1.mpr hxv
        have h1H : (incEdges Hstar x).card = 1 := hHs_1.mpr (Or.inr hxv)
        rw [Finset.filter_insert, if_neg h1L, Finset.filter_insert, if_pos h1R,
            Finset.card_insert_of_notMem (fun hm => hqR_not_rest (Finset.mem_filter.mp hm).1),
            hfilt_rest, hfe]
        exact Finset.card_erase_add_one (Finset.mem_filter.mpr ⟨hHstar_mem, h1H⟩)
      · have h1L : (incEdges qL.toSubgraph x.val).card ≠ 1 := fun h => hxu (hqL_1.mp h)
        have h1R : (incEdges qR.toSubgraph x.val).card ≠ 1 := fun h => hxv (hqR_1.mp h)
        have h1H : (incEdges Hstar x).card ≠ 1 := fun h => (hHs_1.mp h).elim hxu hxv
        have hnmem1 : Hstar ∉ D'.filter (fun H' => (incEdges H' x).card = 1) :=
          fun hm => h1H (Finset.mem_filter.mp hm).2
        rw [Finset.filter_insert, if_neg h1L, Finset.filter_insert, if_neg h1R, hfilt_rest, hfe,
            Finset.erase_eq_of_notMem hnmem1]

/-! ## 4. Even-Order Non-Triangle Degree-2 Elimination & Minimal Counterexample Corollaries -/

/-- Helper: extract the two distinct neighbors of a degree-2 vertex. -/
lemma exists_two_neighbors_of_deg_two {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {w : V} (hdeg : G.degree w = 2) :
    ∃ a b : V, a ≠ w ∧ b ≠ w ∧ a ≠ b ∧ G.Adj w a ∧ G.Adj w b ∧
      ∀ z : V, G.Adj w z → z = a ∨ z = b := by
  have hcard : (G.neighborFinset w).card = 2 := by rwa [G.card_neighborFinset_eq_degree]
  rcases Finset.card_eq_two.mp hcard with ⟨a, b, hab, hset⟩
  have hwa : G.Adj w a := (mem_neighborFinset G w a).mp (hset ▸ Finset.mem_insert_self a {b})
  have hwb : G.Adj w b := (mem_neighborFinset G w b).mp
    (hset ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
  refine ⟨a, b, hwa.ne.symm, hwb.ne.symm, hab, hwa, hwb, ?_⟩
  intro z hz
  have hmem : z ∈ G.neighborFinset w := (mem_neighborFinset G w z).mpr hz
  rw [hset] at hmem
  simpa using hmem

/-- **Even-Order Non-Triangle Degree-2 Reduction:**
If `G` is connected on EVEN order `n = 2k` with a degree-2 vertex `w` whose two neighbors `a, b`
are non-adjacent (`¬G.Adj a b`), and `G' = contractDeg2 G w a b` (on `2k - 1` vertices) admits a
path decomposition of size `≤ ⌈(n - 1)/2⌉`, then `G` admits a path decomposition of size `≤ ⌈n/2⌉`! -/
theorem even_order_non_triangle_deg2_reduces {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (_hG : G.Connected)
    (heven : Even (Fintype.card V))
    (w a b : V) (haw : a ≠ w) (hbw : b ≠ w) (hab : a ≠ b)
    (hwa : G.Adj w a) (hwb : G.Adj w b) (hnab : ¬G.Adj a b)
    (hdeg2 : ∀ z : V, G.Adj w z → z = a ∨ z = b)
    (hIH' : HasPathDecomp (contractDeg2 G w a b haw hbw hab)
      ((Fintype.card {x : V // x ≠ w} + 1) / 2)) :
    HasPathDecomp G ((Fintype.card V + 1) / 2) := by
  classical
  obtain ⟨D', hP', hDec', hCard'⟩ := hIH'
  obtain ⟨D, hP, hDec, hCard_eq, _, _⟩ := subdivide_deg2_decomp hwa hwb hnab hdeg2 hP' hDec'
  have hcard_sub : Fintype.card {x : V // x ≠ w} = Fintype.card V - 1 := card_subtype_ne w
  have hge2 : 2 ≤ Fintype.card V := by
    have : ({w, a} : Finset V).card ≤ Fintype.card V := Finset.card_le_univ _
    rw [Finset.card_pair haw.symm] at this
    exact this
  have hceil_eq : (Fintype.card {x : V // x ≠ w} + 1) / 2 = (Fintype.card V + 1) / 2 := by
    rcases heven with ⟨k, hk⟩
    rw [hcard_sub]
    omega
  exact ⟨D, hP, hDec, hCard_eq.trans_le (hceil_eq ▸ hCard')⟩

/-- **Minimal Counterexample Degree-2 Triangle Theorem (ALL `n`, even OR odd!):**
In ANY vertex-minimal counterexample `G` to Erdős 583 (of ANY order `n`), every degree-2 vertex `w`
with distinct neighbors `a, b` MUST lie in a triangle (`G.Adj a b`)! -/
theorem minimal_ce_deg2_in_triangle {V : Type u} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.Connected)
    (hce : ¬HasPathDecomp G ((Fintype.card V + 1) / 2))
    (hIH : ∀ (m : ℕ), m < Fintype.card V → ∀ (H : SimpleGraph (Fin m)), H.Connected →
      HasPathDecomp H ((m + 1) / 2))
    (w : V) (hdeg : G.degree w = 2)
    (a b : V) (hwa : G.Adj w a) (hwb : G.Adj w b) (hab : a ≠ b) :
    G.Adj a b := by
  classical
  by_contra hnab
  have hn3 : 3 ≤ Fintype.card V := by
    have hcard : ({w, a, b} : Finset V).card ≤ Fintype.card V := Finset.card_le_univ _
    have h3 : ({w, a, b} : Finset V).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hwa.ne, hwb.ne]), Finset.card_pair hab]
    omega
  rcases Nat.even_or_odd (Fintype.card V) with heven | hodd
  · obtain ⟨a₀, b₀, _, _, _, _, _, hdeg2₀⟩ := exists_two_neighbors_of_deg_two G hdeg
    have hdeg2 : ∀ z : V, G.Adj w z → z = a ∨ z = b := by
      intro z hz
      have ha_in := hdeg2₀ a hwa
      have hb_in := hdeg2₀ b hwb
      have hz_in := hdeg2₀ z hz
      rcases ha_in with rfl | rfl <;> rcases hb_in with rfl | rfl
      · exact absurd rfl hab
      · exact hz_in
      · exact hz_in.symm
      · exact absurd rfl hab
    let G' := contractDeg2 G w a b hwa.ne.symm hwb.ne.symm hab
    have hG'_conn : G'.Connected :=
      connected_contractDeg2 G hG w a b hwa.ne.symm hwb.ne.symm hab hdeg2
    have hlt : Fintype.card {x : V // x ≠ w} < Fintype.card V := by
      rw [card_subtype_ne w]; omega
    have hIH' : HasPathDecomp G' ((Fintype.card {x : V // x ≠ w} + 1) / 2) :=
      hasPathDecomp_of_ih G' hG'_conn hlt hIH
    exact hce (even_order_non_triangle_deg2_reduces G hG heven w a b
      hwa.ne.symm hwb.ne.symm hab hwa hwb hnab hdeg2 hIH')
  · exact hce (odd_order_deg_le_two_reduces G hG hodd hn3 w (le_of_eq hdeg) hIH)

/-- **Corollary:** No vertex-minimal counterexample to Erdős 583 that is triangle-free can have
ANY vertex of degree 2 (for ALL `n`, even OR odd). -/
theorem minimal_ce_triangle_free_ne_deg_two {V : Type u} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.Connected)
    (hce : ¬HasPathDecomp G ((Fintype.card V + 1) / 2))
    (hIH : ∀ (m : ℕ), m < Fintype.card V → ∀ (H : SimpleGraph (Fin m)), H.Connected →
      HasPathDecomp H ((m + 1) / 2))
    (htf : ∀ x y z : V, G.Adj x y → G.Adj y z → ¬G.Adj x z)
    (w : V) :
    G.degree w ≠ 2 := by
  classical
  intro hdeg
  obtain ⟨a, b, _, _, hab, hwa, hwb, _⟩ := exists_two_neighbors_of_deg_two G hdeg
  exact htf a w b hwa.symm hwb (minimal_ce_deg2_in_triangle G hG hce hIH w hdeg a b hwa hwb hab)

/-- **Corollary:** Every triangle-free vertex-minimal counterexample with `δ(G) ≥ 2` (or of odd
order) has `δ(G) ≥ 3`! -/
theorem minimal_ce_triangle_free_min_deg_ge_three {V : Type u} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.Connected)
    (hce : ¬HasPathDecomp G ((Fintype.card V + 1) / 2))
    (hIH : ∀ (m : ℕ), m < Fintype.card V → ∀ (H : SimpleGraph (Fin m)), H.Connected →
      HasPathDecomp H ((m + 1) / 2))
    (htf : ∀ x y z : V, G.Adj x y → G.Adj y z → ¬G.Adj x z)
    (hmin2 : (∀ v : V, 2 ≤ G.degree v) ∨ (Odd (Fintype.card V) ∧ 3 ≤ Fintype.card V))
    (w : V) :
    3 ≤ G.degree w := by
  rcases hmin2 with h2 | ⟨hodd, hn3⟩
  · have hne2 := minimal_ce_triangle_free_ne_deg_two G hG hce hIH htf w
    have := h2 w
    omega
  · by_contra hlt
    exact hce (odd_order_deg_le_two_reduces G hG hodd hn3 w (by omega) hIH)

/-! ## 5. Unconditional Series-Contraction Closure of Coworker 5's `PTree` (for `y ≠ w`) -/

/-- Exact copy of Coworker 5's `PathPiece` (from `c5_block_reduction.lean`) for seamless interop. -/
structure PathPiece {V : Type*} (G : SimpleGraph V) where
  fst : V
  snd : V
  walk : G.Walk fst snd
  isPath : walk.IsPath
  ne_ends : fst ≠ snd

/-- Endpoint multiplicity of `v` in a path list `L` (matching `C5BlockReduction.endCount`). -/
def endCount {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (L : List (PathPiece G)) (v : V) : ℕ :=
  L.countP (fun P => decide (v = P.fst ∨ v = P.snd))

lemma endCount_cons {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (P : PathPiece G) (L : List (PathPiece G)) (v : V) :
    endCount (P :: L) v = (if v = P.fst ∨ v = P.snd then 1 else 0) + endCount L v := by
  by_cases h : v = P.fst ∨ v = P.snd <;> simp [endCount, h, Nat.add_comm]

/-- Edge union of a list of path pieces (matching `C5BlockReduction.edgeUnion`). -/
def edgeUnion {V : Type*} {G : SimpleGraph V} (L : List (PathPiece G)) : Set (Sym2 V) :=
  ⋃ P ∈ L, P.walk.toSubgraph.edgeSet

lemma edgeUnion_cons {V : Type*} {G : SimpleGraph V}
    (P : PathPiece G) (L : List (PathPiece G)) :
    edgeUnion (P :: L) = P.walk.toSubgraph.edgeSet ∪ edgeUnion L := by
  ext e; simp [edgeUnion]

/-- Pairwise edge-disjointness of a list of path pieces. -/
def PairwiseEdgeDisj {V : Type*} {G : SimpleGraph V} (L : List (PathPiece G)) : Prop :=
  L.Pairwise (fun P Q => Disjoint P.walk.toSubgraph.edgeSet Q.walk.toSubgraph.edgeSet)

/-- A list of non-trivial simple paths that edge-disjointly partitions `E(G)`. -/
def IsPathListDecomp {V : Type*} (G : SimpleGraph V) (L : List (PathPiece G)) : Prop :=
  PairwiseEdgeDisj L ∧ edgeUnion L = G.edgeSet

/-- Coworker 5's block-cut-tree demand-matching invariant `PTree B` (exact signature!). -/
def PTree {W : Type*} [Fintype W] [DecidableEq W] (B : SimpleGraph W) : Prop :=
  ∀ (y : W) (t : W → ℕ), (∀ v, v ≠ y → t v ≤ 2) →
    ∃ L : List (PathPiece B),
      IsPathListDecomp B L ∧
      (∑ v ∈ Finset.univ.erase y, Nat.dist (endCount L v) (t v)) + 1 ≤ Fintype.card W ∧
      endCount L y + (∑ v ∈ Finset.univ.erase y, Nat.dist (endCount L v) (t v)) ≤
        Fintype.card W + 1

/-- Extract the unique piece `P` containing `e₀` from a pairwise edge-disjoint list. -/
lemma extract_piece_with_edge {W : Type*} {H : SimpleGraph W}
    (L : List (PathPiece H)) (hdisj : PairwiseEdgeDisj L)
    {e₀ : Sym2 W} (he : e₀ ∈ edgeUnion L) :
    ∃ (P : PathPiece H) (L' : List (PathPiece H)),
      e₀ ∈ P.walk.toSubgraph.edgeSet ∧
      PairwiseEdgeDisj L' ∧
      (∀ Q ∈ L', Disjoint P.walk.toSubgraph.edgeSet Q.walk.toSubgraph.edgeSet) ∧
      (∀ Q ∈ L', e₀ ∉ Q.walk.toSubgraph.edgeSet) ∧
      edgeUnion L = P.walk.toSubgraph.edgeSet ∪ edgeUnion L' ∧
      (∀ [DecidableEq W] (v : W), endCount L v = (if v = P.fst ∨ v = P.snd then 1 else 0) + endCount L' v) := by
  induction L with
  | nil => simp [edgeUnion] at he
  | cons Q rest ih =>
    rw [PairwiseEdgeDisj, List.pairwise_cons] at hdisj
    rcases hdisj with ⟨hQ_disj, hrest_disj⟩
    by_cases hQe : e₀ ∈ Q.walk.toSubgraph.edgeSet
    · refine ⟨Q, rest, hQe, hrest_disj, hQ_disj, ?_, ?_, ?_⟩
      · intro R hR hRe
        exact Set.disjoint_left.mp (hQ_disj R hR) hQe hRe
      · exact edgeUnion_cons Q rest
      · intro _ v; exact endCount_cons Q rest v
    · have hre : e₀ ∈ edgeUnion rest := by
        rw [edgeUnion_cons] at he
        exact he.resolve_left hQe
      obtain ⟨P, L', hPe, hL'_disj, hP_disj_L', hnot_L', hunion_rest, hend_rest⟩ :=
        ih hrest_disj hre
      have hP_in_rest : P.walk.toSubgraph.edgeSet ⊆ edgeUnion rest := by
        rw [hunion_rest]; exact Set.subset_union_left
      have hQ_disj_P : Disjoint Q.walk.toSubgraph.edgeSet P.walk.toSubgraph.edgeSet := by
        rw [Set.disjoint_left]
        intro e heQ heP
        have heR : e ∈ edgeUnion rest := hP_in_rest heP
        simp only [edgeUnion, Set.mem_iUnion] at heR
        rcases heR with ⟨R, hR, heR⟩
        exact Set.disjoint_left.mp (hQ_disj R hR) heQ heR
      have hQ_disj_L' : ∀ R ∈ L', Disjoint Q.walk.toSubgraph.edgeSet R.walk.toSubgraph.edgeSet := by
        intro R hR
        rw [Set.disjoint_left]
        intro e heQ heR
        have heU : e ∈ edgeUnion rest := by
          rw [hunion_rest]; exact Or.inr (Set.mem_iUnion₂.mpr ⟨R, hR, heR⟩)
        simp only [edgeUnion, Set.mem_iUnion] at heU
        rcases heU with ⟨S, hS, heS⟩
        exact Set.disjoint_left.mp (hQ_disj S hS) heQ heS
      refine ⟨P, Q :: L', hPe, List.pairwise_cons.mpr ⟨hQ_disj_L', hL'_disj⟩, ?_, ?_, ?_, ?_⟩
      · intro R hR
        rcases List.mem_cons.mp hR with hRQ | hRL
        · rw [hRQ]; exact hQ_disj_P.symm
        · exact hP_disj_L' R hRL
      · intro R hR
        rcases List.mem_cons.mp hR with hRQ | hRL
        · rw [hRQ]; exact hQe
        · exact hnot_L' R hRL
      · rw [edgeUnion_cons, edgeUnion_cons, hunion_rest]
        ext e; simp only [Set.mem_union]; tauto
      · intro _ v
        rw [endCount_cons, endCount_cons, hend_rest v]
        omega

/-- Lift a list of path pieces in `contractDeg2 G w a b` avoiding `s(a', b')` into `G`. -/
def liftListAvoiding {V : Type*} {G : SimpleGraph V} {w a b : V}
    {haw : a ≠ w} {hbw : b ≠ w} {hab : a ≠ b} :
    (L : List (PathPiece (contractDeg2 G w a b haw hbw hab))) →
    (∀ P ∈ L, s(⟨a, haw⟩, ⟨b, hbw⟩) ∉ P.walk.toSubgraph.edgeSet) →
    List (PathPiece G)
  | [], _ => []
  | P :: rest, hav =>
    have havP : s(⟨a, haw⟩, ⟨b, hbw⟩) ∉ P.walk.edges := by
      rw [← Walk.mem_edges_toSubgraph]; exact hav P (List.mem_cons_self ..)
    let P' : PathPiece G :=
      { fst := P.fst.val
        snd := P.snd.val
        walk := liftWalkAvoiding P.walk havP
        isPath := liftWalkAvoiding_isPath P.isPath havP
        ne_ends := Subtype.val_injective.ne P.ne_ends }
    P' :: liftListAvoiding rest (fun Q hQ => hav Q (List.mem_cons_of_mem _ hQ))

lemma liftListAvoiding_edgeUnion {V : Type*} {G : SimpleGraph V} {w a b : V}
    {haw : a ≠ w} {hbw : b ≠ w} {hab : a ≠ b}
    (L : List (PathPiece (contractDeg2 G w a b haw hbw hab)))
    (hav : ∀ P ∈ L, s(⟨a, haw⟩, ⟨b, hbw⟩) ∉ P.walk.toSubgraph.edgeSet) :
    edgeUnion (liftListAvoiding L hav) = Sym2.map Subtype.val '' edgeUnion L := by
  induction L with
  | nil => simp [liftListAvoiding, edgeUnion]
  | cons P rest ih =>
    rw [liftListAvoiding, edgeUnion_cons, edgeUnion_cons, Set.image_union, ih]
    congr 1
    exact liftWalkAvoiding_edgeSet P.walk _

lemma liftListAvoiding_pairwise {V : Type*} {G : SimpleGraph V} {w a b : V}
    {haw : a ≠ w} {hbw : b ≠ w} {hab : a ≠ b}
    (L : List (PathPiece (contractDeg2 G w a b haw hbw hab)))
    (hdisj : PairwiseEdgeDisj L)
    (hav : ∀ P ∈ L, s(⟨a, haw⟩, ⟨b, hbw⟩) ∉ P.walk.toSubgraph.edgeSet) :
    PairwiseEdgeDisj (liftListAvoiding L hav) := by
  induction L with
  | nil => simp [liftListAvoiding, PairwiseEdgeDisj]
  | cons P rest ih =>
    rw [PairwiseEdgeDisj, List.pairwise_cons] at hdisj
    rcases hdisj with ⟨hP_disj, hrest_disj⟩
    rw [liftListAvoiding, PairwiseEdgeDisj, List.pairwise_cons]
    refine ⟨?_, ih hrest_disj _⟩
    intro Q hQ
    rw [Set.disjoint_left]
    intro e heP heQ
    have heU : e ∈ edgeUnion (liftListAvoiding rest _) := Set.mem_iUnion₂.mpr ⟨Q, hQ, heQ⟩
    rw [liftListAvoiding_edgeUnion] at heU
    rw [liftWalkAvoiding_edgeSet] at heP
    rcases heP with ⟨e₁, he₁, rfl⟩
    rcases heU with ⟨e₂, he₂, heq⟩
    have h12 : e₁ = e₂ := sym2_map_injective Subtype.val_injective heq.symm
    subst h12
    simp only [edgeUnion, Set.mem_iUnion] at he₂
    rcases he₂ with ⟨R, hR, heR⟩
    exact Set.disjoint_left.mp (hP_disj R hR) he₁ heR

lemma liftListAvoiding_endCount_val {V : Type*} [DecidableEq V] {G : SimpleGraph V} {w a b : V}
    {haw : a ≠ w} {hbw : b ≠ w} {hab : a ≠ b}
    (L : List (PathPiece (contractDeg2 G w a b haw hbw hab)))
    (hav : ∀ P ∈ L, s(⟨a, haw⟩, ⟨b, hbw⟩) ∉ P.walk.toSubgraph.edgeSet)
    (x : {z : V // z ≠ w}) :
    endCount (liftListAvoiding L hav) x.val = endCount L x := by
  induction L with
  | nil => rfl
  | cons P rest ih =>
    simp only [liftListAvoiding, endCount_cons, ih, Subtype.val_injective.eq_iff]

lemma liftListAvoiding_endCount_w {V : Type*} [DecidableEq V] {G : SimpleGraph V} {w a b : V}
    {haw : a ≠ w} {hbw : b ≠ w} {hab : a ≠ b}
    (L : List (PathPiece (contractDeg2 G w a b haw hbw hab)))
    (hav : ∀ P ∈ L, s(⟨a, haw⟩, ⟨b, hbw⟩) ∉ P.walk.toSubgraph.edgeSet) :
    endCount (liftListAvoiding L hav) w = 0 := by
  induction L with
  | nil => rfl
  | cons P rest ih =>
    simp only [liftListAvoiding, endCount_cons, ih, add_zero]
    have h1 : w ≠ P.fst.val := P.fst.property.symm
    have h2 : w ≠ P.snd.val := P.snd.property.symm
    simp [h1, h2]

/-- Helper: edge union equality for both subdivision and split list lifts. -/
lemma edgeUnion_lift_cover {V : Type*} {G : SimpleGraph V} {w a b : V}
    {haw : a ≠ w} {hbw : b ≠ w} {hab : a ≠ b}
    (hwa : G.Adj w a) (hwb : G.Adj w b) (hnab : ¬G.Adj a b)
    (hdeg2 : ∀ z : V, G.Adj w z → z = a ∨ z = b)
    {E₁ E₂ : Set (Sym2 {x : V // x ≠ w})}
    (hpart : E₁ ∪ E₂ = (contractDeg2 G w a b haw hbw hab).edgeSet)
    (hE₁_sub : E₁ ⊆ (contractDeg2 G w a b haw hbw hab).edgeSet)
    (hE₂_sub : E₂ ⊆ (contractDeg2 G w a b haw hbw hab).edgeSet)
    (hnot₂ : s(⟨a, haw⟩, ⟨b, hbw⟩) ∉ E₂) :
    insert s(a, w) (insert s(b, w) (Sym2.map Subtype.val '' (E₁ \ {s(⟨a, haw⟩, ⟨b, hbw⟩)}))) ∪
      Sym2.map Subtype.val '' E₂ = G.edgeSet := by
  ext e
  simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_image, Set.mem_sdiff, Set.mem_singleton_iff]
  constructor
  · rintro ((rfl | rfl | ⟨e₀, ⟨he₀, hne⟩, rfl⟩) | ⟨e₀, he₀, rfl⟩)
    · exact hwa.symm
    · exact hwb.symm
    · induction e₀ using Sym2.ind with | _ x y =>
      exact (hE₁_sub he₀).resolve_right hne
    · induction e₀ using Sym2.ind with | _ x y =>
      exact (hE₂_sub he₀).resolve_right (fun heq => hnot₂ (heq ▸ he₀))
  · intro heG
    induction e using Sym2.ind with | _ x y =>
    by_cases hxw : x = w
    · subst hxw
      rcases hdeg2 y heG with rfl | rfl
      · exact Or.inl (Or.inl Sym2.eq_swap)
      · exact Or.inl (Or.inr (Or.inl Sym2.eq_swap))
    · by_cases hyw : y = w
      · subst hyw
        rcases hdeg2 x heG.symm with rfl | rfl
        · exact Or.inl (Or.inl rfl)
        · exact Or.inl (Or.inr (Or.inl rfl))
      · have heG' : s((⟨x, hxw⟩ : {z : V // z ≠ w}), ⟨y, hyw⟩) ∈
            (contractDeg2 G w a b haw hbw hab).edgeSet := Or.inl heG
        have hne_ab : s((⟨x, hxw⟩ : {z : V // z ≠ w}), ⟨y, hyw⟩) ≠ s(⟨a, haw⟩, ⟨b, hbw⟩) := by
          intro heq
          simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk, Subtype.mk.injEq] at heq
          rcases heq with ⟨hx, hy⟩ | ⟨hx, hy⟩
          · subst hx; subst hy; exact hnab heG
          · subst hx; subst hy; exact hnab heG.symm
        rw [← hpart] at heG'
        rcases heG' with h1 | h2
        · exact Or.inl (Or.inr (Or.inr ⟨s(⟨x, hxw⟩, ⟨y, hyw⟩), ⟨h1, hne_ab⟩, rfl⟩))
        · exact Or.inr ⟨s(⟨x, hxw⟩, ⟨y, hyw⟩), h2, rfl⟩

/-- **Subdivision List Lift (`subdivide_deg2_list`):**
Lifts any `PathPiece` decomposition `L'` of `contractDeg2 G w a b` to a `PathPiece` decomposition
`L` of `G` with `endCount L w = 0` and `endCount L x.val = endCount L' x` for all `x ≠ w`! -/
theorem subdivide_deg2_list {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {w a b : V}
    {haw : a ≠ w} {hbw : b ≠ w} {hab : a ≠ b}
    (hwa : G.Adj w a) (hwb : G.Adj w b) (hnab : ¬G.Adj a b)
    (hdeg2 : ∀ z : V, G.Adj w z → z = a ∨ z = b)
    {L' : List (PathPiece (contractDeg2 G w a b haw hbw hab))}
    (hL' : IsPathListDecomp (contractDeg2 G w a b haw hbw hab) L') :
    ∃ L : List (PathPiece G),
      IsPathListDecomp G L ∧
      endCount L w = 0 ∧
      ∀ x : {z : V // z ≠ w}, endCount L x.val = endCount L' x := by
  let a' : {x : V // x ≠ w} := ⟨a, haw⟩
  let b' : {x : V // x ≠ w} := ⟨b, hbw⟩
  have he_in : s(a', b') ∈ edgeUnion L' := by rw [hL'.2]; exact Or.inr rfl
  obtain ⟨P, rest', hPe, hrest'_disj, hP_disj_rest', hnot_rest', hunion_eq, hend_eq⟩ :=
    extract_piece_with_edge L' hL'.1 he_in
  have he_edges : s(a', b') ∈ P.walk.edges := by rwa [← Walk.mem_edges_toSubgraph]
  obtain ⟨q, hq_path, _, _, hq_edgeSet⟩ := subdivide_path_edge hwa hwb P.walk P.isPath he_edges
  let Q : PathPiece G :=
    { fst := P.fst.val
      snd := P.snd.val
      walk := q
      isPath := hq_path
      ne_ends := Subtype.val_injective.ne P.ne_ends }
  let L_rest := liftListAvoiding rest' hnot_rest'
  have hQ_disj_rest : ∀ R ∈ L_rest, Disjoint Q.walk.toSubgraph.edgeSet R.walk.toSubgraph.edgeSet := by
    intro R hR
    rw [Set.disjoint_left]
    intro e heQ heR
    have heU : e ∈ edgeUnion L_rest := Set.mem_iUnion₂.mpr ⟨R, hR, heR⟩
    rw [liftListAvoiding_edgeUnion] at heU
    rcases heU with ⟨e₀, he₀, rfl⟩
    change e₀ ∈ edgeUnion rest' at he₀
    rw [show Q.walk.toSubgraph.edgeSet = _ from hq_edgeSet] at heQ
    rcases heQ with h1 | h2 | ⟨e₁, ⟨he₁, _⟩, heq1⟩
    · induction e₀ using Sym2.ind with | _ x y =>
      have hw_in : w ∈ s(x.val, y.val) := by rw [show s(x.val, y.val) = s(a, w) from h1]; simp
      simp only [Sym2.mem_iff] at hw_in
      rcases hw_in with h | h <;> [exact x.property h.symm; exact y.property h.symm]
    · induction e₀ using Sym2.ind with | _ x y =>
      have hw_in : w ∈ s(x.val, y.val) := by rw [show s(x.val, y.val) = s(b, w) from h2]; simp
      simp only [Sym2.mem_iff] at hw_in
      rcases hw_in with h | h <;> [exact x.property h.symm; exact y.property h.symm]
    · have : e₁ = e₀ := sym2_map_injective Subtype.val_injective heq1
      subst this
      simp only [edgeUnion, Set.mem_iUnion] at he₀
      rcases he₀ with ⟨S, hS, heS⟩
      exact Set.disjoint_left.mp (hP_disj_rest' S hS) he₁ heS
  refine ⟨Q :: L_rest, ⟨?_, ?_⟩, ?_, ?_⟩
  · exact List.pairwise_cons.mpr ⟨hQ_disj_rest, liftListAvoiding_pairwise rest' hrest'_disj hnot_rest'⟩
  · have hcov := edgeUnion_lift_cover (haw := haw) (hbw := hbw) (hab := hab) hwa hwb hnab hdeg2
      (E₁ := P.walk.toSubgraph.edgeSet) (E₂ := edgeUnion rest')
      (hunion_eq.symm.trans hL'.2)
      (by rw [← hL'.2, hunion_eq]; exact Set.subset_union_left)
      (by rw [← hL'.2, hunion_eq]; exact Set.subset_union_right)
      (by
        simp only [edgeUnion, Set.mem_iUnion, not_exists]
        exact hnot_rest')
    rw [edgeUnion_cons, show Q.walk.toSubgraph.edgeSet = _ from hq_edgeSet, liftListAvoiding_edgeUnion]
    exact hcov
  · rw [endCount_cons, liftListAvoiding_endCount_w]
    have h1 : w ≠ Q.fst := P.fst.property.symm
    have h2 : w ≠ Q.snd := P.snd.property.symm
    simp [h1, h2]
  · intro x
    rw [endCount_cons, liftListAvoiding_endCount_val, hend_eq x]
    simp [Q, Subtype.val_injective.eq_iff]

/-- **Split List Lift (`split_deg2_list`):**
Lifts any `PathPiece` decomposition `L'` of `contractDeg2 G w a b` to a `PathPiece` decomposition
`L` of `G` with `endCount L w = 2` and `endCount L x.val = endCount L' x` for all `x ≠ w`! -/
theorem split_deg2_list {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {w a b : V}
    {haw : a ≠ w} {hbw : b ≠ w} {hab : a ≠ b}
    (hwa : G.Adj w a) (hwb : G.Adj w b) (hnab : ¬G.Adj a b)
    (hdeg2 : ∀ z : V, G.Adj w z → z = a ∨ z = b)
    {L' : List (PathPiece (contractDeg2 G w a b haw hbw hab))}
    (hL' : IsPathListDecomp (contractDeg2 G w a b haw hbw hab) L') :
    ∃ L : List (PathPiece G),
      IsPathListDecomp G L ∧
      endCount L w = 2 ∧
      ∀ x : {z : V // z ≠ w}, endCount L x.val = endCount L' x := by
  let a' : {x : V // x ≠ w} := ⟨a, haw⟩
  let b' : {x : V // x ≠ w} := ⟨b, hbw⟩
  have he_in : s(a', b') ∈ edgeUnion L' := by rw [hL'.2]; exact Or.inr rfl
  obtain ⟨P, rest', hPe, hrest'_disj, hP_disj_rest', hnot_rest', hunion_eq, hend_eq⟩ :=
    extract_piece_with_edge L' hL'.1 he_in
  have he_edges : s(a', b') ∈ P.walk.edges := by rwa [← Walk.mem_edges_toSubgraph]
  obtain ⟨qL, qR, hqL_path, hqR_path, _, hqLR_disj, hqLR_union⟩ :=
    split_path_edge hwa hwb P.walk P.isPath he_edges
  let QL : PathPiece G :=
    { fst := P.fst.val, snd := w, walk := qL, isPath := hqL_path, ne_ends := P.fst.property }
  let QR : PathPiece G :=
    { fst := w, snd := P.snd.val, walk := qR, isPath := hqR_path, ne_ends := P.snd.property.symm }
  let L_rest := liftListAvoiding rest' hnot_rest'
  have hLR_disj_rest : ∀ R ∈ L_rest,
      Disjoint (qL.toSubgraph.edgeSet ∪ qR.toSubgraph.edgeSet) R.walk.toSubgraph.edgeSet := by
    intro R hR
    rw [Set.disjoint_left]
    intro e heQ heR
    have heU : e ∈ edgeUnion L_rest := Set.mem_iUnion₂.mpr ⟨R, hR, heR⟩
    rw [liftListAvoiding_edgeUnion] at heU
    rcases heU with ⟨e₀, he₀, rfl⟩
    rw [hqLR_union] at heQ
    rcases heQ with h1 | h2 | ⟨e₁, ⟨he₁, _⟩, heq1⟩
    · induction e₀ using Sym2.ind with | _ x y =>
      have hw_in : w ∈ s(x.val, y.val) := by rw [show s(x.val, y.val) = s(a, w) from h1]; simp
      simp only [Sym2.mem_iff] at hw_in
      rcases hw_in with h | h <;> [exact x.property h.symm; exact y.property h.symm]
    · induction e₀ using Sym2.ind with | _ x y =>
      have hw_in : w ∈ s(x.val, y.val) := by rw [show s(x.val, y.val) = s(b, w) from h2]; simp
      simp only [Sym2.mem_iff] at hw_in
      rcases hw_in with h | h <;> [exact x.property h.symm; exact y.property h.symm]
    · have : e₁ = e₀ := sym2_map_injective Subtype.val_injective heq1
      subst this
      simp only [edgeUnion, Set.mem_iUnion] at he₀
      rcases he₀ with ⟨S, hS, heS⟩
      exact Set.disjoint_left.mp (hP_disj_rest' S hS) he₁ heS
  refine ⟨QL :: QR :: L_rest, ⟨?_, ?_⟩, ?_, ?_⟩
  · rw [PairwiseEdgeDisj, List.pairwise_cons, List.pairwise_cons]
    refine ⟨?_, ?_, liftListAvoiding_pairwise rest' hrest'_disj hnot_rest'⟩
    · intro R hR
      rcases List.mem_cons.mp hR with rfl | hRL
      · exact hqLR_disj
      · exact (hLR_disj_rest R hRL).mono_left Set.subset_union_left
    · intro R hR
      exact (hLR_disj_rest R hR).mono_left Set.subset_union_right
  · have hcov := edgeUnion_lift_cover (haw := haw) (hbw := hbw) (hab := hab) hwa hwb hnab hdeg2
      (E₁ := P.walk.toSubgraph.edgeSet) (E₂ := edgeUnion rest')
      (hunion_eq.symm.trans hL'.2)
      (by rw [← hL'.2, hunion_eq]; exact Set.subset_union_left)
      (by rw [← hL'.2, hunion_eq]; exact Set.subset_union_right)
      (by
        simp only [edgeUnion, Set.mem_iUnion, not_exists]
        exact hnot_rest')
    rw [edgeUnion_cons, edgeUnion_cons, ← Set.union_assoc]
    change (qL.toSubgraph.edgeSet ∪ qR.toSubgraph.edgeSet) ∪ edgeUnion L_rest = G.edgeSet
    rw [hqLR_union, liftListAvoiding_edgeUnion]
    exact hcov
  · rw [endCount_cons, endCount_cons, liftListAvoiding_endCount_w]
    simp [QL, QR]
  · intro x
    rw [endCount_cons, endCount_cons, liftListAvoiding_endCount_val, hend_eq x]
    have hxw : x.val ≠ w := x.property
    simp only [QL, QR, hxw, or_false, false_or, Subtype.val_injective.eq_iff]
    by_cases h1 : x = P.fst
    · subst h1
      simp [P.ne_ends]
    · by_cases h2 : x = P.snd
      · subst h2
        simp [P.ne_ends.symm]
      · simp [h1, h2]

/-- **`P_tree` Series-Contraction Closure (`pTree_series_lift` for `y ≠ w`):**
If `B` has a degree-2 vertex `w` with non-adjacent neighbors `a, b`, and
`B' = contractDeg2 B w a b` satisfies Coworker 5's `PTree B'`, then for EVERY root `y ≠ w`
and EVERY demand vector `t : V → {0, 1, 2}`, `B` satisfies the `PTree` demand-matching bounds! -/
theorem pTree_series_lift {V : Type*} [Fintype V] [DecidableEq V]
    {B : SimpleGraph V} {w a b : V}
    {haw : a ≠ w} {hbw : b ≠ w} {hab : a ≠ b}
    (hwa : B.Adj w a) (hwb : B.Adj w b) (hnab : ¬B.Adj a b)
    (hdeg2 : ∀ z : V, B.Adj w z → z = a ∨ z = b)
    (hPT' : PTree (contractDeg2 B w a b haw hbw hab))
    (y : V) (hyw : y ≠ w)
    (t : V → ℕ) (ht : ∀ v, v ≠ y → t v ≤ 2) :
    ∃ L : List (PathPiece B),
      IsPathListDecomp B L ∧
      (∑ v ∈ Finset.univ.erase y, Nat.dist (endCount L v) (t v)) + 1 ≤ Fintype.card V ∧
      endCount L y + (∑ v ∈ Finset.univ.erase y, Nat.dist (endCount L v) (t v)) ≤
        Fintype.card V + 1 := by
  let y' : {x : V // x ≠ w} := ⟨y, hyw⟩
  let t' : {x : V // x ≠ w} → ℕ := fun x => t x.val
  have ht' : ∀ x : {z : V // z ≠ w}, x ≠ y' → t' x ≤ 2 := fun x hxy =>
    ht x.val (fun h => hxy (Subtype.ext h))
  obtain ⟨L', hDec', hPhi', hPsi'⟩ := hPT' y' t' ht'
  have hcard_sub : Fintype.card {x : V // x ≠ w} + 1 = Fintype.card V := by
    rw [card_subtype_ne w]
    have hpos : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨w⟩
    omega
  have hsum_split : ∀ L : List (PathPiece B),
      (∀ x : {z : V // z ≠ w}, endCount L x.val = endCount L' x) →
      (∑ v ∈ Finset.univ.erase y, Nat.dist (endCount L v) (t v)) =
        Nat.dist (endCount L w) (t w) +
          ∑ x ∈ Finset.univ.erase y', Nat.dist (endCount L' x) (t' x) := by
    intro L hL_eq
    have hw_in : w ∈ (Finset.univ : Finset V).erase y :=
      Finset.mem_erase.mpr ⟨hyw.symm, Finset.mem_univ w⟩
    rw [← Finset.add_sum_erase _ _ hw_in]
    congr 1
    refine (Finset.sum_bij (fun (x : {z : V // z ≠ w}) _ => x.val) ?_ ?_ ?_ ?_).symm
    · intro x hx
      have hne : x ≠ y' := (Finset.mem_erase.mp hx).1
      exact Finset.mem_erase.mpr ⟨x.property, Finset.mem_erase.mpr
        ⟨fun h => hne (Subtype.ext h), Finset.mem_univ _⟩⟩
    · intro x₁ _ x₂ _ h; exact Subtype.val_injective h
    · intro v hv
      have ⟨hvw, hv'⟩ := Finset.mem_erase.mp hv
      have ⟨hvy, _⟩ := Finset.mem_erase.mp hv'
      exact ⟨⟨v, hvw⟩, Finset.mem_erase.mpr ⟨fun h => hvy (congrArg Subtype.val h), Finset.mem_univ _⟩, rfl⟩
    · intro x _
      simp [t', hL_eq x]
  have htw_le : t w ≤ 2 := ht w hyw.symm
  by_cases htw2 : t w = 2
  · obtain ⟨L, hDec, hew, hL_eq⟩ := split_deg2_list hwa hwb hnab hdeg2 hDec'
    refine ⟨L, hDec, ?_, ?_⟩
    · rw [hsum_split L hL_eq, hew, htw2, Nat.dist_self, zero_add]
      omega
    · rw [hsum_split L hL_eq, hew, htw2, Nat.dist_self, zero_add,
          show endCount L y = endCount L' y' from hL_eq y']
      omega
  · obtain ⟨L, hDec, hew, hL_eq⟩ := subdivide_deg2_list hwa hwb hnab hdeg2 hDec'
    have hd_le : Nat.dist 0 (t w) ≤ 1 := by
      rw [Nat.dist_zero_left]; omega
    refine ⟨L, hDec, ?_, ?_⟩
    · rw [hsum_split L hL_eq, hew]
      omega
    · rw [hsum_split L hL_eq, hew, show endCount L y = endCount L' y' from hL_eq y']
      omega

/-- Exact copy of Coworker 5's `PDagger` (matching `C5BlockReduction.PDagger`). -/
def PDagger {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (y : V) : Prop :=
  ∃ L : List (PathPiece G),
    IsPathListDecomp G L ∧
    2 * L.length ≤ Fintype.card V + 1 ∧
    2 * L.length + 1 ≤ Fintype.card V + endCount L y

/-- Handshaking lemma for path lists: `∑ v, endCount L v = 2 * L.length`. -/
lemma sum_endCount_eq_two_mul_length {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (L : List (PathPiece G)) :
    (∑ v : V, endCount L v) = 2 * L.length := by
  induction L with
  | nil => simp [endCount]
  | cons P L ih =>
    simp only [endCount_cons, Finset.sum_add_distrib, ih, List.length_cons]
    have hP : (∑ v : V, if v = P.fst ∨ v = P.snd then (1 : ℕ) else 0) = 2 := by
      have hset : (Finset.univ.filter (fun v : V => v = P.fst ∨ v = P.snd)) = {P.fst, P.snd} := by
        ext v; simp
      rw [← Finset.card_filter, hset, Finset.card_pair P.ne_ends]
    omega

/-- Splitting a path piece at an internal vertex `z` (when `endCount L z = 0` and `z` has an
incident edge in `G`) yields a path list decomposition with `endCount L_new z = 2` and
`endCount L_new v = endCount L v` for every `v ≠ z`. -/
lemma exists_split_at_internal {W : Type*} [DecidableEq W] {H : SimpleGraph W}
    {L : List (PathPiece H)} (hL : IsPathListDecomp H L)
    {z : W} (hz0 : endCount L z = 0) (hz_adj : ∃ u : W, H.Adj z u) :
    ∃ L_new : List (PathPiece H),
      IsPathListDecomp H L_new ∧
      endCount L_new z = 2 ∧
      ∀ v : W, v ≠ z → endCount L_new v = endCount L v := by
  rcases hz_adj with ⟨u, hzu⟩
  have he_in : s(z, u) ∈ edgeUnion L := by rw [hL.2]; exact hzu
  obtain ⟨P, rest, hPe, hrest_disj, hP_disj_rest, _, hunion_eq, hend_eq⟩ :=
    extract_piece_with_edge L hL.1 he_in
  have hz_eq := hend_eq z
  rw [hz0] at hz_eq
  have hz_not_ends : ¬(z = P.fst ∨ z = P.snd) := by
    intro h; rw [if_pos h] at hz_eq; omega
  have hz_fst : z ≠ P.fst := fun h => hz_not_ends (Or.inl h)
  have hz_snd : z ≠ P.snd := fun h => hz_not_ends (Or.inr h)
  have hz_rest : endCount rest z = 0 := by
    rw [if_neg hz_not_ends] at hz_eq; omega
  have hz_sup : z ∈ P.walk.support := by
    rw [Walk.mem_edges_toSubgraph] at hPe
    exact Walk.fst_mem_support_of_mem_edges P.walk hPe
  obtain ⟨hp1, hp2, hpdisj, hpunion⟩ := path_split_at_vertex P.walk P.isPath hz_sup
  let P₁ : PathPiece H :=
    { fst := P.fst, snd := z, walk := P.walk.takeUntil z hz_sup,
      isPath := hp1, ne_ends := hz_fst.symm }
  let P₂ : PathPiece H :=
    { fst := z, snd := P.snd, walk := P.walk.dropUntil z hz_sup,
      isPath := hp2, ne_ends := hz_snd }
  refine ⟨P₁ :: P₂ :: rest, ⟨?_, ?_⟩, ?_, ?_⟩
  · rw [PairwiseEdgeDisj, List.pairwise_cons, List.pairwise_cons]
    refine ⟨?_, ?_, hrest_disj⟩
    · intro R hR
      rcases List.mem_cons.mp hR with rfl | hRr
      · exact hpdisj
      · exact (hP_disj_rest R hRr).mono_left (by rw [← hpunion]; exact Set.subset_union_left)
    · intro R hR
      exact (hP_disj_rest R hR).mono_left (by rw [← hpunion]; exact Set.subset_union_right)
  · rw [edgeUnion_cons, edgeUnion_cons, ← Set.union_assoc]
    change ((P.walk.takeUntil z hz_sup).toSubgraph.edgeSet ∪
      (P.walk.dropUntil z hz_sup).toSubgraph.edgeSet) ∪ edgeUnion rest = H.edgeSet
    rw [hpunion, ← hunion_eq, hL.2]
  · rw [endCount_cons, endCount_cons, hz_rest]
    simp [P₁, P₂]
  · intro v hvz
    rw [endCount_cons, endCount_cons, hend_eq v]
    simp only [P₁, P₂, hvz, or_false, false_or]
    by_cases h1 : v = P.fst
    · subst h1; simp [P.ne_ends]
    · by_cases h2 : v = P.snd
      · subst h2; simp [P.ne_ends.symm]
      · simp [h1, h2]

/-- **`P_tree` Full Series-Contraction Closure (ALL roots `y : V`, including `y = w`!):**
If `B` has a degree-2 vertex `w` with non-adjacent neighbors `a, b`, `B' = contractDeg2 B w a b`
has no isolated vertices and satisfies `PTree B'`, AND the single `t ≡ 0` base case `PDagger B w`
holds (which is automatic on odd `n` — see `pTree_series_odd_full`!), then `PTree B` holds for
**ALL** roots `y : V` and **ALL** demands `t : V → {0, 1, 2}`! -/
theorem pTree_series_of_pDagger_w {V : Type*} [Fintype V] [DecidableEq V]
    {B : SimpleGraph V} {w a b : V}
    {haw : a ≠ w} {hbw : b ≠ w} {hab : a ≠ b}
    (hwa : B.Adj w a) (hwb : B.Adj w b) (hnab : ¬B.Adj a b)
    (hdeg2 : ∀ z : V, B.Adj w z → z = a ∨ z = b)
    (hnoiso' : ∀ z : {x : V // x ≠ w}, ∃ u : {x : V // x ≠ w},
      (contractDeg2 B w a b haw hbw hab).Adj z u)
    (hPT' : PTree (contractDeg2 B w a b haw hbw hab))
    (hPDw : PDagger B w) :
    PTree B := by
  intro y t ht
  by_cases hyw : y = w
  · subst y
    have hcard_sub : Fintype.card {x : V // x ≠ w} + 1 = Fintype.card V := by
      rw [card_subtype_ne w]
      have hpos : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨w⟩
      omega
    -- Split on whether any vertex z ≠ w has t z ≠ 0!
    by_cases hall0 : ∀ z : V, z ≠ w → t z = 0
    · -- All t z = 0 for z ≠ w: literally PDagger B w!
      rcases hPDw with ⟨L, hDec, hlen, hend⟩
      have hsum : (∑ v ∈ Finset.univ.erase w, Nat.dist (endCount L v) (t v)) =
          2 * L.length - endCount L w := by
        have h1 : (∑ v ∈ Finset.univ.erase w, Nat.dist (endCount L v) (t v)) =
            ∑ v ∈ Finset.univ.erase w, endCount L v := by
          refine Finset.sum_congr rfl fun v hv => ?_
          rw [hall0 v (Finset.mem_erase.mp hv).1, Nat.dist_zero_right]
        rw [h1]
        have htot := sum_endCount_eq_two_mul_length L
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ w)] at htot
        omega
      have hew_le : endCount L w ≤ 2 * L.length := by
        have htot := sum_endCount_eq_two_mul_length L
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ w)] at htot
        omega
      refine ⟨L, hDec, ?_, ?_⟩ <;> rw [hsum] <;> omega
    · -- Exists z ≠ w with t z ∈ {1, 2}! Query PTree B' at root z' := ⟨z, hzw⟩!
      push Not at hall0
      rcases hall0 with ⟨z, hzw, htz_ne0⟩
      have htz_le : t z ≤ 2 := ht z hzw
      let z' : {x : V // x ≠ w} := ⟨z, hzw⟩
      let t' : {x : V // x ≠ w} → ℕ := fun x => t x.val
      have ht' : ∀ x : {u : V // u ≠ w}, x ≠ z' → t' x ≤ 2 := fun x _ => ht x.val x.property
      obtain ⟨L', hDec', hPhi', hPsi'⟩ := hPT' z' t' ht'
      -- Helper: for any L'₀ of B' with same endCount on V' \ {z'}, subdivide_deg2_list gives e_w = 0
      -- and ∑_{v ≠ w} dist(e_v, t v) = dist(e_z, t z) + ∑_{x ≠ z'} dist(e'_x, t' x)
      have lift_from_L' : ∀ L₀ : List (PathPiece (contractDeg2 B w a b haw hbw hab)),
          IsPathListDecomp (contractDeg2 B w a b haw hbw hab) L₀ →
          Nat.dist (endCount L₀ z') (t z) +
            (∑ x ∈ Finset.univ.erase z', Nat.dist (endCount L₀ x) (t' x)) + 1 ≤ Fintype.card V →
          ∃ L : List (PathPiece B),
            IsPathListDecomp B L ∧
            (∑ v ∈ Finset.univ.erase w, Nat.dist (endCount L v) (t v)) + 1 ≤ Fintype.card V ∧
            endCount L w + (∑ v ∈ Finset.univ.erase w, Nat.dist (endCount L v) (t v)) ≤
              Fintype.card V + 1 := by
        intro L₀ hDec₀ hbound
        obtain ⟨L, hDec, hew, hL_eq⟩ := subdivide_deg2_list hwa hwb hnab hdeg2 hDec₀
        have hsum_eq : (∑ v ∈ Finset.univ.erase w, Nat.dist (endCount L v) (t v)) =
            Nat.dist (endCount L₀ z') (t z) +
              ∑ x ∈ Finset.univ.erase z', Nat.dist (endCount L₀ x) (t' x) := by
          have hz_in : z ∈ (Finset.univ : Finset V).erase w :=
            Finset.mem_erase.mpr ⟨hzw, Finset.mem_univ z⟩
          rw [← Finset.add_sum_erase _ _ hz_in]
          congr 1
          · rw [show endCount L z = endCount L₀ z' from hL_eq z']
          · refine (Finset.sum_bij (fun (x : {u : V // u ≠ w}) _ => x.val) ?_ ?_ ?_ ?_).symm
            · intro x hx
              have hne : x ≠ z' := (Finset.mem_erase.mp hx).1
              exact Finset.mem_erase.mpr ⟨fun h => hne (Subtype.ext h),
                Finset.mem_erase.mpr ⟨x.property, Finset.mem_univ _⟩⟩
            · intro x₁ _ x₂ _ h; exact Subtype.val_injective h
            · intro v hv
              have ⟨hvz, hv'⟩ := Finset.mem_erase.mp hv
              have ⟨hvw, _⟩ := Finset.mem_erase.mp hv'
              exact ⟨⟨v, hvw⟩, Finset.mem_erase.mpr
                ⟨fun h => hvz (congrArg Subtype.val h), Finset.mem_univ _⟩, rfl⟩
            · intro x _
              simp [t', hL_eq x]
        refine ⟨L, hDec, ?_, ?_⟩
        · rw [hsum_eq]; exact hbound
        · rw [hew, zero_add, hsum_eq]; omega
      by_cases htz1 : t z = 1
      · refine lift_from_L' L' hDec' ?_
        rw [htz1]
        rcases h : endCount L' z' with _ | m
        · rw [Nat.dist_zero_left]; omega
        · have hd : Nat.dist (m + 1) 1 = m := by simp [Nat.dist]
          rw [hd]
          rw [h] at hPsi'
          omega
      · have htz2 : t z = 2 := by omega
        by_cases hez0 : endCount L' z' = 0
        · -- Split a path passing through internal vertex z' so endCount becomes 2!
          obtain ⟨L₀, hDec₀, hez2, hother⟩ := exists_split_at_internal hDec' hez0 (hnoiso' z')
          refine lift_from_L' L₀ hDec₀ ?_
          have hsum_same : (∑ x ∈ Finset.univ.erase z', Nat.dist (endCount L₀ x) (t' x)) =
              ∑ x ∈ Finset.univ.erase z', Nat.dist (endCount L' x) (t' x) := by
            refine Finset.sum_congr rfl fun x hx => ?_
            rw [hother x (Finset.mem_erase.mp hx).1]
          rw [hsum_same, hez2, htz2, Nat.dist_self, zero_add]
          omega
        · refine lift_from_L' L' hDec' ?_
          rw [htz2]
          rcases h : endCount L' z' with _ | _ | m
          · exact absurd h hez0
          · have : Nat.dist 1 2 = 1 := by decide
            rw [this]; omega
          · have hd : Nat.dist (m + 1 + 1) 2 = m := by simp [Nat.dist]
            rw [hd]
            rw [h] at hPsi'
            omega
  · exact pTree_series_lift hwa hwb hnab hdeg2 hPT' y hyw t ht

/-- **Unconditional Full `P_tree` Series-Contraction Closure on ODD Order (`n = 2k + 1`):**
On odd order `n`, `PTree (contractDeg2 B w a b)` ALONE implies `PDagger B w` and therefore
implies **FULL `PTree B`** for ALL roots `y : V` (including `y = w`!) and ALL demands `t`! -/
theorem pTree_series_odd_full {V : Type*} [Fintype V] [DecidableEq V]
    {B : SimpleGraph V} {w a b : V}
    {haw : a ≠ w} {hbw : b ≠ w} {hab : a ≠ b}
    (hodd : Odd (Fintype.card V))
    (hwa : B.Adj w a) (hwb : B.Adj w b) (hnab : ¬B.Adj a b)
    (hdeg2 : ∀ z : V, B.Adj w z → z = a ∨ z = b)
    (hnoiso' : ∀ z : {x : V // x ≠ w}, ∃ u : {x : V // x ≠ w},
      (contractDeg2 B w a b haw hbw hab).Adj z u)
    (hPT' : PTree (contractDeg2 B w a b haw hbw hab)) :
    PTree B := by
  have hPDw : PDagger B w := by
    let a' : {x : V // x ≠ w} := ⟨a, haw⟩
    obtain ⟨L', hDec', _, hPsi'⟩ := hPT' a' (fun _ => 0) (fun _ _ => Nat.zero_le 2)
    have hsum' : endCount L' a' + (∑ x ∈ Finset.univ.erase a', Nat.dist (endCount L' x) 0) =
        2 * L'.length := by
      have h1 : (∑ x ∈ Finset.univ.erase a', Nat.dist (endCount L' x) 0) =
          ∑ x ∈ Finset.univ.erase a', endCount L' x := by
        refine Finset.sum_congr rfl fun x _ => Nat.dist_zero_right _
      rw [h1, Finset.add_sum_erase _ _ (Finset.mem_univ a'), sum_endCount_eq_two_mul_length]
    rw [hsum'] at hPsi'
    have hcard_sub : Fintype.card {x : V // x ≠ w} + 1 = Fintype.card V := by
      rw [card_subtype_ne w]
      have hpos : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨w⟩
      omega
    obtain ⟨L, hDec, hew, hL_eq⟩ := subdivide_deg2_list hwa hwb hnab hdeg2 hDec'
    have hlen_eq : 2 * L.length = 2 * L'.length := by
      rw [← sum_endCount_eq_two_mul_length L, ← sum_endCount_eq_two_mul_length L',
          ← Finset.add_sum_erase _ _ (Finset.mem_univ w), hew, zero_add]
      refine (Finset.sum_bij (fun (x : {u : V // u ≠ w}) _ => x.val) ?_ ?_ ?_ ?_).symm
      · intro x _; exact Finset.mem_erase.mpr ⟨x.property, Finset.mem_univ _⟩
      · intro x₁ _ x₂ _ h; exact Subtype.val_injective h
      · intro v hv; exact ⟨⟨v, (Finset.mem_erase.mp hv).1⟩, Finset.mem_univ _, rfl⟩
      · intro x _; exact (hL_eq x).symm
    rcases hodd with ⟨k, hk⟩
    refine ⟨L, hDec, ?_, ?_⟩ <;> omega
  exact pTree_series_of_pDagger_w hwa hwb hnab hdeg2 hnoiso' hPT' hPDw

end Erdos583.C1Series
